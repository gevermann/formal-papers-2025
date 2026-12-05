module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Brunello, Vsevolod Chestnov, Giulio
   Crisanti, Mathieu Giroux, Sid Smith, "Gravitational waveforms from restriction theory and
   rapid-decay homology", arXiv:2510.26874 (v1), https://arxiv.org/abs/2510.26874. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26874.KinematicsAndAmplitude
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Papers.arxiv_2510_26874.BoundaryAndCompanion
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Post-Newtonian Expansion and Multipole Reduction (`arXiv:2510.26874v1`)

Formalizes Section 6 (`Sections/PN_expansion.tex:1-352`):
* Sec 6.1: CM PN kinematics, `pnWaveformKinematics`, `pnEpsPlus/Minus` (`e` reuse at `L22, L34`).
* Sec 6.2: `stereoZ`, `stereoZBar`, `stereoZ₃/Z₄`,
  `celestial_jacobian_stereo`.
* Sec 6.3 (`L92-183`): `pnResidueOm1`, `pnGaugeG`, `pnResidueShift`, `pnSymmR`, `pnBasisM/MInv`.
* Sec 6.4 (`L185-352`): `4×4` subsystem, `pnLeadingF0`,
  `pnOmega_zeroCurvature`, boundary/pole identities, `pnRadiativeMultipole`, Hermite/Stokes.
-/

namespace Papers.arxiv_2510_26874

open Filter MeasureTheory Set
open scoped Real Topology InnerProductSpace RealInnerProductSpace Matrix

public section

/-! ## Section 6.1: Center-of-Mass PN Kinematics and `WaveformKinematics` Inhabitant -/

section PNKinematics
/-- PN relative Lorentz factor `γ = √(1 + p_∞^2)` (`PN_expansion.tex:6`). -/
noncomputable def gammaPN (pInf : ℝ) : ℝ := Real.sqrt (1 + pInf ^ 2)
theorem gammaPN_def (pInf : ℝ) : gammaPN pInf = Real.sqrt (1 + pInf ^ 2) := by unfold gammaPN; rfl
theorem gammaPN_sq (pInf : ℝ) : gammaPN pInf ^ 2 = 1 + pInf ^ 2 := Real.sq_sqrt (by positivity)
theorem one_le_gammaPN (pInf : ℝ) : 1 ≤ gammaPN pInf := by
  rw [gammaPN_def, Real.le_sqrt (by positivity) (by positivity)]; linarith [sq_nonneg pInf]
theorem one_lt_gammaPN {pInf : ℝ} (hp : pInf ≠ 0) : 1 < gammaPN pInf := by
  rw [gammaPN_def, Real.lt_sqrt (by positivity)]; nlinarith [sq_pos_of_ne_zero hp]
/-- Total CM energy `E = √(m₁² + m₂² + 2 γ m₁ m₂)` (`L15`; `L60-61` sets `m₂ = 1, m₁ = ν`). -/
noncomputable def totalEnergyCM (m₁ m₂ pInf : ℝ) : ℝ :=
  Real.sqrt (m₁ ^ 2 + m₂ ^ 2 + 2 * gammaPN pInf * m₁ * m₂)
theorem totalEnergyCM_def (m₁ m₂ pInf : ℝ) : totalEnergyCM m₁ m₂ pInf =
    Real.sqrt (m₁ ^ 2 + m₂ ^ 2 + 2 * gammaPN pInf * m₁ * m₂) := by unfold totalEnergyCM; rfl
theorem totalEnergyCM_pos {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (pInf : ℝ) :
    0 < totalEnergyCM m₁ m₂ pInf :=
  Real.sqrt_pos.mpr (by have := zero_le_one.trans (one_le_gammaPN pInf); positivity)
theorem totalEnergyCM_sq {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (pInf : ℝ) :
    totalEnergyCM m₁ m₂ pInf ^ 2 = m₁ ^ 2 + m₂ ^ 2 + 2 * gammaPN pInf * m₁ * m₂ :=
  Real.sq_sqrt (by have := zero_le_one.trans (one_le_gammaPN pInf); positivity)
/-- CM 3-momentum magnitude `P_cm = m₁ m₂ p_∞ / E` (`PN_expansion.tex:16`). -/
noncomputable def pCM (m₁ m₂ pInf : ℝ) : ℝ := m₁ * m₂ * pInf / totalEnergyCM m₁ m₂ pInf
/-- First particle CM energy `E₁ = √(m₁² + P_cm²)` (`PN_expansion.tex:11`). -/
noncomputable def energyCM₁ (m₁ m₂ pInf : ℝ) : ℝ := Real.sqrt (m₁ ^ 2 + pCM m₁ m₂ pInf ^ 2)
/-- Second particle CM energy `E₂ = √(m₂² + P_cm²)` (`PN_expansion.tex:11`). -/
noncomputable def energyCM₂ (m₁ m₂ pInf : ℝ) : ℝ := Real.sqrt (m₂ ^ 2 + pCM m₁ m₂ pInf ^ 2)
/-- Rational CM energies `E₁, E₂` and total energy balance `E₁ + E₂ = E` (`L11, L15`). -/
theorem energyCM_identities {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (pInf : ℝ) :
    energyCM₁ m₁ m₂ pInf = m₁ * (m₁ + gammaPN pInf * m₂) / totalEnergyCM m₁ m₂ pInf ∧
      energyCM₂ m₁ m₂ pInf = m₂ * (m₂ + gammaPN pInf * m₁) / totalEnergyCM m₁ m₂ pInf ∧
      energyCM₁ m₁ m₂ pInf + energyCM₂ m₁ m₂ pInf = totalEnergyCM m₁ m₂ pInf := by
  have hE := totalEnergyCM_pos hm₁ hm₂ pInf; have hEsq := totalEnergyCM_sq hm₁.le hm₂.le pInf
  have := zero_le_one.trans (one_le_gammaPN pInf)
  have h1 : energyCM₁ m₁ m₂ pInf = m₁ * (m₁ + gammaPN pInf * m₂) / totalEnergyCM m₁ m₂ pInf := by
    rw [energyCM₁, pCM, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp [hE.ne']; rw [hEsq]; linear_combination -m₂ ^ 2 * gammaPN_sq pInf
  have h2 : energyCM₂ m₁ m₂ pInf = m₂ * (m₂ + gammaPN pInf * m₁) / totalEnergyCM m₁ m₂ pInf := by
    rw [energyCM₂, pCM, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp [hE.ne']; rw [hEsq]; linear_combination -m₁ ^ 2 * gammaPN_sq pInf
  exact ⟨h1, h2, by rw [h1, h2, ← add_div, div_eq_iff hE.ne', ← sq, hEsq]; ring⟩
section CMImpactParam
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- CM impact parameter `b₁ = (E₂/E) b` (`L22`: `e^μ` is `bHat`, vs `e` at `L34`). -/
noncomputable def b1CM (m₁ m₂ pInf : ℝ) (b : ℝ × E) : ℝ × E :=
  (energyCM₂ m₁ m₂ pInf / totalEnergyCM m₁ m₂ pInf) • b
/-- Second body's CM impact parameter `b₂ = -(E₁ / E) b` (`PN_expansion.tex:22`). -/
noncomputable def b2CM (m₁ m₂ pInf : ℝ) (b : ℝ × E) : ℝ × E :=
  -(energyCM₁ m₁ m₂ pInf / totalEnergyCM m₁ m₂ pInf) • b
theorem b1CM_sub_b2CM {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (pInf : ℝ) (b : ℝ × E) :
    b1CM m₁ m₂ pInf b - b2CM m₁ m₂ pInf b = b := by
  rw [b1CM, b2CM, neg_smul, sub_neg_eq_add, ← add_smul, ← add_div, add_comm,
    (energyCM_identities hm₁ hm₂ pInf).2.2, div_self (totalEnergyCM_pos hm₁ hm₂ pInf).ne', one_smul]
theorem energyCM_b_balance (m₁ m₂ pInf : ℝ) (b : ℝ × E) :
    energyCM₁ m₁ m₂ pInf • b1CM m₁ m₂ pInf b + energyCM₂ m₁ m₂ pInf • b2CM m₁ m₂ pInf b = 0 := by
  rw [b1CM, b2CM, neg_smul, smul_neg, smul_smul, smul_smul, mul_div_left_comm, add_neg_cancel]
end CMImpactParam
/-- Construct a 4-vector `(t, x, y, z) : ℝ × EuclideanSpace ℝ (Fin 3)` (`PN_expansion.tex:34`). -/
noncomputable def pnVec4 (t x y z : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (t, WithLp.toLp 2 ![x, y, z])
theorem pnVec4_def (t x y z : ℝ) : pnVec4 t x y z = (t, WithLp.toLp 2 ![x, y, z]) := by
  unfold pnVec4; rfl
private lemma minkDot_pnVec4 (t₁ x₁ y₁ z₁ t₂ x₂ y₂ z₂ : ℝ) :
    minkDot (pnVec4 t₁ x₁ y₁ z₁) (pnVec4 t₂ x₂ y₂ z₂) =
      t₁ * t₂ - (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) := by
  rw [minkDot_apply, pnVec4_def, pnVec4_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, conj_trivial]; ring
private lemma minkowskiNormSq_pnVec4 (t x y z : ℝ) :
    TauCeti.minkowskiNormSq (pnVec4 t x y z) = t ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← minkDot_self_eq_minkowskiNormSq, minkDot_pnVec4]; ring
/-- Explicit 4D CM velocity `u₁ = (γ + ν, 0, p_∞, 0) / E` (`L60`, `m₂ = 1, m₁ = ν`). -/
noncomputable def pnU₁ (pInf nu : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (totalEnergyCM nu 1 pInf)⁻¹ • pnVec4 (gammaPN pInf + nu) 0 pInf 0
/-- Explicit 4D CM velocity `u₂ = (1 + γ ν, 0, -p_∞ ν, 0) / E` (`L61`, `m₂ = 1, m₁ = ν`). -/
noncomputable def pnU₂ (pInf nu : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (totalEnergyCM nu 1 pInf)⁻¹ • pnVec4 (1 + gammaPN pInf * nu) 0 (-pInf * nu) 0
/-- Null emission direction `n = (1, sin θ cos φ, sin θ sin φ, cos θ)` (`PN_expansion.tex:34`). -/
noncomputable def pnNVec (θ φ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  pnVec4 1 (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) (Real.cos θ)
/-- Explicit 4D impact-parameter vector `b = (0, 1, 0, 0)` (`PN_expansion.tex:34`). -/
noncomputable def pnBVec : ℝ × EuclideanSpace ℝ (Fin 3) := pnVec4 0 1 0 0
/-- CM spatial momentum unit vector `e = (0, 0, 1, 0)` (`L34`), distinct from `e^μ` in `L22`. -/
noncomputable def pnEVec : ℝ × EuclideanSpace ℝ (Fin 3) := pnVec4 0 0 1 0
/-- Emitted graviton momentum `k = p_∞ ω n` (`PN_expansion.tex:7`). -/
noncomputable def pnKVec (pInf om θ φ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (pInf * om) • pnNVec θ φ
private lemma hyperboloid_smul_pnVec4 {s t y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hnorm : t ^ 2 - y ^ 2 = s ^ 2) :
    s⁻¹ • pnVec4 t 0 y 0 ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3)) := by
  rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_smul, minkowskiNormSq_pnVec4]
  exact ⟨by rw [pnVec4_def]; simp only [Prod.smul_fst, smul_eq_mul]; positivity,
    by rw [inv_pow, show t ^ 2 - (0 ^ 2 + y ^ 2 + 0 ^ 2) = s ^ 2 by linarith,
      inv_mul_cancel₀ (pow_ne_zero 2 hs.ne')]⟩
theorem pnU₁_mem_hyperboloid {pInf nu : ℝ} (hnu : 0 < nu) :
    pnU₁ pInf nu ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3)) :=
  hyperboloid_smul_pnVec4 (totalEnergyCM_pos hnu one_pos pInf)
    (add_pos (zero_lt_one.trans_le (one_le_gammaPN pInf)) hnu)
    (by linear_combination gammaPN_sq pInf - totalEnergyCM_sq hnu.le zero_le_one pInf)
theorem pnU₂_mem_hyperboloid {pInf nu : ℝ} (hnu : 0 < nu) :
    pnU₂ pInf nu ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 3)) :=
  hyperboloid_smul_pnVec4 (totalEnergyCM_pos hnu one_pos pInf)
    (add_pos zero_lt_one (mul_pos (zero_lt_one.trans_le (one_le_gammaPN pInf)) hnu))
    (by linear_combination nu ^ 2 * gammaPN_sq pInf - totalEnergyCM_sq hnu.le zero_le_one pInf)
theorem minkDot_pnU₁_pnU₂ {pInf nu : ℝ} (hnu : 0 < nu) :
    minkDot (pnU₁ pInf nu) (pnU₂ pInf nu) = gammaPN pInf := by
  have hE := totalEnergyCM_pos hnu one_pos pInf
  have hEsq := totalEnergyCM_sq hnu.le zero_le_one pInf
  rw [pnU₁, pnU₂, minkDot_smul_left, minkDot_smul_right, minkDot_pnVec4,
    show (gammaPN pInf + nu) * (1 + gammaPN pInf * nu) - (0 * 0 + pInf * (-pInf * nu) + 0 * 0) =
      gammaPN pInf * totalEnergyCM nu 1 pInf ^ 2 by
      linear_combination -nu * gammaPN_sq pInf - gammaPN pInf * hEsq]; field_simp [hE.ne']
theorem pnU₁_ne_pnU₂ {pInf nu : ℝ} (hp : pInf ≠ 0) (hnu : 0 < nu) :
    pnU₁ pInf nu ≠ pnU₂ pInf nu := fun heq ↦ by
  have hdot := congrArg (minkDot (pnU₁ pInf nu)) heq
  rw [minkDot_self_eq_minkowskiNormSq, (TauCeti.mem_hyperboloid.mp (pnU₁_mem_hyperboloid hnu)).2,
    minkDot_pnU₁_pnU₂ hnu] at hdot; exact (one_lt_gammaPN hp).ne hdot
/-- Dimensionful CM four-velocities agree with `pnU₁, pnU₂` at `ν = m₁ / m₂`. -/
theorem pnU_dimful_eq {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (pInf : ℝ) :
    (totalEnergyCM m₁ m₂ pInf)⁻¹ • pnVec4 (m₁ + gammaPN pInf * m₂) 0 (m₂ * pInf) 0 =
        pnU₁ pInf (m₁ / m₂) ∧
      (totalEnergyCM m₁ m₂ pInf)⁻¹ • pnVec4 (m₂ + gammaPN pInf * m₁) 0 (-m₁ * pInf) 0 =
        pnU₂ pInf (m₁ / m₂) := by
  have hE1 := (totalEnergyCM_pos (div_pos hm₁ hm₂) one_pos pInf).ne'
  have hE : totalEnergyCM m₁ m₂ pInf = m₂ * totalEnergyCM (m₁ / m₂) 1 pInf := by
    rw [totalEnergyCM_def, totalEnergyCM_def]; conv_rhs => arg 1; rw [← Real.sqrt_sq hm₂.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hm₂.ne']
  rw [pnU₁, pnU₂, hE]; refine ⟨Prod.ext (by simp [pnVec4_def]; field_simp [hm₂.ne', hE1]; ring)
    ?_, Prod.ext (by simp [pnVec4_def]; field_simp [hm₂.ne', hE1]) ?_⟩ <;>
    (ext i; fin_cases i <;> simp [pnVec4_def, PiLp.smul_apply]; field_simp [hm₂.ne', hE1])
theorem minkowskiNormSq_pnNVec (θ φ : ℝ) : TauCeti.minkowskiNormSq (pnNVec θ φ) = 0 := by
  rw [pnNVec, minkowskiNormSq_pnVec4]
  linear_combination -(Real.sin_sq_add_cos_sq θ) - Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ
theorem minkowskiNormSq_pnKVec (pInf om θ φ : ℝ) :
    TauCeti.minkowskiNormSq (pnKVec pInf om θ φ) = 0 := by
  rw [pnKVec, TauCeti.minkowskiNormSq_smul, minkowskiNormSq_pnNVec, mul_zero]
theorem minkowskiNormSq_pnBVec : TauCeti.minkowskiNormSq pnBVec = -1 := by
  rw [pnBVec, minkowskiNormSq_pnVec4]; norm_num
theorem minkDot_pnU₁_pnBVec (pInf nu : ℝ) : minkDot (pnU₁ pInf nu) pnBVec = 0 := by
  rw [pnU₁, pnBVec, minkDot_smul_left, minkDot_pnVec4]; ring
theorem minkDot_pnU₂_pnBVec (pInf nu : ℝ) : minkDot (pnU₂ pInf nu) pnBVec = 0 := by
  rw [pnU₂, pnBVec, minkDot_smul_left, minkDot_pnVec4]; ring
theorem minkDot_pnNVec_pnEVec (θ φ : ℝ) :
    minkDot (pnNVec θ φ) pnEVec = -(Real.sin θ * Real.sin φ) := by
  rw [pnNVec, pnEVec, minkDot_pnVec4]; ring
/-- Explicit match of `u₁ · k` and `u₂ · k` with `w₁, w₂` (`PN_expansion.tex:29`). -/
theorem minkDot_pnU_pnKVec_eq {m₁ m₂ pInf om : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (θ φ : ℝ) :
    minkDot (pnU₁ pInf (m₁ / m₂)) (pnKVec pInf om θ φ) =
        (om * pInf / totalEnergyCM m₁ m₂ pInf) *
          (m₁ + m₂ * (gammaPN pInf + pInf * minkDot (pnNVec θ φ) pnEVec)) ∧
      minkDot (pnU₂ pInf (m₁ / m₂)) (pnKVec pInf om θ φ) =
        (om * pInf / totalEnergyCM m₁ m₂ pInf) *
          (m₂ + m₁ * (gammaPN pInf - pInf * minkDot (pnNVec θ φ) pnEVec)) := by
  have hd := pnU_dimful_eq hm₁ hm₂ pInf
  constructor <;> [rw [← hd.1]; rw [← hd.2]] <;>
    · rw [pnKVec, minkDot_smul_left, minkDot_smul_right, minkDot_pnNVec_pnEVec,
        pnNVec, minkDot_pnVec4]; ring
theorem minkDot_pnU_pnKVec_pos {m₁ m₂ pInf om : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hp : 0 < pInf) (hom : 0 < om) (θ φ : ℝ) :
    0 < minkDot (pnU₁ pInf (m₁ / m₂)) (pnKVec pInf om θ φ) ∧
      0 < minkDot (pnU₂ pInf (m₁ / m₂)) (pnKVec pInf om θ φ) := by
  have heq := minkDot_pnU_pnKVec_eq (om := om) (pInf := pInf) hm₁ hm₂ θ φ
  have h1 : pInf < gammaPN pInf := by rw [gammaPN_def, Real.lt_sqrt hp.le]; linarith
  have hθ := abs_le.mp (Real.abs_sin_le_one θ); have hφ := abs_le.mp (Real.abs_sin_le_one φ)
  have hb : -1 ≤ Real.sin θ * Real.sin φ ∧ Real.sin θ * Real.sin φ ≤ 1 :=
    ⟨by nlinarith, by nlinarith⟩
  rw [heq.1, heq.2, minkDot_pnNVec_pnEVec]
  have hpre := div_pos (mul_pos hom hp) (totalEnergyCM_pos hm₁ hm₂ pInf)
  exact ⟨mul_pos hpre (add_pos hm₁ (mul_pos hm₂ (by nlinarith [hb.1, hb.2]))),
    mul_pos hpre (add_pos hm₂ (mul_pos hm₁ (by nlinarith [hb.1, hb.2])))⟩
/-- Genuine `WaveformKinematics (EuclideanSpace ℝ (Fin 3))` inhabitant (`L6-61`). -/
noncomputable def pnWaveformKinematics {m₁ m₂ pInf om : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hp : 0 < pInf) (hom : 0 < om) (θ φ : ℝ) : WaveformKinematics (EuclideanSpace ℝ (Fin 3)) where
  u₁ := pnU₁ pInf (m₁ / m₂); u₂ := pnU₂ pInf (m₁ / m₂); k := pnKVec pInf om θ φ; b := pnBVec
  hu₁ := pnU₁_mem_hyperboloid (div_pos hm₁ hm₂); hu₂ := pnU₂_mem_hyperboloid (div_pos hm₁ hm₂)
  hu_ne := pnU₁_ne_pnU₂ hp.ne' (div_pos hm₁ hm₂); hk_null := minkowskiNormSq_pnKVec pInf om θ φ
  hu₁b := minkDot_pnU₁_pnBVec pInf (m₁ / m₂); hu₂b := minkDot_pnU₂_pnBVec pInf (m₁ / m₂)
  hb_spacelike := by rw [minkowskiNormSq_pnBVec]; norm_num
  hw₁_pos := (minkDot_pnU_pnKVec_pos hm₁ hm₂ hp hom θ φ).1
  hw₂_pos := (minkDot_pnU_pnKVec_pos hm₁ hm₂ hp hom θ φ).2
theorem pnWaveformKinematics_nonempty : Nonempty (WaveformKinematics (EuclideanSpace ℝ (Fin 3))) :=
  ⟨pnWaveformKinematics one_pos two_pos (by norm_num : (0 : ℝ) < 1 / 2) one_pos (π / 2) 0⟩
/-- Invariants `γ, |b|, ŵ₁, ŵ₂` on `pnWaveformKinematics` (`PN_expansion.tex:6, 29`). -/
theorem pnWaveformKinematics_invariants {m₁ m₂ pInf om : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hp : 0 < pInf) (hom : 0 < om) (θ φ : ℝ) :
    let K := pnWaveformKinematics hm₁ hm₂ hp hom θ φ
    K.gamma = gammaPN pInf ∧ K.bMag = 1 ∧
      K.wHat₁ = (om / totalEnergyCM m₁ m₂ pInf) *
        (m₁ + m₂ * (gammaPN pInf + pInf * minkDot (pnNVec θ φ) pnEVec)) ∧
      K.wHat₂ = (om / totalEnergyCM m₁ m₂ pInf) *
        (m₂ + m₁ * (gammaPN pInf - pInf * minkDot (pnNVec θ φ) pnEVec)) := by
  intro K; have hgam : K.gamma = gammaPN pInf :=
    (WaveformKinematics.gamma_def K).trans (minkDot_pnU₁_pnU₂ (div_pos hm₁ hm₂))
  have hb : K.bMag = 1 := by
    rw [WaveformKinematics.bMag_def]; simp [K, pnWaveformKinematics, minkowskiNormSq_pnBVec]
  have heq := minkDot_pnU_pnKVec_eq (om := om) (pInf := pInf) hm₁ hm₂ θ φ
  refine ⟨hgam, hb, ?_, ?_⟩
  · rw [WaveformKinematics.wHat₁_def, hb, one_mul, hgam, gammaPN_sq, add_sub_cancel_left,
      Real.sqrt_sq hp.le, WaveformKinematics.w₁_def, show K.u₁ = pnU₁ pInf (m₁ / m₂) from rfl,
      show K.k = pnKVec pInf om θ φ from rfl, heq.1]; field_simp [hp.ne']
  · rw [WaveformKinematics.wHat₂_def, hb, one_mul, hgam, gammaPN_sq, add_sub_cancel_left,
      Real.sqrt_sq hp.le, WaveformKinematics.w₂_def, show K.u₂ = pnU₂ pInf (m₁ / m₂) from rfl,
      show K.k = pnKVec pInf om θ φ from rfl, heq.2]; field_simp [hp.ne']

/-- Complexified null emission 4-vector `n(θ, φ)` (`PN_expansion.tex:34`). -/
noncomputable def pnNVecC (θ φ : ℝ) : Fin 4 → ℂ :=
  ![1, Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]
/-- Plus circular helicity polarization `ε⁺ = (1 / √2) (∂_θ n + (i / sin θ) ∂_φ n)` (`L62`). -/
noncomputable def pnEpsPlus (θ φ : ℝ) : Fin 4 → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • ![0, (Real.cos θ * Real.cos φ : ℂ) - Complex.I * Real.sin φ,
    (Real.cos θ * Real.sin φ : ℂ) + Complex.I * Real.cos φ, -(Real.sin θ : ℂ)]
/-- Minus circular helicity polarization `ε⁻ = (1 / √2) (∂_θ n - (i / sin θ) ∂_φ n)` (`L62`). -/
noncomputable def pnEpsMinus (θ φ : ℝ) : Fin 4 → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • ![0, (Real.cos θ * Real.cos φ : ℂ) + Complex.I * Real.sin φ,
    (Real.cos θ * Real.sin φ : ℂ) - Complex.I * Real.cos φ, -(Real.sin θ : ℂ)]

theorem pnEps_eq_deriv (θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    let dθn : Fin 4 → ℂ := ![0, Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
    let dφn : Fin 4 → ℂ := ![0, -(Real.sin θ * Real.sin φ), Real.sin θ * Real.cos φ, 0]
    HasDerivAt (fun t ↦ pnNVecC t φ) dθn θ ∧ HasDerivAt (fun p ↦ pnNVecC θ p) dφn φ ∧
      pnEpsPlus θ φ = ((Real.sqrt 2 : ℂ)⁻¹) • (dθn + (Complex.I / Real.sin θ) • dφn) ∧
      pnEpsMinus θ φ = ((Real.sqrt 2 : ℂ)⁻¹) • (dθn - (Complex.I / Real.sin θ) • dφn) := by
  intro dθn dφn
  have hsC : Complex.sin (θ : ℂ) ≠ 0 := by
    simpa [← Complex.ofReal_sin] using Complex.ofReal_ne_zero.mpr hs
  refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, hasDerivAt_pi.mpr fun i ↦ ?_,
    by ext i; fin_cases i <;> simp [pnEpsPlus, dθn, dφn, smul_eq_mul] <;> field_simp [hsC]; ring,
    by ext i; fin_cases i <;> simp [pnEpsMinus, dθn, dφn, smul_eq_mul] <;> field_simp [hsC]⟩
  · fin_cases i <;> first
      | simpa [pnNVecC, dθn] using hasDerivAt_const θ _
      | simpa [pnNVecC, dθn] using (Real.hasDerivAt_sin θ).ofReal_comp.mul_const _
      | simpa [pnNVecC, dθn] using (Real.hasDerivAt_cos θ).ofReal_comp
  · fin_cases i <;> first
      | simpa [pnNVecC, dφn] using hasDerivAt_const φ _
      | simpa [pnNVecC, dφn, mul_neg] using (Real.hasDerivAt_cos φ).ofReal_comp.const_mul _
      | simpa [pnNVecC, dφn] using (Real.hasDerivAt_sin φ).ofReal_comp.const_mul _

theorem pnEps_polarization_identities (θ φ : ℝ) :
    minkDotC (pnNVecC θ φ) (pnEpsPlus θ φ) = 0 ∧
      minkDotC (pnNVecC θ φ) (pnEpsMinus θ φ) = 0 ∧
      minkDotC (pnEpsPlus θ φ) (pnEpsPlus θ φ) = 0 ∧
      minkDotC (pnEpsMinus θ φ) (pnEpsMinus θ φ) = 0 ∧
      minkDotC (pnEpsPlus θ φ) (pnEpsMinus θ φ) = -1 := by
  have ht1 := Complex.sin_sq_add_cos_sq (θ : ℂ); have ht2 := Complex.sin_sq_add_cos_sq (φ : ℂ)
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [minkDotC_def]
  · simp [pnNVecC, pnEpsPlus, Complex.ofReal_cos, Complex.ofReal_sin]
    linear_combination -Complex.cos (θ : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * Complex.sin (θ : ℂ) * ht2
  · simp [pnNVecC, pnEpsMinus, Complex.ofReal_cos, Complex.ofReal_sin]
    linear_combination -Complex.cos (θ : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * Complex.sin (θ : ℂ) * ht2
  · simp [pnEpsPlus, Complex.ofReal_cos, Complex.ofReal_sin]; ring_nf; rw [Complex.I_sq, hinv]
    linear_combination -((Complex.cos (θ : ℂ) ^ 2 - 1) * ht2 + ht1) / 2
  · simp [pnEpsMinus, Complex.ofReal_cos, Complex.ofReal_sin]; ring_nf; rw [Complex.I_sq, hinv]
    linear_combination -((Complex.cos (θ : ℂ) ^ 2 - 1) * ht2 + ht1) / 2
  · simp [pnEpsPlus, pnEpsMinus, Complex.ofReal_cos, Complex.ofReal_sin]; ring_nf
    rw [Complex.I_sq, hinv]; linear_combination -(Complex.cos (θ : ℂ) ^ 2 * ht2 + ht2 + ht1) / 2
end PNKinematics

/-! ## Section 6.2: Stereographic Projection and Celestial-Sphere Jacobian -/

section Stereographic
/-- Standard stereographic coordinate `z = exp(i φ) tan(θ / 2)` (`PN_expansion.tex:322`). -/
noncomputable def stereoZ (θ φ : ℝ) : ℂ := Complex.exp (Complex.I * φ) * Real.tan (θ / 2)
/-- Conjugate stereographic coordinate `z̄ = exp(-i φ) tan(θ / 2)` (`PN_expansion.tex:323`). -/
noncomputable def stereoZBar (θ φ : ℝ) : ℂ := Complex.exp (-Complex.I * φ) * Real.tan (θ / 2)
/-- Shifted stereographic coordinate `z₃ = i exp(i φ) tan(θ / 2)` (`eq:stereo`, `L41`). -/
noncomputable def stereoZ₃ (θ φ : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * φ) * Real.tan (θ / 2)
/-- Shifted conjugate coordinate `z₄ = i exp(-i φ) tan(θ / 2)` (`eq:stereo`, `L42`). -/
noncomputable def stereoZ₄ (θ φ : ℝ) : ℂ :=
  Complex.I * Complex.exp (-Complex.I * φ) * Real.tan (θ / 2)
theorem stereoZ_mul_stereoZBar (θ φ : ℝ) :
    stereoZ θ φ * stereoZBar θ φ = (Real.tan (θ / 2) : ℂ) ^ 2 := by
  unfold stereoZ stereoZBar; rw [mul_mul_mul_comm, ← Complex.exp_add,
    show Complex.I * φ + -Complex.I * φ = 0 by ring, Complex.exp_zero, one_mul, sq]
theorem stereoZ₃_mul_stereoZ₄ (θ φ : ℝ) :
    stereoZ₃ θ φ * stereoZ₄ θ φ = -((Real.tan (θ / 2) : ℂ) ^ 2) := by
  rw [show stereoZ₃ θ φ * stereoZ₄ θ φ = Complex.I ^ 2 * (stereoZ θ φ * stereoZBar θ φ) by
    unfold stereoZ₃ stereoZ₄ stereoZ stereoZBar; ring,
    Complex.I_sq, stereoZ_mul_stereoZBar, neg_one_mul]
theorem stereo_cos_theta {θ φ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    (1 + stereoZ₃ θ φ * stereoZ₄ θ φ) / (1 - stereoZ₃ θ φ * stereoZ₄ θ φ) = (Real.cos θ : ℂ) := by
  rw [stereoZ₃_mul_stereoZ₄, sub_neg_eq_add, ← sub_eq_add_neg]
  have hc := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at hc
  have hreal : (1 - Real.tan (θ / 2) ^ 2) / (1 + Real.tan (θ / 2) ^ 2) = Real.cos θ := by
    rw [Real.tan_eq_sin_div_cos, hc]; field_simp [hcos]
    linear_combination -2 * Real.cos (θ / 2) ^ 2 * Real.sin_sq_add_cos_sq (θ / 2)
  exact_mod_cast hreal
/-- Branch evaluation `√(z₃ z₄) = i tan(θ / 2)` for `tan(θ / 2) > 0` (`PN_expansion.tex:46`). -/
theorem stereoZ₃_mul_stereoZ₄_cpow_half {θ φ : ℝ} (htan : 0 < Real.tan (θ / 2)) :
    (stereoZ₃ θ φ * stereoZ₄ θ φ) ^ ((1 : ℂ) / 2) = Complex.I * Real.tan (θ / 2) := by
  rw [stereoZ₃_mul_stereoZ₄]
  have hneg : -Real.tan (θ / 2) ^ 2 < 0 := neg_lt_zero.mpr (sq_pos_of_pos htan)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hneg.ne), Complex.log,
    Complex.arg_eq_pi_iff.mpr ⟨by exact_mod_cast hneg, by norm_cast⟩, add_mul, Complex.exp_add,
    norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htan,
    show (Real.log (Real.tan (θ / 2) ^ 2) : ℂ) * (1 / 2) = Real.log (Real.tan (θ / 2)) by
      rw [Real.log_pow]; push_cast; ring, ← Complex.ofReal_exp, Real.exp_log htan,
    show (Real.pi : ℂ) * Complex.I * (1 / 2) = (Real.pi / 2 : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
/-- Explicit stereographic inversion for `cos φ` (`PN_expansion.tex:46`). -/
theorem stereo_cos_phi {θ φ : ℝ} (htan : 0 < Real.tan (θ / 2)) :
    (stereoZ₃ θ φ + stereoZ₄ θ φ) / (2 * (stereoZ₃ θ φ * stereoZ₄ θ φ) ^ ((1 : ℂ) / 2)) =
      (Real.cos φ : ℂ) := by
  rw [stereoZ₃_mul_stereoZ₄_cpow_half htan, stereoZ₃, stereoZ₄, Complex.ofReal_cos, Complex.cos]
  have htanC : (Real.tan (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htan.ne'
  simp_rw [show -(φ : ℂ) * Complex.I = -Complex.I * (φ : ℂ) by ring,
    show (φ : ℂ) * Complex.I = Complex.I * (φ : ℂ) by ring]; field_simp [htanC, Complex.I_ne_zero]
/-- Complex celestial-sphere Jacobian (`L327`) for standard `z, z̄` (`2 i / (1 + z z̄)²`) and
shifted `z₃ = i z, z₄ = i z̄` (`-2 i / (1 - z₃ z₄)²`). -/
theorem celestial_jacobian_stereo {θ φ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    let dθz : ℂ := Complex.exp (Complex.I * φ) * ((2 * Real.cos (θ / 2) ^ 2 : ℝ)⁻¹ : ℂ)
    let dφz : ℂ := Complex.I * Complex.exp (Complex.I * φ) * Real.tan (θ / 2)
    let dθzb : ℂ := Complex.exp (-Complex.I * φ) * ((2 * Real.cos (θ / 2) ^ 2 : ℝ)⁻¹ : ℂ)
    let dφzb : ℂ := -Complex.I * Complex.exp (-Complex.I * φ) * Real.tan (θ / 2)
    HasDerivAt (fun t ↦ stereoZ t φ) dθz θ ∧ HasDerivAt (fun p ↦ stereoZ θ p) dφz φ ∧
      HasDerivAt (fun t ↦ stereoZBar t φ) dθzb θ ∧ HasDerivAt (fun p ↦ stereoZBar θ p) dφzb φ ∧
      2 * Complex.I * (dθz * dφzb - dφz * dθzb) /
          (1 + stereoZ θ φ * stereoZBar θ φ) ^ 2 = (Real.sin θ : ℂ) ∧
      -2 * Complex.I * ((Complex.I * dθz) * (Complex.I * dφzb) -
          (Complex.I * dφz) * (Complex.I * dθzb)) /
          (1 - stereoZ₃ θ φ * stereoZ₄ θ φ) ^ 2 = (Real.sin θ : ℂ) := by
  intro dθz dφz dθzb dφzb
  have hcosC : Complex.cos ((θ : ℂ) / 2) ≠ 0 := by
    rw [show (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos
  have hth (c : ℂ) : HasDerivAt (fun t : ℝ ↦ c * (Real.tan (t / 2) : ℂ))
      (c * ((2 * Real.cos (θ / 2) ^ 2 : ℝ)⁻¹ : ℂ)) θ := by
    have hd := (Real.hasDerivAt_tan hcos).comp θ ((hasDerivAt_id θ).div_const 2)
    refine (hd.ofReal_comp.const_mul c).congr_deriv ?_; push_cast; field_simp [hcosC]
  have hph (c : ℂ) : HasDerivAt (fun p : ℝ ↦ Complex.exp (c * p) * Real.tan (θ / 2))
      (c * Complex.exp (c * φ) * Real.tan (θ / 2)) φ :=
    ((((hasDerivAt_id φ).ofReal_comp.const_mul c).cexp).mul_const _).congr_deriv
      (by dsimp; push_cast; ring)
  have hjac : 2 * Complex.I * (dθz * dφzb - dφz * dθzb) /
      (1 + stereoZ θ φ * stereoZBar θ φ) ^ 2 = (Real.sin θ : ℂ) := by
    have hexp : Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ) = 1 := by
      rw [← Complex.exp_add, show Complex.I * φ + -Complex.I * φ = 0 by ring, Complex.exp_zero]
    have hdet : dθz * dφzb - dφz * dθzb =
        -2 * Complex.I * ((2 * Real.cos (θ / 2) ^ 2 : ℝ)⁻¹ : ℂ) * Real.tan (θ / 2) := by
      dsimp only [dθz, dφz, dθzb, dφzb]; linear_combination (-2 * Complex.I *
        ((2 * Real.cos (θ / 2) ^ 2 : ℝ)⁻¹ : ℂ) * Real.tan (θ / 2)) * hexp
    have hsin : (Real.sin θ : ℂ) = 2 * Complex.sin (θ / 2 : ℂ) * Complex.cos (θ / 2 : ℂ) := by
      nth_rw 1 [show θ = 2 * (θ / 2) by ring]; rw [Real.sin_two_mul]; push_cast; rfl
    rw [hdet, stereoZ_mul_stereoZBar, Real.tan_eq_sin_div_cos, hsin]; push_cast
    field_simp [hcosC]; rw [Complex.cos_sq_add_sin_sq, one_pow, mul_one, Complex.I_sq]; ring
  refine ⟨hth _, hph Complex.I, hth _, hph (-Complex.I), hjac, ?_⟩
  rw [stereoZ₃_mul_stereoZ₄, sub_neg_eq_add, ← stereoZ_mul_stereoZBar, ← hjac]; congr 1
  linear_combination -2 * Complex.I * (dθz * dφzb - dφz * dθzb) * Complex.I_sq
end Stereographic

/-! ## Section 6.3: PN Residue Matrix, Gauge Shift, and Symmetry Restriction -/

section ResidueAndSymmetry
/-- PN residue matrix `Ω₁^{(-1)}` (`PN_expansion.tex:92-99`). -/
noncomputable def pnResidueOm1 (ν z₂ z₃ z₄ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let d := 2 * (1 + ν) * (z₃ ^ 2 - 1) * (z₄ ^ 2 - 1)
  Matrix.of fun i ↦ match i with
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
  | 4 => ![0, 1 / (2 * (1 + ν) * z₂ ^ 2), 0, ν / (2 * (1 + ν) * z₂ ^ 2), -1, 0]
  | 5 => ![(1 + z₃ ^ 2 * (z₄ ^ 2 - ν) + 2 * (ν - 1) * z₃ * z₄ - ν * z₄ ^ 2) / d,
      ((ν - 1) * (z₃ ^ 2 - z₄ ^ 2)) / (d * z₂),
      ((ν * z₄ ^ 2 - 1) * z₃ ^ 2 + ν - 2 * (ν - 1) * z₃ * z₄ - z₄ ^ 2) / d,
      ((z₄ ^ 2 - z₃ ^ 2) * (ν - 1)) / (d * z₂), 0, -1]
private lemma pnResidueOm1_lt4 {ν z₂ z₃ z₄ : ℂ} {a : Fin 6} (ha : (a : ℕ) < 4) (b : Fin 6) :
    pnResidueOm1 ν z₂ z₃ z₄ a b = 0 := by fin_cases a <;> first | exact absurd ha (by decide) | rfl
theorem pnResidueOm1_isLowerTriangular (ν z₂ z₃ z₄ : ℂ) :
    (pnResidueOm1 ν z₂ z₃ z₄).IsLowerTriangular := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
/-- Minimal polynomial identity `Ω₁^{(-1)} (Ω₁^{(-1)} + I) = 0` (`PN_expansion.tex:104`). -/
theorem pnResidueOm1_mul_add_one (ν z₂ z₃ z₄ : ℂ) :
    pnResidueOm1 ν z₂ z₃ z₄ * (pnResidueOm1 ν z₂ z₃ z₄ + 1) = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_six]
  have hlt := @pnResidueOm1_lt4 ν z₂ z₃ z₄
  fin_cases i <;> fin_cases j <;> simp [hlt (a := 0) (by decide), hlt (a := 1) (by decide),
    hlt (a := 2) (by decide), hlt (a := 3) (by decide), show pnResidueOm1 ν z₂ z₃ z₄ 4 4 = -1
      from rfl, show pnResidueOm1 ν z₂ z₃ z₄ 4 5 = 0 from rfl,
    show pnResidueOm1 ν z₂ z₃ z₄ 5 4 = 0 from rfl, show pnResidueOm1 ν z₂ z₃ z₄ 5 5 = -1 from rfl]
/-- Characteristic polynomial `det(X I - Ω₁^{(-1)}) = X^4 (X + 1)^2` (`PN_expansion.tex:104`). -/
theorem pnResidueOm1_charpoly (ν z₂ z₃ z₄ : ℂ) :
    (pnResidueOm1 ν z₂ z₃ z₄).charpoly = Polynomial.X ^ 4 * (Polynomial.X + 1) ^ 2 := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_of_isLowerTriangular _ fun i j hij ↦ by
    simp [Matrix.scalar_apply, (OrderDual.toDual_lt_toDual.mp hij).ne,
      pnResidueOm1_isLowerTriangular ν z₂ z₃ z₄ hij], Fin.prod_univ_six]
  simp [pnResidueOm1, Matrix.scalar_apply]; ring
/-- Resonant PN gauge matrix `G(z₁) = diag(1, 1, 1, 1, z₁⁻¹, z₁⁻¹)` (`PN_expansion.tex:115`). -/
noncomputable def pnGaugeG (z₁ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal fun i : Fin 6 ↦ if (i : ℕ) < 4 then 1 else z₁⁻¹
theorem pnGaugeG_mul_inv {z₁ : ℂ} (hz : z₁ ≠ 0) : pnGaugeG z₁ * pnGaugeG z₁⁻¹ = 1 := by
  ext i j; simp only [pnGaugeG, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
    Matrix.diagonal_apply]; split_ifs <;> simp [inv_mul_cancel₀ hz]
theorem pnGaugeG_inv {z₁ : ℂ} (hz : z₁ ≠ 0) : (pnGaugeG z₁)⁻¹ = pnGaugeG z₁⁻¹ :=
  Matrix.inv_eq_right_inv (pnGaugeG_mul_inv hz)
/-- Regularized off-diagonal coupling `G⁻¹ (z₁⁻¹ Ω₁^{(-1)} G - dG)` (`PN_expansion.tex:118-126`). -/
noncomputable def pnResidueShift (ν z₂ z₃ z₄ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j ↦ if 4 ≤ (i : ℕ) ∧ (j : ℕ) < 4 then pnResidueOm1 ν z₂ z₃ z₄ i j else 0
/-- Gauge shift cancels the `z₁⁻¹` pole on eigenvalues `-1` (`PN_expansion.tex:114-126`). -/
theorem pnGauge_shift_eq_regular {z₁ : ℂ} (hz : z₁ ≠ 0) (ν z₂ z₃ z₄ : ℂ) :
    let dG : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.diagonal fun i : Fin 6 ↦ if (i : ℕ) < 4 then 0 else -(z₁ ^ 2)⁻¹
    HasDerivAt pnGaugeG dG z₁ ∧
      (pnGaugeG z₁)⁻¹ * ((z₁⁻¹ • pnResidueOm1 ν z₂ z₃ z₄) * pnGaugeG z₁ - dG) =
        pnResidueShift ν z₂ z₃ z₄ := by
  intro dG; refine ⟨hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; by_cases hi : (i : ℕ) < 4 <;>
        [simpa [pnGaugeG, dG, hi] using hasDerivAt_const z₁ (1 : ℂ);
         simpa [pnGaugeG, dG, hi] using hasDerivAt_inv hz]
    · simpa [pnGaugeG, dG, hij] using hasDerivAt_const z₁ (0 : ℂ)
  · rw [pnGaugeG_inv hz]; ext i j
    simp only [pnGaugeG, dG, Matrix.smul_mul, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, inv_inv]
    rcases lt_or_ge (i : ℕ) 4 with hi | hi
    · simp [hi, pnResidueOm1_lt4 hi j, pnResidueShift, show ¬4 ≤ (i : ℕ) by omega]
    · rcases lt_or_ge (j : ℕ) 4 with hj | hj
      · simp [not_lt.mpr hi, hi, hj, pnResidueShift, Fin.ne_of_val_ne (by omega : (i : ℕ) ≠ j),
          mul_inv_cancel_left₀ hz]
      · by_cases hij : i = j
        · subst hij; have hdiag : pnResidueOm1 ν z₂ z₃ z₄ i i = -1 := by
            fin_cases i <;> first | exact absurd hi (by decide) | rfl
          simp only [not_lt.mpr hi, ↓reduceIte, hdiag, pnResidueShift, Matrix.of_apply, and_false]
          field_simp [hz]; ring
        · fin_cases i <;> fin_cases j <;> first
            | exact absurd hi (by decide) | exact absurd hj (by decide)
            | exact absurd rfl hij | simp [pnResidueOm1, pnResidueShift]
/-- Static `z₁ → 0` symmetry limit (`PN_expansion.tex:133`): `γ = 1`, `ŵ₁ = ŵ₂ = ω`, `b · k = 0`. -/
theorem pn_symmetry_limit_zero {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (om θ φ : ℝ) :
    gammaPN 0 = 1 ∧ totalEnergyCM m₁ m₂ 0 = m₁ + m₂ ∧ minkDot pnBVec (pnKVec 0 om θ φ) = 0 ∧
      (om / totalEnergyCM m₁ m₂ 0) * (m₁ + m₂ * gammaPN 0) = om ∧
      (om / totalEnergyCM m₁ m₂ 0) * (m₂ + m₁ * gammaPN 0) = om := by
  have hg : gammaPN 0 = 1 := by simp [gammaPN_def]
  have hE : totalEnergyCM m₁ m₂ 0 = m₁ + m₂ := by
    rw [totalEnergyCM_def, hg, show m₁ ^ 2 + m₂ ^ 2 + 2 * 1 * m₁ * m₂ = (m₁ + m₂) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hne : m₁ + m₂ ≠ 0 := by positivity
  exact ⟨hg, hE, by simp [pnKVec], by rw [hg, hE]; field_simp [hne],
    by rw [hg, hE]; field_simp [hne]; ring⟩
/-- Symmetry restriction matrix `R` (`PN_expansion.tex:142-145`). -/
def pnSymmR (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 6) R :=
  Matrix.of fun i ↦ match i with | 0 => ![1, 0, -1, 0, 0, 0] | 1 => ![0, 1, 0, -1, 0, 0]
/-- Basis-change matrix `M` isolating symmetry differences (`PN_expansion.tex:152-159`). -/
def pnBasisM (R : Type*) [Ring R] : Matrix (Fin 6) (Fin 6) R := Matrix.of fun i ↦ match i with
  | 0 => ![1, 0, 0, 0, 0, 0] | 1 => ![0, 1, 0, 0, 0, 0] | 2 => ![0, 0, 0, 0, 1, 0]
  | 3 => ![0, 0, 0, 0, 0, 1] | 4 => ![1, 0, -1, 0, 0, 0] | 5 => ![0, 1, 0, -1, 0, 0]
/-- Explicit inverse `M⁻¹` of `pnBasisM`. -/
def pnBasisMInv (R : Type*) [Ring R] : Matrix (Fin 6) (Fin 6) R := Matrix.of fun i ↦ match i with
  | 0 => ![1, 0, 0, 0, 0, 0] | 1 => ![0, 1, 0, 0, 0, 0] | 2 => ![1, 0, 0, 0, -1, 0]
  | 3 => ![0, 1, 0, 0, 0, -1] | 4 => ![0, 0, 1, 0, 0, 0] | 5 => ![0, 0, 0, 1, 0, 0]
theorem pnBasisM_mul_inv (R : Type*) [Ring R] :
    pnBasisM R * pnBasisMInv R = 1 ∧ pnBasisMInv R * pnBasisM R = 1 := by
  constructor <;> ext i j <;> rw [Matrix.mul_apply, Fin.sum_univ_six] <;>
    fin_cases i <;> fin_cases j <;> simp [pnBasisM, pnBasisMInv]
theorem pnBasisM_inv_eq {R : Type*} [CommRing R] : (pnBasisM R)⁻¹ = pnBasisMInv R :=
  Matrix.inv_eq_right_inv (pnBasisM_mul_inv R).1
theorem pnBasisM_det {R : Type*} [CommRing R] : (pnBasisM R).det = 1 := by
  let σ : Equiv.Perm (Fin 6) := Equiv.swap (2 : Fin 6) 4 * Equiv.swap (3 : Fin 6) 5
  have hsub : ((pnBasisM R).submatrix σ id).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
        simp [pnBasisM, σ, Equiv.swap_apply_def], Fin.prod_univ_six]
    simp [pnBasisM, σ, Equiv.swap_apply_def]
  rw [Matrix.det_permute σ (pnBasisM R), show Equiv.Perm.sign σ = 1 by simp [σ,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 4),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 5)]] at hsub; simpa using hsub
theorem pnBasisM_mulVec_gauge {z₁ : ℂ} (hz : z₁ ≠ 0) (J : Fin 6 → ℂ) :
    pnBasisM ℂ *ᵥ ((pnGaugeG z₁)⁻¹ *ᵥ J) =
      ![J 0, J 1, z₁ * J 4, z₁ * J 5, J 0 - J 2, J 1 - J 3] := by
  rw [pnGaugeG_inv hz]; ext i; fin_cases i <;>
    simp [pnBasisM, pnGaugeG, Matrix.mulVec, dotProduct, Fin.sum_univ_six, inv_inv, sub_eq_add_neg]
theorem pnBasisM_symm_iff (R : Type*) [Ring R] (J₀ : Fin 6 → R) :
    pnSymmR R *ᵥ J₀ = 0 ↔ J₀ 0 = J₀ 2 ∧ J₀ 1 = J₀ 3 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp [pnSymmR, Matrix.mulVec, dotProduct, Fin.sum_univ_six, ← sub_eq_add_neg, sub_eq_zero]
theorem pnBasisM_vanishing_tail_iff (R : Type*) [Ring R] (J₀ : Fin 6 → R) :
    (pnBasisM R *ᵥ J₀) 4 = 0 ∧ (pnBasisM R *ᵥ J₀) 5 = 0 ↔ pnSymmR R *ᵥ J₀ = 0 := by
  rw [pnBasisM_symm_iff]
  simp [pnBasisM, Matrix.mulVec, dotProduct, Fin.sum_univ_six, ← sub_eq_add_neg, sub_eq_zero]
end ResidueAndSymmetry

/-! ## Section 6.4: `4 × 4` Subsystem, Bessel `K₀/K₁` Solution, Multipoles, and Hermite Reduction -/

section LeadingSubsystemAndMultipoles
/-- Restricted `4 × 4` connection matrix `Ω₂^{(4×4)}` (`PN_expansion.tex:201-208`). -/
noncomputable def pnOmega2Sub {𝕜 : Type*} [Field 𝕜] (z₂ z₃ z₄ : 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  Matrix.of fun i ↦ match i with
  | 0 => ![0, 1 / z₂, 0, 0] | 1 => ![z₂, 0, 0, 0] | 2 => ![0, 0, -2 / z₂, 1 / z₂]
  | 3 => ![0, 0, z₂ * (z₃ ^ 2 + 1) * (z₄ ^ 2 + 1) / ((z₃ ^ 2 - 1) * (z₄ ^ 2 - 1)),
      -1 / z₂ + 2 / (z₃ ^ 2 - 1) + 1 / (1 - z₄) + 1 / (z₄ + 1)]
/-- Restricted `4 × 4` connection matrix `Ω₃^{(4×4)}` (`PN_expansion.tex:209-220`). -/
noncomputable def pnOmega3Sub {𝕜 : Type*} [Field 𝕜] (z₂ z₃ z₄ : 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  let d1 := (z₃ ^ 2 - 1) * (z₃ ^ 2 * z₄ ^ 2 - 1)
  let d2 := (z₃ ^ 2 - 1) ^ 2 * (z₃ ^ 2 * z₄ ^ 2 - 1)
  Matrix.of fun i ↦ match i with
  | 0 => 0 | 1 => 0
  | 2 => ![0, 0, -2 * z₂ * z₃ * (z₄ ^ 2 + 1) / d1, -2 * z₃ * (z₄ ^ 2 - 1) / d1]
  | 3 => ![0, 0, -2 * z₂ * z₃ * (z₄ ^ 2 + 1) * ((z₂ + 1) * z₃ ^ 2 + z₂ - 1) / d2,
      -2 * z₃ * (z₄ ^ 2 - 1) * ((z₂ + 1) * z₃ ^ 2 + z₂ - 1) / d2]
/-- Restricted `4 × 4` connection matrix `Ω₄^{(4×4)}` (`PN_expansion.tex:222-233`). -/
noncomputable def pnOmega4Sub {𝕜 : Type*} [Field 𝕜] (z₂ z₃ z₄ : 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  let d1 := (z₄ ^ 2 - 1) * (z₃ ^ 2 * z₄ ^ 2 - 1)
  let d2 := (z₄ ^ 2 - 1) ^ 2 * (z₃ ^ 2 * z₄ ^ 2 - 1)
  Matrix.of fun i ↦ match i with
  | 0 => 0 | 1 => 0
  | 2 => ![0, 0, 2 * z₂ * (z₃ ^ 2 + 1) * z₄ / d1, -2 * (z₃ ^ 2 - 1) * z₄ / d1]
  | 3 => ![0, 0, -2 * z₂ * (z₃ ^ 2 + 1) * z₄ * ((z₂ - 1) * z₄ ^ 2 + z₂ + 1) / d2,
      2 * (z₃ ^ 2 - 1) * z₄ * ((z₂ - 1) * z₄ ^ 2 + z₂ + 1) / d2]

private def embed2x2 (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => ![0, 0, a, b] | 3 => ![0, 0, c, d]
private lemma embed2x2_eq_iff (a b c d a' b' c' d' : ℝ) :
    embed2x2 a b c d = embed2x2 a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' :=
  ⟨fun h ↦ ⟨congr_fun (congr_fun h 2) 2, congr_fun (congr_fun h 2) 3, congr_fun (congr_fun h 3) 2,
    congr_fun (congr_fun h 3) 3⟩, by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
private lemma embed2x2_sub (a b c d a' b' c' d' : ℝ) :
    embed2x2 a b c d - embed2x2 a' b' c' d' = embed2x2 (a - a') (b - b') (c - c') (d - d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [embed2x2]
private lemma embed2x2_comm (a b c d e f g h : ℝ) :
    embed2x2 a b c d * embed2x2 e f g h - embed2x2 e f g h * embed2x2 a b c d =
      embed2x2 (b * g - f * c) (a * f + b * h - (e * b + f * d))
        (c * e + d * g - (g * a + h * c)) (c * f - g * b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [embed2x2, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring
private lemma omega2_comm_embed2x2 (z₂ z₃ z₄ a b c d : ℝ) :
    pnOmega2Sub z₂ z₃ z₄ * embed2x2 a b c d - embed2x2 a b c d * pnOmega2Sub z₂ z₃ z₄ =
      let q := 1 / z₂; let r := z₂ * (z₃ ^ 2 + 1) * (z₄ ^ 2 + 1) / ((z₃ ^ 2 - 1) * (z₄ ^ 2 - 1))
      let ps := -2 / z₂ - (-1 / z₂ + 2 / (z₃ ^ 2 - 1) + 1 / (1 - z₄) + 1 / (z₄ + 1))
      embed2x2 (q * c - b * r) (ps * b + q * (d - a)) (-ps * c + r * (a - d)) (r * b - c * q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pnOmega2Sub, embed2x2, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
private lemma deriv_matrix4 {f : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {D : Matrix (Fin 4) (Fin 4) ℝ}
    {x : ℝ} (h : ∀ i j, HasDerivAt (fun t ↦ f t i j) (D i j) x) : deriv f x = D := by
  change deriv (fun t ↦ show Fin 4 → Fin 4 → ℝ from f t) x = D
  rw [deriv_pi fun i ↦ differentiableAt_pi.mpr fun j ↦ (h i j).differentiableAt]
  ext i j; simp only [deriv_pi fun j ↦ (h i j).differentiableAt]; exact (h i j).deriv
private lemma deriv_embed2x2_diff {f22 f23 f32 f33 : ℝ → ℝ} {x : ℝ}
    (h22 : DifferentiableAt ℝ f22 x) (h23 : DifferentiableAt ℝ f23 x)
    (h32 : DifferentiableAt ℝ f32 x) (h33 : DifferentiableAt ℝ f33 x) :
    deriv (fun t ↦ embed2x2 (f22 t) (f23 t) (f32 t) (f33 t)) x =
      embed2x2 (deriv f22 x) (deriv f23 x) (deriv f32 x) (deriv f33 x) :=
  deriv_matrix4 fun i j ↦ by fin_cases i <;> fin_cases j <;>
    first | exact hasDerivAt_const x _ | exact h22.hasDerivAt | exact h23.hasDerivAt |
      exact h32.hasDerivAt | exact h33.hasDerivAt
private lemma deriv_omega2_row3_diff {a01 a10 a22 a23 x : ℝ} {f32 f33 : ℝ → ℝ}
    (h32 : DifferentiableAt ℝ f32 x) (h33 : DifferentiableAt ℝ f33 x) :
    deriv (fun t ↦ Matrix.of fun i : Fin 4 ↦ match i with
      | 0 => ![0, a01, 0, 0] | 1 => ![a10, 0, 0, 0]
      | 2 => ![0, 0, a22, a23] | 3 => ![0, 0, f32 t, f33 t]) x =
      embed2x2 0 0 (deriv f32 x) (deriv f33 x) :=
  deriv_matrix4 fun i j ↦ by fin_cases i <;> fin_cases j <;>
    first | exact hasDerivAt_const x _ | exact h32.hasDerivAt | exact h33.hasDerivAt
private lemma pnOmega3Sub_eq_embed2x2 (z₂ z₃ z₄ : ℝ) : pnOmega3Sub z₂ z₃ z₄ = embed2x2
    (-2 * z₂ * z₃ * (z₄ ^ 2 + 1) / ((z₃ ^ 2 - 1) * (z₃ ^ 2 * z₄ ^ 2 - 1)))
    (-2 * z₃ * (z₄ ^ 2 - 1) / ((z₃ ^ 2 - 1) * (z₃ ^ 2 * z₄ ^ 2 - 1)))
    (-2 * z₂ * z₃ * (z₄ ^ 2 + 1) * ((z₂ + 1) * z₃ ^ 2 + z₂ - 1) /
      ((z₃ ^ 2 - 1) ^ 2 * (z₃ ^ 2 * z₄ ^ 2 - 1))) (-2 * z₃ * (z₄ ^ 2 - 1) *
      ((z₂ + 1) * z₃ ^ 2 + z₂ - 1) / ((z₃ ^ 2 - 1) ^ 2 * (z₃ ^ 2 * z₄ ^ 2 - 1))) := rfl
private lemma pnOmega4Sub_eq_embed2x2 (z₂ z₃ z₄ : ℝ) : pnOmega4Sub z₂ z₃ z₄ = embed2x2
    (2 * z₂ * (z₃ ^ 2 + 1) * z₄ / ((z₄ ^ 2 - 1) * (z₃ ^ 2 * z₄ ^ 2 - 1)))
    (-2 * (z₃ ^ 2 - 1) * z₄ / ((z₄ ^ 2 - 1) * (z₃ ^ 2 * z₄ ^ 2 - 1)))
    (-2 * z₂ * (z₃ ^ 2 + 1) * z₄ * ((z₂ - 1) * z₄ ^ 2 + z₂ + 1) /
      ((z₄ ^ 2 - 1) ^ 2 * (z₃ ^ 2 * z₄ ^ 2 - 1))) (2 * (z₃ ^ 2 - 1) * z₄ *
      ((z₂ - 1) * z₄ ^ 2 + z₂ + 1) / ((z₄ ^ 2 - 1) ^ 2 * (z₃ ^ 2 * z₄ ^ 2 - 1))) := rfl

/-- Zero-curvature / Frobenius compatibility `∂_i Ω_j - ∂_j Ω_i = [Ω_i, Ω_j]` for all three pairs
`(2, 3)`, `(2, 4)`, `(3, 4)` of the `4 × 4` subsystem (`PN_expansion.tex:201-233`). -/
theorem pnOmega_zeroCurvature {z₂ z₃ z₄ : ℝ} (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ^ 2 ≠ 1)
    (hz₄ : z₄ ^ 2 ≠ 1) (hz₃₄ : z₃ ^ 2 * z₄ ^ 2 ≠ 1) :
    let d₂O₃ := deriv (fun t ↦ pnOmega3Sub t z₃ z₄) z₂
    let d₃O₂ := deriv (fun t ↦ pnOmega2Sub z₂ t z₄) z₃
    let d₂O₄ := deriv (fun t ↦ pnOmega4Sub t z₃ z₄) z₂
    let d₄O₂ := deriv (fun t ↦ pnOmega2Sub z₂ z₃ t) z₄
    let d₃O₄ := deriv (fun t ↦ pnOmega4Sub z₂ t z₄) z₃
    let d₄O₃ := deriv (fun t ↦ pnOmega3Sub z₂ z₃ t) z₄
    d₂O₃ - d₃O₂ = pnOmega2Sub z₂ z₃ z₄ * pnOmega3Sub z₂ z₃ z₄ -
        pnOmega3Sub z₂ z₃ z₄ * pnOmega2Sub z₂ z₃ z₄ ∧
      d₂O₄ - d₄O₂ = pnOmega2Sub z₂ z₃ z₄ * pnOmega4Sub z₂ z₃ z₄ -
        pnOmega4Sub z₂ z₃ z₄ * pnOmega2Sub z₂ z₃ z₄ ∧
      d₃O₄ - d₄O₃ = pnOmega3Sub z₂ z₃ z₄ * pnOmega4Sub z₂ z₃ z₄ -
        pnOmega4Sub z₂ z₃ z₄ * pnOmega3Sub z₂ z₃ z₄ := by
  have hd31 : z₃ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hz₃
  have hd41 : z₄ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hz₄
  have hd34 : z₃ ^ 2 * z₄ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hz₃₄
  have hz4m : 1 - z₄ ≠ 0 := fun h ↦ hz₄ (by nlinarith)
  have hz4p : z₄ + 1 ≠ 0 := fun h ↦ hz₄ (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · simp only [pnOmega3Sub_eq_embed2x2]; rw [omega2_comm_embed2x2]
    conv_lhs => arg 2; simp only [pnOmega2Sub]
    rw [deriv_embed2x2_diff ?_ ?_ ?_ ?_, deriv_omega2_row3_diff ?_ ?_,
      embed2x2_sub, embed2x2_eq_iff]
    · simp (disch := first | fun_prop (disch := simp [hd31, hd41, hd34]) |
          simp [hd31, hd41, hd34]) only [deriv_div_const, deriv_fun_div, deriv_fun_mul,
        deriv_fun_add, deriv_fun_sub, deriv_fun_pow, deriv_const', deriv_id'', deriv_const_mul_id]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hz₂, hd31, hd41, hd34, hz4m, hz4p]; ring)
    all_goals fun_prop (disch := simp [hd31, hd41])
  · simp only [pnOmega4Sub_eq_embed2x2]; rw [omega2_comm_embed2x2]
    conv_lhs => arg 2; simp only [pnOmega2Sub]
    rw [deriv_embed2x2_diff ?_ ?_ ?_ ?_, deriv_omega2_row3_diff ?_ ?_,
      embed2x2_sub, embed2x2_eq_iff]
    · simp (disch := first | fun_prop (disch := simp [hd31, hd41, hd34, hz4m, hz4p]) |
          simp [hd31, hd41, hd34, hz4m, hz4p]) only [deriv_div_const, deriv_fun_div, deriv_fun_mul,
        deriv_fun_add, deriv_fun_sub, deriv_fun_pow, deriv_const', deriv_id'', deriv_const_mul_id,
        deriv_const_sub_id]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hz₂, hd31, hd41, hd34, hz4m, hz4p]; ring)
    all_goals fun_prop (disch := simp [hd31, hd41])
  · simp only [pnOmega3Sub_eq_embed2x2, pnOmega4Sub_eq_embed2x2]
    rw [deriv_embed2x2_diff ?_ ?_ ?_ ?_, deriv_embed2x2_diff ?_ ?_ ?_ ?_,
      embed2x2_sub, embed2x2_comm, embed2x2_eq_iff]
    · simp (disch := first | fun_prop (disch := simp [hd31, hd41, hd34, mul_comm]) |
          simp [hd31, hd41, hd34, mul_comm]) only [deriv_fun_div, deriv_fun_mul, deriv_fun_add,
        deriv_fun_sub, deriv_fun_pow, deriv_const', deriv_id'']
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hd31, hd41, hd34]; ring)
    all_goals fun_prop (disch := simp [hd31, hd41, hd34])

/-- Leading `4`-vector solution `[-K₀(z₂)/(2π), z₂ K₁(z₂)/(2π), 0, 0]` (`L240-248`). -/
noncomputable def pnLeadingF0 (z₂ : ℝ) : Fin 4 → ℝ :=
  ![-Real.besselK 0 z₂ / (2 * Real.pi), z₂ * Real.besselK 1 z₂ / (2 * Real.pi), 0, 0]
/-- Full `6`-vector leading solution `F₀` (`PN_expansion.tex:240-248`). -/
noncomputable def pnLeadingF0Full (z₂ : ℝ) : Fin 6 → ℝ :=
  ![-Real.besselK 0 z₂ / (2 * Real.pi), z₂ * Real.besselK 1 z₂ / (2 * Real.pi), 0, 0, 0, 0]

/-- `pnLeadingF0` solves the `4 × 4` Pfaffian PDE system on `(0, ∞)` (`L201-248`). -/
theorem pnLeadingF0_solves_pde {z₂ : ℝ} (hz : 0 < z₂) (z₃ z₄ : ℝ) :
    HasDerivAt pnLeadingF0 (pnOmega2Sub z₂ z₃ z₄ *ᵥ pnLeadingF0 z₂) z₂ ∧
      pnOmega3Sub z₂ z₃ z₄ *ᵥ pnLeadingF0 z₂ = 0 ∧ pnOmega4Sub z₂ z₃ z₄ *ᵥ pnLeadingF0 z₂ = 0 := by
  refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_,
    by ext i; fin_cases i <;>
      simp [pnOmega3Sub, pnLeadingF0, Matrix.mulVec, dotProduct, Fin.sum_univ_four],
    by ext i; fin_cases i <;>
      simp [pnOmega4Sub, pnLeadingF0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]⟩
  fin_cases i
  · refine ((deriv_neg_besselK_zero hz).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [pnLeadingF0]; ring)).congr_deriv ?_
    simp [pnOmega2Sub, pnLeadingF0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    field_simp [hz.ne']
  · refine (((deriv_mul_besselK_one hz).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [pnLeadingF0]; ring)).congr_deriv ?_
    simp [pnOmega2Sub, pnLeadingF0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  all_goals simpa [pnOmega2Sub, pnLeadingF0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
    hasDerivAt_const z₂ (0 : ℝ)

/-- Boundary consistency at `z₂ = 1` (`appA_BoundarySoft.tex:83, 92, 108`). -/
theorem pnLeadingF0_boundary_one (b : EuclideanSpace ℝ (Fin 2)) (hb : ‖b‖ = 1) :
    pnLeadingF0 1 1 = 1 * deriv (fun t ↦ -(1 / (2 * Real.pi)) * Real.besselK 0 t) 1 ∧
      2 * ((2 * Real.pi : ℂ)⁻¹ ^ 2) * ∫ q : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-Complex.I * (⟪b, q⟫ : ℂ)) / ((‖q‖ ^ 2 + 1 : ℂ) ^ 2) =
        ((pnLeadingF0 1 1 : ℝ) : ℂ) := by
  have hne : b ≠ 0 := fun h0 ↦ by simp [h0] at hb
  refine ⟨by rw [mul_deriv_neg_besselK_zero one_pos]; simp [pnLeadingF0], ?_⟩
  rw [mul_assoc, fourier_2d_inv_sq_add_one_sq hne, hb]; push_cast; simp [pnLeadingF0]; ring

/-- Minimal Bessel transcendental basis `B = (1/(2π)) (K₀(z₂), K₁(z₂))^T` (`L260`). -/
noncomputable def pnBesselBasis (z₂ : ℝ) : Fin 2 → ℝ :=
  ![(2 * Real.pi)⁻¹ * Real.besselK 0 z₂, (2 * Real.pi)⁻¹ * Real.besselK 1 z₂]
/-- Rational leading-order coefficient matrix `F₀` (`PN_expansion.tex:264-267`). -/
def pnF0Mat {𝕜 : Type*} [Ring 𝕜] (z₂ : 𝕜) : Matrix (Fin 6) (Fin 2) 𝕜 :=
  Matrix.of fun i ↦ match i with | 0 => ![-1, 0] | 1 => ![0, z₂] | _ => 0
theorem pnLeadingF0Full_eq_mulVec (z₂ : ℝ) :
    pnLeadingF0Full z₂ = pnF0Mat z₂ *ᵥ pnBesselBasis z₂ := by
  ext i; fin_cases i <;>
    simp [pnLeadingF0Full, pnF0Mat, pnBesselBasis, Matrix.mulVec, dotProduct] <;> ring
/-- Leading-order `z₁⁻¹` cancellation: `G(z₁) M⁻¹ F₀ = M⁻¹ F₀` (`L115, L264, L275`). -/
theorem pnGaugeG_mul_pnBasisMInv_mul_pnF0Mat (z₁ z₂ : ℂ) :
    pnGaugeG z₁ * pnBasisMInv ℂ * pnF0Mat z₂ = pnBasisMInv ℂ * pnF0Mat z₂ := by
  rw [Matrix.mul_assoc]; ext i j; rw [pnGaugeG, Matrix.diagonal_mul]; split_ifs with hi
  · rw [one_mul]
  · fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) hi |
      simp [pnBasisMInv, pnF0Mat, Matrix.mul_apply, Fin.sum_univ_six]
/-- Waveform `z₁⁻²` form-factor extraction `C · J = z₁⁻² (W^{(0)} · B)` (`PN_expansion.tex:275`). -/
theorem pnWaveform_pole_factorization (C' : Fin 6 → ℂ) (z₁ : ℂ)
    (F : Matrix (Fin 6) (Fin 2) ℂ) (B : Fin 2 → ℂ) :
    let J := pnGaugeG z₁ *ᵥ (pnBasisMInv ℂ *ᵥ (F *ᵥ B))
    let C := (z₁⁻¹ ^ 2) • C'
    let W0 : Fin 2 → ℂ := C' ᵥ* (pnGaugeG z₁ * pnBasisMInv ℂ * F)
    C ⬝ᵥ J = z₁⁻¹ ^ 2 * (W0 ⬝ᵥ B) := by
  intro J C W0; dsimp only [J, C, W0]
  rw [smul_dotProduct, smul_eq_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec]

/-- Spin-weighted multipole radiative decomposition `W_{ℓm} = η^{ℓ-2} U_{ℓm} + η^{ℓ-1} V_{ℓm}`
(`PN_expansion.tex:304-306`). -/
def pnRadiativeMultipole (eta : ℂ) (l : ℕ) (U V : ℂ) : ℂ := eta ^ (l - 2) * U + eta ^ (l - 1) * V
theorem pnRadiativeMultipole_one (l : ℕ) (U V : ℂ) :
    pnRadiativeMultipole 1 l U V = U + V := by simp [pnRadiativeMultipole]

/-- Orthonormal mode-coefficient extraction (`eq:ortho`, `PN_expansion.tex:293-300`). -/
theorem multipole_mode_extraction {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (Y : ι → α → ℂ) (c : ι → ℂ)
    (hInt : ∀ i j, Integrable (fun x ↦ Y i x * star (Y j x)) μ)
    (hOrtho : ∀ i j, ∫ x, Y i x * star (Y j x) ∂μ = if i = j then 1 else 0)
    (k : ι) (hk : k ∈ s) : ∫ x, (∑ i ∈ s, c i * Y i x) * star (Y k x) ∂μ = c k := by
  rw [show (fun x ↦ (∑ i ∈ s, c i * Y i x) * star (Y k x)) =
      fun x ↦ ∑ i ∈ s, c i * (Y i x * star (Y k x)) by ext x; simp [Finset.sum_mul, mul_assoc],
    MeasureTheory.integral_finsetSum s fun i _ ↦ (hInt i k).const_mul (c i)]
  simp_rw [integral_const_mul, hOrtho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']; simp [hk]

/-- Algebraic Hermite reduction step (`L336`): given `B U + C U' = A`,
`A / U^{k+1} = (d/dz)(-C / (k U^k)) + (B + C' / k) / U^k`. -/
theorem hermite_reduction_pow_step {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (U A B C : Polynomial 𝕜) (hbez : B * U + C * Polynomial.derivative U = A)
    {k : ℕ} (hk : 1 ≤ k) {z : 𝕜} (hU : U.eval z ≠ 0) :
    A.eval z / U.eval z ^ (k + 1) =
      deriv (fun w ↦ -C.eval w / ((k : 𝕜) * U.eval w ^ k)) z +
        (B.eval z + (Polynomial.derivative C).eval z / (k : 𝕜)) / U.eval z ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hk0 : ((m + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hquot := (C.hasDerivAt z).neg.div (((U.hasDerivAt z).pow (m + 1)).const_mul
    ((m + 1 : ℕ) : 𝕜)) (mul_ne_zero hk0 (pow_ne_zero (m + 1) hU))
  rw [show deriv (fun w ↦ -C.eval w / (((m + 1 : ℕ) : 𝕜) * U.eval w ^ (m + 1))) z = _ from
      hquot.deriv, pow_succ (U.eval z) (m + 1), pow_succ (U.eval z) m, show A.eval z =
    B.eval z * U.eval z + C.eval z * (Polynomial.derivative U).eval z by
      simpa [Polynomial.eval_add, Polynomial.eval_mul] using congrArg (Polynomial.eval z) hbez.symm]
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.add_sub_cancel]
  field_simp [hU, hk0, pow_ne_zero m hU]; ring

/-- Complex Stokes / Cauchy-residue reduction (`L341-348`): `deriv F_rat` integrates to `0` around
`C(0, R)`, leaving `2π i ∑ Res` from simple poles inside `ball 0 R`. -/
theorem hermite_stokes_contour_residue {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hUo : IsOpen U)
    (hU : Metric.closedBall (0 : ℂ) R ⊆ U) (F_rat : ℂ → ℂ) (hF : DifferentiableOn ℂ F_rat U)
    {ι : Type*} (s : Finset ι) (p : ι → ℂ) (res : ι → ℂ)
    (hp : ∀ i ∈ s, p i ∈ Metric.ball (0 : ℂ) R) :
    (∮ z in C(0, R), deriv F_rat z + ∑ i ∈ s, res i / (z - p i)) =
      (2 * Real.pi * Complex.I) * ∑ i ∈ s, res i := by
  have hres_cont : ∀ i ∈ s, ContinuousOn (fun z ↦ res i / (z - p i)) (Metric.sphere 0 R) :=
    fun i hi ↦ continuousOn_const.div (continuous_id.continuousOn.sub continuousOn_const)
      fun z hz hsub ↦ (Metric.mem_ball.mp (hp i hi)).ne (by simpa [sub_eq_zero.mp hsub] using hz)
  rw [circleIntegral.integral_add ((hF.analyticOnNhd hUo).deriv.continuousOn.mono
        (Metric.sphere_subset_closedBall.trans hU) |>.circleIntegrable hR.le)
      ((continuousOn_finsetSum s hres_cont).circleIntegrable hR.le),
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR.le fun z hz ↦ (hF.differentiableAt
      (hUo.mem_nhds (hU (Metric.sphere_subset_closedBall hz)))).hasDerivAt.hasDerivWithinAt,
    zero_add, circleIntegral.integral_fun_sum fun i hi ↦ (hres_cont i hi).circleIntegrable hR.le,
    Finset.sum_congr rfl fun i hi ↦ by simpa [smul_eq_mul, div_eq_inv_mul] using
      (differentiableOn_const (res i)).circleIntegral_sub_inv_smul (hp i hi), ← Finset.mul_sum]
end LeadingSubsystemAndMultipoles
end
end Papers.arxiv_2510_26874
