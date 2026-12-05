module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Ghosh, Dambaru Bhatta, S. M.
   Mallikarjunaiah, "A finite element model for thermomechanical stress-strain fields in
   transversely isotropic strain-limiting materials", arXiv:2510.05704 (v1),
   https://arxiv.org/abs/2510.05704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05704.TransverseIsotropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Strain-Limiting Constitutive Law, Hyperelasticity, and Asymptotics

Formalizes Sections 3–4 of Ghosh, Bhatta, and Mallikarjunaiah (`arXiv:2510.05704v1`) over
`Sym2Mat` using standard Lean axioms:

- `strainResponse`, `stressInverse`, `thermalBulkCoeff`, `totalThermoStress`, `complementaryEnergy`:
  strain-limiting response, inverse stress, thermoelastic bulk coupling, total stress, and
  complementary energy potential.
- `norm_elasticitySqrt_strainResponse_lt`, `norm_strainResponse_lt`,
  `abs_symTrace_strainResponse_lt`, `forall_norm_strainResponse_le_inv_b_iff`: sharp strain bounds.
- `strictMono_strainResponse`, `lipschitz_strainResponse`: strict monotonicity and Lipschitzness.
- `stressInverse_strainResponse`, `strainResponse_stressInverse`, `hasFDerivAt_complementaryEnergy`:
  mutual invertibility and hyperelastic Fréchet derivative identity.
- `strainResponse_coercive_sharp`, `strainResponse_coercive_on_ball`,
  `tendsto_strainResponse_nhdsWithin_zero_b`, `tendsto_strainResponse_atTop_a`: coercivity & limits.
- `not_bounded_by_inv_b_of_lamMin_lt_one`, `not_bounded_by_inv_b_witness`,
  `not_quadratic_coercive_strainResponse`, `not_tendsto_atTop_a_compliance`: refutations.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05704

open Matrix Filter
open scoped InnerProductSpace Topology

/-! ### Constitutive Definitions and Basic Symmetries -/

/-- Nonlinear strain-limiting response $\mathcal{\widetilde{F}}(\boldsymbol{\sigma}) =
(1 + (b\|\mathbb{K}^{1/2}[\boldsymbol{\sigma}]\|)^a)^{-1/a}\mathbb{K}[\boldsymbol{\sigma}]$. -/
def strainResponse (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (σ : Sym2Mat) : Sym2Mat :=
  (1 + (b * ‖complianceSqrt μ lam γ m σ‖) ^ a) ^ (-(1 / a)) • complianceOp μ lam γ m σ

theorem strainResponse_def (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (σ : Sym2Mat) :
    strainResponse a b μ lam γ m σ =
      (1 + (b * ‖complianceSqrt μ lam γ m σ‖) ^ a) ^ (-(1 / a)) •
        complianceOp μ lam γ m σ := by rfl
@[simp] theorem strainResponse_zero (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) :
    strainResponse a b μ lam γ m 0 = 0 := by simp [strainResponse_def]
@[simp] theorem strainResponse_neg (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (σ : Sym2Mat) : strainResponse a b μ lam γ m (-σ) = -strainResponse a b μ lam γ m σ := by
  simp [strainResponse_def, map_neg, norm_neg, smul_neg]

/-- Inverted mechanical stress response $\boldsymbol{\sigma}(\boldsymbol{\epsilon}) =
(1 - (b\|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}]\|)^a)^{-1/a}\mathbb{E}[\boldsymbol{\epsilon}]$.
-/
def stressInverse (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (ε : Sym2Mat) : Sym2Mat :=
  (1 - (b * ‖elasticitySqrt μ lam γ m ε‖) ^ a) ^ (-(1 / a)) • elasticityOp μ lam γ m ε

theorem stressInverse_def (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (ε : Sym2Mat) :
    stressInverse a b μ lam γ m ε =
      (1 - (b * ‖elasticitySqrt μ lam γ m ε‖) ^ a) ^ (-(1 / a)) •
        elasticityOp μ lam γ m ε := by rfl
@[simp] theorem stressInverse_zero (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) :
    stressInverse a b μ lam γ m 0 = 0 := by simp [stressInverse_def]
@[simp] theorem stressInverse_neg (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (ε : Sym2Mat) : stressInverse a b μ lam γ m (-ε) = -stressInverse a b μ lam γ m ε := by
  simp [stressInverse_def, map_neg, norm_neg, smul_neg]

/-- Effective thermoelastic bulk coupling coefficient $\alpha = \alpha_T(3\lambda + 2\mu)$. -/
def thermalBulkCoeff (αT lam μ : ℝ) : ℝ := αT * (3 * lam + 2 * μ)
theorem thermalBulkCoeff_def (αT lam μ : ℝ) :
    thermalBulkCoeff αT lam μ = αT * (3 * lam + 2 * μ) := by rfl
@[simp] theorem thermalBulkCoeff_zero (lam μ : ℝ) : thermalBulkCoeff 0 lam μ = 0 := by
  simp [thermalBulkCoeff_def]

/-- Total thermoelastic stress $\boldsymbol{\sigma}_{\mathrm{Th}} =
\boldsymbol{\sigma}(\boldsymbol{\epsilon}) - \alpha\theta\mathbf{I}$. -/
def totalThermoStress (a b μ lam γ αT : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (ε : Sym2Mat) (θ : ℝ) : Sym2Mat :=
  stressInverse a b μ lam γ m ε - (thermalBulkCoeff αT lam μ * θ) • symEye

theorem totalThermoStress_def (a b μ lam γ αT : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (ε : Sym2Mat) (θ : ℝ) :
    totalThermoStress a b μ lam γ αT m ε θ =
      stressInverse a b μ lam γ m ε - (thermalBulkCoeff αT lam μ * θ) • symEye := by rfl
@[simp] theorem totalThermoStress_zero_temp (a b μ lam γ αT : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (ε : Sym2Mat) : totalThermoStress a b μ lam γ αT m ε 0 = stressInverse a b μ lam γ m ε := by
  simp [totalThermoStress_def]
@[simp] theorem totalThermoStress_zero_strain (a b μ lam γ αT : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ) : totalThermoStress a b μ lam γ αT m 0 θ = -(thermalBulkCoeff αT lam μ * θ) • symEye :=
  by simp [totalThermoStress_def]
@[simp] theorem totalThermoStress_neg (a b μ lam γ αT : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (ε : Sym2Mat) (θ : ℝ) :
    totalThermoStress a b μ lam γ αT m (-ε) (-θ) = -totalThermoStress a b μ lam γ αT m ε θ := by
  simp only [totalThermoStress_def, stressInverse_neg, mul_neg, neg_smul]; abel

/-- Complementary energy potential $W^*(\boldsymbol{\sigma}) =
\int_0^{\|\mathbb{K}^{1/2}[\boldsymbol{\sigma}]\|} t(1 + (bt)^a)^{-1/a}\,dt$. -/
def complementaryEnergy (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (σ : Sym2Mat) : ℝ :=
  ∫ t in (0 : ℝ)..‖complianceSqrt μ lam γ m σ‖, t / (1 + (b * t) ^ a) ^ (1 / a)

theorem complementaryEnergy_def (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (σ : Sym2Mat) :
    complementaryEnergy a b μ lam γ m σ =
      ∫ t in (0 : ℝ)..‖complianceSqrt μ lam γ m σ‖, t / (1 + (b * t) ^ a) ^ (1 / a) := by rfl
@[simp] theorem complementaryEnergy_zero (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) :
    complementaryEnergy a b μ lam γ m 0 = 0 := by simp [complementaryEnergy_def]
@[simp] theorem complementaryEnergy_neg (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2))
    (σ : Sym2Mat) : complementaryEnergy a b μ lam γ m (-σ) = complementaryEnergy a b μ lam γ m σ :=
  by simp [complementaryEnergy_def]

/-! ### Scalar and Radial Helpers on `Sym2Mat` -/

private def radialCoeff (a b r : ℝ) : ℝ := (1 + (b * r) ^ a) ^ (-(1 / a))
private def radialPhi (a b r : ℝ) : ℝ := r * radialCoeff a b r
private def radialStrain (a b : ℝ) (y : Sym2Mat) : Sym2Mat := radialCoeff a b ‖y‖ • y

private theorem radialCoeff_pos {a b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    0 < radialCoeff a b r := by
  dsimp only [radialCoeff]; exact Real.rpow_pos_of_pos (by positivity) _

private theorem radialCoeff_le_one {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    radialCoeff a b r ≤ 1 := by
  dsimp only [radialCoeff]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (Real.rpow_nonneg (mul_nonneg hb hr) a))
    (neg_nonpos.mpr (one_div_nonneg.mpr ha.le))
private theorem radialCoeff_antitone {a b r₁ r₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) : radialCoeff a b r₂ ≤ radialCoeff a b r₁ := by
  dsimp only [radialCoeff]
  have hpow := Real.rpow_le_rpow (mul_nonneg hb hr₁) (mul_le_mul_of_nonneg_left h hb) ha.le
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr : 1 + (b * r₁) ^ a ≤ _)
    (neg_nonpos.mpr (one_div_nonneg.mpr ha.le))
private theorem radialPhi_lt_inv_b {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    radialPhi a b r < 1 / b := by
  dsimp only [radialPhi, radialCoeff]; have hbr : 0 ≤ b * r := mul_nonneg hb.le hr
  have hlt : b * r < (1 + (b * r) ^ a) ^ (1 / a) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbr a) (lt_one_add ((b * r) ^ a))
      (one_div_pos.mpr ha)
    rwa [← Real.rpow_mul hbr, mul_one_div_cancel ha.ne', Real.rpow_one] at hpow
  have hden : 0 < (1 + (b * r) ^ a) ^ (1 / a) := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_lt_div_iff₀ hden hb]
  simpa [mul_comm, one_mul] using hlt
private theorem radialPhi_strictMono {a b r₁ r₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) : radialPhi a b r₁ < radialPhi a b r₂ := by
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁pos
  · simp only [radialPhi, zero_mul]; exact mul_pos h (radialCoeff_pos hb h.le)
  · have hr₂pos : 0 < r₂ := hr₁pos.trans h
    have hu : r₁ ^ a < r₂ ^ a := Real.rpow_lt_rpow hr₁pos.le h ha
    have hden₁ : 0 < 1 + (b * r₁) ^ a := by positivity
    have hden₂ : 0 < 1 + (b * r₂) ^ a := by positivity
    have hpow : r₁ ^ a / (1 + (b * r₁) ^ a) < r₂ ^ a / (1 + (b * r₂) ^ a) := by
      rw [div_lt_div_iff₀ hden₁ hden₂, Real.mul_rpow hb hr₁pos.le, Real.mul_rpow hb hr₂pos.le]
      nlinarith [Real.rpow_nonneg hb a]
    have hpow' := Real.rpow_lt_rpow (by positivity) hpow (one_div_pos.mpr ha)
    rw [Real.div_rpow (by positivity) hden₁.le, Real.div_rpow (by positivity) hden₂.le,
      ← Real.rpow_mul hr₁pos.le, ← Real.rpow_mul hr₂pos.le, mul_one_div_cancel ha.ne',
      Real.rpow_one, Real.rpow_one] at hpow'
    simpa [radialPhi, radialCoeff, Real.rpow_neg hden₁.le, Real.rpow_neg hden₂.le,
      div_eq_mul_inv] using hpow'
private theorem radialPhi_mono {a b r₁ r₂ : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) : radialPhi a b r₁ ≤ radialPhi a b r₂ :=
  h.eq_or_lt.elim (fun he ↦ he ▸ le_rfl) (fun hlt ↦ (radialPhi_strictMono ha hb hr₁ hlt).le)
private theorem strainResponse_eq_complianceSqrt_radialStrain (a b μ lam γ : ℝ)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (σ : Sym2Mat) : strainResponse a b μ lam γ m σ =
      complianceSqrt μ lam γ m (radialStrain a b (complianceSqrt μ lam γ m σ)) := by
  rw [strainResponse_def, radialStrain, map_smul, complianceSqrt_complianceSqrt hSPD hm]; rfl
private theorem elasticitySqrt_strainResponse (a b μ lam γ : ℝ)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (σ : Sym2Mat) : elasticitySqrt μ lam γ m (strainResponse a b μ lam γ m σ) =
      radialStrain a b (complianceSqrt μ lam γ m σ) := by
  rw [strainResponse_eq_complianceSqrt_radialStrain a b μ lam γ hSPD hm σ,
    elasticitySqrt_complianceSqrt hSPD hm]

/-! ### Sharp Strain-Limiting Bounds -/

/-- Sharp bound on the elasticity-weighted strain:
$\|\mathbb{E}^{1/2}[\mathcal{\widetilde{F}}(\boldsymbol{\sigma})]\| < 1/b$. -/
theorem norm_elasticitySqrt_strainResponse_lt {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (σ : Sym2Mat) :
    ‖elasticitySqrt μ lam γ m (strainResponse a b μ lam γ m σ)‖ < 1 / b := by
  rw [elasticitySqrt_strainResponse a b μ lam γ hSPD hm σ, radialStrain, norm_smul,
    Real.norm_of_nonneg (radialCoeff_pos hb.le (norm_nonneg _)).le, mul_comm]
  exact radialPhi_lt_inv_b ha hb (norm_nonneg _)

/-- Sharp norm bound
$\|\mathcal{\widetilde{F}}(\boldsymbol{\sigma})\| < (b\sqrt{\lambda_{\min}(\mathbb{E})})^{-1}$.
-/
theorem norm_strainResponse_lt {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (σ : Sym2Mat) :
    ‖strainResponse a b μ lam γ m σ‖ < (b * √(elasticityLamMin μ lam γ))⁻¹ := by
  have hsqrt_inv : 0 < (√(elasticityLamMin μ lam γ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (elasticityLamMin_pos hSPD))
  have h1 : ‖strainResponse a b μ lam γ m σ‖ ≤ (√(elasticityLamMin μ lam γ))⁻¹ *
      ‖elasticitySqrt μ lam γ m (strainResponse a b μ lam γ m σ)‖ := by
    conv_lhs => rw [← complianceSqrt_elasticitySqrt hSPD hm (strainResponse a b μ lam γ m σ)]
    exact norm_complianceSqrt_le hSPD hm _
  refine h1.trans_lt ((mul_lt_mul_of_pos_left
    (norm_elasticitySqrt_strainResponse_lt ha hb hSPD hm σ) hsqrt_inv).trans_eq ?_)
  rw [one_div, ← mul_inv, mul_comm b]

/-- Sharp trace bound
$|\mathrm{tr}(\mathcal{\widetilde{F}}(\boldsymbol{\sigma}))| <
\|\mathbb{K}^{1/2}[\mathbf{I}]\| / b$. -/
theorem abs_symTrace_strainResponse_lt {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (σ : Sym2Mat) :
    |symTrace (strainResponse a b μ lam γ m σ)| < ‖complianceSqrt μ lam γ m symEye‖ / b := by
  have hI_ne : complianceSqrt μ lam γ m symEye ≠ 0 := fun h0 ↦ by
    have hI0 : symEye = 0 := by simpa [h0] using (elasticitySqrt_complianceSqrt hSPD hm symEye).symm
    linarith [norm_symEye_sq, show ‖symEye‖ ^ 2 = 0 by rw [hI0]; simp]
  have htr : symTrace (strainResponse a b μ lam γ m σ) = ⟪complianceSqrt μ lam γ m symEye,
      elasticitySqrt μ lam γ m (strainResponse a b μ lam γ m σ)⟫_ℝ := by
    rw [← sym_inner_symEye_left]
    conv_lhs => rw [← elasticitySqrt_complianceSqrt hSPD hm symEye, elasticitySqrt_symm]
  rw [htr]
  refine ((abs_real_inner_le_norm _ _).trans_lt ?_).trans_eq (mul_one_div _ _)
  exact mul_lt_mul_of_pos_left (norm_elasticitySqrt_strainResponse_lt ha hb hSPD hm σ)
    (norm_pos_iff.mpr hI_ne)

private theorem norm_eq_one_of_sq {x : Sym2Mat} (hx : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp (by simpa using hx)

private theorem exists_unit_eigenvector_lamMin {μ lam γ : ℝ}
    {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    ∃ v : Sym2Mat, ‖v‖ = 1 ∧ elasticityOp μ lam γ m v = elasticityLamMin μ lam γ • v := by
  rw [elasticityLamMin_def]
  rcases le_or_gt (2 * μ) (elasticityEigMinus μ lam γ) with hmin | hmin
  · rw [min_eq_left hmin]
    refine ⟨tiBasis3 m, norm_eq_one_of_sq ?_, elasticityOp_tiBasis3 μ lam γ m⟩
    rw [← real_inner_self_eq_norm_sq, inner_tiBasis3_tiBasis3 hm]
  · rw [min_eq_right hmin.le]; set Δ := √((γ / 2) ^ 2 + lam ^ 2)
    have hΔsq : Δ ^ 2 = (γ / 2) ^ 2 + lam ^ 2 := Real.sq_sqrt (by positivity)
    have heig : ∀ w : Sym2Mat, ∀ c₁ c₂ : ℝ, w = c₁ • tiBasis1 m + c₂ • tiBasis2 m →
        elasticityOp μ lam γ m w = ((2 * μ + lam + γ) * c₁ + lam * c₂) • tiBasis1 m +
          (lam * c₁ + (2 * μ + lam) * c₂) • tiBasis2 m := fun w c₁ c₂ hw ↦ by
      rw [hw, map_add, map_smul, map_smul, elasticityOp_tiBasis1 μ lam γ hm,
        elasticityOp_tiBasis2 μ lam γ hm]; module
    have hnorm2 : ∀ c₁ c₂ : ℝ, ‖c₁ • tiBasis1 m + c₂ • tiBasis2 m‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
      intro c₁ c₂; rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_tiBasis1_tiBasis1 hm, inner_tiBasis2_tiBasis2 hm, inner_tiBasis1_tiBasis2,
        inner_tiBasis2_tiBasis1]; ring
    have mkEig : ∀ c₁ c₂ : ℝ, c₁ ^ 2 + c₂ ^ 2 ≠ 0 →
        (2 * μ + lam + γ) * c₁ + lam * c₂ = elasticityEigMinus μ lam γ * c₁ →
        lam * c₁ + (2 * μ + lam) * c₂ = elasticityEigMinus μ lam γ * c₂ →
        ∃ v : Sym2Mat, ‖v‖ = 1 ∧ elasticityOp μ lam γ m v = elasticityEigMinus μ lam γ • v := by
      intro c₁ c₂ hne h1 h2; let w : Sym2Mat := c₁ • tiBasis1 m + c₂ • tiBasis2 m
      have hw_ne : w ≠ 0 := fun hw0 ↦ hne <| by
        rw [← hnorm2 c₁ c₂]; change ‖w‖ ^ 2 = 0; rw [hw0]; simp
      have hEw : elasticityOp μ lam γ m w = elasticityEigMinus μ lam γ • w := by
        rw [heig w c₁ c₂ rfl, h1, h2]; module
      exact ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw_ne, by rw [map_smul, hEw, smul_comm]⟩
    by_cases h0 : lam = 0 ∧ γ = 0
    · refine ⟨tiBasis1 m, norm_eq_one_of_sq ?_, ?_⟩
      · rw [← real_inner_self_eq_norm_sq, inner_tiBasis1_tiBasis1 hm]
      · rw [elasticityOp_tiBasis1 μ lam γ hm, elasticityEigMinus_def, h0.1, h0.2]
        norm_num [Real.sqrt_zero]
    · rcases le_or_gt 0 γ with hγ | hγ
      · refine mkEig (-lam) (Δ + γ / 2) (fun hsq ↦ ?_) (by rw [elasticityEigMinus_def]; ring)
          (by rw [elasticityEigMinus_def]; linear_combination hΔsq)
        have hlam0 : lam = 0 := by nlinarith [sq_nonneg (-lam), sq_nonneg (Δ + γ / 2)]
        have hΔγ0 : Δ + γ / 2 = 0 := by nlinarith [sq_nonneg (-lam), sq_nonneg (Δ + γ / 2)]
        exact h0 ⟨hlam0, by linarith [Real.sqrt_nonneg ((γ / 2) ^ 2 + lam ^ 2)]⟩
      · refine mkEig (Δ - γ / 2) (-lam) (fun hsq ↦ ?_)
          (by rw [elasticityEigMinus_def]; linear_combination hΔsq)
          (by rw [elasticityEigMinus_def]; ring)
        have : 0 < Δ - γ / 2 := by linarith [Real.sqrt_nonneg ((γ / 2) ^ 2 + lam ^ 2)]
        nlinarith [sq_nonneg (Δ - γ / 2), sq_nonneg (-lam)]

/-- Exact characterization of the global $1/b$ strain bound:
$\forall \boldsymbol{\sigma},\ \|\mathcal{\widetilde{F}}(\boldsymbol{\sigma})\| \le 1/b
\iff 1 \le \lambda_{\min}(\mathbb{E})$. -/
theorem forall_norm_strainResponse_le_inv_b_iff {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    (∀ σ : Sym2Mat, ‖strainResponse a b μ lam γ m σ‖ ≤ 1 / b) ↔
      1 ≤ elasticityLamMin μ lam γ := by
  constructor
  · intro hbound; by_contra! hlt
    have hlmin_pos := elasticityLamMin_pos hSPD; set lmin := elasticityLamMin μ lam γ
    have hsqrt_pos : 0 < √lmin := Real.sqrt_pos.mpr hlmin_pos
    have hsqrt_lt : √lmin < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hlmin_pos.le hlt
    obtain ⟨v, hv_norm, hv_eig⟩ :=
      exists_unit_eigenvector_lamMin (μ := μ) (lam := lam) (γ := γ) hm
    have hKv : complianceOp μ lam γ m v = lmin⁻¹ • v := by
      have h1 := congrArg (complianceOp μ lam γ m) hv_eig
      rw [complianceOp_elasticityOp hSPD hm, map_smul] at h1
      have h2 := congrArg (fun x : Sym2Mat ↦ lmin⁻¹ • x) h1
      rw [smul_smul, inv_mul_cancel₀ hlmin_pos.ne', one_smul] at h2; exact h2.symm
    have hKsqrt_norm : ‖complianceSqrt μ lam γ m v‖ = (√lmin)⁻¹ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_complianceSqrt_sq hSPD hm, hKv, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, inv_pow,
        Real.sq_sqrt hlmin_pos.le]
    set θ : ℝ := (√lmin) ^ a
    have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hsqrt_pos a
    have hθ_lt : θ < 1 := Real.rpow_lt_one hsqrt_pos.le hsqrt_lt ha
    set u : ℝ := (1 - θ)⁻¹; have hu_pos : 0 < u := inv_pos.mpr (sub_pos.mpr hθ_lt)
    set s : ℝ := b⁻¹ * u ^ (1 / a); set t : ℝ := s * √lmin
    have ht_pos : 0 < t := by positivity
    let σ : Sym2Mat := t • v
    have hKsqrt_σ : ‖complianceSqrt μ lam γ m σ‖ = s := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, hKsqrt_norm, mul_assoc,
        mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
    have hbs : (b * s) ^ a = u := by
      have h : b * s = u ^ (1 / a) := by rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
      rw [h, ← Real.rpow_mul hu_pos.le, one_div_mul_cancel ha.ne', Real.rpow_one]
    have hfrac_gt : θ < u / (1 + u) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2 : u * (1 - θ) = 1 := inv_mul_cancel₀ (sub_pos.mpr hθ_lt).ne'; linarith
    have hpow_gt : √lmin < (u / (1 + u)) ^ (1 / a) := by
      have := Real.rpow_lt_rpow hθ_pos.le hfrac_gt (one_div_pos.mpr ha)
      rwa [← Real.rpow_mul hsqrt_pos.le, mul_one_div_cancel ha.ne', Real.rpow_one] at this
    have hnorm_σ : ‖strainResponse a b μ lam γ m σ‖ =
        (b * √lmin)⁻¹ * (u / (1 + u)) ^ (1 / a) := by
      rw [strainResponse_def, hKsqrt_σ, hbs, map_smul, hKv, smul_smul, smul_smul, norm_smul,
        hv_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      have ht_eq : t / lmin = s / √lmin := by
        rw [div_eq_div_iff hlmin_pos.ne' hsqrt_pos.ne']
        nlinarith [Real.mul_self_sqrt hlmin_pos.le]
      rw [Real.rpow_neg (by positivity), Real.div_rpow hu_pos.le (by positivity), mul_assoc,
        ← div_eq_mul_inv, ht_eq]; dsimp only [s]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have hgt : 1 / b < ‖strainResponse a b μ lam γ m σ‖ := by
      rw [hnorm_σ]
      refine (mul_lt_mul_of_pos_left hpow_gt (inv_pos.mpr (mul_pos hb hsqrt_pos))).trans_eq' ?_
      rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one]
    exact absurd (hbound σ) (not_le_of_gt hgt)
  · intro hlmin σ
    have h1 : (b * √(elasticityLamMin μ lam γ))⁻¹ ≤ 1 / b := by
      rw [one_div, inv_le_inv₀ (mul_pos hb (Real.sqrt_pos.mpr (elasticityLamMin_pos hSPD))) hb]
      exact le_mul_of_one_le_right hb.le (Real.one_le_sqrt.mpr hlmin)
    exact (norm_strainResponse_lt ha hb hSPD hm σ).le.trans h1

/-! ### Strict Monotonicity and Global Lipschitz Continuity -/

private theorem inner_radialStrain_sub_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {y₁ y₂ : Sym2Mat} (hy : y₁ ≠ y₂) :
    0 < ⟪radialStrain a b y₁ - radialStrain a b y₂, y₁ - y₂⟫_ℝ := by
  set r₁ := ‖y₁‖; set r₂ := ‖y₂‖; set c₁ := radialCoeff a b r₁; set c₂ := radialCoeff a b r₂
  have hc₁ := radialCoeff_pos (a := a) hb.le (norm_nonneg y₁)
  have hc₂ := radialCoeff_pos (a := a) hb.le (norm_nonneg y₂)
  have hcs : ⟪y₁, y₂⟫_ℝ ≤ r₁ * r₂ := real_inner_le_norm y₁ y₂
  have hid : ⟪radialStrain a b y₁ - radialStrain a b y₂, y₁ - y₂⟫_ℝ =
      (radialPhi a b r₁ - radialPhi a b r₂) * (r₁ - r₂) + (c₁ + c₂) * (r₁ * r₂ - ⟪y₁, y₂⟫_ℝ) := by
    simp only [radialStrain, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, radialPhi]
    rw [real_inner_comm y₂ y₁]; dsimp only [c₁, c₂, r₁, r₂]; ring
  have hterm1 : 0 ≤ (radialPhi a b r₁ - radialPhi a b r₂) * (r₁ - r₂) := by
    rcases le_total r₁ r₂ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (radialPhi_mono ha hb.le (norm_nonneg _) h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (radialPhi_mono ha hb.le (norm_nonneg _) h))
        (sub_nonneg.mpr h)
  rw [hid]
  rcases eq_or_lt_of_le hcs with hcs_eq | hcs_lt
  · have hr_ne : r₁ ≠ r₂ := fun hr_eq ↦ by
      have hnorm0 : ‖y₁ - y₂‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real]; change r₁ ^ 2 - 2 * ⟪y₁, y₂⟫_ℝ + r₂ ^ 2 = 0
        rw [hcs_eq, ← hr_eq]; ring
      exact hy (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)))
    have hpos1 : 0 < (radialPhi a b r₁ - radialPhi a b r₂) * (r₁ - r₂) := by
      rcases lt_or_gt_of_ne hr_ne with h | h
      · exact mul_pos_of_neg_of_neg
          (sub_neg.mpr (radialPhi_strictMono ha hb.le (norm_nonneg _) h)) (sub_neg.mpr h)
      · exact mul_pos
          (sub_pos.mpr (radialPhi_strictMono ha hb.le (norm_nonneg _) h)) (sub_pos.mpr h)
    linarith [mul_nonneg (add_pos hc₁ hc₂).le (sub_nonneg.mpr hcs)]
  · exact add_pos_of_nonneg_of_pos hterm1 (mul_pos (add_pos hc₁ hc₂) (sub_pos.mpr hcs_lt))

/-- Strict monotonicity of $\mathcal{\widetilde{F}}$ for all
$\boldsymbol{\sigma}_1 \ne \boldsymbol{\sigma}_2$. -/
theorem strictMono_strainResponse {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {σ₁ σ₂ : Sym2Mat} (hne : σ₁ ≠ σ₂) :
    0 < ⟪strainResponse a b μ lam γ m σ₁ - strainResponse a b μ lam γ m σ₂, σ₁ - σ₂⟫_ℝ := by
  have hy_ne : complianceSqrt μ lam γ m σ₁ ≠ complianceSqrt μ lam γ m σ₂ := fun heq ↦ hne <| by
    calc σ₁ = elasticitySqrt μ lam γ m (complianceSqrt μ lam γ m σ₁) :=
          (elasticitySqrt_complianceSqrt hSPD hm σ₁).symm
      _ = elasticitySqrt μ lam γ m (complianceSqrt μ lam γ m σ₂) := by rw [heq]
      _ = σ₂ := elasticitySqrt_complianceSqrt hSPD hm σ₂
  rw [strainResponse_eq_complianceSqrt_radialStrain a b μ lam γ hSPD hm σ₁,
    strainResponse_eq_complianceSqrt_radialStrain a b μ lam γ hSPD hm σ₂,
    ← map_sub, complianceSqrt_symm, map_sub]
  exact inner_radialStrain_sub_pos ha hb hy_ne

private theorem norm_radialStrain_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (y₁ y₂ : Sym2Mat) : ‖radialStrain a b y₁ - radialStrain a b y₂‖ ≤ ‖y₁ - y₂‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  set r₁ := ‖y₁‖; set r₂ := ‖y₂‖; set c₁ := radialCoeff a b r₁; set c₂ := radialCoeff a b r₂
  have hc₁ := radialCoeff_pos (a := a) hb.le (norm_nonneg y₁)
  have hc₂ := radialCoeff_pos (a := a) hb.le (norm_nonneg y₂)
  have hc₁1 := radialCoeff_le_one ha hb.le (norm_nonneg y₁)
  have hc₂1 := radialCoeff_le_one ha hb.le (norm_nonneg y₂)
  have hid : ‖radialStrain a b y₁ - radialStrain a b y₂‖ ^ 2 =
      c₁ * c₂ * ‖y₁ - y₂‖ ^ 2 + (c₁ - c₂) * (c₁ * r₁ ^ 2 - c₂ * r₂ ^ 2) := by
    rw [radialStrain, radialStrain, norm_sub_sq_real, norm_sub_sq_real]
    simp only [norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg hc₁.le, Real.norm_of_nonneg hc₂.le]
    dsimp only [c₁, c₂, r₁, r₂]; ring
  have hcross : (c₁ - c₂) * (c₁ * r₁ ^ 2 - c₂ * r₂ ^ 2) ≤ 0 := by
    have hcr_mono : ∀ {u v : Sym2Mat}, ‖u‖ ≤ ‖v‖ →
        radialCoeff a b ‖u‖ * ‖u‖ ^ 2 ≤ radialCoeff a b ‖v‖ * ‖v‖ ^ 2 := fun huv ↦ by
      simpa [radialPhi, sq, mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul huv (radialPhi_mono ha hb.le (norm_nonneg _) huv)
          (mul_nonneg (norm_nonneg _) (radialCoeff_pos hb.le (norm_nonneg _)).le) (norm_nonneg _)
    rcases le_total r₁ r₂ with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (radialCoeff_antitone ha hb.le (norm_nonneg _) h))
        (sub_nonpos.mpr (hcr_mono h))
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (radialCoeff_antitone ha hb.le (norm_nonneg _) h))
        (sub_nonneg.mpr (hcr_mono h))
  have hc12 : c₁ * c₂ * ‖y₁ - y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
    have : c₁ * c₂ ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖y₁ - y₂‖]
  linarith

/-- Global Lipschitz continuity of $\mathcal{\widetilde{F}}$ with Lipschitz constant
$\lambda_{\min}(\mathbb{E})^{-1}$. -/
theorem lipschitz_strainResponse {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (σ₁ σ₂ : Sym2Mat) :
    ‖strainResponse a b μ lam γ m σ₁ - strainResponse a b μ lam γ m σ₂‖ ≤
      (elasticityLamMin μ lam γ)⁻¹ * ‖σ₁ - σ₂‖ := by
  have hlmin := elasticityLamMin_pos hSPD
  rw [strainResponse_eq_complianceSqrt_radialStrain a b μ lam γ hSPD hm σ₁,
    strainResponse_eq_complianceSqrt_radialStrain a b μ lam γ hSPD hm σ₂, ← map_sub]
  have h1 := norm_complianceSqrt_le hSPD hm
    (radialStrain a b (complianceSqrt μ lam γ m σ₁) -
      radialStrain a b (complianceSqrt μ lam γ m σ₂))
  have h2 := norm_radialStrain_sub_le ha hb
    (complianceSqrt μ lam γ m σ₁) (complianceSqrt μ lam γ m σ₂)
  have h3 := norm_complianceSqrt_le hSPD hm (σ₁ - σ₂); rw [map_sub] at h3
  refine (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))).trans_eq ?_
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hlmin.le]

/-! ### Mutual Invertibility of `strainResponse` and `stressInverse` -/

/-- Exact left inverse identity $\boldsymbol{\sigma}(\mathcal{\widetilde{F}}(\boldsymbol{\sigma}))
= \boldsymbol{\sigma}$ for all $\boldsymbol{\sigma} \in \mathrm{Sym}(\mathbb{R}^{2\times 2})$. -/
theorem stressInverse_strainResponse {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (σ : Sym2Mat) : stressInverse a b μ lam γ m (strainResponse a b μ lam γ m σ) = σ := by
  set y := complianceSqrt μ lam γ m σ; set r := ‖y‖; set u := (b * r) ^ a
  have hr : 0 ≤ r := norm_nonneg y
  have h1u : 0 < 1 + u := by have : 0 ≤ u := Real.rpow_nonneg (mul_nonneg hb.le hr) a; positivity
  have hc_pos : 0 < (1 + u) ^ (-(1 / a)) := Real.rpow_pos_of_pos h1u _
  have hEsqrt : elasticitySqrt μ lam γ m (strainResponse a b μ lam γ m σ) =
      (1 + u) ^ (-(1 / a)) • y := by
    rw [elasticitySqrt_strainResponse a b μ lam γ hSPD hm σ, radialStrain, radialCoeff]
  have hnorm : (b * ‖elasticitySqrt μ lam γ m (strainResponse a b μ lam γ m σ)‖) ^ a =
      u / (1 + u) := by
    rw [hEsqrt, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_left_comm,
      Real.mul_rpow hc_pos.le (mul_nonneg hb.le hr), ← Real.rpow_mul h1u.le,
      neg_mul, one_div_mul_cancel ha.ne', Real.rpow_neg_one, inv_mul_eq_div]
  rw [stressInverse_def, hnorm, show 1 - u / (1 + u) = (1 + u)⁻¹ by field_simp [h1u.ne']; ring,
    strainResponse_def, map_smul, elasticityOp_complianceOp hSPD hm, smul_smul,
    ← Real.rpow_neg_one, ← Real.rpow_mul h1u.le, neg_one_mul, neg_neg, ← Real.rpow_add h1u,
    add_neg_cancel, Real.rpow_zero, one_smul]

/-- Exact right inverse identity
$\mathcal{\widetilde{F}}(\boldsymbol{\sigma}(\boldsymbol{\epsilon})) = \boldsymbol{\epsilon}$
whenever $b\|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}]\| < 1$. -/
theorem strainResponse_stressInverse {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {ε : Sym2Mat} (hlt : b * ‖elasticitySqrt μ lam γ m ε‖ < 1) :
    strainResponse a b μ lam γ m (stressInverse a b μ lam γ m ε) = ε := by
  set z := elasticitySqrt μ lam γ m ε; set r := ‖z‖; set v := (b * r) ^ a
  have hr : 0 ≤ r := norm_nonneg z
  have h1v : 0 < 1 - v := sub_pos.mpr (Real.rpow_lt_one (mul_nonneg hb.le hr) hlt ha)
  have hc_pos : 0 < (1 - v) ^ (-(1 / a)) := Real.rpow_pos_of_pos h1v _
  have hKsqrt : complianceSqrt μ lam γ m (stressInverse a b μ lam γ m ε) =
      (1 - v) ^ (-(1 / a)) • z := by
    rw [stressInverse_def, map_smul, ← elasticitySqrt_elasticitySqrt hSPD hm ε,
      complianceSqrt_elasticitySqrt hSPD hm]
  have hnorm : (b * ‖complianceSqrt μ lam γ m (stressInverse a b μ lam γ m ε)‖) ^ a =
      v / (1 - v) := by
    rw [hKsqrt, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_left_comm,
      Real.mul_rpow hc_pos.le (mul_nonneg hb.le hr), ← Real.rpow_mul h1v.le,
      neg_mul, one_div_mul_cancel ha.ne', Real.rpow_neg_one, inv_mul_eq_div]
  rw [strainResponse_def, hnorm, show 1 + v / (1 - v) = (1 - v)⁻¹ by field_simp [h1v.ne']; ring,
    stressInverse_def, map_smul, complianceOp_elasticityOp hSPD hm, smul_smul,
    ← Real.rpow_neg_one, ← Real.rpow_mul h1v.le, neg_one_mul, neg_neg, ← Real.rpow_add h1v,
    add_neg_cancel, Real.rpow_zero, one_smul]

/-! ### Hyperelastic Complementary Energy Potential -/

private theorem continuousAt_integrand {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ContinuousAt (fun s : ℝ ↦ s / (1 + (b * s) ^ a) ^ (1 / a)) t := by
  have h1pos : 0 < 1 + (b * t) ^ a :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (mul_nonneg hb ht) a)
  have hbr : ContinuousAt (fun s : ℝ ↦ (b * s) ^ a) t :=
    ((continuousAt_const (y := b)).mul continuousAt_id).rpow continuousAt_const (Or.inr ha)
  exact continuousAt_id.div
    ((continuousAt_const.add hbr).rpow continuousAt_const (Or.inl h1pos.ne'))
    (Real.rpow_pos_of_pos h1pos _).ne'

private theorem continuousOn_integrand {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {r : ℝ} (hr : 0 ≤ r) :
    ContinuousOn (fun t : ℝ ↦ t / (1 + (b * t) ^ a) ^ (1 / a)) (Set.uIcc 0 r) := by
  rw [Set.uIcc_of_le hr]
  exact fun _ ht ↦ (continuousAt_integrand ha hb ht.1).continuousWithinAt

/-- Complementary energy $W^*(\boldsymbol{\sigma})$ is nonnegative. -/
theorem complementaryEnergy_nonneg {a b μ lam γ : ℝ} (hb : 0 ≤ b)
    (m : EuclideanSpace ℝ (Fin 2)) (σ : Sym2Mat) :
    0 ≤ complementaryEnergy a b μ lam γ m σ := by
  rw [complementaryEnergy_def]
  refine intervalIntegral.integral_nonneg (norm_nonneg (complianceSqrt μ lam γ m σ)) fun t ht ↦ ?_
  have : 0 ≤ t := ht.1; positivity

/-- Hyperelasticity: the Fréchet derivative of $W^*$ at every $\boldsymbol{\sigma}$ is
$\boldsymbol{h} \mapsto
\langle \mathcal{\widetilde{F}}(\boldsymbol{\sigma}), \boldsymbol{h} \rangle$. -/
theorem hasFDerivAt_complementaryEnergy {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (σ : Sym2Mat) :
    HasFDerivAt (complementaryEnergy a b μ lam γ m)
      (innerSL ℝ (strainResponse a b μ lam γ m σ)) σ := by
  let g : ℝ → ℝ := fun t ↦ t / (1 + (b * t) ^ a) ^ (1 / a)
  change HasFDerivAt (fun x ↦ ∫ t in (0 : ℝ)..‖complianceSqrt μ lam γ m x‖, g t) _ σ
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp only [strainResponse_zero, map_zero]; rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, map_zero, norm_zero, intervalIntegral.integral_same, zero_apply, sub_zero]
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hlmin := elasticityLamMin_pos hSPD
    let M : ℝ := (elasticityLamMin μ lam γ)⁻¹ / 2; have hM_pos : 0 < M := by positivity
    rw [Metric.eventually_nhds_iff]; refine ⟨c / M, div_pos hc hM_pos, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    have hg_int : IntervalIntegrable g MeasureTheory.volume 0 ‖complianceSqrt μ lam γ m h‖ :=
      (continuousOn_integrand ha hb.le (norm_nonneg _)).intervalIntegrable
    have hid_int : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0
        ‖complianceSqrt μ lam γ m h‖ := continuous_id.intervalIntegrable _ _
    have hle_int : ∫ t in (0 : ℝ)..‖complianceSqrt μ lam γ m h‖, g t ≤
        ∫ t in (0 : ℝ)..‖complianceSqrt μ lam γ m h‖, t := by
      refine intervalIntegral.integral_mono_on (norm_nonneg _) hg_int hid_int fun t ht ↦ ?_
      exact div_le_self ht.1 (Real.one_le_rpow
        (le_add_of_nonneg_right (Real.rpow_nonneg (mul_nonneg hb.le ht.1) a)) (by positivity))
    have hint_t : ∫ t in (0 : ℝ)..‖complianceSqrt μ lam γ m h‖, t =
        ‖complianceSqrt μ lam γ m h‖ ^ 2 / 2 := by
      have h2 : ∫ t in (0 : ℝ)..‖complianceSqrt μ lam γ m h‖, (2 : ℝ) * t =
          ‖complianceSqrt μ lam γ m h‖ ^ 2 := by
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) ‖complianceSqrt μ lam γ m h‖,
            HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℝ) * x) x := fun x _ ↦ by
          simpa using hasDerivAt_pow 2 x
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hid_int.const_mul 2)]; ring
      rw [intervalIntegral.integral_const_mul] at h2; linarith
    have hW_nn : 0 ≤ ∫ t in (0 : ℝ)..‖complianceSqrt μ lam γ m h‖, g t := by
      dsimp [g]; rw [← complementaryEnergy_def]; exact complementaryEnergy_nonneg hb.le m h
    have hK_sq : ‖complianceSqrt μ lam γ m h‖ ^ 2 ≤ (elasticityLamMin μ lam γ)⁻¹ * ‖h‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_complianceSqrt_le hSPD hm h) 2
      rwa [mul_pow, inv_pow, Real.sq_sqrt hlmin.le] at hsq
    rw [Real.norm_of_nonneg hW_nn]
    have hMh : M * ‖h‖ ≤ c := (le_div_iff₀' hM_pos).mp hh.le
    nlinarith [hle_int.trans_eq hint_t, norm_nonneg h, show M * ‖h‖ ^ 2 =
      (elasticityLamMin μ lam γ)⁻¹ * ‖h‖ ^ 2 / 2 from by dsimp [M]; ring]
  · set y := complianceSqrt μ lam γ m σ
    have hy_ne : y ≠ 0 := fun hy0 ↦
      hσ (by simpa [y, hy0] using (elasticitySqrt_complianceSqrt hSPD hm σ).symm)
    have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    have hg_cont : ∀ t ∈ Set.Ioi (0 : ℝ), ContinuousAt g t :=
      fun _ ht ↦ continuousAt_integrand ha hb.le ht.le
    have hψ_deriv : HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t) (g ‖y‖) ‖y‖ :=
      intervalIntegral.integral_hasDerivAt_right
        ((continuousOn_integrand ha hb.le hr_pos.le).intervalIntegrable)
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hg_cont ‖y‖ hr_pos)
        (hg_cont ‖y‖ hr_pos)
    have hnorm_deriv : HasFDerivAt (fun x : Sym2Mat ↦ ‖complianceSqrt μ lam γ m x‖)
        ((‖y‖⁻¹ • innerSL ℝ y).comp (complianceSqrtCLM μ lam γ m)) σ := by
      have h1 : HasFDerivAt (norm : Sym2Mat → ℝ) (‖y‖⁻¹ • innerSL ℝ y)
          (complianceSqrtCLM μ lam γ m σ) := by
        rw [complianceSqrtCLM_apply]; exact TauCeti.hasFDerivAt_norm_of_ne hy_ne
      simpa only [Function.comp_def, complianceSqrtCLM_apply] using
        h1.comp σ (complianceSqrtCLM μ lam γ m).hasFDerivAt
    refine (hψ_deriv.comp_hasFDerivAt σ hnorm_deriv).congr_fderiv ?_
    ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, complianceSqrtCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm (complianceSqrt μ lam γ m h) y, ← complianceSqrt_symm,
      complianceSqrt_complianceSqrt hSPD hm, strainResponse_def, real_inner_smul_left,
      complianceOp_symm, real_inner_comm h _]
    have hr_ne : ‖complianceSqrt μ lam γ m σ‖ ≠ 0 := hr_pos.ne'
    dsimp [g, y]; rw [Real.rpow_neg (by positivity)]; field_simp [hr_ne]

/-! ### Sharp Linear-Growth Coercivity and Asymptotic Limits -/

/-- Sharp coercivity lower bound with linear growth at large stresses:
$\lambda_{\max}(\mathbb{E})^{-1}\|\boldsymbol{\sigma}\|^2
(1 + (b\lambda_{\min}(\mathbb{E})^{-1/2}\|\boldsymbol{\sigma}\|)^a)^{-1/a}
\le \langle \mathcal{\widetilde{F}}(\boldsymbol{\sigma}), \boldsymbol{\sigma} \rangle$. -/
theorem strainResponse_coercive_sharp {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (σ : Sym2Mat) : (elasticityLamMax μ lam γ)⁻¹ * ‖σ‖ ^ 2 /
      (1 + (b * (√(elasticityLamMin μ lam γ))⁻¹ * ‖σ‖) ^ a) ^ (1 / a) ≤
        ⟪strainResponse a b μ lam γ m σ, σ⟫_ℝ := by
  have hlmax := elasticityLamMax_pos hSPD
  rw [strainResponse_def, real_inner_smul_left, ← norm_complianceSqrt_sq hSPD hm,
    Real.rpow_neg (by positivity), mul_comm ((1 + _) ^ _)⁻¹, ← div_eq_mul_inv]
  have hnum : (elasticityLamMax μ lam γ)⁻¹ * ‖σ‖ ^ 2 ≤ ‖complianceSqrt μ lam γ m σ‖ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) (le_norm_complianceSqrt hSPD hm σ) 2
    rwa [mul_pow, inv_pow, Real.sq_sqrt hlmax.le] at h
  have hden : (1 + (b * ‖complianceSqrt μ lam γ m σ‖) ^ a) ^ (1 / a) ≤
      (1 + (b * (√(elasticityLamMin μ lam γ))⁻¹ * ‖σ‖) ^ a) ^ (1 / a) := by
    have hK : b * ‖complianceSqrt μ lam γ m σ‖ ≤ b * (√(elasticityLamMin μ lam γ))⁻¹ * ‖σ‖ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_complianceSqrt_le hSPD hm σ) hb.le
    have := Real.rpow_le_rpow (by positivity) hK ha.le
    exact Real.rpow_le_rpow (by positivity) (by gcongr) (one_div_pos.mpr ha).le
  exact div_le_div₀ (sq_nonneg _) hnum (Real.rpow_pos_of_pos (by positivity) _) hden

/-- Local quadratic coercivity on every bounded ball $\{\|\boldsymbol{\sigma}\| \le R\}$. -/
theorem strainResponse_coercive_on_ball {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (R : ℝ) (hR : 0 ≤ R) : ∃ c : ℝ, 0 < c ∧ ∀ σ : Sym2Mat, ‖σ‖ ≤ R →
      c * ‖σ‖ ^ 2 ≤ ⟪strainResponse a b μ lam γ m σ, σ⟫_ℝ := by
  have hlmax := elasticityLamMax_pos hSPD; have hlmin := elasticityLamMin_pos hSPD
  let D : ℝ := (1 + (b * (√(elasticityLamMin μ lam γ))⁻¹ * R) ^ a) ^ (1 / a)
  have hDpos : 0 < D := Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg
      (mul_nonneg (by positivity) hR) a)) _
  refine ⟨(elasticityLamMax μ lam γ)⁻¹ / D, div_pos (inv_pos.mpr hlmax) hDpos, fun σ hσ ↦ ?_⟩
  have hden : (1 + (b * (√(elasticityLamMin μ lam γ))⁻¹ * ‖σ‖) ^ a) ^ (1 / a) ≤ D := by
    have := Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hσ (by positivity)) ha.le
    exact Real.rpow_le_rpow (by positivity) (by gcongr) (one_div_pos.mpr ha).le
  rw [show ((elasticityLamMax μ lam γ)⁻¹ / D) * ‖σ‖ ^ 2 =
    (elasticityLamMax μ lam γ)⁻¹ * ‖σ‖ ^ 2 / D by ring]
  exact (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    hden).trans (strainResponse_coercive_sharp ha hb hSPD hm σ)

/-- Linear-elastic limit as $b \to 0^+$:
$\mathcal{\widetilde{F}}_{a,b}(\boldsymbol{\sigma}) \to \mathbb{K}[\boldsymbol{\sigma}]$. -/
theorem tendsto_strainResponse_nhdsWithin_zero_b {a : ℝ} (ha : 0 < a)
    (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (σ : Sym2Mat) :
    Tendsto (fun b ↦ strainResponse a b μ lam γ m σ) (𝓝[>] 0)
      (𝓝 (complianceOp μ lam γ m σ)) := by
  have hbr : Tendsto (fun b : ℝ ↦ b * ‖complianceSqrt μ lam γ m σ‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).mul_const ‖complianceSqrt μ lam γ m σ‖
  have hadd : Tendsto (fun b : ℝ ↦ 1 + (b * ‖complianceSqrt μ lam γ m σ‖) ^ a) (𝓝[>] 0) (𝓝 1) := by
    have hpow : Tendsto (fun b : ℝ ↦ (b * ‖complianceSqrt μ lam γ m σ‖) ^ a) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow ha.ne'] using
        (continuousAt_id.rpow continuousAt_const (Or.inr ha)).tendsto.comp hbr
    simpa using tendsto_const_nhds.add hpow
  have hcoeff : Tendsto (fun b : ℝ ↦
      (1 + (b * ‖complianceSqrt μ lam γ m σ‖) ^ a) ^ (-(1 / a))) (𝓝[>] 0) (𝓝 1) := by
    have h := (continuousAt_id (x := (1 : ℝ))).rpow
      (continuousAt_const (y := -(1 / a))) (Or.inl one_ne_zero)
    simpa [Function.comp_def] using h.tendsto.comp hadd
  simpa [strainResponse_def] using hcoeff.smul_const (complianceOp μ lam γ m σ)

/-- Exact piecewise limit as $a \to \infty$:
$\mathcal{\widetilde{F}}_{a,b}(\boldsymbol{\sigma})$ tends to $\mathbb{K}[\boldsymbol{\sigma}]$ when
$b\|\mathbb{K}^{1/2}[\boldsymbol{\sigma}]\| \le 1$, and to
$(b\|\mathbb{K}^{1/2}[\boldsymbol{\sigma}]\|)^{-1}\mathbb{K}[\boldsymbol{\sigma}]$ otherwise. -/
theorem tendsto_strainResponse_atTop_a {b : ℝ} (hb : 0 < b)
    (μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (σ : Sym2Mat) :
    Tendsto (fun a ↦ strainResponse a b μ lam γ m σ) atTop
      (𝓝 (if b * ‖complianceSqrt μ lam γ m σ‖ ≤ 1 then complianceOp μ lam γ m σ
        else (b * ‖complianceSqrt μ lam γ m σ‖)⁻¹ • complianceOp μ lam γ m σ)) := by
  set x := b * ‖complianceSqrt μ lam γ m σ‖; have hx : 0 ≤ x := mul_nonneg hb.le (norm_nonneg _)
  have hneg_inv : Tendsto (fun a : ℝ ↦ -(1 / a)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).neg
  split_ifs with hle
  · have hcoeff : Tendsto (fun a : ℝ ↦ (1 + x ^ a) ^ (-(1 / a))) atTop (𝓝 1) := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hxa : Tendsto (fun a : ℝ ↦ x ^ a) atTop (𝓝 0) := by
          rcases eq_or_lt_of_le hx with hx0 | _
          · rw [← hx0]; refine Tendsto.congr' ?_ tendsto_const_nhds
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
            exact (Real.zero_rpow ha.ne').symm
          · exact tendsto_rpow_atTop_of_base_lt_one x (by linarith) hlt
        simpa using (by simpa using tendsto_const_nhds.add hxa :
          Tendsto (fun a : ℝ ↦ 1 + x ^ a) atTop (𝓝 1)).rpow hneg_inv (Or.inl one_ne_zero)
      · rw [heq]; simpa [one_add_one_eq_two] using
          (tendsto_const_nhds (x := (2 : ℝ))).rpow hneg_inv (Or.inl (by norm_num))
    simpa [strainResponse_def] using hcoeff.smul_const (complianceOp μ lam γ m σ)
  · have hxgt : 1 < x := lt_of_not_ge hle; have hxpos : 0 < x := zero_lt_one.trans hxgt
    have hxa_inv : Tendsto (fun a : ℝ ↦ x ^ (-a)) atTop (𝓝 0) := by
      refine (tendsto_rpow_atTop_of_base_lt_one x⁻¹ (by linarith [inv_pos.mpr hxpos])
        (inv_lt_one_of_one_lt₀ hxgt)).congr fun a ↦ ?_
      rw [Real.inv_rpow hxpos.le, Real.rpow_neg hxpos.le]
    have hrem : Tendsto (fun a : ℝ ↦ (1 + x ^ (-a)) ^ (-(1 / a))) atTop (𝓝 1) := by
      simpa using (by simpa using tendsto_const_nhds.add hxa_inv :
        Tendsto (fun a : ℝ ↦ 1 + x ^ (-a)) atTop (𝓝 1)).rpow hneg_inv (Or.inl one_ne_zero)
    have hcoeff : Tendsto (fun a : ℝ ↦ (1 + x ^ a) ^ (-(1 / a))) atTop (𝓝 x⁻¹) := by
      refine Tendsto.congr' ?_ (by simpa using tendsto_const_nhds.mul hrem)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      have hpow_pos : 0 < x ^ a := Real.rpow_pos_of_pos hxpos a
      have hsplit : 1 + x ^ a = x ^ a * (1 + x ^ (-a)) := by
        rw [mul_add, mul_one, ← Real.rpow_add hxpos, add_neg_cancel, Real.rpow_zero, add_comm]
      rw [hsplit, Real.mul_rpow hpow_pos.le (by positivity), ← Real.rpow_mul hxpos.le,
        mul_neg, mul_one_div_cancel ha.ne', Real.rpow_neg_one]; simp [one_div]
    simpa [strainResponse_def] using hcoeff.smul_const (complianceOp μ lam γ m σ)

/-! ### Refutations of False Unbounded-Strain, Coercivity, and Limit Claims -/

/-- Refutation of the unconditional $1/b$ strain bound
$\|\mathcal{\widetilde{F}}(\mathbf{A})\| \le 1/b$ whenever $\lambda_{\min}(\mathbb{E}) < 1$. -/
theorem not_bounded_by_inv_b_of_lamMin_lt_one {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    (hlam : elasticityLamMin μ lam γ < 1) :
    ¬ ∀ σ : Sym2Mat, ‖strainResponse a b μ lam γ m σ‖ ≤ 1 / b := by
  rw [forall_norm_strainResponse_le_inv_b_iff ha hb hSPD hm]; exact not_le_of_gt hlam

/-- Explicit concrete counterexample to the unconditional $1/b$ strain bound:
$a = 1$, $b = 1$, $\mu = 1/8$, $\lambda = 1/8$, $\gamma = 0$, $\mathbf{m} = (1,0)^T$,
$\boldsymbol{\sigma} = S_3$ gives $\|\mathcal{\widetilde{F}}(\boldsymbol{\sigma})\| = 4/3 > 1$. -/
theorem not_bounded_by_inv_b_witness :
    ∃ (a b μ lam γ : ℝ) (m : EuclideanSpace ℝ (Fin 2)) (σ : Sym2Mat),
      0 < a ∧ 0 < b ∧ 0 < μ ∧ 0 < lam ∧ 0 ≤ γ ∧ IsElasticitySPD μ lam γ ∧ ‖m‖ = 1 ∧
        1 / b < ‖strainResponse a b μ lam γ m σ‖ := by
  let m : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  have hm : ‖m‖ = 1 := by rw [PiLp.norm_single]; norm_num
  have hSPD : IsElasticitySPD (1 / 8) (1 / 8) 0 := by rw [isElasticitySPD_zero_right]; norm_num
  refine ⟨1, 1, 1 / 8, 1 / 8, 0, m, tiBasis3 m, by norm_num, by norm_num, by norm_num,
    by norm_num, le_rfl, hSPD, hm, ?_⟩
  have hS3_norm : ‖tiBasis3 m‖ = 1 := norm_eq_one_of_sq <| by
    rw [← real_inner_self_eq_norm_sq, inner_tiBasis3_tiBasis3 hm]
  have hKS3 : complianceOp (1 / 8) (1 / 8) 0 m (tiBasis3 m) = (4 : ℝ) • tiBasis3 m := by
    have h1 := congrArg (complianceOp (1 / 8) (1 / 8) 0 m)
      (elasticityOp_tiBasis3 (1 / 8) (1 / 8) 0 m)
    rw [complianceOp_elasticityOp hSPD hm, map_smul] at h1
    have h2 := congrArg (fun x : Sym2Mat ↦ (4 : ℝ) • x) h1.symm
    rw [smul_smul] at h2; norm_num at h2; exact h2
  have hKsqrt_norm : ‖complianceSqrt (1 / 8) (1 / 8) 0 m (tiBasis3 m)‖ = 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
      rw [norm_complianceSqrt_sq hSPD hm, hKS3, real_inner_smul_left,
        inner_tiBasis3_tiBasis3 hm, mul_one]; norm_num
  rw [strainResponse_def, hKsqrt_norm, hKS3, smul_smul, norm_smul, hS3_norm, mul_one]
  simp only [one_mul, Real.rpow_one, one_div, inv_one, Real.rpow_neg_one]; norm_num

/-- Unconditional refutation of global quadratic coercivity: for all $a > 0$, $b > 0$, SPD
$\mathbb{E}$, and unit $\mathbf{m}$, there is no $c_2 > 0$ such that
$c_2\|\boldsymbol{\sigma}\|^2 \le \langle \mathcal{\widetilde{F}}(\boldsymbol{\sigma}),
\boldsymbol{\sigma}\rangle$ for all $\boldsymbol{\sigma}$. -/
theorem not_quadratic_coercive_strainResponse {a b μ lam γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1) :
    ¬ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ σ : Sym2Mat,
      c₂ * ‖σ‖ ^ 2 ≤ ⟪strainResponse a b μ lam γ m σ, σ⟫_ℝ := by
  rintro ⟨c₂, hc₂, hcoerc⟩
  let M : ℝ := (b * √(elasticityLamMin μ lam γ))⁻¹
  have hM : 0 < M := inv_pos.mpr (mul_pos hb (Real.sqrt_pos.mpr (elasticityLamMin_pos hSPD)))
  have hS3_norm : ‖tiBasis3 m‖ = 1 := norm_eq_one_of_sq <| by
    rw [← real_inner_self_eq_norm_sq, inner_tiBasis3_tiBasis3 hm]
  let t : ℝ := (M + 1) / c₂; have ht : 0 < t := div_pos (by positivity) hc₂
  let σ : Sym2Mat := t • tiBasis3 m
  have hσ_norm : ‖σ‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, hS3_norm, mul_one]
  have hup : ⟪strainResponse a b μ lam γ m σ, σ⟫_ℝ < M * ‖σ‖ :=
    (real_inner_le_norm _ _).trans_lt (mul_lt_mul_of_pos_right
      (norm_strainResponse_lt ha hb hSPD hm σ) (by rw [hσ_norm]; exact ht))
  have hlow : M * ‖σ‖ < c₂ * ‖σ‖ ^ 2 := by
    rw [hσ_norm]; have hc₂t : c₂ * t = M + 1 := mul_div_cancel₀ (M + 1) hc₂.ne'
    nlinarith
  linarith [hcoerc σ]

/-- Refutation of the asymptotic linear limit $\mathcal{\widetilde{F}}_{a,b}(\boldsymbol{\sigma})
\to \mathbb{K}[\boldsymbol{\sigma}]$ as $a \to \infty$ whenever
$1 < b\|\mathbb{K}^{1/2}[\boldsymbol{\sigma}]\|$. -/
theorem not_tendsto_atTop_a_compliance {b μ lam γ : ℝ} (hb : 0 < b)
    (hSPD : IsElasticitySPD μ lam γ) {m : EuclideanSpace ℝ (Fin 2)} (hm : ‖m‖ = 1)
    {σ : Sym2Mat} (hgt : 1 < b * ‖complianceSqrt μ lam γ m σ‖) :
    ¬ Tendsto (fun a ↦ strainResponse a b μ lam γ m σ) atTop (𝓝 (complianceOp μ lam γ m σ)) := by
  intro hlim; have htrue := tendsto_strainResponse_atTop_a hb μ lam γ m σ
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt))] at htrue
  have heq := tendsto_nhds_unique htrue hlim
  have hsm : ((b * ‖complianceSqrt μ lam γ m σ‖)⁻¹ - 1) • complianceOp μ lam γ m σ = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  have hK0 : complianceOp μ lam γ m σ = 0 :=
    (smul_eq_zero.mp hsm).resolve_left (sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hgt).ne)
  have hσ0 : σ = 0 := by
    simpa [elasticityOp_complianceOp hSPD hm] using congrArg (elasticityOp μ lam γ m) hK0
  rw [hσ0, map_zero, norm_zero, mul_zero] at hgt; linarith

end Papers.arxiv_2510_05704
