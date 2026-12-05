module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marlies Pirner, "A consistent non-linear
   Fokker-Planck model for a gas mixture of polyatomic molecules", arXiv:2501.04029 (v1),
   https://arxiv.org/abs/2501.04029v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04029.MixtureModel

/-!
# Conservation Properties of the Polyatomic Fokker–Planck Mixture Model

Formalization of Section 3 of Marlies Pirner,
*"A consistent non-linear Fokker-Planck model for a gas mixture of polyatomic molecules"*,
`arXiv:2501.04029v1` (2024), proved under standard Lean axioms.

## Main declarations

* Mixture parameters: `interVel12`, `interVel21`, `interEnergy12`, `interEnergy21`, and the
  equal-temperature specializations `interTemp12`, `interTemp21` (`interVel12_sub_left`,
  `interVel21_sub_right`, `totalTemp_interTemp12`, `d_add_l_mul_interTemp12`,
  `d_add_l_mul_interTemp21`).
* Weighted integrability of collision terms: `integrable_fpCollisionTerm`,
  `integrable_fpCollisionTerm_vel`, `integrable_fpCollisionTerm_energy`.
* Mass and total momentum conservation: `conservation_mass_inter`, `conservation_momentum_inter`,
  `conservation_mass_total`, `conservation_momentum_total`.
* Inter-species energy fluxes and total energy conservation: `energyFlux12`, `energyFlux21`,
  `energyFlux12_eq`, `energyFlux21_eq`, `conservation_total_energy_inter`,
  `conservation_total_energy_rhs`.
* Remarks: sufficient vanishing condition `energyFlux_eq_zero_of_eq_vel_energy`, equal-temperature
  specialization `detpar_total_energy_conservation`, and `N`-species conservation
  (`nSpecies_total_momentum_conservation`, `nSpecies_total_energy_conservation`,
  `nSpecies_fp_total_momentum_conservation`, `nSpecies_fp_total_energy_conservation`).

## Source correspondence and errata

* Section 3:
  * Energy flux of species 2 (`\eqref{flux_en_21}`): the compiled TeX line contains an unclosed
    editing fragment `+\frac{1}{2} c_{21} n_1 n_2 \big[\varepsilon(1-\alpha) d(\Lambda_1 -
    \Lambda_2)` before the thermal-energy difference terms; `energyFlux21_eq` establishes the
    exact identity from substituting `\eqref{veloc}` into the species-2 flux formula.
  * Vanishing energy-flux remark after `\label{consenergy}`: the `←` direction holds
    unconditionally (`energyFlux_eq_zero_of_eq_vel_energy`), while the `→` direction fails in
    general because bulk-velocity and thermal-energy exchange terms can cancel even when
    `0 < α, δ < 1` and `0 < γ < m₁ (1 - δ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04029

open MeasureTheory Real KineticTheory
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Mixture velocity, energy, and equal-temperature parameters -/

section MixtureParameters

/-- Inter-species target velocity `u₁₂ = δ u₁ + (1 - δ) u₂` of species 1 toward species 2. -/
def interVel12 {d : ℕ} (δ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  δ • u₁ + (1 - δ) • u₂

/-- Defining formula for `interVel12`. -/
theorem interVel12_def {d : ℕ} (δ : ℝ) :
    interVel12 (d := d) δ = fun u₁ u₂ ↦ δ • u₁ + (1 - δ) • u₂ := by rfl

/-- Pointwise evaluation of `interVel12`. -/
@[simp] theorem interVel12_apply {d : ℕ} (δ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    interVel12 δ u₁ u₂ = δ • u₁ + (1 - δ) • u₂ := by rfl

/-- Velocity difference `u₁₂ - u₁ = (1 - δ) • (u₂ - u₁)`. -/
theorem interVel12_sub_left {d : ℕ} (δ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    interVel12 δ u₁ u₂ - u₁ = (1 - δ) • (u₂ - u₁) := by
  rw [interVel12_apply]; module

/-- Inter-species target velocity `u₂₁ = u₂ - ((m₁ / m₂) ε (1 - δ)) • (u₂ - u₁)`. -/
def interVel21 {d : ℕ} (m₁ m₂ ε δ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  u₂ - ((m₁ / m₂) * ε * (1 - δ)) • (u₂ - u₁)

/-- Defining formula for `interVel21`. -/
theorem interVel21_def {d : ℕ} (m₁ m₂ ε δ : ℝ) :
    interVel21 (d := d) m₁ m₂ ε δ =
      fun u₁ u₂ ↦ u₂ - ((m₁ / m₂) * ε * (1 - δ)) • (u₂ - u₁) := by rfl

/-- Pointwise evaluation of `interVel21`. -/
@[simp] theorem interVel21_apply {d : ℕ} (m₁ m₂ ε δ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    interVel21 m₁ m₂ ε δ u₁ u₂ = u₂ - ((m₁ / m₂) * ε * (1 - δ)) • (u₂ - u₁) := by rfl

/-- Velocity difference `u₂₁ - u₂ = -((m₁ / m₂) ε (1 - δ)) • (u₂ - u₁)`. -/
theorem interVel21_sub_right {d : ℕ} (m₁ m₂ ε δ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    interVel21 m₁ m₂ ε δ u₁ u₂ - u₂ = -((m₁ / m₂) * ε * (1 - δ)) • (u₂ - u₁) := by
  rw [interVel21_apply, sub_sub_cancel_left, neg_smul]

/-- Combined inter-species internal energy `α E₁ + (1 - α) E₂ + γ ‖u₁ - u₂‖²` for species 1. -/
def interEnergy12 {d : ℕ} (α γ E₁ E₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  α * E₁ + (1 - α) * E₂ + γ * ‖u₁ - u₂‖ ^ 2

/-- Defining formula for `interEnergy12`. -/
theorem interEnergy12_def {d : ℕ} (α γ E₁ E₂ : ℝ) :
    interEnergy12 (d := d) α γ E₁ E₂ =
      fun u₁ u₂ ↦ α * E₁ + (1 - α) * E₂ + γ * ‖u₁ - u₂‖ ^ 2 := by rfl

/-- Pointwise evaluation of `interEnergy12`. -/
@[simp] theorem interEnergy12_apply {d : ℕ} (α γ E₁ E₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    interEnergy12 α γ E₁ E₂ u₁ u₂ = α * E₁ + (1 - α) * E₂ + γ * ‖u₁ - u₂‖ ^ 2 := by rfl

/-- Combined inter-species internal energy
`(ε m₁ (1 - δ) - ε γ) ‖u₁ - u₂‖² + (1 - ε (1 - α)) E₂ + ε (1 - α) E₁` for species 2. -/
def interEnergy21 {d : ℕ} (m₁ ε δ α γ E₁ E₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ε * m₁ * (1 - δ) - ε * γ) * ‖u₁ - u₂‖ ^ 2 + (1 - ε * (1 - α)) * E₂ + ε * (1 - α) * E₁

/-- Defining formula for `interEnergy21`. -/
theorem interEnergy21_def {d : ℕ} (m₁ ε δ α γ E₁ E₂ : ℝ) :
    interEnergy21 (d := d) m₁ ε δ α γ E₁ E₂ = fun u₁ u₂ ↦
      (ε * m₁ * (1 - δ) - ε * γ) * ‖u₁ - u₂‖ ^ 2 +
        (1 - ε * (1 - α)) * E₂ + ε * (1 - α) * E₁ := by rfl

/-- Pointwise evaluation of `interEnergy21`. -/
@[simp] theorem interEnergy21_apply {d : ℕ} (m₁ ε δ α γ E₁ E₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    interEnergy21 m₁ ε δ α γ E₁ E₂ u₁ u₂ =
      (ε * m₁ * (1 - δ) - ε * γ) * ‖u₁ - u₂‖ ^ 2 +
        (1 - ε * (1 - α)) * E₂ + ε * (1 - α) * E₁ := by rfl

/-- Equal-temperature specialization `T₁₂ = interEnergy12 / (d + l₁)` setting `Λ₁₂ = Θ₁₂`. -/
def interTemp12 (d l₁ : ℕ) (α γ E₁ E₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  interEnergy12 α γ E₁ E₂ u₁ u₂ / ((d : ℝ) + (l₁ : ℝ))

/-- Defining formula for `interTemp12`. -/
theorem interTemp12_def (d l₁ : ℕ) (α γ E₁ E₂ : ℝ) :
    interTemp12 d l₁ α γ E₁ E₂ =
      fun u₁ u₂ ↦ interEnergy12 α γ E₁ E₂ u₁ u₂ / ((d : ℝ) + (l₁ : ℝ)) := by rfl

/-- Pointwise evaluation of `interTemp12`. -/
@[simp] theorem interTemp12_apply (d l₁ : ℕ) (α γ E₁ E₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    interTemp12 d l₁ α γ E₁ E₂ u₁ u₂ =
      interEnergy12 α γ E₁ E₂ u₁ u₂ / ((d : ℝ) + (l₁ : ℝ)) := by rfl

/-- Equal-temperature specialization `T₂₁ = interEnergy21 / (d + l₂)` setting `Λ₂₁ = Θ₂₁`. -/
def interTemp21 (d l₂ : ℕ) (m₁ ε δ α γ E₁ E₂ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  interEnergy21 m₁ ε δ α γ E₁ E₂ u₁ u₂ / ((d : ℝ) + (l₂ : ℝ))

/-- Defining formula for `interTemp21`. -/
theorem interTemp21_def (d l₂ : ℕ) (m₁ ε δ α γ E₁ E₂ : ℝ) :
    interTemp21 d l₂ m₁ ε δ α γ E₁ E₂ =
      fun u₁ u₂ ↦ interEnergy21 m₁ ε δ α γ E₁ E₂ u₁ u₂ / ((d : ℝ) + (l₂ : ℝ)) := by rfl

/-- Pointwise evaluation of `interTemp21`. -/
@[simp] theorem interTemp21_apply (d l₂ : ℕ) (m₁ ε δ α γ E₁ E₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    interTemp21 d l₂ m₁ ε δ α γ E₁ E₂ u₁ u₂ =
      interEnergy21 m₁ ε δ α γ E₁ E₂ u₁ u₂ / ((d : ℝ) + (l₂ : ℝ)) := by rfl

/-- Total equilibrium temperature of equal partial temperatures equals that temperature when
`0 < d + l₁`. -/
theorem totalTemp_interTemp12 {d l₁ : ℕ} (hdl₁ : 0 < d + l₁) (T₁₂ : ℝ) :
    totalTemp d l₁ T₁₂ T₁₂ = T₁₂ := by
  have hden : (d : ℝ) + (l₁ : ℝ) ≠ 0 := by exact_mod_cast hdl₁.ne'
  rw [totalTemp_apply]; field_simp [hden]

/-- Clearing the degree-of-freedom denominator in `interTemp12` when `0 < d + l₁`. -/
theorem d_add_l_mul_interTemp12 {d l₁ : ℕ} (hdl₁ : 0 < d + l₁) (α γ E₁ E₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    ((d : ℝ) + (l₁ : ℝ)) * interTemp12 d l₁ α γ E₁ E₂ u₁ u₂ =
      interEnergy12 α γ E₁ E₂ u₁ u₂ := by
  rw [interTemp12_apply, mul_div_cancel₀ _ (by exact_mod_cast hdl₁.ne')]

/-- Clearing the degree-of-freedom denominator in `interTemp21` when `0 < d + l₂`. -/
theorem d_add_l_mul_interTemp21 {d l₂ : ℕ} (hdl₂ : 0 < d + l₂) (m₁ ε δ α γ E₁ E₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    ((d : ℝ) + (l₂ : ℝ)) * interTemp21 d l₂ m₁ ε δ α γ E₁ E₂ u₁ u₂ =
      interEnergy21 m₁ ε δ α γ E₁ E₂ u₁ u₂ := by
  rw [interTemp21_apply, mul_div_cancel₀ _ (by exact_mod_cast hdl₂.ne')]

end MixtureParameters

/-! ### 2. Integrability of weighted Fokker–Planck collision terms -/

section Integrability

private lemma integrable_of_pow_le {d l : ℕ} {g w : PhaseSpace d l → ℝ} (p q : ℕ)
    (hg0 : Integrable g) (hg : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ p * ‖z.2‖ ^ q * g z))
    (hw : Continuous w) (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦ w z * g z) := by
  refine hg.norm.mono' (hw.aestronglyMeasurable.mul hg0.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z.1) p) (pow_nonneg (norm_nonneg z.2) q))]
  exact mul_le_mul_of_nonneg_right (hbd z) (abs_nonneg _)

private lemma integrable_fpCollisionTerm_weight {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f w : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) (hw : Continuous w)
    (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦ w z * fpCollisionTerm c nOther m u Λ Θ nM f z) := by
  have hf0 : Integrable f := by simpa using hfv.integrable_mul 0 0 (by decide) (by decide)
  have hvel : Integrable (fun z ↦ w z * fpVelOp u (Λ / m) f z) := by
    refine (integrable_finsetSum
      (f := fun i z ↦ w z *
        coordDerivVel (fun y ↦ (y.1 i - u i) * f y + (Λ / m) * coordDerivVel f i y) i z)
      Finset.univ fun i _ ↦ ?_).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [fpVelOp_def, Finset.mul_sum])
    have hd0 : Integrable (coordDerivVel f i) := by
      simpa using hfv.integrable_deriv i 0 0 (by decide) (by decide)
    have hd2 : Integrable (coordDerivVel (coordDerivVel f i) i) := by
      simpa using hfv.integrable_deriv2 i 0 0 (by decide) (by decide)
    have h0 := integrable_of_pow_le p q hf0 (hfv.integrable_mul p q (by omega) hq) hw hbd
    have h1 := integrable_of_pow_le (w := fun z ↦ w z * z.1 i) (p + 1) q hd0
      (hfv.integrable_deriv i (p + 1) q (by omega) hq) (by fun_prop) fun z ↦ by
        rw [abs_mul, pow_succ, mul_right_comm (‖z.1‖ ^ p) ‖z.1‖]
        exact mul_le_mul (hbd z) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 i)
          (abs_nonneg _)
          (mul_nonneg (pow_nonneg (norm_nonneg _) p) (pow_nonneg (norm_nonneg _) q))
    have h2 := (integrable_of_pow_le p q hd0
      (hfv.integrable_deriv i p q (by omega) hq) hw hbd).const_mul (-u i)
    have h3 := (integrable_of_pow_le p q hd2
      (hfv.integrable_deriv2 i p q hp hq) hw hbd).const_mul (Λ / m)
    refine (((h0.add h1).add h2).add h3).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    have hlin : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin d) ↦ v i - u i) z.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.sub_const _
    have hdv := (hfv.contDiffVel z).differentiableAt (by decide)
    have hd2v : DifferentiableAt ℝ (fun v ↦ coordDerivVel f i (v, z.2)) z.1 :=
      ((((hfv.contDiffVel z).fderiv_right (m := 1) (by decide)).differentiableAt
        (by decide)).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ (coordDerivVel_def f i (v, z.2)).symm)
    dsimp only [Pi.add_apply]
    rw [coordDerivVel_add i z (hlin.mul hdv) (hd2v.const_mul (Λ / m)),
      coordDerivVel_mul i z hlin hdv, coordDerivVel_coord_sub u i i z,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      coordDerivVel_const_mul (Λ / m) (coordDerivVel f i) i z]; ring
  have heta : Integrable (fun z ↦ w z * fpEtaOp (Θ / m) f z) := by
    refine (integrable_finsetSum
      (f := fun j z ↦ w z *
        coordDerivEta (fun y ↦ y.2 j * f y + (Θ / m) * coordDerivEta f j y) j z)
      Finset.univ fun j _ ↦ ?_).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [fpEtaOp_def, Finset.mul_sum])
    have hd0 : Integrable (coordDerivEta f j) := by
      simpa using hfη.integrable_deriv j 0 0 (by decide) (by decide)
    have hd2 : Integrable (coordDerivEta (coordDerivEta f j) j) := by
      simpa using hfη.integrable_deriv2 j 0 0 (by decide) (by decide)
    have h0 := integrable_of_pow_le p q hf0 (hfη.integrable_mul p q hp (by omega)) hw hbd
    have h1 := integrable_of_pow_le (w := fun z ↦ w z * z.2 j) p (q + 1) hd0
      (hfη.integrable_deriv j p (q + 1) hp (by omega)) (by fun_prop) fun z ↦ by
        rw [abs_mul, pow_succ, ← mul_assoc]
        exact mul_le_mul (hbd z) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.2 j)
          (abs_nonneg _)
          (mul_nonneg (pow_nonneg (norm_nonneg _) p) (pow_nonneg (norm_nonneg _) q))
    have h3 := (integrable_of_pow_le p q hd2
      (hfη.integrable_deriv2 j p q hp hq) hw hbd).const_mul (Θ / m)
    refine ((h0.add h1).add h3).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    have hlin : DifferentiableAt ℝ (fun η : EuclideanSpace ℝ (Fin l) ↦ η j) z.2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
    have hdη := (hfη.contDiffEta z).differentiableAt (by decide)
    have hd2η : DifferentiableAt ℝ (fun η ↦ coordDerivEta f j (z.1, η)) z.2 :=
      ((((hfη.contDiffEta z).fderiv_right (m := 1) (by decide)).differentiableAt
        (by decide)).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun η ↦ (coordDerivEta_def f j (z.1, η)).symm)
    dsimp only [Pi.add_apply]
    rw [coordDerivEta_add j z (hlin.mul hdη) (hd2η.const_mul (Θ / m)),
      coordDerivEta_mul j z hlin hdη, coordDerivEta_coord j j z,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      coordDerivEta_const_mul (Θ / m) (coordDerivEta f j) j z]; ring
  exact ((hvel.add heta).const_mul (c * nOther)).congr (Filter.Eventually.of_forall fun z ↦ by
    dsimp only [Pi.add_apply]
    rw [fpCollisionTerm_eq_advDiff c nOther hm u hnM hΛ hΘ
      (hfv.contDiffVel z) (hfη.contDiffEta z)]
    ring)

/-- Integrability of `fpCollisionTerm` for regular distributions. -/
theorem integrable_fpCollisionTerm {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) : Integrable (fpCollisionTerm c nOther m u Λ Θ nM f) :=
  (integrable_fpCollisionTerm_weight c nOther hm u hnM hΛ hΘ hfv hfη 0 0 (w := fun _ ↦ 1)
    (by decide) (by decide) continuous_const (fun _ ↦ by simp)).congr
    (Filter.Eventually.of_forall fun _ ↦ one_mul _)

/-- Integrability of the velocity-weighted collision term `Q(z) • v`. -/
theorem integrable_fpCollisionTerm_vel {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    Integrable (fun z ↦ fpCollisionTerm c nOther m u Λ Θ nM f z • z.1) := by
  have hg0 := integrable_fpCollisionTerm c nOther hm u hnM hΛ hΘ hfv hfη
  have hg1 := integrable_fpCollisionTerm_weight c nOther hm u hnM hΛ hΘ hfv hfη 1 0
    (w := fun z ↦ ‖z.1‖) (by decide) (by decide) (by fun_prop)
    (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)])
  refine hg1.norm.mono' (hg0.aestronglyMeasurable.smul continuous_fst.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg z.1),
    mul_comm]

/-- Integrability of the total-energy-weighted collision term
`((m / 2) * (‖v‖² + ‖η‖²)) * Q(z)`. -/
theorem integrable_fpCollisionTerm_energy {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    Integrable (fun z ↦ ((m / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
      fpCollisionTerm c nOther m u Λ Θ nM f z) :=
  (((integrable_fpCollisionTerm_weight c nOther hm u hnM hΛ hΘ hfv hfη 2 0
      (w := fun z ↦ ‖z.1‖ ^ 2) (by decide) (by decide) (by fun_prop) (fun _ ↦ by simp)).add
    (integrable_fpCollisionTerm_weight c nOther hm u hnM hΛ hΘ hfv hfη 0 2
      (w := fun z ↦ ‖z.2‖ ^ 2) (by decide) (by decide) (by fun_prop)
      (fun _ ↦ by simp))).const_mul (m / 2)).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

private lemma integral_fpCollisionRHS_mass {d l : ℕ} (c_kk c_kj n_j : ℝ) {m_k : ℝ}
    (hm_k : 0 < m_k) (u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k Λ_kj Θ_kj n_kj : ℝ}
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) (hΛ_kj : 0 < Λ_kj) (hΘ_kj : l = 0 ∨ 0 < Θ_kj)
    {f_k : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f_k) (hfη : IsEtaFPRegular f_k)
    (hn_k : numberDensity f_k ≠ 0) (hn_kj : n_kj = numberDensity f_k) :
    ∫ z : PhaseSpace d l, fpCollisionRHS c_kk c_kj (numberDensity f_k) n_j m_k
      (meanVelocity f_k) u_kj Λ_k Θ_k Λ_kj Θ_kj n_kj f_k z = 0 := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ fpCollisionRHS_apply ..),
    integral_add
      (integrable_fpCollisionTerm c_kk (numberDensity f_k) hm_k (meanVelocity f_k) hn_k
        hΛ_k hΘ_k hfv hfη)
      (integrable_fpCollisionTerm c_kj n_j hm_k u_kj (hn_kj ▸ hn_k) hΛ_kj hΘ_kj hfv hfη),
    integral_fpCollisionTerm_mass c_kk (numberDensity f_k) hm_k (meanVelocity f_k) hn_k
      hΛ_k hΘ_k hfv hfη,
    integral_fpCollisionTerm_mass c_kj n_j hm_k u_kj (hn_kj ▸ hn_k) hΛ_kj hΘ_kj hfv hfη, add_zero]

private lemma integral_fpCollisionRHS_vel {d l : ℕ} (c_kk c_kj n_j : ℝ) {m_k : ℝ}
    (hm_k : 0 < m_k) (u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k Λ_kj Θ_kj n_kj : ℝ}
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) (hΛ_kj : 0 < Λ_kj) (hΘ_kj : l = 0 ∨ 0 < Θ_kj)
    {f_k : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f_k) (hfη : IsEtaFPRegular f_k)
    (hn_k : numberDensity f_k ≠ 0) (hn_kj : n_kj = numberDensity f_k) :
    ∫ z : PhaseSpace d l, fpCollisionRHS c_kk c_kj (numberDensity f_k) n_j m_k
        (meanVelocity f_k) u_kj Λ_k Θ_k Λ_kj Θ_kj n_kj f_k z • z.1 =
      ∫ z : PhaseSpace d l, fpCollisionTerm c_kj n_j m_k u_kj Λ_kj Θ_kj n_kj f_k z • z.1 := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      rw [fpCollisionRHS_apply, add_smul]),
    integral_add
      (integrable_fpCollisionTerm_vel c_kk (numberDensity f_k) hm_k (meanVelocity f_k) hn_k
        hΛ_k hΘ_k hfv hfη)
      (integrable_fpCollisionTerm_vel c_kj n_j hm_k u_kj (hn_kj ▸ hn_k) hΛ_kj hΘ_kj hfv hfη),
    integral_fpCollisionTerm_vel_centered c_kk (numberDensity f_k) hm_k (meanVelocity f_k) hn_k
      hΛ_k hΘ_k hfv hfη hn_k, sub_self, smul_zero, zero_add]

private lemma integral_fpCollisionRHS_energy {d l : ℕ} (c_kk c_kj n_j : ℝ) {m_k : ℝ}
    (hm_k : 0 < m_k) (u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k Λ_kj Θ_kj n_kj : ℝ}
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) (hΛ_kj : 0 < Λ_kj) (hΘ_kj : l = 0 ∨ 0 < Θ_kj)
    {f_k : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f_k) (hfη : IsEtaFPRegular f_k)
    (hn_k : numberDensity f_k ≠ 0) (hη_k : meanInternal f_k = 0)
    (hn_kj : n_kj = numberDensity f_k)
    (hbal : ((d : ℝ) / 2) * numberDensity f_k * Λ_k =
      ((d : ℝ) / 2) * numberDensity f_k * transTemp m_k f_k +
        ((l : ℝ) / 2) * numberDensity f_k * rotTemp m_k f_k -
        ((l : ℝ) / 2) * numberDensity f_k * Θ_k) :
    ∫ z : PhaseSpace d l, ((m_k / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        fpCollisionRHS c_kk c_kj (numberDensity f_k) n_j m_k (meanVelocity f_k) u_kj
          Λ_k Θ_k Λ_kj Θ_kj n_kj f_k z =
      ∫ z : PhaseSpace d l, ((m_k / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        fpCollisionTerm c_kj n_j m_k u_kj Λ_kj Θ_kj n_kj f_k z := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      rw [fpCollisionRHS_apply, mul_add]),
    integral_add
      (integrable_fpCollisionTerm_energy c_kk (numberDensity f_k) hm_k (meanVelocity f_k) hn_k
        hΛ_k hΘ_k hfv hfη)
      (integrable_fpCollisionTerm_energy c_kj n_j hm_k u_kj (hn_kj ▸ hn_k) hΛ_kj hΘ_kj hfv hfη),
    (integral_fpCollisionTerm_intra_conserves c_kk hm_k hΛ_k hΘ_k hfv hfη hn_k hη_k hbal).2.2,
    zero_add]

end Integrability

/-! ### 3. Conservation of particle number and total momentum -/

section MassMomentumConservation

/-- Particle-number conservation for the inter-species collision terms when `n₁₂ = n₁` and
`n₂₁ = n₂`. -/
theorem conservation_mass_inter {d l₁ l₂ : ℕ} (c₁₂ c₂₁ : ℝ) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)) {Λ₁₂ Θ₁₂ n₁₂ Λ₂₁ Θ₂₁ n₂₁ : ℝ}
    (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂) (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁)
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ} (hf₁v : IsVelFPRegular f₁)
    (hf₁η : IsEtaFPRegular f₁) (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂)
    (hn₁ : numberDensity f₁ ≠ 0) (hn₂ : numberDensity f₂ ≠ 0)
    (hn₁₂ : n₁₂ = numberDensity f₁) (hn₂₁ : n₂₁ = numberDensity f₂) :
    (∫ z : PhaseSpace d l₁,
        fpCollisionTerm c₁₂ (numberDensity f₂) m₁ u₁₂ Λ₁₂ Θ₁₂ n₁₂ f₁ z = 0) ∧
      (∫ z : PhaseSpace d l₂,
        fpCollisionTerm c₂₁ (numberDensity f₁) m₂ u₂₁ Λ₂₁ Θ₂₁ n₂₁ f₂ z = 0) :=
  ⟨integral_fpCollisionTerm_mass c₁₂ (numberDensity f₂) hm₁ u₁₂ (hn₁₂ ▸ hn₁) hΛ₁₂ hΘ₁₂ hf₁v hf₁η,
   integral_fpCollisionTerm_mass c₂₁ (numberDensity f₁) hm₂ u₂₁ (hn₂₁ ▸ hn₂) hΛ₂₁ hΘ₂₁ hf₂v hf₂η⟩

/-- Total momentum conservation for the inter-species collision terms under `c₁₂ = ε c₂₁`,
`n₁₂ = n₁`, `n₂₁ = n₂`, `u₁₂ = interVel12 δ u₁ u₂`, and `u₂₁ = interVel21 m₁ m₂ ε δ u₁ u₂`. -/
theorem conservation_momentum_inter {d l₁ l₂ : ℕ} {c₁₂ c₂₁ ε δ m₁ m₂ : ℝ} (hc : c₁₂ = ε * c₂₁)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)}
    {Λ₁₂ Θ₁₂ n₁₂ Λ₂₁ Θ₂₁ n₂₁ : ℝ} (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂)
    (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁) {f₁ : PhaseSpace d l₁ → ℝ}
    {f₂ : PhaseSpace d l₂ → ℝ} (hf₁v : IsVelFPRegular f₁) (hf₁η : IsEtaFPRegular f₁)
    (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂) (hn₁ : numberDensity f₁ ≠ 0)
    (hn₂ : numberDensity f₂ ≠ 0) (hn₁₂ : n₁₂ = numberDensity f₁) (hn₂₁ : n₂₁ = numberDensity f₂)
    (hu₁₂ : u₁₂ = interVel12 δ (meanVelocity f₁) (meanVelocity f₂))
    (hu₂₁ : u₂₁ = interVel21 m₁ m₂ ε δ (meanVelocity f₁) (meanVelocity f₂)) :
    m₁ • (∫ z : PhaseSpace d l₁,
        fpCollisionTerm c₁₂ (numberDensity f₂) m₁ u₁₂ Λ₁₂ Θ₁₂ n₁₂ f₁ z • z.1) +
      m₂ • (∫ z : PhaseSpace d l₂,
        fpCollisionTerm c₂₁ (numberDensity f₁) m₂ u₂₁ Λ₂₁ Θ₂₁ n₂₁ f₂ z • z.1) = 0 := by
  rw [integral_fpCollisionTerm_vel_centered c₁₂ (numberDensity f₂) hm₁ u₁₂ (hn₁₂ ▸ hn₁)
      hΛ₁₂ hΘ₁₂ hf₁v hf₁η hn₁,
    integral_fpCollisionTerm_vel_centered c₂₁ (numberDensity f₁) hm₂ u₂₁ (hn₂₁ ▸ hn₂)
      hΛ₂₁ hΘ₂₁ hf₂v hf₂η hn₂,
    hu₁₂, hu₂₁, interVel12_sub_left, interVel21_sub_right, hc]
  simp only [smul_smul, ← add_smul]
  have hcoeff : m₁ * (ε * c₂₁ * numberDensity f₂ * numberDensity f₁ * (1 - δ)) +
      m₂ * (c₂₁ * numberDensity f₁ * numberDensity f₂ * -((m₁ / m₂) * ε * (1 - δ))) = 0 := by
    field_simp [hm₂.ne']; ring
  rw [hcoeff, zero_smul]

/-- Particle-number conservation for the full intra- and inter-species collision right-hand
sides. -/
theorem conservation_mass_total {d l₁ l₂ : ℕ} (c₁₁ c₁₂ c₂₂ c₂₁ : ℝ) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d))
    {Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ n₁₂ Λ₂₁ Θ₂₁ n₂₁ : ℝ} (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂)
    (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁) {f₁ : PhaseSpace d l₁ → ℝ}
    {f₂ : PhaseSpace d l₂ → ℝ} (hf₁v : IsVelFPRegular f₁) (hf₁η : IsEtaFPRegular f₁)
    (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂) (hn₁ : numberDensity f₁ ≠ 0)
    (hn₂ : numberDensity f₂ ≠ 0) (hn₁₂ : n₁₂ = numberDensity f₁) (hn₂₁ : n₂₁ = numberDensity f₂) :
    (∫ z : PhaseSpace d l₁,
        fpCollisionRHS c₁₁ c₁₂ (numberDensity f₁) (numberDensity f₂) m₁ (meanVelocity f₁) u₁₂
          Λ₁ Θ₁ Λ₁₂ Θ₁₂ n₁₂ f₁ z = 0) ∧
      (∫ z : PhaseSpace d l₂,
        fpCollisionRHS c₂₂ c₂₁ (numberDensity f₂) (numberDensity f₁) m₂ (meanVelocity f₂) u₂₁
          Λ₂ Θ₂ Λ₂₁ Θ₂₁ n₂₁ f₂ z = 0) :=
  ⟨integral_fpCollisionRHS_mass c₁₁ c₁₂ (numberDensity f₂) hm₁ u₁₂ hΛ₁ hΘ₁ hΛ₁₂ hΘ₁₂ hf₁v hf₁η
    hn₁ hn₁₂,
   integral_fpCollisionRHS_mass c₂₂ c₂₁ (numberDensity f₁) hm₂ u₂₁ hΛ₂ hΘ₂ hΛ₂₁ hΘ₂₁ hf₂v hf₂η
    hn₂ hn₂₁⟩

/-- Total momentum conservation for the full intra- and inter-species collision right-hand
sides. -/
theorem conservation_momentum_total {d l₁ l₂ : ℕ} (c₁₁ c₂₂ : ℝ) {c₁₂ c₂₁ ε δ m₁ m₂ : ℝ}
    (hc : c₁₂ = ε * c₂₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)}
    {Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ n₁₂ Λ₂₁ Θ₂₁ n₂₁ : ℝ} (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂)
    (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁) {f₁ : PhaseSpace d l₁ → ℝ}
    {f₂ : PhaseSpace d l₂ → ℝ} (hf₁v : IsVelFPRegular f₁) (hf₁η : IsEtaFPRegular f₁)
    (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂) (hn₁ : numberDensity f₁ ≠ 0)
    (hn₂ : numberDensity f₂ ≠ 0) (hn₁₂ : n₁₂ = numberDensity f₁) (hn₂₁ : n₂₁ = numberDensity f₂)
    (hu₁₂ : u₁₂ = interVel12 δ (meanVelocity f₁) (meanVelocity f₂))
    (hu₂₁ : u₂₁ = interVel21 m₁ m₂ ε δ (meanVelocity f₁) (meanVelocity f₂)) :
    m₁ • (∫ z : PhaseSpace d l₁,
        fpCollisionRHS c₁₁ c₁₂ (numberDensity f₁) (numberDensity f₂) m₁ (meanVelocity f₁) u₁₂
          Λ₁ Θ₁ Λ₁₂ Θ₁₂ n₁₂ f₁ z • z.1) +
      m₂ • (∫ z : PhaseSpace d l₂,
        fpCollisionRHS c₂₂ c₂₁ (numberDensity f₂) (numberDensity f₁) m₂ (meanVelocity f₂) u₂₁
          Λ₂ Θ₂ Λ₂₁ Θ₂₁ n₂₁ f₂ z • z.1) = 0 := by
  rw [integral_fpCollisionRHS_vel c₁₁ c₁₂ (numberDensity f₂) hm₁ u₁₂ hΛ₁ hΘ₁ hΛ₁₂ hΘ₁₂ hf₁v hf₁η
      hn₁ hn₁₂,
    integral_fpCollisionRHS_vel c₂₂ c₂₁ (numberDensity f₁) hm₂ u₂₁ hΛ₂ hΘ₂ hΛ₂₁ hΘ₂₁ hf₂v hf₂η
      hn₂ hn₂₁]
  exact conservation_momentum_inter hc hm₁ hm₂ hΛ₁₂ hΘ₁₂ hΛ₂₁ hΘ₂₁ hf₁v hf₁η hf₂v hf₂η
    hn₁ hn₂ hn₁₂ hn₂₁ hu₁₂ hu₂₁

end MassMomentumConservation

/-! ### 4. Energy fluxes and conservation of total energy -/

section EnergyConservation

/-- Inter-species energy flux `F_{E_{1,2}} = ∫ (m₁ / 2) (‖v‖² + ‖η‖²) Q₁₂(f₁, f₂) dv dη` of
species 1 toward species 2. -/
def energyFlux12 {d l₁ l₂ : ℕ} (c₁₂ m₁ : ℝ) (u₁₂ : EuclideanSpace ℝ (Fin d))
    (Λ₁₂ Θ₁₂ n₁₂ : ℝ) (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) : ℝ :=
  ∫ z : PhaseSpace d l₁, ((m₁ / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
    fpCollisionTerm c₁₂ (numberDensity f₂) m₁ u₁₂ Λ₁₂ Θ₁₂ n₁₂ f₁ z

/-- Defining formula for `energyFlux12`. -/
theorem energyFlux12_def {d l₁ l₂ : ℕ} (c₁₂ m₁ : ℝ) (u₁₂ : EuclideanSpace ℝ (Fin d))
    (Λ₁₂ Θ₁₂ n₁₂ : ℝ) :
    energyFlux12 (d := d) (l₁ := l₁) (l₂ := l₂) c₁₂ m₁ u₁₂ Λ₁₂ Θ₁₂ n₁₂ =
      fun f₁ f₂ ↦ ∫ z : PhaseSpace d l₁, ((m₁ / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        fpCollisionTerm c₁₂ (numberDensity f₂) m₁ u₁₂ Λ₁₂ Θ₁₂ n₁₂ f₁ z := by rfl

/-- Pointwise evaluation of `energyFlux12`. -/
@[simp] theorem energyFlux12_apply {d l₁ l₂ : ℕ} (c₁₂ m₁ : ℝ) (u₁₂ : EuclideanSpace ℝ (Fin d))
    (Λ₁₂ Θ₁₂ n₁₂ : ℝ) (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) :
    energyFlux12 c₁₂ m₁ u₁₂ Λ₁₂ Θ₁₂ n₁₂ f₁ f₂ =
      ∫ z : PhaseSpace d l₁, ((m₁ / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        fpCollisionTerm c₁₂ (numberDensity f₂) m₁ u₁₂ Λ₁₂ Θ₁₂ n₁₂ f₁ z := by rfl

/-- Inter-species energy flux `F_{E_{2,1}} = ∫ (m₂ / 2) (‖v‖² + ‖η‖²) Q₂₁(f₂, f₁) dv dη` of
species 2 toward species 1. -/
def energyFlux21 {d l₁ l₂ : ℕ} (c₂₁ m₂ : ℝ) (u₂₁ : EuclideanSpace ℝ (Fin d))
    (Λ₂₁ Θ₂₁ n₂₁ : ℝ) (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) : ℝ :=
  ∫ z : PhaseSpace d l₂, ((m₂ / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
    fpCollisionTerm c₂₁ (numberDensity f₁) m₂ u₂₁ Λ₂₁ Θ₂₁ n₂₁ f₂ z

/-- Defining formula for `energyFlux21`. -/
theorem energyFlux21_def {d l₁ l₂ : ℕ} (c₂₁ m₂ : ℝ) (u₂₁ : EuclideanSpace ℝ (Fin d))
    (Λ₂₁ Θ₂₁ n₂₁ : ℝ) :
    energyFlux21 (d := d) (l₁ := l₁) (l₂ := l₂) c₂₁ m₂ u₂₁ Λ₂₁ Θ₂₁ n₂₁ =
      fun f₁ f₂ ↦ ∫ z : PhaseSpace d l₂, ((m₂ / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        fpCollisionTerm c₂₁ (numberDensity f₁) m₂ u₂₁ Λ₂₁ Θ₂₁ n₂₁ f₂ z := by rfl

/-- Pointwise evaluation of `energyFlux21`. -/
@[simp] theorem energyFlux21_apply {d l₁ l₂ : ℕ} (c₂₁ m₂ : ℝ) (u₂₁ : EuclideanSpace ℝ (Fin d))
    (Λ₂₁ Θ₂₁ n₂₁ : ℝ) (f₁ : PhaseSpace d l₁ → ℝ) (f₂ : PhaseSpace d l₂ → ℝ) :
    energyFlux21 c₂₁ m₂ u₂₁ Λ₂₁ Θ₂₁ n₂₁ f₁ f₂ =
      ∫ z : PhaseSpace d l₂, ((m₂ / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        fpCollisionTerm c₂₁ (numberDensity f₁) m₂ u₂₁ Λ₂₁ Θ₂₁ n₂₁ f₂ z := by rfl

/-- Explicit expression for the inter-species energy flux `energyFlux12` of species 1 under the
velocity convex combination, internal-energy closure, and combined inter-species temperature
condition. -/
theorem energyFlux12_eq {d l₁ l₂ : ℕ} (c₁₂ : ℝ) {δ α γ m₁ : ℝ} (hm₁ : 0 < m₁)
    {u₁₂ : EuclideanSpace ℝ (Fin d)} {Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ n₁₂ : ℝ} (hΛ₁₂ : 0 < Λ₁₂)
    (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂) {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₁v : IsVelFPRegular f₁) (hf₁η : IsEtaFPRegular f₁) (hn₁ : numberDensity f₁ ≠ 0)
    (hη₁ : meanInternal f₁ = 0) (hn₁₂ : n₁₂ = numberDensity f₁)
    (hu₁₂ : u₁₂ = interVel12 δ (meanVelocity f₁) (meanVelocity f₂))
    (hbal₁ : ((d : ℝ) / 2) * numberDensity f₁ * Λ₁ =
      ((d : ℝ) / 2) * numberDensity f₁ * transTemp m₁ f₁ +
        ((l₁ : ℝ) / 2) * numberDensity f₁ * rotTemp m₁ f₁ -
        ((l₁ : ℝ) / 2) * numberDensity f₁ * Θ₁)
    (hE₁₂ : (d : ℝ) * Λ₁₂ + (l₁ : ℝ) * Θ₁₂ =
      interEnergy12 α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
        (meanVelocity f₁) (meanVelocity f₂)) :
    energyFlux12 c₁₂ m₁ u₁₂ Λ₁₂ Θ₁₂ n₁₂ f₁ f₂ =
      c₁₂ * numberDensity f₂ * numberDensity f₁ * m₁ * (1 - δ) *
          ⟪meanVelocity f₁, meanVelocity f₂ - meanVelocity f₁⟫ +
        c₁₂ * numberDensity f₁ * numberDensity f₂ *
          ((1 - α) * (((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) - ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁)) +
            γ * ‖meanVelocity f₁ - meanVelocity f₂‖ ^ 2) := by
  rw [energyFlux12_apply,
    integral_fpCollisionTerm_energy_centered c₁₂ (numberDensity f₂) hm₁ u₁₂ (hn₁₂ ▸ hn₁)
      hΛ₁₂ hΘ₁₂ hf₁v hf₁η hn₁ hη₁,
    ← (internalEnergyBalance_iff hn₁).mp hbal₁, hu₁₂, interVel12_sub_left, inner_smul_right,
    hE₁₂, interEnergy12_apply]
  ring

/-- Explicit expression for the inter-species energy flux `energyFlux21` of species 2 under the
momentum-conserving target velocity and internal-energy closure. -/
theorem energyFlux21_eq {d l₁ l₂ : ℕ} (c₂₁ m₁ ε δ : ℝ) {m₂ : ℝ} (hm₂ : 0 < m₂)
    {u₂₁ : EuclideanSpace ℝ (Fin d)} {Λ₂ Θ₂ Λ₂₁ Θ₂₁ n₂₁ : ℝ} (hΛ₂₁ : 0 < Λ₂₁)
    (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁) {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ}
    (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂) (hn₂ : numberDensity f₂ ≠ 0)
    (hη₂ : meanInternal f₂ = 0) (hn₂₁ : n₂₁ = numberDensity f₂)
    (hu₂₁ : u₂₁ = interVel21 m₁ m₂ ε δ (meanVelocity f₁) (meanVelocity f₂))
    (hbal₂ : ((d : ℝ) / 2) * numberDensity f₂ * Λ₂ =
      ((d : ℝ) / 2) * numberDensity f₂ * transTemp m₂ f₂ +
        ((l₂ : ℝ) / 2) * numberDensity f₂ * rotTemp m₂ f₂ -
        ((l₂ : ℝ) / 2) * numberDensity f₂ * Θ₂) :
    energyFlux21 c₂₁ m₂ u₂₁ Λ₂₁ Θ₂₁ n₂₁ f₁ f₂ =
      c₂₁ * numberDensity f₁ * numberDensity f₂ * m₁ * ε * (1 - δ) *
          ⟪meanVelocity f₂, meanVelocity f₁ - meanVelocity f₂⟫ +
        c₂₁ * numberDensity f₁ * numberDensity f₂ *
          (((d : ℝ) * Λ₂₁ + (l₂ : ℝ) * Θ₂₁) - ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)) := by
  have hvel : u₂₁ - meanVelocity f₂ =
      ((m₁ / m₂) * ε * (1 - δ)) • (meanVelocity f₁ - meanVelocity f₂) := by
    rw [hu₂₁, interVel21_sub_right]; module
  rw [energyFlux21_apply,
    integral_fpCollisionTerm_energy_centered c₂₁ (numberDensity f₁) hm₂ u₂₁ (hn₂₁ ▸ hn₂)
      hΛ₂₁ hΘ₂₁ hf₂v hf₂η hn₂ hη₂,
    ← (internalEnergyBalance_iff hn₂).mp hbal₂, hvel, inner_smul_right]
  field_simp [hm₂.ne']; ring

private lemma inner_sub_add_inner_sub_eq_neg_norm_sq {d : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪u₁, u₂ - u₁⟫ + ⟪u₂, u₁ - u₂⟫ = -‖u₁ - u₂‖ ^ 2 := by
  rw [show u₂ - u₁ = -(u₁ - u₂) by abel, inner_neg_right, neg_add_eq_sub, ← inner_sub_left,
    show u₂ - u₁ = -(u₁ - u₂) by abel, inner_neg_left, real_inner_self_eq_norm_sq]

/-- Conservation of total energy for the inter-species Fokker–Planck collision terms:
`energyFlux12 + energyFlux21 = 0`. -/
theorem conservation_total_energy_inter {d l₁ l₂ : ℕ} {c₁₂ c₂₁ ε δ α γ m₁ m₂ : ℝ}
    (hc : c₁₂ = ε * c₂₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)}
    {Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ n₁₂ Λ₂₁ Θ₂₁ n₂₁ : ℝ} (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂)
    (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁) {f₁ : PhaseSpace d l₁ → ℝ}
    {f₂ : PhaseSpace d l₂ → ℝ} (hf₁v : IsVelFPRegular f₁) (hf₁η : IsEtaFPRegular f₁)
    (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂) (hn₁ : numberDensity f₁ ≠ 0)
    (hn₂ : numberDensity f₂ ≠ 0) (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hn₁₂ : n₁₂ = numberDensity f₁) (hn₂₁ : n₂₁ = numberDensity f₂)
    (hu₁₂ : u₁₂ = interVel12 δ (meanVelocity f₁) (meanVelocity f₂))
    (hu₂₁ : u₂₁ = interVel21 m₁ m₂ ε δ (meanVelocity f₁) (meanVelocity f₂))
    (hbal₁ : ((d : ℝ) / 2) * numberDensity f₁ * Λ₁ =
      ((d : ℝ) / 2) * numberDensity f₁ * transTemp m₁ f₁ +
        ((l₁ : ℝ) / 2) * numberDensity f₁ * rotTemp m₁ f₁ -
        ((l₁ : ℝ) / 2) * numberDensity f₁ * Θ₁)
    (hbal₂ : ((d : ℝ) / 2) * numberDensity f₂ * Λ₂ =
      ((d : ℝ) / 2) * numberDensity f₂ * transTemp m₂ f₂ +
        ((l₂ : ℝ) / 2) * numberDensity f₂ * rotTemp m₂ f₂ -
        ((l₂ : ℝ) / 2) * numberDensity f₂ * Θ₂)
    (hE₁₂ : (d : ℝ) * Λ₁₂ + (l₁ : ℝ) * Θ₁₂ =
      interEnergy12 α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
        (meanVelocity f₁) (meanVelocity f₂))
    (hE₂₁ : (d : ℝ) * Λ₂₁ + (l₂ : ℝ) * Θ₂₁ =
      interEnergy21 m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
        (meanVelocity f₁) (meanVelocity f₂)) :
    energyFlux12 c₁₂ m₁ u₁₂ Λ₁₂ Θ₁₂ n₁₂ f₁ f₂ +
      energyFlux21 c₂₁ m₂ u₂₁ Λ₂₁ Θ₂₁ n₂₁ f₁ f₂ = 0 := by
  rw [energyFlux12_eq c₁₂ hm₁ hΛ₁₂ hΘ₁₂ hf₁v hf₁η hn₁ hη₁ hn₁₂ hu₁₂ hbal₁ hE₁₂,
    energyFlux21_eq c₂₁ m₁ ε δ hm₂ hΛ₂₁ hΘ₂₁ hf₂v hf₂η hn₂ hη₂ hn₂₁ hu₂₁ hbal₂,
    hc, hE₂₁, interEnergy21_apply]
  have hinner := inner_sub_add_inner_sub_eq_neg_norm_sq (meanVelocity f₁) (meanVelocity f₂)
  linear_combination c₂₁ * numberDensity f₁ * numberDensity f₂ * m₁ * ε * (1 - δ) * hinner

/-- Conservation of total energy for the full intra- and inter-species collision right-hand
sides. -/
theorem conservation_total_energy_rhs {d l₁ l₂ : ℕ} (c₁₁ c₂₂ : ℝ) {c₁₂ c₂₁ ε δ α γ m₁ m₂ : ℝ}
    (hc : c₁₂ = ε * c₂₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)}
    {Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ n₁₂ Λ₂₁ Θ₂₁ n₂₁ : ℝ} (hΛ₁ : 0 < Λ₁) (hΘ₁ : l₁ = 0 ∨ 0 < Θ₁)
    (hΛ₂ : 0 < Λ₂) (hΘ₂ : l₂ = 0 ∨ 0 < Θ₂) (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂)
    (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁) {f₁ : PhaseSpace d l₁ → ℝ}
    {f₂ : PhaseSpace d l₂ → ℝ} (hf₁v : IsVelFPRegular f₁) (hf₁η : IsEtaFPRegular f₁)
    (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂) (hn₁ : numberDensity f₁ ≠ 0)
    (hn₂ : numberDensity f₂ ≠ 0) (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hn₁₂ : n₁₂ = numberDensity f₁) (hn₂₁ : n₂₁ = numberDensity f₂)
    (hu₁₂ : u₁₂ = interVel12 δ (meanVelocity f₁) (meanVelocity f₂))
    (hu₂₁ : u₂₁ = interVel21 m₁ m₂ ε δ (meanVelocity f₁) (meanVelocity f₂))
    (hbal₁ : ((d : ℝ) / 2) * numberDensity f₁ * Λ₁ =
      ((d : ℝ) / 2) * numberDensity f₁ * transTemp m₁ f₁ +
        ((l₁ : ℝ) / 2) * numberDensity f₁ * rotTemp m₁ f₁ -
        ((l₁ : ℝ) / 2) * numberDensity f₁ * Θ₁)
    (hbal₂ : ((d : ℝ) / 2) * numberDensity f₂ * Λ₂ =
      ((d : ℝ) / 2) * numberDensity f₂ * transTemp m₂ f₂ +
        ((l₂ : ℝ) / 2) * numberDensity f₂ * rotTemp m₂ f₂ -
        ((l₂ : ℝ) / 2) * numberDensity f₂ * Θ₂)
    (hE₁₂ : (d : ℝ) * Λ₁₂ + (l₁ : ℝ) * Θ₁₂ =
      interEnergy12 α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
        (meanVelocity f₁) (meanVelocity f₂))
    (hE₂₁ : (d : ℝ) * Λ₂₁ + (l₂ : ℝ) * Θ₂₁ =
      interEnergy21 m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
        (meanVelocity f₁) (meanVelocity f₂)) :
    (∫ z : PhaseSpace d l₁, ((m₁ / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        fpCollisionRHS c₁₁ c₁₂ (numberDensity f₁) (numberDensity f₂) m₁ (meanVelocity f₁) u₁₂
          Λ₁ Θ₁ Λ₁₂ Θ₁₂ n₁₂ f₁ z) +
      (∫ z : PhaseSpace d l₂, ((m₂ / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        fpCollisionRHS c₂₂ c₂₁ (numberDensity f₂) (numberDensity f₁) m₂ (meanVelocity f₂) u₂₁
          Λ₂ Θ₂ Λ₂₁ Θ₂₁ n₂₁ f₂ z) = 0 := by
  rw [integral_fpCollisionRHS_energy c₁₁ c₁₂ (numberDensity f₂) hm₁ u₁₂ hΛ₁ hΘ₁ hΛ₁₂ hΘ₁₂
      hf₁v hf₁η hn₁ hη₁ hn₁₂ hbal₁,
    integral_fpCollisionRHS_energy c₂₂ c₂₁ (numberDensity f₁) hm₂ u₂₁ hΛ₂ hΘ₂ hΛ₂₁ hΘ₂₁
      hf₂v hf₂η hn₂ hη₂ hn₂₁ hbal₂,
    ← energyFlux12_apply, ← energyFlux21_apply]
  exact conservation_total_energy_inter hc hm₁ hm₂ hΛ₁₂ hΘ₁₂ hΛ₂₁ hΘ₂₁ hf₁v hf₁η hf₂v hf₂η
    hn₁ hn₂ hη₁ hη₂ hn₁₂ hn₂₁ hu₁₂ hu₂₁ hbal₁ hbal₂ hE₁₂ hE₂₁

end EnergyConservation

/-! ### 5. Energy-flux vanishing, equal-temperature specialization, and N-species mixtures -/

section Remarks

/-- Both inter-species energy fluxes vanish whenever the two species share the same mean
velocity and the same combined internal energy `d Λ₁ + l₁ Θ₁ = d Λ₂ + l₂ Θ₂`. -/
theorem energyFlux_eq_zero_of_eq_vel_energy {d l₁ l₂ : ℕ} {c₁₂ c₂₁ ε δ α γ m₁ m₂ : ℝ}
    (hc : c₁₂ = ε * c₂₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)}
    {Λ₁ Θ₁ Λ₂ Θ₂ Λ₁₂ Θ₁₂ n₁₂ Λ₂₁ Θ₂₁ n₂₁ : ℝ} (hΛ₁₂ : 0 < Λ₁₂) (hΘ₁₂ : l₁ = 0 ∨ 0 < Θ₁₂)
    (hΛ₂₁ : 0 < Λ₂₁) (hΘ₂₁ : l₂ = 0 ∨ 0 < Θ₂₁) {f₁ : PhaseSpace d l₁ → ℝ}
    {f₂ : PhaseSpace d l₂ → ℝ} (hf₁v : IsVelFPRegular f₁) (hf₁η : IsEtaFPRegular f₁)
    (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂) (hn₁ : numberDensity f₁ ≠ 0)
    (hn₂ : numberDensity f₂ ≠ 0) (hη₁ : meanInternal f₁ = 0) (hη₂ : meanInternal f₂ = 0)
    (hn₁₂ : n₁₂ = numberDensity f₁) (hn₂₁ : n₂₁ = numberDensity f₂)
    (hu₁₂ : u₁₂ = interVel12 δ (meanVelocity f₁) (meanVelocity f₂))
    (hu₂₁ : u₂₁ = interVel21 m₁ m₂ ε δ (meanVelocity f₁) (meanVelocity f₂))
    (hbal₁ : ((d : ℝ) / 2) * numberDensity f₁ * Λ₁ =
      ((d : ℝ) / 2) * numberDensity f₁ * transTemp m₁ f₁ +
        ((l₁ : ℝ) / 2) * numberDensity f₁ * rotTemp m₁ f₁ -
        ((l₁ : ℝ) / 2) * numberDensity f₁ * Θ₁)
    (hbal₂ : ((d : ℝ) / 2) * numberDensity f₂ * Λ₂ =
      ((d : ℝ) / 2) * numberDensity f₂ * transTemp m₂ f₂ +
        ((l₂ : ℝ) / 2) * numberDensity f₂ * rotTemp m₂ f₂ -
        ((l₂ : ℝ) / 2) * numberDensity f₂ * Θ₂)
    (hE₁₂ : (d : ℝ) * Λ₁₂ + (l₁ : ℝ) * Θ₁₂ =
      interEnergy12 α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
        (meanVelocity f₁) (meanVelocity f₂))
    (hE₂₁ : (d : ℝ) * Λ₂₁ + (l₂ : ℝ) * Θ₂₁ =
      interEnergy21 m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
        (meanVelocity f₁) (meanVelocity f₂))
    (hu_eq : meanVelocity f₁ = meanVelocity f₂)
    (hE_eq : (d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁ = (d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) :
    energyFlux12 c₁₂ m₁ u₁₂ Λ₁₂ Θ₁₂ n₁₂ f₁ f₂ = 0 ∧
      energyFlux21 c₂₁ m₂ u₂₁ Λ₂₁ Θ₂₁ n₂₁ f₁ f₂ = 0 := by
  have h1 : energyFlux12 c₁₂ m₁ u₁₂ Λ₁₂ Θ₁₂ n₁₂ f₁ f₂ = 0 := by
    rw [energyFlux12_eq c₁₂ hm₁ hΛ₁₂ hΘ₁₂ hf₁v hf₁η hn₁ hη₁ hn₁₂ hu₁₂ hbal₁ hE₁₂,
      hu_eq, hE_eq, sub_self, inner_zero_right, norm_zero]; ring
  have hsum := conservation_total_energy_inter hc hm₁ hm₂ hΛ₁₂ hΘ₁₂ hΛ₂₁ hΘ₂₁ hf₁v hf₁η
    hf₂v hf₂η hn₁ hn₂ hη₁ hη₂ hn₁₂ hn₂₁ hu₁₂ hu₂₁ hbal₁ hbal₂ hE₁₂ hE₂₁
  exact ⟨h1, by linarith⟩

/-- Equal-temperature specialization (`Λ₁₂ = Θ₁₂ = interTemp12` and `Λ₂₁ = Θ₂₁ = interTemp21`)
satisfies total energy conservation whenever `0 < d + l₁`, `0 < d + l₂`, `0 < T₁₂`, and
`0 < T₂₁`. -/
theorem detpar_total_energy_conservation {d l₁ l₂ : ℕ} (hdl₁ : 0 < d + l₁) (hdl₂ : 0 < d + l₂)
    {c₁₂ c₂₁ ε δ α γ m₁ m₂ : ℝ} (hc : c₁₂ = ε * c₂₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {u₁₂ u₂₁ : EuclideanSpace ℝ (Fin d)} {Λ₁ Θ₁ Λ₂ Θ₂ n₁₂ n₂₁ : ℝ}
    {f₁ : PhaseSpace d l₁ → ℝ} {f₂ : PhaseSpace d l₂ → ℝ} (hf₁v : IsVelFPRegular f₁)
    (hf₁η : IsEtaFPRegular f₁) (hf₂v : IsVelFPRegular f₂) (hf₂η : IsEtaFPRegular f₂)
    (hn₁ : numberDensity f₁ ≠ 0) (hn₂ : numberDensity f₂ ≠ 0) (hη₁ : meanInternal f₁ = 0)
    (hη₂ : meanInternal f₂ = 0) (hn₁₂ : n₁₂ = numberDensity f₁) (hn₂₁ : n₂₁ = numberDensity f₂)
    (hu₁₂ : u₁₂ = interVel12 δ (meanVelocity f₁) (meanVelocity f₂))
    (hu₂₁ : u₂₁ = interVel21 m₁ m₂ ε δ (meanVelocity f₁) (meanVelocity f₂))
    (hbal₁ : ((d : ℝ) / 2) * numberDensity f₁ * Λ₁ =
      ((d : ℝ) / 2) * numberDensity f₁ * transTemp m₁ f₁ +
        ((l₁ : ℝ) / 2) * numberDensity f₁ * rotTemp m₁ f₁ -
        ((l₁ : ℝ) / 2) * numberDensity f₁ * Θ₁)
    (hbal₂ : ((d : ℝ) / 2) * numberDensity f₂ * Λ₂ =
      ((d : ℝ) / 2) * numberDensity f₂ * transTemp m₂ f₂ +
        ((l₂ : ℝ) / 2) * numberDensity f₂ * rotTemp m₂ f₂ -
        ((l₂ : ℝ) / 2) * numberDensity f₂ * Θ₂)
    (hT₁₂ : 0 < interTemp12 d l₁ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁)
      ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (meanVelocity f₁) (meanVelocity f₂))
    (hT₂₁ : 0 < interTemp21 d l₂ m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁)
      ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (meanVelocity f₁) (meanVelocity f₂)) :
    energyFlux12 c₁₂ m₁ u₁₂
        (interTemp12 d l₁ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
          (meanVelocity f₁) (meanVelocity f₂))
        (interTemp12 d l₁ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁) ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂)
          (meanVelocity f₁) (meanVelocity f₂)) n₁₂ f₁ f₂ +
      energyFlux21 c₂₁ m₂ u₂₁
        (interTemp21 d l₂ m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁)
          ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (meanVelocity f₁) (meanVelocity f₂))
        (interTemp21 d l₂ m₁ ε δ α γ ((d : ℝ) * Λ₁ + (l₁ : ℝ) * Θ₁)
          ((d : ℝ) * Λ₂ + (l₂ : ℝ) * Θ₂) (meanVelocity f₁) (meanVelocity f₂)) n₂₁ f₁ f₂ = 0 := by
  refine conservation_total_energy_inter (α := α) (γ := γ) hc hm₁ hm₂ hT₁₂ (Or.inr hT₁₂) hT₂₁
    (Or.inr hT₂₁) hf₁v hf₁η hf₂v hf₂η hn₁ hn₂ hη₁ hη₂ hn₁₂ hn₂₁ hu₁₂ hu₂₁ hbal₁ hbal₂ ?_ ?_
  · rw [← add_mul, d_add_l_mul_interTemp12 hdl₁]
  · rw [← add_mul, d_add_l_mul_interTemp21 hdl₂]

private lemma sum_sum_eq_zero_of_skew {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Fin N → Fin N → V) (hdiag : ∀ i, A i i = 0)
    (hsym : ∀ i j, i ≠ j → A i j + A j i = 0) :
    ∑ i : Fin N, ∑ j : Fin N, A i j = 0 := by
  have hall : ∀ i j, A i j + A j i = 0 := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hne
    · rw [hdiag, add_zero]
    · exact hsym i j hne
  have h2 : (2 : ℝ) • (∑ i : Fin N, ∑ j : Fin N, A i j) = 0 := by
    rw [two_smul]
    calc (∑ i, ∑ j, A i j) + ∑ i, ∑ j, A i j
        = (∑ i, ∑ j, A i j) + ∑ i, ∑ j, A j i := by rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, (A i j + A j i) := by simp_rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hall]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Total momentum conservation for a general `N`-species mixture with binary interactions. -/
theorem nSpecies_total_momentum_conservation {d N : ℕ} {l : Fin N → ℕ}
    (m : Fin N → ℝ) (Q : (i j : Fin N) → PhaseSpace d (l i) → ℝ)
    (hint : ∀ i j, Integrable (fun z : PhaseSpace d (l i) ↦ Q i j z • z.1))
    (hself : ∀ i, ∫ z : PhaseSpace d (l i), Q i i z • z.1 = 0)
    (hpair : ∀ i j, i ≠ j →
      m i • (∫ z : PhaseSpace d (l i), Q i j z • z.1) +
        m j • (∫ z : PhaseSpace d (l j), Q j i z • z.1) = 0) :
    ∑ i : Fin N, m i • (∫ z : PhaseSpace d (l i), (∑ j : Fin N, Q i j z) • z.1) = 0 := by
  have hrew : ∀ i : Fin N,
      m i • (∫ z : PhaseSpace d (l i), (∑ j : Fin N, Q i j z) • z.1) =
        ∑ j : Fin N, m i • (∫ z : PhaseSpace d (l i), Q i j z • z.1) := fun i ↦ by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Finset.sum_smul ..),
      integral_finsetSum Finset.univ (fun j _ ↦ hint i j), Finset.smul_sum]
  simp_rw [hrew]
  exact sum_sum_eq_zero_of_skew (fun i j ↦ m i • ∫ z : PhaseSpace d (l i), Q i j z • z.1)
    (fun i ↦ by rw [hself i, smul_zero]) hpair

/-- Total energy conservation for a general `N`-species mixture with binary interactions. -/
theorem nSpecies_total_energy_conservation {d N : ℕ} {l : Fin N → ℕ}
    (m : Fin N → ℝ) (Q : (i j : Fin N) → PhaseSpace d (l i) → ℝ)
    (hint : ∀ i j, Integrable (fun z : PhaseSpace d (l i) ↦
      ((m i / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * Q i j z))
    (hself : ∀ i, ∫ z : PhaseSpace d (l i),
      ((m i / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * Q i i z = 0)
    (hpair : ∀ i j, i ≠ j →
      (∫ z : PhaseSpace d (l i), ((m i / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * Q i j z) +
        (∫ z : PhaseSpace d (l j), ((m j / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * Q j i z) = 0) :
    ∑ i : Fin N, ∫ z : PhaseSpace d (l i),
      ((m i / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * (∑ j : Fin N, Q i j z) = 0 := by
  have hrew : ∀ i : Fin N,
      ∫ z : PhaseSpace d (l i),
          ((m i / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * (∑ j : Fin N, Q i j z) =
        ∑ j : Fin N, ∫ z : PhaseSpace d (l i),
          ((m i / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * Q i j z := fun i ↦ by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Finset.mul_sum ..),
      integral_finsetSum Finset.univ (fun j _ ↦ hint i j)]
  simp_rw [hrew]
  exact sum_sum_eq_zero_of_skew
    (fun i j ↦ ∫ z : PhaseSpace d (l i), ((m i / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * Q i j z)
    hself hpair

/-- Instantiation of `nSpecies_total_momentum_conservation` for an `N`-species polyatomic
Fokker–Planck mixture using the binary two-species velocity parametrization on every pair
`i < j`. -/
theorem nSpecies_fp_total_momentum_conservation {d N : ℕ} {l : Fin N → ℕ}
    (c ε δ : Fin N → Fin N → ℝ) (m : Fin N → ℝ)
    (uPair : Fin N → Fin N → EuclideanSpace ℝ (Fin d))
    (ΛPair ΘPair nPair : Fin N → Fin N → ℝ) (f : (i : Fin N) → PhaseSpace d (l i) → ℝ)
    (hm : ∀ i, 0 < m i) (hfv : ∀ i, IsVelFPRegular (f i)) (hfη : ∀ i, IsEtaFPRegular (f i))
    (hn : ∀ i, numberDensity (f i) ≠ 0) (hΛ : ∀ i j, 0 < ΛPair i j)
    (hΘ : ∀ i j, l i = 0 ∨ 0 < ΘPair i j) (hnPair : ∀ i j, nPair i j = numberDensity (f i))
    (huDiag : ∀ i, uPair i i = meanVelocity (f i))
    (hc : ∀ i j, i < j → c i j = ε i j * c j i)
    (hu_lt : ∀ i j, i < j →
      uPair i j = interVel12 (δ i j) (meanVelocity (f i)) (meanVelocity (f j)))
    (hu_gt : ∀ i j, i < j →
      uPair j i = interVel21 (m i) (m j) (ε i j) (δ i j)
        (meanVelocity (f i)) (meanVelocity (f j))) :
    ∑ i : Fin N, m i • (∫ z : PhaseSpace d (l i),
      (∑ j : Fin N, fpCollisionTerm (c i j) (numberDensity (f j)) (m i) (uPair i j)
        (ΛPair i j) (ΘPair i j) (nPair i j) (f i) z) • z.1) = 0 := by
  refine nSpecies_total_momentum_conservation m
    (fun i j ↦ fpCollisionTerm (c i j) (numberDensity (f j)) (m i) (uPair i j)
      (ΛPair i j) (ΘPair i j) (nPair i j) (f i))
    (fun i j ↦ integrable_fpCollisionTerm_vel (c i j) (numberDensity (f j)) (hm i) (uPair i j)
      (hnPair i j ▸ hn i) (hΛ i j) (hΘ i j) (hfv i) (hfη i))
    (fun i ↦ by
      rw [integral_fpCollisionTerm_vel_centered (c i i) (numberDensity (f i)) (hm i) (uPair i i)
        (hnPair i i ▸ hn i) (hΛ i i) (hΘ i i) (hfv i) (hfη i) (hn i),
        huDiag i, sub_self, smul_zero])
    (fun i j hne ↦ ?_)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact conservation_momentum_inter (hc i j hlt) (hm i) (hm j) (hΛ i j) (hΘ i j)
      (hΛ j i) (hΘ j i) (hfv i) (hfη i) (hfv j) (hfη j) (hn i) (hn j)
      (hnPair i j) (hnPair j i) (hu_lt i j hlt) (hu_gt i j hlt)
  · rw [add_comm]
    exact conservation_momentum_inter (hc j i hgt) (hm j) (hm i) (hΛ j i) (hΘ j i)
      (hΛ i j) (hΘ i j) (hfv j) (hfη j) (hfv i) (hfη i) (hn j) (hn i)
      (hnPair j i) (hnPair i j) (hu_lt j i hgt) (hu_gt j i hgt)

/-- Instantiation of `nSpecies_total_energy_conservation` for an `N`-species polyatomic
Fokker–Planck mixture using the binary two-species velocity and internal-energy parametrization
on every pair `i < j`. -/
theorem nSpecies_fp_total_energy_conservation {d N : ℕ} {l : Fin N → ℕ}
    (c ε δ α γ : Fin N → Fin N → ℝ) (m : Fin N → ℝ)
    (uPair : Fin N → Fin N → EuclideanSpace ℝ (Fin d))
    (ΛPair ΘPair nPair : Fin N → Fin N → ℝ) (f : (i : Fin N) → PhaseSpace d (l i) → ℝ)
    (hm : ∀ i, 0 < m i) (hfv : ∀ i, IsVelFPRegular (f i)) (hfη : ∀ i, IsEtaFPRegular (f i))
    (hn : ∀ i, numberDensity (f i) ≠ 0) (hη : ∀ i, meanInternal (f i) = 0)
    (hΛ : ∀ i j, 0 < ΛPair i j) (hΘ : ∀ i j, l i = 0 ∨ 0 < ΘPair i j)
    (hnPair : ∀ i j, nPair i j = numberDensity (f i))
    (huDiag : ∀ i, uPair i i = meanVelocity (f i))
    (hbal : ∀ i, ((d : ℝ) / 2) * numberDensity (f i) * ΛPair i i =
      ((d : ℝ) / 2) * numberDensity (f i) * transTemp (m i) (f i) +
        ((l i : ℝ) / 2) * numberDensity (f i) * rotTemp (m i) (f i) -
        ((l i : ℝ) / 2) * numberDensity (f i) * ΘPair i i)
    (hc : ∀ i j, i < j → c i j = ε i j * c j i)
    (hu_lt : ∀ i j, i < j →
      uPair i j = interVel12 (δ i j) (meanVelocity (f i)) (meanVelocity (f j)))
    (hu_gt : ∀ i j, i < j →
      uPair j i = interVel21 (m i) (m j) (ε i j) (δ i j)
        (meanVelocity (f i)) (meanVelocity (f j)))
    (hE_lt : ∀ i j, i < j →
      (d : ℝ) * ΛPair i j + (l i : ℝ) * ΘPair i j =
        interEnergy12 (α i j) (γ i j) ((d : ℝ) * ΛPair i i + (l i : ℝ) * ΘPair i i)
          ((d : ℝ) * ΛPair j j + (l j : ℝ) * ΘPair j j) (meanVelocity (f i)) (meanVelocity (f j)))
    (hE_gt : ∀ i j, i < j →
      (d : ℝ) * ΛPair j i + (l j : ℝ) * ΘPair j i =
        interEnergy21 (m i) (ε i j) (δ i j) (α i j) (γ i j)
          ((d : ℝ) * ΛPair i i + (l i : ℝ) * ΘPair i i)
          ((d : ℝ) * ΛPair j j + (l j : ℝ) * ΘPair j j)
          (meanVelocity (f i)) (meanVelocity (f j))) :
    ∑ i : Fin N, ∫ z : PhaseSpace d (l i),
      ((m i / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        (∑ j : Fin N, fpCollisionTerm (c i j) (numberDensity (f j)) (m i) (uPair i j)
          (ΛPair i j) (ΘPair i j) (nPair i j) (f i) z) = 0 := by
  refine nSpecies_total_energy_conservation m
    (fun i j ↦ fpCollisionTerm (c i j) (numberDensity (f j)) (m i) (uPair i j)
      (ΛPair i j) (ΘPair i j) (nPair i j) (f i))
    (fun i j ↦ integrable_fpCollisionTerm_energy (c i j) (numberDensity (f j)) (hm i) (uPair i j)
      (hnPair i j ▸ hn i) (hΛ i j) (hΘ i j) (hfv i) (hfη i))
    (fun i ↦ by
      rw [huDiag i, hnPair i i]
      exact (integral_fpCollisionTerm_intra_conserves (c i i) (hm i) (hΛ i i) (hΘ i i)
        (hfv i) (hfη i) (hn i) (hη i) (hbal i)).2.2)
    (fun i j hne ↦ ?_)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa only [energyFlux12_apply, energyFlux21_apply] using
      conservation_total_energy_inter (hc i j hlt) (hm i) (hm j) (hΛ i j) (hΘ i j)
        (hΛ j i) (hΘ j i) (hfv i) (hfη i) (hfv j) (hfη j) (hn i) (hn j) (hη i) (hη j)
        (hnPair i j) (hnPair j i) (hu_lt i j hlt) (hu_gt i j hlt) (hbal i) (hbal j)
        (hE_lt i j hlt) (hE_gt i j hlt)
  · rw [add_comm]
    simpa only [energyFlux12_apply, energyFlux21_apply] using
      conservation_total_energy_inter (hc j i hgt) (hm j) (hm i) (hΛ j i) (hΘ j i)
        (hΛ i j) (hΘ i j) (hfv j) (hfη j) (hfv i) (hfη i) (hn j) (hn i) (hη j) (hη i)
        (hnPair j i) (hnPair i j) (hu_lt j i hgt) (hu_gt j i hgt) (hbal j) (hbal i)
        (hE_lt j i hgt) (hE_gt j i hgt)

end Remarks

end Papers.arxiv_2501_04029

end
