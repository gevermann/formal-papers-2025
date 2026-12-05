module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, Ronojoy Adhikari,
   "Elastohydrodynamic instabilities of a soft robotic arm in a viscous fluid", arXiv:2510.18125
   (v2), https://arxiv.org/abs/2510.18125, DOI: https://doi.org/10.1103/c914-x8r2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SpecialEuclidean2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Cosserat Rod Kinematics, Viscous Elastohydrodynamics, and Energy Balance

Formalization of Sections II--IV and Appendix A of Mohamed Warda and Ronojoy Adhikari,
*Elastohydrodynamic instabilities of a soft robotic arm in a viscous fluid*,
`arXiv:2510.18125v2` (`DOI: 10.1103/c914-x8r2`).

## Main declarations

* `Papers.arxiv_2510_18125.RodConstitutiveParams`, `Papers.arxiv_2510_18125.stiffOp`,
  `Papers.arxiv_2510_18125.fricOp`, `Papers.arxiv_2510_18125.invFricOp`,
  `Papers.arxiv_2510_18125.gammaInner`.
* `Papers.arxiv_2510_18125.refDeformation`, `Papers.arxiv_2510_18125.strain`,
  `Papers.arxiv_2510_18125.stressLaw`, `Papers.arxiv_2510_18125.bodyForceLaw`,
  `Papers.arxiv_2510_18125.elasticEnergy`, `Papers.arxiv_2510_18125.elasticEnergy_eq`.
* `Papers.arxiv_2510_18125.IsOverdampedBalance`,
  `Papers.arxiv_2510_18125.clamped_implies_covariant_neumann`,
  `Papers.arxiv_2510_18125.compatibility_propagation_angle`.
* `Papers.arxiv_2510_18125.followerStress`,
  `Papers.arxiv_2510_18125.energy_rate_follower_force`,
  `Papers.arxiv_2510_18125.energy_rate_follower_force_le`,
  `Papers.arxiv_2510_18125.energy_dissipative_zero_force`.

## Source correspondence

* `manuscript.tex` (`arXiv:2510.18125v2`):
  - Section II (Eqs. (1)--(5)): `arcLengthElement`, `IsOverdampedBalance`.
  - Section III (Eqs. (6)--(15)): `refDeformation`, `strain`, `RodConstitutiveParams`, `stiffOp`,
    `fricOp`, `invFricOp`, `stressLaw`, `bodyForceLaw`, `elasticEnergy`, `elasticEnergy_eq`,
    `isOverdampedBalance_iff`, `clamped_implies_covariant_neumann`,
    `compatibility_propagation_angle`.
  - Section IV (Eqs. (16)--(17)): `followerStress`,
    `energy_rate_follower_force`, `energy_rate_follower_force_le`,
    `energy_dissipative_zero_force`.
  - Appendix A (Eq. (54)): `gammaInner`, `gammaInner_symm`, `gammaInner_nonneg`.
-/

public section

namespace Papers.arxiv_2510_18125

open PaperLib.SpecialEuclidean2

/-! ### Section 1: Constitutive Tensors and Friction Metric on $\mathfrak{se}(2)$ -/

/-- Constitutive stiffness moduli $(k_1, k_2, k_3)$, viscous drag coefficients
$(\gamma_1, \gamma_2, \gamma_3)$, and rest length $L > 0$ of a planar Cosserat rod. -/
@[ext]
structure RodConstitutiveParams where
  /-- Extensional stiffness modulus $k_1 > 0$. -/
  k₁ : ℝ
  /-- Shear stiffness modulus $k_2 > 0$. -/
  k₂ : ℝ
  /-- Bending stiffness modulus $k_3 > 0$. -/
  k₃ : ℝ
  /-- Tangential viscous drag coefficient $\gamma_1 > 0$. -/
  γ₁ : ℝ
  /-- Normal viscous drag coefficient $\gamma_2 > 0$. -/
  γ₂ : ℝ
  /-- Rotational viscous drag coefficient $\gamma_3 > 0$. -/
  γ₃ : ℝ
  /-- Stress-free rest length $L > 0$. -/
  L : ℝ
  /-- Positivity of extensional stiffness. -/
  hk₁ : 0 < k₁
  /-- Positivity of shear stiffness. -/
  hk₂ : 0 < k₂
  /-- Positivity of bending stiffness. -/
  hk₃ : 0 < k₃
  /-- Positivity of tangential drag. -/
  hγ₁ : 0 < γ₁
  /-- Positivity of normal drag. -/
  hγ₂ : 0 < γ₂
  /-- Positivity of rotational drag. -/
  hγ₃ : 0 < γ₃
  /-- Positivity of rest length. -/
  hL : 0 < L

/-- Intended-domain witness corresponding to the shearable parameter regime in Table II
(Table I in `v1`; $(\tilde{k}_1, \tilde{k}_2, \tilde{\gamma}_3) = (10^4, 10^2, 10^{-2})$
with $L = 1$). -/
noncomputable def stdShearableRod : RodConstitutiveParams where
  k₁ := 10000
  k₂ := 100
  k₃ := 1
  γ₁ := 1
  γ₂ := 1
  γ₃ := 1 / 100
  L := 1
  hk₁ := by norm_num
  hk₂ := by norm_num
  hk₃ := by norm_num
  hγ₁ := by norm_num
  hγ₂ := by norm_num
  hγ₃ := by norm_num
  hL := by norm_num

/-- Diagonal stiffness tensor $K = \mathrm{diag}(k_1, k_2, k_3)$ mapping strain in
$\mathfrak{se}(2)$ to generalized stress in $\mathfrak{se}(2)^*$. -/
def stiffOp (P : RodConstitutiveParams) (E : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.k₁ * E 0, P.k₂ * E 1, P.k₃ * E 2]

@[simp]
theorem stiffOp_zero (P : RodConstitutiveParams) (E : Fin 3 → ℝ) :
    stiffOp P E 0 = P.k₁ * E 0 := by rfl

@[simp]
theorem stiffOp_one (P : RodConstitutiveParams) (E : Fin 3 → ℝ) :
    stiffOp P E 1 = P.k₂ * E 1 := by rfl

@[simp]
theorem stiffOp_two (P : RodConstitutiveParams) (E : Fin 3 → ℝ) :
    stiffOp P E 2 = P.k₃ * E 2 := by rfl

/-- Diagonal viscous friction tensor $\Gamma = \mathrm{diag}(\gamma_1, \gamma_2, \gamma_3)$
mapping body velocity in $\mathfrak{se}(2)$ to drag in $\mathfrak{se}(2)^*$. -/
def fricOp (P : RodConstitutiveParams) (V : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.γ₁ * V 0, P.γ₂ * V 1, P.γ₃ * V 2]

@[simp]
theorem fricOp_zero (P : RodConstitutiveParams) (V : Fin 3 → ℝ) :
    fricOp P V 0 = P.γ₁ * V 0 := by rfl

@[simp]
theorem fricOp_one (P : RodConstitutiveParams) (V : Fin 3 → ℝ) :
    fricOp P V 1 = P.γ₂ * V 1 := by rfl

@[simp]
theorem fricOp_two (P : RodConstitutiveParams) (V : Fin 3 → ℝ) :
    fricOp P V 2 = P.γ₃ * V 2 := by rfl

/-- Inverse friction tensor $\Gamma^{-1} = \mathrm{diag}(\gamma_1^{-1}, \gamma_2^{-1},
\gamma_3^{-1})$. -/
noncomputable def invFricOp (P : RodConstitutiveParams) (j : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![j 0 / P.γ₁, j 1 / P.γ₂, j 2 / P.γ₃]

@[simp]
theorem invFricOp_zero (P : RodConstitutiveParams) (j : Fin 3 → ℝ) :
    invFricOp P j 0 = j 0 / P.γ₁ := by rfl

@[simp]
theorem invFricOp_one (P : RodConstitutiveParams) (j : Fin 3 → ℝ) :
    invFricOp P j 1 = j 1 / P.γ₂ := by rfl

@[simp]
theorem invFricOp_two (P : RodConstitutiveParams) (j : Fin 3 → ℝ) :
    invFricOp P j 2 = j 2 / P.γ₃ := by rfl

/-- `invFricOp` is a right inverse to `fricOp`. -/
@[simp]
theorem fricOp_invFricOp (P : RodConstitutiveParams) (j : Fin 3 → ℝ) :
    fricOp P (invFricOp P j) = j := by
  ext i
  fin_cases i
  · change P.γ₁ * (j 0 / P.γ₁) = j 0
    exact mul_div_cancel₀ _ (ne_of_gt P.hγ₁)
  · change P.γ₂ * (j 1 / P.γ₂) = j 1
    exact mul_div_cancel₀ _ (ne_of_gt P.hγ₂)
  · change P.γ₃ * (j 2 / P.γ₃) = j 2
    exact mul_div_cancel₀ _ (ne_of_gt P.hγ₃)

/-- `invFricOp` is a left inverse to `fricOp`. -/
@[simp]
theorem invFricOp_fricOp (P : RodConstitutiveParams) (V : Fin 3 → ℝ) :
    invFricOp P (fricOp P V) = V := by
  ext i
  fin_cases i
  · change (P.γ₁ * V 0) / P.γ₁ = V 0
    exact mul_div_cancel_left₀ _ (ne_of_gt P.hγ₁)
  · change (P.γ₂ * V 1) / P.γ₂ = V 1
    exact mul_div_cancel_left₀ _ (ne_of_gt P.hγ₂)
  · change (P.γ₃ * V 2) / P.γ₃ = V 2
    exact mul_div_cancel_left₀ _ (ne_of_gt P.hγ₃)

/-- Metric inner product $X \cdot Y = \langle \Gamma X, Y \rangle$ on $\mathfrak{se}(2)$ induced
by the viscous friction tensor $\Gamma$ (Appendix A, Eq. (54)). -/
def gammaInner (P : RodConstitutiveParams) (X Y : Fin 3 → ℝ) : ℝ :=
  pairing (fricOp P X) Y

/-- Symmetry of the friction inner product $\langle \Gamma X, Y \rangle =
\langle \Gamma Y, X \rangle$. -/
theorem gammaInner_symm (P : RodConstitutiveParams) (X Y : Fin 3 → ℝ) :
    gammaInner P X Y = gammaInner P Y X := by
  simp only [gammaInner, pairing_def, fricOp_zero, fricOp_one, fricOp_two]
  ring

/-- Positive semi-definiteness $\langle \Gamma V, V \rangle \geq 0$ of viscous dissipation. -/
theorem gammaInner_nonneg (P : RodConstitutiveParams) (V : Fin 3 → ℝ) :
    0 ≤ gammaInner P V V := by
  simp only [gammaInner, pairing_def, fricOp_zero, fricOp_one, fricOp_two]
  have h0 : 0 ≤ P.γ₁ * V 0 * V 0 := by
    have : P.γ₁ * V 0 * V 0 = P.γ₁ * (V 0 * V 0) := by ring
    rw [this]; exact mul_nonneg (le_of_lt P.hγ₁) (mul_self_nonneg (V 0))
  have h1 : 0 ≤ P.γ₂ * V 1 * V 1 := by
    have : P.γ₂ * V 1 * V 1 = P.γ₂ * (V 1 * V 1) := by ring
    rw [this]; exact mul_nonneg (le_of_lt P.hγ₂) (mul_self_nonneg (V 1))
  have h2 : 0 ≤ P.γ₃ * V 2 * V 2 := by
    have : P.γ₃ * V 2 * V 2 = P.γ₃ * (V 2 * V 2) := by ring
    rw [this]; exact mul_nonneg (le_of_lt P.hγ₃) (mul_self_nonneg (V 2))
  linarith

/-! ### Section 2: Reference Configuration, Strain, Energy, and Overdamped Dynamics -/

/-- Reference deformation $\bar{E} = (1, 0, 0)$ of a straight, unstretched, unsheared, and
unbent planar Cosserat rod (Eq. (6)). -/
def refDeformation : Fin 3 → ℝ :=
  ![1, 0, 0]

@[simp]
theorem refDeformation_zero : refDeformation 0 = 1 := by rfl

@[simp]
theorem refDeformation_one : refDeformation 1 = 0 := by rfl

@[simp]
theorem refDeformation_two : refDeformation 2 = 0 := by rfl

/-- Strain vector $E - \bar{E} = (h_1 - 1, h_2, \Pi)$ relative to the stress-free reference
configuration. -/
def strain (E : Fin 3 → ℝ) : Fin 3 → ℝ :=
  E - refDeformation

@[simp]
theorem strain_zero (E : Fin 3 → ℝ) : strain E 0 = E 0 - 1 := by rfl

@[simp]
theorem strain_one (E : Fin 3 → ℝ) : strain E 1 = E 1 := by
  change E 1 - 0 = E 1; ring

@[simp]
theorem strain_two (E : Fin 3 → ℝ) : strain E 2 = E 2 := by
  change E 2 - 0 = E 2; ring

/-- Arc-length density $ds/du = \sqrt{h_1^2 + h_2^2}$ along the centerline (Section II). -/
noncomputable def arcLengthElement (E : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (E 0 ^ 2 + E 1 ^ 2)

/-- Linear elastic constitutive law $\Sigma = K(E - \bar{E})$ (Eq. (7)). -/
def stressLaw (P : RodConstitutiveParams) (E : Fin 3 → ℝ) : Fin 3 → ℝ :=
  stiffOp P (strain E)

@[simp]
theorem stressLaw_zero (P : RodConstitutiveParams) (E : Fin 3 → ℝ) :
    stressLaw P E 0 = P.k₁ * (E 0 - 1) := by
  change P.k₁ * strain E 0 = P.k₁ * (E 0 - 1)
  rw [strain_zero]

@[simp]
theorem stressLaw_one (P : RodConstitutiveParams) (E : Fin 3 → ℝ) :
    stressLaw P E 1 = P.k₂ * E 1 := by
  change P.k₂ * strain E 1 = P.k₂ * E 1
  rw [strain_one]

@[simp]
theorem stressLaw_two (P : RodConstitutiveParams) (E : Fin 3 → ℝ) :
    stressLaw P E 2 = P.k₃ * E 2 := by
  change P.k₃ * strain E 2 = P.k₃ * E 2
  rw [strain_two]

/-- Linear Stokes drag constitutive law $j = -\Gamma V$ (Eq. (7)). -/
def bodyForceLaw (P : RodConstitutiveParams) (V : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -fricOp P V

@[simp]
theorem bodyForceLaw_zero (P : RodConstitutiveParams) (V : Fin 3 → ℝ) :
    bodyForceLaw P V 0 = -(P.γ₁ * V 0) := by rfl

@[simp]
theorem bodyForceLaw_one (P : RodConstitutiveParams) (V : Fin 3 → ℝ) :
    bodyForceLaw P V 1 = -(P.γ₂ * V 1) := by rfl

@[simp]
theorem bodyForceLaw_two (P : RodConstitutiveParams) (V : Fin 3 → ℝ) :
    bodyForceLaw P V 2 = -(P.γ₃ * V 2) := by rfl

/-- Elastic strain energy functional $\mathcal{U}[E] =
\frac{1}{2}\int_0^L \langle K(E - \bar{E}), E - \bar{E} \rangle\,du$ (Eq. (9)). -/
noncomputable def elasticEnergy (P : RodConstitutiveParams) (E : ℝ → Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in 0..P.L, pairing (stressLaw P (E u)) (strain (E u))

/-- Explicit component formula $\mathcal{U}[E] =
\frac{1}{2}\int_0^L \bigl(k_1 (h_1 - 1)^2 + k_2 h_2^2 + k_3 \Pi^2\bigr)\,du$ (Eq. (9)). -/
theorem elasticEnergy_eq (P : RodConstitutiveParams) (E : ℝ → Fin 3 → ℝ) :
    elasticEnergy P E =
      (1 / 2 : ℝ) * ∫ u in 0..P.L,
        (P.k₁ * (E u 0 - 1) ^ 2 + P.k₂ * (E u 1) ^ 2 + P.k₃ * (E u 2) ^ 2) := by
  simp only [elasticEnergy, pairing_def, stressLaw_zero, stressLaw_one, stressLaw_two,
    strain_zero, strain_one, strain_two]
  congr 2
  ext u
  ring

/-- Pointwise overdamped covariant force-torque balance law
$\mathcal{D}_E^* \Sigma + j = 0$ (Eq. (5)). -/
def IsOverdampedBalance (P : RodConstitutiveParams) (E dStress V : Fin 3 → ℝ) : Prop :=
  coadDeriv E (stressLaw P E) dStress + bodyForceLaw P V = 0

/-- Equivalence of the overdamped balance law with the shape-to-velocity map
$\Gamma V = \mathcal{D}_E^*[K(E - \bar{E})]$ (Eq. (10)). -/
theorem isOverdampedBalance_iff (P : RodConstitutiveParams) (E dStress V : Fin 3 → ℝ) :
    IsOverdampedBalance P E dStress V ↔
      fricOp P V = coadDeriv E (stressLaw P E) dStress := by
  unfold IsOverdampedBalance bodyForceLaw
  constructor
  · intro h
    have h1 := congr_arg (· + fricOp P V) h
    have h2 : coadDeriv E (stressLaw P E) dStress = fricOp P V := by
      simpa [sub_eq_add_neg, add_assoc] using h1
    exact h2.symm
  · intro h
    rw [h]
    exact add_neg_cancel _

/-- Clamping at $u = 0$ ($V(0, t) = 0$) combined with the overdamped balance law yields the
covariant Neumann boundary condition $\mathcal{D}_E^* \Sigma(0, t) = 0$ (Eq. (15)). -/
theorem clamped_implies_covariant_neumann (P : RodConstitutiveParams) {E₀ dStress₀ V₀ : Fin 3 → ℝ}
    (hbal : IsOverdampedBalance P E₀ dStress₀ V₀) (hclamp : V₀ = 0) :
    coadDeriv E₀ (stressLaw P E₀) dStress₀ = 0 := by
  rw [isOverdampedBalance_iff, hclamp] at hbal
  rw [← hbal]
  ext i; fin_cases i <;> simp [fricOp]

/-- Compatibility propagation for the frame rotation angle: if $\partial_t \theta = \Omega$,
$\partial_t \Pi = \partial_u \Omega$, and $\partial_u \theta(u, 0) = \Pi(u, 0)$, then
$\partial_u \theta(u, t) = \Pi(u, t)$ for all $t$ (Section III, Eq. (14)). -/
theorem compatibility_propagation_angle {θu κ : ℝ → ℝ} {dΩ : ℝ}
    (hθu : ∀ t, HasDerivAt θu dΩ t)
    (hκ : ∀ t, HasDerivAt κ dΩ t)
    (hinit : θu 0 = κ 0) :
    ∀ t, θu t = κ t := by
  have hdiff : ∀ t, HasDerivAt (fun τ ↦ θu τ - κ τ) 0 t := by
    intro t
    have h1 : HasDerivAt (fun τ ↦ θu τ - κ τ) (dΩ - dΩ) t := (hθu t).sub (hκ t)
    exact h1.congr_deriv (sub_self dΩ)
  intro t
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun τ _ ↦ hdiff τ) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  linarith

/-! ### Section 3: Follower-Force Boundary Condition and Energy Dissipation Balance -/

/-- Terminal follower-force generalized stress $\Sigma(L, t) = (-F, 0, 0)$ (Eq. (16)). -/
def followerStress (F : ℝ) : Fin 3 → ℝ :=
  ![-F, 0, 0]

@[simp]
theorem followerStress_zero (F : ℝ) : followerStress F 0 = -F := by rfl

@[simp]
theorem followerStress_one (F : ℝ) : followerStress F 1 = 0 := by rfl

@[simp]
theorem followerStress_two (F : ℝ) : followerStress F 2 = 0 := by rfl

/-- Instantaneous elastic energy rate identity under clamped boundary condition $V(0) = 0$ and
terminal follower force $\Sigma(L) = (-F, 0, 0)$ (Eq. (17)):
$\int_0^L \langle \Sigma, \partial_t E \rangle\,du =
-F\,v_1(L) - \int_0^L \langle \Gamma V, V \rangle\,du$. -/
theorem energy_rate_follower_force (P : RodConstitutiveParams) (F : ℝ)
    {E dEt dStressu V dVu : ℝ → Fin 3 → ℝ}
    (hcompat : ∀ u ∈ Set.Icc 0 P.L, dEt u = covDeriv (E u) (V u) (dVu u))
    (hbal : ∀ u ∈ Set.Icc 0 P.L, IsOverdampedBalance P (E u) (dStressu u) (V u))
    (hclamp : V 0 = 0)
    (htip : stressLaw P (E P.L) = followerStress F)
    (hStress : ∀ u ∈ Set.Icc 0 P.L, ∀ i,
      HasDerivAt (fun s ↦ stressLaw P (E s) i) (dStressu u i) u)
    (hV : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ V s i) (dVu u i) u)
    (hint_ibp : IntervalIntegrable
      (fun u ↦ pairing (coadDeriv (E u) (stressLaw P (E u)) (dStressu u)) (V u) +
        pairing (stressLaw P (E u)) (covDeriv (E u) (V u) (dVu u))) MeasureTheory.volume 0 P.L)
    (hint_diss : IntervalIntegrable (fun u ↦ gammaInner P (V u) (V u))
      MeasureTheory.volume 0 P.L)
    (hint_rate : IntervalIntegrable (fun u ↦ pairing (stressLaw P (E u)) (dEt u))
      MeasureTheory.volume 0 P.L) :
    (∫ u in 0..P.L, pairing (stressLaw P (E u)) (dEt u)) =
      -F * V P.L 0 - ∫ u in 0..P.L, gammaInner P (V u) (V u) := by
  have hibp := integral_pairing_coadDeriv_add_covDeriv (le_of_lt P.hL) hStress hV hint_ibp
  have hpoint : ∀ u ∈ Set.uIcc 0 P.L,
      pairing (coadDeriv (E u) (stressLaw P (E u)) (dStressu u)) (V u) +
        pairing (stressLaw P (E u)) (covDeriv (E u) (V u) (dVu u)) =
      gammaInner P (V u) (V u) + pairing (stressLaw P (E u)) (dEt u) := by
    intro u hu
    rw [Set.uIcc_of_le (le_of_lt P.hL)] at hu
    have hb := (isOverdampedBalance_iff P (E u) (dStressu u) (V u)).mp (hbal u hu)
    rw [← hb, ← hcompat u hu]
    rfl
  rw [intervalIntegral.integral_congr hpoint,
    intervalIntegral.integral_add hint_diss hint_rate] at hibp
  have hbdry : pairing (stressLaw P (E P.L)) (V P.L) - pairing (stressLaw P (E 0)) (V 0) =
      -F * V P.L 0 := by
    rw [htip, hclamp]
    simp [followerStress, pairing_def]
  linarith

/-- Dissipation upper bound $\int_0^L \langle \Sigma, \partial_t E \rangle\,du \leq -F\,v_1(L, t)$
(Eq. (17)). -/
theorem energy_rate_follower_force_le (P : RodConstitutiveParams) (F : ℝ)
    {E dEt dStressu V dVu : ℝ → Fin 3 → ℝ}
    (hcompat : ∀ u ∈ Set.Icc 0 P.L, dEt u = covDeriv (E u) (V u) (dVu u))
    (hbal : ∀ u ∈ Set.Icc 0 P.L, IsOverdampedBalance P (E u) (dStressu u) (V u))
    (hclamp : V 0 = 0)
    (htip : stressLaw P (E P.L) = followerStress F)
    (hStress : ∀ u ∈ Set.Icc 0 P.L, ∀ i,
      HasDerivAt (fun s ↦ stressLaw P (E s) i) (dStressu u i) u)
    (hV : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ V s i) (dVu u i) u)
    (hint_ibp : IntervalIntegrable
      (fun u ↦ pairing (coadDeriv (E u) (stressLaw P (E u)) (dStressu u)) (V u) +
        pairing (stressLaw P (E u)) (covDeriv (E u) (V u) (dVu u))) MeasureTheory.volume 0 P.L)
    (hint_diss : IntervalIntegrable (fun u ↦ gammaInner P (V u) (V u))
      MeasureTheory.volume 0 P.L)
    (hint_rate : IntervalIntegrable (fun u ↦ pairing (stressLaw P (E u)) (dEt u))
      MeasureTheory.volume 0 P.L) :
    (∫ u in 0..P.L, pairing (stressLaw P (E u)) (dEt u)) ≤ -F * V P.L 0 := by
  rw [energy_rate_follower_force P F hcompat hbal hclamp htip hStress hV
    hint_ibp hint_diss hint_rate]
  have hdiss_nonneg : 0 ≤ ∫ u in 0..P.L, gammaInner P (V u) (V u) :=
    intervalIntegral.integral_nonneg (le_of_lt P.hL) (fun u _ ↦ gammaInner_nonneg P (V u))
  linarith

/-- In the absence of a follower force ($F = 0$), the dynamics is strictly dissipative:
$\int_0^L \langle \Sigma, \partial_t E \rangle\,du = -\int_0^L \langle \Gamma V, V \rangle\,du$
is nonpositive (Section IV). -/
theorem energy_dissipative_zero_force (P : RodConstitutiveParams)
    {E dEt dStressu V dVu : ℝ → Fin 3 → ℝ}
    (hcompat : ∀ u ∈ Set.Icc 0 P.L, dEt u = covDeriv (E u) (V u) (dVu u))
    (hbal : ∀ u ∈ Set.Icc 0 P.L, IsOverdampedBalance P (E u) (dStressu u) (V u))
    (hclamp : V 0 = 0)
    (htip : stressLaw P (E P.L) = followerStress 0)
    (hStress : ∀ u ∈ Set.Icc 0 P.L, ∀ i,
      HasDerivAt (fun s ↦ stressLaw P (E s) i) (dStressu u i) u)
    (hV : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ V s i) (dVu u i) u)
    (hint_ibp : IntervalIntegrable
      (fun u ↦ pairing (coadDeriv (E u) (stressLaw P (E u)) (dStressu u)) (V u) +
        pairing (stressLaw P (E u)) (covDeriv (E u) (V u) (dVu u))) MeasureTheory.volume 0 P.L)
    (hint_diss : IntervalIntegrable (fun u ↦ gammaInner P (V u) (V u))
      MeasureTheory.volume 0 P.L)
    (hint_rate : IntervalIntegrable (fun u ↦ pairing (stressLaw P (E u)) (dEt u))
      MeasureTheory.volume 0 P.L) :
    (∫ u in 0..P.L, pairing (stressLaw P (E u)) (dEt u)) ≤ 0 := by
  have h := energy_rate_follower_force_le P 0 hcompat hbal hclamp htip hStress hV
    hint_ibp hint_diss hint_rate
  simpa using h

end Papers.arxiv_2510_18125
