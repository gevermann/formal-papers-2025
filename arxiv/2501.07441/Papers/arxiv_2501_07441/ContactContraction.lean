module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Zabegaev, Inga Berre, Eirik
   Keilegavlen, Kundan Kumar, "An Efficient Preconditioner for Mixed-Dimensional Contact
   Poromechanics Based on the Fixed Stress Splitting Scheme", arXiv:2501.07441,
   https://arxiv.org/abs/2501.07441, DOI: https://doi.org/10.1137/25m1731253. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.FrictionalContact
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2501_07441.FixedStressFlow

/-!
# Linearized Contact Complementarity Residuals and Lemma 2 Estimates

This module formalizes the linearized contact-mechanics auxiliary coefficients, complementarity
residuals, and pointwise, Bochner integral, and $L^2$ bounds (Lemma 2, `eq:contact_mechanics_bound`)
from Sections 5.1–5.2 of Zabegaev–Berre–Keilegavlen–Kumar (`arXiv:2501.07441`), together with the
Erratum D1 counterexample on negative Coulomb mismatch states.

## Main declarations

- `Poromechanics.contactAuxY`, `Poromechanics.coulombMismatch`,
  `Poromechanics.linearizedNormalComp`, `Poromechanics.linearizedTangentialComp`,
  `Poromechanics.contactBoundConst`: linearized contact residuals and bound constant.
- `Poromechanics.normal_linearized_bound`, `Poromechanics.tangential_linearized_bound`,
  `Poromechanics.lemma2_contact_pointwise`, `Poromechanics.lemma2_contact_integral`,
  `Poromechanics.lemma2_contact_vector_integral`, `Poromechanics.lemma2_contact_L2`: pointwise,
  integral, and $L^2$ forms of Lemma 2 (`eq:contact_mechanics_bound`).
- `Poromechanics.erratumD_lemma2_negative_mismatch_counterexample`: sliding counterexample showing
  that bounding `-ε` (rather than `ε`) is necessary when `ε < 0`.

## Source correspondence

- `main.tex`: Section 5.1–5.2 (`eq:auxiliary_coefficients`,
  `eq:contact_linearized`, `assumption:sticking_ut_zero`, `eq:contact_mechanics_bound`).

## Formalization Notes

- **Erratum D1** (`main.tex`, Section 5.2, `eq:contact_mechanics_bound`, line 876, and proof lines
  940–950): on the sliding branch `-c * ε` requires bounding `-ε` rather than `ε` when `ε < 0`
  (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2501_07441.Poromechanics

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Linearized Contact Auxiliary Coefficients and Complementarity API -/

section LinearizedContactDefs

section Mismatch

variable {E : Type*} [NormedAddCommGroup E]

/-- Coulomb friction law mismatch `ε = ‖lamT0‖ - F * |lamN0|` at the previous Newton iterate,
measuring deviation from the friction cone boundary. -/
def coulombMismatch (F lamN0 : ℝ) (lamT0 : E) : ℝ :=
  ‖lamT0‖ - F * |lamN0|

theorem coulombMismatch_def (F lamN0 : ℝ) (lamT0 : E) :
    coulombMismatch F lamN0 lamT0 = ‖lamT0‖ - F * |lamN0| := by rfl

@[simp, grind =]
theorem coulombMismatch_zero_right (F lamN0 : ℝ) :
    coulombMismatch F lamN0 (0 : E) = -(F * |lamN0|) := by
  simp [coulombMismatch_def]

@[simp, grind =]
theorem coulombMismatch_zero_normal (F : ℝ) (lamT0 : E) :
    coulombMismatch F 0 lamT0 = ‖lamT0‖ := by
  simp [coulombMismatch_def]

/-- Under compressive normal traction `lamN0 ≤ 0`, the Coulomb mismatch simplifies to
`‖lamT0‖ + F * lamN0`. -/
theorem coulombMismatch_of_nonpos {F lamN0 : ℝ} (hlam : lamN0 ≤ 0) (lamT0 : E) :
    coulombMismatch F lamN0 lamT0 = ‖lamT0‖ + F * lamN0 := by
  rw [coulombMismatch_def, abs_of_nonpos hlam]
  ring

/-- At a physically admissible sliding state (`lamN0 ≤ 0` and `‖lamT0‖ = -F * lamN0`), the Coulomb
friction mismatch vanishes identically. -/
theorem coulombMismatch_eq_zero_of_sliding {F lamN0 : ℝ} {lamT0 : E}
    (hlam : lamN0 ≤ 0) (hnorm : ‖lamT0‖ = -F * lamN0) :
    coulombMismatch F lamN0 lamT0 = 0 := by
  rw [coulombMismatch_of_nonpos hlam, hnorm]
  ring

end Mismatch

/-- Monotonicity of the Barton–Bandis tangential compliance on `(-∞, duMax * kn)`: larger
(less compressive) normal traction yields larger normal compliance. -/
theorem bartonBandisCompliance_le_of_le {duMax kn lamN₁ lamN₂ : ℝ}
    (hdu : 0 < duMax) (hkn : 0 < kn) (hle : lamN₁ ≤ lamN₂) (hlt : lamN₂ < duMax * kn) :
    Elasticity.bartonBandisCompliance duMax kn lamN₁ ≤
      Elasticity.bartonBandisCompliance duMax kn lamN₂ := by
  rw [Elasticity.bartonBandisCompliance_def, Elasticity.bartonBandisCompliance_def]
  have hnum : 0 ≤ duMax ^ 2 * kn := by positivity
  have hden2 : 0 < duMax * kn - lamN₂ := sub_pos.mpr hlt
  have hden_le : duMax * kn - lamN₂ ≤ duMax * kn - lamN₁ := by linarith
  have hsq_le : (duMax * kn - lamN₂) ^ 2 ≤ (duMax * kn - lamN₁) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left hnum (sq_pos_of_pos hden2) hsq_le

/-- Linearized Augmented Lagrangian normal contact complementarity residual:
`-c * (duN - betaB * dlamN)` on the closed normal contact set `isClosed`, and `dlamN` on the
open normal contact set. -/
def linearizedNormalComp (c betaB : ℝ) (isClosed : Prop) [Decidable isClosed]
    (dlamN duN : ℝ) : ℝ :=
  if isClosed then -c * (duN - betaB * dlamN) else dlamN

theorem linearizedNormalComp_def (c betaB : ℝ) (isClosed : Prop) [Decidable isClosed]
    (dlamN duN : ℝ) :
    linearizedNormalComp c betaB isClosed dlamN duN =
      if isClosed then -c * (duN - betaB * dlamN) else dlamN := by rfl

@[simp, grind =]
theorem linearizedNormalComp_true (c betaB dlamN duN : ℝ) :
    linearizedNormalComp c betaB True dlamN duN = -c * (duN - betaB * dlamN) := by
  simp [linearizedNormalComp_def]

@[simp, grind =]
theorem linearizedNormalComp_false (c betaB dlamN duN : ℝ) :
    linearizedNormalComp c betaB False dlamN duN = dlamN := by
  simp [linearizedNormalComp_def]

/-- Evaluation of `Poromechanics.linearizedNormalComp` on the closed branch. -/
theorem linearizedNormalComp_of_closed (c betaB : ℝ) {isClosed : Prop} [Decidable isClosed]
    (h : isClosed) (dlamN duN : ℝ) :
    linearizedNormalComp c betaB isClosed dlamN duN = -c * (duN - betaB * dlamN) := by
  rw [linearizedNormalComp_def, ite_eq_left h]

/-- Evaluation of `Poromechanics.linearizedNormalComp` on the open branch. -/
theorem linearizedNormalComp_of_open (c betaB : ℝ) {isClosed : Prop} [Decidable isClosed]
    (h : ¬ isClosed) (dlamN duN : ℝ) :
    linearizedNormalComp c betaB isClosed dlamN duN = dlamN := by
  rw [linearizedNormalComp_def, ite_eq_right h]

@[simp, grind =]
theorem linearizedNormalComp_zero (c betaB : ℝ) (isClosed : Prop) [Decidable isClosed] :
    linearizedNormalComp c betaB isClosed 0 0 = 0 := by
  rw [linearizedNormalComp_def]
  split_ifs <;> ring

/-- For nonzero augmentation parameter `c ≠ 0`, vanishing of the linearized normal complementarity
residual characterizes `duN = betaB * dlamN` on the closed branch and `dlamN = 0` on the open
branch. -/
theorem linearizedNormalComp_eq_zero_iff {c betaB : ℝ} (hc : c ≠ 0)
    (isClosed : Prop) [Decidable isClosed] (dlamN duN : ℝ) :
    linearizedNormalComp c betaB isClosed dlamN duN = 0 ↔
      (isClosed ∧ duN = betaB * dlamN) ∨ (¬ isClosed ∧ dlamN = 0) := by
  by_cases h : isClosed
  · rw [linearizedNormalComp_of_closed c betaB h]
    constructor
    · intro h0
      left
      refine ⟨h, ?_⟩
      have hsub : duN - betaB * dlamN = 0 := by
        rcases mul_eq_zero.mp h0 with hc0 | hsub
        · exact absurd (neg_eq_zero.mp hc0) hc
        · exact hsub
      linarith
    · rintro (⟨_, heq⟩ | ⟨hn, _⟩)
      · rw [heq, sub_self, mul_zero]
      · exact absurd h hn
  · rw [linearizedNormalComp_of_open c betaB h]
    constructor
    · intro h0; exact Or.inr ⟨h, h0⟩
    · rintro (⟨hc', _⟩ | ⟨_, h0⟩)
      · exact absurd hc' h
      · exact h0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Auxiliary tangential contact vector `y = lamT0 + c • uT0` formed from the previous Newton
iterate's tangential traction `lamT0`, tangential slip jump `uT0`, and augmentation parameter
`c`. -/
def contactAuxY (c : ℝ) (lamT0 uT0 : E) : E :=
  lamT0 + c • uT0

theorem contactAuxY_def (c : ℝ) (lamT0 uT0 : E) :
    contactAuxY c lamT0 uT0 = lamT0 + c • uT0 := by rfl

@[simp, grind =]
theorem contactAuxY_zero_right (c : ℝ) (lamT0 : E) :
    contactAuxY c lamT0 (0 : E) = lamT0 := by
  simp [contactAuxY_def]

@[simp, grind =]
theorem contactAuxY_zero_left (c : ℝ) (uT0 : E) :
    contactAuxY c (0 : E) uT0 = c • uT0 := by
  simp [contactAuxY_def]

@[simp, grind =]
theorem contactAuxY_zero_param (lamT0 uT0 : E) :
    contactAuxY 0 lamT0 uT0 = lamT0 := by
  simp [contactAuxY_def]

/-- Linearized Augmented Lagrangian tangential friction complementarity residual separating the
open (`b0 ≤ 0`), sticking (`‖y‖ < b0`), and sliding (`0 < b0 ∧ b0 ≤ ‖y‖`) contact regimes. -/
noncomputable def linearizedTangentialComp (c F b0 eps : ℝ) (y uT0 dlamT duT : E)
    (dlamN : ℝ) : E :=
  if b0 ≤ 0 then dlamT
  else if ‖y‖ < b0 then c • ((-F * dlamN) • uT0 + b0 • duT)
  else (c * eps) • duT + (‖y‖ + eps) • dlamT - (F * dlamN) • y

theorem linearizedTangentialComp_def (c F b0 eps : ℝ) (y uT0 dlamT duT : E) (dlamN : ℝ) :
    linearizedTangentialComp c F b0 eps y uT0 dlamT duT dlamN =
      if b0 ≤ 0 then dlamT
      else if ‖y‖ < b0 then c • ((-F * dlamN) • uT0 + b0 • duT)
      else (c * eps) • duT + (‖y‖ + eps) • dlamT - (F * dlamN) • y := by rfl

@[simp, grind =]
theorem linearizedTangentialComp_of_nonpos {c F b0 eps : ℝ} (hb : b0 ≤ 0)
    (y uT0 dlamT duT : E) (dlamN : ℝ) :
    linearizedTangentialComp c F b0 eps y uT0 dlamT duT dlamN = dlamT := by
  rw [linearizedTangentialComp_def, ite_eq_left hb]

/-- Sticking branch of `Poromechanics.linearizedTangentialComp`: whenever `‖y‖ < b0` (which
automatically implies `0 < b0`), the residual reduces to `c • ((-F * dlamN) • uT0 + b0 • duT)`. -/
theorem linearizedTangentialComp_of_lt {c F b0 eps : ℝ} {y : E} (hlt : ‖y‖ < b0)
    (uT0 dlamT duT : E) (dlamN : ℝ) :
    linearizedTangentialComp c F b0 eps y uT0 dlamT duT dlamN =
      c • ((-F * dlamN) • uT0 + b0 • duT) := by
  have hbpos : 0 < b0 := lt_of_le_of_lt (norm_nonneg y) hlt
  rw [linearizedTangentialComp_def, ite_eq_right (not_le.mpr hbpos), ite_eq_left hlt]

/-- Sliding branch of `Poromechanics.linearizedTangentialComp`: whenever `0 < b0` and `b0 ≤ ‖y‖`,
the residual equals `(c * eps) • duT + (‖y‖ + eps) • dlamT - (F * dlamN) • y`. -/
theorem linearizedTangentialComp_of_le {c F b0 eps : ℝ} {y : E}
    (hb : 0 < b0) (hle : b0 ≤ ‖y‖) (uT0 dlamT duT : E) (dlamN : ℝ) :
    linearizedTangentialComp c F b0 eps y uT0 dlamT duT dlamN =
      (c * eps) • duT + (‖y‖ + eps) • dlamT - (F * dlamN) • y := by
  rw [linearizedTangentialComp_def, ite_eq_right (not_le.mpr hb), ite_eq_right (not_lt.mpr hle)]

@[simp, grind =]
theorem linearizedTangentialComp_zero (c F b0 eps : ℝ) (y uT0 : E) :
    linearizedTangentialComp c F b0 eps y uT0 (0 : E) (0 : E) 0 = 0 := by
  rw [linearizedTangentialComp_def]
  split_ifs <;> simp

/-- Contact-mechanics bounding constant
`1 / betaBMin + c * epsBound / yPlusEpsMin + F * yMax / (yPlusEpsMin * betaBMin)`
controlling the linearized contact pairing in terms of the squared displacement jump norm. -/
noncomputable def contactBoundConst (betaBMin yPlusEpsMin c epsBound F yMax : ℝ) : ℝ :=
  1 / betaBMin + c * epsBound / yPlusEpsMin + F * yMax / (yPlusEpsMin * betaBMin)

theorem contactBoundConst_def (betaBMin yPlusEpsMin c epsBound F yMax : ℝ) :
    contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax =
      1 / betaBMin + c * epsBound / yPlusEpsMin + F * yMax / (yPlusEpsMin * betaBMin) := by
  rfl

@[simp, grind =]
theorem contactBoundConst_zero_mismatch (betaBMin yMin c F yMax : ℝ) :
    contactBoundConst betaBMin yMin c 0 F yMax =
      1 / betaBMin + F * yMax / (yMin * betaBMin) := by
  rw [contactBoundConst_def]
  ring

/-- Factored form of `Poromechanics.contactBoundConst` at zero Coulomb mismatch `epsBound = 0`,
for nonzero `betaBMin` and `yMin`. -/
theorem contactBoundConst_zero_mismatch_eq {betaBMin yMin : ℝ}
    (hβ : betaBMin ≠ 0) (hy : yMin ≠ 0) (c F yMax : ℝ) :
    contactBoundConst betaBMin yMin c 0 F yMax = (1 + F * yMax / yMin) / betaBMin := by
  rw [contactBoundConst_zero_mismatch]
  field_simp [hβ, hy]

/-- Strict positivity of `Poromechanics.contactBoundConst` under positive compliance/denominator
lower bounds and nonnegative friction/mismatch/auxiliary bounds. -/
theorem contactBoundConst_pos {betaBMin yPlusEpsMin c epsBound F yMax : ℝ}
    (hβ : 0 < betaBMin) (hy : 0 < yPlusEpsMin) (hc : 0 ≤ c) (heps : 0 ≤ epsBound)
    (hF : 0 ≤ F) (hymax : 0 ≤ yMax) :
    0 < contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax := by
  rw [contactBoundConst_def]
  have h1 : 0 < 1 / betaBMin := one_div_pos.mpr hβ
  have h2 : 0 ≤ c * epsBound / yPlusEpsMin := div_nonneg (mul_nonneg hc heps) hy.le
  have h3 : 0 ≤ F * yMax / (yPlusEpsMin * betaBMin) :=
    div_nonneg (mul_nonneg hF hymax) (mul_pos hy hβ).le
  linarith

end LinearizedContactDefs

/-! ### 2. Pointwise and Integral Linearized Contact Bounds and Erratum D1 Counterexample -/

section ContactBounds

/-- Pointwise normal contact estimate: if the linearized normal complementarity residual vanishes
with `c > 0` and `0 < betaBMin ≤ betaB`, then `dlamN * duN ≤ (1 / betaBMin) * duN ^ 2` and
`|dlamN| ≤ (1 / betaBMin) * |duN|` across both open and closed branches. -/
theorem normal_linearized_bound {c betaB betaBMin dlamN duN : ℝ} {isClosed : Prop}
    [Decidable isClosed]
    (hc : 0 < c) (hβmin : 0 < betaBMin) (hβ : betaBMin ≤ betaB)
    (hcomp : linearizedNormalComp c betaB isClosed dlamN duN = 0) :
    dlamN * duN ≤ (1 / betaBMin) * duN ^ 2 ∧ |dlamN| ≤ (1 / betaBMin) * |duN| := by
  rw [linearizedNormalComp_eq_zero_iff hc.ne'] at hcomp
  rcases hcomp with ⟨_, hdu⟩ | ⟨_, hlam⟩
  · have hβpos : 0 < betaB := lt_of_lt_of_le hβmin hβ
    have hinv : 1 / betaB ≤ 1 / betaBMin :=
      div_le_div_of_nonneg_left zero_le_one hβmin hβ
    have hpair : dlamN * duN = (1 / betaB) * duN ^ 2 := by
      rw [hdu]
      field_simp [hβpos.ne']
    have habs : |dlamN| = (1 / betaB) * |duN| := by
      rw [hdu, abs_mul, abs_of_pos hβpos]
      field_simp [hβpos.ne']
    refine ⟨?_, ?_⟩
    · rw [hpair]
      exact mul_le_mul_of_nonneg_right hinv (sq_nonneg duN)
    · rw [habs]
      exact mul_le_mul_of_nonneg_right hinv (abs_nonneg duN)
  · subst hlam
    refine ⟨?_, ?_⟩
    · simp only [zero_mul]
      exact mul_nonneg (one_div_nonneg.mpr hβmin.le) (sq_nonneg duN)
    · simp only [abs_zero]
      exact mul_nonneg (one_div_nonneg.mpr hβmin.le) (abs_nonneg duN)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise tangential contact estimate: under vanishing linearized tangential complementarity,
zero sticking slip (`‖y‖ < b0 → uT0 = 0`), normal traction control
`|dlamN| ≤ (1 / betaBMin) * |duN|`, and sliding extrema `yPlusEpsMin ≤ ‖y‖ + eps`, `‖y‖ ≤ yMax`,
`-eps ≤ epsBound`, the tangential pairing satisfies the sharp quadratic jump bound across open,
sticking, and sliding states. -/
theorem tangential_linearized_bound
    {c F b0 eps betaBMin yPlusEpsMin epsBound yMax dlamN duN : ℝ} {y uT0 dlamT duT : E}
    (hc : 0 < c) (hF : 0 ≤ F) (hβmin : 0 < betaBMin) (hymin : 0 < yPlusEpsMin)
    (heps0 : 0 ≤ epsBound) (hymax0 : 0 ≤ yMax)
    (hdlamN : |dlamN| ≤ (1 / betaBMin) * |duN|)
    (hstick : ‖y‖ < b0 → uT0 = 0)
    (hslide : 0 < b0 → b0 ≤ ‖y‖ →
      yPlusEpsMin ≤ ‖y‖ + eps ∧ ‖y‖ ≤ yMax ∧ -eps ≤ epsBound)
    (hcomp : linearizedTangentialComp c F b0 eps y uT0 dlamT duT dlamN = 0) :
    ⟪dlamT, duT⟫_ℝ ≤
      (c * epsBound / yPlusEpsMin) * ‖duT‖ ^ 2 +
        (F * yMax / (yPlusEpsMin * betaBMin)) * (duN ^ 2 + ‖duT‖ ^ 2) := by
  have hrhs_nonneg :
      0 ≤ (c * epsBound / yPlusEpsMin) * ‖duT‖ ^ 2 +
        (F * yMax / (yPlusEpsMin * betaBMin)) * (duN ^ 2 + ‖duT‖ ^ 2) := by
    have h1 : 0 ≤ c * epsBound / yPlusEpsMin := div_nonneg (mul_nonneg hc.le heps0) hymin.le
    have h2 : 0 ≤ F * yMax / (yPlusEpsMin * betaBMin) :=
      div_nonneg (mul_nonneg hF hymax0) (mul_pos hymin hβmin).le
    have h3 : 0 ≤ duN ^ 2 + ‖duT‖ ^ 2 := add_nonneg (sq_nonneg duN) (sq_nonneg ‖duT‖)
    exact add_nonneg (mul_nonneg h1 (sq_nonneg ‖duT‖)) (mul_nonneg h2 h3)
  by_cases hb : b0 ≤ 0
  · rw [linearizedTangentialComp_of_nonpos hb] at hcomp
    subst hcomp
    simpa only [inner_zero_left] using hrhs_nonneg
  · have hbpos : 0 < b0 := not_le.mp hb
    by_cases hlt : ‖y‖ < b0
    · rw [linearizedTangentialComp_of_lt hlt, hstick hlt, smul_zero, zero_add, smul_smul,
        smul_eq_zero] at hcomp
      have hcb : c * b0 ≠ 0 := mul_ne_zero hc.ne' hbpos.ne'
      have hduT : duT = 0 := hcomp.resolve_left hcb
      subst hduT
      simpa only [inner_zero_right] using hrhs_nonneg
    · have hle : b0 ≤ ‖y‖ := not_lt.mp hlt
      obtain ⟨hy_den, hy_top, hnegeps⟩ := hslide hbpos hle
      have hden_pos : 0 < ‖y‖ + eps := lt_of_lt_of_le hymin hy_den
      rw [linearizedTangentialComp_of_le hbpos hle] at hcomp
      have hvec : (‖y‖ + eps) • dlamT = (-c * eps) • duT + (F * dlamN) • y := by
        have h1 : (‖y‖ + eps) • dlamT = (F * dlamN) • y - (c * eps) • duT := by
          have hsub := sub_eq_zero.mp hcomp
          calc
            (‖y‖ + eps) • dlamT =
                ((c * eps) • duT + (‖y‖ + eps) • dlamT) - (c * eps) • duT := by abel
            _ = (F * dlamN) • y - (c * eps) • duT := by rw [hsub]
        rw [h1, sub_eq_add_neg, add_comm, ← neg_smul, neg_mul]
      have hinner :
          (‖y‖ + eps) * ⟪dlamT, duT⟫_ℝ =
            (-c * eps) * ‖duT‖ ^ 2 + (F * dlamN) * ⟪y, duT⟫_ℝ := by
        have h := congrArg (fun v ↦ ⟪v, duT⟫_ℝ) hvec
        simpa only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] using h
      have hterm1 : (-c * eps) * ‖duT‖ ^ 2 ≤ (c * epsBound) * ‖duT‖ ^ 2 := by
        have hce : -c * eps ≤ c * epsBound := by
          have : c * (-eps) ≤ c * epsBound := mul_le_mul_of_nonneg_left hnegeps hc.le
          linarith
        exact mul_le_mul_of_nonneg_right hce (sq_nonneg ‖duT‖)
      have hterm2 :
          (F * dlamN) * ⟪y, duT⟫_ℝ ≤ (F * yMax / betaBMin) * (duN ^ 2 + ‖duT‖ ^ 2) := by
        have hcs : |⟪y, duT⟫_ℝ| ≤ ‖y‖ * ‖duT‖ := abs_real_inner_le_norm y duT
        have h1 : (F * dlamN) * ⟪y, duT⟫_ℝ ≤ F * |dlamN| * (‖y‖ * ‖duT‖) := by
          calc
            (F * dlamN) * ⟪y, duT⟫_ℝ ≤ |(F * dlamN) * ⟪y, duT⟫_ℝ| := le_abs_self _
            _ = F * |dlamN| * |⟪y, duT⟫_ℝ| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hF]
            _ ≤ F * |dlamN| * (‖y‖ * ‖duT‖) :=
                mul_le_mul_of_nonneg_left hcs (mul_nonneg hF (abs_nonneg dlamN))
        have h2 : F * |dlamN| * (‖y‖ * ‖duT‖) ≤ F * yMax * (|dlamN| * ‖duT‖) := by
          have hrew1 : F * |dlamN| * (‖y‖ * ‖duT‖) = F * ‖y‖ * (|dlamN| * ‖duT‖) := by ring
          rw [hrew1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_top hF)
            (mul_nonneg (abs_nonneg dlamN) (norm_nonneg duT))
        have h3 : |dlamN| * ‖duT‖ ≤ (1 / betaBMin) * (duN ^ 2 + ‖duT‖ ^ 2) := by
          have hamgm : |duN| * ‖duT‖ ≤ duN ^ 2 + ‖duT‖ ^ 2 := by
            have hsq : 0 ≤ (|duN| - ‖duT‖) ^ 2 := sq_nonneg _
            have habs_sq : |duN| ^ 2 = duN ^ 2 := sq_abs duN
            have hprod_nonneg : 0 ≤ |duN| * ‖duT‖ := mul_nonneg (abs_nonneg duN) (norm_nonneg duT)
            nlinarith
          calc
            |dlamN| * ‖duT‖ ≤ (1 / betaBMin) * |duN| * ‖duT‖ :=
              mul_le_mul_of_nonneg_right hdlamN (norm_nonneg duT)
            _ = (1 / betaBMin) * (|duN| * ‖duT‖) := by ring
            _ ≤ (1 / betaBMin) * (duN ^ 2 + ‖duT‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hamgm (one_div_nonneg.mpr hβmin.le)
        calc
          (F * dlamN) * ⟪y, duT⟫_ℝ ≤ F * yMax * (|dlamN| * ‖duT‖) := h1.trans h2
          _ ≤ F * yMax * ((1 / betaBMin) * (duN ^ 2 + ‖duT‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left h3 (mul_nonneg hF hymax0)
          _ = (F * yMax / betaBMin) * (duN ^ 2 + ‖duT‖ ^ 2) := by ring
      set R : ℝ := (c * epsBound) * ‖duT‖ ^ 2 + (F * yMax / betaBMin) * (duN ^ 2 + ‖duT‖ ^ 2)
      have hR_nonneg : 0 ≤ R := by
        have h1 : 0 ≤ (c * epsBound) * ‖duT‖ ^ 2 :=
          mul_nonneg (mul_nonneg hc.le heps0) (sq_nonneg ‖duT‖)
        have h2 : 0 ≤ (F * yMax / betaBMin) * (duN ^ 2 + ‖duT‖ ^ 2) :=
          mul_nonneg (div_nonneg (mul_nonneg hF hymax0) hβmin.le)
            (add_nonneg (sq_nonneg duN) (sq_nonneg ‖duT‖))
        exact add_nonneg h1 h2
      have hle_R : (‖y‖ + eps) * ⟪dlamT, duT⟫_ℝ ≤ R := by linarith
      have hdiv1 : ⟪dlamT, duT⟫_ℝ ≤ R / (‖y‖ + eps) :=
        (le_div_iff₀' hden_pos).mpr hle_R
      have hdiv2 : R / (‖y‖ + eps) ≤ R / yPlusEpsMin :=
        div_le_div_of_nonneg_left hR_nonneg hymin hy_den
      have hdiv_eq :
          R / yPlusEpsMin =
            (c * epsBound / yPlusEpsMin) * ‖duT‖ ^ 2 +
              (F * yMax / (yPlusEpsMin * betaBMin)) * (duN ^ 2 + ‖duT‖ ^ 2) := by
        dsimp only [R]
        ring
      linarith

/-- Pointwise combined normal and tangential linearized contact estimate: combining the normal
bound `Poromechanics.normal_linearized_bound` and tangential bound
`Poromechanics.tangential_linearized_bound` bounds `dlamN * duN + ⟪dlamT, duT⟫_ℝ` by
`contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax * (duN ^ 2 + ‖duT‖ ^ 2)`. -/
theorem lemma2_contact_pointwise
    {c F b0 eps betaB betaBMin yPlusEpsMin epsBound yMax dlamN duN : ℝ}
    {isClosed : Prop} [Decidable isClosed] {y uT0 dlamT duT : E}
    (hc : 0 < c) (hF : 0 ≤ F) (hβmin : 0 < betaBMin) (hβ : betaBMin ≤ betaB)
    (hymin : 0 < yPlusEpsMin) (heps0 : 0 ≤ epsBound) (hymax0 : 0 ≤ yMax)
    (hstick : ‖y‖ < b0 → uT0 = 0)
    (hslide : 0 < b0 → b0 ≤ ‖y‖ →
      yPlusEpsMin ≤ ‖y‖ + eps ∧ ‖y‖ ≤ yMax ∧ -eps ≤ epsBound)
    (hN : linearizedNormalComp c betaB isClosed dlamN duN = 0)
    (hT : linearizedTangentialComp c F b0 eps y uT0 dlamT duT dlamN = 0) :
    dlamN * duN + ⟪dlamT, duT⟫_ℝ ≤
      contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax * (duN ^ 2 + ‖duT‖ ^ 2) := by
  obtain ⟨hNpair, hNabs⟩ := normal_linearized_bound hc hβmin hβ hN
  have hTpair := tangential_linearized_bound hc hF hβmin hymin heps0 hymax0
    hNabs hstick hslide hT
  have h1 : (1 / betaBMin) * duN ^ 2 ≤ (1 / betaBMin) * (duN ^ 2 + ‖duT‖ ^ 2) := by
    have : 0 ≤ 1 / betaBMin := one_div_nonneg.mpr hβmin.le
    nlinarith [sq_nonneg ‖duT‖]
  have h2 :
      (c * epsBound / yPlusEpsMin) * ‖duT‖ ^ 2 ≤
        (c * epsBound / yPlusEpsMin) * (duN ^ 2 + ‖duT‖ ^ 2) := by
    have : 0 ≤ c * epsBound / yPlusEpsMin := div_nonneg (mul_nonneg hc.le heps0) hymin.le
    nlinarith [sq_nonneg duN]
  rw [contactBoundConst_def]
  linarith

/-- Bochner integral linearized contact bound over an arbitrary fracture measure space `(C, μ)`
for decomposed normal and tangential fields satisfying the linearized complementarity equations
`μ`-almost everywhere. -/
theorem lemma2_contact_integral
    {C : Type*} [MeasurableSpace C] {μ : Measure C}
    {c F betaBMin yPlusEpsMin epsBound yMax : ℝ}
    {b0 eps betaB dlamN duN : C → ℝ}
    {isClosed : C → Prop} [∀ x, Decidable (isClosed x)]
    {y uT0 dlamT duT : C → E}
    (hc : 0 < c) (hF : 0 ≤ F) (hβmin : 0 < betaBMin) (hymin : 0 < yPlusEpsMin)
    (heps0 : 0 ≤ epsBound) (hymax0 : 0 ≤ yMax)
    (hβ : ∀ᵐ x ∂μ, betaBMin ≤ betaB x)
    (hstick : ∀ᵐ x ∂μ, ‖y x‖ < b0 x → uT0 x = 0)
    (hslide : ∀ᵐ x ∂μ, 0 < b0 x → b0 x ≤ ‖y x‖ →
      yPlusEpsMin ≤ ‖y x‖ + eps x ∧ ‖y x‖ ≤ yMax ∧ -eps x ≤ epsBound)
    (hN : ∀ᵐ x ∂μ, linearizedNormalComp c (betaB x) (isClosed x) (dlamN x) (duN x) = 0)
    (hT : ∀ᵐ x ∂μ,
      linearizedTangentialComp c F (b0 x) (eps x) (y x) (uT0 x) (dlamT x) (duT x) (dlamN x) = 0)
    (hi_pair : Integrable (fun x ↦ dlamN x * duN x + ⟪dlamT x, duT x⟫_ℝ) μ)
    (hi_jump : Integrable (fun x ↦ duN x ^ 2 + ‖duT x‖ ^ 2) μ) :
    ∫ x, (dlamN x * duN x + ⟪dlamT x, duT x⟫_ℝ) ∂μ ≤
      contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax *
        ∫ x, (duN x ^ 2 + ‖duT x‖ ^ 2) ∂μ := by
  set C_c := contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax
  have hmono :
      ∫ x, (dlamN x * duN x + ⟪dlamT x, duT x⟫_ℝ) ∂μ ≤
        ∫ x, (C_c * (duN x ^ 2 + ‖duT x‖ ^ 2)) ∂μ := by
    refine integral_mono_ae hi_pair (hi_jump.const_mul C_c) ?_
    filter_upwards [hβ, hstick, hslide, hN, hT] with x hβx hstickx hslidex hNx hTx
    exact lemma2_contact_pointwise hc hF hβmin hβx hymin heps0 hymax0
      hstickx hslidex hNx hTx
  rwa [integral_const_mul] at hmono

/-- Bochner integral linearized contact bound for full vector contact traction and displacement
jump fields `dlam, du : C → E` relative to a unit fracture normal field `n : C → E`, using
Barton–Bandis normal compliance `Elasticity.bartonBandisCompliance` and the orthogonal
normal–tangential decomposition from `PaperLib.Analysis.Elasticity.FrictionalContact`. -/
theorem lemma2_contact_vector_integral
    {C : Type*} [MeasurableSpace C] {μ : Measure C}
    {c F duMax kn betaBMin yPlusEpsMin epsBound yMax : ℝ}
    {n dlam du lamT0 uT0 : C → E}
    {lamN0 : C → ℝ}
    {isClosed : C → Prop} [∀ x, Decidable (isClosed x)]
    (hc : 0 < c) (hF : 0 ≤ F) (hβmin : 0 < betaBMin) (hymin : 0 < yPlusEpsMin)
    (heps0 : 0 ≤ epsBound) (hymax0 : 0 ≤ yMax)
    (hn : ∀ᵐ x ∂μ, ‖n x‖ = 1)
    (hβ : ∀ᵐ x ∂μ, betaBMin ≤ Elasticity.bartonBandisCompliance duMax kn (lamN0 x))
    (hstick : ∀ᵐ x ∂μ, ‖contactAuxY c (lamT0 x) (uT0 x)‖ < -F * lamN0 x → uT0 x = 0)
    (hslide : ∀ᵐ x ∂μ, 0 < -F * lamN0 x → -F * lamN0 x ≤ ‖contactAuxY c (lamT0 x) (uT0 x)‖ →
      yPlusEpsMin ≤ ‖contactAuxY c (lamT0 x) (uT0 x)‖ + coulombMismatch F (lamN0 x) (lamT0 x) ∧
        ‖contactAuxY c (lamT0 x) (uT0 x)‖ ≤ yMax ∧
        -coulombMismatch F (lamN0 x) (lamT0 x) ≤ epsBound)
    (hN : ∀ᵐ x ∂μ,
      linearizedNormalComp c (Elasticity.bartonBandisCompliance duMax kn (lamN0 x)) (isClosed x)
        (Elasticity.normalComponent (n x) (dlam x))
        (Elasticity.normalComponent (n x) (du x)) = 0)
    (hT : ∀ᵐ x ∂μ,
      linearizedTangentialComp c F (-F * lamN0 x) (coulombMismatch F (lamN0 x) (lamT0 x))
        (contactAuxY c (lamT0 x) (uT0 x)) (uT0 x)
        (Elasticity.tangentialComponent (n x) (dlam x))
        (Elasticity.tangentialComponent (n x) (du x))
        (Elasticity.normalComponent (n x) (dlam x)) = 0)
    (hi_pair : Integrable (fun x ↦ ⟪dlam x, du x⟫_ℝ) μ)
    (hi_jump : Integrable (fun x ↦ ‖du x‖ ^ 2) μ) :
    ∫ x, ⟪dlam x, du x⟫_ℝ ∂μ ≤
      contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax * ∫ x, ‖du x‖ ^ 2 ∂μ := by
  have hpair_ae :
      (fun x ↦ ⟪dlam x, du x⟫_ℝ) =ᵐ[μ]
        fun x ↦ Elasticity.normalComponent (n x) (dlam x) *
            Elasticity.normalComponent (n x) (du x) +
          ⟪Elasticity.tangentialComponent (n x) (dlam x),
            Elasticity.tangentialComponent (n x) (du x)⟫_ℝ := by
    filter_upwards [hn] with x hnx
    exact Elasticity.inner_eq_normal_add_tangential hnx (dlam x) (du x)
  have hjump_ae :
      (fun x ↦ ‖du x‖ ^ 2) =ᵐ[μ]
        fun x ↦ Elasticity.normalComponent (n x) (du x) ^ 2 +
          ‖Elasticity.tangentialComponent (n x) (du x)‖ ^ 2 := by
    filter_upwards [hn] with x hnx
    exact Elasticity.norm_sq_eq_normal_sq_add_tangential_sq hnx (du x)
  rw [integral_congr_ae hpair_ae, integral_congr_ae hjump_ae]
  exact lemma2_contact_integral hc hF hβmin hymin heps0 hymax0 hβ hstick hslide hN hT
    (hi_pair.congr hpair_ae) (hi_jump.congr hjump_ae)

/-- `L^2(C, μ)` linearized contact bound for `dlamN, duN ∈ Lp ℝ 2 μ` and `dlamT, duT ∈ Lp E 2 μ`:
integrability holds automatically from the `L^2` inner product structure, yielding the Bochner
pairing estimate directly in terms of `‖duN‖ ^ 2 + ‖duT‖ ^ 2`. -/
theorem lemma2_contact_L2
    {C : Type*} [MeasurableSpace C] {μ : Measure C}
    {c F betaBMin yPlusEpsMin epsBound yMax : ℝ}
    {b0 eps betaB : C → ℝ}
    {isClosed : C → Prop} [∀ x, Decidable (isClosed x)]
    {y uT0 : C → E}
    {dlamN duN : Lp ℝ 2 μ} {dlamT duT : Lp E 2 μ}
    (hc : 0 < c) (hF : 0 ≤ F) (hβmin : 0 < betaBMin) (hymin : 0 < yPlusEpsMin)
    (heps0 : 0 ≤ epsBound) (hymax0 : 0 ≤ yMax)
    (hβ : ∀ᵐ x ∂μ, betaBMin ≤ betaB x)
    (hstick : ∀ᵐ x ∂μ, ‖y x‖ < b0 x → uT0 x = 0)
    (hslide : ∀ᵐ x ∂μ, 0 < b0 x → b0 x ≤ ‖y x‖ →
      yPlusEpsMin ≤ ‖y x‖ + eps x ∧ ‖y x‖ ≤ yMax ∧ -eps x ≤ epsBound)
    (hN : ∀ᵐ x ∂μ, linearizedNormalComp c (betaB x) (isClosed x) (dlamN x) (duN x) = 0)
    (hT : ∀ᵐ x ∂μ,
      linearizedTangentialComp c F (b0 x) (eps x) (y x) (uT0 x) (dlamT x) (duT x) (dlamN x) = 0) :
    ∫ x, (dlamN x * duN x + ⟪dlamT x, duT x⟫_ℝ) ∂μ ≤
      contactBoundConst betaBMin yPlusEpsMin c epsBound F yMax * (‖duN‖ ^ 2 + ‖duT‖ ^ 2) := by
  have hiN_pair : Integrable (fun x ↦ dlamN x * duN x) μ := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      L2.integrable_inner (𝕜 := ℝ) dlamN duN
  have hiT_pair : Integrable (fun x ↦ ⟪dlamT x, duT x⟫_ℝ) μ :=
    L2.integrable_inner (𝕜 := ℝ) dlamT duT
  have hiN_sq : Integrable (fun x ↦ duN x ^ 2) μ := by
    simpa only [RCLike.inner_apply, conj_trivial, sq] using
      L2.integrable_inner (𝕜 := ℝ) duN duN
  have hiT_sq : Integrable (fun x ↦ ‖duT x‖ ^ 2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using
      L2.integrable_inner (𝕜 := ℝ) duT duT
  have hnormN : ∫ x, duN x ^ 2 ∂μ = ‖duN‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [sq]
  have hnormT : ∫ x, ‖duT x‖ ^ 2 ∂μ = ‖duT‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact (real_inner_self_eq_norm_sq (duT x)).symm
  have hbound := lemma2_contact_integral hc hF hβmin hymin heps0 hymax0
    hβ hstick hslide hN hT (hiN_pair.add hiT_pair) (hiN_sq.add hiT_sq)
  rw [integral_add hiN_sq hiT_sq, hnormN, hnormT] at hbound
  exact hbound

/-- Counterexample refuting the literal negative-mismatch bound in the sliding regime on
`EuclideanSpace ℝ (Fin 2)`: with positive parameters `c = 10`, `F = 1`, `duMax = 100`,
`kn = 1 / 10`, compressive state `lamN0 = -2`, active sliding state `b0 = 2 ≤ ‖y‖ = 2`,
negative Coulomb mismatch `ε = -1` satisfying `‖y‖ + ε = 1 > 0`, and vanishing linearized normal
and tangential residuals, the literal contact bound evaluated at `ε` is strictly negative
(`-1196 / 125`) while the contact pairing equals `+10`. Replacing `ε` by `|ε| = 1` restores the
valid upper bound. -/
theorem erratumD_lemma2_negative_mismatch_counterexample :
    ∃ (c F duMax kn lamN0 dlamN duN : ℝ)
      (lamT0 uT0 dlamT duT : EuclideanSpace ℝ (Fin 2)),
      0 < c ∧ 0 < F ∧ 0 < duMax ∧ 0 < kn ∧ lamN0 < 0 ∧
      0 < -F * lamN0 ∧
      -F * lamN0 ≤ ‖contactAuxY c lamT0 uT0‖ ∧
      0 < ‖contactAuxY c lamT0 uT0‖ + coulombMismatch F lamN0 lamT0 ∧
      0 < Elasticity.bartonBandisCompliance duMax kn lamN0 ∧
      linearizedNormalComp c (Elasticity.bartonBandisCompliance duMax kn lamN0) True dlamN duN = 0 ∧
      linearizedTangentialComp c F (-F * lamN0) (coulombMismatch F lamN0 lamT0)
        (contactAuxY c lamT0 uT0) uT0 dlamT duT dlamN = 0 ∧
      contactBoundConst (Elasticity.bartonBandisCompliance duMax kn lamN0)
          (‖contactAuxY c lamT0 uT0‖ + coulombMismatch F lamN0 lamT0)
          c (coulombMismatch F lamN0 lamT0) F ‖contactAuxY c lamT0 uT0‖ *
          (duN ^ 2 + ‖duT‖ ^ 2) <
        dlamN * duN + ⟪dlamT, duT⟫_ℝ ∧
      dlamN * duN + ⟪dlamT, duT⟫_ℝ ≤
        contactBoundConst (Elasticity.bartonBandisCompliance duMax kn lamN0)
          (‖contactAuxY c lamT0 uT0‖ + coulombMismatch F lamN0 lamT0)
          c |coulombMismatch F lamN0 lamT0| F ‖contactAuxY c lamT0 uT0‖ *
          (duN ^ 2 + ‖duT‖ ^ 2) := by
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hy_eq : contactAuxY 10 e1 ((1 / 10 : ℝ) • e1) = (2 : ℝ) • e1 := by
    rw [contactAuxY_def, smul_smul]
    norm_num
    rw [← two_smul ℝ e1]
  have hy_norm : ‖contactAuxY 10 e1 ((1 / 10 : ℝ) • e1)‖ = 2 := by
    rw [hy_eq, norm_smul, he1]; norm_num
  have heps_eq : coulombMismatch 1 (-2) e1 = -1 := by
    rw [coulombMismatch_def, he1]; norm_num
  have hβ_eq : Elasticity.bartonBandisCompliance 100 (1 / 10) (-2) = 125 / 18 := by
    rw [Elasticity.bartonBandisCompliance_def]; norm_num
  refine ⟨10, 1, 100, 1 / 10, -2, 0, 0, e1, (1 / 10 : ℝ) • e1, (10 : ℝ) • e1, e1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy_norm]; norm_num
  · rw [hy_norm, heps_eq]; norm_num
  · rw [hβ_eq]; norm_num
  · simp
  · rw [linearizedTangentialComp_of_le (by norm_num) (by rw [hy_norm]; norm_num),
      hy_norm, heps_eq, hy_eq]
    simp only [mul_zero, zero_smul, sub_zero]
    rw [smul_smul]
    norm_num
  · rw [hβ_eq, hy_norm, heps_eq, contactBoundConst_def, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he1]
    norm_num
  · rw [hβ_eq, hy_norm, heps_eq, contactBoundConst_def, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he1]
    norm_num

end ContactBounds

end Poromechanics

end Papers.arxiv_2501_07441
