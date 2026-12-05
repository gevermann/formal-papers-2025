module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Nonlinear dynamics in pulse-modulated feedback drug dosing",
   arXiv:2502.19878 (v1), https://arxiv.org/abs/2502.19878. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19878.JacobianAndStability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverse Controller Design and Nominal Atracurium NMB 1-Cycle Verification

This module formalizes the Section IV inverse-design algorithm and intended-domain verification
on the clinical neuromuscular-blockade (atracurium) 1-cycle of Medvedev, Proskurnikov, and
Zhusubaliyev (`arXiv:2502.19878v1`), together with the Section V aggressive controller synthesis
and pharmacokinetic-mismatch global trajectory boundedness, using standard Lean axioms (`0`
`sorry`, `0` custom axioms).

## Main declarations

- **General Section IV inverse-design algorithm (`eq:F_prime_Phi_prime`)**:
  - `Papers.«arxiv-2502.19878».designSlopePhi`,
    `Papers.«arxiv-2502.19878».designSlopeF`,
    `Papers.«arxiv-2502.19878».designInterceptPhi`,
    `Papers.«arxiv-2502.19878».designInterceptF`,
    `Papers.«arxiv-2502.19878».inverse_design_pwa_oneCycle`.
- **Nominal Section IV atracurium 1-cycle (`T = 20`, `λ = 300`, `F'(ȳ₀) = -0.15`,
  `Φ'(ȳ₀) = 0.29`)**:
  - `Papers.«arxiv-2502.19878».nominalT`,
    `Papers.«arxiv-2502.19878».nominalLam`,
    `Papers.«arxiv-2502.19878».nominalFDeriv`,
    `Papers.«arxiv-2502.19878».nominalPhiDeriv`,
    `Papers.«arxiv-2502.19878».nominalOneCyclePoint`,
    `Papers.«arxiv-2502.19878».nominalExactK1`,
    `Papers.«arxiv-2502.19878».nominalExactK2`,
    `Papers.«arxiv-2502.19878».nominalExactK3`,
    `Papers.«arxiv-2502.19878».nominalExactK4`,
    `Papers.«arxiv-2502.19878».nominalExactF`,
    `Papers.«arxiv-2502.19878».nominalExactPhi`,
    `Papers.«arxiv-2502.19878».nominalOneCyclePoint_enclosure`,
    `Papers.«arxiv-2502.19878».nominalHillOutput_enclosure`,
    `Papers.«arxiv-2502.19878».nominalExactK_enclosure`,
    `Papers.«arxiv-2502.19878».nominal_oneCycle_design_properties`,
    `Papers.«arxiv-2502.19878».nominal_oneCycle_jacobian_signs`,
    `Papers.«arxiv-2502.19878».nominal_oneCycle_isSchurStable`,
    `Papers.«arxiv-2502.19878».nominal_oneCycle_isDiscreteLocallyAsymptoticallyStable`,
    `Papers.«arxiv-2502.19878».nominal_oneCycle_charpoly_pos_multipliers`.
- **Section V aggressive controller & PK-mismatch boundedness**:
  - `Papers.«arxiv-2502.19878».bifFDeriv`,
    `Papers.«arxiv-2502.19878».bifPhiDeriv`,
    `Papers.«arxiv-2502.19878».bifExactK1`,
    `Papers.«arxiv-2502.19878».bifExactK2`,
    `Papers.«arxiv-2502.19878».bifExactK3`,
    `Papers.«arxiv-2502.19878».bifExactK4`,
    `Papers.«arxiv-2502.19878».bifExactF`,
    `Papers.«arxiv-2502.19878».bifExactPhi`,
    `Papers.«arxiv-2502.19878».bifExactK_enclosure`,
    `Papers.«arxiv-2502.19878».bif_oneCycle_design_properties`,
    `Papers.«arxiv-2502.19878».pk_mismatch_uniform_boundedness`.

## Source correspondence

- `EMBC25.tex`, Section IV (`\label{sec:design}`, lines 267--355):
  - `\label{eq:F_prime_Phi_prime}` (lines 312--316) and parameter synthesis equations:
    `designSlopePhi`, `designSlopeF`, `designInterceptPhi`, `designInterceptF`,
    `inverse_design_pwa_oneCycle`.
  - `\label{eq:fp_L300_T20}` (lines 288--292): `nominalOneCyclePoint_enclosure`
    (`X ≈ ![269.5974, 84.5819, 13.6249]`, all three coordinates enclosed within `< 5 × 10⁻⁵`).
  - Hill readout & derivative and synthesized gains (lines 317--335):
    `nominalHillOutput_enclosure` (`φ(ȳ₀) ≈ 2.1256`, `φ'(ȳ₀) ≈ -0.4073`),
    `nominalExactK_enclosure` (`k₁ ≈ 21.5133`, `k₂ ≈ -0.7119`, `k₃ ≈ 299.2173`, `k₄ ≈ 0.3682`).
  - `\label{eq:F_Phi_fixed_point}` (lines 307--311), Jacobian signs, Schur stability, local
    asymptotic stability, and positive real multipliers `{0.2288, 0.1863, 0.0003}`:
    `nominal_oneCycle_jacobian_signs`, `nominal_oneCycle_isSchurStable`,
    `nominal_oneCycle_isDiscreteLocallyAsymptoticallyStable`,
    `nominal_oneCycle_charpoly_pos_multipliers`.
- `EMBC25.tex`, Sections IV--VI (lines 337--355, 553--615):
  - Section V aggressive controller (`F'(ȳ₀) = -1`, `Φ'(ȳ₀) = 4`, `Φ₁ = 5`, `Φ₂ = 50`,
    `F₁ = 150`, `F₂ = 400`): `bifExactK_enclosure`, `bif_oneCycle_design_properties`.
  - Patient pharmacokinetic mismatch (`α ≠ ᾱ`, including `α = 0.11`, `α = 0.04`, `α = 0.0467`):
    `pk_mismatch_uniform_boundedness`.

-/

public section

open Filter Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2502_19878

/-! ### 1. General inverse-design algorithm for piecewise-affine Hill modulation -/

/-- Inverse-design slope `k₂ = Φ'_des / φ'` of the unsaturated frequency-modulation branch. -/
noncomputable def designSlopePhi (φ' Φ'_des : ℝ) : ℝ :=
  Φ'_des / φ'

/-- Definitional expansion of `designSlopePhi`. -/
theorem designSlopePhi_def (φ' Φ'_des : ℝ) :
    designSlopePhi φ' Φ'_des = Φ'_des / φ' := by
  rfl

/-- Evaluation rule for `designSlopePhi`. -/
@[simp, grind =]
theorem designSlopePhi_apply (φ' Φ'_des : ℝ) :
    designSlopePhi φ' Φ'_des = Φ'_des / φ' := by
  rfl

/-- Inverse-design slope `k₄ = F'_des / φ'` of the unsaturated amplitude-modulation branch. -/
noncomputable def designSlopeF (φ' F'_des : ℝ) : ℝ :=
  F'_des / φ'

/-- Definitional expansion of `designSlopeF`. -/
theorem designSlopeF_def (φ' F'_des : ℝ) :
    designSlopeF φ' F'_des = F'_des / φ' := by
  rfl

/-- Evaluation rule for `designSlopeF`. -/
@[simp, grind =]
theorem designSlopeF_apply (φ' F'_des : ℝ) :
    designSlopeF φ' F'_des = F'_des / φ' := by
  rfl

/-- Inverse-design intercept `k₁ = T - k₂ * φ₀` placing the target period `T` at `φ₀`. -/
def designInterceptPhi (φ₀ k₂ T : ℝ) : ℝ :=
  T - k₂ * φ₀

/-- Definitional expansion of `designInterceptPhi`. -/
theorem designInterceptPhi_def (φ₀ k₂ T : ℝ) :
    designInterceptPhi φ₀ k₂ T = T - k₂ * φ₀ := by
  rfl

/-- Evaluation rule for `designInterceptPhi`. -/
@[simp, grind =]
theorem designInterceptPhi_apply (φ₀ k₂ T : ℝ) :
    designInterceptPhi φ₀ k₂ T = T - k₂ * φ₀ := by
  rfl

/-- Inverse-design intercept `k₃ = lam - k₄ * φ₀` placing the target bolus weight `lam` at `φ₀`. -/
def designInterceptF (φ₀ k₄ lam : ℝ) : ℝ :=
  lam - k₄ * φ₀

/-- Definitional expansion of `designInterceptF`. -/
theorem designInterceptF_def (φ₀ k₄ lam : ℝ) :
    designInterceptF φ₀ k₄ lam = lam - k₄ * φ₀ := by
  rfl

/-- Evaluation rule for `designInterceptF`. -/
@[simp, grind =]
theorem designInterceptF_apply (φ₀ k₄ lam : ℝ) :
    designInterceptF φ₀ k₄ lam = lam - k₄ * φ₀ := by
  rfl

/-- **General inverse-design synthesis theorem**: given positive compartmental decay rates
`a₁, a₂, a₃`, positive gains `g₁, g₂`, Hill parameters `c50, γ > 0`, target 1-cycle period
`T ∈ (Φ₁, Φ₂)` and bolus weight `lam ∈ (F₁, F₂)` (with `0 < Φ₁`, `0 < F₁`), and desired
negative-feedback composite slopes `F'_des ≤ 0`, `0 ≤ Φ'_des`, the synthesized saturated
piecewise-affine Hill controller `(F, Φ)` satisfies **C1--C3**, operates strictly inside its
unsaturated affine region at `ȳ₀ = linearOutput X`, realizes `Φ(ȳ₀) = T`, `F(ȳ₀) = lam`,
`HasDerivAt F F'_des ȳ₀`, `HasDerivAt Φ Φ'_des ȳ₀`, makes `X = oneCyclePoint A T lam` the unique
strictly positive fixed point of `firingMap A F Φ` in the nonnegative orthant, and makes `X`
locally asymptotically stable whenever `firingMapJacobian A F Φ X` is Schur stable. -/
theorem inverse_design_pwa_oneCycle
    {a₁ a₂ a₃ g₁ g₂ c50 γ T lam F'_des Φ'_des F₁ F₂ Φ₁ Φ₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hc50 : 0 < c50) (hγ : 0 < γ)
    (hF'_des : F'_des ≤ 0) (hΦ'_des : 0 ≤ Φ'_des)
    (hF₁_pos : 0 < F₁) (hF₁_lt : F₁ < lam) (hlam_lt : lam < F₂)
    (hΦ₁_pos : 0 < Φ₁) (hΦ₁_lt : Φ₁ < T) (hT_lt : T < Φ₂) :
    let A := wienerMatrix a₁ a₂ a₃ g₁ g₂
    let X := oneCyclePoint A T lam
    let yBar₀ := linearOutput X
    let φ₀ := hillOutput c50 γ yBar₀
    let φ' := deriv (hillOutput c50 γ) yBar₀
    let k₂ := designSlopePhi φ' Φ'_des
    let k₁ := designInterceptPhi φ₀ k₂ T
    let k₄ := designSlopeF φ' F'_des
    let k₃ := designInterceptF φ₀ k₄ lam
    let F := compositeModulation (pwaF F₁ F₂ k₃ k₄) (hillOutput c50 γ)
    let Φ := compositeModulation (pwaPhi Φ₁ Φ₂ k₁ k₂) (hillOutput c50 γ)
    IsContinuousMonotoneModulation F Φ ∧
      IsNegativeFeedbackModulation F Φ ∧
      IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂ ∧
      k₂ * φ₀ + k₁ = T ∧
      k₄ * φ₀ + k₃ = lam ∧
      Φ yBar₀ = T ∧
      F yBar₀ = lam ∧
      HasDerivAt F F'_des yBar₀ ∧
      HasDerivAt Φ Φ'_des yBar₀ ∧
      (∀ i, 0 < X i) ∧
      firingMap A F Φ X = X ∧
      (∀ Y : Fin 3 → ℝ, (∀ i, 0 ≤ Y i) → firingMap A F Φ Y = Y → Y = X) ∧
      ((firingMapJacobian A F Φ X).IsSchurStable →
        Dynamics.IsDiscreteLocallyAsymptoticallyStable (firingMap A F Φ) X) := by
  intro A X yBar₀ φ₀ φ' k₂ k₁ k₄ k₃ F Φ
  have hT_pos : 0 < T := hΦ₁_pos.trans hΦ₁_lt
  have hlam_pos : 0 < lam := hF₁_pos.trans hF₁_lt
  have hX_pos : ∀ i, 0 < X i := oneCyclePoint_pos ha₁ ha₂ ha₃ hg₁ hg₂ hT_pos hlam_pos
  have hyBar₀_pos : 0 < yBar₀ := by
    simpa [yBar₀, linearOutput_apply] using hX_pos 2
  have hφ'_neg : φ' < 0 := deriv_hillOutput_neg hc50 hγ hyBar₀_pos
  have hφ'_ne : φ' ≠ 0 := hφ'_neg.ne
  have hk₂_nonpos : k₂ ≤ 0 := div_nonpos_of_nonneg_of_nonpos hΦ'_des hφ'_neg.le
  have hk₄_nonneg : 0 ≤ k₄ := div_nonneg_of_nonpos hF'_des hφ'_neg.le
  have hΦ12 : Φ₁ ≤ Φ₂ := (hΦ₁_lt.trans hT_lt).le
  have hF12 : F₁ ≤ F₂ := (hF₁_lt.trans hlam_lt).le
  obtain ⟨hc1, hc2, hc3⟩ := pwa_hill_modulation_conditions k₁ k₃ hc50 hγ
    hΦ₁_pos hΦ12 hF₁_pos hF12 hk₂_nonpos hk₄_nonneg
  have haffPhi : k₂ * φ₀ + k₁ = T := by simp [k₁, designInterceptPhi_apply]
  have haffF : k₄ * φ₀ + k₃ = lam := by simp [k₃, designInterceptF_apply]
  have hΦ_val : Φ yBar₀ = T := by
    simp only [Φ, compositeModulation_apply, pwaPhi_eq_max_min hΦ12]
    change max Φ₁ (min Φ₂ (k₂ * φ₀ + k₁)) = T
    rw [haffPhi, min_eq_right hT_lt.le, max_eq_right hΦ₁_lt.le]
  have hF_val : F yBar₀ = lam := by
    simp only [F, compositeModulation_apply, pwaF_eq_max_min hF12]
    change max F₁ (min F₂ (k₄ * φ₀ + k₃)) = lam
    rw [haffF, min_eq_right hlam_lt.le, max_eq_right hF₁_lt.le]
  have hφ_deriv : HasDerivAt (hillOutput c50 γ) φ' yBar₀ :=
    (differentiableAt_hillOutput hc50 γ hyBar₀_pos).hasDerivAt
  have hF_deriv : HasDerivAt F F'_des yBar₀ := by
    have hd := hasDerivAt_compositeModulation_pwaF (F₁ := F₁) (F₂ := F₂) (k₃ := k₃) (k₄ := k₄)
      hφ_deriv (haffF.symm ▸ hF₁_lt) (haffF.symm ▸ hlam_lt)
    have hmul : k₄ * φ' = F'_des := div_mul_cancel₀ F'_des hφ'_ne
    simpa [F, hmul] using hd
  have hΦ_deriv : HasDerivAt Φ Φ'_des yBar₀ := by
    have hd := hasDerivAt_compositeModulation_pwaPhi (Φ₁ := Φ₁) (Φ₂ := Φ₂) (k₁ := k₁) (k₂ := k₂)
      hφ_deriv (haffPhi.symm ▸ hΦ₁_lt) (haffPhi.symm ▸ hT_lt)
    have hmul : k₂ * φ' = Φ'_des := div_mul_cancel₀ Φ'_des hφ'_ne
    simpa [Φ, hmul] using hd
  have hfix : firingMap A F Φ X = X := by
    refine (firingMap_eq_self_iff_oneCyclePoint g₁ g₂ ha₁ ha₂ ha₃ (hΦ_val.symm ▸ hT_pos)).mpr ?_
    rw [show Φ (linearOutput X) = T from hΦ_val, show F (linearOutput X) = lam from hF_val]
  have hunique : ∀ Y : Fin 3 → ℝ, (∀ i, 0 ≤ Y i) → firingMap A F Φ Y = Y → Y = X := by
    intro Y hY_nonneg hY_fix
    obtain ⟨Z, _, hZ_uniq⟩ :=
      existsUnique_fixedPt_firingMap ha₁ ha₂ ha₃ hg₁ hg₂ hc1 hc2 hc3
    have hYZ : Y = Z := hZ_uniq Y ⟨hY_nonneg, hY_fix⟩
    have hXZ : X = Z := hZ_uniq X ⟨fun i ↦ (hX_pos i).le, hfix⟩
    exact hYZ.trans hXZ.symm
  refine ⟨hc1, hc2, hc3, haffPhi, haffF, hΦ_val, hF_val, hF_deriv, hΦ_deriv, hX_pos, hfix,
    hunique, fun hschur ↦ ?_⟩
  exact isDiscreteLocallyAsymptoticallyStable_firingMap hfix
    hF_deriv.differentiableAt hΦ_deriv.differentiableAt
    (Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hschur)

/-! ### 2. Nominal atracurium NMB 1-cycle and exact inverse-design controller -/

/-- Nominal clinical 1-cycle inter-firing period `T = 20` (`min`). -/
def nominalT : ℝ := 20

/-- Nominal clinical 1-cycle bolus weight `λ = 300` (`μg/kg`). -/
def nominalLam : ℝ := 300

/-- Nominal target amplitude-modulation slope `F'(ȳ₀) = -0.15`. -/
noncomputable def nominalFDeriv : ℝ := -15 / 100

/-- Nominal target frequency-modulation slope `Φ'(ȳ₀) = 0.29`. -/
noncomputable def nominalPhiDeriv : ℝ := 29 / 100

theorem nominalT_def : nominalT = 20 := by rfl
theorem nominalLam_def : nominalLam = 300 := by rfl
theorem nominalFDeriv_def : nominalFDeriv = -15 / 100 := by rfl
theorem nominalPhiDeriv_def : nominalPhiDeriv = 29 / 100 := by rfl

/-- Exact 1-cycle state `X = oneCyclePoint (nmbMatrix alphaBar) nominalT nominalLam` for the
population-mean atracurium model at `T = 20`, `λ = 300`. -/
noncomputable def nominalOneCyclePoint : Fin 3 → ℝ :=
  oneCyclePoint (nmbMatrix alphaBar) nominalT nominalLam

/-- Definitional expansion of `nominalOneCyclePoint`. -/
theorem nominalOneCyclePoint_def :
    nominalOneCyclePoint = oneCyclePoint (nmbMatrix alphaBar) nominalT nominalLam := by
  rfl

/-- Exact inverse-design slope `k₂` for the nominal atracurium controller. -/
noncomputable def nominalExactK2 : ℝ :=
  designSlopePhi (deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint))
    nominalPhiDeriv

/-- Exact inverse-design intercept `k₁` for the nominal atracurium controller. -/
noncomputable def nominalExactK1 : ℝ :=
  designInterceptPhi (nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint))
    nominalExactK2 nominalT

/-- Exact inverse-design slope `k₄` for the nominal atracurium controller. -/
noncomputable def nominalExactK4 : ℝ :=
  designSlopeF (deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint))
    nominalFDeriv

/-- Exact inverse-design intercept `k₃` for the nominal atracurium controller. -/
noncomputable def nominalExactK3 : ℝ :=
  designInterceptF (nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint))
    nominalExactK4 nominalLam

theorem nominalExactK2_def :
    nominalExactK2 =
      designSlopePhi (deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint))
        nominalPhiDeriv := by rfl

theorem nominalExactK1_def :
    nominalExactK1 =
      designInterceptPhi (nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint))
        nominalExactK2 nominalT := by rfl

theorem nominalExactK4_def :
    nominalExactK4 =
      designSlopeF (deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint))
        nominalFDeriv := by rfl

theorem nominalExactK3_def :
    nominalExactK3 =
      designInterceptF (nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint))
        nominalExactK4 nominalLam := by rfl

/-- Exact nominal composite amplitude-modulation law `F` synthesized via inverse design. -/
noncomputable def nominalExactF : ℝ → ℝ :=
  compositeModulation (pwaF designF1 designF2 nominalExactK3 nominalExactK4)
    (nmbHillOutput gammaBar)

/-- Exact nominal composite frequency-modulation law `Φ` synthesized via inverse design. -/
noncomputable def nominalExactPhi : ℝ → ℝ :=
  compositeModulation (pwaPhi designPhi1 designPhi2 nominalExactK1 nominalExactK2)
    (nmbHillOutput gammaBar)

theorem nominalExactF_def :
    nominalExactF =
      compositeModulation (pwaF designF1 designF2 nominalExactK3 nominalExactK4)
        (nmbHillOutput gammaBar) := by rfl

theorem nominalExactPhi_def :
    nominalExactPhi =
      compositeModulation (pwaPhi designPhi1 designPhi2 nominalExactK1 nominalExactK2)
        (nmbHillOutput gammaBar) := by rfl

@[simp, grind =]
theorem nominalExactF_apply (z : ℝ) :
    nominalExactF z =
      pwaF designF1 designF2 nominalExactK3 nominalExactK4 (nmbHillOutput gammaBar z) := by
  rfl

@[simp, grind =]
theorem nominalExactPhi_apply (z : ℝ) :
    nominalExactPhi z =
      pwaPhi designPhi1 designPhi2 nominalExactK1 nominalExactK2 (nmbHillOutput gammaBar z) := by
  rfl

/-- **Exact nominal 1-cycle design compliance**: on the population-mean atracurium plant
`nmbMatrix alphaBar`, the synthesized nominal controller `(nominalExactF, nominalExactPhi)`
satisfies **C1--C3**, is strictly unsaturated at `ȳ₀`, realizes `Φ(ȳ₀) = 20`, `F(ȳ₀) = 300`,
`F'(ȳ₀) = -0.15`, `Φ'(ȳ₀) = 0.29`, and has `nominalOneCyclePoint` as its unique strictly
positive fixed point in the nonnegative orthant. -/
theorem nominal_oneCycle_design_properties :
    IsContinuousMonotoneModulation nominalExactF nominalExactPhi ∧
      IsNegativeFeedbackModulation nominalExactF nominalExactPhi ∧
      IsBoundedPositiveModulation nominalExactF nominalExactPhi
        designF1 designF2 designPhi1 designPhi2 ∧
      nominalExactPhi (linearOutput nominalOneCyclePoint) = nominalT ∧
      nominalExactF (linearOutput nominalOneCyclePoint) = nominalLam ∧
      HasDerivAt nominalExactF nominalFDeriv (linearOutput nominalOneCyclePoint) ∧
      HasDerivAt nominalExactPhi nominalPhiDeriv (linearOutput nominalOneCyclePoint) ∧
      (∀ i, 0 < nominalOneCyclePoint i) ∧
      firingMap (nmbMatrix alphaBar) nominalExactF nominalExactPhi nominalOneCyclePoint =
        nominalOneCyclePoint ∧
      (∀ Y : Fin 3 → ℝ, (∀ i, 0 ≤ Y i) →
        firingMap (nmbMatrix alphaBar) nominalExactF nominalExactPhi Y = Y →
        Y = nominalOneCyclePoint) := by
  obtain ⟨ha1, ha12, ha23⟩ := nmb_decay_rates_strict_chain alphaBar_pos
  obtain ⟨hg1, hg2⟩ := nmb_gains_pos alphaBar_pos
  have ha2 : 0 < nmbV2 * alphaBar := ha1.trans ha12
  have ha3 : 0 < nmbV3 * alphaBar := ha2.trans ha23
  have hnmb : nmbHillOutput gammaBar = hillOutput nmbC50 gammaBar :=
    funext (nmbHillOutput_def gammaBar)
  have hdes := inverse_design_pwa_oneCycle
    (a₁ := nmbV1 * alphaBar) (a₂ := nmbV2 * alphaBar) (a₃ := nmbV3 * alphaBar)
    (g₁ := nmbV1 * alphaBar) (g₂ := nmbV2 * nmbV3 * alphaBar ^ 2)
    (c50 := nmbC50) (γ := gammaBar)
    (T := nominalT) (lam := nominalLam)
    (F'_des := nominalFDeriv) (Φ'_des := nominalPhiDeriv)
    (F₁ := designF1) (F₂ := designF2) (Φ₁ := designPhi1) (Φ₂ := designPhi2)
    ha1 ha2 ha3 hg1 hg2 nmbC50_pos gammaBar_pos
    (by norm_num [nominalFDeriv_def]) (by norm_num [nominalPhiDeriv_def])
    (by norm_num [designF1_def]) (by norm_num [designF1_def, nominalLam_def])
    (by norm_num [nominalLam_def, designF2_def])
    (by norm_num [designPhi1_def]) (by norm_num [designPhi1_def, nominalT_def])
    (by norm_num [nominalT_def, designPhi2_def])
  dsimp only at hdes
  rw [← nmbMatrix_def alphaBar, ← nominalOneCyclePoint_def, ← hnmb,
    ← nominalExactK2_def, ← nominalExactK1_def, ← nominalExactK4_def, ← nominalExactK3_def,
    ← nominalExactF_def, ← nominalExactPhi_def] at hdes
  exact ⟨hdes.1, hdes.2.1, hdes.2.2.1, hdes.2.2.2.2.2.1, hdes.2.2.2.2.2.2.1,
    hdes.2.2.2.2.2.2.2.1, hdes.2.2.2.2.2.2.2.2.1, hdes.2.2.2.2.2.2.2.2.2.1,
    hdes.2.2.2.2.2.2.2.2.2.2.1, hdes.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Sign verification on the nominal atracurium 1-cycle**: at `nominalOneCyclePoint`,
`J > 0`, `D < 0`, and `W K < 0` hold coordinatewise. -/
theorem nominal_oneCycle_jacobian_signs :
    (∀ i, 0 < jacobianJ (nmbMatrix alphaBar) nominalT i) ∧
      (∀ i, jacobianD (nmbMatrix alphaBar) nominalOneCyclePoint i < 0) ∧
      (∀ i, (jacobianW (jacobianJ (nmbMatrix alphaBar) nominalT)
          (jacobianD (nmbMatrix alphaBar) nominalOneCyclePoint) *
        jacobianK nominalFDeriv nominalPhiDeriv) i 0 < 0) := by
  obtain ⟨ha1, ha12, ha23⟩ := nmb_decay_rates_strict_chain alphaBar_pos
  obtain ⟨hg1, hg2⟩ := nmb_gains_pos alphaBar_pos
  have ha2 : 0 < nmbV2 * alphaBar := ha1.trans ha12
  have ha3 : 0 < nmbV3 * alphaBar := ha2.trans ha23
  have hT_pos : 0 < nominalT := by norm_num [nominalT_def]
  have hlam_pos : 0 < nominalLam := by norm_num [nominalLam_def]
  have hJ : ∀ i, 0 < jacobianJ (nmbMatrix alphaBar) nominalT i := by
    rw [nmbMatrix_def]
    exact jacobianJ_pos _ _ _ hg1 hg2 hT_pos
  have hD : ∀ i, jacobianD (nmbMatrix alphaBar) nominalOneCyclePoint i < 0 := by
    rw [nominalOneCyclePoint_def, nmbMatrix_def]
    exact jacobianD_oneCyclePoint_neg ha1 ha2 ha3 hg1 hg2 hT_pos hlam_pos
  have hWK : ∀ (i : Fin 3) (j : Fin 1),
      (jacobianW (jacobianJ (nmbMatrix alphaBar) nominalT)
          (jacobianD (nmbMatrix alphaBar) nominalOneCyclePoint) *
        jacobianK nominalFDeriv nominalPhiDeriv) i j < 0 :=
    (jacobianWK_neg_iff_of_signs hJ hD (by norm_num [nominalFDeriv_def])
      (by norm_num [nominalPhiDeriv_def])).mpr
      (Or.inl (by norm_num [nominalFDeriv_def]))
  exact ⟨hJ, hD, fun i ↦ hWK i 0⟩

/-! ### 3. Rigorous enclosures for the nominal 1-cycle, Hill readout, and controller gains -/

private lemma exp_187_250_bounds :
    (211277023 / 100000000 : ℝ) < Real.exp (187 / 250 : ℝ) ∧
      Real.exp (187 / 250 : ℝ) < 211277025 / 100000000 := by
  have hlo := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 187 / 250) 10
  have hhi := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 187 / 250)
    (by norm_num : (187 / 250 : ℝ) ≤ 1) (by decide : 0 < 10)
  constructor
  · refine lt_of_lt_of_le ?_ hlo
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine lt_of_le_of_lt hhi ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma nominal_exp_powers :
    Real.exp (nmbV1 * alphaBar * nominalT) = Real.exp (187 / 250 : ℝ) ∧
      Real.exp (nmbV2 * alphaBar * nominalT) = Real.exp (187 / 250 : ℝ) ^ 4 ∧
      Real.exp (nmbV3 * alphaBar * nominalT) = Real.exp (187 / 250 : ℝ) ^ 10 := by
  refine ⟨?_, ?_, ?_⟩
  · congr 1; norm_num [nmbV1_def, alphaBar_def, nominalT_def]
  · rw [← Real.exp_nat_mul]; congr 1; norm_num [nmbV2_def, alphaBar_def, nominalT_def]
  · rw [← Real.exp_nat_mul]; congr 1; norm_num [nmbV3_def, alphaBar_def, nominalT_def]

private lemma nominal_u_pow_bounds :
    (211277023 / 100000000 : ℝ) < Real.exp (187 / 250 : ℝ) ∧
      Real.exp (187 / 250 : ℝ) < 211277025 / 100000000 ∧
      (19925492 / 1000000 : ℝ) < Real.exp (187 / 250 : ℝ) ^ 4 ∧
      Real.exp (187 / 250 : ℝ) ^ 4 < 19925494 / 1000000 ∧
      (177224 / 100 : ℝ) < Real.exp (187 / 250 : ℝ) ^ 10 ∧
      Real.exp (187 / 250 : ℝ) ^ 10 < 177225 / 100 := by
  set u := Real.exp (187 / 250 : ℝ)
  obtain ⟨hlo, hhi⟩ := exp_187_250_bounds
  have hu0 : (0 : ℝ) ≤ 211277023 / 100000000 := by norm_num
  have hu_pos : 0 < u := Real.exp_pos _
  have h4_lo : (211277023 / 100000000 : ℝ) ^ 4 < u ^ 4 :=
    pow_lt_pow_left₀ hlo hu0 (by decide)
  have h4_hi : u ^ 4 < (211277025 / 100000000 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hhi hu_pos.le (by decide)
  have h10_lo : (211277023 / 100000000 : ℝ) ^ 10 < u ^ 10 :=
    pow_lt_pow_left₀ hlo hu0 (by decide)
  have h10_hi : u ^ 10 < (211277025 / 100000000 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ hhi hu_pos.le (by decide)
  refine ⟨hlo, hhi, ?_, ?_, ?_, ?_⟩
  · exact lt_trans (by norm_num) h4_lo
  · exact lt_trans h4_hi (by norm_num)
  · exact lt_trans (by norm_num) h10_lo
  · exact lt_trans h10_hi (by norm_num)

private lemma nominalOneCyclePoint_coords_eq :
    nominalOneCyclePoint 0 = 300 / (Real.exp (187 / 250 : ℝ) - 1) ∧
      nominalOneCyclePoint 1 =
        100 / (Real.exp (187 / 250 : ℝ) - 1) - 100 / (Real.exp (187 / 250 : ℝ) ^ 4 - 1) ∧
      nominalOneCyclePoint 2 = (2244 / 5 : ℝ) *
        (1 / (27 * (Real.exp (187 / 250 : ℝ) - 1)) -
          1 / (18 * (Real.exp (187 / 250 : ℝ) ^ 4 - 1)) +
          1 / (54 * (Real.exp (187 / 250 : ℝ) ^ 10 - 1))) := by
  obtain ⟨ha1, ha12, ha23⟩ := nmb_decay_rates_strict_chain alphaBar_pos
  have ha2 : 0 < nmbV2 * alphaBar := ha1.trans ha12
  have ha3 : 0 < nmbV3 * alphaBar := ha2.trans ha23
  have ha13 : nmbV1 * alphaBar < nmbV3 * alphaBar := ha12.trans ha23
  have hT : 0 < nominalT := by norm_num [nominalT_def]
  obtain ⟨he1, he2, he3⟩ := nominal_exp_powers
  have h0 := oneCyclePoint_zero_apply (g₁ := nmbV1 * alphaBar)
    (g₂ := nmbV2 * nmbV3 * alphaBar ^ 2) (lam := nominalLam) ha1 ha2 ha3 ha12.ne ha13.ne ha23.ne hT
  have h1 := oneCyclePoint_one_apply (g₁ := nmbV1 * alphaBar)
    (g₂ := nmbV2 * nmbV3 * alphaBar ^ 2) (lam := nominalLam) ha1 ha2 ha3 ha12.ne ha13.ne ha23.ne hT
  have h2 := oneCyclePoint_two_apply (g₁ := nmbV1 * alphaBar)
    (g₂ := nmbV2 * nmbV3 * alphaBar ^ 2) (lam := nominalLam) ha1 ha2 ha3 ha12.ne ha13.ne ha23.ne hT
  rw [← nmbMatrix_def alphaBar, ← nominalOneCyclePoint_def] at h0 h1 h2
  rw [h0, h1, h2, he1, he2, he3]
  set u := Real.exp (187 / 250 : ℝ)
  obtain ⟨hu_lo, _, hu4_lo, _, hu10_lo, _⟩ := nominal_u_pow_bounds
  have hu1_ne : u - 1 ≠ 0 := by linarith
  have hu4_ne : u ^ 4 - 1 ≠ 0 := by linarith
  have hu10_ne : u ^ 10 - 1 ≠ 0 := by linarith
  refine ⟨by rw [nominalLam_def], ?_, ?_⟩
  · rw [nominalLam_def, nmbV1_def, nmbV2_def, alphaBar_def]; field_simp [hu1_ne, hu4_ne]; ring
  · rw [nominalLam_def, nmbV1_def, nmbV2_def, nmbV3_def, alphaBar_def]
    field_simp [hu1_ne, hu4_ne, hu10_ne]; ring

private lemma nominalOneCyclePoint_tight_bounds :
    (26959743 / 100000 : ℝ) < nominalOneCyclePoint 0 ∧
      nominalOneCyclePoint 0 < 26959744 / 100000 ∧
      (8458193 / 100000 : ℝ) < nominalOneCyclePoint 1 ∧
      nominalOneCyclePoint 1 < 8458194 / 100000 ∧
      (13624939 / 1000000 : ℝ) < nominalOneCyclePoint 2 ∧
      nominalOneCyclePoint 2 < 13624941 / 1000000 := by
  set u := Real.exp (187 / 250 : ℝ)
  obtain ⟨hu_lo, hu_hi, hu4_lo, hu4_hi, hu10_lo, hu10_hi⟩ := nominal_u_pow_bounds
  obtain ⟨h0, h1, h2⟩ := nominalOneCyclePoint_coords_eq
  have hd1_lo : (0 : ℝ) < 211277023 / 100000000 - 1 := by norm_num
  have hd1_pos : 0 < u - 1 := by linarith
  have hd4_lo : (0 : ℝ) < 19925492 / 1000000 - 1 := by norm_num
  have hd4_pos : 0 < u ^ 4 - 1 := by linarith
  have hd10_lo : (0 : ℝ) < 177224 / 100 - 1 := by norm_num
  have hd10_pos : 0 < u ^ 10 - 1 := by linarith
  have hr1_lo : 1 / (211277025 / 100000000 - 1 : ℝ) < 1 / (u - 1) :=
    one_div_lt_one_div_of_lt hd1_pos (by linarith)
  have hr1_hi : 1 / (u - 1) < 1 / (211277023 / 100000000 - 1 : ℝ) :=
    one_div_lt_one_div_of_lt hd1_lo (by linarith)
  have hr4_lo : 1 / (19925494 / 1000000 - 1 : ℝ) < 1 / (u ^ 4 - 1) :=
    one_div_lt_one_div_of_lt hd4_pos (by linarith)
  have hr4_hi : 1 / (u ^ 4 - 1) < 1 / (19925492 / 1000000 - 1 : ℝ) :=
    one_div_lt_one_div_of_lt hd4_lo (by linarith)
  have hr10_lo : 1 / (177225 / 100 - 1 : ℝ) < 1 / (u ^ 10 - 1) :=
    one_div_lt_one_div_of_lt hd10_pos (by linarith)
  have hr10_hi : 1 / (u ^ 10 - 1) < 1 / (177224 / 100 - 1 : ℝ) :=
    one_div_lt_one_div_of_lt hd10_lo (by linarith)
  rw [h0, h1, h2]
  have h0' : (300 : ℝ) / (u - 1) = 300 * (1 / (u - 1)) := by ring
  have h1' : (100 : ℝ) / (u - 1) - 100 / (u ^ 4 - 1) =
      100 * (1 / (u - 1)) - 100 * (1 / (u ^ 4 - 1)) := by ring
  have h2' : (2244 / 5 : ℝ) *
      (1 / (27 * (u - 1)) - 1 / (18 * (u ^ 4 - 1)) + 1 / (54 * (u ^ 10 - 1))) =
      (2244 / 135 : ℝ) * (1 / (u - 1)) - (2244 / 90 : ℝ) * (1 / (u ^ 4 - 1)) +
        (2244 / 270 : ℝ) * (1 / (u ^ 10 - 1)) := by
    field_simp [hd1_pos.ne', hd4_pos.ne', hd10_pos.ne']; ring
  rw [h0', h1', h2']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Verified 1-cycle coordinate enclosure**: every coordinate of `nominalOneCyclePoint` agrees
with the four-decimal vector `![269.5974, 84.5819, 13.6249]` to strictly better than
`5 × 10⁻⁵`. -/
theorem nominalOneCyclePoint_enclosure :
    |nominalOneCyclePoint 0 - 2695974 / 10000| < 5 / 100000 ∧
      |nominalOneCyclePoint 1 - 845819 / 10000| < 5 / 100000 ∧
      |nominalOneCyclePoint 2 - 136249 / 10000| < 5 / 100000 := by
  obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ := nominalOneCyclePoint_tight_bounds
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma nominal_rpow_ratio_bounds :
    (460456 / 10000 : ℝ) < (nominalOneCyclePoint 2 / nmbC50) ^ gammaBar ∧
      (nominalOneCyclePoint 2 / nmbC50) ^ gammaBar < 460459 / 10000 := by
  obtain ⟨_, _, _, _, hy_lo, hy_hi⟩ := nominalOneCyclePoint_tight_bounds
  set q : ℝ := nominalOneCyclePoint 2 / nmbC50
  have hq_lo : (13624939 / 1000000 : ℝ) / (32425 / 10000) < q := by
    dsimp [q]; rw [nmbC50_def]; exact div_lt_div_of_pos_right hy_lo (by norm_num)
  have hq_hi : q < (13624941 / 1000000 : ℝ) / (32425 / 10000) := by
    dsimp [q]; rw [nmbC50_def]; exact div_lt_div_of_pos_right hy_hi (by norm_num)
  have hq_pos : 0 < q := lt_trans (by norm_num) hq_lo
  have hL_lo_exp : Real.exp (1435557 / 1000000 : ℝ) < q := by
    have hhalf_hi := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1435557 / 2000000)
      (by norm_num : (1435557 / 2000000 : ℝ) ≤ 1) (by decide : 0 < 9)
    have hhalf_lt : Real.exp (1435557 / 2000000 : ℝ) < 20498745 / 10000000 := by
      refine lt_of_le_of_lt hhalf_hi ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hsq : Real.exp (1435557 / 1000000 : ℝ) = Real.exp (1435557 / 2000000 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hsq]
    have hpow : Real.exp (1435557 / 2000000 : ℝ) ^ 2 < (20498745 / 10000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hhalf_lt (Real.exp_pos _).le (by decide)
    exact lt_trans (lt_trans hpow (by norm_num)) hq_lo
  have hL_hi_exp : q < Real.exp (717779 / 500000 : ℝ) := by
    have hhalf_lo := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 717779 / 1000000) 9
    have hhalf_gt : (20498750 / 10000000 : ℝ) < Real.exp (717779 / 1000000 : ℝ) := by
      refine lt_of_lt_of_le ?_ hhalf_lo
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hsq : Real.exp (717779 / 500000 : ℝ) = Real.exp (717779 / 1000000 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hsq]
    have hpow : (20498750 / 10000000 : ℝ) ^ 2 < Real.exp (717779 / 1000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hhalf_gt (by norm_num) (by decide)
    exact lt_trans (lt_trans hq_hi (by norm_num)) hpow
  have hlog_lo : (1435557 / 1000000 : ℝ) < Real.log q :=
    (Real.lt_log_iff_exp_lt hq_pos).mpr hL_lo_exp
  have hlog_hi : Real.log q < 717779 / 500000 :=
    (Real.log_lt_iff_lt_exp hq_pos).mpr hL_hi_exp
  rw [Real.rpow_def_of_pos hq_pos]
  constructor
  · have harg : (gammaBar * (1435557 / 1000000 : ℝ)) < Real.log q * gammaBar := by
      nlinarith [gammaBar_pos]
    have h4_lo := Real.sum_le_exp_of_nonneg
      (by norm_num : (0 : ℝ) ≤ (26677 / 10000 : ℝ) * (1435557 / 1000000) / 4) 10
    have h4_gt : (2604936 / 1000000 : ℝ) <
        Real.exp ((26677 / 10000 : ℝ) * (1435557 / 1000000) / 4) := by
      refine lt_of_lt_of_le ?_ h4_lo
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hpow4 : (2604936 / 1000000 : ℝ) ^ 4 <
        Real.exp ((26677 / 10000 : ℝ) * (1435557 / 1000000) / 4) ^ 4 :=
      pow_lt_pow_left₀ h4_gt (by norm_num) (by decide)
    have hexp4 : Real.exp (gammaBar * (1435557 / 1000000 : ℝ)) =
        Real.exp ((26677 / 10000 : ℝ) * (1435557 / 1000000) / 4) ^ 4 := by
      rw [← Real.exp_nat_mul, gammaBar_def]; congr 1; ring
    exact lt_trans (lt_trans (by norm_num) hpow4) (hexp4 ▸ Real.exp_lt_exp.mpr harg)
  · have harg : Real.log q * gammaBar < gammaBar * (717779 / 500000 : ℝ) := by
      nlinarith [gammaBar_pos]
    have h4_hi := Real.exp_bound'
      (by norm_num : (0 : ℝ) ≤ (26677 / 10000 : ℝ) * (717779 / 500000) / 4)
      (by norm_num : (26677 / 10000 : ℝ) * (717779 / 500000) / 4 ≤ 1) (by decide : 0 < 10)
    have h4_lt : Real.exp ((26677 / 10000 : ℝ) * (717779 / 500000) / 4) < 2604940 / 1000000 := by
      refine lt_of_le_of_lt h4_hi ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hpow4 : Real.exp ((26677 / 10000 : ℝ) * (717779 / 500000) / 4) ^ 4 <
        (2604940 / 1000000 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h4_lt (Real.exp_pos _).le (by decide)
    have hexp4 : Real.exp (gammaBar * (717779 / 500000 : ℝ)) =
        Real.exp ((26677 / 10000 : ℝ) * (717779 / 500000) / 4) ^ 4 := by
      rw [← Real.exp_nat_mul, gammaBar_def]; congr 1; ring
    exact lt_trans (Real.exp_lt_exp.mpr harg) (lt_trans (hexp4.symm ▸ hpow4) (by norm_num))

private lemma nominal_hill_and_deriv_bounds :
    (100 / (1 + 460459 / 10000 : ℝ)) <
        nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint) ∧
      nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint) <
        100 / (1 + 460456 / 10000 : ℝ) ∧
      -(100 * (26677 / 10000 : ℝ) * (460456 / 10000) /
          ((13624939 / 1000000) * (1 + 460456 / 10000) ^ 2)) <
        deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint) ∧
      deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint) <
        -(100 * (26677 / 10000 : ℝ) * (460459 / 10000) /
          ((13624941 / 1000000) * (1 + 460459 / 10000) ^ 2)) := by
  set yBar₀ := linearOutput nominalOneCyclePoint
  obtain ⟨_, _, _, _, hy_lo, hy_hi⟩ := nominalOneCyclePoint_tight_bounds
  obtain ⟨hr_lo, hr_hi⟩ := nominal_rpow_ratio_bounds
  set y : ℝ := nominalOneCyclePoint 2
  set r : ℝ := (y / nmbC50) ^ gammaBar
  have hy_eq : yBar₀ = y := linearOutput_apply nominalOneCyclePoint
  have hy_pos : 0 < y := lt_trans (by norm_num) hy_lo
  have hr_pos : 0 < r := lt_trans (by norm_num) hr_lo
  have h1r_pos : 0 < 1 + r := by linarith
  have hc_pos : 0 < nmbC50 ^ gammaBar := Real.rpow_pos_of_pos nmbC50_pos gammaBar
  have hr_eq : y ^ gammaBar = nmbC50 ^ gammaBar * r := by
    dsimp [r]
    rw [Real.div_rpow hy_pos.le nmbC50_pos.le, mul_div_cancel₀ _ hc_pos.ne']
  have hphi_eq : nmbHillOutput gammaBar yBar₀ = 100 / (1 + r) := by
    rw [hy_eq, nmbHillOutput_def, hillOutput_def, hr_eq]
    field_simp [hc_pos.ne', h1r_pos.ne']
  have hderiv_eq : deriv (nmbHillOutput gammaBar) yBar₀ =
      -(100 * gammaBar * r / (y * (1 + r) ^ 2)) := by
    have hnmb : nmbHillOutput gammaBar = hillOutput nmbC50 gammaBar :=
      funext (nmbHillOutput_def gammaBar)
    rw [hy_eq, hnmb, deriv_hillOutput nmbC50_pos gammaBar hy_pos]
    have hy_split : y ^ (gammaBar - 1) = y ^ gammaBar / y := by
      rw [Real.rpow_sub hy_pos, Real.rpow_one]
    rw [hy_split, hr_eq]
    have h1r2 : (1 + r) ^ 2 ≠ 0 := pow_ne_zero 2 h1r_pos.ne'
    field_simp [hy_pos.ne', hc_pos.ne', h1r2]
  have hmono_r : ∀ a b : ℝ, 1 < a → a < b → b / (1 + b) ^ 2 < a / (1 + a) ^ 2 := by
    intro a b ha hab
    have h1a : 0 < (1 + a) ^ 2 := sq_pos_of_pos (by linarith)
    have h1b : 0 < (1 + b) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_lt_div_iff₀ h1b h1a]
    have hprod : 0 < (b - a) * (a * b - 1) :=
      mul_pos (by linarith) (by nlinarith)
    nlinarith
  have hrat_lo : (460459 / 10000 : ℝ) / (1 + 460459 / 10000) ^ 2 < r / (1 + r) ^ 2 :=
    hmono_r r (460459 / 10000) (lt_trans (by norm_num) hr_lo) hr_hi
  have hrat_hi : r / (1 + r) ^ 2 < (460456 / 10000 : ℝ) / (1 + 460456 / 10000) ^ 2 :=
    hmono_r (460456 / 10000) r (by norm_num) hr_lo
  have h1r2_ne : (1 + r) ^ 2 ≠ 0 := pow_ne_zero 2 h1r_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hphi_eq]; exact div_lt_div_of_pos_left (by norm_num) h1r_pos (by linarith)
  · rw [hphi_eq]; exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  · rw [hderiv_eq, gammaBar_def, neg_lt_neg_iff]
    have hrew1 : 100 * (26677 / 10000 : ℝ) * r / (y * (1 + r) ^ 2) =
        (100 * (26677 / 10000 : ℝ)) * (r / (1 + r) ^ 2) / y := by
      field_simp [hy_pos.ne', h1r2_ne]
    have hrew2 : 100 * (26677 / 10000 : ℝ) * (460456 / 10000) /
        ((13624939 / 1000000) * (1 + 460456 / 10000) ^ 2) =
        (100 * (26677 / 10000 : ℝ)) * ((460456 / 10000) / (1 + 460456 / 10000) ^ 2) /
          (13624939 / 1000000) := by ring
    rw [hrew1, hrew2]
    refine div_lt_div₀ ?_ hy_lo.le (by positivity) (by norm_num)
    exact mul_lt_mul_of_pos_left hrat_hi (by norm_num)
  · rw [hderiv_eq, gammaBar_def, neg_lt_neg_iff]
    have hrew1 : 100 * (26677 / 10000 : ℝ) * r / (y * (1 + r) ^ 2) =
        (100 * (26677 / 10000 : ℝ)) * (r / (1 + r) ^ 2) / y := by
      field_simp [hy_pos.ne', h1r2_ne]
    have hrew2 : 100 * (26677 / 10000 : ℝ) * (460459 / 10000) /
        ((13624941 / 1000000) * (1 + 460459 / 10000) ^ 2) =
        (100 * (26677 / 10000 : ℝ)) * ((460459 / 10000) / (1 + 460459 / 10000) ^ 2) /
          (13624941 / 1000000) := by ring
    rw [hrew1, hrew2]
    refine div_lt_div₀ ?_ hy_hi.le (by positivity) hy_pos
    exact mul_lt_mul_of_pos_left hrat_lo (by norm_num)

/-- **Verified Hill readout & derivative enclosure**: at the nominal 1-cycle output `ȳ₀`,
`φ(ȳ₀)` and `φ'(ȳ₀)` agree with the four-decimal values `2.1256` and `-0.4073` to strictly
better than `5 × 10⁻⁵`. -/
theorem nominalHillOutput_enclosure :
    let yBar₀ := linearOutput nominalOneCyclePoint
    |nmbHillOutput gammaBar yBar₀ - 21256 / 10000| < 5 / 100000 ∧
      |deriv (nmbHillOutput gammaBar) yBar₀ - (-4073 / 10000)| < 5 / 100000 := by
  dsimp only
  obtain ⟨hφ_lo, hφ_hi, hφ'_lo, hφ'_hi⟩ := nominal_hill_and_deriv_bounds
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- **Verified nominal controller-gain enclosure**: the exact inverse-design parameters
`(nominalExactK1, nominalExactK2, nominalExactK3, nominalExactK4)` agree with the four-decimal
published gains `(designK1, designK2, designK3, designK4)` (`21.5133, -0.7119, 299.2173, 0.3682`)
to strictly better than `5 × 10⁻⁵`. -/
theorem nominalExactK_enclosure :
    |nominalExactK1 - designK1| < 5 / 100000 ∧
      |nominalExactK2 - designK2| < 5 / 100000 ∧
      |nominalExactK3 - designK3| < 5 / 100000 ∧
      |nominalExactK4 - designK4| < 5 / 100000 := by
  obtain ⟨hφ_lo, hφ_hi, hφ'_lo, hφ'_hi⟩ := nominal_hill_and_deriv_bounds
  set φ₀ := nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint)
  set φ' := deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint)
  set p_lo : ℝ := 100 * (26677 / 10000) * (460459 / 10000) /
    ((13624941 / 1000000) * (1 + 460459 / 10000) ^ 2)
  set p_hi : ℝ := 100 * (26677 / 10000) * (460456 / 10000) /
    ((13624939 / 1000000) * (1 + 460456 / 10000) ^ 2)
  have hp_lo_pos : 0 < p_lo := by positivity
  have hneg_lo : p_lo < -φ' := by linarith
  have hneg_hi : -φ' < p_hi := by linarith
  have hneg_pos : 0 < -φ' := hp_lo_pos.trans hneg_lo
  have hk2_eq : nominalExactK2 = -(29 / 100 / (-φ')) := by
    rw [nominalExactK2_def, designSlopePhi_apply, nominalPhiDeriv_def]; ring
  have hk2_lo : -(29 / 100 / p_lo) < nominalExactK2 := by
    rw [hk2_eq, neg_lt_neg_iff]; exact div_lt_div_of_pos_left (by norm_num) hp_lo_pos hneg_lo
  have hk2_hi : nominalExactK2 < -(29 / 100 / p_hi) := by
    rw [hk2_eq, neg_lt_neg_iff]; exact div_lt_div_of_pos_left (by norm_num) hneg_pos hneg_hi
  have hk4_eq : nominalExactK4 = (15 / 100) / (-φ') := by
    rw [nominalExactK4_def, designSlopeF_apply, nominalFDeriv_def]; ring
  have hk4_lo : (15 / 100) / p_hi < nominalExactK4 := by
    rw [hk4_eq]; exact div_lt_div_of_pos_left (by norm_num) hneg_pos hneg_hi
  have hk4_hi : nominalExactK4 < (15 / 100) / p_lo := by
    rw [hk4_eq]; exact div_lt_div_of_pos_left (by norm_num) hp_lo_pos hneg_lo
  have hk1_eq : nominalExactK1 = 20 + (-nominalExactK2) * φ₀ := by
    rw [nominalExactK1_def, designInterceptPhi_apply, nominalT_def]; ring
  have hk3_eq : nominalExactK3 = 300 - nominalExactK4 * φ₀ := by
    rw [nominalExactK3_def, designInterceptF_apply, nominalLam_def]
  have hφ_pos : 0 < φ₀ := lt_trans (by norm_num) hφ_lo
  have hk2_neg_lo :
      (29 / 100 / p_hi) * (100 / (1 + 460459 / 10000 : ℝ)) < (-nominalExactK2) * φ₀ :=
    mul_lt_mul'' (by linarith) hφ_lo (by positivity) (by norm_num)
  have hk2_neg_hi :
      (-nominalExactK2) * φ₀ < (29 / 100 / p_lo) * (100 / (1 + 460456 / 10000 : ℝ)) :=
    mul_lt_mul'' (by linarith) hφ_hi (by linarith) hφ_pos.le
  have hk4_prod_lo :
      ((15 / 100) / p_hi) * (100 / (1 + 460459 / 10000 : ℝ)) < nominalExactK4 * φ₀ :=
    mul_lt_mul'' hk4_lo hφ_lo (by positivity) (by norm_num)
  have hk4_prod_hi :
      nominalExactK4 * φ₀ < ((15 / 100) / p_lo) * (100 / (1 + 460456 / 10000 : ℝ)) :=
    mul_lt_mul'' hk4_hi hφ_hi (lt_trans (by positivity) hk4_lo).le hφ_pos.le
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
  · rw [hk1_eq, designK1_def]; dsimp only [p_hi] at hk2_neg_lo; linarith
  · rw [hk1_eq, designK1_def]; dsimp only [p_lo] at hk2_neg_hi; linarith
  · rw [designK2_def]; dsimp only [p_lo] at hk2_lo; linarith
  · rw [designK2_def]; dsimp only [p_hi] at hk2_hi; linarith
  · rw [hk3_eq, designK3_def]; dsimp only [p_lo] at hk4_prod_hi; linarith
  · rw [hk3_eq, designK3_def]; dsimp only [p_hi] at hk4_prod_lo; linarith
  · rw [designK4_def]; dsimp only [p_hi] at hk4_lo; linarith
  · rw [designK4_def]; dsimp only [p_lo] at hk4_hi; linarith

/-! ### 4. Schur stability and positive multipliers of the nominal 1-cycle -/

private lemma nominal_exp_matrix_entries :
    NormedSpace.exp (nominalT • nmbMatrix alphaBar) 0 0 =
        1 / Real.exp (187 / 250 : ℝ) ∧
      NormedSpace.exp (nominalT • nmbMatrix alphaBar) 0 1 = 0 ∧
      NormedSpace.exp (nominalT • nmbMatrix alphaBar) 0 2 = 0 ∧
      NormedSpace.exp (nominalT • nmbMatrix alphaBar) 1 0 =
        (1 / Real.exp (187 / 250 : ℝ) - 1 / Real.exp (187 / 250 : ℝ) ^ 4) / 3 ∧
      NormedSpace.exp (nominalT • nmbMatrix alphaBar) 1 1 =
        1 / Real.exp (187 / 250 : ℝ) ^ 4 ∧
      NormedSpace.exp (nominalT • nmbMatrix alphaBar) 1 2 = 0 ∧
      NormedSpace.exp (nominalT • nmbMatrix alphaBar) 2 0 =
        (40 * (374 / 10000 : ℝ)) *
          (1 / (27 * Real.exp (187 / 250 : ℝ)) -
            1 / (18 * Real.exp (187 / 250 : ℝ) ^ 4) +
            1 / (54 * Real.exp (187 / 250 : ℝ) ^ 10)) ∧
      NormedSpace.exp (nominalT • nmbMatrix alphaBar) 2 1 =
        (20 * (374 / 10000 : ℝ) / 3) *
          (1 / Real.exp (187 / 250 : ℝ) ^ 4 - 1 / Real.exp (187 / 250 : ℝ) ^ 10) ∧
      NormedSpace.exp (nominalT • nmbMatrix alphaBar) 2 2 =
        1 / Real.exp (187 / 250 : ℝ) ^ 10 := by
  set u := Real.exp (187 / 250 : ℝ)
  have hu_ne : u ≠ 0 := (Real.exp_pos _).ne'
  obtain ⟨_, ha12, ha23⟩ := nmb_decay_rates_strict_chain alphaBar_pos
  have ha13 : nmbV1 * alphaBar < nmbV3 * alphaBar := ha12.trans ha23
  have hE : NormedSpace.exp (nominalT • nmbMatrix alphaBar) =
      wienerExpMatrix (nmbV1 * alphaBar) (nmbV2 * alphaBar) (nmbV3 * alphaBar)
        (nmbV1 * alphaBar) (nmbV2 * nmbV3 * alphaBar ^ 2) nominalT := by
    rw [nmbMatrix_def]
    exact exp_smul_wienerMatrix_eq _ _ _ _ _ ha12.ne ha13.ne ha23.ne nominalT
  obtain ⟨he1, he2, he3⟩ := nominal_exp_powers
  have hm1 : Real.exp (-(nmbV1 * alphaBar) * nominalT) = 1 / u := by
    rw [neg_mul, Real.exp_neg, he1, one_div]
  have hm2 : Real.exp (-(nmbV2 * alphaBar) * nominalT) = 1 / u ^ 4 := by
    rw [neg_mul, Real.exp_neg, he2, one_div]
  have hm3 : Real.exp (-(nmbV3 * alphaBar) * nominalT) = 1 / u ^ 10 := by
    rw [neg_mul, Real.exp_neg, he3, one_div]
  rw [hE]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wienerExpMatrix_zero_zero, hm1]
  · rw [wienerExpMatrix_zero_one]
  · rw [wienerExpMatrix_zero_two]
  · rw [wienerExpMatrix_one_zero, hm1, hm2, nmbV1_def, nmbV2_def, alphaBar_def]
    field_simp [hu_ne]; ring
  · rw [wienerExpMatrix_one_one, hm2]
  · rw [wienerExpMatrix_one_two]
  · rw [wienerExpMatrix_two_zero, hm1, hm2, hm3, nmbV1_def, nmbV2_def, nmbV3_def, alphaBar_def]
    field_simp [hu_ne]; ring
  · rw [wienerExpMatrix_two_one, hm2, hm3, nmbV2_def, nmbV3_def, alphaBar_def]
    field_simp [hu_ne]; ring
  · rw [wienerExpMatrix_two_two, hm3]

private lemma add_wk_outputMatrix_cols (E : Matrix (Fin 3) (Fin 3) ℝ) (J D : Fin 3 → ℝ)
    (F' Φ' : ℝ) (i : Fin 3) :
    (E + jacobianW J D * jacobianK F' Φ' * outputMatrix) i 0 = E i 0 ∧
      (E + jacobianW J D * jacobianK F' Φ' * outputMatrix) i 1 = E i 1 ∧
      (E + jacobianW J D * jacobianK F' Φ' * outputMatrix) i 2 =
        E i 2 + (J i * F' + D i * Φ') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, outputMatrix_apply, outputRow_zero,
      mul_zero, add_zero]
  · rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, outputMatrix_apply, outputRow_one,
      mul_zero, add_zero]
  · rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, outputMatrix_apply, outputRow_two,
      mul_one, jacobianW_mul_jacobianK_apply]

private lemma nominal_jacobian_entry_bounds :
    (4733120 / 10000000 : ℝ) <
        firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 0 0 ∧
      firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 0 0 < 4733125 / 10000000 ∧
      firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 0 1 = 0 ∧
      (-2995051 / 1000000 : ℝ) <
        firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 0 2 ∧
      firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 0 2 < -2995050 / 1000000 ∧
      (1410415 / 10000000 : ℝ) <
        firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 1 0 ∧
      firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 1 0 < 1410420 / 10000000 ∧
      (501869 / 10000000 : ℝ) <
        firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 1 1 ∧
      firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 1 1 < 501870 / 10000000 ∧
      (-766606 / 1000000 : ℝ) <
        firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 1 2 ∧
      firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 1 2 < -766604 / 1000000 ∧
      (220695 / 10000000 : ℝ) <
        firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 2 0 ∧
      firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 2 0 < 220696 / 10000000 ∧
      (123725 / 10000000 : ℝ) <
        firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 2 1 ∧
      firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 2 1 < 123727 / 10000000 ∧
      (-108114 / 1000000 : ℝ) <
        firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 2 2 ∧
      firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint 2 2 < -108112 / 1000000 := by
  set u := Real.exp (187 / 250 : ℝ)
  obtain ⟨_, _, _, hΦ_val, _, hF_d, hΦ_d, _, hfix, _⟩ := nominal_oneCycle_design_properties
  have hM_eq : firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
        nominalOneCyclePoint =
      NormedSpace.exp (nominalT • nmbMatrix alphaBar) +
        jacobianW (jacobianJ (nmbMatrix alphaBar) nominalT)
            (jacobianD (nmbMatrix alphaBar) nominalOneCyclePoint) *
          jacobianK nominalFDeriv nominalPhiDeriv * outputMatrix := by
    rw [firingMapJacobian_of_fixedPt hfix, hΦ_val, hF_d.deriv, hΦ_d.deriv]
  obtain ⟨hu_lo, hu_hi, hu4_lo, hu4_hi, hu10_lo, hu10_hi⟩ := nominal_u_pow_bounds
  obtain ⟨hE00, hE01, hE02, hE10, hE11, hE12, hE20, hE21, hE22⟩ := nominal_exp_matrix_entries
  obtain ⟨hX0l, hX0u, hX1l, hX1u, hX2l, hX2u⟩ := nominalOneCyclePoint_tight_bounds
  have hu_pos : 0 < u := Real.exp_pos _
  have hu4_pos : 0 < u ^ 4 := pow_pos hu_pos 4
  have hu10_pos : 0 < u ^ 10 := pow_pos hu_pos 10
  have hi1_lo : 1 / (211277025 / 100000000 : ℝ) < 1 / u :=
    one_div_lt_one_div_of_lt hu_pos hu_hi
  have hi1_hi : 1 / u < 1 / (211277023 / 100000000 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) hu_lo
  have hi4_lo : 1 / (19925494 / 1000000 : ℝ) < 1 / u ^ 4 :=
    one_div_lt_one_div_of_lt hu4_pos hu4_hi
  have hi4_hi : 1 / u ^ 4 < 1 / (19925492 / 1000000 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) hu4_lo
  have hi10_lo : 1 / (177225 / 100 : ℝ) < 1 / u ^ 10 :=
    one_div_lt_one_div_of_lt hu10_pos hu10_hi
  have hi10_hi : 1 / u ^ 10 < 1 / (177224 / 100 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) hu10_lo
  have hcols := fun i : Fin 3 ↦ add_wk_outputMatrix_cols
    (NormedSpace.exp (nominalT • nmbMatrix alphaBar))
    (jacobianJ (nmbMatrix alphaBar) nominalT)
    (jacobianD (nmbMatrix alphaBar) nominalOneCyclePoint)
    nominalFDeriv nominalPhiDeriv i
  have hD0 : (nmbMatrix alphaBar *ᵥ nominalOneCyclePoint) 0 =
      -(374 / 10000 : ℝ) * nominalOneCyclePoint 0 := by
    rw [nmbMatrix_def, wienerMatrix_mulVec_zero, nmbV1_def, alphaBar_def]; ring
  have hD1 : (nmbMatrix alphaBar *ᵥ nominalOneCyclePoint) 1 =
      (374 / 10000 : ℝ) * nominalOneCyclePoint 0 -
        (4 * (374 / 10000 : ℝ)) * nominalOneCyclePoint 1 := by
    rw [nmbMatrix_def, wienerMatrix_mulVec_one, nmbV1_def, nmbV2_def, alphaBar_def]; ring
  have hD2 : (nmbMatrix alphaBar *ᵥ nominalOneCyclePoint) 2 =
      (40 * (374 / 10000 : ℝ) ^ 2) * nominalOneCyclePoint 1 -
        (10 * (374 / 10000 : ℝ)) * nominalOneCyclePoint 2 := by
    rw [nmbMatrix_def, wienerMatrix_mulVec_two, nmbV2_def, nmbV3_def, alphaBar_def]; ring
  have hE20' : NormedSpace.exp (nominalT • nmbMatrix alphaBar) 2 0 =
      (40 * (374 / 10000 : ℝ) / 27) * (1 / u) -
        (40 * (374 / 10000 : ℝ) / 18) * (1 / u ^ 4) +
        (40 * (374 / 10000 : ℝ) / 54) * (1 / u ^ 10) := by
    rw [hE20]; ring
  have hm00 : firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
      nominalOneCyclePoint 0 0 = 1 / u := by
    rw [hM_eq, (hcols 0).1, hE00]
  have hm01 : firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
      nominalOneCyclePoint 0 1 = 0 := by
    rw [hM_eq, (hcols 0).2.1, hE01]
  have hm02 : firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
      nominalOneCyclePoint 0 2 = (-15 / 100) * (1 / u) +
        (29 / 100) * (-(374 / 10000 : ℝ) * nominalOneCyclePoint 0) := by
    rw [hM_eq, (hcols 0).2.2, jacobianJ_apply, jacobianD_apply, hE02, hE00, hD0,
      nominalFDeriv_def, nominalPhiDeriv_def]
    ring
  have hm10 : firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
      nominalOneCyclePoint 1 0 = (1 / u - 1 / u ^ 4) / 3 := by
    rw [hM_eq, (hcols 1).1, hE10]
  have hm11 : firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
      nominalOneCyclePoint 1 1 = 1 / u ^ 4 := by
    rw [hM_eq, (hcols 1).2.1, hE11]
  have hm12 : firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
      nominalOneCyclePoint 1 2 = (-15 / 100) * ((1 / u - 1 / u ^ 4) / 3) +
        (29 / 100) * ((374 / 10000 : ℝ) * nominalOneCyclePoint 0 -
          (4 * (374 / 10000 : ℝ)) * nominalOneCyclePoint 1) := by
    rw [hM_eq, (hcols 1).2.2, jacobianJ_apply, jacobianD_apply, hE12, hE10, hD1,
      nominalFDeriv_def, nominalPhiDeriv_def]
    ring
  have hm20 : firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
      nominalOneCyclePoint 2 0 = (40 * (374 / 10000 : ℝ) / 27) * (1 / u) -
        (40 * (374 / 10000 : ℝ) / 18) * (1 / u ^ 4) +
        (40 * (374 / 10000 : ℝ) / 54) * (1 / u ^ 10) := by
    rw [hM_eq, (hcols 2).1, hE20']
  have hm21 : firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
      nominalOneCyclePoint 2 1 = (20 * (374 / 10000 : ℝ) / 3) * (1 / u ^ 4 - 1 / u ^ 10) := by
    rw [hM_eq, (hcols 2).2.1, hE21]
  have hm22 : firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
      nominalOneCyclePoint 2 2 = 1 / u ^ 10 +
        (-15 / 100) * ((40 * (374 / 10000 : ℝ) / 27) * (1 / u) -
          (40 * (374 / 10000 : ℝ) / 18) * (1 / u ^ 4) +
          (40 * (374 / 10000 : ℝ) / 54) * (1 / u ^ 10)) +
        (29 / 100) * ((40 * (374 / 10000 : ℝ) ^ 2) * nominalOneCyclePoint 1 -
          (10 * (374 / 10000 : ℝ)) * nominalOneCyclePoint 2) := by
    rw [hM_eq, (hcols 2).2.2, jacobianJ_apply, jacobianD_apply, hE22, hE20', hD2,
      nominalFDeriv_def, nominalPhiDeriv_def]
    ring
  refine ⟨?_, ?_, hm01, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm00]; linarith
  · rw [hm00]; linarith
  · rw [hm02]; linarith
  · rw [hm02]; linarith
  · rw [hm10]; linarith
  · rw [hm10]; linarith
  · rw [hm11]; linarith
  · rw [hm11]; linarith
  · rw [hm12]; linarith
  · rw [hm12]; linarith
  · rw [hm20]; linarith
  · rw [hm20]; linarith
  · rw [hm21]; linarith
  · rw [hm21]; linarith
  · rw [hm22]; linarith
  · rw [hm22]; linarith

private lemma weighted_row_sum_nominal_aux (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h00u : M 0 0 < 4733125 / 10000000) (h00_pos : 0 < M 0 0)
    (h01 : M 0 1 = 0)
    (h02l : (-2995051 / 1000000 : ℝ) < M 0 2) (h02_neg : M 0 2 < 0)
    (h10u : M 1 0 < 1410420 / 10000000) (h10_pos : 0 < M 1 0)
    (h11u : M 1 1 < 501870 / 10000000) (h11_pos : 0 < M 1 1)
    (h12l : (-766606 / 1000000 : ℝ) < M 1 2) (h12_neg : M 1 2 < 0)
    (h20u : M 2 0 < 220696 / 10000000) (h20_pos : 0 < M 2 0)
    (h21u : M 2 1 < 123727 / 10000000) (h21_pos : 0 < M 2 1)
    (h22l : (-108114 / 1000000 : ℝ) < M 2 2) (h22_neg : M 2 2 < 0)
    (i : Fin 3) :
    ∑ j : Fin 3, |M i j| * (![10, 3, 1] : Fin 3 → ℝ) j ≤
      (4 / 5 : ℝ) * (![10, 3, 1] : Fin 3 → ℝ) i := by
  have hw0 : (![10, 3, 1] : Fin 3 → ℝ) 0 = 10 := rfl
  have hw1 : (![10, 3, 1] : Fin 3 → ℝ) 1 = 3 := rfl
  have hw2 : (![10, 3, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  fin_cases i
  · simp only [Fin.zero_eta, Fin.sum_univ_three, Fin.isValue, hw0, hw1, hw2, h01, abs_zero]
    rw [abs_of_pos h00_pos, abs_of_neg h02_neg]; linarith
  · simp only [Fin.mk_one, Fin.sum_univ_three, Fin.isValue, hw0, hw1, hw2]
    rw [abs_of_pos h10_pos, abs_of_pos h11_pos, abs_of_neg h12_neg]; linarith
  · simp only [Fin.reduceFinMk, Fin.sum_univ_three, Fin.isValue, hw0, hw1, hw2]
    rw [abs_of_pos h20_pos, abs_of_pos h21_pos, abs_of_neg h22_neg]; linarith

/-- **Schur stability of the nominal atracurium 1-cycle**: the firing-map Jacobian
`firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi nominalOneCyclePoint`
satisfies the weighted row-sum contraction bound with weights `w = ![10, 3, 1]` and contraction
factor `γ = 4 / 5 < 1`, hence is Schur stable (`IsSchurStable`) and has complex spectral radius
strictly less than `1`. -/
theorem nominal_oneCycle_isSchurStable :
    (firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
        nominalOneCyclePoint).IsSchurStable ∧
      spectralRadius ℂ
        ((firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
          nominalOneCyclePoint).map Complex.ofRealHom) < 1 := by
  obtain ⟨h00l, h00u, h01, h02l, h02u, h10l, h10u, h11l, h11u, h12l, h12u,
    h20l, h20u, h21l, h21u, h22l, h22u⟩ := nominal_jacobian_entry_bounds
  have hw : ∀ i : Fin 3, 0 < (![10, 3, 1] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hrow := weighted_row_sum_nominal_aux
    (firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi nominalOneCyclePoint)
    h00u (lt_trans (by norm_num) h00l) h01 h02l (lt_trans h02u (by norm_num))
    h10u (lt_trans (by norm_num) h10l) h11u (lt_trans (by norm_num) h11l)
    h12l (lt_trans h12u (by norm_num)) h20u (lt_trans (by norm_num) h20l)
    h21u (lt_trans (by norm_num) h21l) h22l (lt_trans h22u (by norm_num))
  exact ⟨isSchurStable_of_weighted_row_sum_le hw (by norm_num) (by norm_num) hrow,
    spectralRadius_lt_one_of_weighted_row_sum_le hw (by norm_num) (by norm_num) hrow⟩

/-- **Nonlinear local asymptotic stability of the nominal atracurium 1-cycle**:
`nominalOneCyclePoint` is locally asymptotically stable under
`firingMap (nmbMatrix alphaBar) nominalExactF nominalExactPhi`. -/
theorem nominal_oneCycle_isDiscreteLocallyAsymptoticallyStable :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (firingMap (nmbMatrix alphaBar) nominalExactF nominalExactPhi) nominalOneCyclePoint := by
  obtain ⟨_, _, _, _, _, hF_d, hΦ_d, _, hfix, _⟩ := nominal_oneCycle_design_properties
  exact isDiscreteLocallyAsymptoticallyStable_firingMap hfix
    hF_d.differentiableAt hΦ_d.differentiableAt nominal_oneCycle_isSchurStable.2

private lemma charpoly_eval_of_zero_one_eq_zero (M : Matrix (Fin 3) (Fin 3) ℝ)
    (h01 : M 0 1 = 0) (μ : ℝ) :
    Polynomial.eval μ M.charpoly =
      (μ - M 0 0) * ((μ - M 1 1) * (μ - M 2 2) - M 1 2 * M 2 1) -
        M 0 2 * (M 1 0 * M 2 1 + (μ - M 1 1) * M 2 0) := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp [Matrix.scalar_apply, h01]
  ring

private def charpolyCubic (m00 m02 m10 m11 m12 m20 m21 m22 μ : ℝ) : ℝ :=
  (μ - m00) * ((μ - m11) * (μ - m22) - m12 * m21) -
    m02 * (m10 * m21 + (μ - m11) * m20)

private lemma mul_pos_pos_bounds {x y x₁ x₂ y₁ y₂ : ℝ}
    (hx0 : 0 ≤ x₁) (hy0 : 0 ≤ y₁) (hx1 : x₁ < x) (hx2 : x < x₂)
    (hy1 : y₁ < y) (hy2 : y < y₂) :
    x₁ * y₁ < x * y ∧ x * y < x₂ * y₂ :=
  ⟨mul_lt_mul'' hx1 hy1 hx0 hy0, mul_lt_mul'' hx2 hy2 (hx0.trans hx1.le) (hy0.trans hy1.le)⟩

private lemma mul_neg_pos_bounds {x y x₁ x₂ y₁ y₂ : ℝ}
    (hx20 : x₂ ≤ 0) (hy0 : 0 ≤ y₁) (hx1 : x₁ < x) (hx2 : x < x₂)
    (hy1 : y₁ < y) (hy2 : y < y₂) :
    x₁ * y₂ < x * y ∧ x * y < x₂ * y₁ := by
  have h := mul_pos_pos_bounds (neg_nonneg.mpr hx20) hy0
    (neg_lt_neg hx2) (neg_lt_neg hx1) hy1 hy2
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma charpoly_eval_mem_bounds
    {m00 m02 m10 m11 m12 m20 m21 m22 μ : ℝ}
    (h00l : (4733120 / 10000000 : ℝ) < m00) (h00u : m00 < 4733125 / 10000000)
    (h02l : (-2995051 / 1000000 : ℝ) < m02) (h02u : m02 < -2995050 / 1000000)
    (h10l : (1410415 / 10000000 : ℝ) < m10) (h10u : m10 < 1410420 / 10000000)
    (h12l : (-766606 / 1000000 : ℝ) < m12) (h12u : m12 < -766604 / 1000000)
    (h21l : (123725 / 10000000 : ℝ) < m21) (h21u : m21 < 123727 / 10000000)
    (hμ_hi : μ < 3 / 10) :
    let d0l := μ - 4733125 / 10000000
    let d0u := μ - 4733120 / 10000000
    let p12_l := (-766606 / 1000000 : ℝ) * (123727 / 10000000)
    let p12_u := (-766604 / 1000000 : ℝ) * (123725 / 10000000)
    let p10_l := (1410415 / 10000000 : ℝ) * (123725 / 10000000)
    let p10_u := (1410420 / 10000000 : ℝ) * (123727 / 10000000)
    ∀ {q_l q_u r_l r_u : ℝ},
      q_l < (μ - m11) * (μ - m22) → (μ - m11) * (μ - m22) < q_u →
      r_l < (μ - m11) * m20 → (μ - m11) * m20 < r_u →
      0 ≤ q_l - p12_u → 0 ≤ p10_l + r_l →
      d0l * (q_u - p12_l) - (-2995050 / 1000000) * (p10_l + r_l) <
        charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 μ ∧
      charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 μ <
        d0u * (q_l - p12_u) - (-2995051 / 1000000) * (p10_u + r_u) := by
  intro d0l d0u p12_l p12_u p10_l p10_u q_l q_u r_l r_u hql hqu hrl hru hq_nn hr_nn
  dsimp only [charpolyCubic]
  obtain ⟨hp12l, hp12u⟩ := mul_neg_pos_bounds (by norm_num) (by norm_num) h12l h12u h21l h21u
  obtain ⟨hp10l, hp10u⟩ := mul_pos_pos_bounds (by norm_num) (by norm_num) h10l h10u h21l h21u
  have hd0l : d0l < μ - m00 := by dsimp [d0l]; linarith
  have hd0u : μ - m00 < d0u := by dsimp [d0u]; linarith
  have hd0u_neg : d0u ≤ 0 := by dsimp [d0u]; linarith
  have hqy_l : q_l - p12_u < (μ - m11) * (μ - m22) - m12 * m21 := by dsimp [p12_u]; linarith
  have hqy_u : (μ - m11) * (μ - m22) - m12 * m21 < q_u - p12_l := by dsimp [p12_l]; linarith
  have hry_l : p10_l + r_l < m10 * m21 + (μ - m11) * m20 := by dsimp [p10_l]; linarith
  have hry_u : m10 * m21 + (μ - m11) * m20 < p10_u + r_u := by dsimp [p10_u]; linarith
  obtain ⟨ht1l, ht1u⟩ := mul_neg_pos_bounds hd0u_neg hq_nn hd0l hd0u hqy_l hqy_u
  obtain ⟨ht2l, ht2u⟩ := mul_neg_pos_bounds (by norm_num) hr_nn h02l h02u hry_l hry_u
  exact ⟨sub_lt_sub ht1l ht2u, sub_lt_sub ht1u ht2l⟩

private lemma charpolyCubic_sign_changes
    {m00 m02 m10 m11 m12 m20 m21 m22 : ℝ}
    (h00l : (4733120 / 10000000 : ℝ) < m00) (h00u : m00 < 4733125 / 10000000)
    (h02l : (-2995051 / 1000000 : ℝ) < m02) (h02u : m02 < -2995050 / 1000000)
    (h10l : (1410415 / 10000000 : ℝ) < m10) (h10u : m10 < 1410420 / 10000000)
    (h11l : (501869 / 10000000 : ℝ) < m11) (h11u : m11 < 501870 / 10000000)
    (h12l : (-766606 / 1000000 : ℝ) < m12) (h12u : m12 < -766604 / 1000000)
    (h20l : (220695 / 10000000 : ℝ) < m20) (h20u : m20 < 220696 / 10000000)
    (h21l : (123725 / 10000000 : ℝ) < m21) (h21u : m21 < 123727 / 10000000)
    (h22l : (-108114 / 1000000 : ℝ) < m22) (h22u : m22 < -108112 / 1000000) :
    charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 (2 / 10000) < 0 ∧
      0 < charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 (4 / 10000) ∧
      0 < charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 (1862 / 10000) ∧
      charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 (1864 / 10000) < 0 ∧
      charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 (2288 / 10000) < 0 ∧
      0 < charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 (2289 / 10000) := by
  have eval_low : ∀ {μ : ℝ}, (0 : ℝ) < μ → μ < 501869 / 10000000 →
      (μ - 4733125 / 10000000) *
          (((μ - 501869 / 10000000) * (μ - (-108112 / 1000000)) -
            (-766606 / 1000000 : ℝ) * (123727 / 10000000))) -
          (-2995050 / 1000000) *
            ((1410415 / 10000000 : ℝ) * (123725 / 10000000) +
              (μ - 501870 / 10000000) * (220696 / 10000000)) <
        charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 μ ∧
      charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 μ <
        (μ - 4733120 / 10000000) *
            (((μ - 501870 / 10000000) * (μ - (-108114 / 1000000)) -
              (-766604 / 1000000 : ℝ) * (123725 / 10000000))) -
          (-2995051 / 1000000) *
            ((1410420 / 10000000 : ℝ) * (123727 / 10000000) +
              (μ - 501869 / 10000000) * (220695 / 10000000)) := by
    intro μ hμ0 hμ1
    obtain ⟨hql, hqu⟩ := mul_neg_pos_bounds (by linarith) (by linarith)
      (by linarith : μ - 501870 / 10000000 < μ - m11)
      (by linarith : μ - m11 < μ - 501869 / 10000000)
      (by linarith : μ - (-108112 / 1000000) < μ - m22)
      (by linarith : μ - m22 < μ - (-108114 / 1000000))
    obtain ⟨hrl, hru⟩ := mul_neg_pos_bounds (by linarith) (by norm_num)
      (by linarith : μ - 501870 / 10000000 < μ - m11)
      (by linarith : μ - m11 < μ - 501869 / 10000000) h20l h20u
    exact charpoly_eval_mem_bounds h00l h00u h02l h02u h10l h10u h12l h12u
      h21l h21u (by linarith) hql hqu hrl hru (by nlinarith) (by linarith)
  have eval_high : ∀ {μ : ℝ}, (501870 / 10000000 : ℝ) < μ → μ < 3 / 10 →
      (μ - 4733125 / 10000000) *
          (((μ - 501869 / 10000000) * (μ - (-108114 / 1000000)) -
            (-766606 / 1000000 : ℝ) * (123727 / 10000000))) -
          (-2995050 / 1000000) *
            ((1410415 / 10000000 : ℝ) * (123725 / 10000000) +
              (μ - 501870 / 10000000) * (220695 / 10000000)) <
        charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 μ ∧
      charpolyCubic m00 m02 m10 m11 m12 m20 m21 m22 μ <
        (μ - 4733120 / 10000000) *
            (((μ - 501870 / 10000000) * (μ - (-108112 / 1000000)) -
              (-766604 / 1000000 : ℝ) * (123725 / 10000000))) -
          (-2995051 / 1000000) *
            ((1410420 / 10000000 : ℝ) * (123727 / 10000000) +
              (μ - 501869 / 10000000) * (220696 / 10000000)) := by
    intro μ hμ1 hμ2
    obtain ⟨hql, hqu⟩ := mul_pos_pos_bounds (by linarith) (by linarith)
      (by linarith : μ - 501870 / 10000000 < μ - m11)
      (by linarith : μ - m11 < μ - 501869 / 10000000)
      (by linarith : μ - (-108112 / 1000000) < μ - m22)
      (by linarith : μ - m22 < μ - (-108114 / 1000000))
    obtain ⟨hrl, hru⟩ := mul_pos_pos_bounds (by linarith) (by norm_num)
      (by linarith : μ - 501870 / 10000000 < μ - m11)
      (by linarith : μ - m11 < μ - 501869 / 10000000) h20l h20u
    exact charpoly_eval_mem_bounds h00l h00u h02l h02u h10l h10u h12l h12u
      h21l h21u hμ2 hql hqu hrl hru (by nlinarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (eval_low (by norm_num) (by norm_num)).2.trans (by norm_num)
  · exact lt_trans (by norm_num) (eval_low (by norm_num) (by norm_num)).1
  · exact lt_trans (by norm_num) (eval_high (by norm_num) (by norm_num)).1
  · exact (eval_high (by norm_num) (by norm_num)).2.trans (by norm_num)
  · exact (eval_high (by norm_num) (by norm_num)).2.trans (by norm_num)
  · exact lt_trans (by norm_num) (eval_high (by norm_num) (by norm_num)).1

private lemma nominal_charpoly_sign_changes :
    let p := (firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
      nominalOneCyclePoint).charpoly
    Polynomial.eval (2 / 10000 : ℝ) p < 0 ∧
      0 < Polynomial.eval (4 / 10000 : ℝ) p ∧
      0 < Polynomial.eval (1862 / 10000 : ℝ) p ∧
      Polynomial.eval (1864 / 10000 : ℝ) p < 0 ∧
      Polynomial.eval (2288 / 10000 : ℝ) p < 0 ∧
      0 < Polynomial.eval (2289 / 10000 : ℝ) p := by
  dsimp only
  obtain ⟨h00l, h00u, h01, h02l, h02u, h10l, h10u, h11l, h11u, h12l, h12u,
    h20l, h20u, h21l, h21u, h22l, h22u⟩ := nominal_jacobian_entry_bounds
  have heval := fun μ : ℝ ↦ charpoly_eval_of_zero_one_eq_zero
    (firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi nominalOneCyclePoint)
    h01 μ
  simp only [heval]
  exact charpolyCubic_sign_changes h00l h00u h02l h02u h10l h10u h11l h11u
    h12l h12u h20l h20u h21l h21u h22l h22u

/-- **Positive real multipliers of the nominal atracurium 1-cycle**: the characteristic polynomial
of the nominal firing-map Jacobian possesses three distinct strictly positive real roots
`0 < μ₃ < μ₂ < μ₁ < 1` enclosed within `< 10⁻⁴` of the reported multipliers
`0.0003`, `0.1863`, and `0.2288` (explaining the non-overshooting local transient). -/
theorem nominal_oneCycle_charpoly_pos_multipliers :
    let p := (firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
      nominalOneCyclePoint).charpoly
    ∃ μ₁ μ₂ μ₃ : ℝ,
      Polynomial.eval μ₁ p = 0 ∧ Polynomial.eval μ₂ p = 0 ∧ Polynomial.eval μ₃ p = 0 ∧
      0 < μ₃ ∧ μ₃ < μ₂ ∧ μ₂ < μ₁ ∧ μ₁ < 1 ∧
      |μ₁ - 2288 / 10000| < 1 / 10000 ∧
      |μ₂ - 1863 / 10000| < 1 / 10000 ∧
      |μ₃ - 3 / 10000| < 1 / 10000 := by
  dsimp only
  set p := (firingMapJacobian (nmbMatrix alphaBar) nominalExactF nominalExactPhi
    nominalOneCyclePoint).charpoly
  obtain ⟨h1l, h1u, h2l, h2u, h3l, h3u⟩ := nominal_charpoly_sign_changes
  have hcont : Continuous (fun μ : ℝ ↦ Polynomial.eval μ p) := p.continuous
  obtain ⟨μ₃, hμ₃_mem, hμ₃_root⟩ :=
    intermediate_value_Icc (by norm_num : (2 / 10000 : ℝ) ≤ 4 / 10000)
      hcont.continuousOn ⟨h1l.le, h1u.le⟩
  obtain ⟨μ₂, hμ₂_mem, hμ₂_root⟩ :=
    intermediate_value_Icc' (by norm_num : (1862 / 10000 : ℝ) ≤ 1864 / 10000)
      hcont.continuousOn ⟨h2u.le, h2l.le⟩
  obtain ⟨μ₁, hμ₁_mem, hμ₁_root⟩ :=
    intermediate_value_Icc (by norm_num : (2288 / 10000 : ℝ) ≤ 2289 / 10000)
      hcont.continuousOn ⟨h3l.le, h3u.le⟩
  have hμ₃_ne_l : μ₃ ≠ 2 / 10000 := fun h ↦ h1l.ne (h ▸ hμ₃_root)
  have hμ₃_ne_u : μ₃ ≠ 4 / 10000 := fun h ↦ h1u.ne' (h ▸ hμ₃_root)
  have hμ₂_ne_l : μ₂ ≠ 1862 / 10000 := fun h ↦ h2l.ne' (h ▸ hμ₂_root)
  have hμ₂_ne_u : μ₂ ≠ 1864 / 10000 := fun h ↦ h2u.ne (h ▸ hμ₂_root)
  have hμ₁_ne_l : μ₁ ≠ 2288 / 10000 := fun h ↦ h3l.ne (h ▸ hμ₁_root)
  have hμ₁_ne_u : μ₁ ≠ 2289 / 10000 := fun h ↦ h3u.ne' (h ▸ hμ₁_root)
  have hμ₃_lt : (2 / 10000 : ℝ) < μ₃ ∧ μ₃ < 4 / 10000 :=
    ⟨lt_of_le_of_ne hμ₃_mem.1 hμ₃_ne_l.symm, lt_of_le_of_ne hμ₃_mem.2 hμ₃_ne_u⟩
  have hμ₂_lt : (1862 / 10000 : ℝ) < μ₂ ∧ μ₂ < 1864 / 10000 :=
    ⟨lt_of_le_of_ne hμ₂_mem.1 hμ₂_ne_l.symm, lt_of_le_of_ne hμ₂_mem.2 hμ₂_ne_u⟩
  have hμ₁_lt : (2288 / 10000 : ℝ) < μ₁ ∧ μ₁ < 2289 / 10000 :=
    ⟨lt_of_le_of_ne hμ₁_mem.1 hμ₁_ne_l.symm, lt_of_le_of_ne hμ₁_mem.2 hμ₁_ne_u⟩
  refine ⟨μ₁, μ₂, μ₃, hμ₁_root, hμ₂_root, hμ₃_root,
    by linarith, by linarith, by linarith, by linarith,
    abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-! ### 5. Aggressive bifurcation controller synthesis and PK-mismatch global boundedness -/

/-- Aggressive controller target amplitude slope `F'(ȳ₀) = -1`. -/
def bifFDeriv : ℝ := -1

/-- Aggressive controller target frequency slope `Φ'(ȳ₀) = 4`. -/
def bifPhiDeriv : ℝ := 4

theorem bifFDeriv_def : bifFDeriv = -1 := by rfl
theorem bifPhiDeriv_def : bifPhiDeriv = 4 := by rfl

/-- Exact inverse-design slope `k₂` for the aggressive controller (`Φ'(ȳ₀) = 4`). -/
noncomputable def bifExactK2 : ℝ :=
  designSlopePhi (deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint))
    bifPhiDeriv

/-- Exact inverse-design intercept `k₁` for the aggressive controller. -/
noncomputable def bifExactK1 : ℝ :=
  designInterceptPhi (nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint))
    bifExactK2 nominalT

/-- Exact inverse-design slope `k₄` for the aggressive controller (`F'(ȳ₀) = -1`). -/
noncomputable def bifExactK4 : ℝ :=
  designSlopeF (deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint))
    bifFDeriv

/-- Exact inverse-design intercept `k₃` for the aggressive controller. -/
noncomputable def bifExactK3 : ℝ :=
  designInterceptF (nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint))
    bifExactK4 nominalLam

theorem bifExactK2_def :
    bifExactK2 =
      designSlopePhi (deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint))
        bifPhiDeriv := by rfl

theorem bifExactK1_def :
    bifExactK1 =
      designInterceptPhi (nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint))
        bifExactK2 nominalT := by rfl

theorem bifExactK4_def :
    bifExactK4 =
      designSlopeF (deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint))
        bifFDeriv := by rfl

theorem bifExactK3_def :
    bifExactK3 =
      designInterceptF (nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint))
        bifExactK4 nominalLam := by rfl

/-- Exact composite amplitude modulation `F` for the aggressive controller. -/
noncomputable def bifExactF : ℝ → ℝ :=
  compositeModulation (pwaF bifF1 bifF2 bifExactK3 bifExactK4) (nmbHillOutput gammaBar)

/-- Exact composite frequency modulation `Φ` for the aggressive controller. -/
noncomputable def bifExactPhi : ℝ → ℝ :=
  compositeModulation (pwaPhi bifPhi1 bifPhi2 bifExactK1 bifExactK2) (nmbHillOutput gammaBar)

theorem bifExactF_def : bifExactF =
    compositeModulation (pwaF bifF1 bifF2 bifExactK3 bifExactK4) (nmbHillOutput gammaBar) := by rfl

theorem bifExactPhi_def : bifExactPhi =
    compositeModulation (pwaPhi bifPhi1 bifPhi2 bifExactK1 bifExactK2) (nmbHillOutput gammaBar) :=
  by rfl

@[simp, grind =]
theorem bifExactF_apply (z : ℝ) :
    bifExactF z = pwaF bifF1 bifF2 bifExactK3 bifExactK4 (nmbHillOutput gammaBar z) := by rfl

@[simp, grind =]
theorem bifExactPhi_apply (z : ℝ) :
    bifExactPhi z = pwaPhi bifPhi1 bifPhi2 bifExactK1 bifExactK2 (nmbHillOutput gammaBar z) := by
  rfl

/-- **Aggressive controller design compliance**: at `(F'(ȳ₀) = -1, Φ'(ȳ₀) = 4)` with bounds
`Φ₁ = 5, Φ₂ = 50, F₁ = 150, F₂ = 400`, `(bifExactF, bifExactPhi)` satisfies **C1--C3**, preserves
the exact nominal 1-cycle `nominalOneCyclePoint` as its unique positive fixed point, and realizes
`HasDerivAt bifExactF (-1) ȳ₀` and `HasDerivAt bifExactPhi 4 ȳ₀`. -/
theorem bif_oneCycle_design_properties :
    IsContinuousMonotoneModulation bifExactF bifExactPhi ∧
      IsNegativeFeedbackModulation bifExactF bifExactPhi ∧
      IsBoundedPositiveModulation bifExactF bifExactPhi bifF1 bifF2 bifPhi1 bifPhi2 ∧
      bifExactPhi (linearOutput nominalOneCyclePoint) = nominalT ∧
      bifExactF (linearOutput nominalOneCyclePoint) = nominalLam ∧
      HasDerivAt bifExactF bifFDeriv (linearOutput nominalOneCyclePoint) ∧
      HasDerivAt bifExactPhi bifPhiDeriv (linearOutput nominalOneCyclePoint) ∧
      firingMap (nmbMatrix alphaBar) bifExactF bifExactPhi nominalOneCyclePoint =
        nominalOneCyclePoint ∧
      (∀ Y : Fin 3 → ℝ, (∀ i, 0 ≤ Y i) →
        firingMap (nmbMatrix alphaBar) bifExactF bifExactPhi Y = Y →
        Y = nominalOneCyclePoint) := by
  obtain ⟨ha1, ha12, ha23⟩ := nmb_decay_rates_strict_chain alphaBar_pos
  obtain ⟨hg1, hg2⟩ := nmb_gains_pos alphaBar_pos
  have ha2 : 0 < nmbV2 * alphaBar := ha1.trans ha12
  have ha3 : 0 < nmbV3 * alphaBar := ha2.trans ha23
  have hnmb : nmbHillOutput gammaBar = hillOutput nmbC50 gammaBar :=
    funext (nmbHillOutput_def gammaBar)
  have hdes := inverse_design_pwa_oneCycle
    (a₁ := nmbV1 * alphaBar) (a₂ := nmbV2 * alphaBar) (a₃ := nmbV3 * alphaBar)
    (g₁ := nmbV1 * alphaBar) (g₂ := nmbV2 * nmbV3 * alphaBar ^ 2)
    (c50 := nmbC50) (γ := gammaBar)
    (T := nominalT) (lam := nominalLam)
    (F'_des := bifFDeriv) (Φ'_des := bifPhiDeriv)
    (F₁ := bifF1) (F₂ := bifF2) (Φ₁ := bifPhi1) (Φ₂ := bifPhi2)
    ha1 ha2 ha3 hg1 hg2 nmbC50_pos gammaBar_pos
    (by norm_num [bifFDeriv_def]) (by norm_num [bifPhiDeriv_def])
    (by norm_num [bifF1_def]) (by norm_num [bifF1_def, nominalLam_def])
    (by norm_num [nominalLam_def, bifF2_def])
    (by norm_num [bifPhi1_def]) (by norm_num [bifPhi1_def, nominalT_def])
    (by norm_num [nominalT_def, bifPhi2_def])
  dsimp only at hdes
  rw [← nmbMatrix_def alphaBar, ← nominalOneCyclePoint_def, ← hnmb,
    ← bifExactK2_def, ← bifExactK1_def, ← bifExactK4_def, ← bifExactK3_def,
    ← bifExactF_def, ← bifExactPhi_def] at hdes
  exact ⟨hdes.1, hdes.2.1, hdes.2.2.1, hdes.2.2.2.2.2.1, hdes.2.2.2.2.2.2.1,
    hdes.2.2.2.2.2.2.2.1, hdes.2.2.2.2.2.2.2.2.1, hdes.2.2.2.2.2.2.2.2.2.2.1,
    hdes.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **Verified aggressive controller gain enclosure**: the exact inverse-design parameters
`(bifExactK1, bifExactK2, bifExactK3, bifExactK4)` agree with `(bifK1, bifK2, bifK3, bifK4)`
to strictly better than `5 × 10⁻⁴`. -/
theorem bifExactK_enclosure :
    |bifExactK1 - bifK1| < 5 / 10000 ∧
      |bifExactK2 - bifK2| < 5 / 10000 ∧
      |bifExactK3 - bifK3| < 5 / 10000 ∧
      |bifExactK4 - bifK4| < 5 / 10000 := by
  obtain ⟨hφ_lo, hφ_hi, hφ'_lo, hφ'_hi⟩ := nominal_hill_and_deriv_bounds
  set φ₀ := nmbHillOutput gammaBar (linearOutput nominalOneCyclePoint)
  set φ' := deriv (nmbHillOutput gammaBar) (linearOutput nominalOneCyclePoint)
  set p_lo : ℝ := 100 * (26677 / 10000) * (460459 / 10000) /
    ((13624941 / 1000000) * (1 + 460459 / 10000) ^ 2)
  set p_hi : ℝ := 100 * (26677 / 10000) * (460456 / 10000) /
    ((13624939 / 1000000) * (1 + 460456 / 10000) ^ 2)
  have hp_lo_pos : 0 < p_lo := by positivity
  have hneg_lo : p_lo < -φ' := by linarith
  have hneg_hi : -φ' < p_hi := by linarith
  have hneg_pos : 0 < -φ' := hp_lo_pos.trans hneg_lo
  have hk2_eq : bifExactK2 = -(4 / (-φ')) := by
    rw [bifExactK2_def, designSlopePhi_apply, bifPhiDeriv_def]; ring
  have hk2_lo : -(4 / p_lo) < bifExactK2 := by
    rw [hk2_eq, neg_lt_neg_iff]; exact div_lt_div_of_pos_left (by norm_num) hp_lo_pos hneg_lo
  have hk2_hi : bifExactK2 < -(4 / p_hi) := by
    rw [hk2_eq, neg_lt_neg_iff]; exact div_lt_div_of_pos_left (by norm_num) hneg_pos hneg_hi
  have hk4_eq : bifExactK4 = 1 / (-φ') := by
    rw [bifExactK4_def, designSlopeF_apply, bifFDeriv_def]; ring
  have hk4_lo : 1 / p_hi < bifExactK4 := by
    rw [hk4_eq]; exact div_lt_div_of_pos_left (by norm_num) hneg_pos hneg_hi
  have hk4_hi : bifExactK4 < 1 / p_lo := by
    rw [hk4_eq]; exact div_lt_div_of_pos_left (by norm_num) hp_lo_pos hneg_lo
  have hk1_eq : bifExactK1 = 20 + (-bifExactK2) * φ₀ := by
    rw [bifExactK1_def, designInterceptPhi_apply, nominalT_def]; ring
  have hk3_eq : bifExactK3 = 300 - bifExactK4 * φ₀ := by
    rw [bifExactK3_def, designInterceptF_apply, nominalLam_def]
  have hφ_pos : 0 < φ₀ := lt_trans (by norm_num) hφ_lo
  have hk2_neg_lo : (4 / p_hi) * (100 / (1 + 460459 / 10000 : ℝ)) < (-bifExactK2) * φ₀ :=
    mul_lt_mul'' (by linarith) hφ_lo (by positivity) (by norm_num)
  have hk2_neg_hi : (-bifExactK2) * φ₀ < (4 / p_lo) * (100 / (1 + 460456 / 10000 : ℝ)) :=
    mul_lt_mul'' (by linarith) hφ_hi (by linarith) hφ_pos.le
  have hk4_prod_lo : (1 / p_hi) * (100 / (1 + 460459 / 10000 : ℝ)) < bifExactK4 * φ₀ :=
    mul_lt_mul'' hk4_lo hφ_lo (by positivity) (by norm_num)
  have hk4_prod_hi : bifExactK4 * φ₀ < (1 / p_lo) * (100 / (1 + 460456 / 10000 : ℝ)) :=
    mul_lt_mul'' hk4_hi hφ_hi (lt_trans (by positivity) hk4_lo).le hφ_pos.le
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
  · rw [hk1_eq, bifK1_def]; dsimp only [p_hi] at hk2_neg_lo; linarith
  · rw [hk1_eq, bifK1_def]; dsimp only [p_lo] at hk2_neg_hi; linarith
  · rw [bifK2_def]; dsimp only [p_lo] at hk2_lo; linarith
  · rw [bifK2_def]; dsimp only [p_hi] at hk2_hi; linarith
  · rw [hk3_eq, bifK3_def]; dsimp only [p_lo] at hk4_prod_hi; linarith
  · rw [hk3_eq, bifK3_def]; dsimp only [p_hi] at hk4_prod_lo; linarith
  · rw [bifK4_def]; dsimp only [p_hi] at hk4_lo; linarith
  · rw [bifK4_def]; dsimp only [p_lo] at hk4_hi; linarith

/-- **Global closed-loop boundedness and unique 1-cycle under patient pharmacokinetic mismatch**:
for any patient pharmacokinetic rate `0 < α` (covering every mismatched patient parameter, such as
`α = 0.11`, `α = 0.04`, or `α = 0.0467`) and any **C1--C3** modulation pair `(F, Φ)` (in particular
`nominalExactF`/`nominalExactPhi`, `designCompositeF`/`designCompositePhi`, and
`bifExactF`/`bifExactPhi`), the closed-loop impulsive system on `nmbMatrix α` has a unique
positive 1-cycle and every trajectory starting in the nonnegative orthant remains uniformly
bounded and nonnegative for all continuous inter-firing times. -/
theorem pk_mismatch_uniform_boundedness {α F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    (hα : 0 < α)
    (hc1 : IsContinuousMonotoneModulation F Φ)
    (hc2 : IsNegativeFeedbackModulation F Φ)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    (X₀ : Fin 3 → ℝ) (hX₀ : ∀ i, 0 ≤ X₀ i) (t₀ : ℝ) :
    (∃! X : Fin 3 → ℝ, (∀ i, 0 ≤ X i) ∧ firingMap (nmbMatrix α) F Φ X = X) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (t : ℝ),
        firingTimes (nmbMatrix α) F Φ X₀ t₀ n ≤ t →
        t ≤ firingTimes (nmbMatrix α) F Φ X₀ t₀ (n + 1) →
        ∀ i, 0 ≤ hybridTrajectory (nmbMatrix α) F Φ X₀ t₀ n t i ∧
          hybridTrajectory (nmbMatrix α) F Φ X₀ t₀ n t i ≤ B := by
  obtain ⟨ha1, ha12, ha23⟩ := nmb_decay_rates_strict_chain hα
  obtain ⟨hg1, hg2⟩ := nmb_gains_pos hα
  have ha2 : 0 < nmbV2 * α := ha1.trans ha12
  have ha3 : 0 < nmbV3 * α := ha2.trans ha23
  rw [nmbMatrix_def]
  obtain ⟨M, hM_pos, hM⟩ :=
    uniform_bound_hybridTrajectory ha1 ha2 ha3 hg1.le hg2.le hc3 hX₀ t₀
  refine ⟨existsUnique_fixedPt_firingMap ha1 ha2 ha3 hg1 hg2 hc1 hc2 hc3,
    max (M 0) (max (M 1) (M 2)), (hM_pos 0).le.trans (le_max_left _ _),
    fun n t hlo _ i ↦ ⟨(hM n t hlo i).1, (hM n t hlo i).2.trans ?_⟩⟩
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end Papers.arxiv_2502_19878
