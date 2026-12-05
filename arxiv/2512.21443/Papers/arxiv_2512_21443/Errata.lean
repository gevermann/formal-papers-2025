module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah, "An $hp$-adaptive
   finite element framework for static cracks: The impact of pointwise density variations on
   mode I, mode II, and mixed-mode fracture", arXiv:2512.21443 (v1),
   https://arxiv.org/abs/2512.21443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Papers.arxiv_2512_21443.NewtonSolver

/-!
# Source Discrepancy Counterexamples and Sharp Mathematical Repairs

Formal counterexamples and sharp mathematical repairs for the algebraic and analytical
discrepancies identified in `hp_DDM_draft.tex` (`arXiv:2512.21443v1`) during the line-by-line
TeX-to-Lean audit:
- **Erratum 1a** (Section 2, Eqs. (5) & (10), `hp_DDM_draft.tex`, lines 264 and 288): Eq. (10)
  omits `tr(T)` on `-d E₂ (1 + a₂ tr(ε))` (so `(ε, T) = (0, 0)` gives `-d E₂ ≠ 0`) and switches
  `(1 + a₃ tr(ε))` from Eq. (5) to `(1 + a₃ tr(T))` (`erratum_eq6_counterexample`,
  `erratum_eq6_repair`, `erratum_eq6_stress_linear_repair`).
- **Erratum 1b** (Section 2, Eq. (13b), `hp_DDM_draft.tex`, line 303): `Φ₂(tr T)` prints
  `1 + (a₃ + (a₁ - a₂) E₁) tr T` in its numerator instead of `1 + (a₃ - (a₁ - a₂) E₁) tr T`; on
  Figure 1's parameters (`d = 2, a₁ = 0.5, a₂ = 0.2, a₃ = 0.1, E₁ = 0.3, E₂ = 0.4`) at `tr T = 1`,
  `tr(E₁ Φ₁(T) T + E₂ Φ₂(T) (tr T) I) = 1354 / 869 ≠ 110 / 79`, whereas `repairedResponsePhi2`
  recovers Eq. (11) and the stress-linear implicit law identically (`erratum_eq9b_counterexample`,
  `erratum_eq9b_repair`).
- **Erratum 1c** (Section 2, Eqs. (15)-(16), `hp_DDM_draft.tex`, lines 322 and 326): inverting
  Eq. (15) at `β = 0` divides the `E₂` term by `E₁ (E₁ + d E₂)`, whereas Eq. (16) and Section 3's
  governing model Eq. (18) omit the outer `1 / E₁` factor on `E₂` (`erratum_eq12_vs_eq11_beta_zero`,
  `erratum_eq11_exact_inversion_beta_zero`).
- **Erratum 2** (Section 3, Proposition 1, `hp_DDM_draft.tex`, line 394): Proposition 1 writes
  `1 / E₁ + h'(ξ) > 0` instead of the dimension-weighted spherical modulus `1 / E₁ + d h'(ξ) > 0`.
  We prove counterexamples in both directions—including both `β = 0` and physical nonlinear
  softening `β = -1` (`E₁ = 1, E₂ = -1, β = -1`)—plus the sharp repaired coercivity inequality
  (`erratum_prop1_counterexample_nonmonotone`, `erratum_prop1_counterexample_nonlinear_beta`,
  `erratum_prop1_counterexample_overrestrictive`, `erratum_prop1_repair`).
- **Erratum 3** (Section 4.2, Eqs. (33)-(34), `hp_DDM_draft.tex`, lines 457 and 462): the printed
  directional stress evaluates `ψ'` at `∇·δu` instead of `∇·u`, failing to vanish at `δu = 0`
  (`(-1) I ≠ 0`); we prove exact agreement between `directionalConstitutiveStress` and
  `NewtonSolver.exactTangentStress` (`erratum_eq27_counterexample`, `erratum_eq27_repair`,
  `directionalConstitutiveStress_eq_exactTangentStress`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- Section 2 constitutive algebra errata:
  `eq6PaperResidual`, `erratum_eq6_counterexample`, `erratum_eq6_repair`,
  `erratum_eq6_stress_linear_repair`, `erratum_eq9b_counterexample`, `erratum_eq9b_repair`,
  `erratum_eq12_vs_eq11_beta_zero`, `erratum_eq11_exact_inversion_beta_zero`.
- Section 3 Proposition 1 monotonicity errata:
  `erratum_prop1_counterexample_nonmonotone`, `erratum_prop1_counterexample_nonlinear_beta`,
  `erratum_prop1_counterexample_overrestrictive`, `frobeniusInner_constitutiveStress_sub_eq`,
  `erratum_prop1_repair`.
- Section 4.2 Newton linearization errata:
  `volumetricPsiDeriv`, `hasDerivAt_volumetricPsi`, `eq27PaperDirectionalStress`,
  `directionalConstitutiveStress`, `directionalConstitutiveStress_eq_exactTangentStress`,
  `erratum_eq27_counterexample`, `erratum_eq27_repair`.

## Source correspondence
- Erratum 1a: Section 2, Eqs. (5) and (10) (`hp_DDM_draft.tex`, lines 264 and 288).
- Erratum 1b: Section 2, Eqs. (11)-(13b) (`hp_DDM_draft.tex`, lines 292-304).
- Erratum 1c: Section 2, Eqs. (15)-(16) and Section 3.1, Eq. (18) (`hp_DDM_draft.tex`, lines
  322-340).
- Erratum 2: Section 3.2, Proposition 1, Eq. (24) (`hp_DDM_draft.tex`, line 394).
- Erratum 3: Section 4.2, Eqs. (33)-(34) (`hp_DDM_draft.tex`, lines 457 and 462).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21443

open Matrix

section Erratum1ConstitutiveAlgebra

/-- Left-hand side of Eq. (10) as printed in `hp_DDM_draft.tex` (line 288):
`(1 + a₃ tr(T)) tr(ε) - E₁ (1 + a₁ tr(ε)) tr(T) - dim E₂ (1 + a₂ tr(ε))`. -/
def eq6PaperResidual (a₁ a₂ a₃ E₁ E₂ dim trEps trT : ℝ) : ℝ :=
  (1 + a₃ * trT) * trEps - E₁ * (1 + a₁ * trEps) * trT - dim * E₂ * (1 + a₂ * trEps)

theorem eq6PaperResidual_def (a₁ a₂ a₃ E₁ E₂ dim trEps trT : ℝ) :
    eq6PaperResidual a₁ a₂ a₃ E₁ E₂ dim trEps trT =
      (1 + a₃ * trT) * trEps - E₁ * (1 + a₁ * trEps) * trT - dim * E₂ * (1 + a₂ * trEps) := by
  unfold eq6PaperResidual; rfl

/-- Counterexample to Eq. (10): the zero state `(ε, T) = (0, 0)` satisfies Eq. (5) for all
parameters, yet `eq6PaperResidual` evaluates to `-d E₂ ≠ 0` whenever `d ≥ 1` and `E₂ ≠ 0`. -/
theorem erratum_eq6_counterexample {d : ℕ} (hd : 0 < d) (a₁ a₂ a₃ E₁ : ℝ)
    {E₂ : ℝ} (hE₂ : E₂ ≠ 0) :
    SatisfiesImplicitLinearStressLaw a₁ a₂ a₃ E₁ E₂
        (0 : Matrix (Fin d) (Fin d) ℝ) (0 : Matrix (Fin d) (Fin d) ℝ) ∧
      eq6PaperResidual a₁ a₂ a₃ E₁ E₂ (d : ℝ)
        (Matrix.trace (0 : Matrix (Fin d) (Fin d) ℝ))
        (Matrix.trace (0 : Matrix (Fin d) (Fin d) ℝ)) = -(d : ℝ) * E₂ ∧
      eq6PaperResidual a₁ a₂ a₃ E₁ E₂ (d : ℝ)
        (Matrix.trace (0 : Matrix (Fin d) (Fin d) ℝ))
        (Matrix.trace (0 : Matrix (Fin d) (Fin d) ℝ)) ≠ 0 := by
  have hlaw : SatisfiesImplicitLinearStressLaw a₁ a₂ a₃ E₁ E₂
      (0 : Matrix (Fin d) (Fin d) ℝ) (0 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [satisfiesImplicitLinearStressLaw_iff]; simp
  have hval : eq6PaperResidual a₁ a₂ a₃ E₁ E₂ (d : ℝ)
      (Matrix.trace (0 : Matrix (Fin d) (Fin d) ℝ))
      (Matrix.trace (0 : Matrix (Fin d) (Fin d) ℝ)) = -(d : ℝ) * E₂ := by
    rw [eq6PaperResidual_def]
    simp only [Matrix.trace_zero, mul_zero, add_zero, sub_zero, zero_sub, mul_one]
    ring
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  refine ⟨hlaw, hval, ?_⟩
  rw [hval]
  exact mul_ne_zero (neg_ne_zero.mpr hd0) hE₂

/-- Sharp repair of Eq. (10) directly from Eq. (5): taking the trace of Eq. (5) yields
`(1 + a₃ tr(ε)) tr(ε) - (E₁ (1 + a₁ tr(ε)) + d E₂ (1 + a₂ tr(ε))) tr(T) = 0`. -/
theorem erratum_eq6_repair {d : ℕ} {a₁ a₂ a₃ E₁ E₂ : ℝ}
    {eps T : Matrix (Fin d) (Fin d) ℝ}
    (h : SatisfiesImplicitLinearStressLaw a₁ a₂ a₃ E₁ E₂ eps T) :
    (1 + a₃ * Matrix.trace eps) * Matrix.trace eps -
      (E₁ * (1 + a₁ * Matrix.trace eps) + (d : ℝ) * E₂ * (1 + a₂ * Matrix.trace eps)) *
        Matrix.trace T = 0 := by
  linarith [trace_implicit_linear_stress_law h]

/-- Sharp repair of Eq. (10) for the stress-invariant prefactor `(1 + a₃ tr(T)) ε =
E₁ (1 + a₁ tr(ε)) T + E₂ (1 + a₂ tr(ε)) (tr T) I` underlying Eqs. (11)-(14): taking the trace
restores `tr(T)` on the third term and recovers Eq. (11) (`volumetricStrainOfTraceStress`). -/
theorem erratum_eq6_stress_linear_repair {d : ℕ} {a₁ a₂ a₃ E₁ E₂ : ℝ}
    {eps T : Matrix (Fin d) (Fin d) ℝ}
    (hlaw : (1 + a₃ * Matrix.trace T) • eps =
      (E₁ * (1 + a₁ * Matrix.trace eps)) • T +
        (E₂ * (1 + a₂ * Matrix.trace eps) * Matrix.trace T) • 1)
    (hden : 1 + (a₃ - E₁ * a₁ - (d : ℝ) * E₂ * a₂) * Matrix.trace T ≠ 0) :
    (1 + a₃ * Matrix.trace T) * Matrix.trace eps -
        E₁ * (1 + a₁ * Matrix.trace eps) * Matrix.trace T -
        (d : ℝ) * E₂ * (1 + a₂ * Matrix.trace eps) * Matrix.trace T = 0 ∧
      Matrix.trace eps =
        volumetricStrainOfTraceStress a₁ a₂ a₃ E₁ E₂ (d : ℝ) (Matrix.trace T) := by
  have htr := congrArg Matrix.trace hlaw
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul] at htr
  refine ⟨by linarith, volumetricStrainOfTraceStress_eq_of_linearized_trace hden (by linarith)⟩

/-- **Counterexample to Eq. (13b) (`hp_DDM_draft.tex`, line 303)**: for Figure 1's parameter set
`d = 2, a₁ = 0.5, a₂ = 0.2, a₃ = 0.1, E₁ = 0.3, E₂ = 0.4` at unit trace stress `τ = tr(T) = 1`,
the trace of Eq. (12) using the printed `responsePhi2` evaluates to `1354 / 869`, disagreeing with
Eq. (11)'s `volumetricStrainOfTraceStress = 110 / 79`. -/
theorem erratum_eq9b_counterexample :
    let a₁ : ℝ := 1 / 2
    let a₂ : ℝ := 1 / 5
    let a₃ : ℝ := 1 / 10
    let E₁ : ℝ := 3 / 10
    let E₂ : ℝ := 2 / 5
    let dim : ℝ := 2
    let τ : ℝ := 1
    (E₁ * responsePhi1 a₁ a₂ a₃ E₁ E₂ dim τ +
        dim * E₂ * responsePhi2 a₁ a₂ a₃ E₁ E₂ dim τ) * τ = 1354 / 869 ∧
      volumetricStrainOfTraceStress a₁ a₂ a₃ E₁ E₂ dim τ = 110 / 79 ∧
      (E₁ * responsePhi1 a₁ a₂ a₃ E₁ E₂ dim τ +
          dim * E₂ * responsePhi2 a₁ a₂ a₃ E₁ E₂ dim τ) * τ ≠
        volumetricStrainOfTraceStress a₁ a₂ a₃ E₁ E₂ dim τ := by
  intro a₁ a₂ a₃ E₁ E₂ dim τ
  simp only [responsePhi1_def, responsePhi2_def, volumetricStrainOfTraceStress_def,
    a₁, a₂, a₃, E₁, E₂, dim, τ]
  norm_num

/-- **Sharp repair of Eq. (13b)**: replacing `+ (a₁ - a₂) E₁` in `responsePhi2` by `- (a₁ - a₂) E₁`
(`repairedResponsePhi2`) makes Eq. (12) recover Eq. (11)'s `volumetricStrainOfTraceStress` and the
underlying implicit tensor equation identically for all non-singular trace stresses. -/
theorem erratum_eq9b_repair {d : ℕ} {a₁ a₂ a₃ E₁ E₂ : ℝ} (T : Matrix (Fin d) (Fin d) ℝ)
    (hcr1 : 1 + a₃ * Matrix.trace T ≠ 0)
    (hcr2 : 1 + (a₃ - E₁ * a₁ - (d : ℝ) * E₂ * a₂) * Matrix.trace T ≠ 0) :
    let τ := Matrix.trace T
    let eps : Matrix (Fin d) (Fin d) ℝ :=
      (E₁ * responsePhi1 a₁ a₂ a₃ E₁ E₂ (d : ℝ) τ) • T +
        (E₂ * repairedResponsePhi2 a₁ a₂ a₃ E₁ E₂ (d : ℝ) τ * τ) • 1
    Matrix.trace eps = volumetricStrainOfTraceStress a₁ a₂ a₃ E₁ E₂ (d : ℝ) τ ∧
      (1 + a₃ * τ) • eps =
        (E₁ * (1 + a₁ * Matrix.trace eps)) • T +
          (E₂ * (1 + a₂ * Matrix.trace eps) * τ) • 1 := by
  intro τ eps
  have htr_eps : Matrix.trace eps = volumetricStrainOfTraceStress a₁ a₂ a₃ E₁ E₂ (d : ℝ) τ := by
    dsimp only [eps, τ]
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, responsePhi1_def, repairedResponsePhi2_def, volumetricStrainOfTraceStress_def]
    field_simp [hcr1, hcr2]; ring
  refine ⟨htr_eps, ?_⟩
  have hAD : (1 + a₃ * τ) * (1 + (a₃ - E₁ * a₁ - (d : ℝ) * E₂ * a₂) * τ) ≠ 0 :=
    mul_ne_zero hcr1 hcr2
  have hphi1 : (1 + a₃ * τ) * responsePhi1 a₁ a₂ a₃ E₁ E₂ (d : ℝ) τ =
      1 + a₁ * volumetricStrainOfTraceStress a₁ a₂ a₃ E₁ E₂ (d : ℝ) τ := by
    rw [responsePhi1_def, volumetricStrainOfTraceStress_def, ← mul_div_assoc,
      ← mul_div_assoc, one_add_div hcr2, div_eq_div_iff hAD hcr2]
    ring
  have hphi2 : (1 + a₃ * τ) * repairedResponsePhi2 a₁ a₂ a₃ E₁ E₂ (d : ℝ) τ =
      1 + a₂ * volumetricStrainOfTraceStress a₁ a₂ a₃ E₁ E₂ (d : ℝ) τ := by
    rw [repairedResponsePhi2_def, volumetricStrainOfTraceStress_def, ← mul_div_assoc,
      ← mul_div_assoc, one_add_div hcr2, div_eq_div_iff hAD hcr2]
    ring
  rw [htr_eps]
  dsimp only [eps]
  rw [smul_add, smul_smul, smul_smul]
  congr 1
  · congr 1; linear_combination E₁ * hphi1
  · congr 1; linear_combination E₂ * τ * hphi2

/-- **Discrepancy between Eq. (15) and Eqs. (16)/(18) when `E₁ ≠ 1` (`hp_DDM_draft.tex`, lines
322 and 326)**: for `d = 2, E₁ = 2, E₂ = -1/2, β = 0` (`E₁ + 2 E₂ = 1`) and `ε = I`, Eq. (16)'s
`T = constitutiveStress 2 (-1/2) 0 I` evaluates to `(3/2) I`, for which Eq. (15)'s RHS
`E₁ T + E₂ (tr T) I` gives `(3/2) I ≠ I = ε`. -/
theorem erratum_eq12_vs_eq11_beta_zero :
    let eps : Matrix (Fin 2) (Fin 2) ℝ := 1
    let T := constitutiveStress 2 (-(1 / 2)) 0 eps
    ¬ SatisfiesReducedImplicitLaw 2 (-(1 / 2)) 0 eps T := by
  intro eps T hlaw
  rw [satisfiesReducedImplicitLaw_iff] at hlaw
  have h00 := congrFun (congrFun hlaw 0) 0
  have htrT : Matrix.trace T = 3 := by
    simp [T, eps, constitutiveStress_eq_add_scalarVolumetricStress,
      scalarVolumetricStress_def, constitutiveDenom_def]
    norm_num
  have hT00 : T 0 0 = 3 / 2 := by
    simp [T, eps, constitutiveStress_eq_add_scalarVolumetricStress,
      scalarVolumetricStress_def, constitutiveDenom_def]
    norm_num
  simp only [eps, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, htrT, hT00,
    smul_eq_mul] at h00
  norm_num at h00

/-- **Exact algebraic connection between Eq. (15) and Eq. (16) at `β = 0`**: `constitutiveStress`
with rescaled second parameter `E₂ / E₁` inverts Eq. (15)
(`SatisfiesReducedImplicitLaw E₁ E₂ 0`). -/
theorem erratum_eq11_exact_inversion_beta_zero {d : ℕ} {E₁ E₂ : ℝ} (hE₁ : E₁ ≠ 0)
    (hBulk : E₁ + (d : ℝ) * E₂ ≠ 0) (eps : Matrix (Fin d) (Fin d) ℝ) :
    SatisfiesReducedImplicitLaw E₁ E₂ 0 eps
      ((1 / E₁) • eps - (E₂ / (E₁ * (E₁ + (d : ℝ) * E₂)) * Matrix.trace eps) • 1) := by
  rw [satisfiesReducedImplicitLaw_iff]
  have hE1B : E₁ * (E₁ + (d : ℝ) * E₂) ≠ 0 := mul_ne_zero hE₁ hBulk
  have htr : Matrix.trace
      ((1 / E₁) • eps - (E₂ / (E₁ * (E₁ + (d : ℝ) * E₂)) * Matrix.trace eps) •
        (1 : Matrix (Fin d) (Fin d) ℝ)) =
      Matrix.trace eps / (E₁ + (d : ℝ) * E₂) := by
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_sub_div _ _ hE₁ hE1B, div_eq_div_iff (mul_ne_zero hE₁ hE1B) hBulk]
    ring
  rw [htr, smul_sub, smul_smul, smul_smul, mul_one_div_cancel hE₁, one_smul]
  have hc : E₁ * (E₂ / (E₁ * (E₁ + (d : ℝ) * E₂)) * Matrix.trace eps) =
      E₂ * (1 + 0 * (Matrix.trace eps / (E₁ + (d : ℝ) * E₂))) *
        (Matrix.trace eps / (E₁ + (d : ℝ) * E₂)) := by
    rw [zero_mul, add_zero, mul_one, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc,
      div_eq_div_iff hE1B hBulk]
    ring
  rw [hc, sub_add_cancel]

end Erratum1ConstitutiveAlgebra

section Erratum2Proposition1Monotonicity

/-- Counterexample (under-restrictive direction, `β = 0`) to Proposition 1 (`hp_DDM_draft.tex`,
line 394): for `d = 2, E₁ = 1, E₂ = -2, β = 0`, Proposition 1's criterion `1 / E₁ + h'(0) = 1/3 > 0`
holds, whereas the true spherical modulus is `1 / E₁ + 2 h'(0) = -1/3 < 0` and monotonicity fails
along `ε = I`. -/
theorem erratum_prop1_counterexample_nonmonotone :
    1 / (1 : ℝ) + scalarVolumetricStressDeriv 1 (-2) 2 0 0 = 1 / 3 ∧
      0 < 1 / (1 : ℝ) + scalarVolumetricStressDeriv 1 (-2) 2 0 0 ∧
      1 / (1 : ℝ) + (2 : ℝ) * scalarVolumetricStressDeriv 1 (-2) 2 0 0 = -(1 / 3) ∧
      frobeniusInner
        (constitutiveStress 1 (-2) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          constitutiveStress 1 (-2) 0 (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) = -(2 / 3) ∧
      frobeniusInner
        (constitutiveStress 1 (-2) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          constitutiveStress 1 (-2) 0 (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) < 0 := by
  have hderiv : scalarVolumetricStressDeriv 1 (-2) 2 0 0 = -(2 / 3) := by
    rw [scalarVolumetricStressDeriv_zero]; norm_num
  have htr1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by simp
  have hstress1 : constitutiveStress 1 (-2) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (-(1 / 3) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [constitutiveStress_eq_add_scalarVolumetricStress, htr1, scalarVolumetricStress_def,
      constitutiveDenom_zero_beta, ← add_smul]
    congr 1; norm_num
  have hinner : frobeniusInner
      (constitutiveStress 1 (-2) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        constitutiveStress 1 (-2) 0 (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = -(2 / 3) := by
    rw [constitutiveStress_zero, sub_zero, hstress1, frobeniusInner_smul_left,
      frobeniusInner_one_right, htr1]
    norm_num
  refine ⟨by rw [hderiv]; norm_num, by rw [hderiv]; norm_num, by rw [hderiv]; norm_num,
    hinner, by rw [hinner]; norm_num⟩

/-- **Nonlinear `β < 0` counterexample to Proposition 1**: for physical softening signs `d = 2`,
`E₁ = 1 > 0`, `E₂ = -2 < 0`, `β = -1 < 0` on `ξ ∈ [0, 1/5]` (where `D(ξ) = -3 + 4 ξ ≤ -11/5 < 0`
is smooth and nonsingular throughout `[0, 1/5]`), Proposition 1's printed condition
`1 / E₁ + h'(ξ) > 0` holds across `[0, 1/5]` while `⟨T((1/10) I) - T(0), (1/10) I⟩_F < 0`. -/
theorem erratum_prop1_counterexample_nonlinear_beta :
    let eps : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (∀ ξ ∈ Set.Icc (0 : ℝ) (1 / 5),
      constitutiveDenom 1 (-2) 2 (-1) ξ ≠ 0 ∧
        0 < 1 / (1 : ℝ) + scalarVolumetricStressDeriv 1 (-2) 2 (-1) ξ) ∧
      frobeniusInner
        (constitutiveStress 1 (-2) (-1) eps - constitutiveStress 1 (-2) (-1) 0) eps < 0 := by
  intro eps
  refine ⟨fun ξ hξ ↦ ?_, ?_⟩
  · have hD : constitutiveDenom 1 (-2) 2 (-1) ξ = -3 + 4 * ξ := by
      rw [constitutiveDenom_def]; ring
    have hD_neg : constitutiveDenom 1 (-2) 2 (-1) ξ ≤ -(11 / 5) := by linarith [hξ.2]
    refine ⟨by linarith, ?_⟩
    rw [scalarVolumetricStressDeriv_def, hD]
    have hden_pos : 0 < (-3 + 4 * ξ) ^ 2 := by nlinarith [hξ.2]
    have hnum_gt : 0 < (-3 + 4 * ξ) ^ 2 + 2 * (1 * (1 + 2 * (-1) * ξ) +
        2 * (-2) * (1 + (-1) * ξ) ^ 2) := by nlinarith [hξ.1, hξ.2, sq_nonneg ξ]
    have heq : 1 / (1 : ℝ) + -(-2) * ((1 * (1 + 2 * (-1) * ξ) +
        2 * (-2) * (1 + (-1) * ξ) ^ 2) / (-3 + 4 * ξ) ^ 2) =
        ((-3 + 4 * ξ) ^ 2 + 2 * (1 * (1 + 2 * (-1) * ξ) +
          2 * (-2) * (1 + (-1) * ξ) ^ 2)) / (-3 + 4 * ξ) ^ 2 := by
      rw [div_self one_ne_zero, neg_neg, ← mul_div_assoc, one_add_div hden_pos.ne']
    rw [heq]; exact div_pos hnum_gt hden_pos
  · have htr : Matrix.trace eps = 1 / 5 := by simp [eps]; norm_num
    rw [constitutiveStress_zero, sub_zero, constitutiveStress_eq_add_scalarVolumetricStress,
      frobeniusInner_add_left, htr]
    simp only [eps, frobeniusInner_smul_left, frobeniusInner_smul_right, frobeniusInner_one_left,
      Matrix.trace_one, Fintype.card_fin, scalarVolumetricStress_def, constitutiveDenom_def,
      Nat.cast_ofNat]
    norm_num

/-- Counterexample (over-restrictive direction) to Proposition 1: for `d = 2, E₁ = -3, E₂ = 1/2,
β = 0` (admissible under Assumption A1), Proposition 1's criterion `1 / E₁ + h'(0) = -1/12 < 0`
fails even though the true spherical modulus is `1 / E₁ + 2 h'(0) = 1/6 > 0`. -/
theorem erratum_prop1_counterexample_overrestrictive :
    1 / (-3 : ℝ) + scalarVolumetricStressDeriv (-3) (1 / 2) 2 0 0 = -(1 / 12) ∧
      1 / (-3 : ℝ) + scalarVolumetricStressDeriv (-3) (1 / 2) 2 0 0 < 0 ∧
      1 / (-3 : ℝ) + (2 : ℝ) * scalarVolumetricStressDeriv (-3) (1 / 2) 2 0 0 = 1 / 6 ∧
      0 < 1 / (-3 : ℝ) + (2 : ℝ) * scalarVolumetricStressDeriv (-3) (1 / 2) 2 0 0 := by
  have hderiv : scalarVolumetricStressDeriv (-3) (1 / 2) 2 0 0 = 1 / 4 := by
    rw [scalarVolumetricStressDeriv_zero]; norm_num
  refine ⟨by rw [hderiv]; norm_num, by rw [hderiv]; norm_num, by rw [hderiv]; norm_num,
    by rw [hderiv]; norm_num⟩

/-- Exact deviatoric-spherical identity for the stress monotonicity pairing
`⟨T(ε₁) - T(ε₂), ε₁ - ε₂⟩_F` in dimension `d ≥ 1`. -/
theorem frobeniusInner_constitutiveStress_sub_eq {d : ℕ} (hd : 0 < d) (E₁ E₂ β : ℝ)
    (eps₁ eps₂ : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner (constitutiveStress E₁ E₂ β eps₁ - constitutiveStress E₁ E₂ β eps₂)
        (eps₁ - eps₂) =
      (1 / E₁) * frobeniusNormSq (deviatoricPart (eps₁ - eps₂)) +
        (1 / (d : ℝ)) *
          ((1 / E₁) * (Matrix.trace eps₁ - Matrix.trace eps₂) +
            (d : ℝ) * (scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₁) -
              scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₂))) *
          (Matrix.trace eps₁ - Matrix.trace eps₂) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hdiff : constitutiveStress E₁ E₂ β eps₁ - constitutiveStress E₁ E₂ β eps₂ =
      (1 / E₁) • (eps₁ - eps₂) +
        (scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₁) -
          scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₂)) • 1 := by
    rw [constitutiveStress_eq_add_scalarVolumetricStress,
      constitutiveStress_eq_add_scalarVolumetricStress, smul_sub, sub_smul]
    abel
  rw [hdiff, frobeniusInner_add_left, frobeniusInner_smul_left, frobeniusInner_smul_left,
    frobeniusInner_one_left, Matrix.trace_sub, ← frobeniusNormSq_def,
    frobeniusNormSq_eq_deviatoric_add_spherical hd (eps₁ - eps₂), Matrix.trace_sub]
  field_simp [hd0]; ring

private lemma radial_volumetric_slope_lower_bound {E₁ E₂ dim β c₀ ξ₁ ξ₂ : ℝ}
    (hD : ∀ ξ ∈ Set.uIcc ξ₂ ξ₁, constitutiveDenom E₁ E₂ dim β ξ ≠ 0)
    (hMod : ∀ ξ ∈ Set.uIcc ξ₂ ξ₁,
      c₀ ≤ 1 / E₁ + dim * scalarVolumetricStressDeriv E₁ E₂ dim β ξ) :
    c₀ * (ξ₁ - ξ₂) ^ 2 ≤
      ((1 / E₁) * (ξ₁ - ξ₂) +
        dim * (scalarVolumetricStress E₁ E₂ dim β ξ₁ -
          scalarVolumetricStress E₁ E₂ dim β ξ₂)) * (ξ₁ - ξ₂) := by
  rcases lt_trichotomy ξ₂ ξ₁ with hlt | rfl | hgt
  · have hIcc : Set.Icc ξ₂ ξ₁ = Set.uIcc ξ₂ ξ₁ := (Set.uIcc_of_le (le_of_lt hlt)).symm
    have hcont : ContinuousOn
        (fun x ↦ (1 / E₁) * x + dim * scalarVolumetricStress E₁ E₂ dim β x)
        (Set.Icc ξ₂ ξ₁) := fun x hx ↦ by
      have hx' : x ∈ Set.uIcc ξ₂ ξ₁ := hIcc ▸ hx
      exact (((continuousAt_id.const_mul (1 / E₁)).add
        ((hasDerivAt_scalarVolumetricStress (hD x hx')).continuousAt.const_mul
          dim))).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ξ₂ ξ₁,
        HasDerivAt (fun y ↦ (1 / E₁) * y + dim * scalarVolumetricStress E₁ E₂ dim β y)
          (1 / E₁ + dim * scalarVolumetricStressDeriv E₁ E₂ dim β x) x := fun x hx ↦ by
      have hx' : x ∈ Set.uIcc ξ₂ ξ₁ := hIcc ▸ Set.Ioo_subset_Icc_self hx
      convert ((hasDerivAt_id x).const_mul (1 / E₁)).add
        ((hasDerivAt_scalarVolumetricStress (hD x hx')).const_mul dim) using 1
      · ext y; simp
      · ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun y ↦ (1 / E₁) * y + dim * scalarVolumetricStress E₁ E₂ dim β y)
      _ hlt hcont hderiv
    have hc' : c ∈ Set.uIcc ξ₂ ξ₁ := hIcc ▸ Set.Ioo_subset_Icc_self hc
    have hsub : 0 < ξ₁ - ξ₂ := sub_pos.mpr hlt
    have heq : (1 / E₁) * (ξ₁ - ξ₂) +
        dim * (scalarVolumetricStress E₁ E₂ dim β ξ₁ -
          scalarVolumetricStress E₁ E₂ dim β ξ₂) =
        (1 / E₁ + dim * scalarVolumetricStressDeriv E₁ E₂ dim β c) * (ξ₁ - ξ₂) := by
      have hmul := (div_eq_iff (ne_of_gt hsub)).mp hslope.symm
      linarith
    rw [heq, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (hMod c hc') (sq_nonneg _)
  · simp
  · have hIcc : Set.Icc ξ₁ ξ₂ = Set.uIcc ξ₂ ξ₁ := (Set.uIcc_of_ge (le_of_lt hgt)).symm
    have hcont : ContinuousOn
        (fun x ↦ (1 / E₁) * x + dim * scalarVolumetricStress E₁ E₂ dim β x)
        (Set.Icc ξ₁ ξ₂) := fun x hx ↦ by
      have hx' : x ∈ Set.uIcc ξ₂ ξ₁ := hIcc ▸ hx
      exact (((continuousAt_id.const_mul (1 / E₁)).add
        ((hasDerivAt_scalarVolumetricStress (hD x hx')).continuousAt.const_mul
          dim))).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ξ₁ ξ₂,
        HasDerivAt (fun y ↦ (1 / E₁) * y + dim * scalarVolumetricStress E₁ E₂ dim β y)
          (1 / E₁ + dim * scalarVolumetricStressDeriv E₁ E₂ dim β x) x := fun x hx ↦ by
      have hx' : x ∈ Set.uIcc ξ₂ ξ₁ := hIcc ▸ Set.Ioo_subset_Icc_self hx
      convert ((hasDerivAt_id x).const_mul (1 / E₁)).add
        ((hasDerivAt_scalarVolumetricStress (hD x hx')).const_mul dim) using 1
      · ext y; simp
      · ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun y ↦ (1 / E₁) * y + dim * scalarVolumetricStress E₁ E₂ dim β y)
      _ hgt hcont hderiv
    have hc' : c ∈ Set.uIcc ξ₂ ξ₁ := hIcc ▸ Set.Ioo_subset_Icc_self hc
    have hsub : 0 < ξ₂ - ξ₁ := sub_pos.mpr hgt
    have heq : (1 / E₁) * (ξ₁ - ξ₂) +
        dim * (scalarVolumetricStress E₁ E₂ dim β ξ₁ -
          scalarVolumetricStress E₁ E₂ dim β ξ₂) =
        (1 / E₁ + dim * scalarVolumetricStressDeriv E₁ E₂ dim β c) * (ξ₁ - ξ₂) := by
      have hmul := (div_eq_iff (ne_of_gt hsub)).mp hslope.symm
      linarith
    rw [heq, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (hMod c hc') (sq_nonneg _)

/-- Sharp repair of Proposition 1 (`hp_DDM_draft.tex`, line 394): for `d ≥ 1` and `E₁ > 0`, if the
dimension-weighted radial bulk modulus `1 / E₁ + d h'(ξ) ≥ c₀ > 0` along the trace segment
between `ε₂` and `ε₁`, then `constitutiveStress` satisfies strong Frobenius monotonicity with
coercivity constant `min (1 / E₁) c₀ > 0`. -/
theorem erratum_prop1_repair {d : ℕ} (hd : 0 < d) {E₁ E₂ β c₀ : ℝ}
    (hE₁ : 0 < E₁) (hc₀ : 0 < c₀)
    (eps₁ eps₂ : Matrix (Fin d) (Fin d) ℝ)
    (hD : ∀ ξ ∈ Set.uIcc (Matrix.trace eps₂) (Matrix.trace eps₁),
      constitutiveDenom E₁ E₂ (d : ℝ) β ξ ≠ 0)
    (hMod : ∀ ξ ∈ Set.uIcc (Matrix.trace eps₂) (Matrix.trace eps₁),
      c₀ ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β ξ) :
    0 < min (1 / E₁) c₀ ∧
      min (1 / E₁) c₀ * frobeniusNormSq (eps₁ - eps₂) ≤
        frobeniusInner (constitutiveStress E₁ E₂ β eps₁ - constitutiveStress E₁ E₂ β eps₂)
          (eps₁ - eps₂) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let m := min (1 / E₁) c₀
  have hm_pos : 0 < m := lt_min (one_div_pos.mpr hE₁) hc₀
  have hm_E₁ : m ≤ 1 / E₁ := min_le_left _ _
  have hm_c₀ : m ≤ c₀ := min_le_right _ _
  refine ⟨hm_pos, ?_⟩
  rw [frobeniusInner_constitutiveStress_sub_eq hd,
    frobeniusNormSq_eq_deviatoric_add_spherical hd (eps₁ - eps₂), Matrix.trace_sub, mul_add]
  have hdev : m * frobeniusNormSq (deviatoricPart (eps₁ - eps₂)) ≤
      (1 / E₁) * frobeniusNormSq (deviatoricPart (eps₁ - eps₂)) :=
    mul_le_mul_of_nonneg_right hm_E₁ (frobeniusNormSq_nonneg _)
  have hslope := radial_volumetric_slope_lower_bound hD hMod
  have hsph1 : m * ((Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2 / (d : ℝ)) ≤
      (1 / (d : ℝ)) * (c₀ * (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2) := by
    have : m * ((Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2 / (d : ℝ)) =
        (1 / (d : ℝ)) * (m * (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm_c₀ (sq_nonneg _)) (one_div_nonneg.mpr (le_of_lt hdpos))
  have hsph2 : (1 / (d : ℝ)) * (c₀ * (Matrix.trace eps₁ - Matrix.trace eps₂) ^ 2) ≤
      (1 / (d : ℝ)) *
        ((1 / E₁) * (Matrix.trace eps₁ - Matrix.trace eps₂) +
          (d : ℝ) * (scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₁) -
            scalarVolumetricStress E₁ E₂ (d : ℝ) β (Matrix.trace eps₂))) *
        (Matrix.trace eps₁ - Matrix.trace eps₂) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hslope (one_div_nonneg.mpr (le_of_lt hdpos))
  linarith

end Erratum2Proposition1Monotonicity

section Erratum3TangentLinearization

/-- Exact derivative `ψ'(ξ) = E₁ β / (E₁ + dim E₂ (1 + β ξ))^2` of `volumetricPsi`. -/
def volumetricPsiDeriv (E₁ E₂ dim β ξ : ℝ) : ℝ :=
  E₁ * β / (constitutiveDenom E₁ E₂ dim β ξ) ^ 2

theorem volumetricPsiDeriv_def (E₁ E₂ dim β ξ : ℝ) :
    volumetricPsiDeriv E₁ E₂ dim β ξ =
      E₁ * β / (constitutiveDenom E₁ E₂ dim β ξ) ^ 2 := by
  unfold volumetricPsiDeriv; rfl

theorem hasDerivAt_volumetricPsi {E₁ E₂ dim β ξ : ℝ}
    (hD : constitutiveDenom E₁ E₂ dim β ξ ≠ 0) :
    HasDerivAt (fun x ↦ volumetricPsi E₁ E₂ dim β x)
      (volumetricPsiDeriv E₁ E₂ dim β ξ) ξ := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 + β * x) (β * 1) ξ :=
    ((hasDerivAt_id ξ).const_mul β).const_add 1
  have hden : HasDerivAt (fun x : ℝ ↦ constitutiveDenom E₁ E₂ dim β x) (dim * E₂ * β) ξ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ E₁ + dim * E₂ * (1 + β * x)) (dim * E₂ * (β * 1)) ξ :=
      ((((hasDerivAt_id ξ).const_mul β).const_add 1).const_mul (dim * E₂)).const_add E₁
    convert h1 using 1
    · ext x; rw [constitutiveDenom_def]
    · ring
  have hfn : (fun x ↦ volumetricPsi E₁ E₂ dim β x) =
      fun x ↦ (1 + β * x) / constitutiveDenom E₁ E₂ dim β x := by
    ext x; rw [volumetricPsi_def]
  rw [hfn]
  convert hnum.div hden hD using 1
  rw [volumetricPsiDeriv_def, constitutiveDenom_def]; ring

/-- Erroneous directional stress linearization written in Eqs. (33)-(34) of `hp_DDM_draft.tex`
(lines 457 and 462), evaluating `ψ'` at `tr(δε)` instead of `tr(ε)`. -/
def eq27PaperDirectionalStress {d : ℕ} (E₁ E₂ β : ℝ)
    (epsU epsDeltaU : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / E₁) • epsDeltaU -
    (E₂ * (volumetricPsiDeriv E₁ E₂ (d : ℝ) β (Matrix.trace epsDeltaU) * Matrix.trace epsU +
      volumetricPsi E₁ E₂ (d : ℝ) β (Matrix.trace epsU) * Matrix.trace epsDeltaU)) • 1

theorem eq27PaperDirectionalStress_def {d : ℕ} (E₁ E₂ β : ℝ)
    (epsU epsDeltaU : Matrix (Fin d) (Fin d) ℝ) :
    eq27PaperDirectionalStress E₁ E₂ β epsU epsDeltaU =
      (1 / E₁) • epsDeltaU -
        (E₂ * (volumetricPsiDeriv E₁ E₂ (d : ℝ) β (Matrix.trace epsDeltaU) * Matrix.trace epsU +
          volumetricPsi E₁ E₂ (d : ℝ) β (Matrix.trace epsU) * Matrix.trace epsDeltaU)) • 1 := by
  unfold eq27PaperDirectionalStress; rfl

/-- True Gâteaux directional derivative `DT(ε)[δε]` written in product-rule `ψ` form. -/
def directionalConstitutiveStress {d : ℕ} (E₁ E₂ β : ℝ)
    (epsU epsDeltaU : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / E₁) • epsDeltaU -
    (E₂ * (volumetricPsiDeriv E₁ E₂ (d : ℝ) β (Matrix.trace epsU) * Matrix.trace epsU +
      volumetricPsi E₁ E₂ (d : ℝ) β (Matrix.trace epsU)) * Matrix.trace epsDeltaU) • 1

theorem directionalConstitutiveStress_def {d : ℕ} (E₁ E₂ β : ℝ)
    (epsU epsDeltaU : Matrix (Fin d) (Fin d) ℝ) :
    directionalConstitutiveStress E₁ E₂ β epsU epsDeltaU =
      (1 / E₁) • epsDeltaU -
        (E₂ * (volumetricPsiDeriv E₁ E₂ (d : ℝ) β (Matrix.trace epsU) * Matrix.trace epsU +
          volumetricPsi E₁ E₂ (d : ℝ) β (Matrix.trace epsU)) * Matrix.trace epsDeltaU) • 1 := by
  unfold directionalConstitutiveStress; rfl

/-- Exact algebraic equivalence between the repaired product-rule form
`directionalConstitutiveStress` and `NewtonSolver.exactTangentStress`. -/
theorem directionalConstitutiveStress_eq_exactTangentStress {d : ℕ} {E₁ E₂ β : ℝ}
    {epsU epsDeltaU : Matrix (Fin d) (Fin d) ℝ}
    (hD : constitutiveDenom E₁ E₂ (d : ℝ) β (Matrix.trace epsU) ≠ 0) :
    directionalConstitutiveStress E₁ E₂ β epsU epsDeltaU =
      exactTangentStress E₁ E₂ β epsU epsDeltaU := by
  rw [directionalConstitutiveStress_def, exactTangentStress_def, volumetricPsiDeriv_def,
    volumetricPsi_def, scalarVolumetricStressDeriv_def, sub_eq_add_neg, ← neg_smul]
  congr 2
  have hDsq : (constitutiveDenom E₁ E₂ (d : ℝ) β (Matrix.trace epsU)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hD
  field_simp [hD, hDsq]
  rw [constitutiveDenom_def]; ring

/-- Counterexample to Eqs. (33)-(34): for `d = 2, E₁ = 1, E₂ = -1/4, β = -1`, at
`ε = (1/2) I` (`tr(ε) = 1`) and `δε = 0`, the true Gâteaux derivative vanishes (`0`), whereas
`eq27PaperDirectionalStress` evaluates to `(-1) I ≠ 0`. -/
theorem erratum_eq27_counterexample :
    let epsU : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    directionalConstitutiveStress 1 (-(1 / 4)) (-1) epsU 0 = 0 ∧
      eq27PaperDirectionalStress 1 (-(1 / 4)) (-1) epsU 0 =
        (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      eq27PaperDirectionalStress 1 (-(1 / 4)) (-1) epsU 0 ≠ 0 := by
  intro epsU
  have htr : Matrix.trace epsU = 1 := by simp [epsU]
  have htrue : directionalConstitutiveStress 1 (-(1 / 4)) (-1) epsU 0 = 0 := by
    rw [directionalConstitutiveStress_def]; simp
  have hpaper : eq27PaperDirectionalStress 1 (-(1 / 4)) (-1) epsU 0 =
      (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [eq27PaperDirectionalStress_def, volumetricPsiDeriv_def, constitutiveDenom_def]
    simp only [Matrix.trace_zero, htr, smul_zero, zero_sub, mul_zero, add_zero, mul_one,
      Nat.cast_ofNat]
    norm_num
  refine ⟨htrue, hpaper, ?_⟩
  rw [hpaper]
  intro hzero
  have h00 := congrFun (congrFun hzero 0) 0
  simp at h00

/-- Sharp repair of Eqs. (33)-(34): `directionalConstitutiveStress` is the exact entrywise Gâteaux
derivative of `constitutiveStress`, coincides with `exactTangentStress`, and vanishes at
`δε = 0`. -/
theorem erratum_eq27_repair {d : ℕ} {E₁ E₂ β : ℝ}
    {epsU epsDeltaU : Matrix (Fin d) (Fin d) ℝ}
    (hD : constitutiveDenom E₁ E₂ (d : ℝ) β (Matrix.trace epsU) ≠ 0) :
    (∀ i j : Fin d,
      HasDerivAt (fun t : ℝ ↦ constitutiveStress E₁ E₂ β (epsU + t • epsDeltaU) i j)
        (directionalConstitutiveStress E₁ E₂ β epsU epsDeltaU i j) 0) ∧
      directionalConstitutiveStress E₁ E₂ β epsU epsDeltaU =
        exactTangentStress E₁ E₂ β epsU epsDeltaU ∧
      directionalConstitutiveStress E₁ E₂ β epsU 0 = 0 := by
  have heq := directionalConstitutiveStress_eq_exactTangentStress (epsDeltaU := epsDeltaU) hD
  refine ⟨fun i j ↦ ?_, heq, by rw [directionalConstitutiveStress_def]; simp⟩
  rw [heq]
  exact hasDerivAt_constitutiveStress_entry hD i j

end Erratum3TangentLinearization

end Papers.arxiv_2512_21443
