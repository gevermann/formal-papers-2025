module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "Szekeres
   Universes with GUP corrections", arXiv:2502.11189 (v1), https://arxiv.org/abs/2502.11189,
   DOI: https://doi.org/10.1016/j.jheap.2025.100357. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11189.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.ODE.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Cosmological-Constant Extension of the GUP-Modified Szekeres System

Formalization of Section 5 (`Cosmological Constant`, lines 573–628) of Andronikos
Paliathanasis, *"Szekeres Universes with GUP corrections"* (`arXiv:2502.11189v1`), covering:

* The 4D dimensionless reduction `(581)-(621)` under the Hubble-normalized time
  reparametrization `dτ = θ dt` (`t'(τ) = θ(t(τ))⁻¹`), together with the sign discrepancy in
  literal `main.tex` line 583 (`+ β(Λ - ρ/2 - ...)` vs `-(1 + β) Ω_Λ` in `(593)`/`(621)`).
* The de Sitter-like stationary point `P_Λ = (0, 0, 0, 1 - 2β)` (exact to `O(β^2)`) and its
  exact counterpart `P_Λ^{exact} = (0, 0, 0, (1 - β)/(1 + β))`, including `q̃_Λ = -1 + 2β^2`,
  `q̃_Λ(P_Λ^{exact}) = -1`, `0 < Ω_Λ` (positive cosmological constant `Λ > 0` under `(582)-(589)`),
  and the `Ω_R(P_Λ) = -2β` repair and refutation of `main.tex` line 625 (`Ω_R = 2β`).
* Fréchet differentiability `HasFDerivAt` of `szekeresGUPLambdaField β` with derivative
  `(szekeresGUPLambdaJacobian β x).toLin'`, explicit `charpoly` factorization at both
  `P_Λ^{exact}` and `P_Λ`, exact eigenvalue characterization via `Module.End.HasEigenvalue`,
  strict negativity of all four eigenvalues for `|β| < 1` at `P_Λ^{exact}` and `|β| < 1/4`
  at `P_Λ`, and full global asymptotic stability (`stableSubspace = ⊤`) at `P_Λ^{exact}`.

## Main declarations

* `Papers.«arxiv-2502.11189».dimlessLambdaReduction`
* `Papers.«arxiv-2502.11189».lambdaSign_erratum_note`
* `Papers.«arxiv-2502.11189».lambdaA_sign_erratum`
* `Papers.«arxiv-2502.11189».szekeresGUPLambdaField_PLambda`
* `Papers.«arxiv-2502.11189».szekeresGUPLambdaField_PLambdaExact`
* `Papers.«arxiv-2502.11189».qTildeLambda_PLambda`
* `Papers.«arxiv-2502.11189».omegaRLambda_PLambda_erratum`
* `Papers.«arxiv-2502.11189».deSitter_requires_positive_omegaLambda`
* `Papers.«arxiv-2502.11189».szekeresGUPLambdaField_hasFDerivAt`
* `Papers.«arxiv-2502.11189».charpoly_szekeresGUPLambdaJacobian_PLambdaExact`
* `Papers.«arxiv-2502.11189».eigenvalues_PLambdaExact_lt_zero`
* `Papers.«arxiv-2502.11189».eigenvalues_PLambda_lt_zero`
* `Papers.«arxiv-2502.11189».stableSubspace_PLambdaExact_eq_top`

## Source correspondence

Corresponds to Section 5 (lines 573–628) of `main.tex`
(`arXiv:2502.11189v1`), verified under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_11189

private lemma forall_fin_four {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro i
  fin_cases i <;> assumption

/-! ### 4D dimensionless reduction `(581)-(621)` and sign discrepancy -/

/-- Deceleration parameter `q̃_Λ` along `IsLambdaModifiedSzekeresAt` equals
`qTildeLambda β (Ω_m, Σ, A, Ω_Λ)`. -/
theorem decelerationParam_eq_qTildeLambda
    {β Λ : ℝ} {ρ Z θ σ ℰ : ℝ → ℝ} {t : ℝ}
    (hsys : IsLambdaModifiedSzekeresAt β Λ ρ Z θ σ ℰ t) (hθ : θ t ≠ 0) :
    decelerationParam θ t =
      qTildeLambda β
        ![3 * ρ t / θ t ^ 2, σ t / θ t, ℰ t / θ t ^ 2, 3 * Λ / θ t ^ 2] := by
  have hθd := (isLambdaModifiedSzekeresAt_iff.mp hsys).2.2.1
  rw [decelerationParam_apply, hθd.deriv]
  simp only [qTildeLambda_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  field_simp
  ring

/-- Dimensionless spatial curvature with cosmological constant:
`Ω_R = (3 / 2) {}^{(3)}R / θ^2 = omegaRLambda (Ω_m, Σ, A, Ω_Λ)`. -/
theorem spatialCurvatureLambda_dimless {Λ ρ θ σ ℰ : ℝ} (hθ : θ ≠ 0) :
    3 / 2 * (2 * (ρ + Λ - θ ^ 2 / 3 + 3 * σ ^ 2)) / θ ^ 2 =
      omegaRLambda ![3 * ρ / θ ^ 2, σ / θ, ℰ / θ ^ 2, 3 * Λ / θ ^ 2] := by
  simp only [omegaRLambda_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  field_simp
  ring

/-- Proper-time derivative of `(Ω_m, Σ, A, Ω_Λ)` along `IsLambdaModifiedSzekeresAt`:
`dx4/dt = θ(t) • szekeresGUPLambdaField β x4`. -/
theorem hasDerivAt_dimlessLambda_in_t
    {β Λ : ℝ} {ρ Z θ σ ℰ : ℝ → ℝ} {s : ℝ}
    (hsys : IsLambdaModifiedSzekeresAt β Λ ρ Z θ σ ℰ s) (hθ : θ s ≠ 0) :
    HasDerivAt
      (fun r ↦ ![3 * ρ r / θ r ^ 2, σ r / θ r, ℰ r / θ r ^ 2, 3 * Λ / θ r ^ 2])
      (θ s • szekeresGUPLambdaField β
        ![3 * ρ s / θ s ^ 2, σ s / θ s, ℰ s / θ s ^ 2, 3 * Λ / θ s ^ 2]) s := by
  obtain ⟨hρ, _, hθd, hσ, hℰ⟩ := isLambdaModifiedSzekeresAt_iff.mp hsys
  have hθ2 : HasDerivAt (fun r ↦ θ r ^ 2) (2 * θ s *
      (-(1 - β) * (θ s ^ 2 / 3 + 6 * σ s ^ 2) - (1 + β) * (ρ s / 2 - Λ))) s := by
    convert hθd.pow 2 using 1
    simp only [Nat.cast_ofNat]
    ring
  have hθ2_ne : θ s ^ 2 ≠ 0 := pow_ne_zero 2 hθ
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · change HasDerivAt (fun r ↦ 3 * ρ r / θ r ^ 2)
      (θ s * szekeresGUPLambdaField β
        ![3 * ρ s / θ s ^ 2, σ s / θ s, ℰ s / θ s ^ 2, 3 * Λ / θ s ^ 2] 0) s
    convert (hρ.const_mul 3).div hθ2 hθ2_ne using 1
    simp only [szekeresGUPLambdaField_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring
  · change HasDerivAt (fun r ↦ σ r / θ r)
      (θ s * szekeresGUPLambdaField β
        ![3 * ρ s / θ s ^ 2, σ s / θ s, ℰ s / θ s ^ 2, 3 * Λ / θ s ^ 2] 1) s
    convert hσ.div hθd hθ using 1
    simp only [szekeresGUPLambdaField_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring
  · change HasDerivAt (fun r ↦ ℰ r / θ r ^ 2)
      (θ s * szekeresGUPLambdaField β
        ![3 * ρ s / θ s ^ 2, σ s / θ s, ℰ s / θ s ^ 2, 3 * Λ / θ s ^ 2] 2) s
    convert hℰ.div hθ2 hθ2_ne using 1
    simp only [szekeresGUPLambdaField_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring
  · change HasDerivAt (fun r ↦ 3 * Λ / θ r ^ 2)
      (θ s * szekeresGUPLambdaField β
        ![3 * ρ s / θ s ^ 2, σ s / θ s, ℰ s / θ s ^ 2, 3 * Λ / θ s ^ 2] 3) s
    convert (hasDerivAt_const s (3 * Λ)).div hθ2 hθ2_ne using 1
    simp only [szekeresGUPLambdaField_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring

/-- 4D dimensionless reduction `(581)-(621)` under the Hubble-normalized time
reparametrization `dτ = θ dt` (`HasDerivAt t (θ (t τ))⁻¹ τ`): the 4D curve
`x4 τ = (Ω_m, Σ, A, Ω_Λ)` satisfies `x4'(τ) = szekeresGUPLambdaField β (x4 τ)`, the
curvature constraint `omegaRLambda`, and the deceleration parameter `qTildeLambda`. -/
theorem dimlessLambdaReduction
    {β Λ : ℝ} {ρ Z θ σ ℰ t : ℝ → ℝ} {τ : ℝ}
    (hsys : IsLambdaModifiedSzekeresAt β Λ ρ Z θ σ ℰ (t τ))
    (ht : HasDerivAt t (θ (t τ))⁻¹ τ) (hθ : θ (t τ) ≠ 0) :
    let x4 : ℝ → Fin 4 → ℝ := fun r ↦
      ![3 * ρ (t r) / θ (t r) ^ 2, σ (t r) / θ (t r), ℰ (t r) / θ (t r) ^ 2, 3 * Λ / θ (t r) ^ 2]
    HasDerivAt x4 (szekeresGUPLambdaField β (x4 τ)) τ ∧
      3 / 2 * (2 * (ρ (t τ) + Λ - θ (t τ) ^ 2 / 3 + 3 * σ (t τ) ^ 2)) / θ (t τ) ^ 2 =
        omegaRLambda (x4 τ) ∧
      decelerationParam θ (t τ) = qTildeLambda β (x4 τ) := by
  intro x4
  have hcomp := HasDerivAt.scomp τ (hasDerivAt_dimlessLambda_in_t hsys hθ) ht
  have hderiv : HasDerivAt x4 (szekeresGUPLambdaField β (x4 τ)) τ := by
    convert hcomp using 1
    · rfl
    · rw [smul_smul, inv_mul_cancel₀ hθ, one_smul]
  exact ⟨hderiv, spatialCurvatureLambda_dimless hθ, decelerationParam_eq_qTildeLambda hsys hθ⟩

/-- Erratum for `main.tex` line 583: the literal printed Raychaudhuri equation
`θ̇ + θ^2/3 + 6σ^2 + ρ/2 - Λ + β(Λ - ρ/2 - θ^2/3 - 6σ^2) = 0` yields deceleration parameter
`q̃ - (1 - β) Ω_Λ - β Ω_m = qTildeLambda β x4 + β * (2 Ω_Λ - Ω_m)` (with `(1 - β) Ω_Λ` instead
of `(1 + β) Ω_Λ`). On the concrete constant solution `ρ = 0, σ = 0, Λ = 1/3, θ = 1, β = 1`
(so `Ω_m = 0, Σ = 0, Ω_Λ = 1`), the literal equation gives `q = -1` whereas `qTildeLambda` gives
`-3 ≠ -1`. -/
theorem lambdaSign_erratum_note :
    (∀ {β Λ : ℝ} {ρ θ σ : ℝ → ℝ} {t : ℝ},
      HasDerivAt θ (-(1 - β) * (θ t ^ 2 / 3 + 6 * σ t ^ 2) - (1 - β) * (ρ t / 2 - Λ)) t →
      θ t ≠ 0 →
      let x4 : Fin 4 → ℝ := ![3 * ρ t / θ t ^ 2, σ t / θ t, 0, 3 * Λ / θ t ^ 2]
      decelerationParam θ t =
        18 * x4 1 ^ 2 + x4 0 / 2 - β * (1 + 18 * x4 1 ^ 2 + x4 0 / 2) - (1 - β) * x4 3 ∧
      decelerationParam θ t = qTildeLambda β x4 + β * (2 * x4 3 - x4 0)) ∧
      (∃ (θ : ℝ → ℝ),
        HasDerivAt θ
          (-(1 - (1 : ℝ)) * (θ 0 ^ 2 / 3 + 6 * (0 : ℝ) ^ 2) -
            (1 - 1) * (0 / 2 - (1 / 3 : ℝ))) 0 ∧
        θ 0 = 1 ∧
        decelerationParam θ 0 = -1 ∧
        qTildeLambda 1 ![0, 0, 0, 3 * (1 / 3 : ℝ) / θ 0 ^ 2] = -3 ∧
        decelerationParam θ 0 ≠ qTildeLambda 1 ![0, 0, 0, 3 * (1 / 3 : ℝ) / θ 0 ^ 2]) := by
  refine ⟨?_, ?_⟩
  · intro β Λ ρ θ σ t hθd hθ x4
    rw [decelerationParam_apply, hθd.deriv]
    simp only [x4, qTildeLambda_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    constructor <;> · field_simp; ring
  · refine ⟨fun _ ↦ 1, ?_, rfl, ?_, ?_, ?_⟩
    · convert hasDerivAt_const (0 : ℝ) (1 : ℝ) using 1; ring
    · rw [decelerationParam_apply, (hasDerivAt_const (0 : ℝ) (1 : ℝ)).deriv]; norm_num
    · simp only [qTildeLambda_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      norm_num
    · rw [decelerationParam_apply, (hasDerivAt_const (0 : ℝ) (1 : ℝ)).deriv]
      simp only [qTildeLambda_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      norm_num

/-- Erratum for `main.tex` line 611: the literal printed `A'` equation writes `-2 Ω_Λ` inside
`-(β / 6)(2 A (5 + 9 Σ(1 + 4Σ) - Ω_m - 2 Ω_Λ) + Σ Ω_m)`, whereas `IsLambdaModifiedSzekeresAt`
yields `+2 Ω_Λ` (`szekeresGUPLambdaField β x 2`). Their difference is `(4 / 3) β A Ω_Λ`, which is
nonzero whenever `β ≠ 0`, `A ≠ 0`, and `Ω_Λ ≠ 0`, and at `(0, 0, 1, 1)` for `β = 1` gives `-10 / 3`
against the literal `-2` (alongside an exact trajectory witness solving
`IsLambdaModifiedSzekeresAt`). -/
theorem lambdaA_sign_erratum :
    (∀ (β : ℝ) (x : Fin 4 → ℝ),
      let paperA' : ℝ :=
        (2 * x 2 * (9 * x 1 * (4 * x 1 - 1) + x 0 - 1 - 2 * x 3) - x 1 * x 0) / 6 -
          β * (2 * x 2 * (5 + 9 * x 1 * (1 + 4 * x 1) - x 0 - 2 * x 3) + x 1 * x 0) / 6
      (β ≠ 0 → x 2 ≠ 0 → x 3 ≠ 0 → paperA' ≠ szekeresGUPLambdaField β x 2)) ∧
    (∃ (Λ : ℝ) (ρ Z θ σ ℰ : ℝ → ℝ),
      IsLambdaModifiedSzekeresAt 1 Λ ρ Z θ σ ℰ 0 ∧
      θ 0 = 1 ∧ ℰ 0 = 1 ∧ Λ = 1 / 3 ∧
      let x0 : Fin 4 → ℝ :=
        ![3 * ρ 0 / θ 0 ^ 2, σ 0 / θ 0, ℰ 0 / θ 0 ^ 2, 3 * Λ / θ 0 ^ 2]
      let paperA' : ℝ :=
        (2 * x0 2 * (9 * x0 1 * (4 * x0 1 - 1) + x0 0 - 1 - 2 * x0 3) - x0 1 * x0 0) / 6 -
          (1 : ℝ) *
            (2 * x0 2 * (5 + 9 * x0 1 * (1 + 4 * x0 1) - x0 0 - 2 * x0 3) + x0 1 * x0 0) / 6
      HasDerivAt (fun r ↦ ℰ r / θ r ^ 2) (θ 0 * szekeresGUPLambdaField 1 x0 2) 0 ∧
      szekeresGUPLambdaField 1 x0 2 = -10 / 3 ∧
      paperA' = -2 ∧
      ¬ HasDerivAt (fun r ↦ ℰ r / θ r ^ 2) (θ 0 * paperA') 0) := by
  refine ⟨?_, ?_⟩
  · intro β x paperA' hβ hx2 hx3 hEq
    have hdiff : szekeresGUPLambdaField β x 2 - paperA' = -(4 / 3 * β * x 2 * x 3) := by
      simp only [paperA', szekeresGUPLambdaField_two]
      ring
    have hzero : 4 / 3 * β * x 2 * x 3 = 0 := by linarith
    simp [hβ, hx2, hx3] at hzero
  · let Λ : ℝ := 1 / 3
    let ρ : ℝ → ℝ := fun _ ↦ 0
    let Z : ℝ → ℝ := fun _ ↦ 0
    let θ : ℝ → ℝ := fun t ↦ 1 + (2 / 3 : ℝ) * t
    let σ : ℝ → ℝ := fun t ↦ -3 * t
    let ℰ : ℝ → ℝ := fun t ↦ 1 - 2 * t
    have hθd : HasDerivAt θ (2 / 3 : ℝ) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 / 3 : ℝ)) using 1
      · funext t; simp [θ]
      · norm_num
    have hσd : HasDerivAt σ (-3 : ℝ) 0 := by
      convert (hasDerivAt_id (0 : ℝ)).const_mul (-3 : ℝ) using 1
      · funext t; simp [σ]
      · norm_num
    have hℰd : HasDerivAt ℰ (-2 : ℝ) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)) using 1
      · funext t; simp [ℰ]
      · norm_num
    have hsys : IsLambdaModifiedSzekeresAt 1 Λ ρ Z θ σ ℰ 0 := by
      refine isLambdaModifiedSzekeresAt_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [ρ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [Z] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · convert hθd using 1; simp [Λ, ρ, θ, σ]; ring
      · convert hσd using 1; simp [θ, σ, ℰ]; ring
      · convert hℰd using 1; simp [ρ, θ, σ, ℰ]; ring
    have hdA := hasDerivAt_dimlessLambda_in_t hsys (by norm_num [θ])
    have hdA2 := (hasDerivAt_pi.mp hdA) 2
    have htrue : HasDerivAt (fun r ↦ ℰ r / θ r ^ 2)
        (θ 0 * szekeresGUPLambdaField 1
          ![3 * ρ 0 / θ 0 ^ 2, σ 0 / θ 0, ℰ 0 / θ 0 ^ 2, 3 * Λ / θ 0 ^ 2] 2) 0 := by
      simpa [Pi.smul_apply, smul_eq_mul] using hdA2
    refine ⟨Λ, ρ, Z, θ, σ, ℰ, hsys, by simp [θ], by simp [ℰ], rfl, ?_⟩
    intro x0 paperA'
    have hx0 : x0 = ![0, 0, 1, 1] := by
      ext i; fin_cases i <;> simp [x0, Λ, ρ, θ, σ, ℰ]
    have hsval : szekeresGUPLambdaField 1 x0 2 = -10 / 3 := by
      rw [hx0, szekeresGUPLambdaField_two]; norm_num
    have hpval : paperA' = -2 := by
      dsimp [paperA']; rw [hx0]; norm_num
    refine ⟨htrue, hsval, hpval, fun hfalse ↦ ?_⟩
    have heq := htrue.unique hfalse
    change θ 0 * szekeresGUPLambdaField 1 x0 2 = θ 0 * paperA' at heq
    rw [hsval, hpval] at heq
    simp only [θ, mul_zero, add_zero] at heq
    norm_num at heq

/-- Non-vacuity witness for `IsLambdaModifiedSzekeresAt`: for any `β` with `1 + β ≠ 0`, setting
`Λ = (1 - β) / (3 * (1 + β))` and `θ = 1` gives an exact global de Sitter solution sitting at
`PLambdaExact β`. -/
theorem exists_isLambdaModifiedSzekeresAt_deSitter {β : ℝ} (hβ : 1 + β ≠ 0) :
    ∃ (Λ : ℝ) (ρ Z θ σ ℰ : ℝ → ℝ),
      (∀ t : ℝ, IsLambdaModifiedSzekeresAt β Λ ρ Z θ σ ℰ t ∧ 0 < θ t ∧
        ![3 * ρ t / θ t ^ 2, σ t / θ t, ℰ t / θ t ^ 2, 3 * Λ / θ t ^ 2] =
          PLambdaExact β) := by
  let Λ : ℝ := (1 - β) / (3 * (1 + β))
  refine ⟨Λ, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun t ↦ ?_⟩
  refine ⟨isLambdaModifiedSzekeresAt_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, by norm_num, ?_⟩
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · convert hasDerivAt_const t (1 : ℝ) using 1; simp only [Λ]; field_simp; ring
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simp only [PLambdaExact_apply, Λ]
    ext i; fin_cases i <;> simp
    field_simp

/-! ### Stationary point `PLambda` and `PLambdaExact` -/

/-- Evaluating `szekeresGUPLambdaField β` at `PLambda β = (0, 0, 0, 1 - 2β)` yields an `O(β^2)`
residual `![0, 0, 0, 4 β^2 (1 - 2β) / 3]`. -/
theorem szekeresGUPLambdaField_PLambda (β : ℝ) :
    szekeresGUPLambdaField β (PLambda β) = ![0, 0, 0, 4 * β ^ 2 * (1 - 2 * β) / 3] := by
  rw [funext_iff]
  refine forall_fin_four ?_ ?_ ?_ ?_
  · simp [PLambda_apply]
  · simp [PLambda_apply]
  · simp [PLambda_apply]
  · simp only [szekeresGUPLambdaField_three, PLambda_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    ring

/-- Sup-norm bound on the residual at `PLambda β`: for `|β| ≤ 1`,
`‖szekeresGUPLambdaField β (PLambda β)‖ ≤ 4 * β ^ 2`. -/
theorem norm_szekeresGUPLambdaField_PLambda_le {β : ℝ} (hβ : |β| ≤ 1) :
    ‖szekeresGUPLambdaField β (PLambda β)‖ ≤ 4 * β ^ 2 := by
  rw [szekeresGUPLambdaField_PLambda, pi_norm_le_iff_of_nonneg (by positivity)]
  refine forall_fin_four ?_ ?_ ?_ ?_
  · simp only [Matrix.cons_val_zero, norm_zero]; positivity
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, norm_zero]; positivity
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_zero]; positivity
  · simp only [Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs]
    have h12 : |1 - 2 * β| ≤ 3 := by
      have hlo : -1 ≤ β := (abs_le.mp hβ).1
      have hhi : β ≤ 1 := (abs_le.mp hβ).2
      rw [abs_le]
      constructor <;> linarith
    have hmul : |4 * β ^ 2 * (1 - 2 * β) / 3| = (4 / 3 : ℝ) * β ^ 2 * |1 - 2 * β| := by
      rw [show (4 * β ^ 2 * (1 - 2 * β) / 3 : ℝ) = ((4 / 3 : ℝ) * β ^ 2) * (1 - 2 * β) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
    rw [hmul]
    nlinarith [sq_nonneg β]

/-- For `β ≠ -1`, `PLambdaExact β = (0, 0, 0, (1 - β) / (1 + β))` is an exact stationary point
of `szekeresGUPLambdaField β`. -/
theorem szekeresGUPLambdaField_PLambdaExact {β : ℝ} (hβ : 1 + β ≠ 0) :
    szekeresGUPLambdaField β (PLambdaExact β) = 0 := by
  rw [funext_iff]
  refine forall_fin_four ?_ ?_ ?_ ?_
  · simp [PLambdaExact_apply]
  · simp [PLambdaExact_apply]
  · simp [PLambdaExact_apply]
  · simp only [szekeresGUPLambdaField_three, PLambdaExact_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      Pi.zero_apply]
    field_simp
    ring

/-- Deceleration parameter at `PLambda β`: `q̃_Λ(P_Λ) = -1 + 2β^2`. -/
theorem qTildeLambda_PLambda (β : ℝ) :
    qTildeLambda β (PLambda β) = -1 + 2 * β ^ 2 := by
  simp only [qTildeLambda_apply, PLambda_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Deceleration parameter at `PLambdaExact β`: `q̃_Λ(P_Λ^{exact}) = -1` for `β ≠ -1`. -/
theorem qTildeLambda_PLambdaExact {β : ℝ} (hβ : 1 + β ≠ 0) :
    qTildeLambda β (PLambdaExact β) = -1 := by
  simp only [qTildeLambda_apply, PLambdaExact_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  field_simp
  ring

/-- Spatial curvature parameter at `PLambda β`: `Ω_R(P_Λ) = -2β` (repairing `main.tex` line 625,
which writes `2β`). -/
theorem omegaRLambda_PLambda (β : ℝ) :
    omegaRLambda (PLambda β) = -2 * β := by
  simp only [omegaRLambda_apply, PLambda_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Spatial curvature parameter at `PLambdaExact β`: `Ω_R(P_Λ^{exact}) = -2β / (1 + β)`. -/
theorem omegaRLambda_PLambdaExact {β : ℝ} (hβ : 1 + β ≠ 0) :
    omegaRLambda (PLambdaExact β) = -2 * β / (1 + β) := by
  simp only [omegaRLambda_apply, PLambdaExact_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  field_simp
  ring

/-- Erratum for `main.tex` line 625: `omegaRLambda (PLambda 1) = -2 ≠ 2 * 1` (and for every
`β ≠ 0`, `omegaRLambda (PLambda β) ≠ 2 * β`), refuting the printed claim `Ω_R = 2β`. -/
theorem omegaRLambda_PLambda_erratum :
    omegaRLambda (PLambda 1) = -2 ∧ omegaRLambda (PLambda 1) ≠ 2 * 1 ∧
      ∀ {β : ℝ}, β ≠ 0 → omegaRLambda (PLambda β) ≠ 2 * β := by
  refine ⟨by norm_num [omegaRLambda_PLambda], by norm_num [omegaRLambda_PLambda], ?_⟩
  intro β hβ h
  rw [omegaRLambda_PLambda] at h
  exact hβ (by linarith)

/-- Sign clarification for `main.tex` line 576 ("negative Λ"): under the sign convention
`(582)-(589)` (`Ω_Λ = 3 Λ / θ^2`), the de Sitter stationary points `PLambda β` (for `|β| < 1/2`)
and `PLambdaExact β` (for `|β| < 1`) satisfy `0 < Ω_Λ`, forcing `0 < Λ` whenever `θ ≠ 0`. -/
theorem deSitter_requires_positive_omegaLambda :
    (∀ {β : ℝ}, |β| < 1 / 2 → 0 < PLambda β 3) ∧
    (∀ {β : ℝ}, |β| < 1 → 0 < PLambdaExact β 3) ∧
    (∀ {β Λ θ : ℝ}, |β| < 1 / 2 → θ ≠ 0 → 3 * Λ / θ ^ 2 = PLambda β 3 → 0 < Λ) ∧
    (∀ {β Λ θ : ℝ}, |β| < 1 → θ ≠ 0 → 3 * Λ / θ ^ 2 = PLambdaExact β 3 → 0 < Λ) := by
  have hP : ∀ {β : ℝ}, |β| < 1 / 2 → 0 < PLambda β 3 := by
    intro β hβ
    have hhi : β < 1 / 2 := (abs_lt.mp hβ).2
    simp only [PLambda_apply, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    linarith
  have hPE : ∀ {β : ℝ}, |β| < 1 → 0 < PLambdaExact β 3 := by
    intro β hβ
    have hlo : -1 < β := (abs_lt.mp hβ).1
    have hhi : β < 1 := (abs_lt.mp hβ).2
    simp only [PLambdaExact_apply, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    exact div_pos (by linarith) (by linarith)
  refine ⟨hP, hPE, ?_, ?_⟩
  · intro β Λ θ hβ hθ hEq
    have hpos : 0 < PLambda β 3 := hP hβ
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ
    rw [← hEq] at hpos
    have hnum : 0 < 3 * Λ := (div_pos_iff_of_pos_right hθ2).mp hpos
    linarith
  · intro β Λ θ hβ hθ hEq
    have hpos : 0 < PLambdaExact β 3 := hPE hβ
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ
    rw [← hEq] at hpos
    have hnum : 0 < 3 * Λ := (div_pos_iff_of_pos_right hθ2).mp hpos
    linarith

/-! ### 4D Jacobian, characteristic polynomial, and de Sitter attractor stability -/

/-- `szekeresGUPLambdaField β` is Fréchet differentiable everywhere on `Fin 4 → ℝ` with
derivative given by `(szekeresGUPLambdaJacobian β x).toLin'`. -/
theorem szekeresGUPLambdaField_hasFDerivAt (β : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (szekeresGUPLambdaField β)
      (szekeresGUPLambdaJacobian β x).toLin'.toContinuousLinearMap x := by
  let c : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun j ↦ ContinuousLinearMap.proj j
  let hc : ∀ j, HasFDerivAt (fun y : Fin 4 → ℝ ↦ y j) (c j) x := fun j ↦ (c j).hasFDerivAt
  let hc1sq := (hc 1).pow 2
  let h00 := (((hc1sq.const_mul 36).add (hc 0)).sub_const 1).sub ((hc 3).const_mul 2)
  let h01 := (((hc 0).sub ((hc 3).const_mul 2)).sub_const 5).sub (hc1sq.const_mul 36)
  let h1a := (((hc 0).sub_const 2).add (((hc 1).const_mul 6).mul
    (((hc 1).const_mul 6).const_add 1))).sub ((hc 3).const_mul 2)
  let h1b := (((hc 0).sub ((hc 3).const_mul 2)).sub_const 2).sub (hc1sq.const_mul 36)
  let h2a := (((((hc 1).const_mul 9).mul (((hc 1).const_mul 4).sub_const 1)).add
    (hc 0)).sub_const 1).sub ((hc 3).const_mul 2)
  let h2b := (((((hc 1).const_mul 9).mul (((hc 1).const_mul 4).const_add 1)).const_add 5).sub
    (hc 0)).add ((hc 3).const_mul 2)
  let h3a := (((hc1sq.const_mul 36).const_add 2).add (hc 0)).sub ((hc 3).const_mul 2)
  let h3b := ((hc 0).sub (((hc 3).const_add 1).const_mul 2)).sub (hc1sq.const_mul 36)
  have hpi : HasFDerivAt (fun y i ↦ szekeresGUPLambdaField β y i)
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.proj i ∘L
          (szekeresGUPLambdaJacobian β x).toLin'.toContinuousLinearMap) x := by
    refine hasFDerivAt_pi.mpr (forall_fin_four ?_ ?_ ?_ ?_)
    · convert ((((hc 0).mul h00).const_mul (1 / 3 : ℝ)).add
          ((((hc 0).const_mul β).mul h01).const_mul (1 / 3 : ℝ))) using 1
      · funext y
        simp only [szekeresGUPLambdaField_zero, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring
      · ext v
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
          szekeresGUPLambdaJacobian_apply, c]
        ring
    · convert ((((((hc 1).mul h1a).const_mul (1 / 6 : ℝ)).sub (hc 2))).add
          (((((hc 1).mul h1b).sub ((hc 2).const_mul 12)).const_mul (β / 6)))) using 1
      · funext y
        simp only [szekeresGUPLambdaField_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring
      · ext v
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
          Pi.mul_apply, szekeresGUPLambdaJacobian_apply, c]
        ring
    · convert (((((((hc 2).const_mul 2).mul h2a).sub
          ((hc 1).mul (hc 0))).const_mul (1 / 6 : ℝ))).sub
          (((((hc 2).const_mul 2).mul h2b).add ((hc 1).mul (hc 0))).const_mul (β / 6))) using 1
      · funext y
        simp only [szekeresGUPLambdaField_two, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring
      · ext v
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
          Pi.mul_apply, szekeresGUPLambdaJacobian_apply, c]
        ring
    · convert ((((hc 3).mul h3a).const_mul (1 / 3 : ℝ)).add
          ((((hc 3).const_mul β).mul h3b).const_mul (1 / 3 : ℝ))) using 1
      · funext y
        simp only [szekeresGUPLambdaField_three, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring
      · ext v
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
          szekeresGUPLambdaJacobian_apply, c]
        ring
  convert hpi using 1
  ext v i
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- The Fréchet derivative `fderiv` of `szekeresGUPLambdaField β` at `x` equals
`(szekeresGUPLambdaJacobian β x).toLin'.toContinuousLinearMap`. -/
@[simp]
theorem fderiv_szekeresGUPLambdaField (β : ℝ) (x : Fin 4 → ℝ) :
    fderiv ℝ (szekeresGUPLambdaField β) x =
      (szekeresGUPLambdaJacobian β x).toLin'.toContinuousLinearMap :=
  (szekeresGUPLambdaField_hasFDerivAt β x).fderiv

/-- Explicit entries of `szekeresGUPLambdaJacobian β ![0, 0, 0, L]`: block-triangular with
zeros everywhere off the diagonal except `(1, 2)` and `(3, 0)`. -/
theorem szekeresGUPLambdaJacobian_at_deSitter_apply (β L : ℝ) :
    let J := szekeresGUPLambdaJacobian β ![0, 0, 0, L]
    J 0 0 = (-1 - 5 * β - 2 * (1 + β) * L) / 3 ∧
      J 1 1 = -(1 + β) * (1 + L) / 3 ∧
      J 1 2 = -(1 + 2 * β) ∧
      J 2 2 = (-1 - 5 * β - 2 * (1 + β) * L) / 3 ∧
      J 3 0 = (1 + β) * L / 3 ∧
      J 3 3 = (2 - 2 * β - 4 * (1 + β) * L) / 3 ∧
      J 0 1 = 0 ∧ J 0 2 = 0 ∧ J 0 3 = 0 ∧ J 1 0 = 0 ∧ J 1 3 = 0 ∧
      J 2 0 = 0 ∧ J 2 1 = 0 ∧ J 2 3 = 0 ∧ J 3 1 = 0 ∧ J 3 2 = 0 := by
  simp only [szekeresGUPLambdaJacobian_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | trivial | ring

/-- Characteristic polynomial of any `4×4` matrix sharing the de Sitter block-triangular sparsity
pattern (`0` away from diagonal except `(1, 2)` and `(3, 0)`): swapping indices `0` and `3`
makes it upper-triangular. -/
theorem charpoly_deSitter_block (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h03 : M 0 3 = 0)
    (h13 : M 1 3 = 0) (h21 : M 2 1 = 0) (h23 : M 2 3 = 0) :
    Matrix.charpoly M =
      (Polynomial.X - Polynomial.C (M 0 0)) *
        (Polynomial.X - Polynomial.C (M 1 1)) *
        (Polynomial.X - Polynomial.C (M 2 2)) *
        (Polynomial.X - Polynomial.C (M 3 3)) := by
  let e : Fin 4 ≃ Fin 4 := Equiv.swap 0 3
  have he1 : e 1 = 1 := by decide
  have he2 : e 2 = 2 := by decide
  have hU : (Matrix.reindex e e M).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.reindex_apply, e, Equiv.swap_apply_def]
  have hre : Matrix.charpoly (Matrix.reindex e e M) = Matrix.charpoly M :=
    Matrix.charpoly_reindex e M
  rw [← hre, Matrix.charpoly_of_isUpperTriangular _ hU, Fin.prod_univ_four]
  simp only [Matrix.reindex_apply]
  change (Polynomial.X - Polynomial.C (M (e 0) (e 0))) *
      (Polynomial.X - Polynomial.C (M (e 1) (e 1))) *
      (Polynomial.X - Polynomial.C (M (e 2) (e 2))) *
      (Polynomial.X - Polynomial.C (M (e 3) (e 3))) = _
  rw [he1, he2]
  simp only [e, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- Characteristic polynomial of `szekeresGUPLambdaJacobian β (PLambdaExact β)` for `β ≠ -1`:
`(X - C (-(1 + β)))^2 * (X - C (-2/3)) * (X - C (-2(1 - β)/3))`. -/
theorem charpoly_szekeresGUPLambdaJacobian_PLambdaExact {β : ℝ} (hβ : 1 + β ≠ 0) :
    Matrix.charpoly (szekeresGUPLambdaJacobian β (PLambdaExact β)) =
      (Polynomial.X - Polynomial.C (-(1 + β))) ^ 2 *
        (Polynomial.X - Polynomial.C (-2 / 3)) *
        (Polynomial.X - Polynomial.C (-2 * (1 - β) / 3)) := by
  rw [PLambdaExact_apply]
  obtain ⟨hd0, hd1, _, hd2, _, hd3, h01, h02, h03, _, h13, _, h21, h23, _, _⟩ :=
    szekeresGUPLambdaJacobian_at_deSitter_apply β ((1 - β) / (1 + β))
  rw [charpoly_deSitter_block _ h01 h02 h03 h13 h21 h23, hd0, hd1, hd2, hd3]
  have e0 : (-1 - 5 * β - 2 * (1 + β) * ((1 - β) / (1 + β))) / 3 = -(1 + β) := by
    field_simp; ring
  have e1 : -(1 + β) * (1 + (1 - β) / (1 + β)) / 3 = -2 / 3 := by
    field_simp; ring
  have e3 : (2 - 2 * β - 4 * (1 + β) * ((1 - β) / (1 + β))) / 3 = -2 * (1 - β) / 3 := by
    field_simp; ring
  rw [e0, e1, e3]
  ring

/-- Characteristic polynomial of `szekeresGUPLambdaJacobian β (PLambda β)`:
`(X - C (-(1 + β) + 4/3 * β^2))^2 * (X - C (-2(1 - β^2)/3)) *`
`(X - C (-2(1 - β)/3 + 8/3 * β^2))`. -/
theorem charpoly_szekeresGUPLambdaJacobian_PLambda (β : ℝ) :
    Matrix.charpoly (szekeresGUPLambdaJacobian β (PLambda β)) =
      (Polynomial.X - Polynomial.C (-(1 + β) + 4 / 3 * β ^ 2)) ^ 2 *
        (Polynomial.X - Polynomial.C (-2 * (1 - β ^ 2) / 3)) *
        (Polynomial.X - Polynomial.C (-2 * (1 - β) / 3 + 8 / 3 * β ^ 2)) := by
  rw [PLambda_apply]
  obtain ⟨hd0, hd1, _, hd2, _, hd3, h01, h02, h03, _, h13, _, h21, h23, _, _⟩ :=
    szekeresGUPLambdaJacobian_at_deSitter_apply β (1 - 2 * β)
  rw [charpoly_deSitter_block _ h01 h02 h03 h13 h21 h23, hd0, hd1, hd2, hd3]
  have e0 : (-1 - 5 * β - 2 * (1 + β) * (1 - 2 * β)) / 3 = -(1 + β) + 4 / 3 * β ^ 2 := by ring
  have e1 : -(1 + β) * (1 + (1 - 2 * β)) / 3 = -2 * (1 - β ^ 2) / 3 := by ring
  have e3 : (2 - 2 * β - 4 * (1 + β) * (1 - 2 * β)) / 3 =
      -2 * (1 - β) / 3 + 8 / 3 * β ^ 2 := by ring
  rw [e0, e1, e3]
  ring

/-- Exact eigenvalue classification at `PLambdaExact β` (`β ≠ -1`) for
`fderiv ℝ (szekeresGUPLambdaField β) (PLambdaExact β)` (and
`(szekeresGUPLambdaJacobian β (PLambdaExact β)).toLin'`). -/
theorem hasEigenvalue_PLambdaExact_iff {β : ℝ} (hβ : 1 + β ≠ 0) (μ : ℝ) :
    Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPLambdaField β) (PLambdaExact β) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
        μ ↔
      μ = -(1 + β) ∨ μ = -2 / 3 ∨ μ = -2 * (1 - β) / 3 := by
  rw [fderiv_szekeresGUPLambdaField, LinearMap.coe_toContinuousLinearMap,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    charpoly_szekeresGUPLambdaJacobian_PLambdaExact hβ]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
    sq_eq_zero_iff, sub_eq_zero]
  tauto

/-- Exact eigenvalue classification at `PLambda β`. -/
theorem hasEigenvalue_PLambda_iff (β μ : ℝ) :
    Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPLambdaField β) (PLambda β) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) μ ↔
      μ = -(1 + β) + 4 / 3 * β ^ 2 ∨
        μ = -2 * (1 - β ^ 2) / 3 ∨
        μ = -2 * (1 - β) / 3 + 8 / 3 * β ^ 2 := by
  rw [fderiv_szekeresGUPLambdaField, LinearMap.coe_toContinuousLinearMap,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    charpoly_szekeresGUPLambdaJacobian_PLambda β]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
    sq_eq_zero_iff, sub_eq_zero]
  tauto

/-- De Sitter attractor stability at `PLambdaExact β`: for all `|β| < 1` (in particular for
`|β| < 1 / 4`), all eigenvalues of `fderiv ℝ (szekeresGUPLambdaField β) (PLambdaExact β)` are
strictly negative, and all three distinct eigenvalue expressions are realized. -/
theorem eigenvalues_PLambdaExact_lt_zero {β : ℝ} (hβ : |β| < 1) :
    (∀ μ : ℝ, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPLambdaField β) (PLambdaExact β) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) μ →
      μ < 0) ∧
    (∀ μ ∈ ({-(1 + β), -2 / 3, -2 * (1 - β) / 3} : Set ℝ),
      Module.End.HasEigenvalue
        (fderiv ℝ (szekeresGUPLambdaField β) (PLambdaExact β) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
        μ ∧ μ < 0) := by
  have hlo : -1 < β := (abs_lt.mp hβ).1
  have hhi : β < 1 := (abs_lt.mp hβ).2
  have h1β : 1 + β ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · intro μ hμ
    rcases (hasEigenvalue_PLambdaExact_iff h1β μ).mp hμ with rfl | rfl | rfl <;> linarith
  · intro μ hμ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    rcases hμ with rfl | rfl | rfl
    · exact ⟨(hasEigenvalue_PLambdaExact_iff h1β _).mpr (Or.inl rfl), by linarith⟩
    · exact ⟨(hasEigenvalue_PLambdaExact_iff h1β _).mpr (Or.inr (Or.inl rfl)), by norm_num⟩
    · exact ⟨(hasEigenvalue_PLambdaExact_iff h1β _).mpr (Or.inr (Or.inr rfl)), by linarith⟩

/-- De Sitter attractor stability at the perturbative point `PLambda β`: for all `|β| < 1 / 4`,
every eigenvalue of `fderiv ℝ (szekeresGUPLambdaField β) (PLambda β)` (equivalently
`(szekeresGUPLambdaJacobian β (PLambda β)).toLin'`) is strictly negative. -/
theorem eigenvalues_PLambda_lt_zero {β : ℝ} (hβ : |β| < 1 / 4) :
    ∀ μ : ℝ, Module.End.HasEigenvalue
      (fderiv ℝ (szekeresGUPLambdaField β) (PLambda β) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) μ →
      μ < 0 := by
  have hlo : -(1 / 4 : ℝ) < β := (abs_lt.mp hβ).1
  have hhi : β < 1 / 4 := (abs_lt.mp hβ).2
  have hsq : β ^ 2 < 1 / 16 := by nlinarith
  intro μ hμ
  rcases (hasEigenvalue_PLambda_iff β μ).mp hμ with rfl | rfl | rfl <;> nlinarith

/-- Eigenvalue characterization directly for the Jacobian linear endomorphism
`(szekeresGUPLambdaJacobian β (PLambdaExact β)).toLin'`. -/
theorem hasEigenvalue_jacobian_PLambdaExact_iff {β : ℝ} (hβ : 1 + β ≠ 0) (μ : ℝ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' (szekeresGUPLambdaJacobian β (PLambdaExact β))) μ ↔
      μ = -(1 + β) ∨ μ = -2 / 3 ∨ μ = -2 * (1 - β) / 3 := by
  have heq : Matrix.toLin' (szekeresGUPLambdaJacobian β (PLambdaExact β)) =
      (fderiv ℝ (szekeresGUPLambdaField β) (PLambdaExact β) :
        (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
    rw [fderiv_szekeresGUPLambdaField, LinearMap.coe_toContinuousLinearMap]
  rw [heq]
  exact hasEigenvalue_PLambdaExact_iff hβ μ

/-- Eigenvalue characterization directly for the Jacobian linear endomorphism
`(szekeresGUPLambdaJacobian β (PLambda β)).toLin'`. -/
theorem hasEigenvalue_jacobian_PLambda_iff (β μ : ℝ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' (szekeresGUPLambdaJacobian β (PLambda β))) μ ↔
      μ = -(1 + β) + 4 / 3 * β ^ 2 ∨
        μ = -2 * (1 - β ^ 2) / 3 ∨
        μ = -2 * (1 - β) / 3 + 8 / 3 * β ^ 2 := by
  have heq : Matrix.toLin' (szekeresGUPLambdaJacobian β (PLambda β)) =
      (fderiv ℝ (szekeresGUPLambdaField β) (PLambda β) :
        (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
    rw [fderiv_szekeresGUPLambdaField, LinearMap.coe_toContinuousLinearMap]
  rw [heq]
  exact hasEigenvalue_PLambda_iff β μ

private def coupledExp (α γ u₀ w₀ s : ℝ) : ℝ :=
  if α = γ then (u₀ + w₀ * s) * Real.exp (γ * s)
  else u₀ * Real.exp (γ * s) + (w₀ / (α - γ)) * (Real.exp (α * s) - Real.exp (γ * s))

private lemma coupledExp_apply (α γ u₀ w₀ s : ℝ) :
    coupledExp α γ u₀ w₀ s =
      if α = γ then (u₀ + w₀ * s) * Real.exp (γ * s)
      else u₀ * Real.exp (γ * s) + (w₀ / (α - γ)) * (Real.exp (α * s) - Real.exp (γ * s)) :=
  rfl

private lemma coupledExp_zero (α γ u₀ w₀ : ℝ) : coupledExp α γ u₀ w₀ 0 = u₀ := by
  rw [coupledExp_apply]; split_ifs <;> simp

private lemma hasDerivAt_exp_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (Real.exp (r * t) * r) t := by
  simpa using ((hasDerivAt_id t).const_mul r).exp

private lemma hasDerivAt_coupledExp (α γ u₀ w₀ t : ℝ) :
    HasDerivAt (coupledExp α γ u₀ w₀)
      (γ * coupledExp α γ u₀ w₀ t + w₀ * Real.exp (α * t)) t := by
  by_cases h : α = γ
  · subst h
    have hl : HasDerivAt (fun s : ℝ ↦ u₀ + w₀ * s) w₀ t := by
      simpa using ((hasDerivAt_id t).const_mul w₀).const_add u₀
    refine ((hl.mul (hasDerivAt_exp_mul α t)).congr_of_eventuallyEq (.of_forall fun s ↦ ?_))
      |>.congr_deriv ?_
    · simp [coupledExp_apply]
    · simp only [coupledExp_apply, ↓reduceIte]; ring
  · have hd := ((hasDerivAt_exp_mul γ t).const_mul u₀).add
      (((hasDerivAt_exp_mul α t).sub (hasDerivAt_exp_mul γ t)).const_mul (w₀ / (α - γ)))
    refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [coupledExp_apply, h]
    · have hne : α - γ ≠ 0 := sub_ne_zero.mpr h
      simp only [coupledExp_apply, h, ↓reduceIte]; field_simp; ring

private lemma tendsto_exp_mul_atTop_nhds_zero {r : ℝ} (hr : r < 0) :
    Filter.Tendsto (fun s : ℝ ↦ Real.exp (r * s)) Filter.atTop (nhds 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
    (Filter.tendsto_id.const_mul_atTop (neg_pos.mpr hr))
  exact h0.congr fun s ↦ by simp only [Function.comp_apply, id_eq, pow_zero, one_mul, neg_mul,
    neg_neg]

private lemma tendsto_mul_exp_mul_atTop_nhds_zero {r : ℝ} (hr : r < 0) :
    Filter.Tendsto (fun s : ℝ ↦ s * Real.exp (r * s)) Filter.atTop (nhds 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Filter.tendsto_id.const_mul_atTop (neg_pos.mpr hr))).const_mul (-r)⁻¹
  rw [mul_zero] at h1
  refine h1.congr fun s ↦ ?_
  simp only [Function.comp_apply, id_eq, pow_one, neg_mul, neg_neg]
  field_simp [hr.ne]

private lemma tendsto_coupledExp_zero {α γ : ℝ} (hα : α < 0) (hγ : γ < 0) (u₀ w₀ : ℝ) :
    Filter.Tendsto (coupledExp α γ u₀ w₀) Filter.atTop (nhds 0) := by
  by_cases h : α = γ
  · have heq : coupledExp α γ u₀ w₀ =
        fun s ↦ u₀ * Real.exp (γ * s) + w₀ * (s * Real.exp (γ * s)) := by
      funext s; rw [coupledExp_apply]; simp only [h, ↓reduceIte]; ring
    rw [heq]
    simpa using ((tendsto_exp_mul_atTop_nhds_zero hγ).const_mul u₀).add
      ((tendsto_mul_exp_mul_atTop_nhds_zero hγ).const_mul w₀)
  · have heq : coupledExp α γ u₀ w₀ = fun s ↦
        u₀ * Real.exp (γ * s) + (w₀ / (α - γ)) * (Real.exp (α * s) - Real.exp (γ * s)) := by
      funext s; rw [coupledExp_apply]; simp only [h, ↓reduceIte]
    rw [heq]
    simpa using ((tendsto_exp_mul_atTop_nhds_zero hγ).const_mul u₀).add
      (((tendsto_exp_mul_atTop_nhds_zero hα).sub
        (tendsto_exp_mul_atTop_nhds_zero hγ)).const_mul (w₀ / (α - γ)))

/-- Full global asymptotic stability at `PLambdaExact β`: for every `|β| < 1`, the linear flow
generated by `fderiv ℝ (szekeresGUPLambdaField β) (PLambdaExact β)` contracts every vector in
`Fin 4 → ℝ` to `0` as `t → ∞`, i.e., its stable subspace is `⊤`. -/
theorem stableSubspace_PLambdaExact_eq_top {β : ℝ} (hβ : |β| < 1) :
    (fderiv ℝ (szekeresGUPLambdaField β) (PLambdaExact β)).stableSubspace = ⊤ := by
  have hlo : -1 < β := (abs_lt.mp hβ).1
  have hhi : β < 1 := (abs_lt.mp hβ).2
  have h1β : 1 + β ≠ 0 := by linarith
  let a : ℝ := -(1 + β)
  let b : ℝ := -2 / 3
  let d : ℝ := -2 * (1 - β) / 3
  let c12 : ℝ := -(1 + 2 * β)
  let c30 : ℝ := (1 - β) / 3
  have ha : a < 0 := by dsimp [a]; linarith
  have hb : b < 0 := by dsimp [b]; norm_num
  have hd : d < 0 := by dsimp [d]; linarith
  obtain ⟨hd0, hd1, hc12, hd2, hc30, hd3, h01, h02, h03, h10, h13, h20, h21, h23, h31, h32⟩ :=
    szekeresGUPLambdaJacobian_at_deSitter_apply β ((1 - β) / (1 + β))
  let A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := fderiv ℝ (szekeresGUPLambdaField β) (PLambdaExact β)
  have hA : ∀ (w : Fin 4 → ℝ),
      A w 0 = a * w 0 ∧ A w 1 = b * w 1 + c12 * w 2 ∧
      A w 2 = a * w 2 ∧ A w 3 = c30 * w 0 + d * w 3 := by
    intro w
    dsimp [A]
    rw [fderiv_szekeresGUPLambdaField, PLambdaExact_apply]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
    rw [hd0, hd1, hc12, hd2, hc30, hd3, h01, h02, h03, h10, h13, h20, h21, h23, h31, h32]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · dsimp [a, b, d, c12, c30]; field_simp; ring
  rw [Submodule.eq_top_iff']
  intro v
  rw [ContinuousLinearMap.mem_stableSubspace]
  let z : ℝ → Fin 4 → ℝ := fun s ↦
    ![v 0 * Real.exp (a * s), coupledExp a b (v 1) (c12 * v 2) s,
      v 2 * Real.exp (a * s), coupledExp a d (v 3) (c30 * v 0) s]
  have hz0 : z 0 = v := by ext i; fin_cases i <;> simp [z, coupledExp_zero]
  have hz : ∀ t : ℝ, HasDerivAt z (A (z t)) t := by
    intro t
    refine hasDerivAt_pi.mpr (forall_fin_four ?_ ?_ ?_ ?_)
    · refine ((hasDerivAt_exp_mul a t).const_mul (v 0)).congr_deriv ?_
      rw [(hA (z t)).1]; simp [z]; ring
    · refine (hasDerivAt_coupledExp a b (v 1) (c12 * v 2) t).congr_deriv ?_
      rw [(hA (z t)).2.1]; simp [z]; ring
    · refine ((hasDerivAt_exp_mul a t).const_mul (v 2)).congr_deriv ?_
      rw [(hA (z t)).2.2.1]; simp [z]; ring
    · refine (hasDerivAt_coupledExp a d (v 3) (c30 * v 0) t).congr_deriv ?_
      rw [(hA (z t)).2.2.2]; simp [z]; ring
  have hz_cont : ContinuousOn z (Set.Ici 0) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hz t).differentiableAt.continuousAt).continuousOn
  have hz_lim : Filter.Tendsto z Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    refine forall_fin_four ?_ ?_ ?_ ?_
    · change Filter.Tendsto (fun s ↦ v 0 * Real.exp (a * s)) Filter.atTop (nhds 0)
      simpa using (tendsto_exp_mul_atTop_nhds_zero ha).const_mul (v 0)
    · exact tendsto_coupledExp_zero ha hb (v 1) (c12 * v 2)
    · change Filter.Tendsto (fun s ↦ v 2 * Real.exp (a * s)) Filter.atTop (nhds 0)
      simpa using (tendsto_exp_mul_atTop_nhds_zero ha).const_mul (v 2)
    · exact tendsto_coupledExp_zero ha hd (v 3) (c30 * v 0)
  refine hz_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [← hz0]
  exact ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hz_cont
    (fun s _ ↦ (hz s).hasDerivWithinAt) ht

end Papers.arxiv_2502_11189
