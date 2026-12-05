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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# GUP-Modified Szekeres System and Dimensionless Reduction

Formalization of Section 4 of Andronikos Paliathanasis, *"Szekeres Universes with GUP
corrections"* (`arXiv:2502.11189v1`), covering:

* The modified deceleration parameter `(ms.06)` and the undeformed limit `β f(p) = 0` recovering
  `IsSzekeresSystemAt`.
* The isotropic Milne-like and anisotropic vacuum inflationary regimes, including a formal
  disproof of the literal `β f(p) → -1` de Sitter claim (`main.tex` line 417), where `q̃ = 1`.
* The 3D dimensionless dynamical system reduction `(ms.07) -> (ms.08')-(ms.12)` under the
  Hubble-normalized time change `dτ = θ dt` (`t'(τ) = θ(t(τ))⁻¹`), together with the scaling
  factor `θ(t(τ))^2` arising from the literal printed `dt = θ dτ` (`main.tex` line 450), a
  trajectory-level refutation of literal `(ms.08)`'s `-Ω_m` sign at `P₂(0) = (1, 0, 0)`, and
  concrete non-vacuity trajectory witnesses.

## Main declarations

* `Papers.«arxiv-2502.11189».decelerationParam_eq_of_isModifiedSzekeresSystemAt`
* `Papers.«arxiv-2502.11189».isModifiedSzekeresSystemAt_undeformed_limit`
* `Papers.«arxiv-2502.11189».electricOfExpZ_hasDerivAt_of_ms01_ms02`
* `Papers.«arxiv-2502.11189».decelerationParam_isotropic_vacuum`
* `Papers.«arxiv-2502.11189».decelerationParam_isotropic_vacuum_neg_one_erratum`
* `Papers.«arxiv-2502.11189».decelerationParam_anisotropic_vacuum_lt_zero_iff`
* `Papers.«arxiv-2502.11189».exists_anisotropic_vacuum_accelerating_witness`
* `Papers.«arxiv-2502.11189».dimlessReduction_of_isModifiedSzekeresFullAt`
* `Papers.«arxiv-2502.11189».szekeresGUPFieldPaper_erratum_at_P2`
* `Papers.«arxiv-2502.11189».exists_isModifiedSzekeresFullAt_nontrivial`

## Source correspondence

Corresponds to Section 4 (`\label{sec4}`, lines 372–460) of
`main.tex` (`arXiv:2502.11189v1`), verified under standard Lean
axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_11189

private lemma hasDerivAt_affine (c a t : ℝ) :
    HasDerivAt (fun s ↦ c + a * s) a t := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul a).const_add c

/-! ### Modified deceleration parameter `(ms.06)` and undeformed limit -/

/-- Under `ℰ t = electricOfExpZ (ρ t) (Z t)`, the shear evolution `(ms.05)` agrees algebraically
with `(ms.04)`. -/
theorem sigma_hasDerivAt_expZ_of_isModifiedSzekeresSystemAt
    {β : ℝ} {f ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t)
    (hℰ : ℰ t = electricOfExpZ (ρ t) (Z t)) :
    HasDerivAt σ
      (σ t ^ 2 - 2 / 3 * θ t * σ t -
        (Real.exp (-3 * Z t) - 1) * ρ t / 6 -
        β * f (p t) * ((Real.exp (-3 * Z t) - 1) * ρ t / 3)) t := by
  have hσ := (isModifiedSzekeresSystemAt_iff.mp hsys).2.2.2
  rw [hℰ, electricOfExpZ_apply] at hσ
  convert hσ using 1
  ring

/-- In the undeformed limit `β * f (p t) = 0`, any solution of `IsModifiedSzekeresSystemAt`
satisfying the classical electric Weyl equation solves `IsSzekeresSystemAt`. -/
theorem isModifiedSzekeresSystemAt_undeformed_limit
    {β : ℝ} {f ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t)
    (h0 : β * f (p t) = 0)
    (hℰ : HasDerivAt ℰ (-(3 * ℰ t * σ t + θ t * ℰ t + ρ t * σ t / 2)) t) :
    IsSzekeresSystemAt ρ θ σ ℰ t := by
  obtain ⟨hρ, _, hθ, hσ⟩ := isModifiedSzekeresSystemAt_iff.mp hsys
  refine isSzekeresSystemAt_iff.mpr ⟨?_, ?_, ?_, hℰ⟩
  · convert hρ using 1; rw [h0]; ring
  · convert hθ using 1; rw [h0]; ring
  · convert hσ using 1; rw [mul_assoc (2 : ℝ), h0]; ring

/-- At `β = 0`, `IsModifiedSzekeresFullAt` reduces directly to `IsSzekeresSystemAt`. -/
theorem isSzekeresSystemAt_of_isModifiedSzekeresFullAt_zero
    {ρ Z θ σ ℰ : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresFullAt 0 ρ Z θ σ ℰ t) :
    IsSzekeresSystemAt ρ θ σ ℰ t := by
  obtain ⟨hm, hℰ⟩ := isModifiedSzekeresFullAt_iff.mp hsys
  apply isModifiedSzekeresSystemAt_undeformed_limit hm (by ring)
  convert hℰ using 1
  ring

/-- When `ℰ = fun s ↦ electricOfExpZ (ρ s) (Z s)` and `β * f (p t) = 0`, the classical electric
Weyl equation follows automatically from `(ms.01)` and `(ms.02)`. -/
theorem isSzekeresSystemAt_of_isModifiedSzekeresSystemAt_expZ
    {β : ℝ} {f ρ Z θ σ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ
      (fun s ↦ electricOfExpZ (ρ s) (Z s)) p t)
    (h0 : β * f (p t) = 0) :
    IsSzekeresSystemAt ρ θ σ (fun s ↦ electricOfExpZ (ρ s) (Z s)) t := by
  obtain ⟨hρ, hZ, _, _⟩ := isModifiedSzekeresSystemAt_iff.mp hsys
  have hρ0 : HasDerivAt ρ (-(θ t * ρ t)) t := by
    convert hρ using 1; rw [h0]; ring
  have hZ0 : HasDerivAt Z (σ t) t := by
    convert hZ using 1; rw [h0]; ring
  have hexp : HasDerivAt (fun s ↦ Real.exp (-3 * Z s) - 1)
      (Real.exp (-3 * Z t) * (-3 * σ t)) t :=
    ((hZ0.const_mul (-3)).exp).sub_const 1
  have hmul : HasDerivAt (fun s ↦ (Real.exp (-3 * Z s) - 1) * ρ s / 6)
      (((Real.exp (-3 * Z t) * (-3 * σ t)) * ρ t +
        (Real.exp (-3 * Z t) - 1) * (-(θ t * ρ t))) / 6) t :=
    (hexp.mul hρ0).div_const 6
  have hfun : (fun s ↦ (Real.exp (-3 * Z s) - 1) * ρ s / 6) =
      (fun s ↦ electricOfExpZ (ρ s) (Z s)) := by
    funext s; exact (electricOfExpZ_apply (ρ s) (Z s)).symm
  rw [hfun] at hmul
  apply isModifiedSzekeresSystemAt_undeformed_limit hsys h0
  convert hmul using 1
  simp only [electricOfExpZ_apply]
  ring

/-- Given `(ms.01)` and `(ms.02)` with `f = 1` at `t`, the exponential Weyl parameterization
`s ↦ electricOfExpZ (ρ s) (Z s)` satisfies `ℰ'(t) = -(1 - β)(3 σ ℰ + ρ σ / 2) - (1 + β) θ ℰ`.
This agrees with the evolution equation in `IsModifiedSzekeresFullAt` whenever `β = 0` or
`σ t = 0`, while differing by `2 β (3 σ ℰ + ρ σ / 2)` when `β ≠ 0` and `σ t ≠ 0`. -/
theorem electricOfExpZ_hasDerivAt_of_ms01_ms02
    {β : ℝ} {ρ Z θ σ : ℝ → ℝ} {t : ℝ}
    (hρ : HasDerivAt ρ (-(1 + β) * (ρ t * θ t)) t)
    (hZ : HasDerivAt Z ((1 - β) * σ t) t) :
    HasDerivAt (fun s ↦ electricOfExpZ (ρ s) (Z s))
      (-(1 - β) * (3 * σ t * electricOfExpZ (ρ t) (Z t) + ρ t * σ t / 2) -
        (1 + β) * (θ t * electricOfExpZ (ρ t) (Z t))) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-3 * Z s) - 1)
      (Real.exp (-3 * Z t) * (-3 * ((1 - β) * σ t))) t :=
    ((hZ.const_mul (-3)).exp).sub_const 1
  have hmul : HasDerivAt (fun s ↦ (Real.exp (-3 * Z s) - 1) * ρ s / 6)
      (((Real.exp (-3 * Z t) * (-3 * ((1 - β) * σ t))) * ρ t +
        (Real.exp (-3 * Z t) - 1) * (-(1 + β) * (ρ t * θ t))) / 6) t :=
    (hexp.mul hρ).div_const 6
  refine (hmul.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · exact electricOfExpZ_apply (ρ s) (Z s)
  · simp only [electricOfExpZ_apply]
    ring

/-- Equation `(ms.06)`: the modified deceleration parameter along any solution of
`IsModifiedSzekeresSystemAt` with `θ t ≠ 0`. -/
theorem decelerationParam_eq_of_isModifiedSzekeresSystemAt
    {β : ℝ} {f ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t)
    (hθ : θ t ≠ 0) :
    decelerationParam θ t =
      -(β * f (p t)) + 18 * (σ t / θ t) ^ 2 * (1 - β * f (p t)) +
        (3 / 2) * (ρ t / θ t ^ 2) * (1 + β * f (p t)) := by
  have hθd := (isModifiedSzekeresSystemAt_iff.mp hsys).2.2.1
  rw [decelerationParam_apply, hθd.deriv]
  field_simp
  ring

/-! ### Isotropic Milne and anisotropic vacuum regimes (lines 408–426) -/

/-- In the isotropic vacuum case (`σ t = 0`, `ρ t = 0`), the deceleration parameter reduces to
`q̃ = -β f(p t)`. -/
theorem decelerationParam_isotropic_vacuum
    {β : ℝ} {f ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t)
    (hθ : θ t ≠ 0) (hσ : σ t = 0) (hρ : ρ t = 0) :
    decelerationParam θ t = -(β * f (p t)) := by
  rw [decelerationParam_eq_of_isModifiedSzekeresSystemAt hsys hθ, hσ, hρ]
  ring

/-- In the isotropic vacuum regime, acceleration (`q̃ < 0`) occurs if and only if
`0 < β * f (p t)`. -/
theorem decelerationParam_isotropic_vacuum_lt_zero_iff
    {β : ℝ} {f ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t)
    (hθ : θ t ≠ 0) (hσ : σ t = 0) (hρ : ρ t = 0) :
    decelerationParam θ t < 0 ↔ 0 < β * f (p t) := by
  rw [decelerationParam_isotropic_vacuum hsys hθ hσ hρ]
  constructor <;> intro h <;> linarith

/-- In the isotropic vacuum regime, exact de Sitter expansion (`q̃ = -1`) occurs if and only if
`β * f (p t) = 1`. -/
theorem decelerationParam_isotropic_vacuum_eq_neg_one_iff
    {β : ℝ} {f ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t)
    (hθ : θ t ≠ 0) (hσ : σ t = 0) (hρ : ρ t = 0) :
    decelerationParam θ t = -1 ↔ β * f (p t) = 1 := by
  rw [decelerationParam_isotropic_vacuum hsys hθ hσ hρ]
  constructor <;> intro h <;> linarith

/-- Erratum for `main.tex` line 417: when `β * f (p t) = -1` in the isotropic vacuum Milne
regime, `decelerationParam θ t = 1` (decelerating expansion), not de Sitter `-1`. -/
theorem decelerationParam_isotropic_vacuum_neg_one_erratum
    {β : ℝ} {f ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t)
    (hθ : θ t ≠ 0) (hσ : σ t = 0) (hρ : ρ t = 0)
    (hneg : β * f (p t) = -1) :
    decelerationParam θ t = 1 ∧ decelerationParam θ t ≠ -1 := by
  have hq : decelerationParam θ t = 1 := by
    rw [decelerationParam_isotropic_vacuum hsys hθ hσ hρ, hneg]
    ring
  refine ⟨hq, ?_⟩
  rw [hq]
  norm_num

/-- Non-vacuity witness for the isotropic vacuum `β * f (p t) = -1` regime: an explicit smooth
trajectory solving `IsModifiedSzekeresSystemAt (-1)` at `t = 0` with `θ 0 = 1 ≠ 0` and
`decelerationParam θ 0 = 1 ≠ -1`. -/
theorem exists_isotropic_vacuum_neg_one_witness :
    ∃ (ρ Z θ σ ℰ p : ℝ → ℝ),
      IsModifiedSzekeresSystemAt (-1) (fun _ ↦ 1) ρ Z θ σ ℰ p 0 ∧
      θ 0 ≠ 0 ∧ σ 0 = 0 ∧ ρ 0 = 0 ∧ (-1 : ℝ) * (fun _ : ℝ ↦ (1 : ℝ)) (p 0) = -1 ∧
      decelerationParam θ 0 = 1 := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ 3 / (3 + 2 * t)) (-2 / 3) 0 := by
    have hinv := (hasDerivAt_affine 3 2 0).inv (by norm_num : (3 + 2 * (0 : ℝ)) ≠ 0)
    convert hinv.const_mul (3 : ℝ) using 1
    · funext t; simp [div_eq_mul_inv]
    · norm_num
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun t ↦ 3 / (3 + 2 * t), fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ 0, ?_, by norm_num, rfl, rfl, by norm_num, ?_⟩
  · refine isModifiedSzekeresSystemAt_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · convert hdiv using 1; norm_num
    · simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · rw [decelerationParam_apply, hdiv.deriv]; norm_num

/-- In the anisotropic vacuum case (`ρ t = 0`), the modified deceleration parameter simplifies to
`-β f(p t) + 18 (σ t / θ t)^2 (1 - β f(p t))`. -/
theorem decelerationParam_anisotropic_vacuum
    {β : ℝ} {f ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t)
    (hθ : θ t ≠ 0) (hρ : ρ t = 0) :
    decelerationParam θ t =
      -(β * f (p t)) + 18 * (σ t / θ t) ^ 2 * (1 - β * f (p t)) := by
  rw [decelerationParam_eq_of_isModifiedSzekeresSystemAt hsys hθ, hρ]
  ring

/-- When `ρ t = 0` and `β * f (p t) = 1`, the universe has `q̃ = -1` (acceleration) regardless of
the shear `σ t`. -/
theorem decelerationParam_anisotropic_vacuum_eq_one
    {β : ℝ} {f ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t)
    (hθ : θ t ≠ 0) (hρ : ρ t = 0) (h1 : β * f (p t) = 1) :
    decelerationParam θ t = -1 := by
  rw [decelerationParam_anisotropic_vacuum hsys hθ hρ, h1]
  ring

/-- When `ρ t = 0` and `1 ≤ β * f (p t)`, the anisotropic vacuum regime always accelerates with
`q̃ ≤ -1 < 0`. -/
theorem decelerationParam_anisotropic_vacuum_ge_one
    {β : ℝ} {f ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t)
    (hθ : θ t ≠ 0) (hρ : ρ t = 0) (hge : 1 ≤ β * f (p t)) :
    decelerationParam θ t ≤ -1 := by
  rw [decelerationParam_anisotropic_vacuum hsys hθ hρ]
  have hsq : 0 ≤ 18 * (σ t / θ t) ^ 2 := by positivity
  have hnonpos : 18 * (σ t / θ t) ^ 2 * (1 - β * f (p t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hsq (by linarith)
  linarith

/-- When `ρ t = 0`, the anisotropic vacuum regime accelerates (`q̃ < 0`) if and only if
`18 (σ/θ)^2 / (1 + 18 (σ/θ)^2) < β f(p)`. -/
theorem decelerationParam_anisotropic_vacuum_lt_zero_iff
    {β : ℝ} {f ρ Z θ σ ℰ p : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresSystemAt β f ρ Z θ σ ℰ p t)
    (hθ : θ t ≠ 0) (hρ : ρ t = 0) :
    decelerationParam θ t < 0 ↔
      18 * (σ t / θ t) ^ 2 / (1 + 18 * (σ t / θ t) ^ 2) < β * f (p t) := by
  rw [decelerationParam_anisotropic_vacuum hsys hθ hρ]
  set s : ℝ := 18 * (σ t / θ t) ^ 2
  set u : ℝ := β * f (p t)
  have hpos : 0 < 1 + s := by positivity
  have hrewrite : -u + s * (1 - u) = s - u * (1 + s) := by ring
  rw [hrewrite, sub_lt_zero, div_lt_iff₀ hpos]

/-- Concrete non-vacuity witness for the anisotropic vacuum accelerating regime (`main.tex`
lines 418–421): at `t = 0` with `β = 1`, `f = 1`, `ρ = 0`, `σ(t) = 1 + t/3 ≠ 0`, `θ = 1 ≠ 0`,
the system solves `IsModifiedSzekeresSystemAt` with `decelerationParam θ 0 = -1 < 0`. -/
theorem exists_anisotropic_vacuum_accelerating_witness :
    ∃ (ρ Z θ σ ℰ p : ℝ → ℝ),
      IsModifiedSzekeresSystemAt 1 (fun _ ↦ 1) ρ Z θ σ ℰ p 0 ∧
      θ 0 ≠ 0 ∧ ρ 0 = 0 ∧ σ 0 ≠ 0 ∧ decelerationParam θ 0 = -1 ∧
      decelerationParam θ 0 < 0 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun s ↦ 1 + (1 / 3 : ℝ) * s, fun _ ↦ 0,
    fun _ ↦ 0, ?_, by norm_num, rfl, by norm_num, ?_, ?_⟩
  · refine isModifiedSzekeresSystemAt_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · convert hasDerivAt_affine 1 (1 / 3 : ℝ) 0 using 1
      ring
  · rw [decelerationParam_apply, (hasDerivAt_const (0 : ℝ) (1 : ℝ)).deriv]
    norm_num
  · rw [decelerationParam_apply, (hasDerivAt_const (0 : ℝ) (1 : ℝ)).deriv]
    norm_num

/-! ### Dimensionless reduction `(ms.07) -> (ms.08')-(ms.12)` -/

/-- Equation `(ms.11)`: dimensionless spatial curvature `Ω_R = 3 / 2 * {}^{(3)}R / θ^2` equals
`omegaR` of `(Ω_m, Σ, A)`. -/
theorem spatialCurvature_dimless {ρ θ σ ℰ : ℝ} (hθ : θ ≠ 0) :
    3 / 2 * spatialCurvature ρ θ σ / θ ^ 2 =
      omegaR ![3 * ρ / θ ^ 2, σ / θ, ℰ / θ ^ 2] := by
  simp only [spatialCurvature_apply, omegaR_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- Equation `(ms.12)`: the modified deceleration parameter `(ms.06)` for `f(p) = 1` equals
`qTildeDimless β (Ω_m, Σ, A)`. -/
theorem decelerationParam_eq_qTildeDimless
    {β : ℝ} {ρ Z θ σ ℰ : ℝ → ℝ} {t : ℝ}
    (hsys : IsModifiedSzekeresFullAt β ρ Z θ σ ℰ t) (hθ : θ t ≠ 0) :
    decelerationParam θ t =
      qTildeDimless β ![3 * ρ t / θ t ^ 2, σ t / θ t, ℰ t / θ t ^ 2] := by
  have hq := decelerationParam_eq_of_isModifiedSzekeresSystemAt
    (isModifiedSzekeresFullAt_iff.mp hsys).1 hθ
  simp only [qTildeDimless_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hq]
  ring

/-- Derivative of the dimensionless phase-space variables `(Ω_m, Σ, A)` with respect to proper
time `t` along a solution of `IsModifiedSzekeresFullAt`: `dx/dt = θ(t) • szekeresGUPField β x`. -/
theorem hasDerivAt_dimless_in_t_of_isModifiedSzekeresFullAt
    {β : ℝ} {ρ Z θ σ ℰ : ℝ → ℝ} {s : ℝ}
    (hsys : IsModifiedSzekeresFullAt β ρ Z θ σ ℰ s) (hθ : θ s ≠ 0) :
    HasDerivAt (fun r ↦ ![3 * ρ r / θ r ^ 2, σ r / θ r, ℰ r / θ r ^ 2])
      (θ s • szekeresGUPField β ![3 * ρ s / θ s ^ 2, σ s / θ s, ℰ s / θ s ^ 2]) s := by
  obtain ⟨hm, hℰ⟩ := isModifiedSzekeresFullAt_iff.mp hsys
  obtain ⟨hρ, _, hθd, hσ⟩ := isModifiedSzekeresSystemAt_iff.mp hm
  have hθ2 : HasDerivAt (fun r ↦ θ r ^ 2) (2 * θ s *
      (-(1 - β * 1) * (θ s ^ 2 / 3 + 6 * σ s ^ 2) - (1 + β * 1) * (ρ s / 2))) s := by
    convert hθd.pow 2 using 1
    simp only [Nat.cast_ofNat]
    ring
  have hθ2_ne : θ s ^ 2 ≠ 0 := pow_ne_zero 2 hθ
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · change HasDerivAt (fun r ↦ 3 * ρ r / θ r ^ 2)
      (θ s * szekeresGUPField β ![3 * ρ s / θ s ^ 2, σ s / θ s, ℰ s / θ s ^ 2] 0) s
    convert (hρ.const_mul 3).div hθ2 hθ2_ne using 1
    simp only [szekeresGUPField_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · change HasDerivAt (fun r ↦ σ r / θ r)
      (θ s * szekeresGUPField β ![3 * ρ s / θ s ^ 2, σ s / θ s, ℰ s / θ s ^ 2] 1) s
    convert hσ.div hθd hθ using 1
    simp only [szekeresGUPField_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring
  · change HasDerivAt (fun r ↦ ℰ r / θ r ^ 2)
      (θ s * szekeresGUPField β ![3 * ρ s / θ s ^ 2, σ s / θ s, ℰ s / θ s ^ 2] 2) s
    convert hℰ.div hθ2 hθ2_ne using 1
    simp only [szekeresGUPField_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring

/-- Dimensionless reduction `(ms.07) -> (ms.08')-(ms.12)` under the Hubble-normalized time
reparametrization `dτ = θ dt` (i.e., `HasDerivAt t (θ (t τ))⁻¹ τ`): the dimensionless curve
`x τ = (Ω_m, Σ, A)` satisfies `x'(τ) = szekeresGUPField β (x τ)` together with `(ms.11)` and
`(ms.12)`. -/
theorem dimlessReduction_of_isModifiedSzekeresFullAt
    {β : ℝ} {ρ Z θ σ ℰ t : ℝ → ℝ} {τ : ℝ}
    (hsys : IsModifiedSzekeresFullAt β ρ Z θ σ ℰ (t τ))
    (ht : HasDerivAt t (θ (t τ))⁻¹ τ) (hθ : θ (t τ) ≠ 0) :
    let x : ℝ → Fin 3 → ℝ :=
      fun r ↦ ![3 * ρ (t r) / θ (t r) ^ 2, σ (t r) / θ (t r), ℰ (t r) / θ (t r) ^ 2]
    HasDerivAt x (szekeresGUPField β (x τ)) τ ∧
      3 / 2 * spatialCurvature (ρ (t τ)) (θ (t τ)) (σ (t τ)) / θ (t τ) ^ 2 = omegaR (x τ) ∧
      decelerationParam θ (t τ) = qTildeDimless β (x τ) := by
  intro x
  have hcomp := HasDerivAt.scomp τ
    (hasDerivAt_dimless_in_t_of_isModifiedSzekeresFullAt hsys hθ) ht
  have hderiv : HasDerivAt x (szekeresGUPField β (x τ)) τ := by
    convert hcomp using 1
    · rfl
    · rw [smul_smul, inv_mul_cancel₀ hθ, one_smul]
  exact ⟨hderiv, spatialCurvature_dimless hθ, decelerationParam_eq_qTildeDimless hsys hθ⟩

/-- If one literally interprets `main.tex` line 450 (`dt = θ dτ`, i.e.
`HasDerivAt t (θ (t τ)) τ`), the chain rule yields a scaling factor `θ(t(τ))^2` in front of
`szekeresGUPField`. -/
theorem hasDerivAt_dimless_of_dt_eq_theta_dtau
    {β : ℝ} {ρ Z θ σ ℰ t : ℝ → ℝ} {τ : ℝ}
    (hsys : IsModifiedSzekeresFullAt β ρ Z θ σ ℰ (t τ))
    (ht : HasDerivAt t (θ (t τ)) τ) (hθ : θ (t τ) ≠ 0) :
    let x : ℝ → Fin 3 → ℝ :=
      fun r ↦ ![3 * ρ (t r) / θ (t r) ^ 2, σ (t r) / θ (t r), ℰ (t r) / θ (t r) ^ 2]
    HasDerivAt x (θ (t τ) ^ 2 • szekeresGUPField β (x τ)) τ := by
  intro x
  have hcomp := HasDerivAt.scomp τ
    (hasDerivAt_dimless_in_t_of_isModifiedSzekeresFullAt hsys hθ) ht
  convert hcomp using 1
  · rfl
  · rw [smul_smul, show θ (t τ) * θ (t τ) = θ (t τ) ^ 2 by ring]

/-- Concrete refutation of the literal time convention `dt = θ dτ` on line 450 of `main.tex`:
along a solution with `HasDerivAt t (θ (t 0)) 0` and `θ (t 0) = 2`, the `τ`-derivative of `Ω_m`
is `-1/4` while `szekeresGUPField 0 (x 0) 0 = -1/16 ≠ -1/4`. -/
theorem dimlessReduction_dt_eq_theta_dtau_erratum :
    ∃ (ρ Z θ σ ℰ t : ℝ → ℝ),
      IsModifiedSzekeresFullAt 0 ρ Z θ σ ℰ (t 0) ∧
      HasDerivAt t (θ (t 0)) 0 ∧
      θ (t 0) ≠ 0 ∧
      let x : ℝ → Fin 3 → ℝ :=
        fun r ↦ ![3 * ρ (t r) / θ (t r) ^ 2, σ (t r) / θ (t r), ℰ (t r) / θ (t r) ^ 2]
      ¬ HasDerivAt x (szekeresGUPField 0 (x 0)) 0 := by
  let ρ : ℝ → ℝ := fun s ↦ 1 + (-2) * s
  let θ : ℝ → ℝ := fun s ↦ 2 + (-(11 / 6)) * s
  let Z : ℝ → ℝ := fun _ ↦ 0
  let σ : ℝ → ℝ := fun _ ↦ 0
  let ℰ : ℝ → ℝ := fun _ ↦ 0
  let t : ℝ → ℝ := fun s ↦ 2 * s
  have ht0 : t 0 = 0 := by simp [t]
  have hsys : IsModifiedSzekeresFullAt 0 ρ Z θ σ ℰ (t 0) := by
    rw [ht0]
    refine isModifiedSzekeresFullAt_iff.mpr
      ⟨isModifiedSzekeresSystemAt_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · convert hasDerivAt_affine 1 (-2) 0 using 1; simp only [ρ, θ]; ring
    · simpa [Z, σ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · convert hasDerivAt_affine 2 (-(11 / 6)) 0 using 1; simp only [ρ, θ, σ]; ring
    · simpa [σ, ℰ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [ℰ, σ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have ht : HasDerivAt t (θ (t 0)) 0 := by
    convert hasDerivAt_affine 0 2 0 using 1
    · funext s; simp [t]
    · simp [θ, t]
  have hθ : θ (t 0) ≠ 0 := by simp only [θ, t]; norm_num
  refine ⟨ρ, Z, θ, σ, ℰ, t, hsys, ht, hθ, ?_⟩
  intro x hx
  have htrue := hasDerivAt_dimless_of_dt_eq_theta_dtau hsys ht hθ
  have h0 := congr_fun (hx.unique htrue) 0
  simp only [x, ρ, θ, σ, ℰ, t, Pi.smul_apply, smul_eq_mul, szekeresGUPField_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  norm_num at h0

/-- Erratum for `(ms.08)`: the literal printed vector field `szekeresGUPFieldPaper` evaluates
to `-2/3 ≠ 0` at `P₂(0) = (1, 0, 0)`, whereas the exact flat dust FLRW trajectory
`θ(t) = 2/(t+1)`, `ρ(t) = 4/(3(t+1)^2)`, `σ = ℰ = Z = 0`, `t(τ) = exp(τ/2) - 1` solves
`IsModifiedSzekeresFullAt 0` globally with constant dimensionless state `P₂(0)` and zero
derivative, refuting the `-Ω_m` sign in literal `(ms.08)`. -/
theorem szekeresGUPFieldPaper_erratum_at_P2 :
    szekeresGUPFieldPaper 0 (P2 0) 0 = -2 / 3 ∧
      szekeresGUPFieldPaper 0 (P2 0) 0 ≠ 0 ∧
      ∃ (ρ Z θ σ ℰ t : ℝ → ℝ),
        (∀ τ : ℝ, IsModifiedSzekeresFullAt 0 ρ Z θ σ ℰ (t τ) ∧
          HasDerivAt t (θ (t τ))⁻¹ τ ∧ 0 < θ (t τ) ∧ 0 < ρ (t τ) ∧
          ![3 * ρ (t τ) / θ (t τ) ^ 2, σ (t τ) / θ (t τ), ℰ (t τ) / θ (t τ) ^ 2] = P2 0) ∧
        ∀ τ : ℝ, HasDerivAt
          (fun r ↦ ![3 * ρ (t r) / θ (t r) ^ 2, σ (t r) / θ (t r), ℰ (t r) / θ (t r) ^ 2])
          0 τ := by
  have hval : szekeresGUPFieldPaper 0 (P2 0) 0 = -2 / 3 := by
    simp only [szekeresGUPFieldPaper_zero, P2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]; norm_num
  · let ρ : ℝ → ℝ := fun s ↦ 4 / (3 * (s + 1) ^ 2)
    let θ : ℝ → ℝ := fun s ↦ 2 / (s + 1)
    let Z : ℝ → ℝ := fun _ ↦ 0
    let σ : ℝ → ℝ := fun _ ↦ 0
    let ℰ : ℝ → ℝ := fun _ ↦ 0
    let t : ℝ → ℝ := fun τ ↦ Real.exp (τ / 2) - 1
    refine ⟨ρ, Z, θ, σ, ℰ, t, ?_, ?_⟩
    · intro τ
      have hexp_pos : 0 < Real.exp (τ / 2) := Real.exp_pos (τ / 2)
      have ht1 : t τ + 1 = Real.exp (τ / 2) := by simp only [t]; ring
      have ht1_ne : t τ + 1 ≠ 0 := by rw [ht1]; exact hexp_pos.ne'
      have hlin : HasDerivAt (fun s : ℝ ↦ s + 1) 1 (t τ) :=
        (hasDerivAt_id (t τ)).add_const 1
      have hρd : HasDerivAt ρ (-(1 + 0 * 1) * (ρ (t τ) * θ (t τ))) (t τ) := by
        have hsq : HasDerivAt (fun s : ℝ ↦ 3 * (s + 1) ^ 2)
            (3 * (2 * (t τ + 1) ^ 1 * 1)) (t τ) := (hlin.pow 2).const_mul 3
        have hinv := hsq.inv (by positivity : 3 * (t τ + 1) ^ 2 ≠ 0)
        convert hinv.const_mul 4 using 1
        · funext s; simp only [ρ, div_eq_mul_inv]; rfl
        · simp only [ρ, θ]; field_simp; ring
      have hθd : HasDerivAt θ
          (-(1 - 0 * 1) * (θ (t τ) ^ 2 / 3 + 6 * σ (t τ) ^ 2) -
            (1 + 0 * 1) * (ρ (t τ) / 2)) (t τ) := by
        have hinv := hlin.inv ht1_ne
        convert hinv.const_mul 2 using 1
        · funext s; simp only [θ, div_eq_mul_inv]; rfl
        · simp only [ρ, θ, σ]; field_simp; ring
      have htd : HasDerivAt t (θ (t τ))⁻¹ τ := by
        have hlinτ : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) τ := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const (2 : ℝ)⁻¹
        have hd : HasDerivAt t (Real.exp (τ / 2) * (1 / 2)) τ := (hlinτ.exp).sub_const 1
        convert hd using 1
        simp only [θ, ht1]; field_simp
      refine ⟨isModifiedSzekeresFullAt_iff.mpr
        ⟨isModifiedSzekeresSystemAt_iff.mpr ⟨hρd, ?_, hθd, ?_⟩, ?_⟩,
        htd, ?_, ?_, ?_⟩
      · simpa [Z, σ] using hasDerivAt_const (t τ) (0 : ℝ)
      · simpa [σ, ℰ] using hasDerivAt_const (t τ) (0 : ℝ)
      · simpa [ℰ, σ] using hasDerivAt_const (t τ) (0 : ℝ)
      · simp only [θ, ht1]; positivity
      · simp only [ρ, ht1]; positivity
      · simp only [ρ, θ, σ, ℰ, P2_apply, ht1]
        ext i; fin_cases i <;> simp
        field_simp; ring
    · intro τ
      have hconst : (fun r ↦
          ![3 * ρ (t r) / θ (t r) ^ 2, σ (t r) / θ (t r), ℰ (t r) / θ (t r) ^ 2]) =
          fun _ ↦ P2 0 := by
        funext r
        have hexp_pos : 0 < Real.exp (r / 2) := Real.exp_pos (r / 2)
        have ht1 : t r + 1 = Real.exp (r / 2) := by simp only [t]; ring
        simp only [ρ, θ, σ, ℰ, P2_apply, ht1]
        ext i; fin_cases i <;> simp
        field_simp; ring
      rw [hconst]
      exact hasDerivAt_const τ (P2 0)

/-- Non-vacuity witness for `IsModifiedSzekeresFullAt β` for every `β : ℝ`: an explicit linear
trajectory at `t = 0` with strictly positive `ρ 0 > 0`, `θ 0 > 0`, and nonzero shear `σ 0 ≠ 0`. -/
theorem exists_isModifiedSzekeresFullAt_nontrivial (β : ℝ) :
    ∃ (ρ Z θ σ ℰ : ℝ → ℝ),
      IsModifiedSzekeresFullAt β ρ Z θ σ ℰ 0 ∧
      0 < ρ 0 ∧ 0 < θ 0 ∧ σ 0 ≠ 0 := by
  let aρ : ℝ := -(1 + β)
  let aθ : ℝ := -(1 - β) * (1 / 3 + 6) - (1 + β) / 2
  let aσ : ℝ := 1 - 2 / 3
  let aℰ : ℝ := -(1 + β) / 2
  refine ⟨fun s ↦ 1 + aρ * s, fun s ↦ (1 - β) * s, fun s ↦ 1 + aθ * s,
    fun s ↦ 1 + aσ * s, fun s ↦ aℰ * s, ?_, by norm_num, by norm_num, by norm_num⟩
  refine isModifiedSzekeresFullAt_iff.mpr
    ⟨isModifiedSzekeresSystemAt_iff.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · convert hasDerivAt_affine 1 aρ 0 using 1; simp only [aρ]; ring
  · convert hasDerivAt_affine 0 (1 - β) 0 using 1
    · funext s; ring
    · ring
  · convert hasDerivAt_affine 1 aθ 0 using 1; simp only [aθ]; ring
  · convert hasDerivAt_affine 1 aσ 0 using 1; simp only [aσ]; ring
  · convert hasDerivAt_affine 0 aℰ 0 using 1
    · funext s; ring
    · simp only [aℰ]; ring

/-- Global exact trajectory witness for `-1 / 5 < β` (including `|β| < 1 / 5`): an explicit
power-law solution defined for all `τ : ℝ` with `0 < ρ`, `0 < θ`, `HasDerivAt t (θ (t τ))⁻¹ τ`,
and constant dimensionless state `P₂^{exact}(β)`. -/
theorem exists_global_isModifiedSzekeresFullAt_pos {β : ℝ} (hβ : -1 / 5 < β) :
    ∃ (ρ Z θ σ ℰ t : ℝ → ℝ),
      ∀ τ : ℝ, IsModifiedSzekeresFullAt β ρ Z θ σ ℰ (t τ) ∧
        HasDerivAt t (θ (t τ))⁻¹ τ ∧ 0 < θ (t τ) ∧ 0 < ρ (t τ) ∧
        ![3 * ρ (t τ) / θ (t τ) ^ 2, σ (t τ) / θ (t τ), ℰ (t τ) / θ (t τ) ^ 2] =
          P2Exact β := by
  have h1β : 0 < 1 + β := by linarith
  have h5β : 0 < 1 + 5 * β := by linarith
  let c : ℝ := 2 / (1 + β)
  let d : ℝ := 4 * (1 + 5 * β) / (3 * (1 + β) ^ 3)
  let ρ : ℝ → ℝ := fun s ↦ d / (s + 1) ^ 2
  let θ : ℝ → ℝ := fun s ↦ c / (s + 1)
  let Z : ℝ → ℝ := fun _ ↦ 0
  let σ : ℝ → ℝ := fun _ ↦ 0
  let ℰ : ℝ → ℝ := fun _ ↦ 0
  let t : ℝ → ℝ := fun τ ↦ Real.exp (τ / c) - 1
  refine ⟨ρ, Z, θ, σ, ℰ, t, fun τ ↦ ?_⟩
  have hexp_pos : 0 < Real.exp (τ / c) := Real.exp_pos (τ / c)
  have ht1 : t τ + 1 = Real.exp (τ / c) := by simp only [t]; ring
  have ht1_ne : t τ + 1 ≠ 0 := by rw [ht1]; exact hexp_pos.ne'
  have hc_ne : c ≠ 0 := by simp only [c]; positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ s + 1) 1 (t τ) :=
    (hasDerivAt_id (t τ)).add_const 1
  have hρd : HasDerivAt ρ (-(1 + β * 1) * (ρ (t τ) * θ (t τ))) (t τ) := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ 2) (2 * (t τ + 1) ^ 1 * 1) (t τ) := hlin.pow 2
    have hinv := hsq.inv (by positivity : (t τ + 1) ^ 2 ≠ 0)
    convert hinv.const_mul d using 1
    · funext s; simp only [ρ, div_eq_mul_inv]; rfl
    · simp only [ρ, θ, c, d]; field_simp [h1β.ne', ht1_ne]
  have hθd : HasDerivAt θ
      (-(1 - β * 1) * (θ (t τ) ^ 2 / 3 + 6 * σ (t τ) ^ 2) -
        (1 + β * 1) * (ρ (t τ) / 2)) (t τ) := by
    have hinv := hlin.inv ht1_ne
    convert hinv.const_mul c using 1
    · funext s; simp only [θ, div_eq_mul_inv]; rfl
    · simp only [ρ, θ, σ, c, d]; field_simp [h1β.ne', ht1_ne]; ring
  have htd : HasDerivAt t (θ (t τ))⁻¹ τ := by
    have hlinτ : HasDerivAt (fun r : ℝ ↦ r / c) (1 / c) τ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const c⁻¹
    have hd : HasDerivAt t (Real.exp (τ / c) * (1 / c)) τ := (hlinτ.exp).sub_const 1
    convert hd using 1
    simp only [θ, ht1]; field_simp [hc_ne]
  refine ⟨isModifiedSzekeresFullAt_iff.mpr
    ⟨isModifiedSzekeresSystemAt_iff.mpr ⟨hρd, ?_, hθd, ?_⟩, ?_⟩,
    htd, ?_, ?_, ?_⟩
  · simpa [Z, σ] using hasDerivAt_const (t τ) (0 : ℝ)
  · simpa [σ, ℰ] using hasDerivAt_const (t τ) (0 : ℝ)
  · simpa [ℰ, σ] using hasDerivAt_const (t τ) (0 : ℝ)
  · simp only [θ, c, ht1]; positivity
  · simp only [ρ, d, ht1]; positivity
  · simp only [ρ, θ, σ, ℰ, P2Exact_apply, c, d, ht1]
    ext i; fin_cases i <;> simp
    field_simp [h1β.ne']; ring

end Papers.arxiv_2502_11189
