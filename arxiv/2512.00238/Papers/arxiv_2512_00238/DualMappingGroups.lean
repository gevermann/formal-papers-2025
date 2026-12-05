module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. T. Cavalcanti, J. M. Hoff da Silva, "A
   unified approach to spinor duals via Clifford algebras and $G_Ω$ groups", arXiv:2512.00238
   (v1), https://arxiv.org/abs/2512.00238v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2512_00238.WeylDiracDual

/-!
# Dual Mappings `Ω`, Admissible `G_Ω` Groups, and `Ω`-Equivalence Classes

Formalization of Section 3 (`\label{algebras}`, Definition 3.1, Equations (4)–(7), and
Theorem 3.1) of Cavalcanti and Hoff da Silva (`arXiv:2512.00238v1`).

## Main declarations

* `Papers.arxiv_2512_00238.IsReferenceDualMatrix`: properties `Ξ² = I_4` and `Ξᴴ = γ^0 Ξ γ^0`
  of the reference dual operator `Ξ`.
* `Papers.arxiv_2512_00238.tauXi` and `Papers.arxiv_2512_00238.IsAdmissibleOmega`: the
  fundamental restriction `Ωᴴ = Ξ γ^0 Ω γ^0 Ξ` (Equation (5), `\eqref{fomega}`).
* `Papers.arxiv_2512_00238.deltaOfOmega` and `Papers.arxiv_2512_00238.omegaOfDelta`: the
  bijection `Δ = γ^0 Ω γ^0 Ξ ↔ Ω = γ^0 Δ Ξ γ^0`.
* `Papers.arxiv_2512_00238.isAdmissibleOmega_mul_iff_commute` and
  `Papers.arxiv_2512_00238.isAdmissibleOmegaSubgroup_closure_iff` (**Theorem 3.1**):
  a family of admissible dual mappings forms an admissible group `G_Ω ≤ GL(4, ℂ)` if and only if
  every pair of elements commutes (making every `G_Ω` Abelian).
* `Papers.arxiv_2512_00238.isAdmissibleOmegaSubgroup_nonvacuity`: standing-hypothesis
  non-vacuity witness for Section 3 (`IsReferenceDualMatrix Ξ`, `Ξ ≠ 1`,
  `IsAdmissibleOmegaSubgroup Ξ G`, `∃ g ∈ G, g ≠ 1`).
* `Papers.arxiv_2512_00238.OmegaEquiv` and `Papers.arxiv_2512_00238.omegaEquivClass`:
  `Ω`-equivalence `ψ⋆ ~_Ω ψ⋇` and equivalence classes `[ψ]_Ω = { g_Ω ψ | g_Ω ∈ G_Ω }`
  (Equations (6)–(7)), together with subgroup refinement monotonicity.

## Source correspondence

* Definition 3.1 (`defTEMAi`, `\eqref{dualmap}`): `omegaSpinorDual`,
  `omegaSpinorDual_eq_generalSpinorDual`, `omegaSpinorDual_eq_conjTranspose_mul`,
  `omegaSpinorDual_eq_conjTranspose_mul_reversed_iff`,
  `omegaSpinorDual_eq_conjTranspose_mul_of_commute`,
  `omegaSpinorDual_eq_conjTranspose_reversed_counterexample`, `deltaOfOmega`, `omegaOfDelta`.
* Equation (5) (`\eqref{fomega}`): `IsAdmissibleOmega`, `isAdmissibleOmega_iff_isAdmissibleDelta`.
* Theorem 3.1 (`thmTEMA`): `isAdmissibleOmega_one`, `isAdmissibleOmega_inv`,
  `isAdmissibleOmega_mul_iff_commute`, `commute_iff_delta_commute`,
  `isAdmissibleOmegaSubgroup_commute`, `isAdmissibleOmegaSubgroup_closure_iff`,
  `isAdmissibleOmegaSubgroup_nonvacuity`.
* Equations (6)–(7): `OmegaEquiv`, `omegaEquiv_equivalence`, `omegaEquivClass`,
  `mem_omegaEquivClass_iff`, `omegaEquiv_of_le`.

## Formalization notes

See `Papers/arxiv_2512_00238/README.md` (`## Formalization Notes`) regarding Definition 3.1
Equation (4) (`\label{dualmap}`, lines 379–380):
`omegaSpinorDual Ξ Ω ψ = ψᴴ * Ω * weylGamma 0 * Ξ` holds unconditionally for admissible `Ω`,
whereas the paper's second equality `ψᴴ * weylGamma 0 * Ξ * Ω` holds if and only if
`Commute Ω (weylGamma 0 * Ξ)` (`omegaSpinorDual_eq_conjTranspose_reversed_counterexample`).
-/

public section

namespace Papers.arxiv_2512_00238

open Complex Matrix
open scoped Matrix

/-! ### Reference dual operator `Ξ` and dual mapping `Ω` (Definition 3.1, Equation (5)) -/

/-- Structural conditions `Ξ² = I_4` and `Ξᴴ = γ^0 Ξ γ^0` on the reference dual matrix `Ξ`
of Section 3. -/
structure IsReferenceDualMatrix (Ξ : Matrix (Fin 4) (Fin 4) ℂ) : Prop where
  /-- `Ξ` is involutive: `Ξ² = I_4`. -/
  mul_self : Ξ * Ξ = 1
  /-- `Ξ` satisfies `Ξᴴ = γ^0 Ξ γ^0`. -/
  conjTranspose_eq : Ξᴴ = weylGamma 0 * Ξ * weylGamma 0

private theorem weylGamma_zero_mul_mul (X : Matrix (Fin 4) (Fin 4) ℂ) :
    weylGamma 0 * (weylGamma 0 * X) = X := by
  rw [← mul_assoc, weylGamma_zero_mul_self, one_mul]

private theorem IsReferenceDualMatrix.mul_mul {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    Ξ * (Ξ * X) = X := by
  rw [← mul_assoc, hΞ.mul_self, one_mul]

/-- Equivalently, `γ^0 Ξ` is Hermitian when `Ξᴴ = γ^0 Ξ γ^0`. -/
theorem IsReferenceDualMatrix.conjTranspose_weylGammaZero_mul {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) :
    (weylGamma 0 * Ξ)ᴴ = weylGamma 0 * Ξ := by
  rw [Matrix.conjTranspose_mul, hΞ.conjTranspose_eq, weylGamma_zero_conjTranspose]
  simp [mul_assoc]

/-- Equivalently, `Ξ γ^0` is Hermitian when `Ξᴴ = γ^0 Ξ γ^0`. -/
theorem IsReferenceDualMatrix.conjTranspose_mul_weylGammaZero {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) :
    (Ξ * weylGamma 0)ᴴ = Ξ * weylGamma 0 := by
  rw [Matrix.conjTranspose_mul, hΞ.conjTranspose_eq, weylGamma_zero_conjTranspose]
  simp only [← mul_assoc, weylGamma_zero_mul_self, one_mul]

/-- The conjugation `τ_Ξ(Ω) = Ξ γ^0 Ω γ^0 Ξ` appearing in Equation `\eqref{fomega}`. -/
def tauXi (Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Ξ * weylGamma 0 * Ω * weylGamma 0 * Ξ

/-- Definition of `tauXi`. -/
theorem tauXi_def (Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ) :
    tauXi Ξ Ω = Ξ * weylGamma 0 * Ω * weylGamma 0 * Ξ := by rfl

/-- Admissibility condition `Ωᴴ = Ξ γ^0 Ω γ^0 Ξ` on dual mappings `Ω` (Equation (5),
`\eqref{fomega}`). -/
def IsAdmissibleOmega (Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  Ωᴴ = tauXi Ξ Ω

/-- Definition of `IsAdmissibleOmega` in terms of `tauXi`. -/
theorem isAdmissibleOmega_iff_tauXi (Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ) :
    IsAdmissibleOmega Ξ Ω ↔ Ωᴴ = tauXi Ξ Ω := by rfl

/-- Definition of `IsAdmissibleOmega`. -/
theorem isAdmissibleOmega_def (Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ) :
    IsAdmissibleOmega Ξ Ω ↔ Ωᴴ = Ξ * weylGamma 0 * Ω * weylGamma 0 * Ξ := by rfl

/-- Conversion `Δ = γ^0 Ω γ^0 Ξ` from a dual mapping `Ω` to a generalized Dirac dual `Δ`
(Section 3). -/
def deltaOfOmega (Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  weylGamma 0 * Ω * weylGamma 0 * Ξ

/-- Definition of `deltaOfOmega`. -/
theorem deltaOfOmega_def (Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ) :
    deltaOfOmega Ξ Ω = weylGamma 0 * Ω * weylGamma 0 * Ξ := by rfl

/-- Conversion `Ω = γ^0 Δ Ξ γ^0` from `Δ` to a dual mapping `Ω` (Section 3). -/
def omegaOfDelta (Ξ Δ : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  weylGamma 0 * Δ * Ξ * weylGamma 0

/-- Definition of `omegaOfDelta`. -/
theorem omegaOfDelta_def (Ξ Δ : Matrix (Fin 4) (Fin 4) ℂ) :
    omegaOfDelta Ξ Δ = weylGamma 0 * Δ * Ξ * weylGamma 0 := by rfl

/-- `omegaOfDelta Ξ` and `deltaOfOmega Ξ` are mutually inverse when `Ξ² = I_4`. -/
theorem omegaOfDelta_deltaOfOmega {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) (Ω : Matrix (Fin 4) (Fin 4) ℂ) :
    omegaOfDelta Ξ (deltaOfOmega Ξ Ω) = Ω := by
  simp [omegaOfDelta, deltaOfOmega, mul_assoc, weylGamma_zero_mul_mul, hΞ.mul_self]

/-- `deltaOfOmega Ξ` and `omegaOfDelta Ξ` are mutually inverse when `Ξ² = I_4`. -/
theorem deltaOfOmega_omegaOfDelta {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) (Δ : Matrix (Fin 4) (Fin 4) ℂ) :
    deltaOfOmega Ξ (omegaOfDelta Ξ Δ) = Δ := by
  simp [deltaOfOmega, omegaOfDelta, mul_assoc, weylGamma_zero_mul_mul, hΞ.mul_self]

/-- `Ω` satisfies `Ωᴴ = Ξ γ^0 Ω γ^0 Ξ` if and only if `Δ = γ^0 Ω γ^0 Ξ` satisfies
`Δᴴ γ^0 = γ^0 Δ` (Equation `\eqref{fomega}`). -/
theorem isAdmissibleOmega_iff_isAdmissibleDelta {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) (Ω : Matrix (Fin 4) (Fin 4) ℂ) :
    IsAdmissibleOmega Ξ Ω ↔ IsAdmissibleDelta (deltaOfOmega Ξ Ω) := by
  rw [isAdmissibleOmega_def, isAdmissibleDelta_def, deltaOfOmega]
  have h1 : (weylGamma 0 * Ω * weylGamma 0 * Ξ)ᴴ * weylGamma 0 =
      weylGamma 0 * Ξ * Ωᴴ := by
    simp [Matrix.conjTranspose_mul, weylGamma_zero_conjTranspose, hΞ.conjTranspose_eq, mul_assoc]
  rw [h1]
  constructor
  · intro h
    rw [h]
    simp [mul_assoc, weylGamma_zero_mul_mul, hΞ.mul_mul]
  · intro h
    calc
      Ωᴴ = (Ξ * weylGamma 0) * (weylGamma 0 * Ξ * Ωᴴ) := by
          simp [mul_assoc, weylGamma_zero_mul_mul, hΞ.mul_mul]
      _ = (Ξ * weylGamma 0) * (weylGamma 0 * (weylGamma 0 * Ω * weylGamma 0 * Ξ)) := by rw [h]
      _ = Ξ * weylGamma 0 * Ω * weylGamma 0 * Ξ := by
          simp [mul_assoc, weylGamma_zero_mul_mul]

/-- The spinor dual defined via `Ω` (`ψ⋆ = [Ω γ^0 Ξ ψ]ᴴ`, Definition 3.1, Equation (4)). -/
def omegaSpinorDual (Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : Matrix (Fin 4) (Fin 1) ℂ) : Matrix (Fin 1) (Fin 4) ℂ :=
  (Ω * weylGamma 0 * Ξ * ψ)ᴴ

/-- Definition of `omegaSpinorDual`. -/
theorem omegaSpinorDual_def (Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : Matrix (Fin 4) (Fin 1) ℂ) :
    omegaSpinorDual Ξ Ω ψ = (Ω * weylGamma 0 * Ξ * ψ)ᴴ := by rfl

/-- `omegaSpinorDual Ξ Ω ψ` coincides with `generalSpinorDual (γ^0 Δ) ψ` for `Δ = γ^0 Ω γ^0 Ξ`. -/
theorem omegaSpinorDual_eq_generalSpinorDual (Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : Matrix (Fin 4) (Fin 1) ℂ) :
    omegaSpinorDual Ξ Ω ψ = generalSpinorDual (weylGamma 0 * deltaOfOmega Ξ Ω) ψ := by
  rw [omegaSpinorDual_def, generalSpinorDual_def, deltaOfOmega_def]
  simp [mul_assoc, weylGamma_zero_mul_mul]

/-- Unconditional adjoint formula for admissible dual mappings (Definition 3.1, Eq. (4)):
`omegaSpinorDual Ξ Ω ψ = ψᴴ * Ω * weylGamma 0 * Ξ`. -/
theorem omegaSpinorDual_eq_conjTranspose_mul {Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) (hΩ : IsAdmissibleOmega Ξ Ω)
    (ψ : Matrix (Fin 4) (Fin 1) ℂ) :
    omegaSpinorDual Ξ Ω ψ = ψᴴ * Ω * weylGamma 0 * Ξ := by
  have hherm : (Ω * weylGamma 0 * Ξ)ᴴ = Ω * weylGamma 0 * Ξ := by
    calc
      (Ω * weylGamma 0 * Ξ)ᴴ
          = (Ω * (weylGamma 0 * Ξ))ᴴ := by rw [mul_assoc]
      _ = (weylGamma 0 * Ξ)ᴴ * Ωᴴ := Matrix.conjTranspose_mul _ _
      _ = (weylGamma 0 * Ξ) * (Ξ * weylGamma 0 * Ω * weylGamma 0 * Ξ) := by
          rw [hΞ.conjTranspose_weylGammaZero_mul, (isAdmissibleOmega_def Ξ Ω).mp hΩ]
      _ = Ω * weylGamma 0 * Ξ := by
          simp [mul_assoc, weylGamma_zero_mul_mul, hΞ.mul_mul]
  calc
    omegaSpinorDual Ξ Ω ψ
        = ((Ω * weylGamma 0 * Ξ) * ψ)ᴴ := by rw [omegaSpinorDual_def, mul_assoc]
    _ = ψᴴ * (Ω * weylGamma 0 * Ξ)ᴴ := Matrix.conjTranspose_mul _ _
    _ = ψᴴ * (Ω * weylGamma 0 * Ξ) := by rw [hherm]
    _ = ψᴴ * Ω * weylGamma 0 * Ξ := by simp only [Matrix.mul_assoc]

/-- Exact criterion for the second equality in Definition 3.1 Equation (4):
`omegaSpinorDual Ξ Ω ψ = ψᴴ * γ^0 * Ξ * Ω` holds for all `ψ` if and only if `Ω` commutes with
`γ^0 Ξ`. -/
theorem omegaSpinorDual_eq_conjTranspose_mul_reversed_iff {Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) (hΩ : IsAdmissibleOmega Ξ Ω) :
    (∀ ψ : Matrix (Fin 4) (Fin 1) ℂ,
      omegaSpinorDual Ξ Ω ψ = ψᴴ * weylGamma 0 * Ξ * Ω) ↔
      Commute Ω (weylGamma 0 * Ξ) := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    let e : Matrix (Fin 4) (Fin 1) ℂ := Matrix.of (fun r _ => if r = i then 1 else 0)
    have hentry := congrFun (congrFun (h e) 0) j
    rw [omegaSpinorDual_eq_conjTranspose_mul hΞ hΩ e] at hentry
    have hlhs : eᴴ * Ω * weylGamma 0 * Ξ = eᴴ * (Ω * (weylGamma 0 * Ξ)) := by
      simp only [Matrix.mul_assoc]
    have hrhs : eᴴ * weylGamma 0 * Ξ * Ω = eᴴ * ((weylGamma 0 * Ξ) * Ω) := by
      simp only [Matrix.mul_assoc]
    rw [hlhs, hrhs] at hentry
    simpa [e, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_ite_eq'] using hentry
  · intro hcomm ψ
    calc
      omegaSpinorDual Ξ Ω ψ = ψᴴ * (Ω * (weylGamma 0 * Ξ)) := by
          rw [omegaSpinorDual_eq_conjTranspose_mul hΞ hΩ ψ]
          simp only [Matrix.mul_assoc]
      _ = ψᴴ * ((weylGamma 0 * Ξ) * Ω) := by rw [hcomm.eq]
      _ = ψᴴ * weylGamma 0 * Ξ * Ω := by simp only [Matrix.mul_assoc]

/-- Restricted repair of the second equality in Equation (4) (`\eqref{dualmap}`):
when `Ω` additionally commutes with `γ^0 Ξ`, `omegaSpinorDual Ξ Ω ψ = ψᴴ γ^0 Ξ Ω`. -/
theorem omegaSpinorDual_eq_conjTranspose_mul_of_commute {Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) (hΩ : IsAdmissibleOmega Ξ Ω)
    (hcomm : Commute Ω (weylGamma 0 * Ξ)) (ψ : Matrix (Fin 4) (Fin 1) ℂ) :
    omegaSpinorDual Ξ Ω ψ = ψᴴ * weylGamma 0 * Ξ * Ω :=
  (omegaSpinorDual_eq_conjTranspose_mul_reversed_iff hΞ hΩ).mpr hcomm ψ

/-- Counterexample refuting the unconditioned second equality in Equation (4) (`\label{dualmap}`,
lines 379–380) under all standing hypotheses (`IsReferenceDualMatrix Ξ`, `IsUnit Ω`,
`IsAdmissibleOmega Ξ Ω`): at `Ξ = 1`, `Ω = γ^1`, `ψ = e₀`, `(Ω γ^0 Ξ ψ)ᴴ ≠ ψᴴ γ^0 Ξ Ω`. -/
theorem omegaSpinorDual_eq_conjTranspose_reversed_counterexample :
    ∃ (Ξ Ω : Matrix (Fin 4) (Fin 4) ℂ) (ψ : Matrix (Fin 4) (Fin 1) ℂ),
      IsReferenceDualMatrix Ξ ∧ IsUnit Ω ∧ IsAdmissibleOmega Ξ Ω ∧
        omegaSpinorDual Ξ Ω ψ ≠ ψᴴ * weylGamma 0 * Ξ * Ω := by
  let Ξ : Matrix (Fin 4) (Fin 4) ℂ := 1
  let Ω : Matrix (Fin 4) (Fin 4) ℂ := weylGamma 1
  let ψ : Matrix (Fin 4) (Fin 1) ℂ := Matrix.of (fun i _ => if i = 0 then 1 else 0)
  have hΞ : IsReferenceDualMatrix Ξ :=
    { mul_self := one_mul 1
      conjTranspose_eq := by simp [Ξ] }
  have hΩsq : Ω * Ω = -1 := by
    have hac := weylGamma_anticomm (1 : Fin 4) 1
    rw [TauCeti.realCliffordWeight_of_le (by decide)] at hac
    simp only [↓reduceIte] at hac
    have h2 : (2 : ℂ) • (Ω * Ω) = (2 : ℂ) • (-1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      calc
        (2 : ℂ) • (Ω * Ω) = Ω * Ω + Ω * Ω := two_smul ℂ _
        _ = (2 * ((-1 : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := hac
        _ = (2 : ℂ) • (-1 : Matrix (Fin 4) (Fin 4) ℂ) := by
              ext i j
              fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
    exact smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h2
  have hunit : IsUnit Ω :=
    ⟨⟨Ω, -Ω, by rw [mul_neg, hΩsq, neg_neg], by rw [neg_mul, hΩsq, neg_neg]⟩, rfl⟩
  have hadm : IsAdmissibleOmega Ξ Ω := by
    rw [isAdmissibleOmega_def]
    have hconj := weylGammaZero_mul_conjTranspose_mul_weylGammaZero 1
    have hconj' : (weylGamma 1)ᴴ = weylGamma 0 * weylGamma 1 * weylGamma 0 := by
      calc
        (weylGamma 1)ᴴ
            = weylGamma 0 * (weylGamma 0 * (weylGamma 1)ᴴ * weylGamma 0) * weylGamma 0 := by
                simp [mul_assoc, weylGamma_zero_mul_mul]
        _ = weylGamma 0 * weylGamma 1 * weylGamma 0 := by rw [hconj]
    simpa [Ξ, Ω] using hconj'
  refine ⟨Ξ, Ω, ψ, hΞ, hunit, hadm, ?_⟩
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  rw [omegaSpinorDual_eq_conjTranspose_mul hΞ hadm ψ] at h01
  simp [Ξ, Ω, ψ, weylGamma_def, pauliOne_def, Matrix.mul_apply, Fin.sum_univ_four] at h01
  norm_num at h01

/-! ### Theorem 3.1: Group closure if and only if pairwise commutation -/

/-- Conjugation by `γ^0 Ξ` is a left inverse to `tauXi Ξ` when `Ξ² = I_4`. -/
theorem tauXi_left_inv {Ξ : Matrix (Fin 4) (Fin 4) ℂ} (hΞ : IsReferenceDualMatrix Ξ)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    weylGamma 0 * Ξ * tauXi Ξ X * Ξ * weylGamma 0 = X := by
  calc
    weylGamma 0 * Ξ * tauXi Ξ X * Ξ * weylGamma 0
        = (weylGamma 0 * (Ξ * Ξ) * weylGamma 0) * X *
            (weylGamma 0 * (Ξ * Ξ) * weylGamma 0) := by
          simp only [tauXi_def, mul_assoc]
    _ = (weylGamma 0 * 1 * weylGamma 0) * X * (weylGamma 0 * 1 * weylGamma 0) := by
          rw [hΞ.mul_self]
    _ = X := by simp

/-- `tauXi Ξ` is injective when `Ξ² = I_4`. -/
theorem tauXi_injective {Ξ : Matrix (Fin 4) (Fin 4) ℂ} (hΞ : IsReferenceDualMatrix Ξ) :
    Function.Injective (tauXi Ξ) := by
  intro X Y h
  have h' := congrArg (fun M => weylGamma 0 * Ξ * M * Ξ * weylGamma 0) h
  simpa only [tauXi_left_inv hΞ] using h'

/-- `tauXi Ξ` preserves matrix multiplication when `Ξ² = I_4`. -/
theorem tauXi_mul {Ξ : Matrix (Fin 4) (Fin 4) ℂ} (hΞ : IsReferenceDualMatrix Ξ)
    (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    tauXi Ξ (X * Y) = tauXi Ξ X * tauXi Ξ Y := by
  symm
  calc
    tauXi Ξ X * tauXi Ξ Y
        = (Ξ * weylGamma 0 * X) * (weylGamma 0 * (Ξ * Ξ) * weylGamma 0) *
            (Y * weylGamma 0 * Ξ) := by
          simp only [tauXi_def, mul_assoc]
    _ = (Ξ * weylGamma 0 * X) * (weylGamma 0 * 1 * weylGamma 0) * (Y * weylGamma 0 * Ξ) := by
          rw [hΞ.mul_self]
    _ = Ξ * weylGamma 0 * (X * Y) * weylGamma 0 * Ξ := by
          simp only [mul_one, weylGamma_zero_mul_self, mul_assoc]
    _ = tauXi Ξ (X * Y) := rfl

/-- `tauXi Ξ` fixes `1` when `Ξ² = I_4`. -/
theorem tauXi_one {Ξ : Matrix (Fin 4) (Fin 4) ℂ} (hΞ : IsReferenceDualMatrix Ξ) :
    tauXi Ξ 1 = 1 := by
  calc
    tauXi Ξ 1 = Ξ * (weylGamma 0 * weylGamma 0) * Ξ := by
          simp only [tauXi_def, mul_one, mul_assoc]
    _ = Ξ * Ξ := by rw [weylGamma_zero_mul_self, mul_one]
    _ = 1 := hΞ.mul_self

/-- The identity matrix `I_4` is always an admissible dual mapping (`Δ = Ξ`). -/
theorem isAdmissibleOmega_one {Ξ : Matrix (Fin 4) (Fin 4) ℂ} (hΞ : IsReferenceDualMatrix Ξ) :
    IsAdmissibleOmega Ξ 1 := by
  rw [isAdmissibleOmega_iff_tauXi, Matrix.conjTranspose_one, tauXi_one hΞ]

/-- The inverse of an admissible invertible dual mapping is admissible (Theorem 3.1). -/
theorem isAdmissibleOmega_inv {Ξ : Matrix (Fin 4) (Fin 4) ℂ} (hΞ : IsReferenceDualMatrix Ξ)
    {g : Matrix.GeneralLinearGroup (Fin 4) ℂ} (hg : IsAdmissibleOmega Ξ g.1) :
    IsAdmissibleOmega Ξ (g⁻¹).1 := by
  have hinv_left : (g⁻¹).1 * g.1 = 1 := Units.inv_mul g
  have hinv_right : g.1 * (g⁻¹).1 = 1 := Units.mul_inv g
  have h1 : (g⁻¹).1ᴴ * g.1ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hinv_right, Matrix.conjTranspose_one]
  have h2 : tauXi Ξ (g⁻¹).1 * g.1ᴴ = 1 := by
    rw [hg, ← tauXi_mul hΞ, hinv_left, tauXi_one hΞ]
  have hunit : IsUnit g.1ᴴ := by
    refine ⟨⟨g.1ᴴ, (g⁻¹).1ᴴ, ?_, h1⟩, rfl⟩
    rw [← Matrix.conjTranspose_mul, hinv_left, Matrix.conjTranspose_one]
  rw [isAdmissibleOmega_iff_tauXi]
  exact hunit.mul_right_cancel (h1.trans h2.symm)

/-- **Theorem 3.1 (pairwise closure criterion)**: Given admissible dual mappings `Ω₁, Ω₂`,
their product `Ω₁ Ω₂` is admissible if and only if `Ω₁` and `Ω₂` commute (`Ω₁ Ω₂ = Ω₂ Ω₁`). -/
theorem isAdmissibleOmega_mul_iff_commute {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) {Ω₁ Ω₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (h₁ : IsAdmissibleOmega Ξ Ω₁) (h₂ : IsAdmissibleOmega Ξ Ω₂) :
    IsAdmissibleOmega Ξ (Ω₁ * Ω₂) ↔ Commute Ω₁ Ω₂ := by
  rw [isAdmissibleOmega_iff_tauXi, Matrix.conjTranspose_mul, h₁, h₂, ← tauXi_mul hΞ]
  constructor
  · intro h
    exact (tauXi_injective hΞ h).symm
  · intro hcomm
    rw [hcomm.eq]

/-- Equivalent commutation condition `Δ₁ Ξ Δ₂ = Δ₂ Ξ Δ₁` in terms of `Δ = γ^0 Ω γ^0 Ξ`
(Section 3, line 440). -/
theorem commute_iff_delta_commute {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) (Ω₁ Ω₂ : Matrix (Fin 4) (Fin 4) ℂ) :
    Commute Ω₁ Ω₂ ↔
      deltaOfOmega Ξ Ω₁ * Ξ * deltaOfOmega Ξ Ω₂ =
        deltaOfOmega Ξ Ω₂ * Ξ * deltaOfOmega Ξ Ω₁ := by
  have h12 : deltaOfOmega Ξ Ω₁ * Ξ * deltaOfOmega Ξ Ω₂ =
      weylGamma 0 * (Ω₁ * Ω₂) * weylGamma 0 * Ξ := by
    simp [deltaOfOmega, mul_assoc, weylGamma_zero_mul_mul, hΞ.mul_self]
  have h21 : deltaOfOmega Ξ Ω₂ * Ξ * deltaOfOmega Ξ Ω₁ =
      weylGamma 0 * (Ω₂ * Ω₁) * weylGamma 0 * Ξ := by
    simp [deltaOfOmega, mul_assoc, weylGamma_zero_mul_mul, hΞ.mul_self]
  rw [h12, h21]
  constructor
  · intro hcomm
    rw [hcomm.eq]
  · intro h
    have h' := congrArg (fun M => weylGamma 0 * M * Ξ * weylGamma 0) h
    simp only [mul_assoc, weylGamma_zero_mul_mul, weylGamma_zero_mul_self, hΞ.mul_self, mul_one]
      at h'
    exact h'

/-- Predicate stating that a subgroup `G_Ω ≤ GL(4, ℂ)` consists entirely of admissible dual
mappings with respect to `Ξ`. -/
def IsAdmissibleOmegaSubgroup (Ξ : Matrix (Fin 4) (Fin 4) ℂ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ)) : Prop :=
  ∀ g ∈ G, IsAdmissibleOmega Ξ g.1

/-- Definition of `IsAdmissibleOmegaSubgroup`. -/
theorem isAdmissibleOmegaSubgroup_def (Ξ : Matrix (Fin 4) (Fin 4) ℂ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ)) :
    IsAdmissibleOmegaSubgroup Ξ G ↔ ∀ g ∈ G, IsAdmissibleOmega Ξ g.1 := by rfl

/-- Every admissible `G_Ω` subgroup of `GL(4, ℂ)` is Abelian (Theorem 3.1). -/
theorem isAdmissibleOmegaSubgroup_commute {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) {G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ)}
    (hG : IsAdmissibleOmegaSubgroup Ξ G) {g₁ g₂ : Matrix.GeneralLinearGroup (Fin 4) ℂ}
    (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) :
    Commute g₁ g₂ := by
  have hprod : IsAdmissibleOmega Ξ (g₁ * g₂).1 := hG (g₁ * g₂) (G.mul_mem hg₁ hg₂)
  have hcomm : Commute g₁.1 g₂.1 :=
    (isAdmissibleOmega_mul_iff_commute hΞ (hG g₁ hg₁) (hG g₂ hg₂)).mp hprod
  exact Units.ext hcomm.eq

/-- **Theorem 3.1 (subgroup generation characterization)**: Given a set `S ⊆ GL(4, ℂ)` of
admissible dual mappings, the subgroup `⟨S⟩ ≤ GL(4, ℂ)` is an admissible `G_Ω` group if and only
if the generators in `S` pairwise commute. -/
theorem isAdmissibleOmegaSubgroup_closure_iff {Ξ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΞ : IsReferenceDualMatrix Ξ) {S : Set (Matrix.GeneralLinearGroup (Fin 4) ℂ)}
    (hS : ∀ g ∈ S, IsAdmissibleOmega Ξ g.1) :
    IsAdmissibleOmegaSubgroup Ξ (Subgroup.closure S) ↔
      ∀ g₁ ∈ S, ∀ g₂ ∈ S, Commute g₁ g₂ := by
  constructor
  · intro hG g₁ hg₁ g₂ hg₂
    exact isAdmissibleOmegaSubgroup_commute hΞ hG
      (Subgroup.subset_closure hg₁) (Subgroup.subset_closure hg₂)
  · intro hcomm
    have hcomm_closure : ∀ a ∈ Subgroup.closure S, ∀ b ∈ Subgroup.closure S, Commute a b := by
      intro a ha b hb
      induction ha using Subgroup.closure_induction with
      | mem x hx =>
        induction hb using Subgroup.closure_induction with
        | mem y hy => exact hcomm x hx y hy
        | one => exact Commute.one_right x
        | mul y z _ _ ihy ihz => exact ihy.mul_right ihz
        | inv y _ ihy => exact ihy.inv_right
      | one => exact Commute.one_left b
      | mul x y _ _ ihx ihy => exact ihx.mul_left ihy
      | inv x _ ihx => exact ihx.inv_left
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hS x hx
    | one => exact isAdmissibleOmega_one hΞ
    | mul x y hx hy ihx ihy =>
      rw [Units.val_mul]
      exact (isAdmissibleOmega_mul_iff_commute hΞ ihx ihy).mpr
        (congrArg Units.val (hcomm_closure x hx y hy).eq)
    | inv x _ ihx => exact isAdmissibleOmega_inv hΞ ihx

/-- Standing-hypothesis non-vacuity for Section 3: there exists a non-identity reference dual
matrix `Ξ = γ^0` and a nontrivial admissible group `G_Ω ≤ GL(4, ℂ)`. -/
theorem isAdmissibleOmegaSubgroup_nonvacuity :
    ∃ (Ξ : Matrix (Fin 4) (Fin 4) ℂ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ)),
      Ξ ≠ 1 ∧ IsReferenceDualMatrix Ξ ∧ IsAdmissibleOmegaSubgroup Ξ G ∧
        ∃ g ∈ G, g ≠ 1 := by
  let g₀ : Matrix.GeneralLinearGroup (Fin 4) ℂ :=
    ⟨weylGamma 0, weylGamma 0, weylGamma_zero_mul_self, weylGamma_zero_mul_self⟩
  have hΞ : IsReferenceDualMatrix (weylGamma 0) :=
    { mul_self := weylGamma_zero_mul_self
      conjTranspose_eq := by
        rw [weylGamma_zero_conjTranspose, mul_assoc, weylGamma_zero_mul_self, mul_one] }
  have hΞ_ne : weylGamma 0 ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [weylGamma_zero_eq] at this
  have hadm : IsAdmissibleOmega (weylGamma 0) g₀.1 := by
    rw [isAdmissibleOmega_def]
    simp [g₀]
  let G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ) := Subgroup.closure {g₀}
  have hG : IsAdmissibleOmegaSubgroup (weylGamma 0) G := by
    rw [isAdmissibleOmegaSubgroup_closure_iff hΞ]
    · intro a ha b hb
      simp only [Set.mem_singleton_iff] at ha hb
      rw [ha, hb]
    · intro a ha
      simp only [Set.mem_singleton_iff] at ha
      rw [ha]
      exact hadm
  have hg₀_ne : g₀ ≠ 1 := fun h => hΞ_ne (congrArg Units.val h)
  exact ⟨weylGamma 0, G, hΞ_ne, hΞ, hG, g₀, Subgroup.subset_closure rfl, hg₀_ne⟩

/-! ### `Ω`-Equivalence Classes (Equations (6)–(7)) -/

/-- Two spinors `ψ₁, ψ₂ : Fin 4 → ℂ` are `Ω`-equivalent with respect to `G_Ω ≤ GL(4, ℂ)`
(`ψ₁ ~_Ω ψ₂`) if `g • ψ₁ = ψ₂` for some `g ∈ G_Ω` (Equation (6)). -/
def OmegaEquiv (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ))
    (ψ₁ ψ₂ : Fin 4 → ℂ) : Prop :=
  ∃ g : G, (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) • ψ₁ = ψ₂

/-- Definition of `OmegaEquiv`. -/
theorem omegaEquiv_def (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ))
    (ψ₁ ψ₂ : Fin 4 → ℂ) :
    OmegaEquiv G ψ₁ ψ₂ ↔ ∃ g : G, (g : Matrix.GeneralLinearGroup (Fin 4) ℂ) • ψ₁ = ψ₂ := by rfl

/-- `OmegaEquiv G` is an equivalence relation on spinors (Section 3). -/
theorem omegaEquiv_equivalence (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ)) :
    Equivalence (OmegaEquiv G) where
  refl ψ := ⟨1, one_smul _ ψ⟩
  symm := by
    rintro ψ₁ ψ₂ ⟨g, rfl⟩
    exact ⟨g⁻¹, inv_smul_smul g ψ₁⟩
  trans := by
    rintro ψ₁ ψ₂ ψ₃ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
    exact ⟨g₂ * g₁, mul_smul g₂ g₁ ψ₁⟩

/-- The `Ω`-equivalence class `[ψ]_Ω = { g_Ω • ψ | g_Ω ∈ G_Ω }` (Equation (7)). -/
def omegaEquivClass (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ))
    (ψ : Fin 4 → ℂ) : Set (Fin 4 → ℂ) :=
  MulAction.orbit G ψ

/-- Definition of `omegaEquivClass`. -/
theorem omegaEquivClass_def (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ))
    (ψ : Fin 4 → ℂ) :
    omegaEquivClass G ψ = MulAction.orbit G ψ := by rfl

/-- Membership in `omegaEquivClass G ψ` is equivalent to `OmegaEquiv G ψ φ`. -/
@[simp]
theorem mem_omegaEquivClass_iff (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ))
    (ψ φ : Fin 4 → ℂ) :
    φ ∈ omegaEquivClass G ψ ↔ OmegaEquiv G ψ φ := by
  rw [omegaEquivClass_def, omegaEquiv_def]
  rfl

/-- Larger `G_Ω` groups produce coarser `Ω`-equivalence relations (Section 5, line 639):
if `H ≤ G`, then `ψ₁ ~_H ψ₂` implies `ψ₁ ~_G ψ₂`. -/
theorem omegaEquiv_of_le {H G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℂ)}
    (hHG : H ≤ G) {ψ₁ ψ₂ : Fin 4 → ℂ} (h : OmegaEquiv H ψ₁ ψ₂) :
    OmegaEquiv G ψ₁ ψ₂ := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := h
  exact ⟨⟨g, hHG hg⟩, rfl⟩

end Papers.arxiv_2512_00238
