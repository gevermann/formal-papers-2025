module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Oleksandr Bobrovnikov, Noah
   Palmer, Daniel Abramowicz, Efim Pelinovsky, "Separation of the initial conditions in the
   inverse problem for 1D non-linear tsunami wave run-up theory", arXiv:2502.07793,
   https://arxiv.org/abs/2502.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07793.GaussianSpectralProfile
public import Papers.arxiv_2502_07793.ShorelineKinematics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Set.Function
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Global Non-Breaking Carrier–Greenspan Inversion and Gaussian Tsunami Wave Witness

Establishes global non-breaking Carrier–Greenspan hodograph inversion on `(0, ∞) × ℝ` via
contraction of the nonlinear coordinate perturbation and the `C^1` inverse function theorem, and
combines it with the forward Fourier–Bessel representation for `gaussianHodographProfile` to
construct a classical non-breaking `C^1` shallow-water tsunami wave with non-vanishing initial
surface displacement and flow velocity for Alexei Rybkin, Oleksandr Bobrovnikov, Noah Palmer,
Daniel Abramowicz, and Efim Pelinovsky, *Separation of the initial conditions in the inverse
problem for 1D non-linear tsunami wave run-up theory* (`arXiv:2502.07793`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2502_07793.cgtInverseOnWet`,
  `Papers.arxiv_2502_07793.physicalEtaFromHodograph`,
  `Papers.arxiv_2502_07793.physicalUFromHodograph`:
  global inverse map of `cgtInverse ψ φ` on `{q : ℝ × ℝ | 0 < q.1}` and induced physical fields.
* `Papers.arxiv_2502_07793.cgtInverseJacobian_ge_half_of_small_bounds`,
  `Papers.arxiv_2502_07793.injOn_cgtInverse_of_small_bounds`,
  `Papers.arxiv_2502_07793.global_cgt_inversion_of_small_bounds`:
  uniform Jacobian bound `≥ 1 / 2`, delayed-time coercivity `≥ 3 / 4`, global injectivity, openness
  of `Ω_wet`, `C^1` shallow-water satisfaction, and `t = 0` linkage along `initialCurve φ`.
* `Papers.arxiv_2502_07793.exists_gaussian_forward_small_bounds`,
  `Papers.arxiv_2502_07793.exists_nonbreaking_gaussian_tsunami_wave`:
  existence of non-breaking Gaussian shallow-water waves with both `η₀` and `u₀` non-zero on `X₀`.

## Source correspondence

Supports Section 2 (`\label{sec:model}`, `\eqref{SWE}`, `\eqref{phys_ic}`), Section 3
(`\label{sec:solToFp}`, `\eqref{CG}`, `\eqref{eq:hyp}`, `\eqref{eq:wave}`, `\eqref{psisol}`,
`\eqref{phisol}`), Section 5, and Section 6 of
`arXiv:2502.07793`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2502_07793

/-! ### 1. Global Non-Breaking Carrier–Greenspan Inversion on `(0, ∞) × ℝ` -/

/-- Inverse coordinate map `Function.invFunOn (cgtInverse ψ φ) {q : ℝ × ℝ | 0 < q.1}` recovering
hodograph coordinates `(σ, τ)` from wet physical spacetime coordinates `(x, t)`. -/
def cgtInverseOnWet (ψ φ : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  Function.invFunOn (cgtInverse ψ φ) {q : ℝ × ℝ | 0 < q.1} p

/-- Definitional unfolding of `cgtInverseOnWet`. -/
theorem cgtInverseOnWet_def (ψ φ : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    cgtInverseOnWet ψ φ p = Function.invFunOn (cgtInverse ψ φ) {q : ℝ × ℝ | 0 < q.1} p := rfl

/-- Physical surface displacement `η(x, t)` induced on the wet physical domain by hodograph fields
`(ψ, φ)` via `cgtInverseOnWet`. -/
def physicalEtaFromHodograph (ψ φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  etaFromHodograph ψ φ (cgtInverseOnWet ψ φ (x, t)).1 (cgtInverseOnWet ψ φ (x, t)).2

/-- Definitional unfolding of `physicalEtaFromHodograph`. -/
theorem physicalEtaFromHodograph_def (ψ φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    physicalEtaFromHodograph ψ φ x t =
      etaFromHodograph ψ φ (cgtInverseOnWet ψ φ (x, t)).1 (cgtInverseOnWet ψ φ (x, t)).2 := rfl

@[simp, grind =]
theorem physicalEtaFromHodograph_apply (ψ φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    physicalEtaFromHodograph ψ φ x t =
      etaFromHodograph ψ φ (cgtInverseOnWet ψ φ (x, t)).1 (cgtInverseOnWet ψ φ (x, t)).2 := rfl

/-- Physical flow velocity `u(x, t)` induced on the wet physical domain by hodograph fields
`(ψ, φ)` via `cgtInverseOnWet`. -/
def physicalUFromHodograph (ψ φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  φ (cgtInverseOnWet ψ φ (x, t)).1 (cgtInverseOnWet ψ φ (x, t)).2

/-- Definitional unfolding of `physicalUFromHodograph`. -/
theorem physicalUFromHodograph_def (ψ φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    physicalUFromHodograph ψ φ x t =
      φ (cgtInverseOnWet ψ φ (x, t)).1 (cgtInverseOnWet ψ φ (x, t)).2 := rfl

@[simp, grind =]
theorem physicalUFromHodograph_apply (ψ φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    physicalUFromHodograph ψ φ x t =
      φ (cgtInverseOnWet ψ φ (x, t)).1 (cgtInverseOnWet ψ φ (x, t)).2 := rfl

private lemma abs_neg_add_mul_le_17_256 {a b c : ℝ}
    (ha : |a| ≤ 1 / 16) (hb : |b| ≤ 1 / 16) (hc : |c| ≤ 1 / 16) :
    |-a + b * c| ≤ 17 / 256 := by
  calc |-a + b * c| ≤ |-a| + |b * c| := abs_add_le _ _
    _ = |a| + |b| * |c| := by rw [abs_neg, abs_mul]
    _ ≤ 1 / 16 + (1 / 16) * (1 / 16) := by gcongr
    _ = 17 / 256 := by norm_num

/-- Uniform `1 / 16` bounds on `φ` and the first partial derivatives of `(ψ, φ)` on `(0, ∞) × ℝ`
guarantee uniform Jacobian positivity `1 / 2 ≤ cgtInverseJacobian ψ φ σ τ` and delayed-time
monotonicity `3 / 4 ≤ 1 + ∂_τ φ(σ, τ)`. -/
theorem cgtInverseJacobian_ge_half_of_small_bounds {ψ φ : ℝ → ℝ → ℝ}
    (hφ_bd : ∀ σ > 0, ∀ τ : ℝ, |φ σ τ| ≤ 1 / 16)
    (hψσ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun s ↦ ψ s τ) σ| ≤ 1 / 16)
    (hψτ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun t ↦ ψ σ t) τ| ≤ 1 / 16)
    (hφσ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun s ↦ φ s τ) σ| ≤ 1 / 16)
    (hφτ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun t ↦ φ σ t) τ| ≤ 1 / 16) :
    ∀ σ > 0, ∀ τ : ℝ,
      1 / 2 ≤ cgtInverseJacobian ψ φ σ τ ∧ 3 / 4 ≤ 1 + deriv (fun t ↦ φ σ t) τ := by
  intro σ hσ τ
  rw [cgtInverseJacobian_def]
  have hm1 : |φ σ τ * deriv (fun s ↦ φ s τ) σ| ≤ 1 / 256 := by
    rw [abs_mul]
    exact (mul_le_mul (hφ_bd σ hσ τ) (hφσ_bd σ hσ τ) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  have hm2 : |(-deriv (fun t ↦ ψ σ t) τ + φ σ τ * deriv (fun t ↦ φ σ t) τ) *
      deriv (fun s ↦ φ s τ) σ| ≤ 17 / 4096 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_neg_add_mul_le_17_256 (hψτ_bd σ hσ τ) (hφ_bd σ hσ τ) (hφτ_bd σ hσ τ))
      (hφσ_bd σ hσ τ) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  obtain ⟨_, hψσ_hi⟩ := abs_le.mp (hψσ_bd σ hσ τ)
  obtain ⟨hφτ_lo, _⟩ := abs_le.mp (hφτ_bd σ hσ τ)
  obtain ⟨hm1_lo, _⟩ := abs_le.mp hm1
  obtain ⟨_, hm2_hi⟩ := abs_le.mp hm2
  have hprod : (239 / 256 : ℝ) * (15 / 16) ≤
      (1 - deriv (fun s ↦ ψ s τ) σ + φ σ τ * deriv (fun s ↦ φ s τ) σ) *
        (1 + deriv (fun t ↦ φ σ t) τ) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma hasFDerivAt_uncurry_at {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (deriv (fun x' ↦ f x' y) x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun y' ↦ f x y') y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have h1 : deriv (fun x' ↦ f x' y) x = fderiv ℝ (Function.uncurry f) (x, y) (1, 0) := by
    simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using
      (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)).hasDerivAt.deriv
  have h2 : deriv (fun y' ↦ f x y') y = fderiv ℝ (Function.uncurry f) (x, y) (0, 1) := by
    simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using
      (hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).hasDerivAt.deriv
  have heq : fderiv ℝ (Function.uncurry f) (x, y) =
      deriv (fun x' ↦ f x' y) x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun y' ↦ f x y') y • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by
      have hd : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hd, map_add, map_smul, map_smul]; simp [← h1, ← h2]; ring
  exact heq ▸ hf.hasFDerivAt

private def cgtPerturbation (ψ φ : ℝ → ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-ψ q.1 q.2 + φ q.1 q.2 ^ 2 / 2, φ q.1 q.2)

private lemma cgtInverse_eq_add_perturbation (ψ φ : ℝ → ℝ → ℝ) (q : ℝ × ℝ) :
    cgtInverse ψ φ q = q + cgtPerturbation ψ φ q := by
  ext
  · rw [cgtInverse_def]; dsimp only [cgtPerturbation, Prod.fst_add]; ring
  · rw [cgtInverse_def]; dsimp only [cgtPerturbation, Prod.snd_add]

private lemma hasFDerivAt_cgtPerturbation {ψ φ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ))
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ)) :
    let g_σ := -deriv (fun s ↦ ψ s τ) σ + φ σ τ * deriv (fun s ↦ φ s τ) σ
    let g_τ := -deriv (fun t ↦ ψ σ t) τ + φ σ τ * deriv (fun t ↦ φ σ t) τ
    let h_σ := deriv (fun s ↦ φ s τ) σ
    let h_τ := deriv (fun t ↦ φ σ t) τ
    HasFDerivAt (cgtPerturbation ψ φ)
      ((g_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + g_τ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (h_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + h_τ • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (σ, τ) := by
  intro g_σ g_τ h_σ h_τ
  have hψ_clm := hasFDerivAt_uncurry_at hψ
  have hφ_clm := hasFDerivAt_uncurry_at hφ
  have hφ_sq : HasFDerivAt (fun q : ℝ × ℝ ↦ φ q.1 q.2 ^ 2 / 2)
      ((φ σ τ * deriv (fun s ↦ φ s τ) σ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (φ σ τ * deriv (fun t ↦ φ σ t) τ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, τ) := by
    have hcomp : HasFDerivAt (fun q : ℝ × ℝ ↦ φ q.1 q.2 ^ 2 / 2)
        (((2 : ℕ) * φ σ τ ^ (2 - 1) / 2) •
          (deriv (fun s ↦ φ s τ) σ • ContinuousLinearMap.fst ℝ ℝ ℝ +
            deriv (fun t ↦ φ σ t) τ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (σ, τ) := by
      simpa [Function.comp_def] using
        ((hasDerivAt_pow 2 (φ σ τ)).div_const 2).comp_hasFDerivAt (σ, τ) hφ_clm
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp; ring)
  exact ((hψ_clm.neg.fun_add hφ_sq).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [g_σ, g_τ]; ring)).prodMk hφ_clm

/-- Global injectivity of `cgtInverse ψ φ` on the wet hodograph half-plane
`{q : ℝ × ℝ | 0 < q.1}` under `C^1` regularity and uniform `1 / 16` bounds. -/
theorem injOn_cgtInverse_of_small_bounds {ψ φ : ℝ → ℝ → ℝ}
    (hψ_cd : ContDiffOn ℝ 1 (Function.uncurry ψ) {q : ℝ × ℝ | 0 < q.1})
    (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) {q : ℝ × ℝ | 0 < q.1})
    (hφ_bd : ∀ σ > 0, ∀ τ : ℝ, |φ σ τ| ≤ 1 / 16)
    (hψσ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun s ↦ ψ s τ) σ| ≤ 1 / 16)
    (hψτ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun t ↦ ψ σ t) τ| ≤ 1 / 16)
    (hφσ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun s ↦ φ s τ) σ| ≤ 1 / 16)
    (hφτ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun t ↦ φ σ t) τ| ≤ 1 / 16) :
    Set.InjOn (cgtInverse ψ φ) {q : ℝ × ℝ | 0 < q.1} := by
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hU_eq : U = Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := by ext ⟨s, t⟩; simp [U]
  have hU_conv : Convex ℝ U := hU_eq ▸ (convex_Ioi (0 : ℝ)).prod convex_univ
  have hg_fderiv : ∀ q ∈ U, DifferentiableAt ℝ (cgtPerturbation ψ φ) q ∧
      ‖fderiv ℝ (cgtPerturbation ψ φ) q‖ ≤ 1 / 2 := by
    rintro ⟨σ, τ⟩ hq
    have hσ : 0 < σ := hq
    have hψ_diff := ((hψ_cd (σ, τ) hq).contDiffAt (hU_open.mem_nhds hq)).differentiableAt
      one_ne_zero
    have hφ_diff := ((hφ_cd (σ, τ) hq).contDiffAt (hU_open.mem_nhds hq)).differentiableAt
      one_ne_zero
    have hfd := hasFDerivAt_cgtPerturbation hψ_diff hφ_diff
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ⟨dx, dy⟩ ↦ ?_
    have hdx : |dx| ≤ ‖(dx, dy)‖ := by rw [Prod.norm_mk, Real.norm_eq_abs]; exact le_max_left _ _
    have hdy : |dy| ≤ ‖(dx, dy)‖ := by rw [Prod.norm_mk, Real.norm_eq_abs]; exact le_max_right _ _
    have hn_nn : 0 ≤ ‖(dx, dy)‖ := norm_nonneg _
    have hgσ := abs_neg_add_mul_le_17_256 (hψσ_bd σ hσ τ) (hφ_bd σ hσ τ) (hφσ_bd σ hσ τ)
    have hgτ := abs_neg_add_mul_le_17_256 (hψτ_bd σ hσ τ) (hφ_bd σ hσ τ) (hφτ_bd σ hσ τ)
    simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Prod.norm_mk, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · calc |(-deriv (fun s ↦ ψ s τ) σ + φ σ τ * deriv (fun s ↦ φ s τ) σ) * dx +
              (-deriv (fun t ↦ ψ σ t) τ + φ σ τ * deriv (fun t ↦ φ σ t) τ) * dy|
          ≤ |-deriv (fun s ↦ ψ s τ) σ + φ σ τ * deriv (fun s ↦ φ s τ) σ| * |dx| +
              |-deriv (fun t ↦ ψ σ t) τ + φ σ τ * deriv (fun t ↦ φ σ t) τ| * |dy| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ (17 / 256) * ‖(dx, dy)‖ + (17 / 256) * ‖(dx, dy)‖ := by gcongr
        _ ≤ 1 / 2 * ‖(dx, dy)‖ := by linarith
    · calc |deriv (fun s ↦ φ s τ) σ * dx + deriv (fun t ↦ φ σ t) τ * dy|
          ≤ |deriv (fun s ↦ φ s τ) σ| * |dx| + |deriv (fun t ↦ φ σ t) τ| * |dy| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ (1 / 16) * ‖(dx, dy)‖ + (1 / 16) * ‖(dx, dy)‖ := by
            gcongr; exacts [hφσ_bd σ hσ τ, hφτ_bd σ hσ τ]
        _ ≤ 1 / 2 * ‖(dx, dy)‖ := by linarith
  intro q₁ hq₁ q₂ hq₂ heq
  have hlip : ‖cgtPerturbation ψ φ q₁ - cgtPerturbation ψ φ q₂‖ ≤ (1 / 2) * ‖q₁ - q₂‖ :=
    hU_conv.norm_image_sub_le_of_norm_fderiv_le (fun q hq ↦ (hg_fderiv q hq).1)
      (fun q hq ↦ (hg_fderiv q hq).2) hq₂ hq₁
  rw [cgtInverse_eq_add_perturbation, cgtInverse_eq_add_perturbation] at heq
  have hsub : q₁ - q₂ = -(cgtPerturbation ψ φ q₁ - cgtPerturbation ψ φ q₂) := by
    ext
    · have h1 := congrArg Prod.fst heq; dsimp only [Prod.fst_add, Prod.fst_sub, Prod.fst_neg] at *
      linarith
    · have h2 := congrArg Prod.snd heq; dsimp only [Prod.snd_add, Prod.snd_sub, Prod.snd_neg] at *
      linarith
  have hnorm_eq : ‖q₁ - q₂‖ = ‖cgtPerturbation ψ φ q₁ - cgtPerturbation ψ φ q₂‖ := by
    rw [hsub, norm_neg]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (q₁ - q₂)]))

private def cgtInverseLinearEquiv {ψ φ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hJ : cgtInverseJacobian ψ φ σ τ ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
  let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  let x_σ := 1 - deriv (fun s ↦ ψ s τ) σ + φ σ τ * deriv (fun s ↦ φ s τ) σ
  let x_τ := -deriv (fun t ↦ ψ σ t) τ + φ σ τ * deriv (fun t ↦ φ σ t) τ
  let t_σ := deriv (fun s ↦ φ s τ) σ
  let t_τ := 1 + deriv (fun t ↦ φ σ t) τ
  let J := cgtInverseJacobian ψ φ σ τ
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (x_σ • fst + x_τ • snd).prod (t_σ • fst + t_τ • snd)
  let Linv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((t_τ * J⁻¹) • fst + (-x_τ * J⁻¹) • snd).prod ((-t_σ * J⁻¹) • fst + (x_σ * J⁻¹) • snd)
  have hJinv : (x_σ * t_τ - x_τ * t_σ) * (cgtInverseJacobian ψ φ σ τ)⁻¹ = 1 :=
    cgtInverseJacobian_def ψ φ σ τ ▸ mul_inv_cancel₀ hJ
  ContinuousLinearEquiv.equivOfInverse L Linv
    (fun ⟨u, v⟩ ↦ by
      ext <;> simp only [L, Linv, J, fst, snd, ContinuousLinearMap.prod_apply, add_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      · linear_combination u * hJinv
      · linear_combination v * hJinv)
    (fun ⟨u, v⟩ ↦ by
      ext <;> simp only [L, Linv, J, fst, snd, ContinuousLinearMap.prod_apply, add_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      · linear_combination u * hJinv
      · linear_combination v * hJinv)

private lemma hasFDerivAt_cgtInverse_equiv {ψ φ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ))
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hJ : cgtInverseJacobian ψ φ σ τ ≠ 0) :
    HasFDerivAt (cgtInverse ψ φ)
      (cgtInverseLinearEquiv hJ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (σ, τ) := by
  have hsum := (hasFDerivAt_id (σ, τ)).add (hasFDerivAt_cgtPerturbation hψ hφ)
  have hfun : id + cgtPerturbation ψ φ = cgtInverse ψ φ :=
    funext fun q ↦ (cgtInverse_eq_add_perturbation ψ φ q).symm
  rw [hfun] at hsum
  exact hsum.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by
    ext <;> simp [cgtInverseLinearEquiv, ContinuousLinearMap.prod_apply] <;> ring)

private lemma contDiffAt_cgtInverse {ψ φ : ℝ → ℝ → ℝ} {q : ℝ × ℝ}
    (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) q)
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) q) :
    ContDiffAt ℝ 1 (cgtInverse ψ φ) q := by
  have hψ' : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ ψ p.1 p.2) q := hψ
  have hφ' : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ φ p.1 p.2) q := hφ
  have hfun : (fun p : ℝ × ℝ ↦ (p.1 - ψ p.1 p.2 + φ p.1 p.2 ^ 2 / 2, p.2 + φ p.1 p.2)) =
      cgtInverse ψ φ := funext fun p ↦ (cgtInverse_def ψ φ p).symm
  exact hfun ▸ ((contDiffAt_fst.sub hψ').add ((hφ'.pow 2).div_const 2)).prodMk
    (contDiffAt_snd.add hφ')

private lemma differentiable_tau_slice_of_contDiffOn {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) {q : ℝ × ℝ | 0 < q.1}) {σ : ℝ} (hσ : 0 < σ) :
    Differentiable ℝ (fun τ ↦ f σ τ) := fun τ ↦ by
  have hU_open : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have h_d : DifferentiableAt ℝ (Function.uncurry f) (σ, τ) :=
    ((hf (σ, τ) hσ).contDiffAt (hU_open.mem_nhds hσ)).differentiableAt one_ne_zero
  simpa [Function.comp_def] using h_d.comp τ (hasFDerivAt_prodMk_right σ τ).differentiableAt

/-- Global non-breaking Carrier–Greenspan inversion theorem on `U = {q : ℝ × ℝ | 0 < q.1}`:
if `(ψ, φ)` is `C^1` on `U`, satisfies `SatisfiesHodographSystemOn m ψ φ U`, and obeys uniform
`1 / 16` bounds on `φ` and all first partial derivatives on `(0, ∞) × ℝ`, then `cgtInverse ψ φ`
maps `U` diffeomorphically onto an open wet physical spacetime domain `Ω_wet` on which the induced
fields `(η, u)` are `C^1`, satisfy `SatisfiesShallowWaterOn m η u Ω_wet` with positive total depth
`x + η(x, t) > 0`, and link bijectively along `initialCurve φ` to the wet `t = 0` slice `X₀`. -/
theorem global_cgt_inversion_of_small_bounds {m : ℝ} {ψ φ : ℝ → ℝ → ℝ}
    (hψ_cd : ContDiffOn ℝ 1 (Function.uncurry ψ) {q : ℝ × ℝ | 0 < q.1})
    (hφ_cd : ContDiffOn ℝ 1 (Function.uncurry φ) {q : ℝ × ℝ | 0 < q.1})
    (hhyp : SatisfiesHodographSystemOn m ψ φ {q : ℝ × ℝ | 0 < q.1})
    (hφ_bd : ∀ σ > 0, ∀ τ : ℝ, |φ σ τ| ≤ 1 / 16)
    (hψσ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun s ↦ ψ s τ) σ| ≤ 1 / 16)
    (hψτ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun t ↦ ψ σ t) τ| ≤ 1 / 16)
    (hφσ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun s ↦ φ s τ) σ| ≤ 1 / 16)
    (hφτ_bd : ∀ σ > 0, ∀ τ : ℝ, |deriv (fun t ↦ φ σ t) τ| ≤ 1 / 16) :
    let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1}
    let Ω_wet : Set (ℝ × ℝ) := cgtInverse ψ φ '' U
    let invMap : ℝ × ℝ → ℝ × ℝ := cgtInverseOnWet ψ φ
    let η : ℝ → ℝ → ℝ := physicalEtaFromHodograph ψ φ
    let u : ℝ → ℝ → ℝ := physicalUFromHodograph ψ φ
    let X₀ : Set ℝ := {x : ℝ | (x, 0) ∈ Ω_wet}
    let η₀ : ℝ → ℝ := fun x ↦ η x 0
    let u₀ : ℝ → ℝ := fun x ↦ u x 0
    (∀ σ > 0, ∀ τ : ℝ,
        1 / 2 ≤ cgtInverseJacobian ψ φ σ τ ∧ 3 / 4 ≤ 1 + deriv (fun t ↦ φ σ t) τ) ∧
      Set.InjOn (cgtInverse ψ φ) U ∧
      IsOpen Ω_wet ∧
      (∀ p ∈ Ω_wet, invMap p ∈ U ∧ cgtInverse ψ φ (invMap p) = p ∧
        cgtForward η u p = invMap p ∧ p.1 + η p.1 p.2 = (invMap p).1 ∧
        0 < p.1 + η p.1 p.2) ∧
      ContDiffOn ℝ 1 (Function.uncurry η) Ω_wet ∧
      ContDiffOn ℝ 1 (Function.uncurry u) Ω_wet ∧
      (∀ p ∈ Ω_wet,
        DifferentiableAt ℝ (Function.uncurry η) p ∧
          DifferentiableAt ℝ (Function.uncurry u) p) ∧
      SatisfiesShallowWaterOn m η u Ω_wet ∧
      (∀ σ > 0,
        Function.Bijective (fun τ ↦ τ + φ σ τ) ∧
          cgtInverse ψ φ (σ, initialCurve φ σ) =
            (recoveredInitialX ψ φ (initialCurve φ) σ, 0) ∧
          recoveredInitialX ψ φ (initialCurve φ) σ ∈ X₀ ∧
          η₀ (recoveredInitialX ψ φ (initialCurve φ) σ) =
            recoveredInitialEta ψ φ (initialCurve φ) σ ∧
          u₀ (recoveredInitialX ψ φ (initialCurve φ) σ) =
            recoveredInitialU φ (initialCurve φ) σ) ∧
      SatisfiesInitialConditionsOn η u η₀ u₀ X₀ ∧
      (∀ x ∈ X₀,
        φ (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 = u x 0 ∧
          ψ (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 = psiFromPhys η u x 0) := by
  intro U Ω_wet invMap η u X₀ η₀ u₀
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hjac := cgtInverseJacobian_ge_half_of_small_bounds hφ_bd hψσ_bd hψτ_bd hφσ_bd hφτ_bd
  have hinj : Set.InjOn (cgtInverse ψ φ) U :=
    injOn_cgtInverse_of_small_bounds hψ_cd hφ_cd hφ_bd hψσ_bd hψτ_bd hφσ_bd hφτ_bd
  have hsurj : Set.SurjOn (cgtInverse ψ φ) U Ω_wet := Set.surjOn_image (cgtInverse ψ φ) U
  have hleft : ∀ q ∈ U, invMap (cgtInverse ψ φ q) = q := fun q hq ↦ hinj.leftInvOn_invFunOn hq
  have hright : ∀ p ∈ Ω_wet, cgtInverse ψ φ (invMap p) = p := fun p hp ↦
    hsurj.rightInvOn_invFunOn hp
  have hmaps : ∀ p ∈ Ω_wet, invMap p ∈ U := fun p hp ↦ hsurj.mapsTo_invFunOn hp
  have hJ_ne : ∀ q ∈ U, cgtInverseJacobian ψ φ q.1 q.2 ≠ 0 := fun q hq ↦ by
    linarith [(hjac q.1 hq q.2).1]
  have hψAt := fun q (hq : q ∈ U) ↦ (hψ_cd q hq).contDiffAt (hU_open.mem_nhds hq)
  have hφAt := fun q (hq : q ∈ U) ↦ (hφ_cd q hq).contDiffAt (hU_open.mem_nhds hq)
  have hΩ_open : IsOpen Ω_wet := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨q, hq, rfl⟩
    have hfd := hasFDerivAt_cgtInverse_equiv ((hψAt q hq).differentiableAt one_ne_zero)
      ((hφAt q hq).differentiableAt one_ne_zero) (hJ_ne q hq)
    rw [← ((contDiffAt_cgtInverse (hψAt q hq) (hφAt q hq)).hasStrictFDerivAt
      hfd one_ne_zero).map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hU_open.mem_nhds hq)
  have hinv_cd : ∀ p ∈ Ω_wet, ContDiffAt ℝ 1 invMap p := fun p hp ↦ by
    set q := invMap p; have hq : q ∈ U := hmaps p hp
    have hcd_inv := contDiffAt_cgtInverse (hψAt q hq) (hφAt q hq)
    have hfd := hasFDerivAt_cgtInverse_equiv ((hψAt q hq).differentiableAt one_ne_zero)
      ((hφAt q hq).differentiableAt one_ne_zero) (hJ_ne q hq)
    have hleft_ev : ∀ᶠ q' in 𝓝 q, invMap (cgtInverse ψ φ q') = q' :=
      Filter.eventually_of_mem (hU_open.mem_nhds hq) fun q' hq' ↦ hleft q' hq'
    exact (hright p hp) ▸ (hcd_inv.to_localInverse hfd one_ne_zero).congr_of_eventuallyEq
      (((hcd_inv.hasStrictFDerivAt hfd one_ne_zero).localInverse_unique hleft_ev).mono fun _ h ↦ h)
  have hη_at : ∀ p ∈ Ω_wet, ContDiffAt ℝ 1 (Function.uncurry η) p := fun p hp ↦
    (funext fun ⟨_, _⟩ ↦ rfl : (fun r : ℝ × ℝ ↦
      Function.uncurry ψ (invMap r) - (Function.uncurry φ (invMap r)) ^ 2 / 2) =
        Function.uncurry η) ▸
      ((hψAt _ (hmaps p hp)).comp p (hinv_cd p hp)).sub
        ((((hφAt _ (hmaps p hp)).comp p (hinv_cd p hp)).pow 2).div_const 2)
  have hu_at : ∀ p ∈ Ω_wet, ContDiffAt ℝ 1 (Function.uncurry u) p := fun p hp ↦
    (funext fun ⟨_, _⟩ ↦ rfl : (fun r : ℝ × ℝ ↦ Function.uncurry φ (invMap r)) =
      Function.uncurry u) ▸ (hφAt _ (hmaps p hp)).comp p (hinv_cd p hp)
  have hfwd_inv : ∀ p ∈ Ω_wet, cgtForward η u p = invMap p := by
    rintro ⟨x, t⟩ hp
    set q := invMap (x, t)
    have hq_eq : cgtInverse ψ φ (q.1, q.2) = (x, t) := hright (x, t) hp
    have hc := cgtForward_cgtInverse (η := η) (u := u) (by rw [hq_eq]; rfl) (by rw [hq_eq]; rfl)
    rwa [hq_eq] at hc
  have hprops_Ω : ∀ p ∈ Ω_wet, invMap p ∈ U ∧ cgtInverse ψ φ (invMap p) = p ∧
      cgtForward η u p = invMap p ∧ p.1 + η p.1 p.2 = (invMap p).1 ∧
      0 < p.1 + η p.1 p.2 := by
    rintro ⟨x, t⟩ hp
    have hq : invMap (x, t) ∈ U := hmaps (x, t) hp
    have hfw := hfwd_inv (x, t) hp
    have hfst : x + η x t = (invMap (x, t)).1 := by
      simpa [cgtForward_fst] using congrArg Prod.fst hfw
    exact ⟨hq, hright (x, t) hp, hfw, hfst, hfst ▸ hq⟩
  have hswe : SatisfiesShallowWaterOn m η u Ω_wet :=
    (satisfiesShallowWaterOn_def m η u Ω_wet).mpr fun ⟨x, t⟩ hp ↦ by
      set q := invMap (x, t); have hq : q ∈ U := hmaps (x, t) hp
      have hinv_ev : ∀ᶠ q' in 𝓝 (q.1, q.2), cgtForward η u (cgtInverse ψ φ q') = q' :=
        Filter.eventually_of_mem (hU_open.mem_nhds hq) fun q' hq' ↦ by
          rw [hfwd_inv (cgtInverse ψ φ q') ⟨q', hq', rfl⟩, hleft q' hq']
      exact (satisfiesShallowWaterAt_iff_satisfiesHodographSystemAt (hfwd_inv (x, t) hp)
        (hright (x, t) hp) hinv_ev rfl ((hη_at (x, t) hp).differentiableAt one_ne_zero)
        ((hu_at (x, t) hp).differentiableAt one_ne_zero)
        ((hψAt q hq).differentiableAt one_ne_zero) ((hφAt q hq).differentiableAt one_ne_zero)
        (hJ_ne q hq)).mpr (hhyp q hq)
  have hinit_curve : ∀ σ > 0,
      Function.Bijective (fun τ ↦ τ + φ σ τ) ∧
        cgtInverse ψ φ (σ, initialCurve φ σ) =
          (recoveredInitialX ψ φ (initialCurve φ) σ, 0) ∧
        recoveredInitialX ψ φ (initialCurve φ) σ ∈ X₀ ∧
        η₀ (recoveredInitialX ψ φ (initialCurve φ) σ) =
          recoveredInitialEta ψ φ (initialCurve φ) σ ∧
        u₀ (recoveredInitialX ψ φ (initialCurve φ) σ) =
          recoveredInitialU φ (initialCurve φ) σ := by
    intro σ hσ
    have hφ_slice := differentiable_tau_slice_of_contDiffOn hφ_cd hσ
    have hg_coerc : ∃ δ > 0, ∀ τ, δ ≤ deriv (fun τ' ↦ τ' + φ σ τ') τ :=
      ⟨3 / 4, by norm_num, fun τ ↦ by
        rw [((hasDerivAt_id' τ).fun_add (hφ_slice τ).hasDerivAt).deriv]
        exact (hjac σ hσ τ).2⟩
    have hbij := (strictMono_and_bijective_of_deriv_ge_pos
      (differentiable_id.add hφ_slice) hg_coerc).2
    have hγ_spec := initialCurve_spec hφ_slice ⟨3 / 4, by norm_num, fun τ ↦ (hjac σ hσ τ).2⟩
    have hcgt_ic := cgtInverse_on_initialCurve (ψ := ψ) hγ_spec
    set xσ := recoveredInitialX ψ φ (initialCurve φ) σ
    have hinv_xσ : invMap (xσ, 0) = (σ, initialCurve φ σ) := by
      rw [← hcgt_ic]; exact hleft (σ, initialCurve φ σ) hσ
    have hη0_eq : η₀ xσ = recoveredInitialEta ψ φ (initialCurve φ) σ := by
      dsimp only [η₀, η]
      rw [physicalEtaFromHodograph_apply,
        show cgtInverseOnWet ψ φ (xσ, 0) = invMap (xσ, 0) from rfl,
        hinv_xσ, etaFromHodograph_def, recoveredInitialEta_def]
    have hu0_eq : u₀ xσ = recoveredInitialU φ (initialCurve φ) σ := by
      dsimp only [u₀, u]
      rw [physicalUFromHodograph_apply,
        show cgtInverseOnWet ψ φ (xσ, 0) = invMap (xσ, 0) from rfl,
        hinv_xσ, recoveredInitialU_def]
    exact ⟨hbij, hcgt_ic, ⟨(σ, initialCurve φ σ), hσ, hcgt_ic⟩, hη0_eq, hu0_eq⟩
  have hic_on : SatisfiesInitialConditionsOn η u η₀ u₀ X₀ :=
    (satisfiesInitialConditionsOn_def η u η₀ u₀ X₀).mpr fun _ _ ↦ ⟨rfl, rfl⟩
  have hlink_X0 : ∀ x ∈ X₀,
      φ (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 = u x 0 ∧
        ψ (cgtForward η u (x, 0)).1 (cgtForward η u (x, 0)).2 = psiFromPhys η u x 0 := by
    intro x hx
    rw [hfwd_inv (x, 0) hx]
    set q := invMap (x, 0)
    have hu_val : u x 0 = φ q.1 q.2 := rfl
    have hη_val : η x 0 = ψ q.1 q.2 - φ q.1 q.2 ^ 2 / 2 := etaFromHodograph_def ψ φ q.1 q.2
    exact ⟨hu_val.symm, by rw [psiFromPhys_def, hu_val, hη_val]; ring⟩
  exact ⟨hjac, hinj, hΩ_open, hprops_Ω,
    fun p hp ↦ (hη_at p hp).contDiffWithinAt,
    fun p hp ↦ (hu_at p hp).contDiffWithinAt,
    fun p hp ↦ ⟨(hη_at p hp).differentiableAt one_ne_zero,
      (hu_at p hp).differentiableAt one_ne_zero⟩,
    hswe, hinit_curve, hic_on, hlink_X0⟩

/-! ### 2. Non-Degenerate Gaussian Tsunami Wave Witness -/

private lemma abs_besselHankelTransform2_const_mul_of_nonneg (ν : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (g : ℝ → ℝ) (k : ℝ) :
    |MeasureTheory.besselHankelTransform2 ν (fun r ↦ c * g r) k| =
      c * |MeasureTheory.besselHankelTransform2 ν g k| := by
  have hlin : MeasureTheory.besselHankelTransform2 ν (fun r ↦ c * g r) k =
      c * MeasureTheory.besselHankelTransform2 ν g k := by
    rw [MeasureTheory.besselHankelTransform2_def, MeasureTheory.besselHankelTransform2_def,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring
  rw [hlin, abs_mul, abs_of_nonneg hc]

private lemma gaussian_spectral_moment_scale {m a q ε : ℝ} (hε : 0 ≤ ε) :
    ∫ k in Set.Ioi (0 : ℝ),
      k ^ q *
        (|MeasureTheory.besselHankelTransform2 (1 / m)
            (psiProjQuad (gaussianHodographProfile ε a)) k| +
          Real.sqrt (m / (m + 1)) *
            |MeasureTheory.besselHankelTransform2 (1 / m + 1)
              (phiProjQuad (gaussianHodographProfile (ε / 4) a)) k|) =
    ε * ∫ k in Set.Ioi (0 : ℝ),
      k ^ q *
        (|MeasureTheory.besselHankelTransform2 (1 / m)
            (psiProjQuad (gaussianHodographProfile 1 a)) k| +
          Real.sqrt (m / (m + 1)) *
            |MeasureTheory.besselHankelTransform2 (1 / m + 1)
              (phiProjQuad (gaussianHodographProfile (1 / 4) a)) k|) := by
  have hpsi_eq : psiProjQuad (gaussianHodographProfile ε a) =
      fun r ↦ ε * psiProjQuad (gaussianHodographProfile 1 a) r := by
    ext r; simp [psiProjQuad_apply, gaussianHodographProfile_apply]
  have hphi_eq : phiProjQuad (gaussianHodographProfile (ε / 4) a) =
      fun r ↦ ε * phiProjQuad (gaussianHodographProfile (1 / 4) a) r := by
    ext r; simp [phiProjQuad_apply, gaussianHodographProfile_apply]; ring
  rw [hpsi_eq, hphi_eq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
  rw [abs_besselHankelTransform2_const_mul_of_nonneg _ hε,
    abs_besselHankelTransform2_const_mul_of_nonneg _ hε]
  ring

/-- Existence of positive Gaussian amplitudes `ε₁ > 0` and `ε₂ = ε₁ / 4 > 0` for any `0 < m` and
`0 < a` such that `(psiForward m ψ_proj φ_proj, phiForward m ψ_proj φ_proj)` is `C^1` on
`{q : ℝ × ℝ | 0 < q.1}`, satisfies both the linear hodograph system and second-order wave equation,
and obeys all five uniform `1 / 16` bounds on `(0, ∞) × ℝ`. -/
theorem exists_gaussian_forward_small_bounds {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    ∃ ε₁ > 0,
      let ε₂ := ε₁ / 4
      let ψ_proj := gaussianHodographProfile ε₁ a
      let φ_proj := gaussianHodographProfile ε₂ a
      let ψ := psiForward m ψ_proj φ_proj
      let φ := phiForward m ψ_proj φ_proj
      ContDiffOn ℝ 1 (Function.uncurry ψ) {q : ℝ × ℝ | 0 < q.1} ∧
        ContDiffOn ℝ 1 (Function.uncurry φ) {q : ℝ × ℝ | 0 < q.1} ∧
        SatisfiesHodographSystemOn m ψ φ {q : ℝ × ℝ | 0 < q.1} ∧
        (∀ σ > 0, ∀ τ : ℝ, SatisfiesHodographWaveAt m ψ σ τ) ∧
        (∀ σ > 0, ∀ τ : ℝ, |φ σ τ| ≤ 1 / 16) ∧
        (∀ σ > 0, ∀ τ : ℝ, |deriv (fun s ↦ ψ s τ) σ| ≤ 1 / 16) ∧
        (∀ σ > 0, ∀ τ : ℝ, |deriv (fun t ↦ ψ σ t) τ| ≤ 1 / 16) ∧
        (∀ σ > 0, ∀ τ : ℝ, |deriv (fun s ↦ φ s τ) σ| ≤ 1 / 16) ∧
        (∀ σ > 0, ∀ τ : ℝ, |deriv (fun t ↦ φ σ t) τ| ≤ 1 / 16) := by
  let freq := Real.sqrt (m / (m + 1))
  let A₁ := MeasureTheory.besselHankelTransform2 (1 / m)
    (psiProjQuad (gaussianHodographProfile 1 a))
  let B₁ := MeasureTheory.besselHankelTransform2 (1 / m + 1)
    (phiProjQuad (gaussianHodographProfile (1 / 4) a))
  let I : ℝ → ℝ := fun q ↦ ∫ k in Set.Ioi (0 : ℝ), k ^ q * (|A₁ k| + freq * |B₁ k|)
  let M₁ : ℝ := 4 / (freq * Real.Gamma (2 + 1 / m)) * I (2 + 1 / m)
  let M₂ : ℝ := 4 / Real.Gamma (2 + 1 / m) * I (3 + 1 / m)
  let M₃ : ℝ := 4 * freq / Real.Gamma (1 / m + 1) * I (2 + 1 / m)
  let M₄ : ℝ := 4 / (freq * Real.Gamma (3 + 1 / m)) * I (4 + 1 / m)
  let M₀ : ℝ := max (max (max 0 M₁) M₂) (max M₃ M₄)
  let M : ℝ := M₀ + 1
  have hM_pos : 0 < M := by
    linarith [le_trans (le_trans (le_max_left 0 M₁) (le_max_left _ M₂)) (le_max_left _ (max M₃ M₄))]
  have hM1 : M₁ ≤ M := by
    linarith [le_trans (le_trans (le_max_right 0 M₁) (le_max_left _ M₂))
      (le_max_left _ (max M₃ M₄))]
  have hM2 : M₂ ≤ M := by
    linarith [le_trans (le_max_right (max 0 M₁) M₂) (le_max_left _ (max M₃ M₄))]
  have hM3 : M₃ ≤ M := by
    linarith [le_trans (le_max_left M₃ M₄) (le_max_right (max (max 0 M₁) M₂) _)]
  have hM4 : M₄ ≤ M := by
    linarith [le_trans (le_max_right M₃ M₄) (le_max_right (max (max 0 M₁) M₂) _)]
  let ε₁ : ℝ := 1 / (16 * M)
  have hε₁_pos : 0 < ε₁ := div_pos one_pos (by positivity)
  have hε₁_mul_M : ε₁ * M = 1 / 16 := by dsimp only [ε₁]; field_simp [hM_pos.ne']
  refine ⟨ε₁, hε₁_pos, ?_⟩
  intro ε₂ ψ_proj φ_proj ψ φ
  have hm_inv : 0 < 1 / m := one_div_pos.mpr hm
  have hA := fun p (hp : 0 ≤ p) ↦
    integrableOn_rpow_abs_besselHankelTransform2_psiProjQuad_gaussian hm ha hp ε₁
  have hB := fun p (hp : 0 ≤ p) ↦
    integrableOn_rpow_abs_besselHankelTransform2_phiProjQuad_gaussian hm ha hp ε₂
  have hA1 := hA (1 + 1 / m) (by linarith); have hA2 := hA (2 + 1 / m) (by linarith)
  have hA3 := hA (3 + 1 / m) (by linarith); have hA4 := hA (4 + 1 / m) (by linarith)
  have hA6 := hA (6 + 1 / m) (by linarith)
  have hB1 := hB (1 + 1 / m) (by linarith); have hB2 := hB (2 + 1 / m) (by linarith)
  have hB3 := hB (3 + 1 / m) (by linarith); have hB4 := hB (4 + 1 / m) (by linarith)
  have hB6 := hB (6 + 1 / m) (by linarith)
  refine ⟨fun ⟨σ, τ⟩ hσ ↦
      (contDiffAt_psiForward hm ψ_proj φ_proj hA1 hA3 hB1 hB3 hσ τ).contDiffWithinAt,
    fun ⟨σ, τ⟩ hσ ↦
      (contDiffAt_phiForward hm ψ_proj φ_proj hA2 hA4 hB2 hB4 hσ τ).contDiffWithinAt,
    (satisfiesHodographSystemOn_def m ψ φ _).mpr fun ⟨σ, τ⟩ hσ ↦
      satisfiesHodographSystemAt_psiForward_phiForward hm ψ_proj φ_proj hA1 hA4 hB1 hB4 hσ τ,
    fun σ hσ τ ↦ satisfiesHodographWaveAt_psiForward hm ψ_proj φ_proj hA1 hA6 hB1 hB6 hσ τ,
    fun σ hσ τ ↦ ?_, fun σ hσ τ ↦ ?_, fun σ hσ τ ↦ ?_, fun σ hσ τ ↦ ?_, fun σ hσ τ ↦ ?_⟩
  · refine (abs_phiForward_le hm ψ_proj φ_proj hA2 hB2 hσ τ).trans ?_
    rw [gaussian_spectral_moment_scale (m := m) (a := a) hε₁_pos.le]
    exact (by dsimp only [M₁, I, A₁, B₁, freq]; ring : _ = ε₁ * M₁).trans_le
      ((mul_le_mul_of_nonneg_left hM1 hε₁_pos.le).trans_eq hε₁_mul_M)
  · refine (abs_deriv_sigma_psiForward_le hm ψ_proj φ_proj hA1 hA3 hB1 hB3 hσ τ).trans ?_
    rw [gaussian_spectral_moment_scale (m := m) (a := a) hε₁_pos.le]
    exact (by dsimp only [M₂, I, A₁, B₁, freq]; ring : _ = ε₁ * M₂).trans_le
      ((mul_le_mul_of_nonneg_left hM2 hε₁_pos.le).trans_eq hε₁_mul_M)
  · refine (abs_deriv_tau_psiForward_le hm ψ_proj φ_proj hA1 hA3 hB1 hB3 hσ τ).trans ?_
    rw [gaussian_spectral_moment_scale (m := m) (a := a) hε₁_pos.le]
    exact (by dsimp only [M₃, I, A₁, B₁, freq]; ring : _ = ε₁ * M₃).trans_le
      ((mul_le_mul_of_nonneg_left hM3 hε₁_pos.le).trans_eq hε₁_mul_M)
  · refine (abs_deriv_sigma_phiForward_le hm ψ_proj φ_proj hA2 hA4 hB2 hB4 hσ τ).trans ?_
    rw [gaussian_spectral_moment_scale (m := m) (a := a) hε₁_pos.le]
    exact (by dsimp only [M₄, I, A₁, B₁, freq]; ring : _ = ε₁ * M₄).trans_le
      ((mul_le_mul_of_nonneg_left hM4 hε₁_pos.le).trans_eq hε₁_mul_M)
  · refine (abs_deriv_tau_phiForward_le hm ψ_proj φ_proj hA2 hA4 hB2 hB4 hσ τ).trans ?_
    rw [gaussian_spectral_moment_scale (m := m) (a := a) hε₁_pos.le]
    exact (by dsimp only [M₂, I, A₁, B₁, freq]; ring : _ = ε₁ * M₂).trans_le
      ((mul_le_mul_of_nonneg_left hM2 hε₁_pos.le).trans_eq hε₁_mul_M)

/-- Concrete non-degenerate tsunami wave existence theorem: for every bay exponent `0 < m` and
decay rate `0 < a`, there exist positive amplitudes `ε₁ > 0` and `ε₂ > 0` such that the forward
Fourier–Bessel fields `(ψ, φ)` generated by `gaussianHodographProfile ε₁ a` and
`gaussianHodographProfile ε₂ a` satisfy all hypotheses of global Carrier–Greenspan inversion,
induce an open wet physical spacetime domain `Ω_wet` and classical `C^1` shallow-water solution
`(η, u)` with `cgtInverseJacobian ≥ 1 / 2` and `1 + ∂_τ φ ≥ 3 / 4`, and have genuinely non-zero
initial surface displacement `η₀` and non-zero initial velocity `u₀` on the wet initial line
`X₀`. -/
theorem exists_nonbreaking_gaussian_tsunami_wave {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    ∃ ε₁ > 0, ∃ ε₂ > 0,
      let ψ_proj := gaussianHodographProfile ε₁ a
      let φ_proj := gaussianHodographProfile ε₂ a
      let ψ := psiForward m ψ_proj φ_proj
      let φ := phiForward m ψ_proj φ_proj
      let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1}
      let Ω_wet : Set (ℝ × ℝ) := cgtInverse ψ φ '' U
      let invMap : ℝ × ℝ → ℝ × ℝ := cgtInverseOnWet ψ φ
      let η : ℝ → ℝ → ℝ := physicalEtaFromHodograph ψ φ
      let u : ℝ → ℝ → ℝ := physicalUFromHodograph ψ φ
      let X₀ : Set ℝ := {x : ℝ | (x, 0) ∈ Ω_wet}
      let η₀ : ℝ → ℝ := fun x ↦ η x 0
      let u₀ : ℝ → ℝ := fun x ↦ u x 0
      ContDiffOn ℝ 1 (Function.uncurry ψ) U ∧
        ContDiffOn ℝ 1 (Function.uncurry φ) U ∧
        SatisfiesHodographSystemOn m ψ φ U ∧
        (∀ σ > 0, ∀ τ : ℝ,
          SatisfiesHodographSystemAt m ψ φ σ τ ∧
            SatisfiesHodographWaveAt m ψ σ τ ∧
            1 / 2 ≤ cgtInverseJacobian ψ φ σ τ ∧
            3 / 4 ≤ 1 + deriv (fun t ↦ φ σ t) τ) ∧
        Set.InjOn (cgtInverse ψ φ) U ∧
        IsOpen Ω_wet ∧
        ContDiffOn ℝ 1 (Function.uncurry η) Ω_wet ∧
        ContDiffOn ℝ 1 (Function.uncurry u) Ω_wet ∧
        (∀ p ∈ Ω_wet, cgtForward η u p = invMap p ∧ p.1 + η p.1 p.2 = (invMap p).1 ∧
          0 < p.1 + η p.1 p.2) ∧
        SatisfiesShallowWaterOn m η u Ω_wet ∧
        SatisfiesInitialConditionsOn η u η₀ u₀ X₀ ∧
        ((∃ x ∈ X₀, η₀ x ≠ 0) ∧ (∃ x ∈ X₀, u₀ x ≠ 0)) := by
  obtain ⟨ε₁, hε₁_pos, hψ_cd, hφ_cd, hhyp, hwave,
    hφ_bd, hψσ_bd, hψτ_bd, hφσ_bd, hφτ_bd⟩ := exists_gaussian_forward_small_bounds hm ha
  let ε₂ : ℝ := ε₁ / 4
  have hε₂_pos : 0 < ε₂ := by dsimp only [ε₂]; positivity
  refine ⟨ε₁, hε₁_pos, ε₂, hε₂_pos, ?_⟩
  intro ψ_proj φ_proj ψ φ U Ω_wet invMap η u X₀ η₀ u₀
  have hinv := global_cgt_inversion_of_small_bounds (m := m) hψ_cd hφ_cd hhyp
    hφ_bd hψσ_bd hψτ_bd hφσ_bd hφτ_bd
  rcases hinv with ⟨hjac, hinj, hΩ_open, hprops_Ω, hη_cd, hu_cd, _, hswe, hinit_curve, hic_on, _⟩
  have h1_pos : (0 : ℝ) < 1 := zero_lt_one
  rcases hinit_curve 1 h1_pos with ⟨_, _, hx1_mem, hη0_1, hu0_1⟩
  set x₁ := recoveredInitialX ψ φ (initialCurve φ) 1
  set γ₁ := initialCurve φ 1
  have hφ_slice1 := differentiable_tau_slice_of_contDiffOn hφ_cd h1_pos
  have hψ_slice1 := differentiable_tau_slice_of_contDiffOn hψ_cd h1_pos
  have hγ₁_spec : γ₁ = -φ 1 γ₁ :=
    initialCurve_spec hφ_slice1 ⟨3 / 4, by norm_num, fun τ ↦ (hjac 1 h1_pos τ).2⟩
  have hψ10 : ψ 1 0 = ε₁ * Real.exp (-a) := by
    simpa [ψ, ψ_proj, gaussianHodographProfile_apply] using
      psiForward_gaussian_zero hm ha ε₁ φ_proj h1_pos
  have hφ10 : φ 1 0 = (ε₁ / 4) * Real.exp (-a) := by
    simpa [φ, φ_proj, ε₂, gaussianHodographProfile_apply] using
      phiForward_gaussian_zero hm ha ψ_proj ε₂ h1_pos
  have hE_pos : 0 < ε₁ * Real.exp (-a) := mul_pos hε₁_pos (Real.exp_pos _)
  let T : ℝ → ℝ := fun τ ↦ τ + φ 1 τ
  have hT_deriv : ∀ τ, deriv T τ = 1 + deriv (fun t ↦ φ 1 t) τ := fun τ ↦
    ((hasDerivAt_id' τ).fun_add (hφ_slice1 τ).hasDerivAt).deriv
  have hT_strict : StrictMono T :=
    strictMono_of_deriv_pos fun τ ↦ by linarith [hT_deriv τ, (hjac 1 h1_pos τ).2]
  have hT_γ₁ : T γ₁ = 0 := by dsimp only [T]; linarith [hγ₁_spec]
  have hT_0 : T 0 = (ε₁ / 4) * Real.exp (-a) := by dsimp only [T]; rw [zero_add, hφ10]
  have hγ₁_neg : γ₁ < 0 := by
    by_contra! hge; linarith [hT_strict.monotone hge, hT_γ₁, hT_0, hE_pos]
  have hS_mono : Monotone (fun τ ↦ T τ - (3 / 4) * τ) := by
    refine monotone_of_deriv_nonneg ((differentiable_id.add hφ_slice1).sub
      (differentiable_id.const_mul (3 / 4))) fun τ ↦ ?_
    have hlin : HasDerivAt (fun y : ℝ ↦ (3 / 4) * y) (3 / 4) τ := by
      simpa [mul_one] using (hasDerivAt_id' τ).const_mul (3 / 4 : ℝ)
    have hd : deriv (fun y ↦ T y - (3 / 4) * y) τ = deriv T τ - 3 / 4 :=
      (((differentiable_id.add hφ_slice1) τ).hasDerivAt.fun_sub hlin).deriv
    linarith [hd, hT_deriv τ, (hjac 1 h1_pos τ).2]
  have hγ₁_bound : -γ₁ ≤ (1 / 3) * (ε₁ * Real.exp (-a)) := by
    have hm_le := hS_mono hγ₁_neg.le; dsimp only at hm_le; linarith [hT_γ₁, hT_0]
  have hsq_le : (φ 1 γ₁) ^ 2 / 2 ≤ (1 / 96) * (ε₁ * Real.exp (-a)) := by
    have h16 : -γ₁ ≤ 1 / 16 := by linarith [(abs_le.mp (hφ_bd 1 h1_pos γ₁)).2, hγ₁_spec]
    rw [show φ 1 γ₁ = -γ₁ by linarith [hγ₁_spec]]
    linarith [mul_le_mul h16 hγ₁_bound (by linarith) (by norm_num)]
  have hψ_mvt : |ψ 1 γ₁ - ψ 1 0| ≤ (1 / 48) * (ε₁ * Real.exp (-a)) := by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hψ_slice1 t)
      (fun t _ ↦ by rw [Real.norm_eq_abs]; exact hψτ_bd 1 h1_pos t) (mem_univ 0) (mem_univ γ₁)
    simp only [Real.norm_eq_abs, sub_zero, abs_of_neg hγ₁_neg] at hmvt; linarith
  have hη0_pos : 0 < η₀ x₁ := by
    have hη_eq : η₀ x₁ = recoveredInitialEta ψ φ (initialCurve φ) 1 := hη0_1
    rw [hη_eq, recoveredInitialEta_def]; linarith [(abs_le.mp hψ_mvt).1, hψ10, hsq_le, hE_pos]
  have hu0_pos : 0 < u₀ x₁ := by
    have hu_eq : u₀ x₁ = recoveredInitialU φ (initialCurve φ) 1 := hu0_1
    rw [hu_eq, recoveredInitialU_def]; linarith [hγ₁_spec, hγ₁_neg]
  exact ⟨hψ_cd, hφ_cd, hhyp,
    fun σ hσ τ ↦ ⟨hhyp (σ, τ) hσ, hwave σ hσ τ, (hjac σ hσ τ).1, (hjac σ hσ τ).2⟩,
    hinj, hΩ_open, hη_cd, hu_cd,
    fun p hp ↦ ⟨(hprops_Ω p hp).2.2.1, (hprops_Ω p hp).2.2.2.1, (hprops_Ω p hp).2.2.2.2⟩,
    hswe, hic_on, ⟨⟨x₁, hx1_mem, hη0_pos.ne'⟩, ⟨x₁, hx1_mem, hu0_pos.ne'⟩⟩⟩

end Papers.arxiv_2502_07793
