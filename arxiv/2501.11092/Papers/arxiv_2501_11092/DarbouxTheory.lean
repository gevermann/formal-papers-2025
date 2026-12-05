module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjian Yuan, "On Gegenbauer polynomials and
   Wronskian determinants of trigonometric functions", arXiv:2501.11092,
   https://arxiv.org/abs/2501.11092 (DOI: 10.1080/10652469.2026.2620429). Original paper
   copyright (c) 2025 Minjian Yuan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Darboux–Crum Theory for Half-Schrödinger Operators

Single-step and iterated Darboux–Crum transformations for the second-order linear differential
operator `L = (1 / 2) ∂_x^2 - c(x)`, together with the first-order factorization and intertwining
identities, Crum's Wronskian isospectral theorem, the Darboux inner-product recursion identity,
and Lagrange–Green symmetry.

## Main declarations

* `Papers.arxiv_2501_11092.halfSchrodingerOp`, `Papers.arxiv_2501_11092.darbouxOp`,
  `Papers.arxiv_2501_11092.darbouxHalfPotential`,
  `Papers.arxiv_2501_11092.crumHalfPotential`, together with their definitional, linearity,
  scaling, and correspondence lemmas relating them to `ODE.schrodingerOp`,
  `ODE.darbouxTransform`, `ODE.darbouxPotential`, and `ODE.crumPotential`.
* `Papers.arxiv_2501_11092.halfSchrodingerOp_eq_factorization`,
  `Papers.arxiv_2501_11092.darbouxHalfSchrodingerOp_eq_factorization`,
  `Papers.arxiv_2501_11092.darboux_intertwining`,
  `Papers.arxiv_2501_11092.halfSchrodingerOp_darbouxOp_eigenfun`.
* `Papers.arxiv_2501_11092.halfSchrodingerOp_crumTransform`,
  `Papers.arxiv_2501_11092.darbouxOp_crumTransform_eq_crumTransform_snoc`.
* `Papers.arxiv_2501_11092.hasDerivAt_mul_darbouxOp`,
  `Papers.arxiv_2501_11092.integral_darbouxOp_mul_darbouxOp`,
  `Papers.arxiv_2501_11092.integral_darbouxOp_sq_Ioo_zero_one`,
  `Papers.arxiv_2501_11092.integral_halfSchrodingerOp_symm`.

## Source correspondence

- `Wronskian_Determinant.tex` (`arXiv:2501.11092`):
  - `\eqref{def:D_phi}`: `darbouxOp`, `darbouxOp_eq_mul_deriv_div`, `darbouxOp_inv_seed`.
  - Darboux factorization & `\eqref{L_tilde_L_intertwining}`:
    `halfSchrodingerOp_eq_factorization`, `darbouxHalfSchrodingerOp_eq_factorization`,
    `darboux_intertwining`, `halfSchrodingerOp_darbouxOp_eigenfun`.
  - `\label{thm_Crum}`, `\eqref{eqn:L_n}`, `\eqref{Crum}`:
    `crumHalfPotential`, `halfSchrodingerOp_crumTransform`,
    `darbouxOp_crumTransform_eq_crumTransform_snoc`.
  - `\label{Prop3}`, `\eqref{Prop3:eqn2}`:
    `hasDerivAt_mul_darbouxOp`, `integral_darbouxOp_mul_darbouxOp`,
    `integral_darbouxOp_sq_Ioo_zero_one`.

## Implementation notes

- In `\label{thm_Crum}`, smoothness (`C^(n + 2)`) of the seed and target eigenfunctions and
  nonvanishing of all prefix Wronskians at `x` are stated explicitly in
  `halfSchrodingerOp_crumTransform`.
- In `\label{Prop3}`, the indefinite-integral identity `\eqref{Prop3:eqn2}` is formalized both in
  pointwise derivative form (`hasDerivAt_mul_darbouxOp`) and in definite-integral form on
  `[a, b] ⊆ (l, r)` (`integral_darbouxOp_mul_darbouxOp`); continuity of `c` is omitted from the
  signature because `c` cancels algebraically from the eigenvalue equations for `h` and `g`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2501_11092

/-! ### 1. Half-Schrödinger Operator, Darboux Operator, and Transformed Potentials -/

/-- The second-order differential operator `L f(x) = (1 / 2) f''(x) - c(x) f(x)`. -/
noncomputable def halfSchrodingerOp (c f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * deriv (deriv f) x - c x * f x

/-- Definitional formula for `Papers.arxiv_2501_11092.halfSchrodingerOp`. -/
theorem halfSchrodingerOp_def (c f : ℝ → ℝ) (x : ℝ) :
    halfSchrodingerOp c f x = (1 / 2 : ℝ) * deriv (deriv f) x - c x * f x := rfl

@[simp, grind =]
theorem halfSchrodingerOp_apply (c f : ℝ → ℝ) (x : ℝ) :
    halfSchrodingerOp c f x = (1 / 2 : ℝ) * deriv (deriv f) x - c x * f x := rfl

/-- Relation between `halfSchrodingerOp c` and `ODE.schrodingerOp (2 * c)`. -/
theorem halfSchrodingerOp_eq_neg_half_schrodingerOp (c f : ℝ → ℝ) (x : ℝ) :
    halfSchrodingerOp c f x = -(1 / 2 : ℝ) * ODE.schrodingerOp (fun t ↦ 2 * c t) f x := by
  rw [halfSchrodingerOp_def, ODE.schrodingerOp_def]; ring

/-- Germ invariance of `halfSchrodingerOp` under pointwise potential and local function equality. -/
theorem halfSchrodingerOp_congr {c₁ c₂ f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hc : c₁ x = c₂ x) (hf : f₁ =ᶠ[𝓝 x] f₂) :
    halfSchrodingerOp c₁ f₁ x = halfSchrodingerOp c₂ f₂ x := by
  rw [halfSchrodingerOp_eq_neg_half_schrodingerOp, halfSchrodingerOp_eq_neg_half_schrodingerOp,
    ODE.schrodingerOp_congr (U₂ := fun t ↦ 2 * c₂ t) (show 2 * c₁ x = 2 * c₂ x by rw [hc]) hf]

/-- Scalar homogeneity of `halfSchrodingerOp`. -/
theorem halfSchrodingerOp_smul (c : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    halfSchrodingerOp c (fun t ↦ a * f t) x = a * halfSchrodingerOp c f x := by
  rw [halfSchrodingerOp_eq_neg_half_schrodingerOp, ODE.schrodingerOp_smul,
    halfSchrodingerOp_eq_neg_half_schrodingerOp]; ring

/-- Additivity of `halfSchrodingerOp` on `C^2` functions at `x`. -/
theorem halfSchrodingerOp_add {c f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    halfSchrodingerOp c (fun t ↦ f t + g t) x =
      halfSchrodingerOp c f x + halfSchrodingerOp c g x := by
  rw [halfSchrodingerOp_eq_neg_half_schrodingerOp, ODE.schrodingerOp_add hf hg,
    halfSchrodingerOp_eq_neg_half_schrodingerOp, halfSchrodingerOp_eq_neg_half_schrodingerOp]; ring

/-- Subtractivity of `halfSchrodingerOp` on `C^2` functions at `x`. -/
theorem halfSchrodingerOp_sub {c f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    halfSchrodingerOp c (fun t ↦ f t - g t) x =
      halfSchrodingerOp c f x - halfSchrodingerOp c g x := by
  have hsub : (fun t ↦ f t - g t) = fun t ↦ f t + (-1 : ℝ) * g t := funext fun _ ↦ by ring
  rw [hsub, halfSchrodingerOp_add hf (contDiffAt_const.mul hg), halfSchrodingerOp_smul]; ring

/-- The first-order Darboux operator `D_φ f(x) = f'(x) - (φ'(x) / φ(x)) f(x)`. -/
noncomputable def darbouxOp (φ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x - (deriv φ x / φ x) * f x

/-- Definitional formula for `Papers.arxiv_2501_11092.darbouxOp`. -/
theorem darbouxOp_def (φ f : ℝ → ℝ) (x : ℝ) :
    darbouxOp φ f x = deriv f x - (deriv φ x / φ x) * f x := rfl

@[simp, grind =]
theorem darbouxOp_apply (φ f : ℝ → ℝ) (x : ℝ) :
    darbouxOp φ f x = deriv f x - (deriv φ x / φ x) * f x := rfl

/-- Agreement of `darbouxOp` with `ODE.darbouxTransform` wherever `φ x ≠ 0`. -/
theorem darbouxOp_eq_darbouxTransform {φ f : ℝ → ℝ} {x : ℝ} (hφ : φ x ≠ 0) :
    darbouxOp φ f x = ODE.darbouxTransform φ f x := by
  rw [darbouxOp_def, ODE.darbouxTransform_eq_sub hφ]

/-- Factorized quotient-derivative form `D_φ f(x) = φ(x) (f / φ)'(x)` for differentiable
`φ, f` at `x` with `φ x ≠ 0`. -/
theorem darbouxOp_eq_mul_deriv_div {φ f : ℝ → ℝ} {x : ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x) (hφx : φ x ≠ 0) :
    darbouxOp φ f x = φ x * deriv (fun t ↦ f t / φ t) x := by
  rw [darbouxOp_def, (hf.hasDerivAt.fun_div hφ.hasDerivAt hφx).deriv]; field_simp

/-- Invariance of `darbouxOp` under nonzero constant rescaling of the seed function `φ`. -/
theorem darbouxOp_const_mul_seed {a : ℝ} (ha : a ≠ 0) (φ f : ℝ → ℝ) (x : ℝ) :
    darbouxOp (fun t ↦ a * φ t) f x = darbouxOp φ f x := by
  rw [darbouxOp_def, darbouxOp_def, deriv_const_mul_field, mul_div_mul_left _ _ ha]

/-- Invariance of `darbouxOp` under negating the seed function `φ`. -/
theorem darbouxOp_neg_seed (φ f : ℝ → ℝ) (x : ℝ) :
    darbouxOp (fun t ↦ -φ t) f x = darbouxOp φ f x := by
  simp

/-- Action of the adjoint Darboux operator `D_{1/φ} f(x) = f'(x) + (φ'(x) / φ(x)) f(x)` for
differentiable `φ` at `x` with `φ x ≠ 0`. -/
theorem darbouxOp_inv_seed {φ f : ℝ → ℝ} {x : ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hφx : φ x ≠ 0) :
    darbouxOp (fun t ↦ (φ t)⁻¹) f x = deriv f x + (deriv φ x / φ x) * f x := by
  rw [darbouxOp_def, (hφ.hasDerivAt.fun_inv hφx).deriv]; field_simp; ring

/-- The single-step Darboux potential `c̃(x) = c(x) - (log φ)''(x)`. -/
noncomputable def darbouxHalfPotential (c φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  c x - deriv (deriv (fun t ↦ Real.log (φ t))) x

/-- Definitional formula for `Papers.arxiv_2501_11092.darbouxHalfPotential`. -/
theorem darbouxHalfPotential_def (c φ : ℝ → ℝ) (x : ℝ) :
    darbouxHalfPotential c φ x = c x - deriv (deriv (fun t ↦ Real.log (φ t))) x := rfl

/-- Correspondence between `darbouxHalfPotential c φ` and
`(1 / 2) ODE.darbouxPotential (2 * c) φ`. -/
theorem darbouxHalfPotential_eq_half_darbouxPotential (c φ : ℝ → ℝ) (x : ℝ) :
    darbouxHalfPotential c φ x = (1 / 2 : ℝ) * ODE.darbouxPotential (fun t ↦ 2 * c t) φ x := by
  have hlog : (fun t ↦ Real.log |φ t|) = fun t ↦ Real.log (φ t) :=
    funext fun t ↦ Real.log_abs (φ t)
  rw [darbouxHalfPotential_def, ODE.darbouxPotential_def, hlog]; ring

/-- The `n`-step Darboux–Crum potential `c_n(x) = c(x) - (log W(h))''(x)`. -/
noncomputable def crumHalfPotential {n : ℕ} (c : ℝ → ℝ) (h : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  c x - deriv (deriv (fun t ↦ Real.log (ODE.analyticWronskian h t))) x

/-- Definitional formula for `Papers.arxiv_2501_11092.crumHalfPotential`. -/
theorem crumHalfPotential_def {n : ℕ} (c : ℝ → ℝ) (h : Fin n → ℝ → ℝ) (x : ℝ) :
    crumHalfPotential c h x =
      c x - deriv (deriv (fun t ↦ Real.log (ODE.analyticWronskian h t))) x := rfl

/-- Correspondence between `crumHalfPotential c h` and `(1 / 2) ODE.crumPotential (2 * c) h`. -/
theorem crumHalfPotential_eq_half_crumPotential {n : ℕ} (c : ℝ → ℝ) (h : Fin n → ℝ → ℝ) (x : ℝ) :
    crumHalfPotential c h x = (1 / 2 : ℝ) * ODE.crumPotential (fun t ↦ 2 * c t) h x := by
  have hlog : (fun t ↦ Real.log |ODE.analyticWronskian h t|) =
      fun t ↦ Real.log (ODE.analyticWronskian h t) :=
    funext fun t ↦ Real.log_abs (ODE.analyticWronskian h t)
  rw [crumHalfPotential_def, ODE.crumPotential_def, hlog]; ring

@[simp]
theorem crumHalfPotential_zero (c : ℝ → ℝ) (h : Fin 0 → ℝ → ℝ) (x : ℝ) :
    crumHalfPotential c h x = c x := by
  simp [crumHalfPotential_def]

/-- For a single seed `![φ]`, `crumHalfPotential` reduces to `darbouxHalfPotential`. -/
theorem crumHalfPotential_one (c φ : ℝ → ℝ) (x : ℝ) :
    crumHalfPotential c ![φ] x = darbouxHalfPotential c φ x := by
  simp [crumHalfPotential_def, darbouxHalfPotential_def]

/-! ### 2. Darboux Factorization and Intertwining Relation -/

private lemma hasDerivAt_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_darbouxOp {φ f : ℝ → ℝ} {x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hf : ContDiffAt ℝ 2 f x) (hφx : φ x ≠ 0) :
    HasDerivAt (darbouxOp φ f)
      (deriv (deriv f) x -
        (((deriv (deriv φ) x * φ x - deriv φ x * deriv φ x) / (φ x) ^ 2) * f x +
          (deriv φ x / φ x) * deriv f x)) x := by
  have hfn : darbouxOp φ f = fun t ↦ deriv f t - (deriv φ t / φ t) * f t :=
    funext fun _ ↦ darbouxOp_def φ f _
  rw [hfn]
  have hlog : HasDerivAt (fun t ↦ deriv φ t / φ t)
      ((deriv (deriv φ) x * φ x - deriv φ x * deriv φ x) / (φ x) ^ 2) x :=
    (hasDerivAt_deriv_of_contDiffAt_two hφ).fun_div (hasDerivAt_of_contDiffAt_two hφ) hφx
  exact (hasDerivAt_deriv_of_contDiffAt_two hf).fun_sub
    (hlog.fun_mul (hasDerivAt_of_contDiffAt_two hf))

/-- **Darboux factorization of `L`**: if `φ, f` are `C^2` at `x`, `φ x ≠ 0`, and
`halfSchrodingerOp c φ x = lam * φ x`, then `L = lam I + (1 / 2) D_{1/φ} D_φ` at `x`. -/
theorem halfSchrodingerOp_eq_factorization {c φ f : ℝ → ℝ} {lam x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hf : ContDiffAt ℝ 2 f x) (hφx : φ x ≠ 0)
    (heig : halfSchrodingerOp c φ x = lam * φ x) :
    halfSchrodingerOp c f x =
      lam * f x + (1 / 2 : ℝ) * darbouxOp (fun t ↦ (φ t)⁻¹) (darbouxOp φ f) x := by
  have hφ' : DifferentiableAt ℝ φ x := (hasDerivAt_of_contDiffAt_two hφ).differentiableAt
  rw [darbouxOp_inv_seed hφ' hφx, (hasDerivAt_darbouxOp hφ hf hφx).deriv,
    darbouxOp_def, halfSchrodingerOp_def]
  rw [halfSchrodingerOp_def] at heig
  have hφ2 : deriv (deriv φ) x = 2 * (c x + lam) * φ x := by linarith
  rw [hφ2]; field_simp; ring

/-- **Darboux factorization of `L̃`**: under the same seed hypotheses as
`halfSchrodingerOp_eq_factorization`, the transformed operator factors as
`L̃ = lam I + (1 / 2) D_φ D_{1/φ}` at `x`. -/
theorem darbouxHalfSchrodingerOp_eq_factorization {c φ f : ℝ → ℝ} {lam x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hf : ContDiffAt ℝ 2 f x) (hφx : φ x ≠ 0)
    (heig : halfSchrodingerOp c φ x = lam * φ x) :
    halfSchrodingerOp (darbouxHalfPotential c φ) f x =
      lam * f x + (1 / 2 : ℝ) * darbouxOp φ (darbouxOp (fun t ↦ (φ t)⁻¹) f) x := by
  have hev : darbouxOp (fun t ↦ (φ t)⁻¹) f =ᶠ[𝓝 x]
      fun t ↦ deriv f t + (deriv φ t / φ t) * f t := by
    filter_upwards [hφ.eventually (by simp), hφ.continuousAt.eventually_ne hφx] with t hφt hnt
    exact darbouxOp_inv_seed (hφt.differentiableAt (by norm_num)) hnt
  have hlog : HasDerivAt (fun t ↦ deriv φ t / φ t)
      ((deriv (deriv φ) x * φ x - deriv φ x * deriv φ x) / (φ x) ^ 2) x :=
    (hasDerivAt_deriv_of_contDiffAt_two hφ).fun_div (hasDerivAt_of_contDiffAt_two hφ) hφx
  have hderiv : deriv (darbouxOp (fun t ↦ (φ t)⁻¹) f) x =
      deriv (deriv f) x +
        (((deriv (deriv φ) x * φ x - deriv φ x * deriv φ x) / (φ x) ^ 2) * f x +
          (deriv φ x / φ x) * deriv f x) :=
    hev.deriv_eq.trans ((hasDerivAt_deriv_of_contDiffAt_two hf).fun_add
      (hlog.fun_mul (hasDerivAt_of_contDiffAt_two hf))).deriv
  have hval : darbouxOp (fun t ↦ (φ t)⁻¹) f x = deriv f x + (deriv φ x / φ x) * f x :=
    hev.eq_of_nhds
  have hlog2 : deriv (deriv (fun t ↦ Real.log (φ t))) x =
      (deriv (deriv φ) x * φ x - (deriv φ x) ^ 2) / (φ x) ^ 2 := by
    have h := ODE.deriv_deriv_log_abs hφ hφx
    rwa [show (fun t ↦ Real.log |φ t|) = fun t ↦ Real.log (φ t) from
      funext fun t ↦ Real.log_abs (φ t)] at h
  rw [halfSchrodingerOp_def, darbouxHalfPotential_def, hlog2, darbouxOp_def, hderiv, hval]
  rw [halfSchrodingerOp_def] at heig
  have hφ2 : deriv (deriv φ) x = 2 * (c x + lam) * φ x := by linarith
  rw [hφ2]; field_simp; ring

/-- **Darboux intertwining relation** `L̃ (D_φ f)(x) = D_φ (L f)(x)`: if `φ, f` are `C^3` at `x`,
`φ x ≠ 0`, and `L φ = lam φ` on a neighborhood of `x`, then `L̃` and `L` intertwine via `D_φ`. -/
theorem darboux_intertwining {c φ f : ℝ → ℝ} {lam x : ℝ}
    (hφ : ContDiffAt ℝ 3 φ x) (hf : ContDiffAt ℝ 3 f x) (hφx : φ x ≠ 0)
    (heig : halfSchrodingerOp c φ =ᶠ[𝓝 x] fun t ↦ lam * φ t) :
    halfSchrodingerOp (darbouxHalfPotential c φ) (darbouxOp φ f) x =
      darbouxOp φ (halfSchrodingerOp c f) x := by
  have hφ2 : ContDiffAt ℝ 2 φ x := hφ.of_le (by norm_num)
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  have hDf2 : ContDiffAt ℝ 2 (darbouxOp φ f) x := by
    have hfn : darbouxOp φ f = fun t ↦ deriv f t - (deriv φ t / φ t) * f t :=
      funext fun _ ↦ darbouxOp_def φ f _
    rw [hfn]
    exact (hf.derivWithin (m := 2) (by norm_num)).sub
      (((hφ.derivWithin (m := 2) (by norm_num)).div hφ2 hφx).mul hf2)
  have hADf_diff : DifferentiableAt ℝ (darbouxOp (fun t ↦ (φ t)⁻¹) (darbouxOp φ f)) x := by
    have hev : darbouxOp (fun t ↦ (φ t)⁻¹) (darbouxOp φ f) =ᶠ[𝓝 x]
        fun t ↦ deriv (darbouxOp φ f) t + (deriv φ t / φ t) * darbouxOp φ f t := by
      filter_upwards [hφ2.eventually (by simp), hφ2.continuousAt.eventually_ne hφx] with t hφt hnt
      exact darbouxOp_inv_seed (hφt.differentiableAt (by norm_num)) hnt
    have hcd : ContDiffAt ℝ 1
        (fun t ↦ deriv (darbouxOp φ f) t + (deriv φ t / φ t) * darbouxOp φ f t) x :=
      (hDf2.derivWithin (m := 1) (by norm_num)).add
        (((hφ2.derivWithin (m := 1) (by norm_num)).div (hφ2.of_le (by norm_num)) hφx).mul
          (hDf2.of_le (by norm_num)))
    exact (hcd.differentiableAt (by simp)).congr_of_eventuallyEq hev
  have hLf_ev : halfSchrodingerOp c f =ᶠ[𝓝 x]
      fun t ↦ lam * f t + (1 / 2 : ℝ) * darbouxOp (fun s ↦ (φ s)⁻¹) (darbouxOp φ f) t := by
    filter_upwards [hφ2.eventually (by simp), hf2.eventually (by simp),
      hφ2.continuousAt.eventually_ne hφx, heig] with t hφt hft hnt heigt
    exact halfSchrodingerOp_eq_factorization hφt hft hnt heigt
  have hLHS := darbouxHalfSchrodingerOp_eq_factorization hφ2 hDf2 hφx heig.eq_of_nhds
  rw [hLHS, darbouxOp_def φ (halfSchrodingerOp c f), hLf_ev.deriv_eq, hLf_ev.eq_of_nhds,
    ((hasDerivAt_of_contDiffAt_two hf2).const_mul lam |>.fun_add
      (hADf_diff.hasDerivAt.const_mul (1 / 2 : ℝ))).deriv,
    darbouxOp_def, darbouxOp_def]
  ring

/-- **Single-step Darboux isospectral property**: if `φ, f` are `C^2` eigenfunctions of
`halfSchrodingerOp c` near `x` with eigenvalues `lam, κ` and `φ x ≠ 0`, then `darbouxOp φ f`
is an eigenfunction of `halfSchrodingerOp (darbouxHalfPotential c φ)` at `x` with eigenvalue `κ`. -/
theorem halfSchrodingerOp_darbouxOp_eigenfun {c φ f : ℝ → ℝ} {lam κ x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hf : ContDiffAt ℝ 2 f x) (hφx : φ x ≠ 0)
    (heigφ : halfSchrodingerOp c φ =ᶠ[𝓝 x] fun t ↦ lam * φ t)
    (heigf : halfSchrodingerOp c f =ᶠ[𝓝 x] fun t ↦ κ * f t) :
    halfSchrodingerOp (darbouxHalfPotential c φ) (darbouxOp φ f) x = κ * darbouxOp φ f x := by
  have heigφ' : ODE.schrodingerOp (fun t ↦ 2 * c t) φ =ᶠ[𝓝 x] fun t ↦ (-2 * lam) * φ t :=
    heigφ.mono fun t ht ↦ by
      rw [halfSchrodingerOp_eq_neg_half_schrodingerOp] at ht; linarith
  have heigf' : ODE.schrodingerOp (fun t ↦ 2 * c t) f =ᶠ[𝓝 x] fun t ↦ (-2 * κ) * f t :=
    heigf.mono fun t ht ↦ by
      rw [halfSchrodingerOp_eq_neg_half_schrodingerOp] at ht; linarith
  have hD_ev : darbouxOp φ f =ᶠ[𝓝 x] ODE.darbouxTransform φ f :=
    (hφ.continuousAt.eventually_ne hφx).mono fun _ hnt ↦ darbouxOp_eq_darbouxTransform hnt
  have hpot : 2 * darbouxHalfPotential c φ x = ODE.darbouxPotential (fun t ↦ 2 * c t) φ x := by
    rw [darbouxHalfPotential_eq_half_darbouxPotential]; ring
  have hmain := ODE.schrodingerOp_darbouxTransform hφ hf hφx heigφ' heigf'
  rw [halfSchrodingerOp_eq_neg_half_schrodingerOp, ODE.schrodingerOp_congr hpot hD_ev, hmain,
    darbouxOp_eq_darbouxTransform hφx]
  ring

/-! ### 3. Iterated Darboux–Crum Theorem -/

/-- **Iterated `n`-step Darboux–Crum isospectral theorem**: for `C^(n + 2)` eigenfunctions `h`
and `ψ` of `halfSchrodingerOp c` near `x` whose prefix Wronskians do not vanish at `x`,
`ODE.crumTransform h ψ` is an eigenfunction of `halfSchrodingerOp (crumHalfPotential c h)` at `x`
with the same eigenvalue `κ`. -/
theorem halfSchrodingerOp_crumTransform {n : ℕ} {c : ℝ → ℝ} {h : Fin n → ℝ → ℝ}
    {lamh : Fin n → ℝ} {ψ : ℝ → ℝ} {κ x : ℝ}
    (hh : ∀ i, ContDiffAt ℝ (n + 2 : ℕ) (h i) x)
    (hψ : ContDiffAt ℝ (n + 2 : ℕ) ψ x)
    (heigh : ∀ i, halfSchrodingerOp c (h i) =ᶠ[𝓝 x] fun t ↦ lamh i * h i t)
    (heigψ : halfSchrodingerOp c ψ =ᶠ[𝓝 x] fun t ↦ κ * ψ t)
    (hW : ∀ (k : ℕ) (hk : k ≤ n),
      ODE.analyticWronskian (fun i : Fin k ↦ h (Fin.castLE hk i)) x ≠ 0) :
    halfSchrodingerOp (crumHalfPotential c h) (ODE.crumTransform h ψ) x =
      κ * ODE.crumTransform h ψ x := by
  have heigh' : ∀ i, ODE.schrodingerOp (fun t ↦ 2 * c t) (h i) =ᶠ[𝓝 x]
      fun t ↦ (-2 * lamh i) * h i t := fun i ↦
    (heigh i).mono fun t ht ↦ by
      rw [halfSchrodingerOp_eq_neg_half_schrodingerOp] at ht; linarith
  have heigψ' : ODE.schrodingerOp (fun t ↦ 2 * c t) ψ =ᶠ[𝓝 x] fun t ↦ (-2 * κ) * ψ t :=
    heigψ.mono fun t ht ↦ by
      rw [halfSchrodingerOp_eq_neg_half_schrodingerOp] at ht; linarith
  have hpot : 2 * crumHalfPotential c h x = ODE.crumPotential (fun t ↦ 2 * c t) h x := by
    rw [crumHalfPotential_eq_half_crumPotential]; ring
  have hmain := ODE.schrodingerOp_crumTransform hh hψ heigh' heigψ' hW
  rw [halfSchrodingerOp_eq_neg_half_schrodingerOp,
    ODE.schrodingerOp_congr hpot EventuallyEq.rfl, hmain]
  ring

private lemma contDiffAt_snoc_aux {m n : ℕ} {h : Fin m → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hh : ∀ i, ContDiffAt ℝ n (h i) x) (hf : ContDiffAt ℝ n f x) (i : Fin (m + 1)) :
    ContDiffAt ℝ n (Fin.snoc (α := fun _ ↦ ℝ → ℝ) h f i) x := by
  by_cases hi : i = Fin.last m
  · subst hi; simpa using hf
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi; simpa using hh j

/-- **Stepwise Crum recursion via `darbouxOp`**: applying `darbouxOp` with seed
`ODE.crumTransform h h_m` to `ODE.crumTransform h ψ` produces `ODE.crumTransform (Fin.snoc h h_m) ψ`
at any point `x` where `W(h)(x) ≠ 0` and `W(h, h_m)(x) ≠ 0`. -/
theorem darbouxOp_crumTransform_eq_crumTransform_snoc {m : ℕ} {h : Fin m → ℝ → ℝ}
    {h_m ψ : ℝ → ℝ} {x : ℝ}
    (hh : ∀ i, ContDiffAt ℝ (m + 1 : ℕ) (h i) x)
    (hh_m : ContDiffAt ℝ (m + 1 : ℕ) h_m x)
    (hψ : ContDiffAt ℝ (m + 1 : ℕ) ψ x)
    (hW0 : ODE.analyticWronskian h x ≠ 0)
    (hW1 : ODE.analyticWronskian (Fin.snoc h h_m) x ≠ 0) :
    darbouxOp (ODE.crumTransform h h_m) (ODE.crumTransform h ψ) x =
      ODE.crumTransform (Fin.snoc h h_m) ψ x := by
  let W₀ : ℝ → ℝ := ODE.analyticWronskian h
  let W₁ : ℝ → ℝ := ODE.analyticWronskian (Fin.snoc h h_m)
  let W₂ : ℝ → ℝ := ODE.analyticWronskian (Fin.snoc h ψ)
  have hW0_cd : ContDiffAt ℝ 1 W₀ x :=
    ODE.contDiffAt_analyticWronskian (n := 1) fun i ↦
      (hh i).of_le (by exact_mod_cast (by omega : 1 + (m - 1) ≤ m + 1))
  have hW1_cd : ContDiffAt ℝ 1 W₁ x :=
    ODE.contDiffAt_analyticWronskian (n := 1) (contDiffAt_snoc_aux
      (fun i ↦ (hh i).of_le (by exact_mod_cast (by omega : 1 + (m + 1 - 1) ≤ m + 1)))
      (hh_m.of_le (by exact_mod_cast (by omega : 1 + (m + 1 - 1) ≤ m + 1))))
  have hW2_cd : ContDiffAt ℝ 1 W₂ x :=
    ODE.contDiffAt_analyticWronskian (n := 1) (contDiffAt_snoc_aux
      (fun i ↦ (hh i).of_le (by exact_mod_cast (by omega : 1 + (m + 1 - 1) ≤ m + 1)))
      (hψ.of_le (by exact_mod_cast (by omega : 1 + (m + 1 - 1) ≤ m + 1))))
  have hd0 : HasDerivAt W₀ (deriv W₀ x) x := (hW0_cd.differentiableAt (by simp)).hasDerivAt
  have hd1 : HasDerivAt W₁ (deriv W₁ x) x := (hW1_cd.differentiableAt (by simp)).hasDerivAt
  have hd2 : HasDerivAt W₂ (deriv W₂ x) x := (hW2_cd.differentiableAt (by simp)).hasDerivAt
  have hc1 : ODE.crumTransform h h_m = fun t ↦ W₁ t / W₀ t :=
    funext fun _ ↦ ODE.crumTransform_def h h_m _
  have hc2 : ODE.crumTransform h ψ = fun t ↦ W₂ t / W₀ t :=
    funext fun _ ↦ ODE.crumTransform_def h ψ _
  have hSJ := ODE.analyticWronskian_pair_wronskian hh hh_m hψ
  rw [ODE.analyticWronskian_pair] at hSJ
  change W₁ x * deriv W₂ x - deriv W₁ x * W₂ x =
    W₀ x * ODE.analyticWronskian (Fin.snoc (Fin.snoc h h_m) ψ) x at hSJ
  rw [darbouxOp_def, hc1, hc2, (hd1.fun_div hd0 hW0).deriv, (hd2.fun_div hd0 hW0).deriv,
    ODE.crumTransform_def]
  change (deriv W₂ x * W₀ x - W₂ x * deriv W₀ x) / W₀ x ^ 2 -
      (deriv W₁ x * W₀ x - W₁ x * deriv W₀ x) / W₀ x ^ 2 / (W₁ x / W₀ x) * (W₂ x / W₀ x) =
    ODE.analyticWronskian (Fin.snoc (Fin.snoc h h_m) ψ) x / W₁ x
  have hW0' : W₀ x ≠ 0 := hW0
  have hW1' : W₁ x ≠ 0 := hW1
  field_simp
  linear_combination W₀ x * hSJ

/-! ### 4. Darboux Integral Identity and Lagrange–Green Symmetry -/

/-- Pointwise derivative identity underlying the Darboux inner-product recursion: if `h, g` are
`C^2` eigenfunctions of `halfSchrodingerOp c` at `x` with eigenvalues `lam, κ`, `h x ≠ 0`, and
`f` is `C^1` at `x`, then `(f · D_h g)'(x) = D_h f(x) D_h g(x) - 2 (lam - κ) f(x) g(x)`. -/
theorem hasDerivAt_mul_darbouxOp {c h f g : ℝ → ℝ} {lam κ x : ℝ}
    (hh : ContDiffAt ℝ 2 h x) (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 2 g x)
    (hhx : h x ≠ 0)
    (heigh : halfSchrodingerOp c h x = lam * h x)
    (heigg : halfSchrodingerOp c g x = κ * g x) :
    HasDerivAt (fun y ↦ f y * darbouxOp h g y)
      (darbouxOp h f x * darbouxOp h g x - 2 * (lam - κ) * (f x * g x)) x := by
  have hfd : HasDerivAt f (deriv f x) x := (hf.differentiableAt (by simp)).hasDerivAt
  refine (hfd.fun_mul (hasDerivAt_darbouxOp hh hg hhx)).congr_deriv ?_
  rw [halfSchrodingerOp_def] at heigh heigg
  have hh2 : deriv (deriv h) x = 2 * (c x + lam) * h x := by linarith
  have hg2 : deriv (deriv g) x = 2 * (c x + κ) * g x := by linarith
  rw [darbouxOp_def, darbouxOp_def, hh2, hg2]
  field_simp; ring

private lemma continuousOn_darbouxOp_of_Icc {l r a b : ℝ} {h f : ℝ → ℝ}
    (hla : l < a) (hbr : b < r)
    (hh : ContDiffOn ℝ 2 h (Ioo l r)) (hf : ContDiffOn ℝ 2 f (Ioo l r))
    (hpos : ∀ y ∈ Ioo l r, 0 < h y) :
    ContinuousOn (darbouxOp h f) (Icc a b) := by
  intro y hy
  have hy_oo : y ∈ Ioo l r := Icc_subset_Ioo hla hbr hy
  have hnhds : Ioo l r ∈ 𝓝 y := isOpen_Ioo.mem_nhds hy_oo
  have hht : ContDiffAt ℝ 2 h y := hh.contDiffAt hnhds
  have hft : ContDiffAt ℝ 2 f y := hf.contDiffAt hnhds
  have hfn : darbouxOp h f = fun t ↦ deriv f t - (deriv h t / h t) * f t :=
    funext fun _ ↦ darbouxOp_def h f _
  have hcont : ContinuousAt (darbouxOp h f) y := by
    rw [hfn]
    exact ((hft.derivWithin (m := 1) (by norm_num)).continuousAt).sub
      ((((hht.derivWithin (m := 1) (by norm_num)).continuousAt).div hht.continuousAt
        (hpos y hy_oo).ne').mul hft.continuousAt)
  exact hcont.continuousWithinAt

/-- **Darboux inner-product identity** on `[a, b] ⊆ (l, r)`: for `C^2` functions `h, f, g` on
`(l, r)` with `h > 0`, `L h = lam h`, and `L g = κ g` on `(l, r)`,
`∫_a^b D_h f · D_h g = [f · D_h g]_a^b + 2 (lam - κ) ∫_a^b f · g`. -/
theorem integral_darbouxOp_mul_darbouxOp {l r a b : ℝ} {c h f g : ℝ → ℝ} {lam κ : ℝ}
    (hla : l < a) (hab : a ≤ b) (hbr : b < r)
    (hh : ContDiffOn ℝ 2 h (Ioo l r))
    (hf : ContDiffOn ℝ 2 f (Ioo l r))
    (hg : ContDiffOn ℝ 2 g (Ioo l r))
    (hpos : ∀ y ∈ Ioo l r, 0 < h y)
    (heigh : ∀ y ∈ Ioo l r, halfSchrodingerOp c h y = lam * h y)
    (heigg : ∀ y ∈ Ioo l r, halfSchrodingerOp c g y = κ * g y) :
    ∫ y in a..b, darbouxOp h f y * darbouxOp h g y =
      (f b * darbouxOp h g b - f a * darbouxOp h g a) +
        2 * (lam - κ) * ∫ y in a..b, f y * g y := by
  have hsub : uIcc a b ⊆ Ioo l r := by rw [uIcc_of_le hab]; exact Icc_subset_Ioo hla hbr
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt (fun t ↦ f t * darbouxOp h g t)
        (darbouxOp h f y * darbouxOp h g y - 2 * (lam - κ) * (f y * g y)) y := by
    intro y hy
    have hy_oo : y ∈ Ioo l r := hsub hy
    have hnhds : Ioo l r ∈ 𝓝 y := isOpen_Ioo.mem_nhds hy_oo
    exact hasDerivAt_mul_darbouxOp (hh.contDiffAt hnhds)
      ((hf.contDiffAt hnhds).of_le (by norm_num)) (hg.contDiffAt hnhds)
      (hpos y hy_oo).ne' (heigh y hy_oo) (heigg y hy_oo)
  have hcDf : ContinuousOn (darbouxOp h f) (Icc a b) :=
    continuousOn_darbouxOp_of_Icc hla hbr hh hf hpos
  have hcDg : ContinuousOn (darbouxOp h g) (Icc a b) :=
    continuousOn_darbouxOp_of_Icc hla hbr hh hg hpos
  have hcf : ContinuousOn f (Icc a b) :=
    (hf.continuousOn).mono (Icc_subset_Ioo hla hbr)
  have hcg : ContinuousOn g (Icc a b) :=
    (hg.continuousOn).mono (Icc_subset_Ioo hla hbr)
  have hi1 : IntervalIntegrable (fun y ↦ darbouxOp h f y * darbouxOp h g y)
      MeasureTheory.volume a b :=
    (hcDf.mul hcDg).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun y ↦ f y * g y) MeasureTheory.volume a b :=
    (hcf.mul hcg).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.sub (hi2.const_mul _))
  rw [intervalIntegral.integral_sub hi1 (hi2.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma tendsto_one_div_add_three :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)).congr
    fun n ↦ by simp only [Function.comp_apply]; push_cast; ring_nf

private lemma tendsto_one_sub_one_div_add_three :
    Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 1) := by
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_three

private lemma tendsto_intervalIntegral_Ioo_zero_one {F : ℝ → ℝ}
    (hF : IntervalIntegrable F MeasureTheory.volume 0 1) :
    Tendsto (fun n : ℕ ↦ ∫ y in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), F y) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, F y)) := by
  have hF_icc : MeasureTheory.IntegrableOn F (uIcc (0 : ℝ) 1) MeasureTheory.volume := by
    rw [uIcc_of_le (by norm_num)]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hF
  have hcont : ContinuousOn (fun t ↦ ∫ y in (0 : ℝ)..t, F y) (Icc 0 1) := by
    simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hF_icc
  have ha_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_three
      (Eventually.of_forall fun n ↦ ⟨by positivity, by
        rw [div_le_one (by positivity)]; linarith⟩)
  have hb_tend : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_sub_one_div_add_three
      (Eventually.of_forall fun n ↦ ⟨by
        have : (1 : ℝ) / (n + 3 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith, by
        have : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
        linarith⟩)
  have heq : (fun n : ℕ ↦ ∫ y in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), F y) =
      fun n : ℕ ↦ (∫ y in (0 : ℝ)..(1 - 1 / (n + 3 : ℝ)), F y) -
        (∫ y in (0 : ℝ)..(1 / (n + 3 : ℝ)), F y) := by
    ext n
    have ha_mem : (1 : ℝ) / (n + 3 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le (by norm_num)]
      exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have hb_mem : 1 - (1 : ℝ) / (n + 3 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le (by norm_num)]
      exact ⟨by
        have : (1 : ℝ) / (n + 3 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith, by
        have : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
        linarith⟩
    have h1 := hF.mono_set (uIcc_subset_uIcc left_mem_uIcc ha_mem)
    have h2 := hF.mono_set (uIcc_subset_uIcc ha_mem hb_mem)
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [heq]
  have hlim := (hcont 1 ⟨by norm_num, le_rfl⟩ |>.tendsto.comp hb_tend).sub
    (hcont 0 ⟨le_rfl, by norm_num⟩ |>.tendsto.comp ha_tend)
  simpa using hlim

/-- **Improper `L^2(0, 1)` Darboux norm recursion**: if `h, g` are `C^2` eigenfunctions of
`halfSchrodingerOp c` on `(0, 1)` with `h > 0`, `g^2` and `(D_h g)^2` are integrable on `[0, 1]`,
and `g · D_h g` vanishes at both endpoints `0⁺` and `1⁻`, then
`∫_0^1 (D_h g)^2 = 2 (lam - κ) ∫_0^1 g^2`. -/
theorem integral_darbouxOp_sq_Ioo_zero_one {c h g : ℝ → ℝ} {lam κ : ℝ}
    (hh : ContDiffOn ℝ 2 h (Ioo 0 1))
    (hg : ContDiffOn ℝ 2 g (Ioo 0 1))
    (hpos : ∀ y ∈ Ioo 0 1, 0 < h y)
    (heigh : ∀ y ∈ Ioo 0 1, halfSchrodingerOp c h y = lam * h y)
    (heigg : ∀ y ∈ Ioo 0 1, halfSchrodingerOp c g y = κ * g y)
    (hg_int : IntervalIntegrable (fun y ↦ g y ^ 2) MeasureTheory.volume 0 1)
    (hDg_int : IntervalIntegrable (fun y ↦ darbouxOp h g y ^ 2) MeasureTheory.volume 0 1)
    (h0 : Tendsto (fun y ↦ g y * darbouxOp h g y) (𝓝[Ioi 0] 0) (𝓝 0))
    (h1 : Tendsto (fun y ↦ g y * darbouxOp h g y) (𝓝[Iio 1] 1) (𝓝 0)) :
    ∫ y in (0 : ℝ)..1, (darbouxOp h g y) ^ 2 =
      2 * (lam - κ) * ∫ y in (0 : ℝ)..1, (g y) ^ 2 := by
  have hseq : ∀ n : ℕ,
      ∫ y in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), (darbouxOp h g y) ^ 2 =
        (g (1 - 1 / (n + 3 : ℝ)) * darbouxOp h g (1 - 1 / (n + 3 : ℝ)) -
          g (1 / (n + 3 : ℝ)) * darbouxOp h g (1 / (n + 3 : ℝ))) +
          2 * (lam - κ) * ∫ y in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), (g y) ^ 2 := by
    intro n
    have ha : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
    have hab : (1 : ℝ) / (n + 3 : ℝ) ≤ 1 - 1 / (n + 3 : ℝ) := by
      have h2 : (2 : ℝ) / (n + 3 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hadd : (1 : ℝ) / (n + 3 : ℝ) + 1 / (n + 3 : ℝ) = 2 / (n + 3 : ℝ) := by ring
      linarith
    have hb : 1 - (1 : ℝ) / (n + 3 : ℝ) < 1 := by linarith
    simpa only [sq] using
      integral_darbouxOp_mul_darbouxOp ha hab hb hh hg hg hpos heigh heigg
  have ha_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝[Ioi 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_three
      (Eventually.of_forall fun n ↦ by change (0 : ℝ) < 1 / (n + 3 : ℝ); positivity)
  have hb_tend : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝[Iio 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_sub_one_div_add_three
      (Eventually.of_forall fun n ↦ by
        change 1 - (1 : ℝ) / (n + 3 : ℝ) < 1
        have : (0 : ℝ) < 1 / (n + 3 : ℝ) := by positivity
        linarith)
  have hLHS := tendsto_intervalIntegral_Ioo_zero_one hDg_int
  have hRHS : Tendsto (fun n : ℕ ↦
      (g (1 - 1 / (n + 3 : ℝ)) * darbouxOp h g (1 - 1 / (n + 3 : ℝ)) -
        g (1 / (n + 3 : ℝ)) * darbouxOp h g (1 / (n + 3 : ℝ))) +
        2 * (lam - κ) * ∫ y in (1 / (n + 3 : ℝ))..(1 - 1 / (n + 3 : ℝ)), (g y) ^ 2)
      atTop (𝓝 (2 * (lam - κ) * ∫ y in (0 : ℝ)..1, (g y) ^ 2)) := by
    simpa using ((h1.comp hb_tend).sub (h0.comp ha_tend)).add
      ((tendsto_intervalIntegral_Ioo_zero_one hg_int).const_mul (2 * (lam - κ)))
  exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (hseq n).symm)

/-- **Lagrange–Green symmetry** for `halfSchrodingerOp c` on `[a, b] ⊆ (l, r)`: for `C^2`
functions `f, g` on `(l, r)`,
`∫_a^b (L f · g - f · L g) = (1 / 2) [(f' g - f g')]_a^b`. -/
theorem integral_halfSchrodingerOp_symm {l r a b : ℝ} {c f g : ℝ → ℝ}
    (hla : l < a) (hab : a ≤ b) (hbr : b < r)
    (hf : ContDiffOn ℝ 2 f (Ioo l r)) (hg : ContDiffOn ℝ 2 g (Ioo l r)) :
    ∫ y in a..b, (halfSchrodingerOp c f y * g y - f y * halfSchrodingerOp c g y) =
      (1 / 2 : ℝ) *
        ((deriv f b * g b - f b * deriv g b) - (deriv f a * g a - f a * deriv g a)) := by
  have hsub : uIcc a b ⊆ Ioo l r := by rw [uIcc_of_le hab]; exact Icc_subset_Ioo hla hbr
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt (fun t ↦ (1 / 2 : ℝ) * (deriv f t * g t - f t * deriv g t))
        (halfSchrodingerOp c f y * g y - f y * halfSchrodingerOp c g y) y := by
    intro y hy
    have hnhds : Ioo l r ∈ 𝓝 y := isOpen_Ioo.mem_nhds (hsub hy)
    have hft := hf.contDiffAt hnhds
    have hgt := hg.contDiffAt hnhds
    refine ((((hasDerivAt_deriv_of_contDiffAt_two hft).fun_mul
      (hasDerivAt_of_contDiffAt_two hgt)).fun_sub
      ((hasDerivAt_of_contDiffAt_two hft).fun_mul
        (hasDerivAt_deriv_of_contDiffAt_two hgt))).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [halfSchrodingerOp_def, halfSchrodingerOp_def]; ring
  have hcont : ContinuousOn
      (fun y ↦ halfSchrodingerOp c f y * g y - f y * halfSchrodingerOp c g y) (Icc a b) := by
    have heq : (fun y ↦ halfSchrodingerOp c f y * g y - f y * halfSchrodingerOp c g y) =
        fun y ↦ (1 / 2 : ℝ) * (deriv (deriv f) y * g y - f y * deriv (deriv g) y) :=
      funext fun y ↦ by rw [halfSchrodingerOp_def, halfSchrodingerOp_def]; ring
    rw [heq]
    intro y hy
    have hnhds : Ioo l r ∈ 𝓝 y := isOpen_Ioo.mem_nhds (Icc_subset_Ioo hla hbr hy)
    have hft := hf.contDiffAt hnhds
    have hgt := hg.contDiffAt hnhds
    have hf2 : ContinuousAt (deriv (deriv f)) y :=
      ((hft.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
    have hg2 : ContinuousAt (deriv (deriv g)) y :=
      ((hgt.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
    exact (continuousAt_const.mul
      ((hf2.mul hgt.continuousAt).sub (hft.continuousAt.mul hg2))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hab)
  linarith

end Papers.arxiv_2501_11092
