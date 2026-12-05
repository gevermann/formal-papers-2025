module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "Multi-parameter isospectral
   Fokker-Planck equations", arXiv:2506.12939 (v1), https://arxiv.org/abs/2506.12939. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fokker–Planck and Stationary Schrödinger Correspondence

Formalization of Section II (`\ref{FPE}`–`\ref{sol}`) of Choon-Lin Ho, "Multi-parameter
isospectral Fokker-Planck equations" (`arXiv:2506.12939v1`), together with general first-order
supersymmetric (SUSY) ladder operators, logarithmic-derivative Darboux operators, and ground-state
Fokker–Planck similarity identities used throughout the paper.

## Main declarations

* `fpeOp`: 1D Fokker–Planck differential operator `L P(x) = -(D(x) P(x))' + P''(x)`, with
  congruence and linearity (`fpeOp_congr`, `fpeOp_add`, `fpeOp_smul`, `fpeOp_finset_sum`).
* `driftPotential`, `driftOfSuperpotential`, `susyPotential`, `partnerSusyPotential`, `susyLower`,
  `susyRaise`: superpotential `W`, drift `D^(0) = -2 W'`, SUSY partner potentials `W'^2 ∓ W''`,
  and factorization `susyRaise_comp_susyLower_eq_schrodingerOp` /
  `susyLower_comp_susyRaise_eq_schrodingerOp`.
* `logDarbouxLower`, `logDarbouxRaise`: logarithmic-derivative Darboux operators
  `±∂_x - (log |φ₀|)'`, intertwining identities (`logDarbouxRaise_comp_logDarbouxLower`,
  `logDarbouxLower_comp_logDarbouxRaise`), and inverse-seed zero/eigenmode preservation
  (`logDarbouxRaise_inv`, `schrodingerOp_darbouxPotential_inv`).
* `zeroMode`, `fpeOp_two_deriv_log_abs_mul`, `fpeOp_two_deriv_log_abs_mul_eigen`,
  `fpe_mode_iff_schrodingerOp`, `fpe_eigenmode_solves`: ground-state similarity conjugation
  and equivalence between separable FPE modes and stationary Schrödinger eigenstates.
* `hasDerivAt_mul_susyLower`, `integral_mul_schrodingerOp_eq_Icc`, `eigenvalue_nonneg_of_Icc`,
  `integral_mul_schrodingerOp_eq_univ`, `eigenvalue_nonneg_of_univ`: integration by parts and
  nonnegativity of Schrödinger/FPE eigenvalues on bounded intervals and on `ℝ`.
* `fpeFiniteExpansion`, `fpeEigenExpansion`, `coeff_eq_integral_of_expansion`,
  `fpeFiniteExpansion_solves_fpe`, `fpeEigenExpansion_solves_fpe`: eigenfunction expansion of FPE
  solutions and orthonormal coefficient extraction.

## Source correspondence

* `IsoFPE_v2.tex`, Section II (`\ref{FPE}`–`\ref{sol}`,
  lines 89–151):
  - `\eqref{FPE}`: `fpeOp`, `fpeOp_congr`, `fpeOp_add`, `fpeOp_smul`, `fpeOp_finset_sum`.
  - `\eqref{P}`–`\eqref{H}`, Eqs. (4)–(5): `driftPotential`, `driftOfSuperpotential`,
    `susyPotential`, `partnerSusyPotential`, `susyLower`, `susyRaise`,
    `susyRaise_comp_susyLower_eq_schrodingerOp`, `susyLower_comp_susyRaise_eq_schrodingerOp`,
    `fpe_mode_iff_schrodingerOp`, `fpe_eigenmode_solves`.
  - Eq. (6): `hasDerivAt_mul_susyLower`, `integral_mul_schrodingerOp_eq_Icc`,
    `eigenvalue_nonneg_of_Icc`, `integral_mul_schrodingerOp_eq_univ`, `eigenvalue_nonneg_of_univ`.
  - Eqs. (7)–(8): `zeroMode`, `susyLower_zeroMode`, `schrodingerOp_zeroMode`,
    `driftOfSuperpotential_eq_two_deriv_log_zeroMode`, `logDarbouxLower`, `logDarbouxRaise`,
    `fpeOp_two_deriv_log_abs_mul`, `fpeOp_two_deriv_log_abs_mul_eigen`.
  - `\eqref{c}`–`\eqref{sol}`: `fpeFiniteExpansion`, `fpeEigenExpansion`,
    `coeff_eq_integral_of_expansion`, `fpeFiniteExpansion_solves_fpe`,
    `fpeEigenExpansion_solves_fpe`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_12939

private lemma hasDerivAt_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv_of_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt

private lemma eventually_differentiableAt_of_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
  (hf.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)

private lemma eventually_contDiffAt_one_of_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ 1 f t :=
  (hf.eventually (by simp)).mono fun _ ht ↦ ht.of_le (by norm_num)

private lemma deriv_neg_fun (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ -f y) x = -deriv f x := by
  rw [show (fun y ↦ -f y) = fun y ↦ (-1 : ℝ) * f y from funext fun _ ↦ by ring,
    deriv_const_mul_field]
  ring

/-! ### 1. Fokker–Planck Differential Operator -/

/-- The 1D Fokker–Planck differential operator with unit diffusion and drift `D`:
`fpeOp D P x = -(D(x) P(x))' + P''(x)`. -/
noncomputable def fpeOp (D P : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y ↦ D y * P y) x + deriv (deriv P) x

/-- Definitional formula for `fpeOp`. -/
theorem fpeOp_def (D P : ℝ → ℝ) (x : ℝ) :
    fpeOp D P x = -deriv (fun y ↦ D y * P y) x + deriv (deriv P) x := rfl

@[simp, grind =]
theorem fpeOp_apply (D P : ℝ → ℝ) (x : ℝ) :
    fpeOp D P x = -deriv (fun y ↦ D y * P y) x + deriv (deriv P) x := rfl

theorem fpeOp_zero (D : ℝ → ℝ) (x : ℝ) : fpeOp D 0 x = 0 := by simp

/-- Local congruence of `fpeOp` under neighborhood equality of drift and density. -/
theorem fpeOp_congr {D₁ D₂ P₁ P₂ : ℝ → ℝ} {x : ℝ}
    (hD : D₁ =ᶠ[𝓝 x] D₂) (hP : P₁ =ᶠ[𝓝 x] P₂) :
    fpeOp D₁ P₁ x = fpeOp D₂ P₂ x := by
  have hmul : (fun y ↦ D₁ y * P₁ y) =ᶠ[𝓝 x] fun y ↦ D₂ y * P₂ y := hD.mul hP
  rw [fpeOp_def, fpeOp_def, hmul.deriv_eq, hP.deriv.deriv_eq]

/-- Additivity of `fpeOp` in the density for a `C^1` drift `D` and `C^2` densities at `x`. -/
theorem fpeOp_add {D P₁ P₂ : ℝ → ℝ} {x : ℝ}
    (hD : ContDiffAt ℝ 1 D x) (hP₁ : ContDiffAt ℝ 2 P₁ x) (hP₂ : ContDiffAt ℝ 2 P₂ x) :
    fpeOp D (fun y ↦ P₁ y + P₂ y) x = fpeOp D P₁ x + fpeOp D P₂ x := by
  have h1 : DifferentiableAt ℝ (fun y ↦ D y * P₁ y) x :=
    (hD.differentiableAt (by simp)).mul (hP₁.differentiableAt (by norm_num))
  have h2 : DifferentiableAt ℝ (fun y ↦ D y * P₂ y) x :=
    (hD.differentiableAt (by simp)).mul (hP₂.differentiableAt (by norm_num))
  have hmul : (fun y ↦ D y * (P₁ y + P₂ y)) = fun y ↦ D y * P₁ y + D y * P₂ y :=
    funext fun y ↦ mul_add (D y) (P₁ y) (P₂ y)
  have hderiv : deriv (fun y ↦ P₁ y + P₂ y) =ᶠ[𝓝 x] fun y ↦ deriv P₁ y + deriv P₂ y :=
    ((eventually_differentiableAt_of_two hP₁).and (eventually_differentiableAt_of_two hP₂)).mono
      fun _ ⟨ha, hb⟩ ↦ deriv_fun_add ha hb
  rw [fpeOp_def, hmul, deriv_fun_add h1 h2, hderiv.deriv_eq,
    deriv_fun_add (hasDerivAt_deriv_of_two hP₁).differentiableAt
      (hasDerivAt_deriv_of_two hP₂).differentiableAt,
    fpeOp_def, fpeOp_def]
  ring

/-- Scalar homogeneity of `fpeOp` in the density. -/
theorem fpeOp_smul (D : ℝ → ℝ) (c : ℝ) (P : ℝ → ℝ) (x : ℝ) :
    fpeOp D (fun y ↦ c * P y) x = c * fpeOp D P x := by
  rw [fpeOp_def,
    show (fun y ↦ D y * (c * P y)) = fun y ↦ c * (D y * P y) from funext fun _ ↦ by ring,
    deriv_const_mul_field c,
    show deriv (fun y ↦ c * P y) = fun y ↦ c * deriv P y from
      funext fun _ ↦ deriv_const_mul_field c,
    deriv_const_mul_field c, fpeOp_def]
  ring

/-- Finite-sum linearity of `fpeOp` for a `C^1` drift `D` and `C^2` summands at `x`. -/
theorem fpeOp_finset_sum {ι : Type*} (s : Finset ι) {D : ℝ → ℝ} {P : ι → ℝ → ℝ} {x : ℝ}
    (hD : ContDiffAt ℝ 1 D x) (hP : ∀ i ∈ s, ContDiffAt ℝ 2 (P i) x) :
    fpeOp D (fun y ↦ ∑ i ∈ s, P i y) x = ∑ i ∈ s, fpeOp D (P i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum_cd : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, P i y) x :=
      ContDiffAt.sum fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [fpeOp_add hD (hP a (Finset.mem_insert_self a s)) hsum_cd,
      ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))]

/-! ### 2. Superpotential, Drift Potential, and SUSY Ladder Operators -/

/-- The Fokker–Planck drift potential `U(x) = 2 W(x)` associated with superpotential `W`. -/
noncomputable def driftPotential (W : ℝ → ℝ) (x : ℝ) : ℝ := 2 * W x

/-- Definitional formula for `driftPotential`. -/
theorem driftPotential_def (W : ℝ → ℝ) (x : ℝ) : driftPotential W x = 2 * W x := rfl

@[simp, grind =]
theorem driftPotential_apply (W : ℝ → ℝ) (x : ℝ) : driftPotential W x = 2 * W x := rfl

/-- The Fokker–Planck drift coefficient `D^(0)(x) = -2 W'(x)` associated with `W`. -/
noncomputable def driftOfSuperpotential (W : ℝ → ℝ) (x : ℝ) : ℝ := -2 * deriv W x

/-- Definitional formula for `driftOfSuperpotential`. -/
theorem driftOfSuperpotential_def (W : ℝ → ℝ) (x : ℝ) :
    driftOfSuperpotential W x = -2 * deriv W x := rfl

@[simp, grind =]
theorem driftOfSuperpotential_apply (W : ℝ → ℝ) (x : ℝ) :
    driftOfSuperpotential W x = -2 * deriv W x := rfl

/-- The supersymmetric Schrödinger potential `V_-(x) = W'(x)^2 - W''(x)`. -/
noncomputable def susyPotential (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv W x) ^ 2 - deriv (deriv W) x

/-- Definitional formula for `susyPotential`. -/
theorem susyPotential_def (W : ℝ → ℝ) (x : ℝ) :
    susyPotential W x = (deriv W x) ^ 2 - deriv (deriv W) x := rfl

@[simp, grind =]
theorem susyPotential_apply (W : ℝ → ℝ) (x : ℝ) :
    susyPotential W x = (deriv W x) ^ 2 - deriv (deriv W) x := rfl

/-- The partner supersymmetric Schrödinger potential `V_+(x) = W'(x)^2 + W''(x)`. -/
noncomputable def partnerSusyPotential (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv W x) ^ 2 + deriv (deriv W) x

/-- Definitional formula for `partnerSusyPotential`. -/
theorem partnerSusyPotential_def (W : ℝ → ℝ) (x : ℝ) :
    partnerSusyPotential W x = (deriv W x) ^ 2 + deriv (deriv W) x := rfl

@[simp, grind =]
theorem partnerSusyPotential_apply (W : ℝ → ℝ) (x : ℝ) :
    partnerSusyPotential W x = (deriv W x) ^ 2 + deriv (deriv W) x := rfl

/-- First-order supersymmetric lowering operator `A^(0) φ(x) = φ'(x) + W'(x) φ(x)`. -/
noncomputable def susyLower (W φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv φ x + deriv W x * φ x

/-- Definitional formula for `susyLower`. -/
theorem susyLower_def (W φ : ℝ → ℝ) (x : ℝ) :
    susyLower W φ x = deriv φ x + deriv W x * φ x := rfl

@[simp, grind =]
theorem susyLower_apply (W φ : ℝ → ℝ) (x : ℝ) :
    susyLower W φ x = deriv φ x + deriv W x * φ x := rfl

/-- First-order supersymmetric raising operator `A^(0)† φ(x) = -φ'(x) + W'(x) φ(x)`. -/
noncomputable def susyRaise (W φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv φ x + deriv W x * φ x

/-- Definitional formula for `susyRaise`. -/
theorem susyRaise_def (W φ : ℝ → ℝ) (x : ℝ) :
    susyRaise W φ x = -deriv φ x + deriv W x * φ x := rfl

@[simp, grind =]
theorem susyRaise_apply (W φ : ℝ → ℝ) (x : ℝ) :
    susyRaise W φ x = -deriv φ x + deriv W x * φ x := rfl

/-- The drift coefficient `D^(0)(x) = -2 W'(x)` equals `-U'(x)` for differentiable `W`. -/
theorem driftOfSuperpotential_eq_neg_deriv_driftPotential {W : ℝ → ℝ} {x : ℝ}
    (hW : DifferentiableAt ℝ W x) :
    driftOfSuperpotential W x = -deriv (driftPotential W) x := by
  have hd : HasDerivAt (driftPotential W) (2 * deriv W x) x := by
    rw [show driftPotential W = fun y ↦ 2 * W y from funext (driftPotential_def W)]
    exact hW.hasDerivAt.const_mul 2
  rw [driftOfSuperpotential_def, hd.deriv]
  ring

/-- Factorization of the Schrödinger Hamiltonian `H = A^(0)† A^(0)` for `C^2` functions. -/
theorem susyRaise_comp_susyLower_eq_schrodingerOp {W φ : ℝ → ℝ} {x : ℝ}
    (hW : ContDiffAt ℝ 2 W x) (hφ : ContDiffAt ℝ 2 φ x) :
    susyRaise W (susyLower W φ) x = ODE.schrodingerOp (susyPotential W) φ x := by
  have hd : HasDerivAt (susyLower W φ)
      (deriv (deriv φ) x + (deriv (deriv W) x * φ x + deriv W x * deriv φ x)) x := by
    rw [show susyLower W φ = fun y ↦ deriv φ y + deriv W y * φ y from
      funext (susyLower_def W φ)]
    exact (hasDerivAt_deriv_of_two hφ).fun_add
      ((hasDerivAt_deriv_of_two hW).fun_mul (hasDerivAt_of_two hφ))
  rw [susyRaise_def, hd.deriv, susyLower_def, ODE.schrodingerOp_def, susyPotential_def]
  ring

/-- Factorization of the partner Hamiltonian `H^(1) = A^(0) A^(0)†` for `C^2` functions. -/
theorem susyLower_comp_susyRaise_eq_schrodingerOp {W φ : ℝ → ℝ} {x : ℝ}
    (hW : ContDiffAt ℝ 2 W x) (hφ : ContDiffAt ℝ 2 φ x) :
    susyLower W (susyRaise W φ) x = ODE.schrodingerOp (partnerSusyPotential W) φ x := by
  have hd : HasDerivAt (susyRaise W φ)
      (-deriv (deriv φ) x + (deriv (deriv W) x * φ x + deriv W x * deriv φ x)) x := by
    rw [show susyRaise W φ = fun y ↦ -deriv φ y + deriv W y * φ y from
      funext (susyRaise_def W φ)]
    exact (hasDerivAt_deriv_of_two hφ).fun_neg.fun_add
      ((hasDerivAt_deriv_of_two hW).fun_mul (hasDerivAt_of_two hφ))
  rw [susyLower_def, hd.deriv, susyRaise_def, ODE.schrodingerOp_def, partnerSusyPotential_def]
  ring

/-! ### 3. Log-Derivative Darboux Operators -/

/-- Logarithmic-derivative Darboux lowering operator
`logDarbouxLower φ₀ φ x = φ'(x) - (φ₀'(x) / φ₀(x)) φ(x)`. -/
noncomputable def logDarbouxLower (φ₀ φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv φ x - (deriv φ₀ x / φ₀ x) * φ x

/-- Definitional formula for `logDarbouxLower`. -/
theorem logDarbouxLower_def (φ₀ φ : ℝ → ℝ) (x : ℝ) :
    logDarbouxLower φ₀ φ x = deriv φ x - (deriv φ₀ x / φ₀ x) * φ x := rfl

@[simp, grind =]
theorem logDarbouxLower_apply (φ₀ φ : ℝ → ℝ) (x : ℝ) :
    logDarbouxLower φ₀ φ x = deriv φ x - (deriv φ₀ x / φ₀ x) * φ x := rfl

/-- Logarithmic-derivative Darboux raising operator
`logDarbouxRaise φ₀ φ x = -φ'(x) - (φ₀'(x) / φ₀(x)) φ(x)`. -/
noncomputable def logDarbouxRaise (φ₀ φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv φ x - (deriv φ₀ x / φ₀ x) * φ x

/-- Definitional formula for `logDarbouxRaise`. -/
theorem logDarbouxRaise_def (φ₀ φ : ℝ → ℝ) (x : ℝ) :
    logDarbouxRaise φ₀ φ x = -deriv φ x - (deriv φ₀ x / φ₀ x) * φ x := rfl

@[simp, grind =]
theorem logDarbouxRaise_apply (φ₀ φ : ℝ → ℝ) (x : ℝ) :
    logDarbouxRaise φ₀ φ x = -deriv φ x - (deriv φ₀ x / φ₀ x) * φ x := rfl

/-- Where `φ₀ x ≠ 0`, `logDarbouxLower φ₀ φ x` agrees with `ODE.darbouxTransform φ₀ φ x`. -/
theorem logDarbouxLower_eq_darbouxTransform {φ₀ φ : ℝ → ℝ} {x : ℝ} (h0 : φ₀ x ≠ 0) :
    logDarbouxLower φ₀ φ x = ODE.darbouxTransform φ₀ φ x := by
  rw [logDarbouxLower_def, ODE.darbouxTransform_eq_sub h0]

private lemma deriv_neg_log_abs {φ₀ : ℝ → ℝ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 1 φ₀ x) (h0 : φ₀ x ≠ 0) :
    deriv (fun y ↦ -Real.log |φ₀ y|) x = -(deriv φ₀ x / φ₀ x) := by
  have hfn : (fun y ↦ -Real.log |φ₀ y|) = fun y ↦ -Real.log (φ₀ y) :=
    funext fun y ↦ by rw [Real.log_abs]
  rw [hfn, deriv_neg_fun, ((hφ₀.differentiableAt (by simp)).hasDerivAt.log h0).deriv]

private lemma deriv_deriv_neg_log_abs {φ₀ : ℝ → ℝ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (h0 : φ₀ x ≠ 0) :
    deriv (deriv (fun y ↦ -Real.log |φ₀ y|)) x =
      -((deriv (deriv φ₀) x * φ₀ x - (deriv φ₀ x) ^ 2) / (φ₀ x) ^ 2) := by
  have hfn : deriv (fun y ↦ -Real.log |φ₀ y|) =
      fun y ↦ -deriv (fun z ↦ Real.log |φ₀ z|) y := funext fun y ↦ deriv_neg_fun _ y
  rw [hfn, deriv_neg_fun, ODE.deriv_deriv_log_abs hφ₀ h0]

private lemma contDiffAt_neg_log_abs_of_two {φ₀ : ℝ → ℝ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (h0 : φ₀ x ≠ 0) :
    ContDiffAt ℝ 2 (fun y ↦ -Real.log |φ₀ y|) x := by
  have hfn : (fun y ↦ -Real.log |φ₀ y|) = fun y ↦ -(1 / 2 : ℝ) * Real.log (φ₀ y ^ 2) :=
    funext fun y ↦ by rw [Real.log_abs, Real.log_pow]; push_cast; ring
  rw [hfn]
  exact contDiffAt_const.mul ((hφ₀.pow 2).log (pow_ne_zero 2 h0))

/-- For `C^1` nonvanishing `φ₀` at `x`, `logDarbouxLower φ₀` is `susyLower (-log |φ₀|)`. -/
theorem logDarbouxLower_eq_susyLower_neg_log_abs {φ₀ φ : ℝ → ℝ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 1 φ₀ x) (h0 : φ₀ x ≠ 0) :
    logDarbouxLower φ₀ φ x = susyLower (fun y ↦ -Real.log |φ₀ y|) φ x := by
  rw [logDarbouxLower_def, susyLower_def, deriv_neg_log_abs hφ₀ h0]
  ring

/-- For `C^1` nonvanishing `φ₀` at `x`, `logDarbouxRaise φ₀` is `susyRaise (-log |φ₀|)`. -/
theorem logDarbouxRaise_eq_susyRaise_neg_log_abs {φ₀ φ : ℝ → ℝ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 1 φ₀ x) (h0 : φ₀ x ≠ 0) :
    logDarbouxRaise φ₀ φ x = susyRaise (fun y ↦ -Real.log |φ₀ y|) φ x := by
  rw [logDarbouxRaise_def, susyRaise_def, deriv_neg_log_abs hφ₀ h0]
  ring

/-- For `C^1` nonvanishing `ψ` at `x`, `logDarbouxRaise (ψ⁻¹) φ x = -ODE.darbouxTransform ψ φ x`. -/
theorem logDarbouxRaise_inv_eq_neg_darbouxTransform {ψ φ : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ 1 ψ x) (hψx : ψ x ≠ 0) :
    logDarbouxRaise (fun y ↦ (ψ y)⁻¹) φ x = -ODE.darbouxTransform ψ φ x := by
  have hinv : deriv (fun y ↦ (ψ y)⁻¹) x = -deriv ψ x / (ψ x) ^ 2 :=
    ((hψ.differentiableAt (by simp)).hasDerivAt.inv hψx).deriv
  rw [logDarbouxRaise_def, ODE.darbouxTransform_eq_sub hψx, hinv]
  field_simp
  ring

/-- Annihilation of `φ₀` by its own Darboux lowering operator where `φ₀ x ≠ 0`. -/
theorem logDarbouxLower_self {φ₀ : ℝ → ℝ} {x : ℝ} (h0 : φ₀ x ≠ 0) :
    logDarbouxLower φ₀ φ₀ x = 0 := by
  rw [logDarbouxLower_def, div_mul_cancel₀ _ h0, sub_self]

/-- Annihilation of `φ₀⁻¹` by `logDarbouxRaise φ₀` for `C^1` nonvanishing `φ₀` at `x`. -/
theorem logDarbouxRaise_inv {φ₀ : ℝ → ℝ} {x : ℝ}
    (hφ₀ : ContDiffAt ℝ 1 φ₀ x) (h0 : φ₀ x ≠ 0) :
    logDarbouxRaise φ₀ (fun y ↦ (φ₀ y)⁻¹) x = 0 := by
  have hinv : deriv (fun y ↦ (φ₀ y)⁻¹) x = -deriv φ₀ x / (φ₀ x) ^ 2 :=
    ((hφ₀.differentiableAt (by simp)).hasDerivAt.inv h0).deriv
  rw [logDarbouxRaise_def, hinv]
  field_simp
  ring

private lemma susyPotential_neg_log_abs {U φ₀ : ℝ → ℝ} {E₀ x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (h0 : φ₀ x ≠ 0)
    (heig₀ : ODE.schrodingerOp U φ₀ =ᶠ[𝓝 x] fun y ↦ E₀ * φ₀ y) :
    susyPotential (fun y ↦ -Real.log |φ₀ y|) x = U x - E₀ := by
  have heq := heig₀.eq_of_nhds
  rw [ODE.schrodingerOp_def] at heq
  have hd2 : deriv (deriv φ₀) x = (U x - E₀) * φ₀ x := by linarith
  rw [susyPotential_def, deriv_neg_log_abs (hφ₀.of_le (by norm_num)) h0,
    deriv_deriv_neg_log_abs hφ₀ h0, hd2]
  field_simp
  ring

private lemma partnerSusyPotential_neg_log_abs {U φ₀ : ℝ → ℝ} {E₀ x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (h0 : φ₀ x ≠ 0)
    (heig₀ : ODE.schrodingerOp U φ₀ =ᶠ[𝓝 x] fun y ↦ E₀ * φ₀ y) :
    partnerSusyPotential (fun y ↦ -Real.log |φ₀ y|) x = ODE.darbouxPotential U φ₀ x - E₀ := by
  have heq := heig₀.eq_of_nhds
  rw [ODE.schrodingerOp_def] at heq
  have hd2 : deriv (deriv φ₀) x = (U x - E₀) * φ₀ x := by linarith
  rw [partnerSusyPotential_def, ODE.darbouxPotential_def, ODE.deriv_deriv_log_abs hφ₀ h0,
    deriv_neg_log_abs (hφ₀.of_le (by norm_num)) h0, deriv_deriv_neg_log_abs hφ₀ h0, hd2]
  field_simp
  ring

/-- Factorization `logDarbouxRaise φ₀ (logDarbouxLower φ₀ φ) x = H φ x - E₀ φ x` when `φ₀` is a
`C^2` nonvanishing eigenfunction of `H = ODE.schrodingerOp U` near `x` with energy `E₀`. -/
theorem logDarbouxRaise_comp_logDarbouxLower {U φ₀ φ : ℝ → ℝ} {E₀ x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (hφ : ContDiffAt ℝ 2 φ x) (h0 : φ₀ x ≠ 0)
    (heig₀ : ODE.schrodingerOp U φ₀ =ᶠ[𝓝 x] fun y ↦ E₀ * φ₀ y) :
    logDarbouxRaise φ₀ (logDarbouxLower φ₀ φ) x = ODE.schrodingerOp U φ x - E₀ * φ x := by
  let W : ℝ → ℝ := fun y ↦ -Real.log |φ₀ y|
  have hev : logDarbouxLower φ₀ φ =ᶠ[𝓝 x] susyLower W φ :=
    ((eventually_contDiffAt_one_of_two hφ₀).and (hφ₀.continuousAt.eventually_ne h0)).mono
      fun _ ⟨h1, hne⟩ ↦ logDarbouxLower_eq_susyLower_neg_log_abs h1 hne
  rw [logDarbouxRaise_eq_susyRaise_neg_log_abs (hφ₀.of_le (by norm_num)) h0,
    susyRaise_def, hev.deriv_eq, hev.eq_of_nhds, ← susyRaise_def,
    susyRaise_comp_susyLower_eq_schrodingerOp (contDiffAt_neg_log_abs_of_two hφ₀ h0) hφ,
    ODE.schrodingerOp_def, susyPotential_neg_log_abs hφ₀ h0 heig₀, ODE.schrodingerOp_def]
  ring

/-- Partner factorization `logDarbouxLower φ₀ (logDarbouxRaise φ₀ φ) x = H_D φ x - E₀ φ x`
for the Darboux partner potential `H_D = ODE.darbouxPotential U φ₀`. -/
theorem logDarbouxLower_comp_logDarbouxRaise {U φ₀ φ : ℝ → ℝ} {E₀ x : ℝ}
    (hφ₀ : ContDiffAt ℝ 2 φ₀ x) (hφ : ContDiffAt ℝ 2 φ x) (h0 : φ₀ x ≠ 0)
    (heig₀ : ODE.schrodingerOp U φ₀ =ᶠ[𝓝 x] fun y ↦ E₀ * φ₀ y) :
    logDarbouxLower φ₀ (logDarbouxRaise φ₀ φ) x =
      ODE.schrodingerOp (ODE.darbouxPotential U φ₀) φ x - E₀ * φ x := by
  let W : ℝ → ℝ := fun y ↦ -Real.log |φ₀ y|
  have hev : logDarbouxRaise φ₀ φ =ᶠ[𝓝 x] susyRaise W φ :=
    ((eventually_contDiffAt_one_of_two hφ₀).and (hφ₀.continuousAt.eventually_ne h0)).mono
      fun _ ⟨h1, hne⟩ ↦ logDarbouxRaise_eq_susyRaise_neg_log_abs h1 hne
  rw [logDarbouxLower_eq_susyLower_neg_log_abs (hφ₀.of_le (by norm_num)) h0,
    susyLower_def, hev.deriv_eq, hev.eq_of_nhds, ← susyLower_def,
    susyLower_comp_susyRaise_eq_schrodingerOp (contDiffAt_neg_log_abs_of_two hφ₀ h0) hφ,
    ODE.schrodingerOp_def, partnerSusyPotential_neg_log_abs hφ₀ h0 heig₀, ODE.schrodingerOp_def]
  ring

/-- Reciprocal seed eigenmode property: if `ψ` is a `C^2` nonvanishing eigenfunction of
`ODE.schrodingerOp V` near `x` with energy `E₀`, then `ψ⁻¹` is an eigenfunction of
`ODE.schrodingerOp (ODE.darbouxPotential V ψ)` at `x` with energy `E₀`. -/
theorem schrodingerOp_darbouxPotential_inv {V ψ : ℝ → ℝ} {E₀ x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hψx : ψ x ≠ 0)
    (heig₀ : ODE.schrodingerOp V ψ =ᶠ[𝓝 x] fun y ↦ E₀ * ψ y) :
    ODE.schrodingerOp (ODE.darbouxPotential V ψ) (fun y ↦ (ψ y)⁻¹) x = E₀ * (ψ x)⁻¹ := by
  let ψinv : ℝ → ℝ := fun y ↦ (ψ y)⁻¹
  have hcomp := logDarbouxLower_comp_logDarbouxRaise (φ := ψinv) hψ (hψ.inv hψx) hψx heig₀
  have hev : logDarbouxRaise ψ ψinv =ᶠ[𝓝 x] 0 :=
    ((eventually_contDiffAt_one_of_two hψ).and (hψ.continuousAt.eventually_ne hψx)).mono
      fun _ ⟨h1, hne⟩ ↦ logDarbouxRaise_inv h1 hne
  have hzero : logDarbouxLower ψ (logDarbouxRaise ψ ψinv) x = 0 := by
    rw [logDarbouxLower_def, hev.deriv_eq, hev.eq_of_nhds]
    simp
  change ODE.schrodingerOp (ODE.darbouxPotential V ψ) ψinv x = E₀ * ψinv x
  linarith

/-! ### 4. Zero Mode and Similarity Conjugation -/

/-- The zero-energy ground state `zeroMode W x = exp (-W(x))` associated with `W`. -/
noncomputable def zeroMode (W : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (-W x)

/-- Definitional formula for `zeroMode`. -/
theorem zeroMode_def (W : ℝ → ℝ) (x : ℝ) : zeroMode W x = Real.exp (-W x) := rfl

@[simp, grind =]
theorem zeroMode_apply (W : ℝ → ℝ) (x : ℝ) : zeroMode W x = Real.exp (-W x) := rfl

/-- Strict positivity of `zeroMode W x = exp (-W(x))`. -/
theorem zeroMode_pos (W : ℝ → ℝ) (x : ℝ) : 0 < zeroMode W x := Real.exp_pos (-W x)

private lemma contDiffAt_zeroMode {W : ℝ → ℝ} {x : ℝ} (hW : ContDiffAt ℝ 2 W x) :
    ContDiffAt ℝ 2 (zeroMode W) x := by
  rw [show zeroMode W = fun y ↦ Real.exp (-W y) from funext (zeroMode_def W)]
  exact hW.neg.exp

/-- Annihilation of `zeroMode W` by the lowering operator `A^(0) = ∂_x + W'`. -/
theorem susyLower_zeroMode (W : ℝ → ℝ) (x : ℝ) :
    susyLower W (zeroMode W) x = 0 := by
  by_cases hW : DifferentiableAt ℝ W x
  · have hd : HasDerivAt (zeroMode W) (Real.exp (-W x) * (-deriv W x)) x := by
      rw [show zeroMode W = fun y ↦ Real.exp (-W y) from funext (zeroMode_def W)]
      exact (Real.hasDerivAt_exp (-W x)).comp x hW.hasDerivAt.neg
    rw [susyLower_def, hd.deriv, zeroMode_def]
    ring
  · have hnd : ¬ DifferentiableAt ℝ (zeroMode W) x := by
      intro hz
      have hlog : DifferentiableAt ℝ (fun y ↦ -Real.log (zeroMode W y)) x :=
        (hz.log (zeroMode_pos W x).ne').neg
      have hW' : (fun y ↦ -Real.log (zeroMode W y)) = W := funext fun y ↦ by
        rw [zeroMode_def, Real.log_exp, neg_neg]
      exact hW (hW' ▸ hlog)
    rw [susyLower_def, deriv_zero_of_not_differentiableAt hnd,
      deriv_zero_of_not_differentiableAt hW]
    ring

/-- Zero-eigenvalue stationary Schrödinger equation `H φ₀ = 0` for `φ₀ = exp (-W)`. -/
theorem schrodingerOp_zeroMode {W : ℝ → ℝ} {x : ℝ} (hW : ContDiffAt ℝ 2 W x) :
    ODE.schrodingerOp (susyPotential W) (zeroMode W) x = 0 := by
  rw [← susyRaise_comp_susyLower_eq_schrodingerOp hW (contDiffAt_zeroMode hW)]
  have hev : susyLower W (zeroMode W) = 0 := funext (susyLower_zeroMode W)
  rw [hev, susyRaise_def]
  simp

/-- Representation of the drift `D^(0)(x) = 2 (log |φ₀|)'(x)` in terms of `φ₀ = exp (-W)`. -/
theorem driftOfSuperpotential_eq_two_deriv_log_zeroMode (W : ℝ → ℝ) (x : ℝ) :
    driftOfSuperpotential W x = 2 * deriv (fun y ↦ Real.log |zeroMode W y|) x := by
  have hfn : (fun y ↦ Real.log |zeroMode W y|) = fun y ↦ -W y := funext fun y ↦ by
    rw [zeroMode_def, abs_of_pos (Real.exp_pos _), Real.log_exp]
  rw [hfn, deriv_neg_fun, driftOfSuperpotential_def]
  ring

/-- General ground-state similarity identity for the Fokker–Planck operator: for any `C^2`
functions `ψ₀, ψ` at `x` with `ψ₀ x ≠ 0`,
`fpeOp (2 (log |ψ₀|)') (ψ₀ · ψ) x = ψ₀ x · ψ''(x) - ψ₀''(x) · ψ(x)`. -/
theorem fpeOp_two_deriv_log_abs_mul {ψ₀ ψ : ℝ → ℝ} {x : ℝ}
    (hψ₀ : ContDiffAt ℝ 2 ψ₀ x) (hψ : ContDiffAt ℝ 2 ψ x) (h0 : ψ₀ x ≠ 0) :
    fpeOp (fun y ↦ 2 * deriv (fun z ↦ Real.log |ψ₀ z|) y) (fun y ↦ ψ₀ y * ψ y) x =
      ψ₀ x * deriv (deriv ψ) x - deriv (deriv ψ₀) x * ψ x := by
  have hmul1 : (fun y ↦ 2 * deriv (fun z ↦ Real.log |ψ₀ z|) y * (ψ₀ y * ψ y)) =ᶠ[𝓝 x]
      fun y ↦ 2 * deriv ψ₀ y * ψ y := by
    filter_upwards [eventually_differentiableAt_of_two hψ₀,
      hψ₀.continuousAt.eventually_ne h0] with y hyd hyne
    have hlog : (fun z ↦ Real.log |ψ₀ z|) = fun z ↦ Real.log (ψ₀ z) :=
      funext fun z ↦ Real.log_abs (ψ₀ z)
    rw [hlog, (hyd.hasDerivAt.log hyne).deriv]
    field_simp
  have hmul2 : deriv (fun y ↦ ψ₀ y * ψ y) =ᶠ[𝓝 x]
      fun y ↦ deriv ψ₀ y * ψ y + ψ₀ y * deriv ψ y :=
    ((eventually_differentiableAt_of_two hψ₀).and (eventually_differentiableAt_of_two hψ)).mono
      fun _ ⟨h1, h2⟩ ↦ deriv_fun_mul h1 h2
  have hd1 : HasDerivAt (fun y ↦ 2 * deriv ψ₀ y * ψ y)
      (2 * (deriv (deriv ψ₀) x * ψ x + deriv ψ₀ x * deriv ψ x)) x := by
    have h := ((hasDerivAt_deriv_of_two hψ₀).const_mul 2).fun_mul (hasDerivAt_of_two hψ)
    simpa only [mul_assoc] using h.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun y ↦ deriv ψ₀ y * ψ y + ψ₀ y * deriv ψ y)
      ((deriv (deriv ψ₀) x * ψ x + deriv ψ₀ x * deriv ψ x) +
        (deriv ψ₀ x * deriv ψ x + ψ₀ x * deriv (deriv ψ) x)) x :=
    ((hasDerivAt_deriv_of_two hψ₀).fun_mul (hasDerivAt_of_two hψ)).fun_add
      ((hasDerivAt_of_two hψ₀).fun_mul (hasDerivAt_deriv_of_two hψ))
  rw [fpeOp_def, hmul1.deriv_eq, hd1.deriv, hmul2.deriv_eq, hd2.deriv]
  ring

/-- Eigenfunction specialization of `fpeOp_two_deriv_log_abs_mul`: if `H ψ₀ x = E₀ ψ₀ x` and
`H ψ x = E ψ x` for `H = ODE.schrodingerOp U`, then
`fpeOp (2 (log |ψ₀|)') (ψ₀ · ψ) x = -(E - E₀) · (ψ₀ x · ψ x)`. -/
theorem fpeOp_two_deriv_log_abs_mul_eigen {U ψ₀ ψ : ℝ → ℝ} {E₀ E x : ℝ}
    (hψ₀ : ContDiffAt ℝ 2 ψ₀ x) (hψ : ContDiffAt ℝ 2 ψ x) (h0 : ψ₀ x ≠ 0)
    (heig₀ : ODE.schrodingerOp U ψ₀ x = E₀ * ψ₀ x)
    (heig : ODE.schrodingerOp U ψ x = E * ψ x) :
    fpeOp (fun y ↦ 2 * deriv (fun z ↦ Real.log |ψ₀ z|) y) (fun y ↦ ψ₀ y * ψ y) x =
      -(E - E₀) * (ψ₀ x * ψ x) := by
  rw [fpeOp_two_deriv_log_abs_mul hψ₀ hψ h0]
  rw [ODE.schrodingerOp_def] at heig₀ heig
  have hd0 : deriv (deriv ψ₀) x = (U x - E₀) * ψ₀ x := by linarith
  have hd1 : deriv (deriv ψ) x = (U x - E) * ψ x := by linarith
  rw [hd0, hd1]
  ring

private lemma deriv_zeroMode_mode (W φ : ℝ → ℝ) (ε x t : ℝ) :
    deriv (fun s ↦ zeroMode W x * Real.exp (-ε * s) * φ x) t =
      -(zeroMode W x * Real.exp (-ε * t)) * (ε * φ x) := by
  have hd : HasDerivAt (fun s ↦ (zeroMode W x * φ x) * Real.exp (-ε * s))
      ((zeroMode W x * φ x) * (Real.exp (-ε * t) * (-ε))) t :=
    (((Real.hasDerivAt_exp (-ε * t)).comp t ((hasDerivAt_id t).const_mul (-ε))).congr_deriv
      (by ring)).const_mul (zeroMode W x * φ x)
  have hfn : (fun s ↦ zeroMode W x * Real.exp (-ε * s) * φ x) =
      fun s ↦ (zeroMode W x * φ x) * Real.exp (-ε * s) := funext fun s ↦ by ring
  rw [hfn, hd.deriv]
  ring

private lemma fpeOp_zeroMode_mode {W φ : ℝ → ℝ} {ε x t : ℝ}
    (hW : ContDiffAt ℝ 2 W x) (hφ : ContDiffAt ℝ 2 φ x) :
    fpeOp (driftOfSuperpotential W) (fun y ↦ zeroMode W y * Real.exp (-ε * t) * φ y) x =
      -(zeroMode W x * Real.exp (-ε * t)) * ODE.schrodingerOp (susyPotential W) φ x := by
  have hD : driftOfSuperpotential W = fun y ↦ 2 * deriv (fun z ↦ Real.log |zeroMode W z|) y :=
    funext (driftOfSuperpotential_eq_two_deriv_log_zeroMode W)
  have hP : (fun y ↦ zeroMode W y * Real.exp (-ε * t) * φ y) =
      fun y ↦ Real.exp (-ε * t) * (zeroMode W y * φ y) := funext fun y ↦ by ring
  rw [hD, hP, fpeOp_smul,
    fpeOp_two_deriv_log_abs_mul (contDiffAt_zeroMode hW) hφ (zeroMode_pos W x).ne']
  have h0 := schrodingerOp_zeroMode hW
  rw [ODE.schrodingerOp_def] at h0 ⊢
  have hd0 : deriv (deriv (zeroMode W)) x = susyPotential W x * zeroMode W x := by linarith
  rw [hd0]
  ring

/-- Forward FPE–Schrödinger correspondence: every `C^2` eigenstate `φ` of
`ODE.schrodingerOp (susyPotential W)` with eigenvalue `ε` yields a separable solution
`P(x, t) = exp (-W x) exp (-ε t) φ x` of the Fokker–Planck equation. -/
theorem fpe_eigenmode_solves {W φ : ℝ → ℝ} {ε x t : ℝ}
    (hW : ContDiffAt ℝ 2 W x) (hφ : ContDiffAt ℝ 2 φ x)
    (heig : ODE.schrodingerOp (susyPotential W) φ x = ε * φ x) :
    deriv (fun s ↦ zeroMode W x * Real.exp (-ε * s) * φ x) t =
      fpeOp (driftOfSuperpotential W)
        (fun y ↦ zeroMode W y * Real.exp (-ε * t) * φ y) x := by
  rw [deriv_zeroMode_mode, fpeOp_zeroMode_mode hW hφ, heig]

/-- Equivalence between separable solutions `P(x, t) = exp (-W x) exp (-ε t) φ x` of the
Fokker–Planck equation and stationary Schrödinger eigenstates `H φ = ε φ` where `φ x ≠ 0`. -/
theorem fpe_mode_iff_schrodingerOp {W φ : ℝ → ℝ} {ε x t : ℝ}
    (hW : ContDiffAt ℝ 2 W x) (hφ : ContDiffAt ℝ 2 φ x) (hφx : φ x ≠ 0) :
    deriv (fun s ↦ zeroMode W x * Real.exp (-ε * s) * φ x) t =
      fpeOp (driftOfSuperpotential W)
        (fun y ↦ zeroMode W y * Real.exp (-ε * t) * φ y) x ↔
      ODE.schrodingerOp (susyPotential W) φ x = ε * φ x := by
  rw [deriv_zeroMode_mode, fpeOp_zeroMode_mode hW hφ]
  have hne : -(zeroMode W x * Real.exp (-ε * t) * φ x) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (zeroMode_pos W x).ne' (Real.exp_pos _).ne') hφx)
  constructor
  · intro h
    have h1 : -(zeroMode W x * Real.exp (-ε * t) * φ x) * ε =
        -(zeroMode W x * Real.exp (-ε * t) * φ x) *
          (ODE.schrodingerOp (susyPotential W) φ x / φ x) := by
      calc -(zeroMode W x * Real.exp (-ε * t) * φ x) * ε
          = -(zeroMode W x * Real.exp (-ε * t)) * (ε * φ x) := by ring
        _ = -(zeroMode W x * Real.exp (-ε * t)) *
              ODE.schrodingerOp (susyPotential W) φ x := h
        _ = -(zeroMode W x * Real.exp (-ε * t) * φ x) *
              (ODE.schrodingerOp (susyPotential W) φ x / φ x) := by
              field_simp [hφx]
    exact ((eq_div_iff hφx).mp (mul_left_cancel₀ hne h1)).symm
  · intro h
    rw [h]

/-! ### 5. Integration by Parts and Nonnegativity of Eigenvalues -/

/-- Pointwise integration-by-parts derivative identity for `φ · A^(0) φ`:
`(φ · A^(0) φ)' = (A^(0) φ)^2 - φ · H φ` for `C^2` functions `W, φ` at `x`. -/
theorem hasDerivAt_mul_susyLower {W φ : ℝ → ℝ} {x : ℝ}
    (hW : ContDiffAt ℝ 2 W x) (hφ : ContDiffAt ℝ 2 φ x) :
    HasDerivAt (fun y ↦ φ y * susyLower W φ y)
      ((susyLower W φ x) ^ 2 - φ x * ODE.schrodingerOp (susyPotential W) φ x) x := by
  have hd : HasDerivAt (susyLower W φ)
      (deriv (deriv φ) x + (deriv (deriv W) x * φ x + deriv W x * deriv φ x)) x := by
    rw [show susyLower W φ = fun y ↦ deriv φ y + deriv W y * φ y from
      funext (susyLower_def W φ)]
    exact (hasDerivAt_deriv_of_two hφ).fun_add
      ((hasDerivAt_deriv_of_two hW).fun_mul (hasDerivAt_of_two hφ))
  refine ((hasDerivAt_of_two hφ).fun_mul hd).congr_deriv ?_
  rw [susyLower_def, ODE.schrodingerOp_def, susyPotential_def]
  ring

private lemma continuous_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv f) :=
  continuous_iff_continuousAt.mpr fun _ ↦ (hasDerivAt_deriv_of_two hf.contDiffAt).continuousAt

private lemma continuous_deriv_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    ((hf.contDiffAt.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0)
      (by simp)).continuousAt

private lemma continuous_susyLower {W φ : ℝ → ℝ} (hW : ContDiff ℝ 2 W) (hφ : ContDiff ℝ 2 φ) :
    Continuous (susyLower W φ) := by
  have hfn : susyLower W φ = fun x ↦ deriv φ x + deriv W x * φ x :=
    funext (susyLower_def W φ)
  rw [hfn]
  exact (continuous_deriv_of_two hφ).add ((continuous_deriv_of_two hW).mul hφ.continuous)

private lemma continuous_schrodingerOp_susyPotential {W φ : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hφ : ContDiff ℝ 2 φ) :
    Continuous (ODE.schrodingerOp (susyPotential W) φ) := by
  have hfn : ODE.schrodingerOp (susyPotential W) φ =
      fun x ↦ -deriv (deriv φ) x + ((deriv W x) ^ 2 - deriv (deriv W) x) * φ x :=
    funext fun x ↦ by rw [ODE.schrodingerOp_def, susyPotential_def]
  rw [hfn]
  exact (continuous_deriv_deriv_of_two hφ).neg.add
    ((((continuous_deriv_of_two hW).pow 2).sub (continuous_deriv_deriv_of_two hW)).mul
      hφ.continuous)

/-- Integration by parts on `[a, b]` (`a ≤ b`) for `H = A^(0)† A^(0)`:
`∫ x in a..b, φ x * H φ x = ∫ x in a..b, (A^(0) φ x)^2 - [φ(b) A^(0) φ(b) - φ(a) A^(0) φ(a)]`. -/
theorem integral_mul_schrodingerOp_eq_Icc {W φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hW : ContDiff ℝ 2 W) (hφ : ContDiff ℝ 2 φ) :
    (∫ x in a..b, φ x * ODE.schrodingerOp (susyPotential W) φ x) =
      (∫ x in a..b, (susyLower W φ x) ^ 2) -
        (φ b * susyLower W φ b - φ a * susyLower W φ a) := by
  have hcA : Continuous (fun x ↦ (susyLower W φ x) ^ 2) := (continuous_susyLower hW hφ).pow 2
  have hcH : Continuous (fun x ↦ φ x * ODE.schrodingerOp (susyPotential W) φ x) :=
    hφ.continuous.mul (continuous_schrodingerOp_susyPotential hW hφ)
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun y ↦ φ y * susyLower W φ y)
        ((susyLower W φ x) ^ 2 - φ x * ODE.schrodingerOp (susyPotential W) φ x) x :=
    fun x _ ↦ hasDerivAt_mul_susyLower hW.contDiffAt hφ.contDiffAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hderiv x (Set.uIcc_of_le hab ▸ hx))
    ((hcA.sub hcH).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (hcA.intervalIntegrable a b) (hcH.intervalIntegrable a b)]
    at hftc
  linarith

/-- Nonnegativity of eigenvalues `ε ≥ 0` for Dirichlet eigenfunctions of `H = A^(0)† A^(0)`
on `[a, b]` (`a ≤ b`). -/
theorem eigenvalue_nonneg_of_Icc {W φ : ℝ → ℝ} {a b ε : ℝ}
    (hab : a ≤ b) (hW : ContDiff ℝ 2 W) (hφ : ContDiff ℝ 2 φ)
    (ha : φ a = 0) (hb : φ b = 0)
    (heig : ∀ x ∈ Set.Icc a b, ODE.schrodingerOp (susyPotential W) φ x = ε * φ x)
    (hpos : 0 < ∫ x in a..b, φ x ^ 2) :
    0 ≤ ε := by
  have hibp := integral_mul_schrodingerOp_eq_Icc hab hW hφ
  rw [ha, hb] at hibp
  have hcongr : (∫ x in a..b, φ x * ODE.schrodingerOp (susyPotential W) φ x) =
      ε * ∫ x in a..b, φ x ^ 2 := by
    have h1 : (∫ x in a..b, φ x * ODE.schrodingerOp (susyPotential W) φ x) =
        ∫ x in a..b, ε * φ x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hab] at hx
      rw [heig x hx]
      ring
    rw [h1, intervalIntegral.integral_const_mul]
  have hnonneg : 0 ≤ ∫ x in a..b, (susyLower W φ x) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (susyLower W φ x)
  have hmul : 0 ≤ ε * ∫ x in a..b, φ x ^ 2 := by linarith
  exact nonneg_of_mul_nonneg_left hmul hpos

/-- Global integration by parts on `ℝ` for `H = A^(0)† A^(0)` when boundary terms vanish at `±∞`:
`∫ x, φ x * H φ x = ∫ x, (A^(0) φ x)^2`. -/
theorem integral_mul_schrodingerOp_eq_univ {W φ : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hφ : ContDiff ℝ 2 φ)
    (hintH : MeasureTheory.Integrable
      (fun x ↦ φ x * ODE.schrodingerOp (susyPotential W) φ x))
    (hintA : MeasureTheory.Integrable (fun x ↦ (susyLower W φ x) ^ 2))
    (hbot : Filter.Tendsto (fun x ↦ φ x * susyLower W φ x) Filter.atBot (𝓝 0))
    (htop : Filter.Tendsto (fun x ↦ φ x * susyLower W φ x) Filter.atTop (𝓝 0)) :
    (∫ x, φ x * ODE.schrodingerOp (susyPotential W) φ x) =
      ∫ x, (susyLower W φ x) ^ 2 := by
  have hneg : Filter.Tendsto (fun n : ℕ ↦ -(n : ℝ)) Filter.atTop Filter.atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hL : Filter.Tendsto
      (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), φ x * ODE.schrodingerOp (susyPotential W) φ x)
      Filter.atTop (𝓝 (∫ x, φ x * ODE.schrodingerOp (susyPotential W) φ x)) :=
    intervalIntegral_tendsto_integral hintH hneg tendsto_natCast_atTop_atTop
  have hR1 : Filter.Tendsto
      (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), (susyLower W φ x) ^ 2)
      Filter.atTop (𝓝 (∫ x, (susyLower W φ x) ^ 2)) :=
    intervalIntegral_tendsto_integral hintA hneg tendsto_natCast_atTop_atTop
  have hR2 : Filter.Tendsto
      (fun n : ℕ ↦ φ (n : ℝ) * susyLower W φ (n : ℝ) -
        φ (-(n : ℝ)) * susyLower W φ (-(n : ℝ)))
      Filter.atTop (𝓝 (0 - 0)) :=
    (htop.comp tendsto_natCast_atTop_atTop).sub (hbot.comp hneg)
  have hR : Filter.Tendsto
      (fun n : ℕ ↦ (∫ x in (-(n : ℝ))..(n : ℝ), (susyLower W φ x) ^ 2) -
        (φ (n : ℝ) * susyLower W φ (n : ℝ) -
          φ (-(n : ℝ)) * susyLower W φ (-(n : ℝ))))
      Filter.atTop (𝓝 ((∫ x, (susyLower W φ x) ^ 2) - (0 - 0))) := hR1.sub hR2
  have heq_seq :
      (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), φ x * ODE.schrodingerOp (susyPotential W) φ x) =
      fun n : ℕ ↦ (∫ x in (-(n : ℝ))..(n : ℝ), (susyLower W φ x) ^ 2) -
        (φ (n : ℝ) * susyLower W φ (n : ℝ) -
          φ (-(n : ℝ)) * susyLower W φ (-(n : ℝ))) := funext fun n ↦
    integral_mul_schrodingerOp_eq_Icc (by linarith [Nat.cast_nonneg (α := ℝ) n]) hW hφ
  rw [heq_seq] at hL
  simpa using tendsto_nhds_unique hL hR

/-- Global eigenvalue identity `ε ∫ φ^2 = ∫ (A^(0) φ)^2` and nonnegativity `0 ≤ ε` on `ℝ`
when boundary terms vanish at `±∞`. -/
theorem eigenvalue_nonneg_of_univ {W φ : ℝ → ℝ} {ε : ℝ}
    (hW : ContDiff ℝ 2 W) (hφ : ContDiff ℝ 2 φ)
    (heig : ODE.schrodingerOp (susyPotential W) φ = fun x ↦ ε * φ x)
    (hintφ : MeasureTheory.Integrable (fun x ↦ φ x ^ 2))
    (hintA : MeasureTheory.Integrable (fun x ↦ (susyLower W φ x) ^ 2))
    (hbot : Filter.Tendsto (fun x ↦ φ x * susyLower W φ x) Filter.atBot (𝓝 0))
    (htop : Filter.Tendsto (fun x ↦ φ x * susyLower W φ x) Filter.atTop (𝓝 0))
    (hpos : 0 < ∫ x, φ x ^ 2) :
    ε * (∫ x, φ x ^ 2) = ∫ x, (susyLower W φ x) ^ 2 ∧ 0 ≤ ε := by
  have hmul : (fun x ↦ φ x * ODE.schrodingerOp (susyPotential W) φ x) = fun x ↦ ε * φ x ^ 2 :=
    funext fun x ↦ by rw [heig]; ring
  have hintH : MeasureTheory.Integrable
      (fun x ↦ φ x * ODE.schrodingerOp (susyPotential W) φ x) :=
    hmul ▸ hintφ.const_mul ε
  have hibp := integral_mul_schrodingerOp_eq_univ hW hφ hintH hintA hbot htop
  rw [hmul, MeasureTheory.integral_const_mul] at hibp
  have h2 : 0 ≤ ∫ x, (susyLower W φ x) ^ 2 :=
    MeasureTheory.integral_nonneg fun x ↦ sq_nonneg (susyLower W φ x)
  exact ⟨hibp, nonneg_of_mul_nonneg_left (hibp.symm ▸ h2) hpos⟩

/-! ### 6. Eigenfunction Expansion and Coefficient Extraction -/

/-- Finite eigenfunction superposition for the Fokker–Planck equation:
`fpeFiniteExpansion φ₀ φ ε c N x t = φ₀ x * ∑ k ∈ Finset.range N, c k * φ k x * exp (-ε k * t)`. -/
noncomputable def fpeFiniteExpansion (φ₀ : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (N : ℕ) (x t : ℝ) : ℝ :=
  φ₀ x * ∑ k ∈ Finset.range N, c k * φ k x * Real.exp (-ε k * t)

/-- Definitional formula for `fpeFiniteExpansion`. -/
theorem fpeFiniteExpansion_def (φ₀ : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (N : ℕ) (x t : ℝ) :
    fpeFiniteExpansion φ₀ φ ε c N x t =
      φ₀ x * ∑ k ∈ Finset.range N, c k * φ k x * Real.exp (-ε k * t) := rfl

@[simp, grind =]
theorem fpeFiniteExpansion_apply (φ₀ : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (N : ℕ) (x t : ℝ) :
    fpeFiniteExpansion φ₀ φ ε c N x t =
      φ₀ x * ∑ k ∈ Finset.range N, c k * φ k x * Real.exp (-ε k * t) := rfl

/-- Full eigenfunction series expansion for the Fokker–Planck equation:
`fpeEigenExpansion φ₀ φ ε c x t = φ₀ x * ∑' k, c k * φ k x * exp (-ε k * t)`. -/
noncomputable def fpeEigenExpansion (φ₀ : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (x t : ℝ) : ℝ :=
  φ₀ x * ∑' k : ℕ, c k * φ k x * Real.exp (-ε k * t)

/-- Definitional formula for `fpeEigenExpansion`. -/
theorem fpeEigenExpansion_def (φ₀ : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (x t : ℝ) :
    fpeEigenExpansion φ₀ φ ε c x t =
      φ₀ x * ∑' k : ℕ, c k * φ k x * Real.exp (-ε k * t) := rfl

@[simp, grind =]
theorem fpeEigenExpansion_apply (φ₀ : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (ε c : ℕ → ℝ)
    (x t : ℝ) :
    fpeEigenExpansion φ₀ φ ε c x t =
      φ₀ x * ∑' k : ℕ, c k * φ k x * Real.exp (-ε k * t) := rfl

/-- Extraction of the expansion coefficients `c_k = ∫ φ_k(x) (φ₀(x)⁻¹ P(x, 0)) dx` from
an `L^2`-orthonormal eigenbasis expansion `P(x, 0) = φ₀(x) ∑' j, c_j φ_j(x)`. -/
theorem coeff_eq_integral_of_expansion {φ : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {P0 : ℝ → ℝ} {k : ℕ}
    (h0 : ∀ x, φ 0 x ≠ 0)
    (hP0 : ∀ x, P0 x = φ 0 x * ∑' j : ℕ, c j * φ j x)
    (hortho : ∀ j k : ℕ, (∫ x, φ j x * φ k x) = if j = k then 1 else 0)
    (hint : ∀ j, MeasureTheory.Integrable (fun x ↦ c j * φ j x * φ k x))
    (hsumm : Summable (fun j : ℕ ↦ ∫ x, ‖c j * φ j x * φ k x‖)) :
    (∫ x, φ k x * ((φ 0 x)⁻¹ * P0 x)) = c k := by
  have hfn : (fun x ↦ φ k x * ((φ 0 x)⁻¹ * P0 x)) =
      fun x ↦ ∑' j : ℕ, c j * φ j x * φ k x := funext fun x ↦ by
    rw [hP0 x, inv_mul_cancel_left₀ (h0 x), ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    ring
  rw [hfn, ← integral_tsum_of_summable_integral_norm hint hsumm]
  have hterm : (fun j : ℕ ↦ ∫ x, c j * φ j x * φ k x) =
      fun j : ℕ ↦ if j = k then c k else 0 := funext fun j ↦ by
    have hmul : (fun x ↦ c j * φ j x * φ k x) = fun x ↦ c j * (φ j x * φ k x) :=
      funext fun x ↦ mul_assoc (c j) (φ j x) (φ k x)
    rw [hmul, MeasureTheory.integral_const_mul, hortho j k]
    split_ifs with hjk
    · subst hjk; ring
    · ring
  rw [hterm, tsum_ite_eq]

/-- Every finite superposition `fpeFiniteExpansion (zeroMode W) φ ε c N` solves the
Fokker–Planck equation and reduces to `zeroMode W x * ∑ k ∈ Finset.range N, c k * φ k x`
at `t = 0`. -/
theorem fpeFiniteExpansion_solves_fpe {W : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {ε c : ℕ → ℝ}
    {N : ℕ} {x t : ℝ} (hW : ContDiff ℝ 2 W)
    (hφ : ∀ k ∈ Finset.range N, ContDiff ℝ 2 (φ k))
    (heig : ∀ k ∈ Finset.range N,
      ODE.schrodingerOp (susyPotential W) (φ k) x = ε k * φ k x) :
    deriv (fun s ↦ fpeFiniteExpansion (zeroMode W) φ ε c N x s) t =
      fpeOp (driftOfSuperpotential W)
        (fun y ↦ fpeFiniteExpansion (zeroMode W) φ ε c N y t) x ∧
    fpeFiniteExpansion (zeroMode W) φ ε c N x 0 =
      zeroMode W x * ∑ k ∈ Finset.range N, c k * φ k x := by
  refine ⟨?_, by simp⟩
  have hsum_t : (fun s ↦ fpeFiniteExpansion (zeroMode W) φ ε c N x s) =
      fun s ↦ ∑ k ∈ Finset.range N, c k * (zeroMode W x * Real.exp (-ε k * s) * φ k x) :=
    funext fun s ↦ by
      rw [fpeFiniteExpansion_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  have hsum_y : (fun y ↦ fpeFiniteExpansion (zeroMode W) φ ε c N y t) =
      fun y ↦ ∑ k ∈ Finset.range N, c k * (zeroMode W y * Real.exp (-ε k * t) * φ k y) :=
    funext fun y ↦ by
      rw [fpeFiniteExpansion_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  have hd_t : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.range N, c k * (zeroMode W x * Real.exp (-ε k * s) * φ k x))
      (∑ k ∈ Finset.range N,
        c k * deriv (fun s ↦ zeroMode W x * Real.exp (-ε k * s) * φ k x) t) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have h1 : HasDerivAt (fun s ↦ zeroMode W x * Real.exp (-ε k * s) * φ k x)
        (deriv (fun s ↦ zeroMode W x * Real.exp (-ε k * s) * φ k x) t) t := by
      have hfn : (fun s ↦ zeroMode W x * Real.exp (-ε k * s) * φ k x) =
          fun s ↦ (zeroMode W x * φ k x) * Real.exp (-ε k * s) := funext fun s ↦ by ring
      rw [hfn]
      exact (((Real.hasDerivAt_exp (-ε k * t)).comp t
        ((hasDerivAt_id t).const_mul (-ε k))).const_mul
        (zeroMode W x * φ k x)).differentiableAt.hasDerivAt
    exact h1.const_mul (c k)
  have hD_cd : ContDiffAt ℝ 1 (driftOfSuperpotential W) x := by
    have hfn : driftOfSuperpotential W = fun y ↦ -2 * deriv W y :=
      funext (driftOfSuperpotential_def W)
    rw [hfn]
    exact contDiffAt_const.mul (hW.contDiffAt.derivWithin (m := 1) (by norm_num))
  have hP_cd : ∀ k ∈ Finset.range N,
      ContDiffAt ℝ 2 (fun y ↦ c k * (zeroMode W y * Real.exp (-ε k * t) * φ k y)) x :=
    fun k hk ↦ contDiffAt_const.mul
      (((contDiffAt_zeroMode hW.contDiffAt).mul contDiffAt_const).mul (hφ k hk).contDiffAt)
  rw [hsum_t, hd_t.deriv, hsum_y, fpeOp_finset_sum (Finset.range N) hD_cd hP_cd]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [fpeOp_smul, fpe_eigenmode_solves hW.contDiffAt (hφ k hk).contDiffAt (heig k hk)]

/-- Under Weierstrass M-test bounds permitting termwise differentiation in `t` near `t` and
twice in `x` near `x`, the eigenfunction series `fpeEigenExpansion (zeroMode W) φ ε c`
solves the Fokker–Planck equation at `(x, t)`. -/
theorem fpeEigenExpansion_solves_fpe {W : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {ε c : ℕ → ℝ}
    {x t δ r : ℝ} {u_t u₁ u₂ : ℕ → ℝ}
    (hδ : 0 < δ) (hr : 0 < r)
    (hW : ContDiffAt ℝ 2 W x)
    (hφ : ∀ k : ℕ, ContDiffOn ℝ 2 (φ k) (Metric.ball x r))
    (heig : ∀ k : ℕ, ODE.schrodingerOp (susyPotential W) (φ k) x = ε k * φ k x)
    (hsumm : Summable (fun k : ℕ ↦ c k * φ k x * Real.exp (-ε k * t)))
    (hu_t : Summable u_t)
    (hbound_t : ∀ k : ℕ, ∀ s ∈ Metric.ball t δ,
      ‖-ε k * c k * φ k x * Real.exp (-ε k * s)‖ ≤ u_t k)
    (hu₁ : Summable u₁)
    (hbound₁ : ∀ k : ℕ, ∀ y ∈ Metric.ball x r,
      ‖c k * deriv (φ k) y * Real.exp (-ε k * t)‖ ≤ u₁ k)
    (hu₂ : Summable u₂)
    (hbound₂ : ∀ k : ℕ, ∀ y ∈ Metric.ball x r,
      ‖c k * deriv (deriv (φ k)) y * Real.exp (-ε k * t)‖ ≤ u₂ k) :
    deriv (fun s ↦ fpeEigenExpansion (zeroMode W) φ ε c x s) t =
      fpeOp (driftOfSuperpotential W)
        (fun y ↦ fpeEigenExpansion (zeroMode W) φ ε c y t) x := by
  have hdt : HasDerivAt (fun s ↦ ∑' k : ℕ, c k * φ k x * Real.exp (-ε k * s))
      (∑' k : ℕ, -ε k * c k * φ k x * Real.exp (-ε k * t)) t := by
    refine hasDerivAt_tsum_of_isPreconnected hu_t Metric.isOpen_ball
      (convex_ball t δ).isPreconnected (fun k s _ ↦ ?_) hbound_t
      (Metric.mem_ball_self hδ) hsumm (Metric.mem_ball_self hδ)
    exact (((Real.hasDerivAt_exp (-ε k * s)).comp s
      ((hasDerivAt_id s).const_mul (-ε k))).const_mul (c k * φ k x)).congr_deriv (by ring)
  have hLHS : deriv (fun s ↦ fpeEigenExpansion (zeroMode W) φ ε c x s) t =
      zeroMode W x * ∑' k : ℕ, -ε k * c k * φ k x * Real.exp (-ε k * t) := by
    have hfn : (fun s ↦ fpeEigenExpansion (zeroMode W) φ ε c x s) =
        fun s ↦ zeroMode W x * ∑' k : ℕ, c k * φ k x * Real.exp (-ε k * s) :=
      funext fun s ↦ fpeEigenExpansion_def (zeroMode W) φ ε c x s
    rw [hfn, (hdt.const_mul (zeroMode W x)).deriv]
  let S : ℝ → ℝ := fun y ↦ ∑' k : ℕ, c k * φ k y * Real.exp (-ε k * t)
  let S₁ : ℝ → ℝ := fun y ↦ ∑' k : ℕ, c k * deriv (φ k) y * Real.exp (-ε k * t)
  let S₂ : ℝ → ℝ := fun y ↦ ∑' k : ℕ, c k * deriv (deriv (φ k)) y * Real.exp (-ε k * t)
  have hφ_cd : ∀ k : ℕ, ∀ y ∈ Metric.ball x r, ContDiffAt ℝ 2 (φ k) y :=
    fun k y hy ↦ (hφ k).contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  have hdS_ball : ∀ y ∈ Metric.ball x r, HasDerivAt S (S₁ y) y := by
    intro y hy
    refine hasDerivAt_tsum_of_isPreconnected hu₁ Metric.isOpen_ball
      (convex_ball x r).isPreconnected (fun k z hz ↦ ?_) hbound₁
      (Metric.mem_ball_self hr) hsumm hy
    exact (((hasDerivAt_of_two (hφ_cd k z hz)).const_mul (c k)).mul_const
      (Real.exp (-ε k * t))).congr_deriv (by ring)
  have hderivS_eq : Set.EqOn (deriv S) S₁ (Metric.ball x r) :=
    fun y hy ↦ (hdS_ball y hy).deriv
  have hsumm₁ : Summable (fun k : ℕ ↦ c k * deriv (φ k) x * Real.exp (-ε k * t)) :=
    .of_norm_bounded hu₁ fun k ↦ hbound₁ k x (Metric.mem_ball_self hr)
  have hdS₁_ball : ∀ y ∈ Metric.ball x r, HasDerivAt S₁ (S₂ y) y := by
    intro y hy
    refine hasDerivAt_tsum_of_isPreconnected hu₂ Metric.isOpen_ball
      (convex_ball x r).isPreconnected (fun k z hz ↦ ?_) hbound₂
      (Metric.mem_ball_self hr) hsumm₁ hy
    exact (((hasDerivAt_deriv_of_two (hφ_cd k z hz)).const_mul (c k)).mul_const
      (Real.exp (-ε k * t))).congr_deriv (by ring)
  have hdderivS_ball : ∀ y ∈ Metric.ball x r, HasDerivAt (deriv S) (S₂ y) y := by
    intro y hy
    have hev : deriv S =ᶠ[𝓝 y] S₁ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hderivS_eq
    exact (hdS₁_ball y hy).congr_of_eventuallyEq hev
  have hS₂_cont : ContinuousOn S₂ (Metric.ball x r) := by
    refine continuousOn_tsum (fun k ↦ ?_) hu₂ hbound₂
    have hcont : ContinuousOn (deriv (deriv (φ k))) (Metric.ball x r) :=
      ((hφ k).deriv_of_isOpen Metric.isOpen_ball (by norm_num)).continuousOn_derivWithin
        Metric.isOpen_ball.uniqueDiffOn le_rfl |>.congr fun y hy ↦
        (derivWithin_of_isOpen Metric.isOpen_ball hy).symm
    exact (continuousOn_const.mul hcont).mul continuousOn_const
  have hS_cd : ContDiffAt ℝ 2 S x := by
    have hcd1 : ContDiffOn ℝ 1 (deriv S) (Metric.ball x r) := by
      rw [contDiffOn_one_iff_derivWithin Metric.isOpen_ball.uniqueDiffOn]
      refine ⟨fun y hy ↦ (hdderivS_ball y hy).differentiableAt.differentiableWithinAt, ?_⟩
      refine hS₂_cont.congr fun y hy ↦ ?_
      rw [derivWithin_of_isOpen Metric.isOpen_ball hy, (hdderivS_ball y hy).deriv]
    have hcd2 : ContDiffOn ℝ 2 S (Metric.ball x r) := by
      rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 by rfl,
        contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball]
      exact ⟨fun y hy ↦ (hdS_ball y hy).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h (by simp), hcd1⟩
    exact hcd2.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hddS_x : deriv (deriv S) x = S₂ x :=
    (hdderivS_ball x (Metric.mem_ball_self hr)).deriv
  have hD : driftOfSuperpotential W = fun y ↦ 2 * deriv (fun z ↦ Real.log |zeroMode W z|) y :=
    funext (driftOfSuperpotential_eq_two_deriv_log_zeroMode W)
  have hP : (fun y ↦ fpeEigenExpansion (zeroMode W) φ ε c y t) =
      fun y ↦ zeroMode W y * S y := funext fun y ↦ fpeEigenExpansion_def (zeroMode W) φ ε c y t
  have h0 := schrodingerOp_zeroMode hW
  rw [ODE.schrodingerOp_def] at h0
  have hd0 : deriv (deriv (zeroMode W)) x = susyPotential W x * zeroMode W x := by linarith
  have hsumm₂ : Summable (fun k : ℕ ↦ c k * deriv (deriv (φ k)) x * Real.exp (-ε k * t)) :=
    .of_norm_bounded hu₂ fun k ↦ hbound₂ k x (Metric.mem_ball_self hr)
  have hsumm_pot : Summable (fun k : ℕ ↦ susyPotential W x * (c k * φ k x * Real.exp (-ε k * t))) :=
    hsumm.mul_left (susyPotential W x)
  rw [hLHS, hD, hP, fpeOp_two_deriv_log_abs_mul (contDiffAt_zeroMode hW) hS_cd
    (zeroMode_pos W x).ne', hd0, hddS_x]
  have hsub : S₂ x - susyPotential W x * S x =
      ∑' k : ℕ, -ε k * c k * φ k x * Real.exp (-ε k * t) := by
    simp only [S₂, S]
    rw [← tsum_mul_left, ← hsumm₂.tsum_sub hsumm_pot]
    refine tsum_congr fun k ↦ ?_
    have hk := heig k
    rw [ODE.schrodingerOp_def] at hk
    have hdk : deriv (deriv (φ k)) x = (susyPotential W x - ε k) * φ k x := by linarith
    rw [hdk]
    ring
  rw [show zeroMode W x * S₂ x - susyPotential W x * zeroMode W x * S x =
      zeroMode W x * (S₂ x - susyPotential W x * S x) by ring, hsub]

/-! ### 7. Domain-Authentic Benchmark Witness (Ornstein–Uhlenbeck Process) -/

/-- Benchmark verification on the Ornstein–Uhlenbeck process `W(x) = x^2 / 2`:
drift `D^(0)(x) = -2 x`, shifted harmonic oscillator potential `V_-(x) = x^2 - 1`,
ground state `φ₀(x) = exp (-x^2 / 2)` (`ε₀ = 0`), first excited state `φ₁(x) = x exp (-x^2 / 2)`
(`ε₁ = 2`), and exact Fokker–Planck time evolution. -/
theorem ornsteinUhlenbeck_fpe_witness (c₀ c₁ x t : ℝ) :
    let W : ℝ → ℝ := fun y ↦ y ^ 2 / 2
    let φ₁ : ℝ → ℝ := fun y ↦ y * Real.exp (-(y ^ 2 / 2))
    let φ : ℕ → ℝ → ℝ := fun k ↦ if k = 0 then zeroMode W else φ₁
    let ε : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 2
    let c : ℕ → ℝ := fun k ↦ if k = 0 then c₀ else c₁
    driftOfSuperpotential W x = -2 * x ∧
    susyPotential W x = x ^ 2 - 1 ∧
    ODE.schrodingerOp (susyPotential W) (zeroMode W) x = 0 * zeroMode W x ∧
    ODE.schrodingerOp (susyPotential W) φ₁ x = 2 * φ₁ x ∧
    deriv (fun s ↦ fpeFiniteExpansion (zeroMode W) φ ε c 2 x s) t =
      fpeOp (driftOfSuperpotential W)
        (fun y ↦ fpeFiniteExpansion (zeroMode W) φ ε c 2 y t) x := by
  intro W φ₁ φ ε c
  have hW_cd : ContDiff ℝ 2 W := (contDiff_id.pow 2).div_const 2
  have hdW : deriv W = id := funext fun y ↦ by
    have h : HasDerivAt W y y := by
      simpa using ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)
    exact h.deriv
  have hddW : deriv (deriv W) = fun _ ↦ 1 := by
    rw [hdW]
    exact funext fun y ↦ (hasDerivAt_id y).deriv
  have hD : driftOfSuperpotential W x = -2 * x := by
    rw [driftOfSuperpotential_def, hdW, id_eq]
  have hV : susyPotential W x = x ^ 2 - 1 := by
    rw [susyPotential_def, hddW, hdW, id_eq]
  have h0 : ODE.schrodingerOp (susyPotential W) (zeroMode W) x = 0 * zeroMode W x := by
    rw [zero_mul]
    exact schrodingerOp_zeroMode hW_cd.contDiffAt
  have hφ₁_cd : ContDiff ℝ 2 φ₁ :=
    contDiff_id.mul (contDiff_id.pow 2 |>.div_const 2 |>.neg.exp)
  have hexp_deriv : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.exp (-(z ^ 2 / 2)))
      (Real.exp (-(y ^ 2 / 2)) * (-y)) y := fun y ↦ by
    have hg : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) (-y) y :=
      (((hasDerivAt_pow 2 y).div_const 2).neg).congr_deriv (by ring)
    exact (Real.hasDerivAt_exp (-(y ^ 2 / 2))).comp y hg
  have hdφ₁ : deriv φ₁ = fun y ↦ (1 - y ^ 2) * Real.exp (-(y ^ 2 / 2)) := funext fun y ↦ by
    have hmul := (hasDerivAt_id y).fun_mul (hexp_deriv y)
    dsimp [id] at hmul
    exact hmul.deriv.trans (by ring)
  have hddφ₁ : deriv (deriv φ₁) = fun y ↦ (y ^ 3 - 3 * y) * Real.exp (-(y ^ 2 / 2)) := by
    rw [hdφ₁]
    ext y
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * y) y :=
      ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y)).congr_deriv (by ring)
    exact (h1.fun_mul (hexp_deriv y)).deriv.trans (by ring)
  have h1 : ODE.schrodingerOp (susyPotential W) φ₁ x = 2 * φ₁ x := by
    rw [ODE.schrodingerOp_def, hV, hddφ₁]
    dsimp [φ₁]
    ring
  have hfin := (fpeFiniteExpansion_solves_fpe (W := W) (φ := φ) (ε := ε) (c := c)
    (N := 2) (x := x) (t := t) hW_cd
    (fun k _ ↦ by
      rcases k with _ | _
      · exact hW_cd.neg.exp
      · exact hφ₁_cd)
    (fun k _ ↦ by
      rcases k with _ | _
      · exact h0
      · exact h1)).1
  exact ⟨hD, hV, h0, h1, hfin⟩

end Papers.arxiv_2506_12939
