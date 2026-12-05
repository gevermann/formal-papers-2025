module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, "SUSY hierarchies of Jaynes-Cummings Hamiltonians with different detuning parameters",
   arXiv:2504.19943v2, https://arxiv.org/abs/2504.19943v2, DOI:
   https://doi.org/10.1088/1402-4896/adf5fd. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19943.LadderOperators
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Physical and Nonphysical Hermite Eigenstates of the Harmonic Oscillator

This module formalizes the physical Hermite eigenstates `ψₙ` (`n ≥ 0`) and nonphysical Hermite
eigenfunctions `ϕ_{-n}` (`n ≥ 1`), their ladder actions, `L²(ℝ; ℂ)` orthonormality and Hilbert
completeness, finite-dimensional kernel characterizations for `(a⁻)^k` and `(a⁺)^k`, and complex
analytic continuation (Section 2.1 of `arXiv:2504.19943v2`).

## Main declarations

* `hermiteSchwartzC`, `hermiteSmooth`: physical Hermite eigenstates `ψₙ` in `𝓢(ℝ, ℂ)` and
  `SmoothMap (⊤ : Opens ℝ) ℂ`, with ladder relations, `L²` orthonormality/completeness via
  `TauCeti.hermiteHilbertBasis`, and exact finite-dimensional kernel characterizations for `(a⁻)^k`.
* `nonphysHermiteSmooth`, `hermiteComplexFun`: nonphysical Hermite solutions `ϕ_{-n}`
  (`n = k + 1`), exact kernel characterizations for `(a⁺)^k`, complex analytic continuation
  `ψₙ(ix) = (-1)^n ϕ_{-1-n}(x)`, and the counterexample `erratum_line318_analytic_continuation`
  to the printed sign `i^n`.

## Source correspondence

* Section 2.1 (`25_JC_13august_arxiv_V2.tex`, lines 269–320):
  * Eq (2.8): `annihSchwartzCLM_hermiteSchwartzC`, `creatSchwartzCLM_hermiteSchwartzC`,
    `numberSchwartzCLM_hermiteSchwartzC`, `hermiteSchwartzC_zero_apply`,
    `inner_toLp_hermiteSchwartzC`, `finrank_ker_pow_annihSchwartzCLM`.
  * Eqs (2.9)–(2.10): `nonphysHermiteSmooth`, `nonphysHermiteSmooth_zero_apply`,
    `creatSmoothCLM_nonphysHermiteSmooth_zero`, `annihSmoothCLM_nonphysHermiteSmooth`,
    `creatSmoothCLM_nonphysHermiteSmooth_succ`, `numberSmoothCLM_nonphysHermiteSmooth`,
    `finrank_ker_pow_creatSmoothCLM`.
  * Unnumbered analytic continuation (line 318): `hermiteComplex_I_mul`,
    `erratum_line318_analytic_continuation`.

## Formalization Notes

* Line 318 (unnumbered analytic continuation after Eq (2.10)): the source writes
  `\psi_n(i x) = i^n \phi_{-1-n}(x)`, whereas with `a⁻ \phi_{-n} = \sqrt{-n} \phi_{-n-1}` and
  `a⁺ \phi_{-n-1} = \sqrt{-n} \phi_{-n}` the exact relation is `(-1)^n`
  (`hermiteComplex_I_mul`). The stated `i^n` identity fails for odd `n` under either square-root
  convention (`erratum_line318_analytic_continuation`).
-/

@[expose] public noncomputable section

open Complex MeasureTheory Polynomial SchwartzMap SmoothMap TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace NNReal Topology

namespace Papers.arxiv_2504_19943

/-! ### 3. Physical Hermite Eigenstates in `𝓢(ℝ, ℂ)` and `SmoothMap (⊤ : Opens ℝ) ℂ` -/

section PhysicalHermite

/-- The `n`-th physical Hermite function `ψₙ` as a complex Schwartz function in `𝓢(ℝ, ℂ)`. -/
def hermiteSchwartzC (n : ℕ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (TauCeti.hermiteSchwartzMap n)

theorem hermiteSchwartzC_def (n : ℕ) :
    hermiteSchwartzC n = SchwartzMap.postcompCLM Complex.ofRealCLM (TauCeti.hermiteSchwartzMap n) :=
  rfl

@[simp, grind =]
theorem hermiteSchwartzC_apply (n : ℕ) (x : ℝ) :
    hermiteSchwartzC n x = (TauCeti.hermiteFunction n x : ℂ) := by
  rw [hermiteSchwartzC_def, SchwartzMap.postcompCLM_apply]
  simp [TauCeti.hermiteSchwartzMap_apply]

/-- Explicit formula for the ground state `ψ₀(x) = π^{-1/4} exp(-x² / 2)`. -/
theorem hermiteSchwartzC_zero_apply (x : ℝ) :
    hermiteSchwartzC 0 x = ((Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) := by
  rw [hermiteSchwartzC_apply, TauCeti.hermiteFunction_zero]

private lemma deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ ↦ (f t : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv

/-- Annihilation ladder relation `a⁻ ψₙ = √n • ψ_{n-1}` in `𝓢(ℝ, ℂ)` (valid for all `n : ℕ`). -/
@[simp, grind =]
theorem annihSchwartzCLM_hermiteSchwartzC (n : ℕ) :
    annihSchwartzCLM (hermiteSchwartzC n) =
      (Real.sqrt (n : ℝ) : ℂ) • hermiteSchwartzC (n - 1) := by
  ext x
  rw [annihSchwartzCLM_apply, smul_apply, hermiteSchwartzC_apply, hermiteSchwartzC_apply]
  have hfn : ⇑(hermiteSchwartzC n) =
      fun t : ℝ ↦ (TauCeti.hermiteSchwartzMap n t : ℂ) := by
    ext t; simp [TauCeti.hermiteSchwartzMap_apply]
  rw [hfn, deriv_ofReal_comp _ x (TauCeti.hermiteSchwartzMap n).differentiableAt]
  have hreal : deriv (TauCeti.hermiteSchwartzMap n) x = deriv (TauCeti.hermiteFunction n) x := by
    congr 1
    exact funext (TauCeti.hermiteSchwartzMap_apply n)
  rw [hreal]
  have hid := TauCeti.mul_add_deriv_hermiteFunction n x
  have hsqrt : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hidC : (x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) +
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) =
      ((Real.sqrt 2 * Real.sqrt (n : ℝ)) : ℂ) * (TauCeti.hermiteFunction (n - 1) x : ℂ) := by
    exact_mod_cast (by rw [← hsqrt, hid])
  have hstep : ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) +
      (x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) =
      (Real.sqrt 2 : ℂ) * ((Real.sqrt (n : ℝ) : ℂ) * (TauCeti.hermiteFunction (n - 1) x : ℂ)) := by
    calc
      _ = (x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) +
            ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := add_comm _ _
      _ = _ := by rw [hidC]; ring
  rw [hstep, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs2, one_mul]

/-- Creation ladder relation `a⁺ ψₙ = √(n + 1) • ψ_{n+1}` in `𝓢(ℝ, ℂ)`. -/
@[simp, grind =]
theorem creatSchwartzCLM_hermiteSchwartzC (n : ℕ) :
    creatSchwartzCLM (hermiteSchwartzC n) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • hermiteSchwartzC (n + 1) := by
  ext x
  rw [creatSchwartzCLM_apply, smul_apply, hermiteSchwartzC_apply, hermiteSchwartzC_apply]
  have hfn : ⇑(hermiteSchwartzC n) =
      fun t : ℝ ↦ (TauCeti.hermiteSchwartzMap n t : ℂ) := by
    ext t; simp [TauCeti.hermiteSchwartzMap_apply]
  rw [hfn, deriv_ofReal_comp _ x (TauCeti.hermiteSchwartzMap n).differentiableAt]
  have hreal : deriv (TauCeti.hermiteSchwartzMap n) x = deriv (TauCeti.hermiteFunction n) x := by
    congr 1; exact funext (TauCeti.hermiteSchwartzMap_apply n)
  rw [hreal]
  have hid := TauCeti.mul_sub_deriv_hermiteFunction n x
  have hsqrt : Real.sqrt (2 * ((n : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) :=
    Real.sqrt_mul (by norm_num) _
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hidC : (x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) -
      ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) =
      (Real.sqrt 2 : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) *
        (TauCeti.hermiteFunction (n + 1) x : ℂ) := by
    calc
      _ = ((x * TauCeti.hermiteFunction n x - deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by
          push_cast; rfl
      _ = ((Real.sqrt (2 * ((n : ℝ) + 1)) * TauCeti.hermiteFunction (n + 1) x : ℝ) : ℂ) := by
          rw [hid]
      _ = _ := by rw [hsqrt]; push_cast; rfl
  have hstep : -((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) +
      (x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) =
      (Real.sqrt 2 : ℂ) *
        ((Real.sqrt ((n : ℝ) + 1) : ℂ) * (TauCeti.hermiteFunction (n + 1) x : ℂ)) := by
    calc
      _ = (x : ℂ) * (TauCeti.hermiteFunction n x : ℂ) -
            ((deriv (TauCeti.hermiteFunction n) x : ℝ) : ℂ) := by ring
      _ = _ := by rw [hidC, mul_assoc]
  rw [hstep, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs2, one_mul]

/-- Creation ladder relation indexed as `a⁺ ψ_{n-1} = √n • ψₙ` for `n ≥ 1`. -/
theorem creatSchwartzCLM_hermiteSchwartzC_pred {n : ℕ} (hn : 1 ≤ n) :
    creatSchwartzCLM (hermiteSchwartzC (n - 1)) =
      (Real.sqrt (n : ℝ) : ℂ) • hermiteSchwartzC n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, creatSchwartzCLM_hermiteSchwartzC]
  push_cast
  rfl

/-- Number operator eigenvalue equation `N ψₙ = n • ψₙ` in `𝓢(ℝ, ℂ)`. -/
@[simp, grind =]
theorem numberSchwartzCLM_hermiteSchwartzC (n : ℕ) :
    numberSchwartzCLM (hermiteSchwartzC n) = (n : ℂ) • hermiteSchwartzC n := by
  rw [numberSchwartzCLM_def, ContinuousLinearMap.comp_apply, annihSchwartzCLM_hermiteSchwartzC]
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel, map_smul, creatSchwartzCLM_hermiteSchwartzC, smul_smul]
    have hsq : ((Real.sqrt (((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (m + 1 : ℕ))
    rw [Nat.cast_add, Nat.cast_one] at hsq ⊢
    rw [hsq]

/-- Anti-number eigenvalue equation `(a⁻ ∘ a⁺) ψₙ = (n + 1) • ψₙ` in `𝓢(ℝ, ℂ)`. -/
@[simp, grind =]
theorem antiNumberSchwartzCLM_hermiteSchwartzC (n : ℕ) :
    antiNumberSchwartzCLM (hermiteSchwartzC n) = ((n + 1 : ℕ) : ℂ) • hermiteSchwartzC n := by
  rw [antiNumberSchwartzCLM_eq_numberSchwartzCLM_add_one, add_apply,
    ContinuousLinearMap.id_apply, numberSchwartzCLM_hermiteSchwartzC]
  push_cast
  module

/-- The `n`-th physical Hermite function `ψₙ` as a smooth function in `SmoothMap ⊤ ℂ`. -/
def hermiteSmooth (n : ℕ) : SmoothMap (⊤ : Opens ℝ) ℂ :=
  SchwartzMap.toSmoothMapTopCLM ℂ (hermiteSchwartzC n)

theorem hermiteSmooth_def (n : ℕ) :
    hermiteSmooth n = SchwartzMap.toSmoothMapTopCLM ℂ (hermiteSchwartzC n) :=
  rfl

@[simp, grind =]
theorem hermiteSmooth_apply (n : ℕ) (x : (⊤ : Opens ℝ)) :
    hermiteSmooth n x = (TauCeti.hermiteFunction n x.1 : ℂ) := by
  rw [hermiteSmooth_def, SchwartzMap.toSmoothMapTopCLM_apply, hermiteSchwartzC_apply]

@[simp, grind =]
theorem annihSmoothCLM_hermiteSmooth (n : ℕ) :
    annihSmoothCLM ⊤ (hermiteSmooth n) =
      (Real.sqrt (n : ℝ) : ℂ) • hermiteSmooth (n - 1) := by
  rw [hermiteSmooth_def, hermiteSmooth_def, ← toSmoothMapTopCLM_annihSchwartzCLM,
    annihSchwartzCLM_hermiteSchwartzC, map_smul]

@[simp, grind =]
theorem creatSmoothCLM_hermiteSmooth (n : ℕ) :
    creatSmoothCLM ⊤ (hermiteSmooth n) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • hermiteSmooth (n + 1) := by
  rw [hermiteSmooth_def, hermiteSmooth_def, ← toSmoothMapTopCLM_creatSchwartzCLM,
    creatSchwartzCLM_hermiteSchwartzC, map_smul]

@[simp, grind =]
theorem numberSmoothCLM_hermiteSmooth (n : ℕ) :
    numberSmoothCLM ⊤ (hermiteSmooth n) = (n : ℂ) • hermiteSmooth n := by
  rw [hermiteSmooth_def, ← toSmoothMapTopCLM_numberSchwartzCLM,
    numberSchwartzCLM_hermiteSchwartzC, map_smul]

@[simp, grind =]
theorem antiNumberSmoothCLM_hermiteSmooth (n : ℕ) :
    antiNumberSmoothCLM ⊤ (hermiteSmooth n) = ((n + 1 : ℕ) : ℂ) • hermiteSmooth n := by
  rw [hermiteSmooth_def, ← toSmoothMapTopCLM_antiNumberSchwartzCLM,
    antiNumberSchwartzCLM_hermiteSchwartzC, map_smul]

/-- The `L²(ℝ; ℂ)` image of `hermiteSchwartzC n` equals `TauCeti.hermiteFunctionLp ℂ n`. -/
@[simp]
theorem toLp_hermiteSchwartzC (n : ℕ) :
    (hermiteSchwartzC n).toLp 2 volume = TauCeti.hermiteFunctionLp ℂ n := by
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [(hermiteSchwartzC n).coeFn_toLp 2 volume,
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x h1 h2
  rw [h1, h2, hermiteSchwartzC_apply, RCLike.algebraMap_eq_ofReal]
  rfl

/-- The `L²(ℝ; ℂ)` image of `hermiteSchwartzC n` via `SchwartzMap.toLpCLM`. -/
theorem toLpCLM_hermiteSchwartzC (n : ℕ) :
    SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC n) = TauCeti.hermiteFunctionLp ℂ n := by
  rw [SchwartzMap.toLpCLM_apply, toLp_hermiteSchwartzC]

/-- Orthonormality of the physical Hermite Schwartz states in `L²(ℝ; ℂ)`. -/
theorem inner_toLp_hermiteSchwartzC (m n : ℕ) :
    inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC m))
        (SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC n)) =
      if m = n then (1 : ℂ) else 0 := by
  rw [toLpCLM_hermiteSchwartzC, toLpCLM_hermiteSchwartzC, TauCeti.inner_hermiteFunctionLp]

/-- `L²(ℝ; ℂ)` completeness of the physical Hermite Schwartz states via
`TauCeti.hermiteHilbertBasis ℂ`: every `ψ ∈ L²(ℝ)` is expanded in `{hermiteSchwartzC n}`. -/
theorem hasSum_inner_toLp_hermiteSchwartzC (u : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n ↦ inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC n)) u •
        SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC n)) u := by
  have h := (TauCeti.hermiteHilbertBasis ℂ).hasSum_repr u
  simpa only [HilbertBasis.repr_apply_apply, TauCeti.coe_hermiteHilbertBasis,
    toLpCLM_hermiteSchwartzC] using h

/-- Every physical Hermite state `hermiteSchwartzC n` is nonzero. -/
theorem hermiteSchwartzC_ne_zero (n : ℕ) : hermiteSchwartzC n ≠ 0 := by
  intro h
  have h1 : inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC n))
      (SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC n)) = 1 := by
    rw [inner_toLp_hermiteSchwartzC]; simp
  rw [h, map_zero, inner_zero_left] at h1
  exact zero_ne_one h1

/-- Every physical Hermite state `hermiteSmooth n` is nonzero. -/
theorem hermiteSmooth_ne_zero (n : ℕ) : hermiteSmooth n ≠ 0 := by
  intro h
  exact hermiteSchwartzC_ne_zero n (SchwartzMap.toSmoothMapTopCLM_injective ℂ
    (by simpa [hermiteSmooth_def] using h))

/-- Linear independence of `{hermiteSchwartzC n}` in `𝓢(ℝ, ℂ)`. -/
theorem hermiteSchwartzC_linearIndependent : LinearIndependent ℂ hermiteSchwartzC := by
  have horth : Orthonormal ℂ (fun n ↦ SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC n)) := by
    simpa only [toLpCLM_hermiteSchwartzC] using TauCeti.orthonormal_hermiteFunctionLp (𝕜 := ℂ)
  exact LinearIndependent.of_comp (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap
    horth.linearIndependent

/-- Linear independence of `{hermiteSmooth n}` in `SmoothMap ⊤ ℂ`. -/
theorem hermiteSmooth_linearIndependent : LinearIndependent ℂ hermiteSmooth :=
  hermiteSchwartzC_linearIndependent.map' (SchwartzMap.toSmoothMapTopCLM ℂ).toLinearMap
    (LinearMap.ker_eq_bot.mpr (SchwartzMap.toSmoothMapTopCLM_injective ℂ))

private lemma eq_const_mul_exp_of_deriv_add_const_mul {f : SmoothMap (⊤ : Opens ℝ) ℂ}
    (s : ℝ) (hderiv : ∀ x : ℝ, deriv f.extend x + (s : ℂ) * (x : ℂ) * f.extend x = 0) :
    ∀ x : ℝ, f.extend x = f.extend 0 * Complex.exp (-(s : ℂ) * ((x : ℂ) ^ 2 / 2)) := by
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ f.extend x := fun x ↦
    (f.contDiffAt_extend (Set.mem_univ x)).differentiableAt (by simp)
  let e : ℝ → ℂ := fun t ↦ Complex.exp ((s : ℂ) * ((t : ℂ) ^ 2 / 2))
  let g : ℝ → ℂ := fun t ↦ e t * f.extend t
  have hexp : ∀ x : ℝ, HasDerivAt e (e x * ((s : ℂ) * (x : ℂ))) x := fun x ↦ by
    have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have harg : HasDerivAt (fun t : ℝ ↦ (s : ℂ) * ((t : ℂ) ^ 2 / 2)) ((s : ℂ) * (x : ℂ)) x := by
      have hp := ((ht.pow 2).div_const 2).const_mul (s : ℂ)
      convert hp using 1
      ring
    simpa [e, mul_comm] using harg.cexp
  have hg_diff : Differentiable ℝ g := fun x ↦
    ((hexp x).mul (hdiff x).hasDerivAt).differentiableAt
  have hg_deriv : ∀ x : ℝ, deriv g x = 0 := fun x ↦ by
    have hg' : HasDerivAt g
        (e x * ((s : ℂ) * (x : ℂ)) * f.extend x + e x * deriv f.extend x) x :=
      (hexp x).mul (hdiff x).hasDerivAt
    rw [hg'.deriv]
    calc
      e x * ((s : ℂ) * (x : ℂ)) * f.extend x + e x * deriv f.extend x
          = e x * (deriv f.extend x + (s : ℂ) * (x : ℂ) * f.extend x) := by ring
      _ = 0 := by rw [hderiv x, mul_zero]
  have hg_const : ∀ x : ℝ, g x = g 0 := fun x ↦ is_const_of_deriv_eq_zero hg_diff hg_deriv x 0
  intro x
  have hx := hg_const x
  dsimp only [g, e] at hx
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, mul_zero, Complex.exp_zero, one_mul] at hx
  calc
    f.extend x = Complex.exp (-(s : ℂ) * ((x : ℂ) ^ 2 / 2)) * (e x * f.extend x) := by
          simp only [e, ← mul_assoc, ← Complex.exp_add]
          ring_nf
          simp
    _ = Complex.exp (-(s : ℂ) * ((x : ℂ) ^ 2 / 2)) * f.extend 0 := by rw [hx]
    _ = f.extend 0 * Complex.exp (-(s : ℂ) * ((x : ℂ) ^ 2 / 2)) := mul_comm _ _

private lemma clm_pow_apply {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [IsTopologicalAddGroup V] [Module ℂ V]
    (T : V →L[ℂ] V) (k : ℕ) (f : V) :
    (T ^ k) f = (T.toLinearMap ^ k) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp]
    exact ih _

private lemma ker_pow_ladder_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) (v : ℕ → V) (s : ℕ → ℂ)
    (hv0 : T (v 0) = 0) (hvs : ∀ m, T (v (m + 1)) = s m • v m)
    (hs : ∀ m, s m ≠ 0) (hker : ∀ f, T f = 0 → ∃ c : ℂ, f = c • v 0)
    (k : ℕ) (f : V) :
    (T ^ k) f = 0 ↔ f ∈ Submodule.span ℂ (Set.range fun i : Fin k ↦ v i) := by
  induction k generalizing f with
  | zero =>
    simp
  | succ k ih =>
    constructor
    · intro hf
      rw [pow_succ, mul_apply_eq_comp, ih, Submodule.mem_span_range_iff_exists_fun ℂ] at hf
      obtain ⟨c, hc⟩ := hf
      let shift : V := ∑ m : Fin k, (c m / s m) • v (m.1 + 1)
      have hshift : T shift = T f := by
        simp only [shift, map_sum, map_smul, hvs, ← hc]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_smul, div_mul_cancel₀ _ (hs m)]
      obtain ⟨c₀, hc₀⟩ := hker (f - shift) (by rw [map_sub, hshift, sub_self])
      have hfeq : f = c₀ • v 0 + shift := by rw [← sub_add_cancel f shift, hc₀]
      rw [hfeq]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨m.succ, rfl⟩))
    · intro hf
      rw [Submodule.mem_span_range_iff_exists_fun ℂ] at hf
      obtain ⟨c, rfl⟩ := hf
      rw [pow_succ, mul_apply_eq_comp, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, map_smul]
      cases i using Fin.cases with
      | zero => simp [hv0]
      | succ j =>
        have h0 : (T ^ k) (v j.1) = 0 := (ih _).mpr (Submodule.subset_span ⟨j, rfl⟩)
        rw [Fin.val_succ, hvs, map_smul, h0, smul_zero, smul_zero]

/-- Exact `ker(a⁻) = ℂ · ψ₀` on `SmoothMap ⊤ ℂ`. -/
theorem eq_smul_hermiteSmooth_zero_of_annihSmooth_eq_zero {f : SmoothMap (⊤ : Opens ℝ) ℂ}
    (hf : annihSmoothCLM ⊤ f = 0) :
    ∃ c : ℂ, f = c • hermiteSmooth 0 := by
  have hderiv : ∀ x : ℝ, deriv f.extend x + (1 : ℝ) * (x : ℂ) * f.extend x = 0 := by
    intro x
    have h0 := congrArg (fun u : SmoothMap (⊤ : Opens ℝ) ℂ ↦ u ⟨x, Set.mem_univ x⟩) hf
    rw [annihSmoothCLM_apply, zero_apply] at h0
    have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne')
    have h1 := (mul_eq_zero.mp h0).resolve_left hs2
    change deriv f.extend x + (x : ℂ) * f ⟨x, Set.mem_univ x⟩ = 0 at h1
    rw [← f.extend_coe ⟨x, Set.mem_univ x⟩] at h1
    simpa [Complex.ofReal_one, one_mul] using h1
  have hform := eq_const_mul_exp_of_deriv_add_const_mul 1 hderiv
  let N0 : ℝ := Real.sqrt (Real.sqrt Real.pi)
  have hN0 : (N0 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  refine ⟨f.extend 0 * (N0 : ℂ), ?_⟩
  ext x
  rw [smul_apply, hermiteSmooth_apply, TauCeti.hermiteFunction_zero, smul_eq_mul]
  have hx := hform x.1
  rw [f.extend_coe] at hx
  rw [hx]
  have hexp : Complex.exp (-((1 : ℝ) : ℂ) * ((x.1 : ℂ) ^ 2 / 2)) =
      ((Real.exp (-(x.1 ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp]
  push_cast [N0]
  field_simp [hN0]

/-- Exact `ker(a⁻) = ℂ · ψ₀` on `𝓢(ℝ, ℂ)`. -/
theorem eq_smul_hermiteSchwartzC_zero_of_annihSchwartz_eq_zero {f : 𝓢(ℝ, ℂ)}
    (hf : annihSchwartzCLM f = 0) :
    ∃ c : ℂ, f = c • hermiteSchwartzC 0 := by
  have hf' : annihSmoothCLM ⊤ (SchwartzMap.toSmoothMapTopCLM ℂ f) = 0 := by
    rw [← toSmoothMapTopCLM_annihSchwartzCLM, hf, map_zero]
  obtain ⟨c, hc⟩ := eq_smul_hermiteSmooth_zero_of_annihSmooth_eq_zero hf'
  refine ⟨c, SchwartzMap.toSmoothMapTopCLM_injective ℂ ?_⟩
  simpa [hermiteSmooth_def, map_smul] using hc

/-- Exact kernel characterization `(a⁻)^k f = 0 ↔ f ∈ span {ψ₀, ..., ψ_{k-1}}`
on `SmoothMap ⊤ ℂ`. -/
theorem mem_ker_pow_annihSmoothCLM_iff (k : ℕ) (f : SmoothMap (⊤ : Opens ℝ) ℂ) :
    (annihSmoothCLM ⊤ ^ k) f = 0 ↔
      f ∈ Submodule.span ℂ (Set.range fun i : Fin k ↦ hermiteSmooth i) := by
  rw [clm_pow_apply]
  exact ker_pow_ladder_iff (annihSmoothCLM ⊤).toLinearMap hermiteSmooth
    (fun m ↦ ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ))
    (by simp)
    (fun m ↦ by simp)
    (fun m ↦ by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m + 1)).ne')
    (fun _ h ↦ eq_smul_hermiteSmooth_zero_of_annihSmooth_eq_zero h)
    k f

/-- Exact kernel dimension `dim ker((a⁻)^k) = k` on `SmoothMap ⊤ ℂ`. -/
theorem finrank_ker_pow_annihSmoothCLM (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (annihSmoothCLM ⊤ ^ k).toLinearMap) = k := by
  have hker : LinearMap.ker (annihSmoothCLM ⊤ ^ k).toLinearMap =
      Submodule.span ℂ (Set.range fun i : Fin k ↦ hermiteSmooth i.1) := by
    ext f; exact mem_ker_pow_annihSmoothCLM_iff k f
  have hli : LinearIndependent ℂ (fun i : Fin k ↦ hermiteSmooth i.1) :=
    hermiteSmooth_linearIndependent.comp _ Fin.val_injective
  rw [hker, finrank_span_eq_card hli, Fintype.card_fin]

/-- Exact kernel characterization `(a⁻)^k f = 0 ↔ f ∈ span {ψ₀, ..., ψ_{k-1}}` on `𝓢(ℝ, ℂ)`. -/
theorem mem_ker_pow_annihSchwartzCLM_iff (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    (annihSchwartzCLM ^ k) f = 0 ↔
      f ∈ Submodule.span ℂ (Set.range fun i : Fin k ↦ hermiteSchwartzC i) := by
  rw [clm_pow_apply]
  exact ker_pow_ladder_iff annihSchwartzCLM.toLinearMap hermiteSchwartzC
    (fun m ↦ ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ))
    (by simp)
    (fun m ↦ by simp)
    (fun m ↦ by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m + 1)).ne')
    (fun _ h ↦ eq_smul_hermiteSchwartzC_zero_of_annihSchwartz_eq_zero h)
    k f

/-- Exact kernel dimension `dim ker((a⁻)^k) = k` on `𝓢(ℝ, ℂ)`. -/
theorem finrank_ker_pow_annihSchwartzCLM (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (annihSchwartzCLM ^ k).toLinearMap) = k := by
  have hker : LinearMap.ker (annihSchwartzCLM ^ k).toLinearMap =
      Submodule.span ℂ (Set.range fun i : Fin k ↦ hermiteSchwartzC i.1) := by
    ext f; exact mem_ker_pow_annihSchwartzCLM_iff k f
  have hli : LinearIndependent ℂ (fun i : Fin k ↦ hermiteSchwartzC i.1) :=
    hermiteSchwartzC_linearIndependent.comp _ Fin.val_injective
  rw [hker, finrank_span_eq_card hli, Fintype.card_fin]

end PhysicalHermite

/-! ### 4. Analytic Continuation & Nonphysical Hermite Solutions `ϕ_{-n}` (`n ≥ 1`) -/

section NonphysicalHermite

/-- Complex analytic continuation of the `n`-th physical Hermite function `ψₙ(z)` to `z ∈ ℂ`. -/
def hermiteComplexFun (n : ℕ) (z : ℂ) : ℂ :=
  aeval (z * (Real.sqrt 2 : ℂ)) (hermite n) * Complex.exp (-(z ^ 2 / 2)) /
    (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℂ)

theorem hermiteComplexFun_def (n : ℕ) (z : ℂ) :
    hermiteComplexFun n z =
      aeval (z * (Real.sqrt 2 : ℂ)) (hermite n) * Complex.exp (-(z ^ 2 / 2)) /
        (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℂ) :=
  rfl

/-- Along the real axis `ℝ ⊂ ℂ`, `hermiteComplexFun n` coincides with
`TauCeti.hermiteFunction n`. -/
@[simp]
theorem hermiteComplexFun_ofReal (n : ℕ) (x : ℝ) :
    hermiteComplexFun n (x : ℂ) = (TauCeti.hermiteFunction n x : ℂ) := by
  rw [hermiteComplexFun_def, TauCeti.hermiteFunction_def]
  have haeval : aeval ((x : ℂ) * (Real.sqrt 2 : ℂ)) (hermite n) =
      ((aeval (x * Real.sqrt 2) (hermite n) : ℝ) : ℂ) := by
    have hr : (algebraMap ℤ ℂ).comp (RingHom.id ℤ) =
        Complex.ofRealHom.comp (algebraMap ℤ ℝ) := by ext; simp
    have h := Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id ℤ) (ψ := Complex.ofRealHom) hr
      (hermite n) (x * Real.sqrt 2)
    rw [Polynomial.map_id] at h
    simpa [Complex.ofReal_mul] using h.symm
  rw [haeval]
  push_cast [Complex.ofReal_exp]
  rfl

private lemma complex_normFactor_succ (n : ℕ) :
    (Real.sqrt (((n + 1).factorial : ℝ) * Real.sqrt Real.pi) : ℂ) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℂ) := by
  exact_mod_cast (by
    rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ]
    congr 1
    push_cast
    ring :
    Real.sqrt (((n + 1).factorial : ℝ) * Real.sqrt Real.pi) =
      Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))

private lemma two_mul_sqrt_half_C (k : ℝ) :
    2 * (Real.sqrt (k / 2) : ℂ) = (Real.sqrt (2 * k) : ℂ) := by
  exact_mod_cast (by
    calc
      2 * Real.sqrt (k / 2) = Real.sqrt 4 * Real.sqrt (k / 2) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (4 * (k / 2)) := (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (2 * k) := by congr 1; ring :
    2 * Real.sqrt (k / 2) = Real.sqrt (2 * k))

private lemma mul_hermiteComplexFun (n : ℕ) (z : ℂ) :
    z * hermiteComplexFun n z =
      (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) * hermiteComplexFun (n + 1) z +
        (Real.sqrt ((n : ℝ) / 2) : ℂ) * hermiteComplexFun (n - 1) z := by
  rcases n with _ | m
  · have hs : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hsC : (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by exact_mod_cast hs
    simp only [hermiteComplexFun_def, hermite_zero, hermite_one, map_one, aeval_X, one_mul,
      Nat.zero_sub, Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, zero_add, zero_div,
      Real.sqrt_zero, ofReal_zero, Nat.cast_one, zero_mul, add_zero]
    linear_combination (-z * Complex.exp (-(z ^ 2 / 2)) /
      (Real.sqrt (Real.sqrt Real.pi) : ℂ)) * hsC
  · have hrec : (z * (Real.sqrt 2 : ℂ)) * aeval (z * (Real.sqrt 2 : ℂ)) (hermite (m + 1)) =
        aeval (z * (Real.sqrt 2 : ℂ)) (hermite (m + 1 + 1)) +
          ((m : ℂ) + 1) * aeval (z * (Real.sqrt 2 : ℂ)) (hermite m) := by
      have h := congrArg (aeval (z * (Real.sqrt 2 : ℂ))) (Polynomial.hermite_add_two m)
      rw [map_sub, map_mul, map_nsmul, aeval_X, nsmul_eq_mul] at h
      push_cast at h
      linear_combination -h
    simp only [Nat.add_sub_cancel]
    have hsdiv1 : Real.sqrt ((((m + 1 : ℕ) : ℝ) + 1) / 2) =
        Real.sqrt ((m : ℝ) + 2) / Real.sqrt 2 := by
      rw [Real.sqrt_div (by positivity)]; push_cast; ring_nf
    have hsdiv2 : Real.sqrt (((m + 1 : ℕ) : ℝ) / 2) =
        Real.sqrt ((m : ℝ) + 1) / Real.sqrt 2 := by
      rw [Real.sqrt_div (by positivity)]; push_cast; ring_nf
    rw [hsdiv1, hsdiv2]
    rw [hermiteComplexFun_def (m + 1), hermiteComplexFun_def (m + 1 + 1), hermiteComplexFun_def m]
    rw [complex_normFactor_succ (m + 1), complex_normFactor_succ m]
    have hN0 : (Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero m)
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsm1 : (Real.sqrt ((m : ℝ) + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m + 1)).ne'
    have hsm2 : (Real.sqrt ((m : ℝ) + 2) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m + 2)).ne'
    have hsq1 : (Real.sqrt ((m : ℝ) + 1) : ℂ) ^ 2 = (m : ℂ) + 1 := by
      exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)
    have hsq2' : (Real.sqrt (((m : ℝ) + 1) + 1) : ℂ) = (Real.sqrt ((m : ℝ) + 2) : ℂ) := by
      congr 2; ring
    push_cast
    rw [hsq2']
    field_simp
    linear_combination hrec - aeval (z * (Real.sqrt 2 : ℂ)) (hermite m) * hsq1

private lemma sqrt_two_mul_aeval_derivative_hermite_C (n : ℕ) (z : ℂ) :
    aeval (z * (Real.sqrt 2 : ℂ)) (derivative (hermite n)) * (Real.sqrt 2 : ℂ) *
        Complex.exp (-(z ^ 2 / 2)) /
        (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℂ) =
      (Real.sqrt (2 * (n : ℝ)) : ℂ) * hermiteComplexFun (n - 1) z := by
  rw [Polynomial.derivative_hermite, map_nsmul, nsmul_eq_mul]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [hermiteComplexFun_def, complex_normFactor_succ]
    have hN0 : (Real.sqrt ((m.factorial : ℝ) * Real.sqrt Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero m)
    have hsm1 : (Real.sqrt ((m : ℝ) + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m + 1)).ne'
    have hsq : (Real.sqrt ((m : ℝ) + 1) : ℂ) ^ 2 = (m : ℂ) + 1 := by
      exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)
    have hmul2 : Real.sqrt (2 * ((m : ℝ) + 1)) = Real.sqrt 2 * Real.sqrt ((m : ℝ) + 1) :=
      Real.sqrt_mul (by norm_num) _
    push_cast
    rw [hmul2]
    push_cast
    field_simp
    rw [hsq]
    ring

private lemma hasDerivAt_hermiteComplexFun (n : ℕ) (z : ℂ) :
    HasDerivAt (hermiteComplexFun n)
      ((Real.sqrt ((n : ℝ) / 2) : ℂ) * hermiteComplexFun (n - 1) z -
        (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) * hermiteComplexFun (n + 1) z) z := by
  have hP : HasDerivAt (fun w : ℂ ↦ aeval (w * (Real.sqrt 2 : ℂ)) (hermite n))
      (aeval (z * (Real.sqrt 2 : ℂ)) (derivative (hermite n)) * (Real.sqrt 2 : ℂ)) z := by
    have h := (Polynomial.hasDerivAt_aeval (hermite n) (z * (Real.sqrt 2 : ℂ))).comp z
      ((hasDerivAt_id z).mul_const (Real.sqrt 2 : ℂ))
    simpa only [Function.comp_def, one_mul, id_eq] using h
  have hE : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(w ^ 2 / 2)))
      (-z * Complex.exp (-(z ^ 2 / 2))) z := by
    have hz2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
      simpa using (hasDerivAt_pow 2 z).div_const 2
    simpa [mul_comm] using hz2.neg.cexp
  have key :
      (aeval (z * (Real.sqrt 2 : ℂ)) (derivative (hermite n)) * (Real.sqrt 2 : ℂ) *
            Complex.exp (-(z ^ 2 / 2)) +
          aeval (z * (Real.sqrt 2 : ℂ)) (hermite n) * (-z * Complex.exp (-(z ^ 2 / 2)))) /
          (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℂ) =
        (Real.sqrt ((n : ℝ) / 2) : ℂ) * hermiteComplexFun (n - 1) z -
          (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ) * hermiteComplexFun (n + 1) z := by
    have henv := sqrt_two_mul_aeval_derivative_hermite_C n z
    have hψ := hermiteComplexFun_def n z
    have h2 := two_mul_sqrt_half_C (n : ℝ)
    linear_combination henv + z * hψ - mul_hermiteComplexFun n z -
      hermiteComplexFun (n - 1) z * h2
  have hfun : hermiteComplexFun n = fun w ↦
      aeval (w * (Real.sqrt 2 : ℂ)) (hermite n) * Complex.exp (-(w ^ 2 / 2)) /
        (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℂ) :=
    funext (hermiteComplexFun_def n)
  rw [hfun]
  exact key ▸ (hP.mul hE).div_const (Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℂ)

/-- Smoothness of the analytically continued nonphysical Hermite function `x ↦ (-1)^k ψₖ(ix)`. -/
theorem contDiff_hermiteComplexFun_I_mul (k : ℕ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (-1 : ℂ) ^ k * hermiteComplexFun k (Complex.I * (x : ℂ))) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.I * (x : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦
      aeval (Complex.I * (x : ℂ) * (Real.sqrt 2 : ℂ)) (hermite k)) :=
    ((Polynomial.contDiff_aeval (hermite k) ∞).restrict_scalars ℝ).comp (h1.mul contDiff_const)
  have h3 : ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.exp (-((Complex.I * (x : ℂ)) ^ 2 / 2))) :=
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp (((h1.pow 2).div_const 2).neg)
  exact contDiff_const.mul ((h2.mul h3).div_const _)

/-- The nonphysical Hermite eigenfunction `ϕ_{-(k+1)}` as a smooth function in `SmoothMap ⊤ ℂ`,
defined by analytic continuation `ϕ_{-(k+1)}(x) = (-1)^k ψₖ(i x)`. Index `k = 0` is `ϕ_{-1}`. -/
def nonphysHermiteSmooth (k : ℕ) : SmoothMap (⊤ : Opens ℝ) ℂ :=
  SmoothMap.ofContDiff
    (fun x : ℝ ↦ (-1 : ℂ) ^ k * hermiteComplexFun k (Complex.I * (x : ℂ)))
    (contDiff_hermiteComplexFun_I_mul k)

theorem nonphysHermiteSmooth_def (k : ℕ) :
    nonphysHermiteSmooth k =
      SmoothMap.ofContDiff
        (fun x : ℝ ↦ (-1 : ℂ) ^ k * hermiteComplexFun k (Complex.I * (x : ℂ)))
        (contDiff_hermiteComplexFun_I_mul k) :=
  rfl

@[simp, grind =]
theorem nonphysHermiteSmooth_apply (k : ℕ) (x : (⊤ : Opens ℝ)) :
    nonphysHermiteSmooth k x = (-1 : ℂ) ^ k * hermiteComplexFun k (Complex.I * (x.1 : ℂ)) :=
  rfl

/-- Explicit formula for the highest nonphysical state `ϕ_{-1}(x) = π^{-1/4} exp(x² / 2)`. -/
theorem nonphysHermiteSmooth_zero_apply (x : (⊤ : Opens ℝ)) :
    nonphysHermiteSmooth 0 x =
      ((Real.exp (x.1 ^ 2 / 2) / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) := by
  rw [nonphysHermiteSmooth_apply, hermiteComplexFun_def]
  have harg : -((Complex.I * (x.1 : ℂ)) ^ 2 / 2) = ((x.1 ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(x.1 : ℂ) ^ 2 / 2) * Complex.I_sq
  simp only [pow_zero, one_mul, hermite_zero, map_one, harg, ← Complex.ofReal_exp,
    Nat.factorial_zero, Nat.cast_one]
  push_cast
  rfl

/-- Analytic continuation identity `ψₙ(i x) = (-1)^n ϕ_{-1-n}(x)` relating physical and
nonphysical Hermite eigenfunctions. -/
theorem hermiteComplex_I_mul (n : ℕ) (x : ℝ) :
    hermiteComplexFun n (Complex.I * (x : ℂ)) =
      (-1 : ℂ) ^ n * nonphysHermiteSmooth n ⟨x, Set.mem_univ x⟩ := by
  rw [nonphysHermiteSmooth_apply, ← mul_assoc, ← mul_pow]
  norm_num

private lemma deriv_nonphysHermiteSmooth_extend (k : ℕ) (x : ℝ) :
    deriv (nonphysHermiteSmooth k).extend x =
      (-1 : ℂ) ^ k * Complex.I *
        ((Real.sqrt ((k : ℝ) / 2) : ℂ) * hermiteComplexFun (k - 1) (Complex.I * (x : ℂ)) -
          (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ) *
            hermiteComplexFun (k + 1) (Complex.I * (x : ℂ))) := by
  have hext : (nonphysHermiteSmooth k).extend =
      fun t : ℝ ↦ (-1 : ℂ) ^ k * hermiteComplexFun k (Complex.I * (t : ℂ)) := by
    ext t; exact (nonphysHermiteSmooth k).extend_coe ⟨t, Set.mem_univ t⟩
  have hin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I x := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).const_mul Complex.I
  have hcomp := HasDerivAt.scomp x (hasDerivAt_hermiteComplexFun k (Complex.I * (x : ℂ))) hin
  have htot := hcomp.const_mul ((-1 : ℂ) ^ k)
  have htot' : HasDerivAt (fun t : ℝ ↦ (-1 : ℂ) ^ k * hermiteComplexFun k (Complex.I * (t : ℂ)))
      ((-1 : ℂ) ^ k * (Complex.I *
        ((Real.sqrt ((k : ℝ) / 2) : ℂ) * hermiteComplexFun (k - 1) (Complex.I * (x : ℂ)) -
          (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ) *
            hermiteComplexFun (k + 1) (Complex.I * (x : ℂ))))) x := by
    simpa only [Function.comp_def, smul_eq_mul] using htot
  rw [hext, htot'.deriv]
  ring

/-- Nonphysical annihilation ladder relation `a⁻ ϕ_{-k-1} = (i √(k+1)) • ϕ_{-k-2}`. -/
@[simp, grind =]
theorem annihSmoothCLM_nonphysHermiteSmooth (k : ℕ) :
    annihSmoothCLM ⊤ (nonphysHermiteSmooth k) =
      (Complex.I * (Real.sqrt ((k : ℝ) + 1) : ℂ)) • nonphysHermiteSmooth (k + 1) := by
  ext x
  rw [annihSmoothCLM_apply, smul_apply, deriv_nonphysHermiteSmooth_extend k x.1,
    nonphysHermiteSmooth_apply k x, nonphysHermiteSmooth_apply (k + 1) x, smul_eq_mul]
  have hm := mul_hermiteComplexFun k (Complex.I * (x.1 : ℂ))
  have ha : (Real.sqrt ((k : ℝ) / 2) : ℂ) * hermiteComplexFun (k - 1) (Complex.I * (x.1 : ℂ)) =
      Complex.I * (x.1 : ℂ) * hermiteComplexFun k (Complex.I * (x.1 : ℂ)) -
        (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ) *
          hermiteComplexFun (k + 1) (Complex.I * (x.1 : ℂ)) := by
    linear_combination -hm
  have hmul2 : (Real.sqrt (2 * ((k : ℝ) + 1)) : ℂ) =
      (Real.sqrt 2 : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) := by
    exact_mod_cast Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) ((k : ℝ) + 1)
  have hc := two_mul_sqrt_half_C ((k : ℝ) + 1)
  have hstep1 :
      (-1 : ℂ) ^ k * Complex.I *
            ((Real.sqrt ((k : ℝ) / 2) : ℂ) * hermiteComplexFun (k - 1) (Complex.I * (x.1 : ℂ)) -
              (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ) *
                hermiteComplexFun (k + 1) (Complex.I * (x.1 : ℂ))) +
          (x.1 : ℂ) * ((-1 : ℂ) ^ k * hermiteComplexFun k (Complex.I * (x.1 : ℂ))) =
        (-1 : ℂ) ^ (k + 1) * Complex.I *
          (2 * (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ)) *
            hermiteComplexFun (k + 1) (Complex.I * (x.1 : ℂ)) := by
    calc
      (-1 : ℂ) ^ k * Complex.I *
            ((Real.sqrt ((k : ℝ) / 2) : ℂ) * hermiteComplexFun (k - 1) (Complex.I * (x.1 : ℂ)) -
              (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ) *
                hermiteComplexFun (k + 1) (Complex.I * (x.1 : ℂ))) +
          (x.1 : ℂ) * ((-1 : ℂ) ^ k * hermiteComplexFun k (Complex.I * (x.1 : ℂ)))
          = (-1 : ℂ) ^ k * Complex.I *
              (Complex.I * (x.1 : ℂ) * hermiteComplexFun k (Complex.I * (x.1 : ℂ)) -
                2 * (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ) *
                  hermiteComplexFun (k + 1) (Complex.I * (x.1 : ℂ))) +
            (x.1 : ℂ) * ((-1 : ℂ) ^ k * hermiteComplexFun k (Complex.I * (x.1 : ℂ))) := by
              rw [ha]; ring
      _ = (-1 : ℂ) ^ k * (x.1 : ℂ) * hermiteComplexFun k (Complex.I * (x.1 : ℂ)) *
            (Complex.I ^ 2 + 1) +
          (-1 : ℂ) ^ (k + 1) * Complex.I *
            (2 * (Real.sqrt (((k : ℝ) + 1) / 2) : ℂ)) *
              hermiteComplexFun (k + 1) (Complex.I * (x.1 : ℂ)) := by
            rw [pow_succ']; ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hstep1, hc, hmul2]
  field_simp [hs2]

/-- Nonphysical creation ladder relation `a⁺ ϕ_{-k-1} = (i √k) • ϕ_{-k}`, vanishing at `k = 0`. -/
@[simp, grind =]
theorem creatSmoothCLM_nonphysHermiteSmooth (k : ℕ) :
    creatSmoothCLM ⊤ (nonphysHermiteSmooth k) =
      (Complex.I * (Real.sqrt (k : ℝ) : ℂ)) • nonphysHermiteSmooth (k - 1) := by
  ext x
  rw [creatSmoothCLM_apply, smul_apply, deriv_nonphysHermiteSmooth_extend k x.1,
    nonphysHermiteSmooth_apply k x, nonphysHermiteSmooth_apply (k - 1) x, smul_eq_mul]
  have hm := mul_hermiteComplexFun k (Complex.I * (x.1 : ℂ))
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  rcases k with _ | m
  · simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, Real.sqrt_zero, ofReal_zero, zero_mul,
      zero_sub, Nat.zero_sub, zero_add, mul_zero, add_zero] at hm ⊢
    have h0 :
        -(Complex.I * -((Real.sqrt (1 / 2) : ℂ) * hermiteComplexFun 1 (Complex.I * (x.1 : ℂ)))) +
            (x.1 : ℂ) * hermiteComplexFun 0 (Complex.I * (x.1 : ℂ)) = 0 := by
      calc
        -(Complex.I * -((Real.sqrt (1 / 2) : ℂ) * hermiteComplexFun 1 (Complex.I * (x.1 : ℂ)))) +
            (x.1 : ℂ) * hermiteComplexFun 0 (Complex.I * (x.1 : ℂ))
            = Complex.I * ((Real.sqrt (1 / 2) : ℂ) * hermiteComplexFun 1 (Complex.I * (x.1 : ℂ))) +
                (x.1 : ℂ) * hermiteComplexFun 0 (Complex.I * (x.1 : ℂ)) := by ring
        _ = Complex.I * (Complex.I * (x.1 : ℂ) * hermiteComplexFun 0 (Complex.I * (x.1 : ℂ))) +
              (x.1 : ℂ) * hermiteComplexFun 0 (Complex.I * (x.1 : ℂ)) := by rw [← hm]
        _ = (Complex.I ^ 2 + 1) * (x.1 : ℂ) * hermiteComplexFun 0 (Complex.I * (x.1 : ℂ)) := by
              ring
        _ = 0 := by rw [Complex.I_sq]; ring
    rw [h0, mul_zero]
  · have hmul2 : (Real.sqrt (2 * ((m : ℝ) + 1)) : ℂ) =
        (Real.sqrt 2 : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ) := by
      exact_mod_cast Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) ((m : ℝ) + 1)
    have hc := two_mul_sqrt_half_C ((m : ℝ) + 1)
    have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
    simp only [Nat.add_sub_cancel] at hm ⊢
    rw [hcast] at hm ⊢
    have hb :
        (Real.sqrt (((m : ℝ) + 1 + 1) / 2) : ℂ) *
            hermiteComplexFun (m + 1 + 1) (Complex.I * (x.1 : ℂ)) =
          Complex.I * (x.1 : ℂ) * hermiteComplexFun (m + 1) (Complex.I * (x.1 : ℂ)) -
            (Real.sqrt (((m : ℝ) + 1) / 2) : ℂ) *
              hermiteComplexFun m (Complex.I * (x.1 : ℂ)) := by
      linear_combination -hm
    have hstep1 :
        -((-1 : ℂ) ^ (m + 1) * Complex.I *
              ((Real.sqrt (((m : ℝ) + 1) / 2) : ℂ) *
                  hermiteComplexFun m (Complex.I * (x.1 : ℂ)) -
                (Real.sqrt (((m : ℝ) + 1 + 1) / 2) : ℂ) *
                  hermiteComplexFun (m + 1 + 1) (Complex.I * (x.1 : ℂ)))) +
            (x.1 : ℂ) * ((-1 : ℂ) ^ (m + 1) * hermiteComplexFun (m + 1) (Complex.I * (x.1 : ℂ))) =
          (-1 : ℂ) ^ m * Complex.I *
            (2 * (Real.sqrt (((m : ℝ) + 1) / 2) : ℂ)) *
              hermiteComplexFun m (Complex.I * (x.1 : ℂ)) := by
      calc
        -((-1 : ℂ) ^ (m + 1) * Complex.I *
              ((Real.sqrt (((m : ℝ) + 1) / 2) : ℂ) *
                  hermiteComplexFun m (Complex.I * (x.1 : ℂ)) -
                (Real.sqrt (((m : ℝ) + 1 + 1) / 2) : ℂ) *
                  hermiteComplexFun (m + 1 + 1) (Complex.I * (x.1 : ℂ)))) +
            (x.1 : ℂ) * ((-1 : ℂ) ^ (m + 1) * hermiteComplexFun (m + 1) (Complex.I * (x.1 : ℂ)))
            = (-1 : ℂ) ^ (m + 1) * (x.1 : ℂ) * hermiteComplexFun (m + 1) (Complex.I * (x.1 : ℂ)) *
                (Complex.I ^ 2 + 1) +
              (-1 : ℂ) ^ m * Complex.I * (2 * (Real.sqrt (((m : ℝ) + 1) / 2) : ℂ)) *
                hermiteComplexFun m (Complex.I * (x.1 : ℂ)) := by
              rw [hb, pow_succ']; ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hstep1, hc, hmul2]
    field_simp [hs2]

/-- The creation operator `a⁺` annihilates the highest nonphysical Hermite state `ϕ_{-1}`. -/
theorem creatSmoothCLM_nonphysHermiteSmooth_zero :
    creatSmoothCLM ⊤ (nonphysHermiteSmooth 0) = 0 := by
  simp

/-- Action of `a⁺` on nonphysical Hermite states: `a⁺ ϕ_{-(k+2)} = (i √(k + 1)) • ϕ_{-(k+1)}`. -/
theorem creatSmoothCLM_nonphysHermiteSmooth_succ (k : ℕ) :
    creatSmoothCLM ⊤ (nonphysHermiteSmooth (k + 1)) =
      (Complex.I * (Real.sqrt ((k : ℝ) + 1) : ℂ)) • nonphysHermiteSmooth k := by
  simp

/-- Number-operator eigenvalue equation `N ϕ_{-(k+1)} = -(k + 1) • ϕ_{-(k+1)}` on nonphysical
Hermite states. -/
@[simp, grind =]
theorem numberSmoothCLM_nonphysHermiteSmooth (k : ℕ) :
    numberSmoothCLM ⊤ (nonphysHermiteSmooth k) =
      -((k + 1 : ℕ) : ℂ) • nonphysHermiteSmooth k := by
  rw [numberSmoothCLM_def, ContinuousLinearMap.comp_apply, annihSmoothCLM_nonphysHermiteSmooth,
    map_smul, creatSmoothCLM_nonphysHermiteSmooth_succ, smul_smul]
  have hsq : (Real.sqrt ((k : ℝ) + 1) : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) =
      ((k + 1 : ℕ) : ℂ) := by
    exact_mod_cast (by
      rw [Real.mul_self_sqrt (by positivity)]
      push_cast; ring :
      Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ))
  have hi2 : (Complex.I * (Real.sqrt ((k : ℝ) + 1) : ℂ)) *
      (Complex.I * (Real.sqrt ((k : ℝ) + 1) : ℂ)) = -((k + 1 : ℕ) : ℂ) := by
    linear_combination ((Real.sqrt ((k : ℝ) + 1) : ℂ) ^ 2) * Complex.I_sq - hsq
  rw [hi2]

/-- Every nonphysical Hermite eigenfunction `ϕ_{-(k+1)}` is nonzero on `SmoothMap ⊤ ℂ`. -/
theorem nonphysHermiteSmooth_ne_zero (k : ℕ) : nonphysHermiteSmooth k ≠ 0 := by
  induction k with
  | zero =>
    intro h
    have h0 := congrArg (fun u : SmoothMap (⊤ : Opens ℝ) ℂ ↦ u ⟨0, Set.mem_univ 0⟩) h
    rw [nonphysHermiteSmooth_zero_apply, zero_apply] at h0
    dsimp only at h0
    have hexp : Real.exp ((0 : ℝ) ^ 2 / 2) / Real.sqrt (Real.sqrt Real.pi) ≠ 0 := by positivity
    exact hexp (by simpa using congrArg Complex.re h0)
  | succ k ih =>
    intro h
    have hc := creatSmoothCLM_nonphysHermiteSmooth_succ k
    rw [h, map_zero] at hc
    have hcoeff : Complex.I * ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero
        (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < k + 1)).ne')
    exact ih ((smul_eq_zero.mp hc.symm).resolve_left hcoeff)

/-- Linear independence of `{nonphysHermiteSmooth k}` in `SmoothMap ⊤ ℂ`. -/
theorem nonphysHermiteSmooth_linearIndependent : LinearIndependent ℂ nonphysHermiteSmooth := by
  have heig : ∀ k : ℕ, Module.End.HasEigenvector
      (numberSmoothCLM ⊤ : SmoothMap (⊤ : Opens ℝ) ℂ →ₗ[ℂ] _) (-((k + 1 : ℕ) : ℂ))
      (nonphysHermiteSmooth k) := fun k ↦
    ⟨Module.End.mem_eigenspace_iff.mpr (numberSmoothCLM_nonphysHermiteSmooth k),
      nonphysHermiteSmooth_ne_zero k⟩
  have hinj : Function.Injective (fun k : ℕ ↦ (-((k + 1 : ℕ) : ℂ))) := by
    intro a b hab
    exact Nat.succ_inj.mp (Nat.cast_injective (neg_inj.mp hab))
  exact Module.End.eigenvectors_linearIndependent' _ _ hinj nonphysHermiteSmooth heig

/-- Exact `ker(a⁺) = ℂ · ϕ_{-1}` on `SmoothMap ⊤ ℂ`. -/
theorem eq_smul_nonphysHermiteSmooth_zero_of_creatSmooth_eq_zero
    {f : SmoothMap (⊤ : Opens ℝ) ℂ} (hf : creatSmoothCLM ⊤ f = 0) :
    ∃ c : ℂ, f = c • nonphysHermiteSmooth 0 := by
  have hderiv : ∀ x : ℝ, deriv f.extend x + ((-1 : ℝ) : ℂ) * (x : ℂ) * f.extend x = 0 := by
    intro x
    have h0 := congrArg (fun u : SmoothMap (⊤ : Opens ℝ) ℂ ↦ u ⟨x, Set.mem_univ x⟩) hf
    rw [creatSmoothCLM_apply, zero_apply] at h0
    have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne')
    have h1 := (mul_eq_zero.mp h0).resolve_left hs2
    change -deriv f.extend x + (x : ℂ) * f ⟨x, Set.mem_univ x⟩ = 0 at h1
    rw [← f.extend_coe ⟨x, Set.mem_univ x⟩] at h1
    push_cast
    linear_combination -h1
  have hform := eq_const_mul_exp_of_deriv_add_const_mul (-1) hderiv
  let N0 : ℝ := Real.sqrt (Real.sqrt Real.pi)
  have hN0 : (N0 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  refine ⟨f.extend 0 * (N0 : ℂ), ?_⟩
  ext x
  rw [smul_apply, nonphysHermiteSmooth_zero_apply]
  have hx := hform x.1
  rw [f.extend_coe] at hx
  rw [hx]
  have hexp : Complex.exp (-((-1 : ℝ) : ℂ) * ((x.1 : ℂ) ^ 2 / 2)) =
      ((Real.exp (x.1 ^ 2 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp, smul_eq_mul]
  push_cast [N0]
  field_simp [hN0]

/-- `a⁺` is injective on `𝓢(ℝ, ℂ)` because `ϕ_{-1}` has Gaussian growth and is not in `𝓢`. -/
theorem creatSchwartzCLM_injective : Function.Injective creatSchwartzCLM := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hsm : creatSmoothCLM ⊤ (SchwartzMap.toSmoothMapTopCLM ℂ f) = 0 := by
    rw [← toSmoothMapTopCLM_creatSchwartzCLM, hf, map_zero]
  obtain ⟨c, hc⟩ := eq_smul_nonphysHermiteSmooth_zero_of_creatSmooth_eq_zero hsm
  have hc0 : c = 0 := by
    by_contra hne
    have hbd : ∀ x : ℝ, ‖f x‖ ≤ SchwartzMap.seminorm ℂ 0 0 f := fun x ↦
      SchwartzMap.norm_le_seminorm ℂ f x
    have hgrow : ∃ x : ℝ, SchwartzMap.seminorm ℂ 0 0 f < ‖c‖ *
        (Real.exp (x ^ 2 / 2) / Real.sqrt (Real.sqrt Real.pi)) := by
      let M : ℝ := (SchwartzMap.seminorm ℂ 0 0 f * Real.sqrt (Real.sqrt Real.pi) / ‖c‖) + 1
      obtain ⟨N, hN⟩ := exists_nat_gt M
      refine ⟨Real.sqrt (2 * Real.log (max (N : ℝ) 1 + 1)), ?_⟩
      have harg_pos : 0 ≤ Real.log (max (N : ℝ) 1 + 1) :=
        Real.log_nonneg (by have : (1 : ℝ) ≤ max (N : ℝ) 1 := le_max_right _ _; linarith)
      have hsq : (Real.sqrt (2 * Real.log (max (N : ℝ) 1 + 1))) ^ 2 / 2 =
          Real.log (max (N : ℝ) 1 + 1) := by
        rw [Real.sq_sqrt (by positivity)]; ring
      rw [hsq, Real.exp_log (by positivity)]
      have h1 : (N : ℝ) < max (N : ℝ) 1 + 1 := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
      have h2 : M < max (N : ℝ) 1 + 1 := lt_trans hN h1
      have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hne
      have hpi : 0 < Real.sqrt (Real.sqrt Real.pi) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
      calc
        SchwartzMap.seminorm ℂ 0 0 f < ‖c‖ * M / Real.sqrt (Real.sqrt Real.pi) := by
          dsimp [M]
          field_simp [hcnorm.ne', hpi.ne']
          nlinarith [hpi]
        _ < ‖c‖ * (max (N : ℝ) 1 + 1) / Real.sqrt (Real.sqrt Real.pi) := by gcongr
        _ = ‖c‖ * ((max (N : ℝ) 1 + 1) / Real.sqrt (Real.sqrt Real.pi)) := by ring
    obtain ⟨x, hx⟩ := hgrow
    have heval := congrArg (fun u : SmoothMap (⊤ : Opens ℝ) ℂ ↦ u ⟨x, Set.mem_univ x⟩) hc
    rw [SchwartzMap.toSmoothMapTopCLM_apply, smul_apply, nonphysHermiteSmooth_zero_apply,
      smul_eq_mul] at heval
    have hnorm : ‖f x‖ = ‖c‖ * (Real.exp (x ^ 2 / 2) / Real.sqrt (Real.sqrt Real.pi)) := by
      rw [heval, norm_mul]
      congr 1
      have hpos : 0 ≤ Real.exp (x ^ 2 / 2) / Real.sqrt (Real.sqrt Real.pi) := by positivity
      simpa using Complex.norm_of_nonneg hpos
    linarith [hbd x]
  rw [hc0, zero_smul] at hc
  exact SchwartzMap.toSmoothMapTopCLM_injective ℂ (by simpa using hc)

/-- Exact kernel characterization `(a⁺)^k f = 0 ↔ f ∈ span {ϕ_{-1}, ..., ϕ_{-k}}`
on `SmoothMap ⊤ ℂ`. -/
theorem mem_ker_pow_creatSmoothCLM_iff (k : ℕ) (f : SmoothMap (⊤ : Opens ℝ) ℂ) :
    (creatSmoothCLM ⊤ ^ k) f = 0 ↔
      f ∈ Submodule.span ℂ (Set.range fun i : Fin k ↦ nonphysHermiteSmooth i) := by
  rw [clm_pow_apply]
  exact ker_pow_ladder_iff (creatSmoothCLM ⊤).toLinearMap nonphysHermiteSmooth
    (fun m ↦ Complex.I * ((Real.sqrt ((m : ℝ) + 1) : ℝ) : ℂ))
    creatSmoothCLM_nonphysHermiteSmooth_zero
    creatSmoothCLM_nonphysHermiteSmooth_succ
    (fun m ↦ mul_ne_zero Complex.I_ne_zero
      (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m + 1)).ne'))
    (fun _ h ↦ eq_smul_nonphysHermiteSmooth_zero_of_creatSmooth_eq_zero h)
    k f

/-- Exact kernel dimension `dim ker((a⁺)^k) = k` on `SmoothMap ⊤ ℂ`. -/
theorem finrank_ker_pow_creatSmoothCLM (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (creatSmoothCLM ⊤ ^ k).toLinearMap) = k := by
  have hker : LinearMap.ker (creatSmoothCLM ⊤ ^ k).toLinearMap =
      Submodule.span ℂ (Set.range fun i : Fin k ↦ nonphysHermiteSmooth i.1) := by
    ext f; exact mem_ker_pow_creatSmoothCLM_iff k f
  have hli : LinearIndependent ℂ (fun i : Fin k ↦ nonphysHermiteSmooth i.1) :=
    nonphysHermiteSmooth_linearIndependent.comp _ Fin.val_injective
  rw [hker, finrank_span_eq_card hli, Fintype.card_fin]

/-- Counterexample to the prefactor `i^n` in the Hermite analytic continuation: under either
square-root branch `s^2 = -1` in `a⁻ ϕ_{-1} = s • ϕ_{-2}`, the relation `ψ₁(i · 1) = i^1 ϕ_{-2}(1)`
fails, whereas the true factor is `(-1)^n` (`hermiteComplex_I_mul`). -/
theorem erratum_line318_analytic_continuation (s : ℂ) (hs : s ^ 2 = -1)
    (φ₂ : SmoothMap (⊤ : Opens ℝ) ℂ)
    (hstep : annihSmoothCLM ⊤ (nonphysHermiteSmooth 0) = s • φ₂) :
    hermiteComplexFun 1 (Complex.I * (1 : ℝ)) ≠
      Complex.I ^ 1 * φ₂ ⟨1, Set.mem_univ 1⟩ := by
  have hcomp := congrArg (fun u : SmoothMap (⊤ : Opens ℝ) ℂ ↦ u ⟨1, Set.mem_univ 1⟩) hstep
  have h1 := congrArg (fun u : SmoothMap (⊤ : Opens ℝ) ℂ ↦ u ⟨1, Set.mem_univ 1⟩)
    (annihSmoothCLM_nonphysHermiteSmooth 0)
  rw [h1, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, mul_one] at hcomp
  rw [hermiteComplex_I_mul, pow_one, pow_one]
  intro heq
  have hφ : nonphysHermiteSmooth 1 ⟨1, Set.mem_univ 1⟩ ≠ 0 := by
    rw [nonphysHermiteSmooth_apply, hermiteComplexFun_def, pow_one]
    simp only [Complex.ofReal_one]
    have hnz1 : (-1 : ℂ) ≠ 0 := by norm_num
    have hnz2 : aeval (Complex.I * (1 : ℂ) * (Real.sqrt 2 : ℂ)) (hermite 1) ≠ 0 := by
      simp only [hermite_one, aeval_X, mul_one, ne_eq, mul_eq_zero, Complex.I_ne_zero, false_or]
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hnz3 : Complex.exp (-((Complex.I * (1 : ℂ)) ^ 2 / 2)) ≠ 0 := Complex.exp_ne_zero _
    have hnz4 : (Real.sqrt ((Nat.factorial 1 : ℝ) * Real.sqrt Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero 1)
    exact mul_ne_zero hnz1 (div_ne_zero (mul_ne_zero hnz2 hnz3) hnz4)
  have hmul : s * (Complex.I * φ₂ ⟨1, Set.mem_univ 1⟩) =
      Complex.I * (Complex.I * nonphysHermiteSmooth 1 ⟨1, Set.mem_univ 1⟩) := by
    calc
      s * (Complex.I * φ₂ ⟨1, Set.mem_univ 1⟩)
          = Complex.I * (s * φ₂ ⟨1, Set.mem_univ 1⟩) := by ring
      _ = Complex.I * (Complex.I * nonphysHermiteSmooth 1 ⟨1, Set.mem_univ 1⟩) := by
          rw [← hcomp]
  rw [← heq] at hmul
  rw [show Complex.I * (Complex.I * nonphysHermiteSmooth 1 ⟨1, Set.mem_univ 1⟩) =
      -(nonphysHermiteSmooth 1 ⟨1, Set.mem_univ 1⟩) by
    rw [← mul_assoc, Complex.I_mul_I]; ring] at hmul
  have hcoeff : -s + 1 = 0 := by
    have h12 : (-s + 1) * nonphysHermiteSmooth 1 ⟨1, Set.mem_univ 1⟩ = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp h12).resolve_right hφ
  have hs1 : s = 1 := by linear_combination -hcoeff
  rw [hs1, one_pow] at hs
  norm_num at hs

end NonphysicalHermite

end Papers.arxiv_2504_19943
