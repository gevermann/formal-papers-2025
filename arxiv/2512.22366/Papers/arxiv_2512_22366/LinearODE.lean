module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz El Ghazouani, Fouad Ibrahim Abdou
   Amir, Khoulane Mohamed, M'hamed Elomari, "Time Reparametrization, Not Fractional Calculus: A
   Reassessment of the Conformable Derivative", arXiv:2512.22366,
   https://arxiv.org/abs/2512.22366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22366.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Conformable Ordinary Differential Equations (`arXiv:2512.22366v1`, Section 4.1)

Formalizes Section 4.1 of El Ghazouani, Amir, Mohamed, and Elomari (`arXiv:2512.22366v1`) under
standard Lean axioms:

- **Proposition 1 (`proposition1_linear_ode_iff`)**: Reduction of the $n$-th order linear
  conformable ordinary differential equation
  $D_\psi^{n\alpha} y(t) = \sum_{k=0}^{n-1} a_k(t) D_\psi^{k\alpha} y(t)$ on $(0, \infty)$ under
  $y = x \circ \phi_\alpha$ to the classical $n$-th order linear ODE
  $x^{(n)}(\tau) = \sum_{k=0}^{n-1} a_k(\phi_\alpha^{-1}(\tau)) x^{(k)}(\tau)$ on $(0, \infty)$,
  via the exact iterated chain identity
  $D_\psi^{p\alpha}(x \circ \phi_\alpha)(t) = x^{(p)}(\phi_\alpha(t))$
  (`iteratedWeightedConformableDeriv_comp_φ`).
- **Erratum counterexample (`proposition1_erratum_counterexample`)**: Refutes the extra weight
  factor $\psi_\alpha(\phi_\alpha^{-1}(\tau))^{k-n}$ stated in the preprint's Proposition 1 for
  $n = 1$, $\alpha = 1/2$, $a_0(t) = 2$, $y(t) = e^{4\sqrt{t}}$, $x(\tau) = e^{2\tau}$ at
  $\tau = 4$.
- **Example 3 (`example3_classical_sol`, `example3_conformable_sol`,
  `example3_uniqueness_characterization`)**: Explicit solution and complete $C^2$ uniqueness
  characterization for $D_\psi^{2\alpha} y(t) - 3 D_\psi^\alpha y(t) + 2 y(t) = 0$ with
  $\psi_\alpha(t) = t^{1-\alpha}$ ($\alpha > 0$).

## Main declarations

- `IsConformableLinearODESol`, `IsClassicalLinearODESol`: $n$-th order linear conformable and
  classical ODE solution predicates on $(0, \infty)$.
- `iteratedWeightedConformableDeriv_comp_φ`, `proposition1_linear_ode_iff`: iterated chain rule
  and linear ODE equivalence.
- `proposition1_erratum_counterexample`: refutation of the $\psi_\alpha^{k-n}$ coefficient factor.
- `example3_classical_sol`, `example3_conformable_sol`, `example3_classical_uniqueness`,
  `example3_uniqueness_characterization`: explicit solution and $C^2$ classification for Example 3.

## Source correspondence

`Critical.tex` (`arXiv:2512.22366v1`, Section 4.1):
- Proposition 1 (lines 257–293): `IsConformableLinearODESol`,
  `IsClassicalLinearODESol`, `iteratedWeightedConformableDeriv_comp_φ`,
  `proposition1_linear_ode_iff`, `proposition1_erratum_counterexample`.
- Example (lines 295–313): `example3_classical_sol`,
  `example3_conformable_sol`, `example3_classical_uniqueness`,
  `example3_uniqueness_characterization`.

## Formalization Notes

Proposition 1 (`Critical.tex`, lines 267–290) writes $\widetilde{a}_k(\tau) =
a_k(\phi_\alpha^{-1}(\tau)) \psi_\alpha(\phi_\alpha^{-1}(\tau))^{k-n}$ because line 275 inserts a
spurious $\psi_\alpha(t)^p$ factor in $D_\psi^{p\alpha}(x \circ \phi_\alpha)(t)$. The exact chain
identity has exponent $0$, proved in `iteratedWeightedConformableDeriv_comp_φ` and witnessed by
`proposition1_erratum_counterexample`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2512_22366

open FractionalCalculus Set
open scoped Topology

public section

section Proposition1

/-- Predicate asserting that `y : ℝ → ℝ` solves the $n$-th order linear conformable ODE
$D_\psi^{n\alpha} y(t) = \sum_{k=0}^{n-1} a_k(t) D_\psi^{k\alpha} y(t)$ on $(0, \infty)$ with
respect to time-reparametrization `R`. -/
def IsConformableLinearODESol (R : TimeReparam) (n : ℕ) (a : Fin n → ℝ → ℝ)
    (y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    iteratedWeightedConformableDeriv R.ψ n y t =
      ∑ k : Fin n, a k t * iteratedWeightedConformableDeriv R.ψ k y t

/-- Definitional unfolding of `IsConformableLinearODESol`. -/
theorem isConformableLinearODESol_def (R : TimeReparam) (n : ℕ) (a : Fin n → ℝ → ℝ) :
    IsConformableLinearODESol R n a = fun y ↦
      ∀ t : ℝ, 0 < t →
        iteratedWeightedConformableDeriv R.ψ n y t =
          ∑ k : Fin n, a k t * iteratedWeightedConformableDeriv R.ψ k y t := by
  rfl

/-- Characterization of `IsConformableLinearODESol`. -/
@[simp]
theorem isConformableLinearODESol_iff (R : TimeReparam) (n : ℕ) (a : Fin n → ℝ → ℝ)
    (y : ℝ → ℝ) :
    IsConformableLinearODESol R n a y ↔
      ∀ t : ℝ, 0 < t →
        iteratedWeightedConformableDeriv R.ψ n y t =
          ∑ k : Fin n, a k t * iteratedWeightedConformableDeriv R.ψ k y t := by
  rfl

/-- Predicate asserting that `x : ℝ → ℝ` solves the classical $n$-th order linear ODE
$x^{(n)}(\tau) = \sum_{k=0}^{n-1} b_k(\tau) x^{(k)}(\tau)$ on $(0, \infty)$. -/
def IsClassicalLinearODESol (n : ℕ) (b : Fin n → ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → iteratedDeriv n x τ = ∑ k : Fin n, b k τ * iteratedDeriv k x τ

/-- Definitional unfolding of `IsClassicalLinearODESol`. -/
theorem isClassicalLinearODESol_def (n : ℕ) (b : Fin n → ℝ → ℝ) :
    IsClassicalLinearODESol n b = fun x ↦
      ∀ τ : ℝ, 0 < τ → iteratedDeriv n x τ = ∑ k : Fin n, b k τ * iteratedDeriv k x τ := by
  rfl

/-- Characterization of `IsClassicalLinearODESol`. -/
@[simp]
theorem isClassicalLinearODESol_iff (n : ℕ) (b : Fin n → ℝ → ℝ) (x : ℝ → ℝ) :
    IsClassicalLinearODESol n b x ↔
      ∀ τ : ℝ, 0 < τ → iteratedDeriv n x τ = ∑ k : Fin n, b k τ * iteratedDeriv k x τ := by
  rfl

private lemma eventuallyEq_iteratedDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {τ : ℝ} (hfg : f =ᶠ[𝓝 τ] g) (p : ℕ) :
    iteratedDeriv p f τ = iteratedDeriv p g τ := by
  induction p generalizing τ with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hfg.eq_of_nhds
  | succ p ih =>
    simp only [iteratedDeriv_succ]
    have hderiv : iteratedDeriv p f =ᶠ[𝓝 τ] iteratedDeriv p g := by
      filter_upwards [hfg.eventually_nhds] with s hs
      exact ih hs
    exact hderiv.deriv_eq

/-- Exact higher-order conformable chain identity under smooth time reparametrization: for every
`p : ℕ` and `t > 0`,
`iteratedWeightedConformableDeriv R.ψ p (x ∘ R.φ) t = iteratedDeriv p x (R.φ t)`
with weight exponent `0`. -/
theorem iteratedWeightedConformableDeriv_comp_φ (R : TimeReparam)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) R.φInv (Ioi 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (x : ℝ → E) {t : ℝ} (ht : 0 < t) :
    iteratedWeightedConformableDeriv R.ψ p (x ∘ R.φ) t = iteratedDeriv p x (R.φ t) := by
  rw [R.iteratedWeightedConformableDeriv_eq_iteratedDeriv_comp_inv hsmooth p (x ∘ R.φ) ht]
  have hev : ((x ∘ R.φ) ∘ R.φInv) =ᶠ[𝓝 (R.φ t)] x := by
    filter_upwards [isOpen_Ioi.mem_nhds (R.φ_pos ht)] with τ hτ
    simp only [Function.comp_apply, R.φ_φInv hτ]
  exact eventuallyEq_iteratedDeriv_eq hev p

/-- Under smooth time reparametrization `y = x ∘ R.φ`, `y` solves the $n$-th order conformable
linear ODE with coefficients `a k t` on `(0, ∞)` if and only if `x` solves the classical $n$-th
order linear ODE with pulled-back coefficients `b k τ = a k (R.φInv τ)` on `(0, ∞)` (exponent `0`,
without the factor `ψ(φ⁻¹(τ))^(k - n)`). -/
theorem proposition1_linear_ode_iff (R : TimeReparam)
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) R.φInv (Ioi 0))
    (n : ℕ) (a : Fin n → ℝ → ℝ) (x : ℝ → ℝ) :
    IsConformableLinearODESol R n a (x ∘ R.φ) ↔
      IsClassicalLinearODESol n (fun k τ ↦ a k (R.φInv τ)) x := by
  rw [isConformableLinearODESol_iff, isClassicalLinearODESol_iff]
  constructor
  · intro hy τ hτ
    have ht : 0 < R.φInv τ := R.φInv_pos hτ
    have hτ' : R.φ (R.φInv τ) = τ := R.φ_φInv hτ
    have hode := hy (R.φInv τ) ht
    rw [iteratedWeightedConformableDeriv_comp_φ R hsmooth n x ht, hτ'] at hode
    refine hode.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [iteratedWeightedConformableDeriv_comp_φ R hsmooth k x ht, hτ']
  · intro hx t ht
    have hτ : 0 < R.φ t := R.φ_pos ht
    have ht' : R.φInv (R.φ t) = t := R.φInv_φ ht
    have hode := hx (R.φ t) hτ
    rw [← iteratedWeightedConformableDeriv_comp_φ R hsmooth n x ht] at hode
    refine hode.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [ht', iteratedWeightedConformableDeriv_comp_φ R hsmooth k x ht]

private noncomputable def counterexampleSol (t : ℝ) : ℝ :=
  Real.exp (4 * Real.sqrt t)

private noncomputable def counterexampleClassicalSol (τ : ℝ) : ℝ :=
  Real.exp (2 * τ)

private lemma counterexampleSol_eq_comp :
    let hα : (0 : ℝ) < 1 / 2 := by norm_num
    ∀ {t : ℝ}, 0 < t →
      counterexampleSol t = (counterexampleClassicalSol ∘ (khalilTimeReparam hα).φ) t := by
  intro hα t ht
  simp only [counterexampleSol, counterexampleClassicalSol, Function.comp_apply,
    khalilTimeReparam_φ, Real.sqrt_eq_rpow]
  congr 1
  field_simp
  norm_num

private lemma counterexampleClassicalSol_hasDerivAt (τ : ℝ) :
    HasDerivAt counterexampleClassicalSol (2 * Real.exp (2 * τ)) τ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
  have hexp := hlin.exp
  rw [mul_comm (Real.exp (2 * τ)) 2] at hexp
  exact hexp

private lemma counterexampleClassicalSol_solves :
    let hα : (0 : ℝ) < 1 / 2 := by norm_num
    let R := khalilTimeReparam hα
    let a : Fin 1 → ℝ → ℝ := fun _ _ ↦ 2
    IsClassicalLinearODESol 1 (fun k τ ↦ a k (R.φInv τ)) counterexampleClassicalSol := by
  intro hα R a τ _
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, iteratedDeriv_one, a]
  rw [(counterexampleClassicalSol_hasDerivAt τ).deriv]
  rfl

private lemma counterexampleSol_solves :
    let hα : (0 : ℝ) < 1 / 2 := by norm_num
    let R := khalilTimeReparam hα
    let a : Fin 1 → ℝ → ℝ := fun _ _ ↦ 2
    IsConformableLinearODESol R 1 a counterexampleSol := by
  intro hα R a t ht
  have hsmooth := contDiffOn_khalilTimeReparam_φInv hα
  have hev : counterexampleSol =ᶠ[𝓝 t] counterexampleClassicalSol ∘ R.φ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact counterexampleSol_eq_comp hs
  have h1 : iteratedWeightedConformableDeriv R.ψ 1 counterexampleSol t =
      iteratedWeightedConformableDeriv R.ψ 1 (counterexampleClassicalSol ∘ R.φ) t := by
    simp only [iteratedWeightedConformableDeriv_one, weightedConformableDeriv_eq_smul_deriv,
      hev.deriv_eq]
  have h0 : iteratedWeightedConformableDeriv R.ψ 0 counterexampleSol t =
      iteratedWeightedConformableDeriv R.ψ 0 (counterexampleClassicalSol ∘ R.φ) t := by
    simp only [iteratedWeightedConformableDeriv_zero]
    exact counterexampleSol_eq_comp ht
  have hcl := (proposition1_linear_ode_iff R hsmooth 1 a counterexampleClassicalSol).mpr
    counterexampleClassicalSol_solves t ht
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero] at hcl ⊢
  rw [h1, h0]
  exact hcl

/-- Erratum counterexample for the linear ODE coefficient formula: for `n = 1`, `α = 1/2`
(`R = khalilTimeReparam`), `a₀(t) = 2`, `y(t) = exp(4 * √t)`, and `x(τ) = exp(2 * τ)`:
1. `y` solves the conformable ODE `D_ψ^(1/2) y(t) = 2 * y(t)` for all `t > 0`.
2. `x` solves the true classical ODE `x'(τ) = 2 * x(τ)` for all `τ > 0`.
3. `x` fails the formula `x'(τ) = a₀(φ⁻¹(τ)) * ψ(φ⁻¹(τ))^(0 - 1) * x(τ)` at `τ = 4`. -/
theorem proposition1_erratum_counterexample :
    let hα : (0 : ℝ) < 1 / 2 := by norm_num
    let R := khalilTimeReparam hα
    let a : Fin 1 → ℝ → ℝ := fun _ _ ↦ 2
    let y : ℝ → ℝ := fun t ↦ Real.exp (4 * Real.sqrt t)
    let x : ℝ → ℝ := fun τ ↦ Real.exp (2 * τ)
    IsConformableLinearODESol R 1 a y ∧
      IsClassicalLinearODESol 1 (fun k τ ↦ a k (R.φInv τ)) x ∧
      ¬ IsClassicalLinearODESol 1
        (fun k τ ↦ a k (R.φInv τ) * R.ψ (R.φInv τ) ^ ((k : ℝ) - 1)) x := by
  refine ⟨counterexampleSol_solves, counterexampleClassicalSol_solves, ?_⟩
  intro hbad
  have h4 := hbad 4 (by norm_num)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, iteratedDeriv_one,
    iteratedDeriv_zero, Fin.val_zero, CharP.cast_eq_zero, zero_sub] at h4
  have hderiv : deriv counterexampleClassicalSol 4 = 2 * Real.exp (2 * 4) :=
    (counterexampleClassicalSol_hasDerivAt 4).deriv
  have hφInv4 : (khalilTimeReparam (by norm_num : (0 : ℝ) < 1 / 2)).φInv 4 = 4 := by
    simp only [khalilTimeReparam_φInv]
    have h1 : (1 / 2 : ℝ) * 4 = 2 := by norm_num
    have h2 : (1 / 2 : ℝ)⁻¹ = (2 : ℝ) := by norm_num
    rw [h1, h2]
    norm_num
  have hψ4 : (khalilTimeReparam (by norm_num : (0 : ℝ) < 1 / 2)).ψ 4 = 2 := by
    simp only [khalilTimeReparam_ψ]
    have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    have h4sq : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h1, ← Real.sqrt_eq_rpow, h4sq, Real.sqrt_sq (by norm_num)]
  change deriv counterexampleClassicalSol 4 = _ at h4
  rw [hderiv, hφInv4, hψ4] at h4
  norm_num at h4

end Proposition1

section Example3

private noncomputable def ex3ClassicalAnsatz (C₁ C₂ τ : ℝ) : ℝ :=
  C₁ * Real.exp τ + C₂ * Real.exp (2 * τ)

private lemma ex3ClassicalAnsatz_hasDerivAt (C₁ C₂ τ : ℝ) :
    HasDerivAt (ex3ClassicalAnsatz C₁ C₂)
      (C₁ * Real.exp τ + 2 * C₂ * Real.exp (2 * τ)) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ C₁ * Real.exp s) (C₁ * Real.exp τ) τ :=
    (Real.hasDerivAt_exp τ).const_mul C₁
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ C₂ * Real.exp (2 * s)) (2 * C₂ * Real.exp (2 * τ)) τ := by
    have h2' := (hlin.exp).const_mul C₂
    convert h2' using 1
    ring
  exact h1.add h2

private lemma ex3ClassicalAnsatz_deriv (C₁ C₂ : ℝ) :
    deriv (ex3ClassicalAnsatz C₁ C₂) =
      fun τ ↦ C₁ * Real.exp τ + 2 * C₂ * Real.exp (2 * τ) :=
  funext fun τ ↦ (ex3ClassicalAnsatz_hasDerivAt C₁ C₂ τ).deriv

private lemma ex3ClassicalAnsatz_hasDerivAt_second (C₁ C₂ τ : ℝ) :
    HasDerivAt (deriv (ex3ClassicalAnsatz C₁ C₂))
      (C₁ * Real.exp τ + 4 * C₂ * Real.exp (2 * τ)) τ := by
  rw [ex3ClassicalAnsatz_deriv]
  have h1 : HasDerivAt (fun s : ℝ ↦ C₁ * Real.exp s) (C₁ * Real.exp τ) τ :=
    (Real.hasDerivAt_exp τ).const_mul C₁
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * C₂ * Real.exp (2 * s))
      (4 * C₂ * Real.exp (2 * τ)) τ := by
    have h2' := (hlin.exp).const_mul (2 * C₂)
    convert h2' using 1
    ring
  exact h1.add h2

/-- For any constants `C₁ C₂ : ℝ`, the function `x(τ) = C₁ * Real.exp τ + C₂ * Real.exp (2 * τ)`
solves the classical second-order constant-coefficient ODE
`x''(τ) - 3 * x'(τ) + 2 * x(τ) = 0` for all `τ : ℝ`. -/
theorem example3_classical_sol (C₁ C₂ : ℝ) (τ : ℝ) :
    let x : ℝ → ℝ := fun s ↦ C₁ * Real.exp s + C₂ * Real.exp (2 * s)
    iteratedDeriv 2 x τ - 3 * deriv x τ + 2 * x τ = 0 := by
  dsimp only
  change iteratedDeriv 2 (ex3ClassicalAnsatz C₁ C₂) τ -
    3 * deriv (ex3ClassicalAnsatz C₁ C₂) τ + 2 * ex3ClassicalAnsatz C₁ C₂ τ = 0
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (ex3ClassicalAnsatz_hasDerivAt_second C₁ C₂ τ).deriv,
    (ex3ClassicalAnsatz_hasDerivAt C₁ C₂ τ).deriv]
  simp only [ex3ClassicalAnsatz]
  ring

/-- For `α > 0` and any constants `C₁ C₂ : ℝ`, the function
`y(t) = C₁ * Real.exp (t ^ α / α) + C₂ * Real.exp (2 * (t ^ α / α))` solves
`D_ψ^(2α) y(t) - 3 * D_ψ^α y(t) + 2 * y(t) = 0` with `ψ_α(t) = t ^ (1 - α)` for all `t > 0`. -/
theorem example3_conformable_sol {α : ℝ} (hα : 0 < α) (C₁ C₂ : ℝ) {t : ℝ} (ht : 0 < t) :
    let y : ℝ → ℝ := fun s ↦ C₁ * Real.exp (s ^ α / α) + C₂ * Real.exp (2 * (s ^ α / α))
    iteratedConformableDeriv 2 α y t - 3 * conformableDeriv α y t + 2 * y t = 0 := by
  dsimp only
  let R := khalilTimeReparam hα
  let x : ℝ → ℝ := fun s ↦ C₁ * Real.exp s + C₂ * Real.exp (2 * s)
  have hsmooth := contDiffOn_khalilTimeReparam_φInv hα
  have hψ : (fun s : ℝ ↦ s ^ (1 - α)) = R.ψ := by
    ext s
    exact (khalilTimeReparam_ψ hα s).symm
  have hy_eq : (fun s ↦ C₁ * Real.exp (s ^ α / α) + C₂ * Real.exp (2 * (s ^ α / α))) = x ∘ R.φ := by
    ext s
    simp [x, R, khalilTimeReparam_φ]
  rw [hy_eq]
  have h2 : iteratedConformableDeriv 2 α (x ∘ R.φ) t = iteratedDeriv 2 x (R.φ t) := by
    rw [← iteratedWeightedConformableDeriv_khalil_eq, hψ]
    exact iteratedWeightedConformableDeriv_comp_φ R hsmooth 2 x ht
  have h1 : conformableDeriv α (x ∘ R.φ) t = deriv x (R.φ t) := by
    rw [← weightedConformableDeriv_khalil_eq, hψ,
      ← iteratedWeightedConformableDeriv_one R.ψ]
    simpa [iteratedDeriv_one] using iteratedWeightedConformableDeriv_comp_φ R hsmooth 1 x ht
  rw [h2, h1]
  have hcl := example3_classical_sol C₁ C₂ (R.φ t)
  dsimp only at hcl
  simpa [x, R, khalilTimeReparam_φ] using hcl

private lemma contDiffOn_two_deriv_facts {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x (Ioi 0))
    {τ : ℝ} (hτ : 0 < τ) :
    DifferentiableAt ℝ x τ ∧ DifferentiableAt ℝ (deriv x) τ := by
  have hcat : ContDiffAt ℝ 2 x τ := hx.contDiffAt (isOpen_Ioi.mem_nhds hτ)
  refine ⟨hcat.differentiableAt (by decide), ?_⟩
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ x) τ := hcat.fderiv_right (by decide)
  have hfd : DifferentiableAt ℝ (fderiv ℝ x) τ := hf1.differentiableAt (by decide)
  exact hfd.clm_apply (differentiableAt_const (1 : ℝ))

private lemma isConstOn_Ioi_of_deriv_eq_zero {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Ioi 0))
    (hderiv : ∀ s : ℝ, 0 < s → deriv f s = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    f a = f b := by
  refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero hf (fun s hs ↦ ?_) ha hb
  have hds : DifferentiableAt ℝ f s := hf.differentiableAt (isOpen_Ioi.mem_nhds hs)
  rw [hds.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hs)]
  exact ContinuousLinearMap.ext fun v ↦ by simp [fderiv_eq_smul_deriv, hderiv s hs]

private lemma integratingFactor_one_deriv_zero {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x (Ioi 0))
    (hode : ∀ τ : ℝ, 0 < τ → iteratedDeriv 2 x τ - 3 * deriv x τ + 2 * x τ = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    deriv (fun s : ℝ ↦ Real.exp (-s) * (deriv x s - 2 * x s)) τ = 0 := by
  obtain ⟨hdx, hddx⟩ := contDiffOn_two_deriv_facts hx hτ
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
    simpa using (hasDerivAt_neg τ).exp
  have hlin : HasDerivAt (fun s : ℝ ↦ deriv x s - 2 * x s)
      (iteratedDeriv 2 x τ - 2 * deriv x τ) τ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hddx.hasDerivAt.sub (hdx.hasDerivAt.const_mul 2)
  have hprod := hexp.mul hlin
  have hval : -Real.exp (-τ) * (deriv x τ - 2 * x τ) +
      Real.exp (-τ) * (iteratedDeriv 2 x τ - 2 * deriv x τ) = 0 := by
    have heq : -Real.exp (-τ) * (deriv x τ - 2 * x τ) +
        Real.exp (-τ) * (iteratedDeriv 2 x τ - 2 * deriv x τ) =
        Real.exp (-τ) * (iteratedDeriv 2 x τ - 3 * deriv x τ + 2 * x τ) := by ring
    rw [heq, hode τ hτ, mul_zero]
  rw [hval] at hprod
  exact hprod.deriv

private lemma integratingFactor_two_deriv_zero {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x (Ioi 0))
    (hode : ∀ τ : ℝ, 0 < τ → iteratedDeriv 2 x τ - 3 * deriv x τ + 2 * x τ = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    deriv (fun s : ℝ ↦ Real.exp (-2 * s) * (deriv x s - x s)) τ = 0 := by
  obtain ⟨hdx, hddx⟩ := contDiffOn_two_deriv_facts hx hτ
  have hneg2 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-2 : ℝ)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * τ)) τ := by
    simpa [mul_comm] using hneg2.exp
  have hlin : HasDerivAt (fun s : ℝ ↦ deriv x s - x s)
      (iteratedDeriv 2 x τ - deriv x τ) τ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hddx.hasDerivAt.sub hdx.hasDerivAt
  have hprod := hexp.mul hlin
  have hval : -2 * Real.exp (-2 * τ) * (deriv x τ - x τ) +
      Real.exp (-2 * τ) * (iteratedDeriv 2 x τ - deriv x τ) = 0 := by
    have heq : -2 * Real.exp (-2 * τ) * (deriv x τ - x τ) +
        Real.exp (-2 * τ) * (iteratedDeriv 2 x τ - deriv x τ) =
        Real.exp (-2 * τ) * (iteratedDeriv 2 x τ - 3 * deriv x τ + 2 * x τ) := by ring
    rw [heq, hode τ hτ, mul_zero]
  rw [hval] at hprod
  exact hprod.deriv

/-- Every $C^2$ solution `x` of `x''(τ) - 3 * x'(τ) + 2 * x(τ) = 0` on `(0, ∞)` has the unique
exponential form `x(τ) = C₁ * Real.exp τ + C₂ * Real.exp (2 * τ)` for all `τ > 0`. -/
theorem example3_classical_uniqueness {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x (Ioi 0))
    (hode : ∀ τ : ℝ, 0 < τ → iteratedDeriv 2 x τ - 3 * deriv x τ + 2 * x τ = 0) :
    ∃ C₁ C₂ : ℝ, ∀ τ : ℝ, 0 < τ → x τ = C₁ * Real.exp τ + C₂ * Real.exp (2 * τ) := by
  let v₁ : ℝ → ℝ := fun s ↦ Real.exp (-s) * (deriv x s - 2 * x s)
  let v₂ : ℝ → ℝ := fun s ↦ Real.exp (-2 * s) * (deriv x s - x s)
  have hv₁_diff : DifferentiableOn ℝ v₁ (Ioi 0) := by
    intro τ hτ
    obtain ⟨hdx, hddx⟩ := contDiffOn_two_deriv_facts hx hτ
    exact ((Real.differentiable_exp.comp differentiable_neg).differentiableAt.mul
      (hddx.sub (hdx.const_mul 2))).differentiableWithinAt
  have hv₂_diff : DifferentiableOn ℝ v₂ (Ioi 0) := by
    intro τ hτ
    obtain ⟨hdx, hddx⟩ := contDiffOn_two_deriv_facts hx hτ
    have hexp2 : DifferentiableAt ℝ (fun s : ℝ ↦ Real.exp (-2 * s)) τ :=
      (Real.differentiable_exp.comp (differentiable_id.const_mul (-2 : ℝ))).differentiableAt
    exact (hexp2.mul (hddx.sub hdx)).differentiableWithinAt
  have hv₁_const : ∀ τ : ℝ, 0 < τ → v₁ τ = v₁ 1 := fun τ hτ ↦
    isConstOn_Ioi_of_deriv_eq_zero hv₁_diff
      (fun s hs ↦ integratingFactor_one_deriv_zero hx hode hs) hτ (by norm_num)
  have hv₂_const : ∀ τ : ℝ, 0 < τ → v₂ τ = v₂ 1 := fun τ hτ ↦
    isConstOn_Ioi_of_deriv_eq_zero hv₂_diff
      (fun s hs ↦ integratingFactor_two_deriv_zero hx hode hs) hτ (by norm_num)
  refine ⟨-v₁ 1, v₂ 1, fun τ hτ ↦ ?_⟩
  have h1 : deriv x τ - 2 * x τ = v₁ 1 * Real.exp τ := by
    have h := congrArg (· * Real.exp τ) (hv₁_const τ hτ)
    dsimp only [v₁] at h
    rwa [mul_comm (Real.exp (-τ)), mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one] at h
  have h2 : deriv x τ - x τ = v₂ 1 * Real.exp (2 * τ) := by
    have h := congrArg (· * Real.exp (2 * τ)) (hv₂_const τ hτ)
    dsimp only [v₂] at h
    have hexp : Real.exp (-2 * τ) * Real.exp (2 * τ) = 1 := by
      rw [← Real.exp_add]
      have : -2 * τ + 2 * τ = 0 := by ring
      rw [this, Real.exp_zero]
    rwa [mul_comm (Real.exp (-2 * τ)), mul_assoc, hexp, mul_one] at h
  linarith

/-- For `α > 0`, every $C^2$ solution `y` of `D_ψ^(2α) y(t) - 3 * D_ψ^α y(t) + 2 * y(t) = 0` on
`(0, ∞)` with `ψ_α(t) = t ^ (1 - α)` has the form
`y(t) = C₁ * Real.exp (t ^ α / α) + C₂ * Real.exp (2 * (t ^ α / α))` for all `t > 0`. -/
theorem example3_uniqueness_characterization {α : ℝ} (hα : 0 < α) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Ioi 0))
    (hode : ∀ t : ℝ, 0 < t →
      iteratedConformableDeriv 2 α y t - 3 * conformableDeriv α y t + 2 * y t = 0) :
    ∃ C₁ C₂ : ℝ, ∀ t : ℝ, 0 < t →
      y t = C₁ * Real.exp (t ^ α / α) + C₂ * Real.exp (2 * (t ^ α / α)) := by
  let R := khalilTimeReparam hα
  let x : ℝ → ℝ := y ∘ R.φInv
  have hsmooth := contDiffOn_khalilTimeReparam_φInv hα
  have hψ : (fun s : ℝ ↦ s ^ (1 - α)) = R.ψ := by
    ext s
    exact (khalilTimeReparam_ψ hα s).symm
  have hx_smooth : ContDiffOn ℝ 2 x (Ioi 0) :=
    hy.comp (hsmooth.of_le (by decide)) R.mapsTo_φInv_Ioi
  have hx_ode : ∀ τ : ℝ, 0 < τ → iteratedDeriv 2 x τ - 3 * deriv x τ + 2 * x τ = 0 := by
    intro τ hτ
    have ht : 0 < R.φInv τ := R.φInv_pos hτ
    have hτ' : R.φ (R.φInv τ) = τ := R.φ_φInv hτ
    have h2 : iteratedConformableDeriv 2 α y (R.φInv τ) = iteratedDeriv 2 x τ := by
      rw [← iteratedWeightedConformableDeriv_khalil_eq, hψ,
        R.iteratedWeightedConformableDeriv_eq_iteratedDeriv_comp_inv hsmooth 2 y ht, hτ']
    have h1 : conformableDeriv α y (R.φInv τ) = deriv x τ := by
      rw [← weightedConformableDeriv_khalil_eq, hψ,
        ← iteratedWeightedConformableDeriv_one R.ψ]
      have h1' := R.iteratedWeightedConformableDeriv_eq_iteratedDeriv_comp_inv hsmooth 1 y ht
      rw [hτ', iteratedDeriv_one] at h1'
      exact h1'
    have h0 : y (R.φInv τ) = x τ := rfl
    have heq := hode (R.φInv τ) ht
    rwa [h2, h1, h0] at heq
  obtain ⟨C₁, C₂, hC⟩ := example3_classical_uniqueness hx_smooth hx_ode
  refine ⟨C₁, C₂, fun t ht ↦ ?_⟩
  have hτ : 0 < R.φ t := R.φ_pos ht
  have hy_eq : y t = x (R.φ t) := by
    simp only [x, Function.comp_apply, R.φInv_φ ht]
  rw [hy_eq, hC (R.φ t) hτ]
  simp only [R, khalilTimeReparam_φ]

end Example3

end

end Papers.arxiv_2512_22366
