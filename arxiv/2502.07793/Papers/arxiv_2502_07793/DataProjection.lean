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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2502_07793.Model

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Hodograph Data Projections and Taylor Jet Recursion

Formalizes the hodograph data-projection method (`\eqref{eq:proj}` and `\eqref{eq:hyp_proj}`) in
Section 3 of Alexei Rybkin, Oleksandr Bobrovnikov, Noah Palmer, Daniel
Abramowicz, and Efim Pelinovsky, *Separation of the initial conditions in the inverse problem for
1D non-linear tsunami wave run-up theory* (`arXiv:2502.07793`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_07793.dataProjMatrix`, `Papers.arxiv_2502_07793.det_dataProjMatrix`,
  `Papers.arxiv_2502_07793.dataProjDelta`: the `2 × 2` coefficient matrix `D` and first-order
  spatial differential operator `Δ` governing normal `τ`-jets along the initial curve
  `τ = γ(σ) = -φ(σ, γ(σ))`.
* `Papers.arxiv_2502_07793.dataProjIter`, `Papers.arxiv_2502_07793.dataProjNth`:
  repaired iterated operator `(D⁻¹ Δ)^k` and `n`-th order hodograph data projection onto `τ = 0`.
* `Papers.arxiv_2502_07793.dataProjIterPrinted`,
  `Papers.arxiv_2502_07793.dataProjNthPrinted`: the printed operator `(D Δ)^k` and `n`-th order
  expression written in `\eqref{eq:proj}`.
* `Papers.arxiv_2502_07793.one_add_deriv_tau_sq_mul_det_dataProjMatrix_eq_cgtInverseJacobian`,
  `Papers.arxiv_2502_07793.det_dataProjMatrix_ne_zero_of_cgtInverseJacobian_ne_zero`:
  exact algebraic identity `(1 + ∂_τ φ)² det D = det ∂(x, t) / ∂(σ, τ)` linking invertibility of
  `D` along `γ` to non-vanishing of the inverse Carrier–Greenspan Jacobian.
* `Papers.arxiv_2502_07793.dataProjIter_eq_iteratedDeriv_tau`,
  `Papers.arxiv_2502_07793.dataProjNth_eq_taylor_sum`,
  `Papers.arxiv_2502_07793.abs_sub_dataProjNth_le`,
  `Papers.arxiv_2502_07793.dataProjNth_eq_tau_zero_of_iteratedDeriv_eq_zero`:
  exact jet recursion `(D⁻¹ Δ)^k (φ_phys, ψ_phys) = (∂_τ^k φ, ∂_τ^k ψ)|_{τ = γ(σ)}`, identity of
  `dataProjNth` with the degree-`n` Taylor polynomial centered at `γ(σ)` evaluated at `τ = 0`,
  quantitative Lagrange remainder bound, and exact recovery of `(φ(σ, 0), ψ(σ, 0))` when the
  `(n + 1)`-st `τ`-derivative vanishes on the segment between `γ(σ)` and `0`.
* `Papers.arxiv_2502_07793.erratum_dataProjNthPrinted_counterexample`: explicit smooth `m = 1`
  hodograph wave satisfying all standing assumptions (including local `C^∞` invertibility to a
  positive-depth physical shallow water solution) on which `dataProjNth` recovers
  `(φ(σ, 0), ψ(σ, 0))` identically for every `n ≥ 3` while `dataProjNthPrinted` differs from
  `(φ(σ, 0), ψ(σ, 0))` for every `n ≥ 1`.

## Source correspondence

* Section 3, `\eqref{eq:proj}` and `\eqref{eq:hyp_proj}`:
  `dataProjMatrix`, `dataProjDelta`, `dataProjIter`, `dataProjNth`, `dataProjIterPrinted`,
  `dataProjNthPrinted`, `one_add_deriv_tau_sq_mul_det_dataProjMatrix_eq_cgtInverseJacobian`,
  `dataProjIter_eq_iteratedDeriv_tau`, `dataProjNth_eq_taylor_sum`, `abs_sub_dataProjNth_le`,
  `dataProjNth_eq_tau_zero_of_iteratedDeriv_eq_zero`.

## Formalization Notes

* In Section 3 (`\eqref{eq:proj}`, `file_v6.tex` line 186 of `arXiv:2502.07793`), the iterated
  operator is printed as `[D Δ]^k` rather than `[D⁻¹ Δ]^k`. Differentiating `(φ, ψ)` along
  `τ = γ(σ) = -φ_phys(σ)` yields `D(σ) ∂_τ (φ, ψ) = Δ (φ_phys, ψ_phys)`, which requires left
  multiplication by `D(σ)⁻¹` at each step. Both `[D⁻¹ Δ]^k` (`dataProjIter`, `dataProjNth`) and
  the printed `[D Δ]^k` (`dataProjIterPrinted`, `dataProjNthPrinted`) are formalized here, and
  `erratum_dataProjNthPrinted_counterexample` exhibits a smooth `m = 1` solution with positive
  Carrier–Greenspan Jacobian and non-zero initial velocity for which `dataProjNth` is exact for
  all `n ≥ 3` whereas `dataProjNthPrinted` fails for every `n ≥ 1`.
-/

@[expose] public section

namespace Papers.arxiv_2502_07793

open scoped ContDiff Topology Matrix

section DataProjectionOperators

/-- Coefficient matrix `D` in the hodograph data-projection recursion, with entries
`[[1, φ_phys_deriv], [(m / (m + 1)) * σ * φ_phys_deriv, 1]]`. -/
noncomputable def dataProjMatrix (m σ φ_phys_deriv : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, φ_phys_deriv], ![(m / (m + 1)) * σ * φ_phys_deriv, 1]]

theorem dataProjMatrix_def (m σ φ_phys_deriv : ℝ) :
    dataProjMatrix m σ φ_phys_deriv =
      Matrix.of ![![1, φ_phys_deriv], ![(m / (m + 1)) * σ * φ_phys_deriv, 1]] := rfl

/-- Determinant of the hodograph data-projection matrix `D`:
`det D = 1 - (m / (m + 1)) * σ * φ_phys_deriv ^ 2`. -/
@[simp, grind =]
theorem det_dataProjMatrix (m σ φ_phys_deriv : ℝ) :
    (dataProjMatrix m σ φ_phys_deriv).det = 1 - (m / (m + 1)) * σ * φ_phys_deriv ^ 2 := by
  rw [dataProjMatrix_def, Matrix.det_fin_two]
  simp
  ring

/-- Spatial differential operator `Δ` in the hodograph data-projection recursion acting on a
two-component profile `V = (V₀, V₁)`. -/
noncomputable def dataProjDelta (m : ℝ) (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) : Fin 2 → ℝ :=
  ![-deriv (fun s ↦ V s 1) σ, -(m / (m + 1)) * σ * deriv (fun s ↦ V s 0) σ - V σ 0]

theorem dataProjDelta_def (m : ℝ) (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) :
    dataProjDelta m V σ =
      ![-deriv (fun s ↦ V s 1) σ, -(m / (m + 1)) * σ * deriv (fun s ↦ V s 0) σ - V σ 0] := rfl

/-- First component `(Δ V)(σ)₀ = -V₁'(σ)` of `dataProjDelta`. -/
@[simp, grind =]
theorem dataProjDelta_zero (m : ℝ) (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) :
    dataProjDelta m V σ 0 = -deriv (fun s ↦ V s 1) σ := rfl

/-- Second component `(Δ V)(σ)₁ = -(m / (m + 1)) * σ * V₀'(σ) - V₀(σ)` of `dataProjDelta`. -/
@[simp, grind =]
theorem dataProjDelta_one (m : ℝ) (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) :
    dataProjDelta m V σ 1 = -(m / (m + 1)) * σ * deriv (fun s ↦ V s 0) σ - V σ 0 := rfl

/-- Repaired iterated hodograph data-projection operator `(D⁻¹ Δ)^k` acting on a two-component
profile `V`. -/
noncomputable def dataProjIter (m : ℝ) (φ_phys : ℝ → ℝ) (k : ℕ)
    (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) : Fin 2 → ℝ :=
  ((fun W s ↦ (dataProjMatrix m s (deriv φ_phys s))⁻¹ *ᵥ dataProjDelta m W s)^[k] V) σ

theorem dataProjIter_def (m : ℝ) (φ_phys : ℝ → ℝ) (k : ℕ) (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) :
    dataProjIter m φ_phys k V σ =
      ((fun W s ↦ (dataProjMatrix m s (deriv φ_phys s))⁻¹ *ᵥ dataProjDelta m W s)^[k] V) σ := rfl

/-- Zero-th iterate `(D⁻¹ Δ)^0 V = V` of `dataProjIter`. -/
@[simp, grind =]
theorem dataProjIter_zero (m : ℝ) (φ_phys : ℝ → ℝ) (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) :
    dataProjIter m φ_phys 0 V σ = V σ := rfl

/-- Step recursion `(D⁻¹ Δ)^(k + 1) V = (D⁻¹ Δ) ((D⁻¹ Δ)^k V)` for `dataProjIter`. -/
theorem dataProjIter_succ (m : ℝ) (φ_phys : ℝ → ℝ) (k : ℕ) (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) :
    dataProjIter m φ_phys (k + 1) V σ =
      (dataProjMatrix m σ (deriv φ_phys σ))⁻¹ *ᵥ
        dataProjDelta m (dataProjIter m φ_phys k V) σ := by
  rw [dataProjIter_def, Function.iterate_succ']
  rfl

/-- Repaired `n`-th order hodograph data projection onto the line `τ = 0`, constructed from the
iterated operator `(D⁻¹ Δ)^k`. -/
noncomputable def dataProjNth (m : ℝ) (n : ℕ) (φ_phys ψ_phys : ℝ → ℝ) (σ : ℝ) : Fin 2 → ℝ :=
  ![φ_phys σ, ψ_phys σ] +
    ∑ k ∈ Finset.Icc 1 n,
      (φ_phys σ ^ k / (k.factorial : ℝ)) •
        dataProjIter m φ_phys k (fun s ↦ ![φ_phys s, ψ_phys s]) σ

theorem dataProjNth_def (m : ℝ) (n : ℕ) (φ_phys ψ_phys : ℝ → ℝ) (σ : ℝ) :
    dataProjNth m n φ_phys ψ_phys σ =
      ![φ_phys σ, ψ_phys σ] +
        ∑ k ∈ Finset.Icc 1 n,
          (φ_phys σ ^ k / (k.factorial : ℝ)) •
            dataProjIter m φ_phys k (fun s ↦ ![φ_phys s, ψ_phys s]) σ := rfl

/-- Zero-th order repaired data projection equals the unprojected data `(φ_phys, ψ_phys)`. -/
@[simp, grind =]
theorem dataProjNth_zero (m : ℝ) (φ_phys ψ_phys : ℝ → ℝ) (σ : ℝ) :
    dataProjNth m 0 φ_phys ψ_phys σ = ![φ_phys σ, ψ_phys σ] := by
  simp [dataProjNth_def]

/-- Step recursion relating the `(n + 1)`-st and `n`-th order repaired data projections. -/
theorem dataProjNth_succ (m : ℝ) (n : ℕ) (φ_phys ψ_phys : ℝ → ℝ) (σ : ℝ) :
    dataProjNth m (n + 1) φ_phys ψ_phys σ =
      dataProjNth m n φ_phys ψ_phys σ +
        (φ_phys σ ^ (n + 1) / ((n + 1).factorial : ℝ)) •
          dataProjIter m φ_phys (n + 1) (fun s ↦ ![φ_phys s, ψ_phys s]) σ := by
  rw [dataProjNth_def, dataProjNth_def, Finset.sum_Icc_succ_top (Nat.succ_pos n), add_assoc]

/-- Iterated operator `(D Δ)^k` with uninverted matrix `D`. -/
noncomputable def dataProjIterPrinted (m : ℝ) (φ_phys : ℝ → ℝ) (k : ℕ)
    (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) : Fin 2 → ℝ :=
  ((fun W s ↦ dataProjMatrix m s (deriv φ_phys s) *ᵥ dataProjDelta m W s)^[k] V) σ

theorem dataProjIterPrinted_def (m : ℝ) (φ_phys : ℝ → ℝ) (k : ℕ)
    (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) :
    dataProjIterPrinted m φ_phys k V σ =
      ((fun W s ↦ dataProjMatrix m s (deriv φ_phys s) *ᵥ dataProjDelta m W s)^[k] V) σ := rfl

/-- Zero-th iterate `(D Δ)^0 V = V` of `dataProjIterPrinted`. -/
@[simp, grind =]
theorem dataProjIterPrinted_zero (m : ℝ) (φ_phys : ℝ → ℝ) (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) :
    dataProjIterPrinted m φ_phys 0 V σ = V σ := rfl

/-- Step recursion `(D Δ)^(k + 1) V = (D Δ) ((D Δ)^k V)` for `dataProjIterPrinted`. -/
theorem dataProjIterPrinted_succ (m : ℝ) (φ_phys : ℝ → ℝ) (k : ℕ)
    (V : ℝ → (Fin 2 → ℝ)) (σ : ℝ) :
    dataProjIterPrinted m φ_phys (k + 1) V σ =
      dataProjMatrix m σ (deriv φ_phys σ) *ᵥ
        dataProjDelta m (dataProjIterPrinted m φ_phys k V) σ := by
  rw [dataProjIterPrinted_def, Function.iterate_succ']
  rfl

/-- `n`-th order data-projection expression formed using the uninverted operator `(D Δ)^k`. -/
noncomputable def dataProjNthPrinted (m : ℝ) (n : ℕ) (φ_phys ψ_phys : ℝ → ℝ) (σ : ℝ) :
    Fin 2 → ℝ :=
  ![φ_phys σ, ψ_phys σ] +
    ∑ k ∈ Finset.Icc 1 n,
      (φ_phys σ ^ k / (k.factorial : ℝ)) •
        dataProjIterPrinted m φ_phys k (fun s ↦ ![φ_phys s, ψ_phys s]) σ

theorem dataProjNthPrinted_def (m : ℝ) (n : ℕ) (φ_phys ψ_phys : ℝ → ℝ) (σ : ℝ) :
    dataProjNthPrinted m n φ_phys ψ_phys σ =
      ![φ_phys σ, ψ_phys σ] +
        ∑ k ∈ Finset.Icc 1 n,
          (φ_phys σ ^ k / (k.factorial : ℝ)) •
            dataProjIterPrinted m φ_phys k (fun s ↦ ![φ_phys s, ψ_phys s]) σ := rfl

/-- Zero-th order `dataProjNthPrinted` equals `(φ_phys, ψ_phys)`. -/
@[simp, grind =]
theorem dataProjNthPrinted_zero (m : ℝ) (φ_phys ψ_phys : ℝ → ℝ) (σ : ℝ) :
    dataProjNthPrinted m 0 φ_phys ψ_phys σ = ![φ_phys σ, ψ_phys σ] := by
  simp [dataProjNthPrinted_def]

/-- Step recursion relating the `(n + 1)`-st and `n`-th order `dataProjNthPrinted` expressions. -/
theorem dataProjNthPrinted_succ (m : ℝ) (n : ℕ) (φ_phys ψ_phys : ℝ → ℝ) (σ : ℝ) :
    dataProjNthPrinted m (n + 1) φ_phys ψ_phys σ =
      dataProjNthPrinted m n φ_phys ψ_phys σ +
        (φ_phys σ ^ (n + 1) / ((n + 1).factorial : ℝ)) •
          dataProjIterPrinted m φ_phys (n + 1) (fun s ↦ ![φ_phys s, ψ_phys s]) σ := by
  rw [dataProjNthPrinted_def, dataProjNthPrinted_def,
    Finset.sum_Icc_succ_top (Nat.succ_pos n), add_assoc]

private lemma partial_fst_eq_fderiv (f : ℝ × ℝ → ℝ) {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x, y)) :
    deriv (fun x' ↦ f (x', y)) x = fderiv ℝ f (x, y) (1, 0) := by
  have hL : HasFDerivAt (fun x' ↦ f (x', y))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
  simpa [ContinuousLinearMap.comp_apply] using hL.hasDerivAt.deriv

private lemma partial_snd_eq_fderiv (f : ℝ × ℝ → ℝ) {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x, y)) :
    deriv (fun y' ↦ f (x, y')) y = fderiv ℝ f (x, y) (0, 1) := by
  have hL : HasFDerivAt (fun y' ↦ f (x, y'))
      ((fderiv ℝ f (x, y)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) y :=
    hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)
  simpa [ContinuousLinearMap.comp_apply] using hL.hasDerivAt.deriv

private lemma hasFDerivAt_uncurry {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, y)) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (deriv (fun x' ↦ f x' y) x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun y' ↦ f x y') y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have heq : fderiv ℝ (Function.uncurry f) (x, y) =
      deriv (fun x' ↦ f x' y) x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun y' ↦ f x y') y • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by
      have h1 := partial_fst_eq_fderiv (Function.uncurry f) hf
      have h2 := partial_snd_eq_fderiv (Function.uncurry f) hf
      have hdecomp : (dx, dy) = dx • ((1 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul]
      simp [← h1, ← h2]
      ring
  have hfun : Function.uncurry f = fun p : ℝ × ℝ ↦ f p.1 p.2 :=
    funext fun ⟨_, _⟩ ↦ Function.uncurry_apply_pair f _ _
  exact hfun ▸ heq ▸ hf.hasFDerivAt

private lemma deriv_comp_curve {F : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {σ : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (σ, γ σ))
    (hγ : DifferentiableAt ℝ γ σ) :
    deriv (fun s ↦ F s (γ s)) σ =
      deriv (fun σ' ↦ F σ' (γ σ)) σ + deriv (fun τ' ↦ F σ τ') (γ σ) * deriv γ σ := by
  have hF_clm := hasFDerivAt_uncurry hF
  have hcurve : HasDerivAt (fun s : ℝ ↦ (s, γ s)) (1, deriv γ σ) σ :=
    (hasDerivAt_id σ).prodMk hγ.hasDerivAt
  have hcomp := hF_clm.comp_hasDerivAt σ hcurve
  simpa [Function.comp_def, mul_comm] using hcomp.deriv

/-- Exact Jacobian bridge along the initial hodograph curve `τ = γ(σ) = -φ(σ, γ(σ))`:
`(1 + ∂_τ φ(σ, γ(σ)))² * det(dataProjMatrix m σ φ_phys'(σ)) = cgtInverseJacobian ψ φ σ (γ σ)`. -/
theorem one_add_deriv_tau_sq_mul_det_dataProjMatrix_eq_cgtInverseJacobian
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) {σ : ℝ} (hσ : σ ∈ S)
    (hγ : ∀ s ∈ S, γ s = -φ s (γ s)) (hγ_diff : DifferentiableAt ℝ γ σ)
    (hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (σ, γ σ))
    (hhyp : SatisfiesHodographSystemAt m ψ φ σ (γ σ)) :
    (1 + deriv (fun τ' ↦ φ σ τ') (γ σ)) ^ 2 *
        (dataProjMatrix m σ (deriv (fun s ↦ φ s (γ s)) σ)).det =
      cgtInverseJacobian ψ φ σ (γ σ) := by
  have hγ_ev : γ =ᶠ[𝓝 σ] fun s ↦ -φ s (γ s) := by
    filter_upwards [hS.mem_nhds hσ] with s hs using hγ s hs
  have hγ_deriv : deriv γ σ = -deriv (fun s ↦ φ s (γ s)) σ := by
    rw [hγ_ev.deriv_eq, deriv.fun_neg]
  have hchain := deriv_comp_curve hφ_diff hγ_diff
  rw [hγ_deriv] at hchain
  have hrel :
      (1 + deriv (fun τ' ↦ φ σ τ') (γ σ)) * deriv (fun s ↦ φ s (γ s)) σ =
        deriv (fun σ' ↦ φ σ' (γ σ)) σ := by
    linarith
  rw [det_dataProjMatrix, cgtInverseJacobian_eq_of_hodograph hhyp]
  calc
    (1 + deriv (fun τ' ↦ φ σ τ') (γ σ)) ^ 2 *
        (1 - m / (m + 1) * σ * deriv (fun s ↦ φ s (γ s)) σ ^ 2)
        = (1 + deriv (fun τ' ↦ φ σ τ') (γ σ)) ^ 2 -
            m / (m + 1) * σ *
              ((1 + deriv (fun τ' ↦ φ σ τ') (γ σ)) * deriv (fun s ↦ φ s (γ s)) σ) ^ 2 := by ring
    _ = (1 + deriv (fun τ' ↦ φ σ τ') (γ σ)) ^ 2 -
          m / (m + 1) * σ * deriv (fun σ' ↦ φ σ' (γ σ)) σ ^ 2 := by rw [hrel]

/-- Non-vanishing of the inverse Carrier–Greenspan Jacobian on the initial curve `τ = γ(σ)` forces
the data-projection matrix `D(σ)` to be nonsingular. -/
theorem det_dataProjMatrix_ne_zero_of_cgtInverseJacobian_ne_zero
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) {σ : ℝ} (hσ : σ ∈ S)
    (hγ : ∀ s ∈ S, γ s = -φ s (γ s)) (hγ_diff : DifferentiableAt ℝ γ σ)
    (hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (σ, γ σ))
    (hhyp : SatisfiesHodographSystemAt m ψ φ σ (γ σ))
    (hjac : cgtInverseJacobian ψ φ σ (γ σ) ≠ 0) :
    (dataProjMatrix m σ (deriv (fun s ↦ φ s (γ s)) σ)).det ≠ 0 := by
  intro hdet0
  have hid :=
    one_add_deriv_tau_sq_mul_det_dataProjMatrix_eq_cgtInverseJacobian
      hS hσ hγ hγ_diff hφ_diff hhyp
  rw [hdet0, mul_zero] at hid
  exact hjac hid.symm

end DataProjectionOperators

section JetRecursionAndTaylorProjection

private lemma mixed_partials_comm_of_contDiffAt {f : ℝ × ℝ → ℝ} {x y : ℝ}
    (hf : ContDiffAt ℝ 2 f (x, y)) :
    deriv (fun y' ↦ deriv (fun x' ↦ f (x', y')) x) y =
      deriv (fun x' ↦ deriv (fun y' ↦ f (x', y')) y) x := by
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, y), DifferentiableAt ℝ f q := by
    have hev := hf.eventually (by norm_num)
    exact hev.mono fun q hq ↦ hq.differentiableAt (by norm_num)
  have hfx : (fun y' ↦ deriv (fun x' ↦ f (x', y')) x) =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ f (x, y') (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hnear] with y' hy'
    exact partial_fst_eq_fderiv f hy'
  have hfy : (fun x' ↦ deriv (fun y' ↦ f (x', y')) y) =ᶠ[𝓝 x]
      fun x' ↦ fderiv ℝ f (x', y) (0, 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnear] with x' hx'
    exact partial_snd_eq_fderiv f hx'
  have hD : DifferentiableAt ℝ (fderiv ℝ f) (x, y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDy : deriv (fun y' ↦ fderiv ℝ f (x, y') (1, 0)) y =
      fderiv ℝ (fderiv ℝ f) (x, y) (0, 1) (1, 0) := by
    have hL : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ f q (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) (x, y)))
        (x, y) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, y) hD.hasFDerivAt
    have hLy := hL.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using hLy.hasDerivAt.deriv
  have hDx : deriv (fun x' ↦ fderiv ℝ f (x', y) (0, 1)) x =
      fderiv ℝ (fderiv ℝ f) (x, y) (1, 0) (0, 1) := by
    have hL : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ f q (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) (x, y)))
        (x, y) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, y) hD.hasFDerivAt
    have hLx := hL.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using hLx.hasDerivAt.deriv
  rw [hfx.deriv_eq, hfy.deriv_eq, hDy, hDx]
  exact (hf.isSymmSndFDerivAt (by norm_num)) (0, 1) (1, 0)

private lemma contDiffOn_uncurry_tauDeriv
    {F : ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) W) :
    ContDiffOn ℝ ∞ (Function.uncurry fun σ τ ↦ deriv (fun τ' ↦ F σ τ') τ) W := by
  intro q hq
  have hW_nhds : W ∈ 𝓝 q := hW.mem_nhds hq
  have hFq : ContDiffAt ℝ ∞ (Function.uncurry F) q := (hF q hq).contDiffAt hW_nhds
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry F)) q :=
    hFq.fderiv_right (m := ∞) (by simp)
  have hclm : ContDiffAt ℝ ∞ (fun q' : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) q' (0, 1)) q :=
    hD.clm_apply contDiffAt_const
  have hev : (Function.uncurry fun σ τ ↦ deriv (fun τ' ↦ F σ τ') τ) =ᶠ[𝓝 q]
      fun q' : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) q' (0, 1) := by
    filter_upwards [hW_nhds] with ⟨σ', τ'⟩ hq'
    have hdiff : DifferentiableAt ℝ (Function.uncurry F) (σ', τ') :=
      ((hF (σ', τ') hq').contDiffAt (hW.mem_nhds hq')).differentiableAt (by simp)
    exact partial_snd_eq_fderiv (Function.uncurry F) hdiff
  exact (hclm.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma satisfiesHodographSystemOn_tauDeriv
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) W)
    (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) W)
    (hhyp : SatisfiesHodographSystemOn m ψ φ W) :
    SatisfiesHodographSystemOn m
      (fun σ τ ↦ deriv (fun τ' ↦ ψ σ τ') τ)
      (fun σ τ ↦ deriv (fun τ' ↦ φ σ τ') τ) W := by
  intro ⟨σ, τ⟩ hστ
  rw [satisfiesHodographSystemAt_def]
  have hW_nhds : W ∈ 𝓝 (σ, τ) := hW.mem_nhds hστ
  have hτ_near : ∀ᶠ τ' in 𝓝 τ, (σ, τ') ∈ W :=
    (continuousAt_const.prodMk continuousAt_id).eventually hW_nhds
  have hψ_at : ContDiffAt ℝ ∞ (Function.uncurry ψ) (σ, τ) := (hψ (σ, τ) hστ).contDiffAt hW_nhds
  have hφ_at : ContDiffAt ℝ ∞ (Function.uncurry φ) (σ, τ) := (hφ (σ, τ) hστ).contDiffAt hW_nhds
  have hφ_σ_diff_τ : DifferentiableAt ℝ (fun τ' ↦ deriv (fun σ' ↦ φ σ' τ') σ) τ := by
    have hD : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry φ)) (σ, τ) :=
      hφ_at.fderiv_right (m := ∞) (by simp)
    have hclm : DifferentiableAt ℝ
        (fun q' : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) q' (1, 0)) (σ, τ) :=
      (hD.clm_apply contDiffAt_const).differentiableAt (by simp)
    have hcomp := hclm.comp τ (hasFDerivAt_prodMk_right (𝕜 := ℝ) σ τ).differentiableAt
    have h1 : DifferentiableAt ℝ
        (fun τ' ↦ fderiv ℝ (Function.uncurry φ) (σ, τ') (1, 0)) τ := by
      simpa [Function.comp_def] using hcomp
    have hev : (fun τ' ↦ deriv (fun σ' ↦ φ σ' τ') σ) =ᶠ[𝓝 τ]
        fun τ' ↦ fderiv ℝ (Function.uncurry φ) (σ, τ') (1, 0) := by
      filter_upwards [hτ_near] with τ' hτ'
      have hd : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ') :=
        ((hφ (σ, τ') hτ').contDiffAt (hW.mem_nhds hτ')).differentiableAt (by simp)
      exact partial_fst_eq_fderiv (Function.uncurry φ) hd
    exact h1.congr_of_eventuallyEq hev
  have hφ_τ_diff_τ : DifferentiableAt ℝ (fun τ' ↦ φ σ τ') τ := by
    have hfun : Function.uncurry φ = fun q : ℝ × ℝ ↦ φ q.1 q.2 :=
      funext fun ⟨_, _⟩ ↦ Function.uncurry_apply_pair φ _ _
    have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ φ q.1 q.2) (σ, τ) :=
      hfun ▸ hφ_at.differentiableAt (by simp)
    simpa [Function.comp_def] using
      hd.comp τ (hasFDerivAt_prodMk_right (𝕜 := ℝ) σ τ).differentiableAt
  have h1_ev : (fun τ' ↦ deriv (fun τ'' ↦ ψ σ τ'') τ') =ᶠ[𝓝 τ]
      fun τ' ↦ -((m / (m + 1)) * σ * deriv (fun σ' ↦ φ σ' τ') σ + φ σ τ') := by
    filter_upwards [hτ_near] with τ' hτ'
    have h1 := (hhyp (σ, τ') hτ').1
    linarith
  have h2_ev : (fun τ' ↦ deriv (fun τ'' ↦ φ σ τ'') τ') =ᶠ[𝓝 τ]
      fun τ' ↦ -deriv (fun σ' ↦ ψ σ' τ') σ := by
    filter_upwards [hτ_near] with τ' hτ'
    have h2 := (hhyp (σ, τ') hτ').2
    linarith
  have hmix_φ : deriv (fun τ' ↦ deriv (fun σ' ↦ φ σ' τ') σ) τ =
      deriv (fun σ' ↦ deriv (fun τ' ↦ φ σ' τ') τ) σ :=
    mixed_partials_comm_of_contDiffAt (hφ_at.of_le (by simp))
  have hmix_ψ : deriv (fun τ' ↦ deriv (fun σ' ↦ ψ σ' τ') σ) τ =
      deriv (fun σ' ↦ deriv (fun τ' ↦ ψ σ' τ') τ) σ :=
    mixed_partials_comm_of_contDiffAt (hψ_at.of_le (by simp))
  constructor
  · rw [h1_ev.deriv_eq, deriv.fun_neg,
      deriv_fun_add (hφ_σ_diff_τ.const_mul ((m / (m + 1)) * σ)) hφ_τ_diff_τ,
      deriv_const_mul _ hφ_σ_diff_τ, hmix_φ]
    ring
  · rw [h2_ev.deriv_eq, deriv.fun_neg, hmix_ψ]
    ring

private lemma iteratedDeriv_tau_smooth_and_hodograph
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) W)
    (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) W)
    (hhyp : SatisfiesHodographSystemOn m ψ φ W) (k : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry fun σ τ ↦ iteratedDeriv k (fun τ' ↦ ψ σ τ') τ) W ∧
      ContDiffOn ℝ ∞ (Function.uncurry fun σ τ ↦ iteratedDeriv k (fun τ' ↦ φ σ τ') τ) W ∧
      SatisfiesHodographSystemOn m
        (fun σ τ ↦ iteratedDeriv k (fun τ' ↦ ψ σ τ') τ)
        (fun σ τ ↦ iteratedDeriv k (fun τ' ↦ φ σ τ') τ) W := by
  induction k with
  | zero =>
    simpa [iteratedDeriv_zero] using ⟨hψ, hφ, hhyp⟩
  | succ k ih =>
    rcases ih with ⟨hψk, hφk, hhypk⟩
    have hψ_step :
        (fun σ τ ↦ iteratedDeriv (k + 1) (fun τ' ↦ ψ σ τ') τ) =
          fun σ τ ↦ deriv (fun τ' ↦ iteratedDeriv k (fun τ'' ↦ ψ σ τ'') τ') τ := by
      ext σ τ
      rw [iteratedDeriv_succ]
    have hφ_step :
        (fun σ τ ↦ iteratedDeriv (k + 1) (fun τ' ↦ φ σ τ') τ) =
          fun σ τ ↦ deriv (fun τ' ↦ iteratedDeriv k (fun τ'' ↦ φ σ τ'') τ') τ := by
      ext σ τ
      rw [iteratedDeriv_succ]
    rw [hψ_step, hφ_step]
    exact ⟨contDiffOn_uncurry_tauDeriv hW hψk,
      contDiffOn_uncurry_tauDeriv hW hφk,
      satisfiesHodographSystemOn_tauDeriv hW hψk hφk hhypk⟩

/-- Exact jet recursion: for any `C^∞` solution `(ψ, φ)` of the linear hodograph system on an open
neighborhood `W` of the initial curve `{(s, γ s) | s ∈ S}`, the `k`-th repaired data-projection
iterate `(D⁻¹ Δ)^k (φ_phys, ψ_phys)` equals the `k`-th `τ`-jet `(∂_τ^k φ, ∂_τ^k ψ)` evaluated on
`τ = γ(σ)`. -/
theorem dataProjIter_eq_iteratedDeriv_tau
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {γ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hSW : ∀ s ∈ S, (s, γ s) ∈ W)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) W)
    (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) W)
    (hhyp : SatisfiesHodographSystemOn m ψ φ W)
    (hγ_smooth : ContDiffOn ℝ ∞ γ S)
    (hγ : ∀ s ∈ S, γ s = -φ s (γ s))
    (hdet : ∀ s ∈ S, (dataProjMatrix m s (deriv (fun r ↦ φ r (γ r)) s)).det ≠ 0)
    (k : ℕ) {σ : ℝ} (hσ : σ ∈ S) :
    dataProjIter m (fun s ↦ φ s (γ s)) k (fun s ↦ ![φ s (γ s), ψ s (γ s)]) σ =
      ![iteratedDeriv k (fun τ ↦ φ σ τ) (γ σ), iteratedDeriv k (fun τ ↦ ψ σ τ) (γ σ)] := by
  induction k generalizing σ with
  | zero =>
    simp
  | succ k ih =>
    rw [dataProjIter_succ]
    set φ_phys : ℝ → ℝ := fun s ↦ φ s (γ s)
    set V₀ : ℝ → (Fin 2 → ℝ) := fun s ↦ ![φ s (γ s), ψ s (γ s)]
    set Ψk : ℝ → ℝ → ℝ := fun s τ ↦ iteratedDeriv k (fun τ' ↦ ψ s τ') τ
    set Φk : ℝ → ℝ → ℝ := fun s τ ↦ iteratedDeriv k (fun τ' ↦ φ s τ') τ
    set Ψk1 : ℝ → ℝ → ℝ := fun s τ ↦ iteratedDeriv (k + 1) (fun τ' ↦ ψ s τ') τ
    set Φk1 : ℝ → ℝ → ℝ := fun s τ ↦ iteratedDeriv (k + 1) (fun τ' ↦ φ s τ') τ
    have hjet := iteratedDeriv_tau_smooth_and_hodograph hW hψ hφ hhyp k
    rcases hjet with ⟨hΨk, hΦk, hhypk⟩
    have hS_nhds : S ∈ 𝓝 σ := hS.mem_nhds hσ
    have hW_nhds : W ∈ 𝓝 (σ, γ σ) := hW.mem_nhds (hSW σ hσ)
    have hγ_diff : DifferentiableAt ℝ γ σ :=
      ((hγ_smooth σ hσ).contDiffAt hS_nhds).differentiableAt (by simp)
    have hΨk_diff : DifferentiableAt ℝ (Function.uncurry Ψk) (σ, γ σ) :=
      ((hΨk (σ, γ σ) (hSW σ hσ)).contDiffAt hW_nhds).differentiableAt (by simp)
    have hΦk_diff : DifferentiableAt ℝ (Function.uncurry Φk) (σ, γ σ) :=
      ((hΦk (σ, γ σ) (hSW σ hσ)).contDiffAt hW_nhds).differentiableAt (by simp)
    have hγ_ev : γ =ᶠ[𝓝 σ] fun s ↦ -φ_phys s := by
      filter_upwards [hS_nhds] with s hs using hγ s hs
    have hγ_deriv : deriv γ σ = -deriv φ_phys σ := by
      rw [hγ_ev.deriv_eq, deriv.fun_neg]
    have hV0_ev : (fun s ↦ dataProjIter m φ_phys k V₀ s 0) =ᶠ[𝓝 σ] fun s ↦ Φk s (γ s) := by
      filter_upwards [hS_nhds] with s hs
      rw [ih hs]
      rfl
    have hV1_ev : (fun s ↦ dataProjIter m φ_phys k V₀ s 1) =ᶠ[𝓝 σ] fun s ↦ Ψk s (γ s) := by
      filter_upwards [hS_nhds] with s hs
      rw [ih hs]
      rfl
    have hV0_at : dataProjIter m φ_phys k V₀ σ 0 = Φk σ (γ σ) := by
      rw [ih hσ]
      rfl
    have hΦ_tau : deriv (fun τ' ↦ Φk σ τ') (γ σ) = Φk1 σ (γ σ) := by
      dsimp [Φk, Φk1]
      rw [iteratedDeriv_succ]
    have hΨ_tau : deriv (fun τ' ↦ Ψk σ τ') (γ σ) = Ψk1 σ (γ σ) := by
      dsimp [Ψk, Ψk1]
      rw [iteratedDeriv_succ]
    have hchain_Φ := deriv_comp_curve hΦk_diff hγ_diff
    have hchain_Ψ := deriv_comp_curve hΨk_diff hγ_diff
    rw [hΦ_tau, hγ_deriv] at hchain_Φ
    rw [hΨ_tau, hγ_deriv] at hchain_Ψ
    rcases hhypk (σ, γ σ) (hSW σ hσ) with ⟨hpde1, hpde2⟩
    dsimp only [Ψk, Φk] at hpde1 hpde2
    rw [hΨ_tau] at hpde1
    rw [hΦ_tau] at hpde2
    have hmul_eq :
        dataProjMatrix m σ (deriv φ_phys σ) *ᵥ ![Φk1 σ (γ σ), Ψk1 σ (γ σ)] =
          dataProjDelta m (dataProjIter m φ_phys k V₀) σ := by
      rw [funext_iff, Fin.forall_fin_two]
      constructor
      · simp only [Fin.isValue, dataProjMatrix_def, dataProjDelta_zero, hV1_ev.deriv_eq, hchain_Ψ,
          Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
          Fin.sum_univ_two]
        linarith
      · simp only [Fin.isValue, dataProjMatrix_def, dataProjDelta_one, hV0_ev.deriv_eq, hV0_at,
          hchain_Φ, Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          dotProduct, Fin.sum_univ_two]
        linarith
    have hunit : IsUnit (dataProjMatrix m σ (deriv φ_phys σ)).det :=
      isUnit_iff_ne_zero.mpr (hdet σ hσ)
    rw [← hmul_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- Identity between the `n`-th order repaired hodograph data projection `dataProjNth` and the
degree-`n` Taylor polynomial in `τ` centered at `τ₀ = γ(σ)` and evaluated at `τ = 0`. -/
theorem dataProjNth_eq_taylor_sum
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {γ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hSW : ∀ s ∈ S, (s, γ s) ∈ W)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) W)
    (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) W)
    (hhyp : SatisfiesHodographSystemOn m ψ φ W)
    (hγ_smooth : ContDiffOn ℝ ∞ γ S)
    (hγ : ∀ s ∈ S, γ s = -φ s (γ s))
    (hdet : ∀ s ∈ S, (dataProjMatrix m s (deriv (fun r ↦ φ r (γ r)) s)).det ≠ 0)
    (n : ℕ) {σ : ℝ} (hσ : σ ∈ S) :
    dataProjNth m n (fun s ↦ φ s (γ s)) (fun s ↦ ψ s (γ s)) σ =
      ∑ k ∈ Finset.range (n + 1),
        ((0 - γ σ) ^ k / (k.factorial : ℝ)) •
          ![iteratedDeriv k (fun τ ↦ φ σ τ) (γ σ), iteratedDeriv k (fun τ ↦ ψ σ τ) (γ σ)] := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [hrange, Finset.sum_insert hnotmem, dataProjNth_def]
  have h0 :
      ((0 - γ σ) ^ 0 / ((0 : ℕ).factorial : ℝ)) •
          ![iteratedDeriv 0 (fun τ ↦ φ σ τ) (γ σ), iteratedDeriv 0 (fun τ ↦ ψ σ τ) (γ σ)] =
        ![φ σ (γ σ), ψ σ (γ σ)] := by
    simp
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub : 0 - γ σ = φ σ (γ σ) := by
    have hγσ := hγ σ hσ
    linarith
  rw [hsub,
    dataProjIter_eq_iteratedDeriv_tau hW hS hSW hψ hφ hhyp hγ_smooth hγ hdet k hσ]

private lemma abs_sub_scalar_taylor_zero_le
    {f : ℝ → ℝ} {τ₀ M : ℝ} (n : ℕ) (hM0 : 0 ≤ M)
    (hsmooth : ∀ τ ∈ Set.uIcc τ₀ 0, ContDiffAt ℝ ∞ f τ)
    (hbound : ∀ τ ∈ Set.uIcc τ₀ 0, |iteratedDeriv (n + 1) f τ| ≤ M) :
    |f 0 - ∑ k ∈ Finset.range (n + 1), ((0 - τ₀) ^ k / (k.factorial : ℝ)) *
        iteratedDeriv k f τ₀| ≤
      M * |τ₀| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hτ₀ : τ₀ = 0
  · subst hτ₀
    have hsum :
        (∑ k ∈ Finset.range (n + 1),
            ((0 - (0 : ℝ)) ^ k / (k.factorial : ℝ)) * iteratedDeriv k f 0) = f 0 := by
      rw [Finset.sum_range_succ']
      simp
    rw [hsum, sub_self, abs_zero]
    positivity
  · have hf_on : ContDiffOn ℝ (n + 1) f (Set.uIcc τ₀ 0) :=
      fun τ hτ ↦ ((hsmooth τ hτ).of_le (by simp)).contDiffWithinAt
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hτ₀ hf_on
    have hu : UniqueDiffOn ℝ (Set.uIcc τ₀ 0) := uniqueDiffOn_uIcc hτ₀
    have hτ₀_mem : τ₀ ∈ Set.uIcc τ₀ 0 := Set.left_mem_uIcc
    have htaylor_eq :
        taylorWithinEval f n (Set.uIcc τ₀ 0) τ₀ 0 =
          ∑ k ∈ Finset.range (n + 1),
            ((0 - τ₀) ^ k / (k.factorial : ℝ)) * iteratedDeriv k f τ₀ := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfk : ContDiffAt ℝ k f τ₀ := (hsmooth τ₀ hτ₀_mem).of_le (by simp)
      have hderiv_eq : iteratedDerivWithin k f (Set.uIcc τ₀ 0) τ₀ = iteratedDeriv k f τ₀ := by
        rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv hu hfk hτ₀_mem]
      rw [hderiv_eq, smul_eq_mul, div_eq_inv_mul]
    rw [htaylor_eq] at hrem
    rw [hrem, abs_div, abs_mul]
    have hξ_mem : ξ ∈ Set.uIcc τ₀ 0 := Set.uIoo_subset_uIcc_self hξ
    have hpow : |(0 - τ₀) ^ (n + 1)| = |τ₀| ^ (n + 1) := by
      rw [zero_sub, abs_pow, abs_neg]
    have hfact_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    rw [hpow, abs_of_pos hfact_pos]
    gcongr
    exact hbound ξ hξ_mem

/-- Quantitative Lagrange Taylor remainder bound for the `n`-th order repaired hodograph data
projection `dataProjNth` on `[min (γ σ) 0, max (γ σ) 0]`. -/
theorem abs_sub_dataProjNth_le
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {γ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hSW : ∀ s ∈ S, (s, γ s) ∈ W)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) W)
    (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) W)
    (hhyp : SatisfiesHodographSystemOn m ψ φ W)
    (hγ_smooth : ContDiffOn ℝ ∞ γ S)
    (hγ : ∀ s ∈ S, γ s = -φ s (γ s))
    (hdet : ∀ s ∈ S, (dataProjMatrix m s (deriv (fun r ↦ φ r (γ r)) s)).det ≠ 0)
    (n : ℕ) {σ : ℝ} (hσ : σ ∈ S)
    (hseg : ∀ τ ∈ Set.Icc (min (γ σ) 0) (max (γ σ) 0), (σ, τ) ∈ W)
    {Mφ Mψ : ℝ} (hMφ0 : 0 ≤ Mφ) (hMψ0 : 0 ≤ Mψ)
    (hMφ : ∀ τ ∈ Set.Icc (min (γ σ) 0) (max (γ σ) 0),
      |iteratedDeriv (n + 1) (fun τ' ↦ φ σ τ') τ| ≤ Mφ)
    (hMψ : ∀ τ ∈ Set.Icc (min (γ σ) 0) (max (γ σ) 0),
      |iteratedDeriv (n + 1) (fun τ' ↦ ψ σ τ') τ| ≤ Mψ) :
    |φ σ 0 - dataProjNth m n (fun s ↦ φ s (γ s)) (fun s ↦ ψ s (γ s)) σ 0| ≤
        Mφ * |φ σ (γ σ)| ^ (n + 1) / ((n + 1).factorial : ℝ) ∧
      |ψ σ 0 - dataProjNth m n (fun s ↦ φ s (γ s)) (fun s ↦ ψ s (γ s)) σ 1| ≤
        Mψ * |φ σ (γ σ)| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have htaylor :=
    dataProjNth_eq_taylor_sum hW hS hSW hψ hφ hhyp hγ_smooth hγ hdet n hσ
  have hφ_slice : ∀ τ ∈ Set.uIcc (γ σ) 0, ContDiffAt ℝ ∞ (fun τ' ↦ φ σ τ') τ := by
    intro τ hτ
    have hq : (σ, τ) ∈ W := hseg τ hτ
    have hfun : Function.uncurry φ = fun q : ℝ × ℝ ↦ φ q.1 q.2 :=
      funext fun ⟨_, _⟩ ↦ Function.uncurry_apply_pair φ _ _
    have h2d : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ φ q.1 q.2) (σ, τ) :=
      hfun ▸ (hφ (σ, τ) hq).contDiffAt (hW.mem_nhds hq)
    simpa [Function.comp_def] using h2d.comp τ (contDiffAt_const.prodMk contDiffAt_id)
  have hψ_slice : ∀ τ ∈ Set.uIcc (γ σ) 0, ContDiffAt ℝ ∞ (fun τ' ↦ ψ σ τ') τ := by
    intro τ hτ
    have hq : (σ, τ) ∈ W := hseg τ hτ
    have hfun : Function.uncurry ψ = fun q : ℝ × ℝ ↦ ψ q.1 q.2 :=
      funext fun ⟨_, _⟩ ↦ Function.uncurry_apply_pair ψ _ _
    have h2d : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ ψ q.1 q.2) (σ, τ) :=
      hfun ▸ (hψ (σ, τ) hq).contDiffAt (hW.mem_nhds hq)
    simpa [Function.comp_def] using h2d.comp τ (contDiffAt_const.prodMk contDiffAt_id)
  have habs_γ : |γ σ| = |φ σ (γ σ)| := by
    conv_lhs => rw [hγ σ hσ]
    exact abs_neg (φ σ (γ σ))
  have hc0 :
      dataProjNth m n (fun s ↦ φ s (γ s)) (fun s ↦ ψ s (γ s)) σ 0 =
        ∑ k ∈ Finset.range (n + 1),
          ((0 - γ σ) ^ k / (k.factorial : ℝ)) *
            iteratedDeriv k (fun τ ↦ φ σ τ) (γ σ) := by
    rw [htaylor, Finset.sum_apply]
    rfl
  have hc1 :
      dataProjNth m n (fun s ↦ φ s (γ s)) (fun s ↦ ψ s (γ s)) σ 1 =
        ∑ k ∈ Finset.range (n + 1),
          ((0 - γ σ) ^ k / (k.factorial : ℝ)) *
            iteratedDeriv k (fun τ ↦ ψ σ τ) (γ σ) := by
    rw [htaylor, Finset.sum_apply]
    rfl
  rw [hc0, hc1, ← habs_γ]
  exact ⟨abs_sub_scalar_taylor_zero_le n hMφ0 hφ_slice hMφ,
    abs_sub_scalar_taylor_zero_le n hMψ0 hψ_slice hMψ⟩

/-- Exactness of the `n`-th order repaired hodograph data projection when the `(n + 1)`-st
`τ`-derivatives of `φ` and `ψ` vanish on `Set.uIcc (γ σ) 0`: `dataProjNth` recovers the exact
`τ = 0` Cauchy data `(φ(σ, 0), ψ(σ, 0))`. -/
theorem dataProjNth_eq_tau_zero_of_iteratedDeriv_eq_zero
    {m : ℝ} {ψ φ : ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {γ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hSW : ∀ s ∈ S, (s, γ s) ∈ W)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) W)
    (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) W)
    (hhyp : SatisfiesHodographSystemOn m ψ φ W)
    (hγ_smooth : ContDiffOn ℝ ∞ γ S)
    (hγ : ∀ s ∈ S, γ s = -φ s (γ s))
    (hdet : ∀ s ∈ S, (dataProjMatrix m s (deriv (fun r ↦ φ r (γ r)) s)).det ≠ 0)
    (n : ℕ) {σ : ℝ} (hσ : σ ∈ S)
    (hseg : ∀ τ ∈ Set.uIcc (γ σ) 0, (σ, τ) ∈ W)
    (hvanish : ∀ τ ∈ Set.uIcc (γ σ) 0,
      iteratedDeriv (n + 1) (fun τ' ↦ φ σ τ') τ = 0 ∧
        iteratedDeriv (n + 1) (fun τ' ↦ ψ σ τ') τ = 0) :
    dataProjNth m n (fun s ↦ φ s (γ s)) (fun s ↦ ψ s (γ s)) σ = ![φ σ 0, ψ σ 0] := by
  have hbound :=
    abs_sub_dataProjNth_le hW hS hSW hψ hφ hhyp hγ_smooth hγ hdet n hσ hseg
      (Mφ := 0) (Mψ := 0) le_rfl le_rfl
      (fun τ hτ ↦ by rw [(hvanish τ hτ).1, abs_zero])
      (fun τ hτ ↦ by rw [(hvanish τ hτ).2, abs_zero])
  simp only [zero_mul, zero_div, abs_nonpos_iff, sub_eq_zero] at hbound
  ext i
  fin_cases i
  · exact hbound.1.symm
  · exact hbound.2.symm

end JetRecursionAndTaylorProjection

section PrintedFormulaCounterexample

private noncomputable def linEquiv2D {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let det := a * d - b * c
  let f₁ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let f₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((d / det) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-b / det) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-c / det) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a / det) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  ContinuousLinearEquiv.equivOfInverse f₁ f₂
    (fun ⟨x, y⟩ ↦ by
      have hdet' : det ≠ 0 := hdet
      ext <;>
        simp only [f₁, f₂, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
        field_simp [hdet'] <;> dsimp only [det] <;> ring)
    (fun ⟨x, y⟩ ↦ by
      have hdet' : det ≠ 0 := hdet
      ext <;>
        simp only [f₁, f₂, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] <;>
        field_simp [hdet'] <;> dsimp only [det] <;> ring)

private lemma cgtInverse_hasFDerivAt_equiv {ψ φ : ℝ → ℝ → ℝ} {σ τ : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψ) (σ, τ))
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (σ, τ))
    (hjac : cgtInverseJacobian ψ φ σ τ ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt (cgtInverse ψ φ) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (σ, τ) := by
  let x_σ := 1 - deriv (fun σ' ↦ ψ σ' τ) σ + φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ
  let x_τ := -deriv (fun τ' ↦ ψ σ τ') τ + φ σ τ * deriv (fun τ' ↦ φ σ τ') τ
  let t_σ := deriv (fun σ' ↦ φ σ' τ) σ
  let t_τ := 1 + deriv (fun τ' ↦ φ σ τ') τ
  have hdet : x_σ * t_τ - x_τ * t_σ ≠ 0 := by
    simpa [cgtInverseJacobian_def, x_σ, x_τ, t_σ, t_τ] using hjac
  refine ⟨linEquiv2D hdet, ?_⟩
  have hψ_clm := hasFDerivAt_uncurry hψ
  have hφ_clm := hasFDerivAt_uncurry hφ
  have hφ_sq : HasFDerivAt (fun q : ℝ × ℝ ↦ φ q.1 q.2 ^ 2 / 2)
      ((φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (φ σ τ * deriv (fun τ' ↦ φ σ τ') τ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, τ) := by
    have hpow := (hasDerivAt_pow 2 (φ σ τ)).div_const 2
    have hcomp0 := hpow.comp_hasFDerivAt (σ, τ) hφ_clm
    have hcomp : HasFDerivAt (fun q : ℝ × ℝ ↦ φ q.1 q.2 ^ 2 / 2)
        (((2 : ℕ) * φ σ τ ^ (2 - 1) / 2) •
          (deriv (fun σ' ↦ φ σ' τ) σ • ContinuousLinearMap.fst ℝ ℝ ℝ +
            deriv (fun τ' ↦ φ σ τ') τ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (σ, τ) := by
      simpa [Function.comp_def] using hcomp0
    have heq : ((2 : ℕ) * φ σ τ ^ (2 - 1) / 2) •
        (deriv (fun σ' ↦ φ σ' τ) σ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          deriv (fun τ' ↦ φ σ τ') τ • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (φ σ τ * deriv (fun τ' ↦ φ σ τ') τ) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp; ring
    exact heq ▸ hcomp
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 - ψ q.1 q.2 + φ q.1 q.2 ^ 2 / 2)
      (x_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + x_τ • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, τ) := by
    have heq : ContinuousLinearMap.fst ℝ ℝ ℝ -
        (deriv (fun σ' ↦ ψ σ' τ) σ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          deriv (fun τ' ↦ ψ σ τ') τ • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        ((φ σ τ * deriv (fun σ' ↦ φ σ' τ) σ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (φ σ τ * deriv (fun τ' ↦ φ σ τ') τ) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        x_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + x_τ • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [x_σ, x_τ]; ring
    exact heq ▸ ((hasFDerivAt_fst.fun_sub hψ_clm).fun_add hφ_sq)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 + φ q.1 q.2)
      (t_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + t_τ • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, τ) := by
    have heq : ContinuousLinearMap.snd ℝ ℝ ℝ +
        (deriv (fun σ' ↦ φ σ' τ) σ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          deriv (fun τ' ↦ φ σ τ') τ • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        t_σ • ContinuousLinearMap.fst ℝ ℝ ℝ + t_τ • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [t_σ, t_τ]; ring
    exact heq ▸ (hasFDerivAt_snd.fun_add hφ_clm)
  exact h1.prodMk h2

private lemma contDiffOn_deriv_of_isOpen {g : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hg : ContDiffOn ℝ ∞ g S) : ContDiffOn ℝ ∞ (deriv g) S := by
  have hd : ContDiffOn ℝ ∞ (derivWithin g S) S :=
    hg.derivWithin hS.uniqueDiffOn (by simp)
  exact hd.congr fun s hs ↦ (derivWithin_of_isOpen hS hs).symm

private lemma contDiffOn_dataProjIterPrinted
    {m : ℝ} {φ_phys : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hφ_phys : ContDiffOn ℝ ∞ φ_phys S)
    {V : ℝ → (Fin 2 → ℝ)}
    (hV0 : ContDiffOn ℝ ∞ (fun s ↦ V s 0) S)
    (hV1 : ContDiffOn ℝ ∞ (fun s ↦ V s 1) S) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun s ↦ dataProjIterPrinted m φ_phys k V s 0) S ∧
      ContDiffOn ℝ ∞ (fun s ↦ dataProjIterPrinted m φ_phys k V s 1) S := by
  induction k with
  | zero =>
    exact ⟨hV0, hV1⟩
  | succ k ih =>
    rcases ih with ⟨hk0, hk1⟩
    have hdφ : ContDiffOn ℝ ∞ (deriv φ_phys) S := contDiffOn_deriv_of_isOpen hS hφ_phys
    have hdk0 : ContDiffOn ℝ ∞ (deriv fun s ↦ dataProjIterPrinted m φ_phys k V s 0) S :=
      contDiffOn_deriv_of_isOpen hS hk0
    have hdk1 : ContDiffOn ℝ ∞ (deriv fun s ↦ dataProjIterPrinted m φ_phys k V s 1) S :=
      contDiffOn_deriv_of_isOpen hS hk1
    have hstep0 : (fun s ↦ dataProjIterPrinted m φ_phys (k + 1) V s 0) =
        fun s ↦ -deriv (fun r ↦ dataProjIterPrinted m φ_phys k V r 1) s +
          deriv φ_phys s *
            (-(m / (m + 1)) * s * deriv (fun r ↦ dataProjIterPrinted m φ_phys k V r 0) s -
              dataProjIterPrinted m φ_phys k V s 0) := by
      ext s
      simp [dataProjIterPrinted_succ, dataProjMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    have hstep1 : (fun s ↦ dataProjIterPrinted m φ_phys (k + 1) V s 1) =
        fun s ↦ (m / (m + 1)) * s * deriv φ_phys s *
            (-deriv (fun r ↦ dataProjIterPrinted m φ_phys k V r 1) s) +
          (-(m / (m + 1)) * s * deriv (fun r ↦ dataProjIterPrinted m φ_phys k V r 0) s -
            dataProjIterPrinted m φ_phys k V s 0) := by
      ext s
      simp [dataProjIterPrinted_succ, dataProjMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    rw [hstep0, hstep1]
    refine ⟨?_, ?_⟩
    · exact hdk1.neg.add (hdφ.mul (((contDiffOn_const.mul contDiffOn_id).mul hdk0).sub hk0))
    · exact (((contDiffOn_const.mul contDiffOn_id).mul hdφ).mul hdk1.neg).add
        (((contDiffOn_const.mul contDiffOn_id).mul hdk0).sub hk0)

private lemma iteratedDeriv_ce_phi_eq_zero (σ : ℝ) :
    ∀ k ≥ 3, ∀ τ : ℝ,
      iteratedDeriv k (fun τ' : ℝ ↦ (1 / 4 : ℝ) * (σ - 1 / 2) + (3 / 16) * τ' ^ 2) τ = 0 := by
  let f : ℝ → ℝ := fun τ' ↦ (1 / 4 : ℝ) * (σ - 1 / 2) + (3 / 16) * τ' ^ 2
  have hd1 : deriv f = fun τ' : ℝ ↦ (3 / 8) * τ' := by
    ext τ'
    have h : HasDerivAt f (0 + (3 / 16) * (2 * τ' ^ 1)) τ' :=
      (hasDerivAt_const τ' ((1 / 4 : ℝ) * (σ - 1 / 2))).add
        ((hasDerivAt_pow 2 τ').const_mul (3 / 16))
    rw [h.deriv]
    ring
  have hd2 : deriv (deriv f) = fun _ : ℝ ↦ (3 / 8 : ℝ) := by
    rw [hd1]
    ext τ'
    have h : HasDerivAt (fun r : ℝ ↦ (3 / 8) * r) ((3 / 8) * 1) τ' :=
      (hasDerivAt_id τ').const_mul (3 / 8)
    rw [h.deriv]
    ring
  have hd3 : iteratedDeriv 3 f = fun _ : ℝ ↦ (0 : ℝ) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd2]
    ext τ'
    exact deriv_const τ' (3 / 8 : ℝ)
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  clear hk
  induction d with
  | zero =>
    intro τ
    simpa [f] using congrFun hd3 τ
  | succ d ih =>
    intro τ
    have hfn : iteratedDeriv (d + 3) f = fun _ : ℝ ↦ (0 : ℝ) := funext ih
    rw [show d + 1 + 3 = (d + 3) + 1 by omega, iteratedDeriv_succ, hfn, deriv_const]

private lemma iteratedDeriv_ce_psi_eq_zero (σ : ℝ) :
    ∀ k ≥ 4, ∀ τ : ℝ,
      iteratedDeriv k
        (fun τ' : ℝ ↦ -(3 / 8 : ℝ) * σ * τ' + (1 / 8) * τ' - (1 / 16) * τ' ^ 3) τ = 0 := by
  let g : ℝ → ℝ := fun τ' ↦ -(3 / 8 : ℝ) * σ * τ' + (1 / 8) * τ' - (1 / 16) * τ' ^ 3
  have hd1 : deriv g = fun τ' : ℝ ↦ (-(3 / 8 : ℝ) * σ + 1 / 8) - (3 / 16) * τ' ^ 2 := by
    ext τ'
    have h : HasDerivAt g
        ((-(3 / 8 : ℝ) * σ * 1 + (1 / 8) * 1) - (1 / 16) * (3 * τ' ^ 2)) τ' :=
      (((hasDerivAt_id τ').const_mul (-(3 / 8 : ℝ) * σ)).add
        ((hasDerivAt_id τ').const_mul (1 / 8))).sub
        ((hasDerivAt_pow 3 τ').const_mul (1 / 16))
    rw [h.deriv]
    ring
  have hd2 : deriv (deriv g) = fun τ' : ℝ ↦ -(3 / 8 : ℝ) * τ' := by
    rw [hd1]
    ext τ'
    have h : HasDerivAt (fun r : ℝ ↦ (-(3 / 8 : ℝ) * σ + 1 / 8) - (3 / 16) * r ^ 2)
        (0 - (3 / 16) * (2 * τ' ^ 1)) τ' :=
      (hasDerivAt_const τ' (-(3 / 8 : ℝ) * σ + 1 / 8)).sub
        ((hasDerivAt_pow 2 τ').const_mul (3 / 16))
    rw [h.deriv]
    ring
  have hd3 : deriv (deriv (deriv g)) = fun _ : ℝ ↦ -(3 / 8 : ℝ) := by
    rw [hd2]
    ext τ'
    have h : HasDerivAt (fun r : ℝ ↦ -(3 / 8 : ℝ) * r) (-(3 / 8 : ℝ) * 1) τ' :=
      (hasDerivAt_id τ').const_mul (-(3 / 8 : ℝ))
    rw [h.deriv]
    ring
  have hd4 : iteratedDeriv 4 g = fun _ : ℝ ↦ (0 : ℝ) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
      show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd3]
    ext τ'
    exact deriv_const τ' (-(3 / 8 : ℝ))
  intro k hk
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 4 := ⟨k - 4, by omega⟩
  clear hk
  induction d with
  | zero =>
    intro τ
    simpa [g] using congrFun hd4 τ
  | succ d ih =>
    intro τ
    have hfn : iteratedDeriv (d + 4) g = fun _ : ℝ ↦ (0 : ℝ) := funext ih
    rw [show d + 1 + 4 = (d + 4) + 1 by omega, iteratedDeriv_succ, hfn, deriv_const]

/-- Explicit smooth `m = 1` hodograph wave satisfying all standing model assumptions (positive bay
exponent, smooth hodograph solution, non-zero initial velocity on an open wet interval, strictly
positive inverse Carrier–Greenspan Jacobian, and local `C^∞` invertibility onto a positive-depth
physical shallow water solution) for which the repaired projection `dataProjNth` recovers
`(φ(σ, 0), ψ(σ, 0))` identically for all `n ≥ 3`, whereas `dataProjNthPrinted` fails for every
`n ≥ 1`. -/
theorem erratum_dataProjNthPrinted_counterexample :
    let m : ℝ := 1
    let φ : ℝ → ℝ → ℝ := fun σ τ ↦ (1 / 4) * (σ - 1 / 2) + (3 / 16) * τ ^ 2
    let ψ : ℝ → ℝ → ℝ := fun σ τ ↦ -(3 / 8) * σ * τ + (1 / 8) * τ - (1 / 16) * τ ^ 3
    let S : Set ℝ := Set.Ioo 0 1
    let U : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo (-1) 1
    let γ : ℝ → ℝ := fun σ ↦ (8 / 3) * (Real.sqrt (1 - (3 / 16) * (σ - 1 / 2)) - 1)
    let φ_phys : ℝ → ℝ := fun s ↦ φ s (γ s)
    let ψ_phys : ℝ → ℝ := fun s ↦ ψ s (γ s)
    0 < m ∧
      ContDiff ℝ ∞ (Function.uncurry ψ) ∧
      ContDiff ℝ ∞ (Function.uncurry φ) ∧
      (∀ σ τ, SatisfiesHodographSystemAt m ψ φ σ τ) ∧
      (1 / 2 : ℝ) ∈ S ∧
      ContDiffOn ℝ ∞ γ S ∧
      (∀ s ∈ S, (s, γ s) ∈ U) ∧
      (∀ s ∈ S, γ s = -φ s (γ s)) ∧
      γ (1 / 2) = 0 ∧
      (∀ s ∈ S, s ≠ 1 / 2 → φ_phys s ≠ 0) ∧
      (∀ q ∈ U, 0 < cgtInverseJacobian ψ φ q.1 q.2) ∧
      (∃ (Ω : Set (ℝ × ℝ)) (η u : ℝ → ℝ → ℝ),
        IsOpen Ω ∧
          ((1 / 2 : ℝ), (0 : ℝ)) ∈ Ω ∧
          ContDiffOn ℝ ∞ (Function.uncurry η) Ω ∧
          ContDiffOn ℝ ∞ (Function.uncurry u) Ω ∧
          (∀ p ∈ Ω, 0 < totalWaterDepth η p.1 p.2) ∧
          (∀ p ∈ Ω, cgtForward η u p ∈ U ∧
            cgtInverse ψ φ (cgtForward η u p) = p ∧
            u p.1 p.2 = φ (cgtForward η u p).1 (cgtForward η u p).2 ∧
            η p.1 p.2 = etaFromHodograph ψ φ (cgtForward η u p).1 (cgtForward η u p).2 ∧
            0 < cgtForwardJacobian η u p.1 p.2 ∧
            0 < cgtInverseJacobian ψ φ (cgtForward η u p).1 (cgtForward η u p).2) ∧
          SatisfiesShallowWaterOn m η u Ω) ∧
      (∀ n ≥ 3, ∀ σ ∈ S, dataProjNth m n φ_phys ψ_phys σ = ![φ σ 0, ψ σ 0]) ∧
      (∀ n ≥ 1,
        deriv (fun s ↦ dataProjNthPrinted m n φ_phys ψ_phys s 0) (1 / 2) = 31 / 128 ∧
          deriv (fun s ↦ φ s 0) (1 / 2) = 1 / 4 ∧
          ∃ σ ∈ S, 0 < σ ∧ φ_phys σ ≠ 0 ∧
            dataProjNthPrinted m n φ_phys ψ_phys σ ≠ ![φ σ 0, ψ σ 0]) := by
  intro m φ ψ S U γ φ_phys ψ_phys
  have hm_pos : 0 < m := by norm_num [m]
  have hψ_smooth : ContDiff ℝ ∞ (Function.uncurry ψ) := by
    have hfun : Function.uncurry ψ =
        fun q : ℝ × ℝ ↦ -(3 / 8 : ℝ) * q.1 * q.2 + (1 / 8) * q.2 - (1 / 16) * q.2 ^ 3 :=
      funext fun ⟨_, _⟩ ↦ rfl
    rw [hfun]
    fun_prop
  have hφ_smooth : ContDiff ℝ ∞ (Function.uncurry φ) := by
    have hfun : Function.uncurry φ =
        fun q : ℝ × ℝ ↦ (1 / 4 : ℝ) * (q.1 - 1 / 2) + (3 / 16) * q.2 ^ 2 :=
      funext fun ⟨_, _⟩ ↦ rfl
    rw [hfun]
    fun_prop
  have hφ_σ : ∀ σ τ, deriv (fun σ' ↦ φ σ' τ) σ = 1 / 4 := by
    intro σ τ
    have h : HasDerivAt (fun σ' ↦ (1 / 4 : ℝ) * (σ' - 1 / 2) + (3 / 16) * τ ^ 2)
        ((1 / 4 : ℝ) * (1 - 0) + 0) σ :=
      (((hasDerivAt_id σ).sub (hasDerivAt_const σ (1 / 2 : ℝ))).const_mul (1 / 4)).add
        (hasDerivAt_const σ ((3 / 16 : ℝ) * τ ^ 2))
    rw [show (fun σ' ↦ φ σ' τ) = _ from rfl, h.deriv]
    ring
  have hφ_τ : ∀ σ τ, deriv (fun τ' ↦ φ σ τ') τ = (3 / 8) * τ := by
    intro σ τ
    have h : HasDerivAt (fun τ' ↦ (1 / 4 : ℝ) * (σ - 1 / 2) + (3 / 16) * τ' ^ 2)
        (0 + (3 / 16) * (2 * τ ^ 1)) τ :=
      (hasDerivAt_const τ ((1 / 4 : ℝ) * (σ - 1 / 2))).add
        ((hasDerivAt_pow 2 τ).const_mul (3 / 16))
    rw [show (fun τ' ↦ φ σ τ') = _ from rfl, h.deriv]
    ring
  have hψ_σ : ∀ σ τ, deriv (fun σ' ↦ ψ σ' τ) σ = -(3 / 8) * τ := by
    intro σ τ
    have h : HasDerivAt
        (fun σ' ↦ -(3 / 8 : ℝ) * σ' * τ + (1 / 8) * τ - (1 / 16) * τ ^ 3)
        ((-(3 / 8 : ℝ) * 1) * τ + 0 - 0) σ :=
      ((((hasDerivAt_id σ).const_mul (-(3 / 8 : ℝ))).mul_const τ).add
        (hasDerivAt_const σ ((1 / 8 : ℝ) * τ))).sub
        (hasDerivAt_const σ ((1 / 16 : ℝ) * τ ^ 3))
    rw [show (fun σ' ↦ ψ σ' τ) = _ from rfl, h.deriv]
    ring
  have hψ_τ : ∀ σ τ, deriv (fun τ' ↦ ψ σ τ') τ = -(3 / 8) * σ + 1 / 8 - (3 / 16) * τ ^ 2 := by
    intro σ τ
    have h : HasDerivAt
        (fun τ' ↦ -(3 / 8 : ℝ) * σ * τ' + (1 / 8) * τ' - (1 / 16) * τ' ^ 3)
        ((-(3 / 8 : ℝ) * σ) * 1 + (1 / 8) * 1 - (1 / 16) * (3 * τ ^ 2)) τ :=
      (((hasDerivAt_id τ).const_mul (-(3 / 8 : ℝ) * σ)).add
        ((hasDerivAt_id τ).const_mul (1 / 8))).sub
        ((hasDerivAt_pow 3 τ).const_mul (1 / 16))
    rw [show (fun τ' ↦ ψ σ τ') = _ from rfl, h.deriv]
    ring
  have hhyp : ∀ σ τ, SatisfiesHodographSystemAt m ψ φ σ τ := by
    intro σ τ
    rw [satisfiesHodographSystemAt_def, hψ_τ, hφ_σ, hφ_τ, hψ_σ]
    dsimp [m, φ]
    constructor <;> ring
  have hhalf_S : (1 / 2 : ℝ) ∈ S := by norm_num [S]
  have hS_open : IsOpen S := isOpen_Ioo
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hrad_pos : ∀ s ∈ S, 0 < 1 - (3 / 16 : ℝ) * (s - 1 / 2) := by
    rintro s ⟨hs0, hs1⟩
    linarith
  have hγ_smooth : ContDiffOn ℝ ∞ γ S := by
    have hrad : ContDiffOn ℝ ∞ (fun s : ℝ ↦ 1 - (3 / 16 : ℝ) * (s - 1 / 2)) S :=
      contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))
    exact contDiffOn_const.mul ((hrad.sqrt fun s hs ↦ (hrad_pos s hs).ne').sub contDiffOn_const)
  have hγ_in_U : ∀ s ∈ S, (s, γ s) ∈ U := by
    rintro s ⟨hs0, hs1⟩
    refine ⟨⟨hs0, hs1⟩, ?_⟩
    set y : ℝ := 1 - (3 / 16 : ℝ) * (s - 1 / 2)
    have hy_lo : (49 / 64 : ℝ) < y := by dsimp [y]; linarith
    have hy_hi : y < (81 / 64 : ℝ) := by dsimp [y]; linarith
    have hlo_sqrt : (7 / 8 : ℝ) < Real.sqrt y := by
      have hsq : (7 / 8 : ℝ) ^ 2 < y := by linarith
      have := Real.sqrt_lt_sqrt (by positivity) hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    have hhi_sqrt : Real.sqrt y < (9 / 8 : ℝ) := by
      have hsq : y < (9 / 8 : ℝ) ^ 2 := by linarith
      have := Real.sqrt_lt_sqrt (by linarith) hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    dsimp [γ]
    change -1 < (8 / 3 : ℝ) * (Real.sqrt y - 1) ∧ (8 / 3 : ℝ) * (Real.sqrt y - 1) < 1
    constructor <;> linarith
  have hγ_eq : ∀ s ∈ S, γ s = -φ s (γ s) := by
    intro s hs
    set y : ℝ := 1 - (3 / 16 : ℝ) * (s - 1 / 2)
    have hy0 : 0 ≤ y := (hrad_pos s hs).le
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0
    have hsum : γ s + φ s (γ s) = 0 := by
      dsimp [γ, φ]
      change (8 / 3 : ℝ) * (Real.sqrt y - 1) +
          ((1 / 4 : ℝ) * (s - 1 / 2) +
            (3 / 16) * ((8 / 3 : ℝ) * (Real.sqrt y - 1)) ^ 2) = 0
      calc
        (8 / 3 : ℝ) * (Real.sqrt y - 1) +
            ((1 / 4 : ℝ) * (s - 1 / 2) +
              (3 / 16) * ((8 / 3 : ℝ) * (Real.sqrt y - 1)) ^ 2)
            = (4 / 3 : ℝ) * (Real.sqrt y ^ 2 - 1) + (1 / 4 : ℝ) * (s - 1 / 2) := by ring
        _ = (4 / 3 : ℝ) * (y - 1) + (1 / 4 : ℝ) * (s - 1 / 2) := by rw [hsq]
        _ = 0 := by dsimp [y]; ring
    linarith
  have hγ_half : γ (1 / 2) = 0 := by
    dsimp [γ]
    norm_num
  have hφ_phys_ne : ∀ s ∈ S, s ≠ 1 / 2 → φ_phys s ≠ 0 := by
    intro s hs hne h0
    have hγ0 : γ s = 0 := by
      have h := hγ_eq s hs
      dsimp [φ_phys] at h0
      linarith
    have hφ0 : φ_phys s = (1 / 4 : ℝ) * (s - 1 / 2) := by
      dsimp [φ_phys, φ]
      rw [hγ0]
      ring
    rw [hφ0] at h0
    apply hne
    linarith
  have hjac_pos : ∀ q ∈ U, 0 < cgtInverseJacobian ψ φ q.1 q.2 := by
    rintro ⟨σ, τ⟩ ⟨⟨hσ0, hσ1⟩, ⟨hτ0, hτ1⟩⟩
    rw [cgtInverseJacobian_eq_of_hodograph (hhyp σ τ), hφ_τ, hφ_σ]
    dsimp [m]
    have h1 : (5 / 8 : ℝ) < 1 + (3 / 8 : ℝ) * τ := by linarith
    nlinarith
  have hphys_swe :
      ∃ (Ω : Set (ℝ × ℝ)) (η u : ℝ → ℝ → ℝ),
        IsOpen Ω ∧
          ((1 / 2 : ℝ), (0 : ℝ)) ∈ Ω ∧
          ContDiffOn ℝ ∞ (Function.uncurry η) Ω ∧
          ContDiffOn ℝ ∞ (Function.uncurry u) Ω ∧
          (∀ p ∈ Ω, 0 < totalWaterDepth η p.1 p.2) ∧
          (∀ p ∈ Ω, cgtForward η u p ∈ U ∧
            cgtInverse ψ φ (cgtForward η u p) = p ∧
            u p.1 p.2 = φ (cgtForward η u p).1 (cgtForward η u p).2 ∧
            η p.1 p.2 = etaFromHodograph ψ φ (cgtForward η u p).1 (cgtForward η u p).2 ∧
            0 < cgtForwardJacobian η u p.1 p.2 ∧
            0 < cgtInverseJacobian ψ φ (cgtForward η u p).1 (cgtForward η u p).2) ∧
          SatisfiesShallowWaterOn m η u Ω := by
    let f : ℝ × ℝ → ℝ × ℝ := cgtInverse ψ φ
    have hf_smooth : ContDiff ℝ ∞ f := by
      have hfun : f = fun q : ℝ × ℝ ↦
          (q.1 - (-(3 / 8 : ℝ) * q.1 * q.2 + (1 / 8) * q.2 - (1 / 16) * q.2 ^ 3) +
              ((1 / 4 : ℝ) * (q.1 - 1 / 2) + (3 / 16) * q.2 ^ 2) ^ 2 / 2,
            q.2 + ((1 / 4 : ℝ) * (q.1 - 1 / 2) + (3 / 16) * q.2 ^ 2)) :=
        funext fun ⟨_, _⟩ ↦ rfl
      rw [hfun]
      fun_prop
    let q₀ : ℝ × ℝ := (1 / 2, 0)
    have hq₀_U : q₀ ∈ U := by norm_num [q₀, U]
    have hfq₀ : f q₀ = (1 / 2, 0) := by
      dsimp only [f, q₀]; rw [cgtInverse_def]; norm_num [ψ, φ]
    obtain ⟨e₀, he₀⟩ :=
      cgtInverse_hasFDerivAt_equiv
        (hψ_smooth.contDiffAt.differentiableAt (by simp))
        (hφ_smooth.contDiffAt.differentiableAt (by simp))
        (hjac_pos q₀ hq₀_U).ne'
    have hstrict := hf_smooth.contDiffAt.hasStrictFDerivAt he₀ (by simp)
    let oph := hstrict.toOpenPartialHomeomorph f
    let Ω : Set (ℝ × ℝ) := oph.target ∩ oph.symm ⁻¹' U
    have hΩ_open : IsOpen Ω := oph.isOpen_inter_preimage_symm hU_open
    have hq₀_src : q₀ ∈ oph.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hpt_Ω : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Ω := by
      refine ⟨?_, ?_⟩
      · rw [← hfq₀]
        exact hstrict.image_mem_toOpenPartialHomeomorph_target
      · change oph.symm ((1 / 2 : ℝ), (0 : ℝ)) ∈ U
        rw [← hfq₀]
        have hl : oph.symm (oph q₀) = q₀ := oph.left_inv hq₀_src
        simpa [oph] using hl.symm ▸ hq₀_U
    have hsymm_smooth : ∀ p ∈ Ω, ContDiffAt ℝ ∞ oph.symm p := by
      intro p ⟨hp_tgt, hp_pre⟩
      have hq_U : oph.symm p ∈ U := hp_pre
      obtain ⟨eq_q, heq_q⟩ :=
        cgtInverse_hasFDerivAt_equiv
          (hψ_smooth.contDiffAt.differentiableAt (by simp))
          (hφ_smooth.contDiffAt.differentiableAt (by simp))
          (hjac_pos (oph.symm p) hq_U).ne'
      exact oph.contDiffAt_symm hp_tgt heq_q hf_smooth.contDiffAt
    let u : ℝ → ℝ → ℝ := fun x t ↦ φ (oph.symm (x, t)).1 (oph.symm (x, t)).2
    let η : ℝ → ℝ → ℝ := fun x t ↦ etaFromHodograph ψ φ (oph.symm (x, t)).1 (oph.symm (x, t)).2
    have hu_smooth : ContDiffOn ℝ ∞ (Function.uncurry u) Ω := by
      intro p hp
      have hfun : Function.uncurry u = (Function.uncurry φ) ∘ oph.symm :=
        funext fun ⟨_, _⟩ ↦ rfl
      rw [hfun]
      exact (hφ_smooth.contDiffAt.comp p (hsymm_smooth p hp)).contDiffWithinAt
    have hη_smooth : ContDiffOn ℝ ∞ (Function.uncurry η) Ω := by
      have heta_smooth : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ etaFromHodograph ψ φ q.1 q.2) := by
        have hfun : (fun q : ℝ × ℝ ↦ etaFromHodograph ψ φ q.1 q.2) =
            fun q ↦ Function.uncurry ψ q - (Function.uncurry φ q) ^ 2 / 2 :=
          funext fun ⟨_, _⟩ ↦ rfl
        rw [hfun]
        exact hψ_smooth.sub ((hφ_smooth.pow 2).div_const 2)
      intro p hp
      have hfun : Function.uncurry η =
          (fun q : ℝ × ℝ ↦ etaFromHodograph ψ φ q.1 q.2) ∘ oph.symm :=
        funext fun ⟨_, _⟩ ↦ rfl
      rw [hfun]
      exact (heta_smooth.contDiffAt.comp p (hsymm_smooth p hp)).contDiffWithinAt
    have hfwd_eq_symm : ∀ p ∈ Ω, cgtForward η u p = oph.symm p := by
      rintro ⟨x, t⟩ ⟨hp_tgt, _⟩
      have hrinv : cgtInverse ψ φ (oph.symm (x, t)) = (x, t) := oph.right_inv hp_tgt
      have hkey :=
        cgtForward_cgtInverse (η := η) (u := u) (ψ := ψ) (φ := φ)
          (σ := (oph.symm (x, t)).1) (τ := (oph.symm (x, t)).2)
          (by rw [Prod.eta, hrinv]) (by rw [Prod.eta, hrinv])
      simpa [Prod.eta, hrinv] using hkey
    have hloc_inv : ∀ p ∈ Ω, ∀ᶠ q in 𝓝 (oph.symm p), cgtForward η u (cgtInverse ψ φ q) = q := by
      intro p ⟨hp_tgt, hp_pre⟩
      have hsrc : oph.symm p ∈ oph.source := oph.map_target hp_tgt
      have hopen : IsOpen (oph.source ∩ U) := oph.open_source.inter hU_open
      filter_upwards [hopen.mem_nhds ⟨hsrc, hp_pre⟩] with q ⟨hq_src, hq_U⟩
      have hfq_Ω : oph q ∈ Ω := by
        refine ⟨oph.map_source hq_src, ?_⟩
        change oph.symm (oph q) ∈ U
        rwa [oph.left_inv hq_src]
      have h1 : cgtForward η u (oph q) = oph.symm (oph q) := hfwd_eq_symm (oph q) hfq_Ω
      rw [oph.left_inv hq_src] at h1
      exact h1
    refine ⟨Ω, η, u, hΩ_open, hpt_Ω, hη_smooth, hu_smooth, ?_, ?_, ?_⟩
    · rintro ⟨x, t⟩ hp
      have hfeq := hfwd_eq_symm (x, t) hp
      have hq_U : oph.symm (x, t) ∈ U := hp.2
      have hfst : x + η x t = (oph.symm (x, t)).1 := congrArg Prod.fst hfeq
      rw [totalWaterDepth_eq, hfst]
      exact hq_U.1.1
    · rintro ⟨x, t⟩ hp
      have hfeq := hfwd_eq_symm (x, t) hp
      have hq_U : oph.symm (x, t) ∈ U := hp.2
      have hrinv : cgtInverse ψ φ (oph.symm (x, t)) = (x, t) := oph.right_inv hp.1
      have hη_diff : DifferentiableAt ℝ (Function.uncurry η) (x, t) :=
        ((hη_smooth (x, t) hp).contDiffAt (hΩ_open.mem_nhds hp)).differentiableAt (by simp)
      have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (x, t) :=
        ((hu_smooth (x, t) hp).contDiffAt (hΩ_open.mem_nhds hp)).differentiableAt (by simp)
      have hjac_prod :=
        cgtForwardJacobian_mul_cgtInverseJacobian_eq_one
          (η := η) (u := u) (ψ := ψ) (φ := φ) (x := x) (t := t)
          (σ := (oph.symm (x, t)).1) (τ := (oph.symm (x, t)).2)
          (by simpa [Prod.eta] using hrinv)
          (by simpa [Prod.eta] using hloc_inv (x, t) hp)
          hη_diff hu_diff
          (hψ_smooth.contDiffAt.differentiableAt (by simp))
          (hφ_smooth.contDiffAt.differentiableAt (by simp))
      have hijac : 0 < cgtInverseJacobian ψ φ (oph.symm (x, t)).1 (oph.symm (x, t)).2 :=
        hjac_pos (oph.symm (x, t)) hq_U
      have hfjac : 0 < cgtForwardJacobian η u x t := by nlinarith
      rw [hfeq]
      exact ⟨hq_U, hrinv, rfl, rfl, hfjac, hijac⟩
    · rintro ⟨x, t⟩ hp
      have hfeq := hfwd_eq_symm (x, t) hp
      have hq_U : oph.symm (x, t) ∈ U := hp.2
      have hrinv : cgtInverse ψ φ (oph.symm (x, t)) = (x, t) := oph.right_inv hp.1
      have hη_diff : DifferentiableAt ℝ (Function.uncurry η) (x, t) :=
        ((hη_smooth (x, t) hp).contDiffAt (hΩ_open.mem_nhds hp)).differentiableAt (by simp)
      have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (x, t) :=
        ((hu_smooth (x, t) hp).contDiffAt (hΩ_open.mem_nhds hp)).differentiableAt (by simp)
      have hijac : cgtInverseJacobian ψ φ (oph.symm (x, t)).1 (oph.symm (x, t)).2 ≠ 0 :=
        (hjac_pos (oph.symm (x, t)) hq_U).ne'
      exact (satisfiesShallowWaterAt_iff_satisfiesHodographSystemAt
        (m := m) (η := η) (u := u) (ψ := ψ) (φ := φ) (x := x) (t := t)
        (σ := (oph.symm (x, t)).1) (τ := (oph.symm (x, t)).2)
        (by simpa [Prod.eta] using hfeq)
        (by simpa [Prod.eta] using hrinv)
        (by simpa [Prod.eta] using hloc_inv (x, t) hp)
        rfl hη_diff hu_diff
        (hψ_smooth.contDiffAt.differentiableAt (by simp))
        (hφ_smooth.contDiffAt.differentiableAt (by simp))
        hijac).mpr (hhyp _ _)
  have hdet_ne : ∀ s ∈ S, (dataProjMatrix m s (deriv φ_phys s)).det ≠ 0 := by
    intro s hs
    have hγ_diff_s : DifferentiableAt ℝ γ s :=
      ((hγ_smooth s hs).contDiffAt (hS_open.mem_nhds hs)).differentiableAt (by simp)
    exact det_dataProjMatrix_ne_zero_of_cgtInverseJacobian_ne_zero
      hS_open hs hγ_eq hγ_diff_s
      (hφ_smooth.contDiffAt.differentiableAt (by simp))
      (hhyp s (γ s))
      (hjac_pos (s, γ s) (hγ_in_U s hs)).ne'
  have hexact : ∀ n ≥ 3, ∀ σ ∈ S, dataProjNth m n φ_phys ψ_phys σ = ![φ σ 0, ψ σ 0] := by
    intro n hn σ hσ
    apply dataProjNth_eq_tau_zero_of_iteratedDeriv_eq_zero
      isOpen_univ hS_open (fun s _ ↦ Set.mem_univ _)
      hψ_smooth.contDiffOn hφ_smooth.contDiffOn
      (fun q _ ↦ hhyp q.1 q.2) hγ_smooth hγ_eq hdet_ne n hσ
      (fun _ _ ↦ Set.mem_univ _)
    intro τ _
    exact ⟨iteratedDeriv_ce_phi_eq_zero σ (n + 1) (by omega) τ,
      iteratedDeriv_ce_psi_eq_zero σ (n + 1) (by omega) τ⟩
  have hfail :
      ∀ n ≥ 1,
        deriv (fun s ↦ dataProjNthPrinted m n φ_phys ψ_phys s 0) (1 / 2) = 31 / 128 ∧
          deriv (fun s ↦ φ s 0) (1 / 2) = 1 / 4 ∧
          ∃ σ ∈ S, 0 < σ ∧ φ_phys σ ≠ 0 ∧
            dataProjNthPrinted m n φ_phys ψ_phys σ ≠ ![φ σ 0, ψ σ 0] := by
    have hφ_phys_smooth : ContDiffOn ℝ ∞ φ_phys S := by
      have hcurve : ContDiffOn ℝ ∞ (fun s : ℝ ↦ (s, γ s)) S := contDiffOn_id.prodMk hγ_smooth
      exact hφ_smooth.comp_contDiffOn hcurve
    have hψ_phys_smooth : ContDiffOn ℝ ∞ ψ_phys S := by
      have hcurve : ContDiffOn ℝ ∞ (fun s : ℝ ↦ (s, γ s)) S := contDiffOn_id.prodMk hγ_smooth
      exact hψ_smooth.comp_contDiffOn hcurve
    have hγ_diff_half : DifferentiableAt ℝ γ (1 / 2) :=
      ((hγ_smooth (1 / 2) hhalf_S).contDiffAt
        (hS_open.mem_nhds hhalf_S)).differentiableAt (by simp)
    have hφ_phys_diff_half : DifferentiableAt ℝ φ_phys (1 / 2) :=
      ((hφ_phys_smooth (1 / 2) hhalf_S).contDiffAt
        (hS_open.mem_nhds hhalf_S)).differentiableAt (by simp)
    have hγ_ev_half : γ =ᶠ[𝓝 (1 / 2)] fun s ↦ -φ_phys s := by
      filter_upwards [hS_open.mem_nhds hhalf_S] with s hs using hγ_eq s hs
    have hγ_deriv_half : deriv γ (1 / 2) = -deriv φ_phys (1 / 2) := by
      rw [hγ_ev_half.deriv_eq, deriv.fun_neg]
    have hφ_phys_half : φ_phys (1 / 2) = 0 := by
      dsimp [φ_phys]
      rw [hγ_half]
      norm_num [φ]
    have hψ_phys_half : ψ_phys (1 / 2) = 0 := by
      dsimp [ψ_phys]
      rw [hγ_half]
      norm_num [ψ]
    have hdφ_half : deriv φ_phys (1 / 2) = 1 / 4 := by
      have hc :=
        deriv_comp_curve (F := φ)
          (hφ_smooth.contDiffAt.differentiableAt (by simp)) hγ_diff_half
      rw [hγ_deriv_half, hγ_half, hφ_σ, hφ_τ] at hc
      change deriv φ_phys (1 / 2) = 1 / 4 + 3 / 8 * 0 * -deriv φ_phys (1 / 2) at hc
      linarith
    have hdψ_half : deriv ψ_phys (1 / 2) = 1 / 64 := by
      have hc :=
        deriv_comp_curve (F := ψ)
          (hψ_smooth.contDiffAt.differentiableAt (by simp)) hγ_diff_half
      rw [hγ_deriv_half, hdφ_half, hγ_half, hψ_σ, hψ_τ] at hc
      change deriv ψ_phys (1 / 2) =
        -(3 / 8) * 0 + (-(3 / 8) * (1 / 2) + 1 / 8 - 3 / 16 * 0 ^ 2) * -(1 / 4) at hc
      linarith
    let V₀ : ℝ → (Fin 2 → ℝ) := fun s ↦ ![φ_phys s, ψ_phys s]
    have hiter1_half : dataProjIterPrinted m φ_phys 1 V₀ (1 / 2) 0 = -1 / 32 := by
      rw [dataProjIterPrinted_succ]
      simp only [Fin.isValue, dataProjIterPrinted_zero, dataProjMatrix_def, dataProjDelta_def,
        Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
        Fin.sum_univ_two]
      change 1 * -deriv ψ_phys (1 / 2) +
          deriv φ_phys (1 / 2) *
            (-(m / (m + 1)) * (1 / 2) * deriv φ_phys (1 / 2) - φ_phys (1 / 2)) = -1 / 32
      rw [hdψ_half, hdφ_half, hφ_phys_half]
      norm_num [m]
    have hiter_diff : ∀ k : ℕ,
        DifferentiableAt ℝ (fun s ↦ dataProjIterPrinted m φ_phys k V₀ s 0) (1 / 2) := by
      intro k
      have hk :=
        (contDiffOn_dataProjIterPrinted (m := m) (V := V₀) hS_open hφ_phys_smooth
          hφ_phys_smooth hψ_phys_smooth k).1
      exact ((hk (1 / 2) hhalf_S).contDiffAt
        (hS_open.mem_nhds hhalf_S)).differentiableAt (by simp)
    have hterm1 :
        HasDerivAt
          (fun s ↦ (φ_phys s ^ 1 / ((1 : ℕ).factorial : ℝ)) *
            dataProjIterPrinted m φ_phys 1 V₀ s 0)
          (-1 / 128) (1 / 2) := by
      have hp : HasDerivAt (fun s ↦ φ_phys s ^ 1 / ((1 : ℕ).factorial : ℝ)) (1 / 4) (1 / 2) := by
        simpa using hφ_phys_diff_half.hasDerivAt.congr_deriv hdφ_half
      have hmul := hp.mul (hiter_diff 1).hasDerivAt
      refine hmul.congr_deriv ?_
      rw [hiter1_half, hφ_phys_half]
      norm_num
    have hterm_ge2 : ∀ k ≥ 2,
        HasDerivAt
          (fun s ↦ (φ_phys s ^ k / (k.factorial : ℝ)) *
            dataProjIterPrinted m φ_phys k V₀ s 0)
          0 (1 / 2) := by
      intro k hk
      have hpow0 : φ_phys (1 / 2) ^ (k - 1) = 0 := by
        rw [hφ_phys_half]
        exact zero_pow (by omega)
      have hpowk0 : φ_phys (1 / 2) ^ k = 0 := by
        rw [hφ_phys_half]
        exact zero_pow (by omega)
      have hp : HasDerivAt (fun s ↦ φ_phys s ^ k / (k.factorial : ℝ)) 0 (1 / 2) := by
        have h1 := ((hφ_phys_diff_half.hasDerivAt.pow k).div_const (k.factorial : ℝ))
        refine h1.congr_deriv ?_
        rw [hpow0]
        ring
      have hmul := hp.mul (hiter_diff k).hasDerivAt
      refine hmul.congr_deriv ?_
      rw [hpowk0]
      ring
    have hd_target : deriv (fun s ↦ φ s 0) (1 / 2) = 1 / 4 := hφ_σ (1 / 2) 0
    intro n hn
    have hIcc_split : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1_notmem : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    have hsum_deriv :
        HasDerivAt
          (fun s ↦ ∑ k ∈ Finset.Icc 1 n,
            (φ_phys s ^ k / (k.factorial : ℝ)) * dataProjIterPrinted m φ_phys k V₀ s 0)
          (-1 / 128) (1 / 2) := by
      have htail :
          HasDerivAt
            (fun s ↦ ∑ k ∈ Finset.Icc 2 n,
              (φ_phys s ^ k / (k.factorial : ℝ)) * dataProjIterPrinted m φ_phys k V₀ s 0)
            (∑ k ∈ Finset.Icc 2 n, (0 : ℝ)) (1 / 2) :=
        HasDerivAt.fun_sum fun k hk ↦ hterm_ge2 k (Finset.mem_Icc.mp hk).1
      have hcomb :
          (fun s ↦ ∑ k ∈ Finset.Icc 1 n,
              (φ_phys s ^ k / (k.factorial : ℝ)) * dataProjIterPrinted m φ_phys k V₀ s 0) =
            fun s ↦
              (φ_phys s ^ 1 / ((1 : ℕ).factorial : ℝ)) * dataProjIterPrinted m φ_phys 1 V₀ s 0 +
                ∑ k ∈ Finset.Icc 2 n,
                  (φ_phys s ^ k / (k.factorial : ℝ)) * dataProjIterPrinted m φ_phys k V₀ s 0 := by
        ext s
        rw [hIcc_split, Finset.sum_insert h1_notmem]
      rw [hcomb]
      refine (hterm1.fun_add htail).congr_deriv ?_
      simp
    have hprinted_deriv :
        deriv (fun s ↦ dataProjNthPrinted m n φ_phys ψ_phys s 0) (1 / 2) = 31 / 128 := by
      have h0_eq :
          (fun s ↦ dataProjNthPrinted m n φ_phys ψ_phys s 0) =
            fun s ↦ φ_phys s +
              ∑ k ∈ Finset.Icc 1 n,
                (φ_phys s ^ k / (k.factorial : ℝ)) *
                  dataProjIterPrinted m φ_phys k V₀ s 0 := by
        ext s
        simp [dataProjNthPrinted_def, Finset.sum_apply, V₀]
      rw [h0_eq]
      have htot := (hφ_phys_diff_half.hasDerivAt.congr_deriv hdφ_half).fun_add hsum_deriv
      rw [htot.deriv]
      norm_num
    refine ⟨hprinted_deriv, hd_target, ?_⟩
    by_contra! h_all_eq
    have hev_eq :
        (fun s ↦ dataProjNthPrinted m n φ_phys ψ_phys s 0) =ᶠ[𝓝 (1 / 2)]
          fun s ↦ φ s 0 := by
      filter_upwards [hS_open.mem_nhds hhalf_S] with s hs
      by_cases hs_half : s = 1 / 2
      · subst hs_half
        have hsum0 :
            (∑ k ∈ Finset.Icc 1 n,
              (φ_phys (1 / 2) ^ k / (k.factorial : ℝ)) *
                dataProjIterPrinted m φ_phys k V₀ (1 / 2) 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [hφ_phys_half, zero_pow (by omega), zero_div, zero_mul]
        have hlhs :
            dataProjNthPrinted m n φ_phys ψ_phys (1 / 2) 0 =
              φ_phys (1 / 2) +
                ∑ k ∈ Finset.Icc 1 n,
                  (φ_phys (1 / 2) ^ k / (k.factorial : ℝ)) *
                    dataProjIterPrinted m φ_phys k V₀ (1 / 2) 0 := by
          rw [dataProjNthPrinted_def]
          simp only [Fin.isValue, Pi.add_apply, Matrix.cons_val_zero, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          rfl
        rw [hlhs, hsum0, hφ_phys_half]
        norm_num [φ]
      · have hvec := h_all_eq s hs hs.1 (hφ_phys_ne s hs hs_half)
        exact congrFun hvec 0
    have hcontr : (31 / 128 : ℝ) = 1 / 4 := by
      rw [← hprinted_deriv, hev_eq.deriv_eq, hd_target]
    norm_num at hcontr
  exact ⟨hm_pos, hψ_smooth, hφ_smooth, hhyp, hhalf_S, hγ_smooth, hγ_in_U, hγ_eq, hγ_half,
    hφ_phys_ne, hjac_pos, hphys_swe, hexact, hfail⟩

end PrintedFormulaCounterexample

end Papers.arxiv_2502_07793
