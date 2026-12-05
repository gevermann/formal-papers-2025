module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Auroy, Pavlos Protopapas, "One-Shot
   Transfer Learning for Nonlinear PDEs with Perturbative PINNs", arXiv:2511.11137 (v1),
   https://arxiv.org/abs/2511.11137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FisherKPP.Nonlinearity
public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2511_11137.InitialProfiles
public import Papers.arxiv_2511_11137.PerturbativePDE

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Nonlinear PDE Families and Perturbative Hierarchies

This module formalizes, under standard Lean axioms, the canonical nonlinear partial differential
equation families, equilibrium characterizations, explicit non-constant space-time perturbative
hierarchy solutions, quantitative $O(|\varepsilon|^2)$ residual bounds, and derivative-dependent
viscous Burgers extensions studied in Samuel Auroy and Pavlos Protopapas, *One-Shot Transfer
Learning for Nonlinear PDEs with Perturbative PINNs* (`arXiv:2511.11137v1`).

## Main declarations

* `Papers.«arxiv-2511.11137».kppLinearOp`, `Papers.«arxiv-2511.11137».kppPolyCoeff`,
  `Papers.«arxiv-2511.11137».kppFisherResidual`, and `Papers.«arxiv-2511.11137».kppReaction`:
  reaction--diffusion linear operator $\mathcal{D} = \partial_t - D \partial_{xx}$, generalized
  KPP--Fisher polynomial coefficients for $P(u) = -u^{n_1} + u^{n_1 + n_2}$, pointwise residual
  reduction (`nonlinearPDEResidual_kppFisher_eq`), perturbation-specification bounds on all four
  benchmark configurations, spatially homogeneous equilibrium characterizations
  (`kppFisher_nonneg_const_sol_iff`, `kppFisher_real_const_sol_iff_of_odd`), and the canonical
  bridge to `TauCeti.PDE.IsFisherKPP` (`isFisherKPP_kppReaction`, `kppDerivZero_kppReaction`,
  `kppMinimalSpeed_kppReaction`, and sharpness `not_isFisherKPP_kppReaction_of_two_le`).
* `Papers.«arxiv-2511.11137».kppTrigMode` and `Papers.«arxiv-2511.11137».kppPolyMode`: explicit
  smooth non-constant space-time solutions of the first-order KPP--Fisher perturbative hierarchy
  with trigonometric--exponential and polynomial modes, initial/Dirichlet boundary properties, and
  quantitative $O(|\varepsilon|^2)$ nonlinear residual bounds on $[0, 2] \times [0, 1]$.
* `Papers.«arxiv-2511.11137».waveLinearOp`, `Papers.«arxiv-2511.11137».cubicWavePolyCoeff`,
  `Papers.«arxiv-2511.11137».waveCauchyMode`, and `Papers.«arxiv-2511.11137».waveSpacetimeMode`:
  d'Alembert wave operator $\mathcal{D} = \partial_{tt} - c^2 \partial_{xx}$, cubic wave
  perturbation $P(u) = u - \frac{1}{6} u^3$, benchmark Cauchy-initial-data hierarchy preserving
  $u(x, 0) = 0$ and $\partial_t u(x, 0) = 1$ for all $\varepsilon$, and genuinely two-dimensional
  space-time wave hierarchy with quantitative $O(|\varepsilon|^2)$ residual bounds at
  $\varepsilon = 3 / 4$ on $[0, 2] \times [0, 1]$.
* `Papers.«arxiv-2511.11137».burgersJetIndices` and
  `Papers.«arxiv-2511.11137».burgersConvectivePoly`: derivative-jet representation of the convective
  nonlinearity $u \partial_x u$, exact bridge to `TauCeti.PDE.viscousBurgersResidual`
  (`jetNonlinearPDEResidual_burgers_eq_viscousBurgersResidual`), closed-form first- and second-order
  convective forcing formulas (`jetPertForcing_burgers_one`, `jetPertForcing_burgers_two`),
  truncated-expansion residual decomposition, and explicit smooth hierarchy witness
  `Papers.«arxiv-2511.11137».burgersTrigMode`.

## Source correspondence

* Section 3 (`arXiv:2511.11137v1`, lines 185--218) and Appendix Table `\label{table: equations}`:
  `kppLinearOp`, `kppPolyCoeff`, `kppFisherResidual`, `nonlinearPDEResidual_kppFisher_eq`,
  perturbation-specification theorems on `kppFirstExampleData`, `kppBigN1Data`, `kppBigN2Data`, and
  `kppVariousData`, equilibria theorems `kppFisherResidual_const_zero`,
  `kppFisherResidual_const_one`, `kppFisher_nonneg_const_sol_iff`,
  `kppFisher_real_const_sol_iff_of_odd`, canonical Fisher--KPP bridge `kppReaction`,
  `isFisherKPP_kppReaction`, `kppDerivZero_kppReaction`, `kppMinimalSpeed_kppReaction`,
  `not_isFisherKPP_kppReaction_of_two_le`, and hierarchy witnesses `kppTrigMode`, `kppPolyMode`.
* Section 3 (line 217) and Appendix Subsection 6.5 `\label{Results wave equation}` (lines
  328--341): `waveLinearOp`, `cubicWavePolyCoeff`, `cubicWaveResidual`,
  `nonlinearPDEResidual_cubicWave_eq`, `isAbsBoundedPerturbationSpec_cubicWave_benchmark`,
  `waveCauchyMode`, and `waveSpacetimeMode`.
* Section 4 `\label{Limitations}` (lines 230--231): `burgersJetIndices`, `burgersConvectivePoly`,
  `jetNonlinearPDEResidual_burgers_eq_viscousBurgersResidual`, `jetPertForcing_burgers_one`,
  `jetPertForcing_burgers_two`, `jetNonlinearPDEResidual_burgers_truncExpansion_eq`, and
  `burgersTrigMode`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2511_11137

/-! ### Private Calculus and Operator Helpers -/

private lemma deriv_deriv_of_hasDerivAt {f f' : ℝ → ℝ} {f'' x : ℝ}
    (hf : ∀ z, HasDerivAt f (f' z) z) (hf' : HasDerivAt f' f'' x) :
    deriv (deriv f) x = f'' := by
  rw [show deriv f = f' from funext fun z ↦ (hf z).deriv]; exact hf'.deriv

private lemma hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
  ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring)

private lemma hasDerivAt_exp_const_mul (a s : ℝ) :
    HasDerivAt (fun r ↦ Real.exp (a * r)) (a * Real.exp (a * s)) s :=
  ((Real.hasDerivAt_exp (a * s)).comp s ((hasDerivAt_id s).const_mul a)).congr_deriv (by ring)

private lemma hasDerivAt_sin_const_mul (a x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (a * y)) (a * Real.cos (a * x)) x :=
  ((Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)).congr_deriv (by ring)

private lemma hasDerivAt_cos_const_mul (a x : ℝ) :
    HasDerivAt (fun y ↦ Real.cos (a * y)) (-a * Real.sin (a * x)) x :=
  ((Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)).congr_deriv (by ring)

private lemma cos_two_mul_eq_one_sub_two_sin_sq (x : ℝ) :
    Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  have htwo : 2 * x = x + x := by ring
  rw [htwo, Real.cos_add]; nlinarith [Real.sin_sq_add_cos_sq x]

private lemma sin_two_mul_eq_two_sin_cos (x : ℝ) :
    Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := by
  have htwo : 2 * x = x + x := by ring
  rw [htwo, Real.sin_add]; ring

private lemma eval_two_term_op (D : LinearPDEOp 2) (α₁ α₂ : ℕ × ℕ) (h12 : α₁ ≠ α₂)
    (h1 : α₁.1 + α₁.2 ≤ 2) (h2 : α₂.1 + α₂.2 ≤ 2)
    (hzero : ∀ α, α ≠ α₁ → α ≠ α₂ → ∀ x t, D.coeff α x t = 0) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    D.eval u x t =
      D.coeff α₁ x t * partialDeriv2D α₁ u x t + D.coeff α₂ x t * partialDeriv2D α₂ u x t := by
  rw [LinearPDEOp.eval_apply]
  let S : Finset (ℕ × ℕ) := {α₁, α₂}
  have hsub : S ⊆ multiIndicesUpTo 2 := fun α hα ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl <;> simp [h1, h2]
  have hout : ∀ α ∈ multiIndicesUpTo 2, α ∉ S → D.coeff α x t * partialDeriv2D α u x t = 0 := by
    intro α _ hα; simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    rw [hzero α hα.1 hα.2 x t, zero_mul]
  rw [← Finset.sum_subset hsub hout, Finset.sum_pair h12]

/-! ### 1. Generalized KPP--Fisher Reaction--Diffusion Family -/

/-- One-dimensional reaction--diffusion linear differential operator
$\mathcal{D} = \partial_t - D_{\mathrm{diff}} \partial_{xx}$ of order $2$, assigning coefficient
$1$ to $(0, 1)$, $-D_{\mathrm{diff}}$ to $(2, 0)$, and $0$ to all other multi-indices. -/
def kppLinearOp (D_diff : ℝ) : LinearPDEOp 2 where
  coeff α :=
    if α = (0, 1) then fun _ _ ↦ 1 else if α = (2, 0) then fun _ _ ↦ -D_diff else 0

theorem kppLinearOp_def (D_diff : ℝ) :
    kppLinearOp D_diff =
      { coeff := fun α ↦
          if α = (0, 1) then fun _ _ ↦ 1 else if α = (2, 0) then fun _ _ ↦ -D_diff else 0 } := rfl

@[simp, grind =] theorem kppLinearOp_coeff_zero_one (D_diff x t : ℝ) :
    (kppLinearOp D_diff).coeff (0, 1) x t = 1 := rfl

@[simp, grind =] theorem kppLinearOp_coeff_two_zero (D_diff x t : ℝ) :
    (kppLinearOp D_diff).coeff (2, 0) x t = -D_diff := rfl

/-- All multi-indices outside `{(0, 1), (2, 0)}` carry zero coefficient in `kppLinearOp`. -/
theorem kppLinearOp_coeff_of_ne (D_diff : ℝ) {α : ℕ × ℕ}
    (h01 : α ≠ (0, 1)) (h20 : α ≠ (2, 0)) (x t : ℝ) :
    (kppLinearOp D_diff).coeff α x t = 0 := by simp [kppLinearOp, h01, h20]

/-- Pointwise evaluation of `kppLinearOp D_diff` yields the heat/diffusion operator
$\partial_t u(x, t) - D_{\mathrm{diff}} \partial_{xx} u(x, t)$. -/
@[grind =]
theorem kppLinearOp_eval (D_diff : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    (kppLinearOp D_diff).eval u x t =
      deriv (fun s ↦ u x s) t - D_diff * deriv (deriv (fun y ↦ u y t)) x := by
  rw [eval_two_term_op (kppLinearOp D_diff) (0, 1) (2, 0) (by decide) (by decide) (by decide)
    (fun α h1 h2 y s ↦ kppLinearOp_coeff_of_ne D_diff h1 h2 y s),
    kppLinearOp_coeff_zero_one, kppLinearOp_coeff_two_zero,
    partialDeriv2D_zero_one, partialDeriv2D_two_zero]
  ring

/-- Polynomial coefficient sequence of the generalized KPP--Fisher reaction profile
$P(z) = -z^{n_1} + z^{n_1 + n_2}$, written as $\delta_{l, n_1 + n_2} - \delta_{l, n_1}$ so that the
degenerate exponent case $n_2 = 0$ cleanly evaluates to $0$. -/
def kppPolyCoeff (n₁ n₂ : ℕ) (l : ℕ) : ℝ :=
  (if l = n₁ + n₂ then 1 else 0) - (if l = n₁ then 1 else 0)

theorem kppPolyCoeff_def (n₁ n₂ : ℕ) :
    kppPolyCoeff n₁ n₂ =
      fun l ↦ (if l = n₁ + n₂ then 1 else 0) - (if l = n₁ then 1 else 0) := rfl

@[simp, grind =] theorem kppPolyCoeff_apply (n₁ n₂ l : ℕ) :
    kppPolyCoeff n₁ n₂ l = (if l = n₁ + n₂ then 1 else 0) - (if l = n₁ then 1 else 0) := rfl

/-- Evaluating `polyPerturbation` with `kppPolyCoeff n₁ n₂` up to degree $n_1 + n_2$ produces
$-z^{n_1} + z^{n_1 + n_2}$ for all $n_1, n_2 \in \mathbb{N}$ (including $n_2 = 0$). -/
@[grind =]
theorem polyPerturbation_kppPolyCoeff (n₁ n₂ : ℕ) (z : ℝ) :
    polyPerturbation (n₁ + n₂) (kppPolyCoeff n₁ n₂) z = -z ^ n₁ + z ^ (n₁ + n₂) := by
  rw [polyPerturbation_apply]
  have hsplit : (∑ l ∈ Finset.range (n₁ + n₂ + 1), kppPolyCoeff n₁ n₂ l * z ^ l) =
      (∑ l ∈ Finset.range (n₁ + n₂ + 1), (if l = n₁ + n₂ then (1 : ℝ) else 0) * z ^ l) -
        ∑ l ∈ Finset.range (n₁ + n₂ + 1), (if l = n₁ then (1 : ℝ) else 0) * z ^ l := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ ↦ sub_mul _ _ _
  have hsum1 : (∑ l ∈ Finset.range (n₁ + n₂ + 1), (if l = n₁ + n₂ then (1 : ℝ) else 0) * z ^ l) =
      z ^ (n₁ + n₂) := by
    rw [Finset.sum_eq_single (n₁ + n₂) (fun l _ hl ↦ by rw [ite_eq_right hl, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]; simp
  have hsum2 : (∑ l ∈ Finset.range (n₁ + n₂ + 1), (if l = n₁ then (1 : ℝ) else 0) * z ^ l) =
      z ^ n₁ := by
    rw [Finset.sum_eq_single n₁ (fun l _ hl ↦ by rw [ite_eq_right hl, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]; simp
  rw [hsplit, hsum1, hsum2]; ring

/-- Factored logistic reaction form $-(z^{n_1}(1 - z^{n_2}))$ of `polyPerturbation` for
`kppPolyCoeff n₁ n₂`. -/
theorem polyPerturbation_kppPolyCoeff_factored (n₁ n₂ : ℕ) (z : ℝ) :
    polyPerturbation (n₁ + n₂) (kppPolyCoeff n₁ n₂) z = -(z ^ n₁ * (1 - z ^ n₂)) := by
  rw [polyPerturbation_kppPolyCoeff, pow_add]; ring

/-- Pointwise PDE residual
$\partial_t u(x, t) - D_{\mathrm{diff}} \partial_{xx} u(x, t) -
\varepsilon u(x, t)^{n_1} (1 - u(x, t)^{n_2}) - f(x, t)$
of the generalized KPP--Fisher reaction--diffusion equation. -/
def kppFisherResidual (D_diff : ℝ) (n₁ n₂ : ℕ) (ε : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - D_diff * deriv (deriv (fun y ↦ u y t)) x -
    ε * u x t ^ n₁ * (1 - u x t ^ n₂) - f x t

theorem kppFisherResidual_def (D_diff : ℝ) (n₁ n₂ : ℕ) (ε : ℝ) (f u : ℝ → ℝ → ℝ) :
    kppFisherResidual D_diff n₁ n₂ ε f u = fun x t ↦
      deriv (fun s ↦ u x s) t - D_diff * deriv (deriv (fun y ↦ u y t)) x -
        ε * u x t ^ n₁ * (1 - u x t ^ n₂) - f x t := rfl

@[simp, grind =]
theorem kppFisherResidual_apply (D_diff : ℝ) (n₁ n₂ : ℕ) (ε : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kppFisherResidual D_diff n₁ n₂ ε f u x t =
      deriv (fun s ↦ u x s) t - D_diff * deriv (deriv (fun y ↦ u y t)) x -
        ε * u x t ^ n₁ * (1 - u x t ^ n₂) - f x t := rfl

/-- Exact reduction of the abstract polynomial PDE residual `nonlinearPDEResidual` for
`(kppLinearOp D_diff, n₁ + n₂, kppPolyCoeff n₁ n₂)` to `kppFisherResidual`. -/
theorem nonlinearPDEResidual_kppFisher_eq (D_diff : ℝ) (n₁ n₂ : ℕ) (ε : ℝ)
    (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    nonlinearPDEResidual (kppLinearOp D_diff) (n₁ + n₂) (kppPolyCoeff n₁ n₂) ε f u x t =
      kppFisherResidual D_diff n₁ n₂ ε f u x t := by
  rw [nonlinearPDEResidual_apply, kppLinearOp_eval, polyPerturbation_kppPolyCoeff_factored,
    kppFisherResidual_apply]; ring

/-- Every generalized KPP--Fisher polynomial coefficient has magnitude bounded by $1$. -/
theorem abs_kppPolyCoeff_le_one (n₁ n₂ l : ℕ) : |kppPolyCoeff n₁ n₂ l| ≤ 1 := by
  rw [kppPolyCoeff_apply]; split_ifs <;> norm_num

/-- Every generalized KPP--Fisher polynomial coefficient is bounded above by $1$. -/
theorem kppPolyCoeff_le_one (n₁ n₂ l : ℕ) : kppPolyCoeff n₁ n₂ l ≤ 1 :=
  (le_abs_self _).trans (abs_kppPolyCoeff_le_one n₁ n₂ l)

/-- For all exponents $n_1, n_2 \in \mathbb{N}$ and $\varepsilon < 1$, the generalized KPP--Fisher
reaction polynomial satisfies `IsBoundedPerturbationSpec`. -/
theorem isBoundedPerturbationSpec_kppPolyCoeff (n₁ n₂ : ℕ) {ε : ℝ} (hε : ε < 1) :
    IsBoundedPerturbationSpec (n₁ + n₂) (kppPolyCoeff n₁ n₂) ε :=
  ⟨fun l _ ↦ kppPolyCoeff_le_one n₁ n₂ l, hε⟩

/-- For all exponents $n_1, n_2 \in \mathbb{N}$ and $|\varepsilon| < 1$, the generalized KPP--Fisher
reaction polynomial satisfies `IsAbsBoundedPerturbationSpec`. -/
theorem isAbsBoundedPerturbationSpec_kppPolyCoeff (n₁ n₂ : ℕ) {ε : ℝ} (hε : |ε| < 1) :
    IsAbsBoundedPerturbationSpec (n₁ + n₂) (kppPolyCoeff n₁ n₂) ε :=
  ⟨fun l _ ↦ abs_kppPolyCoeff_le_one n₁ n₂ l, hε⟩

/-- Two-sided and one-sided perturbation bounds for the first KPP--Fisher benchmark
$(n_1, n_2) = (1, 1)$ with `kppFirstExampleData` ($\varepsilon = 1 / 2$). -/
theorem isAbsBoundedPerturbationSpec_kppFirstExample :
    IsAbsBoundedPerturbationSpec (1 + 1) (kppPolyCoeff 1 1) kppFirstExampleData.eps ∧
      IsBoundedPerturbationSpec (1 + 1) (kppPolyCoeff 1 1) kppFirstExampleData.eps := by
  have h := isAbsBoundedPerturbationSpec_kppPolyCoeff 1 1
    (ε := kppFirstExampleData.eps) (by rw [kppFirstExampleData_eps]; norm_num)
  exact ⟨h, h.toIsBoundedPerturbationSpec⟩

/-- Two-sided and one-sided perturbation bounds for the second KPP--Fisher benchmark
$(n_1, n_2) = (10, 1)$ with `kppBigN1Data` ($\varepsilon = 1 / 10$). -/
theorem isAbsBoundedPerturbationSpec_kppBigN1 :
    IsAbsBoundedPerturbationSpec (10 + 1) (kppPolyCoeff 10 1) kppBigN1Data.eps ∧
      IsBoundedPerturbationSpec (10 + 1) (kppPolyCoeff 10 1) kppBigN1Data.eps := by
  have h := isAbsBoundedPerturbationSpec_kppPolyCoeff 10 1
    (ε := kppBigN1Data.eps) (by rw [kppBigN1Data_eps]; norm_num)
  exact ⟨h, h.toIsBoundedPerturbationSpec⟩

/-- Two-sided and one-sided perturbation bounds for the third KPP--Fisher benchmark
$(n_1, n_2) = (1, 10)$ with `kppBigN2Data` ($\varepsilon = 1 / 10$). -/
theorem isAbsBoundedPerturbationSpec_kppBigN2 :
    IsAbsBoundedPerturbationSpec (1 + 10) (kppPolyCoeff 1 10) kppBigN2Data.eps ∧
      IsBoundedPerturbationSpec (1 + 10) (kppPolyCoeff 1 10) kppBigN2Data.eps := by
  have h := isAbsBoundedPerturbationSpec_kppPolyCoeff 1 10
    (ε := kppBigN2Data.eps) (by rw [kppBigN2Data_eps]; norm_num)
  exact ⟨h, h.toIsBoundedPerturbationSpec⟩

/-- Two-sided and one-sided perturbation bounds for the fourth KPP--Fisher benchmark
$(n_1, n_2) = (2, 1)$ with `kppVariousData` ($\varepsilon = 3 / 10$). -/
theorem isAbsBoundedPerturbationSpec_kppVarious :
    IsAbsBoundedPerturbationSpec (2 + 1) (kppPolyCoeff 2 1) kppVariousData.eps ∧
      IsBoundedPerturbationSpec (2 + 1) (kppPolyCoeff 2 1) kppVariousData.eps := by
  have h := isAbsBoundedPerturbationSpec_kppPolyCoeff 2 1
    (ε := kppVariousData.eps) (by rw [kppVariousData_eps]; norm_num)
  exact ⟨h, h.toIsBoundedPerturbationSpec⟩

/-! #### Homogeneous Equilibria of Unforced KPP--Fisher Equations -/

/-- Evaluation of the unforced KPP--Fisher residual on a constant state $u \equiv c$. -/
theorem kppFisherResidual_const (D_diff : ℝ) (n₁ n₂ : ℕ) (ε c x t : ℝ) :
    kppFisherResidual D_diff n₁ n₂ ε 0 (fun _ _ ↦ c) x t = -(ε * c ^ n₁ * (1 - c ^ n₂)) := by
  rw [kppFisherResidual_apply]
  change deriv (fun _ : ℝ ↦ c) t - D_diff * deriv (deriv (fun _ : ℝ ↦ c)) x -
      ε * c ^ n₁ * (1 - c ^ n₂) - 0 = _
  rw [deriv_const t c,
    deriv_deriv_of_hasDerivAt (fun z ↦ hasDerivAt_const z c) (hasDerivAt_const x 0)]
  ring

/-- For $n_1 \ge 1$ and zero forcing $f = 0$, the identically zero state $u \equiv 0$ is an exact
equilibrium solution of the generalized KPP--Fisher equation. -/
theorem kppFisherResidual_const_zero (D_diff : ℝ) {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (n₂ : ℕ)
    (ε x t : ℝ) :
    kppFisherResidual D_diff n₁ n₂ ε 0 (fun _ _ ↦ 0) x t = 0 := by
  rw [kppFisherResidual_const, zero_pow (by omega)]; ring

/-- For all $n_1, n_2 \in \mathbb{N}$ and zero forcing $f = 0$, the unit state $u \equiv 1$ is an
exact equilibrium solution of the generalized KPP--Fisher equation. -/
theorem kppFisherResidual_const_one (D_diff : ℝ) (n₁ n₂ : ℕ) (ε x t : ℝ) :
    kppFisherResidual D_diff n₁ n₂ ε 0 (fun _ _ ↦ 1) x t = 0 := by
  rw [kppFisherResidual_const]; simp

/-- Complete characterization of nonnegative constant equilibria of the unforced generalized
KPP--Fisher equation: when $\varepsilon \ne 0$, $n_1 \ge 1$, $n_2 \ge 1$, and $c \ge 0$, the
constant profile $u \equiv c$ has zero PDE residual if and only if $c = 0$ or $c = 1$. -/
theorem kppFisher_nonneg_const_sol_iff {D_diff : ℝ} {n₁ n₂ : ℕ} {ε c : ℝ}
    (hε : ε ≠ 0) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hc : 0 ≤ c) (x t : ℝ) :
    kppFisherResidual D_diff n₁ n₂ ε 0 (fun _ _ ↦ c) x t = 0 ↔ c = 0 ∨ c = 1 := by
  rw [kppFisherResidual_const, neg_eq_zero, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((hε0 | hc0) | hc1)
    · exact absurd hε0 hε
    · refine Or.inl ?_; by_contra hne; exact pow_ne_zero n₁ hne hc0
    · refine Or.inr ?_
      have hpow : c ^ n₂ = 1 := by linarith
      rcases lt_trichotomy c 1 with hlt | rfl | hgt
      · have hlt_pow : c ^ n₂ < 1 ^ n₂ := pow_lt_pow_left₀ hlt hc (by omega)
        rw [one_pow] at hlt_pow; linarith
      · rfl
      · have hgt_pow : (1 : ℝ) ^ n₂ < c ^ n₂ := pow_lt_pow_left₀ hgt zero_le_one (by omega)
        rw [one_pow] at hgt_pow; linarith
  · rintro (rfl | rfl)
    · exact Or.inl (Or.inr (zero_pow (by omega)))
    · exact Or.inr (by rw [one_pow, sub_self])

/-- Complete characterization of all real constant equilibria when $n_2$ is odd: for
$\varepsilon \ne 0$, $n_1 \ge 1$, and odd $n_2$, a constant state $u \equiv c \in \mathbb{R}$ solves
the unforced generalized KPP--Fisher equation if and only if $c = 0$ or $c = 1$ (without assuming
$c \ge 0$). -/
theorem kppFisher_real_const_sol_iff_of_odd {D_diff : ℝ} {n₁ n₂ : ℕ} {ε c : ℝ}
    (hε : ε ≠ 0) (hn₁ : 1 ≤ n₁) (hn₂ : Odd n₂) (x t : ℝ) :
    kppFisherResidual D_diff n₁ n₂ ε 0 (fun _ _ ↦ c) x t = 0 ↔ c = 0 ∨ c = 1 := by
  rw [kppFisherResidual_const, neg_eq_zero, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((hε0 | hc0) | hc1)
    · exact absurd hε0 hε
    · refine Or.inl ?_; by_contra hne; exact pow_ne_zero n₁ hne hc0
    · exact Or.inr (hn₂.strictMono_pow.injective (by rw [one_pow]; linarith))
  · rintro (rfl | rfl)
    · exact Or.inl (Or.inr (zero_pow (by omega)))
    · exact Or.inr (by rw [one_pow, sub_self])

/-! #### Bridge to Canonical Fisher--KPP Nonlinearities -/

/-- Generalized KPP--Fisher reaction profile
$z \mapsto -\varepsilon P(z) = \varepsilon z^{n_1} (1 - z^{n_2})$ extracted from the polynomial
perturbation `kppPolyCoeff n₁ n₂`. -/
def kppReaction (n₁ n₂ : ℕ) (ε z : ℝ) : ℝ :=
  -(ε * polyPerturbation (n₁ + n₂) (kppPolyCoeff n₁ n₂) z)

theorem kppReaction_def (n₁ n₂ : ℕ) (ε : ℝ) :
    kppReaction n₁ n₂ ε = fun z ↦ -(ε * polyPerturbation (n₁ + n₂) (kppPolyCoeff n₁ n₂) z) := rfl

@[simp, grind =] theorem kppReaction_apply (n₁ n₂ : ℕ) (ε z : ℝ) :
    kppReaction n₁ n₂ ε z = -(ε * polyPerturbation (n₁ + n₂) (kppPolyCoeff n₁ n₂) z) := rfl

/-- Factored evaluation `kppReaction n₁ n₂ ε z = ε * z ^ n₁ * (1 - z ^ n₂)`. -/
theorem kppReaction_eq (n₁ n₂ : ℕ) (ε z : ℝ) :
    kppReaction n₁ n₂ ε z = ε * z ^ n₁ * (1 - z ^ n₂) := by
  rw [kppReaction_apply, polyPerturbation_kppPolyCoeff_factored]; ring

/-- Pointwise decomposition of `kppFisherResidual` into the diffusion operator `kppLinearOp`,
the canonical reaction profile `kppReaction`, and the external forcing `f`. -/
theorem kppFisherResidual_eq_kppReaction (D_diff : ℝ) (n₁ n₂ : ℕ) (ε : ℝ)
    (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kppFisherResidual D_diff n₁ n₂ ε f u x t =
      (kppLinearOp D_diff).eval u x t - kppReaction n₁ n₂ ε (u x t) - f x t := by
  rw [kppFisherResidual_apply, kppLinearOp_eval, kppReaction_eq]

/-- For $n_1 = 1$, every $n_2 \ge 1$ (covering both the standard $(1, 1)$ benchmark and the
high-degree $(1, 10)$ benchmark), and $\varepsilon > 0$, the reaction profile
`kppReaction 1 n₂ ε` satisfies the canonical `TauCeti.PDE.IsFisherKPP` predicate. -/
theorem isFisherKPP_kppReaction {n₂ : ℕ} (hn₂ : 1 ≤ n₂) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.PDE.IsFisherKPP (kppReaction 1 n₂ ε) := by
  have hfun : kppReaction 1 n₂ ε = fun z ↦ ε * z * (1 - z ^ n₂) :=
    funext fun z ↦ by rw [kppReaction_eq, pow_one]
  rw [hfun, TauCeti.PDE.isFisherKPP_iff]
  refine ⟨?_, by ring, by simp, ?_, ?_⟩
  · exact (contDiffOn_const.mul contDiffOn_id).mul
      (contDiffOn_const.sub (contDiffOn_id.pow n₂))
  · intro s hs
    have hpow : s ^ n₂ < 1 := by
      simpa using pow_lt_pow_left₀ hs.2 hs.1.le (by omega)
    exact mul_pos (mul_pos hε hs.1) (sub_pos.mpr hpow)
  · intro a ha b hb hab
    have h1 : ε * a * (1 - a ^ n₂) / a = ε * (1 - a ^ n₂) := by
      rw [mul_assoc, mul_comm a, ← mul_assoc, mul_div_cancel_right₀ _ ha.1.ne']
    have h2 : ε * b * (1 - b ^ n₂) / b = ε * (1 - b ^ n₂) := by
      rw [mul_assoc, mul_comm b, ← mul_assoc, mul_div_cancel_right₀ _ hb.1.ne']
    dsimp only
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_left₀ ha.1.le hab n₂) 1) hε.le

/-- Right-hand derivative at $0$ of the reaction profile `kppReaction 1 n₂ ε` for every
$n_2 \ge 1$ and $\varepsilon \in \mathbb{R}$. -/
theorem kppDerivZero_kppReaction {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (ε : ℝ) :
    TauCeti.PDE.kppDerivZero (kppReaction 1 n₂ ε) = ε := by
  have hfun : kppReaction 1 n₂ ε = fun z ↦ ε * z * (1 - z ^ n₂) :=
    funext fun z ↦ by rw [kppReaction_eq, pow_one]
  have hd : HasDerivAt (fun z : ℝ ↦ ε * z * (1 - z ^ n₂)) ε 0 := by
    have h1 : HasDerivAt (fun z : ℝ ↦ ε * z) ε 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε
    have h2 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ n₂) (0 - (n₂ : ℝ) * (0 : ℝ) ^ (n₂ - 1)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_pow n₂ (0 : ℝ))
    refine (h1.mul h2).congr_deriv ?_
    have h0 : (0 : ℝ) ^ n₂ = 0 := zero_pow (by omega)
    rw [h0]; ring
  rw [hfun, TauCeti.PDE.kppDerivZero_def]
  exact hd.hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc zero_lt_one) 0 (Set.left_mem_Icc.mpr zero_le_one))

/-- Minimal traveling-wave spreading speed $2 \sqrt{\varepsilon}$ of `kppReaction 1 n₂ ε` for
every $n_2 \ge 1$ and $\varepsilon \in \mathbb{R}$. -/
theorem kppMinimalSpeed_kppReaction {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (ε : ℝ) :
    TauCeti.PDE.kppMinimalSpeed (kppReaction 1 n₂ ε) = 2 * Real.sqrt ε := by
  rw [TauCeti.PDE.kppMinimalSpeed_def, kppDerivZero_kppReaction hn₂]

/-- Sharpness of $n_1 = 1$ for the classical Fisher--KPP condition: for every $n_1 \ge 2$
(including the $(10, 1)$ and $(2, 1)$ benchmark configurations), every $n_2 \in \mathbb{N}$, and
every $\varepsilon \in \mathbb{R}$, the superlinear reaction profile `kppReaction n₁ n₂ ε` has
vanishing derivative at $0$ and therefore fails `TauCeti.PDE.IsFisherKPP`. -/
theorem not_isFisherKPP_kppReaction_of_two_le {n₁ : ℕ} (hn₁ : 2 ≤ n₁) (n₂ : ℕ) (ε : ℝ) :
    ¬ TauCeti.PDE.IsFisherKPP (kppReaction n₁ n₂ ε) := by
  intro hf
  have hfun : kppReaction n₁ n₂ ε = fun z ↦ ε * z ^ n₁ * (1 - z ^ n₂) :=
    funext fun z ↦ kppReaction_eq n₁ n₂ ε z
  have hd : HasDerivAt (fun z : ℝ ↦ ε * z ^ n₁ * (1 - z ^ n₂)) 0 0 := by
    have h1 : HasDerivAt (fun z : ℝ ↦ ε * z ^ n₁) 0 0 := by
      refine ((hasDerivAt_pow n₁ (0 : ℝ)).const_mul ε).congr_deriv ?_
      have h0 : (0 : ℝ) ^ (n₁ - 1) = 0 := zero_pow (by omega)
      rw [h0]; ring
    have h2 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ n₂) (0 - (n₂ : ℝ) * (0 : ℝ) ^ (n₂ - 1)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_pow n₂ (0 : ℝ))
    refine (h1.mul h2).congr_deriv ?_
    have h0 : (0 : ℝ) ^ n₁ = 0 := zero_pow (by omega)
    rw [h0]; ring
  have hdz : TauCeti.PDE.kppDerivZero (kppReaction n₁ n₂ ε) = 0 := by
    rw [hfun, TauCeti.PDE.kppDerivZero_def]
    exact hd.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc zero_lt_one) 0 (Set.left_mem_Icc.mpr zero_le_one))
  linarith [hf.derivWithin_pos]

/-! #### Witness A: Smooth Trigonometric--Exponential KPP--Fisher Perturbative Hierarchy -/

/-- Explicit smooth non-constant trigonometric--exponential modes for the unforced standard
KPP--Fisher hierarchy ($D_{\mathrm{diff}} = 1$, $n_1 = n_2 = 1$, $f = 0$):
$u_0(x, t) = e^{-t} \sin x$,
$u_1(x, t) = t e^{-t} \sin x + \frac{1}{4}(e^{-2t} - 1) + \frac{1}{4}(e^{-2t} - e^{-4t}) \cos(2x)$,
and $u_j \equiv 0$ for $j \ge 2$. -/
def kppTrigMode : ℕ → ℝ → ℝ → ℝ
  | 0, x, t => Real.exp (-t) * Real.sin x
  | 1, x, t =>
      t * Real.exp (-t) * Real.sin x + (1 / 4) * (Real.exp (-2 * t) - 1) +
        (1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x)
  | _ + 2, _, _ => 0

@[simp, grind =] theorem kppTrigMode_zero (x t : ℝ) :
    kppTrigMode 0 x t = Real.exp (-t) * Real.sin x := rfl

@[simp, grind =] theorem kppTrigMode_one (x t : ℝ) :
    kppTrigMode 1 x t =
      t * Real.exp (-t) * Real.sin x + (1 / 4) * (Real.exp (-2 * t) - 1) +
        (1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x) := rfl

@[simp, grind =] theorem kppTrigMode_add_two (j : ℕ) (x t : ℝ) : kppTrigMode (j + 2) x t = 0 := rfl

/-- Every mode `kppTrigMode i` is $C^k$ (including real-analytic $k = \top$) on $\mathbb{R}^2$. -/
theorem contDiff_kppTrigMode (i : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (Function.uncurry (kppTrigMode i)) := by
  match i with
  | 0 => exact contDiff_snd.neg.exp.mul contDiff_fst.sin
  | 1 =>
    have ht1 : ContDiff ℝ k (fun q : ℝ × ℝ ↦ q.2 * Real.exp (-q.2) * Real.sin q.1) :=
      (contDiff_snd.mul contDiff_snd.neg.exp).mul contDiff_fst.sin
    have ht2 : ContDiff ℝ k (fun q : ℝ × ℝ ↦ (1 / 4 : ℝ) * (Real.exp (-2 * q.2) - 1)) :=
      contDiff_const.mul (((contDiff_const.mul contDiff_snd).exp).sub contDiff_const)
    have ht3 : ContDiff ℝ k (fun q : ℝ × ℝ ↦
        (1 / 4 : ℝ) * (Real.exp (-2 * q.2) - Real.exp (-4 * q.2)) * Real.cos (2 * q.1)) :=
      (contDiff_const.mul (((contDiff_const.mul contDiff_snd).exp).sub
        ((contDiff_const.mul contDiff_snd).exp))).mul ((contDiff_const.mul contDiff_fst).cos)
    exact (ht1.add ht2).add ht3
  | _ + 2 => exact contDiff_const

/-- Initial values of `kppTrigMode`: $u_0(x, 0) = \sin x$ and homogeneous $u_1(x, 0) = 0$. -/
theorem kppTrigMode_initial_values (x : ℝ) :
    kppTrigMode 0 x 0 = Real.sin x ∧ kppTrigMode 1 x 0 = 0 := by
  simp [kppTrigMode_zero, kppTrigMode_one]

/-- For every perturbation strength $\varepsilon \in \mathbb{R}$, the first-order truncated
expansion of `kppTrigMode` satisfies the exact initial condition $u^{[1]}(x, 0) = \sin x$. -/
theorem truncExpansion_kppTrigMode_at_zero (ε x : ℝ) :
    truncExpansion 1 ε kppTrigMode x 0 = Real.sin x := by
  refine truncExpansion_initial_cond ε (S := Set.univ)
    (fun y _ ↦ (kppTrigMode_initial_values y).1)
    (fun i hi1 hip y _ ↦ ?_) x trivial
  obtain rfl : i = 1 := by omega
  exact (kppTrigMode_initial_values y).2

/-- `kppTrigMode` solves the unforced ($f = 0$) first-order KPP--Fisher perturbative PDE hierarchy
on all of $\mathbb{R}^2$. -/
theorem isPerturbativeHierarchySol_kppTrigMode :
    IsPerturbativeHierarchySol (kppLinearOp 1) 2 1 (kppPolyCoeff 1 1)
      0 kppTrigMode Set.univ := by
  rw [isPerturbativeHierarchySol_iff]
  refine ⟨fun i _ ↦ contDiff_kppTrigMode i (2 : ℕ), fun x t _ ↦ ?_, fun j hj1 hjp x t _ ↦ ?_⟩
  · rw [kppLinearOp_eval]
    have hdt : deriv (fun s ↦ kppTrigMode 0 x s) t = -Real.exp (-t) * Real.sin x :=
      ((hasDerivAt_exp_neg t).mul_const (Real.sin x)).deriv
    have hdx : deriv (deriv (fun y ↦ kppTrigMode 0 y t)) x = -Real.exp (-t) * Real.sin x :=
      deriv_deriv_of_hasDerivAt (f' := fun z ↦ Real.exp (-t) * Real.cos z)
        (fun z ↦ (Real.hasDerivAt_sin z).const_mul (Real.exp (-t)))
        (((Real.hasDerivAt_cos x).const_mul (Real.exp (-t))).congr_deriv (by ring))
    rw [hdt, hdx]
    change -Real.exp (-t) * Real.sin x - 1 * (-Real.exp (-t) * Real.sin x) = 0; ring
  · obtain rfl : j = 1 := by omega
    rw [kppLinearOp_eval, pertForcing_one, show (2 : ℕ) = 1 + 1 from rfl,
      polyPerturbation_kppPolyCoeff, kppTrigMode_zero]
    have hdt : deriv (fun s ↦ kppTrigMode 1 x s) t =
        (1 * Real.exp (-t) + t * (-Real.exp (-t))) * Real.sin x +
          (1 / 4) * (-2 * Real.exp (-2 * t) - 0) +
          (1 / 4) * (-2 * Real.exp (-2 * t) - -4 * Real.exp (-4 * t)) * Real.cos (2 * x) := by
      have h1 := ((hasDerivAt_id t).mul (hasDerivAt_exp_neg t)).mul_const (Real.sin x)
      have h2 := ((hasDerivAt_exp_const_mul (-2) t).sub (hasDerivAt_const t 1)).const_mul (1 / 4)
      have h3 := (((hasDerivAt_exp_const_mul (-2) t).sub
        (hasDerivAt_exp_const_mul (-4) t)).const_mul (1 / 4)).mul_const (Real.cos (2 * x))
      exact ((h1.add h2).add h3).deriv
    have hdx : deriv (deriv (fun y ↦ kppTrigMode 1 y t)) x =
        t * Real.exp (-t) * (-Real.sin x) +
          (1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-4 * Real.cos (2 * x)) := by
      refine deriv_deriv_of_hasDerivAt
        (f' := fun z ↦ t * Real.exp (-t) * Real.cos z + 0 +
          (1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-2 * Real.sin (2 * z)))
        (fun z ↦ (((Real.hasDerivAt_sin z).const_mul (t * Real.exp (-t))).add
          (hasDerivAt_const z ((1 / 4) * (Real.exp (-2 * t) - 1)))).add
          ((hasDerivAt_cos_const_mul 2 z).const_mul
            ((1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t))))) ?_
      have h3 : HasDerivAt
          (fun z ↦ (1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-2 * Real.sin (2 * z)))
          ((1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-4 * Real.cos (2 * x))) x :=
        (((hasDerivAt_sin_const_mul 2 x).const_mul (-2)).const_mul
          ((1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)))).congr_deriv (by ring)
      exact ((((Real.hasDerivAt_cos x).const_mul (t * Real.exp (-t))).add
        (hasDerivAt_const x (0 : ℝ))).add h3).congr_deriv (by ring)
    have hexp2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hdt, hdx, cos_two_mul_eq_one_sub_two_sin_sq, hexp2]; ring

private lemma abs_kppTrigMode_le_three_halves {i : ℕ} (hi : i ≤ 1) {x t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |kppTrigMode i x t| ≤ 3 / 2 := by
  have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp1_pos : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · rw [kppTrigMode_zero, abs_mul, abs_of_nonneg hexp1_pos]
    linarith [mul_le_mul hexp1 (Real.abs_sin_le_one x) (abs_nonneg _) zero_le_one]
  · rw [kppTrigMode_one]
    have hexp2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp4_le_2 : Real.exp (-4 * t) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
    have hexp4_pos : 0 ≤ Real.exp (-4 * t) := (Real.exp_pos _).le
    have hb1 : |t * Real.exp (-t) * Real.sin x| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg hexp1_pos]
      have ht_exp : t * Real.exp (-t) ≤ 1 := by nlinarith
      linarith [mul_le_mul ht_exp (Real.abs_sin_le_one x) (abs_nonneg _) zero_le_one]
    have hb2 : |(1 / 4 : ℝ) * (Real.exp (-2 * t) - 1)| ≤ 1 / 4 := by
      rw [abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num,
        abs_of_nonpos (by linarith : Real.exp (-2 * t) - 1 ≤ 0)]
      linarith
    have hb3 : |(1 / 4 : ℝ) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x)| ≤
        1 / 4 := by
      rw [abs_mul, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num,
        abs_of_nonneg (by linarith : 0 ≤ Real.exp (-2 * t) - Real.exp (-4 * t))]
      have hdiff : Real.exp (-2 * t) - Real.exp (-4 * t) ≤ 1 := by linarith
      linarith [mul_le_mul hdiff (Real.abs_cos_le_one (2 * x)) (abs_nonneg _) zero_le_one]
    have htri1 := abs_add_le
      (t * Real.exp (-t) * Real.sin x + (1 / 4) * (Real.exp (-2 * t) - 1))
      ((1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.cos (2 * x))
    have htri2 := abs_add_le (t * Real.exp (-t) * Real.sin x) ((1 / 4) * (Real.exp (-2 * t) - 1))
    linarith

/-- Quantitative $O(|\varepsilon|^2)$ KPP--Fisher PDE residual bound for `kppTrigMode` on
$[0, 2] \times [0, 1]$ for every $|\varepsilon| \le 1$. -/
theorem abs_kppFisherResidual_kppTrigMode_le {ε x t : ℝ} (hε : |ε| ≤ 1)
    (hxt : (x, t) ∈ Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) :
    |kppFisherResidual 1 1 1 ε 0 (truncExpansion 1 ε kppTrigMode) x t| ≤ 13 * |ε| ^ 2 := by
  rw [← nonlinearPDEResidual_kppFisher_eq]
  have hres := abs_nonlinearPDEResidual_truncExpansion_le (kppLinearOp 1) 2 1
    isPerturbativeHierarchySol_kppTrigMode (Set.mem_univ (x, t))
    (fun i hi ↦ abs_kppTrigMode_le_three_halves hi hxt.2.1 hxt.2.2)
    (fun l _ ↦ abs_kppPolyCoeff_le_one 1 1 l) hε
  change _ ≤ |ε| ^ 2 * pertRemainderBound 2 1 1 (3 / 2) 1 at hres
  have hbnd : pertRemainderBound 2 1 1 (3 / 2) 1 ≤ 13 := by
    refine (pertRemainderBound_le (by norm_num) (by norm_num) (by norm_num)).trans ?_
    simp [Finset.sum_range_succ]; norm_num
  have hmul : |ε| ^ 2 * pertRemainderBound 2 1 1 (3 / 2) 1 ≤ |ε| ^ 2 * 13 :=
    mul_le_mul_of_nonneg_left hbnd (by positivity)
  linarith

/-! #### Witness B: Polynomial KPP--Fisher Hierarchy with Homogeneous Dirichlet Base Profile -/

/-- Explicit polynomial space-time modes for the KPP--Fisher hierarchy ($n_1 = n_2 = 1$, forcing
$f \equiv 2 D_{\mathrm{diff}}$) on $[0, 2]$:
$u_0(x, t) = x (2 - x)$ (with homogeneous Dirichlet boundary values $u_0(0, t) = u_0(2, t) = 0$),
$u_1(x, t) = t(2x - 5x^2 + 4x^3 - x^4) + D_{\mathrm{diff}} t^2 (-5 + 12x - 6x^2) -
4 D_{\mathrm{diff}}^2 t^3$, and $u_j \equiv 0$ for $j \ge 2$. -/
def kppPolyMode (D_diff : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, _ => x * (2 - x)
  | 1, x, t =>
      t * (2 * x - 5 * x ^ 2 + 4 * x ^ 3 - x ^ 4) +
        D_diff * t ^ 2 * (-5 + 12 * x - 6 * x ^ 2) - 4 * D_diff ^ 2 * t ^ 3
  | _ + 2, _, _ => 0

@[simp, grind =] theorem kppPolyMode_zero (D_diff x t : ℝ) :
    kppPolyMode D_diff 0 x t = x * (2 - x) := rfl

@[simp, grind =] theorem kppPolyMode_one (D_diff x t : ℝ) :
    kppPolyMode D_diff 1 x t =
      t * (2 * x - 5 * x ^ 2 + 4 * x ^ 3 - x ^ 4) +
        D_diff * t ^ 2 * (-5 + 12 * x - 6 * x ^ 2) - 4 * D_diff ^ 2 * t ^ 3 := rfl

@[simp, grind =] theorem kppPolyMode_add_two (D_diff : ℝ) (j : ℕ) (x t : ℝ) :
    kppPolyMode D_diff (j + 2) x t = 0 := rfl

/-- Every mode `kppPolyMode D_diff i` is $C^k$ (including real-analytic $k = \top$) on
$\mathbb{R}^2$. -/
theorem contDiff_kppPolyMode (D_diff : ℝ) (i : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (Function.uncurry (kppPolyMode D_diff i)) := by
  match i with
  | 0 => exact contDiff_fst.mul (contDiff_const.sub contDiff_fst)
  | 1 =>
    have hp4 : ContDiff ℝ k (fun q : ℝ × ℝ ↦ 2 * q.1 - 5 * q.1 ^ 2 + 4 * q.1 ^ 3 - q.1 ^ 4) :=
      (((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul (contDiff_fst.pow 2))).add
        (contDiff_const.mul (contDiff_fst.pow 3))).sub (contDiff_fst.pow 4)
    have hp2 : ContDiff ℝ k (fun q : ℝ × ℝ ↦ -5 + 12 * q.1 - 6 * q.1 ^ 2) :=
      (contDiff_const.add (contDiff_const.mul contDiff_fst)).sub
        (contDiff_const.mul (contDiff_fst.pow 2))
    exact ((contDiff_snd.mul hp4).add
      ((contDiff_const.mul (contDiff_snd.pow 2)).mul hp2)).sub
        (contDiff_const.mul (contDiff_snd.pow 3))
  | _ + 2 => exact contDiff_const

/-- Homogeneous Dirichlet boundary values of `kppPolyMode D_diff 0` at $x = 0$ and $x = 2$, and
homogeneous initial condition `kppPolyMode D_diff 1 x 0 = 0`. -/
theorem kppPolyMode_boundary_and_initial (D_diff x t : ℝ) :
    kppPolyMode D_diff 0 0 t = 0 ∧
      kppPolyMode D_diff 0 2 t = 0 ∧
      kppPolyMode D_diff 1 x 0 = 0 ∧
      truncExpansion 1 0 (kppPolyMode D_diff) x t = x * (2 - x) := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  simp [truncExpansion_apply, Finset.sum_range_succ]

/-- For every $\varepsilon \in \mathbb{R}$, the truncated expansion of `kppPolyMode D_diff`
preserves the quadratic initial profile $x(2 - x)$ at $t = 0$. -/
theorem truncExpansion_kppPolyMode_at_zero (D_diff ε x : ℝ) :
    truncExpansion 1 ε (kppPolyMode D_diff) x 0 = x * (2 - x) := by
  refine truncExpansion_initial_cond ε (S := Set.univ)
    (fun y _ ↦ kppPolyMode_zero D_diff y 0) (fun i hi1 hip y _ ↦ ?_) x trivial
  obtain rfl : i = 1 := by omega
  simp

/-- `kppPolyMode D_diff` solves the first-order KPP--Fisher perturbative PDE hierarchy with constant
forcing $2 D_{\mathrm{diff}}$ on all of $\mathbb{R}^2$. -/
theorem isPerturbativeHierarchySol_kppPolyMode (D_diff : ℝ) :
    IsPerturbativeHierarchySol (kppLinearOp D_diff) 2 1 (kppPolyCoeff 1 1)
      (fun _ _ ↦ 2 * D_diff) (kppPolyMode D_diff) Set.univ := by
  rw [isPerturbativeHierarchySol_iff]
  refine ⟨fun i _ ↦ contDiff_kppPolyMode D_diff i (2 : ℕ), fun x t _ ↦ ?_,
    fun j hj1 hjp x t _ ↦ ?_⟩
  · rw [kppLinearOp_eval]
    have hdt : deriv (fun s ↦ kppPolyMode D_diff 0 x s) t = 0 := deriv_const t (x * (2 - x))
    have hdx : deriv (deriv (fun y ↦ kppPolyMode D_diff 0 y t)) x = -2 :=
      deriv_deriv_of_hasDerivAt (f' := fun z ↦ 2 - 2 * z)
        (fun z ↦ ((hasDerivAt_id z).mul ((hasDerivAt_const z 2).sub
          (hasDerivAt_id z))).congr_deriv (by dsimp; ring))
        (((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring))
    rw [hdt, hdx]; ring
  · obtain rfl : j = 1 := by omega
    rw [kppLinearOp_eval, pertForcing_one, show (2 : ℕ) = 1 + 1 from rfl,
      polyPerturbation_kppPolyCoeff, kppPolyMode_zero]
    have hdt : deriv (fun s ↦ kppPolyMode D_diff 1 x s) t =
        (2 * x - 5 * x ^ 2 + 4 * x ^ 3 - x ^ 4) +
          2 * D_diff * t * (-5 + 12 * x - 6 * x ^ 2) - 12 * D_diff ^ 2 * t ^ 2 := by
      have h1 := (hasDerivAt_id t).mul_const (2 * x - 5 * x ^ 2 + 4 * x ^ 3 - x ^ 4)
      have h2 := ((hasDerivAt_pow 2 t).const_mul D_diff).mul_const (-5 + 12 * x - 6 * x ^ 2)
      have h3 := (hasDerivAt_pow 3 t).const_mul (4 * D_diff ^ 2)
      exact (((h1.add h2).sub h3).congr_deriv (by push_cast; ring)).deriv
    have hdx : deriv (deriv (fun y ↦ kppPolyMode D_diff 1 y t)) x =
        t * (-10 + 24 * x - 12 * x ^ 2) - 12 * D_diff * t ^ 2 := by
      refine deriv_deriv_of_hasDerivAt
        (f' := fun z ↦ t * (2 - 10 * z + 12 * z ^ 2 - 4 * z ^ 3) +
          D_diff * t ^ 2 * (12 - 12 * z)) (fun z ↦ ?_) ?_
      · have hp4 : HasDerivAt (fun y ↦ 2 * y - 5 * y ^ 2 + 4 * y ^ 3 - y ^ 4)
            (2 - 10 * z + 12 * z ^ 2 - 4 * z ^ 3) z :=
          (((((hasDerivAt_id z).const_mul 2).sub ((hasDerivAt_pow 2 z).const_mul 5)).add
            ((hasDerivAt_pow 3 z).const_mul 4)).sub (hasDerivAt_pow 4 z)).congr_deriv
              (by dsimp; ring)
        have hp2 : HasDerivAt (fun y ↦ -5 + 12 * y - 6 * y ^ 2) (12 - 12 * z) z :=
          (((hasDerivAt_const z (-5 : ℝ)).add ((hasDerivAt_id z).const_mul 12)).sub
            ((hasDerivAt_pow 2 z).const_mul 6)).congr_deriv (by dsimp; ring)
        exact (((hp4.const_mul t).add (hp2.const_mul (D_diff * t ^ 2))).sub
          (hasDerivAt_const z (4 * D_diff ^ 2 * t ^ 3))).congr_deriv (by ring)
      · have hq1 : HasDerivAt (fun z ↦ 2 - 10 * z + 12 * z ^ 2 - 4 * z ^ 3)
            (-10 + 24 * x - 12 * x ^ 2) x :=
          ((((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_id x).const_mul 10)).add
            ((hasDerivAt_pow 2 x).const_mul 12)).sub
            ((hasDerivAt_pow 3 x).const_mul 4)).congr_deriv (by dsimp; ring)
        have hq2 : HasDerivAt (fun z ↦ 12 - 12 * z) (-12) x :=
          ((hasDerivAt_const x (12 : ℝ)).sub
            ((hasDerivAt_id x).const_mul 12)).congr_deriv (by ring)
        exact ((hq1.const_mul t).add (hq2.const_mul (D_diff * t ^ 2))).congr_deriv (by ring)
    rw [hdt, hdx]; ring

private lemma abs_kppPolyMode_le {D_diff : ℝ} (hD : 0 < D_diff) {i : ℕ} (hi : i ≤ 1)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 2) (ht : t ∈ Set.Icc 0 1) :
    |kppPolyMode D_diff i x t| ≤ 1 + 5 * D_diff + 4 * D_diff ^ 2 := by
  rcases hx with ⟨hx0, hx2⟩; rcases ht with ⟨ht0, ht1⟩
  have hu0_nonneg : 0 ≤ x * (2 - x) := mul_nonneg hx0 (by linarith)
  have hu0_le_one : x * (2 - x) ≤ 1 := by nlinarith [sq_nonneg (x - 1)]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · rw [kppPolyMode_zero, abs_of_nonneg hu0_nonneg]; nlinarith [sq_nonneg D_diff]
  · rw [kppPolyMode_one]
    have hfac1 : 2 * x - 5 * x ^ 2 + 4 * x ^ 3 - x ^ 4 =
        (x * (2 - x)) * (1 - x * (2 - x)) := by ring
    have hp4_nonneg : 0 ≤ 2 * x - 5 * x ^ 2 + 4 * x ^ 3 - x ^ 4 := by
      rw [hfac1]; exact mul_nonneg hu0_nonneg (by linarith)
    have hp4_le_one : 2 * x - 5 * x ^ 2 + 4 * x ^ 3 - x ^ 4 ≤ 1 := by rw [hfac1]; nlinarith
    have hp2_abs : |-5 + 12 * x - 6 * x ^ 2| ≤ 5 := by
      rw [abs_le]; have hsq : (x - 1) ^ 2 ≤ 1 := by nlinarith
      constructor <;> nlinarith [sq_nonneg (x - 1)]
    have ht2_le : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
    have ht3_le : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht1
    have hb1 : |t * (2 * x - 5 * x ^ 2 + 4 * x ^ 3 - x ^ 4)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht0, abs_of_nonneg hp4_nonneg]; nlinarith
    have hb2 : |D_diff * t ^ 2 * (-5 + 12 * x - 6 * x ^ 2)| ≤ 5 * D_diff := by
      rw [abs_mul, abs_mul, abs_of_pos hD, abs_of_nonneg (sq_nonneg t), mul_assoc]
      have htp2 : t ^ 2 * |-5 + 12 * x - 6 * x ^ 2| ≤ 1 * 5 :=
        mul_le_mul ht2_le hp2_abs (abs_nonneg _) zero_le_one
      linarith [mul_le_mul_of_nonneg_left htp2 hD.le]
    have hb3 : |4 * D_diff ^ 2 * t ^ 3| ≤ 4 * D_diff ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * D_diff ^ 2),
        abs_of_nonneg (pow_nonneg ht0 3)]
      nlinarith [sq_nonneg D_diff]
    have htri1 := abs_sub
      (t * (2 * x - 5 * x ^ 2 + 4 * x ^ 3 - x ^ 4) + D_diff * t ^ 2 * (-5 + 12 * x - 6 * x ^ 2))
      (4 * D_diff ^ 2 * t ^ 3)
    have htri2 := abs_add_le (t * (2 * x - 5 * x ^ 2 + 4 * x ^ 3 - x ^ 4))
      (D_diff * t ^ 2 * (-5 + 12 * x - 6 * x ^ 2))
    linarith

/-- Quantitative $O(|\varepsilon|^2)$ KPP--Fisher PDE residual bound for `kppPolyMode D_diff`
($D_{\mathrm{diff}} > 0$) on $[0, 2] \times [0, 1]$ for all $|\varepsilon| \le \varepsilon_0$. -/
theorem abs_kppFisherResidual_kppPolyMode_le {D_diff ε ε₀ x t : ℝ} (hD : 0 < D_diff)
    (hε : |ε| ≤ ε₀) (hx : x ∈ Set.Icc 0 2) (ht : t ∈ Set.Icc 0 1) :
    |kppFisherResidual D_diff 1 1 ε (fun _ _ ↦ 2 * D_diff)
        (truncExpansion 1 ε (kppPolyMode D_diff)) x t| ≤
      |ε| ^ 2 * pertRemainderBound 2 1 1 (1 + 5 * D_diff + 4 * D_diff ^ 2) ε₀ := by
  rw [← nonlinearPDEResidual_kppFisher_eq]
  exact abs_nonlinearPDEResidual_truncExpansion_le (kppLinearOp D_diff) 2 1
    (isPerturbativeHierarchySol_kppPolyMode D_diff) (Set.mem_univ (x, t))
    (fun i hi ↦ abs_kppPolyMode_le hD hi hx ht)
    (fun l _ ↦ abs_kppPolyCoeff_le_one 1 1 l) hε

/-! ### 2. Perturbed Nonlinear Wave Equation -/

/-- One-dimensional d'Alembert wave operator $\mathcal{D} = \partial_{tt} - c^2 \partial_{xx}$ of
order $2$ with wave speed $c \in \mathbb{R}$. -/
def waveLinearOp (c : ℝ) : LinearPDEOp 2 where
  coeff α :=
    if α = (0, 2) then fun _ _ ↦ 1 else if α = (2, 0) then fun _ _ ↦ -(c ^ 2) else 0

theorem waveLinearOp_def (c : ℝ) :
    waveLinearOp c = { coeff := fun α ↦
      if α = (0, 2) then fun _ _ ↦ 1 else if α = (2, 0) then fun _ _ ↦ -(c ^ 2) else 0 } := rfl

@[simp, grind =] theorem waveLinearOp_coeff_zero_two (c x t : ℝ) :
    (waveLinearOp c).coeff (0, 2) x t = 1 := rfl

@[simp, grind =] theorem waveLinearOp_coeff_two_zero (c x t : ℝ) :
    (waveLinearOp c).coeff (2, 0) x t = -(c ^ 2) := rfl

/-- All multi-indices outside `{(0, 2), (2, 0)}` carry zero coefficient in `waveLinearOp`. -/
theorem waveLinearOp_coeff_of_ne (c : ℝ) {α : ℕ × ℕ}
    (h02 : α ≠ (0, 2)) (h20 : α ≠ (2, 0)) (x t : ℝ) :
    (waveLinearOp c).coeff α x t = 0 := by simp [waveLinearOp, h02, h20]

/-- Pointwise evaluation of `waveLinearOp c` yields
$\partial_{tt} u(x, t) - c^2 \partial_{xx} u(x, t)$. -/
@[grind =]
theorem waveLinearOp_eval (c : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    (waveLinearOp c).eval u x t =
      deriv (deriv (fun s ↦ u x s)) t - c ^ 2 * deriv (deriv (fun y ↦ u y t)) x := by
  rw [eval_two_term_op (waveLinearOp c) (0, 2) (2, 0) (by decide) (by decide) (by decide)
    (fun α h1 h2 y s ↦ waveLinearOp_coeff_of_ne c h1 h2 y s),
    waveLinearOp_coeff_zero_two, waveLinearOp_coeff_two_zero,
    partialDeriv2D_zero_two, partialDeriv2D_two_zero]
  ring

/-- Polynomial coefficients of the cubic Klein--Gordon / sine-Gordon Taylor perturbation
$P(z) = z - \frac{1}{6} z^3$. -/
def cubicWavePolyCoeff (l : ℕ) : ℝ :=
  if l = 1 then 1 else if l = 3 then -(1 / 6) else 0

theorem cubicWavePolyCoeff_def :
    cubicWavePolyCoeff = fun l ↦ if l = 1 then 1 else if l = 3 then -(1 / 6) else 0 := rfl

@[simp, grind =] theorem cubicWavePolyCoeff_apply (l : ℕ) :
    cubicWavePolyCoeff l = if l = 1 then 1 else if l = 3 then -(1 / 6) else 0 := rfl

/-- Evaluating `polyPerturbation 3 cubicWavePolyCoeff` produces $z - \frac{1}{6} z^3$. -/
@[grind =]
theorem polyPerturbation_cubicWave (z : ℝ) :
    polyPerturbation 3 cubicWavePolyCoeff z = z - (1 / 6) * z ^ 3 := by
  simp [polyPerturbation_apply, Finset.sum_range_succ, cubicWavePolyCoeff]; ring

/-- Pointwise residual
$\partial_{tt} u(x, t) - c^2 \partial_{xx} u(x, t) +
\varepsilon (u(x, t) - \frac{1}{6} u(x, t)^3) - f(x, t)$
of the cubic perturbed wave equation. -/
def cubicWaveResidual (c ε : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (deriv (fun s ↦ u x s)) t - c ^ 2 * deriv (deriv (fun y ↦ u y t)) x +
    ε * (u x t - (1 / 6) * u x t ^ 3) - f x t

theorem cubicWaveResidual_def (c ε : ℝ) (f u : ℝ → ℝ → ℝ) :
    cubicWaveResidual c ε f u = fun x t ↦
      deriv (deriv (fun s ↦ u x s)) t - c ^ 2 * deriv (deriv (fun y ↦ u y t)) x +
        ε * (u x t - (1 / 6) * u x t ^ 3) - f x t := rfl

@[simp, grind =]
theorem cubicWaveResidual_apply (c ε : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    cubicWaveResidual c ε f u x t =
      deriv (deriv (fun s ↦ u x s)) t - c ^ 2 * deriv (deriv (fun y ↦ u y t)) x +
        ε * (u x t - (1 / 6) * u x t ^ 3) - f x t := rfl

/-- Exact reduction of `nonlinearPDEResidual` for `(waveLinearOp c, 3, cubicWavePolyCoeff)` to
`cubicWaveResidual`. -/
theorem nonlinearPDEResidual_cubicWave_eq (c ε : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    nonlinearPDEResidual (waveLinearOp c) 3 cubicWavePolyCoeff ε f u x t =
      cubicWaveResidual c ε f u x t := by
  rw [nonlinearPDEResidual_apply, waveLinearOp_eval, polyPerturbation_cubicWave,
    cubicWaveResidual_apply]

/-- Every coefficient of `cubicWavePolyCoeff` has magnitude at most $1$. -/
theorem abs_cubicWavePolyCoeff_le_one (l : ℕ) : |cubicWavePolyCoeff l| ≤ 1 := by
  rw [cubicWavePolyCoeff_apply]; split_ifs <;> norm_num

/-- Two-sided perturbation bound `IsAbsBoundedPerturbationSpec 3 cubicWavePolyCoeff ε` whenever
$|\varepsilon| < 1$. -/
theorem isAbsBoundedPerturbationSpec_cubicWave {ε : ℝ} (hε : |ε| < 1) :
    IsAbsBoundedPerturbationSpec 3 cubicWavePolyCoeff ε :=
  ⟨fun l _ ↦ abs_cubicWavePolyCoeff_le_one l, hε⟩

/-- Benchmark perturbation-specification verification for the cubic wave equation at
$\varepsilon = 3 / 4$ ($0.75$) and $c = 1$: both `IsAbsBoundedPerturbationSpec` and
`IsBoundedPerturbationSpec` hold, and $(waveLinearOp\ 1)$ reduces to
$\partial_{tt} - \partial_{xx}$. -/
theorem isAbsBoundedPerturbationSpec_cubicWave_benchmark :
    IsAbsBoundedPerturbationSpec 3 cubicWavePolyCoeff (3 / 4) ∧
      IsBoundedPerturbationSpec 3 cubicWavePolyCoeff (3 / 4) ∧
      ∀ u x t, (waveLinearOp 1).eval u x t =
        deriv (deriv (fun s ↦ u x s)) t - deriv (deriv (fun y ↦ u y t)) x := by
  have habs := isAbsBoundedPerturbationSpec_cubicWave (ε := 3 / 4) (by norm_num)
  refine ⟨habs, habs.toIsBoundedPerturbationSpec, fun u x t ↦ ?_⟩
  rw [waveLinearOp_eval]; ring

/-! #### Benchmark Cauchy-Data Wave Hierarchy (`u(x, 0) = 0`, `∂_t u(x, 0) = 1`) -/

/-- Exact first-order perturbative hierarchy for the unforced cubic wave equation ($c = 1$, $f = 0$)
with benchmark initial displacement $u(x, 0) = 0$ and unit initial velocity
$\partial_t u(x, 0) = 1$: $u_0(x, t) = t$, $u_1(x, t) = -\frac{1}{6} t^3 + \frac{1}{120} t^5$, and
$u_j \equiv 0$ for $j \ge 2$. -/
def waveCauchyMode : ℕ → ℝ → ℝ → ℝ
  | 0, _, t => t
  | 1, _, t => -(1 / 6) * t ^ 3 + (1 / 120) * t ^ 5
  | _ + 2, _, _ => 0

@[simp, grind =] theorem waveCauchyMode_zero (x t : ℝ) : waveCauchyMode 0 x t = t := rfl

@[simp, grind =] theorem waveCauchyMode_one (x t : ℝ) :
    waveCauchyMode 1 x t = -(1 / 6) * t ^ 3 + (1 / 120) * t ^ 5 := rfl

@[simp, grind =] theorem waveCauchyMode_add_two (j : ℕ) (x t : ℝ) :
    waveCauchyMode (j + 2) x t = 0 := rfl

/-- Smoothness ($C^k$ for every $k$) of each mode of `waveCauchyMode`. -/
theorem contDiff_waveCauchyMode (i : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (Function.uncurry (waveCauchyMode i)) := by
  match i with
  | 0 => exact contDiff_snd
  | 1 =>
    exact (contDiff_const.mul (contDiff_snd.pow 3)).add (contDiff_const.mul (contDiff_snd.pow 5))
  | _ + 2 => exact contDiff_const

/-- `waveCauchyMode` solves the first-order unforced cubic wave hierarchy on $\mathbb{R}^2$. -/
theorem isPerturbativeHierarchySol_waveCauchyMode :
    IsPerturbativeHierarchySol (waveLinearOp 1) 3 1 cubicWavePolyCoeff
      0 waveCauchyMode Set.univ := by
  rw [isPerturbativeHierarchySol_iff]
  refine ⟨fun i _ ↦ contDiff_waveCauchyMode i (2 : ℕ), fun x t _ ↦ ?_, fun j hj1 hjp x t _ ↦ ?_⟩
  · have hdt : deriv (deriv (fun s ↦ waveCauchyMode 0 x s)) t = 0 :=
      deriv_deriv_of_hasDerivAt (fun s ↦ hasDerivAt_id s) (hasDerivAt_const t 1)
    have hdx : deriv (deriv (fun y ↦ waveCauchyMode 0 y t)) x = 0 :=
      deriv_deriv_of_hasDerivAt (fun y ↦ hasDerivAt_const y t) (hasDerivAt_const x 0)
    rw [waveLinearOp_eval, hdt, hdx]
    change (0 : ℝ) - 1 ^ 2 * 0 = 0; ring
  · obtain rfl : j = 1 := by omega
    rw [waveLinearOp_eval, pertForcing_one, polyPerturbation_cubicWave, waveCauchyMode_zero]
    have hdt : deriv (deriv (fun s ↦ waveCauchyMode 1 x s)) t = -t + (1 / 6) * t ^ 3 :=
      deriv_deriv_of_hasDerivAt (f' := fun s ↦ -(1 / 2) * s ^ 2 + (1 / 24) * s ^ 4)
        (fun s ↦ (((hasDerivAt_pow 3 s).const_mul (-(1 / 6 : ℝ))).add
          ((hasDerivAt_pow 5 s).const_mul (1 / 120 : ℝ))).congr_deriv (by push_cast; ring))
        ((((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))).add
          ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).congr_deriv (by push_cast; ring))
    have hdx : deriv (deriv (fun y ↦ waveCauchyMode 1 y t)) x = 0 :=
      deriv_deriv_of_hasDerivAt
        (fun y ↦ hasDerivAt_const y (-(1 / 6) * t ^ 3 + (1 / 120) * t ^ 5))
        (hasDerivAt_const x 0)
    rw [hdt, hdx]; ring

/-- For every $\varepsilon \in \mathbb{R}$ and $x \in \mathbb{R}$, the truncated expansion of
`waveCauchyMode` satisfies both the homogeneous initial displacement $u^{[1]}(x, 0) = 0$ and the
inhomogeneous unit initial velocity $\partial_t u^{[1]}(x, 0) = 1$. -/
theorem truncExpansion_waveCauchyMode_initial_data (ε x : ℝ) :
    truncExpansion 1 ε waveCauchyMode x 0 = 0 ∧
      deriv (fun s ↦ truncExpansion 1 ε waveCauchyMode x s) 0 = 1 := by
  refine ⟨?_, ?_⟩
  · refine truncExpansion_initial_cond ε (S := Set.univ) (g := fun _ ↦ 0)
      (fun _ _ ↦ rfl) (fun i hi1 hip _ _ ↦ ?_) x trivial
    obtain rfl : i = 1 := by omega
    norm_num [waveCauchyMode_one]
  · rw [← partialDeriv2D_zero_one]
    refine partialDeriv2D_truncExpansion_of_higher_zero (k := 1) ε (0, 1) (φ := fun _ _ ↦ 1)
      (fun i _ ↦ contDiff_waveCauchyMode i (1 : ℕ)) (by decide) ?_ ?_
    · rw [partialDeriv2D_zero_one]; exact (hasDerivAt_id (0 : ℝ)).deriv
    · intro i hi1 hip
      obtain rfl : i = 1 := by omega
      rw [partialDeriv2D_zero_one]
      exact ((((hasDerivAt_pow 3 (0 : ℝ)).const_mul (-(1 / 6 : ℝ))).add
        ((hasDerivAt_pow 5 (0 : ℝ)).const_mul (1 / 120 : ℝ))).congr_deriv (by norm_num)).deriv

/-! #### Spatially and Temporally Non-Constant Wave Hierarchy (`waveSpacetimeMode`) -/

/-- Explicit genuinely two-dimensional space-time modes for the unforced cubic wave hierarchy
($c = 1$, $f = 0$):
$u_0(x, t) = x t$,
$u_1(x, t) = -\frac{1}{6} x t^3 + \frac{1}{120} x^3 t^5 + \frac{1}{840} x t^7$, and
$u_j \equiv 0$ for $j \ge 2$. -/
def waveSpacetimeMode : ℕ → ℝ → ℝ → ℝ
  | 0, x, t => x * t
  | 1, x, t => -(1 / 6) * x * t ^ 3 + (1 / 120) * x ^ 3 * t ^ 5 + (1 / 840) * x * t ^ 7
  | _ + 2, _, _ => 0

@[simp, grind =] theorem waveSpacetimeMode_zero (x t : ℝ) : waveSpacetimeMode 0 x t = x * t := rfl

@[simp, grind =] theorem waveSpacetimeMode_one (x t : ℝ) :
    waveSpacetimeMode 1 x t =
      -(1 / 6) * x * t ^ 3 + (1 / 120) * x ^ 3 * t ^ 5 + (1 / 840) * x * t ^ 7 := rfl

@[simp, grind =] theorem waveSpacetimeMode_add_two (j : ℕ) (x t : ℝ) :
    waveSpacetimeMode (j + 2) x t = 0 := rfl

/-- Smoothness ($C^k$ for every $k$) of each mode of `waveSpacetimeMode`. -/
theorem contDiff_waveSpacetimeMode (i : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (Function.uncurry (waveSpacetimeMode i)) := by
  match i with
  | 0 => exact contDiff_fst.mul contDiff_snd
  | 1 =>
    have h1 : ContDiff ℝ k (fun q : ℝ × ℝ ↦ -(1 / 6 : ℝ) * q.1 * q.2 ^ 3) :=
      (contDiff_const.mul contDiff_fst).mul (contDiff_snd.pow 3)
    have h2 : ContDiff ℝ k (fun q : ℝ × ℝ ↦ (1 / 120 : ℝ) * q.1 ^ 3 * q.2 ^ 5) :=
      (contDiff_const.mul (contDiff_fst.pow 3)).mul (contDiff_snd.pow 5)
    have h3 : ContDiff ℝ k (fun q : ℝ × ℝ ↦ (1 / 840 : ℝ) * q.1 * q.2 ^ 7) :=
      (contDiff_const.mul contDiff_fst).mul (contDiff_snd.pow 7)
    exact (h1.add h2).add h3
  | _ + 2 => exact contDiff_const

/-- `waveSpacetimeMode` solves the first-order unforced cubic wave hierarchy on all of
$\mathbb{R}^2$, with non-vanishing canceling $\partial_{tt} u_1$ and $\partial_{xx} u_1$ curvature
terms. -/
theorem isPerturbativeHierarchySol_waveSpacetimeMode :
    IsPerturbativeHierarchySol (waveLinearOp 1) 3 1 cubicWavePolyCoeff
      0 waveSpacetimeMode Set.univ := by
  rw [isPerturbativeHierarchySol_iff]
  refine ⟨fun i _ ↦ contDiff_waveSpacetimeMode i (2 : ℕ), fun x t _ ↦ ?_,
    fun j hj1 hjp x t _ ↦ ?_⟩
  · have hdt : deriv (deriv (fun s ↦ waveSpacetimeMode 0 x s)) t = 0 :=
      deriv_deriv_of_hasDerivAt (f' := fun _ ↦ x)
        (fun s ↦ ((hasDerivAt_id s).const_mul x).congr_deriv (mul_one x)) (hasDerivAt_const t x)
    have hdx : deriv (deriv (fun y ↦ waveSpacetimeMode 0 y t)) x = 0 :=
      deriv_deriv_of_hasDerivAt (f' := fun _ ↦ t)
        (fun y ↦ ((hasDerivAt_id y).mul_const t).congr_deriv (one_mul t)) (hasDerivAt_const x t)
    rw [waveLinearOp_eval, hdt, hdx]
    change (0 : ℝ) - 1 ^ 2 * 0 = 0; ring
  · obtain rfl : j = 1 := by omega
    rw [waveLinearOp_eval, pertForcing_one, polyPerturbation_cubicWave, waveSpacetimeMode_zero]
    have hdt : deriv (deriv (fun s ↦ waveSpacetimeMode 1 x s)) t =
        -x * t + (1 / 6) * x ^ 3 * t ^ 3 + (1 / 20) * x * t ^ 5 := by
      refine deriv_deriv_of_hasDerivAt
        (f' := fun s ↦ -(1 / 2) * x * s ^ 2 + (1 / 24) * x ^ 3 * s ^ 4 + (1 / 120) * x * s ^ 6)
        (fun s ↦ ?_) ?_
      · have h1 := (hasDerivAt_pow 3 s).const_mul (-(1 / 6 : ℝ) * x)
        have h2 := (hasDerivAt_pow 5 s).const_mul ((1 / 120 : ℝ) * x ^ 3)
        have h3 := (hasDerivAt_pow 7 s).const_mul ((1 / 840 : ℝ) * x)
        exact ((h1.add h2).add h3).congr_deriv (by push_cast; ring)
      · have h1 := (hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ) * x)
        have h2 := (hasDerivAt_pow 4 t).const_mul ((1 / 24 : ℝ) * x ^ 3)
        have h3 := (hasDerivAt_pow 6 t).const_mul ((1 / 120 : ℝ) * x)
        exact ((h1.add h2).add h3).congr_deriv (by push_cast; ring)
    have hdx : deriv (deriv (fun y ↦ waveSpacetimeMode 1 y t)) x = (1 / 20) * x * t ^ 5 := by
      refine deriv_deriv_of_hasDerivAt
        (f' := fun z ↦ -(1 / 6) * t ^ 3 + (1 / 40) * z ^ 2 * t ^ 5 + (1 / 840) * t ^ 7)
        (fun z ↦ ?_) ?_
      · have h1 := ((hasDerivAt_id z).const_mul (-(1 / 6 : ℝ))).mul_const (t ^ 3)
        have h2 := ((hasDerivAt_pow 3 z).const_mul (1 / 120 : ℝ)).mul_const (t ^ 5)
        have h3 := ((hasDerivAt_id z).const_mul (1 / 840 : ℝ)).mul_const (t ^ 7)
        exact ((h1.add h2).add h3).congr_deriv (by push_cast; ring)
      · have h1 := hasDerivAt_const x (-(1 / 6 : ℝ) * t ^ 3)
        have h2 := ((hasDerivAt_pow 2 x).const_mul (1 / 40 : ℝ)).mul_const (t ^ 5)
        have h3 := hasDerivAt_const x ((1 / 840 : ℝ) * t ^ 7)
        exact ((h1.add h2).add h3).congr_deriv (by push_cast; ring)
    rw [hdt, hdx]; ring

/-- Homogeneous initial displacement and velocity of `waveSpacetimeMode 1`, together with exact
preservation of $u^{[1]}(x, 0) = 0$ and $\partial_t u^{[1]}(x, 0) = x$ for every $\varepsilon$. -/
theorem waveSpacetimeMode_initial_data (ε x : ℝ) :
    waveSpacetimeMode 1 x 0 = 0 ∧
      deriv (fun s ↦ waveSpacetimeMode 1 x s) 0 = 0 ∧
      truncExpansion 1 ε waveSpacetimeMode x 0 = 0 ∧
      deriv (fun s ↦ truncExpansion 1 ε waveSpacetimeMode x s) 0 = x := by
  have hd1 : deriv (fun s ↦ waveSpacetimeMode 1 x s) 0 = 0 := by
    have h1 := (hasDerivAt_pow 3 (0 : ℝ)).const_mul (-(1 / 6 : ℝ) * x)
    have h2 := (hasDerivAt_pow 5 (0 : ℝ)).const_mul ((1 / 120 : ℝ) * x ^ 3)
    have h3 := (hasDerivAt_pow 7 (0 : ℝ)).const_mul ((1 / 840 : ℝ) * x)
    exact (((h1.add h2).add h3).congr_deriv (by norm_num)).deriv
  refine ⟨by norm_num [waveSpacetimeMode_one], hd1, ?_, ?_⟩
  · refine truncExpansion_initial_cond ε (S := Set.univ) (g := fun _ ↦ 0)
      (fun y _ ↦ by simp [waveSpacetimeMode_zero]) (fun i hi1 hip y _ ↦ ?_) x trivial
    obtain rfl : i = 1 := by omega
    norm_num [waveSpacetimeMode_one]
  · rw [← partialDeriv2D_zero_one]
    refine partialDeriv2D_truncExpansion_of_higher_zero (k := 1) ε (0, 1) (φ := fun y _ ↦ y)
      (fun i _ ↦ contDiff_waveSpacetimeMode i (1 : ℕ)) (by decide) ?_ ?_
    · rw [partialDeriv2D_zero_one]
      exact (((hasDerivAt_id (0 : ℝ)).const_mul x).congr_deriv (mul_one x)).deriv
    · intro i hi1 hip
      obtain rfl : i = 1 := by omega
      rwa [partialDeriv2D_zero_one]

private lemma abs_waveSpacetimeMode_le_two {i : ℕ} (hi : i ≤ 1) {x t : ℝ}
    (hx : x ∈ Set.Icc 0 2) (ht : t ∈ Set.Icc 0 1) :
    |waveSpacetimeMode i x t| ≤ 2 := by
  rcases hx with ⟨hx0, hx2⟩; rcases ht with ⟨ht0, ht1⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · rw [waveSpacetimeMode_zero, abs_of_nonneg (mul_nonneg hx0 ht0)]; nlinarith
  · rw [waveSpacetimeMode_one]
    have hx3 : x ^ 3 ≤ 8 := by
      have h := pow_le_pow_left₀ hx0 hx2 3; norm_num at h; exact h
    have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht1
    have ht5 : t ^ 5 ≤ 1 := pow_le_one₀ ht0 ht1
    have ht7 : t ^ 7 ≤ 1 := pow_le_one₀ ht0 ht1
    have hb1 : |-(1 / 6 : ℝ) * x * t ^ 3| ≤ 1 / 3 := by
      rw [show -(1 / 6 : ℝ) * x * t ^ 3 = -((1 / 6 : ℝ) * (x * t ^ 3)) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
      linarith [mul_le_mul hx2 ht3 (pow_nonneg ht0 3) (by norm_num)]
    have hb2 : |(1 / 120 : ℝ) * x ^ 3 * t ^ 5| ≤ 1 / 15 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [mul_le_mul hx3 ht5 (pow_nonneg ht0 5) (by norm_num)]
    have hb3 : |(1 / 840 : ℝ) * x * t ^ 7| ≤ 1 / 420 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [mul_le_mul hx2 ht7 (pow_nonneg ht0 7) (by norm_num)]
    have htri1 := abs_add_le (-(1 / 6) * x * t ^ 3 + (1 / 120) * x ^ 3 * t ^ 5)
      ((1 / 840) * x * t ^ 7)
    have htri2 := abs_add_le (-(1 / 6) * x * t ^ 3) ((1 / 120) * x ^ 3 * t ^ 5)
    linarith

/-- Quantitative $O(|\varepsilon|^2)$ cubic wave residual bound for `waveSpacetimeMode` on
$[0, 2] \times [0, 1]$ for all $|\varepsilon| \le 1$. -/
theorem abs_cubicWaveResidual_waveSpacetimeMode_le {ε x t : ℝ} (hε : |ε| ≤ 1)
    (hx : x ∈ Set.Icc 0 2) (ht : t ∈ Set.Icc 0 1) :
    |cubicWaveResidual 1 ε 0 (truncExpansion 1 ε waveSpacetimeMode) x t| ≤ 85 * |ε| ^ 2 := by
  rw [← nonlinearPDEResidual_cubicWave_eq]
  have hres := abs_nonlinearPDEResidual_truncExpansion_le (waveLinearOp 1) 3 1
    isPerturbativeHierarchySol_waveSpacetimeMode (Set.mem_univ (x, t))
    (fun i hi ↦ abs_waveSpacetimeMode_le_two hi hx ht)
    (fun l _ ↦ abs_cubicWavePolyCoeff_le_one l) hε
  change _ ≤ |ε| ^ 2 * pertRemainderBound 3 1 1 2 1 at hres
  have hbnd : pertRemainderBound 3 1 1 2 1 ≤ 85 := by
    refine (pertRemainderBound_le (by norm_num) (by norm_num) (by norm_num)).trans ?_
    simp [Finset.sum_range_succ]; norm_num
  have hmul : |ε| ^ 2 * pertRemainderBound 3 1 1 2 1 ≤ |ε| ^ 2 * 85 :=
    mul_le_mul_of_nonneg_left hbnd (by positivity)
  linarith

/-- Concrete residual bound for `waveSpacetimeMode` at the benchmark perturbation parameter
$\varepsilon = 3 / 4$ on $[0, 2] \times [0, 1]$. -/
theorem abs_cubicWaveResidual_waveSpacetimeMode_at_three_quarters {x t : ℝ}
    (hx : x ∈ Set.Icc 0 2) (ht : t ∈ Set.Icc 0 1) :
    |cubicWaveResidual 1 (3 / 4) 0 (truncExpansion 1 (3 / 4) waveSpacetimeMode) x t| ≤
      (3 / 4 : ℝ) ^ 2 * pertRemainderBound 3 1 1 2 (3 / 4) ∧
    |cubicWaveResidual 1 (3 / 4) 0 (truncExpansion 1 (3 / 4) waveSpacetimeMode) x t| ≤
      765 / 16 := by
  refine ⟨?_, ?_⟩
  · rw [← nonlinearPDEResidual_cubicWave_eq]
    have hres := abs_nonlinearPDEResidual_truncExpansion_le (waveLinearOp 1) 3 1
      isPerturbativeHierarchySol_waveSpacetimeMode (Set.mem_univ (x, t))
      (fun i hi ↦ abs_waveSpacetimeMode_le_two hi hx ht)
      (fun l _ ↦ abs_cubicWavePolyCoeff_le_one l)
      (ε := 3 / 4) (ε₀ := 3 / 4) (by norm_num)
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] using hres
  · have h85 := abs_cubicWaveResidual_waveSpacetimeMode_le (ε := 3 / 4) (by norm_num) hx ht
    have hval : (85 : ℝ) * |(3 / 4 : ℝ)| ^ 2 = 765 / 16 := by norm_num
    rwa [hval] at h85

/-! ### 3. Perturbative Viscous Burgers Extension via Derivative Jets -/

/-- Two-component jet index tuple $\beta = ((0, 0), (1, 0))$ picking out $(u, \partial_x u)$. -/
def burgersJetIndices : Fin 2 → ℕ × ℕ := ![(0, 0), (1, 0)]

theorem burgersJetIndices_def : burgersJetIndices = ![(0, 0), (1, 0)] := rfl

@[simp, grind =] theorem burgersJetIndices_zero : burgersJetIndices 0 = (0, 0) := rfl

@[simp, grind =] theorem burgersJetIndices_one : burgersJetIndices 1 = (1, 0) := rfl

/-- Bivariate convective polynomial $Q(X_0, X_1) = X_0 X_1$ representing the Burgers transport term
$u \partial_x u$ on the jet $(u, \partial_x u)$. -/
def burgersConvectivePoly : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1

theorem burgersConvectivePoly_def : burgersConvectivePoly = MvPolynomial.X 0 * MvPolynomial.X 1 :=
  rfl

/-- Evaluating `burgersConvectivePoly` on the jet of $u$ along `burgersJetIndices` yields the
convective derivative $u(x, t) \partial_x u(x, t)$. -/
@[simp, grind =]
theorem eval_burgersConvectivePoly_jetEval (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    MvPolynomial.eval (jetEval burgersJetIndices u x t) burgersConvectivePoly =
      u x t * deriv (fun y ↦ u y t) x := by
  rw [burgersConvectivePoly_def, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X,
    jetEval_apply, jetEval_apply, burgersJetIndices_zero, burgersJetIndices_one,
    partialDeriv2D_zero_zero, partialDeriv2D_one_zero]

/-- Pointwise evaluation of `jetNonlinearPDEResidual` for the perturbative viscous Burgers equation
$\partial_t u - \nu \partial_{xx} u + \varepsilon u \partial_x u = f$. -/
theorem jetNonlinearPDEResidual_burgers_eq (ν ε : ℝ) (f u : ℝ → ℝ → ℝ) (x t : ℝ) :
    jetNonlinearPDEResidual (kppLinearOp ν) burgersJetIndices burgersConvectivePoly ε f u x t =
      deriv (fun s ↦ u x s) t - ν * deriv (deriv (fun y ↦ u y t)) x +
        ε * (u x t * deriv (fun y ↦ u y t) x) - f x t := by
  rw [jetNonlinearPDEResidual_apply, kppLinearOp_eval, eval_burgersConvectivePoly_jetEval]

/-- At unit coupling $\varepsilon = 1$ and zero forcing $f = 0$, `jetNonlinearPDEResidual` for
`(kppLinearOp ν, burgersJetIndices, burgersConvectivePoly)` coincides identically with the canonical
viscous Burgers residual `TauCeti.PDE.viscousBurgersResidual`. -/
theorem jetNonlinearPDEResidual_burgers_eq_viscousBurgersResidual
    (ν : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    jetNonlinearPDEResidual (kppLinearOp ν) burgersJetIndices burgersConvectivePoly
      1 0 u x t = TauCeti.PDE.viscousBurgersResidual ν u x t := by
  rw [jetNonlinearPDEResidual_burgers_eq, TauCeti.PDE.viscousBurgersResidual_apply]
  change _ - (0 : ℝ) = _; ring

/-- First-order perturbative forcing for viscous Burgers:
$f_1(x, t) = - u_0(x, t) \partial_x u_0(x, t)$. -/
theorem jetPertForcing_burgers_one (p : ℕ) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    jetPertForcing p 1 burgersJetIndices burgersConvectivePoly u x t =
      -(u 0 x t * deriv (fun y ↦ u 0 y t) x) := by
  rw [jetPertForcing_one, eval_burgersConvectivePoly_jetEval]

private lemma eq_single_zero_of_sum_eq_one_weight_zero {p : ℕ} {f : Fin (p + 1) → ℕ}
    (hs : ∑ i : Fin (p + 1), f i = 1) (hw : ∑ i : Fin (p + 1), (i : ℕ) * f i = 0) :
    f = Pi.single 0 1 := by
  have hzero : ∀ i : Fin (p + 1), i ≠ 0 → f i = 0 := fun i hi ↦ by
    have hle := (Finset.single_le_sum (f := fun j : Fin (p + 1) ↦ (j : ℕ) * f j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hw.le
    by_contra hne
    have hpos := Nat.mul_pos (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)) (Nat.pos_of_ne_zero hne)
    omega
  have hf0 : f 0 = 1 := by
    have hs' := hs
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ hzero i hi) (by simp)] at hs'
    exact hs'
  ext i
  by_cases hi : i = 0
  · subst hi; rw [hf0, Pi.single_eq_same]
  · rw [hzero i hi, Pi.single_eq_of_ne hi]

private lemma eq_single_one_of_sum_eq_one_weight_one {p : ℕ} (hp : 1 ≤ p) {f : Fin (p + 1) → ℕ}
    (hs : ∑ i : Fin (p + 1), f i = 1) (hw : ∑ i : Fin (p + 1), (i : ℕ) * f i = 1) :
    f = Pi.single ⟨1, by omega⟩ 1 := by
  let idx1 : Fin (p + 1) := ⟨1, by omega⟩
  change f = Pi.single idx1 1
  have hne10 : idx1 ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [idx1])
  have hout : ∀ i : Fin (p + 1), i ∉ ({0, idx1} : Finset (Fin (p + 1))) → f i = 0 := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have hi1 : (i : ℕ) ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
    have hle := (Finset.single_le_sum (f := fun j : Fin (p + 1) ↦ (j : ℕ) * f j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hw.le
    by_contra hne
    have hmul : (i : ℕ) ≤ (i : ℕ) * f i := by
      simpa using Nat.mul_le_mul_left (i : ℕ) (Nat.pos_of_ne_zero hne)
    omega
  have hw' : ∑ i ∈ ({0, idx1} : Finset (Fin (p + 1))), (i : ℕ) * f i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi ↦ by rw [hout i hi, mul_zero]), hw]
  rw [Finset.sum_pair hne10.symm] at hw'
  have hf1 : f idx1 = 1 := by simpa [idx1] using hw'
  have hs' : ∑ i ∈ ({0, idx1} : Finset (Fin (p + 1))), f i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ hout i hi), hs]
  rw [Finset.sum_pair hne10.symm, hf1] at hs'
  have hf0 : f 0 = 0 := by omega
  ext i
  by_cases hi0 : i = 0
  · subst hi0; rw [hf0, Pi.single_eq_of_ne hne10.symm]
  · by_cases hi1 : i = idx1
    · subst hi1; rw [hf1, Pi.single_eq_same]
    · rw [hout i (by simp [hi0, hi1]), Pi.single_eq_of_ne hi1]

/-- Second-order linearized convective forcing for viscous Burgers ($p \ge 1$):
$f_2(x, t) = - (u_0(x, t) \partial_x u_1(x, t) + u_1(x, t) \partial_x u_0(x, t))$. -/
theorem jetPertForcing_burgers_two {p : ℕ} (hp : 1 ≤ p) (u : ℕ → ℝ → ℝ → ℝ) (x t : ℝ) :
    jetPertForcing p 2 burgersJetIndices burgersConvectivePoly u x t =
      -(u 0 x t * deriv (fun y ↦ u 1 y t) x + u 1 x t * deriv (fun y ↦ u 0 y t) x) := by
  let d11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hpoly : burgersConvectivePoly = MvPolynomial.monomial d11 (1 : ℝ) := by
    rw [burgersConvectivePoly_def, ← pow_one (MvPolynomial.X 0), ← pow_one (MvPolynomial.X 1),
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hd0 : d11 0 = 1 := by simp [d11]
  have hd1 : d11 1 = 1 := by simp [d11]
  change - ∑ d ∈ burgersConvectivePoly.support, burgersConvectivePoly.coeff d *
      ∑ K ∈ jetOrderIndices p d 1,
        (∏ r : Fin 2, (Nat.multinomial Finset.univ (K r) : ℝ)) *
          ∏ r : Fin 2, ∏ i : Fin (p + 1),
            (partialDeriv2D (burgersJetIndices r) (u i) x t) ^ (K r i) = _
  rw [hpoly, MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, ite_eq_left rfl, one_mul, neg_inj]
  let idx1 : Fin (p + 1) := ⟨1, by omega⟩
  have hne10 : idx1 ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by simp [idx1])
  let KA : Fin 2 → Fin (p + 1) → ℕ := ![Pi.single 0 1, Pi.single idx1 1]
  let KB : Fin 2 → Fin (p + 1) → ℕ := ![Pi.single idx1 1, Pi.single 0 1]
  have hAB : KA ≠ KB := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [KA, KB, Pi.single_eq_of_ne hne10.symm] at h00
  have hset : jetOrderIndices p d11 1 = {KA, KB} := by
    ext K; rw [mem_jetOrderIndices, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨hdK, hwK⟩
      rw [Fin.sum_univ_two] at hwK
      have hcases :
          (∑ i : Fin (p + 1), (i : ℕ) * K 0 i = 0 ∧ ∑ i : Fin (p + 1), (i : ℕ) * K 1 i = 1) ∨
          (∑ i : Fin (p + 1), (i : ℕ) * K 0 i = 1 ∧ ∑ i : Fin (p + 1), (i : ℕ) * K 1 i = 0) := by
        omega
      rcases hcases with ⟨hw0, hw1⟩ | ⟨hw0, hw1⟩
      · left
        have hK0 := eq_single_zero_of_sum_eq_one_weight_zero ((hdK 0).trans hd0) hw0
        have hK1 := eq_single_one_of_sum_eq_one_weight_one hp ((hdK 1).trans hd1) hw1
        ext r i; fin_cases r <;> simp [KA, hK0, hK1, idx1]
      · right
        have hK0 := eq_single_one_of_sum_eq_one_weight_one hp ((hdK 0).trans hd0) hw0
        have hK1 := eq_single_zero_of_sum_eq_one_weight_zero ((hdK 1).trans hd1) hw1
        ext r i; fin_cases r <;> simp [KB, hK0, hK1, idx1]
    · have hw_idx1 : ∑ i : Fin (p + 1), (i : ℕ) * (Pi.single idx1 1 : Fin (p + 1) → ℕ) i = 1 := by
        rw [Finset.sum_eq_single idx1 (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]
        simp [idx1]
      have hw_zero : ∑ i : Fin (p + 1), (i : ℕ) * (Pi.single 0 1 : Fin (p + 1) → ℕ) i = 0 := by
        rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]; simp
      rintro (rfl | rfl)
      · exact ⟨fun r ↦ by fin_cases r <;> simp [KA, hd0, hd1],
          by rw [Fin.sum_univ_two]; simp [KA, hw_zero, hw_idx1]⟩
      · exact ⟨fun r ↦ by fin_cases r <;> simp [KB, hd0, hd1],
          by rw [Fin.sum_univ_two]; simp [KB, hw_zero, hw_idx1]⟩
  have hprod_single : ∀ (r : Fin 2) (m : Fin (p + 1)),
      (∏ i : Fin (p + 1), (partialDeriv2D (burgersJetIndices r) (u i) x t) ^ (Pi.single m 1 i)) =
        partialDeriv2D (burgersJetIndices r) (u m) x t := fun r m ↦ by
    rw [Finset.prod_eq_single m (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]; simp
  rw [hset, Finset.sum_pair hAB]
  have hKA0 : KA 0 = Pi.single 0 1 := rfl
  have hKA1 : KA 1 = Pi.single idx1 1 := rfl
  have hKB0 : KB 0 = Pi.single idx1 1 := rfl
  have hKB1 : KB 1 = Pi.single 0 1 := rfl
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
    hKA0, hKA1, hKB0, hKB1, Nat.multinomial_single, Nat.multinomial_single,
    hprod_single 0 0, hprod_single 1 idx1, hprod_single 0 idx1, hprod_single 1 0]
  simp only [Nat.cast_one, one_mul, burgersJetIndices_zero, burgersJetIndices_one,
    partialDeriv2D_zero_zero, partialDeriv2D_one_zero]
  have hu0 : u ((0 : Fin (p + 1)) : ℕ) = u 0 := rfl
  have hu1 : u (idx1 : ℕ) = u 1 := rfl
  rw [hu0, hu1]

/-- Polynomial-in-$\varepsilon$ residual decomposition of the truncated expansion for the
perturbative viscous Burgers equation whenever the modes $u_i$ ($0 \le i \le p$) are $C^2$ on
$\mathbb{R}^2$. -/
theorem jetNonlinearPDEResidual_burgers_truncExpansion_eq (ν : ℝ) (p : ℕ) (ε : ℝ)
    (f : ℝ → ℝ → ℝ) {u : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ i ≤ p, ContDiff ℝ (2 : ℕ) (Function.uncurry (u i))) (x t : ℝ) :
    jetNonlinearPDEResidual (kppLinearOp ν) burgersJetIndices burgersConvectivePoly
        ε f (truncExpansion p ε u) x t =
      ((kppLinearOp ν).eval (u 0) x t - f x t) +
        (∑ j ∈ Finset.Icc 1 p,
          ε ^ j * ((kppLinearOp ν).eval (u j) x t -
            jetPertForcing p j burgersJetIndices burgersConvectivePoly u x t)) +
        ε ^ (p + 1) *
          (jetPertRemainderPoly p burgersJetIndices burgersConvectivePoly u x t).eval ε := by
  refine jetNonlinearPDEResidual_truncExpansion_eq (kppLinearOp ν) p
    burgersJetIndices burgersConvectivePoly ε f hu le_rfl (fun r ↦ ?_) x t
  fin_cases r <;> decide

/-- Specialization of the perturbative Burgers residual identity at $\varepsilon = 1$ and $f = 0$,
decomposing `TauCeti.PDE.viscousBurgersResidual ν (truncExpansion p 1 u) x t` into the heat-operator
hierarchy residuals and the remainder term. -/
theorem viscousBurgersResidual_truncExpansion_one_eq (ν : ℝ) (p : ℕ) {u : ℕ → ℝ → ℝ → ℝ}
    (hu : ∀ i ≤ p, ContDiff ℝ (2 : ℕ) (Function.uncurry (u i))) (x t : ℝ) :
    TauCeti.PDE.viscousBurgersResidual ν (truncExpansion p 1 u) x t =
      (kppLinearOp ν).eval (u 0) x t +
        (∑ j ∈ Finset.Icc 1 p,
          ((kppLinearOp ν).eval (u j) x t -
            jetPertForcing p j burgersJetIndices burgersConvectivePoly u x t)) +
        (jetPertRemainderPoly p burgersJetIndices burgersConvectivePoly u x t).eval 1 := by
  rw [← jetNonlinearPDEResidual_burgers_eq_viscousBurgersResidual,
    jetNonlinearPDEResidual_burgers_truncExpansion_eq ν p 1 0 hu x t]
  change ((kppLinearOp ν).eval (u 0) x t - 0) + _ + _ = _; simp

/-- Explicit smooth trigonometric--exponential modes for the unforced perturbative viscous Burgers
hierarchy ($\nu = 1$, $f = 0$):
$u_0(x, t) = e^{-t} \sin x$, $u_1(x, t) = -\frac{1}{4}(e^{-2t} - e^{-4t}) \sin(2x)$, and
$u_j \equiv 0$ for $j \ge 2$. -/
def burgersTrigMode : ℕ → ℝ → ℝ → ℝ
  | 0, x, t => Real.exp (-t) * Real.sin x
  | 1, x, t => -(1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.sin (2 * x)
  | _ + 2, _, _ => 0

@[simp, grind =] theorem burgersTrigMode_zero (x t : ℝ) :
    burgersTrigMode 0 x t = Real.exp (-t) * Real.sin x := rfl

@[simp, grind =] theorem burgersTrigMode_one (x t : ℝ) :
    burgersTrigMode 1 x t =
      -(1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * Real.sin (2 * x) := rfl

/-- `burgersTrigMode` is smooth on $\mathbb{R}^2$, solves the zeroth- and first-order unforced
perturbative viscous Burgers linear subproblems, and reduces the nonlinear Burgers residual of
$u^{[1]}$ to an exact $\varepsilon^2$ remainder polynomial. -/
theorem burgersTrigMode_solves_first_order_hierarchy (ε x t : ℝ) :
    (∀ i ≤ 1, ContDiff ℝ (2 : ℕ) (Function.uncurry (burgersTrigMode i))) ∧
      (kppLinearOp 1).eval (burgersTrigMode 0) x t = 0 ∧
      (kppLinearOp 1).eval (burgersTrigMode 1) x t =
        jetPertForcing 1 1 burgersJetIndices burgersConvectivePoly burgersTrigMode x t ∧
      jetNonlinearPDEResidual (kppLinearOp 1) burgersJetIndices burgersConvectivePoly
          ε 0 (truncExpansion 1 ε burgersTrigMode) x t =
        ε ^ 2 *
          (jetPertRemainderPoly 1 burgersJetIndices burgersConvectivePoly
            burgersTrigMode x t).eval ε := by
  have hsmooth : ∀ i ≤ 1, ContDiff ℝ (2 : ℕ) (Function.uncurry (burgersTrigMode i)) := by
    intro i hi; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · exact contDiff_snd.neg.exp.mul contDiff_fst.sin
    · exact (contDiff_const.mul (((contDiff_const.mul contDiff_snd).exp).sub
        ((contDiff_const.mul contDiff_snd).exp))).mul ((contDiff_const.mul contDiff_fst).sin)
  have h0 : (kppLinearOp 1).eval (burgersTrigMode 0) x t = 0 := by
    have heq : burgersTrigMode 0 = kppTrigMode 0 := rfl
    rw [heq]
    exact (isPerturbativeHierarchySol_iff.mp isPerturbativeHierarchySol_kppTrigMode).2.1 x t trivial
  have h1 : (kppLinearOp 1).eval (burgersTrigMode 1) x t =
      jetPertForcing 1 1 burgersJetIndices burgersConvectivePoly burgersTrigMode x t := by
    rw [kppLinearOp_eval, jetPertForcing_burgers_one]
    have hdu0 : deriv (fun y ↦ burgersTrigMode 0 y t) x = Real.exp (-t) * Real.cos x :=
      ((Real.hasDerivAt_sin x).const_mul (Real.exp (-t))).deriv
    have hdt : deriv (fun s ↦ burgersTrigMode 1 x s) t =
        -(1 / 4) * (-2 * Real.exp (-2 * t) - -4 * Real.exp (-4 * t)) * Real.sin (2 * x) :=
      ((((hasDerivAt_exp_const_mul (-2) t).sub
        (hasDerivAt_exp_const_mul (-4) t)).const_mul (-(1 / 4 : ℝ))).mul_const
        (Real.sin (2 * x))).deriv
    have hdx : deriv (deriv (fun y ↦ burgersTrigMode 1 y t)) x =
        -(1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (-4 * Real.sin (2 * x)) := by
      refine deriv_deriv_of_hasDerivAt
        (f' := fun z ↦ -(1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)) * (2 * Real.cos (2 * z)))
        (fun z ↦ (hasDerivAt_sin_const_mul 2 z).const_mul
          (-(1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)))) ?_
      exact (((hasDerivAt_cos_const_mul 2 x).const_mul 2).const_mul
        (-(1 / 4) * (Real.exp (-2 * t) - Real.exp (-4 * t)))).congr_deriv (by ring)
    have hexp2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [burgersTrigMode_zero, hdu0, hdt, hdx, sin_two_mul_eq_two_sin_cos, hexp2]; ring
  refine ⟨hsmooth, h0, h1, ?_⟩
  rw [jetNonlinearPDEResidual_burgers_truncExpansion_eq 1 1 ε 0 hsmooth x t, Finset.Icc_self,
    Finset.sum_singleton, h0, h1, sub_self]
  change ((0 : ℝ) - 0) + ε ^ 1 * 0 + _ = _; ring

end Papers.arxiv_2511_11137

end
