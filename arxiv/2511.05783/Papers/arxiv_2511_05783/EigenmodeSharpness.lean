module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
   "Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
   https://arxiv.org/abs/2511.05783.
   Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2511_05783.Definitions

import PaperLib.Analysis.SturmLiouville.PrincipalEigenvalue
import Papers.arxiv_2511_05783.DegenerateEstimates
import Papers.arxiv_2511_05783.MaximumPrinciple
import Papers.arxiv_2511_05783.SupercriticalExistence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Self-Similar Sturm–Liouville Eigenmodes and Polynomial Decay Lower Bounds

This module formalizes the self-similar spectral analysis and comparison lower bounds from
Section 2.2 (`Theorem \ref{cor2}` (iii), `\eqref{3.10}`–`\eqref{4.8}`) and Section 3.2
(`Theorem \ref{t1.2}` (2)–(3), `\eqref{4.7}`–`\eqref{4.9}`) of Lingyang Liu,
*"Stability of parabolic equations in non-cylindrical domains"* (`arXiv:2511.05783`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_05783.sturmWeightK`, `Papers.arxiv_2511_05783.sturmWeightP`:
  Sturm–Liouville weight functions `K(x) = exp(L₀^{2-α} k (2-α)^{-2} x^{2-α})` and
  `P(x) = L₀^{α-2} K(x) x^α` from `\eqref{4.9}` (reducing to `p(η) = exp(k L₀^2 η^2 / 4)` in
  `\eqref{4.5}` when `α = 0`).
- `Papers.arxiv_2511_05783.exists_critical_sturmLiouville_eigenmode`: existence of a positive
  principal eigenvalue `λ₁ > 0` and nontrivial classical eigenfunction `φ₁ ∈ C([0, 1])` solving
  `\eqref{4.7}` / `\eqref{4.5}`.
- `Papers.arxiv_2511_05783.criticalEigenmodeSolution`,
  `Papers.arxiv_2511_05783.isSystemSolution_criticalEigenmode`,
  `Papers.arxiv_2511_05783.spatialSupNorm_criticalEigenmode_ge`: exact self-similar eigenmode
  solution `y(ξ, t) = (1 + k t)^{-λ₁/k} φ₁(ξ / L(t))` at `γ = 1 / (2 - α)` and its exact
  polynomial `L∞` lower bound.
- `Papers.arxiv_2511_05783.supercritical_comparison_lower_bound`: comparison lower bound
  `c₀ (1 + k t)^{-λ₁/k} ≤ ‖y(·, t)‖_{L∞(Ω_t)}` for all `γ ≥ 1 / (2 - α)`.
- `Papers.arxiv_2511_05783.degenerate_not_subexponential_stable_crit`,
  `Papers.arxiv_2511_05783.degenerate_not_subexponential_stable_gt_crit`: failure of
  subexponential and exponential `L∞` stability for `γ ≥ 1 / (2 - α)` (`0 ≤ α < 1`).

## Source correspondence

- `Manuscript.tex`, Section 2.2 (`Theorem \ref{cor2}` (iii)):
  - Equations `\eqref{3.10}`, `\eqref{4.5}`, `\eqref{4.4}`, `\eqref{4.8}` (lines 608–708):
    `exists_critical_sturmLiouville_eigenmode` (`α = 0`), `criticalEigenmodeSolution`,
    `supercritical_comparison_lower_bound`, `degenerate_not_subexponential_stable_crit`,
    `degenerate_not_subexponential_stable_gt_crit`.
- `Manuscript.tex`, Section 3.2 (`Theorem \ref{t1.2}` (2)–(3)):
  - Equations `\eqref{4.10}`, `\eqref{4.7}`, `\eqref{4.9}` (lines 934–1011):
    `sturmWeightK`, `sturmWeightP`, `exists_critical_sturmLiouville_eigenmode`,
    `isSystemSolution_criticalEigenmode`, `spatialSupNorm_criticalEigenmode_ge`,
    `supercritical_comparison_lower_bound`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal Interval

namespace Papers.arxiv_2511_05783

/-! ### Sturm–Liouville Weights and Eigenmode (`\eqref{4.5}`, `\eqref{4.7}`, `\eqref{4.9}`) -/

/-- Sturm–Liouville weight `K(x) = exp(L₀^{2-α} (k / (2 - α)^2) x^{2-α})` from `\eqref{4.9}`
(specializing to `p(η) = exp(k L₀^2 η^2 / 4)` in `\eqref{4.5}` when `α = 0`). -/
@[expose] noncomputable def sturmWeightK (α L₀ k x : ℝ) : ℝ :=
  Real.exp (L₀ ^ (2 - α) * (k / (2 - α) ^ 2) * x ^ (2 - α))

theorem sturmWeightK_def (α L₀ k : ℝ) :
    sturmWeightK α L₀ k = fun x ↦ Real.exp (L₀ ^ (2 - α) * (k / (2 - α) ^ 2) * x ^ (2 - α)) :=
  rfl

@[simp]
theorem sturmWeightK_apply (α L₀ k x : ℝ) :
    sturmWeightK α L₀ k x = Real.exp (L₀ ^ (2 - α) * (k / (2 - α) ^ 2) * x ^ (2 - α)) :=
  rfl

/-- Sturm–Liouville coefficient `P(x) = L₀^{α-2} K(x) x^α` from `\eqref{4.9}`. -/
@[expose] noncomputable def sturmWeightP (α L₀ k x : ℝ) : ℝ :=
  L₀ ^ (α - 2) * sturmWeightK α L₀ k x * x ^ α

theorem sturmWeightP_def (α L₀ k : ℝ) :
    sturmWeightP α L₀ k = fun x ↦ L₀ ^ (α - 2) * sturmWeightK α L₀ k x * x ^ α :=
  rfl

@[simp]
theorem sturmWeightP_apply (α L₀ k x : ℝ) :
    sturmWeightP α L₀ k x = L₀ ^ (α - 2) * sturmWeightK α L₀ k x * x ^ α :=
  rfl

private theorem continuousOn_sturmWeightK {α L₀ k : ℝ} (hα1 : α < 1) :
    ContinuousOn (sturmWeightK α L₀ k) (Icc 0 1) := by
  have h2α : 0 ≤ 2 - α := by linarith
  have hbase : Continuous (fun x : ℝ ↦ L₀ ^ (2 - α) * (k / (2 - α) ^ 2) * x ^ (2 - α)) :=
    continuous_const.mul (Real.continuous_rpow_const h2α)
  exact (Real.continuous_exp.comp hbase).continuousOn

private theorem sturmWeightK_pos (α L₀ k x : ℝ) : 0 < sturmWeightK α L₀ k x :=
  Real.exp_pos _

private theorem one_le_sturmWeightK {α L₀ k x : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hx : 0 ≤ x) :
    1 ≤ sturmWeightK α L₀ k x := by
  rw [sturmWeightK_apply, Real.one_le_exp_iff]
  have : 0 ≤ L₀ ^ (2 - α) := rpow_nonneg hL₀.le _
  have : 0 ≤ k / (2 - α) ^ 2 := by positivity
  have : 0 ≤ x ^ (2 - α) := rpow_nonneg hx _
  positivity

private theorem continuousOn_sturmWeightP {α L₀ k : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ContinuousOn (sturmWeightP α L₀ k) (Icc 0 1) :=
  (continuousOn_const.mul (continuousOn_sturmWeightK hα1)).mul
    (Real.continuous_rpow_const hα0).continuousOn

private theorem sturmWeightP_pos {α L₀ k x : ℝ} (hL₀ : 0 < L₀) (hx : 0 < x) :
    0 < sturmWeightP α L₀ k x :=
  mul_pos (mul_pos (rpow_pos_of_pos hL₀ _) (sturmWeightK_pos α L₀ k x)) (rpow_pos_of_pos hx _)

private theorem integrableOn_inv_sturmWeightP {α L₀ k : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) :
    IntegrableOn (fun s ↦ (sturmWeightP α L₀ k s)⁻¹) (Ioo 0 1) := by
  have hrpow_int : IntegrableOn (fun s : ℝ ↦ s ^ (-α)) (Ioo 0 1) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    linarith
  have hdom : IntegrableOn (fun s : ℝ ↦ L₀ ^ (2 - α) * s ^ (-α)) (Ioo 0 1) :=
    hrpow_int.const_mul (L₀ ^ (2 - α))
  refine hdom.mono' ?_ ?_
  · exact (((continuousOn_sturmWeightP hα0 hα1).mono Ioo_subset_Icc_self).inv₀
      fun s hs ↦ (sturmWeightP_pos hL₀ hs.1).ne').aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hPpos : 0 < sturmWeightP α L₀ k s := sturmWeightP_pos hL₀ hs.1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPpos), sturmWeightP_apply]
    have hKge1 : 1 ≤ sturmWeightK α L₀ k s := one_le_sturmWeightK hL₀ hk hs.1.le
    have hL_eq : (L₀ ^ (α - 2))⁻¹ = L₀ ^ (2 - α) := by
      rw [← rpow_neg hL₀.le]; congr 1; ring
    have hs_eq : (s ^ α)⁻¹ = s ^ (-α) := (rpow_neg hs.1.le α).symm
    calc (L₀ ^ (α - 2) * sturmWeightK α L₀ k s * s ^ α)⁻¹
        = (L₀ ^ (α - 2))⁻¹ * (sturmWeightK α L₀ k s)⁻¹ * (s ^ α)⁻¹ := by
            rw [mul_inv, mul_inv]
      _ = L₀ ^ (2 - α) * ((sturmWeightK α L₀ k s)⁻¹ * s ^ (-α)) := by
            rw [hL_eq, hs_eq]; ring
      _ ≤ L₀ ^ (2 - α) * (1 * s ^ (-α)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hKge1) (rpow_nonneg hs.1.le _))
              (rpow_nonneg hL₀.le _)
      _ = L₀ ^ (2 - α) * s ^ (-α) := by ring

private theorem hasDerivAt_sturmWeightK {α L₀ k x : ℝ} (hα1 : α < 1) (hx : 0 < x) :
    HasDerivAt (sturmWeightK α L₀ k)
      (sturmWeightK α L₀ k x * (L₀ ^ (2 - α) * (k / (2 - α)) * x ^ (1 - α))) x := by
  have h2α : (2 - α) ≠ 0 := by linarith
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 - α)) ((2 - α) * x ^ (2 - α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hexp : HasDerivAt (fun t : ℝ ↦ L₀ ^ (2 - α) * (k / (2 - α) ^ 2) * t ^ (2 - α))
      (L₀ ^ (2 - α) * (k / (2 - α)) * x ^ (1 - α)) x := by
    refine (hrpow.const_mul (L₀ ^ (2 - α) * (k / (2 - α) ^ 2))).congr_deriv ?_
    have hsub : 2 - α - 1 = 1 - α := by ring
    rw [hsub]
    field_simp [h2α]
  exact hexp.exp

/-- **Principal eigenvalue and classical eigenfunction of `\eqref{4.7}` / `\eqref{4.5}`**:
for any `0 ≤ α < 1`, `0 < L₀`, and `0 < k`, there exist `lam > 0` and a nontrivial function
`φ ∈ C([0, 1])` with `φ(0) = φ(1) = 0` that is `C²` on `(0, 1)` and satisfies
`L₀^{α - 2} (x^α φ'(x))' + (k / (2 - α)) x φ'(x) + lam φ(x) = 0` for all `x ∈ (0, 1)`. -/
theorem exists_critical_sturmLiouville_eigenmode {α L₀ k : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) :
    ∃ (lam : ℝ) (φ : ℝ → ℝ),
      0 < lam ∧
      ContinuousOn φ (Icc 0 1) ∧
      φ 0 = 0 ∧
      φ 1 = 0 ∧
      (∃ x₀ ∈ Ioo (0 : ℝ) 1, φ x₀ ≠ 0) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1,
        ContDiffAt ℝ 2 φ x ∧
        DifferentiableAt ℝ (fun t ↦ t ^ α * deriv φ t) x ∧
        L₀ ^ (α - 2) * deriv (fun t ↦ t ^ α * deriv φ t) x +
          (k / (2 - α)) * x * deriv φ x + lam * φ x = 0 := by
  have hK_cont := continuousOn_sturmWeightK (α := α) (L₀ := L₀) (k := k) hα1
  have hK_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < sturmWeightK α L₀ k x := fun x _ ↦
    sturmWeightK_pos α L₀ k x
  have hP_cont := continuousOn_sturmWeightP (α := α) (L₀ := L₀) (k := k) hα0 hα1
  have hP_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < sturmWeightP α L₀ k x := fun x hx ↦
    sturmWeightP_pos hL₀ hx.1
  have hP_inv_int := integrableOn_inv_sturmWeightP (α := α) (L₀ := L₀) (k := k) hα0 hα1 hL₀ hk
  obtain ⟨lam, φ, hlam, hφ_cont, hφ0, hφ1, hφ_ne, hode_P⟩ :=
    SturmLiouville.exists_pos_eigenvalue_interval hK_cont hK_pos hP_cont hP_pos hP_inv_int
  refine ⟨lam, φ, hlam, hφ_cont, hφ0, hφ1, hφ_ne, ?_⟩
  let A : ℝ → ℝ := fun t ↦ L₀ ^ (α - 2) * sturmWeightK α L₀ k t
  have hA_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < A x := fun x _ ↦
    mul_pos (rpow_pos_of_pos hL₀ _) (sturmWeightK_pos α L₀ k x)
  have hA_diff : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt A (L₀ ^ (α - 2) * (sturmWeightK α L₀ k x *
        (L₀ ^ (2 - α) * (k / (2 - α)) * x ^ (1 - α)))) x := fun x hx ↦
    (hasDerivAt_sturmWeightK hα1 hx.1).const_mul (L₀ ^ (α - 2))
  have hxa_diff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun t ↦ t ^ α * deriv φ t) x := by
    intro x hx
    obtain ⟨_, hPd, _⟩ := hode_P x hx
    have hinvA : DifferentiableAt ℝ (fun t ↦ (A t)⁻¹) x :=
      (hA_diff x hx).differentiableAt.inv (hA_pos x hx).ne'
    have heq : (fun t ↦ t ^ α * deriv φ t) =ᶠ[𝓝 x]
        fun t ↦ (A t)⁻¹ * (sturmWeightP α L₀ k t * deriv φ t) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      dsimp [A, sturmWeightP]
      have hAne : (L₀ ^ (α - 2) * sturmWeightK α L₀ k t) ≠ 0 := (hA_pos t ht).ne'
      field_simp [hAne]
    exact (hinvA.mul hPd).congr_of_eventuallyEq heq
  have hode_inner : ∀ x ∈ Ioo (0 : ℝ) 1,
      L₀ ^ (α - 2) * deriv (fun t ↦ t ^ α * deriv φ t) x +
        (k / (2 - α)) * x * deriv φ x + lam * φ x = 0 := by
    intro x hx
    obtain ⟨_, _, hP_eq⟩ := hode_P x hx
    have hmul : HasDerivAt (fun t ↦ A t * (t ^ α * deriv φ t))
        ((L₀ ^ (α - 2) * (sturmWeightK α L₀ k x *
          (L₀ ^ (2 - α) * (k / (2 - α)) * x ^ (1 - α)))) * (x ^ α * deriv φ x) +
         A x * deriv (fun t ↦ t ^ α * deriv φ t) x) x :=
      (hA_diff x hx).mul (hxa_diff x hx).hasDerivAt
    have hP_eq_fn : (fun t ↦ sturmWeightP α L₀ k t * deriv φ t) =
        fun t ↦ A t * (t ^ α * deriv φ t) := by
      ext t; dsimp [A, sturmWeightP]; ring
    rw [hP_eq_fn, hmul.deriv] at hP_eq
    have hL_cancel : L₀ ^ (α - 2) * L₀ ^ (2 - α) = 1 := by
      rw [← rpow_add hL₀, show α - 2 + (2 - α) = 0 by ring, rpow_zero]
    have hx_cancel : x ^ (1 - α) * x ^ α = x := by
      rw [← rpow_add hx.1, show 1 - α + α = 1 by ring, rpow_one]
    have hterm1 : (L₀ ^ (α - 2) * (sturmWeightK α L₀ k x *
        (L₀ ^ (2 - α) * (k / (2 - α)) * x ^ (1 - α)))) * (x ^ α * deriv φ x) =
        sturmWeightK α L₀ k x * ((k / (2 - α)) * x * deriv φ x) := by
      calc (L₀ ^ (α - 2) * (sturmWeightK α L₀ k x *
              (L₀ ^ (2 - α) * (k / (2 - α)) * x ^ (1 - α)))) * (x ^ α * deriv φ x)
          = (L₀ ^ (α - 2) * L₀ ^ (2 - α)) * sturmWeightK α L₀ k x *
              (k / (2 - α)) * (x ^ (1 - α) * x ^ α) * deriv φ x := by ring
        _ = 1 * sturmWeightK α L₀ k x * (k / (2 - α)) * x * deriv φ x := by
              rw [hL_cancel, hx_cancel]
        _ = sturmWeightK α L₀ k x * ((k / (2 - α)) * x * deriv φ x) := by ring
    have hfac : sturmWeightK α L₀ k x *
        (L₀ ^ (α - 2) * deriv (fun t ↦ t ^ α * deriv φ t) x +
          (k / (2 - α)) * x * deriv φ x + lam * φ x) = 0 := by
      dsimp [A] at hP_eq
      calc sturmWeightK α L₀ k x *
              (L₀ ^ (α - 2) * deriv (fun t ↦ t ^ α * deriv φ t) x +
                (k / (2 - α)) * x * deriv φ x + lam * φ x)
          = (L₀ ^ (α - 2) * (sturmWeightK α L₀ k x *
              (L₀ ^ (2 - α) * (k / (2 - α)) * x ^ (1 - α)))) * (x ^ α * deriv φ x) +
            L₀ ^ (α - 2) * sturmWeightK α L₀ k x * deriv (fun t ↦ t ^ α * deriv φ t) x +
            lam * sturmWeightK α L₀ k x * φ x := by rw [hterm1]; ring
        _ = 0 := hP_eq
    exact (mul_eq_zero.mp hfac).resolve_left (sturmWeightK_pos α L₀ k x).ne'
  have hdφ_cont : ContinuousOn (deriv φ) (Ioo 0 1) := by
    intro x hx
    have h1 : DifferentiableAt ℝ (deriv φ) x := by
      have hinv : DifferentiableAt ℝ (fun t : ℝ ↦ (t ^ α)⁻¹) x :=
        (differentiableAt_id.rpow_const (Or.inl hx.1.ne')).inv (rpow_pos_of_pos hx.1 _).ne'
      have heq : deriv φ =ᶠ[𝓝 x] fun t ↦ (t ^ α)⁻¹ * (t ^ α * deriv φ t) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        field_simp [(rpow_pos_of_pos ht.1 α).ne']
      exact (hinv.mul (hxa_diff x hx)).congr_of_eventuallyEq heq
    exact h1.continuousAt.continuousWithinAt
  have hc2 : ∀ x ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 φ x := by
    intro x hx
    have hL_pos : 0 < L₀ ^ (α - 2) := rpow_pos_of_pos hL₀ _
    let d2φ : ℝ → ℝ := fun t ↦
      (t ^ α)⁻¹ * (-L₀ ^ (2 - α) * ((k / (2 - α)) * t * deriv φ t + lam * φ t) -
        α * t ^ (α - 1) * deriv φ t)
    have hdφ_has : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv φ) (d2φ y) y := by
      intro y hy
      have hy_pos : 0 < y := hy.1
      have hya_ne : y ^ α ≠ 0 := (rpow_pos_of_pos hy_pos α).ne'
      have hd_inv : HasDerivAt (fun t : ℝ ↦ (t ^ α)⁻¹)
          (-(α * y ^ (α - 1)) / (y ^ α) ^ 2) y :=
        (Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).inv hya_ne
      have hd_mul := hd_inv.mul (hxa_diff y hy).hasDerivAt
      have heq : deriv φ =ᶠ[𝓝 y] fun t ↦ (t ^ α)⁻¹ * (t ^ α * deriv φ t) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
        field_simp [(rpow_pos_of_pos ht.1 α).ne']
      have hode_y : deriv (fun t ↦ t ^ α * deriv φ t) y =
          -L₀ ^ (2 - α) * ((k / (2 - α)) * y * deriv φ y + lam * φ y) := by
        have h1 := hode_inner y hy
        have hL_cancel : L₀ ^ (2 - α) * L₀ ^ (α - 2) = 1 := by
          rw [← rpow_add hL₀, show 2 - α + (α - 2) = 0 by ring, rpow_zero]
        calc deriv (fun t ↦ t ^ α * deriv φ t) y
            = (L₀ ^ (2 - α) * L₀ ^ (α - 2)) * deriv (fun t ↦ t ^ α * deriv φ t) y := by
                rw [hL_cancel, one_mul]
          _ = L₀ ^ (2 - α) * (L₀ ^ (α - 2) * deriv (fun t ↦ t ^ α * deriv φ t) y) := by ring
          _ = L₀ ^ (2 - α) * (-((k / (2 - α)) * y * deriv φ y + lam * φ y)) := by
                congr 1; linarith
          _ = -L₀ ^ (2 - α) * ((k / (2 - α)) * y * deriv φ y + lam * φ y) := by ring
      refine (hd_mul.congr_of_eventuallyEq heq).congr_deriv ?_
      dsimp [d2φ]
      rw [hode_y]
      field_simp [hya_ne]
      ring
    have hd2φ_contOn : ContinuousOn d2φ (Ioo 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ (t ^ α)⁻¹) (Ioo 0 1) :=
        (((Real.continuous_rpow_const hα0).continuousOn.mono Ioo_subset_Icc_self).inv₀
          fun t ht ↦ (rpow_pos_of_pos ht.1 α).ne')
      have h3 : ContinuousOn φ (Ioo 0 1) := hφ_cont.mono Ioo_subset_Icc_self
      have h4 : ContinuousOn (fun t : ℝ ↦ t ^ (α - 1)) (Ioo 0 1) := fun t ht ↦
        (differentiableAt_id.rpow_const (Or.inl ht.1.ne')).continuousAt.continuousWithinAt
      exact h1.mul (((continuousOn_const.mul
        ((continuousOn_const.mul continuousOn_id).mul hdφ_cont |>.add
          (continuousOn_const.mul h3)))).sub ((continuousOn_const.mul h4).mul hdφ_cont))
    have hc1_dφ : ContDiffAt ℝ 1 (deriv φ) x := by
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (d2φ y),
        ⟨Ioo 0 1, Ioo_mem_nhds hx.1 hx.2, fun y hy ↦ (hdφ_has y hy).hasFDerivAt⟩, ?_⟩
      rw [Nat.cast_zero, contDiffAt_zero]
      exact ⟨Ioo 0 1, Ioo_mem_nhds hx.1 hx.2,
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn hd2φ_contOn⟩
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ y),
      ⟨Ioo 0 1, Ioo_mem_nhds hx.1 hx.2, fun y hy ↦ (hode_P y hy).1.hasDerivAt.hasFDerivAt⟩, ?_⟩
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).isBoundedLinearMap.contDiff.contDiffAt
      (n := 1)).comp x hc1_dφ
  exact fun x hx ↦ ⟨hc2 x hx, hxa_diff x hx, hode_inner x hx⟩

/-! ### Self-Similar Eigenmode Solution at `γ = 1 / (2 - α)` -/

/-- The exact self-similar eigenmode solution
`y(ξ, t) = (1 + k t)^{-lam / k} φ(ξ / L(t))` on `L(t) = L₀ (1 + k t)^{1 / (2 - α)}`
from Section 2.2 (`\eqref{4.4}`) and Section 3.2 (`\eqref{4.10}`). -/
@[expose] noncomputable def criticalEigenmodeSolution (α L₀ k lam : ℝ) (φ : ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  (1 + k * t) ^ (-lam / k) * φ (ξ / movingBoundary L₀ k (1 / (2 - α)) t)

theorem criticalEigenmodeSolution_def (α L₀ k lam : ℝ) (φ : ℝ → ℝ) :
    criticalEigenmodeSolution α L₀ k lam φ = fun ξ t ↦
      (1 + k * t) ^ (-lam / k) * φ (ξ / movingBoundary L₀ k (1 / (2 - α)) t) :=
  rfl

@[simp]
theorem criticalEigenmodeSolution_apply (α L₀ k lam : ℝ) (φ : ℝ → ℝ) (ξ t : ℝ) :
    criticalEigenmodeSolution α L₀ k lam φ ξ t =
      (1 + k * t) ^ (-lam / k) * φ (ξ / movingBoundary L₀ k (1 / (2 - α)) t) :=
  rfl

private theorem criticalEigenmode_continuousOn {α L₀ k lam T : ℝ} {φ : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (_hT : 0 < T) (hφ_cont : ContinuousOn φ (Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ criticalEigenmodeSolution α L₀ k lam φ p.1 p.2)
      (closedNonCylindricalDomain (movingBoundary L₀ k (1 / (2 - α))) T) := by
  let L := movingBoundary L₀ k (1 / (2 - α))
  intro p hp
  have ht0 : 0 ≤ p.2 := hp.1.1
  have h1kt : 0 < 1 + k * p.2 := by nlinarith
  have hLpos : 0 < L p.2 := movingBoundary_pos hL₀ hk ht0
  have hpre : ContinuousAt (fun q : ℝ × ℝ ↦ (1 + k * q.2) ^ (-lam / k)) p :=
    ((continuousAt_const.add (continuousAt_const.mul continuousAt_snd)).rpow_const
      (Or.inl h1kt.ne'))
  have hLcont : ContinuousAt (fun q : ℝ × ℝ ↦ L q.2) p :=
    (differentiableAt_movingBoundary hk ht0).continuousAt.comp continuousAt_snd
  have hquot : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 / L q.2) p :=
    continuousAt_fst.div hLcont hLpos.ne'
  have hmem : p.1 / L p.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp.2.1 hLpos.le, (div_le_one hLpos).mpr hp.2.2⟩
  have hφ_at : ContinuousWithinAt (fun q : ℝ × ℝ ↦ φ (q.1 / L q.2))
      (closedNonCylindricalDomain L T) p :=
    (hφ_cont (p.1 / L p.2) hmem).comp (g := φ) (f := fun q : ℝ × ℝ ↦ q.1 / L q.2)
      hquot.continuousWithinAt fun q hq ↦ by
        have hLq : 0 < L q.2 := movingBoundary_pos hL₀ hk hq.1.1
        exact ⟨div_nonneg hq.2.1 hLq.le, (div_le_one hLq).mpr hq.2.2⟩
  exact hpre.continuousWithinAt.mul hφ_at

private theorem criticalEigenmode_pde {α L₀ k lam : ℝ} {φ : ℝ → ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k)
    (hφ_ode : ∀ x ∈ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 φ x ∧
      DifferentiableAt ℝ (fun t ↦ t ^ α * deriv φ t) x ∧
      L₀ ^ (α - 2) * deriv (fun t ↦ t ^ α * deriv φ t) x +
        (k / (2 - α)) * x * deriv φ x + lam * φ x = 0) :
    ∀ p ∈ nonCylindricalRegion (movingBoundary L₀ k (1 / (2 - α))),
      ContDiffAt ℝ 2 (fun ξ ↦ criticalEigenmodeSolution α L₀ k lam φ ξ p.2) p.1 ∧
      DifferentiableAt ℝ (fun t ↦ criticalEigenmodeSolution α L₀ k lam φ p.1 t) p.2 ∧
      DifferentiableAt ℝ (fun ξ ↦
        ξ ^ α * deriv (fun ζ ↦ criticalEigenmodeSolution α L₀ k lam φ ζ p.2) ξ) p.1 ∧
      deriv (fun t ↦ criticalEigenmodeSolution α L₀ k lam φ p.1 t) p.2 -
        deriv (fun ξ ↦
          ξ ^ α * deriv (fun ζ ↦ criticalEigenmodeSolution α L₀ k lam φ ζ p.2) ξ) p.1 = 0 := by
  let L := movingBoundary L₀ k (1 / (2 - α))
  let y := criticalEigenmodeSolution α L₀ k lam φ
  have h2α : (2 - α) ≠ 0 := by linarith
  rintro ⟨ξ, t⟩ ⟨ht, hξ⟩
  have h1kt : 0 < 1 + k * t := by nlinarith
  have hLt : 0 < L t := movingBoundary_pos hL₀ hk ht.le
  set x := ξ / L t
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hξ.1 hLt, (div_lt_one hLt).mpr hξ.2⟩
  obtain ⟨hc2φ, hxa_diff, hode⟩ := hφ_ode x hx
  have hc2_y : ContDiffAt ℝ 2 (fun ζ ↦ y ζ t) ξ := by
    have hlin : ContDiffAt ℝ 2 (fun ζ : ℝ ↦ ζ / L t) ξ :=
      contDiff_id.contDiffAt.div_const (L t)
    exact contDiffAt_const.mul (hc2φ.comp ξ hlin)
  have hL_has : HasDerivAt L (L t * ((k / (2 - α)) * (1 + k * t)⁻¹)) t := by
    refine (differentiableAt_movingBoundary hk ht.le).hasDerivAt.congr_deriv ?_
    rw [deriv_movingBoundary hk ht.le]
    change L₀ * (1 / (2 - α)) * k * (1 + k * t) ^ (1 / (2 - α) - 1) =
      (L₀ * (1 + k * t) ^ (1 / (2 - α))) * ((k / (2 - α)) * (1 + k * t)⁻¹)
    have hexp : 1 / (2 - α) - 1 = 1 / (2 - α) + (-1) := by ring
    rw [hexp, rpow_add h1kt, rpow_neg_one]
    field_simp [h2α]
  have hquot_has : HasDerivAt (fun s ↦ ξ / L s) (-x * (k / (2 - α)) * (1 + k * t)⁻¹) t := by
    have h1 := (hL_has.inv hLt.ne').const_mul ξ
    refine h1.congr_deriv ?_
    dsimp [x]
    field_simp [hLt.ne']
  have hpre_has : HasDerivAt (fun s : ℝ ↦ (1 + k * s) ^ (-lam / k))
      (-lam * (1 + k * t) ^ (-lam / k - 1)) t := by
    have hb : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_add 1
    refine (hb.rpow_const (p := -lam / k) (Or.inl h1kt.ne')).congr_deriv ?_
    field_simp [hk.ne']
  have hφ_has : HasDerivAt φ (deriv φ x) x := (hc2φ.differentiableAt two_ne_zero).hasDerivAt
  have hyt_has : HasDerivAt (fun s ↦ y ξ s)
      ((1 + k * t) ^ (-lam / k - 1) * (-lam * φ x - (k / (2 - α)) * x * deriv φ x)) t := by
    have h1 := hpre_has.mul (hφ_has.comp t hquot_has)
    refine h1.congr_deriv ?_
    have hpow : (1 + k * t) ^ (-lam / k) * (1 + k * t)⁻¹ = (1 + k * t) ^ (-lam / k - 1) := by
      rw [← rpow_neg_one, ← rpow_add h1kt, ← sub_eq_add_neg]
    calc -lam * (1 + k * t) ^ (-lam / k - 1) * φ x +
            (1 + k * t) ^ (-lam / k) * (deriv φ x * (-x * (k / (2 - α)) * (1 + k * t)⁻¹))
        = (1 + k * t) ^ (-lam / k - 1) * (-lam * φ x) -
            ((1 + k * t) ^ (-lam / k) * (1 + k * t)⁻¹) * ((k / (2 - α)) * x * deriv φ x) := by
              ring
      _ = (1 + k * t) ^ (-lam / k - 1) * (-lam * φ x - (k / (2 - α)) * x * deriv φ x) := by
              rw [hpow]; ring
  have hyx_fn : (fun ζ ↦ ζ ^ α * deriv (fun w ↦ y w t) ζ) =ᶠ[𝓝 ξ]
      fun ζ ↦ (1 + k * t) ^ (-lam / k) * L t ^ (α - 1) *
        ((ζ / L t) ^ α * deriv φ (ζ / L t)) := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with ζ hζ
    have hxζ : ζ / L t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hζ.1 hLt, (div_lt_one hLt).mpr hζ.2⟩
    have hc2ζ := (hφ_ode (ζ / L t) hxζ).1
    have hφζ : HasDerivAt φ (deriv φ (ζ / L t)) (ζ / L t) :=
      (hc2ζ.differentiableAt two_ne_zero).hasDerivAt
    have hdζ : deriv (fun w ↦ y w t) ζ =
        (1 + k * t) ^ (-lam / k) * (deriv φ (ζ / L t) * (L t)⁻¹) := by
      have h1 := ((hφζ.comp ζ ((hasDerivAt_id ζ).div_const (L t))).const_mul
        ((1 + k * t) ^ (-lam / k)))
      simpa [y, L, div_eq_mul_inv] using h1.deriv
    have hζ_eq : ζ = L t * (ζ / L t) := (mul_div_cancel₀ ζ hLt.ne').symm
    have hpowL : L t ^ α * (L t)⁻¹ = L t ^ (α - 1) := by
      rw [← rpow_neg_one, ← rpow_add hLt, ← sub_eq_add_neg]
    conv_lhs =>
      rw [hdζ]
      arg 1
      rw [hζ_eq, mul_rpow hLt.le hxζ.1.le]
    calc (L t ^ α * (ζ / L t) ^ α) *
            ((1 + k * t) ^ (-lam / k) * (deriv φ (ζ / L t) * (L t)⁻¹))
        = (1 + k * t) ^ (-lam / k) * (L t ^ α * (L t)⁻¹) *
            ((ζ / L t) ^ α * deriv φ (ζ / L t)) := by ring
      _ = (1 + k * t) ^ (-lam / k) * L t ^ (α - 1) *
            ((ζ / L t) ^ α * deriv φ (ζ / L t)) := by rw [hpowL]
  have hcomp_xa : HasDerivAt (fun ζ ↦ (ζ / L t) ^ α * deriv φ (ζ / L t))
      (deriv (fun w ↦ w ^ α * deriv φ w) x * (L t)⁻¹) ξ := by
    have hlin : HasDerivAt (fun ζ : ℝ ↦ ζ / L t) (L t)⁻¹ ξ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id ξ).div_const (L t)
    exact hxa_diff.hasDerivAt.comp ξ hlin
  have hyxx_has : HasDerivAt (fun ζ ↦ ζ ^ α * deriv (fun w ↦ y w t) ζ)
      ((1 + k * t) ^ (-lam / k - 1) *
        (L₀ ^ (α - 2) * deriv (fun w ↦ w ^ α * deriv φ w) x)) ξ := by
    refine (hcomp_xa.const_mul ((1 + k * t) ^ (-lam / k) * L t ^ (α - 1))).congr_of_eventuallyEq
      hyx_fn |>.congr_deriv ?_
    have hL_pow : L t ^ (α - 1) * (L t)⁻¹ = L₀ ^ (α - 2) * (1 + k * t)⁻¹ := by
      have hexp : (1 / (2 - α)) * (α - 2) = -1 := by field_simp [h2α]; ring
      calc L t ^ (α - 1) * (L t)⁻¹
          = L t ^ (α - 1) * L t ^ (-1 : ℝ) := by rw [rpow_neg_one]
        _ = L t ^ (α - 2) := by rw [← rpow_add hLt]; congr 1; ring
        _ = L₀ ^ (α - 2) * (1 + k * t) ^ ((1 / (2 - α)) * (α - 2)) := by
              change (L₀ * (1 + k * t) ^ (1 / (2 - α))) ^ (α - 2) =
                L₀ ^ (α - 2) * (1 + k * t) ^ ((1 / (2 - α)) * (α - 2))
              rw [mul_rpow hL₀.le (rpow_nonneg h1kt.le _), ← rpow_mul h1kt.le]
        _ = L₀ ^ (α - 2) * (1 + k * t)⁻¹ := by rw [hexp, rpow_neg_one]
    have ht_pow : (1 + k * t) ^ (-lam / k) * (1 + k * t)⁻¹ = (1 + k * t) ^ (-lam / k - 1) := by
      rw [← rpow_neg_one, ← rpow_add h1kt, ← sub_eq_add_neg]
    calc (1 + k * t) ^ (-lam / k) * L t ^ (α - 1) *
            (deriv (fun w ↦ w ^ α * deriv φ w) x * (L t)⁻¹)
        = (1 + k * t) ^ (-lam / k) * (L t ^ (α - 1) * (L t)⁻¹) *
            deriv (fun w ↦ w ^ α * deriv φ w) x := by ring
      _ = ((1 + k * t) ^ (-lam / k) * (1 + k * t)⁻¹) *
            (L₀ ^ (α - 2) * deriv (fun w ↦ w ^ α * deriv φ w) x) := by rw [hL_pow]; ring
      _ = (1 + k * t) ^ (-lam / k - 1) *
            (L₀ ^ (α - 2) * deriv (fun w ↦ w ^ α * deriv φ w) x) := by rw [ht_pow]
  refine ⟨hc2_y, hyt_has.differentiableAt, hyxx_has.differentiableAt, ?_⟩
  rw [hyt_has.deriv, hyxx_has.deriv]
  calc (1 + k * t) ^ (-lam / k - 1) * (-lam * φ x - (k / (2 - α)) * x * deriv φ x) -
          (1 + k * t) ^ (-lam / k - 1) *
            (L₀ ^ (α - 2) * deriv (fun w ↦ w ^ α * deriv φ w) x)
      = -(1 + k * t) ^ (-lam / k - 1) *
          (L₀ ^ (α - 2) * deriv (fun w ↦ w ^ α * deriv φ w) x +
            (k / (2 - α)) * x * deriv φ x + lam * φ x) := by ring
    _ = 0 := by rw [hode, mul_zero]

/-- **System solution verification (`\eqref{4.4}`, `\eqref{4.10}`)**: for `0 ≤ α < 1`, `0 < L₀`,
`0 < k`, and an eigenpair `(lam, φ)` of `\eqref{4.7}` / `\eqref{4.5}`, the self-similar eigenmode
`criticalEigenmodeSolution α L₀ k lam φ` satisfies `IsSystemSolution α L₀ k (1 / (2 - α)) y₀`
with initial datum `y₀(ξ) = φ(ξ / L₀)`. -/
theorem isSystemSolution_criticalEigenmode {α L₀ k lam : ℝ} {φ : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hlam : 0 < lam)
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    (hφ_ne : ∃ x₀ ∈ Ioo (0 : ℝ) 1, φ x₀ ≠ 0)
    (hφ_ode : ∀ x ∈ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 φ x ∧
      DifferentiableAt ℝ (fun t ↦ t ^ α * deriv φ t) x ∧
      L₀ ^ (α - 2) * deriv (fun t ↦ t ^ α * deriv φ t) x +
        (k / (2 - α)) * x * deriv φ x + lam * φ x = 0)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))}
    (hy₀ : (y₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L₀)] fun ξ ↦ φ (ξ / L₀)) :
    IsSystemSolution α L₀ k (1 / (2 - α)) y₀ (criticalEigenmodeSolution α L₀ k lam φ) := by
  let L := movingBoundary L₀ k (1 / (2 - α))
  let y := criticalEigenmodeSolution α L₀ k lam φ
  have hα_range : 0 ≤ α ∧ α < 1 := ⟨hα0, hα1⟩
  have h2α : 0 < 2 - α := by linarith
  have hcont_all : ∀ T : ℝ, 0 < T →
      ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2) (closedNonCylindricalDomain L T) :=
    fun T hT ↦ criticalEigenmode_continuousOn hL₀ hk hT hφ_cont
  have hlat : ∀ t : ℝ, 0 < t → y 0 t = 0 ∧ y (L t) t = 0 := by
    intro t ht
    have hLt : 0 < L t := movingBoundary_pos hL₀ hk ht.le
    dsimp [y, criticalEigenmodeSolution]
    rw [zero_div, div_self hLt.ne', hφ0, hφ1, mul_zero]
    exact ⟨rfl, rfl⟩
  have hpde := criticalEigenmode_pde hα_range.2 hL₀ hk hφ_ode
  have hslice_energy : ∀ t : ℝ, 0 < t →
      (∫ ξ in Ioo 0 (L t), y ξ t ^ 2) =
        L₀ * (1 + k * t) ^ (1 / (2 - α) - 2 * lam / k) * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2 := by
    intro t ht
    have hLt : 0 < L t := movingBoundary_pos hL₀ hk ht.le
    have h1kt : 0 < 1 + k * t := by nlinarith
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hLt.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : (∫ ξ in (0 : ℝ)..(L t), y ξ t ^ 2) =
        ∫ ξ in (0 : ℝ)..(L t), ((1 + k * t) ^ (-lam / k)) ^ 2 * φ (ξ / L t) ^ 2 := by
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      dsimp [y, criticalEigenmodeSolution, L]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_div (f := fun x ↦ φ x ^ 2) (a := 0) (b := L t)
      hLt.ne'
    rw [zero_div, div_self hLt.ne', smul_eq_mul] at hsub
    rw [hsub]
    have hpow1 : ((1 + k * t) ^ (-lam / k)) ^ 2 = (1 + k * t) ^ (-2 * lam / k) := by
      rw [← rpow_natCast, ← rpow_mul h1kt.le]; congr 1; push_cast; ring
    have hpow2 : (1 + k * t) ^ (-2 * lam / k) * L t =
        L₀ * (1 + k * t) ^ (1 / (2 - α) - 2 * lam / k) := by
      calc (1 + k * t) ^ (-2 * lam / k) * (L₀ * (1 + k * t) ^ (1 / (2 - α)))
          = L₀ * ((1 + k * t) ^ (1 / (2 - α)) * (1 + k * t) ^ (-2 * lam / k)) := by ring
        _ = L₀ * (1 + k * t) ^ (1 / (2 - α) + (-2 * lam / k)) := by rw [← rpow_add h1kt]
        _ = L₀ * (1 + k * t) ^ (1 / (2 - α) - 2 * lam / k) := by congr 2; ring
    rw [hpow1]; linear_combination (∫ x in (0 : ℝ)..1, φ x ^ 2) * hpow2
  have hdφ_cont : ContinuousOn (deriv φ) (Ioo 0 1) := by
    intro x hx
    have h1 : DifferentiableAt ℝ (deriv φ) x := by
      have hinv : DifferentiableAt ℝ (fun t : ℝ ↦ (t ^ α)⁻¹) x :=
        (differentiableAt_id.rpow_const (Or.inl hx.1.ne')).inv (rpow_pos_of_pos hx.1 _).ne'
      have heq : deriv φ =ᶠ[𝓝 x] fun t ↦ (t ^ α)⁻¹ * (t ^ α * deriv φ t) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        field_simp [(rpow_pos_of_pos ht.1 α).ne']
      exact (hinv.mul (hφ_ode x hx).2.1).congr_of_eventuallyEq heq
    exact h1.continuousAt.continuousWithinAt
  have hd_Pf : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun w ↦ w ^ α * deriv φ w)
        (-L₀ ^ (2 - α) * ((k / (2 - α)) * x * deriv φ x + lam * φ x)) x := by
    intro x hx
    have h1 := (hφ_ode x hx).2.1.hasDerivAt
    have h2 := (hφ_ode x hx).2.2
    have hLc : L₀ ^ (2 - α) * L₀ ^ (α - 2) = 1 := by
      rw [← rpow_add hL₀, show 2 - α + (α - 2) = 0 by ring, rpow_zero]
    refine h1.congr_deriv ?_
    calc deriv (fun w ↦ w ^ α * deriv φ w) x
        = (L₀ ^ (2 - α) * L₀ ^ (α - 2)) * deriv (fun w ↦ w ^ α * deriv φ w) x := by
            rw [hLc, one_mul]
      _ = L₀ ^ (2 - α) * (L₀ ^ (α - 2) * deriv (fun w ↦ w ^ α * deriv φ w) x) := by ring
      _ = L₀ ^ (2 - α) * (-((k / (2 - α)) * x * deriv φ x + lam * φ x)) := by
            congr 1; linarith
      _ = -L₀ ^ (2 - α) * ((k / (2 - α)) * x * deriv φ x + lam * φ x) := by ring
  have hK_cont := continuousOn_sturmWeightK (α := α) (L₀ := L₀) (k := k) hα1
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.bddAbove_image hφ_cont.abs
  obtain ⟨MK, hMK⟩ := isCompact_Icc.bddAbove_image hK_cont.abs
  have hMφ_nn : 0 ≤ Mφ := le_trans (abs_nonneg _) (hMφ (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))
  have hMK_nn : 0 ≤ MK := le_trans (abs_nonneg _) (hMK (mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))
  set B₀ := |sturmWeightP α L₀ k (1 / 2) * deriv φ (1 / 2)| + lam * MK * Mφ
  have hPφ_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |sturmWeightP α L₀ k x * deriv φ x| ≤ B₀ := by
    intro x hx
    let F : ℝ → ℝ := fun w ↦ sturmWeightP α L₀ k w * deriv φ w
    have hF_deriv : ∀ w ∈ uIcc (1 / 2 : ℝ) x,
        HasDerivAt F (-lam * sturmWeightK α L₀ k w * φ w) w := by
      intro w hw
      have hw_mem : w ∈ Ioo (0 : ℝ) 1 := by
        rcases le_total (1 / 2 : ℝ) x with hle | hle
        · rw [uIcc_of_le hle] at hw; exact ⟨by linarith [hw.1], hw.2.trans_lt hx.2⟩
        · rw [uIcc_of_ge hle] at hw; exact ⟨hx.1.trans_le hw.1, by linarith [hw.2]⟩
      have hP_has : HasDerivAt (sturmWeightP α L₀ k)
          (L₀ ^ (α - 2) * (sturmWeightK α L₀ k w *
            (L₀ ^ (2 - α) * (k / (2 - α)) * w ^ (1 - α))) * w ^ α +
           L₀ ^ (α - 2) * sturmWeightK α L₀ k w * (α * w ^ (α - 1))) w :=
        ((hasDerivAt_sturmWeightK hα1 hw_mem.1).const_mul (L₀ ^ (α - 2))).mul
          (Real.hasDerivAt_rpow_const (Or.inl hw_mem.1.ne'))
      have hd_φ : HasDerivAt (deriv φ)
          ((w ^ α)⁻¹ * (-L₀ ^ (2 - α) * ((k / (2 - α)) * w * deriv φ w + lam * φ w) -
            α * w ^ (α - 1) * deriv φ w)) w := by
        have hinv := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hw_mem.1.ne')).inv
          (rpow_pos_of_pos hw_mem.1 α).ne'
        have heq : deriv φ =ᶠ[𝓝 w] fun r ↦ (r ^ α)⁻¹ * (r ^ α * deriv φ r) := by
          filter_upwards [Ioo_mem_nhds hw_mem.1 hw_mem.2] with r hr
          field_simp [(rpow_pos_of_pos hr.1 α).ne']
        refine ((hinv.mul (hd_Pf w hw_mem)).congr_of_eventuallyEq heq).congr_deriv ?_
        simp only [Pi.inv_apply]
        field_simp [(rpow_pos_of_pos hw_mem.1 α).ne']
        ring
      refine (hP_has.mul hd_φ).congr_deriv ?_
      dsimp [sturmWeightP]
      have hLc1 : L₀ ^ (α - 2) * L₀ ^ (2 - α) = 1 := by
        rw [← rpow_add hL₀, show α - 2 + (2 - α) = 0 by ring, rpow_zero]
      have hwc1 : w ^ (1 - α) * w ^ α = w := by
        rw [← rpow_add hw_mem.1, show 1 - α + α = 1 by ring, rpow_one]
      have hwc2 : w ^ α * (w ^ α)⁻¹ = 1 := mul_inv_cancel₀ (rpow_pos_of_pos hw_mem.1 α).ne'
      calc (L₀ ^ (α - 2) * (sturmWeightK α L₀ k w *
              (L₀ ^ (2 - α) * (k / (2 - α)) * w ^ (1 - α))) * w ^ α +
            L₀ ^ (α - 2) * sturmWeightK α L₀ k w * (α * w ^ (α - 1))) * deriv φ w +
          L₀ ^ (α - 2) * sturmWeightK α L₀ k w * w ^ α *
            ((w ^ α)⁻¹ * (-L₀ ^ (2 - α) * ((k / (2 - α)) * w * deriv φ w + lam * φ w) -
              α * w ^ (α - 1) * deriv φ w))
          = (L₀ ^ (α - 2) * L₀ ^ (2 - α)) * sturmWeightK α L₀ k w * (k / (2 - α)) *
              (w ^ (1 - α) * w ^ α) * deriv φ w +
            L₀ ^ (α - 2) * sturmWeightK α L₀ k w * α * w ^ (α - 1) * deriv φ w +
            L₀ ^ (α - 2) * sturmWeightK α L₀ k w * (w ^ α * (w ^ α)⁻¹) *
              (-L₀ ^ (2 - α) * ((k / (2 - α)) * w * deriv φ w + lam * φ w) -
                α * w ^ (α - 1) * deriv φ w) := by ring
        _ = 1 * sturmWeightK α L₀ k w * (k / (2 - α)) * w * deriv φ w +
            L₀ ^ (α - 2) * sturmWeightK α L₀ k w * α * w ^ (α - 1) * deriv φ w +
            L₀ ^ (α - 2) * sturmWeightK α L₀ k w * 1 *
              (-L₀ ^ (2 - α) * ((k / (2 - α)) * w * deriv φ w + lam * φ w) -
                α * w ^ (α - 1) * deriv φ w) := by rw [hLc1, hwc1, hwc2]
        _ = -lam * sturmWeightK α L₀ k w * φ w := by
              have hL_eq : L₀ ^ (α - 2) = L₀ ^ (-2 + α) := by congr 1; ring
              have hLc2 : L₀ ^ (-2 + α) * L₀ ^ (2 - α) = 1 := by rw [← hL_eq]; exact hLc1
              rw [hL_eq]
              calc 1 * sturmWeightK α L₀ k w * (k / (2 - α)) * w * deriv φ w +
                      L₀ ^ (-2 + α) * sturmWeightK α L₀ k w * α * w ^ (α - 1) * deriv φ w +
                      L₀ ^ (-2 + α) * sturmWeightK α L₀ k w * 1 *
                        (-L₀ ^ (2 - α) * ((k / (2 - α)) * w * deriv φ w + lam * φ w) -
                          α * w ^ (α - 1) * deriv φ w)
                  = sturmWeightK α L₀ k w * (k / (2 - α)) * w * deriv φ w *
                        (1 - L₀ ^ (-2 + α) * L₀ ^ (2 - α)) -
                      sturmWeightK α L₀ k w * (L₀ ^ (-2 + α) * L₀ ^ (2 - α)) * lam * φ w := by ring
                _ = -lam * sturmWeightK α L₀ k w * φ w := by rw [hLc2]; ring
    have hF_int : IntervalIntegrable (fun w ↦ -lam * sturmWeightK α L₀ k w * φ w)
        volume (1 / 2) x := by
      have hsub : uIcc (1 / 2 : ℝ) x ⊆ Icc 0 1 :=
        uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ (Ioo_subset_Icc_self hx)
      exact ((continuousOn_const.mul (hK_cont.mono hsub)).mul
        (hφ_cont.mono hsub)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
    have hFx : F x = F (1 / 2) + ∫ w in (1 / 2 : ℝ)..x, -lam * sturmWeightK α L₀ k w * φ w := by
      linarith
    have hint_bnd : |∫ w in (1 / 2 : ℝ)..x, -lam * sturmWeightK α L₀ k w * φ w| ≤
        lam * MK * Mφ := by
      have hle1 : |∫ w in (1 / 2 : ℝ)..x, -lam * sturmWeightK α L₀ k w * φ w| ≤
          (lam * MK * Mφ) * |x - 1 / 2| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun w hw ↦ ?_
        have hw_mem : w ∈ Icc (0 : ℝ) 1 :=
          uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ (Ioo_subset_Icc_self hx) (uIoc_subset_uIcc hw)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hlam]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hMK (mem_image_of_mem _ hw_mem)) hlam.le)
          (hMφ (mem_image_of_mem _ hw_mem)) (abs_nonneg _) (mul_nonneg hlam.le hMK_nn)
      have hx_half : |x - 1 / 2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      exact hle1.trans (mul_le_of_le_one_right (by positivity) hx_half)
    calc |F x| = |F (1 / 2) + ∫ w in (1 / 2 : ℝ)..x, -lam * sturmWeightK α L₀ k w * φ w| := by
            rw [hFx]
      _ ≤ |F (1 / 2)| + |∫ w in (1 / 2 : ℝ)..x, -lam * sturmWeightK α L₀ k w * φ w| :=
            abs_add_le _ _
      _ ≤ |F (1 / 2)| + lam * MK * Mφ := add_le_add_right hint_bnd _
      _ = B₀ := rfl
  have hxa_φ_bound : ∀ x ∈ Ioo (0 : ℝ) 1, |x ^ α * deriv φ x| ≤ L₀ ^ (2 - α) * B₀ := by
    intro x hx
    have h1 := hPφ_bdd x hx
    rw [sturmWeightP_apply, abs_mul, abs_mul, abs_mul,
      abs_of_pos (rpow_pos_of_pos hL₀ _), abs_of_pos (sturmWeightK_pos α L₀ k x),
      mul_assoc, ← abs_mul (x ^ α) (deriv φ x)] at h1
    have hKge1 : 1 ≤ sturmWeightK α L₀ k x := one_le_sturmWeightK hL₀ hk hx.1.le
    have hLpos : 0 < L₀ ^ (α - 2) := rpow_pos_of_pos hL₀ _
    have hLc : L₀ ^ (2 - α) * L₀ ^ (α - 2) = 1 := by
      rw [← rpow_add hL₀, show 2 - α + (α - 2) = 0 by ring, rpow_zero]
    have hmul_le : L₀ ^ (α - 2) * |x ^ α * deriv φ x| ≤ B₀ := by
      calc L₀ ^ (α - 2) * |x ^ α * deriv φ x|
          = L₀ ^ (α - 2) * 1 * |x ^ α * deriv φ x| := by ring
        _ ≤ L₀ ^ (α - 2) * sturmWeightK α L₀ k x * |x ^ α * deriv φ x| := by gcongr
        _ ≤ B₀ := h1
    calc |x ^ α * deriv φ x|
        = (L₀ ^ (2 - α) * L₀ ^ (α - 2)) * |x ^ α * deriv φ x| := by rw [hLc, one_mul]
      _ = L₀ ^ (2 - α) * (L₀ ^ (α - 2) * |x ^ α * deriv φ x|) := by ring
      _ ≤ L₀ ^ (2 - α) * B₀ := mul_le_mul_of_nonneg_left hmul_le (rpow_nonneg hL₀.le _)
  have hflux_int : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2) (Ioo 0 (L t)) := by
    intro t ht
    have hLt : 0 < L t := movingBoundary_pos hL₀ hk ht.le
    have h1kt : 0 < 1 + k * t := by nlinarith
    set C_dom := (((1 + k * t) ^ (-lam / k) * (L t)⁻¹) * (L₀ ^ (2 - α) * B₀)) ^ 2 * L t ^ (2 * α)
    have hdom2 : IntegrableOn (fun ξ : ℝ ↦ C_dom * ξ ^ (-α)) (Ioo 0 (L t)) := by
      have hrpow_int : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-α)) (Ioo 0 (L t)) := by
        rw [intervalIntegral.integrableOn_Ioo_rpow_iff hLt]; linarith
      exact hrpow_int.const_mul C_dom
    refine hdom2.mono' ?_ ?_
    · have hcont : ContinuousOn (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2) (Ioo 0 (L t)) := by
        intro ξ hξ
        have hc2 := (hpde (ξ, t) ⟨ht, hξ⟩).1
        have hd1 : ContinuousAt (deriv (fun ζ ↦ y ζ t)) ξ :=
          ((hc2.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).continuousAt
        exact ((differentiableAt_id.rpow_const (Or.inl hξ.1.ne')).continuousAt.mul
          (hd1.pow 2)).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
      have hxξ : ξ / L t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hξ.1 hLt, (div_lt_one hLt).mpr hξ.2⟩
      have hc2ξ := (hφ_ode (ξ / L t) hxξ).1
      have hφξ : HasDerivAt φ (deriv φ (ξ / L t)) (ξ / L t) :=
        (hc2ξ.differentiableAt two_ne_zero).hasDerivAt
      have hdξ : deriv (fun ζ ↦ y ζ t) ξ =
          (1 + k * t) ^ (-lam / k) * (deriv φ (ξ / L t) * (L t)⁻¹) := by
        have h1 := ((hφξ.comp ξ ((hasDerivAt_id ξ).div_const (L t))).const_mul
          ((1 + k * t) ^ (-lam / k)))
        simpa [y, L, div_eq_mul_inv] using h1.deriv
      have hxa_φ := hxa_φ_bound (ξ / L t) hxξ
      have hξ_neg : ξ ^ (-α) = (ξ ^ α)⁻¹ := rpow_neg hξ.1.le α
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hξ.1.le _) (sq_nonneg _)),
        hdξ, hξ_neg]
      have hprod_id : ξ ^ α * ((1 + k * t) ^ (-lam / k) * (deriv φ (ξ / L t) * (L t)⁻¹)) ^ 2 =
          (((1 + k * t) ^ (-lam / k) * (L t)⁻¹) * ((ξ / L t) ^ α * deriv φ (ξ / L t))) ^ 2 *
            L t ^ (2 * α) * (ξ ^ α)⁻¹ := by
        have hξa : (ξ / L t) ^ α = ξ ^ α * (L t ^ α)⁻¹ := by
          rw [div_eq_mul_inv, mul_rpow hξ.1.le (inv_nonneg.mpr hLt.le), inv_rpow hLt.le]
        have hL2a : L t ^ (2 * α) = (L t ^ α) ^ 2 := by
          rw [mul_comm, rpow_mul hLt.le, rpow_two]
        rw [hξa, hL2a]
        have hLt_ne : L t ^ α ≠ 0 := (rpow_pos_of_pos hLt α).ne'
        have hξa_ne : ξ ^ α ≠ 0 := (rpow_pos_of_pos hξ.1 α).ne'
        field_simp [hLt_ne, hξa_ne]
      rw [hprod_id]
      have hsq_le : (((1 + k * t) ^ (-lam / k) * (L t)⁻¹) *
          ((ξ / L t) ^ α * deriv φ (ξ / L t))) ^ 2 ≤
          (((1 + k * t) ^ (-lam / k) * (L t)⁻¹) * (L₀ ^ (2 - α) * B₀)) ^ 2 := by
        rw [← sq_abs, ← sq_abs (((1 + k * t) ^ (-lam / k) * (L t)⁻¹) * (L₀ ^ (2 - α) * B₀))]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [abs_mul, abs_mul ((1 + k * t) ^ (-lam / k) * (L t)⁻¹)]
        exact mul_le_mul_of_nonneg_left (hxa_φ.trans (le_abs_self _))
          (abs_nonneg ((1 + k * t) ^ (-lam / k) * (L t)⁻¹))
      dsimp [C_dom]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsq_le (rpow_nonneg hLt.le _))
        (inv_nonneg.mpr (rpow_nonneg hξ.1.le _))
  -- Energy derivative identity and nonincreasing energy:
  have hφ_sq_pos : 0 < ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2 := by
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hφ_ne
    have hcont_sq : ContinuousOn (fun x ↦ φ x ^ 2) (Icc 0 1) := hφ_cont.pow 2
    have hpos_x₀ : 0 < φ x₀ ^ 2 := sq_pos_of_ne_zero hx₀_ne
    have hne_zero : ¬ ((fun x ↦ φ x ^ 2) =ᵐ[volume.restrict (Ioo 0 1)] 0) := by
      intro hae
      have heq_on : EqOn (fun x ↦ φ x ^ 2) 0 (Ioo 0 1) :=
        Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
          (hcont_sq.mono Ioo_subset_Icc_self) continuousOn_const
      have h0 : φ x₀ ^ 2 = 0 := heq_on hx₀
      exact hx₀_ne (sq_eq_zero_iff.mp h0)
    rcases (setIntegral_nonneg measurableSet_Ioo fun x _ ↦ sq_nonneg (φ x)).eq_or_lt with heq | hlt
    · exfalso
      have heq' : ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2 = 0 := heq.symm
      rw [integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hcont_sq.integrableOn_Icc.mono_set Ioo_subset_Icc_self)] at heq'
      exact hne_zero heq'
    · exact hlt
  -- Integration by parts on `(0, L t)` gives `d/dt E(t) = -2 ∫ ξ^α y_ξ^2 dξ`:
  have henergy_deriv : ∀ t : ℝ, 0 < t →
      DifferentiableAt ℝ (fun s ↦ ∫ ξ in Ioo 0 (L s), y ξ s ^ 2) t ∧
      deriv (fun s ↦ ∫ ξ in Ioo 0 (L s), y ξ s ^ 2) t =
        -2 * ∫ ξ in Ioo 0 (L t), ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2 := by
    intro t ht
    have h1kt : 0 < 1 + k * t := by nlinarith
    have hLt : 0 < L t := movingBoundary_pos hL₀ hk ht.le
    set c_E := L₀ * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2
    set m_E := 1 / (2 - α) - 2 * lam / k
    have heq_fn : (fun s ↦ ∫ ξ in Ioo 0 (L s), y ξ s ^ 2) =ᶠ[𝓝 t]
        fun s ↦ c_E * (1 + k * s) ^ m_E := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hslice_energy s hs]
      dsimp [c_E, m_E]; ring
    have hd_rhs : HasDerivAt (fun s : ℝ ↦ c_E * (1 + k * s) ^ m_E)
        (c_E * (m_E * k * (1 + k * t) ^ (m_E - 1))) t := by
      have hb : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k t := by
        simpa using ((hasDerivAt_id t).const_mul k).const_add 1
      refine ((hb.rpow_const (p := m_E) (Or.inl h1kt.ne')).const_mul c_E).congr_deriv ?_
      ring
    have hd_E := hd_rhs.congr_of_eventuallyEq heq_fn
    -- Compute the RHS `-2 ∫_0^{L t} ξ^α y_ξ^2 dξ` via the Sturm-Liouville ODE + IBP on `(0, 1)`:
    have hrhs_eq : (-2 * ∫ ξ in Ioo 0 (L t), ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2) =
        c_E * (m_E * k * (1 + k * t) ^ (m_E - 1)) := by
      have hscale : (∫ ξ in Ioo 0 (L t), ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2) =
          L₀ ^ (α - 1) * (1 + k * t) ^ (m_E - 1) *
            ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv φ x ^ 2 := by
        have hcongr_ae : (∫ ξ in Ioo 0 (L t), ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2) =
            ∫ ξ in Ioo 0 (L t),
              (((1 + k * t) ^ (-lam / k)) ^ 2 * L t ^ (α - 2)) *
                ((ξ / L t) ^ α * deriv φ (ξ / L t) ^ 2) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
          have hxξ : ξ / L t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hξ.1 hLt, (div_lt_one hLt).mpr hξ.2⟩
          have hc2ξ := (hφ_ode (ξ / L t) hxξ).1
          have hφξ : HasDerivAt φ (deriv φ (ξ / L t)) (ξ / L t) :=
            (hc2ξ.differentiableAt two_ne_zero).hasDerivAt
          have hdξ : deriv (fun ζ ↦ y ζ t) ξ =
              (1 + k * t) ^ (-lam / k) * (deriv φ (ξ / L t) * (L t)⁻¹) := by
            have h1 := ((hφξ.comp ξ ((hasDerivAt_id ξ).div_const (L t))).const_mul
              ((1 + k * t) ^ (-lam / k)))
            simpa [y, L, div_eq_mul_inv] using h1.deriv
          have hξ_eq : ξ = L t * (ξ / L t) := (mul_div_cancel₀ ξ hLt.ne').symm
          have hpowL : L t ^ α * (L t)⁻¹ ^ 2 = L t ^ (α - 2) := by
            rw [inv_pow, ← rpow_natCast (L t) 2, ← rpow_neg hLt.le, ← rpow_add hLt,
              show α + -(2 : ℕ) = α - 2 by push_cast; ring]
          conv_lhs =>
            rw [hdξ]
            arg 1
            rw [hξ_eq, mul_rpow hLt.le hxξ.1.le]
          calc (L t ^ α * (ξ / L t) ^ α) *
                  ((1 + k * t) ^ (-lam / k) * (deriv φ (ξ / L t) * (L t)⁻¹)) ^ 2
              = (((1 + k * t) ^ (-lam / k)) ^ 2 * (L t ^ α * (L t)⁻¹ ^ 2)) *
                  ((ξ / L t) ^ α * deriv φ (ξ / L t) ^ 2) := by ring
            _ = (((1 + k * t) ^ (-lam / k)) ^ 2 * L t ^ (α - 2)) *
                  ((ξ / L t) ^ α * deriv φ (ξ / L t) ^ 2) := by rw [hpowL]
        rw [hcongr_ae, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hLt.le,
          intervalIntegral.integral_const_mul,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        have hsub := intervalIntegral.integral_comp_div
          (f := fun x ↦ x ^ α * deriv φ x ^ 2) (a := 0) (b := L t) hLt.ne'
        rw [zero_div, div_self hLt.ne', smul_eq_mul] at hsub
        rw [hsub]
        have hpow1 : ((1 + k * t) ^ (-lam / k)) ^ 2 = (1 + k * t) ^ (-2 * lam / k) := by
          rw [← rpow_natCast, ← rpow_mul h1kt.le]; congr 1; push_cast; ring
        have hpow2 : L t ^ (α - 2) * L t = L₀ ^ (α - 1) * (1 + k * t) ^ (1 / (2 - α) - 1) := by
          have hexp : (1 / (2 - α)) * (α - 1) = 1 / (2 - α) - 1 := by field_simp [h2α.ne']; ring
          calc L t ^ (α - 2) * L t = L t ^ (α - 2) * L t ^ (1 : ℝ) := by rw [rpow_one]
            _ = L t ^ (α - 1) := by rw [← rpow_add hLt]; congr 1; ring
            _ = L₀ ^ (α - 1) * (1 + k * t) ^ ((1 / (2 - α)) * (α - 1)) := by
                  change (L₀ * (1 + k * t) ^ (1 / (2 - α))) ^ (α - 1) =
                    L₀ ^ (α - 1) * (1 + k * t) ^ ((1 / (2 - α)) * (α - 1))
                  rw [mul_rpow hL₀.le (rpow_nonneg h1kt.le _), ← rpow_mul h1kt.le]
            _ = L₀ ^ (α - 1) * (1 + k * t) ^ (1 / (2 - α) - 1) := by rw [hexp]
        have hpow3 : (1 + k * t) ^ (-2 * lam / k) * (1 + k * t) ^ (1 / (2 - α) - 1) =
            (1 + k * t) ^ (m_E - 1) := by
          rw [← rpow_add h1kt]; congr 1; dsimp [m_E]; ring
        rw [hpow1]
        calc (1 + k * t) ^ (-2 * lam / k) * L t ^ (α - 2) *
                (L t * ∫ x in (0 : ℝ)..1, x ^ α * deriv φ x ^ 2)
            = ((1 + k * t) ^ (-2 * lam / k) * (L t ^ (α - 2) * L t)) *
                ∫ x in (0 : ℝ)..1, x ^ α * deriv φ x ^ 2 := by ring
          _ = L₀ ^ (α - 1) *
                ((1 + k * t) ^ (-2 * lam / k) * (1 + k * t) ^ (1 / (2 - α) - 1)) *
                ∫ x in (0 : ℝ)..1, x ^ α * deriv φ x ^ 2 := by rw [hpow2]; ring
          _ = L₀ ^ (α - 1) * (1 + k * t) ^ (m_E - 1) *
                ∫ x in (0 : ℝ)..1, x ^ α * deriv φ x ^ 2 := by rw [hpow3]
      -- Now evaluate `∫_0^1 x^α (φ'(x))^2 dx` via the Sturm-Liouville ODE and IBP on `[ε, 1 - ε]`:
      have hibp_unit : -2 * L₀ ^ (α - 1) * ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv φ x ^ 2 =
          c_E * (m_E * k) := by
        -- Integrability of `x^α (φ'(x))^2` on `(0, 1)`
        have hint_xaf2 : IntegrableOn (fun x ↦ x ^ α * deriv φ x ^ 2) (Ioo 0 1) := by
          have hdom_u : IntegrableOn (fun x : ℝ ↦ (L₀ ^ (2 - α) * B₀) ^ 2 * x ^ (-α))
              (Ioo 0 1) := by
            have hrpow_u : IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Ioo 0 1) := by
              rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]; linarith
            exact hrpow_u.const_mul _
          refine hdom_u.mono' ?_ ?_
          · have hc : ContinuousOn (fun x ↦ x ^ α * deriv φ x ^ 2) (Ioo 0 1) := fun x hx ↦
              ((differentiableAt_id.rpow_const (Or.inl hx.1.ne')).continuousAt.mul
                ((hdφ_cont x hx).continuousAt (Ioo_mem_nhds hx.1 hx.2) |>.pow 2)).continuousWithinAt
            exact hc.aestronglyMeasurable measurableSet_Ioo
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            have hxa_φ := hxa_φ_bound x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)),
              rpow_neg hx.1.le]
            have hxa_ne : x ^ α ≠ 0 := (rpow_pos_of_pos hx.1 α).ne'
            have hid : x ^ α * deriv φ x ^ 2 = (x ^ α * deriv φ x) ^ 2 * (x ^ α)⁻¹ := by
              field_simp [hxa_ne]
            rw [hid]
            have hsq : (x ^ α * deriv φ x) ^ 2 ≤ (L₀ ^ (2 - α) * B₀) ^ 2 := by
              rw [← sq_abs, ← sq_abs (L₀ ^ (2 - α) * B₀)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hxa_φ.trans (le_abs_self _)) 2
            exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (rpow_nonneg hx.1.le _))
        -- Approximate `(0, 1)` by `[aₙ, bₙ] = [1 / (n + 3), 1 - 1 / (n + 3)]`:
        let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
        let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
        have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp [a]; positivity
        have hb_lt1 : ∀ n : ℕ, b n < 1 := fun n ↦ by have := ha_pos n; dsimp [b, a] at *; linarith
        have hab : ∀ n : ℕ, a n < b n := fun n ↦ by
          dsimp [a, b]
          have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
          rw [lt_sub_iff_add_lt]
          have : 1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 3) = 2 / ((n : ℝ) + 3) := by ring
          rw [this, div_lt_one hpos]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have ha_tend : Tendsto a atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hb_tend : Tendsto b atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - a n) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub ha_tend
          simpa [b, a] using h1
        -- For each `n`, IBP on `[a n, b n]` yields:
        -- `L₀^{α-2} ([x^α φ' φ]_{a n}^{b n} - ∫_{a n}^{b n} x^α φ'^2) +
        --   (k / (2 - α)) ([1/2 x φ^2]_{a n}^{b n} - 1/2 ∫_{a n}^{b n} φ^2) +
        --   lam ∫_{a n}^{b n} φ^2 = 0`
        have hibp_n : ∀ n : ℕ,
            L₀ ^ (α - 2) *
              ((b n ^ α * deriv φ (b n) * φ (b n) - a n ^ α * deriv φ (a n) * φ (a n)) -
                ∫ x in a n..b n, x ^ α * deriv φ x ^ 2) +
            (k / (2 - α)) * (((1 / 2) * b n * φ (b n) ^ 2 - (1 / 2) * a n * φ (a n) ^ 2) -
              (1 / 2) * ∫ x in a n..b n, φ x ^ 2) +
            lam * ∫ x in a n..b n, φ x ^ 2 = 0 := by
          intro n
          have hsub_n : Icc (a n) (b n) ⊆ Ioo 0 1 := fun x hx ↦
            ⟨lt_of_lt_of_le (ha_pos n) hx.1, lt_of_le_of_lt hx.2 (hb_lt1 n)⟩
          have hd1 : ∀ x ∈ uIcc (a n) (b n),
              HasDerivAt (fun w ↦ w ^ α * deriv φ w * φ w)
                (deriv (fun w ↦ w ^ α * deriv φ w) x * φ x + x ^ α * deriv φ x ^ 2) x := by
            intro x hx
            rw [uIcc_of_le (hab n).le] at hx
            have hx01 := hsub_n hx
            have h1 := (hφ_ode x hx01).2.1.hasDerivAt
            have h2 := ((hφ_ode x hx01).1.differentiableAt two_ne_zero).hasDerivAt
            refine (h1.mul h2).congr_deriv ?_; ring
          have hd2 : ∀ x ∈ uIcc (a n) (b n),
              HasDerivAt (fun w ↦ (1 / 2 : ℝ) * w * φ w ^ 2)
                ((1 / 2 : ℝ) * φ x ^ 2 + x * deriv φ x * φ x) x := by
            intro x hx
            rw [uIcc_of_le (hab n).le] at hx
            have hx01 := hsub_n hx
            have h1 : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w) (1 / 2) x := by
              simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
            have hφx := ((hφ_ode x hx01).1.differentiableAt two_ne_zero).hasDerivAt
            have h2 : HasDerivAt (fun w ↦ φ w ^ 2) (2 * φ x * deriv φ x) x := by
              have h2' : HasDerivAt (fun w ↦ φ w * φ w) (2 * φ x * deriv φ x) x :=
                (hφx.mul hφx).congr_deriv (by ring)
              simpa only [sq] using h2'
            refine (h1.mul h2).congr_deriv ?_; ring
          have hint_xa : IntervalIntegrable (fun x ↦ x ^ α * deriv φ x ^ 2) volume (a n) (b n) :=
            (hint_xaf2.mono_set ((uIcc_of_le (hab n).le).symm ▸ hsub_n)).intervalIntegrable
          have hint_dxaφ : IntervalIntegrable
              (fun x ↦ deriv (fun w ↦ w ^ α * deriv φ w) x * φ x) volume (a n) (b n) := by
            refine ContinuousOn.intervalIntegrable_of_Icc (hab n).le fun x hx ↦ ?_
            have hx01 := hsub_n hx
            have hdeq : EqOn (fun w ↦ deriv (fun r ↦ r ^ α * deriv φ r) w * φ w)
                (fun w ↦ (-L₀ ^ (2 - α) * ((k / (2 - α)) * w * deriv φ w + lam * φ w)) * φ w)
                (Ioo 0 1) := by
              intro w hw
              have h1 := (hd_Pf w hw).deriv
              dsimp only
              rw [h1]
            refine ContinuousOn.congr ?_ (hdeq.mono hsub_n) x hx
            intro w hw
            have hw01 := hsub_n hw
            exact ((continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).mul
              ((hdφ_cont w hw01).continuousAt (Ioo_mem_nhds hw01.1 hw01.2)) |>.add
              (continuousAt_const.mul ((hφ_cont.mono Ioo_subset_Icc_self) w hw01 |>.continuousAt
                (Ioo_mem_nhds hw01.1 hw01.2))))).mul
              ((hφ_cont.mono Ioo_subset_Icc_self) w hw01 |>.continuousAt
                (Ioo_mem_nhds hw01.1 hw01.2))).continuousWithinAt
          have hint_φ2 : IntervalIntegrable (fun x ↦ φ x ^ 2) volume (a n) (b n) :=
            ContinuousOn.intervalIntegrable_of_Icc (hab n).le
              ((hφ_cont.pow 2).mono (Icc_subset_Icc (ha_pos n).le (hb_lt1 n).le))
          have hint_xφ'φ : IntervalIntegrable (fun x ↦ x * deriv φ x * φ x) volume (a n) (b n) := by
            refine ContinuousOn.intervalIntegrable_of_Icc (hab n).le fun x hx ↦ ?_
            have hx01 := hsub_n hx
            exact ((continuousAt_id.mul ((hdφ_cont x hx01).continuousAt
              (Ioo_mem_nhds hx01.1 hx01.2))).mul
              ((hφ_cont.mono Ioo_subset_Icc_self) x hx01 |>.continuousAt
                (Ioo_mem_nhds hx01.1 hx01.2))).continuousWithinAt
          have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hint_dxaφ.add hint_xa)
          have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
            ((hint_φ2.const_mul (1 / 2)).add hint_xφ'φ)
          rw [intervalIntegral.integral_add hint_dxaφ hint_xa] at hftc1
          rw [intervalIntegral.integral_add (hint_φ2.const_mul (1 / 2)) hint_xφ'φ,
            intervalIntegral.integral_const_mul] at hftc2
          have hode_int : ∫ x in a n..b n,
              (L₀ ^ (α - 2) * (deriv (fun w ↦ w ^ α * deriv φ w) x * φ x) +
               (k / (2 - α)) * (x * deriv φ x * φ x) + lam * φ x ^ 2) = 0 := by
            have hzero : EqOn (fun x ↦
                L₀ ^ (α - 2) * (deriv (fun w ↦ w ^ α * deriv φ w) x * φ x) +
                (k / (2 - α)) * (x * deriv φ x * φ x) + lam * φ x ^ 2) 0 (uIcc (a n) (b n)) := by
              intro x hx
              rw [uIcc_of_le (hab n).le] at hx
              have h1 := (hφ_ode x (hsub_n hx)).2.2
              simp only [Pi.zero_apply]
              calc L₀ ^ (α - 2) * (deriv (fun w ↦ w ^ α * deriv φ w) x * φ x) +
                      (k / (2 - α)) * (x * deriv φ x * φ x) + lam * φ x ^ 2
                  = (L₀ ^ (α - 2) * deriv (fun w ↦ w ^ α * deriv φ w) x +
                      (k / (2 - α)) * x * deriv φ x + lam * φ x) * φ x := by ring
                _ = 0 := by rw [h1, zero_mul]
            rw [intervalIntegral.integral_congr hzero]
            simp only [Pi.zero_apply, intervalIntegral.integral_zero]
          rw [intervalIntegral.integral_add
              ((hint_dxaφ.const_mul _).add (hint_xφ'φ.const_mul _)) (hint_φ2.const_mul _),
            intervalIntegral.integral_add (hint_dxaφ.const_mul _) (hint_xφ'φ.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul] at hode_int
          have hI1 : (∫ x in a n..b n, deriv (fun w ↦ w ^ α * deriv φ w) x * φ x) =
              b n ^ α * deriv φ (b n) * φ (b n) - a n ^ α * deriv φ (a n) * φ (a n) -
                ∫ x in a n..b n, x ^ α * deriv φ x ^ 2 := by linarith
          have hI2 : (∫ x in a n..b n, x * deriv φ x * φ x) =
              1 / 2 * b n * φ (b n) ^ 2 - 1 / 2 * a n * φ (a n) ^ 2 -
                1 / 2 * ∫ x in a n..b n, φ x ^ 2 := by linarith
          rw [hI1, hI2] at hode_int
          exact hode_int
        -- Pass to the limit `n → ∞`:
        have hlim_bdry1 : Tendsto (fun n ↦ b n ^ α * deriv φ (b n) * φ (b n)) atTop (𝓝 0) := by
          have hφ_lim : Tendsto (fun n ↦ φ (b n)) atTop (𝓝 0) := by
            rw [← hφ1]
            exact (hφ_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
              (tendsto_nhdsWithin_iff.mpr ⟨hb_tend, Eventually.of_forall fun n ↦
                ⟨by linarith [ha_pos n, hab n], (hb_lt1 n).le⟩⟩)
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            (by simpa using hφ_lim.norm.const_mul (L₀ ^ (2 - α) * B₀))
          have hbn_mem : b n ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha_pos n, hab n], hb_lt1 n⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hxa_φ_bound _ hbn_mem) (abs_nonneg _)
        have hlim_bdry0 : Tendsto (fun n ↦ a n ^ α * deriv φ (a n) * φ (a n)) atTop (𝓝 0) := by
          have hφ_lim : Tendsto (fun n ↦ φ (a n)) atTop (𝓝 0) := by
            rw [← hφ0]
            exact (hφ_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
              (tendsto_nhdsWithin_iff.mpr ⟨ha_tend, Eventually.of_forall fun n ↦
                ⟨(ha_pos n).le, by linarith [hab n, hb_lt1 n]⟩⟩)
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            (by simpa using hφ_lim.norm.const_mul (L₀ ^ (2 - α) * B₀))
          have han_mem : a n ∈ Ioo (0 : ℝ) 1 := ⟨ha_pos n, by linarith [hab n, hb_lt1 n]⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hxa_φ_bound _ han_mem) (abs_nonneg _)
        have hlim_b2 : Tendsto (fun n ↦ (1 / 2 : ℝ) * b n * φ (b n) ^ 2) atTop (𝓝 0) := by
          have hφ_lim : Tendsto (fun n ↦ φ (b n)) atTop (𝓝 0) := by
            rw [← hφ1]
            exact (hφ_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
              (tendsto_nhdsWithin_iff.mpr ⟨hb_tend, Eventually.of_forall fun n ↦
                ⟨by linarith [ha_pos n, hab n], (hb_lt1 n).le⟩⟩)
          simpa using ((tendsto_const_nhds.mul hb_tend).mul (hφ_lim.pow 2))
        have hlim_a2 : Tendsto (fun n ↦ (1 / 2 : ℝ) * a n * φ (a n) ^ 2) atTop (𝓝 0) := by
          have hφ_lim : Tendsto (fun n ↦ φ (a n)) atTop (𝓝 0) := by
            rw [← hφ0]
            exact (hφ_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp
              (tendsto_nhdsWithin_iff.mpr ⟨ha_tend, Eventually.of_forall fun n ↦
                ⟨(ha_pos n).le, by linarith [hab n, hb_lt1 n]⟩⟩)
          simpa using ((tendsto_const_nhds.mul ha_tend).mul (hφ_lim.pow 2))
        have hlim_int_of_integrable : ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioo 0 1) →
            Tendsto (fun n ↦ ∫ x in a n..b n, g x) atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, g x)) := by
          intro g hg
          have hrewrite : (fun n ↦ ∫ x in a n..b n, g x) =
              fun n ↦ ∫ x in Ioo (0 : ℝ) 1, (Ioc (a n) (b n)).indicator g x := by
            ext n
            have hsub_ioc : Ioc (a n) (b n) ⊆ Ioo 0 1 := fun x hx ↦
              ⟨lt_trans (ha_pos n) hx.1, lt_of_le_of_lt hx.2 (hb_lt1 n)⟩
            rw [intervalIntegral.integral_of_le (hab n).le,
              setIntegral_indicator measurableSet_Ioc,
              inter_eq_right.mpr hsub_ioc]
          rw [hrewrite]
          refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
            (Eventually.of_forall fun n ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
            (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦
              norm_indicator_le_norm_self g x)
            hg.norm ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hev_mem : ∀ᶠ n in atTop, x ∈ Ioc (a n) (b n) := by
            filter_upwards [ha_tend.eventually (eventually_lt_nhds hx.1),
              hb_tend.eventually (eventually_gt_nhds hx.2)] with n han hbn
            exact ⟨han, hbn.le⟩
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev_mem] with n hn
          rw [indicator_of_mem hn]
        have hlim_int_xa := hlim_int_of_integrable hint_xaf2
        have hlim_int_φ2 := hlim_int_of_integrable
          ((hφ_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        have hlim_lhs : Tendsto (fun n ↦
            L₀ ^ (α - 2) *
              ((b n ^ α * deriv φ (b n) * φ (b n) - a n ^ α * deriv φ (a n) * φ (a n)) -
                ∫ x in a n..b n, x ^ α * deriv φ x ^ 2) +
            (k / (2 - α)) * (((1 / 2) * b n * φ (b n) ^ 2 - (1 / 2) * a n * φ (a n) ^ 2) -
              (1 / 2) * ∫ x in a n..b n, φ x ^ 2) +
            lam * ∫ x in a n..b n, φ x ^ 2) atTop
            (𝓝 (L₀ ^ (α - 2) * ((0 - 0) - ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv φ x ^ 2) +
              (k / (2 - α)) * ((0 - 0) - (1 / 2) * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2) +
              lam * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2)) :=
          ((tendsto_const_nhds.mul ((hlim_bdry1.sub hlim_bdry0).sub hlim_int_xa)).add
            (tendsto_const_nhds.mul ((hlim_b2.sub hlim_a2).sub
              (tendsto_const_nhds.mul hlim_int_φ2)))).add
            (tendsto_const_nhds.mul hlim_int_φ2)
        have hlim_zero : L₀ ^ (α - 2) * ((0 - 0) - ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv φ x ^ 2) +
            (k / (2 - α)) * ((0 - 0) - (1 / 2) * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2) +
            lam * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2 = 0 :=
          tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.congr fun n ↦ (hibp_n n).symm)
        have hL_rel : L₀ ^ (α - 1) = L₀ * L₀ ^ (α - 2) := by
          calc L₀ ^ (α - 1) = L₀ ^ (1 + (α - 2)) := by congr 1; ring
            _ = L₀ ^ (1 : ℝ) * L₀ ^ (α - 2) := rpow_add hL₀ _ _
            _ = L₀ * L₀ ^ (α - 2) := by rw [rpow_one]
        dsimp [c_E, m_E]
        rw [hL_rel]
        have h2α_ne : (2 - α) ≠ 0 := h2α.ne'
        have hk_ne : k ≠ 0 := hk.ne'
        calc -2 * (L₀ * L₀ ^ (α - 2)) * ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv φ x ^ 2
            = 2 * L₀ * (L₀ ^ (α - 2) * ((0 - 0) -
                ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv φ x ^ 2) +
                (k / (2 - α)) * ((0 - 0) - (1 / 2) * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2) +
                lam * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2) +
              L₀ * (∫ x in Ioo (0 : ℝ) 1, φ x ^ 2) * ((1 / (2 - α) - 2 * lam / k) * k) := by
                field_simp [h2α_ne, hk_ne]; ring
          _ = L₀ * (∫ x in Ioo (0 : ℝ) 1, φ x ^ 2) * ((1 / (2 - α) - 2 * lam / k) * k) := by
                rw [hlim_zero, mul_zero, zero_add]
      rw [hscale]
      calc -2 * (L₀ ^ (α - 1) * (1 + k * t) ^ (m_E - 1) *
              ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv φ x ^ 2)
          = (-2 * L₀ ^ (α - 1) * ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv φ x ^ 2) *
              (1 + k * t) ^ (m_E - 1) := by ring
        _ = (c_E * (m_E * k)) * (1 + k * t) ^ (m_E - 1) := by rw [hibp_unit]
        _ = c_E * (m_E * k * (1 + k * t) ^ (m_E - 1)) := by ring
    exact ⟨hd_E.differentiableAt, by rw [hd_E.deriv, hrhs_eq]⟩
  -- Deduce `m_E ≤ 0` and hence `∫_0^{L t} y^2 ≤ ‖y₀‖^2`:
  have hm_E_nonpos : 1 / (2 - α) - 2 * lam / k ≤ 0 := by
    obtain ⟨_, hderiv1⟩ := henergy_deriv 1 zero_lt_one
    have hrhs_nonpos : -2 * ∫ ξ in Ioo 0 (L 1), ξ ^ α * deriv (fun ζ ↦ y ζ 1) ξ ^ 2 ≤ 0 := by
      have hint_nn : 0 ≤ ∫ ξ in Ioo 0 (L 1), ξ ^ α * deriv (fun ζ ↦ y ζ 1) ξ ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun ξ hξ ↦
          mul_nonneg (rpow_nonneg hξ.1.le _) (sq_nonneg _)
      linarith
    rw [← hderiv1] at hrhs_nonpos
    have heq1 : (fun s ↦ ∫ ξ in Ioo 0 (L s), y ξ s ^ 2) =ᶠ[𝓝 (1 : ℝ)]
        fun s ↦ (L₀ * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2) *
          (1 + k * s) ^ (1 / (2 - α) - 2 * lam / k) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
      rw [hslice_energy s hs]; ring
    have hd1_rhs : HasDerivAt
        (fun s : ℝ ↦ (L₀ * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2) *
          (1 + k * s) ^ (1 / (2 - α) - 2 * lam / k))
        ((L₀ * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2) * ((1 / (2 - α) - 2 * lam / k) * k *
          (1 + k * 1) ^ (1 / (2 - α) - 2 * lam / k - 1))) 1 := by
      have hb : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).const_mul k).const_add 1
      refine ((hb.rpow_const (p := 1 / (2 - α) - 2 * lam / k) (Or.inl (by linarith))).const_mul
        _).congr_deriv ?_
      ring
    rw [(hd1_rhs.congr_of_eventuallyEq heq1).deriv] at hrhs_nonpos
    have hc_E_pos : 0 < L₀ * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2 := mul_pos hL₀ hφ_sq_pos
    have hpow_pos : 0 < (1 + k * 1) ^ (1 / (2 - α) - 2 * lam / k - 1) :=
      rpow_pos_of_pos (by linarith) _
    have hfac_nonpos : (1 / (2 - α) - 2 * lam / k) *
        ((L₀ * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2) * k *
          (1 + k * 1) ^ (1 / (2 - α) - 2 * lam / k - 1)) ≤ 0 := by
      linarith [hrhs_nonpos]
    exact nonpos_of_mul_nonpos_left hfac_nonpos (mul_pos (mul_pos hc_E_pos hk) hpow_pos)
  have hy₀_norm_sq : ‖y₀‖ ^ 2 = L₀ * ∫ x in Ioo (0 : ℝ) 1, φ x ^ 2 := by
    have h1 : ‖y₀‖ ^ 2 = ∫ ξ in Ioo 0 L₀, (y₀ : ℝ → ℝ) ξ ^ 2 := by
      have hmem : MemLp (y₀ : ℝ → ℝ) 2 (volume.restrict (Ioo 0 L₀)) := Lp.memLp y₀
      have hnorm : ‖y₀‖ = (eLpNorm (y₀ : ℝ → ℝ) 2 (volume.restrict (Ioo 0 L₀))).toReal := rfl
      rw [hnorm, hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, rpow_two]
      simp_rw [sq_abs]
      have hint_nn : 0 ≤ ∫ ξ in Ioo 0 L₀, (y₀ : ℝ → ℝ) ξ ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
      have hrp_nn : 0 ≤ (∫ ξ in Ioo 0 L₀, (y₀ : ℝ → ℝ) ξ ^ 2) ^ (2 : ℝ)⁻¹ :=
        rpow_nonneg hint_nn _
      rw [ENNReal.toReal_ofReal hrp_nn, ← rpow_natCast, ← rpow_mul hint_nn]
      norm_num
    have h2 : ∫ ξ in Ioo 0 L₀, (y₀ : ℝ → ℝ) ξ ^ 2 = ∫ ξ in Ioo 0 L₀, φ (ξ / L₀) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hy₀] with ξ hξ
      rw [hξ]
    rw [h1, h2, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL₀.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hsub := intervalIntegral.integral_comp_div (f := fun x ↦ φ x ^ 2) (a := 0) (b := L₀)
      hL₀.ne'
    rw [zero_div, div_self hL₀.ne', smul_eq_mul] at hsub
    exact hsub
  have hl2_bound : ∀ t : ℝ, 0 < t → ∫ ξ in Ioo 0 (L t), y ξ t ^ 2 ≤ ‖y₀‖ ^ 2 := by
    intro t ht
    rw [hslice_energy t ht, hy₀_norm_sq, mul_right_comm]
    have h1kt : 1 ≤ 1 + k * t := by nlinarith
    have hpow_le1 : (1 + k * t) ^ (1 / (2 - α) - 2 * lam / k) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos h1kt hm_E_nonpos
    exact mul_le_of_le_one_right (mul_nonneg hL₀.le hφ_sq_pos.le) hpow_le1
  have hinit_ext : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 L₀) → g 0 = 0 → g L₀ = 0 →
      (y₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L₀)] g →
      (∀ T : ℝ, 0 < T →
        ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2) (closedNonCylindricalDomain L T)) ∧
      ∀ ξ ∈ Icc 0 L₀, y ξ 0 = g ξ := by
    intro g hg_cont _ _ hg_ae
    refine ⟨hcont_all, fun ξ hξ ↦ ?_⟩
    have hφ_g_ae : (fun ζ ↦ φ (ζ / L₀)) =ᵐ[volume.restrict (Ioo 0 L₀)] g :=
      hy₀.symm.trans hg_ae
    have hφ_L₀_cont : ContinuousOn (fun ζ ↦ φ (ζ / L₀)) (Ioo 0 L₀) :=
      (hφ_cont.mono Ioo_subset_Icc_self).comp (continuous_id.div_const L₀).continuousOn
        fun ζ hζ ↦ ⟨div_pos hζ.1 hL₀, (div_lt_one hL₀).mpr hζ.2⟩
    have heq_open : EqOn (fun ζ ↦ φ (ζ / L₀)) g (Ioo 0 L₀) :=
      Measure.eqOn_open_of_ae_eq hφ_g_ae isOpen_Ioo hφ_L₀_cont (hg_cont.mono Ioo_subset_Icc_self)
    have hφ_L₀_cc : ContinuousOn (fun ζ ↦ φ (ζ / L₀)) (Icc 0 L₀) :=
      hφ_cont.comp (continuous_id.div_const L₀).continuousOn
        fun ζ hζ ↦ ⟨div_nonneg hζ.1 hL₀.le, (div_le_one hL₀).mpr hζ.2⟩
    have hcl : closure (Ioo 0 L₀) = Icc 0 L₀ := closure_Ioo hL₀.ne
    have heq_cc : EqOn (fun ζ ↦ φ (ζ / L₀)) g (Icc 0 L₀) :=
      heq_open.of_subset_closure hφ_L₀_cc hg_cont Ioo_subset_Icc_self (hcl ▸ subset_rfl)
    have hy0 : y ξ 0 = φ (ξ / L₀) := by
      dsimp [y, criticalEigenmodeSolution]; simp
    rw [hy0]
    exact heq_cc hξ
  exact ⟨fun t₁ t₂ ht₁ ht₁₂ ↦ (hcont_all t₂ (lt_of_lt_of_le ht₁ ht₁₂)).mono
    fun p hp ↦ ⟨⟨le_trans ht₁.le hp.1.1, hp.1.2⟩, hp.2⟩,
    hlat, hpde, fun t ht ↦ ⟨hflux_int t ht, henergy_deriv t ht⟩, hl2_bound, hinit_ext⟩

/-- **Exact polynomial `L∞` lower bound (`\eqref{4.4}`, `\eqref{4.10}`)**: at any `x₀ ∈ (0, 1)` and
`t ≥ 0`, `|φ(x₀)| (1 + k t)^{-lam / k} ≤ ‖y(·, t)‖_{L∞(0, L(t))}`. -/
theorem spatialSupNorm_criticalEigenmode_ge {α L₀ k lam : ℝ} {φ : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k)
    (hφ_cont : ContinuousOn φ (Icc 0 1))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    |φ x₀| * (1 + k * t) ^ (-lam / k) ≤
      spatialSupNorm (movingBoundary L₀ k (1 / (2 - α)))
        (criticalEigenmodeSolution α L₀ k lam φ) t := by
  let L := movingBoundary L₀ k (1 / (2 - α))
  let y := criticalEigenmodeSolution α L₀ k lam φ
  have hLt : 0 < L t := movingBoundary_pos hL₀ hk ht
  have h1kt : 0 < 1 + k * t := by nlinarith
  have hξ₀ : L t * x₀ ∈ Ioo 0 (L t) := ⟨mul_pos hLt hx₀.1, (mul_lt_iff_lt_one_right hLt).mpr hx₀.2⟩
  have hbdd : BddAbove (range fun ξ : Ioo 0 (L t) ↦ |y ξ.1 t|) := by
    have hcont_t : ContinuousOn (fun ξ ↦ |y ξ t|) (Icc 0 (L t)) := by
      have h1 : ContinuousOn (fun ξ ↦ φ (ξ / L t)) (Icc 0 (L t)) :=
        hφ_cont.comp (continuous_id.div_const (L t)).continuousOn
          fun ξ hξ ↦ ⟨div_nonneg hξ.1 hLt.le, (div_le_one hLt).mpr hξ.2⟩
      exact (continuousOn_const.mul h1).abs
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont_t
    exact ⟨B, by rintro _ ⟨ξ, rfl⟩; exact hB (mem_image_of_mem _ (Ioo_subset_Icc_self ξ.2))⟩
  have hval : |y (L t * x₀) t| = |φ x₀| * (1 + k * t) ^ (-lam / k) := by
    dsimp [y, criticalEigenmodeSolution]
    rw [mul_div_cancel_left₀ x₀ hLt.ne', abs_mul,
      abs_of_pos (rpow_pos_of_pos h1kt (-lam / k)), mul_comm]
  rw [← hval]
  exact le_ciSup hbdd ⟨L t * x₀, hξ₀⟩

/-! ### Supercritical Comparison Lower Bound (`\eqref{4.8}`) and Failure of Subexponential Decay -/

/-- Helper: any global solution `y` with compatible initial datum `g` dominating `|φ(· / L₀)|`
on `[0, L₀]` inherits the polynomial lower bound `|φ(x₀)| (1 + k t)^{-lam / k}` for `γ ≥
  1/(2-α)`. -/
private theorem supercritical_lower_bound_of_ge_eigenmode {α L₀ k γ lam : ℝ} {φ g : ℝ → ℝ}
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 1 / (2 - α) ≤ γ)
    (hφ_cont : ContinuousOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hφ_ode : ∀ x ∈ Ioo (0 : ℝ) 1,
      ContDiffAt ℝ 2 φ x ∧ DifferentiableAt ℝ (fun t ↦ t ^ α * deriv φ t) x ∧
      L₀ ^ (α - 2) * deriv (fun t ↦ t ^ α * deriv φ t) x +
        (k / (2 - α)) * x * deriv φ x + lam * φ x = 0)
    (hg_cont : ContinuousOn g (Icc 0 L₀)) (hg0 : g 0 = 0) (hgL : g L₀ = 0)
    (hy₀_ae : (y₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L₀)] g)
    (hdom : ∀ ξ ∈ Icc (0 : ℝ) L₀, |φ (ξ / L₀)| ≤ g ξ)
    (hsol : IsSystemSolution α L₀ k γ y₀ y) {t : ℝ} (ht : 0 < t) :
    |φ x₀| * (1 + k * t) ^ (-lam / k) ≤ spatialSupNorm (movingBoundary L₀ k γ) y t := by
  let L := movingBoundary L₀ k (1 / (2 - α))
  let l := movingBoundary L₀ k γ
  let y_eig := criticalEigenmodeSolution α L₀ k lam φ
  have hT : 0 < t + 1 := by linarith
  obtain ⟨hy_cont, hy_init⟩ := hsol.2.2.2.2.2 g hg_cont hg0 hgL hy₀_ae
  have hcmp := noncylindrical_narrower_comparison (α := α) (t₁ := 0) (T := t + 1)
    (L := L) (l := l) hT
    (fun s hs ↦ (differentiableAt_movingBoundary hk hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (differentiableAt_movingBoundary hk hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ movingBoundary_pos hL₀ hk hs.1)
    (fun s hs ↦ movingBoundary_le_movingBoundary hL₀ hk hγ hs.1)
    (hy_cont (t + 1) hT)
    (criticalEigenmode_continuousOn hL₀ hk hT hφ_cont)
    (fun p hp1 hp2 ↦ let h := hsol.2.2.1 p ⟨hp1.1, hp2⟩; ⟨h.1, h.2.1, h.2.2.2⟩)
    (fun p hp1 hp2 ↦
      let h := criticalEigenmode_pde hα1 hL₀ hk hφ_ode p ⟨hp1.1, hp2⟩; ⟨h.1, h.2.1, h.2.2.2⟩)
    (fun ξ hξ ↦ by
      have hξ0 : ξ ∈ Icc 0 L₀ := by dsimp [l] at hξ; rwa [movingBoundary_zero] at hξ
      rw [hy_init ξ hξ0]; exact (abs_nonneg _).trans (hdom ξ hξ0))
    (fun s hs ↦ by
      rcases hs.1.eq_or_lt with rfl | hs0
      · have hl0 : l 0 = L₀ := movingBoundary_zero L₀ k γ
        rw [hy_init 0 ⟨le_rfl, hL₀.le⟩, hy_init (l 0) ⟨by linarith [hl0, hL₀], hl0.le⟩,
          hl0, hg0, hgL]
        exact ⟨le_rfl, le_rfl⟩
      · rw [(hsol.2.1 s hs0).1, (hsol.2.1 s hs0).2]; exact ⟨le_rfl, le_rfl⟩)
    (fun s hs ↦ by
      have hLs : 0 < L s := movingBoundary_pos hL₀ hk hs.1
      dsimp [y_eig, criticalEigenmodeSolution]
      rw [zero_div, div_self hLs.ne', hφ0, hφ1, mul_zero]; exact ⟨rfl, rfl⟩)
    (fun ξ hξ ↦ by
      have hξ0 : ξ ∈ Icc 0 L₀ := by dsimp [L] at hξ; rwa [movingBoundary_zero] at hξ
      rw [hy_init ξ hξ0]
      simpa [y_eig, criticalEigenmodeSolution, L] using hdom ξ hξ0)
  have hLt : 0 < L t := movingBoundary_pos hL₀ hk ht.le
  have hLl_t : L t ≤ l t := movingBoundary_le_movingBoundary hL₀ hk hγ ht.le
  have hξ₀_mem : L t * x₀ ∈ Ioo 0 (l t) :=
    ⟨mul_pos hLt hx₀.1, ((mul_lt_iff_lt_one_right hLt).mpr hx₀.2).trans_le hLl_t⟩
  have hpt_le : |y_eig (L t * x₀) t| ≤ y (L t * x₀) t :=
    hcmp t ⟨ht.le, by linarith⟩ (L t * x₀) ⟨(mul_pos hLt hx₀.1).le,
      ((mul_lt_iff_lt_one_right hLt).mpr hx₀.2).le⟩
  have hbdd : BddAbove (range fun ξ : Ioo 0 (l t) ↦ |y ξ.1 t|) := by
    have hcont_t : ContinuousOn (fun ξ ↦ |y ξ t|) (Icc 0 (l t)) :=
      ((hy_cont (t + 1) hT).comp (continuous_id.prodMk continuous_const).continuousOn
        fun ξ hξ ↦ ⟨⟨ht.le, by linarith⟩, hξ⟩).abs
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont_t
    exact ⟨B, by rintro _ ⟨ξ, rfl⟩; exact hB (mem_image_of_mem _ (Ioo_subset_Icc_self ξ.2))⟩
  have hval : |y_eig (L t * x₀) t| = |φ x₀| * (1 + k * t) ^ (-lam / k) := by
    have h1kt : 0 < 1 + k * t := by nlinarith
    dsimp [y_eig, criticalEigenmodeSolution]
    rw [mul_div_cancel_left₀ x₀ hLt.ne', abs_mul,
      abs_of_pos (rpow_pos_of_pos h1kt (-lam / k)), mul_comm]
  calc |φ x₀| * (1 + k * t) ^ (-lam / k)
      = |y_eig (L t * x₀) t| := hval.symm
    _ ≤ y (L t * x₀) t := hpt_le
    _ ≤ |y (L t * x₀) t| := le_abs_self _
    _ ≤ spatialSupNorm l y t := le_ciSup hbdd ⟨L t * x₀, hξ₀_mem⟩

/-- **Supercritical comparison lower bound (`\eqref{4.8}`)**: for `0 ≤ α < 1`, `0 < L₀`, `0 < k`,
and `γ ≥ 1 / (2 - α)`, there exist `lam > 0`, `c₀ > 0`, and an initial datum
`y₀ ∈ L²(0, L₀)` such that EVERY solution `y` of `IsSystemSolution α L₀ k γ y₀ y` satisfies
`c₀ (1 + k t)^{-lam / k} ≤ ‖y(·, t)‖_{L∞(Ω_t)}` for all `t > 0`. -/
theorem supercritical_comparison_lower_bound {α L₀ k γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k)
    (hγ : 1 / (2 - α) ≤ γ) :
    ∃ (lam c₀ : ℝ) (y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))),
      0 < lam ∧ 0 < c₀ ∧
      ∀ y : ℝ → ℝ → ℝ, IsSystemSolution α L₀ k γ y₀ y →
        ∀ t : ℝ, 0 < t →
          c₀ * (1 + k * t) ^ (-lam / k) ≤ spatialSupNorm (movingBoundary L₀ k γ) y t := by
  obtain ⟨lam, φ, hlam, hφ_cont, hφ0, hφ1, ⟨x₀, hx₀, hx₀_ne⟩, hφ_ode⟩ :=
    exists_critical_sturmLiouville_eigenmode hα0 hα1 hL₀ hk
  let g : ℝ → ℝ := fun ξ ↦ |φ (ξ / L₀)|
  have hg_cont : ContinuousOn g (Icc 0 L₀) :=
    (hφ_cont.comp (continuous_id.div_const L₀).continuousOn
      fun ξ (hξ : ξ ∈ Icc (0 : ℝ) L₀) ↦ ⟨div_nonneg hξ.1 hL₀.le, (div_le_one hL₀).mpr hξ.2⟩).abs
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.bddAbove_image hg_cont.norm
  have hg_memLp : MemLp g 2 (volume.restrict (Ioo 0 L₀)) :=
    MemLp.of_bound ((hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) Mg
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
          exact hMg (mem_image_of_mem _ (Ioo_subset_Icc_self hξ)))
  refine ⟨lam, |φ x₀|, hg_memLp.toLp g, hlam, abs_pos.mpr hx₀_ne, fun y hsol t ht ↦ ?_⟩
  exact supercritical_lower_bound_of_ge_eigenmode hα1 hL₀ hk hγ hφ_cont hφ0 hφ1 hx₀ hφ_ode
    hg_cont (by simp [g, hφ0]) (by simp [g, div_self hL₀.ne', hφ1]) hg_memLp.coeFn_toLp
    (fun _ _ ↦ le_rfl) hsol ht

/-- Asymptotic incompatibility of a polynomial lower bound `c₀ (1 + k t)^{-τ}` (`c₀ > 0, τ > 0`)
with a stretched-exponential upper bound `M exp(-Ctilde t^σ)` (`Ctilde > 0, σ > 0`). -/
private theorem not_eventually_le_exp_of_poly_lower {k c₀ τ M Ctilde σ : ℝ}
    (hk : 0 < k) (hc₀ : 0 < c₀) (hτ : 0 < τ) (hCtilde : 0 < Ctilde) (hσ : 0 < σ) :
    ¬ ∀ᶠ t in atTop, c₀ * (1 + k * t) ^ (-τ) ≤ M * Real.exp (-Ctilde * t ^ σ) := by
  intro hev
  have hbase_tend : Tendsto (fun t : ℝ ↦ t ^ τ * Real.exp (-Ctilde * t ^ σ)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (τ / σ) Ctilde hCtilde).comp
      (tendsto_rpow_atTop hσ)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_apply]
    rw [← rpow_mul ht, mul_div_cancel₀ _ hσ.ne']
  have h1 : Tendsto (fun t : ℝ ↦ ((1 + k) * t) ^ τ * Real.exp (-Ctilde * t ^ σ)) atTop (𝓝 0) := by
    have hrew : (fun t : ℝ ↦ ((1 + k) * t) ^ τ * Real.exp (-Ctilde * t ^ σ)) =ᶠ[atTop]
        fun t : ℝ ↦ (1 + k) ^ τ * (t ^ τ * Real.exp (-Ctilde * t ^ σ)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [mul_rpow (by positivity) ht]; ring
    refine Tendsto.congr' hrew.symm ?_
    simpa using hbase_tend.const_mul ((1 + k) ^ τ)
  have hprod_tend : Tendsto (fun t : ℝ ↦ (1 + k * t) ^ τ * Real.exp (-Ctilde * t ^ σ))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hbase : 1 + k * t ≤ (1 + k) * t := by nlinarith
      exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow (by positivity) hbase hτ.le) (Real.exp_pos _).le
  have hratio_tend : Tendsto (fun t : ℝ ↦
      (M / c₀) * ((1 + k * t) ^ τ * Real.exp (-Ctilde * t ^ σ))) atTop (𝓝 0) := by
    simpa using hprod_tend.const_mul (M / c₀)
  have hge_one : ∀ᶠ t in atTop, (1 : ℝ) ≤
      (M / c₀) * ((1 + k * t) ^ τ * Real.exp (-Ctilde * t ^ σ)) := by
    filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with t ht ht0
    have h1kt : 0 < 1 + k * t := by nlinarith
    have hpow_pos : 0 < (1 + k * t) ^ τ := rpow_pos_of_pos h1kt τ
    have hpow_neg : (1 + k * t) ^ (-τ) = ((1 + k * t) ^ τ)⁻¹ := rpow_neg h1kt.le τ
    rw [hpow_neg] at ht
    have h1 : c₀ ≤ M * Real.exp (-Ctilde * t ^ σ) * (1 + k * t) ^ τ :=
      (mul_inv_le_iff₀ hpow_pos).mp ht
    have h2 : 1 ≤ (M * Real.exp (-Ctilde * t ^ σ) * (1 + k * t) ^ τ) / c₀ :=
      (one_le_div hc₀).mpr h1
    convert h2 using 1; ring
  have hev_lt : ∀ᶠ t in atTop,
      (M / c₀) * ((1 + k * t) ^ τ * Real.exp (-Ctilde * t ^ σ)) < 1 :=
    hratio_tend.eventually (eventually_lt_nhds zero_lt_one)
  obtain ⟨t, ht1, ht2⟩ := (hge_one.and hev_lt).exists
  linarith

/-- **Failure of subexponential `L∞` stability at the critical exponent `γ = 1 / (2 - α)`**
(`Theorem \ref{cor2}` (iii) Case 1 for `α = 0` and `Theorem \ref{t1.2}` (2) for `0 < α < 1`):
for `0 ≤ α < 1`, `0 < L₀`, and `0 < k`, system `\eqref{e1}` is NOT subexponentially stable
(and hence NOT exponentially stable) at `γ = 1 / (2 - α)`. -/
theorem degenerate_not_subexponential_stable_crit {α L₀ k : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) :
    ¬ IsSubexponentiallyStable α L₀ k (1 / (2 - α)) := by
  rintro ⟨C, hC, Ctilde, hCtilde, t₀, ht₀, σ, hσ, hbound⟩
  obtain ⟨lam, φ, hlam, hφ_cont, hφ0, hφ1, ⟨x₀, hx₀, hx₀_ne⟩, hφ_ode⟩ :=
    exists_critical_sturmLiouville_eigenmode hα0 hα1 hL₀ hk
  let g : ℝ → ℝ := fun ξ ↦ φ (ξ / L₀)
  have hg_cont : ContinuousOn g (Icc 0 L₀) :=
    hφ_cont.comp (continuous_id.div_const L₀).continuousOn
      fun ξ (hξ : ξ ∈ Icc (0 : ℝ) L₀) ↦ ⟨div_nonneg hξ.1 hL₀.le, (div_le_one hL₀).mpr hξ.2⟩
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.bddAbove_image hg_cont.norm
  have hg_memLp : MemLp g 2 (volume.restrict (Ioo 0 L₀)) :=
    MemLp.of_bound ((hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) Mg
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
          exact hMg (mem_image_of_mem _ (Ioo_subset_Icc_self hξ)))
  let y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀)) := hg_memLp.toLp g
  have hsol := isSystemSolution_criticalEigenmode hα0 hα1 hL₀ hk hlam hφ_cont hφ0 hφ1
    ⟨x₀, hx₀, hx₀_ne⟩ hφ_ode hg_memLp.coeFn_toLp
  refine not_eventually_le_exp_of_poly_lower (M := C * ‖y₀‖) hk (abs_pos.mpr hx₀_ne)
    (div_pos hlam hk) hCtilde hσ.1 ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have h1 : |φ x₀| * (1 + k * t) ^ (-lam / k) ≤
      spatialSupNorm (movingBoundary L₀ k (1 / (2 - α)))
        (criticalEigenmodeSolution α L₀ k lam φ) t :=
    spatialSupNorm_criticalEigenmode_ge hL₀ hk hφ_cont hx₀ ht_pos.le
  have h2 : spatialSupNorm (movingBoundary L₀ k (1 / (2 - α)))
      (criticalEigenmodeSolution α L₀ k lam φ) t ≤ (C * ‖y₀‖) * Real.exp (-Ctilde * t ^ σ) :=
    hbound y₀ _ hsol t ht
  rw [neg_div] at h1
  exact h1.trans h2

/-- **Failure of exponential `L∞` stability at `γ = 1 / (2 - α)`** (`0 ≤ α < 1`). -/
theorem degenerate_not_exponential_stable_crit {α L₀ k : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) :
    ¬ IsExponentiallyStable α L₀ k (1 / (2 - α)) :=
  fun h ↦ degenerate_not_subexponential_stable_crit hα0 hα1 hL₀ hk h.toIsSubexponentiallyStable

/-- **Failure of subexponential `L∞` stability in the supercritical regime `γ > 1 / (2 - α)`**
(`Theorem \ref{cor2}` (iii) Case 2 for `α = 0` and `Theorem \ref{t1.2}` (3) for `0 < α < 1`):
for `0 ≤ α < 1`, `0 < L₀`, `0 < k`, and `γ > 1 / (2 - α)`, system `\eqref{e1}` is NOT
subexponentially stable. -/
theorem degenerate_not_subexponential_stable_gt_crit {α L₀ k γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 1 / (2 - α) < γ) :
    ¬ IsSubexponentiallyStable α L₀ k γ := by
  rintro ⟨C, hC, Ctilde, hCtilde, t₀, ht₀, σ, hσ, hbound⟩
  have hγ_pos : 0 < γ := lt_trans (div_pos zero_lt_one (by linarith)) hγ
  obtain ⟨lam, φ, hlam, hφ_cont, hφ0, hφ1, ⟨x₀, hx₀, hx₀_ne⟩, hφ_ode⟩ :=
    exists_critical_sturmLiouville_eigenmode hα0 hα1 hL₀ hk
  obtain ⟨g, y₀, y, hg_cont, hg0, hgL, hy₀_ae, hdom, hsol⟩ :=
    exists_systemSolution_ge_abs_eigenmode hα0 hα1 hL₀ hk hγ_pos hlam hφ_cont hφ0 hφ1 hφ_ode
  refine not_eventually_le_exp_of_poly_lower (M := C * ‖y₀‖) hk (abs_pos.mpr hx₀_ne)
    (div_pos hlam hk) hCtilde hσ.1 ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have h1 := supercritical_lower_bound_of_ge_eigenmode hα1 hL₀ hk hγ.le hφ_cont hφ0 hφ1 hx₀
    hφ_ode hg_cont hg0 hgL hy₀_ae hdom hsol ht_pos
  have h2 := hbound y₀ y hsol t ht
  rw [neg_div] at h1
  exact h1.trans h2

/-- **Failure of exponential `L∞` stability in the supercritical regime `γ > 1 / (2 - α)`**. -/
theorem degenerate_not_exponential_stable_gt_crit {α L₀ k γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 1 / (2 - α) < γ) :
    ¬ IsExponentiallyStable α L₀ k γ :=
  fun h ↦ degenerate_not_subexponential_stable_gt_crit hα0 hα1 hL₀ hk hγ
    h.toIsSubexponentiallyStable

end Papers.arxiv_2511_05783
