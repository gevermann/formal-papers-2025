module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalmali Bandyopadhyay, F. Ayça Çetinkaya,
   Tom Cuchta, "Prüfer Transformation and Spectral Analysis for a Sturm--Liouville-Type Equation",
   arXiv:2508.12369, https://arxiv.org/abs/2508.12369. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12369.PruferSystem

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Self-Adjoint Reduction and Prüfer Phase Eigenvalue Criterion

This module formalizes in Lean with standard axioms the change-of-variables self-adjoint reduction
(equations `(3.3)`–`(3.6)`), the Prüfer phase eigenvalue criterion (Theorem 3.6), and the
existence, uniqueness, and strict ordering of the `n`-th Dirichlet eigenvalue from
`arXiv:2508.12369v2`.

## Main declarations

- `integratingFactor`, `hasDerivWithinAt_integratingFactor`, `continuousOn_integratingFactor`,
  `quasiDerivWithin_mul_integratingFactor`, `tildeCoeff`,
  `tildeCoeff_eq_mul_integratingFactor_inv_sq`, `continuousOn_tildeCoeff`, `tildeCoeff_pos`,
  `tildeCoeff_div_eq`, `isQuasiSLEigenSolOn_iff_tilde_selfAdjoint_Icc`,
  `isQuasiSLDirichletEigenvalue_iff_tilde_selfAdjoint` (all in `Papers.arxiv_2508_12369`).
- `IsQuasiSLDirichletEigenvalue`, `dirichletPhaseFromZero`, `dirichletPhaseFromZero_neg_on_Ioc`,
  `dirichletPhaseFromZero_ne_nat_mul_pi`, `dirichletAmpFromInit`,
  `isDirichletEigenpair_of_dirichletPhaseFromZero`,
  `isQuasiSLDirichletEigenvalue_iff_linearPruferPhase`,
  `isQuasiSLDirichletEigenvalue_iff_linearPruferPhase_int`, `thm_phasefunction_counterexample`.
- `dirichletPhaseFromZero_strictAnti_lam`, `continuous_dirichletPhaseFromZero_eval`,
  `exists_dirichletPhaseFromZero_gt_neg_pi`, `tendsto_dirichletPhaseFromZero_atTop`,
  `nthDirichletEigenvalue`, `dirichletPhaseFromZero_nthDirichletEigenvalue`,
  `isQuasiSLDirichletEigenvalue_nthDirichletEigenvalue`,
  `isQuasiSLDirichletEigenvalue_iff_exists_nthDirichletEigenvalue`,
  `nthDirichletEigenvalue_strictMono`, `nthDirichletEigenvalue_eq_tilde_selfAdjoint`.

## Source correspondence

- Source paper: `arXiv:2508.12369v2` (`PruferCTSarXiv.tex`),
  Section 3.2 equations `(3.3)`–`(3.6)` and Section 3.3 equations
  `(3.9)`–`(3.10)`, Theorem 3.6.

## Formalization notes

- In Section 3.3, Theorem 3.6 (`\label{thm:phasefunction}`, lines 807, 838–850) sets `θ(a; λ) = 0`
  in the linear phase ODE `(3.9)` and claims `λ` is a Dirichlet eigenvalue iff `θ(b; λ) = n π` for
  some `n ∈ ℕ` (`n > 0`), arguing that `y ↦ -y` flips negative `n` to positive `n`. However,
  negating `y` shifts `θ(a; λ)` from `0` to `π`, and `θ'(x)|_{θ = m π} = -1 / p(x) < 0` forces
  `θ(x; λ) < 0` on `(a, b]` for all `λ ∈ ℝ`, so `θ(b; λ) = n π` is impossible for every `n : ℕ`
  (`dirichletPhaseFromZero_ne_nat_mul_pi`, `thm_phasefunction_counterexample`); the exact condition
  is `θ(b; λ) = -k π` for some `k ≥ 1`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Real Set Topology

namespace Papers.arxiv_2508_12369

/-! ### 1. Integrating Factor and Self-Adjoint Reduction (Eqs. (3.3)–(3.6)) -/

/-- Integrating factor `E(x) = exp(∫ t in a..x, s(t))` on `[a, b]`. -/
noncomputable def integratingFactor (s : ℝ → ℝ) (a x : ℝ) : ℝ :=
  Real.exp (∫ t in a..x, s t)
theorem integratingFactor_def (s : ℝ → ℝ) (a : ℝ) :
    integratingFactor s a = fun x ↦ Real.exp (∫ t in a..x, s t) := by rfl
@[simp, grind =] theorem integratingFactor_apply (s : ℝ → ℝ) (a x : ℝ) :
    integratingFactor s a x = Real.exp (∫ t in a..x, s t) := by rfl
theorem integratingFactor_self (s : ℝ → ℝ) (a : ℝ) :
    integratingFactor s a a = 1 := by simp
theorem integratingFactor_pos (s : ℝ → ℝ) (a x : ℝ) :
    0 < integratingFactor s a x := Real.exp_pos _
theorem integratingFactor_ne_zero (s : ℝ → ℝ) (a x : ℝ) :
    integratingFactor s a x ≠ 0 := (integratingFactor_pos s a x).ne'

/-- Within-interval derivative of `integratingFactor s a` on `[a, b]`. -/
theorem hasDerivWithinAt_integratingFactor {s : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hs : ContinuousOn s (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (integratingFactor s a) (s x * integratingFactor s a x) (Icc a b) x := by
  let g : ℝ → ℝ := fun t ↦ s (projIcc a b hab t)
  have hg_cont : Continuous g :=
    hs.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun t ↦ (projIcc a b hab t).2
  have hprim : HasDerivAt (fun r ↦ ∫ t in a..r, g t) (s x) x := by
    simpa only [g, projIcc_of_mem hab hx] using
      (hg_cont.integral_hasStrictDerivAt a x).hasDerivAt
  have hEq : ∀ r ∈ Icc a b, integratingFactor s a r = Real.exp (∫ t in a..r, g t) := fun r hr ↦
    congrArg Real.exp (intervalIntegral.integral_congr fun t ht ↦ by
      simp only [g, projIcc_of_mem hab (uIcc_subset_Icc (left_mem_Icc.mpr hab) hr ht)])
  have hderiv_eq : Real.exp (∫ t in a..x, g t) * s x = s x * integratingFactor s a x := by
    rw [← hEq x hx]; ring
  exact ((hprim.exp).congr_deriv hderiv_eq).hasDerivWithinAt.congr hEq (hEq x hx)

/-- Continuity of `integratingFactor s a` on `[a, b]`. -/
theorem continuousOn_integratingFactor {s : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hs : ContinuousOn s (Icc a b)) : ContinuousOn (integratingFactor s a) (Icc a b) :=
  fun _x hx ↦ (hasDerivWithinAt_integratingFactor hab hs hx).continuousWithinAt

/-- Quasi-derivative transformation identity under `v(x) = integratingFactor s a x * y(x)`. -/
theorem quasiDerivWithin_mul_integratingFactor {s y : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) (hy : DifferentiableOn ℝ y (Icc a b)) (hx : x ∈ Icc a b) :
    let v : ℝ → ℝ := fun t ↦ integratingFactor s a t * y t
    y x = (integratingFactor s a x)⁻¹ * v x ∧
      quasiDerivWithin s y (Icc a b) x =
        (integratingFactor s a x)⁻¹ * derivWithin v (Icc a b) x := by
  intro v
  have hE_ne := integratingFactor_ne_zero s a x
  have hU := uniqueDiffOn_Icc hab
  have hv_d : HasDerivWithinAt v (integratingFactor s a x * quasiDerivWithin s y (Icc a b) x)
      (Icc a b) x := by
    refine ((hasDerivWithinAt_integratingFactor hab.le hs hx).mul
      (hy x hx).hasDerivWithinAt).congr_deriv ?_
    rw [quasiDerivWithin_apply, (hy x hx).hasDerivWithinAt.derivWithin (hU x hx)]; ring
  refine ⟨by dsimp only [v]; field_simp [hE_ne], ?_⟩
  rw [hv_d.derivWithin (hU x hx)]; field_simp [hE_ne]

/-- Exponentially rescaled coefficient `f̃(x) = f(x) exp(-2 ∫_a^x s(t) dt)`. -/
noncomputable def tildeCoeff (s f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  f x * Real.exp (-2 * ∫ t in a..x, s t)
theorem tildeCoeff_def (s f : ℝ → ℝ) (a : ℝ) :
    tildeCoeff s f a = fun x ↦ f x * Real.exp (-2 * ∫ t in a..x, s t) := by rfl
@[simp, grind =] theorem tildeCoeff_apply (s f : ℝ → ℝ) (a x : ℝ) :
    tildeCoeff s f a x = f x * Real.exp (-2 * ∫ t in a..x, s t) := by rfl
theorem tildeCoeff_eq_mul_integratingFactor_inv_sq (s f : ℝ → ℝ) (a x : ℝ) :
    tildeCoeff s f a x = f x * (integratingFactor s a x)⁻¹ ^ 2 := by
  rw [tildeCoeff_apply, integratingFactor_apply, ← Real.exp_neg, sq, ← Real.exp_add]; congr 2; ring
theorem continuousOn_tildeCoeff {s f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hs : ContinuousOn s (Icc a b)) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (tildeCoeff s f a) (Icc a b) :=
  (hf.mul (((continuousOn_integratingFactor hab hs).inv₀
    fun x _ ↦ integratingFactor_ne_zero s a x).pow 2)).congr
    fun x _ ↦ tildeCoeff_eq_mul_integratingFactor_inv_sq s f a x
theorem tildeCoeff_pos {s f : ℝ → ℝ} {a x : ℝ} (hf : 0 < f x) :
    0 < tildeCoeff s f a x := mul_pos hf (Real.exp_pos _)
theorem tildeCoeff_div_eq (s q ω : ℝ → ℝ) (a x : ℝ) :
    tildeCoeff s q a x / tildeCoeff s ω a x = q x / ω x :=
  mul_div_mul_right (q x) (ω x) (Real.exp_ne_zero _)

/-- Self-adjoint reduction on `[a, b]`: under `v(x) = exp(∫_a^x s(t) dt) y(x)`,
the linear quasi-derivative eigenvalue equation is equivalent to the self-adjoint equation
`-(p̃ v')' + Q v = λ ω̃ v` with coefficients `tildeCoeff s {p,q,ω} a`. -/
theorem isQuasiSLEigenSolOn_iff_tilde_selfAdjoint_Icc {p s q ω : ℝ → ℝ} {lam : ℝ} {y : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (hs : ContinuousOn s (Icc a b)) :
    IsQuasiSLEigenSolOn p s q ω lam y (Icc a b) ↔
      IsQuasiSLEigenSolOn (tildeCoeff s p a) 0 (tildeCoeff s q a) (tildeCoeff s ω a) lam
        (fun x ↦ integratingFactor s a x * y x) (Icc a b) := by
  let v : ℝ → ℝ := fun x ↦ integratingFactor s a x * y x
  have hE_d : ∀ x ∈ Icc a b,
      HasDerivWithinAt (integratingFactor s a) (s x * integratingFactor s a x) (Icc a b) x :=
    fun x hx ↦ hasDerivWithinAt_integratingFactor hab.le hs hx
  have hEinv_d : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t ↦ (integratingFactor s a t)⁻¹)
      (-s x * (integratingFactor s a x)⁻¹) (Icc a b) x := fun x hx ↦
    ((hE_d x hx).inv (integratingFactor_ne_zero s a x)).congr_deriv
      (by field_simp [integratingFactor_ne_zero s a x])
  have hqd_rel : ∀ {z : ℝ → ℝ}, DifferentiableOn ℝ z (Icc a b) → ∀ t ∈ Icc a b,
      derivWithin (fun x ↦ integratingFactor s a x * z x) (Icc a b) t =
        integratingFactor s a t * quasiDerivWithin s z (Icc a b) t := fun hz t ht ↦ by
    rw [(quasiDerivWithin_mul_integratingFactor hab hs hz ht).2]
    field_simp [integratingFactor_ne_zero s a t]
  simp only [isQuasiSLEigenSolOn_iff, isLinearQuasiSLSolOn_iff]
  constructor
  · rintro ⟨hy_diff, hy_sol⟩
    have hqd_v : ∀ t ∈ Icc a b, tildeCoeff s p a t * quasiDerivWithin 0 v (Icc a b) t =
        (integratingFactor s a t)⁻¹ * (p t * quasiDerivWithin s y (Icc a b) t) := fun t ht ↦ by
      simp only [quasiDerivWithin_apply, Pi.zero_apply, zero_mul, add_zero,
        tildeCoeff_eq_mul_integratingFactor_inv_sq]
      dsimp only [v]; rw [hqd_rel hy_diff t ht, quasiDerivWithin_apply]
      field_simp [integratingFactor_ne_zero s a t]
    refine ⟨DifferentiableOn.mul (fun x hx ↦ (hE_d x hx).differentiableWithinAt) hy_diff,
      fun x hx ↦ (((hEinv_d x hx).mul (hy_sol x hx)).congr hqd_v (hqd_v x hx)).congr_deriv ?_⟩
    simp only [Pi.zero_apply, zero_mul, zero_add, tildeCoeff_eq_mul_integratingFactor_inv_sq]
    field_simp [integratingFactor_ne_zero s a x]; ring
  · rintro ⟨hv_diff, hv_sol⟩
    have hy_diff : DifferentiableOn ℝ y (Icc a b) := by
      rw [show y = fun t ↦ (integratingFactor s a t)⁻¹ * v t by ext t; simp [v]]
      exact DifferentiableOn.mul (fun x hx ↦ (hEinv_d x hx).differentiableWithinAt) hv_diff
    have hqd_y : ∀ t ∈ Icc a b, p t * quasiDerivWithin s y (Icc a b) t =
        integratingFactor s a t * (tildeCoeff s p a t * quasiDerivWithin 0 v (Icc a b) t) :=
      fun t ht ↦ by
        simp only [quasiDerivWithin_apply, Pi.zero_apply, zero_mul, add_zero,
          tildeCoeff_eq_mul_integratingFactor_inv_sq]
        dsimp only [v]; rw [hqd_rel hy_diff t ht, quasiDerivWithin_apply]
        field_simp [integratingFactor_ne_zero s a t]
    refine ⟨hy_diff, fun x hx ↦
      (((hE_d x hx).mul (hv_sol x hx)).congr hqd_y (hqd_y x hx)).congr_deriv ?_⟩
    simp only [Pi.zero_apply, zero_mul, zero_add, quasiDerivWithin_apply,
      tildeCoeff_eq_mul_integratingFactor_inv_sq]
    rw [hqd_rel hy_diff x hx, quasiDerivWithin_apply]
    field_simp [integratingFactor_ne_zero s a x]; ring

/-! ### 2. Prüfer Phase Eigenvalue Criterion (Theorem 3.6) -/

/-- `lam : ℝ` is a Dirichlet eigenvalue of the linear quasi-derivative Sturm--Liouville
problem on `[a, b]` if there exists a nontrivial solution `y` with `y(a) = y(b) = 0`. -/
def IsQuasiSLDirichletEigenvalue (p s q ω : ℝ → ℝ) (a b lam : ℝ) : Prop :=
  ∃ y : ℝ → ℝ, IsQuasiSLEigenSolOn p s q ω lam y (Icc a b) ∧
    (∃ x₀ ∈ Icc a b, y x₀ ≠ 0) ∧ y a = 0 ∧ y b = 0
theorem isQuasiSLDirichletEigenvalue_def (p s q ω : ℝ → ℝ) (a b lam : ℝ) :
    IsQuasiSLDirichletEigenvalue p s q ω a b lam =
      (∃ y : ℝ → ℝ, IsQuasiSLEigenSolOn p s q ω lam y (Icc a b) ∧
        (∃ x₀ ∈ Icc a b, y x₀ ≠ 0) ∧ y a = 0 ∧ y b = 0) := by rfl
@[simp, grind =] theorem isQuasiSLDirichletEigenvalue_iff {p s q ω : ℝ → ℝ} {a b lam : ℝ} :
    IsQuasiSLDirichletEigenvalue p s q ω a b lam ↔
      ∃ y : ℝ → ℝ, IsQuasiSLEigenSolOn p s q ω lam y (Icc a b) ∧
        (∃ x₀ ∈ Icc a b, y x₀ ≠ 0) ∧ y a = 0 ∧ y b = 0 := by rfl

/-- Dirichlet eigenvalue equivalence between the quasi-derivative problem and the
transformed self-adjoint problem with coefficients `tildeCoeff s {p,q,ω} a`. -/
theorem isQuasiSLDirichletEigenvalue_iff_tilde_selfAdjoint {p s q ω : ℝ → ℝ} {a b lam : ℝ}
    (hab : a < b) (hs : ContinuousOn s (Icc a b)) :
    IsQuasiSLDirichletEigenvalue p s q ω a b lam ↔
      IsQuasiSLDirichletEigenvalue (tildeCoeff s p a) 0 (tildeCoeff s q a) (tildeCoeff s ω a)
        a b lam := by
  constructor
  · rintro ⟨y, hsol, ⟨x₀, hx₀, hy₀⟩, hya, hyb⟩
    exact ⟨fun x ↦ integratingFactor s a x * y x,
      (isQuasiSLEigenSolOn_iff_tilde_selfAdjoint_Icc hab hs).mp hsol,
      ⟨x₀, hx₀, mul_ne_zero (integratingFactor_ne_zero s a x₀) hy₀⟩, by simp [hya], by simp [hyb]⟩
  · rintro ⟨v, hsol, ⟨x₀, hx₀, hv₀⟩, hva, hvb⟩
    let y : ℝ → ℝ := fun x ↦ (integratingFactor s a x)⁻¹ * v x
    have hv_eq : (fun x ↦ integratingFactor s a x * y x) = v := by ext x; simp [y]
    exact ⟨y, (isQuasiSLEigenSolOn_iff_tilde_selfAdjoint_Icc hab hs).mpr (hv_eq ▸ hsol),
      ⟨x₀, hx₀, mul_ne_zero (inv_ne_zero (integratingFactor_ne_zero s a x₀)) hv₀⟩,
      by simp [y, hva], by simp [y, hvb]⟩

private lemma linearPruferPhase_lipConst_Icc {p s Q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hQ : ContinuousOn Q (Icc a b)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc a b, ∀ θ₁ θ₂ : ℝ,
      |linearPruferPhaseRHS p s Q x θ₁ - linearPruferPhaseRHS p s Q x θ₂| ≤ K * |θ₁ - θ₂| := by
  let L : ℝ → ℝ := fun x ↦ 1 / p x + 2 * |s x| + |Q x|
  have hL_cont : ContinuousOn L (Icc a b) :=
    ((continuousOn_const.div hp fun x hx ↦ (hp_pos x hx).ne').add
      (continuousOn_const.mul hs.abs)).add hQ.abs
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hL_cont
  refine ⟨L xmax, ?_, fun x hx θ₁ θ₂ ↦ (abs_linearPruferPhaseRHS_sub_le (hp_pos x hx) θ₁ θ₂).trans
    (mul_le_mul_of_nonneg_right (hxmax hx) (abs_nonneg _))⟩
  have hpos := hp_pos xmax hxmax_mem
  dsimp only [L]; positivity

private lemma linearPruferPhase_lt_int_mul_pi {p s Q θ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hθ_c : ContinuousOn θ (Icc a b))
    (hθ_d : ∀ x ∈ Icc a b, HasDerivWithinAt θ (linearPruferPhaseRHS p s Q x (θ x)) (Icc a b) x)
    (m : ℤ) (hinit : θ a ≤ m * Real.pi) :
    ∀ x ∈ Ioc a b, θ x < m * Real.pi := by
  obtain ⟨K, hK, hlip⟩ := linearPruferPhase_lipConst_Icc hab.le hp hp_pos hs hQ
  have hcomp := ODE.ode_comparison_lt_of_le_of_strict hK continuousOn_const hθ_c.neg
    (fun x _ ↦ hasDerivAt_const x (-((m : ℝ) * Real.pi)))
    (fun x hx ↦ ((hθ_d x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).neg)
    (F := fun x ψ ↦ -linearPruferPhaseRHS p s Q x (-ψ))
    (fun x hx y₁ y₂ ↦ by
      have h1 := hlip x (Ioo_subset_Icc_self hx) (-y₁) (-y₂)
      rw [abs_sub_comm (-y₁) (-y₂), neg_sub_neg] at h1
      rw [abs_sub_comm (-linearPruferPhaseRHS p s Q x (-y₁))
        (-linearPruferPhaseRHS p s Q x (-y₂)), neg_sub_neg]
      exact h1)
    (fun x hx ↦ by
      have hcos_sq : Real.cos ((m : ℝ) * Real.pi) ^ 2 = 1 := by
        rw [Real.cos_int_mul_pi, ← zpow_natCast, ← zpow_mul,
          show m * ((2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * m from mul_comm _ _,
          zpow_mul, zpow_natCast]
        norm_num
      simp only [neg_neg, linearPruferPhaseRHS_apply, Real.sin_int_mul_pi, hcos_sq]
      linarith [one_div_pos.mpr (hp_pos x (Ioo_subset_Icc_self hx))])
    (fun _ _ ↦ by simp) (neg_le_neg hinit)
  exact fun x hx ↦ neg_lt_neg_iff.mp (hcomp x hx)

/-- Canonical solution `θ(x; lam)` on `[a, b]` of the linear Prüfer phase IVP
`θ'(x) = linearPruferPhaseRHS p s (q - lam * ω) x (θ(x))` with initial condition `θ(a) = 0`. -/
noncomputable def dirichletPhaseFromZero (p s q ω : ℝ → ℝ) (lam a b : ℝ) : ℝ → ℝ := by
  classical
  exact if h : a ≤ b ∧ ContinuousOn p (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < p x) ∧
      ContinuousOn s (Icc a b) ∧ ContinuousOn q (Icc a b) ∧ ContinuousOn ω (Icc a b) then
    Classical.choose (existsUnique_linearPruferPhase_Icc (q := fun t ↦ q t - lam * ω t)
      h.2.1 h.2.2.1 h.2.2.2.1 (h.2.2.2.2.1.sub (continuousOn_const.mul h.2.2.2.2.2))
      (left_mem_Icc.mpr h.1) 0)
  else 0

private lemma dirichletPhaseFromZero_spec {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (lam : ℝ) :
    let θ := dirichletPhaseFromZero p s q ω lam a b
    ContinuousOn θ (Icc a b) ∧ θ a = 0 ∧
      (∀ x ∈ Icc a b,
        HasDerivWithinAt θ (linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x (θ x))
          (Icc a b) x) ∧
      ∀ θ₂ : ℝ → ℝ, θ₂ a = 0 →
        (∀ x ∈ Icc a b,
          HasDerivWithinAt θ₂ (linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x (θ₂ x))
            (Icc a b) x) →
        EqOn θ₂ θ (Icc a b) := by
  classical
  have h : a ≤ b ∧ ContinuousOn p (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < p x) ∧
      ContinuousOn s (Icc a b) ∧ ContinuousOn q (Icc a b) ∧ ContinuousOn ω (Icc a b) :=
    ⟨hab, hp, hp_pos, hs, hq, hω⟩
  dsimp only [dirichletPhaseFromZero]
  rw [dite_eq_left h]
  exact Classical.choose_spec (existsUnique_linearPruferPhase_Icc (q := fun t ↦ q t - lam * ω t)
    h.2.1 h.2.2.1 h.2.2.2.1 (h.2.2.2.2.1.sub (continuousOn_const.mul h.2.2.2.2.2))
    (left_mem_Icc.mpr h.1) 0)

/-- Initial condition `dirichletPhaseFromZero p s q ω lam a b a = 0`. -/
theorem dirichletPhaseFromZero_init {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (lam : ℝ) :
    dirichletPhaseFromZero p s q ω lam a b a = 0 :=
  (dirichletPhaseFromZero_spec hab hp hp_pos hs hq hω lam).2.1

/-- Continuity of `dirichletPhaseFromZero p s q ω lam a b` on `[a, b]`. -/
theorem dirichletPhaseFromZero_continuousOn {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (lam : ℝ) :
    ContinuousOn (dirichletPhaseFromZero p s q ω lam a b) (Icc a b) :=
  (dirichletPhaseFromZero_spec hab hp hp_pos hs hq hω lam).1

/-- Within-interval derivative of `dirichletPhaseFromZero p s q ω lam a b` on `[a, b]`. -/
theorem dirichletPhaseFromZero_hasDerivWithinAt {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (lam : ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (dirichletPhaseFromZero p s q ω lam a b)
      (linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x
        (dirichletPhaseFromZero p s q ω lam a b x)) (Icc a b) x :=
  (dirichletPhaseFromZero_spec hab hp hp_pos hs hq hω lam).2.2.1 x hx

/-- Uniqueness characterization of `dirichletPhaseFromZero p s q ω lam a b` on `[a, b]`. -/
theorem eqOn_dirichletPhaseFromZero {p s q ω θ₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (lam : ℝ) (hθ₂a : θ₂ a = 0)
    (hθ₂d : ∀ x ∈ Icc a b,
      HasDerivWithinAt θ₂ (linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x (θ₂ x))
        (Icc a b) x) :
    EqOn θ₂ (dirichletPhaseFromZero p s q ω lam a b) (Icc a b) :=
  (dirichletPhaseFromZero_spec hab hp hp_pos hs hq hω lam).2.2.2 θ₂ hθ₂a hθ₂d

/-- Strict negativity of `dirichletPhaseFromZero p s q ω lam a b` on `(a, b]`. -/
theorem dirichletPhaseFromZero_neg_on_Ioc {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (lam : ℝ) :
    ∀ x ∈ Ioc a b, dirichletPhaseFromZero p s q ω lam a b x < 0 := by
  have h := linearPruferPhase_lt_int_mul_pi hab hp hp_pos hs
    (hq.sub (continuousOn_const.mul hω))
    (dirichletPhaseFromZero_continuousOn hab.le hp hp_pos hs hq hω lam)
    (fun x hx ↦ dirichletPhaseFromZero_hasDerivWithinAt hab.le hp hp_pos hs hq hω lam hx) 0
    (by simp [dirichletPhaseFromZero_init hab.le hp hp_pos hs hq hω lam])
  simpa using h

/-- For every `n : ℕ`, `dirichletPhaseFromZero p s q ω lam a b b ≠ n * π`. -/
theorem dirichletPhaseFromZero_ne_nat_mul_pi {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (lam : ℝ) (n : ℕ) :
    dirichletPhaseFromZero p s q ω lam a b b ≠ (n : ℝ) * Real.pi := by
  have hneg := dirichletPhaseFromZero_neg_on_Ioc hab hp hp_pos hs hq hω lam b ⟨hab, le_rfl⟩
  linarith [mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le]

/-- Explicit decoupled amplitude solution `r(x; λ)` with initial value `r(a; λ) = r₀`. -/
noncomputable def dirichletAmpFromInit (p s q ω : ℝ → ℝ) (lam a b r₀ x : ℝ) : ℝ :=
  r₀ * Real.exp (∫ t in a..x, linearPruferAmpFactor p s (fun u ↦ q u - lam * ω u)
    (dirichletPhaseFromZero p s q ω lam a b) t)
theorem dirichletAmpFromInit_def (p s q ω : ℝ → ℝ) (lam a b r₀ : ℝ) :
    dirichletAmpFromInit p s q ω lam a b r₀ = fun x ↦ r₀ * Real.exp (∫ t in a..x,
      linearPruferAmpFactor p s (fun u ↦ q u - lam * ω u)
        (dirichletPhaseFromZero p s q ω lam a b) t) := by rfl
@[simp, grind =] theorem dirichletAmpFromInit_apply (p s q ω : ℝ → ℝ) (lam a b r₀ x : ℝ) :
    dirichletAmpFromInit p s q ω lam a b r₀ x = r₀ * Real.exp (∫ t in a..x,
      linearPruferAmpFactor p s (fun u ↦ q u - lam * ω u)
        (dirichletPhaseFromZero p s q ω lam a b) t) := by rfl
theorem dirichletAmpFromInit_init (p s q ω : ℝ → ℝ) (lam a b r₀ : ℝ) :
    dirichletAmpFromInit p s q ω lam a b r₀ a = r₀ := by simp
theorem dirichletAmpFromInit_pos {p s q ω : ℝ → ℝ} {lam a b r₀ : ℝ} (hr₀ : 0 < r₀) (x : ℝ) :
    0 < dirichletAmpFromInit p s q ω lam a b r₀ x := mul_pos hr₀ (Real.exp_pos _)
theorem dirichletAmpFromInit_hasDerivWithinAt {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (lam r₀ : ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (dirichletAmpFromInit p s q ω lam a b r₀)
      (linearPruferAmpRHS p s (fun t ↦ q t - lam * ω t) x
        (dirichletAmpFromInit p s q ω lam a b r₀ x) (dirichletPhaseFromZero p s q ω lam a b x))
      (Icc a b) x :=
  (existsUnique_linearPruferAmp_Icc hp hp_pos hs (hq.sub (continuousOn_const.mul hω))
    (dirichletPhaseFromZero_continuousOn hab hp hp_pos hs hq hω lam)
    (left_mem_Icc.mpr hab) r₀).2.1 x hx
theorem eqOn_dirichletAmpFromInit {p s q ω r₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (lam r₀ : ℝ) (hr₂a : r₂ a = r₀) (hr₂d : ∀ x ∈ Icc a b, HasDerivWithinAt r₂
      (linearPruferAmpRHS p s (fun t ↦ q t - lam * ω t) x (r₂ x)
        (dirichletPhaseFromZero p s q ω lam a b x)) (Icc a b) x) :
    EqOn r₂ (dirichletAmpFromInit p s q ω lam a b r₀) (Icc a b) :=
  (existsUnique_linearPruferAmp_Icc hp hp_pos hs (hq.sub (continuousOn_const.mul hω))
    (dirichletPhaseFromZero_continuousOn hab hp hp_pos hs hq hω lam)
    (left_mem_Icc.mpr hab) r₀).2.2.2 r₂ hr₂a hr₂d

/-- Explicit Prüfer eigenfunction formula: whenever
`dirichletPhaseFromZero p s q ω lam a b b = -k * π` (`k ≥ 1`) and `r₀ > 0`,
`y(x) = r(x; λ) sin(θ(x; λ))` is a nontrivial Dirichlet eigenfunction on `[a, b]`. -/
theorem isDirichletEigenpair_of_dirichletPhaseFromZero {p s q ω : ℝ → ℝ} {a b lam r₀ : ℝ}
    {k : ℕ} (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hk : 1 ≤ k)
    (hkb : dirichletPhaseFromZero p s q ω lam a b b = -(k : ℝ) * Real.pi) (hr₀ : 0 < r₀) :
    let y : ℝ → ℝ := fun x ↦
      dirichletAmpFromInit p s q ω lam a b r₀ x *
        Real.sin (dirichletPhaseFromZero p s q ω lam a b x)
    IsQuasiSLEigenSolOn p s q ω lam y (Icc a b) ∧ y a = 0 ∧ y b = 0 ∧
      ∃ x₀ ∈ Icc a b, y x₀ ≠ 0 := by
  intro y
  let θ := dirichletPhaseFromZero p s q ω lam a b
  have hpr : IsLinearPruferSystemSolOn p s (fun t ↦ q t - lam * ω t)
      (dirichletAmpFromInit p s q ω lam a b r₀) θ (Icc a b) :=
    isLinearPruferSystemSolOn_iff.mpr fun x hx ↦
      ⟨dirichletAmpFromInit_hasDerivWithinAt hab.le hp hp_pos hs hq hω lam r₀ hx,
       dirichletPhaseFromZero_hasDerivWithinAt hab.le hp hp_pos hs hq hω lam hx⟩
  obtain ⟨_, hsol⟩ := isLinearQuasiSLSolOn_of_isLinearPruferSystemSolOn
    (uniqueDiffOn_Icc hab) (fun x hx ↦ (hp_pos x hx).ne') hpr
  have hya : y a = 0 := by simp [y, dirichletPhaseFromZero_init hab.le hp hp_pos hs hq hω lam]
  have hyb : y b = 0 := by
    dsimp only [y]; rw [hkb, neg_mul, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, mul_zero]
  have hlo : θ b ≤ -Real.pi / 2 := by
    change dirichletPhaseFromZero p s q ω lam a b b ≤ -Real.pi / 2
    rw [hkb]; have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; nlinarith [Real.pi_pos]
  obtain ⟨x₀, hx₀, hθx₀⟩ := intermediate_value_Icc' hab.le
    (dirichletPhaseFromZero_continuousOn hab.le hp hp_pos hs hq hω lam)
    ⟨hlo, by rw [dirichletPhaseFromZero_init hab.le hp hp_pos hs hq hω lam]; linarith [Real.pi_pos]⟩
  refine ⟨isQuasiSLEigenSolOn_iff.mpr hsol, hya, hyb, x₀, hx₀, ?_⟩
  dsimp only [y, θ]
  rw [hθx₀, neg_div, Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one, neg_ne_zero]
  exact (dirichletAmpFromInit_pos hr₀ x₀).ne'

/-- **Eigenvalue criterion via the linear Prüfer phase function**: `lam` is a Dirichlet eigenvalue
of `-(p(y' + s y))' + s p(y' + s y) + q y = λ ω y` on `[a, b]` iff
`dirichletPhaseFromZero p s q ω lam a b b` equals `-k * π` for some positive integer `k ≥ 1`. -/
theorem isQuasiSLDirichletEigenvalue_iff_linearPruferPhase {p s q ω : ℝ → ℝ} {a b lam : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) :
    IsQuasiSLDirichletEigenvalue p s q ω a b lam ↔
      ∃ k : ℕ, 1 ≤ k ∧ dirichletPhaseFromZero p s q ω lam a b b = -(k : ℝ) * Real.pi := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  let Q : ℝ → ℝ := fun x ↦ q x - lam * ω x
  have hQ : ContinuousOn Q (Icc a b) := hq.sub (continuousOn_const.mul hω)
  constructor
  · rintro ⟨y, hsol, hnt, hya, hyb⟩
    rw [isQuasiSLEigenSolOn_iff] at hsol
    have hamp_pos := pruferAmplitudeSq_pos_of_isLinearQuasiSLSolOn hab hp hp_pos hs hQ hsol hnt a
      ha_mem
    rw [pruferAmplitudeSq_apply, hya, zero_pow two_ne_zero, zero_add] at hamp_pos
    set ua : ℝ := p a * quasiDerivWithin s y (Icc a b) a
    have hua_ne : ua ≠ 0 := sq_pos_iff.mp hamp_pos
    have hsqrt : Real.sqrt (pruferAmplitudeSq p s y (Icc a b) a) = |ua| := by
      rw [pruferAmplitudeSq_apply, hya, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    have hex_int : ∃ n : ℤ, dirichletPhaseFromZero p s q ω lam a b b = n * Real.pi := by
      rcases lt_or_gt_of_ne hua_ne with hua_neg | hua_pos
      · obtain ⟨r, θ, hθa, _, _, hpr, hsub, hr_pos⟩ :=
          exists_isLinearPruferSystemSolOn_of_init hab hp hp_pos hs hQ hsol hnt (θ₀ := 0)
            (by rw [hsqrt, abs_of_neg hua_neg, Real.cos_zero]; ring)
            (by rw [Real.sin_zero, mul_zero, hya])
        rw [isLinearPruferSystemSolOn_iff] at hpr
        rw [pruferSubstitutionOn_iff] at hsub
        have heq := eqOn_dirichletPhaseFromZero hab.le hp hp_pos hs hq hω lam hθa
          (fun x hx ↦ (hpr x hx).2)
        obtain ⟨n, hn⟩ := (eq_zero_iff_exists_int_mul_pi_of_prufer_pos
          (hsub b hb_mem).2 (hr_pos b hb_mem)).mp hyb
        exact ⟨n, by rw [← heq hb_mem, hn]⟩
      · obtain ⟨r, θ₁, hθ₁a, _, _, hpr, hsub, hr_pos⟩ :=
          exists_isLinearPruferSystemSolOn_of_init hab hp hp_pos hs hQ hsol hnt (θ₀ := Real.pi)
            (by rw [hsqrt, abs_of_pos hua_pos, Real.cos_pi]; ring)
            (by rw [Real.sin_pi, mul_zero, hya])
        rw [isLinearPruferSystemSolOn_iff] at hpr
        rw [pruferSubstitutionOn_iff] at hsub
        let θ : ℝ → ℝ := fun x ↦ θ₁ x - Real.pi
        have hθd : ∀ x ∈ Icc a b,
            HasDerivWithinAt θ (linearPruferPhaseRHS p s Q x (θ x)) (Icc a b) x := fun x hx ↦ by
          refine ((hpr x hx).2.sub_const Real.pi).congr_deriv ?_
          simp only [linearPruferPhaseRHS_apply, Real.sin_sub_pi, Real.cos_sub_pi, θ]; ring
        have heq := eqOn_dirichletPhaseFromZero hab.le hp hp_pos hs hq hω lam
          (by simp [θ, hθ₁a]) hθd
        obtain ⟨m, hm⟩ := (eq_zero_iff_exists_int_mul_pi_of_prufer_pos
          (hsub b hb_mem).2 (hr_pos b hb_mem)).mp hyb
        refine ⟨m - 1, ?_⟩
        rw [← heq hb_mem]; dsimp only [θ]; rw [hm, Int.cast_sub, Int.cast_one]; ring
    obtain ⟨n, hn⟩ := hex_int
    have hb_neg := dirichletPhaseFromZero_neg_on_Ioc hab hp hp_pos hs hq hω lam b ⟨hab, le_rfl⟩
    rw [hn] at hb_neg
    have hn_neg : n < 0 := Int.cast_lt_zero.mp (neg_of_mul_neg_left hb_neg Real.pi_pos.le)
    refine ⟨(-n).toNat, by omega, ?_⟩
    rw [hn]
    have hcast : (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hcast]; ring
  · rintro ⟨k, hk1, hkb⟩
    let θ := dirichletPhaseFromZero p s q ω lam a b
    let g : ℝ → ℝ := fun x ↦ -(1 / p x + Q x) * Real.sin (θ x) * Real.cos (θ x) +
      s x * (Real.cos (θ x) ^ 2 - Real.sin (θ x) ^ 2)
    have hθ_c : ContinuousOn θ (Icc a b) :=
      dirichletPhaseFromZero_continuousOn hab.le hp hp_pos hs hq hω lam
    have hg_c : ContinuousOn g (Icc a b) :=
      (((continuousOn_const.div hp fun x hx ↦ (hp_pos x hx).ne').add hQ).neg.mul
        (Real.continuous_sin.comp_continuousOn hθ_c)).mul
        (Real.continuous_cos.comp_continuousOn hθ_c) |>.add
        (hs.mul ((Real.continuous_cos.comp_continuousOn hθ_c).pow 2 |>.sub
          ((Real.continuous_sin.comp_continuousOn hθ_c).pow 2)))
    let r : ℝ → ℝ := integratingFactor g a
    have hpr : IsLinearPruferSystemSolOn p s Q r θ (Icc a b) := by
      rw [isLinearPruferSystemSolOn_iff]
      exact fun x hx ↦ ⟨(hasDerivWithinAt_integratingFactor hab.le hg_c hx).congr_deriv (by
          rw [linearPruferAmpRHS_apply]; dsimp only [g]; ring),
        dirichletPhaseFromZero_hasDerivWithinAt hab.le hp hp_pos hs hq hω lam hx⟩
    obtain ⟨_, hsol⟩ := isLinearQuasiSLSolOn_of_isLinearPruferSystemSolOn
      (uniqueDiffOn_Icc hab) (fun x hx ↦ (hp_pos x hx).ne') hpr
    let y : ℝ → ℝ := fun x ↦ r x * Real.sin (θ x)
    have hya : y a = 0 := by
      simp [y, θ, dirichletPhaseFromZero_init hab.le hp hp_pos hs hq hω lam]
    have hyb : y b = 0 := by
      have hk_sin : Real.sin (θ b) = 0 := by
        change Real.sin (dirichletPhaseFromZero p s q ω lam a b b) = 0
        rw [hkb, neg_mul, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
      simp [y, hk_sin]
    have hlo_half : θ b ≤ -Real.pi / 2 := by
      change dirichletPhaseFromZero p s q ω lam a b b ≤ -Real.pi / 2
      rw [hkb]
      have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      nlinarith [Real.pi_pos]
    have hhi_half : -Real.pi / 2 ≤ θ a := by
      rw [show θ a = 0 from dirichletPhaseFromZero_init hab.le hp hp_pos hs hq hω lam]
      linarith [Real.pi_pos]
    obtain ⟨x₀, hx₀, hθx₀⟩ := intermediate_value_Icc' hab.le hθ_c ⟨hlo_half, hhi_half⟩
    refine ⟨y, ?_, ⟨x₀, hx₀, ?_⟩, hya, hyb⟩
    · rw [isQuasiSLEigenSolOn_iff]; exact hsol
    · dsimp only [y]
      rw [hθx₀, neg_div, Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one, neg_ne_zero]
      exact integratingFactor_ne_zero g a x₀

/-- Integer-multiple formulation of the linear Prüfer phase eigenvalue criterion
(`dirichletPhaseFromZero ... b = n * π` for `n : ℤ`). -/
theorem isQuasiSLDirichletEigenvalue_iff_linearPruferPhase_int {p s q ω : ℝ → ℝ} {a b lam : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) :
    IsQuasiSLDirichletEigenvalue p s q ω a b lam ↔
      ∃ n : ℤ, dirichletPhaseFromZero p s q ω lam a b b = n * Real.pi := by
  rw [isQuasiSLDirichletEigenvalue_iff_linearPruferPhase hab hp hp_pos hs hq hω]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨-(k : ℤ), by simpa using hk⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  have hb_neg := dirichletPhaseFromZero_neg_on_Ioc hab hp hp_pos hs hq hω lam b ⟨hab, le_rfl⟩
  rw [hn] at hb_neg
  have hn_neg : n < 0 := Int.cast_lt_zero.mp (neg_of_mul_neg_left hb_neg Real.pi_pos.le)
  refine ⟨(-n).toNat, by omega, ?_⟩
  rw [hn]
  have hcast : (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcast]; ring

/-- Counterexample refuting the non-negative integer terminal-phase condition `θ(b; λ) = n π`
(`n ∈ ℕ`) under initial phase `θ(a; λ) = 0`:
for all parameters, `dirichletPhaseFromZero p s q ω lam a b b ≠ n * π` for every `n : ℕ`, while both
the self-adjoint problem `p = 1, s = 0, q = 0, ω = 1, λ = 1` and the non-self-adjoint problem
`p = 1, s = 1, q = 0, ω = 1, λ = 2` on `[0, π]` admit Dirichlet eigenfunction `y(x) = sin x`
with `dirichletPhaseFromZero ... π = -1 * π`. -/
theorem thm_phasefunction_counterexample :
    (∀ (p s q ω : ℝ → ℝ) (a b lam : ℝ), a < b → ContinuousOn p (Icc a b) →
      (∀ x ∈ Icc a b, 0 < p x) → ContinuousOn s (Icc a b) → ContinuousOn q (Icc a b) →
      ContinuousOn ω (Icc a b) → ∀ n : ℕ,
      dirichletPhaseFromZero p s q ω lam a b b ≠ (n : ℝ) * Real.pi) ∧
    (let p : ℝ → ℝ := fun _ ↦ 1
     let s₀ : ℝ → ℝ := fun _ ↦ 0
     let s₁ : ℝ → ℝ := fun _ ↦ 1
     let q : ℝ → ℝ := fun _ ↦ 0
     let ω : ℝ → ℝ := fun _ ↦ 1
     IsQuasiSLDirichletEigenvalue p s₀ q ω 0 Real.pi 1 ∧
       dirichletPhaseFromZero p s₀ q ω 1 0 Real.pi Real.pi = -((1 : ℕ) : ℝ) * Real.pi ∧
       (∀ n : ℕ, dirichletPhaseFromZero p s₀ q ω 1 0 Real.pi Real.pi ≠ (n : ℝ) * Real.pi) ∧
     IsQuasiSLDirichletEigenvalue p s₁ q ω 0 Real.pi 2 ∧
       dirichletPhaseFromZero p s₁ q ω 2 0 Real.pi Real.pi = -((1 : ℕ) : ℝ) * Real.pi ∧
       (∀ n : ℕ, dirichletPhaseFromZero p s₁ q ω 2 0 Real.pi Real.pi ≠ (n : ℝ) * Real.pi)) := by
  refine ⟨fun p s q ω a b lam hab hp hp_pos hs hq hω n ↦
    dirichletPhaseFromZero_ne_nat_mul_pi hab hp hp_pos hs hq hω lam n, ?_⟩
  intro p s₀ s₁ q ω
  have hU := uniqueDiffOn_Icc Real.pi_pos
  have hb_mem : Real.pi ∈ Icc 0 Real.pi := right_mem_Icc.mpr Real.pi_pos.le
  have hnt : ∃ x₀ ∈ Icc 0 Real.pi, Real.sin x₀ ≠ 0 :=
    ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩
  have hsol₀ : IsQuasiSLEigenSolOn p s₀ q ω 1 Real.sin (Icc 0 Real.pi) := by
    have h1 : ∀ t ∈ Icc 0 Real.pi, p t * quasiDerivWithin s₀ Real.sin (Icc 0 Real.pi) t =
        Real.cos t := fun t ht ↦ by
      rw [quasiDerivWithin_apply, (Real.hasDerivAt_sin t).hasDerivWithinAt.derivWithin (hU t ht)]
      simp [p, s₀]
    exact isQuasiSLEigenSolOn_iff.mpr <| isLinearQuasiSLSolOn_iff.mpr
      ⟨Real.differentiable_sin.differentiableOn, fun x hx ↦
        ((Real.hasDerivAt_cos x).hasDerivWithinAt.congr h1 (h1 x hx)).congr_deriv
          (by simp [s₀, q, ω])⟩
  have hphase₀ : dirichletPhaseFromZero p s₀ q ω 1 0 Real.pi Real.pi =
      -((1 : ℕ) : ℝ) * Real.pi := by
    have heq := eqOn_dirichletPhaseFromZero (p := p) (s := s₀) (q := q) (ω := ω)
      (θ₂ := fun x ↦ -x) Real.pi_pos.le continuousOn_const (fun _ _ ↦ zero_lt_one)
      continuousOn_const continuousOn_const continuousOn_const 1 neg_zero fun x _ ↦
        (hasDerivAt_neg x).hasDerivWithinAt.congr_deriv (by
          simp only [linearPruferPhaseRHS_apply, p, s₀, q, ω]
          linear_combination Real.sin_sq_add_cos_sq (-x))
    simpa using (heq hb_mem).symm
  have hsol₁ : IsQuasiSLEigenSolOn p s₁ q ω 2 Real.sin (Icc 0 Real.pi) := by
    rw [isQuasiSLEigenSolOn_iff, show (fun t : ℝ ↦ q t - 2 * ω t) = fun _ ↦ -2 by ext; simp [q, ω]]
    exact linear_quasi_sl_prufer_benchmark_Icc.1
  have hqd0 : p 0 * quasiDerivWithin s₁ Real.sin (Icc 0 Real.pi) 0 = 1 := by
    rw [quasiDerivWithin_apply, (Real.hasDerivAt_sin 0).hasDerivWithinAt.derivWithin
      (hU 0 (left_mem_Icc.mpr Real.pi_pos.le))]; simp [p, s₁]
  have hamp0 : pruferAmplitudeSq p s₁ Real.sin (Icc 0 Real.pi) 0 = 1 := by
    rw [pruferAmplitudeSq_apply, hqd0, Real.sin_zero]; norm_num
  obtain ⟨_, θz, hθz0, _, hθz_cd, hprz, hsubz, hrz_pos⟩ :=
    exists_isLinearPruferSystemSolOn_of_init Real.pi_pos (hp := continuousOn_const)
      (fun _ _ ↦ zero_lt_one) (hs := continuousOn_const) (hq := continuousOn_const)
      (isQuasiSLEigenSolOn_iff.mp hsol₁) hnt (θ₀ := Real.pi)
      (by rw [hamp0, hqd0]; norm_num) (by rw [hamp0]; simp)
  rw [isLinearPruferSystemSolOn_iff] at hprz; rw [pruferSubstitutionOn_iff] at hsubz
  have hθz_lt : θz Real.pi < Real.pi := by
    simpa using linearPruferPhase_lt_int_mul_pi Real.pi_pos continuousOn_const
      (fun _ _ ↦ zero_lt_one) continuousOn_const continuousOn_const hθz_cd.continuousOn
      (fun x hx ↦ (hprz x hx).2) 1 (by simp [hθz0]) Real.pi ⟨Real.pi_pos, le_rfl⟩
  have hθz_nonneg : 0 ≤ θz Real.pi := by
    by_contra hlt; push Not at hlt
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' Real.pi_pos.le hθz_cd.continuousOn
      ⟨hlt.le, by linarith [Real.pi_pos, hθz0]⟩
    rcases eq_or_lt_of_le hc.1 with rfl | hc0; · linarith [Real.pi_pos]
    rcases eq_or_lt_of_le hc.2 with rfl | hcb; · linarith
    have hsin := (hsubz c (Ioo_subset_Icc_self ⟨hc0, hcb⟩)).2
    rw [hcz, Real.sin_zero, mul_zero] at hsin; linarith [Real.sin_pos_of_pos_of_lt_pi hc0 hcb]
  obtain ⟨k, hk⟩ := (eq_zero_iff_exists_int_mul_pi_of_prufer_pos
    (hsubz Real.pi hb_mem).2 (hrz_pos Real.pi hb_mem)).mp Real.sin_pi
  have hk0 : k = 0 := by
    have : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by nlinarith [Real.pi_pos])
    have : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos])
    omega
  have hphase₁ : dirichletPhaseFromZero p s₁ q ω 2 0 Real.pi Real.pi =
      -((1 : ℕ) : ℝ) * Real.pi := by
    have heq := eqOn_dirichletPhaseFromZero (p := p) (s := s₁) (q := q) (ω := ω)
      (θ₂ := fun x ↦ θz x - Real.pi) Real.pi_pos.le continuousOn_const (fun _ _ ↦ zero_lt_one)
      continuousOn_const continuousOn_const continuousOn_const 2 (by simp [hθz0]) fun x hx ↦
        ((hprz x hx).2.sub_const Real.pi).congr_deriv (by
          simp only [linearPruferPhaseRHS_apply, Real.sin_sub_pi, Real.cos_sub_pi, p, s₁, q, ω]
          ring)
    simpa [hk, hk0] using (heq hb_mem).symm
  have hne : ∀ (s : ℝ → ℝ), ContinuousOn s (Icc 0 Real.pi) → ∀ (lam : ℝ) (n : ℕ),
      dirichletPhaseFromZero p s q ω lam 0 Real.pi Real.pi ≠ (n : ℝ) * Real.pi :=
    fun s hs lam n ↦ dirichletPhaseFromZero_ne_nat_mul_pi (p := p) (s := s) (q := q) (ω := ω)
      Real.pi_pos continuousOn_const (fun _ _ ↦ zero_lt_one) hs continuousOn_const
      continuousOn_const lam n
  exact ⟨⟨Real.sin, hsol₀, hnt, Real.sin_zero, Real.sin_pi⟩, hphase₀, hne s₀ continuousOn_const 1,
    ⟨Real.sin, hsol₁, hnt, Real.sin_zero, Real.sin_pi⟩, hphase₁, hne s₁ continuousOn_const 2⟩

/-! ### 3. Monotonicity, Asymptotics, and Existence of the `n`-th Dirichlet Eigenvalue -/

/-- Strict anti-monotonicity of `dirichletPhaseFromZero p s q ω lam a b b` in `lam` when `ω > 0`. -/
theorem dirichletPhaseFromZero_strictAnti_lam {p s q ω : ℝ → ℝ} {a b lam μ : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) (hlam : lam < μ) :
    dirichletPhaseFromZero p s q ω μ a b b < dirichletPhaseFromZero p s q ω lam a b b := by
  let θ₁ := dirichletPhaseFromZero p s q ω μ a b
  let θ₂ := dirichletPhaseFromZero p s q ω lam a b
  let F₂ : ℝ → ℝ → ℝ := linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t)
  have hθ₁_c := dirichletPhaseFromZero_continuousOn hab.le hp hp_pos hs hq hω μ
  have hθ₂_c := dirichletPhaseFromZero_continuousOn hab.le hp hp_pos hs hq hω lam
  have hθ₁_d : ∀ x ∈ Ioo a b, HasDerivAt θ₁ (linearPruferPhaseRHS p s (fun t ↦ q t - μ * ω t) x
      (θ₁ x)) x := fun x hx ↦
    (dirichletPhaseFromZero_hasDerivWithinAt hab.le hp hp_pos hs hq hω μ
      (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hθ₂_d : ∀ x ∈ Ioo a b, HasDerivAt θ₂ (F₂ x (θ₂ x)) x := fun x hx ↦
    (dirichletPhaseFromZero_hasDerivWithinAt hab.le hp hp_pos hs hq hω lam
      (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  obtain ⟨K, hK, hlip⟩ := linearPruferPhase_lipConst_Icc (Q := fun t ↦ q t - lam * ω t)
    hab.le hp hp_pos hs (hq.sub (continuousOn_const.mul hω))
  have h₁_le : ∀ x ∈ Ioo a b,
      linearPruferPhaseRHS p s (fun t ↦ q t - μ * ω t) x (θ₁ x) ≤ F₂ x (θ₁ x) := fun x hx ↦ by
    simp only [F₂, linearPruferPhaseRHS_apply]
    have hnn : 0 ≤ (μ - lam) * ω x * Real.sin (θ₁ x) ^ 2 :=
      mul_nonneg (mul_nonneg (sub_pos.mpr hlam).le (hω_pos x (Ioo_subset_Icc_self hx)).le)
        (sq_nonneg _)
    linarith
  have hle : ∀ x ∈ Icc a b, θ₁ x ≤ θ₂ x :=
    ODE.ode_comparison_le_of_le hK hθ₁_c hθ₂_c hθ₁_d hθ₂_d
      (fun x hx y₁ y₂ hy ↦ (le_abs_self _).trans <| by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hy)] using
          hlip x (Ioo_subset_Icc_self hx) y₁ y₂)
      h₁_le (fun _ _ ↦ le_rfl)
      (by simp [θ₁, θ₂, dirichletPhaseFromZero_init hab.le hp hp_pos hs hq hω])
  refine lt_of_le_of_ne (hle b (right_mem_Icc.mpr hab.le)) fun heq_b ↦ ?_
  let g : ℝ → ℝ := fun x ↦ (θ₂ x - θ₁ x) * Real.exp (K * (x - a))
  have hg_c : ContinuousOn g (Icc a b) :=
    (hθ₂_c.sub hθ₁_c).mul (by fun_prop : Continuous fun x ↦ Real.exp (K * (x - a))).continuousOn
  have hg_d : ∀ x ∈ Ioo a b, HasDerivAt g (((F₂ x (θ₂ x) -
      linearPruferPhaseRHS p s (fun t ↦ q t - μ * ω t) x (θ₁ x)) +
      K * (θ₂ x - θ₁ x)) * Real.exp (K * (x - a))) x := fun x hx ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ K * (t - a)) K x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul K
    exact (((hθ₂_d x hx).sub (hθ₁_d x hx)).mul hlin.exp).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have hg_d_nonneg : ∀ x ∈ Ioo a b, 0 ≤ ((F₂ x (θ₂ x) -
      linearPruferPhaseRHS p s (fun t ↦ q t - μ * ω t) x (θ₁ x)) +
      K * (θ₂ x - θ₁ x)) * Real.exp (K * (x - a)) := fun x hx ↦ by
    have hlip_x := hlip x (Ioo_subset_Icc_self hx) (θ₂ x) (θ₁ x)
    rw [abs_of_nonneg (sub_nonneg.mpr (hle x (Ioo_subset_Icc_self hx)))] at hlip_x
    have h1x := h₁_le x hx
    exact mul_nonneg (by linarith [(abs_le.mp hlip_x).1]) (Real.exp_pos _).le
  have hgb : g b = 0 := by dsimp only [g, θ₁, θ₂]; rw [heq_b, sub_self, zero_mul]
  have heq_all : ∀ x ∈ Icc a b, θ₁ x = θ₂ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · exact heq_b
    · have hg_le : g x ≤ g b := ODE.ode_comparison_le_of_le (a := x) (b := b)
        (φ₁ := fun _ ↦ g x) (φ₂ := g)
        (φ₁' := fun _ ↦ 0)
        (φ₂' := fun t ↦ ((F₂ t (θ₂ t) -
          linearPruferPhaseRHS p s (fun u ↦ q u - μ * ω u) t (θ₁ t)) +
          K * (θ₂ t - θ₁ t)) * Real.exp (K * (t - a)))
        (F := fun _ _ ↦ 0) le_rfl
        continuousOn_const (hg_c.mono (Icc_subset_Icc_left hx.1))
        (fun t _ ↦ hasDerivAt_const t (g x))
        (fun t ht ↦ hg_d t ⟨hx.1.trans_lt ht.1, ht.2⟩)
        (fun _ _ _ _ _ ↦ by simp)
        (fun _ _ ↦ le_rfl)
        (fun t ht ↦ hg_d_nonneg t ⟨hx.1.trans_lt ht.1, ht.2⟩)
        le_rfl b (right_mem_Icc.mpr hxb.le)
      rw [hgb] at hg_le
      have hg_nn : 0 ≤ g x := mul_nonneg (sub_nonneg.mpr (hle x hx)) (Real.exp_pos _).le
      have hg0 : g x = 0 := le_antisymm hg_le hg_nn
      linarith [(mul_eq_zero.mp hg0).resolve_right (Real.exp_pos _).ne']
  have hsin_zero : ∀ x ∈ Ioo a b, Real.sin (θ₂ x) = 0 := fun x hx ↦ by
    have hd1 : HasDerivAt θ₁ (F₂ x (θ₂ x)) x :=
      ((hθ₂_d x hx).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (Icc_mem_nhds hx.1 hx.2) fun t ht ↦ heq_all t ht)).congr_deriv rfl
    have hderiv_eq := hd1.unique (hθ₁_d x hx)
    rw [heq_all x (Ioo_subset_Icc_self hx)] at hderiv_eq
    simp only [F₂, linearPruferPhaseRHS_apply] at hderiv_eq
    have hmul : (μ - lam) * ω x * Real.sin (θ₂ x) ^ 2 = 0 := by linarith
    have hpos : 0 < (μ - lam) * ω x :=
      mul_pos (sub_pos.mpr hlam) (hω_pos x (Ioo_subset_Icc_self hx))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hpos.ne')
  let c : ℝ := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
  have hsin_d := (Real.hasDerivAt_sin (θ₂ c)).comp c (hθ₂_d c hc)
  have hsin_d0 : HasDerivAt (fun x ↦ Real.sin (θ₂ x)) 0 c :=
    (hasDerivAt_const c (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hc.1 hc.2) fun x hx ↦ hsin_zero x hx)
  have hprod0 : Real.cos (θ₂ c) * F₂ c (θ₂ c) = 0 := hsin_d.unique hsin_d0
  have hsc := hsin_zero c hc
  have hcos_ne : Real.cos (θ₂ c) ≠ 0 := fun hc0 ↦ by
    have hsq := Real.sin_sq_add_cos_sq (θ₂ c); rw [hsc, hc0] at hsq; norm_num at hsq
  have hF_ne : F₂ c (θ₂ c) ≠ 0 := by
    simp only [F₂, linearPruferPhaseRHS_apply, hsc]; norm_num
    exact ⟨hcos_ne, (hp_pos c (Ioo_subset_Icc_self hc)).ne'⟩
  exact mul_ne_zero hcos_ne hF_ne hprod0

/-- Continuity of `lam ↦ dirichletPhaseFromZero p s q ω lam a b b` on `ℝ`. -/
theorem continuous_dirichletPhaseFromZero_eval {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) :
    Continuous fun lam ↦ dirichletPhaseFromZero p s q ω lam a b b := by
  rw [continuous_iff_continuousAt]
  intro lam₀
  obtain ⟨K, hK, hlip⟩ := linearPruferPhase_lipConst_Icc (Q := fun t ↦ q t - lam₀ * ω t)
    hab.le hp hp_pos hs (hq.sub (continuousOn_const.mul hω))
  obtain ⟨xmax, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hω.abs
  let Mω : ℝ := |ω xmax|
  let θ₀ := dirichletPhaseFromZero p s q ω lam₀ a b
  have hbound : ∀ lam : ℝ,
      |dirichletPhaseFromZero p s q ω lam a b b - θ₀ b| ≤
        gronwallBound 0 K (Mω * |lam - lam₀|) |b - a| := fun lam ↦ by
    let θ := dirichletPhaseFromZero p s q ω lam a b
    simpa only [Real.norm_eq_abs] using TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun x ↦ θ x - θ₀ x)
      (f' := fun x ↦ linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x (θ x) -
        linearPruferPhaseRHS p s (fun t ↦ q t - lam₀ * ω t) x (θ₀ x))
      (δ := 0) (K := K) (ε := Mω * |lam - lam₀|) (left_mem_Icc.mpr hab.le)
      ((dirichletPhaseFromZero_continuousOn hab.le hp hp_pos hs hq hω lam).sub
        (dirichletPhaseFromZero_continuousOn hab.le hp hp_pos hs hq hω lam₀))
      (fun x hx ↦ ((dirichletPhaseFromZero_hasDerivWithinAt hab.le hp hp_pos hs hq hω lam
        (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).sub
        ((dirichletPhaseFromZero_hasDerivWithinAt hab.le hp hp_pos hs hq hω lam₀
          (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)))
      (by simp [θ, θ₀, dirichletPhaseFromZero_init hab.le hp hp_pos hs hq hω])
      (fun x hx ↦ by
        have hxI := Ioo_subset_Icc_self hx
        have hdiff : linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x (θ x) -
            linearPruferPhaseRHS p s (fun t ↦ q t - lam₀ * ω t) x (θ₀ x) =
            (linearPruferPhaseRHS p s (fun t ↦ q t - lam₀ * ω t) x (θ x) -
              linearPruferPhaseRHS p s (fun t ↦ q t - lam₀ * ω t) x (θ₀ x)) +
            (lam₀ - lam) * ω x * Real.sin (θ x) ^ 2 := by
          simp only [linearPruferPhaseRHS_apply]; ring
        rw [Real.norm_eq_abs, hdiff]
        refine (abs_add_le _ _).trans (add_le_add (hlip x hxI (θ x) (θ₀ x)) ?_)
        rw [abs_mul, abs_mul, abs_sub_comm lam₀ lam]
        have hsin1 : |Real.sin (θ x) ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _
        calc |lam - lam₀| * |ω x| * |Real.sin (θ x) ^ 2|
            ≤ |lam - lam₀| * Mω * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hxmax hxI) (abs_nonneg _)) hsin1
                (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = Mω * |lam - lam₀| := by ring)
      b (right_mem_Icc.mpr hab.le)
  have htend0 : Tendsto (fun lam : ℝ ↦ gronwallBound 0 K (Mω * |lam - lam₀|) |b - a|)
      (𝓝 lam₀) (𝓝 0) := by
    have hε : Tendsto (fun lam : ℝ ↦ Mω * |lam - lam₀|) (𝓝 lam₀) (𝓝 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := Mω)).mul
        ((continuous_id.sub (continuous_const (y := lam₀))).abs.tendsto lam₀)
    have hgr : Continuous fun ε : ℝ ↦ gronwallBound 0 K ε |b - a| :=
      gronwallBound_continuous_ε 0 K |b - a|
    have hcomp : (fun lam : ℝ ↦ gronwallBound 0 K (Mω * |lam - lam₀|) |b - a|) =
        (fun ε : ℝ ↦ gronwallBound 0 K ε |b - a|) ∘ (fun lam : ℝ ↦ Mω * |lam - lam₀|) := rfl
    rw [hcomp]
    simpa [gronwallBound_ε0_δ0] using (hgr.tendsto 0).comp hε
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
      (fun _ ↦ norm_nonneg _) fun lam ↦ by simpa [Real.norm_eq_abs] using hbound lam)

/-- For sufficiently negative `lam`, `dirichletPhaseFromZero p s q ω lam a b b > -π`. -/
theorem exists_dirichletPhaseFromZero_gt_neg_pi {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) :
    ∃ lam : ℝ, -Real.pi < dirichletPhaseFromZero p s q ω lam a b b := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  obtain ⟨xL, hxL_mem, hxL⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha_mem⟩
    (((continuousOn_const.div hp fun x hx ↦ (hp_pos x hx).ne').add
      (continuousOn_const.mul hs.abs)).add hq.abs)
  obtain ⟨xω, hxω_mem, hxω⟩ := isCompact_Icc.exists_isMinOn ⟨a, ha_mem⟩ hω
  set M₀ : ℝ := 1 / p xL + 2 * |s xL| + |q xL| + 1
  have hM₀ : 0 < M₀ := by have := hp_pos xL hxL_mem; dsimp only [M₀]; positivity
  set Ωmin : ℝ := ω xω
  have hΩmin : 0 < Ωmin := hω_pos xω hxω_mem
  set δ : ℝ := min ((b - a) / 2) ((Real.pi / 2) / M₀)
  have hδ : 0 < δ := lt_min (by linarith) (div_pos (half_pos Real.pi_pos) hM₀)
  have hδ_lt : a + δ < b := by have : δ ≤ (b - a) / 2 := min_le_left _ _; linarith
  set lam : ℝ := -(2 * M₀ / Ωmin + 1)
  let θ := dirichletPhaseFromZero p s q ω lam a b
  have hθ_c := dirichletPhaseFromZero_continuousOn hab.le hp hp_pos hs hq hω lam
  have hθ_d : ∀ x ∈ Icc a b,
      HasDerivWithinAt θ (linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x (θ x))
        (Icc a b) x :=
    fun x hx ↦ dirichletPhaseFromZero_hasDerivWithinAt hab.le hp hp_pos hs hq hω lam hx
  have hF_lower : ∀ x ∈ Icc a b, ∀ φ : ℝ,
      -M₀ + (-lam) * Ωmin * Real.sin φ ^ 2 ≤
        linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x φ := fun x hx φ ↦ by
    have h0 : -M₀ ≤ linearPruferPhaseRHS p s q x φ := by
      have hmax : 1 / p x + 2 * |s x| + |q x| ≤ 1 / p xL + 2 * |s xL| + |q xL| := hxL hx
      have hpt_pos : 0 < p x := hp_pos x hx
      have hcos_le : Real.cos φ ^ 2 / p x ≤ 1 / p x :=
        div_le_div_of_nonneg_right (Real.cos_sq_le_one φ) hpt_pos.le
      have hsc_abs : |2 * s x * Real.sin φ * Real.cos φ| ≤ 2 * |s x| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |s x| * |Real.sin φ| * |Real.cos φ|
            ≤ 2 * |s x| * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) (by positivity))
                (Real.abs_cos_le_one φ) (abs_nonneg _) (by positivity)
          _ = 2 * |s x| := by ring
      have hq_abs : |q x * Real.sin φ ^ 2| ≤ |q x| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin φ))]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.sin_sq_le_one φ)
      simp only [linearPruferPhaseRHS_apply]
      dsimp only [M₀]; linarith [(abs_le.mp hsc_abs).2, (abs_le.mp hq_abs).1]
    have hω_term : (-lam) * Ωmin * Real.sin φ ^ 2 ≤ (-lam) * ω x * Real.sin φ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hxω hx) (by dsimp only [lam]; rw [neg_neg]; positivity))
        (sq_nonneg _)
    simp only [linearPruferPhaseRHS_apply] at h0 ⊢; linarith
  obtain ⟨K₂, hK₂, hlip₂⟩ := linearPruferPhase_lipConst_Icc (Q := fun t ↦ q t - lam * ω t)
    hab.le hp hp_pos hs (hq.sub (continuousOn_const.mul hω))
  have hstep1 : -3 * Real.pi / 4 ≤ θ (a + δ) := by
    have hle1 := ODE.ode_comparison_le_of_le hK₂
      (by fun_prop : Continuous fun x : ℝ ↦ -M₀ * (x - a)).continuousOn
      (hθ_c.mono (Icc_subset_Icc_right hδ_lt.le))
      (fun x _ ↦ by simpa using (((hasDerivAt_id x).sub_const a).const_mul (-M₀)))
      (fun x hx ↦ (hθ_d x ⟨hx.1.le, hx.2.le.trans hδ_lt.le⟩).hasDerivAt
        (Icc_mem_nhds hx.1 (hx.2.trans hδ_lt)))
      (fun x hx y₁ y₂ hy ↦ (le_abs_self _).trans <| by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hy)] using
          hlip₂ x ⟨hx.1.le, hx.2.le.trans hδ_lt.le⟩ y₁ y₂)
      (fun x hx ↦ by
        have hxI : x ∈ Icc a b := ⟨hx.1.le, hx.2.le.trans hδ_lt.le⟩
        have hnn : 0 ≤ (-lam) * Ωmin * Real.sin (-M₀ * (x - a)) ^ 2 := by
          dsimp only [lam]; rw [neg_neg]; positivity
        linarith [hF_lower x hxI (-M₀ * (x - a))])
      (fun _ _ ↦ le_rfl)
      (by simp [dirichletPhaseFromZero_init hab.le hp hp_pos hs hq hω lam])
      (a + δ) (right_mem_Icc.mpr (by linarith))
    have hMδ : M₀ * δ ≤ Real.pi / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hM₀.le).trans_eq
        (mul_div_cancel₀ _ hM₀.ne')
    linarith [hle1, Real.pi_pos]
  have hstep2 : -3 * Real.pi / 4 ≤ θ b :=
    ODE.ode_comparison_le_of_le hK₂ continuousOn_const
      (hθ_c.mono (Icc_subset_Icc_left (by linarith)))
      (fun x _ ↦ hasDerivAt_const x (-3 * Real.pi / 4))
      (fun x hx ↦ (hθ_d x ⟨by linarith [hx.1], hx.2.le⟩).hasDerivAt
        (Icc_mem_nhds (by linarith [hx.1]) hx.2))
      (fun x hx y₁ y₂ hy ↦ (le_abs_self _).trans <| by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hy)] using
          hlip₂ x ⟨by linarith [hx.1], hx.2.le⟩ y₁ y₂)
      (fun x hx ↦ by
        have hxI : x ∈ Icc a b := ⟨by linarith [hx.1], hx.2.le⟩
        have hsin : Real.sin (-3 * Real.pi / 4) ^ 2 = 1 / 2 := by
          rw [show (-3 * Real.pi / 4 : ℝ) = -(Real.pi / 4 + Real.pi / 2) by ring,
            Real.sin_neg, Real.sin_add_pi_div_two, neg_sq, Real.cos_pi_div_four,
            div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        have hfl := hF_lower x hxI (-3 * Real.pi / 4)
        rw [hsin] at hfl; dsimp only [lam] at hfl
        have hcancel : (2 * M₀ / Ωmin + 1) * Ωmin * (1 / 2) = M₀ + Ωmin / 2 := by
          field_simp [hΩmin.ne']
        linarith)
      (fun _ _ ↦ le_rfl) hstep1 b (right_mem_Icc.mpr hδ_lt.le)
  exact ⟨lam, by linarith [Real.pi_pos]⟩

private lemma integral_inv_one_add_mul_sin_sq_le {M δ : ℝ} (hM : 0 ≤ M) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ Real.pi / 4) :
    (∫ u in (0 : ℝ)..Real.pi, 1 / (1 + M * Real.sin u ^ 2)) ≤
      2 * δ + Real.pi / (1 + M * Real.sin δ ^ 2) := by
  have hcont : Continuous fun u : ℝ ↦ 1 / (1 + M * Real.sin u ^ 2) :=
    continuous_const.div (by fun_prop) fun u ↦ by positivity
  have hsinδ_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hint1 : (∫ u in (0 : ℝ)..δ, 1 / (1 + M * Real.sin u ^ 2)) ≤ δ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hδ0.le
      (hcont.intervalIntegrable (0 : ℝ) δ) intervalIntegrable_const fun u _ ↦
        div_le_one_of_le₀ (by linarith [mul_nonneg hM (sq_nonneg (Real.sin u))]) (by positivity)
    simpa using h
  have hint3 : (∫ u in (Real.pi - δ)..Real.pi, 1 / (1 + M * Real.sin u ^ 2)) ≤ δ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith [Real.pi_pos])
      (hcont.intervalIntegrable (Real.pi - δ) Real.pi) intervalIntegrable_const fun u _ ↦
        div_le_one_of_le₀ (by linarith [mul_nonneg hM (sq_nonneg (Real.sin u))]) (by positivity)
    simpa using h
  have hint2 : (∫ u in δ..(Real.pi - δ), 1 / (1 + M * Real.sin u ^ 2)) ≤
      Real.pi / (1 + M * Real.sin δ ^ 2) := by
    have hwδ : 0 < 1 + M * Real.sin δ ^ 2 := by
      linarith [mul_nonneg hM (sq_nonneg (Real.sin δ))]
    have hsub := intervalIntegral.integral_mono_on (μ := volume)
      (f := fun u ↦ 1 / (1 + M * Real.sin u ^ 2))
      (g := fun _ ↦ 1 / (1 + M * Real.sin δ ^ 2))
      (by linarith [Real.pi_pos])
      (hcont.intervalIntegrable δ (Real.pi - δ)) intervalIntegrable_const fun u hu ↦ by
        refine div_le_div_of_nonneg_left zero_le_one hwδ ?_
        have hsin_ge : Real.sin δ ≤ Real.sin u := by
          rcases le_total u (Real.pi / 2) with hu1 | hu1
          · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu1 hu.1
          · rw [← Real.sin_pi_sub u]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith) (by linarith) (by linarith [hu.2])
        have hsq : Real.sin δ ^ 2 ≤ Real.sin u ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_pos hsinδ_pos, abs_of_nonneg (hsinδ_pos.le.trans hsin_ge)]
            exact hsin_ge)
        linarith [mul_le_mul_of_nonneg_left hsq hM]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
    refine hsub.trans ?_
    simp only [div_eq_mul_inv, one_mul]
    exact mul_le_mul_of_nonneg_right (show Real.pi - δ - δ ≤ Real.pi by linarith)
      (inv_nonneg.mpr hwδ.le)
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (0 : ℝ) δ) (hcont.intervalIntegrable δ Real.pi)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable δ (Real.pi - δ)) (hcont.intervalIntegrable (Real.pi - δ) Real.pi)
  linarith

private lemma integral_inv_one_add_mul_sin_sq_neg_nat_mul_pi {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    (∫ u in (0 : ℝ)..(-(k : ℝ) * Real.pi), 1 / (1 + M * Real.sin u ^ 2)) =
      -(k : ℝ) * ∫ u in (0 : ℝ)..Real.pi, 1 / (1 + M * Real.sin u ^ 2) := by
  have hcont : Continuous fun u : ℝ ↦ 1 / (1 + M * Real.sin u ^ 2) :=
    continuous_const.div (by fun_prop) fun u ↦ by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (0 : ℝ) (-(k : ℝ) * Real.pi))
      (hcont.intervalIntegrable (-(k : ℝ) * Real.pi) (-((k + 1 : ℕ) : ℝ) * Real.pi))
    have hshift := intervalIntegral.integral_comp_add_right
      (fun u ↦ 1 / (1 + M * Real.sin u ^ 2)) (-((k + 1 : ℕ) : ℝ) * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [zero_add,
      show Real.pi + -((k + 1 : ℕ) : ℝ) * Real.pi = -(k : ℝ) * Real.pi by push_cast; ring] at hshift
    have hcongr : (∫ u in (0 : ℝ)..Real.pi,
        1 / (1 + M * Real.sin (u + -((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2)) =
        ∫ u in (0 : ℝ)..Real.pi, 1 / (1 + M * Real.sin u ^ 2) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        have hper : u + -((k + 1 : ℕ) : ℝ) * Real.pi = u + (-(k + 1 : ℤ) : ℤ) * Real.pi := by
          push_cast; ring
        rw [hper, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul,
          show -(k + 1 : ℤ) * ((2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) * -(k + 1 : ℤ) from mul_comm _ _,
          zpow_mul, zpow_natCast]
        norm_num
    have hsym := intervalIntegral.integral_symm (μ := volume)
      (f := fun u ↦ 1 / (1 + M * Real.sin u ^ 2))
      (-((k + 1 : ℕ) : ℝ) * Real.pi) (-(k : ℝ) * Real.pi)
    push_cast at ih hadj hshift hcongr hsym ⊢
    have hdist : -((k : ℝ) + 1) * ∫ u in (0 : ℝ)..Real.pi, 1 / (1 + M * Real.sin u ^ 2) =
        -(k : ℝ) * (∫ u in (0 : ℝ)..Real.pi, 1 / (1 + M * Real.sin u ^ 2)) -
          ∫ u in (0 : ℝ)..Real.pi, 1 / (1 + M * Real.sin u ^ 2) := by ring
    linarith

private lemma phase_rhs_le_weighted {px sx qx ωx lam Pmax Smax Qmax C₁ α M φ : ℝ}
    (hpx_pos : 0 < px) (hpx_le : px ≤ Pmax) (hs_le : |sx| ≤ Smax) (hq_le : |qx| ≤ Qmax)
    (hC₁ : C₁ = 1 / Pmax + 2 * Smax + Qmax + 1)
    (hα_pos : 0 < α) (hα1 : α ≤ 1 / (4 * Pmax)) (hα2 : α ≤ 1 / 2)
    (hM1 : 1 ≤ M) (hM_sq : (4 * Pmax * (Smax + Qmax + 1 / Pmax)) ^ 2 ≤ M)
    (hM_c1 : 2 * C₁ + 1 ≤ M) (hlam_nn : 0 ≤ lam * ωx)
    (hlam_ge : C₁ + M ^ 2 ≤ lam * ωx) :
    linearPruferPhaseRHS (fun _ ↦ px) (fun _ ↦ sx) (fun _ ↦ qx - lam * ωx) 0 φ ≤
      -α * (1 + M * Real.sin φ ^ 2) := by
  have hPmax : 0 < Pmax := hpx_pos.trans_le hpx_le
  have hSmax : 0 ≤ Smax := (abs_nonneg sx).trans hs_le
  have hQmax : 0 ≤ Qmax := (abs_nonneg qx).trans hq_le
  have hM_pos : 0 < M := by linarith
  have hsc_abs : |2 * sx * Real.sin φ * Real.cos φ| ≤ 2 * Smax * |Real.sin φ| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |sx| * |Real.sin φ| * |Real.cos φ|
        ≤ 2 * Smax * |Real.sin φ| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (by norm_num))
            (abs_nonneg _)) (Real.abs_cos_le_one φ) (abs_nonneg _) (by positivity)
      _ = 2 * Smax * |Real.sin φ| := mul_one _
  have hq_abs : |qx * Real.sin φ ^ 2| ≤ Qmax * Real.sin φ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin φ))]
    exact mul_le_mul_of_nonneg_right hq_le (sq_nonneg _)
  rcases le_or_gt (Real.sin φ ^ 2) (1 / M) with hsin_le | hsin_gt
  · have hw_le : 1 + M * Real.sin φ ^ 2 ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hsin_le hM_pos.le
      rw [mul_one_div_cancel hM_pos.ne'] at this; linarith
    have hcos_ge : 1 - 1 / M ≤ Real.cos φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
    have hcos_div : (1 - 1 / M) / Pmax ≤ Real.cos φ ^ 2 / px := by
      have hM_inv : 1 / M ≤ 1 := div_le_one_of_le₀ hM1 hM_pos.le
      exact (div_le_div_of_nonneg_right hcos_ge hPmax.le).trans
        (div_le_div_of_nonneg_left (by linarith) hpx_pos hpx_le)
    have hsin_abs_le : |Real.sin φ| ≤ 1 / Real.sqrt M := by
      have hsq : |Real.sin φ| * |Real.sin φ| ≤ (1 / Real.sqrt M) * (1 / Real.sqrt M) := by
        calc |Real.sin φ| * |Real.sin φ| = Real.sin φ ^ 2 := by rw [← sq, sq_abs]
          _ ≤ 1 / M := hsin_le
          _ = (1 / Real.sqrt M) * (1 / Real.sqrt M) := by
            rw [← sq, one_div_pow, Real.sq_sqrt hM_pos.le]
      by_contra hlt; push Not at hlt
      have hmul : (1 / Real.sqrt M) * (1 / Real.sqrt M) < |Real.sin φ| * |Real.sin φ| :=
        mul_self_lt_mul_self (by positivity) hlt
      linarith
    have hsqrt_ge_b : 4 * Pmax * (Smax + Qmax + 1 / Pmax) ≤ Real.sqrt M := by
      nlinarith [Real.sqrt_nonneg M, Real.sq_sqrt hM_pos.le]
    have hsmall : 2 * Smax * |Real.sin φ| + Qmax * Real.sin φ ^ 2 + (1 / M) / Pmax ≤
        1 / (2 * Pmax) := by
      have hsqrt_ge : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
      have h1 : 1 / Real.sqrt M ≤ 1 / (4 * Pmax * (Smax + Qmax + 1 / Pmax)) :=
        one_div_le_one_div_of_le (by positivity) hsqrt_ge_b
      have h2 : 1 / M ≤ 1 / Real.sqrt M := by
        have hsq_le : Real.sqrt M ≤ M := by nlinarith [Real.sq_sqrt hM_pos.le]
        exact one_div_le_one_div_of_le (by positivity) hsq_le
      have h3 : Smax * (1 / Real.sqrt M) + Qmax * (1 / Real.sqrt M) +
          (1 / Pmax) * (1 / Real.sqrt M) ≤ 1 / (4 * Pmax) := by
        calc Smax * (1 / Real.sqrt M) + Qmax * (1 / Real.sqrt M) +
              (1 / Pmax) * (1 / Real.sqrt M)
            = (Smax + Qmax + 1 / Pmax) * (1 / Real.sqrt M) := by ring
          _ ≤ (Smax + Qmax + 1 / Pmax) * (1 / (4 * Pmax * (Smax + Qmax + 1 / Pmax))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / (4 * Pmax) := by field_simp [hPmax.ne']
      have h2s : 2 * Smax * |Real.sin φ| ≤ 2 * (Smax * (1 / Real.sqrt M)) := by
        calc 2 * Smax * |Real.sin φ| ≤ 2 * Smax * (1 / Real.sqrt M) :=
              mul_le_mul_of_nonneg_left hsin_abs_le (by positivity)
          _ = 2 * (Smax * (1 / Real.sqrt M)) := by ring
      have hq1 := mul_le_mul_of_nonneg_left (hsin_le.trans h2) hQmax
      have hp1 : (1 / M) / Pmax ≤ (1 / Pmax) * (1 / Real.sqrt M) := by
        calc (1 / M) / Pmax = (1 / Pmax) * (1 / M) := by ring
          _ ≤ (1 / Pmax) * (1 / Real.sqrt M) :=
              mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr hPmax.le)
      have h24 : 2 * (1 / (4 * Pmax)) = 1 / (2 * Pmax) := by ring
      have hq_nn : 0 ≤ Qmax * (1 / Real.sqrt M) := by positivity
      have hp_nn : 0 ≤ (1 / Pmax) * (1 / Real.sqrt M) := by positivity
      linarith
    have hlam_term : 0 ≤ lam * ωx * Real.sin φ ^ 2 := mul_nonneg hlam_nn (sq_nonneg _)
    have hw_nn : 0 ≤ 1 + M * Real.sin φ ^ 2 := by positivity
    have h1 : -(1 / (2 * Pmax)) ≤ -(α * (1 + M * Real.sin φ ^ 2)) := by
      have : α * (1 + M * Real.sin φ ^ 2) ≤ (1 / (4 * Pmax)) * 2 :=
        mul_le_mul hα1 hw_le hw_nn (by positivity)
      have h42 : (1 / (4 * Pmax)) * 2 = 1 / (2 * Pmax) := by ring
      linarith
    have h2 : (1 - 1 / M) / Pmax = 1 / Pmax - (1 / M) / Pmax := by ring
    have h3 : 1 / (2 * Pmax) = 1 / Pmax - 1 / (2 * Pmax) := by ring
    simp only [linearPruferPhaseRHS_apply]
    linarith [(abs_le.mp hsc_abs).1, (abs_le.mp hq_abs).2]
  · have hbase : -(Real.cos φ ^ 2 / px) - 2 * sx * Real.sin φ * Real.cos φ +
        qx * Real.sin φ ^ 2 ≤ C₁ := by
      have hcos_nn : 0 ≤ Real.cos φ ^ 2 / px := div_nonneg (sq_nonneg _) hpx_pos.le
      have hsc1 : |2 * sx * Real.sin φ * Real.cos φ| ≤ 2 * Smax :=
        hsc_abs.trans (by nlinarith [Real.abs_sin_le_one φ])
      have hq1 : |qx * Real.sin φ ^ 2| ≤ Qmax :=
        hq_abs.trans (by nlinarith [Real.sin_sq_le_one φ])
      linarith [(abs_le.mp hsc1).1, (abs_le.mp hq1).2, one_div_pos.mpr hPmax]
    have hlam_term : (C₁ + M ^ 2) * Real.sin φ ^ 2 ≤ lam * ωx * Real.sin φ ^ 2 :=
      mul_le_mul_of_nonneg_right hlam_ge (sq_nonneg _)
    have hM_sin : 1 ≤ M * Real.sin φ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsin_gt.le hM_pos.le
      rwa [mul_one_div_cancel hM_pos.ne'] at this
    have hquad : C₁ - M ^ 2 * Real.sin φ ^ 2 ≤ -(1 / 2) * (1 + M * Real.sin φ ^ 2) := by
      have : M ^ 2 * Real.sin φ ^ 2 = M * (M * Real.sin φ ^ 2) := by ring
      nlinarith
    have hα_prod : -(1 / 2) * (1 + M * Real.sin φ ^ 2) ≤ -(α * (1 + M * Real.sin φ ^ 2)) := by
      nlinarith [mul_nonneg hM_pos.le (sq_nonneg (Real.sin φ))]
    have hC₁_nn : 0 ≤ C₁ := by rw [hC₁]; positivity
    have hlam_exp : C₁ * Real.sin φ ^ 2 + M ^ 2 * Real.sin φ ^ 2 ≤ lam * ωx * Real.sin φ ^ 2 := by
      linarith [show (C₁ + M ^ 2) * Real.sin φ ^ 2 =
        C₁ * Real.sin φ ^ 2 + M ^ 2 * Real.sin φ ^ 2 by ring]
    have hC₁_sin : 0 ≤ C₁ * Real.sin φ ^ 2 := mul_nonneg hC₁_nn (sq_nonneg _)
    simp only [linearPruferPhaseRHS_apply]
    have hexp : -(Real.cos φ ^ 2 / px) - 2 * sx * Real.sin φ * Real.cos φ +
        (qx - lam * ωx) * Real.sin φ ^ 2 =
        (-(Real.cos φ ^ 2 / px) - 2 * sx * Real.sin φ * Real.cos φ + qx * Real.sin φ ^ 2) -
          lam * ωx * Real.sin φ ^ 2 := by ring
    linarith

/-- Divergence `dirichletPhaseFromZero p s q ω lam a b b → -∞` as `lam → +∞`. -/
theorem tendsto_dirichletPhaseFromZero_atTop {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) :
    Tendsto (fun lam ↦ dirichletPhaseFromZero p s q ω lam a b b) atTop atBot := by
  rw [tendsto_atTop_atBot]
  intro B
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  obtain ⟨xpmax, hxpmax_mem, hxpmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha_mem⟩ hp
  obtain ⟨xsmax, _, hxsmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha_mem⟩ hs.abs
  obtain ⟨xqmax, _, hxqmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha_mem⟩ hq.abs
  obtain ⟨xωmin, hxωmin_mem, hxωmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, ha_mem⟩ hω
  set Pmax : ℝ := p xpmax
  set Smax : ℝ := |s xsmax|
  set Qmax : ℝ := |q xqmax|
  set Ωmin : ℝ := ω xωmin
  have hPmax : 0 < Pmax := hp_pos xpmax hxpmax_mem
  have hSmax : 0 ≤ Smax := abs_nonneg _
  have hQmax : 0 ≤ Qmax := abs_nonneg _
  have hΩmin : 0 < Ωmin := hω_pos xωmin hxωmin_mem
  set C₁ : ℝ := 1 / Pmax + 2 * Smax + Qmax + 1 with hC₁_def
  set α : ℝ := min (1 / (4 * Pmax)) (1 / 2) with hα_def
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  set N : ℕ := Nat.ceil (max (-B / Real.pi) 0) + 1 with hN_def
  have hNB : -(N : ℝ) * Real.pi < B := by
    have h1 : -B / Real.pi ≤ max (-B / Real.pi) 0 := le_max_left _ _
    have h2 : max (-B / Real.pi) 0 < (N : ℝ) := by
      rw [hN_def]; push_cast; linarith [Nat.le_ceil (max (-B / Real.pi) 0)]
    have h3 : -B < (N : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (h1.trans_lt h2)
    linarith
  set δ : ℝ := min (Real.pi / 4) (α * (b - a) / (4 * (N : ℝ))) with hδ_def
  have hδ_pos : 0 < δ := lt_min (by positivity) (by
    have hNpos : (0 : ℝ) < N := by rw [hN_def]; positivity
    positivity)
  have hsinδ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos
      (by have : δ ≤ Real.pi / 4 := min_le_left _ _; linarith [Real.pi_pos])
  set M : ℝ := max 1 (max ((4 * Pmax * (Smax + Qmax + 1 / Pmax)) ^ 2)
    (max (2 * C₁ + 1) (2 * Real.pi * (N : ℝ) / (α * (b - a) * Real.sin δ ^ 2) + 1))) with hM_def
  have hM1 : 1 ≤ M := by rw [hM_def]; exact le_max_left _ _
  have hM_pos : 0 < M := by linarith
  set lam₀ : ℝ := (C₁ + M ^ 2) / Ωmin with hlam₀_def
  refine ⟨lam₀, fun lam hlam ↦ ?_⟩
  let θ := dirichletPhaseFromZero p s q ω lam a b
  have hθ_c := dirichletPhaseFromZero_continuousOn hab.le hp hp_pos hs hq hω lam
  have hθ_d : ∀ x ∈ Icc a b,
      HasDerivWithinAt θ (linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x (θ x))
        (Icc a b) x :=
    fun x hx ↦ dirichletPhaseFromZero_hasDerivWithinAt hab.le hp hp_pos hs hq hω lam hx
  have hF_bound : ∀ x ∈ Icc a b, ∀ φ : ℝ,
      linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x φ ≤
        -α * (1 + M * Real.sin φ ^ 2) := fun x hx φ ↦ by
    have hlam_pos : 0 < lam := by
      have : 0 < lam₀ := by rw [hlam₀_def, hC₁_def]; positivity
      linarith
    have hlam_ge : C₁ + M ^ 2 ≤ lam * ω x := by
      have : lam₀ * Ωmin ≤ lam * ω x := mul_le_mul hlam (hxωmin hx) hΩmin.le hlam_pos.le
      rw [hlam₀_def, div_mul_cancel₀ _ hΩmin.ne'] at this; exact this
    simpa only [linearPruferPhaseRHS_apply] using phase_rhs_le_weighted
      (hp_pos x hx) (hxpmax hx) (hxsmax hx) (hxqmax hx) hC₁_def hα
      (by rw [hα_def]; exact min_le_left _ _) (by rw [hα_def]; exact min_le_right _ _)
      hM1 (by rw [hM_def]; exact (le_max_left _ _).trans (le_max_right _ _))
      (by rw [hM_def]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (mul_nonneg hlam_pos.le (hω_pos x hx).le) hlam_ge
  have hcont_w : Continuous fun u : ℝ ↦ 1 / (1 + M * Real.sin u ^ 2) :=
    continuous_const.div (by fun_prop) fun u ↦ by positivity
  let Φ : ℝ → ℝ := fun φ ↦ ∫ u in (0 : ℝ)..φ, 1 / (1 + M * Real.sin u ^ 2)
  have hΦ_deriv : ∀ φ : ℝ, HasDerivAt Φ (1 / (1 + M * Real.sin φ ^ 2)) φ := fun φ ↦
    (hcont_w.integral_hasStrictDerivAt (0 : ℝ) φ).hasDerivAt
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun φ ↦ (hΦ_deriv φ).continuousAt
  have hcomp_le : Φ (θ b) ≤ -α * (b - a) := by
    have hcomp_d : ∀ x ∈ Ioo a b,
        HasDerivAt (fun t ↦ Φ (θ t))
          (1 / (1 + M * Real.sin (θ x) ^ 2) *
            linearPruferPhaseRHS p s (fun t ↦ q t - lam * ω t) x (θ x)) x := fun x hx ↦
      (hΦ_deriv (θ x)).comp x ((hθ_d x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2))
    exact ODE.ode_comparison_le_of_le le_rfl
      (hΦ_cont.comp_continuousOn hθ_c)
      (by fun_prop : Continuous fun x : ℝ ↦ -α * (x - a)).continuousOn
      hcomp_d (fun x _ ↦ (((hasDerivAt_id x).sub_const a).const_mul (-α)).congr_deriv (by ring))
      (F := fun _ _ ↦ -α)
      (fun _ _ _ _ _ ↦ by simp)
      (fun x hx ↦ by
        have hw_pos : 0 < 1 + M * Real.sin (θ x) ^ 2 := by positivity
        rw [one_div, inv_mul_le_iff₀ hw_pos]
        linarith [hF_bound x (Ioo_subset_Icc_self hx) (θ x)])
      (fun _ _ ↦ le_rfl)
      (by simp [Φ, dirichletPhaseFromZero_init hab.le hp hp_pos hs hq hω lam])
      b (right_mem_Icc.mpr hab.le)
  have hΦ_gt : -α * (b - a) < Φ (-(N : ℝ) * Real.pi) := by
    have hNpos : (0 : ℝ) < N := by rw [hN_def]; positivity
    have hδ_le : δ ≤ α * (b - a) / (4 * (N : ℝ)) := by rw [hδ_def]; exact min_le_right _ _
    have hδ_bound : 2 * δ ≤ α * (b - a) / (2 * (N : ℝ)) := by linear_combination 2 * hδ_le
    have hM_bound : 2 * Real.pi * (N : ℝ) / (α * (b - a) * Real.sin δ ^ 2) + 1 ≤ M := by
      rw [hM_def]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hrest_bound : Real.pi / (1 + M * Real.sin δ ^ 2) < α * (b - a) / (2 * (N : ℝ)) := by
      have hden : 2 * Real.pi * (N : ℝ) / (α * (b - a)) < 1 + M * Real.sin δ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hM_bound (sq_nonneg (Real.sin δ))
        have h2 : 2 * Real.pi * (N : ℝ) / (α * (b - a) * Real.sin δ ^ 2) * Real.sin δ ^ 2 =
            2 * Real.pi * (N : ℝ) / (α * (b - a)) := by field_simp [hsinδ_pos.ne']
        nlinarith [sq_pos_of_pos hsinδ_pos]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h3 := (div_lt_iff₀ (by positivity)).mp hden
      linarith
    have hpi_int := integral_inv_one_add_mul_sin_sq_le hM_pos.le hδ_pos
      (by rw [hδ_def]; exact min_le_left _ _)
    rw [show Φ (-(N : ℝ) * Real.pi) =
        -(N : ℝ) * ∫ u in (0 : ℝ)..Real.pi, 1 / (1 + M * Real.sin u ^ 2) from
      integral_inv_one_add_mul_sin_sq_neg_nat_mul_pi hM_pos.le N]
    have h4 := mul_lt_mul_of_pos_left (by linarith :
      (∫ u in (0 : ℝ)..Real.pi, 1 / (1 + M * Real.sin u ^ 2)) <
        α * (b - a) / (2 * (N : ℝ)) + α * (b - a) / (2 * (N : ℝ))) hNpos
    have h5 : (N : ℝ) * (α * (b - a) / (2 * (N : ℝ)) + α * (b - a) / (2 * (N : ℝ))) =
        α * (b - a) := by field_simp [hNpos.ne']; ring
    linarith
  have hθ_lt : θ b ≤ -(N : ℝ) * Real.pi := by
    by_contra hgt; push Not at hgt
    have hpos_int : 0 < ∫ u in (-(N : ℝ) * Real.pi)..(θ b), 1 / (1 + M * Real.sin u ^ 2) :=
      intervalIntegral.integral_pos hgt hcont_w.continuousOn
        (fun u _ ↦ by positivity) ⟨-(N : ℝ) * Real.pi, left_mem_Icc.mpr hgt.le, by positivity⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_w.intervalIntegrable (0 : ℝ) (-(N : ℝ) * Real.pi))
      (hcont_w.intervalIntegrable (-(N : ℝ) * Real.pi) (θ b))
    dsimp only [Φ] at hcomp_le hΦ_gt
    linarith
  exact le_of_lt (hθ_lt.trans_lt hNB)

private lemma exists_dirichletPhaseFromZero_eq_neg_nat_mul_pi {p s q ω : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {n : ℕ} (hn : 1 ≤ n) :
    ∃ lam : ℝ, dirichletPhaseFromZero p s q ω lam a b b = -(n : ℝ) * Real.pi := by
  obtain ⟨lam_lo, hlo⟩ := exists_dirichletPhaseFromZero_gt_neg_pi hab hp hp_pos hs hq hω hω_pos
  have htend := tendsto_dirichletPhaseFromZero_atTop hab hp hp_pos hs hq hω hω_pos
  obtain ⟨lam_hi, hhi⟩ := tendsto_atTop_atBot.mp htend (-(n : ℝ) * Real.pi)
  have hlo_n : -(n : ℝ) * Real.pi ≤ dirichletPhaseFromZero p s q ω lam_lo a b b := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    nlinarith [Real.pi_pos]
  obtain ⟨lam, _, hlam⟩ := intermediate_value_Icc' (le_max_left lam_lo lam_hi)
    (continuous_dirichletPhaseFromZero_eval hab hp hp_pos hs hq hω).continuousOn
    ⟨hhi (max lam_lo lam_hi) (le_max_right _ _), hlo_n⟩
  exact ⟨lam, hlam⟩

/-- Unique `n`-th Dirichlet eigenvalue `λ_n` (`n ≥ 1`) of the linear quasi-derivative
Sturm--Liouville problem on `[a, b]`, characterized by
`dirichletPhaseFromZero p s q ω λ_n a b b = -n * π`. -/
noncomputable def nthDirichletEigenvalue (p s q ω : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) (n : ℕ) : ℝ := by
  classical
  exact if hn : 1 ≤ n then
    Classical.choose
      (exists_dirichletPhaseFromZero_eq_neg_nat_mul_pi hab hp hp_pos hs hq hω hω_pos hn)
  else 0

/-- Phase characterization
`dirichletPhaseFromZero p s q ω (nthDirichletEigenvalue ... n) a b b = -n π` for `n ≥ 1`. -/
theorem dirichletPhaseFromZero_nthDirichletEigenvalue {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {n : ℕ} (hn : 1 ≤ n) :
    dirichletPhaseFromZero p s q ω
      (nthDirichletEigenvalue p s q ω a b hab hp hp_pos hs hq hω hω_pos n) a b b =
      -(n : ℝ) * Real.pi := by
  classical
  dsimp only [nthDirichletEigenvalue]
  rw [dite_eq_left hn]
  exact Classical.choose_spec
    (exists_dirichletPhaseFromZero_eq_neg_nat_mul_pi hab hp hp_pos hs hq hω hω_pos hn)

/-- Every `nthDirichletEigenvalue ... n` (`n ≥ 1`) is a Dirichlet eigenvalue of the linear
quasi-derivative Sturm--Liouville problem on `[a, b]`. -/
theorem isQuasiSLDirichletEigenvalue_nthDirichletEigenvalue {p s q ω : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {n : ℕ} (hn : 1 ≤ n) :
    IsQuasiSLDirichletEigenvalue p s q ω a b
      (nthDirichletEigenvalue p s q ω a b hab hp hp_pos hs hq hω hω_pos n) :=
  (isQuasiSLDirichletEigenvalue_iff_linearPruferPhase hab hp hp_pos hs hq hω).mpr
    ⟨n, hn, dirichletPhaseFromZero_nthDirichletEigenvalue hab hp hp_pos hs hq hω hω_pos hn⟩

/-- Complete discrete spectrum characterization: `lam` is a Dirichlet eigenvalue iff
`lam = nthDirichletEigenvalue ... n` for some `n ≥ 1`. -/
theorem isQuasiSLDirichletEigenvalue_iff_exists_nthDirichletEigenvalue {p s q ω : ℝ → ℝ}
    {a b lam : ℝ} (hab : a < b) (hp : ContinuousOn p (Icc a b))
    (hp_pos : ∀ x ∈ Icc a b, 0 < p x) (hs : ContinuousOn s (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hω : ContinuousOn ω (Icc a b))
    (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) :
    IsQuasiSLDirichletEigenvalue p s q ω a b lam ↔
      ∃ n : ℕ, 1 ≤ n ∧
        lam = nthDirichletEigenvalue p s q ω a b hab hp hp_pos hs hq hω hω_pos n := by
  rw [isQuasiSLDirichletEigenvalue_iff_linearPruferPhase hab hp hp_pos hs hq hω]
  refine ⟨fun ⟨n, hn, hlam⟩ ↦ ⟨n, hn, ?_⟩, fun ⟨n, hn, hlam⟩ ↦
    ⟨n, hn, hlam ▸ dirichletPhaseFromZero_nthDirichletEigenvalue hab hp hp_pos hs hq hω hω_pos hn⟩⟩
  have hanti : StrictAnti fun μ ↦ dirichletPhaseFromZero p s q ω μ a b b :=
    fun _ _ h ↦ dirichletPhaseFromZero_strictAnti_lam hab hp hp_pos hs hq hω hω_pos h
  exact hanti.injective
    (hlam.trans
      (dirichletPhaseFromZero_nthDirichletEigenvalue hab hp hp_pos hs hq hω hω_pos hn).symm)

/-- Strict ordering `λ_m < λ_n` of the Dirichlet eigenvalues for `1 ≤ m < n`. -/
theorem nthDirichletEigenvalue_strictMono {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) :
    nthDirichletEigenvalue p s q ω a b hab hp hp_pos hs hq hω hω_pos m <
      nthDirichletEigenvalue p s q ω a b hab hp hp_pos hs hq hω hω_pos n := by
  have hanti : StrictAnti fun μ ↦ dirichletPhaseFromZero p s q ω μ a b b :=
    fun _ _ h ↦ dirichletPhaseFromZero_strictAnti_lam hab hp hp_pos hs hq hω hω_pos h
  refine hanti.lt_iff_gt.mp ?_
  rw [dirichletPhaseFromZero_nthDirichletEigenvalue hab hp hp_pos hs hq hω hω_pos hm,
    dirichletPhaseFromZero_nthDirichletEigenvalue hab hp hp_pos hs hq hω hω_pos (hm.trans hmn.le)]
  have hmn' : (m : ℝ) < n := Nat.cast_lt.mpr hmn
  nlinarith [Real.pi_pos]

/-- Equality of the `n`-th Dirichlet eigenvalues (`n ≥ 1`) for the quasi-derivative problem and
its transformed self-adjoint problem with coefficients `tildeCoeff s {p,q,ω} a`. -/
theorem nthDirichletEigenvalue_eq_tilde_selfAdjoint {p s q ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hω : ContinuousOn ω (Icc a b)) (hω_pos : ∀ x ∈ Icc a b, 0 < ω x) {n : ℕ} (hn : 1 ≤ n) :
    nthDirichletEigenvalue p s q ω a b hab hp hp_pos hs hq hω hω_pos n =
      nthDirichletEigenvalue (tildeCoeff s p a) 0 (tildeCoeff s q a) (tildeCoeff s ω a) a b hab
        (continuousOn_tildeCoeff hab.le hs hp) (fun x hx ↦ tildeCoeff_pos (hp_pos x hx))
        continuousOn_const (continuousOn_tildeCoeff hab.le hs hq)
        (continuousOn_tildeCoeff hab.le hs hω) (fun x hx ↦ tildeCoeff_pos (hω_pos x hx)) n := by
  let hp' := continuousOn_tildeCoeff hab.le hs hp
  let hp'_pos : ∀ x ∈ Icc a b, 0 < tildeCoeff s p a x := fun x hx ↦ tildeCoeff_pos (hp_pos x hx)
  let hq' := continuousOn_tildeCoeff hab.le hs hq
  let hω' := continuousOn_tildeCoeff hab.le hs hω
  let hω'_pos : ∀ x ∈ Icc a b, 0 < tildeCoeff s ω a x := fun x hx ↦ tildeCoeff_pos (hω_pos x hx)
  let lam₁ := nthDirichletEigenvalue p s q ω a b hab hp hp_pos hs hq hω hω_pos
  let lam₂ := nthDirichletEigenvalue (tildeCoeff s p a) 0 (tildeCoeff s q a)
    (tildeCoeff s ω a) a b hab hp' hp'_pos continuousOn_const hq' hω' hω'_pos
  change lam₁ n = lam₂ n
  have hm₁ : StrictMonoOn lam₁ (Ici 1) := fun _ a₁ _ a₂ h ↦
    nthDirichletEigenvalue_strictMono hab hp hp_pos hs hq hω hω_pos a₁ h
  have hm₂ : StrictMonoOn lam₂ (Ici 1) := fun _ a₁ _ a₂ h ↦
    nthDirichletEigenvalue_strictMono hab hp' hp'_pos continuousOn_const hq' hω' hω'_pos a₁ h
  induction n using Nat.strongRecOn with
  | ind n ih =>
      obtain ⟨m, hm, heq₁₂⟩ := (isQuasiSLDirichletEigenvalue_iff_exists_nthDirichletEigenvalue hab
        hp' hp'_pos continuousOn_const hq' hω' hω'_pos).mp
        ((isQuasiSLDirichletEigenvalue_iff_tilde_selfAdjoint hab hs).mp
          (isQuasiSLDirichletEigenvalue_nthDirichletEigenvalue hab hp hp_pos hs hq hω hω_pos hn))
      obtain ⟨k, hk, heq₂₁⟩ := (isQuasiSLDirichletEigenvalue_iff_exists_nthDirichletEigenvalue hab
        hp hp_pos hs hq hω hω_pos).mp
        ((isQuasiSLDirichletEigenvalue_iff_tilde_selfAdjoint hab hs).mpr
          (isQuasiSLDirichletEigenvalue_nthDirichletEigenvalue hab hp' hp'_pos continuousOn_const
            hq' hω' hω'_pos hn))
      have hnm : n ≤ m := not_lt.mp fun h ↦ by
        have := ih m h hm; have := hm₁ hm hn h; change lam₁ n = lam₂ m at heq₁₂; linarith
      have hnk : n ≤ k := not_lt.mp fun h ↦ by
        have := ih k h hk; have := hm₂ hk hn h; change lam₂ n = lam₁ k at heq₂₁; linarith
      exact le_antisymm
        ((eq_or_lt_of_le hnk).elim (fun h ↦ by rw [show lam₂ n = lam₁ k from heq₂₁, h])
          fun h ↦ (show lam₂ n = lam₁ k from heq₂₁) ▸ (hm₁ hn hk h).le)
        ((eq_or_lt_of_le hnm).elim (fun h ↦ by rw [show lam₁ n = lam₂ m from heq₁₂, h])
          fun h ↦ (show lam₁ n = lam₂ m from heq₁₂) ▸ (hm₂ hn hm h).le)

end Papers.arxiv_2508_12369
