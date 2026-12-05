module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.StochasticConvergence
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite-Dimensional Hilbert Space Joint Satisfiability Witnesses

Non-degenerate joint satisfiability witnesses on the infinite-dimensional real Hilbert space
`ℓ²(ℕ; ℝ) = lp (fun _ : ℕ ↦ ℝ) 2`, showing that `ConvexSmoothProblem`, `IsInexactIGAHD`,
`DetErrorSummable`, `IsStochIGAHD`, `StochL2RootSummable`, `StochL2VarSummable`, and
`StochVarSummable` (together with `0 < ⨅ k, s k`, proportional Hessian-driven damping, supercritical
viscous damping `3 < α`, and nonzero stochastic gradient noise on a non-trivial probability space)
are jointly inhabited on genuine infinite-dimensional Hilbert spaces under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.19561».Ell2Real`: canonical infinite-dimensional real Hilbert space
  `lp (fun _ : ℕ ↦ ℝ) 2`.
* `Papers.«arxiv-2509.19561».not_finiteDimensional_ell2Real`: proof that `Ell2Real` is infinite-
  dimensional.
* `Papers.«arxiv-2509.19561».infiniteDim_det_igahd_witness`: joint satisfiability on `Ell2Real` for
  deterministic I-IGAHD (`IsInexactIGAHD`, `DetErrorSummable`, nonzero geometric errors, and all
  hypotheses of `det_inexact_igahd_convergence` and `det_inexact_igahd_fast_convergence`).
* `Papers.«arxiv-2509.19561».infiniteDim_stoch_igahd_witness`: joint satisfiability on `Ell2Real`
  with a fair-coin probability measure, nonzero conditionally unbiased `L²` noise at step 1,
  strictly nested filtration `ℱ 0 < ℱ 2`, and all hypotheses of `stoch_igahd_convergence` and
  `stoch_igahd_const_step_convergence`.
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

/-! ### Infinite-Dimensional Hilbert Space and Quadratic Problem -/

section HilbertSetup

/-- Canonical infinite-dimensional separable real Hilbert space `ℓ²(ℕ; ℝ)`. -/
abbrev Ell2Real : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Proof that `Ell2Real = lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_ell2Real : ¬ FiniteDimensional ℝ Ell2Real := by
  intro _
  have horth : Orthonormal ℝ (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) := by
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    rw [lp.inner_single_left, lp.single_apply]
    split_ifs with hij
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  have : Finite ℕ := horth.linearIndependent.finite_of_isNoetherian
  exact False.elim (not_finite ℕ)

private lemma ell2_convexSmoothProblem :
    ConvexSmoothProblem (fun z : Ell2Real ↦ ‖z‖ ^ 2 / 2) id 1 := by
  refine convexSmoothProblem_iff.2 ⟨?_, TauCeti.hasLipschitzGrad_half_norm_sq, ⟨0, ?_⟩⟩
  · refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun {x} _ {y} _ {a b} ha hb hab ↦ ?_⟩
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      have hsq : ∀ u : Ell2Real, ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := fun u ↦ (real_inner_self_eq_norm_sq u).symm
      rw [hsq x, hsq y, hsq (a • x + b • y), hsq (x - y), inner_add_left, inner_add_right,
        inner_add_right, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm y x]
      have hab' : b = 1 - a := by linarith
      rw [hab']; ring
    have hnonneg : 0 ≤ a * b * ‖x - y‖ ^ 2 :=
      mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)
    simp only [smul_eq_mul]
    linarith [show a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2) - ‖a • x + b • y‖ ^ 2 / 2 =
      (a * b * ‖x - y‖ ^ 2) / 2 by linarith]
  · simp only [mem_argminSet_iff, isMinOn_iff, mem_univ, forall_const]
    intro y; norm_num; positivity

private lemma zero_mem_argminSet_ell2 :
    (0 : Ell2Real) ∈ argminSet (fun z : Ell2Real ↦ ‖z‖ ^ 2 / 2) := by
  rw [mem_argminSet_iff_forall_le]
  intro y; norm_num; positivity

private lemma ell2_norm_single_zero_one :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1 := by
  rw [lp.norm_single (by norm_num), norm_one]

private lemma ell2_norm_single_one_one :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ)‖ = 1 := by
  rw [lp.norm_single (by norm_num), norm_one]

end HilbertSetup

/-! ### Infinite-Dimensional Deterministic I-IGAHD Witness -/

section DeterministicWitness

private def infDetYStep (xPrev xCurr mxCurr mxPrev : Ell2Real) (k : ℕ) : Ell2Real :=
  let c : ℝ := √(1 / 2) / 4 * √(1 / 2)
  xCurr + alphaCoeff 4 k • (xCurr - xPrev) - c • (xCurr + mxCurr) +
    (c * (1 - 1 / (k : ℝ))) • (xPrev + mxPrev)

private def infDetMx (k : ℕ) : Ell2Real :=
  (2 : ℝ)⁻¹ ^ k • lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)

private def infDetMy (k : ℕ) : Ell2Real :=
  (2 : ℝ)⁻¹ ^ k • lp.single (E := fun _ : ℕ ↦ ℝ) 2 1 (1 : ℝ)

private def infDetPair : ℕ → Ell2Real × Ell2Real
  | 0 => (lp.single 2 0 1, lp.single 2 0 1)
  | m + 1 =>
      let p := infDetPair m
      let yVal := infDetYStep p.1 p.2 (infDetMx (m + 1)) (infDetMx m) (m + 1)
      (p.2, yVal - (1 / 2 : ℝ) • (yVal + infDetMy (m + 1)))

private def infDetX (k : ℕ) : Ell2Real := (infDetPair k).1

private def infDetY : ℕ → Ell2Real
  | 0 => 0
  | m + 1 => infDetYStep (infDetX m) (infDetX (m + 1)) (infDetMx (m + 1)) (infDetMx m) (m + 1)

private lemma summable_nat_mul_half_pow :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ) * ((2 : ℝ)⁻¹ ^ k)) := by
  have hpow : Summable (fun k : ℕ ↦ (k : ℝ) * (2 : ℝ)⁻¹ ^ k) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := (2 : ℝ)⁻¹) (by norm_num)
  simpa [mul_assoc] using hpow.mul_left (1 / 2 : ℝ)

/-- Non-degenerate infinite-dimensional joint satisfiability witness for deterministic I-IGAHD
on `Ell2Real = lp (fun _ : ℕ ↦ ℝ) 2`: `f z = ‖z‖² / 2` with `α = 4 > 3`, constant `s k = 1 / 2`
(hence `0 < ⨅ k, s k`), proportional damping `β k = √(1 / 2) / 4` (`η = 1 / 2`), nonzero
exponentially decaying errors `infDetMx` and `infDetMy`, and nontrivial initialization
`‖x 0‖ = 1`, jointly satisfying all hypotheses of `det_inexact_igahd_convergence` and
`det_inexact_igahd_fast_convergence`. -/
theorem infiniteDim_det_igahd_witness :
    ¬ FiniteDimensional ℝ Ell2Real ∧
    ∃ (x y Mx My : ℕ → Ell2Real),
      let s : ℕ → ℝ := fun _ ↦ 1 / 2
      let β : ℕ → ℝ := fun _ ↦ √(1 / 2) / 4
      ConvexSmoothProblem (fun z : Ell2Real ↦ ‖z‖ ^ 2 / 2) id 1 ∧
      IsInexactIGAHD id x y Mx My s β 4 1 ∧
      DetErrorSummable s Mx My ∧
      (0 < ⨅ k : ℕ, s k) ∧
      (3 : ℝ) < 4 ∧
      (∀ k, β k = (1 / 2 : ℝ) * √(s k) / 2) ∧
      0 ∈ argminSet (fun z : Ell2Real ↦ ‖z‖ ^ 2 / 2) ∧
      ‖x 0‖ = 1 ∧ ‖Mx 1‖ ≠ 0 ∧ ‖My 1‖ ≠ 0 := by
  refine ⟨not_finiteDimensional_ell2Real, infDetX, infDetY, infDetMx, infDetMy,
    ell2_convexSmoothProblem, ?_, ?_, ?_, by norm_num, fun _ ↦ by ring,
    zero_mem_argminSet_ell2, ell2_norm_single_zero_one, ?_, ?_⟩
  · rw [isInexactIGAHD_iff]
    refine ⟨by norm_num, rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ le_rfl, fun _ ↦ ?_,
      fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hsq : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
      exact ⟨by positivity, by linarith⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change infDetYStep (infDetX m) (infDetX (m + 1)) (infDetMx (m + 1)) (infDetMx m) (m + 1) = _
      simp only [infDetYStep, id_eq]
      rw [Nat.succ_sub_one]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change (infDetPair (m + 1)).2 = _
      simp only [infDetPair, infDetY, infDetX, id_eq]
  · rw [detErrorSummable_iff]
    have hnormx : ∀ k, ‖infDetMx k‖ = (2 : ℝ)⁻¹ ^ k := fun k ↦ by
      rw [infDetMx, norm_smul, Real.norm_of_nonneg (by positivity), ell2_norm_single_zero_one,
        mul_one]
    have hnormy : ∀ k, ‖infDetMy k‖ = (2 : ℝ)⁻¹ ^ k := fun k ↦ by
      rw [infDetMy, norm_smul, Real.norm_of_nonneg (by positivity), ell2_norm_single_one_one,
        mul_one]
    exact ⟨summable_nat_mul_half_pow.congr fun k ↦ by simp [hnormx k],
      summable_nat_mul_half_pow.congr fun k ↦ by simp [hnormy k]⟩
  · simp
  · rw [infDetMx, norm_smul, Real.norm_of_nonneg (by positivity), ell2_norm_single_zero_one]
    norm_num
  · rw [infDetMy, norm_smul, Real.norm_of_nonneg (by positivity), ell2_norm_single_one_one]
    norm_num

end DeterministicWitness

/-! ### Infinite-Dimensional Stochastic S-IGAHD Witness -/

section StochasticWitness

private def coinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure := by
  refine ⟨?_⟩
  simp only [coinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, smul_eq_mul]
  norm_num [ENNReal.inv_two_add_inv_two]

private def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq k := if k ≤ 1 then ⊥ else ⊤
  mono' m n hmn := by
    change (if m ≤ 1 then (⊥ : MeasurableSpace Bool) else ⊤) ≤
      (if n ≤ 1 then (⊥ : MeasurableSpace Bool) else ⊤)
    split_ifs with hm hn
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · exact le_rfl
  le' k := by
    split_ifs
    · exact bot_le
    · exact le_top

private def coinMy : ℕ → Bool → Ell2Real
  | 1, true => lp.single 2 1 1
  | 1, false => -lp.single 2 1 1
  | _, _ => 0

private lemma stronglyMeasurable_bool_top {α : Type*} [TopologicalSpace α] (f : Bool → α) :
    StronglyMeasurable[⊤] f :=
  @StronglyMeasurable.of_discrete Bool α ⊤ f _ ⟨fun _ ↦ trivial⟩ _

private lemma stronglyMeasurable_coinMy (k : ℕ) :
    StronglyMeasurable[coinFiltration (k + 1)] (coinMy k) := by
  match k with
  | 0 => exact stronglyMeasurable_const
  | 1 =>
      change StronglyMeasurable[if 2 ≤ 1 then (⊥ : MeasurableSpace Bool) else ⊤] (coinMy 1)
      rw [ite_eq_right (by omega)]
      exact stronglyMeasurable_bool_top (coinMy 1)
  | m + 2 => exact stronglyMeasurable_const

private lemma memLp_coinMy (k : ℕ) : MemLp (coinMy k) 2 coinMeasure := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  refine MemLp.of_bound
    (stronglyMeasurable_bool_top (coinMy k)).aestronglyMeasurable 1
    (ae_of_all coinMeasure fun b ↦ ?_)
  match k, b with
  | 0, _ => simp [coinMy]
  | 1, true => simp [coinMy]
  | 1, false => simp [coinMy]
  | m + 2, _ => simp [coinMy]

private lemma coinMeasure_real_singleton (b : Bool) : coinMeasure.real {b} = 1 / 2 := by
  rw [Measure.real, coinMeasure]
  cases b <;> simp [Measure.dirac_apply']

private lemma integral_coinMy_one : ∫ b : Bool, coinMy 1 b ∂coinMeasure = 0 := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  have hi : Integrable (coinMy 1) coinMeasure := (memLp_coinMy 1).integrable one_le_two
  rw [integral_fintype (μ := coinMeasure) (f := coinMy 1) hi, Fintype.sum_bool,
    coinMeasure_real_singleton true, coinMeasure_real_singleton false]
  simp [coinMy]

private lemma condExp_coinMy_eq_zero (k : ℕ) :
    coinMeasure[coinMy k | coinFiltration k] =ᵐ[coinMeasure] 0 := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  match k with
  | 0 =>
      rw [show coinMy 0 = 0 from funext fun _ ↦ rfl, condExp_zero]
  | 1 =>
      have hfil : coinFiltration 1 = ⊥ := by
        change (if (1 : ℕ) ≤ 1 then (⊥ : MeasurableSpace Bool) else ⊤) = ⊥
        exact ite_eq_left le_rfl
      rw [hfil, condExp_bot (coinMy 1), integral_coinMy_one]
      exact EventuallyEq.rfl
  | m + 2 =>
      rw [show coinMy (m + 2) = 0 from funext fun _ ↦ rfl, condExp_zero]

private def coinYStep (xPrev xCurr : Ell2Real) (k : ℕ) : Ell2Real :=
  let c : ℝ := √(1 / 2) / 4 * √(1 / 2)
  xCurr + alphaCoeff 4 k • (xCurr - xPrev) - c • xCurr + (c * (1 - 1 / (k : ℝ))) • xPrev

private def coinPair : ℕ → Bool → Ell2Real × Ell2Real
  | 0, _ => (lp.single 2 0 1, lp.single 2 0 1)
  | m + 1, b =>
      let p := coinPair m b
      let yVal := coinYStep p.1 p.2 (m + 1)
      (p.2, yVal - (1 / 2 : ℝ) • (yVal + coinMy (m + 1) b))

private def coinX (k : ℕ) (b : Bool) : Ell2Real := (coinPair k b).1

private def coinY : ℕ → Bool → Ell2Real
  | 0, _ => 0
  | m + 1, b => coinYStep (coinX m b) (coinX (m + 1) b) (m + 1)

private lemma stronglyMeasurable_coinX :
    ∀ k : ℕ, StronglyMeasurable[coinFiltration k] (coinX k) := fun k ↦ by
  match k with
  | 0 => exact stronglyMeasurable_const
  | 1 => exact stronglyMeasurable_const
  | m + 2 =>
      change StronglyMeasurable[if m + 2 ≤ 1 then (⊥ : MeasurableSpace Bool) else ⊤]
        (coinX (m + 2))
      rw [ite_eq_right (by omega)]
      exact stronglyMeasurable_bool_top (coinX (m + 2))

private lemma coinY_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable[coinFiltration k] (coinY k) := by
  match k with
  | 0 => exact stronglyMeasurable_const
  | 1 =>
      rw [show coinY 1 = fun _ ↦ coinYStep (lp.single 2 0 1) (lp.single 2 0 1) 1 by
        ext b; rfl]
      exact stronglyMeasurable_const
  | m + 2 =>
      change StronglyMeasurable[if m + 2 ≤ 1 then (⊥ : MeasurableSpace Bool) else ⊤]
        (coinY (m + 2))
      rw [ite_eq_right (by omega)]
      exact stronglyMeasurable_bool_top (coinY (m + 2))

private lemma coin_integral_my_sq_one :
    ∫ b : Bool, ‖coinMy 1 b‖ ^ 2 ∂coinMeasure = 1 := by
  have : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  have hi : Integrable (fun b : Bool ↦ ‖coinMy 1 b‖ ^ 2) coinMeasure :=
    (memLp_coinMy 1).integrable_norm_pow two_ne_zero
  rw [integral_fintype (μ := coinMeasure) (f := fun b : Bool ↦ ‖coinMy 1 b‖ ^ 2) hi,
    Fintype.sum_bool, coinMeasure_real_singleton true, coinMeasure_real_singleton false]
  simp only [coinMy, norm_neg, ell2_norm_single_one_one, one_pow, smul_eq_mul, mul_one]
  norm_num

/-- Non-degenerate infinite-dimensional stochastic joint satisfiability witness on
`Ell2Real = lp (fun _ : ℕ ↦ ℝ) 2` with fair-coin probability space `(Bool, coinMeasure)`,
strictly growing filtration `coinFiltration` (`⊥` at steps `0, 1`, `⊤` for `k ≥ 2`),
`f z = ‖z‖² / 2`, constant step-size `s k = 1 / 2`, proportional damping `β k = √(1 / 2) / 4`,
supercritical `α = 4`, nonzero conditionally unbiased `L²` gradient noise `My 1` with unit
conditional and total variance, and `‖x 0 b‖ = 1`, jointly satisfying `IsStochIGAHD`,
`StochL2RootSummable`, `StochL2VarSummable`, `StochVarSummable`, and all hypotheses of
`stoch_igahd_convergence` and `stoch_igahd_const_step_convergence`. -/
theorem infiniteDim_stoch_igahd_witness :
    ¬ FiniteDimensional ℝ Ell2Real ∧
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure[mΩ] Ω)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → MeasurableSpace Ω)
      (x y Gx GxPrev Gy My : ℕ → Ω → Ell2Real),
      let s : ℕ → ℝ := fun _ ↦ 1 / 2
      let β : ℕ → ℝ := fun _ ↦ √(1 / 2) / 4
      IsProbabilityMeasure μ ∧
      ConvexSmoothProblem (fun z : Ell2Real ↦ ‖z‖ ^ 2 / 2) id 1 ∧
      IsStochIGAHD ℱ 𝒢 μ id x y Gx GxPrev Gy 0 0 My s β 4 1 ∧
      StochL2RootSummable μ (0 : ℕ → Ω → Ell2Real) 0 My ∧
      StochL2VarSummable μ (0 : ℕ → Ω → Ell2Real) 0 My s ∧
      StochVarSummable ℱ μ (0 : ℕ → Ω → Ell2Real) 0 My s ∧
      (3 : ℝ) < 4 ∧
      (∀ k, β k = (1 / 2 : ℝ) * √(s k) / 2) ∧
      0 ∈ argminSet (fun z : Ell2Real ↦ ‖z‖ ^ 2 / 2) ∧
      (∀ ω, ‖x 0 ω‖ = 1) ∧
      (∫ ω, ‖My 1 ω‖ ^ 2 ∂μ = 1) := by
  have hprob_meas : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  have halg : IsStochIGAHD coinFiltration coinFiltration coinMeasure id coinX coinY coinX
      (fun k ↦ coinX (k - 1)) (fun k ω ↦ coinY k ω + coinMy k ω) 0 0 coinMy
      (fun _ ↦ 1 / 2) (fun _ ↦ √(1 / 2) / 4) 4 1 := by
    refine ⟨by norm_num, rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ le_rfl, fun _ ↦ ?_,
      fun k hk ω ↦ ?_, fun k hk ω ↦ ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, fun k ↦ ⟨le_rfl, coinFiltration.mono (Nat.le_succ k)⟩,
      stronglyMeasurable_coinX, coinY_stronglyMeasurable, fun _ ↦ stronglyMeasurable_zero,
      fun _ ↦ stronglyMeasurable_zero, stronglyMeasurable_coinMy, memLp_const _,
      fun k ↦ ⟨MemLp.zero, MemLp.zero, memLp_coinMy k⟩, fun _ ↦ by simp, fun _ ↦ by simp,
      condExp_coinMy_eq_zero, fun k ↦ by
        rw [show (fun ω : Bool ↦ ⟪(0 : ℕ → Bool → Ell2Real) k ω,
          (0 : ℕ → Bool → Ell2Real) k ω⟫_ℝ) = 0 by ext; simp]; simp⟩
    · have hsq : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
      exact ⟨by positivity, by linarith⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change coinYStep (coinX m ω) (coinX (m + 1) ω) (m + 1) = _
      simp only [coinYStep]
      rw [Nat.succ_sub_one]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change (coinPair (m + 1) ω).2 = _
      simp only [coinPair, coinY, coinX]
  have hroot : StochL2RootSummable coinMeasure (0 : ℕ → Bool → Ell2Real) 0 coinMy := by
    rw [stochL2RootSummable_iff_summable]
    refine ⟨?_, ?_, ?_⟩
    · simp [summable_zero]
    · simp [summable_zero]
    · refine summable_of_ne_finset_zero (s := {1}) fun k hk ↦ ?_
      have hk1 : k ≠ 1 := by simpa using hk
      have hmy0 : coinMy k = 0 := by
        cases k with
        | zero => rfl
        | succ m =>
            cases m with
            | zero => exact (hk1 rfl).elim
            | succ r => rfl
      simp [hmy0]
  have hL2 : StochL2VarSummable coinMeasure (0 : ℕ → Bool → Ell2Real) 0 coinMy (fun _ ↦ 1 / 2) :=
    hroot.toStochL2VarSummable_of_const_step (fun _ ↦ rfl)
  have hvar :
      StochVarSummable coinFiltration coinMeasure (0 : ℕ → Bool → Ell2Real) 0 coinMy
        (fun _ ↦ 1 / 2) :=
    hroot.toStochVarSummable_of_const_step (by norm_num) (fun _ ↦ rfl)
  exact ⟨not_finiteDimensional_ell2Real, Bool, inferInstance, coinMeasure, coinFiltration,
    coinFiltration, coinX, coinY, coinX, fun k ↦ coinX (k - 1),
    fun k ω ↦ coinY k ω + coinMy k ω, coinMy, hprob_meas, ell2_convexSmoothProblem, halg, hroot,
    hL2, hvar, by norm_num, fun _ ↦ by ring, zero_mem_argminSet_ell2,
    fun _ ↦ ell2_norm_single_zero_one, coin_integral_my_sq_one⟩

end StochasticWitness

end Papers.arxiv_2509_19561

end
