module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.ERWConstructions
public import Papers.arxiv_2507_14626.MultivariateSACLT
public import Papers.arxiv_2507_14626.WithReplacementCLT
public import Papers.arxiv_2507_14626.WithoutReplacementCLT
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Joint Non-Vacuity Witnesses for Multiple-Extraction Elephant Random Walks

Constructs concrete, jointly inhabited non-vacuity witnesses on the genuine Ionescu–Tulcea
probability spaces from `exists_withReplacementERW` and `exists_withoutReplacementERW`, verifying
simultaneously that the standing assumptions (`k ≥ 2`, `p ∈ (0, 1) \ {1/2}`, non-constant `f`),
the structural criteria (`(C1)`, `(D1)`, `(E1)`, `GrowingSampleRegime`, `(G1)`, `DriftBiasDecay`,
and Criterion `\eqref{series_convergence_criterion_8}`), and the conclusions of the main theorems
hold non-trivially across all three contraction regimes (`τ < 1/2`, `τ = 1/2`, and `τ > 1/2`).
Also connects the paper's strict `IsTheta` predicate to Mathlib's `Asymptotics.IsTheta atTop` and
constructs a genuine non-degenerate two-dimensional witness for Duflo's multivariate stochastic
approximation theorem (`duflo_thm_2_2_12`) across all three regimes.

## Main declarations

* `Papers.arxiv_2507_14626.IsTheta.asymptotics_isTheta`,
  `Papers.arxiv_2507_14626.isTheta_iff_asymptotics_isTheta`: bridge between the paper's strict
  `IsTheta` and Mathlib's `Asymptotics.IsTheta atTop`.
* `Papers.arxiv_2507_14626.nonVacuity_const_subcritical`: constant `k = 2`, `p = 7/8`,
  `f(x) = x` (`τ = 1/4 < 1/2`), instantiating `thm_main_2`, `thm_main_5`, and `thm_main_7`.
* `Papers.arxiv_2507_14626.nonVacuity_const_critical`: constant `k = 2`, `p = 3/4`, `f(x) = x`
  (`τ = 1/2`), instantiating `thm_main_2` and `thm_main_7` with limiting law `N(0, 1)`.
* `Papers.arxiv_2507_14626.nonVacuity_const_supercritical_C1`: constant `k = 2`, `p = 3/4`,
  `f(x) = 1 - x` (`τ = 3/2 > 1/2`, `(C1)`), instantiating `prop_main_1`, `thm_main_2_of_C`,
  `thm_main_5`, and `thm_main_7_of_criteria` with limiting law `N(0, 1/2)`.
* `Papers.arxiv_2507_14626.nonVacuity_const_exp_D1`: constant `k = 2`, `p = 3/4`,
  `f(x) = (1/4) exp(x)` (`(D1)`), instantiating `prop_main_2`, `thm_main_2_of_D`, and
  `thm_main_7_of_criteria`.
* `Papers.arxiv_2507_14626.nonVacuity_const_contraction_E1`: constant `k = 2`, `p = 5/8`,
  `f(x) = x` (`(E1)`, `τ = 3/4 > 1/2`), instantiating `prop_main_3` and `thm_main_2_of_E` with
  limiting law `N(0, 2)`.
* `Papers.arxiv_2507_14626.nonVacuity_growing_linear_subcritical`,
  `Papers.arxiv_2507_14626.nonVacuity_growing_linear_critical`,
  `Papers.arxiv_2507_14626.nonVacuity_growing_linear_supercritical`: growing `k(n) = n` (`α = 1`)
  across `τ = 1/4`, `τ = 1/2`, and `τ = 3/2` (`(G1)`), instantiating `thm_main_4_lt_half_of_decay`,
  `cor_main_1`, `thm_main_6`, `thm_main_8`, and `thm_main_8_of_criteria`.
* `Papers.arxiv_2507_14626.nonVacuity_growing_subsqrt_holder_criterion8`: sub-square-root
  growth `k(n) = max 1 ⌊n^(1/4)⌋` (`α = 1/4`) with non-`C^1` Hölder-`1/2` reinforcement
  `f(x) = √x` (`(F2)`, `(G1)`), Criterion `\eqref{series_convergence_criterion_8}`, and
  `thm_main_6_of_criteria`.
* `Papers.arxiv_2507_14626.nonVacuity_duflo_thm_2_2_12`: genuine `d = 2` Ionescu–Tulcea witness
  with nonzero equilibrium `![1, -1]` and non-scalar positive-definite covariance
  `Matrix.diagonal ![1, 4]`, instantiating all three regimes of `duflo_thm_2_2_12`.

## Source correspondence

* `Revision_first_draft.tex`:
  joint non-vacuity checks for Sections 2 and 4 (`\label{prop:main_1}`–`\label{prop:main_3}`,
  `\label{thm:main_4}`–`\label{thm:main_8}`, and
  `\label{thm:gen_stoch_approx_dist}`) together with the asymptotic-order bridge after
  Corollary `\ref{cor:main_1}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Private Drift, Schedule, and Gaussian-Law Helpers -/

private lemma driftPoly_two_id (p x : ℝ) :
    driftPoly 2 p (fun t ↦ t) x = (2 * p - 1) * x := by
  rw [driftPoly_def]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.cast_zero, zero_div, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    Nat.sub_zero, zero_add, Nat.choose_one_right, Nat.reduceSub, pow_one, Nat.choose_self,
    Nat.sub_self, reinforcementProb_apply]
  norm_num
  ring

private lemma driftPoly_two_one_sub (p x : ℝ) :
    driftPoly 2 p (fun t ↦ 1 - t) x = -(2 * p - 1) * x := by
  rw [driftPoly_def]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.cast_zero, zero_div, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    Nat.sub_zero, zero_add, Nat.choose_one_right, Nat.reduceSub, pow_one, Nat.choose_self,
    Nat.sub_self, reinforcementProb_apply]
  norm_num
  ring

private lemma deriv_mul_const_id (c x : ℝ) : deriv (fun t : ℝ ↦ c * t) x = c := by
  simp

private lemma driftPoly_two_id_props {p : ℝ} (hp1 : p < 1) :
    (∀ x : ℝ, driftPoly 2 p (fun t ↦ t) x = (2 * p - 1) * x) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly 2 p (fun t ↦ t) x = x ↔ x = 0) ∧
    1 - deriv (driftPoly 2 p (fun t ↦ t)) 0 = 2 * (1 - p) := by
  have hpoly : ∀ x : ℝ, driftPoly 2 p (fun t ↦ t) x = (2 * p - 1) * x := driftPoly_two_id p
  have huniq : ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly 2 p (fun t ↦ t) x = x ↔ x = 0 := fun x _ ↦ by
    rw [hpoly x]
    have h2 : 2 * (1 - p) ≠ 0 := by linarith
    constructor <;> intro hx
    · exact mul_left_cancel₀ h2 (by linarith)
    · rw [hx, mul_zero]
  have hderiv : deriv (driftPoly 2 p (fun t ↦ t)) 0 = 2 * p - 1 := by
    rw [show driftPoly 2 p (fun t ↦ t) = fun x ↦ (2 * p - 1) * x from funext hpoly]
    exact deriv_mul_const_id (2 * p - 1) 0
  exact ⟨hpoly, huniq, by rw [hderiv]; ring⟩

private lemma hasLaw_id_gaussianReal (v : ℝ≥0) :
    HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
  ⟨aemeasurable_id, Measure.map_id⟩

private lemma isTheta_natCast_self :
    IsTheta (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  rw [isTheta_def]
  refine ⟨1 / 2, 2, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_one, abs_of_pos hnpos]
  exact ⟨by linarith, by linarith⟩

private lemma reinforcementProb_id_fixedPoint {p : ℝ} (hp1 : p < 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb p (fun t ↦ t) x = x ↔ x = 1 / 2 := by
  intro x _
  rw [reinforcementProb_apply]
  have h2p : 2 * (1 - p) ≠ 0 := by linarith
  constructor <;> intro hx
  · exact mul_left_cancel₀ h2p (by linarith)
  · rw [hx]; ring

private lemma subsqrt_ge_two {n : ℕ} (hn : 16 ≤ n) : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
  have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : ((16 : ℝ)) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := hpow.symm
    _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h16 (by norm_num)

private lemma subsqrt_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ max 1 ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ ∧ max 1 ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ ≤ n := by
  refine ⟨le_max_left _ _, max_le hn (Nat.floor_le_of_le ?_)⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    _ = n := Real.rpow_one _

private lemma subsqrt_isTheta :
    IsTheta (fun n : ℕ ↦ ((max 1 ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) := by
  rw [isTheta_def]
  refine ⟨1 / 4, 2, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hr2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := subsqrt_ge_two hn
  have hfl1 : 1 ≤ ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ := Nat.le_floor (by linarith)
  have hk_eq : max 1 ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ = ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ := max_eq_right hfl1
  have hr_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (max 1 ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) := by
    rw [hk_eq]; exact Nat.cast_pos.mpr hfl1
  have hlt_add : (n : ℝ) ^ (1 / 4 : ℝ) < (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hle_fl : (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Nat.floor_le hr_pos.le
  rw [abs_of_pos hr_pos, abs_of_pos hk_pos, hk_eq]
  exact ⟨by linarith, by linarith⟩

private lemma sqrt_half_holder {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |Real.sqrt u - Real.sqrt v| ≤ 1 * |u - v| ^ (1 / 2 : ℝ) := by
  rw [one_mul, ← Real.sqrt_eq_rpow]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  rcases le_total u v with huv | hvu
  · have hle : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
    have hprod : u ≤ Real.sqrt u * Real.sqrt v :=
      (Real.mul_self_sqrt hu.1).symm.trans_le
        (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg u))
    rw [abs_of_nonpos (sub_nonpos.mpr huv)]
    nlinarith [Real.mul_self_sqrt hu.1, Real.mul_self_sqrt hv.1]
  · have hle : Real.sqrt v ≤ Real.sqrt u := Real.sqrt_le_sqrt hvu
    have hprod : v ≤ Real.sqrt u * Real.sqrt v :=
      (Real.mul_self_sqrt hv.1).symm.trans_le
        (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg v))
    rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    nlinarith [Real.mul_self_sqrt hu.1, Real.mul_self_sqrt hv.1]

private lemma summable_subsqrt_holder_series :
    Summable (fun n : ℕ ↦
      ((n : ℝ) + 1)⁻¹ * ((max 1 ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) / 2)) := by
  let k : ℕ → ℕ := fun n ↦ max 1 ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
  let C : ℝ := (1 / 4 : ℝ) ^ (-(1 / 4 : ℝ))
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (17 / 16 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  rw [← summable_nat_add_iff 16]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (((summable_nat_add_iff 16).mpr hbase).mul_left C)
  let n : ℕ := m + 16
  have hr2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := subsqrt_ge_two (Nat.le_add_left 16 m)
  have hfl1 : 1 ≤ ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ := Nat.le_floor (by linarith)
  have hk_eq : k n = ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ := max_eq_right hfl1
  have hlt_add : (n : ℝ) ^ (1 / 4 : ℝ) < (⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hk_lb : (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (k n : ℝ) := by rw [hk_eq]; linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hrpow_le : (k n : ℝ) ^ (-(1 / 2 : ℝ) / 2) ≤ C * (n : ℝ) ^ (-(1 / 16 : ℝ)) := by
    rw [show -(1 / 2 : ℝ) / 2 = -(1 / 4 : ℝ) by norm_num]
    calc (k n : ℝ) ^ (-(1 / 4 : ℝ))
        ≤ ((1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hk_lb (by norm_num)
      _ = C * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (-(1 / 4 : ℝ)) :=
          Real.mul_rpow (by norm_num) hr_pos.le
      _ = C * (n : ℝ) ^ (-(1 / 16 : ℝ)) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
  have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ (n : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; exact inv_anti₀ hn_pos (by linarith)
  have hprod_eq : (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ)) = ((n : ℝ) ^ (17 / 16 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]; congr 1; norm_num
  calc ((n : ℝ) + 1)⁻¹ * (k n : ℝ) ^ (-(1 / 2 : ℝ) / 2)
      ≤ (n : ℝ) ^ (-1 : ℝ) * (C * (n : ℝ) ^ (-(1 / 16 : ℝ))) :=
        mul_le_mul hinv_le hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _ = C * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ))) := by ring
    _ = C * ((n : ℝ) ^ (17 / 16 : ℝ))⁻¹ := by rw [hprod_eq]

/-! ### Constant Sample Size (`k = 2`) Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for constant `k = 2` in the subcritical regime `τ = 1/4 < 1/2`
(`p = 7/8`, `f(x) = x`, `q = 1/2`), inhabiting both `IsWithReplacementERW` and
`IsWithoutReplacementERW` and instantiating `thm_main_2`, `thm_main_5`, and `thm_main_7`. -/
theorem nonVacuity_const_subcritical :
    (2 ≤ (2 : ℕ)) ∧ ((7 / 8 : ℝ) ∈ Ioo 0 1 ∧ (7 / 8 : ℝ) ≠ 1 / 2) ∧ ((0 : ℝ) ≠ 1) ∧
    (∀ x : ℝ, driftPoly 2 (7 / 8) (fun t ↦ t) x = (3 / 4) * x) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly 2 (7 / 8) (fun t ↦ t) x = x ↔ x = 0) ∧
    (1 - deriv (driftPoly 2 (7 / 8) (fun t ↦ t)) 0 = 1 / 4) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin 2 → ℕ)),
      IsWithReplacementERW P ℱ X (fun _ ↦ 2) U (7 / 8) (1 / 2) (fun x ↦ x) ∧
      ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) * (walkPosition X n ω / n - 0))
          atTop (𝓝 (W ω))) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin 2 → ℕ)),
      IsWithoutReplacementERW P ℱ X 2 (fun _ ↦ 2) U (7 / 8) (1 / 2) (fun x ↦ x) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 0)) ∧
      ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) * (walkPosition X n ω / n - 0))
          atTop (𝓝 (W ω))) := by
  obtain ⟨hpoly_raw, huniq, hτ_raw⟩ := driftPoly_two_id_props (p := 7 / 8) (by norm_num)
  have hpoly : ∀ x : ℝ, driftPoly 2 (7 / 8) (fun t ↦ t) x = (3 / 4) * x := fun x ↦ by
    rw [hpoly_raw x]; norm_num
  have hτ : 1 - deriv (driftPoly 2 (7 / 8) (fun t ↦ t)) 0 = 1 / 4 := by rw [hτ_raw]; norm_num
  have hf_mem : ∀ x ∈ Icc (0 : ℝ) 1, (fun t : ℝ ↦ t) x ∈ Icc (0 : ℝ) 1 := fun _ hx ↦ hx
  refine ⟨le_rfl, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num,
    hpoly, huniq, hτ, ?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withReplacementERW (fun _ ↦ 2)
      (fun _ _ ↦ by decide) (p := 7 / 8) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hf_mem
    have h2 := (thm_main_2.{0, 0, 0} (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num)
      hf_mem hERW (xStar := 0) ⟨by norm_num, by norm_num⟩ huniq (by rw [hτ]; norm_num)).1
      (by rw [hτ]; norm_num)
    rw [hτ] at h2
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, h2⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withoutReplacementERW (n₀ := 2) (by decide)
      (fun _ ↦ 2) (fun n hn ↦ ⟨by decide, hn⟩) (p := 7 / 8) (q := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hf_mem
    have h5 := thm_main_5 (k := 2) (by decide) (by norm_num) (by norm_num) hf_mem hERW
      (xStar := 0) ⟨by norm_num, by norm_num⟩ huniq
    have h7 := (thm_main_7.{0, 0, 0} (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num)
      hf_mem hERW (xStar := 0) ⟨by norm_num, by norm_num⟩ huniq (by rw [hτ]; norm_num)).1
      (by rw [hτ]; norm_num)
    rw [hτ] at h7
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, h5, h7⟩

/-- Joint non-vacuity witness for constant `k = 2` in the critical regime `τ = 1/2` (`p = 3/4`,
`f(x) = x`, `q = 1/2`), instantiating `thm_main_2` and `thm_main_7` with limiting law `N(0, 1)`. -/
theorem nonVacuity_const_critical :
    (2 ≤ (2 : ℕ)) ∧ ((3 / 4 : ℝ) ∈ Ioo 0 1 ∧ (3 / 4 : ℝ) ≠ 1 / 2) ∧ ((0 : ℝ) ≠ 1) ∧
    (∀ x : ℝ, driftPoly 2 (3 / 4) (fun t ↦ t) x = x / 2) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly 2 (3 / 4) (fun t ↦ t) x = x ↔ x = 0) ∧
    (1 - deriv (driftPoly 2 (3 / 4) (fun t ↦ t)) 0 = 1 / 2) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin 2 → ℕ)),
      IsWithReplacementERW P ℱ X (fun _ ↦ 2) U (3 / 4) (1 / 2) (fun x ↦ x) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - 0))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin 2 → ℕ)),
      IsWithoutReplacementERW P ℱ X 2 (fun _ ↦ 2) U (3 / 4) (1 / 2) (fun x ↦ x) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - 0))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) := by
  obtain ⟨hpoly_raw, huniq, hτ_raw⟩ := driftPoly_two_id_props (p := 3 / 4) (by norm_num)
  have hpoly : ∀ x : ℝ, driftPoly 2 (3 / 4) (fun t ↦ t) x = x / 2 := fun x ↦ by
    rw [hpoly_raw x]; ring
  have hτ : 1 - deriv (driftPoly 2 (3 / 4) (fun t ↦ t)) 0 = 1 / 2 := by rw [hτ_raw]; norm_num
  have hf_mem : ∀ x ∈ Icc (0 : ℝ) 1, (fun t : ℝ ↦ t) x ∈ Icc (0 : ℝ) 1 := fun _ hx ↦ hx
  have hvar : (1 - (0 : ℝ) ^ 2).toNNReal = 1 := by ext; norm_num
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (1 - (0 : ℝ) ^ 2).toNNReal) (gaussianReal 0 1) := by
    rw [hvar]; exact hasLaw_id_gaussianReal 1
  refine ⟨le_rfl, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num,
    hpoly, huniq, hτ, ?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withReplacementERW (fun _ ↦ 2)
      (fun _ _ ↦ by decide) (p := 3 / 4) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hf_mem
    have h2 := (thm_main_2.{0, 0, 0} (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num)
      hf_mem hERW (xStar := 0) ⟨by norm_num, by norm_num⟩ huniq (by rw [hτ]; norm_num)).2.1 hτ hZ
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, h2⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withoutReplacementERW (n₀ := 2) (by decide)
      (fun _ ↦ 2) (fun n hn ↦ ⟨by decide, hn⟩) (p := 3 / 4) (q := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hf_mem
    have h7 := (thm_main_7.{0, 0, 0} (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num)
      hf_mem hERW (xStar := 0) ⟨by norm_num, by norm_num⟩ huniq (by rw [hτ]; norm_num)).2.1 hτ hZ
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, h7⟩

/-- Joint non-vacuity witness for constant `k = 2` in the supercritical regime `τ = 3/2 > 1/2`
(`p = 3/4`, `f(x) = 1 - x`, `q = 1/2`), verifying `(C1)` via `example_anti_linear_C1` and
instantiating `prop_main_1`, `thm_main_2_of_C`, `thm_main_5`, and `thm_main_7_of_criteria` with
limiting law `N(0, 1/2)`. -/
theorem nonVacuity_const_supercritical_C1 :
    let f : ℝ → ℝ := fun x ↦ 1 - x
    (2 ≤ (2 : ℕ)) ∧ ((3 / 4 : ℝ) ∈ Ioo 0 1 ∧ (3 / 4 : ℝ) ≠ 1 / 2) ∧ (f 0 ≠ f 1) ∧
    (1 / 2 < (3 / 4 : ℝ) ∧
      (∀ i ∈ Finset.Icc (1 : ℕ) 2, f ((i : ℝ) / 2) ≤ f (((i - 1 : ℕ) : ℝ) / 2)) ∧
      (∃ i ∈ Finset.Icc (1 : ℕ) 2, f ((i : ℝ) / 2) < f (((i - 1 : ℕ) : ℝ) / 2))) ∧
    (∀ x : ℝ, driftPoly 2 (3 / 4) f x = -(1 / 2) * x) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly 2 (3 / 4) f x = x ↔ x = 0) ∧
    (1 - deriv (driftPoly 2 (3 / 4) f) 0 = 3 / 2) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin 2 → ℕ)),
      IsWithReplacementERW P ℱ X (fun _ ↦ 2) U (3 / 4) (1 / 2) f ∧
      (∃ xStar ∈ Ioo (-1 : ℝ) 1,
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - 0))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (1 / 2 : ℝ≥0))) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin 2 → ℕ)),
      IsWithoutReplacementERW P ℱ X 2 (fun _ ↦ 2) U (3 / 4) (1 / 2) f ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - 0))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (1 / 2 : ℝ≥0))) := by
  have hexC := example_anti_linear_C1 (k := 2) (by decide) (p := 3 / 4) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [one_mul] at hexC
  rcases hexC with ⟨hf_mem, _, hC1⟩
  have hpoly : ∀ x : ℝ, driftPoly 2 (3 / 4) (fun t ↦ 1 - t) x = -(1 / 2) * x := fun x ↦ by
    rw [driftPoly_two_one_sub]; ring
  have huniq : ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly 2 (3 / 4) (fun t ↦ 1 - t) x = x ↔ x = 0 :=
    fun x _ ↦ by rw [hpoly x]; constructor <;> intro hx <;> linarith
  have hderiv : deriv (driftPoly 2 (3 / 4) (fun t ↦ 1 - t)) 0 = -(1 / 2) := by
    rw [show driftPoly 2 (3 / 4) (fun t ↦ 1 - t) = fun x ↦ -(1 / 2 : ℝ) * x from funext hpoly]
    exact deriv_mul_const_id (-(1 / 2)) 0
  have hτ : 1 - deriv (driftPoly 2 (3 / 4) (fun t ↦ 1 - t)) 0 = 3 / 2 := by rw [hderiv]; norm_num
  have hvar : ((1 - (0 : ℝ) ^ 2) / (2 * (3 / 2 : ℝ) - 1)).toNNReal = (1 / 2 : ℝ≥0) := by
    ext; norm_num
  have hZ : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 ((1 - (0 : ℝ) ^ 2) / (2 * (3 / 2 : ℝ) - 1)).toNNReal)
      (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
    rw [hvar]; exact hasLaw_id_gaussianReal (1 / 2)
  refine ⟨le_rfl, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num,
    hC1, hpoly, huniq, hτ, ?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withReplacementERW (fun _ ↦ 2)
      (fun _ _ ↦ by decide) (p := 3 / 4) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hf_mem
    have hp1 := prop_main_1 (k := 2) (by decide) (by norm_num) (by norm_num) hf_mem hERW
      (Or.inl hC1)
    obtain ⟨xStar, _, hx_uniq, _, hfluct⟩ := thm_main_2_of_C.{0, 0, 0} (k := 2) (by decide)
      (by norm_num) (by norm_num) hf_mem hERW (Or.inl hC1)
    have hx0 : xStar = 0 :=
      ((hx_uniq 0 ⟨by norm_num, by norm_num⟩).mp
        ((huniq 0 ⟨by norm_num, by norm_num⟩).mpr rfl)).symm
    subst hx0
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, hp1,
      hfluct.2.2 (by rw [hτ]; norm_num) (by rw [hτ]; exact hZ)⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withoutReplacementERW (n₀ := 2) (by decide)
      (fun _ ↦ 2) (fun n hn ↦ ⟨by decide, hn⟩) (p := 3 / 4) (q := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hf_mem
    have h5 := thm_main_5 (k := 2) (by decide) (by norm_num) (by norm_num) hf_mem hERW
      (xStar := 0) ⟨by norm_num, by norm_num⟩ huniq
    have hanti : StrictAntiOn (driftPoly 2 (3 / 4) (fun t ↦ 1 - t)) (Icc (-1 : ℝ) 1) :=
      fun x _ y _ hxy ↦ by rw [hpoly x, hpoly y]; linarith
    obtain ⟨xStar, _, hx_uniq, _, hfluct⟩ := thm_main_7_of_criteria.{0, 0, 0} (k := 2) (by decide)
      (by norm_num) (by norm_num) (by norm_num) hf_mem hERW (Or.inl hanti)
    have hx0 : xStar = 0 :=
      ((hx_uniq 0 ⟨by norm_num, by norm_num⟩).mp
        ((huniq 0 ⟨by norm_num, by norm_num⟩).mpr rfl)).symm
    subst hx0
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, h5,
      hfluct.2.2 (by rw [hτ]; norm_num) (by rw [hτ]; exact hZ)⟩

/-- Joint non-vacuity witness for exponential reinforcement `f(x) = (1/4) exp(x)` with `k = 2`,
`p = 3/4`, `q = 1/2`, verifying `1/4 ≤ exp(-1)` via `Real.add_one_lt_exp`, `(D1)` via
`example_exp_D1`, and instantiating `prop_main_2`, `thm_main_2_of_D`, and
`thm_main_7_of_criteria`. -/
theorem nonVacuity_const_exp_D1 :
    let f : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * Real.exp x
    (2 ≤ (2 : ℕ)) ∧ ((3 / 4 : ℝ) ∈ Ioo 0 1 ∧ (3 / 4 : ℝ) ≠ 1 / 2) ∧ (f 0 ≠ f 1) ∧
    ((∀ j ∈ Finset.range (2 - 1),
        2 * f (((j : ℝ) + 1) / 2) ≤ f (((j : ℝ) + 2) / 2) + f ((j : ℝ) / 2)) ∧
      (∃ j ∈ Finset.range (2 - 1),
        2 * f (((j : ℝ) + 1) / 2) < f (((j : ℝ) + 2) / 2) + f ((j : ℝ) / 2))) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin 2 → ℕ)),
      IsWithReplacementERW P ℱ X (fun _ ↦ 2) U (3 / 4) (1 / 2) f ∧
      (∃ xStar ∈ Ioo (-1 : ℝ) 1,
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar)) ∧
      (∃ xStar ∈ Ioo (-1 : ℝ) 1,
        (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly 2 (3 / 4) f x = x ↔ x = xStar) ∧
        0 < 1 - deriv (driftPoly 2 (3 / 4) f) xStar ∧
        ConstantERWFluctuations P X xStar (1 - deriv (driftPoly 2 (3 / 4) f) xStar))) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin 2 → ℕ)),
      IsWithoutReplacementERW P ℱ X 2 (fun _ ↦ 2) U (3 / 4) (1 / 2) f ∧
      (∃ xStar ∈ Ioo (-1 : ℝ) 1,
        (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly 2 (3 / 4) f x = x ↔ x = xStar) ∧
        0 < 1 - deriv (driftPoly 2 (3 / 4) f) xStar ∧
        ConstantERWFluctuations P X xStar (1 - deriv (driftPoly 2 (3 / 4) f) xStar))) := by
  have hexp_lb : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have h := Real.add_one_lt_exp (x := -(1 / 2 : ℝ)) (by norm_num)
    have h2 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by linarith
    have hexp : Real.exp (-1 : ℝ) = Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  obtain ⟨hf_mem, _, hD_le, hD_lt⟩ := example_exp_D1 (k := 2) (by decide) (p := 3 / 4)
    (c := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hexp_lb
  have hne : (1 / 4 : ℝ) * Real.exp 0 ≠ (1 / 4 : ℝ) * Real.exp 1 := by
    have h1 : Real.exp 0 < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hconv : StrictConvexOn ℝ (Icc (-1 : ℝ) 1)
      (driftPoly 2 (3 / 4) (fun x ↦ (1 / 4 : ℝ) * Real.exp x)) := by
    have hcont : Continuous (driftPoly 2 (3 / 4) (fun x ↦ (1 / 4 : ℝ) * Real.exp x)) := by
      rw [show driftPoly 2 (3 / 4) (fun x ↦ (1 / 4 : ℝ) * Real.exp x) = fun x ↦
          (Polynomial.bernsteinOperator 2
            (fun y ↦ 2 * reinforcementProb (3 / 4) (fun x ↦ (1 / 4 : ℝ) * Real.exp x) y - 1)).eval
              ((1 + x) / 2) from funext (driftPoly_eq_bernsteinOperator _ _ _)]
      fun_prop
    refine strictConvexOn_of_deriv2_pos (convex_Icc (-1 : ℝ) 1) hcont.continuousOn fun x _ ↦ ?_
    change 0 < deriv (deriv (driftPoly 2 (3 / 4) (fun x ↦ (1 / 4 : ℝ) * Real.exp x))) x
    rw [(hasDerivAt_deriv_driftPoly (k := 2) (by decide) (3 / 4)
      (fun x ↦ (1 / 4 : ℝ) * Real.exp x) x).deriv]
    obtain ⟨j, hj, hjt⟩ := hD_lt
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [Nat.reduceSub, Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_ofNat,
      Nat.choose_self, Nat.cast_one, pow_zero, mul_one, zero_div] at hjt ⊢
    norm_num at hjt ⊢
    linarith
  refine ⟨le_rfl, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, hne, ⟨hD_le, hD_lt⟩, ?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withReplacementERW (fun _ ↦ 2)
      (fun _ _ ↦ by decide) (p := 3 / 4) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hf_mem
    have hp2 := prop_main_2 (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num)
      hf_mem hERW (Or.inl ⟨hD_le, hD_lt⟩)
    have h2 := thm_main_2_of_D (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num)
      hf_mem hERW (Or.inl ⟨hD_le, hD_lt⟩)
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, hp2, h2⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withoutReplacementERW (n₀ := 2) (by decide)
      (fun _ ↦ 2) (fun n hn ↦ ⟨by decide, hn⟩) (p := 3 / 4) (q := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hf_mem
    have h7 := thm_main_7_of_criteria (k := 2) (by decide) (by norm_num) (by norm_num)
      (by norm_num) hf_mem hERW (Or.inr (Or.inl (Or.inl hconv)))
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, h7⟩

/-- Joint non-vacuity witness for constant `k = 2` under contraction `(E1)` (`p = 5/8`,
`f(x) = x`, `q = 1/2`, `τ = 3/4 > 1/2`), instantiating `prop_main_3` and `thm_main_2_of_E` with
limiting law `N(0, 2)`. -/
theorem nonVacuity_const_contraction_E1 :
    (2 ≤ (2 : ℕ)) ∧ ((5 / 8 : ℝ) ∈ Ioo 0 1 ∧ (5 / 8 : ℝ) ≠ 1 / 2) ∧ ((0 : ℝ) ≠ 1) ∧
    (1 / 2 < (5 / 8 : ℝ) ∧ (5 / 8 : ℝ) < 1 / 2 + 1 / (2 * (2 : ℝ)) ∧
      (1 : ℝ) < (5 / 8 : ℝ) / (2 * (5 / 8) - 1)) ∧
    (∀ x : ℝ, driftPoly 2 (5 / 8) (fun t ↦ t) x = (1 / 4) * x) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, driftPoly 2 (5 / 8) (fun t ↦ t) x = x ↔ x = 0) ∧
    (1 - deriv (driftPoly 2 (5 / 8) (fun t ↦ t)) 0 = 3 / 4) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin 2 → ℕ)),
      IsWithReplacementERW P ℱ X (fun _ ↦ 2) U (5 / 8) (1 / 2) (fun x ↦ x) ∧
      (∃ xStar ∈ Ioo (-1 : ℝ) 1,
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - 0))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (2 : ℝ≥0))) := by
  obtain ⟨hpoly_raw, huniq, hτ_raw⟩ := driftPoly_two_id_props (p := 5 / 8) (by norm_num)
  have hpoly : ∀ x : ℝ, driftPoly 2 (5 / 8) (fun t ↦ t) x = (1 / 4) * x := fun x ↦ by
    rw [hpoly_raw x]; norm_num
  have hτ : 1 - deriv (driftPoly 2 (5 / 8) (fun t ↦ t)) 0 = 3 / 4 := by rw [hτ_raw]; norm_num
  have hE1 : 1 / 2 < (5 / 8 : ℝ) ∧ (5 / 8 : ℝ) < 1 / 2 + 1 / (2 * (2 : ℝ)) ∧
      (1 : ℝ) < (5 / 8 : ℝ) / (2 * (5 / 8) - 1) := by norm_num
  have hf_mem : ∀ x ∈ Icc (0 : ℝ) 1, (fun t : ℝ ↦ t) x ∈ Icc (0 : ℝ) 1 := fun _ hx ↦ hx
  have hvar : ((1 - (0 : ℝ) ^ 2) / (2 * (3 / 4 : ℝ) - 1)).toNNReal = (2 : ℝ≥0) := by
    ext; norm_num
  have hZ : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 ((1 - (0 : ℝ) ^ 2) / (2 * (3 / 4 : ℝ) - 1)).toNNReal)
      (gaussianReal 0 (2 : ℝ≥0)) := by
    rw [hvar]; exact hasLaw_id_gaussianReal 2
  obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withReplacementERW (fun _ ↦ 2)
    (fun _ _ ↦ by decide) (p := 5 / 8) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hf_mem
  have hp3 := prop_main_3 (k := 2) (by decide) (by norm_num) (by norm_num) hf_mem hERW (Or.inl hE1)
  obtain ⟨xStar, _, hx_uniq, _, hfluct⟩ := thm_main_2_of_E.{0, 0, 0} (k := 2) (by decide)
    (by norm_num) (by norm_num) hf_mem hERW (Or.inl hE1)
  have hx0 : xStar = 0 :=
    ((hx_uniq 0 ⟨by norm_num, by norm_num⟩).mp ((huniq 0 ⟨by norm_num, by norm_num⟩).mpr rfl)).symm
  subst hx0
  have hclt := hfluct.2.2 (by rw [hτ]; norm_num) (by rw [hτ]; exact hZ)
  exact ⟨le_rfl, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num,
    hE1, hpoly, huniq, hτ, Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, hp3, hclt⟩

/-! ### Growing Sample Size (`k(n) = n` and `k(n) = max 1 ⌊n^(1/4)⌋`) Witnesses -/

/-- Joint non-vacuity witness for linearly growing `k(n) = n` (`α = 1`) in the subcritical regime
`τ = 1/4 < 1/2` (`p = 7/8`, `f(x) = x`, `q = 1/2`), verifying `IsTheta` and `DriftBiasDecay` and
instantiating `thm_main_4_lt_half_of_decay`, `thm_main_6`, and `thm_main_8`. -/
theorem nonVacuity_growing_linear_subcritical :
    let k : ℕ → ℕ := fun n ↦ n
    (∀ n ≥ 1, 1 ≤ k n ∧ k n ≤ n) ∧
    ((7 / 8 : ℝ) ∈ Ioo 0 1 ∧ (7 / 8 : ℝ) ≠ 1 / 2) ∧ ((0 : ℝ) ≠ 1) ∧
    IsTheta (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ (1 : ℝ)) ∧
    DriftBiasDecay 1 (1 / 4) (fun n ↦ (k n : ℝ)⁻¹) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin (k n) → ℕ)),
      IsWithReplacementERW P ℱ X k U (7 / 8) (1 / 2) (fun x ↦ x) ∧
      ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) * (walkPosition X n ω / n - 0))
          atTop (𝓝 (W ω))) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin (k n) → ℕ)),
      IsWithoutReplacementERW P ℱ X 1 k U (7 / 8) (1 / 2) (fun x ↦ x) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 0)) ∧
      ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) * (walkPosition X n ω / n - 0))
          atTop (𝓝 (W ω))) := by
  let k : ℕ → ℕ := fun n ↦ n
  have hf_mem : ∀ x ∈ Icc (0 : ℝ) 1, (fun t : ℝ ↦ t) x ∈ Icc (0 : ℝ) 1 := fun _ hx ↦ hx
  have hf_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ ↦ x) 1 (Icc 0 1) t :=
    fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt
  have hf'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Icc 0 1) t :=
    fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
  have huniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb (7 / 8) (fun t ↦ t) x = x ↔ x = 1 / 2 :=
    reinforcementProb_id_fixedPoint (by norm_num)
  have hτ : 1 - (2 * (7 / 8 : ℝ) - 1) * 1 = 1 / 4 := by norm_num
  have hy : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  have hΘ := isTheta_natCast_self
  obtain ⟨hb_decay, hF4⟩ := driftBiasDecay_of_isTheta_rpow 1 (τ := 1 / 4) (α := 1)
    (by norm_num) ⟨fun _ ↦ by norm_num, fun h ↦ by linarith⟩ hΘ
  refine ⟨fun n hn ↦ ⟨hn, le_rfl⟩, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num,
    hΘ, hb_decay, ?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withReplacementERW k (fun n hn ↦ hn)
      (p := 7 / 8) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf_mem
    have h4 := thm_main_4_lt_half_of_decay (fun n hn ↦ hn) tendsto_id (by norm_num) (by norm_num)
      (by norm_num) hf_mem hf_d hf'_d continuousOn_const hERW (xStar := 1 / 2)
      ⟨by norm_num, by norm_num⟩ huniq (by rw [hτ]; norm_num) (by rw [hτ]; norm_num)
      (by rw [hτ]; exact hb_decay)
    rw [hτ, hy] at h4
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, h4⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withoutReplacementERW (n₀ := 1) le_rfl k
      (fun n hn ↦ ⟨hn, le_rfl⟩) (p := 7 / 8) (q := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hf_mem
    have h6 := thm_main_6 (n₀ := 1) le_rfl (fun n hn ↦ ⟨hn, le_rfl⟩) (by norm_num) (by norm_num)
      continuousOn_id hf_mem (Or.inl ⟨_, _, hf_d, hf'_d, continuousOn_const, hF4⟩) hERW
      (xStar := 1 / 2) ⟨by norm_num, by norm_num⟩ huniq
    rw [hy] at h6
    have h8 := (thm_main_8.{0, 0, 0} (n₀ := 1) le_rfl (fun n hn ↦ ⟨hn, le_rfl⟩) tendsto_id
      (by norm_num) (by norm_num) (by norm_num) hf_mem hf_d hf'_d continuousOn_const hERW
      (xStar := 1 / 2) ⟨by norm_num, by norm_num⟩ huniq (by rw [hτ]; norm_num)
      (by rw [hτ]; exact hb_decay) hF4).1 (by rw [hτ]; norm_num)
    rw [hτ, hy] at h8
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, h6, h8⟩

/-- Joint non-vacuity witness for linearly growing `k(n) = n` (`α = 1`) in the critical regime
`τ = 1/2` (`p = 3/4`, `f(x) = x`, `q = 1/2`), instantiating `cor_main_1` and `thm_main_8` with
limiting law `N(0, 1)`. -/
theorem nonVacuity_growing_linear_critical :
    let k : ℕ → ℕ := fun n ↦ n
    (∀ n ≥ 1, 1 ≤ k n ∧ k n ≤ n) ∧
    ((3 / 4 : ℝ) ∈ Ioo 0 1 ∧ (3 / 4 : ℝ) ≠ 1 / 2) ∧ ((0 : ℝ) ≠ 1) ∧
    IsTheta (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ (1 : ℝ)) ∧
    DriftBiasDecay 1 (1 / 2) (fun n ↦ (k n : ℝ)⁻¹) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin (k n) → ℕ)),
      IsWithReplacementERW P ℱ X k U (3 / 4) (1 / 2) (fun x ↦ x) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - 0))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin (k n) → ℕ)),
      IsWithoutReplacementERW P ℱ X 1 k U (3 / 4) (1 / 2) (fun x ↦ x) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) * (walkPosition X n ω / n - 0))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) := by
  let k : ℕ → ℕ := fun n ↦ n
  have hf_mem : ∀ x ∈ Icc (0 : ℝ) 1, (fun t : ℝ ↦ t) x ∈ Icc (0 : ℝ) 1 := fun _ hx ↦ hx
  have hf_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ ↦ x) 1 (Icc 0 1) t :=
    fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt
  have hf'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Icc 0 1) t :=
    fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
  have huniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb (3 / 4) (fun t ↦ t) x = x ↔ x = 1 / 2 :=
    reinforcementProb_id_fixedPoint (by norm_num)
  have hτ : 1 - (2 * (3 / 4 : ℝ) - 1) * 1 = 1 / 2 := by norm_num
  have hy : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  have hΘ := isTheta_natCast_self
  obtain ⟨hb_decay, hF4⟩ := driftBiasDecay_of_isTheta_rpow 1 (τ := 1 / 2) (α := 1)
    (by norm_num) ⟨fun _ ↦ by norm_num, fun h ↦ by linarith⟩ hΘ
  have hvar : (4 * (1 / 2 : ℝ) * (1 - 1 / 2)).toNNReal = 1 := by ext; norm_num
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (4 * (1 / 2 : ℝ) * (1 - 1 / 2)).toNNReal)
      (gaussianReal 0 1) := by
    rw [hvar]; exact hasLaw_id_gaussianReal 1
  refine ⟨fun n hn ↦ ⟨hn, le_rfl⟩, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num,
    hΘ, hb_decay, ?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withReplacementERW k (fun n hn ↦ hn)
      (p := 3 / 4) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf_mem
    have hc := (cor_main_1.{0, 0, 0} (fun n hn ↦ hn) (by norm_num) (by norm_num) (by norm_num)
      hf_mem hf_d hf'_d continuousOn_const hERW (xStar := 1 / 2) ⟨by norm_num, by norm_num⟩
      huniq (by rw [hτ]; norm_num) (α := 1) ⟨fun _ ↦ by rw [hτ]; norm_num, fun h ↦ by linarith⟩
      hΘ).2.1 hτ hZ
    rw [hy] at hc
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, hc⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withoutReplacementERW (n₀ := 1) le_rfl k
      (fun n hn ↦ ⟨hn, le_rfl⟩) (p := 3 / 4) (q := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hf_mem
    have h8 := (thm_main_8.{0, 0, 0} (n₀ := 1) le_rfl (fun n hn ↦ ⟨hn, le_rfl⟩) tendsto_id
      (by norm_num) (by norm_num) (by norm_num) hf_mem hf_d hf'_d continuousOn_const hERW
      (xStar := 1 / 2) ⟨by norm_num, by norm_num⟩ huniq (by rw [hτ]; norm_num)
      (by rw [hτ]; exact hb_decay) hF4).2.1 hτ hZ
    rw [hy] at h8
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, h8⟩

/-- Joint non-vacuity witness for linearly growing `k(n) = n` (`α = 1`) in the supercritical regime
`τ = 3/2 > 1/2` (`p = 3/4`, `f(x) = 1 - x`, `q = 1/2`), verifying `(G1)`, `IsTheta`, and
`DriftBiasDecay`, and instantiating `cor_main_1` and `thm_main_8_of_criteria` with `N(0, 1/2)`. -/
theorem nonVacuity_growing_linear_supercritical :
    let k : ℕ → ℕ := fun n ↦ n
    let f : ℝ → ℝ := fun x ↦ 1 - x
    (∀ n ≥ 1, 1 ≤ k n ∧ k n ≤ n) ∧
    ((3 / 4 : ℝ) ∈ Ioo 0 1 ∧ (3 / 4 : ℝ) ≠ 1 / 2) ∧ (f 0 ≠ f 1) ∧
    (1 / 2 < (3 / 4 : ℝ) ∧ StrictAntiOn f (Icc 0 1)) ∧
    IsTheta (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ (1 : ℝ)) ∧
    DriftBiasDecay 1 (3 / 2) (fun n ↦ (k n : ℝ)⁻¹) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin (k n) → ℕ)),
      IsWithReplacementERW P ℱ X k U (3 / 4) (1 / 2) f ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - 0))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (1 / 2 : ℝ≥0))) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin (k n) → ℕ)),
      IsWithoutReplacementERW P ℱ X 1 k U (3 / 4) (1 / 2) f ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n * (walkPosition X n ω / n - 0))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (1 / 2 : ℝ≥0))) := by
  let k : ℕ → ℕ := fun n ↦ n
  let f : ℝ → ℝ := fun x ↦ 1 - x
  have hf_mem : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hf_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (-1) (Icc 0 1) t := fun t _ ↦
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring) |>.hasDerivWithinAt
  have hf'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun _ : ℝ ↦ (-1 : ℝ)) 0 (Icc 0 1) t :=
    fun t _ ↦ (hasDerivAt_const t (-1 : ℝ)).hasDerivWithinAt
  have hG1 : 1 / 2 < (3 / 4 : ℝ) ∧ StrictAntiOn f (Icc 0 1) :=
    ⟨by norm_num, fun _ _ _ _ hxy ↦ by dsimp [f]; linarith⟩
  have huniq : ∀ x ∈ Icc (0 : ℝ) 1, reinforcementProb (3 / 4) f x = x ↔ x = 1 / 2 := fun x _ ↦ by
    rw [reinforcementProb_apply]; dsimp [f]; constructor <;> intro hx <;> linarith
  have hτ : 1 - (2 * (3 / 4 : ℝ) - 1) * (-1) = 3 / 2 := by norm_num
  have hy : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  have hΘ := isTheta_natCast_self
  obtain ⟨hb_decay, hF4⟩ := driftBiasDecay_of_isTheta_rpow 1 (τ := 3 / 2) (α := 1)
    (by norm_num) ⟨fun h ↦ by linarith, fun _ ↦ by norm_num⟩ hΘ
  have hvar : (4 * (1 / 2 : ℝ) * (1 - 1 / 2) / (2 * (3 / 2 : ℝ) - 1)).toNNReal =
      (1 / 2 : ℝ≥0) := by ext; norm_num
  have hZ : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 (4 * (1 / 2 : ℝ) * (1 - 1 / 2) / (2 * (3 / 2 : ℝ) - 1)).toNNReal)
      (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
    rw [hvar]; exact hasLaw_id_gaussianReal (1 / 2)
  refine ⟨fun n hn ↦ ⟨hn, le_rfl⟩, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num,
    hG1, hΘ, hb_decay, ?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withReplacementERW k (fun n hn ↦ hn)
      (p := 3 / 4) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf_mem
    have hc := (cor_main_1.{0, 0, 0} (fun n hn ↦ hn) (by norm_num) (by norm_num) (by norm_num)
      hf_mem hf_d hf'_d continuousOn_const hERW (xStar := 1 / 2) ⟨by norm_num, by norm_num⟩
      huniq (by rw [hτ]; norm_num) (α := 1) ⟨fun h ↦ by linarith, fun _ ↦ by norm_num⟩
      hΘ).2.2 (by rw [hτ]; norm_num) (by rw [hτ]; exact hZ)
    rw [hy] at hc
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, hc⟩
  · obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withoutReplacementERW (n₀ := 1) le_rfl k
      (fun n hn ↦ ⟨hn, le_rfl⟩) (p := 3 / 4) (q := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hf_mem
    obtain ⟨xStar, _, hx_uniq, _, hfluct⟩ := thm_main_8_of_criteria.{0, 0, 0} (n₀ := 1) le_rfl
      (fun n hn ↦ ⟨hn, le_rfl⟩) tendsto_id (by norm_num) (by norm_num) (by norm_num) hf_mem hf_d
      hf'_d continuousOn_const hERW hF4 (Or.inl (Or.inl hG1))
    have hx_half : xStar = 1 / 2 :=
      ((hx_uniq (1 / 2) ⟨by norm_num, by norm_num⟩).mp
        ((huniq (1 / 2) ⟨by norm_num, by norm_num⟩).mpr rfl)).symm
    subst hx_half
    have hclt := (hfluct (by rw [hτ]; exact hb_decay)).2.2 (by rw [hτ]; norm_num)
      (by rw [hτ]; exact hZ)
    rw [hy] at hclt
    exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, hclt⟩

/-- Joint non-vacuity witness for sub-square-root growth `k(n) = max 1 ⌊n^(1/4)⌋` (`α = 1/4`)
with non-`C^1` Hölder-`1/2` reinforcement `f(x) = √x` (`p = 1/4`, `q = 1/2`), verifying `IsTheta`,
`GrowingSampleRegime` via `(F2)`, Criterion `\eqref{series_convergence_criterion_8}` via
`criterion_8_of_isTheta_rpow`, `(G1)`, and instantiating `thm_main_6_of_criteria`. -/
theorem nonVacuity_growing_subsqrt_holder_criterion8 :
    let k : ℕ → ℕ := fun n ↦ max 1 ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    (∀ n ≥ 1, 1 ≤ k n ∧ k n ≤ n) ∧
    ((1 / 4 : ℝ) ∈ Ioo 0 1 ∧ (1 / 4 : ℝ) ≠ 1 / 2) ∧ (Real.sqrt 0 ≠ Real.sqrt 1) ∧
    IsTheta (fun n ↦ (k n : ℝ)) (fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)) ∧
    GrowingSampleRegime k Real.sqrt ∧
    Summable (fun n : ℕ ↦ Real.exp ((k n : ℝ) ^ 2 / n) * (k n : ℝ) ^ 2 / (n : ℝ) ^ 2) ∧
    ((1 / 4 : ℝ) < 1 / 2 ∧ StrictMonoOn Real.sqrt (Icc 0 1)) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin (k n) → ℕ)),
      IsWithoutReplacementERW P ℱ X 1 k U (1 / 4) (1 / 2) Real.sqrt ∧
      ∃ xStar ∈ Ioo (0 : ℝ) 1,
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 (2 * xStar - 1))) := by
  let k : ℕ → ℕ := fun n ↦ max 1 ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hk : ∀ n ≥ 1, 1 ≤ k n ∧ k n ≤ n := fun _ hn ↦ subsqrt_bounds hn
  have hΘ := subsqrt_isTheta
  have hcrit8 := criterion_8_of_isTheta_rpow (α := 1 / 4) (by norm_num) (by norm_num) hΘ
  have hRegime : GrowingSampleRegime k Real.sqrt := by
    rw [growingSampleRegime_def]
    exact Or.inr (Or.inl ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num,
      fun _ hu _ hv ↦ sqrt_half_holder hu hv, summable_subsqrt_holder_series⟩)
  have hG1 : (1 / 4 : ℝ) < 1 / 2 ∧ StrictMonoOn Real.sqrt (Icc 0 1) :=
    ⟨by norm_num, fun _ hu _ _ huv ↦ Real.sqrt_lt_sqrt hu.1 huv⟩
  have hf_mem : ∀ x ∈ Icc (0 : ℝ) 1, Real.sqrt x ∈ Icc (0 : ℝ) 1 := fun _ hx ↦
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hx.2⟩
  refine ⟨hk, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num,
    hΘ, hRegime, hcrit8, hG1, ?_⟩
  obtain ⟨Ω, mΩ, P, _, ℱ, X, U, hERW⟩ := exists_withoutReplacementERW (n₀ := 1) le_rfl k hk
    (p := 1 / 4) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf_mem
  have h6 := thm_main_6_of_criteria (n₀ := 1) le_rfl hk (by norm_num) (by norm_num) (by norm_num)
    Real.continuous_sqrt.continuousOn hf_mem (Or.inr ⟨hRegime, hcrit8⟩) hERW (Or.inl (Or.inr hG1))
  exact ⟨Ω, mΩ, P, inferInstance, ℱ, X, U, hERW, h6⟩

/-! ### Equivalence with Mathlib's `Asymptotics.IsTheta` -/

/-- The paper's strict two-sided asymptotic order `IsTheta a b` implies Mathlib's
`Asymptotics.IsTheta atTop a b`. -/
theorem IsTheta.asymptotics_isTheta {a b : ℕ → ℝ} (h : IsTheta a b) :
    Asymptotics.IsTheta atTop a b := by
  rw [isTheta_def] at h
  obtain ⟨C₁, C₂, hC₁, _, h_ev⟩ := h
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨C₂, h_ev.mono fun n hn ↦ ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨C₁⁻¹, h_ev.mono fun n hn ↦ ?_⟩⟩
  · simpa only [Real.norm_eq_abs] using hn.2.le
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |b n| = C₁⁻¹ * (C₁ * |b n|) := by field_simp [hC₁.ne']
      _ ≤ C₁⁻¹ * |a n| := mul_le_mul_of_nonneg_left hn.1.le (inv_nonneg.mpr hC₁.le)

/-- Whenever `b n ≠ 0` eventually, the paper's strict `IsTheta a b` is equivalent to Mathlib's
`Asymptotics.IsTheta atTop a b`. -/
theorem isTheta_iff_asymptotics_isTheta {a b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, b n ≠ 0) :
    IsTheta a b ↔ Asymptotics.IsTheta atTop a b := by
  refine ⟨IsTheta.asymptotics_isTheta, fun h ↦ ?_⟩
  obtain ⟨c₂, hc₂, h₂⟩ := Asymptotics.isBigO_iff'.mp h.1
  obtain ⟨c₁, hc₁, h₁⟩ := Asymptotics.isBigO_iff'.mp h.2
  rw [isTheta_def]
  let C₁ : ℝ := (2 * c₁)⁻¹
  let C₂ : ℝ := max (C₁ + 1) (2 * c₂)
  refine ⟨C₁, C₂, by positivity, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  filter_upwards [hb, h₁, h₂] with n hbn h1n h2n
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1n h2n
  have hbn_pos : 0 < |b n| := abs_pos.mpr hbn
  constructor
  · have hC₁_lt : C₁ < c₁⁻¹ := inv_strictAnti₀ hc₁ (by linarith)
    have hlow : c₁⁻¹ * |b n| ≤ |a n| := by
      rw [inv_mul_eq_div, div_le_iff₀' hc₁]
      exact h1n
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hC₁_lt hbn_pos) hlow
  · have hC₂_gt : c₂ < C₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact lt_of_le_of_lt h2n (mul_lt_mul_of_pos_right hC₂_gt hbn_pos)

/-! ### Genuine `d = 2` Non-Vacuity Witness for Duflo's Theorem 2.2.12 -/

private abbrev SACoord (_ : ℕ) : Type := Bool × Bool

private def saStepPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun _ : Bool × Bool ↦ (4 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    simpa [nsmul_eq_mul] using ENNReal.mul_inv_cancel (a := (4 : ℝ≥0∞)) (by norm_num) (by norm_num))

private def saMeasure : Measure (Π t, SACoord t) :=
  Kernel.trajMeasure (Measure.dirac ((false, false) : SACoord 0))
    (fun _ ↦ Kernel.const _ saStepPMF.toMeasure)

private local instance instIsProbabilityMeasureSaMeasure : IsProbabilityMeasure saMeasure := by
  dsimp only [saMeasure]
  infer_instance

private def saXStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -1]

private def saDrift (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-τ) • (x - saXStar)

private def saCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 4]

private def saNoise (b : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if b.1 then (1 : ℝ) else -1, if b.2 then (2 : ℝ) else -2]

private def saA (τ : ℝ) : ℕ → (Π t, SACoord t) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => saXStar
  | 1, _ => saXStar + WithLp.toLp 2 ![1, 0]
  | n + 2, ω =>
      saA τ (n + 1) ω + ((n + 1 : ℕ) : ℝ)⁻¹ • (saDrift τ (saA τ (n + 1) ω) + saNoise (ω (n + 2)))

private def saB (τ : ℝ) : ℕ → (Π t, SACoord t) → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | n + 1, ω => saDrift τ (saA τ n ω) + saNoise (ω (n + 1))

private lemma saXStar_ne_zero : saXStar ≠ 0 := by
  intro h
  have h0 : saXStar 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congr_arg (fun x ↦ x 0) h
  norm_num [saXStar] at h0

private lemma saXStar_norm_sq : ‖saXStar‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [saXStar]
  norm_num

private lemma saCov_props :
    saCov.trace = 5 ∧ saCov 0 0 = 1 ∧ saCov 1 1 = 4 ∧ saCov 0 0 ≠ saCov 1 1 := by
  refine ⟨?_, by simp [saCov], by simp [saCov], by simp [saCov]⟩
  rw [saCov, Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num

private lemma saNoise_norm_sq (b : Bool × Bool) : ‖saNoise b‖ ^ 2 = 5 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  cases b.1 <;> cases b.2 <;> simp [saNoise] <;> norm_num

private lemma saNoise_norm_rpow_four (b : Bool × Bool) :
    ‖saNoise b‖ ^ ((2 : ℝ) + 2) = 25 := by
  rw [show (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (4 : ℕ) = 2 * 2 by rfl, pow_mul, saNoise_norm_sq]
  norm_num

private lemma saNoise_mean : ∑ b : Bool × Bool, (4 : ℝ)⁻¹ • saNoise b = 0 := by
  ext i
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  fin_cases i <;> simp [saNoise]

private lemma saNoise_cov (i j : Fin 2) :
    ∑ b : Bool × Bool, (4 : ℝ)⁻¹ • (saNoise b i * saNoise b j) = saCov i j := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  fin_cases i <;> fin_cases j <;> simp [saNoise, saCov] <;> norm_num

private lemma sa_map_frestrictLe_next (n : ℕ) :
    saMeasure.map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) =
      (saMeasure.map (Preorder.frestrictLe n)).prod saStepPMF.toMeasure := by
  dsimp only [saMeasure]
  rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, Measure.compProd_const]

private lemma sa_map_next (n : ℕ) :
    saMeasure.map (fun ω : Π t, SACoord t ↦ ω (n + 1)) = saStepPMF.toMeasure := by
  have : IsProbabilityMeasure (saMeasure.map (Preorder.frestrictLe (π := SACoord) n)) :=
    ⟨by rw [Measure.map_apply (Preorder.measurable_frestrictLe n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hf : (fun ω : Π t, SACoord t ↦ ω (n + 1)) =
      Prod.snd ∘ (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) := rfl
  rw [hf, ← Measure.map_map measurable_snd (by fun_prop), sa_map_frestrictLe_next,
    Measure.map_snd_prod, measure_univ, one_smul]

private lemma sa_indep_next (n : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : Π t, SACoord t ↦ ω (n + 1)) inferInstance)
      (Filtration.piLE (X := SACoord) n) saMeasure := by
  rw [Filtration.piLE_eq_comap_frestrictLe, ← IndepFun_iff_Indep]
  have h1 : Measurable (fun ω : Π t, SACoord t ↦ ω (n + 1)) := measurable_pi_apply (n + 1)
  have h2 : Measurable (Preorder.frestrictLe (π := SACoord) n) := Preorder.measurable_frestrictLe n
  rw [indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable]
  have hswap : saMeasure.map (fun ω ↦ (ω (n + 1), Preorder.frestrictLe n ω)) =
      (saMeasure.map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1)))).map Prod.swap := by
    rw [Measure.map_map measurable_swap (by fun_prop)]; rfl
  rw [hswap, sa_map_frestrictLe_next, sa_map_next, Measure.prod_swap]

private lemma sa_condExp_next {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : Bool × Bool → E) (n : ℕ) :
    saMeasure[fun ω ↦ g (ω (n + 1)) | Filtration.piLE (X := SACoord) n] =ᵐ[saMeasure]
      fun _ ↦ ∑ b : Bool × Bool, (4 : ℝ)⁻¹ • g b := by
  have hm₁ : MeasurableSpace.comap (fun ω : Π t, SACoord t ↦ ω (n + 1)) inferInstance ≤
      (inferInstance : MeasurableSpace (Π t, SACoord t)) :=
    (measurable_pi_apply (n + 1)).comap_le
  have hsm : StronglyMeasurable[
      MeasurableSpace.comap (fun ω : Π t, SACoord t ↦ ω (n + 1)) inferInstance]
      (fun ω : Π t, SACoord t ↦ g (ω (n + 1))) :=
    ((measurable_of_countable g).comp (comap_measurable _)).stronglyMeasurable
  have hce := condExp_indep_eq hm₁ ((Filtration.piLE (X := SACoord)).le n) hsm (sa_indep_next n)
  have hint : ∫ ω, g (ω (n + 1)) ∂saMeasure = ∑ b : Bool × Bool, (4 : ℝ)⁻¹ • g b := by
    change ∫ ω, g ((fun ω' : Π t, SACoord t ↦ ω' (n + 1)) ω) ∂saMeasure = _
    rw [← integral_map (measurable_pi_apply (n + 1)).aemeasurable
      (measurable_of_countable g).aestronglyMeasurable, sa_map_next, PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [saStepPMF, ENNReal.toReal_inv]
  filter_upwards [hce] with ω hω
  exact hω.trans hint

private lemma saNoise_stronglyMeasurable (n : ℕ) :
    StronglyMeasurable[Filtration.piLE (X := SACoord) n]
      (fun ω : Π t, SACoord t ↦ saNoise (ω n)) := by
  have hcoord : Measurable (fun x : Π i : Finset.Iic n, SACoord i ↦
      x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) := measurable_pi_apply _
  have hcomp : (fun ω : Π t, SACoord t ↦ saNoise (ω n)) =
      (saNoise ∘ fun x : Π i : Finset.Iic n, SACoord i ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) ∘
        Preorder.frestrictLe n := rfl
  rw [hcomp, Filtration.piLE_eq_comap_frestrictLe]
  exact (((measurable_of_countable saNoise).comp hcoord).comp
    (comap_measurable _)).stronglyMeasurable

private lemma saDrift_continuous (τ : ℝ) : Continuous (saDrift τ) := by
  change Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (-τ) • (x - saXStar)
  fun_prop

private lemma saA_adapted (τ : ℝ) :
    StronglyAdapted (Filtration.piLE (X := SACoord)) (saA τ) := by
  intro n
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ m ih =>
      rcases m with _ | k
      · exact stronglyMeasurable_const
      · have hAprev : StronglyMeasurable[Filtration.piLE (X := SACoord) (k + 2)]
            (saA τ (k + 1)) := ih.mono ((Filtration.piLE (X := SACoord)).mono (Nat.le_succ _))
        have hFprev : StronglyMeasurable[Filtration.piLE (X := SACoord) (k + 2)]
            (fun ω ↦ saDrift τ (saA τ (k + 1) ω)) :=
          (saDrift_continuous τ).comp_stronglyMeasurable hAprev
        exact hAprev.add
          ((hFprev.add (saNoise_stronglyMeasurable (k + 2))).const_smul (((k + 1 : ℕ) : ℝ)⁻¹))

private lemma saB_adapted (τ : ℝ) :
    StronglyAdapted (Filtration.piLE (X := SACoord)) (saB τ) := by
  intro n
  rcases n with _ | m
  · exact stronglyMeasurable_const
  · have hAprev : StronglyMeasurable[Filtration.piLE (X := SACoord) (m + 1)] (saA τ m) :=
      (saA_adapted τ m).mono ((Filtration.piLE (X := SACoord)).mono (Nat.le_succ _))
    exact ((saDrift_continuous τ).comp_stronglyMeasurable hAprev).add
      (saNoise_stronglyMeasurable (m + 1))

private lemma saA_bounded (τ : ℝ) (n : ℕ) : ∃ C : ℝ, ∀ ω, ‖saA τ n ω‖ ≤ C := by
  induction n with
  | zero => exact ⟨‖saXStar‖, fun _ ↦ le_rfl⟩
  | succ m ih =>
      rcases m with _ | k
      · exact ⟨‖saXStar + WithLp.toLp 2 ![1, 0]‖, fun _ ↦ le_rfl⟩
      · obtain ⟨C, hC⟩ := ih
        refine ⟨C + ((k + 1 : ℕ) : ℝ)⁻¹ * (|τ| * (C + ‖saXStar‖) + Real.sqrt 5), fun ω ↦ ?_⟩
        have hnoise : ‖saNoise (ω (k + 2))‖ ≤ Real.sqrt 5 := by
          rw [← Real.sqrt_sq (norm_nonneg _), saNoise_norm_sq]
        have hdrift : ‖saDrift τ (saA τ (k + 1) ω)‖ ≤ |τ| * (C + ‖saXStar‖) := by
          rw [saDrift, norm_smul, Real.norm_eq_abs, abs_neg]
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add (hC ω) le_rfl)) (abs_nonneg τ)
        have hstep : ‖((k + 1 : ℕ) : ℝ)⁻¹ •
              (saDrift τ (saA τ (k + 1) ω) + saNoise (ω (k + 2)))‖ ≤
            ((k + 1 : ℕ) : ℝ)⁻¹ * (|τ| * (C + ‖saXStar‖) + Real.sqrt 5) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add hdrift hnoise)) (by positivity)
        exact (norm_add_le _ _).trans (add_le_add (hC ω) hstep)

private lemma sa_duflo_conclusions {τ : ℝ} (hτ : 0 < τ) :
    (∀ ω, saA τ 1 ω ≠ saXStar) ∧
    StronglyAdapted (Filtration.piLE (X := SACoord)) (saA τ) ∧
    StronglyAdapted (Filtration.piLE (X := SACoord)) (saB τ) ∧
    (∀ n ≥ 1, ∀ ω, saA τ (n + 1) ω = saA τ n ω + (n : ℝ)⁻¹ • saB τ (n + 1) ω) ∧
    (∀ n ≥ 1, saMeasure[saB τ (n + 1) | Filtration.piLE (X := SACoord) n] =ᵐ[saMeasure]
      fun ω ↦ saDrift τ (saA τ n ω)) ∧
    (∀ n ≥ 1, ∀ i j : Fin 2,
      saMeasure[fun ω ↦ (saB τ (n + 1) ω i - saDrift τ (saA τ n ω) i) *
        (saB τ (n + 1) ω j - saDrift τ (saA τ n ω) j) |
          Filtration.piLE (X := SACoord) n] =ᵐ[saMeasure] fun _ ↦ saCov i j) ∧
    (1 / 2 < τ → TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n • (saA τ n ω - saXStar))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ saMeasure)
      (multivariateGaussian 0 ((2 * τ - 1)⁻¹ • saCov))) ∧
    (τ = 1 / 2 → TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) • (saA τ n ω - saXStar))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ saMeasure)
      (multivariateGaussian 0 saCov)) ∧
    (τ < 1 / 2 → ∃ W : (Π t, SACoord t) → EuclideanSpace ℝ (Fin 2), ∀ᵐ ω ∂saMeasure,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ • (saA τ n ω - saXStar)) atTop (𝓝 (W ω))) := by
  let ℱ := Filtration.piLE (X := SACoord)
  have hA1_ne : ∀ ω, saA τ 1 ω ≠ saXStar := fun ω h ↦ by
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    norm_num [saA, saXStar] at h0
  have hA_adapt := saA_adapted τ
  have hB_adapt := saB_adapted τ
  have hAB_rec : ∀ n ≥ 1, ∀ ω, saA τ (n + 1) ω = saA τ n ω + (n : ℝ)⁻¹ • saB τ (n + 1) ω := by
    intro n hn ω
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rfl
  have hcond_mean : ∀ n ≥ 1,
      saMeasure[saB τ (n + 1) | ℱ n] =ᵐ[saMeasure] fun ω ↦ saDrift τ (saA τ n ω) := by
    intro n _
    have hF_sm : StronglyMeasurable[ℱ n] (fun ω ↦ saDrift τ (saA τ n ω)) :=
      (saDrift_continuous τ).comp_stronglyMeasurable (hA_adapt n)
    obtain ⟨C, hC⟩ := saA_bounded τ n
    have hF_int : Integrable (fun ω ↦ saDrift τ (saA τ n ω)) saMeasure :=
      Integrable.of_bound (hF_sm.mono (ℱ.le n)).aestronglyMeasurable (|τ| * (C + ‖saXStar‖))
        (ae_of_all _ fun ω ↦ by
          rw [saDrift, norm_smul, Real.norm_eq_abs, abs_neg]
          exact mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add (hC ω) le_rfl)) (abs_nonneg τ))
    have hξ_int : Integrable (fun ω : Π t, SACoord t ↦ saNoise (ω (n + 1))) saMeasure :=
      Integrable.of_bound
        ((saNoise_stronglyMeasurable (n + 1)).mono (ℱ.le (n + 1))).aestronglyMeasurable
        (Real.sqrt 5) (ae_of_all _ fun ω ↦ by rw [← Real.sqrt_sq (norm_nonneg _), saNoise_norm_sq])
    have hadd := condExp_add hF_int hξ_int (ℱ n)
    have hF_ce : saMeasure[fun ω ↦ saDrift τ (saA τ n ω) | ℱ n] = fun ω ↦ saDrift τ (saA τ n ω) :=
      condExp_of_stronglyMeasurable (ℱ.le n) hF_sm hF_int
    have hξ_ce := sa_condExp_next saNoise n
    rw [saNoise_mean] at hξ_ce
    filter_upwards [hadd, hξ_ce] with ω h1 h2
    have hB_eq : saB τ (n + 1) = (fun ω ↦ saDrift τ (saA τ n ω)) + fun ω ↦ saNoise (ω (n + 1)) :=
      rfl
    rw [hB_eq, h1, Pi.add_apply, hF_ce, h2, add_zero]
  have hcond_cov : ∀ n ≥ 1, ∀ i j : Fin 2,
      saMeasure[fun ω ↦ (saB τ (n + 1) ω i - saDrift τ (saA τ n ω) i) *
        (saB τ (n + 1) ω j - saDrift τ (saA τ n ω) j) | ℱ n] =ᵐ[saMeasure] fun _ ↦ saCov i j := by
    intro n _ i j
    have heq : (fun ω : Π t, SACoord t ↦ (saB τ (n + 1) ω i - saDrift τ (saA τ n ω) i) *
        (saB τ (n + 1) ω j - saDrift τ (saA τ n ω) j)) =
        fun ω ↦ saNoise (ω (n + 1)) i * saNoise (ω (n + 1)) j := by
      ext ω; simp [saB]
    rw [heq]
    simpa only [saNoise_cov i j] using sa_condExp_next (fun b ↦ saNoise b i * saNoise b j) n
  have hF_c2 : ContDiff ℝ 2 (saDrift τ) := (contDiff_id.sub contDiff_const).const_smul (-τ)
  have hF_zero : saDrift τ saXStar = 0 := by simp [saDrift]
  have hF_attr : ∀ x, x ≠ saXStar → ⟪saDrift τ x, x - saXStar⟫ < 0 := fun x hx ↦ by
    rw [saDrift, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖x - saXStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    nlinarith
  have hK_F : 0 < 4 * τ ^ 2 + 1 := by positivity
  have hF_bdd : ∀ x, ‖saDrift τ x‖ ^ 2 ≤ (4 * τ ^ 2 + 1) * (1 + ‖x‖ ^ 2) := fun x ↦ by
    rw [saDrift, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
    have hsub : ‖x - saXStar‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖saXStar‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - ‖saXStar‖), norm_sub_le x saXStar, norm_nonneg (x - saXStar)]
    rw [saXStar_norm_sq] at hsub
    nlinarith [sq_nonneg τ, sq_nonneg ‖x‖]
  have hΓ_bdd : ∀ x : EuclideanSpace ℝ (Fin 2), saCov.trace ≤ 5 * (1 + ‖x‖ ^ 2) := fun x ↦ by
    rw [saCov_props.1]; nlinarith [sq_nonneg ‖x‖]
  have hZ_eq : ∀ n, (fun ω : Π t, SACoord t ↦ ‖saB τ (n + 1) ω - saDrift τ (saA τ n ω)‖ ^
      ((2 : ℝ) + 2)) = fun _ ↦ (25 : ℝ) := fun n ↦ by
    ext ω; simp [saB, saNoise_norm_rpow_four]
  have hZ_int : ∀ n ≥ 1,
      Integrable (fun ω ↦ ‖saB τ (n + 1) ω - saDrift τ (saA τ n ω)‖ ^ ((2 : ℝ) + 2)) saMeasure :=
    fun n _ ↦ by rw [hZ_eq n]; exact integrable_const 25
  have hZ_cond_sup : ∀ᵐ ω ∂saMeasure, ∃ C_Z : ℝ, ∀ n ≥ 1,
      saMeasure[fun ω' ↦ ‖saB τ (n + 1) ω' - saDrift τ (saA τ n ω')‖ ^ ((2 : ℝ) + 2) | ℱ n] ω ≤
        C_Z :=
    ae_of_all _ fun _ ↦ ⟨25, fun n _ ↦ by rw [hZ_eq n, condExp_const (ℱ.le n) (25 : ℝ)]⟩
  have hF_fderiv : fderiv ℝ (saDrift τ) saXStar = (-τ) • ContinuousLinearMap.id ℝ _ :=
    (((hasFDerivAt_id saXStar).sub_const saXStar).const_smul (-τ)).fderiv
  have hduflo := duflo_thm_2_2_12.{0, 0} (P := saMeasure) (𝒢 := ℱ) (A := saA τ) (B := saB τ)
    (F := saDrift τ) (Γ := fun _ ↦ saCov) (xStar := saXStar) (K_F := 4 * τ ^ 2 + 1) (K_Γ := 5)
    (a := 2) (τ := τ) hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov hF_c2 hF_zero hF_attr
    hK_F hF_bdd continuousAt_const (by norm_num) hΓ_bdd (by norm_num) hZ_int hZ_cond_sup hτ
    hF_fderiv
  refine ⟨hA1_ne, hA_adapt, hB_adapt, hAB_rec, hcond_mean, hcond_cov, ?_, ?_, hduflo.2.2⟩
  · intro hgt
    exact hduflo.1 hgt (Z := id) ⟨aemeasurable_id, Measure.map_id⟩
  · intro heq
    exact hduflo.2.1 heq (Z := id) ⟨aemeasurable_id, Measure.map_id⟩

/-- Genuine non-degenerate two-dimensional joint non-vacuity witness for Duflo's multivariate
stochastic approximation theorem (`duflo_thm_2_2_12`) on `EuclideanSpace ℝ (Fin 2)` with nonzero
equilibrium `xStar = ![1, -1]`, non-scalar positive-definite covariance
`Γ₀ = Matrix.diagonal ![1, 4]`, non-equilibrium initial state `A 1 ω ≠ xStar`, and i.i.d.
two-dimensional Rademacher noise constructed via `Kernel.trajMeasure`, instantiating all three
regimes (`τ = 1 > 1/2`, `τ = 1/2`, and `τ = 1/4 < 1/2`). -/
theorem nonVacuity_duflo_thm_2_2_12 :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let Γ₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    (xStar ≠ 0) ∧ (Γ₀.trace = 5 ∧ Γ₀ 0 0 = 1 ∧ Γ₀ 1 1 = 4 ∧ Γ₀ 0 0 ≠ Γ₀ 1 1) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ),
      (∃ A B : ℕ → Ω → EuclideanSpace ℝ (Fin 2),
        (∀ ω, A 1 ω ≠ xStar) ∧
        StronglyAdapted ℱ A ∧ StronglyAdapted ℱ B ∧
        (∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω) ∧
        (∀ n ≥ 1, P[B (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ (-1 : ℝ) • (A n ω - xStar)) ∧
        (∀ n ≥ 1, ∀ i j : Fin 2,
          P[fun ω ↦ (B (n + 1) ω i - ((-1 : ℝ) • (A n ω - xStar)) i) *
            (B (n + 1) ω j - ((-1 : ℝ) • (A n ω - xStar)) j) | ℱ n] =ᵐ[P] fun _ ↦ Γ₀ i j) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n • (A n ω - xStar))
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
          (multivariateGaussian 0 ((2 * (1 : ℝ) - 1)⁻¹ • Γ₀))) ∧
      (∃ A B : ℕ → Ω → EuclideanSpace ℝ (Fin 2),
        (∀ ω, A 1 ω ≠ xStar) ∧
        StronglyAdapted ℱ A ∧ StronglyAdapted ℱ B ∧
        (∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω) ∧
        (∀ n ≥ 1, P[B (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ (-(1 / 2 : ℝ)) • (A n ω - xStar)) ∧
        (∀ n ≥ 1, ∀ i j : Fin 2,
          P[fun ω ↦ (B (n + 1) ω i - ((-(1 / 2 : ℝ)) • (A n ω - xStar)) i) *
            (B (n + 1) ω j - ((-(1 / 2 : ℝ)) • (A n ω - xStar)) j) | ℱ n] =ᵐ[P] fun _ ↦ Γ₀ i j) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) • (A n ω - xStar))
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
          (multivariateGaussian 0 Γ₀)) ∧
      (∃ A B : ℕ → Ω → EuclideanSpace ℝ (Fin 2),
        (∀ ω, A 1 ω ≠ xStar) ∧
        StronglyAdapted ℱ A ∧ StronglyAdapted ℱ B ∧
        (∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω) ∧
        (∀ n ≥ 1, P[B (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ (-(1 / 4 : ℝ)) • (A n ω - xStar)) ∧
        (∀ n ≥ 1, ∀ i j : Fin 2,
          P[fun ω ↦ (B (n + 1) ω i - ((-(1 / 4 : ℝ)) • (A n ω - xStar)) i) *
            (B (n + 1) ω j - ((-(1 / 4 : ℝ)) • (A n ω - xStar)) j) | ℱ n] =ᵐ[P] fun _ ↦ Γ₀ i j) ∧
        ∃ W : Ω → EuclideanSpace ℝ (Fin 2), ∀ᵐ ω ∂P,
          Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) • (A n ω - xStar)) atTop (𝓝 (W ω)))) := by
  have h1 := sa_duflo_conclusions (τ := 1) (by norm_num)
  have h2 := sa_duflo_conclusions (τ := 1 / 2) (by norm_num)
  have h3 := sa_duflo_conclusions (τ := 1 / 4) (by norm_num)
  refine ⟨saXStar_ne_zero, saCov_props, Π t, SACoord t, inferInstance, saMeasure, inferInstance,
    Filtration.piLE (X := SACoord),
    ⟨saA 1, saB 1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.1 (by norm_num)⟩,
    ⟨saA (1 / 2), saB (1 / 2), h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.1 rfl⟩,
    ⟨saA (1 / 4), saB (1 / 4), h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1,
      h3.2.2.2.2.2.2.2.2 (by norm_num)⟩⟩

end

end Papers.arxiv_2507_14626
