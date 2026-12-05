module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "On the $L^p$ Norms of Random
   Exponential Sums and the Metric Domination Principle over the Simple Random Walk",
   arXiv:2512.16124, https://arxiv.org/abs/2512.16124. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16124.CombinatorialDomination
public import Papers.arxiv_2512_16124.TorusInterpolation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Metric Domination Principle and Main $L^p$ Estimate

This module formalizes Sections 5 and 6 of Yunfan Zhao, *On the $L^p$ Norms of Random Exponential
Sums and the Metric Domination Principle over the Simple Random Walk* (`arXiv:2512.16124`), under
standard Lean axioms.

## Main Results

* `sum_rpow_neg_half_le`: discrete collision kernel majorization
  `∑_{d=1}^{M-1} d^{-1/2} ≤ 2 M^{1/2}` for `M ≥ 2` (Lemma 5.1).
* `expected_torusL2Energy_eq` and `expected_interval_torusL2Energy_eq`: exact expansion of the
  expected unweighted `L^2` energy into diagonal and off-diagonal return probabilities
  (Lemma 5.2).
* `centralBinom_mul_four_pow_ge`: inductive central binomial minorization
  `Nat.choose (2 * n) n * 4^{-n} ≥ 1 / (2 √n)` for `n ≥ 1` (Lemma 5.3).
* `expected_interval_torusL2Energy_ge`: strict lower bound
  `𝔼[‖S_{I_M}(1, ·)‖_{L^2(𝕋)}^2] ≥ (1 / (4 √2)) M^{3/2}` for `M ≥ 4` (Lemma 5.4).
* `metric_domination_principle`: the strict metric domination principle
  `𝔼[‖S_A(1, ·)‖_{L^2(𝕋)}^2] ≤ C * 𝔼[‖S_{I_{|A|}}(1, ·)‖_{L^2(𝕋)}^2]` (Proposition 5.5).
* `expected_interval_torusL2Energy_le`: expected `L^2` upper bound
  `𝔼[‖S_{I_M}(1, ·)‖_{L^2(𝕋)}^2] ≤ M + 4 M^{3/2}` (Lemma 5.6).
* `main_randomExpSum_Lp_estimate_uniform`, `main_randomExpSum_Lp_estimate`, and
  `main_randomExpSum_Lp_estimate_eLpNorm`: universal `L^p` estimate
  `𝔼[sup_{|a_j| ≤ 1} ‖S_A(a, ·)‖_{L^p(𝕋)}^p] ≤ C_p |A|^{p - 1/2}` for `p ∈ [2, ∞)`
  (Theorem 6.1), including the `MeasureTheory.eLpNorm` formulation.
* `not_antitone_collisionKernel`: non-monotonicity of `collisionKernel`
  (`K(1) = 0 < 1 / 2 = K(2)`).
* `expected_torusL2Energy_pair_one_three_gt_interval`: sharpness counterexample `A = {1, 3}`
  showing `𝔼[‖S_{I_2}(1, ·)‖_{L^2(𝕋)}^2] = 2 < 3 = 𝔼[‖S_A(1, ·)‖_{L^2(𝕋)}^2]` (so `C > 1` is
  necessary in Proposition 5.5).
* `exists_torusL2Energy_ne_sum_norm_sq`: sample-path collision counterexample showing
  `‖S_A(a, ·, ω)‖_{L^2(𝕋)}^2 ≠ ∑_{j ∈ A} |a_j|^2` in general.
-/

@[expose] public section

namespace Papers.arxiv_2512_16124

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### Discrete Collision Kernel Majorization (Lemma 5.1) -/

/-- Unit-interval comparison `(d : ℝ)^{-1/2} ≤ ∫_{d-1}^d x^{-1/2} dx` for `d ≥ 1`. -/
private lemma rpow_neg_half_le_intervalIntegral (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ∫ x in ((d - 1 : ℕ) : ℝ)..(d : ℝ), x ^ (-(1 / 2 : ℝ)) := by
  have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d 1)
  have hint_x : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume
      ((d - 1 : ℕ) : ℝ) (d : ℝ) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (d : ℝ) ^ (-(1 / 2 : ℝ))) volume
      ((d - 1 : ℕ) : ℝ) (d : ℝ) :=
    intervalIntegrable_const
  calc
    (d : ℝ) ^ (-(1 / 2 : ℝ))
      = ((d : ℝ) - ((d - 1 : ℕ) : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hsub : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
            rw [Nat.cast_sub hd, Nat.cast_one]
            ring
          rw [hsub, one_mul]
    _ = ∫ _x in ((d - 1 : ℕ) : ℝ)..(d : ℝ), (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ∫ x in ((d - 1 : ℕ) : ℝ)..(d : ℝ), x ^ (-(1 / 2 : ℝ)) := by
          rw [intervalIntegral.integral_of_le hd1_le, intervalIntegral.integral_of_le hd1_le]
          refine setIntegral_mono_on hint_c.1 hint_x.1 measurableSet_Ioc fun x hx ↦ ?_
          have hx_pos : (0 : ℝ) < x := lt_of_le_of_lt (Nat.cast_nonneg (d - 1)) hx.1
          exact Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (by norm_num)

/-- Telescoping evaluation of `∑_{d=1}^N ∫_{d-1}^d x^{-1/2} dx = ∫_0^N x^{-1/2} dx`. -/
private lemma sum_Icc_intervalIntegral_rpow_neg_half (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, ∫ x in ((d - 1 : ℕ) : ℝ)..(d : ℝ), x ^ (-(1 / 2 : ℝ))) =
      ∫ x in (0 : ℝ)..(N : ℝ), x ^ (-(1 / 2 : ℝ)) := by
  induction N with
  | zero =>
    simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hint_left : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume (0 : ℝ) (k : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
    have hint_right : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume
        (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
    rw [hIcc, Finset.sum_insert hnotmem, ih, Nat.add_sub_cancel, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hint_left hint_right

/-- **Lemma 5.1** (`lem:Lebesgue majorization of the discrete collision kernel`):
For every `M ≥ 2`, `∑_{d=1}^{M-1} d^{-1/2} ≤ 2 M^{1/2}`. -/
theorem sum_rpow_neg_half_le (M : ℕ) (hM : 2 ≤ M) :
    ∑ d ∈ Finset.Icc 1 (M - 1), (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
  have hsum_le :
      ∑ d ∈ Finset.Icc 1 (M - 1), (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 (M - 1), ∫ x in ((d - 1 : ℕ) : ℝ)..(d : ℝ), x ^ (-(1 / 2 : ℝ)) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    exact rpow_neg_half_le_intervalIntegral d (Finset.mem_Icc.mp hd).1
  have hint_eval :
      ∫ x in (0 : ℝ)..((M - 1 : ℕ) : ℝ), x ^ (-(1 / 2 : ℝ)) =
        2 * ((M - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [hexp, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
    ring
  have hmono :
      2 * ((M - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) < 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
    have hlt : ((M - 1 : ℕ) : ℝ) < (M : ℝ) := by
      exact_mod_cast Nat.sub_lt (by omega) zero_lt_one
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt (by norm_num)) (by norm_num)
  calc
    ∑ d ∈ Finset.Icc 1 (M - 1), (d : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ ∫ x in (0 : ℝ)..((M - 1 : ℕ) : ℝ), x ^ (-(1 / 2 : ℝ)) :=
          hsum_le.trans_eq (sum_Icc_intervalIntegral_rpow_neg_half (M - 1))
    _ = 2 * ((M - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := hint_eval
    _ ≤ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := hmono.le

/-- Unconditional form of Lemma 5.1 valid for all `M : ℕ` (including `M = 0` and `M = 1`). -/
theorem sum_rpow_neg_half_le_all (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 (M - 1), (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
  rcases lt_or_ge M 2 with hM | hM
  · have hemp : Finset.Icc 1 (M - 1) = ∅ := by
      ext d
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
  · exact sum_rpow_neg_half_le M hM

/-! ### Expected $L^2$ Energy Expansion (Lemma 5.2) -/

/-- Measurability of the collision indicator `ω ↦ if R_j(ω) = R_k(ω) then 1 else 0`. -/
private lemma integrable_collision_indicator (j k : ℕ) :
    Integrable (fun ω : WalkSpace ↦
      if simpleRandomWalk j ω = simpleRandomWalk k ω then (1 : ℝ) else 0) walkMeasure := by
  have hmeas : MeasurableSet {ω : WalkSpace | simpleRandomWalk j ω = simpleRandomWalk k ω} :=
    measurableSet_eq_fun (measurable_simpleRandomWalk j) (measurable_simpleRandomWalk k)
  have hfun :
      (fun ω : WalkSpace ↦ if simpleRandomWalk j ω = simpleRandomWalk k ω then (1 : ℝ) else 0) =
        ({ω : WalkSpace | simpleRandomWalk j ω = simpleRandomWalk k ω}).indicator
          (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp [Set.indicator]
  rw [hfun]
  exact (integrable_const (1 : ℝ)).indicator hmeas

/-- Integral of the collision indicator equals `ℙ(R_k - R_j = 0)`. -/
private lemma integral_collision_indicator (j k : ℕ) :
    (∫ ω : WalkSpace,
        (if simpleRandomWalk j ω = simpleRandomWalk k ω then (1 : ℝ) else 0) ∂walkMeasure) =
      walkMeasure.real {ω : WalkSpace | simpleRandomWalk k ω - simpleRandomWalk j ω = 0} := by
  have hmeas : MeasurableSet {ω : WalkSpace | simpleRandomWalk j ω = simpleRandomWalk k ω} :=
    measurableSet_eq_fun (measurable_simpleRandomWalk j) (measurable_simpleRandomWalk k)
  have hfun :
      (fun ω : WalkSpace ↦ if simpleRandomWalk j ω = simpleRandomWalk k ω then (1 : ℝ) else 0) =
        ({ω : WalkSpace | simpleRandomWalk j ω = simpleRandomWalk k ω}).indicator
          (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp [Set.indicator]
  have hset :
      {ω : WalkSpace | simpleRandomWalk j ω = simpleRandomWalk k ω} =
        {ω : WalkSpace | simpleRandomWalk k ω - simpleRandomWalk j ω = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> omega
  rw [hfun, MeasureTheory.integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one, hset]

/-- Integrability of finite sums on `WalkSpace`. -/
private lemma integrable_finset_sum_walk {ι : Type*} (s : Finset ι) (f : ι → WalkSpace → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) walkMeasure) :
    Integrable (fun ω : WalkSpace ↦ ∑ i ∈ s, f i ω) walkMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of `walkMeasure` expectation over finite sums. -/
private lemma integral_finset_sum_walk {ι : Type*} (s : Finset ι) (f : ι → WalkSpace → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) walkMeasure) :
    (∫ ω : WalkSpace, (∑ i ∈ s, f i ω) ∂walkMeasure) =
      ∑ i ∈ s, ∫ ω : WalkSpace, f i ω ∂walkMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_walk s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Splitting a symmetric double sum over `A` into diagonal and strictly upper-triangular sums. -/
private lemma sum_diag_add_two_mul_upper (A : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf_symm : ∀ j k : ℕ, f j k = f k j) :
    (∑ j ∈ A, ∑ k ∈ A, f j k) =
      (∑ j ∈ A, f j j) + 2 * ∑ j ∈ A, ∑ k ∈ A.filter (j < ·), f j k := by
  have hinner (j : ℕ) (hj : j ∈ A) :
      (∑ k ∈ A, f j k) =
        f j j + (∑ k ∈ A.filter (j < ·), f j k) + (∑ k ∈ A.filter (· < j), f j k) := by
    have hsplit1 :
        (∑ k ∈ A, f j k) =
          (∑ k ∈ A.filter (fun k ↦ j ≤ k), f j k) + (∑ k ∈ A.filter (fun k ↦ ¬ j ≤ k), f j k) :=
      (Finset.sum_filter_add_sum_filter_not A (fun k ↦ j ≤ k) (fun k ↦ f j k)).symm
    have hfilter_lt : A.filter (fun k ↦ ¬ j ≤ k) = A.filter (· < j) := by
      ext k
      simp only [Finset.mem_filter, not_le]
    have hfilter_le : A.filter (fun k ↦ j ≤ k) = insert j (A.filter (j < ·)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hkA, hjk⟩
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hkA, hlt⟩
      · rintro (rfl | ⟨hkA, hlt⟩)
        · exact ⟨hj, le_rfl⟩
        · exact ⟨hkA, le_of_lt hlt⟩
    have hnotmem : j ∉ A.filter (j < ·) := by simp
    rw [hsplit1, hfilter_le, hfilter_lt, Finset.sum_insert hnotmem, add_assoc]
  have hlower :
      (∑ j ∈ A, ∑ k ∈ A.filter (· < j), f j k) =
        ∑ j ∈ A, ∑ k ∈ A.filter (j < ·), f j k := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hf_symm k j]
  calc
    (∑ j ∈ A, ∑ k ∈ A, f j k)
      = ∑ j ∈ A, (f j j + (∑ k ∈ A.filter (j < ·), f j k) + (∑ k ∈ A.filter (· < j), f j k)) :=
          Finset.sum_congr rfl hinner
    _ = (∑ j ∈ A, f j j) + (∑ j ∈ A, ∑ k ∈ A.filter (j < ·), f j k) +
          (∑ j ∈ A, ∑ k ∈ A.filter (· < j), f j k) := by
          simp [Finset.sum_add_distrib]
    _ = (∑ j ∈ A, f j j) + 2 * ∑ j ∈ A, ∑ k ∈ A.filter (j < ·), f j k := by
          rw [hlower]
          ring

/-- **Lemma 5.2** (`lem:expected energy identity`, unordered Finset form):
For any finite `A ⊂ ℕ`,
`𝔼[‖S_A(1, ·)‖_{L^2(𝕋)}^2] = |A| + 2 ∑_{j ∈ A} ∑_{k ∈ A, j < k} ℙ(R_k - R_j = 0)`. -/
theorem expected_torusL2Energy_eq (A : Finset ℕ) :
    (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure) =
      (A.card : ℝ) +
        2 * ∑ j ∈ A, ∑ k ∈ A.filter (j < ·),
          walkMeasure.real {ω : WalkSpace | simpleRandomWalk k ω - simpleRandomWalk j ω = 0} := by
  have hpoint :
      (fun ω : WalkSpace ↦ torusLpEnergy A 2 (fun _ ↦ 1) ω) =
        fun ω : WalkSpace ↦ ∑ j ∈ A, ∑ k ∈ A,
          if simpleRandomWalk j ω = simpleRandomWalk k ω then (1 : ℝ) else 0 := by
    ext ω
    rw [torusL2Energy_const_one]
    rw [← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_coe_sort A (fun k ↦
      if simpleRandomWalk j ω = simpleRandomWalk k ω then (1 : ℝ) else 0)
  rw [hpoint, integral_finset_sum_walk A _ fun j _ ↦
    integrable_finset_sum_walk A _ fun k _ ↦ integrable_collision_indicator j k]
  simp_rw [integral_finset_sum_walk A _ fun k _ ↦ integrable_collision_indicator _ k,
    integral_collision_indicator]
  rw [sum_diag_add_two_mul_upper A
    (fun j k ↦ walkMeasure.real {ω : WalkSpace | simpleRandomWalk k ω - simpleRandomWalk j ω = 0})
    (fun j k ↦ walkMeasure_sub_eq_zero_symm j k)]
  have hdiag :
      (∑ j ∈ A,
          walkMeasure.real {ω : WalkSpace | simpleRandomWalk j ω - simpleRandomWalk j ω = 0}) =
        (A.card : ℝ) := by
    simp
  rw [hdiag]

/-- **Lemma 5.2** (`lem:expected energy identity`, ordered enumeration form):
For `A = {n_1 < ⋯ < n_M}` enumerated by `φ = orderPreservingEnum hA`,
`𝔼[‖S_A(1, ·)‖_{L^2(𝕋)}^2] = M + 2 ∑_{1 ≤ j < k ≤ M} ℙ(R_{n_k} - R_{n_j} = 0)`. -/
theorem expected_torusL2Energy_eq_indexed {A : Finset ℕ} {M : ℕ} (hA : A.card = M) :
    (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure) =
      (M : ℝ) +
        2 * ∑ j : initialInterval M, ∑ k ∈ Finset.univ.filter (j < ·),
          walkMeasure.real {ω : WalkSpace |
            simpleRandomWalk (orderPreservingEnum hA k).1 ω -
              simpleRandomWalk (orderPreservingEnum hA j).1 ω = 0} := by
  rw [expected_torusL2Energy_eq A, hA]
  congr 2
  let φ := orderPreservingEnum hA
  have hinner_iso (j : initialInterval M) :
      Finset.univ.filter (fun k : A ↦ φ j < k) =
        (Finset.univ.filter (fun k : initialInterval M ↦ j < k)).map φ.toEquiv.toEmbedding := by
    ext y
    rw [Finset.mem_filter, Finset.mem_map]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
      RelIso.coe_fn_toEquiv]
    constructor
    · intro hjy
      obtain ⟨k, rfl⟩ := φ.surjective y
      exact ⟨k, (orderPreservingEnum_lt_iff hA).mp hjy, rfl⟩
    · rintro ⟨k, hjk, rfl⟩
      exact (orderPreservingEnum_lt_iff hA).mpr hjk
  rw [← Finset.sum_attach A]
  have hattach :
      (∑ x ∈ A.attach, ∑ k ∈ A.filter ((x : ℕ) < ·),
          walkMeasure.real {ω : WalkSpace | simpleRandomWalk k ω - simpleRandomWalk x.1 ω = 0}) =
        ∑ x ∈ (Finset.univ : Finset A), ∑ k ∈ Finset.univ.filter (fun y : A ↦ x < y),
          walkMeasure.real
            {ω : WalkSpace | simpleRandomWalk k.1 ω - simpleRandomWalk x.1 ω = 0} := by
    change (∑ x ∈ (Finset.univ : Finset A), ∑ k ∈ A.filter ((x : ℕ) < ·),
        walkMeasure.real {ω : WalkSpace | simpleRandomWalk k ω - simpleRandomWalk x.1 ω = 0}) = _
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_attach (A.filter ((x : ℕ) < ·))]
    refine Finset.sum_bij (fun y _ ↦ ⟨y.1, (Finset.mem_filter.mp y.2).1⟩)
      (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subtype.mk_lt_mk.mpr (Finset.mem_filter.mp y.2).2⟩)
      (fun y₁ _ y₂ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun y hy ↦ ⟨⟨y.1, Finset.mem_filter.mpr ⟨y.2,
        Subtype.mk_lt_mk.mp (Finset.mem_filter.mp hy).2⟩⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hattach, ← Equiv.sum_comp φ.toEquiv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ∑ k ∈ Finset.univ.filter (fun k : A ↦ φ j < k),
      walkMeasure.real
        {ω : WalkSpace | simpleRandomWalk k.1 ω - simpleRandomWalk (φ j).1 ω = 0} = _
  rw [hinner_iso j, Finset.sum_map]
  rfl

/-- **Lemma 5.2** (collision kernel form):
`𝔼[‖S_A(1, ·)‖_{L^2(𝕋)}^2] = |A| + 2 ∑_{j ∈ A} ∑_{k ∈ A, j < k} K(k - j)`. -/
theorem expected_torusL2Energy_eq_collisionKernel (A : Finset ℕ) :
    (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure) =
      (A.card : ℝ) +
        2 * ∑ j ∈ A, ∑ k ∈ A.filter (j < ·), collisionKernel (k - j) := by
  rw [expected_torusL2Energy_eq A]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  exact walkMeasure_sub_eq_zero j k (le_of_lt (Finset.mem_filter.mp hk).2)

/-- Diagonal-difference grouping on `I_M`:
`∑_{j ∈ I_M} ∑_{k ∈ I_M, j < k} f(k - j) = ∑_{d=1}^{M-1} (M - d) f(d)`. -/
private lemma sum_initialInterval_pairs_eq_sum_diff (M : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ initialInterval M, ∑ k ∈ (initialInterval M).filter (j < ·), f (k - j)) =
      ∑ d ∈ Finset.Icc 1 (M - 1), ((M - d : ℕ) : ℝ) * f d := by
  let S := (initialInterval M).sigma fun j ↦ (initialInterval M).filter (j < ·)
  have hsig :
      (∑ j ∈ initialInterval M, ∑ k ∈ (initialInterval M).filter (j < ·), f (k - j)) =
        ∑ p ∈ S, f (p.2 - p.1) :=
    (Finset.sum_sigma (initialInterval M) (fun j ↦ (initialInterval M).filter (j < ·))
      (fun p ↦ f (p.2 - p.1))).symm
  rw [hsig]
  have hfiber (d : ℕ) (hd : d ∈ Finset.Icc 1 (M - 1)) :
      (S.filter fun p ↦ p.2 - p.1 = d).card = M - d := by
    obtain ⟨hd1, hdM⟩ := Finset.mem_Icc.mp hd
    have hbij :
        (S.filter fun p ↦ p.2 - p.1 = d).card = (Finset.Icc 1 (M - d)).card := by
      refine Finset.card_bij
        (fun p _ ↦ p.1)
        (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
        (fun j hj ↦ ?_)
      · simp only [S, Finset.mem_filter, Finset.mem_sigma, mem_initialInterval] at hp
        rw [Finset.mem_Icc]
        omega
      · simp only [S, Finset.mem_filter, Finset.mem_sigma, mem_initialInterval] at hp₁ hp₂
        rcases p₁ with ⟨j₁, k₁⟩
        rcases p₂ with ⟨j₂, k₂⟩
        dsimp only at h hp₁ hp₂
        subst h
        have hk : k₁ = k₂ := by omega
        subst hk
        rfl
      · rw [Finset.mem_Icc] at hj
        refine ⟨⟨j, j + d⟩, ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_sigma, mem_initialInterval]
        omega
    rw [hbij, Nat.card_Icc]
    omega
  have hmaps : ∀ p ∈ S, p.2 - p.1 ∈ Finset.Icc 1 (M - 1) := by
    intro p hp
    simp only [S, Finset.mem_sigma, Finset.mem_filter, mem_initialInterval] at hp
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
    Finset.sum_const, nsmul_eq_mul, hfiber d hd]

/-- Exact interval expected `L^2` energy identity:
`𝔼[‖S_{I_M}(1, ·)‖_{L^2(𝕋)}^2] = M + 2 ∑_{d=1}^{M-1} (M - d) K(d)`. -/
theorem expected_interval_torusL2Energy_eq (M : ℕ) :
    (∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure) =
      (M : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (M - 1), ((M - d : ℕ) : ℝ) * collisionKernel d := by
  rw [expected_torusL2Energy_eq_collisionKernel (initialInterval M), card_initialInterval,
    sum_initialInterval_pairs_eq_sum_diff]

/-! ### Central Binomial Minorization and Interval Energy Lower Bound (Lemmas 5.3–5.4) -/

/-- Algebraic recurrence for consecutive central binomial coefficients (duplicate-free copy for
Lemma 5.3). -/
private lemma succ_mul_centralBinom' (k : ℕ) :
    (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
  have hsymm : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [← hsub, Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
  have h1 : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
    have h2k2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k2, Nat.choose_succ_succ, hsymm, ← two_mul]
  have h2 : Nat.choose (2 * k + 1) k * (k + 1) = Nat.choose (2 * k) k * (2 * k + 1) := by
    have hright := Nat.choose_succ_right_eq (2 * k) k
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at hright
    rw [← hsymm, Nat.choose_succ_succ]
    calc
      (Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1)) * (k + 1)
        = Nat.choose (2 * k) k * (k + 1) + Nat.choose (2 * k) (k + 1) * (k + 1) := by ring
      _ = Nat.choose (2 * k) k * (k + 1) + Nat.choose (2 * k) k * k := by rw [hright]
      _ = Nat.choose (2 * k) k * (2 * k + 1) := by ring
  calc
    (k + 1) * Nat.choose (2 * (k + 1)) (k + 1)
      = 2 * (Nat.choose (2 * k + 1) k * (k + 1)) := by rw [h1]; ring
    _ = 2 * (Nat.choose (2 * k) k * (2 * k + 1)) := by rw [h2]
    _ = (4 * k + 2) * Nat.choose (2 * k) k := by ring

/-- **Lemma 5.3** (`lem:Strict inductive minorization of the central binomial coefficient`):
For all `n ≥ 1`, `Nat.choose (2 * n) n * 4^{-n} ≥ 1 / (2 * √n)`. -/
theorem centralBinom_mul_four_pow_ge (n : ℕ) (hn : 1 ≤ n) :
    1 / (2 * Real.sqrt n) ≤ (Nat.choose (2 * n) n : ℝ) * (4 : ℝ) ^ (-(n : ℤ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hrec_real :
        (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          (Nat.choose (2 * k) k : ℝ) * ((4 * (k : ℝ) + 2) / ((k : ℝ) + 1)) := by
      have hnat : ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          ((4 * k + 2) * Nat.choose (2 * k) k : ℝ) := by
        exact_mod_cast succ_mul_centralBinom' k
      field_simp [hk1_ne] at hnat ⊢
      linarith
    have hpow_succ :
        (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (4 : ℝ) ^ (-(k : ℤ)) * (1 / 4) := by
      have hcast : (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1 : ℤ) := by
        push_cast
        ring
      rw [hcast, zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)]
      norm_num
    have hstep_eq :
        (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) =
          ((Nat.choose (2 * k) k : ℝ) * (4 : ℝ) ^ (-(k : ℤ))) *
            ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
      rw [hrec_real, hpow_succ]
      field_simp [hk1_ne]
      ring
    have hratio_nonneg : 0 ≤ (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by positivity
    have hsqrt_step :
        1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
          (1 / (2 * Real.sqrt k)) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) := by
      have hdenom_pos : 0 < 2 * Real.sqrt k * (2 * (k : ℝ) + 2) := by positivity
      have hdenom2_pos : 0 < 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
      have hrew :
          (1 / (2 * Real.sqrt k)) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) =
            (2 * (k : ℝ) + 1) / (2 * Real.sqrt k * (2 * (k : ℝ) + 2)) := by
        rw [one_div_mul_eq_div, div_div, mul_comm (2 * (k : ℝ) + 2)]
      rw [hrew, div_le_div_iff₀ hdenom2_pos hdenom_pos, one_mul]
      have hsq :
          (2 * Real.sqrt k * (2 * (k : ℝ) + 2)) ^ 2 ≤
            (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1)) ^ 2 := by
        have h1 : (2 * Real.sqrt k * (2 * (k : ℝ) + 2)) ^ 2 =
            4 * (k : ℝ) * (2 * (k : ℝ) + 2) ^ 2 := by
          calc
            (2 * Real.sqrt k * (2 * (k : ℝ) + 2)) ^ 2
              = 4 * (Real.sqrt k ^ 2) * (2 * (k : ℝ) + 2) ^ 2 := by ring
            _ = 4 * (k : ℝ) * (2 * (k : ℝ) + 2) ^ 2 := by rw [Real.sq_sqrt hk_pos.le]
        have h2 : (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1)) ^ 2 =
            4 * ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1) ^ 2 := by
          calc
            (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1)) ^ 2
              = 4 * (Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2) * (2 * (k : ℝ) + 1) ^ 2 := by ring
            _ = 4 * ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1) ^ 2 := by
                rw [Real.sq_sqrt hk1_pos.le]
        rw [h1, h2]
        push_cast
        nlinarith
      have hdiff_sq :
          0 ≤ (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1) -
            2 * Real.sqrt k * (2 * (k : ℝ) + 2)) ^ 2 := sq_nonneg _
      have ha_nonneg : 0 ≤ 2 * Real.sqrt k * (2 * (k : ℝ) + 2) := by positivity
      have hb_nonneg : 0 ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1) := by positivity
      have hord :
          2 * Real.sqrt k * (2 * (k : ℝ) + 2) ≤
            2 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (2 * (k : ℝ) + 1) := by
        nlinarith
      linarith [mul_comm (2 * (k : ℝ) + 1) (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))]
    rw [hstep_eq]
    exact hsqrt_step.trans (mul_le_mul_of_nonneg_right ih hratio_nonneg)

/-- Even-index evaluation `K(2 * m) ≥ 1 / (2 * √m)` for `m ≥ 1`. -/
private lemma collisionKernel_two_mul_ge (m : ℕ) (hm : 1 ≤ m) :
    1 / (2 * Real.sqrt m) ≤ collisionKernel (2 * m) := by
  rw [collisionKernel_even (2 * m) (even_two_mul m), Nat.mul_div_right m (by positivity)]
  have hpow : (2 : ℝ) ^ (-((2 * m : ℕ) : ℤ)) = (4 : ℝ) ^ (-(m : ℤ)) := by
    have hexp : (-((2 * m : ℕ) : ℤ)) = (2 : ℤ) * (-(m : ℤ)) := by
      push_cast
      ring
    rw [hexp, zpow_mul]
    norm_num
  rw [hpow]
  exact centralBinom_mul_four_pow_ge m hm

/-- **Lemma 5.4** (`lem:Strict lower bound for the interval energy`):
For all `M ≥ 4`, `𝔼[‖S_{I_M}(1, ·)‖_{L^2(𝕋)}^2] ≥ (1 / (4 √2)) * M^{3/2}`. -/
theorem expected_interval_torusL2Energy_ge (M : ℕ) (hM : 4 ≤ M) :
    (1 / (4 * Real.sqrt 2)) * (M : ℝ) ^ (3 / 2 : ℝ) ≤
      ∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure := by
  have h4div : 4 * (M / 4) ≤ M := by linarith [Nat.div_mul_le_self M 4]
  let N : ℕ := M / 4
  have hN_ge1 : 1 ≤ N := by
    dsimp only [N]
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have heven_inj : ∀ m ∈ Finset.Icc 1 N, 2 * m ∈ Finset.Icc 1 (M - 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    have hm4 : 4 * m ≤ 4 * (M / 4) := Nat.mul_le_mul_left 4 hm.2
    omega
  have hsub_sum :
      (∑ m ∈ Finset.Icc 1 N, ((M - 2 * m : ℕ) : ℝ) * collisionKernel (2 * m)) ≤
        ∑ d ∈ Finset.Icc 1 (M - 1), ((M - d : ℕ) : ℝ) * collisionKernel d := by
    have hmap :
        (∑ m ∈ Finset.Icc 1 N, ((M - 2 * m : ℕ) : ℝ) * collisionKernel (2 * m)) =
          ∑ d ∈ (Finset.Icc 1 N).image (2 * ·), ((M - d : ℕ) : ℝ) * collisionKernel d := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      dsimp only at hab
      omega
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro d hd
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
      exact heven_inj m hm
    · intro d _ _
      exact mul_nonneg (Nat.cast_nonneg _) (collisionKernel_nonneg d)
  have hterm_ge :
      ∀ m ∈ Finset.Icc 1 N,
        ((M : ℝ) / 2) * (1 / (2 * Real.sqrt N)) ≤
          ((M - 2 * m : ℕ) : ℝ) * collisionKernel (2 * m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoeff : (M : ℝ) / 2 ≤ ((M - 2 * m : ℕ) : ℝ) := by
      have hm_le : 4 * m ≤ M := by
        have hmN : 4 * m ≤ 4 * N := Nat.mul_le_mul_left 4 hm.2
        exact le_trans hmN h4div
      have hnat : M ≤ 2 * (M - 2 * m) := by
        clear hm
        omega
      have hcast : (M : ℝ) ≤ 2 * ((M - 2 * m : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hker : 1 / (2 * Real.sqrt N) ≤ collisionKernel (2 * m) := by
      have hsqrt_le : 1 / (2 * Real.sqrt N) ≤ 1 / (2 * Real.sqrt m) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        gcongr
        exact hm.2
      exact hsqrt_le.trans (collisionKernel_two_mul_ge m hm.1)
    exact mul_le_mul hcoeff hker (by positivity) (by positivity)
  have hN_lower : (M : ℝ) / 8 ≤ (N : ℝ) := by
    have hnat : M ≤ 8 * N := by
      dsimp only [N]
      omega
    have hcast : (M : ℝ) ≤ 8 * (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hsqrtN_lower : (1 / (2 * Real.sqrt 2)) * (M : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt N := by
    have h1 : Real.sqrt ((M : ℝ) / 8) ≤ Real.sqrt N := Real.sqrt_le_sqrt hN_lower
    have h8 : (8 : ℝ) = (2 * Real.sqrt 2) ^ 2 := by
      calc
        (8 : ℝ) = 4 * 2 := by norm_num
        _ = 4 * (Real.sqrt 2 ^ 2) := by rw [Real.sq_sqrt (by norm_num)]
        _ = (2 * Real.sqrt 2) ^ 2 := by ring
    have h2 : Real.sqrt ((M : ℝ) / 8) = (1 / (2 * Real.sqrt 2)) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [h8, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow]
      ring
    rwa [h2] at h1
  have hM32 : (M : ℝ) ^ (3 / 2 : ℝ) = (M : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
    have hexp : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hexp, Real.rpow_add hM_pos, Real.rpow_one]
  calc
    (1 / (4 * Real.sqrt 2)) * (M : ℝ) ^ (3 / 2 : ℝ)
      = ((M : ℝ) / 2) * ((1 / (2 * Real.sqrt 2)) * (M : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [hM32]
          ring
    _ ≤ ((M : ℝ) / 2) * Real.sqrt N := by
          gcongr
    _ = 2 * ((N : ℝ) * (((M : ℝ) / 2) * (1 / (2 * Real.sqrt N)))) := by
          have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
          have hne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          calc
            ((M : ℝ) / 2) * Real.sqrt N
              = ((M : ℝ) / 2) * ((Real.sqrt N * Real.sqrt N) / Real.sqrt N) := by
                  field_simp [hne]
            _ = 2 * ((N : ℝ) * (((M : ℝ) / 2) * (1 / (2 * Real.sqrt N)))) := by
                  rw [hsq]
                  field_simp [hne]
    _ = 2 * ∑ _m ∈ Finset.Icc 1 N, ((M : ℝ) / 2) * (1 / (2 * Real.sqrt N)) := by
          simp
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 N, ((M - 2 * m : ℕ) : ℝ) * collisionKernel (2 * m) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_ge) (by norm_num)
    _ ≤ (M : ℝ) + 2 * ∑ d ∈ Finset.Icc 1 (M - 1), ((M - d : ℕ) : ℝ) * collisionKernel d := by
          linarith [hsub_sum]
    _ = ∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure :=
          (expected_interval_torusL2Energy_eq M).symm

/-! ### The Metric Domination Principle and Interval $L^2$ Upper Bound (Prop. 5.5, Lemma 5.6) -/

/-- The explicit universal constant `C = max(9, 4 √2 (1/2 + 4 C_RW))` with `C_RW = 1` from
Proposition 5.5. -/
noncomputable def metricDominationConst : ℝ :=
  max 9 (4 * Real.sqrt 2 * (1 / 2 + 4 * 1))

theorem metricDominationConst_pos : 0 < metricDominationConst := by
  unfold metricDominationConst
  exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem nine_le_metricDominationConst : 9 ≤ metricDominationConst :=
  le_max_left _ _

theorem four_sqrt_two_mul_le_metricDominationConst :
    4 * Real.sqrt 2 * (1 / 2 + 4 * 1) ≤ metricDominationConst :=
  le_max_right _ _

private lemma antitoneOn_rpow_neg_half :
    AntitoneOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) := by
  intro x hx y _ hxy
  exact Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)

/-- **Proposition 5.5** (`prop:The strict metric domination principle`):
There exists an explicit universal constant `C > 0` (`C = metricDominationConst`) such that for
every finite subset `A ⊂ ℕ` of cardinality `M`,
`𝔼[‖S_A(1, ·)‖_{L^2(𝕋)}^2] ≤ C * 𝔼[‖S_{I_M}(1, ·)‖_{L^2(𝕋)}^2]`. -/
theorem metric_domination_principle (A : Finset ℕ) :
    (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure) ≤
      metricDominationConst *
        ∫ ω : WalkSpace, torusLpEnergy (initialInterval A.card) 2 (fun _ ↦ 1) ω ∂walkMeasure := by
  rcases Nat.eq_zero_or_pos A.card with hM0 | hM_pos
  · have hA_empty : A = ∅ := Finset.card_eq_zero.mp hM0
    have hI_empty : initialInterval A.card = ∅ := by
      ext k
      simp only [mem_initialInterval, Finset.notMem_empty, iff_false]
      omega
    have : IsEmpty A := Finset.isEmpty_coe_sort.mpr hA_empty
    have : IsEmpty (initialInterval A.card) := Finset.isEmpty_coe_sort.mpr hI_empty
    have hLHS :
        (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure) = 0 := by
      have hterm (ω : WalkSpace) : torusLpEnergy A 2 (fun _ ↦ 1) ω = 0 := by
        simp [torusLpEnergy_def, randomExpSumOn_apply]
      simp [hterm]
    have hRHS :
        (∫ ω : WalkSpace, torusLpEnergy (initialInterval A.card) 2 (fun _ ↦ 1) ω ∂walkMeasure) =
          0 := by
      have hterm (ω : WalkSpace) : torusLpEnergy (initialInterval A.card) 2 (fun _ ↦ 1) ω = 0 := by
        simp [torusLpEnergy_def, randomExpSumOn_apply]
      simp [hterm]
    rw [hLHS, hRHS, mul_zero]
  · set M : ℕ := A.card
    have hA_card : A.card = M := rfl
    rcases lt_or_ge M 4 with hM_small | hM_large
    · have hA_upper :
          (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure) ≤ (M : ℝ) ^ 2 := by
        calc
          (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure)
            ≤ ∫ _ω : WalkSpace, (A.card : ℝ) ^ (2 : ℝ) ∂walkMeasure :=
              integral_mono (integrable_torusL2Energy_one A) (integrable_const _)
                (torusLpEnergy_le_card_rpow A (p := 2) (by norm_num) (ones_mem_unitCoeffBall A))
          _ = (M : ℝ) ^ 2 := by
              simp [hA_card]
      have hM2_le9 : (M : ℝ) ^ 2 ≤ 9 := by
        have hM3 : (M : ℝ) ≤ 3 := by exact_mod_cast (by omega : M ≤ 3)
        nlinarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
      have hI_lower :
          (1 : ℝ) ≤
            ∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure := by
        rw [expected_interval_torusL2Energy_eq M]
        have hnonneg :
            0 ≤ 2 * ∑ d ∈ Finset.Icc 1 (M - 1), ((M - d : ℕ) : ℝ) * collisionKernel d := by
          refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun d _ ↦ ?_)
          exact mul_nonneg (Nat.cast_nonneg _) (collisionKernel_nonneg d)
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        linarith
      calc
        (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure)
          ≤ (M : ℝ) ^ 2 := hA_upper
        _ ≤ 9 := hM2_le9
        _ = 9 * 1 := by ring
        _ ≤ metricDominationConst *
              ∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure :=
            mul_le_mul nine_le_metricDominationConst hI_lower zero_le_one
              metricDominationConst_pos.le
    · have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hA_ker :
          (∑ j ∈ A, ∑ k ∈ A.filter (j < ·), collisionKernel (k - j)) ≤
            ∑ j ∈ A, ∑ k ∈ A.filter (j < ·), ((k : ℝ) - (j : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
        have hjk : j < k := (Finset.mem_filter.mp hk).2
        have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub (le_of_lt hjk)
        rw [← hcast]
        exact collisionKernel_le_rpow (k - j) (by omega)
      have hdom :
          (∑ j ∈ A, ∑ k ∈ A.filter (j < ·), ((k : ℝ) - (j : ℝ)) ^ (-(1 / 2 : ℝ))) ≤
            ∑ j ∈ initialInterval M, ∑ k ∈ (initialInterval M).filter (j < ·),
              ((k : ℝ) - (j : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        simpa [hA_card] using pairwise_interaction_domination antitoneOn_rpow_neg_half A
      have hI_sum :
          (∑ j ∈ initialInterval M, ∑ k ∈ (initialInterval M).filter (j < ·),
              ((k : ℝ) - (j : ℝ)) ^ (-(1 / 2 : ℝ))) =
            ∑ d ∈ Finset.Icc 1 (M - 1), ((M - d : ℕ) : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hrew :
            (∑ j ∈ initialInterval M, ∑ k ∈ (initialInterval M).filter (j < ·),
                ((k : ℝ) - (j : ℝ)) ^ (-(1 / 2 : ℝ))) =
              ∑ j ∈ initialInterval M, ∑ k ∈ (initialInterval M).filter (j < ·),
                ((k - j : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          have hjk : j < k := (Finset.mem_filter.mp hk).2
          rw [Nat.cast_sub (le_of_lt hjk)]
        rw [hrew, sum_initialInterval_pairs_eq_sum_diff M (fun d ↦ (d : ℝ) ^ (-(1 / 2 : ℝ)))]
      have hdiff_bound :
          (∑ d ∈ Finset.Icc 1 (M - 1), ((M - d : ℕ) : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) ≤
            2 * (M : ℝ) ^ (3 / 2 : ℝ) := by
        have h1 :
            (∑ d ∈ Finset.Icc 1 (M - 1), ((M - d : ℕ) : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) ≤
              (M : ℝ) * ∑ d ∈ Finset.Icc 1 (M - 1), (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun d _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le M d))
            (Real.rpow_nonneg (Nat.cast_nonneg d) _)
        have h2 :
            (M : ℝ) * ∑ d ∈ Finset.Icc 1 (M - 1), (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
              (M : ℝ) * (2 * (M : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_half_le_all M) hM_pos_real.le
        have hM32 : (M : ℝ) * (2 * (M : ℝ) ^ (1 / 2 : ℝ)) = 2 * (M : ℝ) ^ (3 / 2 : ℝ) := by
          have hexp : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
          rw [hexp, Real.rpow_add hM_pos_real, Real.rpow_one]
          ring
        exact h1.trans (h2.trans_eq hM32)
      have hM_le_half_M32 : (M : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) := by
        have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_large
        have h2_le_sqrt : (2 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          calc
            (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ = Real.sqrt 4 := by norm_num
            _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hM4
        have hexp : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
        rw [hexp, Real.rpow_add hM_pos_real, Real.rpow_one]
        nlinarith
      have hA_bound :
          (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure) ≤
            (1 / 2 + 4 * 1) * (M : ℝ) ^ (3 / 2 : ℝ) := by
        rw [expected_torusL2Energy_eq_collisionKernel A, hA_card]
        have hchain := (hA_ker.trans hdom).trans (hI_sum.trans_le hdiff_bound)
        linarith
      have hI_lower := expected_interval_torusL2Energy_ge M hM_large
      have hM32_bound :
          (M : ℝ) ^ (3 / 2 : ℝ) ≤
            (4 * Real.sqrt 2) *
              ∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure := by
        have hpos : 0 < 4 * Real.sqrt 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hI_lower hpos.le
        have hcancel : (4 * Real.sqrt 2) * ((1 / (4 * Real.sqrt 2)) * (M : ℝ) ^ (3 / 2 : ℝ)) =
            (M : ℝ) ^ (3 / 2 : ℝ) := by
          field_simp [hpos.ne']
        linarith
      calc
        (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure)
          ≤ (1 / 2 + 4 * 1) * (M : ℝ) ^ (3 / 2 : ℝ) := hA_bound
        _ ≤ (1 / 2 + 4 * 1) * ((4 * Real.sqrt 2) *
              ∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure) :=
            mul_le_mul_of_nonneg_left hM32_bound (by norm_num)
        _ = (4 * Real.sqrt 2 * (1 / 2 + 4 * 1)) *
              ∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure := by
            ring
        _ ≤ metricDominationConst *
              ∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure :=
            mul_le_mul_of_nonneg_right four_sqrt_two_mul_le_metricDominationConst
              (integral_nonneg fun ω ↦ torusLpEnergy_nonneg _ _ _ ω)

/-- **Lemma 5.6** (`lem:ExpectedUpper Bound for Intervals`):
For every `M : ℕ`, `𝔼[‖S_{I_M}(1, ·)‖_{L^2(𝕋)}^2] ≤ M + 4 M^{3/2}`. -/
theorem expected_interval_torusL2Energy_le (M : ℕ) :
    (∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure) ≤
      (M : ℝ) + 4 * (M : ℝ) ^ (3 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp [expected_interval_torusL2Energy_eq]
  · have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    rw [expected_interval_torusL2Energy_eq M]
    have h1 :
        (∑ d ∈ Finset.Icc 1 (M - 1), ((M - d : ℕ) : ℝ) * collisionKernel d) ≤
          ∑ d ∈ Finset.Icc 1 (M - 1), (M : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le M d))
        (collisionKernel_le_rpow d (Finset.mem_Icc.mp hd).1)
        (collisionKernel_nonneg d) (Nat.cast_nonneg M)
    have h2 :
        (∑ d ∈ Finset.Icc 1 (M - 1), (M : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          (M : ℝ) * (2 * (M : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_rpow_neg_half_le_all M) hM_pos_real.le
    have hM32 : 2 * ((M : ℝ) * (2 * (M : ℝ) ^ (1 / 2 : ℝ))) = 4 * (M : ℝ) ^ (3 / 2 : ℝ) := by
      have hexp : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [hexp, Real.rpow_add hM_pos_real, Real.rpow_one]
      ring
    linarith [h1, h2, hM32]

/-! ### Main Universal $L^p$ Estimate (Theorem 6.1) -/

/-- **Theorem 6.1** (`thm:Main Estimate for Random Exponential Sums`, uniform-in-`A` form):
For every `p ∈ [2, ∞)`, there exists a constant `C_p > 0` (`C_p = 5 * metricDominationConst`) such
that for every finite subset `A ⊂ ℕ`,
`𝔼[sup_{|a_j| ≤ 1} ‖S_A(a, ·)‖_{L^p(𝕋)}^p] ≤ C_p |A|^{p - 1/2}`. -/
theorem main_randomExpSum_Lp_estimate_uniform {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ A : Finset ℕ,
      (∫ ω : WalkSpace, supTorusLpEnergy A p ω ∂walkMeasure) ≤
        C_p * (A.card : ℝ) ^ (p - 1 / 2 : ℝ) := by
  refine ⟨5 * metricDominationConst, mul_pos (by norm_num) metricDominationConst_pos, fun A ↦ ?_⟩
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp
  have hp_half_pos : p - 1 / 2 ≠ 0 := by linarith
  rcases Nat.eq_zero_or_pos A.card with hA0 | hA_pos
  · have hA_empty : A = ∅ := Finset.card_eq_zero.mp hA0
    have : IsEmpty A := Finset.isEmpty_coe_sort.mpr hA_empty
    have hsup_zero (ω : WalkSpace) : supTorusLpEnergy A p ω = 0 := by
      have henergy_zero (a : unitCoeffBall A) : torusLpEnergy A p a.1 ω = 0 := by
        simp [torusLpEnergy_def, randomExpSumOn_apply, Real.zero_rpow hp_pos.ne']
      simp [supTorusLpEnergy_def, henergy_zero]
    rw [hA0, Nat.cast_zero, Real.zero_rpow hp_half_pos, mul_zero]
    simp [hsup_zero]
  · set M : ℕ := A.card
    have hA_card : A.card = M := rfl
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hA_pos
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hA_pos
    have hinterp :
        (∫ ω : WalkSpace, supTorusLpEnergy A p ω ∂walkMeasure) ≤
          (M : ℝ) ^ (p - 2) *
            ∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure := by
      simpa [hA_card] using expected_supTorusLpEnergy_le A hp
    have hdom :
        (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure) ≤
          metricDominationConst *
            ∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure := by
      simpa [hA_card] using metric_domination_principle A
    have hint_upper := expected_interval_torusL2Energy_le M
    have hM_le_M32 : (M : ℝ) ≤ (M : ℝ) ^ (3 / 2 : ℝ) := by
      calc
        (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (M : ℝ) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hI_le :
        (∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure) ≤
          5 * (M : ℝ) ^ (3 / 2 : ℝ) := by
      linarith
    have hL2_le :
        (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure) ≤
          (5 * metricDominationConst) * (M : ℝ) ^ (3 / 2 : ℝ) := by
      calc
        (∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure)
          ≤ metricDominationConst *
              ∫ ω : WalkSpace, torusLpEnergy (initialInterval M) 2 (fun _ ↦ 1) ω ∂walkMeasure :=
            hdom
        _ ≤ metricDominationConst * (5 * (M : ℝ) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hI_le metricDominationConst_pos.le
        _ = (5 * metricDominationConst) * (M : ℝ) ^ (3 / 2 : ℝ) := by ring
    have hexp_combine :
        (M : ℝ) ^ (p - 2) * ((5 * metricDominationConst) * (M : ℝ) ^ (3 / 2 : ℝ)) =
          (5 * metricDominationConst) * (M : ℝ) ^ (p - 1 / 2 : ℝ) := by
      calc
        (M : ℝ) ^ (p - 2) * ((5 * metricDominationConst) * (M : ℝ) ^ (3 / 2 : ℝ))
          = (5 * metricDominationConst) * ((M : ℝ) ^ (p - 2) * (M : ℝ) ^ (3 / 2 : ℝ)) := by ring
        _ = (5 * metricDominationConst) * (M : ℝ) ^ ((p - 2) + 3 / 2) := by
            rw [← Real.rpow_add hM_pos]
        _ = (5 * metricDominationConst) * (M : ℝ) ^ (p - 1 / 2 : ℝ) := by
            ring_nf
    calc
      (∫ ω : WalkSpace, supTorusLpEnergy A p ω ∂walkMeasure)
        ≤ (M : ℝ) ^ (p - 2) *
            ∫ ω : WalkSpace, torusLpEnergy A 2 (fun _ ↦ 1) ω ∂walkMeasure := hinterp
      _ ≤ (M : ℝ) ^ (p - 2) * ((5 * metricDominationConst) * (M : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hL2_le (Real.rpow_nonneg hM_pos.le _)
      _ = (5 * metricDominationConst) * (M : ℝ) ^ (p - 1 / 2 : ℝ) := hexp_combine

/-- **Theorem 6.1** (`thm:Main Estimate for Random Exponential Sums`):
For any finite subset `A ⊂ ℕ` and any `p ∈ [2, ∞)`, there exists a constant `C_p > 0` such that
`𝔼[sup_{|a_j| ≤ 1} ‖S_A(a, ·)‖_{L^p(𝕋)}^p] ≤ C_p |A|^{p - 1/2}`. -/
theorem main_randomExpSum_Lp_estimate (A : Finset ℕ) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧
      (∫ ω : WalkSpace, supTorusLpEnergy A p ω ∂walkMeasure) ≤
        C_p * (A.card : ℝ) ^ (p - 1 / 2 : ℝ) := by
  obtain ⟨C_p, hC_pos, hbound⟩ := main_randomExpSum_Lp_estimate_uniform hp
  exact ⟨C_p, hC_pos, hbound A⟩

/-- **Theorem 6.1** (`thm:Main Estimate for Random Exponential Sums`, `eLpNorm` form):
For every `p ∈ [2, ∞)`, there exists a constant `C_p > 0` such that for every finite subset
`A ⊂ ℕ`,
`𝔼[sup_{|a_j| ≤ 1} ‖S_A(a, ·)‖_{L^p(𝕋)}^p] ≤ C_p |A|^{p - 1/2}`, expressed directly via
`MeasureTheory.eLpNorm`. -/
theorem main_randomExpSum_Lp_estimate_eLpNorm {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ A : Finset ℕ,
      (∫ ω : WalkSpace,
        (⨆ a : unitCoeffBall A,
          (MeasureTheory.eLpNorm (fun y : Torus ↦ randomExpSumOn A a.1 y ω)
            (ENNReal.ofReal p) torusHaar).toReal ^ p) ∂walkMeasure) ≤
        C_p * (A.card : ℝ) ^ (p - 1 / 2 : ℝ) := by
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hp
  obtain ⟨C_p, hC_pos, hbound⟩ := main_randomExpSum_Lp_estimate_uniform hp
  refine ⟨C_p, hC_pos, fun A ↦ ?_⟩
  have heq :
      (fun ω : WalkSpace ↦
        ⨆ a : unitCoeffBall A,
          (MeasureTheory.eLpNorm (fun y : Torus ↦ randomExpSumOn A a.1 y ω)
            (ENNReal.ofReal p) torusHaar).toReal ^ p) =
        supTorusLpEnergy A p :=
    funext fun ω ↦ (supTorusLpEnergy_eq_iSup_eLpNorm_rpow A hp_pos ω).symm
  rw [heq]
  exact hbound A

/-! ### Sharpness and Counterexamples for Heuristic Remarks -/

private lemma collisionKernel_one : collisionKernel 1 = 0 :=
  collisionKernel_odd 1 (by decide)

private lemma collisionKernel_two : collisionKernel 2 = 1 / 2 := by
  rw [collisionKernel_even 2 (by decide)]
  norm_num

/-- `collisionKernel` is not globally antitone on `ℕ`: `K(1) = 0 < 1 / 2 = K(2)`, clarifying
the heuristic remark in `Lp_norm.tex` (lines 96 and 1419). -/
theorem not_antitone_collisionKernel : ¬ Antitone collisionKernel := by
  intro h
  have hle : collisionKernel 2 ≤ collisionKernel 1 := h (by norm_num : 1 ≤ 2)
  rw [collisionKernel_one, collisionKernel_two] at hle
  norm_num at hle

/-- For `A = {1, 3}`, `𝔼[‖S_{I_2}(1, ·)‖_{L^2(𝕋)}^2] = 2 < 3 = 𝔼[‖S_A(1, ·)‖_{L^2(𝕋)}^2]`,
disproving the missing-constant inequality in `Lp_norm.tex` (line 1374) and witnessing that
`C > 1` is necessary in Proposition 5.5. -/
theorem expected_torusL2Energy_pair_one_three_gt_interval :
    (∫ ω : WalkSpace,
      torusLpEnergy (initialInterval (({1, 3} : Finset ℕ).card)) 2 (fun _ ↦ 1) ω ∂walkMeasure) <
      ∫ ω : WalkSpace, torusLpEnergy ({1, 3} : Finset ℕ) 2 (fun _ ↦ 1) ω ∂walkMeasure := by
  have hcard : ({1, 3} : Finset ℕ).card = 2 := by decide
  have hLHS :
      (∫ ω : WalkSpace,
        torusLpEnergy (initialInterval (({1, 3} : Finset ℕ).card)) 2 (fun _ ↦ 1) ω ∂walkMeasure) =
        2 := by
    have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
    rw [hcard, expected_interval_torusL2Energy_eq 2, hIcc]
    simp [collisionKernel_one]
  have hRHS :
      (∫ ω : WalkSpace, torusLpEnergy ({1, 3} : Finset ℕ) 2 (fun _ ↦ 1) ω ∂walkMeasure) = 3 := by
    rw [expected_torusL2Energy_eq_collisionKernel, hcard]
    have h1 : ({1, 3} : Finset ℕ).filter (1 < ·) = {3} := by decide
    have h3 : ({1, 3} : Finset ℕ).filter (3 < ·) = ∅ := by decide
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), h1, h3]
    simp [collisionKernel_two]
    norm_num
  rw [hLHS, hRHS]
  norm_num

/-- For `A = {1, 3}`, `a = 1`, and the sample path `ω = (-1, 1, -1, ...)`, one has
`R_1(ω) = -1 = R_3(ω)`, so `‖S_A(a, ·, ω)‖_{L^2(𝕋)}^2 = 4 ≠ 2 = ∑_{j ∈ A} |a_j|^2`,
disproving the collision-ignoring Parseval claim in `Lp_norm.tex` (line 1364). -/
theorem exists_torusL2Energy_ne_sum_norm_sq :
    ∃ (A : Finset ℕ) (a : A → ℂ) (ω : WalkSpace),
      a ∈ unitCoeffBall A ∧ torusLpEnergy A 2 a ω ≠ ∑ j : A, ‖a j‖ ^ 2 := by
  let A : Finset ℕ := {1, 3}
  let a : A → ℂ := fun _ ↦ 1
  let ω : WalkSpace := fun i ↦ if i = 2 then ⟨1, by simp⟩ else ⟨-1, by simp⟩
  refine ⟨A, a, ω, ones_mem_unitCoeffBall A, ?_⟩
  have hstep1 : walkStep 1 ω = -1 := by rw [walkStep_apply]; simp [ω]
  have hstep2 : walkStep 2 ω = 1 := by rw [walkStep_apply]; simp [ω]
  have hstep3 : walkStep 3 ω = -1 := by rw [walkStep_apply]; simp [ω]
  have hR1 : simpleRandomWalk 1 ω = -1 := by
    rw [simpleRandomWalk_succ, simpleRandomWalk_zero, zero_add, hstep1]
  have hR3 : simpleRandomWalk 3 ω = -1 := by
    rw [simpleRandomWalk_succ, simpleRandomWalk_succ, simpleRandomWalk_succ,
      simpleRandomWalk_zero, zero_add, hstep1, hstep2, hstep3]
    norm_num
  have hwalk : ∀ j : A, simpleRandomWalk j.1 ω = -1 := by
    rintro ⟨j, hj⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hR1
    · exact hR3
  have hcard : A.card = 2 := by decide
  have hLHS : torusLpEnergy A 2 a ω = 4 := by
    rw [torusL2Energy_const_one]
    have hterm :
        ∀ j k : A, (if simpleRandomWalk j.1 ω = simpleRandomWalk k.1 ω then (1 : ℝ) else 0) = 1 :=
      fun j k ↦ by simp [(hwalk j).trans (hwalk k).symm]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one, hcard]
    norm_num
  have hRHS : (∑ j : A, ‖a j‖ ^ 2) = 2 := by
    simp [a, hcard]
  rw [hLHS, hRHS]
  norm_num

end Papers.arxiv_2512_16124
