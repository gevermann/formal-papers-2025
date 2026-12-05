module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton P. Barnes, Alex Dytso, H. Vincent
   Poor, "Linearity-Inducing Priors for Poisson Parameter Estimation Under $L^{1}$ Loss",
   arXiv:2505.21102, https://arxiv.org/abs/2505.21102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21102.ChannelMedian
public import Papers.arxiv_2505_21102.SubsequenceLimit

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearity-Inducing Priors and Prescribed Poisson Conditional Medians

This module completes the formalization of Barnes, Dytso, and Poor (`arXiv:2505.21102v1`) under
standard Lean axioms, establishing the exponential-summability bridge, the finite-truncation prior
construction, the main existence theorem for prescribed Poisson conditional medians, total variation
subsequence convergence of truncated priors, the affine-estimator family distinct from Gamma priors,
and concrete intended-domain and counterexample witnesses.

## Main declarations

* `Papers.arxiv_2505_21102.summable_floor_exp_of_summable_rpow_exp` and
  `Papers.arxiv_2505_21102.tailMomentInf_eq_zero_of_summable_rpow_exp`: analytic bridge from the
  real-exponent exponential tail condition to floored-exponent summability and vanishing of all
  polynomial moment-tail infima.
* `Papers.arxiv_2505_21102.truncatedPriorMeasure`,
  `Papers.arxiv_2505_21102.truncatedPriorMeasure_real_singleton`, and
  `Papers.arxiv_2505_21102.poissonCondMedian_truncatedPriorMeasure`: the finite-level truncated
  prior `P_X^{(M)}`, its explicit weights, and exact median matching `f (min y M)` with saturation
  past `M`.
* `Papers.arxiv_2505_21102.exists_prior_poissonCondMedian_eq` and
  `Papers.arxiv_2505_21102.exists_subseq_truncatedPriorMeasure_tendsto_tvDist`: main existence
  theorem for arbitrary cutoffs `c₀ : ℕ∞` and total variation convergence of a subsequence of
  truncated priors for `c₀ = ⊤`.
* `Papers.arxiv_2505_21102.exists_prior_poissonCondMedian_affine` and
  `Papers.arxiv_2505_21102.exists_prior_poissonCondMedian_three_tenths`: affine conditional median
  priors for `0 < a < e⁻¹`, `0 < b`, distinct from every Gamma distribution, instantiated at
  `(a, b) = (3 / 10, 3 / 10)` with Bayesian $L^1$ optimality.
* `Papers.arxiv_2505_21102.exists_strictMono_moment_eq_and_poissonCondMedian_ne`: all-`y`
  moment-splitting witness with a strictly increasing estimator `ftilde` whose exponential tilt
  yields `poissonCondMedian = 1 ≠ ftilde 0`.

## Source correspondence

* Exponential tail bridge and Theorem 1 (`\label{thm:main_theorem}`, eqs. (9)–(11), lines 347–363
  and lines 626–633 of `arXiv:2505.21102v1`): `summable_floor_exp_of_summable_rpow_exp`,
  `tailMomentInf_eq_zero_of_summable_rpow_exp`, `exists_prior_poissonCondMedian_eq`.
* Truncated prior algorithm, eq. (66) (`\label{eq:construcion_alg}`, lines 637–662), and
  conditional median saturation curves in Fig. 3 (`CondMedPoiss.tex`, lines 664–682; Fig. 3's
  labels `M = 2, 4, 8` correspond to `M`-point truncations saturating at `f (M - 1)`, whereas
  eqs. (64)–(66) index an `(M + 1)`-point system saturating at `f M`):
  `truncatedPriorMeasure`, `truncatedPriorMeasure_def`,
  `isProbabilityMeasure_truncatedPriorMeasure`, `truncatedPriorMeasure_compl_eq_zero`,
  `setOf_truncatedPriorMeasure_singleton_ne_zero`, `truncatedPriorMeasure_real_singleton`,
  `poissonCondMedian_truncatedPriorMeasure`.
* Subsequence total variation convergence of truncated priors (Section III-C and Section IV,
  lines 552–662): `exists_subseq_truncatedPriorMeasure_tendsto_tvDist`.
* Corollary 1 (`\label{cor:affine}`, lines 375–392) and Section IV simulation parameters
  `a = b = 0.3` (lines 666–682): `exists_prior_poissonCondMedian_affine`,
  `exists_prior_poissonCondMedian_three_tenths`.
* Section III-A, Lemma 1 (`\label{lem:Moment_Version}`, lines 406–439) left-continuity plateau
  phenomenon for an all-`y` strictly increasing estimator:
  `exists_strictMono_moment_eq_and_poissonCondMedian_ne`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2505_21102

/-! ### Analytic summability bridge -/

/-- From summability of `(f ⌊i / κ⌋₊ / f i)^{i / κ} * exp (f i)` for a strictly increasing positive
sequence `f`, deduce summability of the floored-exponent series
`(f ⌊i / κ⌋₊ / f i)^⌊i / κ⌋₊ * exp (f i)`. -/
theorem summable_floor_exp_of_summable_rpow_exp {f : ℕ → ℝ} (hf : IsIncreasingUpTo ⊤ f)
    {κ : ℝ} (hκ : 1 ≤ κ)
    (hsum : Summable (fun i : ℕ ↦
      (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * Real.exp (f i))) :
    Summable (fun i : ℕ ↦
      (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ (⌊(i : ℝ) / κ⌋₊ : ℕ) * Real.exp (f i)) := by
  let T : ℕ → ℝ := fun i ↦ (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * Real.exp (f i)
  let U : ℕ → ℝ := fun i ↦ (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ (⌊(i : ℝ) / κ⌋₊ : ℕ) * Real.exp (f i)
  have htend : Tendsto T atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hsum.tendsto_cofinite_zero
  have hκ_gt : 1 < κ := by
    rcases lt_or_eq_of_le hκ with hlt | rfl
    · exact hlt
    · exfalso
      obtain ⟨N, hN⟩ := (eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one)))
      have hTN : 1 ≤ T N := by
        dsimp [T]
        rw [div_one, Nat.floor_natCast, div_self (hf.pos N).ne', Real.one_rpow, one_mul]
        exact Real.one_le_exp (hf.pos N).le
      linarith [hN N le_rfl]
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ_gt
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  have hf_bound : ∀ j : ℕ, M₀ ≤ j → f j ≤ (j : ℝ) + 1 := by
    intro j hj
    let m : ℕ := ⌊κ * (j : ℝ)⌋₊ + 1
    have hj_le_m : j ≤ m := by
      have hmul : (j : ℝ) ≤ κ * (j : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hfloor : j ≤ ⌊κ * (j : ℝ)⌋₊ := Nat.le_floor hmul
      omega
    have hm_ge : M₀ ≤ m := hj.trans hj_le_m
    let α : ℝ := (m : ℝ) / κ
    have hj_lt_α : (j : ℝ) < α := by
      dsimp [α, m]
      rw [lt_div_iff₀ hκ_pos, Nat.cast_add, Nat.cast_one, mul_comm (j : ℝ) κ]
      exact Nat.lt_floor_add_one (κ * (j : ℝ))
    have hα_lt_j1 : α < (j : ℝ) + 1 := by
      have hm_le : (m : ℝ) ≤ κ * (j : ℝ) + 1 := by
        have hfl : (⌊κ * (j : ℝ)⌋₊ : ℝ) ≤ κ * (j : ℝ) :=
          Nat.floor_le (mul_nonneg hκ_pos.le (Nat.cast_nonneg j))
        dsimp [m]
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      have hinv : 1 / κ < 1 := (div_lt_one hκ_pos).mpr hκ_gt
      calc
        α = (m : ℝ) / κ := rfl
        _ ≤ (κ * (j : ℝ) + 1) / κ := div_le_div_of_nonneg_right hm_le hκ_pos.le
        _ = (j : ℝ) + 1 / κ := by field_simp [hκ_pos.ne']
        _ < (j : ℝ) + 1 := by linarith
    have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg j) hj_lt_α
    have hfloor_m : ⌊α⌋₊ = j := (Nat.floor_eq_iff hα_pos.le).mpr ⟨hj_lt_α.le, hα_lt_j1⟩
    have hlin : Real.exp 1 * (f m / α) ≤ Real.exp (f m / α) := by
      have h1 : f m / α ≤ Real.exp (f m / α - 1) := by
        linarith [Real.add_one_le_exp (f m / α - 1)]
      rw [Real.exp_sub] at h1
      have h2 := (le_div_iff₀ (Real.exp_pos 1)).mp h1
      rwa [mul_comm] at h2
    have hrpow_le : (Real.exp 1 * (f m / α)) ^ α ≤ Real.exp (f m) := by
      have hpow := Real.rpow_le_rpow (by have := hf.pos m; positivity) hlin hα_pos.le
      have hexp_eq : (Real.exp (f m / α)) ^ α = Real.exp (f m) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_mul_cancel₀ _ hα_pos.ne']
      exact hexp_eq ▸ hpow
    have hTm : (f j / f m) ^ α * Real.exp (f m) ≤ 1 := by
      simpa [T, α, hfloor_m] using (hM₀ m hm_ge).le
    have hexp_le : Real.exp (f m) ≤ (f m / f j) ^ α := by
      have hbase_pos : 0 < (f j / f m) ^ α :=
        Real.rpow_pos_of_pos (div_pos (hf.pos j) (hf.pos m)) α
      have h1 := le_div_iff₀' hbase_pos |>.mpr hTm
      have hinv : ((f j / f m) ^ α)⁻¹ = (f m / f j) ^ α := by
        rw [← Real.inv_rpow (div_pos (hf.pos j) (hf.pos m)).le, inv_div]
      rwa [one_div, hinv] at h1
    have hbase : Real.exp 1 * (f m / α) ≤ f m / f j :=
      (Real.rpow_le_rpow_iff (by have := hf.pos m; positivity)
        (div_pos (hf.pos m) (hf.pos j)).le hα_pos).mp (hrpow_le.trans hexp_le)
    have hfj_le_α : f j ≤ α := by
      have hfm_pos : 0 < f m := hf.pos m
      have hfj_pos : 0 < f j := hf.pos j
      have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hdiv : f m / α ≤ f m / f j := by
        calc
          f m / α = 1 * (f m / α) := (one_mul _).symm
          _ ≤ Real.exp 1 * (f m / α) := mul_le_mul_of_nonneg_right hexp1 (by positivity)
          _ ≤ f m / f j := hbase
      have hmul : f m * f j ≤ f m * α := (div_le_div_iff₀ hα_pos hfj_pos).mp hdiv
      exact le_of_mul_le_mul_left hmul hfm_pos
    exact hfj_le_α.trans hα_lt_j1.le
  let B : ℕ → ℝ := fun i ↦ Real.exp (2 * κ) * T i + Real.exp (2 * κ + 1) * (Real.exp (-1)) ^ i
  have hB_sum : Summable B :=
    (hsum.mul_left (Real.exp (2 * κ))).add
      ((summable_geometric_of_lt_one (Real.exp_pos (-1)).le
        (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))).mul_left
        (Real.exp (2 * κ + 1)))
  have hU_nn : ∀ i : ℕ, 0 ≤ U i := fun i ↦ by
    dsimp [U]
    exact mul_nonneg (pow_nonneg (div_nonneg (hf.pos _).le (hf.pos i).le) _) (Real.exp_pos _).le
  have hshift : Summable (fun m : ℕ ↦ U (m + M₀)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ hU_nn (m + M₀)) (fun m ↦ ?_)
      ((summable_nat_add_iff M₀).mpr hB_sum)
    let i : ℕ := m + M₀
    have hiM : M₀ ≤ i := Nat.le_add_left M₀ m
    let k : ℕ := ⌊(i : ℝ) / κ⌋₊
    let r : ℝ := f k / f i
    have hk_le_i : k ≤ i := Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg i) hκ)
    have hr_pos : 0 < r := div_pos (hf.pos k) (hf.pos i)
    have hr_le_one : r ≤ 1 := (div_le_one (hf.pos i)).mpr (hf.monotone hk_le_i)
    have hT_nn : 0 ≤ T i :=
      mul_nonneg (Real.rpow_nonneg hr_pos.le _) (Real.exp_pos _).le
    have hgeom_nn : 0 ≤ Real.exp (2 * κ + 1) * (Real.exp (-1)) ^ i := by positivity
    by_cases hcase : f i / f k ≤ Real.exp (2 * κ)
    · have hexp : (i : ℝ) / κ - 1 ≤ (k : ℝ) := by
        linarith [Nat.lt_floor_add_one ((i : ℝ) / κ)]
      have hrpow_le : r ^ k ≤ (f i / f k) * r ^ ((i : ℝ) / κ) := by
        calc
          r ^ k = r ^ (k : ℝ) := (Real.rpow_natCast r k).symm
          _ ≤ r ^ ((i : ℝ) / κ - 1) := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one hexp
          _ = r ^ ((i : ℝ) / κ) / r := Real.rpow_sub_one hr_pos.ne' ((i : ℝ) / κ)
          _ = (f i / f k) * r ^ ((i : ℝ) / κ) := by
              dsimp [r]; field_simp [(hf.pos k).ne', (hf.pos i).ne']
      have hU_le : U i ≤ Real.exp (2 * κ) * T i := by
        calc
          U i = r ^ k * Real.exp (f i) := rfl
          _ ≤ ((f i / f k) * r ^ ((i : ℝ) / κ)) * Real.exp (f i) :=
              mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
          _ = (f i / f k) * T i := by dsimp [T, r, k]; ring
          _ ≤ Real.exp (2 * κ) * T i := mul_le_mul_of_nonneg_right hcase hT_nn
      exact hU_le.trans (le_add_of_nonneg_right hgeom_nn)
    · push Not at hcase
      have hr_le_exp : r ≤ Real.exp (-(2 * κ)) := by
        rw [Real.exp_neg]
        have hinv : (f i / f k)⁻¹ ≤ (Real.exp (2 * κ))⁻¹ :=
          inv_anti₀ (Real.exp_pos (2 * κ)) hcase.le
        simpa [r, inv_div] using hinv
      have hexp_k : (i : ℝ) / κ - 1 ≤ (k : ℝ) := by
        linarith [Nat.lt_floor_add_one ((i : ℝ) / κ)]
      have hr_pow_le : r ^ k ≤ Real.exp (-2 * (i : ℝ) + 2 * κ) := by
        calc
          r ^ k ≤ (Real.exp (-(2 * κ))) ^ k := pow_le_pow_left₀ hr_pos.le hr_le_exp k
          _ = (Real.exp (-(2 * κ))) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
          _ = Real.exp (-(2 * κ) * (k : ℝ)) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
          _ ≤ Real.exp (-2 * (i : ℝ) + 2 * κ) := by
              refine Real.exp_le_exp.mpr ?_
              have hmul : -(2 * κ) * (k : ℝ) ≤ -(2 * κ) * ((i : ℝ) / κ - 1) :=
                mul_le_mul_of_nonpos_left hexp_k (by linarith)
              have hid : -(2 * κ) * ((i : ℝ) / κ - 1) = -2 * (i : ℝ) + 2 * κ := by
                field_simp [hκ_pos.ne']; ring
              exact hid ▸ hmul
      have hexp_fi : Real.exp (f i) ≤ Real.exp ((i : ℝ) + 1) :=
        Real.exp_le_exp.mpr (hf_bound i hiM)
      have hU_le : U i ≤ Real.exp (2 * κ + 1) * (Real.exp (-1)) ^ i := by
        calc
          U i = r ^ k * Real.exp (f i) := rfl
          _ ≤ Real.exp (-2 * (i : ℝ) + 2 * κ) * Real.exp ((i : ℝ) + 1) :=
              mul_le_mul hr_pow_le hexp_fi (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp ((2 * κ + 1) + -(i : ℝ)) := by rw [← Real.exp_add]; ring_nf
          _ = Real.exp (2 * κ + 1) * Real.exp (-(i : ℝ)) := by rw [Real.exp_add]
          _ = Real.exp (2 * κ + 1) * (Real.exp (-1)) ^ i := by
              congr 1
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
              ring_nf
      exact hU_le.trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hT_nn))
  exact (summable_nat_add_iff M₀).mp hshift

/-- The exponential tail summability condition implies vanishing of the moment-tail infimum
`tailMomentInf c₀ f y = 0` for every `y : ℕ` and cutoff `c₀ : ℕ∞`. -/
theorem tailMomentInf_eq_zero_of_summable_rpow_exp {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f)
    (hsum : ∃ κ : ℝ, 1 ≤ κ ∧
      Summable (fun i : {i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ c₀} ↦
        (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * Real.exp (f i))) (y : ℕ) :
    tailMomentInf c₀ f y = 0 := by
  obtain ⟨κ, hκ, hsumκ⟩ := hsum
  refine (tailMomentInf_eq_zero_iff_exists_summable (fun i ↦ (hf.pos i).le) y).mpr
    ⟨κ, hκ, Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hsumκ.mul_left (y ! : ℝ))⟩
  · exact mul_nonneg (Real.rpow_nonneg (div_nonneg (hf.pos _).le (hf.pos i.1).le) _)
      (pow_nonneg (hf.pos i.1).le y)
  · have hpow_le : f i.1 ^ y ≤ (y ! : ℝ) * Real.exp (f i.1) := by
      have hterm : f i.1 ^ y / y ! ≤ Real.exp (f i.1) :=
        (Finset.single_le_sum (fun k _ ↦ div_nonneg (pow_nonneg (hf.pos i.1).le k)
          (Nat.cast_nonneg (k !))) (Finset.self_mem_range_succ y)).trans
          (Real.sum_le_exp_of_nonneg (hf.pos i.1).le (y + 1))
      rw [div_le_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos y))] at hterm
      linarith [hterm]
    have hr_nn : 0 ≤ (f ⌊(i.1 : ℝ) / κ⌋₊ / f i.1) ^ ((i.1 : ℝ) / κ) :=
      Real.rpow_nonneg (div_nonneg (hf.pos _).le (hf.pos i.1).le) _
    calc
      (f ⌊(i.1 : ℝ) / κ⌋₊ / f i.1) ^ ((i.1 : ℝ) / κ) * f i.1 ^ y
        ≤ (f ⌊(i.1 : ℝ) / κ⌋₊ / f i.1) ^ ((i.1 : ℝ) / κ) * ((y ! : ℝ) * Real.exp (f i.1)) :=
          mul_le_mul_of_nonneg_left hpow_le hr_nn
      _ = (y ! : ℝ) * ((f ⌊(i.1 : ℝ) / κ⌋₊ / f i.1) ^ ((i.1 : ℝ) / κ) * Real.exp (f i.1)) := by
          ring

/-! ### Finite-truncation prior construction -/

/-- The `M`-truncated exponentially tilted prior `P_X^{(M)}` obtained by exponentially tilting
`truncatedMomentMeasure f M`. -/
noncomputable def truncatedPriorMeasure (f : ℕ → ℝ) (M : ℕ) : Measure ℝ :=
  expTiltMeasure (truncatedMomentMeasure f M)

/-- Definitional unfolding of `truncatedPriorMeasure`. -/
theorem truncatedPriorMeasure_def (f : ℕ → ℝ) (M : ℕ) :
    truncatedPriorMeasure f M = expTiltMeasure (truncatedMomentMeasure f M) :=
  (rfl)

private lemma integrable_exp_truncatedMomentMeasure (f : ℕ → ℝ) (M : ℕ) :
    Integrable Real.exp (truncatedMomentMeasure f M) := by
  rw [truncatedMomentMeasure_def]
  exact integrable_finsetSum_measure.mpr fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Under `IsIncreasingUpTo c₀ f` and `1 ≤ M ≤ c₀`, `truncatedPriorMeasure f M` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_truncatedPriorMeasure {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀) :
    IsProbabilityMeasure (truncatedPriorMeasure f M) := by
  let _ : IsProbabilityMeasure (truncatedMomentMeasure f M) :=
    isProbabilityMeasure_truncatedMomentMeasure hf hM1 hMc
  rw [truncatedPriorMeasure_def]
  exact isProbabilityMeasure_expTiltMeasure (integrable_exp_truncatedMomentMeasure f M)

/-- `truncatedPriorMeasure f M` assigns zero mass to `(truncatedSupportSet f M)ᶜ`. -/
theorem truncatedPriorMeasure_compl_eq_zero {f : ℕ → ℝ} {M : ℕ} :
    truncatedPriorMeasure f M (truncatedSupportSet f M)ᶜ = 0 := by
  rw [truncatedPriorMeasure_def,
    expTiltMeasure_null_iff (integrable_exp_truncatedMomentMeasure f M)]
  exact truncatedMomentMeasure_compl_eq_zero

/-- The set of atoms of `truncatedPriorMeasure f M` coincides with `truncatedSupportSet f M`. -/
theorem setOf_truncatedPriorMeasure_singleton_ne_zero {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀) :
    {w : ℝ | truncatedPriorMeasure f M {w} ≠ 0} = truncatedSupportSet f M := by
  rw [truncatedPriorMeasure_def,
    setOf_expTiltMeasure_singleton_ne_zero (integrable_exp_truncatedMomentMeasure f M)]
  exact setOf_truncatedMomentMeasure_singleton_ne_zero hf hM1 hMc

/-- Explicit point-mass formula for `truncatedPriorMeasure f M` at `{f j.1}`. -/
theorem truncatedPriorMeasure_real_singleton {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀)
    (j : Fin (M + 1)) :
    (truncatedPriorMeasure f M).real {f j.1} =
      splitMomentProbVec M (fun i ↦ f i.1) j * Real.exp (f j.1) /
        ∑ i : Fin (M + 1), splitMomentProbVec M (fun k ↦ f k.1) i * Real.exp (f i.1) := by
  let P_W := truncatedMomentMeasure f M
  have hint : Integrable Real.exp P_W := integrable_exp_truncatedMomentMeasure f M
  have hZ_eq : ∫ w, Real.exp w ∂P_W =
      ∑ i : Fin (M + 1), splitMomentProbVec M (fun k ↦ f k.1) i * Real.exp (f i.1) :=
    integral_truncatedMomentMeasure hf hM1 hMc Real.exp
  have hZ_lint : ∫⁻ w, ENNReal.ofReal (Real.exp w) ∂P_W = ENNReal.ofReal (∫ w, Real.exp w ∂P_W) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w ↦ (Real.exp_pos w).le)).symm
  have hnum_eq : ∫ w in {f j.1}, Real.exp w ∂P_W =
      splitMomentProbVec M (fun i ↦ f i.1) j * Real.exp (f j.1) := by
    rw [setIntegral_truncatedMomentMeasure hf hM1 hMc (measurableSet_singleton (f j.1)) Real.exp]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : f i.1 ≠ f j.1 := (hf.strictMonoOn_Iic hMc).injective.ne hij
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hnum_lint : ∫⁻ w in {f j.1}, ENNReal.ofReal (Real.exp w) ∂P_W =
      ENNReal.ofReal (∫ w in {f j.1}, Real.exp w ∂P_W) :=
    (ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun w ↦ (Real.exp_pos w).le)).symm
  have hp := isSplitMomentProbVec_splitMomentProbVec hM1 (fun i ↦ hf.pos i.1)
    (hf.strictMonoOn_Iic hMc)
  have hZ_pos : 0 < ∫ w, Real.exp w ∂P_W := by
    rw [hZ_eq]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hp.1 i) (Real.exp_pos _).le)
      ⟨j, Finset.mem_univ j, mul_pos (hp.pos hM1 (fun i ↦ hf.pos i.1)
        (hf.strictMonoOn_Iic hMc) j) (Real.exp_pos _)⟩
  have hnum_nn : 0 ≤ ∫ w in {f j.1}, Real.exp w ∂P_W :=
    hnum_eq ▸ mul_nonneg (hp.1 j) (Real.exp_pos _).le
  rw [truncatedPriorMeasure_def, Measure.real, expTiltMeasure_def, smul_apply,
    withDensity_apply _ (measurableSet_singleton (f j.1)), smul_eq_mul, hZ_lint, hnum_lint,
    ← ENNReal.ofReal_inv_of_pos hZ_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZ_pos.le) hnum_nn), inv_mul_eq_div,
    hnum_eq, hZ_eq]

/-- Under `truncatedPriorMeasure f M`, the Poisson conditional median equals `f y` for `y < M`
and saturates at `f M` for `M ≤ y`. -/
theorem poissonCondMedian_truncatedPriorMeasure {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f) {M : ℕ} (hM1 : 1 ≤ M) (hMc : (M : ℕ∞) ≤ c₀) (y : ℕ) :
    poissonCondMedian (truncatedPriorMeasure f M) y = f (min y M) := by
  let P_W := truncatedMomentMeasure f M
  let _ : IsProbabilityMeasure P_W := isProbabilityMeasure_truncatedMomentMeasure hf hM1 hMc
  have hneg : P_W (Set.Iio 0) = 0 := truncatedMomentMeasure_Iio_zero hf
  have hpos : P_W (Set.Ioi 0) ≠ 0 := by
    have h0_mem : f 0 ∈ truncatedSupportSet f M := ⟨1, by omega, by omega, by simp⟩
    have h0_atom : P_W {f 0} ≠ 0 := by
      rw [← setOf_truncatedMomentMeasure_singleton_ne_zero hf hM1 hMc] at h0_mem
      exact h0_mem
    exact fun h0 ↦ h0_atom (measure_mono_null (Set.singleton_subset_iff.mpr (hf.pos 0)) h0)
  have hint : Integrable Real.exp P_W := integrable_exp_truncatedMomentMeasure f M
  rw [truncatedPriorMeasure_def]
  rcases lt_or_ge y M with hyM | hMy
  · rw [min_eq_left hyM.le, poissonCondMedian_expTiltMeasure_eq_iff_of_moment_eq hneg hpos hint
      (hf.pos y).le (integral_truncatedMomentMeasure_Iic_eq_Ioi hf hM1 hMc hyM)]
    intro x hx
    have hy_mem : f y ∈ truncatedSupportSet f M := ⟨y + 1, by omega, by omega, by simp⟩
    have hy_atom : P_W {f y} ≠ 0 := by
      rw [← setOf_truncatedMomentMeasure_singleton_ne_zero hf hM1 hMc] at hy_mem
      exact hy_mem
    exact fun h0 ↦ hy_atom (measure_mono_null
      (Set.singleton_subset_iff.mpr (⟨hx, le_rfl⟩ : f y ∈ Set.Ioc x (f y))) h0)
  · rw [min_eq_right hMy]
    refine poissonCondMedian_expTiltMeasure_eq_of_lt_of_le hneg hpos hint (hf.pos M).le
      (fun x hx0 hxf ↦ integral_truncatedMomentMeasure_Iic_lt_Ioi_of_ge hf hM1 hMc hMy hx0 hxf) ?_
    rw [integral_truncatedMomentMeasure_Ioi_f_M_eq_zero hf M y, setIntegral_truncatedMomentMeasure
      hf hM1 hMc measurableSet_Iic (fun w ↦ w ^ y)]
    have hp := isSplitMomentProbVec_splitMomentProbVec hM1 (fun i ↦ hf.pos i.1)
      (hf.strictMonoOn_Iic hMc)
    exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg
      (fun _ _ ↦ mul_nonneg (hp.1 i) (pow_nonneg (hf.pos i.1).le y)) _

/-! ### Subsequence total-variation convergence and main existence theorem -/

private lemma sum_dirac_apply_measurable' (w : ℕ → ℝ) {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsp : Summable p) {s : Set ℝ} (hs : MeasurableSet s) :
    (Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (p i) • Measure.dirac (w i))) s =
      ENNReal.ofReal (∑' i : ℕ, (w ⁻¹' s).indicator p i) := by
  rw [Measure.sum_apply _ hs, ENNReal.ofReal_tsum_of_nonneg
    (fun i ↦ Set.indicator_nonneg (fun j _ ↦ hp j) i) (hsp.indicator (w ⁻¹' s))]
  refine tsum_congr fun i ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hi : w i ∈ s <;> simp [Set.mem_preimage, hi]

private lemma expTiltMeasure_sum_dirac (f : ℕ → ℝ) {q : ℕ → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hq0 : ∃ i, 0 < q i) (hsq_exp : Summable (fun i : ℕ ↦ q i * Real.exp (f i))) :
    let Z : ℝ := ∑' i : ℕ, q i * Real.exp (f i)
    Integrable Real.exp (Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (q i) • Measure.dirac (f i))) ∧
      expTiltMeasure (Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (q i) • Measure.dirac (f i))) =
        Measure.sum (fun i : ℕ ↦
          ENNReal.ofReal (q i * Real.exp (f i) / Z) • Measure.dirac (f i)) := by
  intro Z
  let μ := Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (q i) • Measure.dirac (f i))
  have hint : Integrable Real.exp μ := by
    refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
    refine hsq_exp.congr fun i ↦ ?_
    rw [ENNReal.toReal_ofReal (hq i), Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  have hZ_eq : ∫ w, Real.exp w ∂μ = Z := by
    rw [integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
    refine tsum_congr fun i ↦ ?_
    rw [ENNReal.toReal_ofReal (hq i), smul_eq_mul]
  have hZ_pos : 0 < Z := by
    obtain ⟨i₀, hi₀⟩ := hq0
    exact hsq_exp.tsum_pos (fun i ↦ mul_nonneg (hq i) (Real.exp_pos _).le) i₀
      (mul_pos hi₀ (Real.exp_pos _))
  have hnorm_nn : ∀ i : ℕ, 0 ≤ q i * Real.exp (f i) / Z := fun i ↦
    div_nonneg (mul_nonneg (hq i) (Real.exp_pos _).le) hZ_pos.le
  have hnorm_sum : Summable (fun i : ℕ ↦ q i * Real.exp (f i) / Z) := hsq_exp.div_const Z
  refine ⟨hint, ?_⟩
  ext s hs
  have hZ_lint : ∫⁻ w, ENNReal.ofReal (Real.exp w) ∂μ = ENNReal.ofReal Z := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w ↦ (Real.exp_pos w).le), hZ_eq]
  have hset_int : ∫ w in s, Real.exp w ∂μ =
      ∑' i : ℕ, (f ⁻¹' s).indicator (fun j ↦ q j * Real.exp (f j)) i := by
    classical
    rw [← integral_indicator hs, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
    refine tsum_congr fun i ↦ ?_
    rw [ENNReal.toReal_ofReal (hq i), smul_eq_mul, Set.indicator_apply]
    by_cases hi : f i ∈ s <;> simp [Set.mem_preimage, hi]
  have hset_lint : ∫⁻ w in s, ENNReal.ofReal (Real.exp w) ∂μ =
      ENNReal.ofReal (∑' i : ℕ, (f ⁻¹' s).indicator (fun j ↦ q j * Real.exp (f j)) i) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun w ↦ (Real.exp_pos w).le), hset_int]
  have htsum_div :
      Z⁻¹ * ∑' i : ℕ, (f ⁻¹' s).indicator (fun j ↦ q j * Real.exp (f j)) i =
        ∑' i : ℕ, (f ⁻¹' s).indicator (fun j ↦ q j * Real.exp (f j) / Z) i := by
    rw [← (hsq_exp.indicator (f ⁻¹' s)).tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    by_cases hi : f i ∈ s <;> simp [Set.mem_preimage, hi, div_eq_inv_mul]
  rw [expTiltMeasure_def, smul_apply, withDensity_apply _ hs, smul_eq_mul, hZ_lint, hset_lint,
    ← ENNReal.ofReal_inv_of_pos hZ_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
    htsum_div, sum_dirac_apply_measurable' f hnorm_nn hnorm_sum hs]

private lemma exists_subseq_expTilt_data {f : ℕ → ℝ} (hf : IsIncreasingUpTo ⊤ f)
    (hsum : ∃ κ : ℝ, 1 ≤ κ ∧
      Summable (fun i : {i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ ⊤} ↦
        (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * Real.exp (f i))) :
    ∃ (P_W : Measure ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ (∀ k : ℕ, 1 ≤ ψ k) ∧
      IsProbabilityMeasure P_W ∧ P_W (Set.Iio 0) = 0 ∧ P_W (Set.Ioi 0) ≠ 0 ∧
      Integrable Real.exp P_W ∧
      IsProbabilityMeasure (expTiltMeasure P_W) ∧
      expTiltMeasure P_W (supportSet f)ᶜ = 0 ∧
      {w : ℝ | expTiltMeasure P_W {w} ≠ 0} = supportSet f ∧
      (∀ y : ℕ, ∫ w in Set.Iic (f y), w ^ y ∂P_W = ∫ w in Set.Ioi (f y), w ^ y ∂P_W) ∧
      (∀ y : ℕ, poissonCondMedian (expTiltMeasure P_W) y = f y) ∧
      Tendsto (fun k ↦ tvDist (truncatedPriorMeasure f (ψ k)) (expTiltMeasure P_W))
        atTop (𝓝 0) := by
  obtain ⟨κ, hκ, hsumκ⟩ := hsum
  let e : ℕ ≃ {i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ ⊤} :=
    { toFun := fun m ↦ ⟨m + 1, by omega, le_top⟩
      invFun := fun i ↦ i.1 - 1
      left_inv := fun _ ↦ rfl
      right_inv := fun i ↦ by ext; have := i.2.1; dsimp; omega }
  have hsum_nat : Summable (fun i : ℕ ↦
      (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * Real.exp (f i)) :=
    (summable_nat_add_iff 1).mp (e.summable_iff.mpr hsumκ)
  have hU_sum : Summable (fun i : ℕ ↦
      (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ (⌊(i : ℝ) / κ⌋₊ : ℕ) * Real.exp (f i)) :=
    summable_floor_exp_of_summable_rpow_exp hf hκ hsum_nat
  let U : ℕ → ℝ := fun i ↦ (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ (⌊(i : ℝ) / κ⌋₊ : ℕ) * Real.exp (f i)
  have htail : ∀ y : ℕ, tailMomentInf ⊤ f y = 0 := fun y ↦
    tailMomentInf_eq_zero_of_summable_rpow_exp hf ⟨κ, hκ, hsumκ⟩ y
  obtain ⟨P_W, p, ψ, hψ_mono, hψ1, hp_pos, _, _, hPW_eq, hPW_prob, hPW_compl, hPW_atoms,
    hPW_real, hp_tendsto, _, hPW_tail, _, hPW_mom⟩ := exists_subseq_moment_measure hf htail
  have hf_mono : StrictMono f := (isIncreasingUpTo_top_iff.mp hf).2
  have hneg : P_W (Set.Iio 0) = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) hPW_compl
    rintro ⟨i, _, rfl⟩
    exact not_le_of_gt (Set.mem_Iio.mp hw) (hf.pos (i - 1)).le
  have hpos : P_W (Set.Ioi 0) ≠ 0 := by
    have hf0_atom : P_W {f 0} ≠ 0 := by
      have hmem : f 0 ∈ {w : ℝ | P_W {w} ≠ 0} := hPW_atoms.symm ▸ ⟨1, le_rfl, rfl⟩
      exact hmem
    exact fun h0 ↦ hf0_atom (measure_mono_null (Set.singleton_subset_iff.mpr (hf.pos 0)) h0)
  have hp_exp_le : ∀ i : ℕ, p i * Real.exp (f i) ≤ U i := fun i ↦ by
    have hle_Ici : p i ≤ P_W.real (Set.Ici (f i)) := by
      rw [← hPW_real i]
      exact measureReal_mono (Set.singleton_subset_iff.mpr le_rfl)
    exact mul_le_mul_of_nonneg_right (hle_Ici.trans (hPW_tail hκ i)) (Real.exp_pos _).le
  have hp_exp_sum : Summable (fun i : ℕ ↦ p i * Real.exp (f i)) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hp_pos i).le (Real.exp_pos _).le)
      hp_exp_le hU_sum
  have hPW_tilt := expTiltMeasure_sum_dirac f (fun i ↦ (hp_pos i).le) ⟨0, hp_pos 0⟩ hp_exp_sum
  have hint_exp : Integrable Real.exp P_W := hPW_eq ▸ hPW_tilt.1
  have hPX_prob : IsProbabilityMeasure (expTiltMeasure P_W) :=
    isProbabilityMeasure_expTiltMeasure hint_exp
  have hPX_compl : expTiltMeasure P_W (supportSet f)ᶜ = 0 :=
    (expTiltMeasure_null_iff hint_exp).mpr hPW_compl
  have hPX_atoms : {w : ℝ | expTiltMeasure P_W {w} ≠ 0} = supportSet f := by
    rw [setOf_expTiltMeasure_singleton_ne_zero hint_exp, hPW_atoms]
  have hmed_all : ∀ y : ℕ, poissonCondMedian (expTiltMeasure P_W) y = f y := fun y ↦
    poissonCondMedian_expTiltMeasure_eq_of_singleton_ne_zero hneg hpos hint_exp
      (fun n ↦ (hf.pos n).le) hPW_mom (fun n ↦ by
        have hmem : f n ∈ {w : ℝ | P_W {w} ≠ 0} :=
          hPW_atoms.symm ▸ ⟨n + 1, by omega, by simp⟩
        exact hmem) y
  let pk : ℕ → ℕ → ℝ := fun k i ↦ (truncatedMomentMeasure f (ψ k)).real {f i}
  have hpk_eq : ∀ k i : ℕ,
      pk k i = if h : i < ψ k + 1 then splitMomentProbVec (ψ k) (fun j ↦ f j.1) ⟨i, h⟩ else 0 := by
    intro k i
    dsimp [pk]
    split_ifs with hi
    · exact truncatedMomentMeasure_real_singleton hf (hψ1 k) le_top ⟨i, hi⟩
    · rw [truncatedMomentMeasure_real_apply hf (hψ1 k) le_top]
      refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem ?_ _
      simp only [Set.mem_singleton_iff]
      exact (hf_mono (by omega : j.1 < i)).ne
  have hpk_nn : ∀ k i : ℕ, 0 ≤ pk k i := fun _ _ ↦ measureReal_nonneg
  have hpk_sum : ∀ k : ℕ, Summable (pk k) := fun k ↦
    summable_of_ne_finset_zero (s := Finset.range (ψ k + 1)) fun i hi ↦ by
      simp only [Finset.mem_range, not_lt] at hi
      rw [hpk_eq, dite_eq_right (not_lt_of_ge hi)]
  have hpk_exp_le : ∀ k i : ℕ, pk k i * Real.exp (f i) ≤ U i := fun k i ↦ by
    have _ : IsProbabilityMeasure (truncatedMomentMeasure f (ψ k)) :=
      isProbabilityMeasure_truncatedMomentMeasure hf (hψ1 k) le_top
    have hle_Ici : pk k i ≤ (truncatedMomentMeasure f (ψ k)).real (Set.Ici (f i)) :=
      measureReal_mono (Set.singleton_subset_iff.mpr le_rfl)
    exact mul_le_mul_of_nonneg_right
      (hle_Ici.trans (truncatedMomentMeasure_real_Ici_le_pow_floor hf (hψ1 k) le_top hκ i))
      (Real.exp_pos _).le
  have hpk_exp_sum : ∀ k : ℕ, Summable (fun i : ℕ ↦ pk k i * Real.exp (f i)) := fun k ↦
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hpk_nn k i) (Real.exp_pos _).le)
      (hpk_exp_le k) hU_sum
  have hTMM_eq : ∀ k : ℕ, truncatedMomentMeasure f (ψ k) =
      Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (pk k i) • Measure.dirac (f i)) := fun k ↦ by
    ext s hs
    rw [truncatedMomentMeasure_def, sum_apply,
      sum_dirac_apply_measurable' f (hpk_nn k) (hpk_sum k) hs]
    have htsum : (∑' i : ℕ, (f ⁻¹' s).indicator (pk k) i) =
        ∑ i ∈ Finset.range (ψ k + 1), (f ⁻¹' s).indicator (pk k) i :=
      tsum_eq_sum fun i hi ↦ by
        simp only [Finset.mem_range, not_lt] at hi
        exact Set.indicator_apply_eq_zero.mpr fun _ ↦ by
          rw [hpk_eq, dite_eq_right (not_lt_of_ge hi)]
    rw [htsum, ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ Set.indicator_nonneg (fun j _ ↦ hpk_nn k j) i), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    by_cases hj : f j.1 ∈ s <;> simp [Set.mem_preimage, hj, hpk_eq, j.is_lt]
  let Zk : ℕ → ℝ := fun k ↦ ∑' i : ℕ, pk k i * Real.exp (f i)
  let Z : ℝ := ∑' i : ℕ, p i * Real.exp (f i)
  have hpk0_pos : ∀ k : ℕ, 0 < pk k 0 := fun k ↦ by
    rw [hpk_eq k 0, dite_eq_left (by omega : 0 < ψ k + 1)]
    exact (isSplitMomentProbVec_splitMomentProbVec (hψ1 k) (fun j ↦ hf.pos j.1)
      (hf.strictMonoOn_Iic le_top)).pos (hψ1 k) (fun j ↦ hf.pos j.1)
      (hf.strictMonoOn_Iic le_top) 0
  have hZk_pos : ∀ k : ℕ, 0 < Zk k := fun k ↦
    (hpk_exp_sum k).tsum_pos (fun i ↦ mul_nonneg (hpk_nn k i) (Real.exp_pos _).le) 0
      (mul_pos (hpk0_pos k) (Real.exp_pos _))
  have hZ_pos : 0 < Z :=
    hp_exp_sum.tsum_pos (fun i ↦ mul_nonneg (hp_pos i).le (Real.exp_pos _).le) 0
      (mul_pos (hp_pos 0) (Real.exp_pos _))
  have hZk_tend : Tendsto Zk atTop (𝓝 Z) :=
    tendsto_tsum_of_dominated_convergence hU_sum
      (fun i ↦ (hp_tendsto i).mul_const (Real.exp (f i)))
      (Eventually.of_forall fun k i ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hpk_nn k i) (Real.exp_pos _).le)]
        exact hpk_exp_le k i)
  have hl1_unnorm :
      Tendsto (fun k ↦ ∑' i : ℕ, |pk k i * Real.exp (f i) - p i * Real.exp (f i)|)
        atTop (𝓝 0) := by
    have hdom := tendsto_tsum_of_dominated_convergence (hU_sum.add hU_sum)
      (g := fun _ : ℕ ↦ (0 : ℝ))
      (fun i ↦ by
        simpa using (((hp_tendsto i).mul_const (Real.exp (f i))).sub
          (tendsto_const_nhds (x := p i * Real.exp (f i)))).abs)
      (Eventually.of_forall fun k i ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        calc
          |pk k i * Real.exp (f i) - p i * Real.exp (f i)|
            ≤ |pk k i * Real.exp (f i)| + |p i * Real.exp (f i)| := abs_sub _ _
          _ = pk k i * Real.exp (f i) + p i * Real.exp (f i) := by
              rw [abs_of_nonneg (mul_nonneg (hpk_nn k i) (Real.exp_pos _).le),
                abs_of_nonneg (mul_nonneg (hp_pos i).le (Real.exp_pos _).le)]
          _ ≤ U i + U i := add_le_add (hpk_exp_le k i) (hp_exp_le i))
    simpa using hdom
  have hl1_norm :
      Tendsto (fun k ↦ ∑' i : ℕ,
          |pk k i * Real.exp (f i) / Zk k - p i * Real.exp (f i) / Z|) atTop (𝓝 0) := by
    have hbound_tend :
        Tendsto (fun k ↦ (∑' i : ℕ, |pk k i * Real.exp (f i) - p i * Real.exp (f i)|) / Z +
            |Z - Zk k| / Z) atTop (𝓝 0) := by
      have h0 : 𝓝 ((0 : ℝ) / Z + |Z - Z| / Z) = 𝓝 0 := by simp
      rw [← h0]
      exact (hl1_unnorm.div_const Z).add (((tendsto_const_nhds.sub hZk_tend).abs).div_const Z)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tend
      (fun k ↦ tsum_nonneg fun i ↦ abs_nonneg _) fun k ↦ ?_
    have hs1 : Summable (fun i : ℕ ↦ pk k i * Real.exp (f i) / Zk k) :=
      (hpk_exp_sum k).div_const (Zk k)
    have hs2 : Summable (fun i : ℕ ↦ p i * Real.exp (f i) / Z) := hp_exp_sum.div_const Z
    have hs_lhs : Summable (fun i : ℕ ↦
        |pk k i * Real.exp (f i) / Zk k - p i * Real.exp (f i) / Z|) := (hs1.sub hs2).abs
    have hs_rhs1 : Summable (fun i : ℕ ↦
        |pk k i * Real.exp (f i) - p i * Real.exp (f i)| / Z) :=
      ((hpk_exp_sum k).sub hp_exp_sum).abs.div_const Z
    have hs_rhs2 : Summable (fun i : ℕ ↦
        (pk k i * Real.exp (f i) / Zk k) * (|Z - Zk k| / Z)) := hs1.mul_right _
    have hpt : ∀ i : ℕ,
        |pk k i * Real.exp (f i) / Zk k - p i * Real.exp (f i) / Z| ≤
          |pk k i * Real.exp (f i) - p i * Real.exp (f i)| / Z +
            (pk k i * Real.exp (f i) / Zk k) * (|Z - Zk k| / Z) := fun i ↦ by
      have hid : pk k i * Real.exp (f i) / Zk k - p i * Real.exp (f i) / Z =
          (pk k i * Real.exp (f i) - p i * Real.exp (f i)) / Z +
            (pk k i * Real.exp (f i) / Zk k) * ((Z - Zk k) / Z) := by
        field_simp [(hZk_pos k).ne', hZ_pos.ne']
        ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hZ_pos, abs_mul,
        abs_of_nonneg (div_nonneg (mul_nonneg (hpk_nn k i) (Real.exp_pos _).le) (hZk_pos k).le),
        abs_div, abs_of_pos hZ_pos]
    calc
      ∑' i : ℕ, |pk k i * Real.exp (f i) / Zk k - p i * Real.exp (f i) / Z|
        ≤ ∑' i : ℕ, (|pk k i * Real.exp (f i) - p i * Real.exp (f i)| / Z +
            (pk k i * Real.exp (f i) / Zk k) * (|Z - Zk k| / Z)) :=
          hs_lhs.tsum_le_tsum hpt (hs_rhs1.add hs_rhs2)
      _ = (∑' i : ℕ, |pk k i * Real.exp (f i) - p i * Real.exp (f i)|) / Z +
            (∑' i : ℕ, pk k i * Real.exp (f i) / Zk k) * (|Z - Zk k| / Z) := by
          rw [hs_rhs1.tsum_add hs_rhs2, tsum_div_const, tsum_mul_right]
      _ = (∑' i : ℕ, |pk k i * Real.exp (f i) - p i * Real.exp (f i)|) / Z +
            |Z - Zk k| / Z := by
          rw [tsum_div_const, div_self (hZk_pos k).ne', one_mul]
  have htv : Tendsto (fun k ↦ tvDist (truncatedPriorMeasure f (ψ k)) (expTiltMeasure P_W))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1_norm
      (fun _ ↦ tvDist_nonneg) fun k ↦ ?_
    have hk_tilt := expTiltMeasure_sum_dirac f (hpk_nn k) ⟨0, hpk0_pos k⟩ (hpk_exp_sum k)
    rw [truncatedPriorMeasure_def, hTMM_eq k, hk_tilt.2, hPW_eq, hPW_tilt.2]
    exact tvDist_sum_dirac_le_tsum_abs f
      (fun i ↦ div_nonneg (mul_nonneg (hpk_nn k i) (Real.exp_pos _).le) (hZk_pos k).le)
      (fun i ↦ div_nonneg (mul_nonneg (hp_pos i).le (Real.exp_pos _).le) hZ_pos.le)
      ((hpk_exp_sum k).div_const (Zk k)) (hp_exp_sum.div_const Z)
  exact ⟨P_W, ψ, hψ_mono, hψ1, hPW_prob, hneg, hpos, hint_exp, hPX_prob, hPX_compl, hPX_atoms,
    hPW_mom, hmed_all, htv⟩

/-- Total variation subsequence convergence of truncated priors in the unbounded case `c₀ = ⊤`:
there exist a probability prior `P_X` inducing `poissonCondMedian P_X y = f y` for all `y : ℕ`
and a strictly increasing subsequence `ψ : ℕ → ℕ` (`1 ≤ ψ k`) along which
`tvDist (truncatedPriorMeasure f (ψ k)) P_X → 0`. -/
theorem exists_subseq_truncatedPriorMeasure_tendsto_tvDist {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo ⊤ f)
    (hsum : ∃ κ : ℝ, 1 ≤ κ ∧
      Summable (fun i : {i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ ⊤} ↦
        (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * Real.exp (f i))) :
    ∃ (P_X : Measure ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ (∀ k : ℕ, 1 ≤ ψ k) ∧
      IsProbabilityMeasure P_X ∧ P_X (supportSet f)ᶜ = 0 ∧
      {w : ℝ | P_X {w} ≠ 0} = supportSet f ∧
      (∀ y : ℕ, poissonCondMedian P_X y = f y) ∧
      Filter.Tendsto (fun k ↦ tvDist (truncatedPriorMeasure f (ψ k)) P_X)
        Filter.atTop (nhds 0) := by
  obtain ⟨P_W, ψ, hψ_mono, hψ1, _, _, _, _, hPX_prob, hPX_compl, hPX_atoms, _, hmed_all,
    htv⟩ := exists_subseq_expTilt_data hf hsum
  exact ⟨expTiltMeasure P_W, ψ, hψ_mono, hψ1, hPX_prob, hPX_compl, hPX_atoms, hmed_all, htv⟩

private lemma supportSet_eq_truncatedSupportSet_of_coe' {c : ℕ} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo (c : ℕ∞) f) :
    supportSet f = truncatedSupportSet f c := by
  refine Set.Subset.antisymm ?_ (truncatedSupportSet_subset_supportSet f c)
  rintro w ⟨i, hi1, rfl⟩
  by_cases hic : i ≤ c + 1
  · exact ⟨i, hi1, hic, rfl⟩
  · refine ⟨c + 1, by omega, le_rfl, ?_⟩
    simpa using hf.eq_of_ge rfl (by omega : c ≤ i - 1)

/-- Main existence theorem: for every cutoff `c₀ : ℕ∞` and estimator `f : ℕ → ℝ` satisfying
`IsIncreasingUpTo c₀ f` and the exponential tail summability condition for some `κ ≥ 1`, there
exists a probability prior `P_X` supported on `supportSet f` (with exact atom set `supportSet f`)
inducing `poissonCondMedian P_X y = f y` for all `y : ℕ`. -/
theorem exists_prior_poissonCondMedian_eq {c₀ : ℕ∞} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo c₀ f)
    (hsum : ∃ κ : ℝ, 1 ≤ κ ∧
      Summable (fun i : {i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ c₀} ↦
        (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * Real.exp (f i))) :
    ∃ P_X : Measure ℝ, IsProbabilityMeasure P_X ∧ P_X (supportSet f)ᶜ = 0 ∧
      {w : ℝ | P_X {w} ≠ 0} = supportSet f ∧
      ∀ y : ℕ, poissonCondMedian P_X y = f y := by
  cases c₀ with
  | top =>
    obtain ⟨P_X, _, _, _, hprob, hcompl, hatoms, hmed, _⟩ :=
      exists_subseq_truncatedPriorMeasure_tendsto_tvDist hf hsum
    exact ⟨P_X, hprob, hcompl, hatoms, hmed⟩
  | coe c =>
    have hsupp : supportSet f = truncatedSupportSet f c :=
      supportSet_eq_truncatedSupportSet_of_coe' hf
    by_cases hc0 : c = 0
    · subst hc0
      have hsupp0 : supportSet f = {f 0} := by
        rw [hsupp]
        ext w
        simp only [mem_truncatedSupportSet_iff, Set.mem_singleton_iff]
        refine ⟨?_, fun hw ↦ ⟨1, le_rfl, le_rfl, hw⟩⟩
        rintro ⟨i, hi1, hi1', hw⟩
        obtain rfl : i = 1 := by omega
        simpa using hw
      refine ⟨Measure.dirac (f 0), inferInstance, ?_, ?_, fun y ↦ ?_⟩
      · rw [hsupp0, Measure.dirac_apply' _ (measurableSet_singleton (f 0)).compl]
        simp
      · rw [hsupp0]
        ext w
        rw [Set.mem_ofPred_eq, Set.mem_singleton_iff,
          Measure.dirac_apply' _ (measurableSet_singleton w)]
        by_cases hw : w = f 0 <;> simp [hw]
      · rw [poissonCondMedian_dirac (hf.pos 0) y, hf.eq_of_ge rfl (Nat.zero_le y)]
    · have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
      refine ⟨truncatedPriorMeasure f c,
        isProbabilityMeasure_truncatedPriorMeasure hf hc1 le_rfl,
        by rw [hsupp]; exact truncatedPriorMeasure_compl_eq_zero,
        by rw [hsupp]; exact setOf_truncatedPriorMeasure_singleton_ne_zero hf hc1 le_rfl,
        fun y ↦ ?_⟩
      rw [poissonCondMedian_truncatedPriorMeasure hf hc1 le_rfl y]
      rcases le_or_gt y c with hyc | hcy
      · rw [min_eq_left hyc]
      · rw [min_eq_right hcy.le, hf.eq_of_ge rfl hcy.le]

/-! ### Affine conditional medians, Gamma distinction, and concrete witnesses -/

private lemma affine_isIncreasingUpTo {a b : ℝ} (ha0 : 0 < a) (hb : 0 < b) :
    IsIncreasingUpTo ⊤ (fun y : ℕ ↦ a * y + b) := by
  rw [isIncreasingUpTo_top_iff]
  refine ⟨fun y ↦ by positivity, fun x y hxy ↦ ?_⟩
  have hxy' : (x : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hxy
  linarith [mul_lt_mul_of_pos_left hxy' ha0]

private lemma affine_summable_rpow_exp {a b : ℝ} (ha0 : 0 < a) (hae : a < (Real.exp 1)⁻¹)
    (hb : 0 < b) :
    ∃ κ : ℝ, 1 ≤ κ ∧
      Summable (fun i : {i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ ⊤} ↦
        ((a * (⌊(i : ℝ) / κ⌋₊ : ℕ) + b) / (a * i + b)) ^ ((i : ℝ) / κ) *
          Real.exp (a * i + b)) := by
  let κ : ℝ := Real.exp 1
  have hκ1 : 1 ≤ κ := Real.one_le_exp zero_le_one
  have hκ_pos : 0 < κ := Real.exp_pos 1
  let r : ℝ := Real.exp (a - κ⁻¹)
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hae)
  have hgeom : Summable (fun i : ℕ ↦ Real.exp (b / a + b) * r ^ i) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left (Real.exp (b / a + b))
  refine ⟨κ, hκ1, Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
    (hgeom.comp_injective Subtype.val_injective)⟩
  · exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _)
      (Real.exp_pos _).le
  · have hi1 : 1 ≤ i.1 := i.2.1
    have hi_pos : (0 : ℝ) < i.1 := Nat.cast_pos.mpr hi1
    let fl : ℝ := (⌊(i.1 : ℝ) / κ⌋₊ : ℕ)
    have hfl_le : fl ≤ (i.1 : ℝ) / κ := Nat.floor_le (by positivity)
    have hratio_le : (a * fl + b) / (a * i.1 + b) ≤ Real.exp (-1 + κ * b / (a * i.1)) := by
      have hnum_le : a * fl + b ≤ a * ((i.1 : ℝ) / κ) + b := by
        linarith [mul_le_mul_of_nonneg_left hfl_le ha0.le]
      have hden_le : a * (i.1 : ℝ) ≤ a * (i.1 : ℝ) + b := le_add_of_nonneg_right hb.le
      have hdiv1 : (a * fl + b) / (a * i.1 + b) ≤ (a * ((i.1 : ℝ) / κ) + b) / (a * i.1) :=
        (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
      have hid : (a * ((i.1 : ℝ) / κ) + b) / (a * i.1) = κ⁻¹ * (1 + κ * b / (a * i.1)) := by
        field_simp [hκ_pos.ne', ha0.ne', hi_pos.ne']
      have hexp_ge : 1 + κ * b / (a * i.1) ≤ Real.exp (κ * b / (a * i.1)) := by
        linarith [Real.add_one_le_exp (κ * b / (a * i.1))]
      have hmul :
          κ⁻¹ * (1 + κ * b / (a * i.1)) ≤ Real.exp (-1) * Real.exp (κ * b / (a * i.1)) := by
        rw [Real.exp_neg 1]
        exact mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr hκ_pos.le)
      rw [← Real.exp_add] at hmul
      exact hdiv1.trans (hid ▸ hmul)
    have hrpow_le :
        ((a * fl + b) / (a * i.1 + b)) ^ ((i.1 : ℝ) / κ) ≤
          Real.exp (-κ⁻¹ * (i.1 : ℝ) + b / a) := by
      have hbase_nn : 0 ≤ (a * fl + b) / (a * i.1 + b) := div_nonneg (by positivity) (by positivity)
      have hpow := Real.rpow_le_rpow hbase_nn hratio_le (div_nonneg hi_pos.le hκ_pos.le)
      have hexp_eq :
          (Real.exp (-1 + κ * b / (a * i.1))) ^ ((i.1 : ℝ) / κ) =
            Real.exp (-κ⁻¹ * (i.1 : ℝ) + b / a) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        field_simp [hκ_pos.ne', ha0.ne', hi_pos.ne']
      exact hexp_eq ▸ hpow
    calc
      ((a * fl + b) / (a * i.1 + b)) ^ ((i.1 : ℝ) / κ) * Real.exp (a * i.1 + b)
        ≤ Real.exp (-κ⁻¹ * (i.1 : ℝ) + b / a) * Real.exp (a * i.1 + b) :=
          mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
      _ = Real.exp ((b / a + b) + (a - κ⁻¹) * (i.1 : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ = Real.exp (b / a + b) * Real.exp ((a - κ⁻¹) * (i.1 : ℝ)) := Real.exp_add _ _
      _ = Real.exp (b / a + b) * r ^ i.1 := by
          congr 1
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

/-- For every `0 < a < e⁻¹` and `0 < b`, there exists a discrete probability prior `P_X` supported
on `supportSet (fun y ↦ a * y + b)` inducing the affine conditional median `a * y + b` for all
`y : ℕ`, and `P_X` differs from every Gamma distribution `gammaMeasure θ α`. -/
theorem exists_prior_poissonCondMedian_affine {a b : ℝ} (ha0 : 0 < a)
    (hae : a < (Real.exp 1)⁻¹) (hb : 0 < b) :
    ∃ P_X : Measure ℝ, IsProbabilityMeasure P_X ∧
      P_X (supportSet (fun y : ℕ ↦ a * y + b))ᶜ = 0 ∧
      {w : ℝ | P_X {w} ≠ 0} = supportSet (fun y : ℕ ↦ a * y + b) ∧
      (∀ y : ℕ, poissonCondMedian P_X y = a * y + b) ∧
      ∀ θ α : ℝ, 0 < θ → 0 < α → P_X ≠ ProbabilityTheory.gammaMeasure θ α := by
  obtain ⟨P_X, hprob, hcompl, hatoms, hmed⟩ :=
    exists_prior_poissonCondMedian_eq (affine_isIncreasingUpTo ha0 hb)
      (affine_summable_rpow_exp ha0 hae hb)
  refine ⟨P_X, hprob, hcompl, hatoms, hmed, fun θ α hθ hα hEq ↦ ?_⟩
  exact not_exists_affine_poissonCondMedian_gammaMeasure hθ hα ⟨a, b, fun y ↦ by rw [← hEq, hmed y]⟩

/-- Concrete intended-domain witness at `a = b = 3 / 10`: there exists a discrete probability
prior `P_X` inducing the affine conditional median `(3 / 10) * y + 3 / 10` for all `y : ℕ`,
forming a Bayes estimator under `l1Loss`, and distinct from every Gamma prior. -/
theorem exists_prior_poissonCondMedian_three_tenths :
    ∃ P_X : Measure ℝ, IsProbabilityMeasure P_X ∧
      P_X (supportSet (fun y : ℕ ↦ (3 / 10 : ℝ) * y + 3 / 10))ᶜ = 0 ∧
      {w : ℝ | P_X {w} ≠ 0} = supportSet (fun y : ℕ ↦ (3 / 10 : ℝ) * y + 3 / 10) ∧
      (∀ y : ℕ, poissonCondMedian P_X y = (3 / 10 : ℝ) * y + 3 / 10) ∧
      ProbabilityTheory.IsBayesEstimator l1Loss poissonChannel
        (ProbabilityTheory.Kernel.deterministic
          (fun y : ℕ ↦ (3 / 10 : ℝ) * y + 3 / 10) (measurable_of_countable _)) P_X ∧
      ∀ θ α : ℝ, 0 < θ → 0 < α → P_X ≠ ProbabilityTheory.gammaMeasure θ α := by
  have hae : (3 / 10 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨P_X, hprob, hcompl, hatoms, hmed, hne⟩ :=
    exists_prior_poissonCondMedian_affine (a := 3 / 10) (b := 3 / 10)
      (by norm_num) hae (by norm_num)
  have hbayes : ProbabilityTheory.IsBayesEstimator l1Loss poissonChannel
      (ProbabilityTheory.Kernel.deterministic
        (fun y : ℕ ↦ (3 / 10 : ℝ) * y + 3 / 10) (measurable_of_countable _)) P_X := by
    have hfun : poissonCondMedian P_X = fun y : ℕ ↦ (3 / 10 : ℝ) * y + 3 / 10 := funext hmed
    simpa only [hfun] using isBayesEstimator_poissonCondMedian P_X
  exact ⟨P_X, hprob, hcompl, hatoms, hmed, hbayes, hne⟩

/-- All-`y` plateau witness: there exist a strictly increasing positive sequence `ftilde` and a
probability measure `P_W` on `[0, ∞)` with `Integrable Real.exp P_W` satisfying the
moment-splitting equality at `ftilde y` for every `y : ℕ`, yet `poissonCondMedian (expTiltMeasure
P_W) 0 = 1 ≠ ftilde 0`. -/
theorem exists_strictMono_moment_eq_and_poissonCondMedian_ne :
    let ftilde : ℕ → ℝ := fun y ↦ if y = 0 then 9 / 8 else (1 / 4 : ℝ) * y + 1
    IsIncreasingUpTo ⊤ ftilde ∧
      ∃ P_W : Measure ℝ, IsProbabilityMeasure P_W ∧
        P_W (Set.Iio 0) = 0 ∧
        Integrable Real.exp P_W ∧
        IsProbabilityMeasure (expTiltMeasure P_W) ∧
        (∀ y : ℕ, ∫ w in Set.Iic (ftilde y), w ^ y ∂P_W =
          ∫ w in Set.Ioi (ftilde y), w ^ y ∂P_W) ∧
        poissonCondMedian (expTiltMeasure P_W) 0 = 1 ∧
        poissonCondMedian (expTiltMeasure P_W) 0 ≠ ftilde 0 := by
  intro ftilde
  have hftilde : IsIncreasingUpTo ⊤ ftilde := by
    rw [isIncreasingUpTo_top_iff]
    refine ⟨fun y ↦ by dsimp [ftilde]; split_ifs <;> positivity, ?_⟩
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · dsimp [ftilde]; norm_num
    · dsimp [ftilde]
      rw [ite_eq_right hn, Nat.cast_add, Nat.cast_one]
      linarith
  have hae : (1 / 4 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  let f0 : ℕ → ℝ := fun y ↦ (1 / 4 : ℝ) * y + 1
  obtain ⟨P_W, _, _, _, hPW_prob, hneg, _, hint_exp, hPX_prob, hPX_compl, _, hPW_mom, hmed, _⟩ :=
    exists_subseq_expTilt_data (affine_isIncreasingUpTo (a := 1 / 4) (b := 1) (by norm_num) one_pos)
      (affine_summable_rpow_exp (a := 1 / 4) (b := 1) (by norm_num) hae one_pos)
  have hPW_compl : P_W (supportSet f0)ᶜ = 0 :=
    (expTiltMeasure_null_iff hint_exp).mp hPX_compl
  have hnull_gap : P_W (Set.Ioc 1 (9 / 8)) = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) hPW_compl
    rintro ⟨i, hi1, rfl⟩
    dsimp [f0] at hw
    rcases eq_or_ne (i - 1) 0 with h0 | hne
    · rw [h0] at hw; norm_num at hw
    · have hi2 : (1 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hne)
      linarith [hw.2]
  have hres_Iic : P_W.restrict (Set.Iic (9 / 8)) = P_W.restrict (Set.Iic 1) := by
    refine Measure.restrict_congr_set (eventuallyEqSet_iff.mpr (ae_iff.mpr ?_))
    refine measure_mono_null (fun w hw ↦ ?_) hnull_gap
    by_contra hnot
    exact hw ⟨fun hle ↦ by_contra fun hgt ↦ hnot ⟨lt_of_not_ge hgt, hle⟩,
      fun hle ↦ hle.trans (by norm_num)⟩
  have hres_Ioi : P_W.restrict (Set.Ioi (9 / 8)) = P_W.restrict (Set.Ioi 1) := by
    refine Measure.restrict_congr_set (eventuallyEqSet_iff.mpr (ae_iff.mpr ?_))
    refine measure_mono_null (fun w hw ↦ ?_) hnull_gap
    by_contra hnot
    exact hw ⟨fun hgt ↦ lt_of_le_of_lt (by norm_num) hgt,
      fun hgt ↦ by_contra fun hle ↦ hnot ⟨hgt, le_of_not_gt hle⟩⟩
  refine ⟨hftilde, P_W, hPW_prob, hneg, hint_exp, hPX_prob, fun y ↦ ?_, ?_, ?_⟩
  · rcases eq_or_ne y 0 with rfl | hy0
    · have h0_eq : f0 0 = 1 := by simp [f0]
      have htilde_eq : ftilde 0 = 9 / 8 := by simp [ftilde]
      rw [htilde_eq, hres_Iic, hres_Ioi, ← h0_eq]
      exact hPW_mom 0
    · have htilde_eq : ftilde y = f0 y := by simp [ftilde, f0, hy0]
      rw [htilde_eq]
      exact hPW_mom y
  · simpa [f0] using hmed 0
  · have hmed0 : poissonCondMedian (expTiltMeasure P_W) 0 = 1 := by simpa [f0] using hmed 0
    rw [hmed0]
    dsimp [ftilde]
    norm_num

end Papers.arxiv_2505_21102
