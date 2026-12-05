module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. Van Parys,
   "Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
   arXiv:2510.03072, https://arxiv.org/abs/2510.03072v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens and Bart P. G. Van Parys,
"Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
arXiv:2510.03072 (v1), https://arxiv.org/abs/2510.03072v1.
Original paper copyright (c) 2025 Martijn Gösgens, Bart P. G. Van Parys, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2510_03072/README.md for full attribution details.
-/
public import Papers.arxiv_2510_03072.ImplicitFactor
public import Papers.arxiv_2510_03072.QuadRecursion
public import Papers.arxiv_2510_03072.LowerBounds
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Squeeze Theorem, Relative Suboptimality Gap, and Moderate-Noise Asymptotics

Squeeze theorem uniting the universal lower bound `ellBound`, SDP upper bound `uSBound`,
quadratic-recursion bound `uLBound`, and implicit asymptotic factor `uImplicit`, together with the
`O(log N / N)` decay of the relative worst-case gap, the nontriviality threshold
`σ^2 < N - log (N + 1)`, uniform moderate-noise step-size asymptotics `σ = o(N^{1/4})` for
`alphaL` against `alphaAsymp` and `alphaAnalytic`, reindexed step-size profiles and crossover
threshold, and a joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 6)`.

## Main declarations

- **Squeeze theorem & relative gap**: `Papers.arxiv_2510_03072.ellBound_le_uSBound`,
  `Papers.arxiv_2510_03072.nuParam_eq_genHarmonic`,
  `Papers.arxiv_2510_03072.one_sub_log_uImplicit_div_mul_le_ellBound`,
  `Papers.arxiv_2510_03072.log_uImplicit_le_log_succ`, `Papers.arxiv_2510_03072.squeeze_bounds`,
  `Papers.arxiv_2510_03072.relGapS`, `Papers.arxiv_2510_03072.relGapL`,
  `Papers.arxiv_2510_03072.relGap_pointwise_le`, `Papers.arxiv_2510_03072.relGapS_le_relGapL`,
  `Papers.arxiv_2510_03072.relGapS_isBigO`, `Papers.arxiv_2510_03072.relGapL_isBigO`,
  `Papers.arxiv_2510_03072.uLBound_lt_sqrt_succ_of_sq_lt`.
- **Moderate-noise step-size asymptotics**: `Papers.arxiv_2510_03072.alphaAsymp`,
  `Papers.arxiv_2510_03072.alphaAnalytic_eq_alphaAsymp_mul_xiFactor`,
  `Papers.arxiv_2510_03072.alphaAsymp_pos`,
  `Papers.arxiv_2510_03072.descFactorial_ge_pow_mul_one_sub`,
  `Papers.arxiv_2510_03072.ySeq_le_div_one_sub`,
  `Papers.arxiv_2510_03072.ySeq_ge_div_one_sub_mul`,
  `Papers.arxiv_2510_03072.implicitGap_bounds_of_z`,
  `Papers.arxiv_2510_03072.optY0_sandwich_eventually`,
  `Papers.arxiv_2510_03072.tendsto_alphaL_div_alphaAsymp_uniform`,
  `Papers.arxiv_2510_03072.alphaL_isEquivalent_alphaAsymp`,
  `Papers.arxiv_2510_03072.alphaL_isEquivalent_alphaAnalytic`,
  `Papers.arxiv_2510_03072.alphaL_reindexed_isEquivalent`,
  `Papers.arxiv_2510_03072.reindexed_more_aggressive_iff`.
- **Full-corruption attainment & joint intended-domain non-vacuity**:
  `Papers.arxiv_2510_03072.exists_full_corruption_attainment`,
  `Papers.arxiv_2510_03072.joint_intended_domain_nonvacuity`.

## Source correspondence

Read against `nonsmooth.tex` (`arXiv:2510.03072v1`):
- Section 3 (`\label{eq:relative-gap}`, reindexed profile,
  aggressiveness crossover, and nontriviality threshold `σ^2 < N - log(N + 1)`).

## Formalization Notes

None in this module; see `Papers/arxiv_2510_03072/QuadRecursion.lean` and
`Papers/arxiv_2510_03072/LowerBounds.lean` for statement repairs used upstream.
-/

public section

open Set BigOperators Filter Asymptotics Cardinal
open scoped InnerProductSpace Topology NNReal

namespace Papers.arxiv_2510_03072

/-! ### 1. Squeeze theorem, relative suboptimality gap, and nontriviality threshold -/

section SqueezeTheorem

/-- Universal lower-to-SDP comparison `ℓ_N(σ) ≤ u_N^𝕊(σ)` for `1 ≤ N` and `0 ≤ σ ≤ √N`. -/
theorem ellBound_le_uSBound {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hσN : σ ≤ Real.sqrt N) : ellBound N σ ≤ uSBound N σ := by
  let E := EuclideanSpace ℝ (Fin (N + 1))
  have hrank : ((N + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank ℝ E, finrank_euclideanSpace_fin]
  obtain ⟨αStar, _, ⟨s, hs⟩, hub⟩ :=
    suboptimality_le_uSBound (E := E) (N := N) zero_lt_one zero_lt_one hσ₀
  have halg := s.isConeCondition_toFirstOrderAlg (E := E) hs.1.1
  obtain ⟨f, x, g, e, hf, htraj, hbud, hlb⟩ :=
    exists_instance_ge_ellBound hN zero_le_one zero_lt_one hσ₀ (by simpa using hσN) hrank halg 0
  have hup := hub hs hf (isFirstOrderAlgTraj_toFirstOrderAlg_iff.mp htraj) hbud
  have hpos : 0 < (1 * 1 / Real.sqrt (N + 1 : ℝ)) := by positivity
  simpa only [div_one] using le_of_mul_le_mul_left (hlb.trans hup) hpos

/-- Implicit harmonic-number identity `\label{eq:nu-implicit}` for `ν = nuParam N σ`:
`σ^2 = N ν - (1 - ν) H_N(1 / ν)` when `1 ≤ N` and `0 < σ ≤ √N`. -/
theorem nuParam_eq_genHarmonic {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ₀ : 0 < σ)
    (hσN : σ ≤ Real.sqrt N) :
    σ ^ 2 = (N : ℝ) * nuParam N σ - (1 - nuParam N σ) * genHarmonic N (1 / nuParam N σ) := by
  obtain ⟨hν_mem, hsum⟩ := nuParam_spec hN ⟨hσ₀.le, hσN⟩
  set ν : ℝ := nuParam N σ
  have hν_pos : 0 < ν := by
    refine lt_of_le_of_ne (Set.mem_Icc.mp hν_mem).1 fun h0 ↦ ?_
    rw [← h0] at hsum
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, Finset.sum_const_zero] at hsum
    linarith [sq_pos_of_pos hσ₀]
  have hterm : ∀ k : Fin N,
      ((N - k.val : ℝ) * ν ^ 2) / (1 + (N - (k.val + 1 : ℕ) : ℝ) * ν) =
        ν - (1 - ν) * ((1 : ℝ) / (1 / ν + ((N - 1 - k.val : ℕ) : ℝ))) := fun k ↦ by
    have hk_le : k.val + 1 ≤ N := k.isLt
    have h1 : (N - (k.val + 1 : ℕ) : ℝ) = ((N - 1 - k.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hN, Nat.cast_one]; push_cast; ring
    have h2 : (N - k.val : ℝ) = ((N - 1 - k.val : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hN, Nat.cast_one]; ring
    set j : ℕ := N - 1 - k.val
    have hd1 : 0 < 1 + (j : ℝ) * ν := by positivity
    have hd2 : 0 < 1 / ν + (j : ℝ) := by positivity
    rw [h1, h2]; field_simp [hν_pos.ne', hd1.ne', hd2.ne']; ring
  rw [← hsum]; simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  congr 2; rw [genHarmonic_def]
  exact Finset.sum_bij (fun k _ ↦ N - 1 - k.val)
    (fun k _ ↦ Finset.mem_range.mpr (by omega))
    (fun k₁ _ k₂ _ heq ↦ Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega))
    (fun j hj ↦ ⟨⟨N - 1 - j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_univ _,
      by have := Finset.mem_range.mp hj; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma ellBound_ge_one (N : ℕ) (σ : ℝ) : 1 ≤ ellBound N σ := by
  have hν : 0 ≤ nuParam N σ := by
    by_cases hcond : 1 ≤ N ∧ σ ∈ Set.Icc 0 (Real.sqrt N)
    · exact (Set.mem_Icc.mp (nuParam_spec hcond.1 hcond.2).1).1
    · rw [nuParam_def, dite_eq_right_iff.mpr fun h ↦ absurd h hcond]
  rw [ellBound_def, Real.le_sqrt zero_le_one] <;>
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hν]

/-- Log-ratio lower bound `(1 - log(u(σ)) / N) * u(σ) ≤ ℓ_N(σ)` for `1 ≤ N` and `0 ≤ σ ≤ √N`. -/
theorem one_sub_log_uImplicit_div_mul_le_ellBound {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hσN : σ ≤ Real.sqrt N) :
    (1 - Real.log (uImplicit σ) / (N : ℝ)) * uImplicit σ ≤ ellBound N σ := by
  rcases eq_or_lt_of_le hσ₀ with rfl | hσ_pos
  · simp
  · obtain ⟨hν_mem, _⟩ := nuParam_spec hN ⟨hσ_pos.le, hσN⟩
    set ℓ : ℝ := ellBound N σ; set u : ℝ := uImplicit σ; set ν : ℝ := nuParam N σ
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hν_pos : 0 < ν := by
      refine lt_of_le_of_ne (Set.mem_Icc.mp hν_mem).1 fun h0 ↦ ?_
      have hh := nuParam_eq_genHarmonic hN hσ_pos hσN
      change σ ^ 2 = (N : ℝ) * ν - (1 - ν) * genHarmonic N (1 / ν) at hh
      rw [← h0, mul_zero, div_zero, sub_zero, one_mul, genHarmonic_def] at hh
      have hg0 : 0 ≤ ∑ k ∈ Finset.range N, (1 : ℝ) / (0 + (k : ℝ)) :=
        Finset.sum_nonneg fun k _ ↦ by positivity
      linarith [sq_pos_of_pos hσ_pos]
    have hℓ_gt1 : 1 < ℓ := by
      rw [show ℓ = Real.sqrt (1 + (N : ℝ) * ν) from ellBound_def N σ]
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith [mul_pos hN_pos hν_pos])
    have hℓ_pos : 0 < ℓ := lt_trans zero_lt_one hℓ_gt1
    have hℓ_le_u : ℓ ≤ u :=
      (ellBound_le_uSBound hN hσ_pos.le hσN).trans
        ((uSBound_le_uLBound N σ).trans (uLBound_le_uImplicit N σ))
    have hu_pos : 0 < u := lt_trans zero_lt_one (lt_of_lt_of_le hℓ_gt1 hℓ_le_u)
    have hharm_ge := log_one_add_div_le_genHarmonic (m := N) (a := 1 / ν) (by positivity)
    rw [div_div_eq_mul_div, div_one] at hharm_ge
    have hσ_le : σ ^ 2 ≤ (N : ℝ) * ν - (1 - ν) * Real.log (1 + (N : ℝ) * ν) := by
      have h1 := nuParam_eq_genHarmonic hN hσ_pos hσN
      have h2 : 0 ≤ 1 - ν := sub_nonneg.mpr (Set.mem_Icc.mp hν_mem).2
      nlinarith
    have hℓ_sq : ℓ ^ 2 = 1 + (N : ℝ) * ν := by
      rw [show ℓ = Real.sqrt (1 + (N : ℝ) * ν) from ellBound_def N σ]
      exact Real.sq_sqrt (by positivity)
    have hNν_eq : (N : ℝ) * ν = ℓ ^ 2 - 1 := by linarith
    have hlogℓ : Real.log (1 + (N : ℝ) * ν) = 2 * Real.log ℓ := by
      rw [← hℓ_sq, Real.log_pow]; push_cast; rfl
    have hν_eq : ν = (ℓ ^ 2 - 1) / (N : ℝ) := by rw [← hNν_eq]; field_simp [hN_pos.ne']
    let φ : ℝ → ℝ := fun x ↦ x ^ 2 - 1 - 2 * Real.log x
    have hφ_diff : φ u - φ ℓ ≤ 2 * (ℓ ^ 2 - 1) * Real.log ℓ / (N : ℝ) := by
      have h1 : (N : ℝ) * ν - (1 - ν) * Real.log (1 + (N : ℝ) * ν) =
          (ℓ ^ 2 - 1) - 2 * Real.log ℓ + 2 * (ℓ ^ 2 - 1) * Real.log ℓ / (N : ℝ) := by
        rw [hlogℓ, hNν_eq, hν_eq]; ring
      dsimp [φ]; linarith [uImplicit_spec σ, hσ_le, h1]
    rcases eq_or_lt_of_le hℓ_le_u with hlu | hlu
    · rw [← hlu]
      exact mul_le_of_le_one_left hℓ_pos.le
        (sub_le_self 1 (div_nonneg (Real.log_nonneg hℓ_gt1.le) hN_pos.le))
    · have hcont : ContinuousOn φ (Set.Icc ℓ u) :=
        ((continuousOn_pow 2).sub continuousOn_const).sub
          (continuousOn_const.mul (Real.continuousOn_log.mono fun x hx ↦
            (lt_of_lt_of_le hℓ_pos hx.1).ne'))
      have hderiv : ∀ x ∈ Set.Ioo ℓ u, HasDerivAt φ (2 * x - 2 / x) x := fun x hx ↦ by
        have hx_pos : 0 < x := lt_trans hℓ_pos hx.1
        exact (((hasDerivAt_pow 2 x).sub_const 1).fun_sub
          ((Real.hasDerivAt_log hx_pos.ne').const_mul 2)).congr_deriv
          (by simp [div_eq_mul_inv])
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ _ hlu hcont hderiv
      have hc_pos : 0 < c := lt_trans hℓ_pos hc_mem.1
      have hderiv_mono : 2 * ℓ - 2 / ℓ ≤ 2 * c - 2 / c := by
        have hsub : (2 * c - 2 / c) - (2 * ℓ - 2 / ℓ) = 2 * (c - ℓ) * (1 + 1 / (c * ℓ)) := by
          field_simp [hc_pos.ne', hℓ_pos.ne']; ring
        have hcl : 0 < c - ℓ := sub_pos.mpr hc_mem.1
        linarith [show 0 ≤ 2 * (c - ℓ) * (1 + 1 / (c * ℓ)) by positivity]
      have hmul_sub : (2 * (ℓ ^ 2 - 1) / ℓ) * (u - ℓ) ≤ φ u - φ ℓ := by
        rw [show 2 * (ℓ ^ 2 - 1) / ℓ = 2 * ℓ - 2 / ℓ by field_simp [hℓ_pos.ne']]
        have h1 := mul_le_mul_of_nonneg_right hderiv_mono (sub_pos.mpr hlu).le
        rwa [hc_eq, div_mul_cancel₀ _ (sub_pos.mpr hlu).ne'] at h1
      have hden_pos : 0 < 2 * (ℓ ^ 2 - 1) := by nlinarith [hℓ_gt1]
      have hstep : (u - ℓ) / ℓ ≤ Real.log ℓ / (N : ℝ) := by
        refine le_of_mul_le_mul_left ?_ hden_pos
        calc (2 * (ℓ ^ 2 - 1)) * ((u - ℓ) / ℓ)
            = (2 * (ℓ ^ 2 - 1) / ℓ) * (u - ℓ) := by ring
          _ ≤ φ u - φ ℓ := hmul_sub
          _ ≤ 2 * (ℓ ^ 2 - 1) * Real.log ℓ / (N : ℝ) := hφ_diff
          _ = (2 * (ℓ ^ 2 - 1)) * (Real.log ℓ / (N : ℝ)) := by ring
      have hu_sub : u - ℓ ≤ ℓ * Real.log ℓ / (N : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hstep hℓ_pos.le
        rw [mul_div_cancel₀ _ hℓ_pos.ne'] at h1
        linarith [show ℓ * (Real.log ℓ / (N : ℝ)) = ℓ * Real.log ℓ / (N : ℝ) by ring]
      have hlog_mono : ℓ * Real.log ℓ / (N : ℝ) ≤ u * Real.log u / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul hlu.le (Real.log_le_log hℓ_pos hlu.le)
          (Real.log_nonneg hℓ_gt1.le) hu_pos.le) hN_pos.le
      rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_comm (Real.log u) u]
      linarith

/-- Logarithmic upper bound `log (u(σ)) ≤ log (N + 1)` for `1 ≤ N` and `0 ≤ σ ≤ √N`. -/
theorem log_uImplicit_le_log_succ {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hσN : σ ≤ Real.sqrt N) : Real.log (uImplicit σ) ≤ Real.log (N + 1 : ℝ) := by
  have hu_pos : 0 < uImplicit σ := lt_of_lt_of_le zero_lt_one (one_le_uImplicit σ)
  have hu_sq : uImplicit σ ^ 2 ≤ (N + 1 : ℝ) ^ 2 := by
    have h1 := uImplicit_sq_sub_one_le hσ₀
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2s : Real.sqrt 2 * σ ≤ 2 * Real.sqrt N := mul_le_mul hsqrt2 hσN hσ₀ (by norm_num)
    have hsq : σ ^ 2 ≤ (N : ℝ) :=
      (sq_le_sq' (by linarith [Real.sqrt_nonneg N]) hσN).trans_eq (Real.sq_sqrt (Nat.cast_nonneg N))
    have h2N : 2 * Real.sqrt N ≤ (N : ℝ) + 1 := by
      nlinarith [sq_nonneg (Real.sqrt N - 1), Real.sq_sqrt (Nat.cast_nonneg N)]
    have h2_le : (2 : ℝ) ≤ (N : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity]
  have hlog := Real.log_le_log (pow_pos hu_pos 2) hu_sq
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog; linarith

/-- **Squeeze Theorem**: for `1 ≤ N` and `0 ≤ σ ≤ √N`,
`(1 - (5/2) log(N + 1) / N) u(σ) ≤ ℓ_N(σ) ≤ u_N^𝕊(σ) ≤ u_N^𝕃(σ) ≤ u(σ)`. -/
theorem squeeze_bounds {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσN : σ ≤ Real.sqrt N) :
    (1 - (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ))) * uImplicit σ ≤ ellBound N σ ∧
      ellBound N σ ≤ uSBound N σ ∧ uSBound N σ ≤ uLBound N σ ∧ uLBound N σ ≤ uImplicit σ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog_pos : 0 ≤ Real.log (N + 1 : ℝ) := (Real.log_pos (by linarith)).le
  have hcoeff : Real.log (uImplicit σ) / (N : ℝ) ≤
      (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ)) :=
    (div_le_div_of_nonneg_right (log_uImplicit_le_log_succ hN hσ₀ hσN) hN_pos.le).trans
      (le_mul_of_one_le_left (div_nonneg hlog_pos hN_pos.le) (by norm_num))
  have hlow : (1 - (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ))) * uImplicit σ ≤
      ellBound N σ :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hcoeff 1)
      (le_trans zero_le_one (one_le_uImplicit σ))).trans
      (one_sub_log_uImplicit_div_mul_le_ellBound hN hσ₀ hσN)
  exact ⟨hlow, ellBound_le_uSBound hN hσ₀ hσN, uSBound_le_uLBound N σ, uLBound_le_uImplicit N σ⟩

/-- Relative worst-case suboptimality gap `\max_{\sigma \in [0,\sqrt{N}]} (u_N^𝕊 - ℓ_N) / ℓ_N`. -/
noncomputable def relGapS (N : ℕ) : ℝ :=
  sSup ((fun σ : ℝ ↦ (uSBound N σ - ellBound N σ) / ellBound N σ) '' Set.Icc 0 (Real.sqrt N))

/-- Definitional unfolding of `relGapS`. -/
theorem relGapS_def (N : ℕ) :
    relGapS N =
      sSup ((fun σ : ℝ ↦ (uSBound N σ - ellBound N σ) / ellBound N σ) ''
        Set.Icc 0 (Real.sqrt N)) := by rfl

/-- Relative worst-case suboptimality gap `\max_{\sigma \in [0,\sqrt{N}]} (u_N^𝕃 - ℓ_N) / ℓ_N`. -/
noncomputable def relGapL (N : ℕ) : ℝ :=
  sSup ((fun σ : ℝ ↦ (uLBound N σ - ellBound N σ) / ellBound N σ) '' Set.Icc 0 (Real.sqrt N))

/-- Definitional unfolding of `relGapL`. -/
theorem relGapL_def (N : ℕ) :
    relGapL N =
      sSup ((fun σ : ℝ ↦ (uLBound N σ - ellBound N σ) / ellBound N σ) ''
        Set.Icc 0 (Real.sqrt N)) := by rfl

/-- Pointwise relative gap bound on `σ ∈ [0, √N]` when `(5/2) log(N + 1) / N < 1`. -/
theorem relGap_pointwise_le {N : ℕ} (hN : 1 ≤ N)
    (hsmall : (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ)) < 1) {σ : ℝ} (hσ₀ : 0 ≤ σ)
    (hσN : σ ≤ Real.sqrt N) :
    (uSBound N σ - ellBound N σ) / ellBound N σ ≤ (uLBound N σ - ellBound N σ) / ellBound N σ ∧
      (uLBound N σ - ellBound N σ) / ellBound N σ ≤
        ((5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ))) /
          (1 - (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ))) := by
  set c : ℝ := (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ))
  have hc_pos : 0 < 1 - c := sub_pos.mpr hsmall
  obtain ⟨hlow, _, hSL, hLu⟩ := squeeze_bounds hN hσ₀ hσN
  change (1 - c) * uImplicit σ ≤ ellBound N σ at hlow
  have hℓ_pos : 0 < ellBound N σ := lt_of_lt_of_le zero_lt_one (ellBound_ge_one N σ)
  refine ⟨div_le_div_of_nonneg_right (sub_le_sub_right hSL _) hℓ_pos.le, ?_⟩
  have hdiv_le : uLBound N σ / ellBound N σ ≤ 1 / (1 - c) := by
    rw [div_le_div_iff₀ hℓ_pos hc_pos, one_mul]
    calc uLBound N σ * (1 - c) ≤ uImplicit σ * (1 - c) := mul_le_mul_of_nonneg_right hLu hc_pos.le
      _ = (1 - c) * uImplicit σ := mul_comm _ _
      _ ≤ ellBound N σ := hlow
  have hrew : (uLBound N σ - ellBound N σ) / ellBound N σ = uLBound N σ / ellBound N σ - 1 := by
    field_simp [hℓ_pos.ne']
  have hcr : 1 / (1 - c) - 1 = c / (1 - c) := by field_simp [hc_pos.ne']; ring
  linarith

/-- Ordering and uniform upper bound on `relGapS N` and `relGapL N` when
`(5/2) log(N + 1) / N < 1`. -/
theorem relGapS_le_relGapL {N : ℕ} (hN : 1 ≤ N)
    (hsmall : (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ)) < 1) :
    0 ≤ relGapS N ∧ relGapS N ≤ relGapL N ∧
      relGapL N ≤
        ((5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ))) /
          (1 - (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ))) := by
  set I := Set.Icc (0 : ℝ) (Real.sqrt N)
  set fS : ℝ → ℝ := fun σ ↦ (uSBound N σ - ellBound N σ) / ellBound N σ
  set fL : ℝ → ℝ := fun σ ↦ (uLBound N σ - ellBound N σ) / ellBound N σ
  set U : ℝ := ((5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ))) /
    (1 - (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ)))
  have h0_mem : (0 : ℝ) ∈ I := ⟨le_rfl, Real.sqrt_nonneg N⟩
  have hbddL : BddAbove (fL '' I) := ⟨U, fun _ ⟨_, hσ, h⟩ ↦
    h ▸ (relGap_pointwise_le hN hsmall hσ.1 hσ.2).2⟩
  have hbddS : BddAbove (fS '' I) := ⟨U, fun _ ⟨_, hσ, h⟩ ↦
    h ▸ (relGap_pointwise_le hN hsmall hσ.1 hσ.2).1.trans
      (relGap_pointwise_le hN hsmall hσ.1 hσ.2).2⟩
  have h0_le_S : 0 ≤ relGapS N := by
    rw [relGapS_def]; have hfS0 : fS 0 = 0 := by simp [fS]
    calc (0 : ℝ) = fS 0 := hfS0.symm
      _ ≤ sSup (fS '' I) := le_csSup hbddS ⟨0, h0_mem, rfl⟩
  have hS_le_L : relGapS N ≤ relGapL N := by
    rw [relGapS_def, relGapL_def]
    refine csSup_le ⟨fS 0, 0, h0_mem, rfl⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact (relGap_pointwise_le hN hsmall hσ.1 hσ.2).1.trans (le_csSup hbddL ⟨σ, hσ, rfl⟩)
  have hL_le_U : relGapL N ≤ U := by
    rw [relGapL_def]
    exact csSup_le ⟨fL 0, 0, h0_mem, rfl⟩ fun _ ⟨_, hσ, h⟩ ↦
      h ▸ (relGap_pointwise_le hN hsmall hσ.1 hσ.2).2
  exact ⟨h0_le_S, hS_le_L, hL_le_U⟩

private lemma tendsto_log_succ_div_atTop :
    Tendsto (fun N : ℕ ↦ Real.log (N + 1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  have hcomp : Tendsto (fun N : ℕ ↦ Real.log (N + 1 : ℝ) / (N + 1 : ℝ)) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) := by
    refine Tendsto.congr' ?_
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    field_simp [hN_pos.ne']
  have hmul := hcomp.mul hratio; rw [zero_mul] at hmul
  refine Tendsto.congr' ?_ hmul
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  field_simp [hN_pos.ne', hN1_pos.ne']

/-- Asymptotic decay `relGapL N = O(log N / N)`. -/
theorem relGapL_isBigO :
    (fun N : ℕ ↦ relGapL N) =O[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 10 ?_
  have hsmall_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ)) < 1 / 2 :=
    (tendsto_log_succ_div_atTop.const_mul (5 / 2 : ℝ)).eventually
      (gt_mem_nhds (by norm_num : (5 / 2 : ℝ) * 0 < 1 / 2))
  filter_upwards [eventually_ge_atTop 2, hsmall_ev] with N hN2 hsmall
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
  have hgap := relGapS_le_relGapL hN1 (lt_trans hsmall (by norm_num))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hlog_le : Real.log (N + 1 : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hsq : (N + 1 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      nlinarith
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq
  have hU_le : ((5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ))) /
      (1 - (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ))) ≤ 10 * (Real.log (N : ℝ) / (N : ℝ)) := by
    rw [div_le_iff₀ (by linarith)]
    have hlog_div : Real.log (N + 1 : ℝ) / (N : ℝ) ≤ 2 * (Real.log (N : ℝ) / (N : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog_le hN_pos.le
    nlinarith [div_nonneg hlogN_nn hN_pos.le]
  rw [Real.norm_of_nonneg (hgap.1.trans hgap.2.1),
    Real.norm_of_nonneg (div_nonneg hlogN_nn hN_pos.le)]
  exact hgap.2.2.trans hU_le

/-- Asymptotic decay `relGapS N = O(log N / N)`. -/
theorem relGapS_isBigO :
    (fun N : ℕ ↦ relGapS N) =O[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) := by
  have hle : (fun N : ℕ ↦ relGapS N) =O[Filter.atTop] (fun N : ℕ ↦ relGapL N) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hsmall_ev : ∀ᶠ N : ℕ in Filter.atTop,
        (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ)) < 1 :=
      (tendsto_log_succ_div_atTop.const_mul (5 / 2 : ℝ)).eventually
        (gt_mem_nhds (by norm_num : (5 / 2 : ℝ) * 0 < 1))
    filter_upwards [eventually_ge_atTop 1, hsmall_ev] with N hN hsmall
    have hgap := relGapS_le_relGapL hN hsmall
    rw [one_mul, Real.norm_of_nonneg hgap.1, Real.norm_of_nonneg (hgap.1.trans hgap.2.1)]
    exact hgap.2.1
  exact hle.trans relGapL_isBigO

/-- Nontriviality improvement threshold (`nonsmooth.tex:1658-1662`): whenever
`σ^2 < N - log(N + 1)`, `u_N^𝕃(σ) ≤ u(σ) < √(N + 1)`. -/
theorem uLBound_lt_sqrt_succ_of_sq_lt {N : ℕ} {σ : ℝ}
    (hσ : σ ^ 2 < (N : ℝ) - Real.log (N + 1 : ℝ)) :
    uLBound N σ ≤ uImplicit σ ∧ uImplicit σ < Real.sqrt (N + 1 : ℝ) := by
  refine ⟨uLBound_le_uImplicit N σ, ?_⟩
  set u : ℝ := uImplicit σ; set M : ℝ := Real.sqrt (N + 1 : ℝ)
  have hu_ge1 : 1 ≤ u := one_le_uImplicit σ
  have hM_ge1 : 1 ≤ M := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hM_sq : M ^ 2 = (N + 1 : ℝ) := Real.sq_sqrt (by positivity)
  have hM_log : 2 * Real.log M = Real.log (N + 1 : ℝ) := by
    rw [show (2 : ℝ) * Real.log M = ((2 : ℕ) : ℝ) * Real.log M by norm_num, ← Real.log_pow, hM_sq]
  have hphi_lt : u ^ 2 - 1 - 2 * Real.log u < M ^ 2 - 1 - 2 * Real.log M := by
    rw [uImplicit_spec σ, hM_sq, hM_log]; linarith
  by_contra hle; push Not at hle
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  have hlog_mono := Real.log_le_sub_one_of_pos (div_pos hu_pos hM_pos)
  rw [Real.log_div hu_pos.ne' hM_pos.ne', div_sub_one hM_pos.ne'] at hlog_mono
  have hdiv_le : (u - M) / M ≤ u - M := div_le_self (sub_nonneg.mpr hle) hM_ge1
  have hsq_diff : 2 * (u - M) ≤ u ^ 2 - M ^ 2 := by nlinarith [hM_ge1, hle]
  linarith

end SqueezeTheorem

/-! ### 2. Moderate-noise step-size asymptotics -/

section ModerateNoiseAsymptotics

/-- Asymptotic closed-form conic combination profile:
`α_k^{asymp} = (R (N - k) / (L √(N + 1)^3)) * (u(σ) / (u(σ)^2 - (u(σ)^2 - 1) k / (N + 1)))`. -/
noncomputable def alphaAsymp (R L : ℝ) (N : ℕ) (σ : ℝ) (k : Fin N) : ℝ :=
  (R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3)) *
    (uImplicit σ / (uImplicit σ ^ 2 - (uImplicit σ ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ))))

/-- Definitional unfolding of `alphaAsymp`. -/
theorem alphaAsymp_def (R L : ℝ) (N : ℕ) (σ : ℝ) (k : Fin N) :
    alphaAsymp R L N σ k =
      (R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3)) *
        (uImplicit σ /
          (uImplicit σ ^ 2 - (uImplicit σ ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ)))) := by rfl

@[simp]
theorem alphaAsymp_apply (R L : ℝ) (N : ℕ) (σ : ℝ) (k : Fin N) :
    alphaAsymp R L N σ k =
      (R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3)) *
        (uImplicit σ /
          (uImplicit σ ^ 2 - (uImplicit σ ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ)))) := by rfl

/-- Exact factorization `alphaAnalytic R L N σ k = alphaAsymp R L N σ k * xiFactor N σ`. -/
theorem alphaAnalytic_eq_alphaAsymp_mul_xiFactor (R L : ℝ) (N : ℕ) (σ : ℝ) (k : Fin N) :
    alphaAnalytic R L N σ k = alphaAsymp R L N σ k * xiFactor N σ := by
  rw [alphaAnalytic_apply, alphaAsymp_apply]; ring

/-- Strict positivity of `alphaAsymp R L N σ k` for `0 < R`, `0 < L`, and `k : Fin N`. -/
theorem alphaAsymp_pos {R L : ℝ} (hR : 0 < R) (hL : 0 < L) {N : ℕ} (σ : ℝ) (k : Fin N) :
    0 < alphaAsymp R L N σ k := by
  rw [alphaAsymp_apply]
  have hkN : (k.val : ℝ) < (N : ℝ) := by exact_mod_cast k.isLt
  have hM : 0 < (N + 1 : ℝ) := by positivity
  have hu : 1 ≤ uImplicit σ := one_le_uImplicit σ
  have hfrac : (k.val : ℝ) / (N + 1 : ℝ) < 1 := (div_lt_one hM).mpr (by linarith)
  have hden : 0 < uImplicit σ ^ 2 - (uImplicit σ ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ)) := by
    have h2 : (uImplicit σ ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ)) ≤ uImplicit σ ^ 2 - 1 :=
      mul_le_of_le_one_right (by nlinarith) hfrac.le
    linarith
  exact mul_pos (div_pos (mul_pos hR (sub_pos.mpr hkN)) (by positivity))
    (div_pos (lt_of_lt_of_le zero_lt_one hu) hden)

private lemma alphaAsymp_zero_eq_alphaNoiseless (R L : ℝ) (N : ℕ) :
    alphaAsymp R L N 0 = alphaNoiseless R L N := by
  ext k; rw [alphaAsymp_apply, alphaNoiseless_apply, uImplicit_zero]; norm_num

/-- Falling-factorial lower bound `n^r * (1 - r (r - 1) / (2 n)) ≤ (n)_r` for `1 ≤ n`. -/
theorem descFactorial_ge_pow_mul_one_sub {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (n : ℝ) ^ r * (1 - (r : ℝ) * ((r : ℝ) - 1) / (2 * (n : ℝ))) ≤ (n.descFactorial r : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hr : r < n
    · have hsucc : (n.descFactorial (r + 1) : ℝ) =
          (n.descFactorial r : ℝ) * ((n : ℝ) - (r : ℝ)) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hr.le, mul_comm]
      have hnr : 0 < (n : ℝ) - (r : ℝ) := by
        have : (r : ℝ) < (n : ℝ) := by exact_mod_cast hr
        linarith
      have h1 := hsucc ▸ mul_le_mul_of_nonneg_right ih hnr.le
      have ha_nn : 0 ≤ (r : ℝ) * ((r : ℝ) - 1) / (2 * (n : ℝ)) := by
        rcases r with _ | r
        · simp
        · have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
          positivity
      have hb_nn : 0 ≤ (r : ℝ) / (n : ℝ) := by positivity
      have hid1 :
          (n : ℝ) ^ r * (1 - (r : ℝ) * ((r : ℝ) - 1) / (2 * (n : ℝ))) * ((n : ℝ) - (r : ℝ)) =
          (n : ℝ) ^ (r + 1) * ((1 - (r : ℝ) * ((r : ℝ) - 1) / (2 * (n : ℝ))) *
            (1 - (r : ℝ) / (n : ℝ))) := by
        rw [pow_succ]; field_simp [hn_pos.ne']
      have hid2 : 1 - ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) / (2 * (n : ℝ)) =
          1 - ((r : ℝ) * ((r : ℝ) - 1) / (2 * (n : ℝ)) + (r : ℝ) / (n : ℝ)) := by
        push_cast; field_simp [hn_pos.ne']; ring
      have hprod : (n : ℝ) ^ (r + 1) * (1 - ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) /
          (2 * (n : ℝ))) ≤
          (n : ℝ) ^ r * (1 - (r : ℝ) * ((r : ℝ) - 1) / (2 * (n : ℝ))) * ((n : ℝ) - (r : ℝ)) := by
        rw [hid1, hid2]; refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hn_pos.le (r + 1))
        nlinarith [mul_nonneg ha_nn hb_nn]
      exact hprod.trans h1
    · have hnr1 : (n : ℝ) ≤ (r : ℝ) := by exact_mod_cast not_lt.mp hr
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hge1 : 1 ≤ ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) / (2 * (n : ℝ)) := by
        rw [one_le_div (by positivity)]; push_cast; nlinarith
      exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hn_pos.le (r + 1)) (by linarith)).trans
        (Nat.cast_nonneg _)

private lemma summable_nat_mul_pow {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w < 1) (m : ℕ) :
    Summable (fun r : ℕ ↦ (r : ℝ) ^ m * w ^ r) :=
  summable_pow_mul_geometric_of_norm_lt_one m (by rwa [Real.norm_of_nonneg hw₀])

private lemma summable_descTwo_mul_pow {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w < 1) :
    Summable (fun r : ℕ ↦ (r : ℝ) * ((r : ℝ) - 1) * w ^ r) := by
  have heq : (fun r : ℕ ↦ (r : ℝ) * ((r : ℝ) - 1) * w ^ r) =
      fun r : ℕ ↦ (r : ℝ) ^ 2 * w ^ r - (r : ℝ) * w ^ r := by ext r; ring
  exact heq ▸ (summable_nat_mul_pow hw₀ hw₁ 2).sub (by simpa using summable_nat_mul_pow hw₀ hw₁ 1)

private lemma tsum_nat_mul_pow {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w < 1) :
    (∑' r : ℕ, (r : ℝ) * w ^ r) = w / (1 - w) ^ 2 := by
  have hs0 := summable_geometric_of_lt_one hw₀ hw₁
  have hs1 : Summable (fun r : ℕ ↦ (r : ℝ) * w ^ r) := by
    simpa using summable_nat_mul_pow hw₀ hw₁ 1
  have hshift := hs1.tsum_eq_zero_add
  rw [Nat.cast_zero, zero_mul, zero_add] at hshift
  have hrew : (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) * w ^ (r + 1)) =
      fun r : ℕ ↦ w * ((r : ℝ) * w ^ r + w ^ r) := by ext r; push_cast; rw [pow_succ]; ring
  rw [hrew, tsum_mul_left, hs1.tsum_add hs0, (hasSum_geometric_of_lt_one hw₀ hw₁).tsum_eq] at hshift
  have h1w : (1 - w) ≠ 0 := (sub_pos.mpr hw₁).ne'
  field_simp [h1w] at hshift ⊢; linarith

private lemma tsum_descTwo_mul_pow {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w < 1) :
    (∑' r : ℕ, (r : ℝ) * ((r : ℝ) - 1) * w ^ r) = 2 * w ^ 2 / (1 - w) ^ 3 := by
  have hs1 : Summable (fun r : ℕ ↦ (r : ℝ) * w ^ r) := by
    simpa using summable_nat_mul_pow hw₀ hw₁ 1
  have hs_desc := summable_descTwo_mul_pow hw₀ hw₁
  have hshift := hs_desc.tsum_eq_zero_add
  rw [Nat.cast_zero, zero_mul, zero_mul, zero_add] at hshift
  have hrew : (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) * w ^ (r + 1)) =
      fun r : ℕ ↦ w * ((r : ℝ) * ((r : ℝ) - 1) * w ^ r + 2 * ((r : ℝ) * w ^ r)) := by
    ext r; push_cast; rw [pow_succ]; ring
  rw [hrew, tsum_mul_left, hs_desc.tsum_add (hs1.mul_left 2), tsum_mul_left,
    tsum_nat_mul_pow hw₀ hw₁] at hshift
  have h1w : (1 - w) ≠ 0 := (sub_pos.mpr hw₁).ne'
  field_simp [h1w] at hshift ⊢; linarith

private lemma tsum_sq_mul_pow_succ {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w < 1) :
    (∑' r : ℕ, (r : ℝ) ^ 2 * w ^ (r + 1)) = w ^ 2 * (1 + w) / (1 - w) ^ 3 := by
  have hs1 : Summable (fun r : ℕ ↦ (r : ℝ) * w ^ r) := by
    simpa using summable_nat_mul_pow hw₀ hw₁ 1
  have heq : (fun r : ℕ ↦ (r : ℝ) ^ 2 * w ^ (r + 1)) =
      fun r : ℕ ↦ w * ((r : ℝ) * ((r : ℝ) - 1) * w ^ r + (r : ℝ) * w ^ r) := by
    ext r; rw [pow_succ]; ring
  rw [heq, tsum_mul_left, (summable_descTwo_mul_pow hw₀ hw₁).tsum_add hs1,
    tsum_descTwo_mul_pow hw₀ hw₁, tsum_nat_mul_pow hw₀ hw₁]
  have h1w : (1 - w) ≠ 0 := (sub_pos.mpr hw₁).ne'
  field_simp [h1w]; ring

private lemma tsum_one_sub_inv_mul_pow {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w < 1) :
    (∑' r : ℕ, (1 - 1 / (r + 1 : ℝ)) * w ^ (r + 1)) = w / (1 - w) + Real.log (1 - w) := by
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hw₁⟩)
  have hgeom := (hasSum_geometric_of_lt_one hw₀ hw₁).mul_left w
  have heq : (fun r : ℕ ↦ (1 - 1 / (r + 1 : ℝ)) * w ^ (r + 1)) =
      fun r : ℕ ↦ w * w ^ r - w ^ (r + 1) / (r + 1 : ℝ) := by ext r; rw [pow_succ]; ring
  rw [heq, (hgeom.sub hlog).tsum_eq, div_eq_mul_inv]; ring

/-- Upper series bound `y_k ≤ y_0 / (1 - k y_0)` for `0 ≤ y_0` and `k y_0 < 1`. -/
theorem ySeq_le_div_one_sub {k : ℕ} {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (hlt : (k : ℝ) * y₀ < 1) :
    ySeq y₀ k ≤ y₀ / (1 - (k : ℝ) * y₀) := by
  set w : ℝ := (k : ℝ) * y₀
  have hw₀ : 0 ≤ w := mul_nonneg (Nat.cast_nonneg k) hy₀
  have hgeom : (∑ r ∈ Finset.range (2 ^ k + 1), (k : ℝ) ^ r * y₀ ^ r) ≤ 1 / (1 - w) := by
    have hpow : (∑ r ∈ Finset.range (2 ^ k + 1), (k : ℝ) ^ r * y₀ ^ r) =
        ∑ r ∈ Finset.range (2 ^ k + 1), w ^ r :=
      Finset.sum_congr rfl fun r _ ↦ by dsimp [w]; rw [mul_pow]
    rw [hpow, geom_sum_eq hlt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hw₀ _)) (sub_pos.mpr hlt).le
  exact (ySeq_bounds k hy₀).2.trans ((mul_le_mul_of_nonneg_left hgeom hy₀).trans_eq (by
    dsimp [w]; ring))

/-- Lower series bound `(y_0 / (1 - k y_0)) * (1 - k y_0^2 / (1 - k y_0)^2) ≤ y_k` for
`0 ≤ y_0` and `k y_0 < 1`. -/
theorem ySeq_ge_div_one_sub_mul {k : ℕ} {y₀ : ℝ} (hy₀ : 0 ≤ y₀) (hlt : (k : ℝ) * y₀ < 1) :
    (y₀ / (1 - (k : ℝ) * y₀)) * (1 - (k : ℝ) * y₀ ^ 2 / (1 - (k : ℝ) * y₀) ^ 2) ≤ ySeq y₀ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · set w : ℝ := (k : ℝ) * y₀
    have hw₀ : 0 ≤ w := mul_nonneg (Nat.cast_nonneg k) hy₀
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have h1w : (1 - w) ≠ 0 := (sub_pos.mpr hlt).ne'
    have hvan : ∀ r ∉ Finset.range (2 ^ k + 1),
        (k.descFactorial r : ℝ) * y₀ ^ r = 0 := fun r hr ↦ by
      rw [Finset.mem_range, not_lt] at hr
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_lt_of_le Nat.lt_two_pow_self (by omega)),
        Nat.cast_zero, zero_mul]
    have hfin_eq : (∑ r ∈ Finset.range (2 ^ k + 1), (k.descFactorial r : ℝ) * y₀ ^ r) =
        ∑' r : ℕ, (k.descFactorial r : ℝ) * y₀ ^ r := (tsum_eq_sum hvan).symm
    have hterm_ge : ∀ r : ℕ, w ^ r - (1 / (2 * (k : ℝ))) * ((r : ℝ) * ((r : ℝ) - 1) * w ^ r) ≤
        (k.descFactorial r : ℝ) * y₀ ^ r := fun r ↦ by
      have h1 := mul_le_mul_of_nonneg_right (descFactorial_ge_pow_mul_one_sub hk_pos r)
        (pow_nonneg hy₀ r)
      have hpow : (k : ℝ) ^ r * y₀ ^ r = w ^ r := by dsimp [w]; rw [mul_pow]
      linarith [show w ^ r - (1 / (2 * (k : ℝ))) * ((r : ℝ) * ((r : ℝ) - 1) * w ^ r) =
          (k : ℝ) ^ r * (1 - (r : ℝ) * ((r : ℝ) - 1) / (2 * (k : ℝ))) * y₀ ^ r by
        rw [← hpow]; ring]
    have hs0 := summable_geometric_of_lt_one hw₀ hlt
    have hs_desc := (summable_descTwo_mul_pow hw₀ hlt).mul_left (1 / (2 * (k : ℝ)))
    have htsum_ge := (hs0.sub hs_desc).tsum_le_tsum hterm_ge (summable_of_ne_finset_zero hvan)
    rw [hs0.tsum_sub hs_desc, tsum_mul_left,
      (hasSum_geometric_of_lt_one hw₀ hlt).tsum_eq, tsum_descTwo_mul_pow hw₀ hlt] at htsum_ge
    have hkw : (k : ℝ) * y₀ ^ 2 = w ^ 2 * (1 / (k : ℝ)) := by
      dsimp [w]; field_simp [hk_posR.ne']
    have hid : (y₀ / (1 - w)) * (1 - (k : ℝ) * y₀ ^ 2 / (1 - w) ^ 2) =
        y₀ * ((1 - w)⁻¹ - 1 / (2 * (k : ℝ)) * (2 * w ^ 2 / (1 - w) ^ 3)) := by
      rw [hkw]; field_simp [h1w, hk_posR.ne']
    rw [hid]
    exact (mul_le_mul_of_nonneg_left (hfin_eq ▸ htsum_ge) hy₀).trans (ySeq_bounds k hy₀).1

/-- Quantitative bounds on `implicitGap N ((1 / (N + 1)) * (z / (1 + z)))` around
`z - log (1 + z)` for `1 ≤ N` and `0 ≤ z`. -/
theorem implicitGap_bounds_of_z {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : 0 ≤ z) :
    let y := (1 / (N + 1 : ℝ)) * (z / (1 + z))
    z - Real.log (1 + z) - z ^ 2 * (1 + z) / (N + 1 : ℝ) ≤
        y * (sumYPoly N).derivative.eval y - (sumYPoly N).eval y ∧
      y * (sumYPoly N).derivative.eval y - (sumYPoly N).eval y ≤ z - Real.log (1 + z) := by
  intro y
  set M : ℝ := (N + 1 : ℝ); have hM : 0 < M := by positivity
  set w : ℝ := M * y
  have hw_eq : w = z / (1 + z) := by dsimp [w, y, M]; field_simp [hM.ne']
  have h1z : 0 < 1 + z := by linarith
  have hw₀ : 0 ≤ w := by rw [hw_eq]; positivity
  have hw₁ : w < 1 := by rw [hw_eq, div_lt_one h1z]; linarith
  have h1w_eq : 1 - w = 1 / (1 + z) := by rw [hw_eq]; field_simp [h1z.ne']; ring
  have hψ : w / (1 - w) + Real.log (1 - w) = z - Real.log (1 + z) := by
    rw [h1w_eq, hw_eq, one_div, Real.log_inv]
    have hdiv : z / (1 + z) / (1 + z)⁻¹ = z := by field_simp [h1z.ne']
    rw [hdiv]; ring
  have hy_nn : 0 ≤ y := by dsimp [y]; positivity
  have hs_main : Summable (fun r : ℕ ↦ (1 - 1 / (r + 1 : ℝ)) * w ^ (r + 1)) := by
    have hs1 := (summable_geometric_of_lt_one hw₀ hw₁).mul_left w
    have hs2 := (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hw₁⟩)).summable
    have heq : (fun r : ℕ ↦ (1 - 1 / (r + 1 : ℝ)) * w ^ (r + 1)) =
        fun r : ℕ ↦ w * w ^ r - w ^ (r + 1) / (r + 1 : ℝ) := by ext r; rw [pow_succ]; ring
    exact heq ▸ hs1.sub hs2
  rw [implicitGap_eval_eq_sum]
  constructor
  · have hsum_lb : (∑ r ∈ Finset.range (2 ^ N),
        ((r : ℝ) / (r + 1 : ℝ)) * ((N + 1).descFactorial (r + 1) : ℝ) * y ^ (r + 1)) ≤
        ∑ r ∈ Finset.range (2 ^ N), (r : ℝ) * (sumYPoly N).coeff (r + 1) * y ^ (r + 1) :=
      Finset.sum_le_sum fun r _ ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sumYPoly_coeff_bounds N r).1 (Nat.cast_nonneg r)) (pow_nonneg hy_nn _)).trans_eq' (by ring)
    have hvan : ∀ r ∉ Finset.range (2 ^ N),
        ((r : ℝ) / (r + 1 : ℝ)) * ((N + 1).descFactorial (r + 1) : ℝ) * y ^ (r + 1) = 0 :=
      fun r hr ↦ by
        rw [Finset.mem_range, not_lt] at hr
        have h1 : N + 1 ≤ 2 ^ N := Nat.succ_le_of_lt Nat.lt_two_pow_self
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, zero_mul]
    have hs_sq : Summable (fun r : ℕ ↦ (1 / (2 * M)) * ((r : ℝ) ^ 2 * w ^ (r + 1))) := by
      have heq : (fun r : ℕ ↦ (r : ℝ) ^ 2 * w ^ (r + 1)) =
          fun r : ℕ ↦ w * ((r : ℝ) ^ 2 * w ^ r) := by ext r; rw [pow_succ]; ring
      exact ((heq ▸ (summable_nat_mul_pow hw₀ hw₁ 2).mul_left w)).mul_left _
    have hterm_ge : ∀ r : ℕ,
        (1 - 1 / (r + 1 : ℝ)) * w ^ (r + 1) - (1 / (2 * M)) * ((r : ℝ) ^ 2 * w ^ (r + 1)) ≤
          ((r : ℝ) / (r + 1 : ℝ)) * ((N + 1).descFactorial (r + 1) : ℝ) * y ^ (r + 1) := fun r ↦ by
      have hd := descFactorial_ge_pow_mul_one_sub (Nat.succ_pos N) (r + 1)
      have hd' : M ^ (r + 1) * (1 - ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) / (2 * M)) ≤
          ((N + 1).descFactorial (r + 1) : ℝ) := by
        rw [Nat.succ_eq_add_one] at hd; simpa [M] using hd
      have hpow : M ^ (r + 1) * y ^ (r + 1) = w ^ (r + 1) := by rw [← mul_pow]
      have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
      have hlhs : (1 - 1 / (r + 1 : ℝ)) * w ^ (r + 1) -
            (1 / (2 * M)) * ((r : ℝ) ^ 2 * w ^ (r + 1)) =
          (M ^ (r + 1) * (1 - ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) / (2 * M))) *
            (((r : ℝ) / (r + 1 : ℝ)) * y ^ (r + 1)) := by
        rw [← hpow]; push_cast; field_simp [hr1, hM.ne']; ring
      rw [hlhs]
      exact (mul_le_mul_of_nonneg_right hd' (by positivity)).trans_eq (by ring)
    have htsum_ge := (hs_main.sub hs_sq).tsum_le_tsum hterm_ge (summable_of_ne_finset_zero hvan)
    rw [hs_main.tsum_sub hs_sq, tsum_mul_left, tsum_one_sub_inv_mul_pow hw₀ hw₁,
      tsum_sq_mul_pow_succ hw₀ hw₁, hψ] at htsum_ge
    have hfin_eq : (∑ r ∈ Finset.range (2 ^ N),
        ((r : ℝ) / (r + 1 : ℝ)) * ((N + 1).descFactorial (r + 1) : ℝ) * y ^ (r + 1)) =
        ∑' r : ℕ,
          ((r : ℝ) / (r + 1 : ℝ)) * ((N + 1).descFactorial (r + 1) : ℝ) * y ^ (r + 1) :=
      (tsum_eq_sum hvan).symm
    have hrem_le : (1 / (2 * M)) * (w ^ 2 * (1 + w) / (1 - w) ^ 3) ≤ z ^ 2 * (1 + z) / M := by
      rw [show (1 / (2 * M)) * (w ^ 2 * (1 + w) / (1 - w) ^ 3) = z ^ 2 * (1 + 2 * z) / (2 * M) by
        rw [h1w_eq, hw_eq]; field_simp [hM.ne', h1z.ne']; ring, div_le_div_iff₀ (by positivity) hM]
      nlinarith [sq_nonneg z]
    rw [← hfin_eq] at htsum_ge
    linarith
  · have hsum_ub :
        (∑ r ∈ Finset.range (2 ^ N), (r : ℝ) * (sumYPoly N).coeff (r + 1) * y ^ (r + 1)) ≤
        ∑ r ∈ Finset.range (2 ^ N), (1 - 1 / (r + 1 : ℝ)) * w ^ (r + 1) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sumYPoly_coeff_bounds N r).2 (Nat.cast_nonneg r))
        (pow_nonneg hy_nn (r + 1))
      have hpow : M ^ (r + 1) * y ^ (r + 1) = w ^ (r + 1) := by rw [← mul_pow]
      have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
      exact h1.trans_eq (by rw [← hpow]; field_simp [hr1]; ring)
    have htsum_ub := hs_main.sum_le_tsum (Finset.range (2 ^ N)) fun r _ ↦
      mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) r]))) (pow_nonneg hw₀ _)
    rw [tsum_one_sub_inv_mul_pow hw₀ hw₁, hψ] at htsum_ub
    exact hsum_ub.trans htsum_ub

private lemma tendsto_uImplicit_pow_four_div {σ : ℕ → ℝ} (hσ_nn : ∀ᶠ N in Filter.atTop, 0 ≤ σ N)
    (hσ_o : σ =o[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) :
    Tendsto (fun N : ℕ ↦ uImplicit (σ N) ^ 4 / (N + 1 : ℝ)) Filter.atTop (nhds 0) := by
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  have hsum : Tendsto (fun N : ℕ ↦ ((1 + σ N) / (N : ℝ) ^ (1 / 4 : ℝ)) ^ 4)
      Filter.atTop (nhds 0) := by
    have h1 := (hinv.add hσ_o.tendsto_div_nhds_zero).pow 4
    rw [add_zero, zero_pow (by norm_num : 4 ≠ 0)] at h1
    exact h1.congr fun N ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1, hσ_nn] with N hN hσ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hq4 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
  have hu4 : uImplicit (σ N) ^ 4 ≤ (1 + σ N) ^ 4 :=
    pow_le_pow_left₀ (le_trans zero_le_one (one_le_uImplicit _)) (uImplicit_le_one_add hσ) 4
  exact (div_le_div₀ (by positivity) hu4 hN_pos (by linarith)).trans_eq (by rw [div_pow, hq4])

/-- Uniform sandwich for `optY0 N (σ N)` when `σ N = o(N^{1/4})`:
`((u(σ_N)^2 - 1) / u(σ_N)^2) / (N + 1) ≤ optY0 N (σ_N) ≤ ...`. -/
theorem optY0_sandwich_eventually {σ : ℕ → ℝ} (hσ_nn : ∀ᶠ N in Filter.atTop, 0 ≤ σ N)
    (hσ_o : σ =o[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (1 / (N + 1 : ℝ)) * ((uImplicit (σ N) ^ 2 - 1) / (uImplicit (σ N) ^ 2)) ≤
          optY0 N (σ N) ∧
        optY0 N (σ N) ≤
          (1 / (N + 1 : ℝ)) * (((1 + ε) * (uImplicit (σ N) ^ 2 - 1)) /
            (1 + (1 + ε) * (uImplicit (σ N) ^ 2 - 1))) := by
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hrem_ev : ∀ᶠ N : ℕ in Filter.atTop, 4 * (uImplicit (σ N) ^ 4 / (N + 1 : ℝ)) ≤ ε' :=
    ((tendsto_uImplicit_pow_four_div hσ_nn hσ_o).const_mul 4).eventually
      (ge_mem_nhds (by linarith : (4 : ℝ) * 0 < ε'))
  filter_upwards [eventually_ge_atTop 1, hσ_nn, hrem_ev] with N hN hσ hrem
  set s : ℝ := σ N; set u : ℝ := uImplicit s; set z : ℝ := u ^ 2 - 1
  have hz_nn : 0 ≤ z := by dsimp [z]; nlinarith [one_le_uImplicit s]
  have h1z_eq : 1 + z = u ^ 2 := by dsimp [z]; ring
  have hψ_z : z - Real.log (1 + z) = s ^ 2 := by
    rw [h1z_eq, Real.log_pow, Nat.cast_ofNat]; exact uImplicit_spec s
  have hspec := optY0_spec hN s
  constructor
  · set y_lo : ℝ := (1 / (N + 1 : ℝ)) * (z / (1 + z))
    have hgap_lo := (implicitGap_bounds_of_z hN hz_nn).2
    change y_lo * (sumYPoly N).derivative.eval y_lo - (sumYPoly N).eval y_lo ≤
        z - Real.log (1 + z) at hgap_lo
    rw [hψ_z, hspec.2] at hgap_lo; rw [← h1z_eq]
    by_contra hlt; push Not at hlt
    linarith [strictMonoOn_implicitGap hN hspec.1 (Set.mem_Ici.mpr (by positivity)) hlt]
  · rcases eq_or_lt_of_le hσ with hs0 | hs_pos
    · have hz0 : z = 0 := by dsimp [z, u]; rw [← hs0, uImplicit_zero]; norm_num
      change optY0 N s ≤ _; rw [show s = 0 from hs0.symm, optY0_zero, hz0]; norm_num
    · have hz_pos : 0 < z := by dsimp [z]; nlinarith [one_lt_uImplicit hs_pos.ne']
      set zHi : ℝ := (1 + ε') * z
      have hz_lt : z < zHi := by dsimp [zHi]; nlinarith
      let ψ : ℝ → ℝ := fun t ↦ t - Real.log (1 + t)
      have hcont : ContinuousOn ψ (Set.Icc z zHi) :=
        continuousOn_id.sub (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
          fun t ht ↦ ne_of_gt (by linarith [ht.1]))
      have hderiv : ∀ t ∈ Set.Ioo z zHi, HasDerivAt ψ (1 - 1 / (1 + t)) t := fun t ht ↦ by
        have h1t : 1 + t ≠ 0 := by linarith [ht.1]
        have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t :=
          (((hasDerivAt_id' t).const_add (1 : ℝ)).log h1t).congr_deriv (by simp [one_div])
        exact (hasDerivAt_id' t).sub hlog
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ _ hz_lt hcont hderiv
      have hc_mono : z / (1 + z) ≤ 1 - 1 / (1 + c) := by
        have h1c : 0 < 1 + c := by linarith [hc_mem.1]
        have h1z : 0 < 1 + z := by linarith
        have hsub : (1 - 1 / (1 + c)) - z / (1 + z) = (c - z) / ((1 + c) * (1 + z)) := by
          field_simp [h1c.ne', h1z.ne']; ring
        have hcz : 0 ≤ c - z := sub_nonneg.mpr hc_mem.1.le
        linarith [show 0 ≤ (c - z) / ((1 + c) * (1 + z)) by positivity]
      have hψ_diff : ε' * z ^ 2 / (1 + z) ≤ ψ zHi - ψ z := by
        have h1 := mul_le_mul_of_nonneg_right hc_mono (sub_pos.mpr hz_lt).le
        rw [hc_eq, div_mul_cancel₀ _ (sub_pos.mpr hz_lt).ne'] at h1
        linarith [show (z / (1 + z)) * (zHi - z) = ε' * z ^ 2 / (1 + z) by dsimp [zHi]; ring]
      have hrem_bd : zHi ^ 2 * (1 + zHi) / (N + 1 : ℝ) ≤ ε' * z ^ 2 / (1 + z) := by
        have h1e : 1 + ε' ≤ 3 / 2 := by linarith [min_le_right ε (1 / 2)]
        have h1e_nn : 0 ≤ 1 + ε' := by linarith
        have hnum : zHi ^ 2 * (1 + zHi) ≤ 4 * z ^ 2 * (1 + z) := by
          have hzHi_sq : zHi ^ 2 ≤ (3 / 2) ^ 2 * z ^ 2 := by
            have hsq : (1 + ε') ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith
            dsimp [zHi]; rw [mul_pow]; nlinarith [sq_nonneg z]
          have h1zHi : 1 + zHi ≤ (3 / 2) * (1 + z) := by dsimp [zHi]; nlinarith
          nlinarith [mul_le_mul hzHi_sq h1zHi (by positivity) (by positivity), sq_nonneg z]
        have hdiv : zHi ^ 2 * (1 + zHi) / (N + 1 : ℝ) ≤
            (4 * (u ^ 4 / (N + 1 : ℝ))) * (z ^ 2 / (1 + z)) := by
          have h1z : 0 < 1 + z := by linarith
          rw [show (4 * (u ^ 4 / (N + 1 : ℝ))) * (z ^ 2 / (1 + z)) =
              4 * z ^ 2 * (1 + z) / (N + 1 : ℝ) by
            rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← h1z_eq]; field_simp [h1z.ne']]
          exact div_le_div_of_nonneg_right hnum (by positivity)
        exact hdiv.trans ((mul_le_mul_of_nonneg_right hrem (by positivity)).trans_eq (by ring))
      set y_hi : ℝ := (1 / (N + 1 : ℝ)) * (zHi / (1 + zHi))
      have hgap_hi := (implicitGap_bounds_of_z hN (by positivity : 0 ≤ zHi)).1
      change ψ zHi - zHi ^ 2 * (1 + zHi) / (N + 1 : ℝ) ≤
          y_hi * (sumYPoly N).derivative.eval y_hi - (sumYPoly N).eval y_hi at hgap_hi
      have hopt_le_hi : optY0 N s ≤ y_hi := by
        by_contra hlt; push Not at hlt
        have hcmp := strictMonoOn_implicitGap hN (Set.mem_Ici.mpr (by positivity)) hspec.1 hlt
        dsimp only at hcmp
        rw [← hspec.2, ← hψ_z] at hcmp
        change y_hi * (sumYPoly N).derivative.eval y_hi - (sumYPoly N).eval y_hi < ψ z at hcmp
        linarith
      have hfrac_mono : zHi / (1 + zHi) ≤ ((1 + ε) * z) / (1 + (1 + ε) * z) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hz_le : zHi ≤ (1 + ε) * z := by
          dsimp [zHi]; exact mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (1 / 2)]) hz_nn
        nlinarith
      exact hopt_le_hi.trans (mul_le_mul_of_nonneg_left hfrac_mono (by positivity))

private lemma quadRecFactor_ySeq_optY0 {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ≠ 0) :
    quadRecFactor (fun i : Fin (N + 1) ↦ ySeq (optY0 N s) i.val) s = uLBound N s := by
  have hy0 : 0 < optY0 N s := optY0_pos hN hs
  rw [uLBound_eq_sqrt_deriv_div hN hs, quadRecFactor_def]
  congr 1
  have hsum_y0 : (∑ k : Fin (N + 1), ySeq (optY0 N s) k.val) = (sumYPoly N).eval (optY0 N s) := by
    rw [sumYPoly_eval, Fin.sum_univ_eq_sum_range (fun k ↦ ySeq (optY0 N s) k)]
  rw [hsum_y0]
  change (s ^ 2 + (sumYPoly N).eval (optY0 N s)) / ((N + 1 : ℝ) * optY0 N s) = _
  rw [show s ^ 2 + (sumYPoly N).eval (optY0 N s) =
      optY0 N s * (sumYPoly N).derivative.eval (optY0 N s) by linarith [(optY0_spec hN s).2]]
  field_simp [hy0.ne']

/-- **Uniform Moderate-Noise Asymptotics**:
for `0 < R`, `0 < L`, and `σ N = o(N^{1/4})` with `σ N ≥ 0` eventually,
`alphaL R L (L * σ N) N k / alphaAsymp R L N (σ N) k → 1` uniformly over `k : Fin N`. -/
theorem tendsto_alphaL_div_alphaAsymp_uniform {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {σ : ℕ → ℝ} (hσ_nn : ∀ᶠ N in Filter.atTop, 0 ≤ σ N)
    (hσ_o : σ =o[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) :
    ∀ ε > 0, ∀ᶠ N in Filter.atTop, ∀ k : Fin N,
      |alphaL R L (L * σ N) N k / alphaAsymp R L N (σ N) k - 1| ≤ ε := by
  intro ε hε
  set δ : ℝ := min (ε / 3) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hσ_sqrt_ev : ∀ᶠ N : ℕ in Filter.atTop, σ N ≤ Real.sqrt N := by
    have h1 := hσ_o.tendsto_div_nhds_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [eventually_ge_atTop 1, hσ_nn, h1] with N hN _ hbd
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact ((div_le_one (by positivity)).mp hbd).trans
      (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have hsand_ev := optY0_sandwich_eventually hσ_nn hσ_o hδ_pos
  have hpow4_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (9 / 4 : ℝ) * (uImplicit (σ N) ^ 4 / (N + 1 : ℝ)) ≤ δ :=
    ((tendsto_uImplicit_pow_four_div hσ_nn hσ_o).const_mul (9 / 4 : ℝ)).eventually
      (ge_mem_nhds (by linarith : (9 / 4 : ℝ) * 0 < δ))
  have hlog_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ)) ≤ min (1 / 2) (δ / 2) :=
    (tendsto_log_succ_div_atTop.const_mul (5 / 2 : ℝ)).eventually
      (ge_mem_nhds (by linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ_pos)] :
        (5 / 2 : ℝ) * 0 < min (1 / 2) (δ / 2)))
  filter_upwards [eventually_ge_atTop 1, hσ_nn, hσ_sqrt_ev, hsand_ev, hpow4_ev, hlog_ev] with
    N hN hσ hσ_sqrt hsand hpow4 hlog k
  rcases eq_or_lt_of_le hσ with hs0 | hs_pos
  · have hαL : alphaL R L (L * σ N) N k = alphaNoiseless R L N k := by
      rw [alphaL_def, ← hs0, mul_zero]; simp
    have hαA : alphaAsymp R L N (σ N) k = alphaNoiseless R L N k := by
      rw [← hs0, alphaAsymp_zero_eq_alphaNoiseless]
    rw [hαL, hαA, div_self (hαA ▸ (alphaAsymp_pos hR hL (σ N) k).ne'), sub_self, abs_zero]
    exact hε.le
  · have hcond : 1 ≤ N ∧ L * σ N ≠ 0 := ⟨hN, (mul_pos hL hs_pos).ne'⟩
    set s : ℝ := σ N; set u : ℝ := uImplicit s; set z : ℝ := u ^ 2 - 1; set y₀ : ℝ := optY0 N s
    have hu_pos : 0 < u := lt_trans zero_lt_one (one_lt_uImplicit hs_pos.ne')
    have hz_pos : 0 < z := by dsimp [z]; nlinarith [one_lt_uImplicit hs_pos.ne']
    have hy0_pos : 0 < y₀ := optY0_pos hN hs_pos.ne'
    have h1z_eq : 1 + z = u ^ 2 := by dsimp [z]; ring
    set zHi : ℝ := (1 + δ) * z
    have hM_pos : 0 < (N + 1 : ℝ) := by positivity
    have h1zHi_pos : 0 < 1 + zHi := by positivity
    have hy0_lo : (1 / (N + 1 : ℝ)) * (z / (1 + z)) ≤ y₀ := by
      simpa only [s, u, z, y₀, h1z_eq] using hsand.1
    have hy'_hi : (N + 1 : ℝ) * y₀ ≤ zHi / (1 + zHi) := by
      have := mul_le_mul_of_nonneg_left hsand.2 hM_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul] at this
    have hk_le_M : (k.val : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast k.isLt.le.trans (Nat.le_succ N)
    have hky0_lt : (k.val : ℝ) * y₀ < 1 :=
      (mul_le_mul_of_nonneg_right hk_le_M hy0_pos.le).trans_lt
        (hy'_hi.trans_lt ((div_lt_one h1zHi_pos).mpr (by linarith)))
    have h1ky0_pos : 0 < 1 - (k.val : ℝ) * y₀ := sub_pos.mpr hky0_lt
    have h1ky0_ge : 1 / (1 + zHi) ≤ 1 - (k.val : ℝ) * y₀ := by
      have h1 : (k.val : ℝ) * y₀ ≤ zHi / (1 + zHi) :=
        (mul_le_mul_of_nonneg_right hk_le_M hy0_pos.le).trans hy'_hi
      linarith [show 1 - zHi / (1 + zHi) = 1 / (1 + zHi) by field_simp [h1zHi_pos.ne']; ring]
    have hαL_eq : alphaL R L (L * s) N k =
        (R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3)) *
          (ySeq y₀ k.val / (y₀ * uLBound N s)) := by
      rw [alphaL_def, dite_eq_left_iff.mpr fun h ↦ absurd hcond h, quadRecAlpha_apply,
        show L * s / L = s by field_simp [hL.ne'], quadRecFactor_ySeq_optY0 hN hs_pos.ne',
        Fin.val_castSucc, Fin.val_zero, ySeq_zero]
    have hfrac_lt : (k.val : ℝ) / (N + 1 : ℝ) < 1 :=
      (div_lt_one hM_pos).mpr (by
        have : (k.val : ℝ) < (N : ℝ) := by exact_mod_cast k.isLt
        linarith)
    have hden_t : 0 < 1 - ((k.val : ℝ) / (N + 1 : ℝ)) * (z / (1 + z)) := by
      have h1 : ((k.val : ℝ) / (N + 1 : ℝ)) * (z / (1 + z)) ≤ z / (1 + z) :=
        mul_le_of_le_one_left (div_nonneg hz_pos.le (by linarith)) hfrac_lt.le
      have h2 : z / (1 + z) < 1 := (div_lt_one (by linarith : 0 < 1 + z)).mpr (by linarith)
      linarith
    have ht_eq : u / (u ^ 2 - z * ((k.val : ℝ) / (N + 1 : ℝ))) =
        (1 / u) / (1 - ((k.val : ℝ) / (N + 1 : ℝ)) * (z / (1 + z))) := by
      rw [h1z_eq]
      have hden_k : 0 < u ^ 2 - (u ^ 2 - 1) * ((k.val : ℝ) / (N + 1 : ℝ)) := by
        have hu1 : 0 ≤ u ^ 2 - 1 := by nlinarith [one_le_uImplicit s]
        have := mul_le_of_le_one_right hu1 hfrac_lt.le; linarith
      field_simp [hu_pos.ne', hden_k.ne', hden_t.ne']
    set F₁ : ℝ := ySeq y₀ k.val / (y₀ / (1 - (k.val : ℝ) * y₀))
    set F₂ : ℝ := (1 - ((k.val : ℝ) / (N + 1 : ℝ)) * (z / (1 + z))) / (1 - (k.val : ℝ) * y₀)
    set F₃ : ℝ := u / uLBound N s
    have hF1 : 1 - δ ≤ F₁ ∧ F₁ ≤ 1 := by
      have hden1 : 0 < y₀ / (1 - (k.val : ℝ) * y₀) := div_pos hy0_pos h1ky0_pos
      have hF1_lb : 1 - (k.val : ℝ) * y₀ ^ 2 / (1 - (k.val : ℝ) * y₀) ^ 2 ≤ F₁ := by
        dsimp [F₁]; rw [le_div_iff₀ hden1, mul_comm]
        exact ySeq_ge_div_one_sub_mul hy0_pos.le hky0_lt
      have hy0_le_M : y₀ ≤ 1 / (N + 1 : ℝ) :=
        hsand.2.trans (mul_le_of_le_one_right (by positivity)
          ((div_le_one h1zHi_pos).mpr (by linarith)))
      have hnum_le : (k.val : ℝ) * y₀ ^ 2 ≤ 1 / (N + 1 : ℝ) := by
        calc (k.val : ℝ) * y₀ ^ 2 = ((k.val : ℝ) * y₀) * y₀ := by ring
          _ ≤ 1 * (1 / (N + 1 : ℝ)) := mul_le_mul hky0_lt.le hy0_le_M hy0_pos.le zero_le_one
          _ = 1 / (N + 1 : ℝ) := one_mul _
      have hinv_le : 1 / (1 - (k.val : ℝ) * y₀) ^ 2 ≤ (1 + zHi) ^ 2 := by
        rw [one_div_le (sq_pos_of_pos h1ky0_pos) (sq_pos_of_pos h1zHi_pos)]
        simpa [div_pow] using pow_le_pow_left₀ (by positivity) h1ky0_ge 2
      have hzHi_bd : 1 + zHi ≤ (3 / 2) * (1 + z) := by
        dsimp [zHi]; nlinarith [min_le_right (ε / 3) (1 / 2)]
      have hsq_bd : (1 + zHi) ^ 2 ≤ (9 / 4) * u ^ 4 := by
        rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← h1z_eq]
        have h1 : (1 + zHi) ^ 2 ≤ ((3 / 2) * (1 + z)) ^ 2 :=
          pow_le_pow_left₀ h1zHi_pos.le hzHi_bd 2
        linarith [show ((3 / 2) * (1 + z)) ^ 2 = (9 / 4) * (1 + z) ^ 2 by ring]
      have herr : (k.val : ℝ) * y₀ ^ 2 / (1 - (k.val : ℝ) * y₀) ^ 2 ≤ δ := by
        calc (k.val : ℝ) * y₀ ^ 2 / (1 - (k.val : ℝ) * y₀) ^ 2
            = ((k.val : ℝ) * y₀ ^ 2) * (1 / (1 - (k.val : ℝ) * y₀) ^ 2) := by ring
          _ ≤ (1 / (N + 1 : ℝ)) * ((9 / 4) * u ^ 4) :=
              mul_le_mul hnum_le (hinv_le.trans hsq_bd) (by positivity) (by positivity)
          _ = (9 / 4 : ℝ) * (u ^ 4 / (N + 1 : ℝ)) := by ring
          _ ≤ δ := hpow4
      exact ⟨by linarith, (div_le_one hden1).mpr (ySeq_le_div_one_sub hy0_pos.le hky0_lt)⟩
    have hF2 : 1 ≤ F₂ ∧ F₂ ≤ 1 + δ := by
      set t : ℝ := (k.val : ℝ) / (N + 1 : ℝ)
      have hy'_lo : z / (1 + z) ≤ (N + 1 : ℝ) * y₀ := by
        have := mul_le_mul_of_nonneg_left hy0_lo hM_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul] at this
      have hkt_eq : (k.val : ℝ) * y₀ = t * ((N + 1 : ℝ) * y₀) := by
        dsimp [t]; field_simp [hM_pos.ne']
      have hdiff_y : (N + 1 : ℝ) * y₀ - z / (1 + z) ≤ δ / (1 + zHi) := by
        have h1 : zHi / (1 + zHi) - z / (1 + z) = (δ / (1 + zHi)) * (z / (1 + z)) := by
          dsimp [zHi]; field_simp [h1zHi_pos.ne', (show 0 < 1 + z by linarith).ne']; ring
        have hz_div_le : z / (1 + z) ≤ 1 :=
          (div_le_one (by linarith only [hz_pos] : 0 < 1 + z)).mpr (by linarith only)
        have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ δ / (1 + zHi)) hz_div_le
        linarith only [hy'_hi, h1, h2]
      have hF2_lb : 1 ≤ F₂ := by
        dsimp [F₂]; rw [one_le_div h1ky0_pos, hkt_eq]
        linarith only [mul_le_mul_of_nonneg_left hy'_lo (by positivity : 0 ≤ t)]
      have hF2_ub : F₂ ≤ 1 + δ := by
        have hdiff_F2 :
            F₂ - 1 = (t * ((N + 1 : ℝ) * y₀ - z / (1 + z))) / (1 - (k.val : ℝ) * y₀) := by
          change (1 - t * (z / (1 + z))) / (1 - (k.val : ℝ) * y₀) - 1 = _
          rw [div_sub_one h1ky0_pos.ne', hkt_eq]
          ring
        have hnum_le : t * ((N + 1 : ℝ) * y₀ - z / (1 + z)) ≤ δ / (1 + zHi) :=
          (mul_le_of_le_one_left (by linarith only [hy'_lo])
            ((div_le_one hM_pos).mpr hk_le_M)).trans hdiff_y
        have hmul := (mul_le_mul_of_nonneg_left h1ky0_ge hδ_pos.le).trans_eq' (mul_one_div _ _)
        have hdiv : (t * ((N + 1 : ℝ) * y₀ - z / (1 + z))) / (1 - (k.val : ℝ) * y₀) ≤ δ :=
          (div_le_iff₀ h1ky0_pos).mpr (hnum_le.trans hmul)
        linarith only [hdiff_F2, hdiv]
      exact ⟨hF2_lb, hF2_ub⟩
    have hF3 : 1 ≤ F₃ ∧ F₃ ≤ 1 + δ := by
      have hsq := squeeze_bounds hN hσ hσ_sqrt
      have huL_pos : 0 < uLBound N s :=
        lt_of_lt_of_le zero_lt_one ((one_le_uSBound N s).trans (uSBound_le_uLBound N s))
      set c : ℝ := (5 / 2 : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ))
      have h1c_pos : 0 < 1 - c := by linarith only [hlog.trans (min_le_left _ _)]
      have hF3_ub : F₃ ≤ 1 + δ := by
        have h1' : u * (1 - c) ≤ uLBound N s := by
          calc u * (1 - c) = (1 - c) * u := mul_comm _ _
            _ ≤ ellBound N s := hsq.1
            _ ≤ uLBound N s := hsq.2.1.trans hsq.2.2.1
        have h1'' : F₃ ≤ 1 / (1 - c) := by
          dsimp [F₃]; rwa [div_le_div_iff₀ huL_pos h1c_pos, one_mul]
        have hc_le2 : c ≤ δ / 2 := hlog.trans (min_le_right _ _)
        have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
        have hid : (1 + δ) * (1 - δ / 2) - 1 = (δ / 2) * (1 - δ) := by ring
        have hpos : 0 ≤ (δ / 2) * (1 - δ) :=
          mul_nonneg (half_pos hδ_pos).le (by linarith only [hδ_le])
        have hmono : (1 + δ) * (1 - δ / 2) ≤ (1 + δ) * (1 - c) :=
          mul_le_mul_of_nonneg_left (by linarith only [hc_le2]) (by linarith only [hδ_pos])
        have hprod : 1 ≤ (1 + δ) * (1 - c) := by linarith only [hid, hpos, hmono]
        exact h1''.trans ((div_le_iff₀ h1c_pos).mpr hprod)
      exact ⟨(one_le_div huL_pos).mpr hsq.2.2.2, hF3_ub⟩
    have hratio_eq : alphaL R L (L * s) N k / alphaAsymp R L N s k = F₁ * F₂ * F₃ := by
      rw [hαL_eq, alphaAsymp_apply]
      change (R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3)) *
          (ySeq y₀ k.val / (y₀ * uLBound N s)) /
          ((R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3)) *
            (u / (u ^ 2 - z * ((k.val : ℝ) / (N + 1 : ℝ))))) = F₁ * F₂ * F₃
      rw [ht_eq]
      have hkN : (k.val : ℝ) < (N : ℝ) := by exact_mod_cast k.isLt
      have hpref_ne : R * (N - k.val : ℝ) / (L * Real.sqrt (N + 1) ^ 3) ≠ 0 := by positivity
      have huL_ne : uLBound N s ≠ 0 :=
        (lt_of_lt_of_le zero_lt_one ((one_le_uSBound N s).trans (uSBound_le_uLBound N s))).ne'
      dsimp [F₁, F₂, F₃]
      field_simp [hpref_ne, hy0_pos.ne', huL_ne, h1ky0_pos.ne', hu_pos.ne', hden_t.ne']
    rw [hratio_eq, abs_le]
    have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
    have hδ_eps : 3 * δ ≤ ε := by linarith only [min_le_left (ε / 3) (1 / 2)]
    have hprod_lb : 1 - δ ≤ F₁ * F₂ * F₃ := by
      have h12 : 1 - δ ≤ F₁ * F₂ :=
        (mul_one (1 - δ)).symm.trans_le
          (mul_le_mul hF1.1 hF2.1 zero_le_one (by linarith only [hF1.1, hδ_half]))
      exact (mul_one (1 - δ)).symm.trans_le
        (mul_le_mul h12 hF3.1 zero_le_one (by linarith only [h12, hδ_half]))
    have hprod_ub : F₁ * F₂ * F₃ ≤ (1 + δ) * (1 + δ) :=
      mul_le_mul
        ((mul_le_mul hF1.2 hF2.2 (by linarith only [hF2.1]) zero_le_one).trans_eq (one_mul _))
        hF3.2 (by linarith only [hF3.1]) (by linarith only [hδ_pos])
    have hsq_le : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by
      have hsq : δ * δ ≤ δ := mul_le_of_le_one_right hδ_pos.le (hδ_half.trans (by norm_num))
      linarith only [hsq]
    exact ⟨by linarith only [hprod_lb, hδ_eps, hδ_pos],
      by linarith only [hprod_ub, hsq_le, hδ_eps]⟩

/-- Pointwise asymptotic equivalence `alphaL ~[atTop] alphaAsymp` when `k N < N` and
`σ N = o(N^{1/4})`. -/
theorem alphaL_isEquivalent_alphaAsymp {R L : ℝ} (hR : 0 < R) (hL : 0 < L) {σ : ℕ → ℝ}
    (hσ_nn : ∀ᶠ N in Filter.atTop, 0 ≤ σ N)
    (hσ_o : σ =o[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) {k : ℕ → ℕ}
    (hk : ∀ᶠ N in Filter.atTop, k N < N) :
    (fun N ↦ if h : k N < N then alphaL R L (L * σ N) N ⟨k N, h⟩ else 0) ~[Filter.atTop]
      (fun N ↦ if h : k N < N then alphaAsymp R L N (σ N) ⟨k N, h⟩ else 0) := by
  have hnz : ∀ᶠ N in Filter.atTop,
      (if h : k N < N then alphaAsymp R L N (σ N) ⟨k N, h⟩ else 0) ≠ 0 := by
    filter_upwards [hk] with N hN
    simp only [hN, ↓reduceDIte]
    exact (alphaAsymp_pos hR hL (σ N) ⟨k N, hN⟩).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hnz, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ :=
    ((tendsto_alphaL_div_alphaAsymp_uniform hR hL hσ_nn hσ_o (ε / 2) (by positivity)).and
      hk).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hbound, hkN⟩ := hN₀ N hN
  simp only [Pi.div_apply, hkN, ↓reduceDIte, Real.dist_eq]
  exact (hbound ⟨k N, hkN⟩).trans_lt (by linarith)

/-- Pointwise asymptotic equivalence `alphaL ~[atTop] alphaAnalytic` when `k N < N` and
`σ N = o(N^{1/4})`. -/
theorem alphaL_isEquivalent_alphaAnalytic {R L : ℝ} (hR : 0 < R) (hL : 0 < L) {σ : ℕ → ℝ}
    (hσ_nn : ∀ᶠ N in Filter.atTop, 0 ≤ σ N)
    (hσ_o : σ =o[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ)) {k : ℕ → ℕ}
    (hk : ∀ᶠ N in Filter.atTop, k N < N) :
    (fun N ↦ if h : k N < N then alphaL R L (L * σ N) N ⟨k N, h⟩ else 0) ~[Filter.atTop]
      (fun N ↦ if h : k N < N then alphaAnalytic R L N (σ N) ⟨k N, h⟩ else 0) := by
  have h1 := alphaL_isEquivalent_alphaAsymp hR hL hσ_nn hσ_o hk
  have h2 : (fun N ↦ if h : k N < N then alphaAsymp R L N (σ N) ⟨k N, h⟩ else 0) ~[Filter.atTop]
      (fun N ↦ if h : k N < N then alphaAnalytic R L N (σ N) ⟨k N, h⟩ else 0) := by
    have hnz : ∀ᶠ N in Filter.atTop,
        (if h : k N < N then alphaAnalytic R L N (σ N) ⟨k N, h⟩ else 0) ≠ 0 := by
      filter_upwards [hk] with N hN
      simp only [hN, ↓reduceDIte, alphaAnalytic_eq_alphaAsymp_mul_xiFactor]
      exact mul_ne_zero (alphaAsymp_pos hR hL (σ N) ⟨k N, hN⟩).ne'
        (lt_of_lt_of_le zero_lt_one (one_le_xiFactor N (σ N))).ne'
    rw [Asymptotics.isEquivalent_iff_tendsto_one hnz]
    have hxi1 : Tendsto (fun N : ℕ ↦ xiFactor N (σ N)) Filter.atTop (nhds 1) := by
      have hup : Tendsto (fun N : ℕ ↦ (1 : ℝ) + 2 / (N : ℝ)) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun N ↦ one_le_xiFactor N (σ N)) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (xiFactor_bounds hN (σ N)).2
    have hxi_inv : Tendsto (fun N : ℕ ↦ (xiFactor N (σ N))⁻¹) Filter.atTop (nhds 1) := by
      simpa using hxi1.inv₀ one_ne_zero
    refine hxi_inv.congr' ?_
    filter_upwards [hk] with N hN
    simp only [Pi.div_apply, hN, ↓reduceDIte, alphaAnalytic_eq_alphaAsymp_mul_xiFactor]
    have ha_ne : alphaAsymp R L N (σ N) ⟨k N, hN⟩ ≠ 0 :=
      (alphaAsymp_pos hR hL (σ N) ⟨k N, hN⟩).ne'
    have hxi_ne : xiFactor N (σ N) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (one_le_xiFactor N (σ N))).ne'
    rw [← one_div]
    exact (div_eq_div_iff hxi_ne (mul_ne_zero ha_ne hxi_ne)).mpr (by ring)
  exact h1.trans h2

/-- Reindexed moderate-noise step-size asymptotic profile (`nonsmooth.tex:1604-1607`) for
`θ ∈ [0, 1)` and constant `σ ≥ 0`. -/
theorem alphaL_reindexed_isEquivalent {R L σ θ : ℝ} (hR : 0 < R) (hL : 0 < L) (hσ : 0 ≤ σ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    (fun N : ℕ ↦ if h : ⌊(N : ℝ) * θ⌋₊ < N then
      alphaL R L (L * σ) N ⟨⌊(N : ℝ) * θ⌋₊, h⟩ else 0) ~[Filter.atTop]
      (fun N : ℕ ↦ (R / (L * Real.sqrt (N + 1 : ℝ))) *
        ((1 - θ) / (uImplicit σ * (1 - (1 - uImplicit σ ^ (-2 : ℤ)) * θ)))) := by
  have hk_ev : ∀ᶠ N : ℕ in Filter.atTop, ⌊(N : ℝ) * θ⌋₊ < N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hlt : (⌊(N : ℝ) * θ⌋₊ : ℝ) < (N : ℝ) :=
      (Nat.floor_le (mul_nonneg hN_pos.le hθ₀)).trans_lt
        ((mul_lt_mul_of_pos_left hθ₁ hN_pos).trans_eq (mul_one _))
    exact_mod_cast hlt
  have hσ_o : (fun _ : ℕ ↦ σ) =o[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 / 4 : ℝ) := by
    refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN hq
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact absurd hq (Real.rpow_pos_of_pos hN_pos _).ne'
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  have h1 := alphaL_isEquivalent_alphaAsymp hR hL (Eventually.of_forall fun _ ↦ hσ) hσ_o hk_ev
  set u : ℝ := uImplicit σ
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (one_le_uImplicit σ)
  set c_u : ℝ := 1 - u ^ (-2 : ℤ)
  have hcu_nn : 0 ≤ c_u := by
    dsimp [c_u]; rw [zpow_neg, zpow_two, sub_nonneg, inv_le_one_iff₀]
    exact Or.inr (by nlinarith [one_le_uImplicit σ])
  have hcu_lt1 : c_u < 1 := by
    dsimp [c_u]; rw [zpow_neg, zpow_two]
    linarith [show 0 < (u * u)⁻¹ by positivity]
  have hden_lim_pos : 0 < 1 - c_u * θ := by nlinarith
  have h2 : (fun N : ℕ ↦ if h : ⌊(N : ℝ) * θ⌋₊ < N then
        alphaAsymp R L N σ ⟨⌊(N : ℝ) * θ⌋₊, h⟩ else 0) ~[Filter.atTop]
      (fun N : ℕ ↦ (R / (L * Real.sqrt (N + 1 : ℝ))) *
        ((1 - θ) / (u * (1 - c_u * θ)))) := by
    have hnz : ∀ᶠ N : ℕ in Filter.atTop,
        (R / (L * Real.sqrt (N + 1 : ℝ))) * ((1 - θ) / (u * (1 - c_u * θ))) ≠ 0 :=
      Eventually.of_forall fun N ↦ by have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁; positivity
    rw [Asymptotics.isEquivalent_iff_tendsto_one hnz]
    have hinv1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N + 1 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hNdiv : Tendsto (fun N : ℕ ↦ (N : ℝ) / (N + 1 : ℝ)) Filter.atTop (nhds 1) := by
      have heq : (fun N : ℕ ↦ (N : ℝ) / (N + 1 : ℝ)) = fun N : ℕ ↦ 1 - 1 / (N + 1 : ℝ) := by
        ext N; have h1 : (0 : ℝ) < (N + 1 : ℝ) := by positivity
        field_simp [h1.ne']; ring
      rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv1
    have h_ratio : Tendsto (fun N : ℕ ↦ (⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ))
        Filter.atTop (nhds θ) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (hNdiv.mul_const θ).sub hinv1)
        (by simpa using hNdiv.mul_const θ) (fun N ↦ ?_) (fun N ↦ ?_)
      · rw [show ((N : ℝ) / (N + 1 : ℝ)) * θ - (N + 1 : ℝ)⁻¹ =
            ((N : ℝ) * θ - 1) / (N + 1 : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one ((N : ℝ) * θ)])
          (by positivity)
      · rw [show ((N : ℝ) / (N + 1 : ℝ)) * θ = ((N : ℝ) * θ) / (N + 1 : ℝ) by ring]
        exact div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hθ₀))
          (by positivity)
    have h1θ : (1 - θ) ≠ 0 := (sub_pos.mpr hθ₁).ne'
    have hlim_prod : Tendsto (fun N : ℕ ↦
        (((N : ℝ) / (N + 1 : ℝ) - (⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ)) / (1 - θ)) *
          ((1 - c_u * θ) / (1 - c_u * ((⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ)))))
        Filter.atTop (nhds 1) := by
      have hlim1 : Tendsto (fun N : ℕ ↦
          ((N : ℝ) / (N + 1 : ℝ) - (⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ)) / (1 - θ))
          Filter.atTop (nhds ((1 - θ) / (1 - θ))) := (hNdiv.sub h_ratio).div_const (1 - θ)
      have hlim2 : Tendsto (fun N : ℕ ↦
          (1 - c_u * θ) / (1 - c_u * ((⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ))))
          Filter.atTop (nhds ((1 - c_u * θ) / (1 - c_u * θ))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub (h_ratio.const_mul c_u)) hden_lim_pos.ne'
      rw [div_self h1θ] at hlim1; rw [div_self hden_lim_pos.ne'] at hlim2
      simpa using hlim1.mul hlim2
    refine hlim_prod.congr' ?_
    filter_upwards [hk_ev] with N hN
    simp only [Pi.div_apply, hN, ↓reduceDIte, alphaAsymp_apply]
    have hM_pos : 0 < (N + 1 : ℝ) := by positivity
    have hsM : 0 < Real.sqrt (N + 1 : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hpow3 : Real.sqrt (N + 1 : ℝ) ^ 3 = (N + 1 : ℝ) * Real.sqrt (N + 1 : ℝ) := by
      rw [pow_succ, Real.sq_sqrt hM_pos.le]
    have hfrac_lt : (⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ) < 1 :=
      (div_lt_one hM_pos).mpr (by have : (⌊(N : ℝ) * θ⌋₊ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hN
                                  linarith)
    have hdenA : 0 < u ^ 2 - (u ^ 2 - 1) * ((⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ)) := by
      have hu1 : 0 ≤ u ^ 2 - 1 := by nlinarith [one_le_uImplicit σ]
      have h3 := mul_le_of_le_one_right hu1 hfrac_lt.le
      linarith
    have hdenC : 0 < 1 - c_u * ((⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ)) := by
      nlinarith [show 0 ≤ (⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ) by positivity]
    have hcu_eq : c_u = (u ^ 2 - 1) / u ^ 2 := by
      dsimp [c_u]; rw [zpow_neg, zpow_two]; field_simp [hu_pos.ne']
    rw [hpow3, hcu_eq]
    have hdenC' : 0 < 1 - (u ^ 2 - 1) / u ^ 2 * ((⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ)) := by
      rwa [← hcu_eq]
    change (((N : ℝ) / (N + 1 : ℝ) - (⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ)) / (1 - θ)) *
        ((1 - (u ^ 2 - 1) / u ^ 2 * θ) /
          (1 - (u ^ 2 - 1) / u ^ 2 * ((⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ)))) =
      (R * (N - (⌊(N : ℝ) * θ⌋₊ : ℝ)) / (L * ((N + 1 : ℝ) * Real.sqrt (N + 1 : ℝ)))) *
          (u / (u ^ 2 - (u ^ 2 - 1) * ((⌊(N : ℝ) * θ⌋₊ : ℝ) / (N + 1 : ℝ)))) /
        ((R / (L * Real.sqrt (N + 1 : ℝ))) *
          ((1 - θ) / (u * (1 - (u ^ 2 - 1) / u ^ 2 * θ))))
    field_simp [hR.ne', hL.ne', hM_pos.ne', hsM.ne', hu_pos.ne', h1θ, hdenA.ne', hdenC'.ne']
  exact h1.trans h2

/-- Aggressiveness crossover (`nonsmooth.tex:1614-1617`): for `σ > 0` and `θ ∈ [0, 1)`,
the reindexed noisy step profile strictly exceeds the noiseless linear profile `(1 - θ)` iff
`θ > u(σ) / (1 + u(σ))`. -/
theorem reindexed_more_aggressive_iff {σ θ : ℝ} (hσ : 0 < σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    (1 - θ) < (1 - θ) / (uImplicit σ * (1 - (1 - uImplicit σ ^ (-2 : ℤ)) * θ)) ↔
      uImplicit σ / (1 + uImplicit σ) < θ := by
  set u : ℝ := uImplicit σ
  have hu : 1 < u := one_lt_uImplicit hσ.ne'
  have hu_pos : 0 < u := lt_trans zero_lt_one hu
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hcu_nn : 0 ≤ 1 - u ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_two, sub_nonneg, inv_le_one_iff₀]; exact Or.inr (by nlinarith)
  have hcu_lt1 : 1 - u ^ (-2 : ℤ) < 1 := by
    rw [zpow_neg, zpow_two]; linarith [show 0 < (u * u)⁻¹ by positivity]
  have hden_pos : 0 < u * (1 - (1 - u ^ (-2 : ℤ)) * θ) :=
    mul_pos hu_pos (sub_pos.mpr (by nlinarith))
  rw [lt_div_iff₀ hden_pos]
  have hmul_iff : (1 - θ) * (u * (1 - (1 - u ^ (-2 : ℤ)) * θ)) < 1 - θ ↔
      u * (1 - (1 - u ^ (-2 : ℤ)) * θ) < 1 :=
    ⟨fun h ↦ lt_of_mul_lt_mul_left (by simpa only [mul_one] using h) h1θ.le,
     fun h ↦ mul_lt_of_lt_one_right h1θ h⟩
  rw [hmul_iff]
  have hid : (1 - u * (1 - (1 - u ^ (-2 : ℤ)) * θ)) * u = (u - 1) * ((u + 1) * θ - u) := by
    rw [zpow_neg, zpow_two]; field_simp [hu_pos.ne']; ring
  constructor
  · intro h
    have hpos : 0 < (u - 1) * ((u + 1) * θ - u) := by
      rw [← hid]; exact mul_pos (sub_pos.mpr h) hu_pos
    have h2 := pos_of_mul_pos_right hpos (sub_nonneg.mpr hu.le)
    rw [div_lt_iff₀ (by linarith)]; linarith
  · intro h
    rw [div_lt_iff₀ (by linarith)] at h
    have hpos : 0 < (1 - u * (1 - (1 - u ^ (-2 : ℤ)) * θ)) * u := by
      rw [hid]; exact mul_pos (sub_pos.mpr hu) (by linarith)
    linarith [pos_of_mul_pos_left hpos hu_pos.le]

end ModerateNoiseAsymptotics

/-! ### 3. Full-corruption attainment (`nonsmooth.tex:1196-1201`) -/

section FullCorruption

/-- **Full-Corruption Attainment (`nonsmooth.tex:1196-1201`)**: when `σ = √N` (`γ = L √N`),
on `ℝ` with `f x = L * |x|` and `x₀ = R` (`0 ≤ R`, `0 ≤ L`), every first-order algorithm
satisfying the cone condition makes zero progress (`x_{N+1} = R`), attaining suboptimality
`f(x_{N+1}) - minVal f = R * L = (R * L / √(N + 1)) * uSBound N (√N)` under budget-feasible
maximal corruption `e_k = -g_k` (`g̃_k = 0`). -/
theorem exists_full_corruption_attainment {N : ℕ} {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    {alg : FirstOrderAlg ℝ N} (halg : alg.IsConeCondition) :
    let f : ℝ → ℝ := fun x ↦ L * |x|
    ∃ (x g : Fin (N + 2) → ℝ) (e : Fin N → ℝ),
      f ∈ problemClass R L R ∧
        IsFirstOrderAlgTraj f alg R x g e ∧
        (∀ k : Fin N, g k.castSucc.castSucc + e k = 0) ∧
        (∑ j : Fin N, ‖e j‖ ^ 2 ≤ (L * Real.sqrt N) ^ 2) ∧
        f (x (Fin.last (N + 1))) - minVal f = R * L ∧
        (R * L / Real.sqrt (N + 1)) * uSBound N (Real.sqrt N) = R * L := by
  dsimp only
  let f : ℝ → ℝ := fun x ↦ L * |x|
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [f, smul_eq_mul]
    have habs : |a * x + b * y| ≤ a * |x| + b * |y| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith [mul_le_mul_of_nonneg_left habs hL]
  let gMap : ℝ → ℝ := fun z ↦ if 0 ≤ z then L else -L
  have hgMap_sub : ∀ z : ℝ, gMap z ∈ Optimization.hilbertSubdiff f z := fun z ↦ by
    rw [Optimization.mem_hilbertSubdiff_iff]; intro y
    dsimp [gMap, f]
    simp only [conj_trivial]
    split_ifs with hz
    · rw [abs_of_nonneg hz]; nlinarith [le_abs_self y]
    · rw [abs_of_neg (not_le.mp hz)]; nlinarith [neg_le_abs y]
  have hlip : LipschitzWith ⟨L, hL⟩ f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    dsimp [f]; rw [← mul_sub, abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) hL
  have hmin : IsMinOn f Set.univ (0 : ℝ) := fun y _ ↦ by
    dsimp [f]; simp [mul_nonneg hL (abs_nonneg y)]
  have hf_mem : f ∈ problemClass R L R :=
    ⟨hconv, fun z _ ↦ ⟨gMap z, hgMap_sub z⟩,
      Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith hlip,
      0, hmin, by simp [Real.norm_eq_abs, abs_of_nonneg hR]⟩
  let g : Fin (N + 2) → ℝ := fun _ ↦ L
  let e : Fin N → ℝ := fun _ ↦ -L
  let x : Fin (N + 2) → ℝ := alg.iterates R 0
  have hx_eq : ∀ i : Fin (N + 2), x i = R := fun i ↦ by
    have hcone := (FirstOrderAlg.isConeCondition_iff.mp halg) R 0
    refine Fin.lastCases ?_ (fun m ↦ Fin.cases ?_ (fun k ↦ ?_) m) i
    · have hmem := hcone.2
      have hbot : Submodule.span ℝ≥0 (Set.range (0 : Fin N → ℝ)) ≤ (⊥ : Submodule ℝ≥0 ℝ) :=
        Submodule.span_le.mpr (by rintro _ ⟨_, rfl⟩; simp)
      have hzero : R - alg.iterates R 0 (Fin.last (N + 1)) = 0 :=
        (Submodule.mem_bot ℝ≥0).mp (hbot hmem)
      exact (sub_eq_zero.mp hzero).symm
    · change alg.iterates R 0 0 = R; simp
    · change alg.iterates R 0 k.castSucc.succ = R
      have hmem := hcone.1 k
      have hbot : Submodule.span ℝ≥0
          (Set.range fun j : Fin (k.val + 1) ↦ (0 : Fin N → ℝ) ⟨j.val, by omega⟩) ≤
          (⊥ : Submodule ℝ≥0 ℝ) :=
        Submodule.span_le.mpr (by rintro _ ⟨_, rfl⟩; simp)
      have hzero : R - alg.iterates R 0 k.castSucc.succ = 0 :=
        (Submodule.mem_bot ℝ≥0).mp (hbot hmem)
      exact (sub_eq_zero.mp hzero).symm
  have htraj : IsFirstOrderAlgTraj f alg R x g e := by
    refine ⟨?_, fun i ↦ ?_⟩
    · have hg_zero : (fun j : Fin N ↦ g j.castSucc.castSucc + e j) = 0 := by
        ext j; simp [g, e]
      rw [hg_zero]
    · rw [hx_eq i]
      simpa [g, gMap, hR] using hgMap_sub R
  have hbud : ∑ j : Fin N, ‖e j‖ ^ 2 ≤ (L * Real.sqrt N) ^ 2 := by
    simp only [e, norm_neg, Real.norm_eq_abs, abs_of_nonneg hL, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring_nf; rfl
  have hgap : f (x (Fin.last (N + 1))) - minVal f = R * L := by
    rw [hx_eq, minVal_eq_of_isMinOn hmin]
    simp [f, abs_of_nonneg hR, mul_comm]
  have hmatch : (R * L / Real.sqrt (N + 1)) * uSBound N (Real.sqrt N) = R * L := by
    rw [uSBound_sqrt_nat_eq]
    have hsM : (Real.sqrt (N + 1 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsM]
  exact ⟨x, g, e, hf_mem, htraj, fun k ↦ by simp [g, e], hbud, hgap, hmatch⟩

end FullCorruption

/-! ### 4. Joint intended-domain non-vacuity witness -/

section NonVacuity

/-- **Joint Intended-Domain Non-Vacuity**: on `E = EuclideanSpace ℝ (Fin 6)` with `N = 5`,
`R = 1`, `L = 1`, `γ = 1`, `x₀ = EuclideanSpace.single 0 1`, and convex nonsmooth objective
`f x = ‖x‖`:
1. `f ∈ problemClass 1 1 x₀`,
2. `¬ DifferentiableAt ℝ f 0`,
3. both `admissibleClass (alphaL 1 1 1 5)` and `admissibleClass (alphaAnalytic 1 1 5 1)` are
   nonempty,
4. every `s ∈ admissibleClass (alphaL 1 1 1 5)` admits a nonzero-error adversarial trajectory
   within budget `1` satisfying the `uLBound 5 1` rate, and
5. the dimension lower bound `(5 + 1) ≤ Module.rank ℝ E` and `squeeze_bounds` hold at `N = 5`,
   `σ = 1` with strictly positive squeeze factor `0 < 1 - (5/2) log 6 / 5`. -/
theorem joint_intended_domain_nonvacuity :
    let E := EuclideanSpace ℝ (Fin 6)
    let f : E → ℝ := fun x ↦ ‖x‖
    let x₀ : E := EuclideanSpace.single 0 1
    f ∈ problemClass 1 1 x₀ ∧
      ¬ DifferentiableAt ℝ f 0 ∧
      (admissibleClass (alphaL 1 1 1 5)).Nonempty ∧
      (admissibleClass (alphaAnalytic 1 1 5 1)).Nonempty ∧
      (∀ s ∈ admissibleClass (alphaL 1 1 1 5),
        ∃ (x g : Fin 7 → E) (e : Fin 5 → E),
          IsAdversarialSubgradTraj f s x₀ x g e ∧ (∃ j : Fin 5, e j ≠ 0) ∧
            (∑ j : Fin 5, ‖e j‖ ^ 2 ≤ (1 : ℝ) ^ 2) ∧
            f (x (Fin.last 6)) - minVal f ≤ (1 * 1 / Real.sqrt 6) * uLBound 5 1) ∧
      ((5 + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ E ∧
      (0 : ℝ) < 1 - (5 / 2 : ℝ) * (Real.log 6 / 5) ∧
      (1 - (5 / 2 : ℝ) * (Real.log 6 / 5)) * uImplicit 1 ≤ ellBound 5 1 ∧
      ellBound 5 1 ≤ uSBound 5 1 ∧
      uSBound 5 1 ≤ uLBound 5 1 ∧
      uLBound 5 1 ≤ uImplicit 1 := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 6)
  set f : E → ℝ := fun x ↦ ‖x‖
  set x₀ : E := EuclideanSpace.single 0 1
  have hx₀_norm : ‖x₀‖ = 1 :=
    (PiLp.norm_single 2 (fun _ : Fin 6 ↦ ℝ) 0 (1 : ℝ)).trans norm_one
  have hf_sub : Optimization.IsSubdifferentiableOn Set.univ f := fun x _ ↦ by
    by_cases hx : x = 0
    · exact ⟨0, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ by simp [f, hx]⟩
    · refine ⟨‖x‖⁻¹ • x, Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have h1 : ⟪‖x‖⁻¹ • x, y - x⟫_ℝ = ‖x‖⁻¹ * (⟪x, y⟫_ℝ - ‖x‖ ^ 2) := by
        rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
      have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      have h2 : ‖x‖ + ‖x‖⁻¹ * (⟪x, y⟫_ℝ - ‖x‖ ^ 2) = ‖x‖⁻¹ * ⟪x, y⟫_ℝ := by
        field_simp [hxn.ne']; ring
      have h3 : ‖x‖⁻¹ * ⟪x, y⟫_ℝ ≤ ‖x‖⁻¹ * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hxn.le)
      have h4 : ‖x‖⁻¹ * (‖x‖ * ‖y‖) = ‖y‖ := by field_simp [hxn.ne']
      dsimp [f]; linarith
  have hf_lip : LipschitzWith 1 f :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [f, Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  have hf_mem : f ∈ problemClass 1 1 x₀ :=
    ⟨convexOn_norm convex_univ, hf_sub,
      Optimization.hasBoundedSubgradOn_univ_of_lipschitzWith hf_lip,
      0, fun y _ ↦ by simp [f], by simp [hx₀_norm]⟩
  have hf_ndiff : ¬ DifferentiableAt ℝ f 0 := by
    intro hdiff
    have hsmul : DifferentiableAt ℝ (fun t : ℝ ↦ t • x₀) 0 :=
      (differentiableAt_id (𝕜 := ℝ) (x := (0 : ℝ))).smul_const x₀
    have hdiff0 : DifferentiableAt ℝ f ((0 : ℝ) • x₀) := by simpa using hdiff
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ f (t • x₀)) 0 := hdiff0.comp 0 hsmul
    have heq : (fun t : ℝ ↦ f (t • x₀)) = abs := by ext t; simp [f, norm_smul, hx₀_norm]
    rw [heq] at hcomp
    have hd1 : HasDerivWithinAt abs 1 (Set.Ici (0 : ℝ)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.congr (fun _ ht ↦ abs_of_nonneg ht) (by simp)
    have hd2 : HasDerivWithinAt abs (-1) (Set.Iic (0 : ℝ)) 0 :=
      (hasDerivAt_id' (0 : ℝ)).neg.hasDerivWithinAt.congr (fun _ ht ↦ abs_of_nonpos ht) (by simp)
    have h1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd1
      hcomp.hasDerivAt.hasDerivWithinAt
    have h2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd2
      hcomp.hasDerivAt.hasDerivWithinAt
    linarith
  have hadm_L : (admissibleClass (alphaL 1 1 1 5)).Nonempty :=
    nonempty_admissibleClass_iff.mpr fun k ↦ alphaL_nonneg zero_le_one zero_lt_one k
  have hadm_A : (admissibleClass (alphaAnalytic 1 1 5 1)).Nonempty := by
    refine nonempty_admissibleClass_iff.mpr fun k ↦ ?_
    rw [alphaAnalytic_eq_alphaAsymp_mul_xiFactor]
    exact mul_nonneg (alphaAsymp_pos zero_lt_one zero_lt_one 1 k).le
      (zero_le_one.trans (one_le_xiFactor 5 1))
  have htraj_prop : ∀ s ∈ admissibleClass (alphaL 1 1 1 5),
      ∃ (x g : Fin 7 → E) (e : Fin 5 → E),
        IsAdversarialSubgradTraj f s x₀ x g e ∧ (∃ j : Fin 5, e j ≠ 0) ∧
          (∑ j : Fin 5, ‖e j‖ ^ 2 ≤ (1 : ℝ) ^ 2) ∧
          f (x (Fin.last 6)) - minVal f ≤ (1 * 1 / Real.sqrt 6) * uLBound 5 1 := by
    intro s hs
    let e : Fin 5 → E := fun j ↦ if j = 0 then x₀ else 0
    have he0 : e 0 ≠ 0 := fun h0 ↦ by
      have hx0 : x₀ = 0 := by simpa [e] using h0
      rw [hx0, norm_zero] at hx₀_norm; linarith
    have hbud : ∑ j : Fin 5, ‖e j‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      have hsum : ∑ j : Fin 5, ‖e j‖ ^ 2 = ‖x₀‖ ^ 2 := by
        rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [e, hb]) (by simp)]
        simp [e]
      rw [hsum, hx₀_norm]
    obtain ⟨x, g, htraj⟩ := exists_adversarialSubgradTraj hf_sub s x₀ e
    have hrate := suboptimality_le_uLBound zero_lt_one zero_lt_one hs hf_mem htraj hbud
    change f (x (Fin.last 6)) - minVal f ≤
        (1 * 1 / Real.sqrt ((5 : ℝ) + 1)) * uLBound 5 (1 / 1) at hrate
    rw [show (5 : ℝ) + 1 = 6 by norm_num, div_one] at hrate
    exact ⟨x, g, e, htraj, ⟨0, he0⟩, hbud, hrate⟩
  have hrank : ((5 + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank ℝ E, finrank_euclideanSpace_fin]
  have hexp2 : (6 : ℝ) < Real.exp 2 := by
    have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h1
    rw [show Nat.factorial 3 = 6 by decide] at h1; norm_num at h1; linarith
  have hlog6 : Real.log 6 < 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp2
  have hsq := squeeze_bounds (N := 5) (by norm_num) zero_le_one
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  rw [show ((5 : ℕ) : ℝ) + 1 = 6 by norm_num, Nat.cast_ofNat] at hsq
  exact ⟨hf_mem, hf_ndiff, hadm_L, hadm_A, htraj_prop, hrank, by linarith,
    hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2⟩

end NonVacuity

end Papers.arxiv_2510_03072
