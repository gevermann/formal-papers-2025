module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Elena Schmitz, Jens Zentgraf, Sven
   Rahmann, "Blocked Bloom Filters with Choices", arXiv:2501.18977,
   https://arxiv.org/abs/2501.18977, DOI: https://doi.org/10.4230/LIPIcs.SEA.2025.25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2501_18977.Defs

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.IID.Birthday
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blocked Bloom Filters with Choices: Analytical & Probabilistic FPR Analysis

Formalization of the probabilistic and analytical results in *Blocked Bloom Filters with Choices*
(`arXiv:2501.18977`, Sections 1, 2.1, 2.2, 3.1, 4.1, 4.2, and Appendix C):

## Main results

* `bloomRandomQueryFPR`, `bloomBitUnsetProb`, `bloomBitUnsetProb_le_exp`, `bloomOptimalSize_iff`,
  `bloomOverhead_approx`: standard Bloom query FPR `p₁^k`, unset-bit probability
  `p₀ = (1 - 1/m)^(nk) ≤ e^(-nk/m)`, optimal size `m = nk / ln 2`, and overhead factor
  `1.442 < 1 / ln 2 < 1.443` (Section 2.1, `eq:bloom:p0`, `main.tex:115,199-208`).
* `overloadFPR_from_optimal_size`, `overloadFPR_one`, `overloadFPR_strictMono`,
  `overloadFPR_contDiff`, `overloadFPR_ten_percent_example`: overloading FPR formula
  `ε(γ, k) = (1 - 2^(-γ))^k`, smoothness, monotonicity, and the 10% overload example
  `1.912 · 2^(-10)` at `γ = 1.1, k = 10` (Section 2.1, `eq:bloom:eps`, `main.tex:215-223`).
* `overload_relative_size_eq`, `overload_relative_size_ne_one_div_one_add`: exact relative size
  `ρ = 1 / γ` for overloading factor `γ > 1` vs. `1 / (1 + γ)` (Section 4.1, `main.tex:466`).
* `blockedBloomRandomQueryFPR`, `blockedBloom_jensen_bitLoad`,
  `blockedBloom_jensen_bitLoad_strict`, `overloadFPR_convexOn_Ioc`,
  `overloadFPR_concave_counterexample_k1`, `overloadFPR_concave_counterexample_k2`: exact Blocked
  Bloom FPR average, unconditional Jensen inequality for block bit-loads (strict whenever loads
  are heterogeneous and `k ≥ 2`), and exact convexity threshold `γ ≤ log₂ k` for Eq. (2)
  (Section 2.2, `main.tex:237-239`).
* `bitCollision_increases_fpr`, `bitCollision_neg_exponent_discrepancy`,
  `randomBitSet_collision_prob`, `birthday_512_10_approx`: bit-collision FPR penalty and exact
  birthday-paradox collision probability `1 - B.descFactorial k / B^k` (`~8.46%` at `B = 512`,
  `k = 10`; Section 2.2 `main.tex:242`, Figure 3B `main.tex:302-303`).
* `multiChoiceFPR_two`, `multiChoiceFPR_le_mul`, `multiChoiceFPR_ge_sub_sq`,
  `blowChocConditionalFPR`, `maxAllowedLoad_iff`, `exactMaxAllowedLoad_iff`,
  `maxAllowedLoad_strictAnti_c`, `maxAllowedLoad_strictMono_k`, `maxAllowedLoad_tendsto_half`,
  `maxAllowedLoad_paper_examples`: multi-choice FPR `1 - (1 - ε)^c`, maximum allowed block load
  bounds (Figure 3A `main.tex:301,308-310`; Appendix C `main.tex:701-703`).
* `expected_examinedBits_iid`, `expected_examinedBits_half`,
  `expected_examinedBits_unsuccessful_half`: exact expected bit examinations in short-circuit
  lookups at load `1/2` (`2 - 2^(1 - k) < 2`, approaching `2`; Section 4.2, `main.tex:520-522`).
-/

public section

namespace Papers.arxiv_2501_18977

open Cslib.Probability.PMF
open Filter
open scoped Topology

/-! ### Standard Bloom filter FPR & Eq. (1) (`eq:bloom:p0`, `main.tex:115,199-208`) -/

/-- Exact false-positive probability of a standard Bloom filter at load `p₁ = bloomLoad st`
(Section 2.1, `main.tex:199`): under `k` i.i.d. uniform bit hashes in `[m]`, the probability that
all `k` queried bits are set equals `(bloomLoad st)^k`. -/
theorem bloomRandomQueryFPR {m : ℕ} [NeZero m] (st : BloomState m) (k : ℕ) :
    ((iid (uniformOfFintype (Fin m)) k).toOuterMeasure
        {f : Fin k → Fin m | ∀ i : Fin k, f i ∈ st.bits}).toReal =
      (bloomLoad st) ^ k := by
  have hm : 0 < m := NeZero.pos m
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [iid_uniformOfFintype, toOuterMeasure_apply_toReal]
  have hconst :
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m => ∀ i : Fin k, f i ∈ st.bits),
          ((uniformOfFintype (Fin k → Fin m)) f).toReal =
        ((Finset.univ.filter (fun f : Fin k → Fin m => ∀ i : Fin k, f i ∈ st.bits)).card : ℝ) *
          ((m : ℝ) ^ k)⁻¹ := by
    have hcongr :
        ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m => ∀ i : Fin k, f i ∈ st.bits),
            ((uniformOfFintype (Fin k → Fin m)) f).toReal =
          ∑ _f ∈ Finset.univ.filter (fun f : Fin k → Fin m => ∀ i : Fin k, f i ∈ st.bits),
            ((m : ℝ) ^ k)⁻¹ := by
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_inv,
        Nat.cast_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      (Finset.univ.filter (fun f : Fin k → Fin m => ∀ i : Fin k, f i ∈ st.bits)).card =
        st.bits.card ^ k := by
    let e : (Fin k → st.bits) ≃ {f : Fin k → Fin m // ∀ i : Fin k, f i ∈ st.bits} :=
      { toFun := fun g => ⟨fun i => (g i).1, fun i => (g i).2⟩
        invFun := fun f i => ⟨f.1 i, f.2 i⟩
        left_inv := fun g => rfl
        right_inv := fun f => rfl }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin]
  have hsum_eq :
      (∑ a : Fin k → Fin m,
          if a ∈ ({f : Fin k → Fin m | ∀ i : Fin k, f i ∈ st.bits} : Set (Fin k → Fin m)) then
            ((uniformOfFintype (Fin k → Fin m)) a).toReal
          else 0) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m => ∀ i : Fin k, f i ∈ st.bits),
          ((uniformOfFintype (Fin k → Fin m)) f).toReal := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Set.mem_ofPred_eq]
  refine Eq.trans
    (b := ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin m => ∀ i : Fin k, f i ∈ st.bits),
      ((uniformOfFintype (Fin k → Fin m)) f).toReal) ?_ ?_
  · rw [← hsum_eq]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> rfl
  · rw [hconst, hcard, bloomLoad_eq, div_pow, div_eq_mul_inv, Nat.cast_pow]

/-- Exact probability that a fixed bit `b ∈ [m]` remains unset (`0`) after `n * k` independent
uniform bit-set operations (Section 2.1, `eq:bloom:p0`, `main.tex:205-206`):
`p₀ = (1 - 1 / m)^(n * k)`. -/
theorem bloomBitUnsetProb {m : ℕ} [NeZero m] (b : Fin m) (n k : ℕ) :
    ((iid (uniformOfFintype (Fin m)) (n * k)).toOuterMeasure
        {f : Fin (n * k) → Fin m | ∀ i : Fin (n * k), f i ≠ b}).toReal =
      (1 - 1 / (m : ℝ)) ^ (n * k) := by
  have hm : 0 < m := NeZero.pos m
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let st : BloomState m := ⟨Finset.univ.erase b⟩
  have hevent :
      ({f : Fin (n * k) → Fin m | ∀ i : Fin (n * k), f i ≠ b} : Set (Fin (n * k) → Fin m)) =
        {f : Fin (n * k) → Fin m | ∀ i : Fin (n * k), f i ∈ st.bits} := by
    ext f
    simp [st]
  rw [hevent, bloomRandomQueryFPR st (n * k), bloomLoad_eq]
  have hcard : (st.bits.card : ℝ) = (m : ℝ) - 1 := by
    simp only [st, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
      Fintype.card_fin]
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hcard]
  congr 1
  field_simp [hmR]

/-- Exponential upper bound for Eq. (1) (`eq:bloom:p0`, `main.tex:206`):
`(1 - 1 / m)^(n * k) ≤ exp (- (n * k) / m)` for all `m ≥ 1`. -/
theorem bloomBitUnsetProb_le_exp {m : ℕ} (hm : 0 < m) (n k : ℕ) :
    (1 - 1 / (m : ℝ)) ^ (n * k) ≤ Real.exp (-((n : ℝ) * (k : ℝ) / (m : ℝ))) := by
  have hm1 : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hm)]
    exact_mod_cast hm
  have hc : ((n : ℝ) * (k : ℝ) / (m : ℝ)) ≤ ((n * k : ℕ) : ℝ) * (1 / (m : ℝ)) := by
    rw [Nat.cast_mul]
    ring_nf
    exact le_rfl
  exact Real.one_sub_pow_le_exp hm1 hc

/-- Solving `exp (-(n * k / m)) = 1 / 2` for `m` yields the optimal Bloom filter size
`m = n * k / ln 2` (Section 2.1, `main.tex:208`). -/
theorem bloomOptimalSize_iff {n k m : ℝ} (hn : 0 < n) (hk : 0 < k) (hm : 0 < m) :
    Real.exp (-(n * k / m)) = 1 / 2 ↔ m = n * k / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_exp, one_div, Real.log_inv] at hlog
    have hpos : n * k / m = Real.log 2 := by linarith
    field_simp [hm.ne', hlog2.ne'] at hpos ⊢
    linarith
  · intro hm_eq
    rw [hm_eq]
    have hnk : n * k ≠ 0 := (mul_pos hn hk).ne'
    have hfrac : -(n * k / (n * k / Real.log 2)) = -Real.log 2 := by
      field_simp [hnk, hlog2.ne']
    rw [hfrac, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

/-- Standard Bloom filter space overhead constant `C = 1 / ln 2 ≈ 1.443`
(Section 1, `main.tex:115`; Section 2.1, `main.tex:208`). -/
theorem bloomOverhead_approx :
    (1.442 : ℝ) < 1 / Real.log 2 ∧ 1 / Real.log 2 < (1.443 : ℝ) := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hpos : 0 < Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_lt_iff₀ hpos]
    linarith

/-! ### Overloading formula Eq. (2) (`eq:bloom:eps`, `main.tex:215-223,466`) -/

/-- Derivation of Eq. (2) (`eq:bloom:eps`, `main.tex:217-219`): inserting `γ * n` keys into a
Bloom filter sized at `m = n * k / ln 2` yields analytical FPR `(1 - 2^(-γ))^k`. -/
theorem overloadFPR_from_optimal_size {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (γ : ℝ) :
    (1 - Real.exp (-((γ * (n : ℝ)) * (k : ℝ) / ((n : ℝ) * (k : ℝ) / Real.log 2)))) ^ k =
      overloadFPR γ k := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [overloadFPR_eq]
  congr 2
  have hexp :
      -((γ * (n : ℝ)) * (k : ℝ) / ((n : ℝ) * (k : ℝ) / Real.log 2)) = Real.log 2 * (-γ) := by
    field_simp [hn', hk', hlog2]
  rw [hexp, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- At exact design capacity (`γ = 1`), Eq. (2) evaluates to the target FPR `2^(-k)`. -/
theorem overloadFPR_one (k : ℕ) : overloadFPR 1 k = (2 : ℝ)⁻¹ ^ k := by
  rw [overloadFPR_eq, Real.rpow_neg_one]
  norm_num

/-- For `k ≥ 1`, `γ ↦ overloadFPR γ k` is strictly increasing on `(0, ∞)`. -/
theorem overloadFPR_strictMono {k : ℕ} (hk : 0 < k) :
    StrictMonoOn (fun γ : ℝ => overloadFPR γ k) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ _ hlt
  dsimp only
  rw [overloadFPR_eq, overloadFPR_eq]
  have hγ₁0 : 0 < γ₁ := hγ₁
  have h1 : (2 : ℝ) ^ (-γ₂) < (2 : ℝ) ^ (-γ₁) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hlt1 : (2 : ℝ) ^ (-γ₁) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -γ₁ < 0)
  exact pow_lt_pow_left₀ (by linarith) (by linarith) hk.ne'

/-- An underfull Bloom filter (`0 < γ < 1`) achieves strictly lower FPR than `2^(-k)`
(`main.tex:223`). -/
theorem overloadFPR_lt_target_of_lt_one {k : ℕ} (hk : 0 < k) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    overloadFPR γ k < (2 : ℝ)⁻¹ ^ k := by
  rw [← overloadFPR_one k]
  exact overloadFPR_strictMono hk hγ0 zero_lt_one hγ1

/-- An overloaded Bloom filter (`γ > 1`) incurs strictly higher FPR than `2^(-k)`
(`main.tex:216`). -/
theorem overloadFPR_gt_target_of_gt_one {k : ℕ} (hk : 0 < k) {γ : ℝ} (hγ1 : 1 < γ) :
    (2 : ℝ)⁻¹ ^ k < overloadFPR γ k := by
  rw [← overloadFPR_one k]
  exact overloadFPR_strictMono hk zero_lt_one (show (0 : ℝ) < γ by linarith) hγ1

/-- Smooth (`C^∞`) dependence of `overloadFPR γ k` on the overloading factor `γ`
(`main.tex:221,466`). -/
theorem overloadFPR_contDiff (k : ℕ) : ContDiff ℝ ⊤ (fun γ : ℝ => overloadFPR γ k) := by
  have hfun : (fun γ : ℝ => overloadFPR γ k) = fun γ => (1 - Real.exp (-γ * Real.log 2)) ^ k := by
    funext γ
    rw [overloadFPR_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [hfun]
  have hlin : ContDiff ℝ ⊤ (fun γ : ℝ => -γ * Real.log 2) :=
    contDiff_id.neg.mul contDiff_const
  exact (contDiff_const.sub (Real.contDiff_exp.comp hlin)).pow k

/-- Concrete 10% overload example (Section 2.1, `main.tex:222`): at `γ = 1.1` and `k = 10`,
`ε(1.1, 10) ≈ 1.912 · 2^(-10)`. -/
theorem overloadFPR_ten_percent_example :
    (1.911 : ℝ) * (2 : ℝ)⁻¹ ^ 10 < overloadFPR (11 / 10) 10 ∧
      overloadFPR (11 / 10) 10 < (1.913 : ℝ) * (2 : ℝ)⁻¹ ^ 10 := by
  have h2pow : ((2 : ℝ) ^ (11 / 10 : ℝ)) ^ (10 : ℕ) = (2 : ℝ) ^ (11 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlo2 : (2.1435 : ℝ) < (2 : ℝ) ^ (11 / 10 : ℝ) := by
    by_contra h
    push Not at h
    have hpow : ((2 : ℝ) ^ (11 / 10 : ℝ)) ^ (10 : ℕ) ≤ (2.1435 : ℝ) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h 10
    rw [h2pow] at hpow
    norm_num at hpow
  have hhi2 : (2 : ℝ) ^ (11 / 10 : ℝ) < (2.1436 : ℝ) := by
    by_contra h
    push Not at h
    have hpow : (2.1436 : ℝ) ^ (10 : ℕ) ≤ ((2 : ℝ) ^ (11 / 10 : ℝ)) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h 10
    rw [h2pow] at hpow
    norm_num at hpow
  have hneg_eq : (2 : ℝ) ^ (-(11 / 10 : ℝ)) = ((2 : ℝ) ^ (11 / 10 : ℝ))⁻¹ :=
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (11 / 10)
  have hinv_lo : ((2.1436 : ℝ))⁻¹ < (2 : ℝ) ^ (-(11 / 10 : ℝ)) := by
    rw [hneg_eq]
    exact inv_strictAnti₀ (by positivity) hhi2
  have hinv_hi : (2 : ℝ) ^ (-(11 / 10 : ℝ)) < ((2.1435 : ℝ))⁻¹ := by
    rw [hneg_eq]
    exact inv_strictAnti₀ (by norm_num) hlo2
  rw [overloadFPR_eq]
  constructor
  · have hstep : (1 - ((2.1435 : ℝ))⁻¹) ^ 10 < (1 - (2 : ℝ) ^ (-(11 / 10 : ℝ))) ^ 10 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have hnum : (1.911 : ℝ) * (2 : ℝ)⁻¹ ^ 10 < (1 - ((2.1435 : ℝ))⁻¹) ^ 10 := by norm_num
    linarith
  · have hstep : (1 - (2 : ℝ) ^ (-(11 / 10 : ℝ))) ^ 10 < (1 - ((2.1436 : ℝ))⁻¹) ^ 10 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    have hnum : (1 - ((2.1436 : ℝ))⁻¹) ^ 10 < (1.913 : ℝ) * (2 : ℝ)⁻¹ ^ 10 := by norm_num
    linarith

/-- Relative size factor of an overloaded filter (Section 4.1, `main.tex:466`): sizing a filter
for `n` keys (`m = n k / ln 2`) while storing `γ n` keys (`m' = (γ n) k / ln 2`) corresponds to
relative size `ρ = m / m' = 1 / γ`. -/
theorem overload_relative_size_eq {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {γ : ℝ} (hγ : 0 < γ) :
    ((n : ℝ) * (k : ℝ) / Real.log 2) / ((γ * (n : ℝ)) * (k : ℝ) / Real.log 2) = 1 / γ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hn', hk', hlog2, hγ.ne']

/-- Statement discrepancy witness for `main.tex:466`: for any overloading factor `γ > 0`,
`1 / (1 + γ)` is strictly smaller than the true relative size `1 / γ` (matching overloading by a
*fraction* `γ`, i.e., `(1 + γ) n` keys, rather than a *factor* `γ > 1`). In particular, at the
paper's `10%` overload factor `γ = 1.1` (`main.tex:222`), `1 / (1 + 1.1) ≠ 1 / 1.1`. -/
theorem overload_relative_size_ne_one_div_one_add :
    (∀ γ : ℝ, 0 < γ → 1 / (1 + γ) < 1 / γ) ∧
      (1 : ℝ) / (1 + 11 / 10) ≠ 1 / (11 / 10) := by
  refine ⟨fun γ hγ => ?_, by norm_num⟩
  rw [one_div_lt_one_div (by linarith) hγ]
  linarith

/-! ### Blocked Bloom heterogeneous load & Jensen's inequality (Section 2.2, `main.tex:237-239`) -/

/-- Exact false-positive probability of a Blocked Bloom filter under a uniform block hash and `k`
i.i.d. uniform bit hashes in `[B]`: the arithmetic mean of the local block FPRs `(blockLoad st b)^k`
(Section 2.2, `main.tex:237-239`). -/
theorem blockedBloomRandomQueryFPR {M B : ℕ} [NeZero M] [NeZero B] (st : BlowChocState M B)
    (k : ℕ) :
    (((uniformOfFintype (Fin M)).bind fun b =>
        (iid (uniformOfFintype (Fin B)) k).map fun f => (b, f)).toOuterMeasure
        {p : Fin M × (Fin k → Fin B) | ∀ i : Fin k, p.2 i ∈ st.blocks p.1}).toReal =
      (1 / (M : ℝ)) * ∑ b : Fin M, (blockLoad st b) ^ k := by
  have hM : 0 < M := NeZero.pos M
  have hB : 0 < B := NeZero.pos B
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  rw [iid_uniformOfFintype, uniformOfFintype_bind_map, toOuterMeasure_apply_toReal]
  have hmap_id : (fun p : Fin M × (Fin k → Fin B) => (p.1, p.2)) = id := rfl
  rw [hmap_id, PMF.map_id]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ b : Fin M,
      ∑ f : Fin k → Fin B,
          (if (b, f) ∈ ({p : Fin M × (Fin k → Fin B) | ∀ i : Fin k, p.2 i ∈ st.blocks p.1} :
              Set (Fin M × (Fin k → Fin B))) then
            ((uniformOfFintype (Fin M × (Fin k → Fin B))) (b, f)).toReal
          else 0) =
        (1 / (M : ℝ)) * (blockLoad st b) ^ k := by
    intro b
    have hbloom := bloomRandomQueryFPR (⟨st.blocks b⟩ : BloomState B) k
    rw [iid_uniformOfFintype, toOuterMeasure_apply_toReal] at hbloom
    simp only [Set.mem_ofPred_eq] at hbloom
    have hfactor : ∀ f : Fin k → Fin B,
        ((uniformOfFintype (Fin M × (Fin k → Fin B))) (b, f)).toReal =
          (1 / (M : ℝ)) * ((uniformOfFintype (Fin k → Fin B)) f).toReal := by
      intro f
      simp only [uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
        Nat.cast_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast, one_div]
      rw [mul_inv]
    have hcongr :
        ∑ f : Fin k → Fin B,
            (if (b, f) ∈ ({p : Fin M × (Fin k → Fin B) | ∀ i : Fin k, p.2 i ∈ st.blocks p.1} :
                Set (Fin M × (Fin k → Fin B))) then
              ((uniformOfFintype (Fin M × (Fin k → Fin B))) (b, f)).toReal
            else 0) =
          (1 / (M : ℝ)) *
            ∑ f : Fin k → Fin B,
              (if ∀ i : Fin k, f i ∈ st.blocks b then
                ((uniformOfFintype (Fin k → Fin B)) f).toReal
              else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [Set.mem_ofPred_eq]
      split_ifs
      · exact hfactor f
      · ring
    have hsum_match :
        ∑ f : Fin k → Fin B,
            (if ∀ i : Fin k, f i ∈ st.blocks b then
              ((uniformOfFintype (Fin k → Fin B)) f).toReal
            else 0) =
          bloomLoad (⟨st.blocks b⟩ : BloomState B) ^ k := by
      rw [← hbloom]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> rfl
    rw [hcongr, hsum_match, bloomLoad_eq, blockLoad_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hinner b]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> rfl

/-- Unconditional Jensen inequality for Blocked Bloom filter block loads (Section 2.2,
`main.tex:237-239`): the average local FPR `(1 / M) ∑ b, (blockLoad st b)^k` is always at least
the homogeneous-load FPR `((1 / M) ∑ b, blockLoad st b)^k`. -/
theorem blockedBloom_jensen_bitLoad {M B : ℕ} (hM : 0 < M) (st : BlowChocState M B) (k : ℕ) :
    ((1 / (M : ℝ)) * ∑ b : Fin M, blockLoad st b) ^ k ≤
      (1 / (M : ℝ)) * ∑ b : Fin M, (blockLoad st b) ^ k := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ k) := convexOn_pow k
  have hw0 : ∀ b ∈ (Finset.univ : Finset (Fin M)), (0 : ℝ) ≤ (M : ℝ)⁻¹ := fun _ _ => by positivity
  have hw1 : ∑ _b ∈ (Finset.univ : Finset (Fin M)), (M : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hMpos.ne']
  have hmem : ∀ b ∈ (Finset.univ : Finset (Fin M)), blockLoad st b ∈ Set.Ici (0 : ℝ) := by
    intro b _
    rw [Set.mem_Ici, blockLoad_eq]
    positivity
  have hj := hconv.map_sum_le hw0 hw1 hmem
  simpa only [smul_eq_mul, ← Finset.mul_sum, one_div] using hj

/-- Strict Jensen penalty for heterogeneous block loads (Section 2.2, `main.tex:237-239`):
whenever `k ≥ 2` and two blocks have distinct loads, the average Blocked Bloom FPR is **strictly**
larger than the homogeneous-load FPR. -/
theorem blockedBloom_jensen_bitLoad_strict {M B : ℕ} (hM : 0 < M) (st : BlowChocState M B)
    {k : ℕ} (hk : 2 ≤ k) (hhet : ∃ b₁ b₂ : Fin M, blockLoad st b₁ ≠ blockLoad st b₂) :
    ((1 / (M : ℝ)) * ∑ b : Fin M, blockLoad st b) ^ k <
      (1 / (M : ℝ)) * ∑ b : Fin M, (blockLoad st b) ^ k := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ k) := strictConvexOn_pow hk
  have hw0 : ∀ b ∈ (Finset.univ : Finset (Fin M)), (0 : ℝ) < (M : ℝ)⁻¹ := fun _ _ => by positivity
  have hw1 : ∑ _b ∈ (Finset.univ : Finset (Fin M)), (M : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hMpos.ne']
  have hmem : ∀ b ∈ (Finset.univ : Finset (Fin M)), blockLoad st b ∈ Set.Ici (0 : ℝ) := by
    intro b _
    rw [Set.mem_Ici, blockLoad_eq]
    positivity
  obtain ⟨b₁, b₂, hne⟩ := hhet
  have hj := hconv.map_sum_lt hw0 hw1 hmem ⟨b₁, Finset.mem_univ _, b₂, Finset.mem_univ _, hne⟩
  simpa only [smul_eq_mul, ← Finset.mul_sum, one_div] using hj

/-- First derivative of `γ ↦ overloadFPR γ k`. -/
theorem hasDerivAt_overloadFPR (k : ℕ) (γ : ℝ) :
    HasDerivAt (fun t : ℝ => overloadFPR t k)
      ((k : ℝ) * Real.log 2 * (2 : ℝ) ^ (-γ) * (1 - (2 : ℝ) ^ (-γ)) ^ (k - 1)) γ := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) γ := (hasDerivAt_id γ).neg
  have hpow2 : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ (-t)) (Real.log 2 * (-1) * (2 : ℝ) ^ (-γ)) γ :=
    HasDerivAt.const_rpow h2 hneg
  have hsub : HasDerivAt (fun t : ℝ => 1 - (2 : ℝ) ^ (-t))
      (0 - Real.log 2 * (-1) * (2 : ℝ) ^ (-γ)) γ :=
    (hasDerivAt_const γ (1 : ℝ)).sub hpow2
  have hcomp := hsub.pow k
  have hfun : (fun t : ℝ => overloadFPR t k) = fun t => (1 - (2 : ℝ) ^ (-t)) ^ k := by
    funext t; exact overloadFPR_eq t k
  rw [hfun]
  convert hcomp using 1
  ring

/-- Second derivative of `γ ↦ overloadFPR γ k` for `k ≥ 2`, showing inflection at `γ = log₂ k`. -/
theorem hasDerivAt_deriv_overloadFPR {k : ℕ} (hk : 2 ≤ k) (γ : ℝ) :
    HasDerivAt
      (fun t : ℝ => (k : ℝ) * Real.log 2 * (2 : ℝ) ^ (-t) * (1 - (2 : ℝ) ^ (-t)) ^ (k - 1))
      ((k : ℝ) * (Real.log 2) ^ 2 * (2 : ℝ) ^ (-γ) * (1 - (2 : ℝ) ^ (-γ)) ^ (k - 2) *
        ((k : ℝ) * (2 : ℝ) ^ (-γ) - 1)) γ := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) γ := (hasDerivAt_id γ).neg
  have hpow2 : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ (-t)) (Real.log 2 * (-1) * (2 : ℝ) ^ (-γ)) γ :=
    HasDerivAt.const_rpow h2 hneg
  have hsub : HasDerivAt (fun t : ℝ => 1 - (2 : ℝ) ^ (-t))
      (0 - Real.log 2 * (-1) * (2 : ℝ) ^ (-γ)) γ :=
    (hasDerivAt_const γ (1 : ℝ)).sub hpow2
  have hpow_sub := hsub.pow (k - 1)
  have hprod := (hpow2.const_mul ((k : ℝ) * Real.log 2)).mul hpow_sub
  have hkm1 : (k - 1 : ℕ) = (k - 2) + 1 := by omega
  have hkm1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hkm2 : k - 1 - 1 = k - 2 := by omega
  have hfun :
      (fun t : ℝ => (k : ℝ) * Real.log 2 * (2 : ℝ) ^ (-t) * (1 - (2 : ℝ) ^ (-t)) ^ (k - 1)) =
        fun t => ((k : ℝ) * Real.log 2 * (2 : ℝ) ^ (-t)) * (1 - (2 : ℝ) ^ (-t)) ^ (k - 1) := rfl
  rw [hfun]
  convert hprod using 1
  simp only [Pi.pow_apply]
  rw [hkm2, hkm1R]
  have hpow_split : (1 - (2 : ℝ) ^ (-γ)) ^ (k - 1) =
      (1 - (2 : ℝ) ^ (-γ)) ^ (k - 2) * (1 - (2 : ℝ) ^ (-γ)) := by
    rw [hkm1, pow_succ]
  rw [hpow_split]
  ring

/-- Sharp convexity region of Eq. (2) (`eq:bloom:eps`, clarifying `main.tex:239`): for `k ≥ 2`,
`γ ↦ overloadFPR γ k` is convex on `(0, log₂ k]` (which contains the operating point `γ = 1` for
all `k ≥ 3`). -/
theorem overloadFPR_convexOn_Ioc {k : ℕ} (hk : 2 ≤ k) :
    ConvexOn ℝ (Set.Ioc 0 (Real.logb 2 (k : ℝ))) (fun γ : ℝ => overloadFPR γ k) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc _ _)
    (overloadFPR_contDiff k).continuous.continuousOn
    (fun γ _ => (hasDerivAt_overloadFPR k γ).hasDerivWithinAt)
    (fun γ _ => (hasDerivAt_deriv_overloadFPR hk γ).hasDerivWithinAt) ?_
  intro γ hγ
  rw [interior_Ioc] at hγ
  have hγ0 : 0 < γ := hγ.1
  have hγ_hi : γ < Real.logb 2 (k : ℝ) := hγ.2
  have hpow_lt1 : (2 : ℝ) ^ (-γ) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith : -γ < 0)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2pow_le : (2 : ℝ) ^ γ ≤ (k : ℝ) := by
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ (Real.logb 2 (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hγ_hi.le
      _ = (k : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hkpos
  have hprod_ge : 1 ≤ (k : ℝ) * (2 : ℝ) ^ (-γ) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
      one_le_div (Real.rpow_pos_of_pos (by norm_num) γ)]
    exact h2pow_le
  have h1sub : 0 ≤ 1 - (2 : ℝ) ^ (-γ) := by linarith
  have hfactor : 0 ≤ (k : ℝ) * (2 : ℝ) ^ (-γ) - 1 := by linarith
  positivity

/-- Counterexample showing Eq. (2) is **not** convex globally on `(0, ∞)` at `k = 1`
(clarifying `main.tex:239`): at `γ₁ = 1, γ₂ = 3`, the midpoint FPR strictly exceeds the average
FPR (`11/16 < 3/4`). -/
theorem overloadFPR_concave_counterexample_k1 :
    (overloadFPR 1 1 + overloadFPR 3 1) / 2 < overloadFPR ((1 + 3) / 2) 1 := by
  rw [overloadFPR_eq, overloadFPR_eq, overloadFPR_eq]
  have h1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have h2 : (2 : ℝ) ^ (-((1 + 3 : ℝ) / 2)) = 1 / 4 := by
    have heq : -((1 + 3 : ℝ) / 2) = -(2 : ℕ) := by norm_num
    rw [heq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  have h3 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
    have heq : -(3 : ℝ) = -(3 : ℕ) := by norm_num
    rw [heq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  rw [h1, h2, h3]
  norm_num

/-- Counterexample showing Eq. (2) reverses Jensen's inequality above the inflection point
`log₂ k` even for `k = 2` (clarifying `main.tex:239`): at `γ₁ = 1, γ₂ = 3` (both `≥ log₂ 2 = 1`),
`(ε(1, 2) + ε(3, 2)) / 2 = 65/128 < 9/16 = ε(2, 2)`. -/
theorem overloadFPR_concave_counterexample_k2 :
    (overloadFPR 1 2 + overloadFPR 3 2) / 2 < overloadFPR ((1 + 3) / 2) 2 := by
  rw [overloadFPR_eq, overloadFPR_eq, overloadFPR_eq]
  have h1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have h2 : (2 : ℝ) ^ (-((1 + 3 : ℝ) / 2)) = 1 / 4 := by
    have heq : -((1 + 3 : ℝ) / 2) = -(2 : ℕ) := by norm_num
    rw [heq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  have h3 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
    have heq : -(3 : ℝ) = -(3 : ℕ) := by norm_num
    rw [heq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  rw [h1, h2, h3]
  norm_num

/-! ### Bit-address collisions & birthday paradox (`main.tex:242,302-303`) -/

/-- Effect of a bit-address collision (`k' < k` distinct queried bits; Section 2.2, `main.tex:242`):
for any nontrivial load `0 < p₁ < 1`, querying `k' < k` bits strictly increases the local FPR from
`p₁^k` to `p₁^k'`. -/
theorem bitCollision_increases_fpr {p₁ : ℝ} (hp0 : 0 < p₁) (hp1 : p₁ < 1) {k' k : ℕ}
    (hlt : k' < k) : p₁ ^ k < p₁ ^ k' :=
  pow_lt_pow_right_of_lt_one₀ hp0 hp1 hlt

/-- Statement discrepancy witness for `main.tex:242`: for `0 < p₁ < 1` and `k' < k`, the negative
powers `p₁^(-k)` written in `main.tex:242` satisfy `1 < p₁^(-k') < p₁^(-k)` (decreasing and
exceeding `1`), confirming that `p₁^k` and `p₁^k'` were intended. -/
theorem bitCollision_neg_exponent_discrepancy {p₁ : ℝ} (hp0 : 0 < p₁) (hp1 : p₁ < 1) {k' k : ℕ}
    (hlt : k' < k) :
    1 < p₁ ^ (-(k : ℤ)) ∧ p₁ ^ (-(k' : ℤ)) < p₁ ^ (-(k : ℤ)) := by
  have hk_pos : 0 < k := by omega
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  have hlt_pow : p₁ ^ k < p₁ ^ k' := pow_lt_pow_right_of_lt_one₀ hp0 hp1 hlt
  have hlt1 : p₁ ^ k < 1 := pow_lt_one₀ hp0.le hp1 hk_pos.ne'
  refine ⟨one_lt_inv₀ (pow_pos hp0 k) |>.mpr hlt1,
    inv_strictAnti₀ (pow_pos hp0 k) hlt_pow⟩

/-- Exact birthday-paradox collision probability for random bit selection (Figure 3B,
`main.tex:302-303`): for `k` i.i.d. uniform bit hashes in `[B]`, the probability that
`|F(x)| < k` equals `1 - B.descFactorial k / B^k` (reusing
`Cslib.Probability.PMF.iid_uniformOfFintype_injective`). -/
theorem randomBitSet_collision_prob {B : ℕ} [NeZero B] (k : ℕ) :
    ((iid (uniformOfFintype (Fin B)) k).toOuterMeasure
        {f : Fin k → Fin B | (Finset.univ.image f).card < k}).toReal =
      1 - (B.descFactorial k : ℝ) / (B : ℝ) ^ k := by
  have hB : 0 < B := NeZero.pos B
  let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  have hset :
      ({f : Fin k → Fin B | (Finset.univ.image f).card < k} : Set (Fin k → Fin B)) =
        ({f : Fin k → Fin B | Function.Injective f} : Set (Fin k → Fin B))ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · intro hlt hinj
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hlt
      exact lt_irrefl k hlt
    · intro hnot
      have hle : (Finset.univ.image f).card ≤ k := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := f)
      refine lt_of_le_of_ne hle fun heq => hnot ?_
      have hinjOn : Set.InjOn f (Finset.univ : Finset (Fin k)) :=
        Finset.injOn_of_card_image_eq (by simpa using heq)
      intro i j hij
      exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
  rw [hset]
  have hc := toOuterMeasure_toReal_add_compl (iid (uniformOfFintype (Fin B)) k)
    {f : Fin k → Fin B | Function.Injective f}
  have hinj := iid_uniformOfFintype_injective (α := Fin B) k
  simp only [Fintype.card_fin] at hinj
  linarith

/-- Numerical verification of Figure 3B (`main.tex:303`): for `B = 512` and `k = 10`, the exact
birthday-paradox collision probability lies in `(0.084, 0.085)` (~8.46%, "almost 10% risk"). -/
theorem birthday_512_10_approx :
    (84 / 1000 : ℝ) < 1 - (Nat.descFactorial 512 10 : ℝ) / (512 : ℝ) ^ 10 ∧
      1 - (Nat.descFactorial 512 10 : ℝ) / (512 : ℝ) ^ 10 < (85 / 1000 : ℝ) := by
  have hdesc : Nat.descFactorial 512 10 = 1133159143892991623228620800 := by decide
  rw [hdesc]
  norm_num

/-! ### Multi-choice FPR & maximum allowed block load (`main.tex:278,301,308-310,701-703`) -/

/-- Exact 2-choice independent FPR identity (Section 3.1, `main.tex:278`):
`1 - (1 - ε)^2 = ε + ε - ε^2`. -/
theorem multiChoiceFPR_two (ε : ℝ) : 1 - (1 - ε) ^ 2 = ε + ε - ε ^ 2 := by ring

/-- Union upper bound for `c` independent choices (`main.tex:278,301`):
`1 - (1 - ε)^c ≤ c * ε` for `0 ≤ ε ≤ 1`. -/
theorem multiChoiceFPR_le_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (c : ℕ) :
    1 - (1 - ε) ^ c ≤ (c : ℝ) * ε := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : 0 ≤ (1 - ε) ^ c := pow_nonneg (by linarith) c
    have hle1 : (1 - ε) ^ c ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

/-- Second-order lower bound for `c` independent choices (`main.tex:278`):
`c * ε - choose c 2 * ε^2 ≤ 1 - (1 - ε)^c` for `0 ≤ ε ≤ 1`. -/
theorem multiChoiceFPR_ge_sub_sq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (c : ℕ) :
    (c : ℝ) * ε - (c.choose 2 : ℝ) * ε ^ 2 ≤ 1 - (1 - ε) ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hch : ((c + 1).choose 2 : ℝ) = (c.choose 2 : ℝ) + (c : ℝ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      ring
    have hub := multiChoiceFPR_le_mul hε0 hε1 c
    have hmul : ε * (1 - (c : ℝ) * ε) ≤ ε * (1 - ε) ^ c :=
      mul_le_mul_of_nonneg_left (by linarith) hε0
    have hpow : (1 - ε) ^ (c + 1) = (1 - ε) ^ c * (1 - ε) := pow_succ _ c
    rw [hch, hpow, Nat.cast_add, Nat.cast_one]
    linarith

/-- Exact conditional multi-choice FPR on a BlowChoc state `st` for a fixed bit set `S`:
under `c` i.i.d. uniform block choices in `[M]`, the probability that at least one candidate block
contains `S` equals `1 - (1 - q)^c`, where `q` is the fraction of blocks containing `S`. -/
theorem blowChocConditionalFPR {M B : ℕ} [NeZero M] (st : BlowChocState M B) (S : Finset (Fin B))
    (c : ℕ) :
    ((iid (uniformOfFintype (Fin M)) c).toOuterMeasure
        {h : Fin c → Fin M | ∃ r : Fin c, S ⊆ st.blocks (h r)}).toReal =
      1 - (1 - ((Finset.univ.filter (fun b : Fin M => S ⊆ st.blocks b)).card : ℝ) / (M : ℝ)) ^
        c := by
  have hM : 0 < M := NeZero.pos M
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let good : Finset (Fin M) := Finset.univ.filter (fun b : Fin M => S ⊆ st.blocks b)
  let bad : Finset (Fin M) := Finset.univ.filter (fun b : Fin M => ¬ S ⊆ st.blocks b)
  have hcompl :
      ({h : Fin c → Fin M | ∃ r : Fin c, S ⊆ st.blocks (h r)} : Set (Fin c → Fin M))ᶜ =
        {h : Fin c → Fin M | ∀ r : Fin c, h r ∈ bad} := by
    ext h
    simp [bad]
  have hadd := toOuterMeasure_toReal_add_compl (iid (uniformOfFintype (Fin M)) c)
    {h : Fin c → Fin M | ∃ r : Fin c, S ⊆ st.blocks (h r)}
  rw [hcompl] at hadd
  have hbad_prob :
      ((iid (uniformOfFintype (Fin M)) c).toOuterMeasure
          {h : Fin c → Fin M | ∀ r : Fin c, h r ∈ bad}).toReal =
        ((bad.card : ℝ) / (M : ℝ)) ^ c := by
    simpa [bloomLoad_eq] using bloomRandomQueryFPR (⟨bad⟩ : BloomState M) c
  have hcard_add : good.card + bad.card = M := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      exact (Finset.mem_filter.mp hb2).2 (Finset.mem_filter.mp hb1).2
    have hunion : good ∪ bad = Finset.univ := by
      ext b
      simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hbad_ratio : (bad.card : ℝ) / (M : ℝ) = 1 - (good.card : ℝ) / (M : ℝ) := by
    have haddR : (good.card : ℝ) + (bad.card : ℝ) = (M : ℝ) := by exact_mod_cast hcard_add
    field_simp [hMpos.ne']
    linarith
  rw [hbad_prob, hbad_ratio] at hadd
  linarith

/-- Equivalence characterizing `maxAllowedLoad B c k` (Figure 3A, `main.tex:301`):
for `j ≥ 0`, `(j / B)^k ≤ 2^(-k) / c ↔ j ≤ maxAllowedLoad B c k`. -/
theorem maxAllowedLoad_iff {B c k : ℕ} (hB : 0 < B) (hc : 0 < c) (hk : 0 < k) {j : ℝ}
    (hj : 0 ≤ j) :
    (j / (B : ℝ)) ^ k ≤ (2 : ℝ)⁻¹ ^ k / (c : ℝ) ↔ j ≤ maxAllowedLoad B c k := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hck : ((c : ℝ) ^ (1 / (k : ℝ))) ^ k = (c : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcpos.le, one_div_mul_cancel hkpos.ne', Real.rpow_one]
  have hcrpow_pos : 0 < (c : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hcpos _
  rw [maxAllowedLoad_eq]
  have hrhs_pow : ((B : ℝ) / (2 * (c : ℝ) ^ (1 / (k : ℝ))) / (B : ℝ)) ^ k =
      (2 : ℝ)⁻¹ ^ k / (c : ℝ) := by
    have hsimp : (B : ℝ) / (2 * (c : ℝ) ^ (1 / (k : ℝ))) / (B : ℝ) =
        (2 : ℝ)⁻¹ / (c : ℝ) ^ (1 / (k : ℝ)) := by
      field_simp [hBpos.ne', hcrpow_pos.ne']
    rw [hsimp, div_pow, hck]
  have hnonneg : 0 ≤ (B : ℝ) / (2 * (c : ℝ) ^ (1 / (k : ℝ))) := by positivity
  constructor
  · intro h
    rw [← hrhs_pow] at h
    have hdiv : j / (B : ℝ) ≤ (B : ℝ) / (2 * (c : ℝ) ^ (1 / (k : ℝ))) / (B : ℝ) :=
      le_of_pow_le_pow_left₀ hk.ne' (by positivity) h
    exact (div_le_div_iff_of_pos_right hBpos).mp hdiv
  · intro h
    rw [← hrhs_pow]
    exact pow_le_pow_left₀ (by positivity) ((div_le_div_iff_of_pos_right hBpos).mpr h) k

/-- Equivalence characterizing `exactMaxAllowedLoad B c k` (`main.tex:278,308`):
for `0 ≤ j ≤ B`, `1 - (1 - (j / B)^k)^c ≤ 2^(-k) ↔ j ≤ exactMaxAllowedLoad B c k`. -/
theorem exactMaxAllowedLoad_iff {B c k : ℕ} (hB : 0 < B) (hc : 0 < c) (hk : 0 < k) {j : ℝ}
    (hj0 : 0 ≤ j) (hjB : j ≤ (B : ℝ)) :
    1 - (1 - (j / (B : ℝ)) ^ k) ^ c ≤ (2 : ℝ)⁻¹ ^ k ↔ j ≤ exactMaxAllowedLoad B c k := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hhalf_lt1 : (2 : ℝ)⁻¹ ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
  have h1sub_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ k := by linarith
  have h1sub_lt1 : 1 - (2 : ℝ)⁻¹ ^ k < 1 := by
    have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    linarith
  have hr_lt1 : (1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ)) < 1 :=
    Real.rpow_lt_one h1sub_pos.le h1sub_lt1 (by positivity)
  have htarget_nonneg : 0 ≤ 1 - (1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ)) := by linarith
  have hpowc : ((1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ))) ^ c = 1 - (2 : ℝ)⁻¹ ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1sub_pos.le, one_div_mul_cancel hcpos.ne',
      Real.rpow_one]
  have hpowk : ((1 - (1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ))) ^ (1 / (k : ℝ))) ^ k =
      1 - (1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htarget_nonneg, one_div_mul_cancel hkpos.ne',
      Real.rpow_one]
  have hjb_le1 : j / (B : ℝ) ≤ 1 := (div_le_one hBpos).mpr hjB
  have hjb_pow_le1 : (j / (B : ℝ)) ^ k ≤ 1 := pow_le_one₀ (by positivity) hjb_le1
  rw [exactMaxAllowedLoad_eq]
  have h1 : 1 - (1 - (j / (B : ℝ)) ^ k) ^ c ≤ (2 : ℝ)⁻¹ ^ k ↔
      (1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ)) ≤ 1 - (j / (B : ℝ)) ^ k := by
    constructor
    · intro h
      have hge : 1 - (2 : ℝ)⁻¹ ^ k ≤ (1 - (j / (B : ℝ)) ^ k) ^ c := by linarith
      rw [← hpowc] at hge
      exact le_of_pow_le_pow_left₀ hc.ne' (by linarith) hge
    · intro h
      have hge : ((1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ))) ^ c ≤ (1 - (j / (B : ℝ)) ^ k) ^ c :=
        pow_le_pow_left₀ (by positivity) h c
      rw [hpowc] at hge
      linarith
  rw [h1]
  have h2 : (1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ)) ≤ 1 - (j / (B : ℝ)) ^ k ↔
      (j / (B : ℝ)) ^ k ≤ 1 - (1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ)) := by
    constructor <;> intro h <;> linarith
  rw [h2]
  constructor
  · intro h
    rw [← hpowk] at h
    have hdiv : j / (B : ℝ) ≤ (1 - (1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ))) ^ (1 / (k : ℝ)) :=
      le_of_pow_le_pow_left₀ hk.ne' (by positivity) h
    exact (div_le_iff₀ hBpos).mp hdiv |>.trans_eq (mul_comm _ _)
  · intro h
    rw [← hpowk]
    have hdiv : j / (B : ℝ) ≤ (1 - (1 - (2 : ℝ)⁻¹ ^ k) ^ (1 / (c : ℝ))) ^ (1 / (k : ℝ)) := by
      rw [div_le_iff₀ hBpos, mul_comm]
      exact h
    exact pow_le_pow_left₀ (by positivity) hdiv k

/-- The union-bound load limit `maxAllowedLoad B c k` is conservatively at most the exact
independent-choice limit `exactMaxAllowedLoad B c k`. -/
theorem maxAllowedLoad_le_exactMaxAllowedLoad {B c k : ℕ} (hB : 0 < B) (hc : 0 < c)
    (hk : 0 < k) : maxAllowedLoad B c k ≤ exactMaxAllowedLoad B c k := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hj0 : 0 ≤ maxAllowedLoad B c k := by rw [maxAllowedLoad_eq]; positivity
  have hcr_ge1 : 1 ≤ (c : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast hc) (by positivity)
  have hjB : maxAllowedLoad B c k ≤ (B : ℝ) := by
    rw [maxAllowedLoad_eq, div_le_iff₀ (by positivity)]
    nlinarith
  rw [← exactMaxAllowedLoad_iff hB hc hk hj0 hjB]
  have hloc : (maxAllowedLoad B c k / (B : ℝ)) ^ k ≤ (2 : ℝ)⁻¹ ^ k / (c : ℝ) :=
    (maxAllowedLoad_iff hB hc hk hj0).mpr le_rfl
  have hloc0 : 0 ≤ (maxAllowedLoad B c k / (B : ℝ)) ^ k := by positivity
  have hloc1 : (maxAllowedLoad B c k / (B : ℝ)) ^ k ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hBpos).mpr hjB)
  calc 1 - (1 - (maxAllowedLoad B c k / (B : ℝ)) ^ k) ^ c
      ≤ (c : ℝ) * (maxAllowedLoad B c k / (B : ℝ)) ^ k := multiChoiceFPR_le_mul hloc0 hloc1 c
    _ ≤ (c : ℝ) * ((2 : ℝ)⁻¹ ^ k / (c : ℝ)) := mul_le_mul_of_nonneg_left hloc hcpos.le
    _ = (2 : ℝ)⁻¹ ^ k := mul_div_cancel₀ _ hcpos.ne'

/-- More choices require a strictly smaller allowed block load (Figure 3A, `main.tex:310`):
for `0 < c₁ < c₂`, `maxAllowedLoad B c₂ k < maxAllowedLoad B c₁ k`. -/
theorem maxAllowedLoad_strictAnti_c {B k c₁ c₂ : ℕ} (hB : 0 < B) (hk : 0 < k) (hc₁ : 0 < c₁)
    (hlt : c₁ < c₂) : maxAllowedLoad B c₂ k < maxAllowedLoad B c₁ k := by
  rw [maxAllowedLoad_eq, maxAllowedLoad_eq]
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hpow : (c₁ : ℝ) ^ (1 / (k : ℝ)) < (c₂ : ℝ) ^ (1 / (k : ℝ)) :=
    Real.rpow_lt_rpow (Nat.cast_nonneg c₁) (Nat.cast_lt.mpr hlt) (by positivity)
  exact div_lt_div_of_pos_left hBpos (by positivity) (by linarith)

/-- For `c ≥ 2` choices, the allowed block load is strictly increasing in `k`
(Section 3.1, `main.tex:310,312`; Appendix C, `main.tex:701-703`). -/
theorem maxAllowedLoad_strictMono_k {B c k₁ k₂ : ℕ} (hB : 0 < B) (hc : 2 ≤ c) (hk₁ : 0 < k₁)
    (hlt : k₁ < k₂) : maxAllowedLoad B c k₁ < maxAllowedLoad B c k₂ := by
  rw [maxAllowedLoad_eq, maxAllowedLoad_eq]
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hc1 : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 1 < c)
  have hexp : 1 / (k₂ : ℝ) < 1 / (k₁ : ℝ) :=
    one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hk₁) (Nat.cast_lt.mpr hlt)
  have hpow : (c : ℝ) ^ (1 / (k₂ : ℝ)) < (c : ℝ) ^ (1 / (k₁ : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt hc1 hexp
  exact div_lt_div_of_pos_left hBpos (by positivity) (by linarith)

/-- As `k → ∞`, the maximum allowed block load converges to `B / 2` (half load, i.e., `256` bits
for `B = 512`) for every fixed choice count `c ≥ 1` (`main.tex:703`). -/
theorem maxAllowedLoad_tendsto_half {B c : ℕ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => maxAllowedLoad B c k) atTop (𝓝 ((B : ℝ) / 2)) := by
  have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hinv : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hrpow : Tendsto (fun k : ℕ => (c : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 ((c : ℝ) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hcpos.ne').tendsto.comp hinv
  rw [Real.rpow_zero] at hrpow
  have hdenom : Tendsto (fun k : ℕ => 2 * (c : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 (2 * 1)) :=
    tendsto_const_nhds.mul hrpow
  rw [mul_one] at hdenom
  have hquot := (tendsto_const_nhds (x := (B : ℝ))).div hdenom (by norm_num : (2 : ℝ) ≠ 0)
  have hfun : (fun k : ℕ => maxAllowedLoad B c k) =
      (fun _ : ℕ => (B : ℝ)) / (fun k : ℕ => 2 * (c : ℝ) ^ (1 / (k : ℝ))) := by
    funext k
    exact maxAllowedLoad_eq B c k
  rw [hfun]
  exact hquot

private theorem maxAllowedLoad_bracket {B c k : ℕ} (hB : 0 < B) (hc : 0 < c) (hk : 0 < k)
    {lo hi : ℝ} (hhi0 : 0 ≤ hi) (hlo : (c : ℝ) * (2 * lo) ^ k < (B : ℝ) ^ k)
    (hhi : (B : ℝ) ^ k < (c : ℝ) * (2 * hi) ^ k) :
    lo < maxAllowedLoad B c k ∧ maxAllowedLoad B c k < hi := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hcpos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcr_pos : 0 < (c : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hcpos _
  have hck : ((c : ℝ) ^ (1 / (k : ℝ))) ^ k = (c : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcpos.le, one_div_mul_cancel hkpos.ne', Real.rpow_one]
  rw [maxAllowedLoad_eq]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    by_contra h
    push Not at h
    have hpow := pow_le_pow_left₀ hBpos.le h k
    have hrhs : (lo * (2 * (c : ℝ) ^ (1 / (k : ℝ)))) ^ k = (c : ℝ) * (2 * lo) ^ k := by
      rw [show lo * (2 * (c : ℝ) ^ (1 / (k : ℝ))) = (c : ℝ) ^ (1 / (k : ℝ)) * (2 * lo) by ring,
        mul_pow, hck]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    by_contra h
    push Not at h
    have hpow := pow_le_pow_left₀ (by positivity) h k
    have hlhs : (hi * (2 * (c : ℝ) ^ (1 / (k : ℝ)))) ^ k = (c : ℝ) * (2 * hi) ^ k := by
      rw [show hi * (2 * (c : ℝ) ^ (1 / (k : ℝ))) = (c : ℝ) ^ (1 / (k : ℝ)) * (2 * hi) by ring,
        mul_pow, hck]
    linarith

/-- Concrete block-load bounds cited in Appendix C (`main.tex:702-703`):
for `k = 7`, `≤ 232` (`c = 2`) and `≤ 219` (`c = 3`);
for `k = 14`, `≈ 244` (`c = 2`) and `≈ 237` (`c = 3`). -/
theorem maxAllowedLoad_paper_examples :
    ((231 : ℝ) < maxAllowedLoad 512 2 7 ∧ maxAllowedLoad 512 2 7 < 232) ∧
    ((218 : ℝ) < maxAllowedLoad 512 3 7 ∧ maxAllowedLoad 512 3 7 < 219) ∧
    ((243 : ℝ) < maxAllowedLoad 512 2 14 ∧ maxAllowedLoad 512 2 14 < 244) ∧
    ((236 : ℝ) < maxAllowedLoad 512 3 14 ∧ maxAllowedLoad 512 3 14 < 237) := by
  refine ⟨maxAllowedLoad_bracket (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    maxAllowedLoad_bracket (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    maxAllowedLoad_bracket (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    maxAllowedLoad_bracket (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

/-! ### Expected bit examinations in short-circuit lookups (Section 4.2, `main.tex:520-522`) -/

/-- Number of bit checks performed by a short-circuit lookup over `k` bits `v : Fin k → Bool`,
stopping upon encountering the first `false` (`0`-bit) (`main.tex:520-522`). -/
def examinedBits : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, v => if v 0 then 1 + examinedBits (fun i => v i.succ) else 1

/-- Exact expectation of `examinedBits` under `k` i.i.d. Boolean bits with `P(true) = p ≠ 1`:
`E[examinedBits] = (1 - p^k) / (1 - p)` (`main.tex:520-522`). -/
theorem expected_examinedBits_iid (q : PMF Bool) (k : ℕ) (hq : (q true).toReal ≠ 1) :
    ∑ v : Fin k → Bool, ((iid q k) v).toReal * (examinedBits v : ℝ) =
      (1 - (q true).toReal ^ k) / (1 - (q true).toReal) := by
  have hsum1 : (q true).toReal + (q false).toReal = 1 := by
    have hts := q.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at hts
    have hne_t : q true ≠ ⊤ := PMF.apply_ne_top q true
    have hne_f : q false ≠ ⊤ := PMF.apply_ne_top q false
    have hreal := congrArg ENNReal.toReal hts
    rw [ENNReal.toReal_add hne_t hne_f, ENNReal.toReal_one] at hreal
    exact hreal
  have h1sub : 1 - (q true).toReal ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  induction k with
  | zero =>
    simp [examinedBits]
  | succ k ih =>
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, fun i => v i.succ)
        left_inv := fun ⟨b, w⟩ => by
          apply Prod.ext
          · simp
          · funext i
            simp
        right_inv := fun v => by
          funext i
          refine Fin.cases rfl (fun j => rfl) i }
    have he_apply : ∀ b w, e (b, w) = Fin.cons b w := fun _ _ => rfl
    rw [← Fintype.sum_equiv e
      (fun p => ((iid q (k + 1)) (e p)).toReal * (examinedBits (e p) : ℝ))
      (fun v => ((iid q (k + 1)) v).toReal * (examinedBits v : ℝ))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hsplit : ∀ (b : Bool) (w : Fin k → Bool),
        ((iid q (k + 1)) (Fin.cons b w)).toReal = (q b).toReal * ((iid q k) w).toReal := by
      intro b w
      rw [iid_apply, iid_apply, Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, ENNReal.toReal_mul]
    have hsum_iid : ∑ w : Fin k → Bool, ((iid q k) w).toReal = 1 := by
      have hts := (iid q k).tsum_coe
      rw [tsum_fintype] at hts
      have hreal := congrArg ENNReal.toReal hts
      rw [ENNReal.toReal_sum (fun w _ => PMF.apply_ne_top _ w), ENNReal.toReal_one] at hreal
      exact hreal
    have htrue :
        ∑ w : Fin k → Bool, ((iid q (k + 1)) (e (true, w))).toReal *
            (examinedBits (e (true, w)) : ℝ) =
          (q true).toReal * (1 + (1 - (q true).toReal ^ k) / (1 - (q true).toReal)) := by
      have h1 : ∀ w : Fin k → Bool,
          ((iid q (k + 1)) (e (true, w))).toReal * (examinedBits (e (true, w)) : ℝ) =
            (q true).toReal * ((iid q k) w).toReal +
              (q true).toReal * (((iid q k) w).toReal * (examinedBits w : ℝ)) := by
        intro w
        rw [he_apply true w, hsplit true w]
        have hex : examinedBits (Fin.cons true w) = 1 + examinedBits w := by
          simp [examinedBits]
        rw [hex, Nat.cast_add, Nat.cast_one]
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_iid, ih]
      ring
    have hfalse :
        ∑ w : Fin k → Bool, ((iid q (k + 1)) (e (false, w))).toReal *
            (examinedBits (e (false, w)) : ℝ) =
          (q false).toReal := by
      have h1 : ∀ w : Fin k → Bool,
          ((iid q (k + 1)) (e (false, w))).toReal * (examinedBits (e (false, w)) : ℝ) =
            (q false).toReal * ((iid q k) w).toReal := by
        intro w
        rw [he_apply false w, hsplit false w]
        have hex : examinedBits (Fin.cons false w) = 1 := by simp [examinedBits]
        rw [hex, Nat.cast_one, mul_one]
      simp_rw [h1, ← Finset.mul_sum, hsum_iid, mul_one]
    rw [htrue, hfalse]
    have hqf : (q false).toReal = 1 - (q true).toReal := by linarith
    rw [hqf]
    field_simp [h1sub]
    ring

/-- At load `1 / 2` (`uniformOfFintype Bool`), the expected number of examined bits equals
`2 - 2 * 2^(-k) < 2` and converges to `2` as `k → ∞` (Section 4.2, `main.tex:520-522`). -/
theorem expected_examinedBits_half (k : ℕ) :
    ∑ v : Fin k → Bool, ((iid (uniformOfFintype Bool) k) v).toReal * (examinedBits v : ℝ) =
      2 - 2 * (2 : ℝ)⁻¹ ^ k := by
  have hq : ((uniformOfFintype Bool) true).toReal = 1 / 2 := by
    simp [uniformOfFintype_apply]
  rw [expected_examinedBits_iid (uniformOfFintype Bool) k (by rw [hq]; norm_num), hq]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div]
  ring

/-- Conditional on an unsuccessful lookup (`∃ i, v i = false`) at load `1 / 2` (`k ≥ 1`), the
expected number of examined bits equals `(2 - (k + 2) * 2^(-k)) / (1 - 2^(-k))` and is strictly
less than `2` (Section 4.2, `main.tex:520-522`). -/
theorem expected_examinedBits_unsuccessful_half {k : ℕ} (hk : 1 ≤ k) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin k → Bool => ¬ ∀ i : Fin k, v i = true),
        ((iid (uniformOfFintype Bool) k) v).toReal * (examinedBits v : ℝ)) /
      (1 - (2 : ℝ)⁻¹ ^ k) =
      (2 - ((k : ℝ) + 2) * (2 : ℝ)⁻¹ ^ k) / (1 - (2 : ℝ)⁻¹ ^ k) ∧
    (2 - ((k : ℝ) + 2) * (2 : ℝ)⁻¹ ^ k) / (1 - (2 : ℝ)⁻¹ ^ k) < 2 := by
  have hall_ex : examinedBits (fun _ : Fin k => true) = k := by
    clear hk
    induction k with
    | zero => rfl
    | succ n ih =>
      simp only [examinedBits, ↓reduceIte]
      rw [ih]
      omega
  have hall_prob : ((iid (uniformOfFintype Bool) k) (fun _ : Fin k => true)).toReal =
      (2 : ℝ)⁻¹ ^ k := by
    rw [iid_apply]
    simp [uniformOfFintype_apply, ENNReal.toReal_pow]
  have hpart :
      ∑ v : Fin k → Bool, ((iid (uniformOfFintype Bool) k) v).toReal * (examinedBits v : ℝ) =
        ((iid (uniformOfFintype Bool) k) (fun _ : Fin k => true)).toReal *
            (examinedBits (fun _ : Fin k => true) : ℝ) +
          ∑ v ∈ Finset.univ.filter (fun v : Fin k → Bool => ¬ ∀ i : Fin k, v i = true),
            ((iid (uniformOfFintype Bool) k) v).toReal * (examinedBits v : ℝ) := by
    have hfilt :
        Finset.univ.filter (fun v : Fin k → Bool => ¬ ∀ i : Fin k, v i = true) =
          Finset.univ.erase (fun _ : Fin k => true) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        funext_iff, and_true]
    rw [hfilt]
    exact (Finset.add_sum_erase Finset.univ
      (fun v : Fin k → Bool => ((iid (uniformOfFintype Bool) k) v).toReal * (examinedBits v : ℝ))
      (Finset.mem_univ (fun _ : Fin k => true))).symm
  have htot := expected_examinedBits_half k
  rw [hpart, hall_ex, hall_prob] at htot
  have hnum :
      ∑ v ∈ Finset.univ.filter (fun v : Fin k → Bool => ¬ ∀ i : Fin k, v i = true),
          ((iid (uniformOfFintype Bool) k) v).toReal * (examinedBits v : ℝ) =
        2 - ((k : ℝ) + 2) * (2 : ℝ)⁻¹ ^ k := by linarith
  have hden_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ k := by
    have hlt1 : (2 : ℝ)⁻¹ ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  refine ⟨by rw [hnum], ?_⟩
  rw [div_lt_iff₀ hden_pos]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  nlinarith

/-! ### Non-degenerate intended-domain joint witness -/

/-- Non-degenerate intended-domain witness exercising a 512-bit, 4-block, 2-choice BlowChoc filter
with `k = 10` bit addresses, golden-ratio exponential cost, heterogeneous block loads, and an
admissible `InsertQueryOnly` operation sequence. -/
theorem blowChoc_nondegenerate_witness :
    ∃ (cfg : BlowChocConfig (Fin 100) 4 defaultBlockBits 2) (st : BlowChocState 4 defaultBlockBits)
      (b₁ b₂ : Fin 4),
      blockLoad st b₁ ≠ blockLoad st b₂ ∧
      ((1 / (4 : ℝ)) * ∑ b : Fin 4, blockLoad st b) ^ 10 <
        (1 / (4 : ℝ)) * ∑ b : Fin 4, (blockLoad st b) ^ 10 ∧
      blowChocContains cfg (blowChocInsert cfg (fun j a => goldenExpCost 10 j a) (by omega) st 0)
        0 = true := by
  have h512 : 0 < defaultBlockBits := by decide
  let cfg : BlowChocConfig (Fin 100) 4 defaultBlockBits 2 :=
    { blockHash := fun r x => ⟨(x.val + r.val) % 4, Nat.mod_lt _ (by omega)⟩
      bitSet := fun x => Finset.univ.image fun i : Fin 10 =>
        ⟨(x.val + 17 * i.val) % defaultBlockBits, Nat.mod_lt _ h512⟩ }
  let st : BlowChocState 4 defaultBlockBits :=
    blowChocInsert cfg (fun j a => goldenExpCost 10 j a) (by omega)
      (blowChocEmpty 4 defaultBlockBits) 0
  have h0_mem : (⟨0, h512⟩ : Fin defaultBlockBits) ∈ cfg.bitSet 0 := by
    simp only [cfg, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨0, by simp⟩
  have h0_ne : cfg.bitSet 0 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨⟨0, h512⟩, h0_mem⟩
  have hnot : blowChocContains cfg (blowChocEmpty 4 defaultBlockBits) 0 = false := by
    rw [Bool.eq_false_iff]
    intro hc
    rw [blowChocContains_eq_true_iff] at hc
    obtain ⟨r, hr⟩ := hc
    simp only [blowChocEmpty_blocks, Finset.subset_empty] at hr
    exact h0_ne hr
  set bStar := cfg.blockHash (chooseMinCostBlock cfg (fun j a => goldenExpCost 10 j a)
    (by omega) (blowChocEmpty 4 defaultBlockBits) 0) 0
  let bOther : Fin 4 := ⟨(bStar.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
  have hne_b : bOther ≠ bStar := by
    intro heq
    have hval : (bStar.val + 1) % 4 = bStar.val := congrArg Fin.val heq
    have hlt : bStar.val < 4 := bStar.isLt
    omega
  have hst_eq : st = ⟨Function.update (blowChocEmpty 4 defaultBlockBits).blocks bStar
      ((blowChocEmpty 4 defaultBlockBits).blocks bStar ∪ cfg.bitSet 0)⟩ :=
    blowChocInsert_of_not_contains _ _ _ _ _ hnot
  have hload_ne : blockLoad st bStar ≠ blockLoad st bOther := by
    rw [blockLoad_eq, blockLoad_eq, hst_eq]
    simp only [Function.update_self, Function.update_of_ne hne_b, blowChocEmpty_blocks,
      Finset.empty_union, Finset.card_empty, Nat.cast_zero, zero_div]
    have hcard_pos : 0 < (cfg.bitSet 0).card := Finset.card_pos.mpr ⟨⟨0, h512⟩, h0_mem⟩
    have hpos : (0 : ℝ) < ((cfg.bitSet 0).card : ℝ) / (defaultBlockBits : ℝ) := by
      have : (0 : ℝ) < (defaultBlockBits : ℝ) := by norm_num
      positivity
    exact hpos.ne'
  refine ⟨cfg, st, bStar, bOther, hload_ne,
    blockedBloom_jensen_bitLoad_strict (by omega) st (by omega) ⟨bStar, bOther, hload_ne⟩, ?_⟩
  have hcont : blowChocContains cfg st 0 = true := by
    rw [hst_eq, blowChocContains_eq_true_iff]
    refine ⟨chooseMinCostBlock cfg (fun j a => goldenExpCost 10 j a) (by omega)
      (blowChocEmpty 4 defaultBlockBits) 0, ?_⟩
    simp [bStar, Function.update_self]
  rw [blowChocInsert_of_contains _ _ _ _ _ hcont]
  exact hcont

end Papers.arxiv_2501_18977
