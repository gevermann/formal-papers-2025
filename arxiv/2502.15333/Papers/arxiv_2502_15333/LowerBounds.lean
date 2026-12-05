module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Bhattacharya, Pinki Pradhan, "Improved
   Sublinear-time Moment Estimation using Weighted Sampling", arXiv:2502.15333,
   https://arxiv.org/abs/2502.15333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15333.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Complexity Lower Bounds for Moment-Density (`ρ`) and Small Exponents (`t ≤ 1/2`)

Formalizes the sound sample-complexity lower bounds of `arXiv:2502.15333` for adaptive randomized
algorithms with proportional sampling access (`Cslib.ProbOracleComp`):

* **Theorem 1.6 / Theorem 6.2 (`thm:char-lower`, `main.tex:191, 374`)**: `Ω(ρ · ln (1 / δ) / ε)`
  proportional samples for `t > 1` on instances of moment-density parameter at most `ρ` (using
  valid integer element counts `n₁` and `5` vs `1`, repairing the fractional `n₂ ∈ (0, 1)`
  formula in `main.tex:380-381`).
* **Theorem 1.4 / Theorem 7.2 (`main.tex:160, 432`)**: `Ω(n)` proportional samples for
  `(ε, 1/3)`-estimation when `0 < t ≤ 1/2`.

## Main results

* `Papers.arxiv_2502_15333.evalWith_le_of_pointwise_le`: adaptive likelihood-ratio inequality
  for arbitrary `ProbOracleComp` programs under pointwise oracle dominance `c * h₁ ≤ h₂`.
* `Papers.arxiv_2502_15333.propSample_subset_lower_bound`: general proportional-sampling
  indistinguishability inequality for any pointwise-zeroed sub-instance.
* `Papers.arxiv_2502_15333.theorem_char_lower`, `theorem_char_lower_all_rho`:
  Theorem 1.6 / Theorem 6.2 (`Ω(ρ · ln (1 / δ) / ε)`).
* `Papers.arxiv_2502_15333.theorem_lower_t_le_half`, `theorem_lower_t_le_half_uniform`:
  Theorem 1.4 / Theorem 7.2 (`Ω(n)` for `0 < t ≤ 1/2`).
* `Papers.arxiv_2502_15333.paper_char_lower_n2_lt_one`: witnesses that the fractional formula
  in `main.tex:381` lies strictly in `(0, 1)` for `ε ∈ (0, 1/3)`.
-/

public section

namespace Papers.arxiv_2502_15333

open Cslib Finset
open scoped ENNReal

/-! ### Adaptive Likelihood-Ratio Master Lower Bound -/

/-- Adaptive likelihood-ratio inequality for arbitrary randomized oracle algorithms: if
`c ≤ 1` and `c * h₁ q r ≤ h₂ q r` pointwise, then any `k`-query `ProbOracleComp` satisfies
`c ^ k * eval₁ alg a ≤ eval₂ alg a` for every output `a`. -/
theorem evalWith_le_of_pointwise_le {Query : Type} {spec : Query → Type} {α : Type}
    (h₁ h₂ : (q : Query) → PMF (spec q)) {c : ℝ≥0∞} (hc : c ≤ 1)
    (hpoint : ∀ q r, c * h₁ q r ≤ h₂ q r)
    {alg : ProbOracleComp spec α} {k : ℕ}
    (hbound : ProbOracleComp.IsQueryBounded alg k) (a : α) :
    c ^ k * OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₁) alg a ≤
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₂) alg a := by
  induction hbound with
  | pure x n =>
    simp only [OracleComp.evalWith_pure]
    have hc_pow : c ^ n ≤ 1 := pow_le_one' hc n
    calc c ^ n * PMF.pure x a ≤ 1 * PMF.pure x a := mul_le_mul_left hc_pow _
      _ = PMF.pure x a := one_mul _
  | liftBind q cont n hcont ih =>
    change c ^ (n + Sum.elim (fun _ => 0) (fun _ => 1) q) *
        ((OracleComp.sumHandler ProbComp.unifOracle h₁ q).bind fun r =>
          OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₁) (cont r)) a ≤
      ((OracleComp.sumHandler ProbComp.unifOracle h₂ q).bind fun r =>
        OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₂) (cont r)) a
    simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left]
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero, OracleComp.sumHandler]
      refine tsum_le_tsum fun i => ?_
      calc c ^ n * (ProbComp.unifOracle m i *
            OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₁) (cont i) a)
          = ProbComp.unifOracle m i * (c ^ n *
            OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₁) (cont i) a) := by
              ring
        _ ≤ ProbComp.unifOracle m i *
            OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₂) (cont i) a :=
              mul_le_mul_right (ih i) _
    | inr q' =>
      simp only [Sum.elim_inr, OracleComp.sumHandler]
      refine tsum_le_tsum fun r => ?_
      calc c ^ (n + 1) * (h₁ q' r *
            OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₁) (cont r) a)
          = (c * h₁ q' r) * (c ^ n *
            OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₁) (cont r) a) := by
              rw [pow_succ]; ring
        _ ≤ h₂ q' r *
            OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₂) (cont r) a :=
              mul_le_mul' (hpoint q' r) (ih r)

/-- Real-valued event probability version of `evalWith_le_of_pointwise_le`. -/
theorem toOuterMeasure_evalWith_le_of_pointwise_le {Query : Type} {spec : Query → Type} {α : Type}
    (h₁ h₂ : (q : Query) → PMF (spec q)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hpoint : ∀ q r, ENNReal.ofReal c * h₁ q r ≤ h₂ q r)
    {alg : ProbOracleComp spec α} {k : ℕ}
    (hbound : ProbOracleComp.IsQueryBounded alg k) (S : Set α) :
    c ^ k *
        ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₁) alg).toOuterMeasure
          S).toReal ≤
      ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle h₂) alg).toOuterMeasure
        S).toReal := by
  have hc_enn : ENNReal.ofReal c ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hc1
  have henn :
      (ENNReal.ofReal c) ^ k *
        (OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle h₁) alg).toOuterMeasure S ≤
      (OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle h₂) alg).toOuterMeasure S := by
    rw [Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (evalWith_le_of_pointwise_le h₁ h₂ hc_enn hpoint hbound a) _
  have hreal := ENNReal.toReal_mono
    (Probability.PMF.toOuterMeasure_ne_top _ S) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc0] at hreal
  exact hreal

/-- Pointwise oracle dominance when `w₂` is obtained by zeroing out a subset of weights of `w₁`:
`(W₂ / W₁) * propSampleOracle w₂ ≤ propSampleOracle w₁`. -/
theorem propSampleOracle_le_of_subset {n : ℕ} {w₂ w₁ : Fin n → ℝ}
    (hw₂ : ∀ a, 0 ≤ w₂ a) (hw₁ : ∀ a, 0 ≤ w₁ a)
    (hW₂ : 0 < totalWeight w₂) (hW₁ : 0 < totalWeight w₁)
    (hsub : ∀ a, w₂ a = 0 ∨ w₂ a = w₁ a) (u : Unit) (r : Fin n × ℝ) :
    ENNReal.ofReal (totalWeight w₂ / totalWeight w₁) * propSampleOracle w₂ hw₂ hW₂ u r ≤
      propSampleOracle w₁ hw₁ hW₁ u r := by
  rcases r with ⟨a, v⟩
  have hmap : ∀ (w : Fin n → ℝ) (hw : ∀ x, 0 ≤ w x) (hW : 0 < totalWeight w),
      propSampleOracle w hw hW u (a, v) =
        if v = w a then ENNReal.ofReal (w a / totalWeight w) else 0 := by
    intro w hw hW
    rw [propSampleOracle_eq, PMF.map_apply]
    rw [tsum_eq_single a]
    · by_cases hv : v = w a
      · simp [hv, propSamplePMF_apply]
      · have hne : (a, v) ≠ (a, w a) := fun h => hv (congr_arg Prod.snd h)
        simp [hv, hne]
    · intro b hba
      have hne : (a, v) ≠ (b, w b) := fun h => hba (congr_arg Prod.fst h).symm
      simp [hne]
  rw [hmap w₂ hw₂ hW₂, hmap w₁ hw₁ hW₁]
  rcases hsub a with h0 | heq
  · rw [h0, zero_div, ENNReal.ofReal_zero]
    by_cases hv : v = 0 <;> simp [hv]
  · rw [heq]
    by_cases hv : v = w₁ a
    · simp only [hv, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (div_nonneg hW₂.le hW₁.le)]
      have hprod : totalWeight w₂ / totalWeight w₁ * (w₁ a / totalWeight w₂) =
          w₁ a / totalWeight w₁ := by
        field_simp [hW₁.ne', hW₂.ne']
      rw [hprod]
    · simp [hv]

/-- Master proportional-sampling lower-bound inequality: if `w₂` is a pointwise zeroed sub-instance
of `w₁` whose `(1 ± ε)` moment intervals are disjoint, then any `q`-query adaptive randomized
algorithm succeeding with probability at least `1 - δ` on both `w₂` and `w₁` satisfies
`(W₂ / W₁) ^ q * (1 - δ) ≤ δ`. -/
theorem propSample_subset_lower_bound {n q : ℕ} {t ε δ : ℝ}
    {w₂ w₁ : Fin n → ℝ}
    (hw₂ : ∀ a, 0 ≤ w₂ a) (hw₁ : ∀ a, 0 ≤ w₁ a)
    (hW₂ : 0 < totalWeight w₂) (hW₁ : 0 < totalWeight w₁)
    (hsub : ∀ a, w₂ a = 0 ∨ w₂ a = w₁ a)
    (hgap : (1 + ε) * moment w₂ t < (1 - ε) * moment w₁ t)
    {alg : ProbOracleComp (PropSampleSpec n) ℝ}
    (hbound : ProbOracleComp.IsQueryBounded alg q)
    (hacc₂ : 1 - δ ≤ ((evalProp alg w₂ hw₂ hW₂).toOuterMeasure
      (approxEvent (moment w₂ t) ε)).toReal)
    (hacc₁ : 1 - δ ≤ ((evalProp alg w₁ hw₁ hW₁).toOuterMeasure
      (approxEvent (moment w₁ t) ε)).toReal) :
    (totalWeight w₂ / totalWeight w₁) ^ q * (1 - δ) ≤ δ := by
  have hWle : totalWeight w₂ ≤ totalWeight w₁ := by
    rw [totalWeight_eq_sum, totalWeight_eq_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases hsub a with h0 | heq
    · rw [h0]; exact hw₁ a
    · rw [heq]
  have hdisj : approxEvent (moment w₂ t) ε ⊆ (approxEvent (moment w₁ t) ε)ᶜ := by
    intro y hy hmem1
    rw [mem_approxEvent_iff] at hy hmem1
    linarith
  have hle_ratio := toOuterMeasure_evalWith_le_of_pointwise_le
    (propSampleOracle w₂ hw₂ hW₂) (propSampleOracle w₁ hw₁ hW₁)
    (div_nonneg hW₂.le hW₁.le) ((div_le_one hW₁).mpr hWle)
    (propSampleOracle_le_of_subset hw₂ hw₁ hW₂ hW₁ hsub) hbound (approxEvent (moment w₂ t) ε)
  rw [← evalProp_eq_evalWith, ← evalProp_eq_evalWith] at hle_ratio
  have hfail₁ : ((evalProp alg w₁ hw₁ hW₁).toOuterMeasure
      (approxEvent (moment w₁ t) ε)ᶜ).toReal ≤ δ := by
    have hsum := Probability.PMF.toOuterMeasure_toReal_add_compl
      (evalProp alg w₁ hw₁ hW₁) (approxEvent (moment w₁ t) ε)
    linarith
  have hmono := toOuterMeasure_toReal_mono (evalProp alg w₁ hw₁ hW₁) hdisj
  have hpow0 : 0 ≤ (totalWeight w₂ / totalWeight w₁) ^ q :=
    pow_nonneg (div_nonneg hW₂.le hW₁.le) q
  calc (totalWeight w₂ / totalWeight w₁) ^ q * (1 - δ)
      ≤ (totalWeight w₂ / totalWeight w₁) ^ q *
          ((evalProp alg w₂ hw₂ hW₂).toOuterMeasure (approxEvent (moment w₂ t) ε)).toReal :=
        mul_le_mul_of_nonneg_left hacc₂ hpow0
    _ ≤ ((evalProp alg w₁ hw₁ hW₁).toOuterMeasure (approxEvent (moment w₂ t) ε)).toReal :=
        hle_ratio
    _ ≤ ((evalProp alg w₁ hw₁ hW₁).toOuterMeasure (approxEvent (moment w₁ t) ε)ᶜ).toReal :=
        hmono
    _ ≤ δ := hfail₁

/-- Analytic conversion from `(1 - p) ^ q * (1 - δ) ≤ δ` (`0 < p ≤ 1/2`, `0 < δ < 1/2`) to
`log ((1 - δ) / δ) / (2 * p) ≤ q`. -/
theorem query_lower_of_ratio_pow_le {q : ℕ} {p δ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hle : (1 - p) ^ q * (1 - δ) ≤ δ) :
    Real.log ((1 - δ) / δ) / (2 * p) ≤ (q : ℝ) := by
  have h1p : 0 < 1 - p := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hpow_le : (1 - p) ^ q ≤ δ / (1 - δ) := (le_div_iff₀ h1δ).mpr hle
  have hlog := Real.log_le_log (pow_pos h1p q) hpow_le
  rw [Real.log_pow] at hlog
  have hneg_log_rhs : -Real.log (δ / (1 - δ)) = Real.log ((1 - δ) / δ) := by
    rw [Real.log_div hδ0.ne' h1δ.ne', Real.log_div h1δ.ne' hδ0.ne']
    ring
  have hneg_log_le : -Real.log (1 - p) ≤ 2 * p := by
    have hinv : Real.log ((1 - p)⁻¹) ≤ (1 - p)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
    rw [Real.log_inv] at hinv
    have hfrac : (1 - p)⁻¹ - 1 = p / (1 - p) := by
      field_simp [h1p.ne']
      ring
    have hdiv : p / (1 - p) ≤ 2 * p := by
      rw [div_le_iff₀ h1p]
      nlinarith
    linarith
  have hstep : Real.log ((1 - δ) / δ) ≤ (q : ℝ) * (-Real.log (1 - p)) := by
    linarith [hneg_log_rhs]
  have hstep2 : Real.log ((1 - δ) / δ) ≤ (q : ℝ) * (2 * p) :=
    hstep.trans (mul_le_mul_of_nonneg_left hneg_log_le (Nat.cast_nonneg q))
  exact (div_le_iff₀ (by positivity)).mpr hstep2

/-- For `0 < δ ≤ 1/3`, `(1 / 2) * log (1 / δ) ≤ log ((1 - δ) / δ)`. -/
theorem half_log_inv_le_log_odds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 3) :
    (1 / 2 : ℝ) * Real.log (1 / δ) ≤ Real.log ((1 - δ) / δ) := by
  have hsqrt : Real.sqrt δ < 2 / 3 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2 / 3)]
    linarith
  have hle : (1 / δ) ^ (1 / 2 : ℝ) ≤ (1 - δ) / δ := by
    rw [one_div, Real.inv_rpow hδ0.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
      div_le_div_iff₀ (Real.sqrt_pos.mpr hδ0) hδ0]
    have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ0.le
    nlinarith [Real.sqrt_nonneg δ]
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (one_div_pos.mpr hδ0) _) hle
  rwa [Real.log_rpow (one_div_pos.mpr hδ0)] at hlog

/-! ### Theorem 1.4 & Theorem 7.2: Lower Bound for `0 < t ≤ 1/2` (`main.tex:160, 432`) -/

/-- **Theorem 1.4 / Theorem 7.2 (`main.tex:160, 432`)**: for any `0 < t ≤ 1/2`, `ε ∈ (0, 1)`,
and `n ≥ 2` with `2 * (3ε / (1 - ε))^(1/t) ≤ n - 1`, any adaptive randomized `(ε, 1/3)`-estimator
for `S_t` requires at least `(ln 2 / (2 * (3ε / (1 - ε))^(1/t))) * (n - 1) = Ω(n)` proportional
samples. -/
theorem theorem_lower_t_le_half {t ε : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) {n q : ℕ} (hn : 2 ≤ n)
    (hn_large : 2 * (3 * ε / (1 - ε)) ^ (1 / t) ≤ ((n : ℝ) - 1))
    {alg : ProbOracleComp (PropSampleSpec n) ℝ}
    (hbound : ProbOracleComp.IsQueryBounded alg q)
    (hest : IsMomentEstimator n t ε (1 / 3) alg) :
    (Real.log 2 / (2 * (3 * ε / (1 - ε)) ^ (1 / t))) * ((n : ℝ) - 1) ≤ (q : ℝ) := by
  classical
  set c : ℝ := 3 * ε / (1 - ε)
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  set m : ℝ := (n : ℝ) - 1
  have hm1 : 1 ≤ m := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 : 0 < m := by linarith
  have hct : 0 < c ^ (1 / t) := Real.rpow_pos_of_pos hc0 (1 / t)
  let z0 : Fin n := ⟨0, by omega⟩
  let w₂ : Fin n → ℝ := fun a => if a = z0 then m else 0
  let w₁ : Fin n → ℝ := fun a => if a = z0 then m else c ^ (1 / t) / m
  have hw₂ : ∀ a, 0 ≤ w₂ a := fun a => by
    dsimp only [w₂]; split_ifs <;> linarith
  have hw₁ : ∀ a, 0 ≤ w₁ a := fun a => by
    dsimp only [w₁]; split_ifs
    · linarith
    · positivity
  have hcard_ne : (#(Finset.univ.filter fun a : Fin n => a ≠ z0) : ℝ) = m := by
    have hfilt : (Finset.univ.filter fun a : Fin n => a ≠ z0) = Finset.univ.erase z0 := by
      ext a; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hW₂_eq : totalWeight w₂ = m := by
    rw [totalWeight_eq_sum]
    rw [Finset.sum_eq_single z0]
    · simp [w₂]
    · intro b _ hb; simp [w₂, hb]
    · intro h; exact absurd (Finset.mem_univ z0) h
  have hW₁_eq : totalWeight w₁ = m + c ^ (1 / t) := by
    rw [totalWeight_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz : w₁ z0 = m := by simp [w₁]
    have hrest : ∑ a ∈ Finset.univ.erase z0, w₁ a = c ^ (1 / t) := by
      have hcongr : ∑ a ∈ Finset.univ.erase z0, w₁ a =
          ∑ _a ∈ Finset.univ.erase z0, (c ^ (1 / t) / m) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hne : a ≠ z0 := (Finset.mem_erase.mp ha).1
        simp [w₁, hne]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ z0),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      change m * (c ^ (1 / t) / m) = c ^ (1 / t)
      field_simp [hm0.ne']
    rw [hz, hrest]
  have hW₂ : 0 < totalWeight w₂ := by rw [hW₂_eq]; exact hm0
  have hW₁ : 0 < totalWeight w₁ := by rw [hW₁_eq]; linarith
  have hsub : ∀ a, w₂ a = 0 ∨ w₂ a = w₁ a := fun a => by
    by_cases ha : a = z0
    · right; simp [w₂, w₁, ha]
    · left; simp [w₂, ha]
  have hM₂ : moment w₂ t = m ^ t := by
    rw [moment_eq_sum, Finset.sum_eq_single z0]
    · simp [w₂]
    · intro b _ hb; simp [w₂, hb, Real.zero_rpow ht0.ne']
    · intro h; exact absurd (Finset.mem_univ z0) h
  have hM₁ : moment w₁ t = m ^ t + c * m ^ (1 - t) := by
    rw [moment_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz : (w₁ z0) ^ t = m ^ t := by simp [w₁]
    have hrest : ∑ a ∈ Finset.univ.erase z0, (w₁ a) ^ t = c * m ^ (1 - t) := by
      have hcongr : ∑ a ∈ Finset.univ.erase z0, (w₁ a) ^ t =
          ∑ _a ∈ Finset.univ.erase z0, (c / m ^ t) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hne : a ≠ z0 := (Finset.mem_erase.mp ha).1
        simp only [w₁, hne, ↓reduceIte]
        rw [Real.div_rpow hct.le hm0.le t, ← Real.rpow_mul hc0.le,
          one_div_mul_cancel ht0.ne', Real.rpow_one]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ z0),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      change m * (c / m ^ t) = c * m ^ (1 - t)
      rw [Real.rpow_sub hm0, Real.rpow_one]
      ring
    rw [hz, hrest]
  have hgap : (1 + ε) * moment w₂ t < (1 - ε) * moment w₁ t := by
    rw [hM₂, hM₁]
    have hmt : 0 < m ^ t := Real.rpow_pos_of_pos hm0 t
    have hpow_ge : m ^ t ≤ m ^ (1 - t) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have hM₁_ge : (1 + c) * m ^ t ≤ m ^ t + c * m ^ (1 - t) := by nlinarith
    have h1c : (1 - ε) * (1 + c) = 1 + 2 * ε := by
      dsimp only [c]
      field_simp [(by linarith : (1 : ℝ) - ε ≠ 0)]
      ring
    nlinarith
  have hlb := propSample_subset_lower_bound hw₂ hw₁ hW₂ hW₁ hsub hgap hbound
    (isMomentEstimator_iff.mp hest w₂ hw₂ hW₂) (isMomentEstimator_iff.mp hest w₁ hw₁ hW₁)
  set p : ℝ := c ^ (1 / t) / (m + c ^ (1 / t))
  have hp0 : 0 < p := by positivity
  have hp_le_div : p ≤ c ^ (1 / t) / m :=
    div_le_div_of_nonneg_left hct.le hm0 (by linarith)
  have hp1 : p ≤ 1 / 2 := by
    have : c ^ (1 / t) / m ≤ 1 / 2 := by
      rw [div_le_iff₀ hm0]
      linarith
    exact hp_le_div.trans this
  have hratio : totalWeight w₂ / totalWeight w₁ = 1 - p := by
    rw [hW₂_eq, hW₁_eq]
    dsimp only [p]
    field_simp [(by linarith : m + c ^ (1 / t) ≠ 0)]
    ring
  rw [hratio] at hlb
  have hq := query_lower_of_ratio_pow_le hp0 hp1 (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1 / 2) hlb
  have hodds : (1 - (1 / 3 : ℝ)) / (1 / 3 : ℝ) = 2 := by norm_num
  rw [hodds] at hq
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc (Real.log 2 / (2 * c ^ (1 / t))) * m
      = Real.log 2 / (2 * (c ^ (1 / t) / m)) := by field_simp [hct.ne', hm0.ne']
    _ ≤ Real.log 2 / (2 * p) :=
        div_le_div_of_nonneg_left hlog2 (by positivity) (by linarith)
    _ ≤ (q : ℝ) := hq

/-- Uniform-constant corollary of Theorem 1.4 / Theorem 7.2 (`main.tex:160, 432`): for all
`0 < t ≤ 1/2`, `ε ∈ (0, 1/4]`, and `n ≥ 3`, every `(ε, 1/3)`-estimator requires at least
`(ln 2 / 3) * n` proportional samples. -/
theorem theorem_lower_t_le_half_uniform {t ε : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) {n q : ℕ} (hn : 3 ≤ n)
    {alg : ProbOracleComp (PropSampleSpec n) ℝ}
    (hbound : ProbOracleComp.IsQueryBounded alg q)
    (hest : IsMomentEstimator n t ε (1 / 3) alg) :
    (Real.log 2 / 3) * (n : ℝ) ≤ (q : ℝ) := by
  have hc_le_one : 3 * ε / (1 - ε) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hct_le : (3 * ε / (1 - ε)) ^ (1 / t) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (by linarith) (by linarith)) hc_le_one (by positivity)
  have hct_pos : 0 < (3 * ε / (1 - ε)) ^ (1 / t) :=
    Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) (1 / t)
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmain := theorem_lower_t_le_half ht0 ht1 hε0 (by linarith) (by omega)
    (by linarith) hbound hest
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : Real.log 2 / 2 ≤ Real.log 2 / (2 * (3 * ε / (1 - ε)) ^ (1 / t)) :=
    div_le_div_of_nonneg_left hlog2 (by positivity) (by linarith)
  calc (Real.log 2 / 3) * (n : ℝ)
      ≤ (Real.log 2 / 2) * ((n : ℝ) - 1) := by nlinarith
    _ ≤ (Real.log 2 / (2 * (3 * ε / (1 - ε)) ^ (1 / t))) * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
    _ ≤ (q : ℝ) := hmain

/-! ### Theorem 1.6 & Theorem 6.2: Moment-Density Lower Bound (`main.tex:191, 374`) -/

/-- Witness showing that the paper's fractional parameter `n₂` in Section 6 (`main.tex:381`)
is strictly less than `1` for all `n ≥ 1`, `t > 1`, and `ε ∈ (0, 1/3)`. -/
theorem paper_char_lower_n2_lt_one {n : ℕ} {t ε : ℝ} (hn : 1 ≤ n) (ht : 1 < t)
    (hε0 : 0 < ε) (hε3 : ε < 1 / 3) :
    let e : ℝ := (3 * ε) ^ ((2 * t - 1) / (t - 1))
    let n₂ : ℝ := (n : ℝ) * e / ((n : ℝ) + e)
    0 < n₂ ∧ n₂ < 1 := by
  intro e n₂
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : 0 < (2 * t - 1) / (t - 1) := div_pos (by linarith) (by linarith)
  have he0 : 0 < e := Real.rpow_pos_of_pos (by linarith) _
  have he1 : e < 1 := Real.rpow_lt_one (by linarith) (by linarith) hexp
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]
  nlinarith

private def charLowerW1 (n₁ : ℕ) (d₂ : ℝ) : Fin (n₁ + 5) → ℝ :=
  fun a => if a.1 < n₁ then 1 else d₂

private def charLowerW2 (n₁ : ℕ) (d₂ : ℝ) : Fin (n₁ + 5) → ℝ :=
  fun a => if a.1 < n₁ then 1 else if a.1 = n₁ then d₂ else 0

private lemma fin_add_five_card_lt (n₁ : ℕ) :
    #(Finset.univ.filter fun a : Fin (n₁ + 5) => a.1 < n₁) = n₁ := by
  let emb : Fin n₁ ↪ Fin (n₁ + 5) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun a b hab => Fin.ext (congr_arg (@Fin.val (n₁ + 5)) hab)⟩
  have hbij : (Finset.univ.filter fun a : Fin (n₁ + 5) => a.1 < n₁) = Finset.univ.map emb := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    constructor
    · intro h; exact ⟨⟨a.1, h⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.2
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma fin_add_five_card_ge (n₁ : ℕ) :
    #(Finset.univ.filter fun a : Fin (n₁ + 5) => ¬(a.1 < n₁)) = 5 := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n₁ + 5))))
    (p := fun a : Fin (n₁ + 5) => a.1 < n₁)
  rw [Finset.card_univ, Fintype.card_fin, fin_add_five_card_lt] at hsum
  omega

private lemma fin_add_five_sum_split {n₁ : ℕ} (f : Fin (n₁ + 5) → ℝ) (v1 v2 : ℝ)
    (h1 : ∀ a : Fin (n₁ + 5), a.1 < n₁ → f a = v1)
    (h2 : ∀ a : Fin (n₁ + 5), ¬(a.1 < n₁) → f a = v2) :
    ∑ a : Fin (n₁ + 5), f a = (n₁ : ℝ) * v1 + 5 * v2 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin (n₁ + 5) => a.1 < n₁) f]
  have s1 : ∑ a ∈ Finset.univ.filter (fun a : Fin (n₁ + 5) => a.1 < n₁), f a = (n₁ : ℝ) * v1 := by
    rw [Finset.sum_congr rfl fun a ha => h1 a (Finset.mem_filter.mp ha).2,
      Finset.sum_const, nsmul_eq_mul, fin_add_five_card_lt]
  have s2 : ∑ a ∈ Finset.univ.filter (fun a : Fin (n₁ + 5) => ¬(a.1 < n₁)), f a = 5 * v2 := by
    rw [Finset.sum_congr rfl fun a ha => h2 a (Finset.mem_filter.mp ha).2,
      Finset.sum_const, nsmul_eq_mul, fin_add_five_card_ge]
    norm_num
  rw [s1, s2]

private lemma fin_add_five_sum_split₂ {n₁ : ℕ} (f : Fin (n₁ + 5) → ℝ) (v1 v2 : ℝ)
    (h1 : ∀ a : Fin (n₁ + 5), a.1 < n₁ → f a = v1)
    (h2 : f ⟨n₁, by omega⟩ = v2)
    (h3 : ∀ a : Fin (n₁ + 5), ¬(a.1 < n₁) → a.1 ≠ n₁ → f a = 0) :
    ∑ a : Fin (n₁ + 5), f a = (n₁ : ℝ) * v1 + v2 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin (n₁ + 5) => a.1 < n₁) f]
  have s1 : ∑ a ∈ Finset.univ.filter (fun a : Fin (n₁ + 5) => a.1 < n₁), f a = (n₁ : ℝ) * v1 := by
    rw [Finset.sum_congr rfl fun a ha => h1 a (Finset.mem_filter.mp ha).2,
      Finset.sum_const, nsmul_eq_mul, fin_add_five_card_lt]
  have s2 : ∑ a ∈ Finset.univ.filter (fun a : Fin (n₁ + 5) => ¬(a.1 < n₁)), f a = v2 := by
    rw [Finset.sum_eq_single (⟨n₁, by omega⟩ : Fin (n₁ + 5))]
    · exact h2
    · intro a ha hne
      exact h3 a (Finset.mem_filter.mp ha).2 (fun h => hne (Fin.ext h))
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hnot
  rw [s1, s2]

private lemma charLower_eval {n₁ : ℕ} {d₂ t ε : ℝ} (hn₁ : 0 < n₁) (ht : 1 < t)
    (hd₂_gt : 1 < d₂) (hd₂_pow : d₂ ^ t = 2 * ε * (n₁ : ℝ)) :
    totalWeight (charLowerW1 n₁ d₂) = (n₁ : ℝ) + 5 * d₂ ∧
      totalWeight (charLowerW2 n₁ d₂) = (n₁ : ℝ) + d₂ ∧
      moment (charLowerW1 n₁ d₂) t = (1 + 10 * ε) * (n₁ : ℝ) ∧
      moment (charLowerW2 n₁ d₂) t = (1 + 2 * ε) * (n₁ : ℝ) ∧
      momentDensity (charLowerW1 n₁ d₂) t = (d₂ ^ (t - 1) + 10 * ε) / (1 + 10 * ε) ∧
      momentDensity (charLowerW2 n₁ d₂) t = (d₂ ^ (t - 1) + 2 * ε) / (1 + 2 * ε) := by
  have ht0 : 0 < t := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hw₁ : ∀ a, 0 ≤ charLowerW1 n₁ d₂ a := fun a => by
    dsimp only [charLowerW1]; split_ifs <;> linarith
  have hw₂ : ∀ a, 0 ≤ charLowerW2 n₁ d₂ a := fun a => by
    dsimp only [charLowerW2]; split_ifs <;> linarith
  have hW₁_eq : totalWeight (charLowerW1 n₁ d₂) = (n₁ : ℝ) + 5 * d₂ := by
    rw [totalWeight_eq_sum]
    simpa using fin_add_five_sum_split (charLowerW1 n₁ d₂) 1 d₂
      (fun a ha => by simp [charLowerW1, ha]) (fun a ha => by simp [charLowerW1, ha])
  have hW₂_eq : totalWeight (charLowerW2 n₁ d₂) = (n₁ : ℝ) + d₂ := by
    rw [totalWeight_eq_sum]
    simpa using fin_add_five_sum_split₂ (charLowerW2 n₁ d₂) 1 d₂
      (fun a ha => by simp [charLowerW2, ha])
      (by simp [charLowerW2])
      (fun a ha hne => by simp [charLowerW2, ha, hne])
  have hW₁ : 0 < totalWeight (charLowerW1 n₁ d₂) := by rw [hW₁_eq]; positivity
  have hW₂ : 0 < totalWeight (charLowerW2 n₁ d₂) := by rw [hW₂_eq]; positivity
  have hM₁_eq : moment (charLowerW1 n₁ d₂) t = (1 + 10 * ε) * (n₁ : ℝ) := by
    rw [moment_eq_sum]
    have hs := fin_add_five_sum_split (fun a => (charLowerW1 n₁ d₂ a) ^ t) 1 (d₂ ^ t)
      (fun a ha => by simp [charLowerW1, ha]) (fun a ha => by simp [charLowerW1, ha])
    rw [hs, hd₂_pow]
    ring
  have hM₂_eq : moment (charLowerW2 n₁ d₂) t = (1 + 2 * ε) * (n₁ : ℝ) := by
    rw [moment_eq_sum]
    have hs := fin_add_five_sum_split₂ (fun a => (charLowerW2 n₁ d₂ a) ^ t) 1 (d₂ ^ t)
      (fun a ha => by simp [charLowerW2, ha])
      (by simp [charLowerW2])
      (fun a ha hne => by simp [charLowerW2, ha, hne, Real.zero_rpow ht0.ne'])
    rw [hs, hd₂_pow]
    ring
  have hd₂_mul : d₂ ^ (t - 1) * d₂ = 2 * ε * (n₁ : ℝ) := by
    rw [← Real.rpow_add_one hd₂_pos.ne', sub_add_cancel, hd₂_pow]
  have hρ₁_eq : momentDensity (charLowerW1 n₁ d₂) t = (d₂ ^ (t - 1) + 10 * ε) / (1 + 10 * ε) := by
    obtain ⟨a₀, -, hmax, hρeq⟩ := momentDensity_eq_max_mul hw₁ hW₁ ht
    have ha₀_eq : charLowerW1 n₁ d₂ a₀ = d₂ := by
      apply le_antisymm
      · dsimp only [charLowerW1]; split_ifs <;> linarith
      · simpa [charLowerW1] using hmax ⟨n₁, by omega⟩
    rw [hρeq, ha₀_eq, hW₁_eq, hM₁_eq]
    have hnum : ((n₁ : ℝ) + 5 * d₂) * d₂ ^ (t - 1) = (d₂ ^ (t - 1) + 10 * ε) * (n₁ : ℝ) := by
      have h5 : 5 * d₂ * d₂ ^ (t - 1) = 10 * ε * (n₁ : ℝ) := by
        rw [mul_assoc, mul_comm d₂, hd₂_mul]; ring
      linarith
    rw [← mul_div_assoc, mul_comm (d₂ ^ (t - 1)), hnum, mul_div_mul_right _ _ hn₁_pos.ne']
  have hρ₂_eq : momentDensity (charLowerW2 n₁ d₂) t = (d₂ ^ (t - 1) + 2 * ε) / (1 + 2 * ε) := by
    obtain ⟨a₀, -, hmax, hρeq⟩ := momentDensity_eq_max_mul hw₂ hW₂ ht
    have ha₀_eq : charLowerW2 n₁ d₂ a₀ = d₂ := by
      apply le_antisymm
      · dsimp only [charLowerW2]; split_ifs <;> linarith
      · simpa [charLowerW2] using hmax ⟨n₁, by omega⟩
    rw [hρeq, ha₀_eq, hW₂_eq, hM₂_eq]
    have hnum : ((n₁ : ℝ) + d₂) * d₂ ^ (t - 1) = (d₂ ^ (t - 1) + 2 * ε) * (n₁ : ℝ) := by
      have h1 : d₂ * d₂ ^ (t - 1) = 2 * ε * (n₁ : ℝ) := by rw [mul_comm, hd₂_mul]
      linarith
    rw [← mul_div_assoc, mul_comm (d₂ ^ (t - 1)), hnum, mul_div_mul_right _ _ hn₁_pos.ne']
  exact ⟨hW₁_eq, hW₂_eq, hM₁_eq, hM₂_eq, hρ₁_eq, hρ₂_eq⟩

private lemma charLower_step {n₁ : ℕ} {d₂ t ρ ε δ : ℝ} (hn₁ : 0 < n₁) (ht : 1 < t)
    (hρ : 8 ≤ ρ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (hδ0 : 0 < δ) (hδ3 : δ ≤ 1 / 3)
    (hd₂_gt : 1 < d₂) (hd₂_pow : d₂ ^ t = 2 * ε * (n₁ : ℝ))
    (hd₂_tm1_ge : ρ / 2 ≤ d₂ ^ (t - 1)) (hd₂_tm1_le : d₂ ^ (t - 1) ≤ ρ)
    (alg : ProbOracleComp (PropSampleSpec (n₁ + 5)) ℝ) (q : ℕ)
    (hbound : ProbOracleComp.IsQueryBounded alg q)
    (hest : IsMomentEstimatorOn (n₁ + 5)
      (fun w => ρ / 8 ≤ momentDensity w t ∧ momentDensity w t ≤ ρ) t ε δ alg) :
    (ρ * Real.log (1 / δ)) / (64 * ε) ≤ (q : ℝ) := by
  have hd₂_pos : 0 < d₂ := by linarith
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  obtain ⟨hW₁_eq, hW₂_eq, hM₁_eq, hM₂_eq, hρ₁_eq, hρ₂_eq⟩ :=
    charLower_eval hn₁ ht hd₂_gt hd₂_pow
  have hw₁ : ∀ a, 0 ≤ charLowerW1 n₁ d₂ a := fun a => by
    dsimp only [charLowerW1]; split_ifs <;> linarith
  have hw₂ : ∀ a, 0 ≤ charLowerW2 n₁ d₂ a := fun a => by
    dsimp only [charLowerW2]; split_ifs <;> linarith
  have hW₁ : 0 < totalWeight (charLowerW1 n₁ d₂) := by rw [hW₁_eq]; positivity
  have hW₂ : 0 < totalWeight (charLowerW2 n₁ d₂) := by rw [hW₂_eq]; positivity
  have hρ₁_mem : ρ / 8 ≤ momentDensity (charLowerW1 n₁ d₂) t ∧
      momentDensity (charLowerW1 n₁ d₂) t ≤ ρ := by
    rw [hρ₁_eq]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 + 10 * ε ≤ 4) (by linarith : 0 ≤ ρ)
      linarith
    · rw [div_le_iff₀ (by linarith)]
      have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ ρ) (by linarith : 0 ≤ 10 * ε)
      linarith
  have hρ₂_mem : ρ / 8 ≤ momentDensity (charLowerW2 n₁ d₂) t ∧
      momentDensity (charLowerW2 n₁ d₂) t ≤ ρ := by
    rw [hρ₂_eq]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 + 2 * ε ≤ 4) (by linarith : 0 ≤ ρ)
      linarith
    · rw [div_le_iff₀ (by linarith)]
      have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ ρ) (by linarith : 0 ≤ 2 * ε)
      linarith
  have hsub :
      ∀ a, charLowerW2 n₁ d₂ a = 0 ∨ charLowerW2 n₁ d₂ a = charLowerW1 n₁ d₂ a := fun a => by
    dsimp only [charLowerW2, charLowerW1]; split_ifs <;> simp
  have hgap : (1 + ε) * moment (charLowerW2 n₁ d₂) t < (1 - ε) * moment (charLowerW1 n₁ d₂) t := by
    rw [hM₂_eq, hM₁_eq, ← mul_assoc, ← mul_assoc]
    have hpos : 0 < 6 * ε * (1 - 2 * ε) := mul_pos (by linarith) (by linarith)
    exact mul_lt_mul_of_pos_right (by linarith) hn₁_pos
  have hlb := propSample_subset_lower_bound hw₂ hw₁ hW₂ hW₁ hsub hgap hbound
    (isMomentEstimatorOn_iff.mp hest _ hw₂ hW₂ hρ₂_mem)
    (isMomentEstimatorOn_iff.mp hest _ hw₁ hW₁ hρ₁_mem)
  set p : ℝ := 4 * d₂ / ((n₁ : ℝ) + 5 * d₂)
  have hp0 : 0 < p := by positivity
  have hp_le : p ≤ 16 * ε / ρ := by
    have hd₂_mul : d₂ ^ (t - 1) * d₂ = 2 * ε * (n₁ : ℝ) := by
      rw [← Real.rpow_add_one hd₂_pos.ne', sub_add_cancel, hd₂_pow]
    have h1 : p ≤ 4 * d₂ / (n₁ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn₁_pos (by linarith)
    have h2 : 4 * d₂ / (n₁ : ℝ) = 8 * ε / d₂ ^ (t - 1) := by
      have hd₂_tm1_pos : 0 < d₂ ^ (t - 1) := by linarith
      field_simp [hn₁_pos.ne', hd₂_tm1_pos.ne']
      linarith [hd₂_mul]
    have h3 : 8 * ε / d₂ ^ (t - 1) ≤ 16 * ε / ρ := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left hd₂_tm1_ge (by positivity : (0 : ℝ) ≤ 16 * ε)
      linarith
    linarith
  have hp1 : p ≤ 1 / 2 := hp_le.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hratio : totalWeight (charLowerW2 n₁ d₂) / totalWeight (charLowerW1 n₁ d₂) = 1 - p := by
    rw [hW₂_eq, hW₁_eq]
    dsimp only [p]
    field_simp [(by positivity : (n₁ : ℝ) + 5 * d₂ ≠ 0)]
    ring
  rw [hratio] at hlb
  have hq := query_lower_of_ratio_pow_le hp0 hp1 hδ0 (by linarith) hlb
  have hlog_odds := half_log_inv_le_log_odds hδ0 hδ3
  have hlog_nonneg : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  calc (ρ * Real.log (1 / δ)) / (64 * ε)
      = ((1 / 2 : ℝ) * Real.log (1 / δ)) / (2 * (16 * ε / ρ)) := by
        field_simp [(by linarith : ρ ≠ 0), hε0.ne']
        ring
    _ ≤ ((1 / 2 : ℝ) * Real.log (1 / δ)) / (2 * p) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ ≤ Real.log ((1 - δ) / δ) / (2 * p) :=
        div_le_div_of_nonneg_right hlog_odds (by positivity)
    _ ≤ (q : ℝ) := hq

/-- **Theorem 1.6 / Theorem 6.2 (`thm:char-lower`, `main.tex:191, 374`)**: for any `t > 1`,
`ρ ≥ 8`, `ε ∈ (0, 1/4)`, and `δ ∈ (0, 1/3]`, there exists a valid integer size `n` such that every
adaptive randomized `(ε, δ)`-estimator succeeding on instances with moment-density in
`[ρ / 8, ρ]` requires at least `(ρ * ln (1 / δ)) / (64 * ε) = Ω(ρ · ln (1 / δ) / ε)` proportional
samples. -/
theorem theorem_char_lower {t ρ ε δ : ℝ} (ht : 1 < t) (hρ : 8 ≤ ρ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (hδ0 : 0 < δ) (hδ3 : δ ≤ 1 / 3) :
    ∃ n : ℕ, 15 ≤ n ∧
      ∀ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
        ProbOracleComp.IsQueryBounded alg q →
        IsMomentEstimatorOn n
          (fun w => ρ / 8 ≤ momentDensity w t ∧ momentDensity w t ≤ ρ) t ε δ alg →
        (ρ * Real.log (1 / δ)) / (64 * ε) ≤ (q : ℝ) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  let target : ℝ := ρ ^ (t / (t - 1)) / (2 * ε)
  have hρ_pow_ge : ρ ≤ ρ ^ (t / (t - 1)) := by
    have hge1 : 1 ≤ t / (t - 1) := (one_le_div ht1).mpr (by linarith)
    calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ (t / (t - 1)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hge1
  have htarget_ge : 16 ≤ target := by
    dsimp only [target]
    rw [le_div_iff₀ (by positivity)]
    linarith
  let n₁ : ℕ := Nat.floor target
  have hn₁_ge_nat : 16 ≤ n₁ := Nat.le_floor htarget_ge
  have hn₁_le : (n₁ : ℝ) ≤ target := Nat.floor_le (by linarith)
  have hn₁_gt : target - 1 < (n₁ : ℝ) := Nat.sub_one_lt_floor target
  have hn₁_ge_half : target / 2 ≤ (n₁ : ℝ) := by linarith
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by
    have : (16 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁_ge_nat
    linarith
  let d₂ : ℝ := (2 * ε * (n₁ : ℝ)) ^ (1 / t)
  have hd₂_pos : 0 < d₂ := Real.rpow_pos_of_pos (by positivity) (1 / t)
  have hd₂_pow_t : d₂ ^ t = 2 * ε * (n₁ : ℝ) := by
    dsimp only [d₂]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ht0.ne', Real.rpow_one]
  have hd₂_tm1_eq : d₂ ^ (t - 1) = (2 * ε * (n₁ : ℝ)) ^ ((t - 1) / t) := by
    dsimp only [d₂]
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hd₂_tm1_le : d₂ ^ (t - 1) ≤ ρ := by
    rw [hd₂_tm1_eq]
    have hmul : 2 * ε * (n₁ : ℝ) ≤ ρ ^ (t / (t - 1)) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hn₁_le
      linarith
    calc (2 * ε * (n₁ : ℝ)) ^ ((t - 1) / t)
        ≤ (ρ ^ (t / (t - 1))) ^ ((t - 1) / t) :=
          Real.rpow_le_rpow (by positivity) hmul (by positivity)
      _ = ρ := by
          rw [← Real.rpow_mul (by linarith)]
          have hexp : (t / (t - 1)) * ((t - 1) / t) = 1 := by field_simp [ht1.ne', ht0.ne']
          rw [hexp, Real.rpow_one]
  have hd₂_tm1_ge : ρ / 2 ≤ d₂ ^ (t - 1) := by
    rw [hd₂_tm1_eq]
    have hmul : (1 / 2 : ℝ) * ρ ^ (t / (t - 1)) ≤ 2 * ε * (n₁ : ℝ) := by
      have h1 : target / 2 = (1 / 2) * ρ ^ (t / (t - 1)) / (2 * ε) := by
        dsimp only [target]; ring
      rw [h1] at hn₁_ge_half
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hn₁_ge_half
      linarith
    have hhalf_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((t - 1) / t) := by
      have hexp_le : (t - 1) / t ≤ 1 := (div_le_one ht0).mpr (by linarith)
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ ((t - 1) / t) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
    calc ρ / 2 = (1 / 2 : ℝ) * ρ := by ring
      _ ≤ (1 / 2 : ℝ) ^ ((t - 1) / t) * ρ := mul_le_mul_of_nonneg_right hhalf_pow (by linarith)
      _ = (1 / 2 : ℝ) ^ ((t - 1) / t) * (ρ ^ (t / (t - 1))) ^ ((t - 1) / t) := by
          rw [← Real.rpow_mul (by linarith)]
          have hexp : (t / (t - 1)) * ((t - 1) / t) = 1 := by field_simp [ht1.ne', ht0.ne']
          rw [hexp, Real.rpow_one]
      _ = ((1 / 2 : ℝ) * ρ ^ (t / (t - 1))) ^ ((t - 1) / t) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ (2 * ε * (n₁ : ℝ)) ^ ((t - 1) / t) :=
          Real.rpow_le_rpow (by positivity) hmul (by positivity)
  have hd₂_gt_one : 1 < d₂ := by
    by_contra hle
    push Not at hle
    have : d₂ ^ (t - 1) ≤ 1 := Real.rpow_le_one hd₂_pos.le hle ht1.le
    linarith
  exact ⟨n₁ + 5, by omega, fun alg q hbound hest =>
    charLower_step (by omega) ht hρ hε0 hε4 hδ0 hδ3 hd₂_gt_one hd₂_pow_t
      hd₂_tm1_ge hd₂_tm1_le alg q hbound hest⟩

/-- Corollary of Theorem 1.6 / Theorem 6.2 covering all `ρ ≥ 1` on instances with moment-density
`ρ' = O(ρ)` (`ρ ≤ ρ' ≤ 8 * ρ`, matching `main.tex:376`). -/
theorem theorem_char_lower_all_rho {t ρ ε δ : ℝ} (ht : 1 < t) (hρ : 1 ≤ ρ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (hδ0 : 0 < δ) (hδ3 : δ ≤ 1 / 3) :
    ∃ n : ℕ, 15 ≤ n ∧
      ∀ (alg : ProbOracleComp (PropSampleSpec n) ℝ) (q : ℕ),
        ProbOracleComp.IsQueryBounded alg q →
        IsMomentEstimatorOn n
          (fun w => ρ ≤ momentDensity w t ∧ momentDensity w t ≤ 8 * ρ) t ε δ alg →
        (ρ * Real.log (1 / δ)) / (8 * ε) ≤ (q : ℝ) := by
  obtain ⟨n, hn, hmain⟩ := theorem_char_lower ht (by linarith : 8 ≤ 8 * ρ) hε0 hε4 hδ0 hδ3
  refine ⟨n, hn, fun alg q hbound hest => ?_⟩
  have h1 := hmain alg q hbound (hest.mono fun w hρw => ⟨by linarith [hρw.1], hρw.2⟩)
  have hrew : 8 * ρ * Real.log (1 / δ) / (64 * ε) = ρ * Real.log (1 / δ) / (8 * ε) := by ring
  linarith

end Papers.arxiv_2502_15333
