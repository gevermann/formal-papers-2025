module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Papers.arxiv_2509_26248.BiasedKKL
import TauCeti.Probability.McDiarmid.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive Polynomial Threshold Polymorphisms (§3)

This module formalizes Section 3 (`s.positive_polynomials.tex`) of the paper unconditionally under
standard Lean axioms:

## Main results

* `lemma_similar_coeffs_small_shapley`: Lemma 3.7 (`s.positive_polynomials.tex:85-90`) —
  normalized positive degree-`≤ k` representations with nearly uniform coefficients per degree
  layer have uniformly small Shapley values.
* `theorem_mcdiarmid`: Theorem 3.8 (`s.positive_polynomials.tex:146-152`) — McDiarmid's bounded
  differences inequality, proved via `TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences`.
* `proposition_regularity_gives_thresholds`: Proposition 3.4 (`s.positive_polynomials.tex:56-58`) —
  every minion `M ⊆ PTF_k^+` (`k ≥ 1`) satisfying the `k`-regularity condition contains threshold
  functions of arbitrarily large arities.
* `lemma_exists_heavy_set`: Lemma 3.11 (`s.positive_polynomials.tex:208-210`) — if `M` fails
  `k`-regularity with witness `ε > 0`, every `f ∈ M` has a `(k, ε / 2)`-heavy set of size at most
  `4 k / ε²`.
* `proposition_irregularity_layeredChoice`: Proposition 3.9 (`s.positive_polynomials.tex:192-194`)
  — every minion `M ⊆ PTF_k^+` (`k ≥ 1`) failing the `k`-regularity condition satisfies the
  layered choice condition.
-/

public section

namespace Papers.arxiv_2509_26248

open Finset MeasureTheory ProbabilityTheory Cslib.Logic.PL Cslib.BitString
open scoped BigOperators NNReal ENNReal

/-! ### Induced multilinear polynomial under a minor map -/

/-- The multilinear polynomial `R` induced from `Q` by a minor map `π : Fin n → Fin m`, given by
`R(S) = ∑ {T ⊆ Fin n | T.image π = S} Q(T)` (`s.positive_polynomials.tex:165, 244`). -/
def inducedPoly {n m : ℕ} (Q : MultilinearPoly n) (π : Fin n → Fin m) : MultilinearPoly m :=
  fun S ↦ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.image π = S), Q T

private theorem polyEval_inducedPoly {n m : ℕ} (Q : MultilinearPoly n) (π : Fin n → Fin m)
    (x : Fin m → Bool) :
    polyEval (inducedPoly Q π) x = polyEval Q (x ∘ π) := by
  simp only [polyEval_eq_sum, inducedPoly]
  simp_rw [Finset.sum_mul]
  have hpart :
      ∑ S : Finset (Fin m), ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.image π = S),
        Q T * ∏ j ∈ S, bitVal ℝ (x j) =
      ∑ T : Finset (Fin n), Q T * ∏ j ∈ T.image π, bitVal ℝ (x j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : Finset (Fin n) ↦ T.image π)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T hT ↦ ?_
    rw [(Finset.mem_filter.1 hT).2]
  rw [hpart]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  by_cases hall : ∀ i ∈ T, x (π i) = true
  · have h1 : ∏ j ∈ T.image π, bitVal ℝ (x j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        simp [hall i hi, bitVal]
    have h2 : ∏ i ∈ T, bitVal ℝ ((x ∘ π) i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [hall i hi, bitVal]
    rw [h1, h2]
  · push Not at hall
    obtain ⟨i, hiT, hxi⟩ := hall
    have hxif : x (π i) = false := Bool.eq_false_iff.2 hxi
    have h1 : ∏ j ∈ T.image π, bitVal ℝ (x j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_image_of_mem π hiT) (by simp [hxif, bitVal])
    have h2 : ∏ i' ∈ T, bitVal ℝ ((x ∘ π) i') = 0 :=
      Finset.prod_eq_zero hiT (by simp [hxif, bitVal])
    rw [h1, h2]

private theorem isNormalizedPosRep_inducedPoly {k n m : ℕ} {f : (Fin n → Bool) → Bool}
    {Q : MultilinearPoly n} {t : ℝ} (hrep : IsNormalizedPosRep k f Q t) (π : Fin n → Fin m) :
    IsNormalizedPosRep k (minor f π) (inducedPoly Q π) t := by
  obtain ⟨hub, hpos, hnorm, hdeg, ht, hfeq⟩ := isNormalizedPosRep_iff.1 hrep
  have hQnn : ∀ T, 0 ≤ Q T := fun T ↦ by
    by_cases hT : T = ∅
    · subst hT; rw [isUnbiased_iff.1 hub]
    · exact isPositivePoly_iff.1 hpos T hT
  refine isNormalizedPosRep_iff.2 ⟨?_, ?_, ?_, ?_, ht, ?_⟩
  · rw [isUnbiased_iff]
    unfold inducedPoly
    have hfil : Finset.univ.filter (fun T : Finset (Fin n) ↦ T.image π = ∅) = {∅} := by
      ext T; simp
    rw [hfil, Finset.sum_singleton, isUnbiased_iff.1 hub]
  · rw [isPositivePoly_iff]
    intro S _
    exact Finset.sum_nonneg fun T _ ↦ hQnn T
  · rw [isNormalized_iff]
    unfold inducedPoly
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
    exact isNormalized_iff.1 hnorm
  · rw [polyDegreeLE_iff]
    intro S hS
    unfold inducedPoly
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have himg : T.image π = S := (Finset.mem_filter.1 hT).2
    have hcard : S.card ≤ T.card := himg ▸ Finset.card_image_le
    exact polyDegreeLE_iff.1 hdeg T (lt_of_lt_of_le hS hcard)
  · funext x
    simp only [minor, hfeq, polyThreshold_apply, polyEval_inducedPoly]

private theorem isPositivePTF_monotone {k n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsPositivePTF k f) : Monotone f := by
  obtain ⟨Q, t, hub, hpos, _, _, rfl⟩ := isPositivePTF_iff.1 hf
  have hQnn : ∀ S, 0 ≤ Q S := fun S ↦ by
    by_cases hS : S = ∅
    · subst hS; rw [isUnbiased_iff.1 hub]
    · exact isPositivePoly_iff.1 hpos S hS
  intro x y hxy
  have heval_le : polyEval Q x ≤ polyEval Q y := by
    simp only [polyEval_eq_sum]
    refine Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left ?_ (hQnn S)
    refine Finset.prod_le_prod₀ (fun i _ ↦ by cases x i <;> simp [bitVal]) fun i _ ↦ ?_
    have := hxy i
    revert this; cases x i <;> cases y i <;> simp [bitVal]
  simp only [polyThreshold_apply]
  by_cases hx : t ≤ polyEval Q x
  · have hy : t ≤ polyEval Q y := hx.trans heval_le
    simp [hx, hy]
  · simp [hx]

/-! ### Lemma 3.7: Similar coefficients per degree layer imply small Shapley values -/

private theorem choose_ratio_ge_pow {c m ℓ k : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hkc : k ≤ c) (hcm : c ≤ m) (hm : 0 < m) :
    (((c - k : ℕ) : ℝ) / (m : ℝ)) ^ k ≤ (c.choose ℓ : ℝ) / (m.choose ℓ : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hbase_le1 : ((c - k : ℕ) : ℝ) / (m : ℝ) ≤ 1 :=
    (div_le_one hm_pos).2 (by exact_mod_cast (by omega : c - k ≤ m))
  have hpow_le : (((c - k : ℕ) : ℝ) / (m : ℝ)) ^ k ≤ (((c - k : ℕ) : ℝ) / (m : ℝ)) ^ ℓ :=
    pow_le_pow_of_le_one (by positivity) hbase_le1 hℓk
  refine hpow_le.trans ?_
  have hdesc_c : (c.choose ℓ : ℝ) * (ℓ.factorial : ℝ) =
      ∏ t ∈ Finset.range ℓ, ((c - t : ℕ) : ℝ) := by
    have h1 : c.choose ℓ * ℓ.factorial = c.descFactorial ℓ := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : ∀ r : ℕ, r ≤ c →
        (c.descFactorial r : ℝ) = ∏ t ∈ Finset.range r, ((c - t : ℕ) : ℝ) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega), mul_comm]
    rw [← Nat.cast_mul, h1, h2 ℓ (by omega)]
  have hdesc_m : (m.choose ℓ : ℝ) * (ℓ.factorial : ℝ) =
      ∏ t ∈ Finset.range ℓ, ((m - t : ℕ) : ℝ) := by
    have h1 : m.choose ℓ * ℓ.factorial = m.descFactorial ℓ := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : ∀ r : ℕ, r ≤ m →
        (m.descFactorial r : ℝ) = ∏ t ∈ Finset.range r, ((m - t : ℕ) : ℝ) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega), mul_comm]
    rw [← Nat.cast_mul, h1, h2 ℓ (by omega)]
  have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos ℓ)
  have hmch_pos : (0 : ℝ) < (m.choose ℓ : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hratio : (c.choose ℓ : ℝ) / (m.choose ℓ : ℝ) =
      ∏ t ∈ Finset.range ℓ, (((c - t : ℕ) : ℝ) / ((m - t : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, ← hdesc_c, ← hdesc_m, mul_div_mul_right _ _ hfac_pos.ne']
  rw [hratio]
  have hconst : (((c - k : ℕ) : ℝ) / (m : ℝ)) ^ ℓ =
      ∏ _t ∈ Finset.range ℓ, (((c - k : ℕ) : ℝ) / (m : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun t ht ↦ ?_
  have htlt : t < ℓ := Finset.mem_range.1 ht
  have hmt_pos : (0 : ℝ) < ((m - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - t)
  have hnum_le : ((c - k : ℕ) : ℝ) ≤ ((c - t : ℕ) : ℝ) := by
    exact_mod_cast (by omega : c - k ≤ c - t)
  have hden_le : ((m - t : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - t ≤ m)
  exact div_le_div₀ (by positivity) hnum_le hmt_pos hden_le

/-- **Lemma 3.7** (`s.positive_polynomials.tex:85-90`): for every `k ≥ 1` and `δ > 0`, there exist
`m ≥ 1` and `τ > 0` such that every `m`-ary function admitting a normalized positive degree-`≤ k`
representation whose coefficients on equal-size sets differ by at most `τ` has all Shapley values
at most `δ`. -/
theorem lemma_similar_coeffs_small_shapley {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (τ : ℝ), 1 ≤ m ∧ 0 < τ ∧
      ∀ (f : (Fin m → Bool) → Bool) (Q : MultilinearPoly m) (t : ℝ),
        IsNormalizedPosRep k f Q t →
        (∀ S T : Finset (Fin m), S.card = T.card → |Q S - Q T| ≤ τ) →
          ∀ i : Fin m, shapleyValue f i ≤ δ := by
  classical
  let M₀ : ℕ := max (Nat.ceil (3 / δ) + 1) (max (2 * k ^ 2 + 1) (k + 1))
  let m : ℕ := M₀ ^ (2 * k)
  let τ : ℝ := (k : ℝ) / ((m : ℝ) * (2 : ℝ) ^ (m + 1))
  have hM0_ge2 : 2 ≤ M₀ := by
    have : k + 1 ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hM0_gt_2k2 : 2 * k ^ 2 < M₀ := by
    have : 2 * k ^ 2 + 1 ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hM0_gt_k : k < M₀ := by
    have : k + 1 ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hM0_ge_delta : 3 / δ ≤ (M₀ : ℝ) := by
    have h1 : 3 / δ ≤ (Nat.ceil (3 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (3 / δ) : ℝ) ≤ (M₀ : ℝ) := by
      exact_mod_cast (show Nat.ceil (3 / δ) ≤ M₀ by
        have := le_max_left (Nat.ceil (3 / δ) + 1) (max (2 * k ^ 2 + 1) (k + 1)); omega)
    linarith
  have hm_ge2 : 2 ≤ m := by
    have h1 : M₀ ^ 1 ≤ M₀ ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at h1
    exact hM0_ge2.trans h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hτ_pos : 0 < τ := by positivity
  refine ⟨m, τ, by omega, hτ_pos, fun f Q t hrep hsim i ↦ ?_⟩
  obtain ⟨hub, hpos, hnorm, hdeg, _, hfeq⟩ := isNormalizedPosRep_iff.1 hrep
  have hQnn : ∀ S, 0 ≤ Q S := fun S ↦ by
    by_cases hS : S = ∅
    · subst hS; rw [isUnbiased_iff.1 hub]
    · exact isPositivePoly_iff.1 hpos S hS
  have hdiff_w : ∀ a b : Fin m, |coordWeight Q a - coordWeight Q b| ≤ (2 : ℝ) ^ m * τ := by
    intro a b
    let S_ab := Finset.univ.filter fun S : Finset (Fin m) ↦ a ∈ S ∧ b ∉ S
    let S_ba := Finset.univ.filter fun S : Finset (Fin m) ↦ b ∈ S ∧ a ∉ S
    let S_both := Finset.univ.filter fun S : Finset (Fin m) ↦ a ∈ S ∧ b ∈ S
    have hwa : coordWeight Q a = (∑ S ∈ S_ab, Q S) + ∑ S ∈ S_both, Q S := by
      rw [coordWeight_eq_sum]
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin m) ↦ b ∉ S)]
      congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;> ext S <;> simp [S_ab, S_both]
    have hwb : coordWeight Q b = (∑ S ∈ S_ba, Q S) + ∑ S ∈ S_both, Q S := by
      rw [coordWeight_eq_sum]
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset (Fin m) ↦ a ∉ S)]
      congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;> ext S <;>
        simp [S_ba, S_both, and_comm]
    have hbij : ∑ S ∈ S_ba, Q S = ∑ S ∈ S_ab, Q (insert b (S.erase a)) := by
      refine (Finset.sum_bij (fun S _ ↦ insert b (S.erase a)) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
      · intro S hS
        obtain ⟨haS, hbS⟩ := (Finset.mem_filter.1 hS).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self b _, ?_⟩
        intro ha'
        rcases Finset.mem_insert.1 ha' with rfl | hmem
        · exact hbS haS
        · exact (Finset.mem_erase.1 hmem).1 rfl
      · intro S₁ hS₁ S₂ hS₂ hEq
        obtain ⟨ha₁, hb₁⟩ := (Finset.mem_filter.1 hS₁).2
        obtain ⟨ha₂, hb₂⟩ := (Finset.mem_filter.1 hS₂).2
        have hab : a ≠ b := fun h ↦ hb₁ (h ▸ ha₁)
        ext r
        by_cases hra : r = a
        · subst hra; simp [ha₁, ha₂]
        · by_cases hrb : r = b
          · subst hrb; simp [hb₁, hb₂]
          · have hmem := Finset.ext_iff.1 hEq r
            simp only [Finset.mem_insert, Finset.mem_erase, hrb, hra, false_or, ne_eq,
              not_false_eq_true, true_and] at hmem
            exact hmem
      · intro T hT
        obtain ⟨hbT, haT⟩ := (Finset.mem_filter.1 hT).2
        have hab : a ≠ b := fun h ↦ haT (h ▸ hbT)
        refine ⟨insert a (T.erase b), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Finset.mem_insert_self a _, fun hb' ↦ ?_⟩, ?_⟩
        · rcases Finset.mem_insert.1 hb' with rfl | hmem
          · exact hab rfl
          · exact (Finset.mem_erase.1 hmem).1 rfl
        · ext r
          simp only [Finset.mem_insert, Finset.mem_erase]
          by_cases hrb : r = b
          · subst hrb; simp [hbT]
          · by_cases hra : r = a
            · subst hra; simp [haT, hrb]
            · simp [hra, hrb]
    rw [hwa, hwb, add_sub_add_right_eq_sub, hbij, ← Finset.sum_sub_distrib]
    calc |∑ S ∈ S_ab, (Q S - Q (insert b (S.erase a)))|
        ≤ ∑ S ∈ S_ab, |Q S - Q (insert b (S.erase a))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S ∈ S_ab, τ := Finset.sum_le_sum fun S hS ↦ by
          obtain ⟨haS, hbS⟩ := (Finset.mem_filter.1 hS).2
          have hcard : S.card = (insert b (S.erase a)).card := by
            rw [Finset.card_insert_of_notMem (fun h ↦ hbS (Finset.mem_erase.1 h).2),
              Finset.card_erase_of_mem haS, Nat.sub_add_cancel (Finset.card_pos.2 ⟨a, haS⟩)]
          exact hsim S _ hcard
      _ = (S_ab.card : ℝ) * τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ m * τ := by
          refine mul_le_mul_of_nonneg_right ?_ hτ_pos.le
          have hle : S_ab.card ≤ (Finset.univ : Finset (Finset (Fin m))).card :=
            Finset.card_le_univ S_ab
          rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hle
          exact_mod_cast hle
  have hw_le : coordWeight Q i ≤ (k : ℝ) / (m : ℝ) + (2 : ℝ) ^ m * τ := by
    have hsum_le : ∑ j : Fin m, coordWeight Q j ≤ (k : ℝ) := sum_coordWeight_le hub hpos hnorm hdeg
    have hex : ∃ j : Fin m, coordWeight Q j ≤ (k : ℝ) / (m : ℝ) := by
      by_contra hall
      push Not at hall
      have hgt : (k : ℝ) < ∑ j : Fin m, coordWeight Q j := by
        have hlt : ∑ _j : Fin m, ((k : ℝ) / (m : ℝ)) < ∑ j : Fin m, coordWeight Q j :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨i⟩) fun j _ ↦ hall j
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hm_pos.ne'] at hlt
        exact hlt
      linarith
    obtain ⟨j, hj⟩ := hex
    have hdiff := (abs_le.1 (hdiff_w i j)).2
    linarith
  have hex_layer : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ k ∧
      ∀ S : Finset (Fin m), S.card = ℓ →
        1 / ((k : ℝ) * (m.choose ℓ : ℝ)) - τ ≤ Q S := by
    have hsum_layers : ∑ ℓ ∈ Finset.Icc 1 k,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = ℓ), Q S = 1 := by
      rw [← isNormalized_iff.1 hnorm, ← Finset.sum_biUnion]
      · refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_
        by_cases hS0 : S = ∅
        · subst hS0; exact isUnbiased_iff.1 hub
        · have hposS : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS0)
          have hgt : k < S.card := by
            by_contra hle
            exact hnot (Finset.mem_biUnion.2 ⟨S.card, Finset.mem_Icc.2 ⟨hposS, not_lt.1 hle⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ S, rfl⟩⟩)
          exact polyDegreeLE_iff.1 hdeg S hgt
      · intro ℓ₁ _ ℓ₂ _ hne
        exact Finset.disjoint_left.2 fun S h1 h2 ↦
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have hex_l : ∃ ℓ ∈ Finset.Icc 1 k,
        1 / (k : ℝ) ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = ℓ), Q S := by
      by_contra hall
      push Not at hall
      have hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hk⟩⟩
      have hlt : ∑ ℓ ∈ Finset.Icc 1 k,
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = ℓ), Q S <
          ∑ _ℓ ∈ Finset.Icc 1 k, (1 / (k : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hne fun ℓ hℓ ↦ hall ℓ hℓ
      rw [hsum_layers, Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul,
        mul_one_div_cancel (by positivity : (k : ℝ) ≠ 0)] at hlt
      linarith
    obtain ⟨ℓ, hℓ_mem, hℓ_ge⟩ := hex_l
    obtain ⟨hℓ1, hℓk⟩ := Finset.mem_Icc.1 hℓ_mem
    have hℓm : ℓ ≤ m := by
      have : k < M₀ := hM0_gt_k
      have : M₀ ≤ m := by
        have h1 : M₀ ^ 1 ≤ M₀ ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        simpa [m] using h1
      omega
    have hcard_l : (Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = ℓ)).card =
      m.choose ℓ := by
      have : Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = ℓ) =
          Finset.powersetCard ℓ (Finset.univ : Finset (Fin m)) := by
        ext S; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hch_pos : (0 : ℝ) < (m.choose ℓ : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hℓm)
    have hex_T : ∃ T : Finset (Fin m), T.card = ℓ ∧ 1 / ((k : ℝ) * (m.choose ℓ : ℝ)) ≤ Q T := by
      by_contra hall
      push Not at hall
      have hne_l : (Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = ℓ)).Nonempty :=
        Finset.card_pos.1 (hcard_l ▸ Nat.choose_pos hℓm)
      have hlt : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = ℓ), Q S <
          ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = ℓ),
            (1 / ((k : ℝ) * (m.choose ℓ : ℝ))) :=
        Finset.sum_lt_sum_of_nonempty hne_l fun T hT ↦
          hall T (Finset.mem_filter.1 hT).2
      rw [Finset.sum_const, hcard_l, nsmul_eq_mul,
        show (m.choose ℓ : ℝ) * (1 / ((k : ℝ) * (m.choose ℓ : ℝ))) = 1 / (k : ℝ) by
          field_simp [hch_pos.ne', (by positivity : (k : ℝ) ≠ 0)]] at hlt
      linarith
    obtain ⟨T, hTcard, hTge⟩ := hex_T
    refine ⟨ℓ, hℓ1, hℓk, fun S hScard ↦ ?_⟩
    have hdiff := (abs_le.1 (hsim T S (hTcard.trans hScard.symm))).2
    linarith
  obtain ⟨ℓ, hℓ1, hℓk, hQ_layer⟩ := hex_layer
  let Rest := {r : Fin m // r ≠ i}
  have hRest_card : Fintype.card Rest = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eRest : Fin (m - 1) ≃ Rest := (Fintype.equivFinOfCardEq hRest_card).symm
  let insPerm (σ' : Equiv.Perm (Fin (m - 1))) (pos : Fin m) : Equiv.Perm (Fin m) :=
    Equiv.ofBijective
      (fun j : Fin m ↦
        if hj1 : j.1 < pos.1 then (eRest (σ' ⟨j.1, by omega⟩)).1
        else if hj2 : j.1 = pos.1 then i
        else (eRest (σ' ⟨j.1 - 1, by omega⟩)).1)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun j₁ j₂ h ↦ by
        by_cases h1 : j₁.1 < pos.1 <;> by_cases h2 : j₂.1 < pos.1
        · simp only [h1, h2, ↓reduceDIte] at h
          have heq := σ'.injective (eRest.injective (Subtype.ext h))
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · simp only [h1, h2, ↓reduceDIte] at h
          by_cases h2' : j₂.1 = pos.1
          · simp only [h2', ↓reduceDIte] at h
            exact absurd h (eRest _).2
          · simp only [h2', ↓reduceDIte] at h
            have heq := σ'.injective (eRest.injective (Subtype.ext h))
            have hv := congrArg Fin.val heq
            dsimp only at hv; omega
        · simp only [h1, h2, ↓reduceDIte] at h
          by_cases h1' : j₁.1 = pos.1
          · simp only [h1', ↓reduceDIte] at h
            exact absurd h.symm (eRest _).2
          · simp only [h1', ↓reduceDIte] at h
            have heq := σ'.injective (eRest.injective (Subtype.ext h))
            have hv := congrArg Fin.val heq
            dsimp only at hv; omega
        · simp only [h1, h2, ↓reduceDIte] at h
          by_cases h1' : j₁.1 = pos.1 <;> by_cases h2' : j₂.1 = pos.1
          · exact Fin.ext (by omega)
          · simp only [h1', h2', ↓reduceDIte] at h; exact absurd h.symm (eRest _).2
          · simp only [h1', h2', ↓reduceDIte] at h; exact absurd h (eRest _).2
          · simp only [h1', h2', ↓reduceDIte] at h
            have heq := σ'.injective (eRest.injective (Subtype.ext h))
            have hv := congrArg Fin.val heq
            dsimp only at hv
            exact Fin.ext (by omega), rfl⟩)
  have hins_i : ∀ σ' pos, (insPerm σ' pos).symm i = pos := fun σ' pos ↦ by
    refine (insPerm σ' pos).symm_apply_eq.2 ?_
    change i = if h1 : pos.1 < pos.1 then _ else if h2 : pos.1 = pos.1 then i else _
    simp
  have hins_pref : ∀ σ' pos,
      permPrefix (insPerm σ' pos) pos.1 =
        fun r : Fin m ↦ decide (∃ j : Fin (m - 1), j.1 < pos.1 ∧ (eRest (σ' j)).1 = r) := by
    intro σ' pos; funext r
    simp only [permPrefix_apply, decide_eq_decide]
    constructor
    · intro hlt
      let q := (insPerm σ' pos).symm r
      have hq_lt : q.1 < pos.1 := hlt
      have hval := (insPerm σ' pos).apply_symm_apply r
      have hval' : insPerm σ' pos q = (eRest (σ' ⟨q.1, by omega⟩)).1 := by
        change (if h : q.1 < pos.1 then _ else _) = _; simp [hq_lt]
      exact ⟨⟨q.1, by omega⟩, hq_lt, hval'.symm.trans hval⟩
    · rintro ⟨j, hjlt, rfl⟩
      have hval : insPerm σ' pos ⟨j.1, by omega⟩ = (eRest (σ' j)).1 := by
        change (if h : j.1 < pos.1 then _ else _) = _; simp [hjlt]
      have hsym : (insPerm σ' pos).symm (eRest (σ' j)).1 = ⟨j.1, by omega⟩ :=
        (insPerm σ' pos).symm_apply_eq.2 hval.symm
      rw [hsym]; exact hjlt
  have hins_pref_succ : ∀ σ' pos,
      permPrefix (insPerm σ' pos) (pos.1 + 1) =
        Function.update (permPrefix (insPerm σ' pos) pos.1) i true := by
    intro σ' pos; funext r
    by_cases hr : r = i
    · subst hr; simp [permPrefix_apply, hins_i]
    · simp only [Function.update_of_ne hr, permPrefix_apply, decide_eq_decide]
      have hne : (insPerm σ' pos).symm r ≠ pos := fun h ↦ hr ((insPerm σ' pos).symm.injective
        (h.trans (hins_i σ' pos).symm))
      have hne' : ((insPerm σ' pos).symm r).1 ≠ pos.1 := fun h ↦ hne (Fin.ext h)
      omega
  have hslice_bound : ∀ σ' : Equiv.Perm (Fin (m - 1)),
      (Finset.univ.filter fun pos : Fin m ↦
        f (permPrefix (insPerm σ' pos) pos.1) = false ∧
        f (permPrefix (insPerm σ' pos) (pos.1 + 1)) = true).card ≤ 3 * M₀ ^ (2 * k - 1) := by
    intro σ'
    set P := Finset.univ.filter fun pos : Fin m ↦
      f (permPrefix (insPerm σ' pos) pos.1) = false ∧
      f (permPrefix (insPerm σ' pos) (pos.1 + 1)) = true
    rcases P.eq_empty_or_nonempty with hP | hPne
    · rw [hP, Finset.card_empty]; exact Nat.zero_le _
    · let a : Fin m := P.min' hPne
      let b : Fin m := P.max' hPne
      have ha_mem : a ∈ P := Finset.min'_mem P hPne
      have hb_mem : b ∈ P := Finset.max'_mem P hPne
      have hab : a.1 ≤ b.1 := Finset.min'_le P b hb_mem
      have hPcard : P.card ≤ b.1 - a.1 + 1 := by
        have hsub : P.image Fin.val ⊆ Finset.Icc a.1 b.1 := by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_Icc.2 ⟨Finset.min'_le P p hp, Finset.le_max' P p hp⟩
        have h1 : P.card = (P.image Fin.val).card :=
          (Finset.card_image_of_injective P Fin.val_injective).symm
        have h2 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h2
        omega
      let c : ℕ := b.1 - a.1
      have hc_lt : c < 2 * M₀ ^ (2 * k - 1) := by
        by_contra hge
        push Not at hge
        let x := permPrefix (insPerm σ' a) a.1
        let y := permPrefix (insPerm σ' b) b.1
        have hfa : f x = false := (Finset.mem_filter.1 ha_mem).2.1
        have hfai : f (Function.update x i true) = true := by
          rw [← hins_pref_succ]; exact (Finset.mem_filter.1 ha_mem).2.2
        have hfb : f y = false := (Finset.mem_filter.1 hb_mem).2.1
        have hQx : polyEval Q x < t := by
          rw [hfeq, polyThreshold_apply, decide_eq_false_iff_not] at hfa; exact not_le.1 hfa
        have hQxi : t ≤ polyEval Q (Function.update x i true) := by
          rw [hfeq, polyThreshold_apply, decide_eq_true_eq] at hfai; exact hfai
        have hQy : polyEval Q y < t := by
          rw [hfeq, polyThreshold_apply, decide_eq_false_iff_not] at hfb; exact not_le.1 hfb
        have hdiff_lt : polyEval Q y - polyEval Q x <
            polyEval Q (Function.update x i true) - polyEval Q x := by linarith
        have hxi_diff : polyEval Q (Function.update x i true) - polyEval Q x ≤ coordWeight Q i := by
          simp only [polyEval_eq_sum, coordWeight_eq_sum]
          rw [← Finset.sum_sub_distrib, Finset.sum_filter]
          refine Finset.sum_le_sum fun S _ ↦ ?_
          by_cases hiS : i ∈ S
          · simp only [hiS, ↓reduceIte]
            have h1 : ∏ r ∈ S, bitVal ℝ (Function.update x i true r) ≤ 1 :=
              Finset.prod_le_one₀ (fun r _ ↦ by cases Function.update x i true r <;> simp [bitVal])
                (fun r _ ↦ by cases Function.update x i true r <;> simp [bitVal])
            have h0 : 0 ≤ ∏ r ∈ S, bitVal ℝ (x r) :=
              Finset.prod_nonneg fun r _ ↦ by cases x r <;> simp [bitVal]
            nlinarith [hQnn S]
          · simp only [hiS, ↓reduceIte]
            have heq : ∏ r ∈ S, bitVal ℝ (Function.update x i true r) = ∏ r ∈ S, bitVal ℝ (x r) :=
              Finset.prod_congr rfl fun r hr ↦ by
                rw [Function.update_of_ne (show r ≠ i from fun h ↦ hiS (h ▸ hr))]
            rw [heq, sub_self]
        let midSet : Finset (Fin m) :=
          (Finset.Ico a.1 b.1).attach.image fun j ↦
            (eRest (σ' ⟨j.1, by have := (Finset.mem_Ico.1 j.2).2; omega⟩)).1
        have hmid_card : midSet.card = c := by
          rw [Finset.card_image_of_injective]
          · rw [Finset.card_attach, Nat.card_Ico]
          · intro j₁ j₂ h
            have heq := σ'.injective (eRest.injective (Subtype.ext h))
            exact Subtype.ext (congrArg Fin.val heq)
        have hmid_in_y : ∀ r ∈ midSet, y r = true := by
          intro r hr
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hr
          have hjlt : j.1 < b.1 := (Finset.mem_Ico.1 j.2).2
          rw [show y = permPrefix (insPerm σ' b) b.1 from rfl, hins_pref]
          simp only [decide_eq_true_eq]
          exact ⟨⟨j.1, by omega⟩, hjlt, rfl⟩
        have hmid_not_x : ∀ r ∈ midSet, x r = false := by
          intro r hr
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hr
          have hjge : a.1 ≤ j.1 := (Finset.mem_Ico.1 j.2).1
          rw [show x = permPrefix (insPerm σ' a) a.1 from rfl, hins_pref]
          simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro j' hj'lt heq
          have hjj' := σ'.injective (eRest.injective (Subtype.ext heq))
          have hv := congrArg Fin.val hjj'
          dsimp only at hv; omega
        have hx_le_y : ∀ r : Fin m, x r ≤ y r := by
          intro r
          by_cases hx1 : x r = true
          · rw [show x = permPrefix (insPerm σ' a) a.1 from rfl, hins_pref,
              decide_eq_true_eq] at hx1
            obtain ⟨j, hjlt, rfl⟩ := hx1
            have hy1 : y (eRest (σ' j)).1 = true := by
              rw [show y = permPrefix (insPerm σ' b) b.1 from rfl, hins_pref, decide_eq_true_eq]
              exact ⟨j, lt_of_lt_of_le hjlt hab, rfl⟩
            simp [hy1]
          · simp [Bool.eq_false_iff.2 hx1]
        have hdiff_ge : (c.choose ℓ : ℝ) * (1 / ((k : ℝ) * (m.choose ℓ : ℝ)) - τ) ≤
            polyEval Q y - polyEval Q x := by
          simp only [polyEval_eq_sum]
          rw [← Finset.sum_sub_distrib]
          let midL := Finset.powersetCard ℓ midSet
          have hmidL_card : midL.card = c.choose ℓ := by
            rw [Finset.card_powersetCard, hmid_card]
          have hsub_le : ∑ S ∈ midL, (Q S * ∏ r ∈ S, bitVal ℝ (y r) -
              Q S * ∏ r ∈ S, bitVal ℝ (x r)) ≤
              ∑ S : Finset (Fin m), (Q S * ∏ r ∈ S, bitVal ℝ (y r) -
                Q S * ∏ r ∈ S, bitVal ℝ (x r)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ ↦ ?_
            have hple : ∏ r ∈ S, bitVal ℝ (x r) ≤ ∏ r ∈ S, bitVal ℝ (y r) :=
              Finset.prod_le_prod₀ (fun r _ ↦ by cases x r <;> simp [bitVal]) fun r _ ↦ by
                have := hx_le_y r; revert this; cases x r <;> cases y r <;> simp [bitVal]
            nlinarith [hQnn S]
          refine le_trans ?_ hsub_le
          have hterm_ge : ∀ S ∈ midL,
              1 / ((k : ℝ) * (m.choose ℓ : ℝ)) - τ ≤
                Q S * ∏ r ∈ S, bitVal ℝ (y r) - Q S * ∏ r ∈ S, bitVal ℝ (x r) := by
            intro S hS
            obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.1 hS
            have hpy : ∏ r ∈ S, bitVal ℝ (y r) = 1 :=
              Finset.prod_eq_one fun r hr ↦ by simp [hmid_in_y r (hSsub hr), bitVal]
            have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
            obtain ⟨r₀, hr₀⟩ := hSne
            have hpx : ∏ r ∈ S, bitVal ℝ (x r) = 0 :=
              Finset.prod_eq_zero hr₀ (by simp [hmid_not_x r₀ (hSsub hr₀), bitVal])
            rw [hpy, hpx, mul_one, mul_zero, sub_zero]
            exact hQ_layer S hScard
          calc (c.choose ℓ : ℝ) * (1 / ((k : ℝ) * (m.choose ℓ : ℝ)) - τ)
              = ∑ _S ∈ midL, (1 / ((k : ℝ) * (m.choose ℓ : ℝ)) - τ) := by
                  rw [Finset.sum_const, hmidL_card, nsmul_eq_mul]
            _ ≤ ∑ S ∈ midL, (Q S * ∏ r ∈ S, bitVal ℝ (y r) - Q S * ∏ r ∈ S, bitVal ℝ (x r)) :=
                  Finset.sum_le_sum hterm_ge
        have hcomb : (c.choose ℓ : ℝ) * (1 / ((k : ℝ) * (m.choose ℓ : ℝ)) - τ) <
            (k : ℝ) / (m : ℝ) + (2 : ℝ) ^ m * τ := by linarith
        have hc_ch_le : (c.choose ℓ : ℝ) ≤ (2 : ℝ) ^ m := by
          have hcm : c ≤ m := by omega
          have h1 : c.choose ℓ ≤ 2 ^ c := Nat.choose_le_two_pow c ℓ
          have h2 : 2 ^ c ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hcm
          exact_mod_cast h1.trans h2
        have hratio_lt : (c.choose ℓ : ℝ) / (m.choose ℓ : ℝ) < 2 * (k : ℝ) ^ 2 / (m : ℝ) := by
          have h1 : (c.choose ℓ : ℝ) / ((k : ℝ) * (m.choose ℓ : ℝ)) <
              (k : ℝ) / (m : ℝ) + (2 : ℝ) ^ (m + 1) * τ := by
            have h2 : (c.choose ℓ : ℝ) * τ ≤ (2 : ℝ) ^ m * τ :=
              mul_le_mul_of_nonneg_right hc_ch_le hτ_pos.le
            have hpow : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m + (2 : ℝ) ^ m := by rw [pow_succ]; ring
            have hmul_sub : (c.choose ℓ : ℝ) * (1 / ((k : ℝ) * (m.choose ℓ : ℝ)) - τ) =
                (c.choose ℓ : ℝ) / ((k : ℝ) * (m.choose ℓ : ℝ)) - (c.choose ℓ : ℝ) * τ := by ring
            rw [hmul_sub] at hcomb
            rw [hpow]; linarith
          have hτ_val : (2 : ℝ) ^ (m + 1) * τ = (k : ℝ) / (m : ℝ) := by
            dsimp only [τ]
            field_simp [hm_pos.ne', (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0)]
          rw [hτ_val] at h1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          have hmul := mul_lt_mul_of_pos_left h1 hk_pos
          have hsimp_l : (k : ℝ) * ((c.choose ℓ : ℝ) / ((k : ℝ) * (m.choose ℓ : ℝ))) =
              (c.choose ℓ : ℝ) / (m.choose ℓ : ℝ) := by field_simp [hk_pos.ne']
          have hsimp_r : (k : ℝ) * ((k : ℝ) / (m : ℝ) + (k : ℝ) / (m : ℝ)) =
              2 * (k : ℝ) ^ 2 / (m : ℝ) := by ring
          rwa [hsimp_l, hsimp_r] at hmul
        have hM0_pow_ge_k : k ≤ M₀ ^ (2 * k - 1) := by
          have h1 : M₀ ^ 1 ≤ M₀ ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [pow_one] at h1
          exact (le_of_lt hM0_gt_k).trans h1
        have hck_ge : M₀ ^ (2 * k - 1) ≤ c - k := by omega
        have hratio_ge : (1 / (M₀ : ℝ) ^ k) ≤ (c.choose ℓ : ℝ) / (m.choose ℓ : ℝ) := by
          have h1 := choose_ratio_ge_pow hℓ1 hℓk (by omega : k ≤ c) (by omega : c ≤ m) (by omega)
          have hbase : 1 / (M₀ : ℝ) ≤ ((c - k : ℕ) : ℝ) / (m : ℝ) := by
            have hM0p : (0 : ℝ) < (M₀ : ℝ) := by positivity
            have heq_m : (m : ℝ) = (M₀ : ℝ) * (M₀ : ℝ) ^ (2 * k - 1) := by
              dsimp only [m]; push_cast
              rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
            rw [heq_m, div_le_div_iff₀ hM0p (by positivity)]
            have : ((M₀ ^ (2 * k - 1) : ℕ) : ℝ) ≤ ((c - k : ℕ) : ℝ) := by exact_mod_cast hck_ge
            push_cast at this; nlinarith
          calc 1 / (M₀ : ℝ) ^ k = (1 / (M₀ : ℝ)) ^ k := by rw [one_div_pow]
            _ ≤ (((c - k : ℕ) : ℝ) / (m : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hbase k
            _ ≤ (c.choose ℓ : ℝ) / (m.choose ℓ : ℝ) := h1
        have hcontra : 2 * (k : ℝ) ^ 2 / (m : ℝ) < 1 / (M₀ : ℝ) ^ k := by
          have hM0k_gt : 2 * (k : ℝ) ^ 2 < (M₀ : ℝ) ^ k := by
            have h1 : (2 * k ^ 2 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM0_gt_2k2
            have h2 : (M₀ : ℝ) ^ 1 ≤ (M₀ : ℝ) ^ k :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ M₀)) hk
            rw [pow_one] at h2
            exact lt_of_lt_of_le h1 h2
          have hm_sq : (m : ℝ) = (M₀ : ℝ) ^ k * (M₀ : ℝ) ^ k := by
            dsimp only [m]; push_cast; rw [← pow_add, show k + k = 2 * k by omega]
          rw [hm_sq, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos (by positivity : (0 : ℝ) < (M₀ : ℝ)) k]
        linarith
      have h1 : 1 ≤ M₀ ^ (2 * k - 1) := Nat.pow_pos (by omega)
      omega
  have hbij_perm : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
      f (permPrefix σ (σ.symm i).1) = false ∧ f (permPrefix σ ((σ.symm i).1 + 1)) = true).card ≤
      (m - 1).factorial * (3 * M₀ ^ (2 * k - 1)) := by
    let ePerm : (Equiv.Perm (Fin (m - 1)) × Fin m) ≃ Equiv.Perm (Fin m) :=
      Equiv.ofBijective (fun p ↦ insPerm p.1 p.2)
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun ⟨σ₁, pos₁⟩ ⟨σ₂, pos₂⟩ h ↦ by
          dsimp only at h
          have hpos : pos₁ = pos₂ := by
            rw [← hins_i σ₁ pos₁, ← hins_i σ₂ pos₂, h]
          subst hpos
          refine Prod.ext (Equiv.ext fun j ↦ ?_) rfl
          by_cases hj : j.1 < pos₁.1
          · have hv := congrArg (fun σ : Equiv.Perm (Fin m) ↦ σ ⟨j.1, by omega⟩) h
            change (if h' : j.1 < pos₁.1 then (eRest (σ₁ ⟨j.1, _⟩)).1 else _) =
              (if h' : j.1 < pos₁.1 then (eRest (σ₂ ⟨j.1, _⟩)).1 else _) at hv
            simp only [hj, ↓reduceDIte] at hv
            exact eRest.injective (Subtype.ext hv)
          · have hv := congrArg (fun σ : Equiv.Perm (Fin m) ↦ σ ⟨j.1 + 1, by omega⟩) h
            have hnot1 : ¬ j.1 + 1 < pos₁.1 := by omega
            have hnot2 : j.1 + 1 ≠ pos₁.1 := by omega
            change (if h1 : j.1 + 1 < pos₁.1 then _ else if h2 : j.1 + 1 = pos₁.1 then _ else _) =
              (if h1 : j.1 + 1 < pos₁.1 then _ else if h2 : j.1 + 1 = pos₁.1 then _ else _) at hv
            simp only [hnot1, hnot2, ↓reduceDIte] at hv
            have hidx : (⟨j.1 + 1 - 1, by omega⟩ : Fin (m - 1)) = j :=
              Fin.ext (Nat.add_sub_cancel j.1 1)
            rw [hidx] at hv
            exact eRest.injective (Subtype.ext hv), by
          rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
            Fintype.card_fin, mul_comm]
          exact Nat.mul_factorial_pred (by omega)⟩)
    have hcard_eq : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
        f (permPrefix σ (σ.symm i).1) = false ∧ f (permPrefix σ ((σ.symm i).1 + 1)) = true).card =
        ∑ σ' : Equiv.Perm (Fin (m - 1)), (Finset.univ.filter fun pos : Fin m ↦
          f (permPrefix (insPerm σ' pos) pos.1) = false ∧
          f (permPrefix (insPerm σ' pos) (pos.1 + 1)) = true).card := by
      have h1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
          f (permPrefix σ (σ.symm i).1) = false ∧ f (permPrefix σ ((σ.symm i).1 + 1)) = true).card =
          (Finset.univ.filter fun p : Equiv.Perm (Fin (m - 1)) × Fin m ↦
            f (permPrefix (insPerm p.1 p.2) p.2.1) = false ∧
            f (permPrefix (insPerm p.1 p.2) (p.2.1 + 1)) = true).card := by
        refine (Finset.card_bij (fun p _ ↦ ePerm p) ?_ (fun _ _ _ _ h ↦ ePerm.injective h) ?_).symm
        · intro p hp
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          have hp' := (Finset.mem_filter.1 hp).2
          simpa only [ePerm, Equiv.ofBijective_apply, hins_i] using hp'
        · intro σ hσ
          refine ⟨ePerm.symm σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            ePerm.apply_symm_apply σ⟩
          have hσ' := (Finset.mem_filter.1 hσ).2
          have heq : insPerm (ePerm.symm σ).1 (ePerm.symm σ).2 = σ := ePerm.apply_symm_apply σ
          rw [← heq, hins_i] at hσ'
          exact hσ'
      rw [h1, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ' _ ↦ (Finset.card_filter _ _).symm
    rw [hcard_eq]
    calc ∑ σ' : Equiv.Perm (Fin (m - 1)), (Finset.univ.filter fun pos : Fin m ↦
            f (permPrefix (insPerm σ' pos) pos.1) = false ∧
            f (permPrefix (insPerm σ' pos) (pos.1 + 1)) = true).card
        ≤ ∑ _σ' : Equiv.Perm (Fin (m - 1)), (3 * M₀ ^ (2 * k - 1)) :=
          Finset.sum_le_sum fun σ' _ ↦ hslice_bound σ'
      _ = (m - 1).factorial * (3 * M₀ ^ (2 * k - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  rw [shapleyValue_eq]
  have hfac_eq : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    have : m.factorial = m * (m - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m)]
      rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact_mod_cast this
  have hfac_pos : (0 : ℝ) < ((m - 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hnum_le : ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
      f (permPrefix σ (σ.symm i).1) = false ∧
      f (permPrefix σ ((σ.symm i).1 + 1)) = true).card : ℝ) ≤
      ((m - 1).factorial : ℝ) * (3 * (M₀ : ℝ) ^ (2 * k - 1)) := by
    exact_mod_cast hbij_perm
  calc ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
          f (permPrefix σ (σ.symm i).1) = false ∧
          f (permPrefix σ ((σ.symm i).1 + 1)) = true).card : ℝ) / (m.factorial : ℝ)
      ≤ (((m - 1).factorial : ℝ) * (3 * (M₀ : ℝ) ^ (2 * k - 1))) /
          ((m : ℝ) * ((m - 1).factorial : ℝ)) := by
        rw [hfac_eq]; exact div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = 3 / (M₀ : ℝ) := by
        have hm_eq : (m : ℝ) = (M₀ : ℝ) * (M₀ : ℝ) ^ (2 * k - 1) := by
          dsimp only [m]; push_cast
          rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
        rw [hm_eq]
        field_simp [hfac_pos.ne', (by positivity : (0 : ℝ) < (M₀ : ℝ)).ne',
          (by positivity : (0 : ℝ) < (M₀ : ℝ) ^ (2 * k - 1)).ne']
    _ ≤ δ := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M₀ : ℝ))]
        have := (div_le_iff₀ hδ).1 hM0_ge_delta
        linarith

/-! ### Theorem 3.8: McDiarmid's Inequality -/

/-- **Theorem 3.8** (`s.positive_polynomials.tex:146-152`, McDiarmid 1989, Lemma 1.2): for any
function `g : (Fin n → Fin m) → ℝ` satisfying bounded differences `|g x - g x'| ≤ c i` whenever
`x` and `x'` differ only at coordinate `i`, under any product probability measure `Measure.pi ν`
with positive variance sum `0 < ∑ i, c i ^ 2` and any `t > 0`,
`Pr[|g(X) - 𝔼[g(X)]| ≥ t] ≤ 2 * exp (-2 * t ^ 2 / ∑ i, c i ^ 2)`. -/
theorem theorem_mcdiarmid {n m : ℕ} (ν : Fin n → Measure (Fin m))
    [∀ i, IsProbabilityMeasure (ν i)]
    (g : (Fin n → Fin m) → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hbd : ∀ (i : Fin n) (x x' : Fin n → Fin m),
      (∀ l : Fin n, l ≠ i → x l = x' l) → |g x - g x'| ≤ c i)
    (hcsum : 0 < ∑ i : Fin n, c i ^ 2) {t : ℝ} (ht : 0 < t) :
    (Measure.pi ν).real {x | t ≤ |g x - ∫ y, g y ∂Measure.pi ν|} ≤
      2 * Real.exp (-(2 * t ^ 2 / ∑ i : Fin n, c i ^ 2)) := by
  let μ := Measure.pi ν
  let mean := ∫ y, g y ∂μ
  let v : ℝ≥0 := ∑ i : Fin n, (c i).toNNReal ^ 2 / 4
  have hv_coe : (v : ℝ) = (∑ i : Fin n, c i ^ 2) / 4 := by
    simp only [v, NNReal.coe_sum, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
      ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.coe_toNNReal (c i) (hc i)]
  have hexp_eq : -t ^ 2 / (2 * (v : ℝ)) = -(2 * t ^ 2 / ∑ i : Fin n, c i ^ 2) := by
    rw [hv_coe]; field_simp [hcsum.ne']; ring
  have hsub_pos := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences ν g
    (measurable_of_finite g) c hbd
  have hbd_neg : ∀ (i : Fin n) (x x' : Fin n → Fin m),
      (∀ l : Fin n, l ≠ i → x l = x' l) → |(-g x) - (-g x')| ≤ c i := by
    intro i x x' h
    rw [show (-g x) - (-g x') = -(g x - g x') by ring, abs_neg]
    exact hbd i x x' h
  have hsub_neg := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences ν (fun x ↦ -g x)
    (measurable_of_finite _) c hbd_neg
  have hupper : μ.real {x | t ≤ g x - mean} ≤
      Real.exp (-(2 * t ^ 2 / ∑ i : Fin n, c i ^ 2)) := by
    have h1 := hsub_pos.measure_ge_le ht.le
    change μ.real {x | t ≤ g x - mean} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) at h1
    rwa [hexp_eq] at h1
  have hlower : μ.real {x | t ≤ -(g x - mean)} ≤
      Real.exp (-(2 * t ^ 2 / ∑ i : Fin n, c i ^ 2)) := by
    have hmean_neg : ∫ y, -g y ∂μ = -mean := integral_neg g
    have hset : {x | t ≤ -(g x - mean)} = {x | t ≤ -g x - ∫ y, -g y ∂μ} := by
      ext x; simp [hmean_neg, sub_eq_add_neg, add_comm]
    rw [hset]
    have h1 := hsub_neg.measure_ge_le ht.le
    change μ.real {x | t ≤ -g x - ∫ y, -g y ∂μ} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) at h1
    rwa [hexp_eq] at h1
  have hsub : {x | t ≤ |g x - mean|} ⊆ {x | t ≤ g x - mean} ∪ {x | t ≤ -(g x - mean)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rcases le_total 0 (g x - mean) with hnn | hnp
    · exact Or.inl (by simp only [Set.mem_ofPred_eq]; rwa [abs_of_nonneg hnn] at hx)
    · exact Or.inr (by simp only [Set.mem_ofPred_eq]; rwa [abs_of_nonpos hnp] at hx)
  calc μ.real {x | t ≤ |g x - mean|}
      ≤ μ.real ({x | t ≤ g x - mean} ∪ {x | t ≤ -(g x - mean)}) := measureReal_mono hsub
    _ ≤ μ.real {x | t ≤ g x - mean} + μ.real {x | t ≤ -(g x - mean)} := measureReal_union_le _ _
    _ ≤ Real.exp (-(2 * t ^ 2 / ∑ i : Fin n, c i ^ 2)) +
          Real.exp (-(2 * t ^ 2 / ∑ i : Fin n, c i ^ 2)) := add_le_add hupper hlower
    _ = 2 * Real.exp (-(2 * t ^ 2 / ∑ i : Fin n, c i ^ 2)) := by ring

/-! ### Proposition 3.4: Regularity implies threshold functions of arbitrarily large arity -/

/-- **Proposition 3.4** (`s.positive_polynomials.tex:56-58`): if `k ≥ 1` and `M ⊆ PTF_k^+` is a
Boolean minion satisfying the `k`-regularity condition, then `M` contains threshold functions of
arbitrarily large arity. -/
theorem proposition_regularity_gives_thresholds {k : ℕ} (hk : 1 ≤ k) {M : Minion Bool Bool}
    (hPTF : ∀ n f, f ∈ M.ops n → IsPositivePTF k f)
    (hreg : RegularityCondition k M) :
    ∀ m₀ : ℕ, ∃ (n : ℕ) (f : (Fin n → Bool) → Bool), m₀ ≤ n ∧ f ∈ M.ops n ∧ IsThresholdFun f := by
  classical
  intro m₀
  let m₁ : ℕ := max m₀ 2
  obtain ⟨δ, hδ_pos, hBGS⟩ := lemma_small_shapley_gives_threshold_minor (m := m₁) (le_max_right _ _)
  obtain ⟨m, τ, hm1, hτ_pos, hSim⟩ := lemma_similar_coeffs_small_shapley hk hδ_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ε : ℝ := τ ^ 2 / (2 * Real.log 2 * (k : ℝ) * ((m : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨n, Q, t, hn, hrep, hfM, hw_lt⟩ := regularityCondition_iff.1 hreg ε hε_pos
  obtain ⟨hub, hpos, hnorm, hdeg, _, _⟩ := isNormalizedPosRep_iff.1 hrep
  have hQnn : ∀ T, 0 ≤ Q T := fun T ↦ by
    by_cases hT : T = ∅
    · subst hT; rw [isUnbiased_iff.1 hub]
    · exact isPositivePoly_iff.1 hpos T hT
  have hw_nn : ∀ i : Fin n, 0 ≤ coordWeight Q i := fun i ↦ by
    rw [coordWeight_eq_sum]
    exact Finset.sum_nonneg fun T _ ↦ hQnn T
  have hw_sq_sum : ∑ i : Fin n, coordWeight Q i ^ 2 < ε * (k : ℝ) := by
    have hsum_le : ∑ i : Fin n, coordWeight Q i ≤ (k : ℝ) :=
      sum_coordWeight_le hub hpos hnorm hdeg
    have hsum_pos : 0 < ∑ i : Fin n, coordWeight Q i := by
      have h1 : (1 : ℝ) ≤ ∑ i : Fin n, coordWeight Q i := by
        have hrew : ∑ i : Fin n, coordWeight Q i = ∑ T : Finset (Fin n), (T.card : ℝ) * Q T := by
          calc ∑ i : Fin n, coordWeight Q i
              = ∑ i : Fin n, ∑ T : Finset (Fin n), if i ∈ T then Q T else 0 := by
                  simp only [coordWeight_eq_sum, Finset.sum_filter]
            _ = ∑ T : Finset (Fin n), ∑ i : Fin n, if i ∈ T then Q T else 0 := Finset.sum_comm
            _ = ∑ T : Finset (Fin n), (T.card : ℝ) * Q T := by
                  refine Finset.sum_congr rfl fun T _ ↦ ?_
                  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        rw [hrew, ← isNormalized_iff.1 hnorm]
        refine Finset.sum_le_sum fun T _ ↦ ?_
        by_cases hT : T = ∅
        · subst hT; simp [isUnbiased_iff.1 hub]
        · have hge1 : (1 : ℝ) ≤ (T.card : ℝ) := by
            exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT)
          nlinarith [hQnn T]
      linarith
    have hlt_each : ∑ i : Fin n, coordWeight Q i ^ 2 <
        ∑ i : Fin n, ε * coordWeight Q i := by
      have hne : (Finset.univ.filter fun i : Fin n ↦ 0 < coordWeight Q i).Nonempty := by
        by_contra hemp
        have h0 : ∑ i : Fin n, coordWeight Q i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (not_lt.1 fun hpos' ↦
            hemp ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos'⟩⟩) (hw_nn i)
        linarith
      have hle_all : ∀ i : Fin n, coordWeight Q i ^ 2 ≤ ε * coordWeight Q i := fun i ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hw_lt i).le (hw_nn i)
      obtain ⟨i₀, hi₀⟩ := hne
      have hpos₀ : 0 < coordWeight Q i₀ := (Finset.mem_filter.1 hi₀).2
      have hlt₀ : coordWeight Q i₀ ^ 2 < ε * coordWeight Q i₀ := by
        rw [sq]; exact mul_lt_mul_of_pos_right (hw_lt i₀) hpos₀
      exact Finset.sum_lt_sum (fun i _ ↦ hle_all i) ⟨i₀, Finset.mem_univ i₀, hlt₀⟩
    calc ∑ i : Fin n, coordWeight Q i ^ 2 < ∑ i : Fin n, ε * coordWeight Q i := hlt_each
      _ = ε * ∑ i : Fin n, coordWeight Q i := (Finset.mul_sum _ _ _).symm
      _ ≤ ε * (k : ℝ) := mul_le_mul_of_nonneg_left hsum_le hε_pos.le
  have hw_sq_pos : 0 < ∑ i : Fin n, coordWeight Q i ^ 2 := by
    have h1 : (1 : ℝ) ≤ ∑ i : Fin n, coordWeight Q i := by
      have hrew : ∑ i : Fin n, coordWeight Q i = ∑ T : Finset (Fin n), (T.card : ℝ) * Q T := by
        calc ∑ i : Fin n, coordWeight Q i
            = ∑ i : Fin n, ∑ T : Finset (Fin n), if i ∈ T then Q T else 0 := by
                simp only [coordWeight_eq_sum, Finset.sum_filter]
          _ = ∑ T : Finset (Fin n), ∑ i : Fin n, if i ∈ T then Q T else 0 := Finset.sum_comm
          _ = ∑ T : Finset (Fin n), (T.card : ℝ) * Q T := by
                refine Finset.sum_congr rfl fun T _ ↦ ?_
                rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [hrew, ← isNormalized_iff.1 hnorm]
      refine Finset.sum_le_sum fun T _ ↦ ?_
      by_cases hT : T = ∅
      · subst hT; simp [isUnbiased_iff.1 hub]
      · have hge1 : (1 : ℝ) ≤ (T.card : ℝ) := by
          exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT)
        nlinarith [hQnn T]
    by_contra hle; push Not at hle
    have h0 : ∑ i : Fin n, coordWeight Q i ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hall0 : ∀ i : Fin n, coordWeight Q i = 0 := fun i ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (coordWeight Q j))).1 h0
        i (Finset.mem_univ i)
      exact sq_eq_zero_iff.1 hi0
    simp [hall0] at h1
    norm_num at h1
  let ν : Measure (Fin m) := (ENNReal.ofReal (1 / (m : ℝ))) • Measure.count
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toENNReal_coe]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel (by positivity : (m : ℝ) ≠ 0), ENNReal.ofReal_one]
  let : ∀ _ : Fin n, IsProbabilityMeasure ν := fun _ ↦ hν_prob
  let μ := Measure.pi (fun _ : Fin n ↦ ν)
  have hmean_sym : ∀ S T : Finset (Fin m), S.card = T.card →
      (∫ π, inducedPoly Q π S ∂μ) = ∫ π, inducedPoly Q π T ∂μ := by
    intro S T hcard
    let eST : ↥S ≃ ↥T := Fintype.equivOfCardEq (by simp [hcard])
    let eC : ↥(Finset.univ \ S) ≃ ↥(Finset.univ \ T) := Fintype.equivOfCardEq (by simp [hcard])
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective
      (fun j : Fin m ↦ if hj : j ∈ S then (eST ⟨j, hj⟩).1
        else (eC ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩⟩).1)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun j₁ j₂ h ↦ by
        by_cases h1 : j₁ ∈ S <;> by_cases h2 : j₂ ∈ S
        · simp only [h1, h2, ↓reduceDIte] at h
          exact congrArg Subtype.val (eST.injective (Subtype.ext h))
        · simp only [h1, h2, ↓reduceDIte] at h
          exact absurd (h ▸ (eST _).2) (Finset.mem_sdiff.1 (eC _).2).2
        · simp only [h1, h2, ↓reduceDIte] at h
          exact absurd (h.symm ▸ (eST _).2) (Finset.mem_sdiff.1 (eC _).2).2
        · simp only [h1, h2, ↓reduceDIte] at h
          exact congrArg Subtype.val (eC.injective (Subtype.ext h)), rfl⟩)
    have hσS : S.image σ = T := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        change (if h : x ∈ S then (eST ⟨x, h⟩).1 else _) ∈ T
        simp [hx]
      · intro hy
        refine ⟨(eST.symm ⟨y, hy⟩).1, (eST.symm ⟨y, hy⟩).2, ?_⟩
        change (if h : (eST.symm ⟨y, hy⟩).1 ∈ S then (eST ⟨_, h⟩).1 else _) = y
        simp [(eST.symm ⟨y, hy⟩).2]
    have hmp_one : MeasurePreserving σ ν ν := by
      refine ⟨measurable_of_finite _, ?_⟩
      ext A _
      rw [Measure.map_apply (measurable_of_finite _) (MeasurableSet.of_discrete)]
      simp only [ν, smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.of_discrete]
      congr 2
      rw [← σ.image_symm_eq_preimage, σ.symm.injective.encard_image]
    have hmp : MeasurePreserving (fun π : Fin n → Fin m ↦ σ ∘ π) μ μ := by
      refine ⟨measurable_of_finite _, ?_⟩
      have hpi := Measure.pi_map_pi (μ := fun _ : Fin n ↦ ν) (f := fun _ ↦ σ)
        (fun _ ↦ hmp_one.measurable.aemeasurable)
      change Measure.map (fun x i ↦ σ (x i)) (Measure.pi fun _ ↦ ν) = Measure.pi fun _ ↦ ν
      simpa only [hmp_one.map_eq] using hpi
    have hind_comp : ∀ π : Fin n → Fin m, inducedPoly Q (σ ∘ π) T = inducedPoly Q π S := by
      intro π
      unfold inducedPoly
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Finset.image_image, ← hσS]
      exact ⟨fun h ↦ Finset.image_injective σ.injective h, fun h ↦ by rw [h]⟩
    calc ∫ π, inducedPoly Q π S ∂μ = ∫ π, inducedPoly Q (σ ∘ π) T ∂μ := by simp_rw [hind_comp]
      _ = ∫ π, inducedPoly Q π T ∂(Measure.map (fun π ↦ σ ∘ π) μ) :=
          (integral_map (f := fun π ↦ inducedPoly Q π T) hmp.measurable.aemeasurable
            (measurable_of_finite _).aestronglyMeasurable).symm
      _ = ∫ π, inducedPoly Q π T ∂μ := by rw [hmp.map_eq]
  have hbad_le : ∀ S : Finset (Fin m),
      μ.real {π | τ / 2 ≤ |inducedPoly Q π S - ∫ π', inducedPoly Q π' S ∂μ|} <
        1 / (2 : ℝ) ^ m := by
    intro S
    have hbd : ∀ (i : Fin n) (π π' : Fin n → Fin m),
        (∀ l : Fin n, l ≠ i → π l = π' l) →
          |inducedPoly Q π S - inducedPoly Q π' S| ≤ coordWeight Q i := by
      intro i π π' hne
      have hdiff : inducedPoly Q π S - inducedPoly Q π' S =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ i ∈ T),
            ((if T.image π = S then Q T else 0) - (if T.image π' = S then Q T else 0)) := by
        unfold inducedPoly
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) ↦ i ∈ T)]
        have h0 : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ ¬i ∈ T),
            ((if T.image π = S then Q T else 0) - (if T.image π' = S then Q T else 0)) = 0 := by
          refine Finset.sum_eq_zero fun T hT ↦ ?_
          have hiT : i ∉ T := (Finset.mem_filter.1 hT).2
          have himg : T.image π = T.image π' :=
            Finset.image_congr fun l hl ↦ hne l (fun h ↦ hiT (h ▸ hl))
          rw [himg, sub_self]
        rw [h0, add_zero]
      rw [hdiff]
      calc |∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ i ∈ T),
              ((if T.image π = S then Q T else 0) - (if T.image π' = S then Q T else 0))|
          ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ i ∈ T),
              |(if T.image π = S then Q T else 0) - (if T.image π' = S then Q T else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ i ∈ T), Q T :=
            Finset.sum_le_sum fun T _ ↦ by
              split_ifs <;> simp [abs_of_nonneg (hQnn T), hQnn T]
        _ = coordWeight Q i := (coordWeight_eq_sum Q i).symm
    have hmc := theorem_mcdiarmid (fun _ : Fin n ↦ ν) (fun π ↦ inducedPoly Q π S)
      (coordWeight Q) hw_nn hbd hw_sq_pos (half_pos hτ_pos)
    refine hmc.trans_lt ?_
    have hexp_lt : -(2 * (τ / 2) ^ 2 / ∑ i : Fin n, coordWeight Q i ^ 2) <
        -((m : ℝ) + 1) * Real.log 2 := by
      have hval : 2 * (τ / 2) ^ 2 / (ε * (k : ℝ)) = ((m : ℝ) + 1) * Real.log 2 := by
        dsimp only [ε]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        field_simp [hτ_pos.ne', hlog2_pos.ne', hk_pos.ne',
          (by positivity : (0 : ℝ) < (m : ℝ) + 1).ne']
      have hgt : 2 * (τ / 2) ^ 2 / (ε * (k : ℝ)) <
          2 * (τ / 2) ^ 2 / ∑ i : Fin n, coordWeight Q i ^ 2 :=
        div_lt_div_of_pos_left (by positivity) hw_sq_pos hw_sq_sum
      linarith
    calc 2 * Real.exp (-(2 * (τ / 2) ^ 2 / ∑ i : Fin n, coordWeight Q i ^ 2))
        < 2 * Real.exp (-((m : ℝ) + 1) * Real.log 2) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 hexp_lt) two_pos
      _ = 1 / (2 : ℝ) ^ m := by
          have h1 : Real.exp (-((m : ℝ) + 1) * Real.log 2) = 1 / (2 : ℝ) ^ (m + 1) := by
            rw [neg_mul, Real.exp_neg, mul_comm ((m : ℝ) + 1) (Real.log 2),
              ← Real.rpow_def_of_pos two_pos,
              show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast, one_div]
          rw [h1, pow_succ]
          field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ m).ne']
  have hunion_lt : μ.real (⋃ S : Finset (Fin m),
      {π | τ / 2 ≤ |inducedPoly Q π S - ∫ π', inducedPoly Q π' S ∂μ|}) < 1 := by
    have hbi : μ.real (⋃ S ∈ (Finset.univ : Finset (Finset (Fin m))),
        {π | τ / 2 ≤ |inducedPoly Q π S - ∫ π', inducedPoly Q π' S ∂μ|}) ≤
        ∑ S : Finset (Fin m),
          μ.real {π | τ / 2 ≤ |inducedPoly Q π S - ∫ π', inducedPoly Q π' S ∂μ|} :=
      measureReal_biUnion_finset_le Finset.univ _
    have heqU : (⋃ S : Finset (Fin m),
        {π | τ / 2 ≤ |inducedPoly Q π S - ∫ π', inducedPoly Q π' S ∂μ|}) =
        ⋃ S ∈ (Finset.univ : Finset (Finset (Fin m))),
          {π | τ / 2 ≤ |inducedPoly Q π S - ∫ π', inducedPoly Q π' S ∂μ|} := by
      ext π; simp
    rw [heqU]
    calc μ.real (⋃ S ∈ (Finset.univ : Finset (Finset (Fin m))), _)
        ≤ ∑ S : Finset (Fin m),
            μ.real {π | τ / 2 ≤ |inducedPoly Q π S - ∫ π', inducedPoly Q π' S ∂μ|} := hbi
      _ < ∑ _S : Finset (Fin m), (1 / (2 : ℝ) ^ m) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun S _ ↦ hbad_le S
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            mul_one_div_cancel (by positivity : (2 : ℝ) ^ m ≠ 0)]
  have hex_good : ∃ π : Fin n → Fin m, ∀ S : Finset (Fin m),
      |inducedPoly Q π S - ∫ π', inducedPoly Q π' S ∂μ| < τ / 2 := by
    by_contra hall
    push Not at hall
    have huniv : (⋃ S : Finset (Fin m),
        {π | τ / 2 ≤ |inducedPoly Q π S - ∫ π', inducedPoly Q π' S ∂μ|}) = Set.univ := by
      ext π
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hall π
    rw [huniv] at hunion_lt
    have h1 : μ.real Set.univ = 1 := by simp [Measure.real]
    linarith
  obtain ⟨π, hπ⟩ := hex_good
  let g := minor (polyThreshold Q t) π
  have hgM : g ∈ M.ops m := M.minor_closed hn (by omega) π hfM
  have hg_rep : IsNormalizedPosRep k g (inducedPoly Q π) t := isNormalizedPosRep_inducedPoly hrep π
  have hg_sim : ∀ S T : Finset (Fin m), S.card = T.card →
      |inducedPoly Q π S - inducedPoly Q π T| ≤ τ := by
    intro S T hST
    have h1 := hπ S
    have h2 := hπ T
    rw [hmean_sym S T hST] at h1
    calc |inducedPoly Q π S - inducedPoly Q π T|
        = |(inducedPoly Q π S - ∫ π', inducedPoly Q π' T ∂μ) -
           (inducedPoly Q π T - ∫ π', inducedPoly Q π' T ∂μ)| := by congr 1; ring
      _ ≤ |inducedPoly Q π S - ∫ π', inducedPoly Q π' T ∂μ| +
          |inducedPoly Q π T - ∫ π', inducedPoly Q π' T ∂μ| := abs_sub _ _
      _ ≤ τ := by linarith
  have hg_shap : ∀ i : Fin m, shapleyValue g i ≤ δ := hSim g (inducedPoly Q π) t hg_rep hg_sim
  have hg_mono : Monotone g := isPositivePTF_monotone (hPTF m g hgM)
  obtain ⟨N, ρ, hNm1, hthr⟩ := hBGS g hg_mono hg_shap
  exact ⟨N, minor g ρ, (le_max_left m₀ 2).trans hNm1,
    M.minor_closed (by omega) (by omega) ρ hgM, hthr⟩

/-! ### Lemma 3.11 and Proposition 3.9: Irregularity implies Layered Choice Condition -/

/-- **Lemma 3.11** (`s.positive_polynomials.tex:208-210`): if every normalized positive degree-`≤ k`
representation of every function in `M` has a coordinate of weight at least `ε > 0`, then every
`f ∈ M` has a `(k, ε / 2)`-heavy set of size at most `4 k / ε²`. -/
theorem lemma_exists_heavy_set {k : ℕ} (hk : 1 ≤ k) {M : Minion Bool Bool}
    (hPTF : ∀ n f, f ∈ M.ops n → IsPositivePTF k f)
    {ε : ℝ} (hε : 0 < ε)
    (hwit : ∀ (n : ℕ) (Q : MultilinearPoly n) (t : ℝ),
      0 < n → IsNormalizedPosRep k (polyThreshold Q t) Q t →
        polyThreshold Q t ∈ M.ops n → ∃ i : Fin n, ε ≤ coordWeight Q i)
    {n : ℕ} (hn : 0 < n) {f : (Fin n → Bool) → Bool} (hf : f ∈ M.ops n) :
    ∃ A : Finset (Fin n), IsHeavySet k (ε / 2) f A ∧ (A.card : ℝ) ≤ 4 * (k : ℝ) / ε ^ 2 := by
  classical
  let r : ℕ := Nat.ceil (2 / ε)
  have hr_ge : 2 / ε ≤ (r : ℝ) := Nat.le_ceil _
  have hr_pos : 1 ≤ r := by
    have : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
    exact_mod_cast (show (0 : ℝ) < (r : ℝ) from this)
  have hbuild : ∀ s : ℕ,
      (∃ A : Finset (Fin n), IsHeavySet k (ε / 2) f A ∧
        (A.card : ℝ) ≤ (s : ℝ) * (2 * (k : ℝ) / ε)) ∨
      (∃ (Qs : Fin (s + 1) → MultilinearPoly n) (ts : Fin (s + 1) → ℝ),
        (∀ j, IsNormalizedPosRep k f (Qs j) (ts j)) ∧
        ∀ j₁ j₂ : Fin (s + 1), j₁ < j₂ → ∀ l : Fin n,
          ε / 2 ≤ coordWeight (Qs j₁) l → coordWeight (Qs j₂) l < ε / 2) := by
    intro s
    induction s with
    | zero =>
      obtain ⟨Q₀, t₀, hrep₀⟩ := (hPTF n f hf).exists_normalized hk hn
      exact Or.inr ⟨fun _ ↦ Q₀, fun _ ↦ t₀, fun _ ↦ hrep₀,
        fun j₁ j₂ hlt ↦ absurd hlt (by omega)⟩
    | succ s ih =>
      rcases ih with ⟨A, hA, hAcard⟩ | ⟨Qs, ts, hreps, hdisj⟩
      · left
        refine ⟨A, hA, hAcard.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
        exact_mod_cast Nat.le_succ s
      · let A : Finset (Fin n) := Finset.univ.biUnion fun j : Fin (s + 1) ↦
          Finset.univ.filter fun l : Fin n ↦ ε / 2 ≤ coordWeight (Qs j) l
        by_cases hheavy : IsHeavySet k (ε / 2) f A
        · left
          refine ⟨A, hheavy, ?_⟩
          have hcard_each : ∀ j : Fin (s + 1),
              ((Finset.univ.filter fun l : Fin n ↦ ε / 2 ≤ coordWeight (Qs j) l).card : ℝ) ≤
                2 * (k : ℝ) / ε := by
            intro j
            obtain ⟨hub, hpos, hnorm, hdeg, _, _⟩ := isNormalizedPosRep_iff.1 (hreps j)
            have hsum := sum_coordWeight_le hub hpos hnorm hdeg
            have hQnn : ∀ S, 0 ≤ Qs j S := fun S ↦ by
              by_cases hS : S = ∅
              · subst hS; rw [isUnbiased_iff.1 hub]
              · exact isPositivePoly_iff.1 hpos S hS
            have hge : ((Finset.univ.filter fun l : Fin n ↦
                ε / 2 ≤ coordWeight (Qs j) l).card : ℝ) * (ε / 2) ≤ (k : ℝ) := by
              calc _ = ∑ _l ∈ Finset.univ.filter (fun l : Fin n ↦ ε / 2 ≤ coordWeight (Qs j) l),
                      (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ ε / 2 ≤ coordWeight (Qs j) l),
                      coordWeight (Qs j) l :=
                    Finset.sum_le_sum fun l hl ↦ (Finset.mem_filter.1 hl).2
                _ ≤ ∑ l : Fin n, coordWeight (Qs j) l :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ ↦ by
                      rw [coordWeight_eq_sum]
                      exact Finset.sum_nonneg fun S _ ↦ hQnn S
                _ ≤ (k : ℝ) := hsum
            rw [le_div_iff₀ hε]; linarith
          have hcard_le : (A.card : ℝ) ≤ ∑ j : Fin (s + 1),
              ((Finset.univ.filter fun l : Fin n ↦ ε / 2 ≤ coordWeight (Qs j) l).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
          calc (A.card : ℝ)
              ≤ ∑ j : Fin (s + 1),
                  ((Finset.univ.filter fun l : Fin n ↦ ε / 2 ≤ coordWeight (Qs j) l).card : ℝ) :=
                hcard_le
            _ ≤ ∑ _j : Fin (s + 1), (2 * (k : ℝ) / ε) :=
                Finset.sum_le_sum fun j _ ↦ hcard_each j
            _ = ((s + 1 : ℕ) : ℝ) * (2 * (k : ℝ) / ε) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        · right
          rw [isHeavySet_iff] at hheavy
          push Not at hheavy
          obtain ⟨Qnew, tnew, hrep_new, hlt_A⟩ := hheavy
          refine ⟨Fin.snoc Qs Qnew, Fin.snoc ts tnew, fun j ↦ ?_, fun j₁ j₂ hlt l hl ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · simpa using hrep_new
            · simpa using hreps j'
          · revert hlt hl
            refine Fin.lastCases ?_ (fun j₂' ↦ ?_) j₂
            · intro hlt hl
              have hj1_lt : j₁.1 < s + 1 := Fin.lt_def.1 hlt
              let j₁' : Fin (s + 1) := ⟨j₁.1, hj1_lt⟩
              have hj1_eq : j₁ = j₁'.castSucc := Fin.ext rfl
              rw [hj1_eq, Fin.snoc_castSucc] at hl
              rw [Fin.snoc_last]
              exact hlt_A l (Finset.mem_biUnion.2 ⟨j₁', Finset.mem_univ _,
                Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩⟩)
            · intro hlt hl
              have hj1_lt : j₁.1 < s + 1 := by
                have hlt' : j₁.1 < j₂'.1 := Fin.lt_def.1 hlt
                omega
              let j₁' : Fin (s + 1) := ⟨j₁.1, hj1_lt⟩
              have hj1_eq : j₁ = j₁'.castSucc := Fin.ext rfl
              rw [hj1_eq, Fin.snoc_castSucc] at hl
              rw [Fin.snoc_castSucc]
              exact hdisj j₁' j₂' (Fin.lt_def.2 (Fin.lt_def.1 hlt)) l hl
  have hr_sub_le : ((r - 1 : ℕ) : ℝ) ≤ 2 / ε := by
    have hlt : (r : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr_pos, Nat.cast_one]
    linarith
  rcases hbuild (r - 1) with ⟨A, hA, hAcard⟩ | ⟨Qs, ts, hreps, hdisj⟩
  · refine ⟨A, hA, ?_⟩
    calc (A.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (2 * (k : ℝ) / ε) := hAcard
      _ ≤ (2 / ε) * (2 * (k : ℝ) / ε) := mul_le_mul_of_nonneg_right hr_sub_le (by positivity)
      _ = 4 * (k : ℝ) / ε ^ 2 := by ring
  · exfalso
    have hrm1 : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
    have hrR_pos : (0 : ℝ) < (r : ℝ) := by positivity
    let Qavg : MultilinearPoly n := fun S ↦ (∑ j : Fin (r - 1 + 1), Qs j S) / (r : ℝ)
    let tavg : ℝ := (∑ j : Fin (r - 1 + 1), ts j) / (r : ℝ)
    have havg_rep : IsNormalizedPosRep k f Qavg tavg := by
      refine isNormalizedPosRep_iff.2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [isUnbiased_iff]
        dsimp only [Qavg]
        have h0 : ∀ j, Qs j ∅ = 0 := fun j ↦ isUnbiased_iff.1 (isNormalizedPosRep_iff.1 (hreps j)).1
        simp [h0]
      · rw [isPositivePoly_iff]
        intro S hS
        exact div_nonneg (Finset.sum_nonneg fun j _ ↦
          isPositivePoly_iff.1 (isNormalizedPosRep_iff.1 (hreps j)).2.1 S hS) hrR_pos.le
      · rw [isNormalized_iff]
        dsimp only [Qavg]
        rw [← Finset.sum_div, Finset.sum_comm]
        have h1 : ∀ j, ∑ S : Finset (Fin n), Qs j S = 1 := fun j ↦
          isNormalized_iff.1 (isNormalizedPosRep_iff.1 (hreps j)).2.2.1
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, hrm1]
        exact div_self hrR_pos.ne'
      · rw [polyDegreeLE_iff]
        intro S hS
        dsimp only [Qavg]
        have h0 : ∀ j, Qs j S = 0 := fun j ↦
          polyDegreeLE_iff.1 (isNormalizedPosRep_iff.1 (hreps j)).2.2.2.1 S hS
        simp [h0]
      · exact div_nonneg (Finset.sum_nonneg fun j _ ↦
          (isNormalizedPosRep_iff.1 (hreps j)).2.2.2.2.1) hrR_pos.le
      · funext x
        have heval : polyEval Qavg x = (∑ j : Fin (r - 1 + 1), polyEval (Qs j) x) / (r : ℝ) := by
          simp only [polyEval_eq_sum, Qavg]
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
          congr 1; exact Finset.sum_comm
        simp only [polyThreshold_apply, heval, tavg, div_le_div_iff_of_pos_right hrR_pos]
        cases hfx : f x
        · symm; rw [decide_eq_false_iff_not, not_le]
          refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
            fun j _ ↦ ?_
          have hj := congrFun (isNormalizedPosRep_iff.1 (hreps j)).2.2.2.2.2 x
          rw [hfx, polyThreshold_apply] at hj
          exact not_le.1 (decide_eq_false_iff_not.1 hj.symm)
        · symm; rw [decide_eq_true_eq]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj := congrFun (isNormalizedPosRep_iff.1 (hreps j)).2.2.2.2.2 x
          rw [hfx, polyThreshold_apply] at hj
          exact of_decide_eq_true hj.symm
    have hf_eq : f = polyThreshold Qavg tavg := (isNormalizedPosRep_iff.1 havg_rep).2.2.2.2.2
    obtain ⟨l, hl_ge⟩ := hwit n Qavg tavg hn (hf_eq ▸ havg_rep) (hf_eq ▸ hf)
    have hw_avg : coordWeight Qavg l = (∑ j : Fin (r - 1 + 1), coordWeight (Qs j) l) / (r : ℝ) := by
      simp only [coordWeight_eq_sum, Qavg]
      rw [← Finset.sum_div, Finset.sum_comm]
    have hw_le1 : ∀ j, coordWeight (Qs j) l ≤ 1 := fun j ↦ by
      obtain ⟨hub, hpos, hnorm, _, _, _⟩ := isNormalizedPosRep_iff.1 (hreps j)
      have hQnn : ∀ S, 0 ≤ Qs j S := fun S ↦ by
        by_cases hS : S = ∅
        · subst hS; rw [isUnbiased_iff.1 hub]
        · exact isPositivePoly_iff.1 hpos S hS
      rw [coordWeight_eq_sum, ← isNormalized_iff.1 hnorm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ ↦ hQnn S
    have hsum_lt : ∑ j : Fin (r - 1 + 1), coordWeight (Qs j) l < (r : ℝ) * ε := by
      by_cases hex : ∃ j : Fin (r - 1 + 1), ε / 2 ≤ coordWeight (Qs j) l
      · obtain ⟨j₀, hj₀⟩ := hex
        have hlt_other : ∀ j : Fin (r - 1 + 1), j ≠ j₀ → coordWeight (Qs j) l < ε / 2 := by
          intro j hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · by_contra hge; push Not at hge
            linarith [hdisj j j₀ hlt l hge]
          · exact hdisj j₀ j hgt l hj₀
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        have hrest : ∑ j ∈ Finset.univ.erase j₀, coordWeight (Qs j) l ≤
            ((r - 1 : ℕ) : ℝ) * (ε / 2) := by
          calc ∑ j ∈ Finset.univ.erase j₀, coordWeight (Qs j) l
              ≤ ∑ _j ∈ Finset.univ.erase j₀, (ε / 2) :=
                Finset.sum_le_sum fun j hj ↦ (hlt_other j (Finset.ne_of_mem_erase hj)).le
            _ = ((r - 1 : ℕ) : ℝ) * (ε / 2) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
                  Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub hr_pos, Nat.cast_one]
        rw [hsub] at hrest
        have h1 : coordWeight (Qs j₀) l ≤ 1 := hw_le1 j₀
        have hr_mul : 2 ≤ (r : ℝ) * ε := (div_le_iff₀ hε).1 hr_ge
        linarith
      · push Not at hex
        calc ∑ j : Fin (r - 1 + 1), coordWeight (Qs j) l
            < ∑ _j : Fin (r - 1 + 1), (ε / 2) :=
              Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
                fun j _ ↦ hex j
          _ = (r : ℝ) * (ε / 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hrm1, nsmul_eq_mul]
          _ < (r : ℝ) * ε := by nlinarith
    rw [hw_avg, le_div_iff₀ hrR_pos] at hl_ge
    linarith

private def chainMap0 (ar : ℕ → ℕ) (maps : ∀ k : ℕ, Fin (ar k) → Fin (ar (k + 1))) :
    ∀ d : ℕ, Fin (ar 0) → Fin (ar d)
  | 0, l => l
  | d + 1, l => maps d (chainMap0 ar maps d l)

/-- **Proposition 3.9** (`s.positive_polynomials.tex:192-194`): if `k ≥ 1` and `M ⊆ PTF_k^+` is a
Boolean minion that does not satisfy the `k`-regularity condition, then `M` satisfies the layered
choice condition. -/
theorem proposition_irregularity_layeredChoice {k : ℕ} (hk : 1 ≤ k) {M : Minion Bool Bool}
    (hPTF : ∀ n f, f ∈ M.ops n → IsPositivePTF k f)
    (hnot : ¬ RegularityCondition k M) :
    LayeredChoiceCondition M := by
  classical
  rw [regularityCondition_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hwit⟩ := hnot
  have hheavy : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (hf : f ∈ M.ops n),
      ∃ A : Finset (Fin n),
        (0 < n → IsHeavySet k (ε / 2) f A) ∧ (A.card : ℝ) ≤ 4 * (k : ℝ) / ε ^ 2 := by
    intro n f hf
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨∅, fun h ↦ absurd h (by omega), by
        simp only [card_empty, CharP.cast_eq_zero]; positivity⟩
    · obtain ⟨A, hA, hcard⟩ := lemma_exists_heavy_set hk hPTF hε
        (fun m Q t hm hrep hM ↦ hwit m Q t hm hrep hM) hn hf
      exact ⟨A, fun _ ↦ hA, hcard⟩
  let K : ℕ := max 2 (max (Nat.floor (4 * (k : ℝ) / ε ^ 2)) (Nat.ceil (2 * (k : ℝ) / ε) + 1))
  let C : ChoiceFn M := fun n f hf ↦ Classical.choose (hheavy n f hf)
  have hC_heavy : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (hf : f ∈ M.ops n),
      0 < n → IsHeavySet k (ε / 2) f (C n f hf) := fun n f hf hn ↦
    (Classical.choose_spec (hheavy n f hf)).1 hn
  have hC_card : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (hf : f ∈ M.ops n),
      (C n f hf).card ≤ K := by
    intro n f hf
    have hle := (Classical.choose_spec (hheavy n f hf)).2
    have hfl : (C n f hf).card ≤ Nat.floor (4 * (k : ℝ) / ε ^ 2) :=
      Nat.le_floor hle
    exact hfl.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine layeredChoiceCondition_iff.2 ⟨K, C, le_max_left _ _, hC_card, ?_⟩
  intro ar har fs hfs maps hmaps
  by_contra hno
  push Not at hno
  have hKpos : 0 < K := lt_of_lt_of_le (by omega : 0 < 2) (le_max_left _ _)
  obtain ⟨Q₀, t₀, hrep₀⟩ := (hPTF (ar 0) (fs 0) (hfs 0 hKpos)).exists_normalized hk (har 0 hKpos)
  have hchain_comp : ∀ (j d : ℕ) (l : Fin (ar 0)),
      chainMap ar maps j d (chainMap0 ar maps j l) = chainMap0 ar maps (j + d) l := by
    intro j d l
    induction d with
    | zero => exact chainMap_zero ar maps j (chainMap0 ar maps j l)
    | succ d ih =>
      rw [chainMap_succ, ih]
      rfl
  have hchain_minor : ∀ j : ℕ, j < K → minor (fs 0) (chainMap0 ar maps j) = fs j := by
    intro j
    induction j with
    | zero =>
      intro _
      funext x
      rfl
    | succ j ih =>
      intro hj
      have h1 : minor (fs 0) (chainMap0 ar maps (j + 1)) =
          minor (minor (fs 0) (chainMap0 ar maps j)) (maps j) := by
        funext x
        rfl
      rw [h1, ih (by omega), hmaps j hj]
  let B (j : Fin K) : Finset (Fin (ar 0)) :=
    Finset.univ.filter fun l : Fin (ar 0) ↦
      chainMap0 ar maps j.1 l ∈ C (ar j.1) (fs j.1) (hfs j.1 j.2)
  have hmem_cast : ∀ {a b : ℕ} (hab : a = b) (ha : a < K) (hb : b < K) (l : Fin (ar 0)),
      chainMap0 ar maps b l ∈ C (ar b) (fs b) (hfs b hb) →
      chainMap0 ar maps a l ∈ C (ar a) (fs a) (hfs a ha) := by
    rintro a _ rfl _ _ _ h
    exact h
  have hdisj : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    refine Finset.disjoint_left.2 fun l h1 h2 ↦ ?_
    have hm1 := (Finset.mem_filter.1 h1).2
    have hm2 := (Finset.mem_filter.1 h2).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · let d := j₂.1 - j₁.1
      have hd : 0 < d := by omega
      have hid : j₁.1 + d < K := by omega
      have hcomp := hchain_comp j₁.1 d l
      have hm2' := hmem_cast (by omega : j₁.1 + d = j₂.1) hid j₂.2 l hm2
      rw [← hcomp] at hm2'
      exact Finset.notMem_empty _ (hno j₁.1 d hd hid ▸
        Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ hm1, hm2'⟩)
    · let d := j₁.1 - j₂.1
      have hd : 0 < d := by omega
      have hid : j₂.1 + d < K := by omega
      have hcomp := hchain_comp j₂.1 d l
      have hm1' := hmem_cast (by omega : j₂.1 + d = j₁.1) hid j₁.2 l hm1
      rw [← hcomp] at hm1'
      exact Finset.notMem_empty _ (hno j₂.1 d hd hid ▸
        Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ hm2, hm1'⟩)
  obtain ⟨hub, hpos, hnorm, hdeg, _, _⟩ := isNormalizedPosRep_iff.1 hrep₀
  have hQnn : ∀ S, 0 ≤ Q₀ S := fun S ↦ by
    by_cases hS : S = ∅
    · subst hS; rw [isUnbiased_iff.1 hub]
    · exact isPositivePoly_iff.1 hpos S hS
  have hB_ge : ∀ j : Fin K, ε / 2 ≤ ∑ l ∈ B j, coordWeight Q₀ l := by
    intro j
    let Qj := inducedPoly Q₀ (chainMap0 ar maps j.1)
    have hrepj : IsNormalizedPosRep k (fs j.1) Qj t₀ := by
      rw [← hchain_minor j.1 j.2]
      exact isNormalizedPosRep_inducedPoly hrep₀ (chainMap0 ar maps j.1)
    obtain ⟨u, huC, huw⟩ :=
      isHeavySet_iff.1 (hC_heavy (ar j.1) (fs j.1) (hfs j.1 j.2) (har j.1 j.2)) Qj t₀ hrepj
    have hpre_sub :
        (Finset.univ.filter fun l : Fin (ar 0) ↦ chainMap0 ar maps j.1 l = u) ⊆ B j := by
      intro l hl
      exact Finset.mem_filter.2 ⟨Finset.mem_univ l, (Finset.mem_filter.1 hl).2 ▸ huC⟩
    have hw_le : coordWeight Qj u ≤ ∑ l ∈ B j, coordWeight Q₀ l := by
      have h1 : coordWeight Qj u =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (ar 0)) ↦
            u ∈ T.image (chainMap0 ar maps j.1)), Q₀ T := by
        simp only [coordWeight_eq_sum, Qj, inducedPoly]
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext T
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨S, huS, hEq⟩ ↦ hEq ▸ huS,
            fun huT ↦ ⟨T.image (chainMap0 ar maps j.1), huT, rfl⟩⟩
        · intro S₁ _ S₂ _ hne
          exact Finset.disjoint_left.2 fun T h1 h2 ↦
            hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      rw [h1]
      have h2 : ∑ l ∈ B j, coordWeight Q₀ l =
          ∑ T : Finset (Fin (ar 0)), ((T ∩ B j).card : ℝ) * Q₀ T := by
        calc ∑ l ∈ B j, coordWeight Q₀ l
            = ∑ l ∈ B j, ∑ T : Finset (Fin (ar 0)), if l ∈ T then Q₀ T else 0 := by
                simp only [coordWeight_eq_sum, Finset.sum_filter]
          _ = ∑ T : Finset (Fin (ar 0)), ∑ l ∈ B j, if l ∈ T then Q₀ T else 0 := Finset.sum_comm
          _ = ∑ T : Finset (Fin (ar 0)), ((T ∩ B j).card : ℝ) * Q₀ T := by
                refine Finset.sum_congr rfl fun T _ ↦ ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hfil : (B j).filter (fun l ↦ l ∈ T) = T ∩ B j := by ext l; simp [and_comm]
                rw [hfil]
      rw [h2, Finset.sum_filter]
      refine Finset.sum_le_sum fun T _ ↦ ?_
      by_cases huT : u ∈ T.image (chainMap0 ar maps j.1)
      · simp only [huT, ↓reduceIte]
        obtain ⟨l, hlT, hlu⟩ := Finset.mem_image.1 huT
        have hlB : l ∈ B j := hpre_sub (Finset.mem_filter.2 ⟨Finset.mem_univ l, hlu⟩)
        have hge1 : (1 : ℝ) ≤ ((T ∩ B j).card : ℝ) := by
          exact_mod_cast Finset.card_pos.2 ⟨l, Finset.mem_inter.2 ⟨hlT, hlB⟩⟩
        nlinarith [hQnn T]
      · simp only [huT, ↓reduceIte]
        exact mul_nonneg (Nat.cast_nonneg _) (hQnn T)
    exact huw.trans hw_le
  have hsum_B : (K : ℝ) * (ε / 2) ≤ ∑ l : Fin (ar 0), coordWeight Q₀ l := by
    calc (K : ℝ) * (ε / 2) = ∑ _j : Fin K, (ε / 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin K, ∑ l ∈ B j, coordWeight Q₀ l := Finset.sum_le_sum fun j _ ↦ hB_ge j
      _ = ∑ l ∈ Finset.univ.biUnion B, coordWeight Q₀ l :=
            (Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ hdisj j₁ j₂ hne).symm
      _ ≤ ∑ l : Fin (ar 0), coordWeight Q₀ l :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ ↦ by
              rw [coordWeight_eq_sum]
              exact Finset.sum_nonneg fun S _ ↦ hQnn S
  have hsum_le : ∑ l : Fin (ar 0), coordWeight Q₀ l ≤ (k : ℝ) :=
    sum_coordWeight_le hub hpos hnorm hdeg
  have hK_gt : 2 * (k : ℝ) / ε < (K : ℝ) := by
    have h1 : 2 * (k : ℝ) / ε ≤ (Nat.ceil (2 * (k : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * (k : ℝ) / ε) : ℝ) < (K : ℝ) := by
      have : Nat.ceil (2 * (k : ℝ) / ε) + 1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
      exact_mod_cast (by omega : Nat.ceil (2 * (k : ℝ) / ε) < K)
    linarith
  have hK_mul : (k : ℝ) < (K : ℝ) * (ε / 2) := by
    have := (div_lt_iff₀ hε).1 hK_gt
    linarith
  linarith

end Papers.arxiv_2509_26248
