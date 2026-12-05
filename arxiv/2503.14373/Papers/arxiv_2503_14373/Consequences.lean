module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbora Batíková, Tomáš J. Kepka,
   Petr C. Němec, "Size-minimal combinatorial designs of staircase type", arXiv:2503.14373,
   https://arxiv.org/abs/2503.14373. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_14373/README.md.
-/

public import Papers.arxiv_2503_14373.SecondObservations

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# Section 5: A Few Consequences, Nagura's Prime Theorem, and Record Values of `delta(n)`

This module formalizes Section 5 (Proposition 5.1, Proposition 5.2, Remark 5.3 including an
elementary Chebyshev proof of Nagura's 1952 `(x, 6x/5)` prime-interval theorem under standard
Lean axioms, and Proposition 5.4) of Barbora Batíková, Tomáš J. Kepka, and Petr C. Němec,
*Size-minimal combinatorial designs of staircase type* (`arXiv:2503.14373`, Math. Slovaca 76
(2026), 291–301).

## Main declarations

- `Papers.arxiv_2503_14373.nagura_exists_prime_real`,
  `Papers.arxiv_2503_14373.nagura_exists_prime_nat`,
  `Papers.arxiv_2503_14373.nagura_sharp_24`,
  `Papers.arxiv_2503_14373.exists_prime_gt_and_three_mul_lt_four_mul`,
  `Papers.arxiv_2503_14373.rem5_3_exists_prime_lt_four_thirds`: Remark 5.3 and Nagura's theorem.
- `Papers.arxiv_2503_14373.forall_lt_delta_lt_iff`: Proposition 5.1.
- `Papers.arxiv_2503_14373.forall_composite_lt_delta_lt_iff`: Proposition 5.2.
- `Papers.arxiv_2503_14373.delta_sq_add_self`,
  `Papers.arxiv_2503_14373.forall_gt_delta_lt_iff`: Proposition 5.4.

## Source correspondence

- `main.tex`, Section 5 (`main.tex:279-296`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14373

/-! ### 1. Remark 5.3 (`main.tex:292`) and Nagura's `(x, 6x/5)` Prime Theorem -/

private noncomputable def logFact (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log n

private noncomputable def stirlingMain (t : ℝ) : ℝ :=
  t * Real.log t - t + 1

private lemma stirlingMain_diff_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * Real.log a ≤ stirlingMain b - stirlingMain a ∧
      stirlingMain b - stirlingMain a ≤ (b - a) * Real.log b := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h2
  have hlo : 0 ≤ b * (Real.log b - Real.log a) - (b - a) := by
    have hmul : b * (Real.log a - Real.log b) ≤ b * (a / b - 1) :=
      mul_le_mul_of_nonneg_left h1 hb.le
    have hsim : b * (a / b - 1) = a - b := by field_simp
    linarith
  have hhi : a * (Real.log b - Real.log a) - (b - a) ≤ 0 := by
    have hmul : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left h2 ha.le
    have hsim : a * (b / a - 1) = b - a := by field_simp
    linarith
  dsimp only [stirlingMain]
  exact ⟨by linarith, by linarith⟩

private lemma logFact_nat_bounds {N : ℕ} (hN : 1 ≤ N) :
    stirlingMain N ≤ ∑ n ∈ Finset.Icc 1 N, Real.log n ∧
      ∑ n ∈ Finset.Icc 1 N, Real.log n ≤ stirlingMain N + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [stirlingMain]
  | succ k hk ih =>
    have hsum : ∑ n ∈ Finset.Icc 1 (k + 1), Real.log n =
        (∑ n ∈ Finset.Icc 1 k, Real.log n) + Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hdiff := stirlingMain_diff_bounds (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
      (by exact_mod_cast hk) (by exact_mod_cast Nat.le_succ k)
    have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by
      push_cast
      ring
    rw [hsub, one_mul, one_mul] at hdiff
    rw [hsum]
    exact ⟨by linarith [ih.1, hdiff.2], by linarith [ih.2, hdiff.1]⟩

private lemma logFact_bounds {x : ℝ} (hx : 1 ≤ x) :
    stirlingMain x - Real.log x ≤ logFact x ∧ logFact x ≤ stirlingMain x + Real.log x := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨hloN, hhiN⟩ := logFact_nat_bounds hN1
  obtain ⟨hdlo, hdhi⟩ := stirlingMain_diff_bounds hN_pos hN_le
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_mono : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_le
  have hdiff_nn : 0 ≤ stirlingMain x - stirlingMain (N : ℝ) :=
    (mul_nonneg (by linarith) hlogN_nn).trans hdlo
  have hdiff_le : stirlingMain x - stirlingMain (N : ℝ) ≤ Real.log x := by
    have h1 : (x - (N : ℝ)) * Real.log x ≤ 1 * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.lt_floor_add_one x]) hlogx_nn
    linarith
  dsimp only [logFact]
  exact ⟨by linarith, by linarith⟩

private lemma card_filter_dvd_Icc (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
  have heq : (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · by_contra hq0
        have hqz : q = 0 := by omega
        subst hqz
        omega
      · refine (Nat.le_div_iff_mul_le hd).mpr ?_
        rw [mul_comm]
        exact hmN
    · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd hq1, ?_⟩, ⟨q, rfl⟩⟩
      have h := (Nat.le_div_iff_mul_le hd).mp hqle
      linarith [mul_comm q d]
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
    Nat.card_Icc]
  exact Nat.add_sub_cancel (N / d) 1

private lemma logFact_eq_sum_vonMangoldt (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, Real.log m =
      ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∑ m ∈ Finset.Icc 1 N, Real.log m =
      ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d :=
    Finset.sum_congr rfl fun m _ ↦ ArithmeticFunction.vonMangoldt_sum.symm
  rw [h1]
  have h2 : ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d =
      ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
        if d ∣ m then ArithmeticFunction.vonMangoldt d else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm1, (Nat.le_of_dvd hm1 hdvd).trans hmN⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_filter_dvd_Icc N d (Finset.mem_Icc.mp hd).1]

private lemma floor_div_nat (x : ℝ) (k : ℕ) : ⌊x / (k : ℝ)⌋₊ = ⌊x⌋₊ / k := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp
  rcases lt_or_ge x 0 with hx_neg | hx_nn
  · have hdiv_neg : x / (k : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hx_neg.le (Nat.cast_nonneg k)
    rw [Nat.floor_of_nonpos hdiv_neg, Nat.floor_of_nonpos hx_neg.le, Nat.zero_div]
  · refine le_antisymm ?_ ?_
    · rw [Nat.le_div_iff_mul_le hk_pos]
      rw [Nat.le_floor_iff hx_nn]
      have hle := Nat.floor_le (div_nonneg hx_nn (Nat.cast_nonneg k))
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
      have hmul := (le_div_iff₀ hkR).mp hle
      push_cast
      exact hmul
    · rw [Nat.le_floor_iff (div_nonneg hx_nn (Nat.cast_nonneg k))]
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
      rw [le_div_iff₀ hkR]
      have hmul : (⌊x⌋₊ / k) * k ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ k
      have hcast : (((⌊x⌋₊ / k) * k : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hmul
      push_cast at hcast
      exact hcast.trans (Nat.floor_le hx_nn)

private lemma logFact_div_eq_sum (x : ℝ) (k : ℕ) :
    logFact (x / k) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt d * (((⌊x⌋₊ / d) / k : ℕ) : ℝ) := by
  dsimp only [logFact]
  rw [floor_div_nat, logFact_eq_sum_vonMangoldt]
  have hsub : Finset.Icc 1 (⌊x⌋₊ / k) ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k d]
  · intro d hd hdnot
    simp only [Finset.mem_Icc, not_and, not_le] at hd hdnot
    have hgt : ⌊x⌋₊ / k < d := hdnot hd.1
    have hzero : (⌊x⌋₊ / d) / k = 0 := by
      rw [Nat.div_div_eq_div_mul, mul_comm d k, ← Nat.div_div_eq_div_mul]
      exact Nat.div_eq_of_lt hgt
    simp [hzero]

private def chebWeightZ (q : ℕ) : ℤ :=
  (q : ℤ) - (q / 2 : ℕ) - (q / 3 : ℕ) - (q / 5 : ℕ) + (q / 30 : ℕ)

private lemma chebWeightZ_bounds (q : ℕ) : 0 ≤ chebWeightZ q ∧ chebWeightZ q ≤ 1 := by
  dsimp only [chebWeightZ]
  omega

private noncomputable def chebU (x : ℝ) : ℝ :=
  logFact x - logFact (x / 2) - logFact (x / 3) - logFact (x / 5) + logFact (x / 30)

private lemma chebU_eq_sum (x : ℝ) :
    chebU x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt d * (chebWeightZ (⌊x⌋₊ / d) : ℝ) := by
  dsimp only [chebU]
  have h1 := logFact_eq_sum_vonMangoldt ⌊x⌋₊
  have h2 := logFact_div_eq_sum x 2
  have h3 := logFact_div_eq_sum x 3
  have h5 := logFact_div_eq_sum x 5
  have h30 := logFact_div_eq_sum x 30
  norm_num at h2 h3 h5 h30
  change (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, Real.log m) - logFact (x / 2) - logFact (x / 3) -
    logFact (x / 5) + logFact (x / 30) = _
  rw [h1, h2, h3, h5, h30, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [chebWeightZ, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma psi_div_eq_sum_ite (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Chebyshev.psi (x / k) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        ArithmeticFunction.vonMangoldt d * (if k ≤ ⌊x⌋₊ / d then (1 : ℝ) else 0) := by
  rw [Chebyshev.psi]
  have hfl : ⌊x / (k : ℝ)⌋₊ = ⌊x⌋₊ / k := floor_div_nat x k
  rw [hfl]
  have hIoc : Finset.Ioc 0 (⌊x⌋₊ / k) = Finset.Icc 1 (⌊x⌋₊ / k) := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hIoc]
  have hsub : Finset.Icc 1 (⌊x⌋₊ / k) ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    by_cases hkd : k ≤ ⌊x⌋₊ / d
    · simp [hkd]
    · exfalso
      apply hkd
      have hd_le : d ≤ ⌊x⌋₊ / k := (Finset.mem_Icc.mp hd).2
      have hmul : d * k ≤ ⌊x⌋₊ := (Nat.le_div_iff_mul_le hk).mp hd_le
      refine (Nat.le_div_iff_mul_le hd1).mpr ?_
      rw [mul_comm]
      exact hmul
  · intro d hd hdnot
    simp only [Finset.mem_Icc, not_and, not_le] at hd hdnot
    have hgt : ⌊x⌋₊ / k < d := hdnot hd.1
    have hnot_le : ¬ (k ≤ ⌊x⌋₊ / d) := by
      intro hkd
      have hmul : k * d ≤ ⌊x⌋₊ := (Nat.le_div_iff_mul_le hd.1).mp hkd
      have hd_le : d ≤ ⌊x⌋₊ / k := by
        refine (Nat.le_div_iff_mul_le hk).mpr ?_
        rw [mul_comm]
        exact hmul
      omega
    simp [hnot_le]

private lemma chebU_le_psi (x : ℝ) : chebU x ≤ Chebyshev.psi x := by
  rw [chebU_eq_sum, Chebyshev.psi]
  have hIcc : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hIcc]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hw : (chebWeightZ (⌊x⌋₊ / d) : ℝ) ≤ 1 := by exact_mod_cast (chebWeightZ_bounds _).2
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  nlinarith

private lemma psi_sub_psi_div_six_le_chebU (x : ℝ) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤ chebU x := by
  have h1 : Chebyshev.psi x = Chebyshev.psi (x / (1 : ℕ)) := by simp
  have h6 : Chebyshev.psi (x / 6) = Chebyshev.psi (x / (6 : ℕ)) := by norm_num
  rw [h1, h6, psi_div_eq_sum_ite x le_rfl, psi_div_eq_sum_ite x (by norm_num),
    ← Finset.sum_sub_distrib, chebU_eq_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  have hZ : (if 1 ≤ ⌊x⌋₊ / d then (1 : ℤ) else 0) - (if 6 ≤ ⌊x⌋₊ / d then 1 else 0) ≤
      chebWeightZ (⌊x⌋₊ / d) := by
    dsimp only [chebWeightZ]
    split_ifs
    all_goals omega
  have hR : (if 1 ≤ ⌊x⌋₊ / d then (1 : ℝ) else 0) - (if 6 ≤ ⌊x⌋₊ / d then 1 else 0) ≤
      (chebWeightZ (⌊x⌋₊ / d) : ℝ) := by
    exact_mod_cast hZ
  nlinarith

private lemma psi_four_term_le_chebU (x : ℝ) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) + Chebyshev.psi (x / 7) - Chebyshev.psi (x / 10) ≤
      chebU x := by
  have h1 : Chebyshev.psi x = Chebyshev.psi (x / (1 : ℕ)) := by simp
  have h6 : Chebyshev.psi (x / 6) = Chebyshev.psi (x / (6 : ℕ)) := by norm_num
  have h7 : Chebyshev.psi (x / 7) = Chebyshev.psi (x / (7 : ℕ)) := by norm_num
  have h10 : Chebyshev.psi (x / 10) = Chebyshev.psi (x / (10 : ℕ)) := by norm_num
  rw [h1, h6, h7, h10, psi_div_eq_sum_ite x le_rfl, psi_div_eq_sum_ite x (by norm_num),
    psi_div_eq_sum_ite x (by norm_num), psi_div_eq_sum_ite x (by norm_num),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, chebU_eq_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  set q := ⌊x⌋₊ / d
  have hZ : (if 1 ≤ q then (1 : ℤ) else 0) - (if 6 ≤ q then 1 else 0) +
      (if 7 ≤ q then 1 else 0) - (if 10 ≤ q then 1 else 0) ≤ chebWeightZ q := by
    dsimp only [chebWeightZ]
    split_ifs
    all_goals omega
  have hR : (if 1 ≤ q then (1 : ℝ) else 0) - (if 6 ≤ q then 1 else 0) +
      (if 7 ≤ q then 1 else 0) - (if 10 ≤ q then 1 else 0) ≤ (chebWeightZ q : ℝ) := by
    exact_mod_cast hZ
  nlinarith

private noncomputable def chebA : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private noncomputable def chebB : ℝ := (6 / 5 : ℝ) * chebA

private lemma log_30_eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  have h30 : (30 : ℝ) = 2 * 3 * 5 := by norm_num
  rw [h30, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

private lemma chebA_bounds : (92129 / 100000 : ℝ) ≤ chebA ∧ chebA ≤ 92130 / 100000 := by
  dsimp only [chebA]
  rw [log_30_eq]
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9],
         by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]⟩

private lemma chebB_bounds : (110554 / 100000 : ℝ) ≤ chebB ∧ chebB ≤ 110556 / 100000 := by
  dsimp only [chebB]
  obtain ⟨hlo, hhi⟩ := chebA_bounds
  exact ⟨by linarith, by linarith⟩

private lemma chebU_bounds {x : ℝ} (hx : 30 ≤ x) :
    chebA * x - 5 * Real.log x + 5 ≤ chebU x ∧ chebU x ≤ chebA * x + 5 * Real.log x - 7 := by
  have h1 := logFact_bounds (x := x) (by linarith)
  have h2 := logFact_bounds (x := x / 2) (by linarith)
  have h3 := logFact_bounds (x := x / 3) (by linarith)
  have h5 := logFact_bounds (x := x / 5) (by linarith)
  have h30 := logFact_bounds (x := x / 30) (by linarith)
  have hx_ne : x ≠ 0 := by linarith
  have hmain :
      stirlingMain x - stirlingMain (x / 2) - stirlingMain (x / 3) -
        stirlingMain (x / 5) + stirlingMain (x / 30) = chebA * x - 1 := by
    dsimp only [stirlingMain, chebA]
    rw [Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num),
      Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num)]
    ring
  have herr :
      Real.log x + Real.log (x / 2) + Real.log (x / 3) + Real.log (x / 5) + Real.log (x / 30) =
        5 * Real.log x - (Real.log 2 + Real.log 3 + Real.log 5 + Real.log 30) := by
    rw [Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num),
      Real.log_div hx_ne (by norm_num), Real.log_div hx_ne (by norm_num)]
    ring
  have hlog900 : 6 < Real.log 2 + Real.log 3 + Real.log 5 + Real.log 30 := by
    rw [log_30_eq]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  dsimp only [chebU]
  exact ⟨by linarith [h1.1, h2.2, h3.2, h5.2, h30.1],
         by linarith [h1.2, h2.1, h3.1, h5.1, h30.2]⟩

private lemma lcmUpto_le_three_pow {n : ℕ} (hn : n < 30) : Nat.lcmUpto n ≤ 3 ^ n := by
  have hdec : ∀ k < 30, Nat.lcmUpto k ≤ 3 ^ k := by decide
  exact hdec n hn

private lemma psi_le_chebB_mul_add {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x ≤ chebB * x + (3 / 2 : ℝ) * Real.log x ^ 2 := by
  suffices h : ∀ N : ℕ, ∀ y : ℝ, 1 ≤ y → ⌊y⌋₊ ≤ N →
      Chebyshev.psi y ≤ chebB * y + (3 / 2 : ℝ) * Real.log y ^ 2 from
    h ⌊x⌋₊ x hx le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro y hy1 hyN
    by_cases hy30 : y < 30
    · have hfl_lt : ⌊y⌋₊ < 30 := (Nat.floor_lt (by linarith)).mpr hy30
      have hlcm : Nat.lcmUpto ⌊y⌋₊ ≤ 3 ^ ⌊y⌋₊ := lcmUpto_le_three_pow hfl_lt
      have hpsi_eq : Chebyshev.psi y = Real.log (Nat.lcmUpto ⌊y⌋₊ : ℝ) := by
        rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
      have hlog_le : Real.log (Nat.lcmUpto ⌊y⌋₊ : ℝ) ≤ (⌊y⌋₊ : ℝ) * Real.log 3 := by
        have hpos : (0 : ℝ) < Nat.lcmUpto ⌊y⌋₊ := by exact_mod_cast Nat.lcmUpto_pos ⌊y⌋₊
        have hle : (Nat.lcmUpto ⌊y⌋₊ : ℝ) ≤ (3 : ℝ) ^ ⌊y⌋₊ := by exact_mod_cast hlcm
        simpa [Real.log_pow] using Real.log_le_log hpos hle
      have hlog3_le_B : Real.log 3 ≤ chebB := by
        linarith [Real.log_three_lt_d9, chebB_bounds.1]
      have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      have hfl_nn : (0 : ℝ) ≤ ⌊y⌋₊ := Nat.cast_nonneg _
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hsq_nn : 0 ≤ (3 / 2 : ℝ) * Real.log y ^ 2 := by positivity
      rw [hpsi_eq]
      nlinarith
    · push Not at hy30
      have hy6_ge1 : 1 ≤ y / 6 := by linarith
      have hfl_lt : ⌊y / 6⌋₊ < N := by
        have hfl6 : ⌊y / 6⌋₊ = ⌊y⌋₊ / 6 := by simpa using floor_div_nat y 6
        have hfl_ge30 : 30 ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hy30
        omega
      have hih := ih ⌊y / 6⌋₊ hfl_lt (y / 6) hy6_ge1 le_rfl
      have hstep := (psi_sub_psi_div_six_le_chebU y).trans (chebU_bounds hy30).2
      have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
        have h6 : (6 : ℝ) = 2 * 3 := by norm_num
        rw [h6, Real.log_mul (by norm_num) (by norm_num)]
      have hlog6_lo : 179 / 100 ≤ Real.log 6 := by
        linarith [hlog6, Real.log_two_gt_d9, Real.log_three_gt_d9]
      have hlog6_hi : Real.log 6 ≤ 180 / 100 := by
        linarith [hlog6, Real.log_two_lt_d9, Real.log_three_lt_d9]
      have hlogy6 : Real.log (y / 6) = Real.log y - Real.log 6 :=
        Real.log_div (by linarith) (by norm_num)
      rw [hlogy6] at hih
      have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
      have hBA : chebB * (y / 6) + chebA * y = chebB * y := by
        dsimp only [chebB]
        ring
      nlinarith

private lemma psi_sub_theta_le_three_psi_sqrt {y : ℝ} (hy : 1 ≤ y) :
    Chebyshev.psi y - Chebyshev.theta y ≤ 3 * Chebyshev.psi (Real.sqrt y) := by
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi y
  have hsqrt : Real.sqrt y = y ^ (2 : ℝ)⁻¹ := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  have h3 : Chebyshev.psi (y ^ (3 : ℝ)⁻¹) ≤ Chebyshev.psi (y ^ (2 : ℝ)⁻¹) :=
    Chebyshev.psi_mono (Real.rpow_le_rpow_of_exponent_le hy (by norm_num))
  have h5 : Chebyshev.psi (y ^ (5 : ℝ)⁻¹) ≤ Chebyshev.psi (y ^ (2 : ℝ)⁻¹) :=
    Chebyshev.psi_mono (Real.rpow_le_rpow_of_exponent_le hy (by norm_num))
  rw [hsqrt]
  linarith

private lemma exists_prime_Ioc_of_theta_lt {x y : ℝ} (_hx : 0 ≤ x)
    (hlt : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  by_contra hnone
  push Not at hnone
  have hy_nn : 0 ≤ y := by
    by_contra hy_neg
    have hy_zero : Chebyshev.theta y = 0 := Chebyshev.theta_eq_zero_of_lt_two (by linarith)
    linarith [Chebyshev.theta_nonneg x]
  have hsub : (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime ⊆ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    have hp_le_y : (p : ℝ) ≤ y :=
      (by exact_mod_cast hp.1.2 : (p : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy_nn)
    have hp_le_x : (p : ℝ) ≤ x := by
      by_contra hgt
      have hgt_y := hnone p hp.2 (lt_of_not_ge hgt)
      linarith
    exact Nat.le_floor hp_le_x
  have hle : Chebyshev.theta y ≤ Chebyshev.theta x := by
    rw [Chebyshev.theta, Chebyshev.theta]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
  linarith

private lemma nagura_exists_prime_large {x : ℝ} (hx : 250000 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ 5 * (p : ℝ) < 6 * x := by
  set y : ℝ := (1199 / 1000 : ℝ) * x
  have hy_ge : 299750 ≤ y := by
    dsimp only [y]
    linarith
  set s : ℝ := Real.sqrt y
  set w : ℝ := Real.sqrt s
  have hy_nn : 0 ≤ y := by linarith
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg y
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hs_sq : w ^ 2 = s := Real.sq_sqrt hs_nn
  have hy_sq : s ^ 2 = y := Real.sq_sqrt hy_nn
  have hy_w4 : w ^ 4 = y := by
    calc w ^ 4 = (w ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [hs_sq]
      _ = y := hy_sq
  have hw23 : 23 ≤ w := by
    have hpow : (23 : ℝ) ^ 4 ≤ w ^ 4 := by
      rw [hy_w4]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hw_pos.le hpow
  have hs1 : 1 ≤ s := by nlinarith [hs_sq, hw23]
  have hy30 : 30 ≤ y := by linarith
  have hx30 : 30 ≤ x := by linarith
  have hx7_30 : 30 ≤ x / 7 := by linarith
  have hx6_1 : 1 ≤ x / 6 := by linarith
  have hx10_1 : 1 ≤ x / 10 := by linarith
  have hlog20_lt : Real.log 20 < 3 := by
    have h20 : (20 : ℝ) = 2 * 2 * 5 := by norm_num
    rw [h20, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlogw : Real.log w ≤ 2 + w / 20 := by
    have h1 : Real.log (w / 20) ≤ w / 20 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hw_pos.ne' (by norm_num)] at h1
    linarith
  have hlogs : Real.log s ≤ 4 + w / 10 := by
    have h1 : Real.log s = 2 * Real.log w := by
      rw [← hs_sq, Real.log_pow]
      ring
    linarith
  have hlogy : Real.log y ≤ 8 + w / 5 := by
    have h1 : Real.log y = 2 * Real.log s := by
      rw [← hy_sq, Real.log_pow]
      ring
    linarith
  have hx_le_y : x ≤ y := by
    dsimp only [y]
    linarith
  have hlogx : Real.log x ≤ 8 + w / 5 :=
    (Real.log_le_log (by linarith) hx_le_y).trans hlogy
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogs_nn : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hpsi_x :
      Chebyshev.psi x ≤ (206 / 175 : ℝ) * chebA * x + 10 * Real.log x + 3 * Real.log x ^ 2 := by
    have h4 := (psi_four_term_le_chebU x).trans (chebU_bounds hx30).2
    have hpsi6 := psi_le_chebB_mul_add hx6_1
    have hpsi10 := psi_le_chebB_mul_add hx10_1
    have hpsi7 := (chebU_bounds hx7_30).1.trans (chebU_le_psi (x / 7))
    have hlogx6 : Real.log (x / 6) ≤ Real.log x :=
      Real.log_le_log (by positivity) (by linarith)
    have hlogx10 : Real.log (x / 10) ≤ Real.log x :=
      Real.log_le_log (by positivity) (by linarith)
    have hlogx7 : Real.log (x / 7) ≤ Real.log x :=
      Real.log_le_log (by positivity) (by linarith)
    have hsq6 : Real.log (x / 6) ^ 2 ≤ Real.log x ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hx6_1) hlogx6 2
    have hsq10 : Real.log (x / 10) ^ 2 ≤ Real.log x ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg hx10_1) hlogx10 2
    have hcoef : chebA * x + chebB * (x / 6) + chebB * (x / 10) - chebA * (x / 7) =
        (206 / 175 : ℝ) * chebA * x := by
      dsimp only [chebB]
      ring
    linarith
  have htheta_x :
      Chebyshev.theta x ≤ (108452 / 100000 : ℝ) * x + 10 * Real.log x + 3 * Real.log x ^ 2 := by
    have h1 := (Chebyshev.theta_le_psi x).trans hpsi_x
    have h2 : (206 / 175 : ℝ) * chebA ≤ 108452 / 100000 := by linarith [chebA_bounds.2]
    nlinarith
  have htheta_y :
      (110462 / 100000 : ℝ) * x - 5 * Real.log y -
        3 * ((110556 / 100000 : ℝ) * s + (3 / 2 : ℝ) * Real.log s ^ 2) ≤
      Chebyshev.theta y := by
    have hpsi_y := (chebU_bounds hy30).1.trans (chebU_le_psi y)
    have hcp := psi_sub_theta_le_three_psi_sqrt (by linarith : 1 ≤ y)
    have hpsi_s := psi_le_chebB_mul_add hs1
    have hB_s : chebB * s ≤ (110556 / 100000 : ℝ) * s :=
      mul_le_mul_of_nonneg_right chebB_bounds.2 hs_nn
    have hA_y : (110462 / 100000 : ℝ) * x ≤ chebA * y := by
      dsimp only [y]
      nlinarith [chebA_bounds.1]
    linarith
  have htheta_lt : Chebyshev.theta x < Chebyshev.theta y := by
    have hx_eq : x = (1000 / 1199 : ℝ) * w ^ 4 := by
      rw [hy_w4]
      dsimp only [y]
      ring
    have hlogs_sq : Real.log s ^ 2 ≤ (4 + w / 10) ^ 2 :=
      pow_le_pow_left₀ hlogs_nn hlogs 2
    have hlogx_sq : Real.log x ^ 2 ≤ (8 + w / 5) ^ 2 :=
      pow_le_pow_left₀ hlogx_nn hlogx 2
    set u : ℝ := w - 23
    have hu : 0 ≤ u := by linarith
    have hw_u : w = u + 23 := by ring
    have hpoly :
        3 * ((110556 / 100000 : ℝ) * (u + 23) ^ 2 + (3 / 2 : ℝ) * (4 + (u + 23) / 10) ^ 2) +
          5 * (8 + (u + 23) / 5) + 10 * (8 + (u + 23) / 5) + 3 * (8 + (u + 23) / 5) ^ 2 <
        (201 / 10000 : ℝ) * ((1000 / 1199 : ℝ) * (u + 23) ^ 4) := by
      have hdiff :
          (201 / 10000 : ℝ) * ((1000 / 1199 : ℝ) * (u + 23) ^ 4) -
            (3 * ((110556 / 100000 : ℝ) * (u + 23) ^ 2 + (3 / 2 : ℝ) * (4 + (u + 23) / 10) ^ 2) +
              5 * (8 + (u + 23) / 5) + 10 * (8 + (u + 23) / 5) + 3 * (8 + (u + 23) / 5) ^ 2) =
            (201 / 11990 : ℝ) * u ^ 4 + (9246 / 5995 : ℝ) * u ^ 3 +
              (745285821 / 14987500 : ℝ) * u ^ 2 + (4792340133 / 7493750 : ℝ) * u +
              31366400559 / 14987500 := by
        ring
      have hpos :
          0 < (201 / 11990 : ℝ) * u ^ 4 + (9246 / 5995 : ℝ) * u ^ 3 +
            (745285821 / 14987500 : ℝ) * u ^ 2 + (4792340133 / 7493750 : ℝ) * u +
            31366400559 / 14987500 := by
        positivity
      linarith
    rw [← hw_u] at hpoly
    rw [hs_sq] at hpoly
    rw [← hx_eq] at hpoly
    linarith
  obtain ⟨p, hp, hgt, hle_y⟩ := exists_prime_Ioc_of_theta_lt (by linarith) htheta_lt
  refine ⟨p, hp, hgt, ?_⟩
  dsimp only [y] at hle_y
  linarith

private def checkNoWheel6Sq (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d * d then true
    else (n % d != 0) && (n % (d + 2) != 0) && checkNoWheel6Sq n fuel (d + 6)

private lemma checkNoWheel6Sq_sound {n : ℕ} :
    ∀ (fuel start k : ℕ), checkNoWheel6Sq n fuel start = true →
      k < fuel → (start + 6 * k) * (start + 6 * k) ≤ n →
      n % (start + 6 * k) ≠ 0 ∧ n % (start + 6 * k + 2) ≠ 0
  | 0, _, _, _, hk, _ => by omega
  | fuel + 1, start, 0, h, _, hsq => by
    unfold checkNoWheel6Sq at h
    rw [Nat.add_zero] at hsq ⊢
    rw [ite_eq_right (by omega)] at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨h.1.1, h.1.2⟩
  | fuel + 1, start, k + 1, h, hk, hsq => by
    unfold checkNoWheel6Sq at h
    have hstart_sq : start * start ≤ n := by nlinarith
    rw [ite_eq_right (by omega)] at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have heq : start + 6 * (k + 1) = (start + 6) + 6 * k := by omega
    rw [heq] at hsq ⊢
    exact checkNoWheel6Sq_sound fuel (start + 6) k h.2 (by omega) hsq

private def isPrimeWheelFast (n : ℕ) : Bool :=
  decide (5 ≤ n ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧ n < 297025) && checkNoWheel6Sq n 90 5

private lemma prime_of_isPrimeWheelFast {n : ℕ} (h : isPrimeWheelFast n = true) : n.Prime := by
  unfold isPrimeWheelFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hn5, hodd, hmod3, hn_bd⟩, hnodiv⟩
  by_contra hnp
  have hd_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hd_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  generalize n.minFac = d at hd_pr hd_dvd hd_sq
  have hd_ne2 : d ≠ 2 := by
    rintro rfl
    have h0 := Nat.mod_eq_zero_of_dvd hd_dvd
    omega
  have hd_ne3 : d ≠ 3 := by
    rintro rfl
    exact hmod3 (Nat.mod_eq_zero_of_dvd hd_dvd)
  have hd_mod2 : d % 2 ≠ 0 := by
    intro hm0
    rcases hd_pr.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hm0) with h1 | h2
    · omega
    · exact hd_ne2 h2.symm
  have hd_mod3 : d % 3 ≠ 0 := by
    intro hm0
    rcases hd_pr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hm0) with h1 | h3
    · omega
    · exact hd_ne3 h3.symm
  have hd_ge5 : 5 ≤ d := by
    have h2 := hd_pr.two_le
    omega
  have hk_lt : (d - 5) / 6 < 90 := by
    have hd_lt : d < 545 := by nlinarith
    omega
  have hbase_le : 5 + 6 * ((d - 5) / 6) ≤ d := by omega
  have hbase_sq : (5 + 6 * ((d - 5) / 6)) * (5 + 6 * ((d - 5) / 6)) ≤ n :=
    (Nat.mul_le_mul hbase_le hbase_le).trans (sq d ▸ hd_sq)
  obtain ⟨hne1, hne2⟩ := checkNoWheel6Sq_sound 90 5 ((d - 5) / 6) hnodiv hk_lt hbase_sq
  have hd_cases : d = 5 + 6 * ((d - 5) / 6) ∨ d = 5 + 6 * ((d - 5) / 6) + 2 := by omega
  have hmod0 : n % d = 0 := Nat.mod_eq_zero_of_dvd hd_dvd
  rcases hd_cases with hd1 | hd2
  · rw [hd1] at hmod0
    exact hne1 hmod0
  · rw [hd2] at hmod0
    exact hne2 hmod0

private def naguraLadder : List ℕ :=
  [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409,
   487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981,
   7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051,
   63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977, 273569]

private def checkNaguraChain : ℕ → List ℕ → Bool
  | _, [] => true
  | a, p :: ps => decide (a < p ∧ 5 * p < 6 * a) && checkNaguraChain p ps

private lemma naguraLadder_primes_lo : (naguraLadder.take 35).all isPrimeWheelFast = true := by
  decide

private lemma naguraLadder_primes_hi : (naguraLadder.drop 35).all isPrimeWheelFast = true := by
  decide

private lemma naguraLadder_chain : checkNaguraChain 25 naguraLadder = true := by
  decide

private lemma naguraLadder_last : naguraLadder.getLast? = some 273569 := by
  decide

private lemma exists_prime_of_naguraChain {x : ℝ} :
    ∀ (a : ℕ) (ps : List ℕ) (last : ℕ),
      ps.getLast? = some last →
      (∀ p ∈ ps, p.Prime) →
      checkNaguraChain a ps = true →
      (a : ℝ) ≤ x →
      x < (last : ℝ) →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ 5 * (p : ℝ) < 6 * x
  | _, [], _, hlast, _, _, _, _ => by simp at hlast
  | a, p :: ps, last, hlast, hprimes, hchain, hax, hxlast => by
    unfold checkNaguraChain at hchain
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchain
    rcases lt_or_ge x (p : ℝ) with hxp | hpx
    · refine ⟨p, hprimes p (List.mem_cons_self), hxp, ?_⟩
      have h56 : (5 * p : ℝ) < 6 * (a : ℝ) := by exact_mod_cast hchain.1.2
      linarith
    · cases ps with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        linarith
      | cons q rest =>
        simp only [List.getLast?_cons_cons] at hlast
        exact exists_prime_of_naguraChain p (q :: rest) last hlast
          (fun r hr ↦ hprimes r (List.mem_cons_of_mem p hr)) hchain.2 hpx hxlast

/-- Remark 5.3 (`main.tex:292`) — Nagura's 1952 theorem (real form): for every real `x ≥ 25`,
there exists a prime `p` with `x < p` and `5 * p < 6 * x`. -/
theorem nagura_exists_prime_real {x : ℝ} (hx : 25 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ 5 * (p : ℝ) < 6 * x := by
  rcases lt_or_ge x 250000 with hlt | hge
  · have hpr : ∀ p ∈ naguraLadder, p.Prime := by
      intro p hp
      rw [← List.take_append_drop 35 naguraLadder, List.mem_append] at hp
      rcases hp with hlo | hhi
      · exact prime_of_isPrimeWheelFast (List.all_eq_true.mp naguraLadder_primes_lo p hlo)
      · exact prime_of_isPrimeWheelFast (List.all_eq_true.mp naguraLadder_primes_hi p hhi)
    have hlo : ((25 : ℕ) : ℝ) ≤ x := by
      push_cast
      exact hx
    have hhi : x < ((273569 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact exists_prime_of_naguraChain 25 naguraLadder 273569 naguraLadder_last hpr
      naguraLadder_chain hlo hhi
  · exact nagura_exists_prime_large hge

/-- Remark 5.3 (`main.tex:292`) — Nagura's 1952 theorem (integer form): for every integer
`n ≥ 25`, there exists a prime `p` with `n < p` and `5 * p < 6 * n`. -/
theorem nagura_exists_prime_nat {n : ℕ} (hn : 25 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n := by
  obtain ⟨p, hp, hgt, hlt⟩ := nagura_exists_prime_real (x := (n : ℝ)) (by exact_mod_cast hn)
  exact ⟨p, hp, by exact_mod_cast hgt, by exact_mod_cast hlt⟩

/-- Sharpness of Nagura's threshold at `n = 24`: no prime `p` satisfies `24 < p` and
`5 * p < 6 * 24`. -/
theorem nagura_sharp_24 : ¬ ∃ p : ℕ, p.Prime ∧ 24 < p ∧ 5 * p < 6 * 24 := by
  rintro ⟨p, hp, hgt, hlt⟩
  have hpf : isPrimeFast p = true := isPrimeFast_iff.mpr hp
  have hp_cases : p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 := by omega
  rcases hp_cases with rfl | rfl | rfl | rfl
  · exact absurd hpf (by decide)
  · exact absurd hpf (by decide)
  · exact absurd hpf (by decide)
  · exact absurd hpf (by decide)

/-- Remark 5.3 (`main.tex:292`) integer `(n, 4n/3)` form: for every `n ≥ 9`, there exists a
prime `q` satisfying `n < q` and `3 * q < 4 * n`. -/
theorem exists_prime_gt_and_three_mul_lt_four_mul {n : ℕ} (hn : 9 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ n < q ∧ 3 * q < 4 * n := by
  rcases lt_or_ge n 25 with hlt | hge
  · rcases lt_or_ge n 11 with h11 | h11
    · exact ⟨11, isPrimeFast_iff.mp (by decide), by omega, by omega⟩
    rcases lt_or_ge n 13 with h13 | h13
    · exact ⟨13, isPrimeFast_iff.mp (by decide), by omega, by omega⟩
    rcases lt_or_ge n 17 with h17 | h17
    · exact ⟨17, isPrimeFast_iff.mp (by decide), by omega, by omega⟩
    rcases lt_or_ge n 19 with h19 | h19
    · exact ⟨19, isPrimeFast_iff.mp (by decide), by omega, by omega⟩
    rcases lt_or_ge n 23 with h23 | h23
    · exact ⟨23, isPrimeFast_iff.mp (by decide), by omega, by omega⟩
    · exact ⟨29, isPrimeFast_iff.mp (by decide), by omega, by omega⟩
  · obtain ⟨q, hq, hgt, h56⟩ := nagura_exists_prime_nat hge
    exact ⟨q, hq, hgt, by omega⟩

/-- Sharpness of `(n, 4n/3)` at `n = 8`: no prime `q` satisfies `8 < q` and `3 * q < 4 * 8`. -/
theorem not_exists_prime_gt_eight_lt_four_thirds :
    ¬ ∃ q : ℕ, q.Prime ∧ 8 < q ∧ 3 * q < 4 * 8 := by
  rintro ⟨q, hq, hgt, hlt⟩
  have hqf : isPrimeFast q = true := isPrimeFast_iff.mpr hq
  have hq_cases : q = 9 ∨ q = 10 := by omega
  rcases hq_cases with rfl | rfl
  · exact absurd hqf (by decide)
  · exact absurd hqf (by decide)

/-- Remark 5.3 (`main.tex:292`): if `p` is a prime with `11 ≤ p`, then there exists at least one
prime `q` satisfying `p < q` and `(q : ℝ) < 4 * (p : ℝ) / 3`. -/
theorem rem5_3_exists_prime_lt_four_thirds {p : ℕ} (_hp : p.Prime) (hp11 : 11 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < 4 * (p : ℝ) / 3 := by
  obtain ⟨q, hq, hgt, hlt⟩ := exists_prime_gt_and_three_mul_lt_four_mul (n := p) (by omega)
  refine ⟨q, hq, hgt, ?_⟩
  have hR : (3 * (q : ℝ)) < 4 * (p : ℝ) := by exact_mod_cast hlt
  linarith

/-! ### 2. Propositions 5.1, 5.2, and 5.4 (`main.tex:279-296`) -/

/-- Proposition 5.1 (`main.tex:279`): for `n ≥ 1`, `delta m < delta n` for every `1 ≤ m < n`
iff `n = 1` or `n` is prime. -/
theorem forall_lt_delta_lt_iff {n : ℕ} (hn : 0 < n) :
    (∀ m : ℕ, 0 < m → m < n → delta m < delta n) ↔ n = 1 ∨ n.Prime := by
  constructor
  · intro hrec
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le (show 4 ≤ n by
      by_contra hlt4
      have hcases : n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl
      · exact hnot.2 Nat.prime_two
      · exact hnot.2 Nat.prime_three) with rfl | hgt4
    · have h3 := hrec 3 (by norm_num) (by norm_num)
      have hd3 : delta 3 = 4 := (delta_eq_add_one_iff (by norm_num)).mpr (Or.inr Nat.prime_three)
      have hd4 : delta 4 = 4 := delta_sq (k := 2) (by norm_num)
      omega
    · have hn6 : 6 ≤ n := by
        by_contra hlt6
        have hn5 : n = 5 := by omega
        subst hn5
        exact hnot.2 (isPrimeFast_iff.mp (by decide))
      obtain ⟨p, hp, hgt, hle2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
      have hp_lt_n : p < n := lt_of_le_of_ne (hle2.trans (Nat.mul_div_le n 2)) fun heq ↦
        hnot.2 (heq ▸ hp)
      have hdp : delta p = p + 1 := (obs3_9_i hp).1
      have hlt_rec : p + 1 < delta n := hdp ▸ hrec p hp.pos hp_lt_n
      have he_ge2 : 2 ≤ eps n := by
        by_contra he1
        have he_pos : 0 < eps n := eps_pos hn
        have he_eq : eps n = 1 := by omega
        have hd_n : delta n = n + 1 := by
          rw [delta_eq_eps_add_div hn, he_eq, Nat.div_one, add_comm]
        rcases (delta_eq_add_one_iff hn).mp hd_n with h1 | hpr
        · exact hnot.1 h1
        · exact hnot.2 hpr
      have hrs : eps n ≤ n / eps n := eps_le_div_eps hn
      have hmul : eps n * (n / eps n) = n := Nat.mul_div_cancel' (eps_dvd hn)
      have hdn_le : 2 * delta n ≤ n + 4 := by
        rw [delta_eq_eps_add_div hn]
        nlinarith
      omega
  · rintro (rfl | hp)
    · intro m hm0 hlt1
      omega
    · intro m hm0 hmn
      have hdm : delta m ≤ m + 1 := delta_le_add_one hm0
      have hdn : delta n = n + 1 := (obs3_9_i hp).1
      omega

private def checkProp5_2Small (n : ℕ) : Bool :=
  let lhs := (List.range' 4 (n - 4)).all (fun m ↦
    isPrimeFast m || decide (deltaFast m < deltaFast n))
  let rhs := decide (n = 1 ∨ n = 8 ∨ n = 21) || isPrimeFast n ||
    (decide (n % 2 = 0) && isPrimeFast (n / 2))
  lhs == rhs

private lemma checkProp5_2Small_all :
    (List.range' 1 49).all checkProp5_2Small = true := by
  decide

/-- Proposition 5.2 (`main.tex:283`): for `n ≥ 1`, `delta m < delta n` for every composite
`m < n` iff `n = p` or `n = 2 * p` for a prime `p`, or `n ∈ {1, 8, 21}`. -/
theorem forall_composite_lt_delta_lt_iff {n : ℕ} (hn : 0 < n) :
    (∀ m : ℕ, 1 < m → ¬ m.Prime → m < n → delta m < delta n) ↔
      (∃ p : ℕ, p.Prime ∧ (n = p ∨ n = 2 * p)) ∨ n ∈ ({1, 8, 21} : Finset ℕ) := by
  constructor
  · intro hrec
    rcases le_or_gt n 49 with hle49 | hgt49
    · have hall := List.all_eq_true.mp checkProp5_2Small_all n
        (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
      unfold checkProp5_2Small at hall
      have hbeq := beq_iff_eq.mp hall
      have heq : (((List.range' 4 (n - 4)).all (fun m ↦
          isPrimeFast m || decide (deltaFast m < deltaFast n))) = true) ↔
        ((decide (n = 1 ∨ n = 8 ∨ n = 21) || isPrimeFast n ||
          (decide (n % 2 = 0) && isPrimeFast (n / 2))) = true) := by
        rw [hbeq]
      have hlhs : ((List.range' 4 (n - 4)).all (fun m ↦
          isPrimeFast m || decide (deltaFast m < deltaFast n))) = true := by
        rw [List.all_eq_true]
        intro m hm
        rw [List.mem_range'] at hm
        obtain ⟨i, hi, hmi⟩ := hm
        by_cases hmp : isPrimeFast m = true
        · simp [hmp]
        · simp only [hmp, Bool.false_or, decide_eq_true_eq]
          have hm_np : ¬ m.Prime := fun hp ↦ hmp (isPrimeFast_iff.mpr hp)
          have hd_m := (eps_eq_epsFast_of_le_256 (n := m) (by omega) (by omega)).2
          have hd_n := (eps_eq_epsFast_of_le_256 hn (by omega)).2
          rw [← hd_m, ← hd_n]
          exact hrec m (by omega) hm_np (by omega)
      have hrhs := heq.mp hlhs
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrhs
      rcases hrhs with ((h1821 | hpf) | ⟨heven, hpf2⟩)
      · refine Or.inr ?_
        rcases h1821 with rfl | rfl | rfl
        · decide
        · decide
        · decide
      · exact Or.inl ⟨n, isPrimeFast_iff.mp hpf, Or.inl rfl⟩
      · exact Or.inl ⟨n / 2, isPrimeFast_iff.mp hpf2, Or.inr (by omega)⟩
    · by_cases hp12 : ∃ p : ℕ, p.Prime ∧ (n = p ∨ n = 2 * p)
      · exact Or.inl hp12
      exfalso
      push Not at hp12
      by_cases hp34 : ∃ p : ℕ, p.Prime ∧ (n = 3 * p ∨ n = 4 * p)
      · rcases hp34 with ⟨p, hp, rfl | rfl⟩
        · obtain ⟨q, hq, hpq, h3q⟩ :=
            exists_prime_gt_and_three_mul_lt_four_mul (n := p) (by omega)
          have h2q_lt : 2 * q < 3 * p := by omega
          have h2q_np : ¬ (2 * q).Prime := by
            intro hpr
            rcases hpr.eq_one_or_self_of_dvd 2 ⟨q, rfl⟩ with h1 | h2
            · omega
            · omega
          have hd2q : delta (2 * q) = q + 2 := (obs3_9_ii hq).1
          have hd3p : delta (3 * p) = p + 3 := (obs3_9_iii hp).1
          have hodd_p : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
          have hodd_q : Odd q := hq.eq_two_or_odd'.resolve_left (by omega)
          have hp2_le_q : p + 2 ≤ q := by
            rcases hodd_p with ⟨kp, rfl⟩
            rcases hodd_q with ⟨kq, rfl⟩
            omega
          have hlt_d := hrec (2 * q) (by omega) h2q_np h2q_lt
          omega
        · obtain ⟨q, hq, hpq, h3q⟩ :=
            exists_prime_gt_and_three_mul_lt_four_mul (n := p) (by omega)
          have h3q_np : ¬ (3 * q).Prime := by
            intro hpr
            rcases hpr.eq_one_or_self_of_dvd 3 ⟨q, rfl⟩ with h1 | h2
            · omega
            · omega
          have hd3q : delta (3 * q) = q + 3 := (obs3_9_iii hq).1
          have hd4p : delta (4 * p) = p + 4 := (obs3_9_iv hp).1
          have hodd_p : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
          have hodd_q : Odd q := hq.eq_two_or_odd'.resolve_left (by omega)
          have hp2_le_q : p + 2 ≤ q := by
            rcases hodd_p with ⟨kp, rfl⟩
            rcases hodd_q with ⟨kq, rfl⟩
            omega
          have hlt_d := hrec (3 * q) (by omega) h3q_np h3q
          omega
      · push Not at hp34
        have hnotin_41 :
            n ∉ ({4, 6, 8, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40} : Finset ℕ) := by
          intro hmem
          have hmax : ∀ m ∈ ({4, 6, 8, 16, 18, 24, 25, 27, 30, 32, 35, 36, 40} : Finset ℕ),
              m ≤ 40 := by decide
          have hle := hmax n hmem
          omega
        have h4dn : 4 * delta n < n + 12 :=
          (four_mul_delta_lt_add_twelve_iff hn).mpr
            ⟨fun p hp _ ↦ ⟨(hp12 p hp).1, (hp12 p hp).2, (hp34 p hp).1, (hp34 p hp).2⟩,
             hnotin_41⟩
        set k := n / 4
        obtain ⟨t, ht, hkt, ht2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
        have ht_lt_2k : t < 2 * k := lt_of_le_of_ne ht2k fun heq ↦ by
          rcases ht.eq_one_or_self_of_dvd 2 ⟨k, heq⟩ with h1 | h2
          · omega
          · omega
        have h2t_lt_n : 2 * t < n := by omega
        have h2t_np : ¬ (2 * t).Prime := by
          intro hpr
          rcases hpr.eq_one_or_self_of_dvd 2 ⟨t, rfl⟩ with h1 | h2
          · omega
          · omega
        have hd2t : delta (2 * t) = t + 2 := (obs3_9_ii ht).1
        have hlt_d := hrec (2 * t) (by omega) h2t_np h2t_lt_n
        omega
  · rintro (⟨p, hp, rfl | rfl⟩ | hfin)
    · intro m hm1 _ hmn
      exact (forall_lt_delta_lt_iff hp.pos).mpr (Or.inr hp) m (by omega) hmn
    · intro m hm1 hm_np hmn
      have hd2p : delta (2 * p) = p + 2 := (obs3_9_ii hp).1
      have hreal : (delta m : ℝ) ≤ ((m : ℝ) + 4) / 2 :=
        (lemma4_2_i (n := m) (by omega)).mpr fun ⟨hpr, _⟩ ↦ hm_np hpr
      have h2dm : 2 * delta m ≤ m + 4 := by
        have hR : (2 * delta m : ℝ) ≤ (m + 4 : ℕ) := by
          push_cast
          linarith
        exact_mod_cast hR
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hfin
      rcases hfin with rfl | rfl | rfl
      · intro m hm1 _ hlt1
        omega
      · intro m hm1 hm_np hm8
        have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
        have hd8 : delta 8 = 6 := (eps_and_delta_of_checkEpsCert (n := 8) (e := 2) (by decide)).2
        rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd Nat.prime_two hm_np
        · exact absurd Nat.prime_three hm_np
        · have hd4 : delta 4 = 4 := delta_sq (k := 2) (by norm_num)
          omega
        · exact absurd (isPrimeFast_iff.mp (by decide)) hm_np
        · have hd6 : delta 6 = 5 :=
            (eps_and_delta_of_checkEpsCert (n := 6) (e := 2) (by decide)).2
          omega
        · exact absurd (isPrimeFast_iff.mp (by decide)) hm_np
      · intro m hm1 hm_np hm21
        have hd_m := (eps_eq_epsFast_of_le_256 (n := m) (by omega) (by omega)).2
        have hd_21 : delta 21 = 10 :=
          (eps_and_delta_of_checkEpsCert (n := 21) (e := 3) (by decide)).2
        rw [hd_m, hd_21]
        have hall : (List.range' 2 19).all (fun k ↦
            isPrimeFast k || decide (deltaFast k < 10)) = true := by decide
        have hk := List.all_eq_true.mp hall m (List.mem_range'.mpr ⟨m - 2, by omega, by omega⟩)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
        rcases hk with hpf | hlt10
        · exact absurd (isPrimeFast_iff.mp hpf) hm_np
        · exact hlt10

/-- Explicit value `delta (k ^ 2 + k) = 2 * k + 1` for `k ≥ 1` (used in Proposition 5.4,
`main.tex:294`). -/
theorem delta_sq_add_self {k : ℕ} (hk : 1 ≤ k) : delta (k ^ 2 + k) = 2 * k + 1 := by
  have hn : 0 < k ^ 2 + k := by positivity
  have he_eq : eps (k ^ 2 + k) = k := by
    refine le_antisymm ?_ (le_eps hn ⟨k + 1, by ring⟩ (by omega))
    rw [eps_le_iff hn]
    intro d _ hsq
    nlinarith
  have hdiv : (k ^ 2 + k) / k = k + 1 := by
    rw [show k ^ 2 + k = k * (k + 1) by ring, Nat.mul_div_cancel_left _ (by omega)]
  rw [delta_eq_eps_add_div hn, he_eq, hdiv]
  ring

/-- Proposition 5.4 (`main.tex:294`): for `n ≥ 1`, `delta n < delta m` for every `m > n` iff
`n = k ^ 2` or `n = k ^ 2 + k` for some `k ≥ 1`. -/
theorem forall_gt_delta_lt_iff {n : ℕ} (hn : 0 < n) :
    (∀ m : ℕ, n < m → delta n < delta m) ↔
      ∃ k : ℕ, 1 ≤ k ∧ (n = k ^ 2 ∨ n = k ^ 2 + k) := by
  constructor
  · intro hgt_all
    set k := n.sqrt
    have hk1 : 1 ≤ k := by
      have h1 : 1 ≤ n.sqrt ↔ 1 * 1 ≤ n := Nat.le_sqrt
      exact h1.mpr hn
    have hk_lo : k ^ 2 ≤ n := by
      rw [sq]
      exact Nat.sqrt_le n
    have hk_hi : n < (k + 1) ^ 2 := by
      rw [sq]
      exact Nat.lt_succ_sqrt n
    rcases eq_or_lt_of_le hk_lo with heq | hstrict
    · exact ⟨k, hk1, Or.inl heq.symm⟩
    · have hd_succ : delta ((k + 1) ^ 2) = 2 * (k + 1) := delta_sq (by omega)
      have hdn_lt : delta n < 2 * k + 2 := by
        have h := hgt_all ((k + 1) ^ 2) hk_hi
        omega
      have h2k_lt_sqrt : (2 * k : ℝ) < 2 * Real.sqrt n := by
        have hkR : (k : ℝ) < Real.sqrt n := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
          exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hstrict)
        linarith
      have hsqrt_le : 2 * Real.sqrt n ≤ (delta n : ℝ) := two_sqrt_le_delta hn
      have h2k_lt_dn : 2 * k < delta n := by
        have hR : ((2 * k : ℕ) : ℝ) < (delta n : ℝ) := by
          push_cast
          linarith
        exact_mod_cast hR
      have hdn_eq : delta n = 2 * k + 1 := by omega
      have hn_le : n ≤ k ^ 2 + k := by
        have hle_R : 2 * Real.sqrt n ≤ ((2 * k + 1 : ℕ) : ℝ) := by
          rw [← hdn_eq]
          exact hsqrt_le
        have hsq_R : (2 * Real.sqrt n) ^ 2 ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle_R 2
        have h4n_R : 4 * (n : ℝ) ≤ (4 * k ^ 2 + 4 * k + 1 : ℕ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq_R
          push_cast at hsq_R ⊢
          linarith
        have h4n : 4 * n ≤ 4 * k ^ 2 + 4 * k + 1 := by exact_mod_cast h4n_R
        omega
      rcases eq_or_lt_of_le hn_le with hn_eq | hlt_kk
      · exact ⟨k, hk1, Or.inr hn_eq⟩
      · exfalso
        have hcontra := hgt_all (k ^ 2 + k) hlt_kk
        rw [hdn_eq, delta_sq_add_self hk1] at hcontra
        omega
  · rintro ⟨k, hk1, rfl | rfl⟩
    · intro m hm
      rw [delta_sq hk1]
      have hm0 : 0 < m := by omega
      have hlt_sqrt : (2 * k : ℝ) < 2 * Real.sqrt m := by
        have hkR : (k : ℝ) < Real.sqrt m := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
          exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hm)
        linarith
      have hR : ((2 * k : ℕ) : ℝ) < (delta m : ℝ) := by
        push_cast
        linarith [two_sqrt_le_delta hm0]
      exact_mod_cast hR
    · intro m hm
      rw [delta_sq_add_self hk1]
      have hm0 : 0 < m := by omega
      have h4m : (2 * k + 1) ^ 2 < 4 * m := by nlinarith
      have hlt_sqrt : ((2 * k + 1 : ℕ) : ℝ) < 2 * Real.sqrt m := by
        have hsq : (((2 * k + 1 : ℕ) : ℝ)) ^ 2 < (2 * Real.sqrt m) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          have hR : (((2 * k + 1) ^ 2 : ℕ) : ℝ) < ((4 * m : ℕ) : ℝ) := by exact_mod_cast h4m
          push_cast at hR ⊢
          linarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have hR : ((2 * k + 1 : ℕ) : ℝ) < (delta m : ℝ) :=
        hlt_sqrt.trans_le (two_sqrt_le_delta hm0)
      exact_mod_cast hR

end Papers.arxiv_2503_14373
