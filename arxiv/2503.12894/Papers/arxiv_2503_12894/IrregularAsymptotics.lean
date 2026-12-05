module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, Eitan
   Yaakobi, "Function-Correcting Codes for b-Symbol Read Channels", arXiv:2503.12894 (v1),
   https://arxiv.org/abs/2503.12894. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12894.IrregularBounds
public import PaperLib.InformationTheory.Coding.EntropyTail
public import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Entropy-Pinsker Upper Bounds and Matrix Monotonicity for $N_b(\mathbf{B})$
(`arXiv:2503.12894v1`, Section 4.5–4.6)

This module formalizes the non-asymptotic Gilbert–Varshamov / Pinsker upper bounds on
`minIrregularHammingLength` ($N_H(M, D)$) and `minIrregularBSymbolLength` ($N_b(M, D)$),
entrywise off-diagonal monotonicity ($N_b(\mathbf{B}) \le N_b(M, D)$), and the resulting
upper-bound corollaries from Section 4 of Anamika Singh, Abhay Kumar Singh, and Eitan Yaakobi,
*"Function-Correcting Codes for $b$-Symbol Read Channels"* (`arXiv:2503.12894v1`):

## Main declarations

* `log_mul_one_sub_qaryEntropyBase_eq_binaryKLDiv`: exact identity
  `Real.log q * (1 - Real.qaryEntropyBase q δ) = InformationTheory.binaryKLDiv δ (1 - 1 / q)`
  for `2 ≤ q` and `δ ∈ [0, 1)`.
* `lemma_4_8`: non-asymptotic Gilbert–Varshamov / Pinsker upper bound on
  `minIrregularHammingLength F (constOffDiagMatrix M D)` for `2 ≤ q`, `10 ≤ D`, and `M ≤ D ^ 2`
  (Lemma 4.8, proved sharply at `r = ⌊RHS⌋₊` without any ceiling `+ 1` loss).
* `lemma_4_9`: $b$-symbol upper bound on `minIrregularBSymbolLength F b (constOffDiagMatrix M D)`
  for `2 ≤ q`, `1 ≤ b`, `q ^ (b - 1) < M`, `9 + b ≤ D`, and `M ≤ (D - b + 1) ^ 2` (Lemma 4.9),
  together with `lemma_4_9_counterexample_small_M` showing `q ^ (b - 1) < M` is necessary.
* `lemma_4_10`: entrywise off-diagonal monotonicity
  `minIrregularBSymbolLength F b B ≤ minIrregularBSymbolLength F b (constOffDiagMatrix M D)`
  whenever `B i j ≤ D` for all `i ≠ j` (Lemma 4.10).
* `corollary_4_11`, `corollary_4_11_div`, `corollary_4_12`: matrix upper-bound corollaries
  combining Lemma 4.10 with Lemmas 4.7 and 4.9 (Corollaries 4.11 and 4.12).
-/

public section

namespace Papers.arxiv_2503_12894

/-! ### 1. Analytic Logarithmic, Entropy, and Pinsker Estimates -/

section AnalyticHelpers

/-- For any natural number `10 ≤ D`, `2 < Real.log D`. -/
theorem two_lt_log_of_ten_le {D : ℕ} (hD : 10 ≤ D) : 2 < Real.log (D : ℝ) := by
  have hexp1 : Real.exp 1 < 2.719 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h10 : (10 : ℝ) ≤ D := by exact_mod_cast hD
  have hexp2 : Real.exp 2 < (D : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  rw [← Real.log_exp 2]
  exact Real.log_lt_log (Real.exp_pos 2) hexp2

/-- For any natural number `10 ≤ D`, `4 * Real.log D < D`. -/
theorem four_mul_log_lt_of_ten_le {D : ℕ} (hD : 10 ≤ D) : 4 * Real.log (D : ℝ) < (D : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, D = 10 + k := ⟨D - 10, by omega⟩
  induction k with
  | zero =>
    rw [Nat.add_zero]
    have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (100 : ℝ) < (Real.exp 1) ^ 5 :=
      lt_trans (by norm_num : (100 : ℝ) < 2.718 ^ 5)
        (pow_lt_pow_left₀ hexp1 (by norm_num) (by decide))
    have hexp5 : (Real.exp 1) ^ 5 = (Real.exp (5 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    rw [hexp5] at hpow
    have h10_lt : (10 : ℝ) < Real.exp (5 / 2) := by nlinarith [Real.exp_pos (5 / 2)]
    have hlog10 : Real.log (10 : ℝ) < 5 / 2 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 10) h10_lt
      rwa [Real.log_exp] at h
    push_cast; linarith
  | succ k ih =>
    have hm10 : (10 : ℝ) ≤ ((10 + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 10 k
    have hm_pos : (0 : ℝ) < ((10 + k : ℕ) : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < ((10 + (k + 1) : ℕ) : ℝ) := by positivity
    have hlog_step :
        Real.log ((10 + (k + 1) : ℕ) : ℝ) =
          Real.log ((10 + k : ℕ) : ℝ) +
            Real.log (((10 + (k + 1) : ℕ) : ℝ) / ((10 + k : ℕ) : ℝ)) := by
      rw [← Real.log_mul hm_pos.ne' (div_pos hm1_pos hm_pos).ne', mul_div_cancel₀ _ hm_pos.ne']
    have hlog_div :
        Real.log (((10 + (k + 1) : ℕ) : ℝ) / ((10 + k : ℕ) : ℝ)) ≤
          1 / ((10 + k : ℕ) : ℝ) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have hsub : ((10 + (k + 1) : ℕ) : ℝ) / ((10 + k : ℕ) : ℝ) - 1 =
          1 / ((10 + k : ℕ) : ℝ) := by
        push_cast; field_simp [hm_pos.ne']; ring
      linarith
    have hinv_le : 1 / ((10 + k : ℕ) : ℝ) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) hm10
    have hih := ih (Nat.le_add_right 10 k)
    have hcast : ((10 + (k + 1) : ℕ) : ℝ) = ((10 + k : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith [hih, hlog_step, hlog_div, hinv_le, hcast]

/-- **Exact bridge between $q$-ary entropy complement and binary Kullback–Leibler divergence**:
for `2 ≤ q` and `δ ∈ [0, 1)`,
`Real.log q * (1 - Real.qaryEntropyBase q δ) = InformationTheory.binaryKLDiv δ (1 - 1 / q)`. -/
theorem log_mul_one_sub_qaryEntropyBase_eq_binaryKLDiv {q : ℕ} (hq2 : 2 ≤ q) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Real.log (q : ℝ) * (1 - Real.qaryEntropyBase q δ) =
      InformationTheory.binaryKLDiv δ (1 - 1 / (q : ℝ)) := by
  have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have h1mδ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · rw [Real.qaryEntropyBase_zero, sub_zero, mul_one, InformationTheory.binaryKLDiv_zero_left,
      show 1 - (1 - 1 / (q : ℝ)) = (q : ℝ)⁻¹ by ring, Real.log_inv, neg_neg]
  · rw [Real.qaryEntropyBase_eq_logb, InformationTheory.binaryKLDiv_def]
    simp only [Real.logb]
    have hp0_eq : 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [hq_pos.ne']
    have h1mp0_eq : 1 - (1 - 1 / (q : ℝ)) = 1 / (q : ℝ) := by ring
    rw [h1mp0_eq, hp0_eq, Real.log_div hδ_pos.ne' (div_pos hq1_pos hq_pos).ne',
      Real.log_div hq1_pos.ne' hq_pos.ne', Real.log_div h1mδ_pos.ne' (one_div_pos.mpr hq_pos).ne',
      one_div, Real.log_inv]
    field_simp [hlogq_pos.ne']
    ring

/-- Core non-asymptotic Gilbert–Varshamov / Pinsker inequality at the integer floor `r = ⌊x⌋₊`:
for `2 ≤ q` and `10 ≤ D`, setting
`x = q * (D - 1) / (q * (1 - √(log D / D)) - 1)` and `r = ⌊x⌋₊`, we have `0 ≤ x` and
`D ^ 2 * hammingBallVolume q r (D - 1) < q ^ r`. -/
private lemma sq_mul_hammingBallVolume_lt_pow_floor {q D : ℕ} (hq2 : 2 ≤ q) (hD : 10 ≤ D) :
    let x : ℝ :=
      (q : ℝ) * (D - 1 : ℕ) / ((q : ℝ) * (1 - Real.sqrt (Real.log D / D)) - 1)
    0 ≤ x ∧ D ^ 2 * TauCeti.hammingBallVolume q ⌊x⌋₊ (D - 1) < q ^ ⌊x⌋₊ := by
  intro x
  have hD10 : (10 : ℝ) ≤ D := by exact_mod_cast hD
  have hD_pos : (0 : ℝ) < D := by linarith
  have hlogD_gt2 : 2 < Real.log D := two_lt_log_of_ten_le hD
  have h4logD : 4 * Real.log D < D := four_mul_log_lt_of_ten_le hD
  set ε : ℝ := Real.sqrt (Real.log D / D)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos (by linarith) hD_pos)
  have hε_sq : ε ^ 2 = Real.log D / D := Real.sq_sqrt (div_nonneg (by linarith) hD_pos.le)
  have hDε2 : (D : ℝ) * ε ^ 2 = Real.log D := by
    rw [hε_sq]; exact mul_div_cancel₀ _ hD_pos.ne'
  have hDε_sq : ((D : ℝ) * ε) ^ 2 = (D : ℝ) * Real.log D := by linear_combination (D : ℝ) * hDε2
  have hε_lt_half : ε < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_lt_sqrt (div_nonneg (by linarith) hD_pos.le) ?_
    rw [div_lt_iff₀ hD_pos]; linarith
  have hDε_gt4 : 4 < (D : ℝ) * ε := by
    have h16 : (16 : ℝ) < ((D : ℝ) * ε) ^ 2 := by
      rw [hDε_sq]; nlinarith only [hlogD_gt2, hD10]
    nlinarith only [h16, mul_pos hD_pos hε_pos]
  have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < q := by linarith
  set p₀ : ℝ := 1 - 1 / (q : ℝ)
  have hp₀_ge_half : 1 / 2 ≤ p₀ := by
    dsimp [p₀]
    have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq_ge2
    linarith
  have hp₀_lt1 : p₀ < 1 := by dsimp [p₀]; linarith [one_div_pos.mpr hq_pos]
  have hpε_pos : 0 < p₀ - ε := by linarith
  have hden_eq : (q : ℝ) * (1 - ε) - 1 = (q : ℝ) * (p₀ - ε) := by
    dsimp [p₀]; field_simp [hq_pos.ne']; ring
  have hDm1_eq : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
  have hx_eq : x = ((D - 1 : ℕ) : ℝ) / (p₀ - ε) := by
    dsimp [x]; rw [hden_eq, mul_div_mul_left _ _ hq_pos.ne']
  have hx_gt_D : (D : ℝ) < x := by
    rw [hx_eq, hDm1_eq, lt_div_iff₀ hpε_pos]
    nlinarith only [hDε_gt4, hp₀_lt1, hD10]
  have hx_nonneg : 0 ≤ x := by linarith
  refine ⟨hx_nonneg, ?_⟩
  set r : ℕ := ⌊x⌋₊
  have hr_gt_xm1 : x - 1 < (r : ℝ) := Nat.sub_one_lt_floor x
  have hD_le_r : D ≤ r := Nat.le_floor hx_gt_D.le
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set r₀ : ℝ := x - 1
  have hr₀_eq : r₀ = ((D : ℝ) - 1 - p₀ + ε) / (p₀ - ε) := by
    dsimp [r₀]; rw [hx_eq, hDm1_eq]; field_simp [hpε_pos.ne']; ring
  have hnum_r₀_pos : 0 < (D : ℝ) - 1 - p₀ + ε := by linarith
  have hr₀_pos : 0 < r₀ := by rw [hr₀_eq]; exact div_pos hnum_r₀_pos hpε_pos
  have hp₀r₀_eq :
      p₀ * r₀ - ((D : ℝ) - 1) = ((D : ℝ) * ε - p₀ ^ 2 - (1 - p₀) * ε) / (p₀ - ε) := by
    rw [hr₀_eq]; field_simp [hpε_pos.ne']; ring
  have hp₀r₀_ge : ((D : ℝ) * ε - 1) / (p₀ - ε) ≤ p₀ * r₀ - ((D : ℝ) - 1) := by
    rw [hp₀r₀_eq]
    refine div_le_div_of_nonneg_right ?_ hpε_pos.le
    nlinarith only [hp₀_ge_half, hp₀_lt1, hε_lt_half, hε_pos]
  have hp₀r₀_pos : 0 < p₀ * r₀ - ((D : ℝ) - 1) :=
    lt_of_lt_of_le (div_pos (by linarith) hpε_pos) hp₀r₀_ge
  have hp₀r_gt : p₀ * r₀ < p₀ * (r : ℝ) := mul_lt_mul_of_pos_left hr_gt_xm1 (by linarith)
  have hmon_r :
      (p₀ * r₀ - ((D : ℝ) - 1)) ^ 2 / r₀ < (p₀ * (r : ℝ) - ((D : ℝ) - 1)) ^ 2 / (r : ℝ) := by
    rw [div_lt_div_iff₀ hr₀_pos hr_pos]
    have hid :
        (p₀ * (r : ℝ) - ((D : ℝ) - 1)) ^ 2 * r₀ - (p₀ * r₀ - ((D : ℝ) - 1)) ^ 2 * (r : ℝ) =
          ((r : ℝ) - r₀) * ((p₀ * (r : ℝ)) * (p₀ * r₀) - ((D : ℝ) - 1) ^ 2) := by ring
    have h1 : (D : ℝ) - 1 < p₀ * r₀ := by linarith only [hp₀r₀_pos]
    have h2 : (D : ℝ) - 1 < p₀ * (r : ℝ) := by linarith only [h1, hp₀r_gt]
    have hprod_gt : ((D : ℝ) - 1) ^ 2 < (p₀ * (r : ℝ)) * (p₀ * r₀) := by
      rw [sq]; exact mul_lt_mul'' h2 h1 (by linarith only [hD10]) (by linarith only [hD10])
    have hpos_diff : 0 < ((r : ℝ) - r₀) * ((p₀ * (r : ℝ)) * (p₀ * r₀) - ((D : ℝ) - 1) ^ 2) :=
      mul_pos (sub_pos.mpr hr_gt_xm1) (sub_pos.mpr hprod_gt)
    linarith only [hid, hpos_diff]
  have hr₀_gt_log : Real.log D < (p₀ * r₀ - ((D : ℝ) - 1)) ^ 2 / r₀ := by
    have hsq_ge :
        (((D : ℝ) * ε - 1) / (p₀ - ε)) ^ 2 / r₀ ≤ (p₀ * r₀ - ((D : ℝ) - 1)) ^ 2 / r₀ :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (by linarith) hpε_pos.le) hp₀r₀_ge 2) hr₀_pos.le
    have hsimp_q :
        (((D : ℝ) * ε - 1) / (p₀ - ε)) ^ 2 / r₀ =
          ((D : ℝ) * ε - 1) ^ 2 / ((p₀ - ε) * ((D : ℝ) - 1 - p₀ + ε)) := by
      rw [hr₀_eq]; field_simp [hpε_pos.ne', hnum_r₀_pos.ne']
    refine lt_of_lt_of_le ?_ hsq_ge
    rw [hsimp_q, lt_div_iff₀ (mul_pos hpε_pos hnum_r₀_pos)]
    have hprod_lt : (p₀ - ε) * ((D : ℝ) - 1 - p₀ + ε) < (1 - ε) * (D : ℝ) :=
      mul_lt_mul'' (by linarith only [hp₀_lt1]) (by linarith only [hpε_pos])
        hpε_pos.le hnum_r₀_pos.le
    have hmul_log :
        Real.log D * ((p₀ - ε) * ((D : ℝ) - 1 - p₀ + ε)) <
          Real.log D * ((1 - ε) * (D : ℝ)) :=
      mul_lt_mul_of_pos_left hprod_lt (by linarith only [hlogD_gt2])
    have hexp_rhs :
        ((D : ℝ) * ε - 1) ^ 2 - Real.log D * ((1 - ε) * (D : ℝ)) =
          ((D : ℝ) * ε) * (Real.log D - 2) + 1 := by linear_combination hDε_sq
    have hpos_rhs : 0 < ((D : ℝ) * ε) * (Real.log D - 2) + 1 :=
      add_pos (mul_pos (by linarith only [hDε_gt4]) (sub_pos.mpr hlogD_gt2)) zero_lt_one
    linarith only [hmul_log, hexp_rhs, hpos_rhs]
  set δ : ℝ := ((D - 1 : ℕ) : ℝ) / (r : ℝ)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hp₀_sub_δ : p₀ - δ = (p₀ * (r : ℝ) - ((D : ℝ) - 1)) / (r : ℝ) := by
    dsimp [δ]; rw [hDm1_eq]; field_simp [hr_pos.ne']
  have hδ_lt_p₀ : δ < p₀ := by
    have : 0 < p₀ - δ := by rw [hp₀_sub_δ]; exact div_pos (by linarith) hr_pos
    linarith
  have hpinsker_kl : 2 * (δ - p₀) ^ 2 ≤ InformationTheory.binaryKLDiv δ p₀ :=
    (InformationTheory.two_mul_sq_sub_le_massartKLBound ⟨hδ_nonneg, by linarith⟩
      ⟨by linarith, hp₀_lt1.le⟩).trans
      (InformationTheory.massartKLBound_le_binaryKLDiv ⟨hδ_nonneg, by linarith⟩
        ⟨by linarith, hp₀_lt1⟩)
  have h2log_lt_kl :
      2 * Real.log D < (r : ℝ) * (Real.log (q : ℝ) * (1 - Real.qaryEntropyBase q δ)) := by
    rw [log_mul_one_sub_qaryEntropyBase_eq_binaryKLDiv hq2 hδ_nonneg (by linarith)]
    have hquad_eq :
        (r : ℝ) * (2 * (δ - p₀) ^ 2) = 2 * ((p₀ * (r : ℝ) - ((D : ℝ) - 1)) ^ 2 / (r : ℝ)) := by
      rw [show δ - p₀ = -(p₀ - δ) by ring, neg_sq, hp₀_sub_δ]
      field_simp [hr_pos.ne']
    have hstep := mul_le_mul_of_nonneg_left hpinsker_kl hr_pos.le
    linarith
  have hD2_lt_rpow :
      ((D ^ 2 : ℕ) : ℝ) < (q : ℝ) ^ ((r : ℝ) * (1 - Real.qaryEntropyBase q δ)) := by
    rw [Nat.cast_pow, Real.rpow_def_of_pos hq_pos]
    have hD2_exp : (D : ℝ) ^ 2 = Real.exp (2 * Real.log D) := by
      rw [show (2 : ℝ) * Real.log D = Real.log D + Real.log D by ring, Real.exp_add,
        Real.exp_log hD_pos, sq]
    rw [hD2_exp]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hball_le :
      (TauCeti.hammingBallVolume q r (D - 1) : ℝ) ≤
        (q : ℝ) ^ ((r : ℝ) * Real.qaryEntropyBase q δ) :=
    TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase hq2 hr1 hδ_lt_p₀.le
  have hball_pos : (0 : ℝ) < (TauCeti.hammingBallVolume q r (D - 1) : ℝ) :=
    Nat.cast_pos.mpr (TauCeti.hammingBallVolume_pos q r (D - 1))
  have hprod_lt_pow :
      ((D ^ 2 * TauCeti.hammingBallVolume q r (D - 1) : ℕ) : ℝ) < ((q ^ r : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow q r]
    calc ((D ^ 2 : ℕ) : ℝ) * (TauCeti.hammingBallVolume q r (D - 1) : ℝ)
        < (q : ℝ) ^ ((r : ℝ) * (1 - Real.qaryEntropyBase q δ)) *
            (TauCeti.hammingBallVolume q r (D - 1) : ℝ) :=
          mul_lt_mul_of_pos_right hD2_lt_rpow hball_pos
      _ ≤ (q : ℝ) ^ ((r : ℝ) * (1 - Real.qaryEntropyBase q δ)) *
            (q : ℝ) ^ ((r : ℝ) * Real.qaryEntropyBase q δ) :=
          mul_le_mul_of_nonneg_left hball_le (Real.rpow_nonneg hq_pos.le _)
      _ = (q : ℝ) ^ (r : ℝ) := by
          rw [← Real.rpow_add hq_pos]
          congr 1; ring
      _ = (q : ℝ) ^ r := Real.rpow_natCast (q : ℝ) r
  exact Nat.cast_lt.mp hprod_lt_pow

end AnalyticHelpers

/-! ### 2. Non-Asymptotic Entropy-Pinsker Bounds (Lemmas 4.8 & 4.9) -/

section EntropyPinskerBounds

/-- Strengthened form of **Lemma 4.8** assuming only `M - 1 ≤ D ^ 2` (`2 ≤ q`, `10 ≤ D`), since
the Gilbert–Varshamov condition `(M - 1) * V_q(r, D - 1) < q ^ r` bounds `M - 1`. -/
theorem lemma_4_8_of_sub_one_le {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {M D : ℕ} (hD : 10 ≤ D) (hM : M - 1 ≤ D ^ 2) :
    (minIrregularHammingLength F (constOffDiagMatrix M D) : ℝ) ≤
      (q : ℝ) * (D - 1 : ℕ) / ((q : ℝ) * (1 - Real.sqrt (Real.log D / D)) - 1) := by
  obtain ⟨hx_nonneg, hvol_D⟩ := sq_mul_hammingBallVolume_lt_pow_floor hq2 hD
  set x : ℝ := (q : ℝ) * (D - 1 : ℕ) / ((q : ℝ) * (1 - Real.sqrt (Real.log D / D)) - 1)
  have hvol_M : (M - 1) * TauCeti.hammingBallVolume q ⌊x⌋₊ (D - 1) < q ^ ⌊x⌋₊ :=
    (Nat.mul_le_mul_right _ hM).trans_lt hvol_D
  have hle_floor : minIrregularHammingLength F (constOffDiagMatrix M D) ≤ ⌊x⌋₊ :=
    gv_hamming_constOffDiag hq hq2 hvol_M
  exact (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le hx_nonneg)

/-- **Lemma 4.8 (`\label{Lemma 4.8}`)**: for `2 ≤ q`, `10 ≤ D`, and `M ≤ D ^ 2`,
`N_H(M, D) ≤ q * (D - 1) / (q * (1 - √(log D / D)) - 1)`. -/
theorem lemma_4_8 {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {M D : ℕ} (hD : 10 ≤ D) (hM : M ≤ D ^ 2) :
    (minIrregularHammingLength F (constOffDiagMatrix M D) : ℝ) ≤
      (q : ℝ) * (D - 1 : ℕ) / ((q : ℝ) * (1 - Real.sqrt (Real.log D / D)) - 1) :=
  lemma_4_8_of_sub_one_le hq hq2 hD ((Nat.sub_le M 1).trans hM)

/-- **Lemma 4.9 (`\label{Lemma 4.9}`)**: combining Lemmas 4.5 and 4.8, for `2 ≤ q`, `1 ≤ b`,
`q ^ (b - 1) < M`, `9 + b ≤ D`, and `M ≤ (D - b + 1) ^ 2`,
`N_b(M, D) ≤ q * (D - b) / (q * (1 - √(log (D - b + 1) / (D - b + 1))) - 1)`. -/
theorem lemma_4_9 {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b M D : ℕ} (hb : 1 ≤ b)
    (hM_gt : q ^ (b - 1) < M) (hD : 9 + b ≤ D) (hM : M ≤ (D - b + 1) ^ 2) :
    (minIrregularBSymbolLength F b (constOffDiagMatrix M D) : ℝ) ≤
      (q : ℝ) * (D - b : ℕ) /
        ((q : ℝ) * (1 - Real.sqrt (Real.log (D - b + 1 : ℕ) / (D - b + 1 : ℕ))) - 1) := by
  have hred :
      minIrregularBSymbolLength F b (constOffDiagMatrix M D) ≤
        minIrregularHammingLength F (constOffDiagMatrix M (D - b + 1)) :=
    lemma_4_5 hq hq2 hb hM_gt (by omega)
  have h48 := lemma_4_8 hq hq2 (by omega : 10 ≤ D - b + 1) hM
  have hsub : D - b + 1 - 1 = D - b := by omega
  rw [hsub] at h48
  exact (Nat.cast_le.mpr hred).trans h48

/-- **Counterexample showing `q ^ (b - 1) < M` is necessary in Lemma 4.9**: over the finite field
`ZMod 11` (`q = 11`), with `b = 30`, `D = 39` (`9 + b ≤ D`), and `M = 2` (`2 ≤ (39 - 30 + 1) ^ 2`,
but `2 ≤ 11 ^ 29`), `39 ≤ minIrregularBSymbolLength (ZMod 11) 30 (constOffDiagMatrix 2 39)` while
the RHS of Lemma 4.9 is strictly less than `25`. -/
theorem lemma_4_9_counterexample_small_M :
    Fintype.card (ZMod 11) = 11 ∧ 9 + 30 ≤ 39 ∧ 2 ≤ (39 - 30 + 1) ^ 2 ∧
      39 ≤ minIrregularBSymbolLength (ZMod 11) 30 (constOffDiagMatrix 2 39) ∧
      (11 : ℝ) * (39 - 30 : ℕ) /
        ((11 : ℝ) * (1 - Real.sqrt (Real.log (39 - 30 + 1 : ℕ) / (39 - 30 + 1 : ℕ))) - 1) <
        25 := by
  refine ⟨ZMod.card 11, by decide, by decide, ?_, ?_⟩
  · have hnt : Nontrivial (ZMod 11) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [ZMod.card 11]; decide)
    obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength
      hnt (by decide : 1 ≤ 30) (constOffDiagMatrix 2 39)
    have hij : (0 : Fin 2) ≠ 1 := by decide
    have hd := (isIrregularBSymbolCode_iff 30 _ p).mp hp 0 1 hij
    simp only [constOffDiagMatrix_apply, hij, ↓reduceIte] at hd
    exact hd.trans (TauCeti.bSymbolDist_le 30 (p 0) (p 1))
  · have h4log10 : 4 * Real.log (10 : ℝ) < 10 := four_mul_log_lt_of_ten_le (le_rfl : 10 ≤ 10)
    have hsqrt_lt : Real.sqrt (Real.log (10 : ℝ) / 10) < 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_lt_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) ?_
      linarith
    norm_num only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat]
    have hden : 9 / 2 < (11 : ℝ) * (1 - Real.sqrt (Real.log 10 / 10)) - 1 := by linarith
    rw [div_lt_iff₀ (by linarith)]
    linarith

end EntropyPinskerBounds

/-! ### 3. Entrywise Monotonicity and Matrix Upper Bounds (Lemma 4.10, Corollaries 4.11–4.12) -/

section MatrixUpperBounds

/-- **Lemma 4.10** (Section 4, lines 823–825): if every off-diagonal entry of `B` is at most `D`,
then `minIrregularBSymbolLength F b B ≤ minIrregularBSymbolLength F b (constOffDiagMatrix M D)`
($N_b(\mathbf{B}) \le N_b(M, D)$). -/
theorem lemma_4_10 {F : Type*} [DecidableEq F] (hF : Nontrivial F) {b : ℕ} (hb : 1 ≤ b)
    {M : ℕ} (B : Matrix (Fin M) (Fin M) ℕ) (D : ℕ)
    (hB : ∀ i j : Fin M, i ≠ j → B i j ≤ D) :
    minIrregularBSymbolLength F b B ≤ minIrregularBSymbolLength F b (constOffDiagMatrix M D) := by
  refine minIrregularBSymbolLength_mono hF hb fun i j hij ↦ ?_
  simp only [constOffDiagMatrix_apply, hij, ↓reduceIte]
  exact hB i j hij

/-- **Corollary 4.11 (`\label{corollary 4.11}`)**: combining Lemma 4.10 and Lemma 4.7, if
`H : Matrix ι ι G` satisfies `IsGeneralizedHadamard H q lam` with `2 ≤ q`, `1 ≤ lam`, `1 ≤ b`,
`q ^ (b - 1) < M ≤ q ^ 2 * lam`, and `B i j ≤ (q - 1) * lam + b - 1` for all `i ≠ j`, then
`minIrregularBSymbolLength G b B ≤ q * lam`. -/
theorem corollary_4_11 {ι G : Type*} [Fintype ι] [Group G] [Fintype G] [DecidableEq G]
    {H : Matrix ι ι G} {b q lam M : ℕ} (hb : 1 ≤ b)
    (hH : Matrix.IsGeneralizedHadamard H q lam) (hq2 : 2 ≤ q) (hlam : 1 ≤ lam)
    (hM_gt : q ^ (b - 1) < M) (hM : M ≤ q ^ 2 * lam)
    (B : Matrix (Fin M) (Fin M) ℕ)
    (hB : ∀ i j : Fin M, i ≠ j → B i j ≤ (q - 1) * lam + b - 1) :
    minIrregularBSymbolLength G b B ≤ q * lam := by
  have hG : Nontrivial G := by
    have := hH.card_group_eq; exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact (lemma_4_10 hG hb B ((q - 1) * lam + b - 1) hB).trans
    (lemma_4_7 hb hH hq2 hlam hM_gt hM)

/-- Divisibility phrasing of Corollary 4.11 (`b ≤ D`, `(q - 1) ∣ (D - b + 1)`). -/
theorem corollary_4_11_div {ι G : Type*} [Fintype ι] [Group G] [Fintype G] [DecidableEq G]
    {H : Matrix ι ι G} {b q D M : ℕ} (hb : 1 ≤ b) (hq2 : 2 ≤ q) (hD : b ≤ D)
    (hdvd : (q - 1) ∣ (D - b + 1))
    (hH : Matrix.IsGeneralizedHadamard H q ((D - b + 1) / (q - 1)))
    (hM_gt : q ^ (b - 1) < M) (hM : M ≤ q ^ 2 * ((D - b + 1) / (q - 1)))
    (B : Matrix (Fin M) (Fin M) ℕ) (hB : ∀ i j : Fin M, i ≠ j → B i j ≤ D) :
    minIrregularBSymbolLength G b B ≤ q * ((D - b + 1) / (q - 1)) := by
  have hG : Nontrivial G := by
    have := hH.card_group_eq; exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact (lemma_4_10 hG hb B D hB).trans (lemma_4_7_div hb hq2 hD hdvd hH hM_gt hM)

/-- **Corollary 4.12 (`\label{corollary 4.12}`)**: combining Lemma 4.10 and Lemma 4.9, if
`2 ≤ q`, `1 ≤ b`, `q ^ (b - 1) < M`, `9 + b ≤ D`, `M ≤ (D - b + 1) ^ 2`, and `B i j ≤ D` for all
`i ≠ j`, then
`N_b(B) ≤ q * (D - b) / (q * (1 - √(log (D - b + 1) / (D - b + 1))) - 1)`. -/
theorem corollary_4_12 {F : Type*} [Fintype F] [DecidableEq F] {q : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) {b M D : ℕ} (hb : 1 ≤ b)
    (hM_gt : q ^ (b - 1) < M) (hD : 9 + b ≤ D) (hM : M ≤ (D - b + 1) ^ 2)
    (B : Matrix (Fin M) (Fin M) ℕ) (hB : ∀ i j : Fin M, i ≠ j → B i j ≤ D) :
    (minIrregularBSymbolLength F b B : ℝ) ≤
      (q : ℝ) * (D - b : ℕ) /
        ((q : ℝ) * (1 - Real.sqrt (Real.log (D - b + 1 : ℕ) / (D - b + 1 : ℕ))) - 1) := by
  have hF : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact (Nat.cast_le.mpr (lemma_4_10 hF hb B D hB)).trans (lemma_4_9 hq hq2 hb hM_gt hD hM)

end MatrixUpperBounds

end Papers.arxiv_2503_12894
