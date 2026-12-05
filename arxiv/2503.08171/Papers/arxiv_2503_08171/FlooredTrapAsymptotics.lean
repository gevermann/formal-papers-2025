module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Hod, "Sisyphus random walks in the
   presence of moving traps", arXiv:2503.08171 (v1), https://arxiv.org/abs/2503.08171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2503_08171.CharEq
public import Papers.arxiv_2503_08171.FlooredTrapBounds
public import Papers.arxiv_2503_08171.Model
public import Papers.arxiv_2503_08171.MovingTrapBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete-Walk Asymptotics for the Floored Critical Logarithmic Trap

This module formalizes the exact late-time asymptotic behavior of the discrete Sisyphus survival
probability `survivalProb q (logFloorTrap (hodCritCoeff q) b) t` in `arXiv:2503.08171v1`, under
standard Lean axioms.

Unlike the unfloored continuous-delay model (which has decay exponent `β = (1 - q) * q ^ b`),
rounding `x_T(t) = ⌊(1 / log (1 / q)) * log t + b⌋` creates exponentially growing level sets
`t ∈ [q ^ b * q ^ (-k), q ^ b * q ^ (-(k + 1)))` on each of which `q ^ x_T(t) = q ^ k` is
constant. Averaging `(1 - q) * q ^ k` over each level yields the strictly larger effective
exponent `hodFlooredBeta q b = hodBeta q b * ((1 - q) / (q * log (1 / q))) > hodBeta q b`,
so `(t : ℝ) ^ hodBeta q b * S t → 0`, `S t` satisfies sharp two-sided bounds
`Θ(t ^ (-hodFlooredBeta q b))`, `-log (S t) / log t → hodFlooredBeta q b`, and
`t ^ hodFlooredBeta q b * S t` exhibits non-vanishing log-periodic oscillations preventing
convergence to any constant prefactor `α`.

## Main declarations

* `survivalProb_critLogTrap_bounds`: two-sided polynomial bounds `Θ(t ^ (-hodFlooredBeta q b))`
  for `survivalProb q (logFloorTrap (hodCritCoeff q) b) t`.
* `tendsto_neg_log_survivalProb_div_log_critLogTrap`: exact asymptotic decay exponent
  `-log (S t) / log t → hodFlooredBeta q b`.
* `tendsto_rpow_hodBeta_mul_survivalProb_zero`: vanishing of `t ^ (hodBeta q b) * S t` due to the
  shifted exponent.
* `not_tendsto_rpow_hodFlooredBeta_mul_survivalProb`: log-periodic oscillation preventing
  `t ^ (hodFlooredBeta q b) * S t` from converging to any limit `α`.

## Source correspondence

* Section 5, Eq. (20) `\label{Eq20}` and Endnote `\bibitem{Noteflo}` (repaired for discrete
  floored walk): `survivalProb_critLogTrap_bounds`,
  `tendsto_neg_log_survivalProb_div_log_critLogTrap`,
  `tendsto_rpow_hodBeta_mul_survivalProb_zero`,
  `not_tendsto_rpow_hodFlooredBeta_mul_survivalProb`.
-/

public section

namespace Papers.arxiv_2503_08171

open Filter Topology

/-! ### Level-set summation and bounded log-deviation of `critStaySum` -/

private lemma summable_log_div_sq :
    Summable (fun s : ℕ ↦ Real.log (s : ℝ) / (s : ℝ) ^ 2) := by
  have hmaj : Summable (fun s : ℕ ↦ 2 * ((s : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  have hshift : Summable (fun s : ℕ ↦ Real.log ((s + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_)
      ((summable_nat_add_iff 1).mpr hmaj)
    · exact div_nonneg (Real.log_nonneg (by norm_cast; omega)) (sq_nonneg _)
    · have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hrt : Real.log ((s + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((s + 1 : ℕ) : ℝ) := by
        have h1 : Real.log ((s + 1 : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((s + 1 : ℕ) : ℝ)) := by
          conv_lhs => rw [← Real.sq_sqrt hs_pos.le]
          rw [Real.log_pow]; ring
        have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs_pos)
        linarith
      have hsq : Real.sqrt ((s + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2 =
          (((s + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs_pos.le, show (2 : ℝ) = (2 : ℕ) by rfl]
        rw [← Real.rpow_natCast ((s + 1 : ℕ) : ℝ) 2, ← Real.rpow_sub hs_pos]
        congr 1; norm_num
      calc Real.log ((s + 1 : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2
          ≤ (2 * Real.sqrt ((s + 1 : ℕ) : ℝ)) / ((s + 1 : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hrt (sq_nonneg _)
        _ = 2 * (((s + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [mul_div_assoc, hsq]
  exact (summable_nat_add_iff 1).mp hshift

private lemma staySum_sub_fullSum_abs_le {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) (u t : ℕ) :
    0 ≤ ∑ s ∈ Finset.Ioc u t, critDelta q b s - critStaySum q b u t ∧
      ∑ s ∈ Finset.Ioc u t, critDelta q b s - critStaySum q b u t ≤ 1 := by
  let a := hodCritCoeff (q : ℝ)
  let xT := logFloorTrap a b
  have hm : Monotone xT := monotone_logFloorTrap (hodCritCoeff_pos hq0 hq1)
  let J := (Finset.Ioc u t).filter (fun s ↦ ¬ xT s = xT (s - 1))
  have hsplit : ∑ s ∈ Finset.Ioc u t, critDelta q b s =
      critStaySum q b u t + ∑ s ∈ J, critDelta q b s :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Ioc u t)
      (fun s ↦ xT s = xT (s - 1)) (critDelta q b)).symm
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hnonneg : 0 ≤ ∑ s ∈ J, critDelta q b s :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg h1q.le (pow_nonneg q.2.1 (xT s))
  have hinj : Set.InjOn xT (J : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ hx
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs₂_mem := Finset.mem_filter.mp hs₂
      have hs₂_pos : 1 ≤ s₂ := by
        have := (Finset.mem_Ioc.mp hs₂_mem.1).1
        omega
      have hjump : xT (s₂ - 1) < xT s₂ :=
        lt_of_le_of_ne (hm (Nat.sub_le s₂ 1)) (Ne.symm hs₂_mem.2)
      have hle : xT s₁ ≤ xT (s₂ - 1) := hm (by omega)
      omega
    · have hs₁_mem := Finset.mem_filter.mp hs₁
      have hs₁_pos : 1 ≤ s₁ := by
        have := (Finset.mem_Ioc.mp hs₁_mem.1).1
        omega
      have hjump : xT (s₁ - 1) < xT s₁ :=
        lt_of_le_of_ne (hm (Nat.sub_le s₁ 1)) (Ne.symm hs₁_mem.2)
      have hle : xT s₂ ≤ xT (s₁ - 1) := hm (by omega)
      omega
  have himg : ∑ s ∈ J, critDelta q b s =
      ∑ k ∈ J.image xT, (1 - (q : ℝ)) * (q : ℝ) ^ k :=
    (Finset.sum_image (g := xT) (f := fun k : ℕ ↦ (1 - (q : ℝ)) * (q : ℝ) ^ k)
      hinj).symm
  have hsub : J.image xT ⊆ Finset.range (xT t + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨s, hs, rfl⟩
    rw [Finset.mem_range]
    have hst : s ≤ t := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).2
    exact Nat.lt_succ_of_le (hm hst)
  have hle_geom : ∑ k ∈ J.image xT, (1 - (q : ℝ)) * (q : ℝ) ^ k ≤ 1 := by
    calc ∑ k ∈ J.image xT, (1 - (q : ℝ)) * (q : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range (xT t + 1), (1 - (q : ℝ)) * (q : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            mul_nonneg h1q.le (pow_nonneg q.2.1 k)
      _ = (1 - (q : ℝ)) * ∑ k ∈ Finset.range (xT t + 1), (q : ℝ) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ = 1 - (q : ℝ) ^ (xT t + 1) := by
          rw [mul_comm, geom_sum_mul_neg]
      _ ≤ 1 := by linarith [pow_nonneg q.2.1 (xT t + 1)]
  refine ⟨by linarith, by linarith⟩

private lemma critLevelTime_mono {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) : Monotone (critLevelTime q b) := by
  refine monotone_nat_of_le_succ fun k ↦ Nat.ceil_mono ?_
  rw [critLevel_succ]
  exact le_div_self (critLevel_pos hq0 b k).le hq0 hq1.le

private lemma sum_Ico_critLevelTime {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) {k₀ k₁ : ℕ} (hk : k₀ ≤ k₁) :
    ∑ j ∈ Finset.Ico k₀ k₁,
        ∑ s ∈ Finset.Ico (critLevelTime q b j) (critLevelTime q b (j + 1)), critDelta q b s =
      ∑ s ∈ Finset.Ico (critLevelTime q b k₀) (critLevelTime q b k₁), critDelta q b s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k₀ d),
      ih (Nat.le_add_right k₀ d),
      Finset.sum_Ico_consecutive (critDelta q b)
        (critLevelTime_mono hq0 hq1 b (Nat.le_add_right k₀ d))
        (critLevelTime_mono hq0 hq1 b (Nat.le_succ _))]

private lemma log_nat_div_sq_nonneg (s : ℕ) : 0 ≤ Real.log (s : ℝ) / (s : ℝ) ^ 2 := by
  refine div_nonneg ?_ (sq_nonneg _)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hs)

private lemma critStaySum_sub_hodFlooredBeta_log_bounded {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) :
    ∃ (T₃ : ℕ) (M : ℝ), 1 ≤ T₃ ∧ 0 ≤ M ∧ ∀ t : ℕ, T₃ ≤ t →
      |critStaySum q b T₃ t -
        hodFlooredBeta (q : ℝ) b * (Real.log (t : ℝ) - Real.log (T₃ : ℝ))| ≤ M := by
  let a := hodCritCoeff (q : ℝ)
  let xT := logFloorTrap a b
  let β_fl := hodFlooredBeta (q : ℝ) b
  have ha := hodCritCoeff_pos hq0 hq1
  have hβ_fl := hodFlooredBeta_pos (b := b) hq0 hq1
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hlog_pos : 0 < Real.log (1 / (q : ℝ)) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  let T₀ := logFloorThreshold a b
  let k₀ := xT T₀ + 1
  let T₃ := critLevelTime q b k₀
  have hT₀_ge2 : 2 ≤ T₀ := two_le_logFloorThreshold a b
  have hT₀_lt : T₀ < T₃ :=
    ((critTrap_eq_level_iff hq0 hq1 b le_rfl).mp
      (rfl : logFloorTrap (hodCritCoeff (q : ℝ)) b T₀ = xT T₀)).2
  have hT₃_ge1 : 1 ≤ T₃ := by omega
  let M : ℝ := β_fl * (Real.log (1 / (q : ℝ)) + Real.log 2) +
    β_fl * Real.log (1 / (q : ℝ)) + 4
  have hM : 0 ≤ M := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [M]
    positivity
  refine ⟨T₃, M, hT₃_ge1, hM, fun t ht ↦ ?_⟩
  have ht_T₀ : T₀ ≤ t := by omega
  let k₁ := xT t
  have hk₁_spec : critLevelTime q b k₁ ≤ t ∧ t < critLevelTime q b (k₁ + 1) :=
    (critTrap_eq_level_iff hq0 hq1 b ht_T₀).mp
      (rfl : logFloorTrap (hodCritCoeff (q : ℝ)) b t = k₁)
  have hk₀_le_k₁ : k₀ ≤ k₁ := by
    by_contra hlt
    have hle_t : critLevelTime q b (k₁ + 1) ≤ T₃ :=
      critLevelTime_mono hq0 hq1 b (by omega : k₁ + 1 ≤ k₀)
    omega
  have hT₃_le_k₁ : T₃ ≤ critLevelTime q b k₁ :=
    critLevelTime_mono hq0 hq1 b hk₀_le_k₁
  have hIco_split : critDelta q b T₃ + ∑ s ∈ Finset.Ioc T₃ t, critDelta q b s =
      ∑ s ∈ Finset.Ico T₃ (critLevelTime q b k₁), critDelta q b s +
        ∑ s ∈ Finset.Ico (critLevelTime q b k₁) (t + 1), critDelta q b s := by
    have h1 : Finset.Ico T₃ (t + 1) = insert T₃ (Finset.Ioc T₃ t) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : T₃ ∉ Finset.Ioc T₃ t := by simp [Finset.mem_Ioc]
    rw [← Finset.sum_insert hnot, ← h1,
      Finset.sum_Ico_consecutive (critDelta q b) hT₃_le_k₁
        (by omega : critLevelTime q b k₁ ≤ t + 1)]
  have hdelT₃ : 0 ≤ critDelta q b T₃ ∧ critDelta q b T₃ ≤ 1 := by
    refine ⟨mul_nonneg h1q.le (pow_nonneg q.2.1 _), ?_⟩
    calc (1 - (q : ℝ)) * (q : ℝ) ^ xT T₃ ≤ 1 * 1 :=
          mul_le_mul (by linarith) (pow_le_one₀ q.2.1 q.2.2) (pow_nonneg q.2.1 _) zero_le_one
      _ = 1 := one_mul 1
  have htail_bd : 0 ≤ ∑ s ∈ Finset.Ico (critLevelTime q b k₁) (t + 1), critDelta q b s ∧
      ∑ s ∈ Finset.Ico (critLevelTime q b k₁) (t + 1), critDelta q b s ≤
        β_fl * Real.log (1 / (q : ℝ)) + 1 := by
    refine ⟨Finset.sum_nonneg fun s _ ↦ mul_nonneg h1q.le (pow_nonneg q.2.1 _), ?_⟩
    have hsub : Finset.Ico (critLevelTime q b k₁) (t + 1) ⊆
        Finset.Ico (critLevelTime q b k₁) (critLevelTime q b (k₁ + 1)) :=
      Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt hk₁_spec.2)
    have h1 : ∑ s ∈ Finset.Ico (critLevelTime q b k₁) (t + 1), critDelta q b s ≤
        ∑ s ∈ Finset.Ico (critLevelTime q b k₁) (critLevelTime q b (k₁ + 1)), critDelta q b s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦
        mul_nonneg h1q.le (pow_nonneg q.2.1 _)
    have h2 := (abs_le.mp (critDelta_level_sum_abs_le hq0 hq1 b
      (by omega : T₀ ≤ critLevelTime q b k₁))).2
    have h3 : (1 - (q : ℝ)) * (q : ℝ) ^ k₁ ≤ 1 := by
      calc (1 - (q : ℝ)) * (q : ℝ) ^ k₁ ≤ 1 * 1 :=
            mul_le_mul (by linarith) (pow_le_one₀ q.2.1 q.2.2) (pow_nonneg q.2.1 _) zero_le_one
        _ = 1 := one_mul 1
    linarith
  have hmain_bd : |∑ s ∈ Finset.Ico T₃ (critLevelTime q b k₁), critDelta q b s -
      ((k₁ - k₀ : ℕ) : ℝ) * (β_fl * Real.log (1 / (q : ℝ)))| ≤ 1 := by
    rw [← sum_Ico_critLevelTime hq0 hq1 b hk₀_le_k₁]
    have hconst_sum : ((k₁ - k₀ : ℕ) : ℝ) * (β_fl * Real.log (1 / (q : ℝ))) =
        ∑ _j ∈ Finset.Ico k₀ k₁, (β_fl * Real.log (1 / (q : ℝ))) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hconst_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.Ico k₀ k₁,
            |∑ s ∈ Finset.Ico (critLevelTime q b j) (critLevelTime q b (j + 1)), critDelta q b s -
              β_fl * Real.log (1 / (q : ℝ))|
        ≤ ∑ j ∈ Finset.Ico k₀ k₁, (1 - (q : ℝ)) * (q : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_ge : k₀ ≤ j := (Finset.mem_Ico.mp hj).1
          have hT₃_j : T₃ ≤ critLevelTime q b j := critLevelTime_mono hq0 hq1 b hj_ge
          exact critDelta_level_sum_abs_le hq0 hq1 b (by omega : T₀ ≤ critLevelTime q b j)
      _ ≤ ∑ j ∈ Finset.range k₁, (1 - (q : ℝ)) * (q : ℝ) ^ j := by
          rw [← Nat.Ico_zero_eq_range]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le k₀))
            fun j _ _ ↦ mul_nonneg h1q.le (pow_nonneg q.2.1 j)
      _ = 1 - (q : ℝ) ^ k₁ := by
          rw [← Finset.mul_sum, mul_comm, geom_sum_mul_neg]
      _ ≤ 1 := by linarith [pow_nonneg q.2.1 k₁]
  have hstay_diff := staySum_sub_fullSum_abs_le hq0 hq1 b T₃ t
  have hlog_step : Real.log (critLevel q b k₁) - Real.log (critLevel q b k₀) =
      ((k₁ - k₀ : ℕ) : ℝ) * Real.log (1 / (q : ℝ)) := by
    have hc₀ := critLevel_pos hq0 b k₀
    have hc₁ := critLevel_pos hq0 b k₁
    rw [← Real.log_div hc₁.ne' hc₀.ne', ← Real.log_pow]
    congr 1
    rw [critLevel_def, critLevel_def]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk₀_le_k₁
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_inv, one_div, inv_pow]
    field_simp [hq0.ne']
  have hlog_T₃ : Real.log (critLevel q b k₀) ≤ Real.log (T₃ : ℝ) ∧
      Real.log (T₃ : ℝ) ≤ Real.log (critLevel q b k₀) + Real.log 2 := by
    have hc₀ := critLevel_pos hq0 b k₀
    have hT₃_pos : (0 : ℝ) < (T₃ : ℝ) := by exact_mod_cast hT₃_ge1
    have h1 : critLevel q b k₀ ≤ (T₃ : ℝ) := Nat.le_ceil _
    have h2 : (T₃ : ℝ) < critLevel q b k₀ + 1 := Nat.ceil_lt_add_one hc₀.le
    have h3 : (1 : ℝ) ≤ critLevel q b k₀ := by
      have hT₃_gt2 : (2 : ℝ) < (T₃ : ℝ) := by exact_mod_cast (by omega : 2 < T₃)
      linarith
    have h4 : (T₃ : ℝ) ≤ 2 * critLevel q b k₀ := by linarith
    refine ⟨Real.log_le_log hc₀ h1, ?_⟩
    rw [add_comm, ← Real.log_mul two_ne_zero hc₀.ne']
    exact Real.log_le_log hT₃_pos h4
  have hlog_t : Real.log (critLevel q b k₁) ≤ Real.log (t : ℝ) ∧
      Real.log (t : ℝ) ≤ Real.log (critLevel q b k₁) + Real.log (1 / (q : ℝ)) := by
    have hc₁ := critLevel_pos hq0 b k₁
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have h1 : critLevel q b k₁ ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hk₁_spec.1)
    have h2 : (t : ℝ) ≤ critLevel q b (k₁ + 1) :=
      (Nat.lt_ceil.mp hk₁_spec.2).le
    rw [critLevel_succ, div_eq_mul_inv, ← one_div] at h2
    refine ⟨Real.log_le_log hc₁ h1, ?_⟩
    rw [← Real.log_mul hc₁.ne' (one_div_pos.mpr hq0).ne']
    exact Real.log_le_log ht_pos h2
  have hlog_diff_abs : |((k₁ - k₀ : ℕ) : ℝ) * (β_fl * Real.log (1 / (q : ℝ))) -
      β_fl * (Real.log (t : ℝ) - Real.log (T₃ : ℝ))| ≤
      β_fl * (Real.log (1 / (q : ℝ)) + Real.log 2) := by
    have hid : ((k₁ - k₀ : ℕ) : ℝ) * (β_fl * Real.log (1 / (q : ℝ))) -
        β_fl * (Real.log (t : ℝ) - Real.log (T₃ : ℝ)) =
        β_fl * (((k₁ - k₀ : ℕ) : ℝ) * Real.log (1 / (q : ℝ)) -
          (Real.log (t : ℝ) - Real.log (T₃ : ℝ))) := by ring
    rw [hid, abs_mul, abs_of_pos hβ_fl]
    refine mul_le_mul_of_nonneg_left ?_ hβ_fl.le
    rw [← hlog_step, abs_le]
    constructor <;> linarith
  have hmain_abs := abs_le.mp hmain_bd
  have hlog_abs := abs_le.mp hlog_diff_abs
  rw [abs_le]
  dsimp only [M]
  constructor <;> linarith

/-! ### Two-sided power-law bounds, decay exponent, and log-periodic oscillation -/

/-- Two-sided polynomial bounds `Θ(t ^ (-hodFlooredBeta q b))` for the discrete Sisyphus
survival probability with the floored critical logarithmic trap. -/
theorem survivalProb_critLogTrap_bounds {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t : ℕ, 1 ≤ t →
      c₁ * (t : ℝ) ^ (-hodFlooredBeta (q : ℝ) b) ≤
        survivalProb q (logFloorTrap (hodCritCoeff (q : ℝ)) b) t ∧
      survivalProb q (logFloorTrap (hodCritCoeff (q : ℝ)) b) t ≤
        c₂ * (t : ℝ) ^ (-hodFlooredBeta (q : ℝ) b) := by
  let a := hodCritCoeff (q : ℝ)
  let xT := logFloorTrap a b
  let S := survivalProb q xT
  let β_fl := hodFlooredBeta (q : ℝ) b
  have ha := hodCritCoeff_pos hq0 hq1
  have hβ_fl := hodFlooredBeta_pos (b := b) hq0 hq1
  obtain ⟨T₂, C₆, _, hC₆, hboot⟩ := critTrap_bootstrap_bounds hq0 hq1 b
  obtain ⟨T₃, M, hT₃, hM, hstay_bd⟩ := critStaySum_sub_hodFlooredBeta_log_bounded hq0 hq1 b
  let U := max T₂ T₃
  have hU_ge1 : 1 ≤ U := hT₃.trans (le_max_right _ _)
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU_ge1
  have hSU_pos : 0 < S U :=
    survivalProb_pos q xT U hq1 fun s _ ↦ logFloorTrap_pos ha s
  let E_sum := ∑' s : ℕ, Real.log (s : ℝ) / (s : ℝ) ^ 2
  have hE_nonneg : 0 ≤ E_sum := tsum_nonneg log_nat_div_sq_nonneg
  let c₁ := min (Real.exp (-2 * M - C₆ * E_sum) * (U : ℝ) ^ β_fl * S U) (S U)
  let c₂ := max (Real.exp (2 * M) * (U : ℝ) ^ β_fl * S U) ((U : ℝ) ^ β_fl)
  have hc₁ : 0 < c₁ :=
    lt_min (mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hU_pos _)) hSU_pos) hSU_pos
  have hc₂ : 0 < c₂ :=
    lt_max_of_lt_right (Real.rpow_pos_of_pos hU_pos _)
  refine ⟨c₁, c₂, hc₁, hc₂, fun t ht1 ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  by_cases htU : U ≤ t
  · have hstay_U : |critStaySum q b U t - β_fl * (Real.log (t : ℝ) - Real.log (U : ℝ))| ≤
        2 * M := by
      have hsplit : critStaySum q b T₃ t = critStaySum q b T₃ U + critStaySum q b U t := by
        rw [critStaySum_def, critStaySum_def, critStaySum_def]
        have hIoc : Finset.Ioc T₃ t = Finset.Ioc T₃ U ∪ Finset.Ioc U t := by
          ext s; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Ioc T₃ U) (Finset.Ioc U t) := by
          rw [Finset.disjoint_left]; intro s hs1 hs2
          rw [Finset.mem_Ioc] at hs1 hs2; omega
        rw [hIoc, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
      have h1 := abs_le.mp (hstay_bd t ((le_max_right _ _).trans htU))
      have h2 := abs_le.mp (hstay_bd U (le_max_right _ _))
      rw [abs_le]
      constructor <;> linarith
    have herr_le : ∑ s ∈ Finset.Ioc U t, C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2) ≤ C₆ * E_sum := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hC₆
      exact summable_log_div_sq.sum_le_tsum (Finset.Ioc U t) fun s _ ↦ log_nat_div_sq_nonneg s
    have hexp_rpow : Real.exp (-β_fl * (Real.log (t : ℝ) - Real.log (U : ℝ))) =
        (U : ℝ) ^ β_fl * (t : ℝ) ^ (-β_fl) := by
      rw [Real.rpow_def_of_pos hU_pos, Real.rpow_def_of_pos ht_pos, ← Real.exp_add]
      congr 1; ring
    have hboot_Ut := hboot (le_max_left _ _) htU
    have hstay_abs := abs_le.mp hstay_U
    refine ⟨?_, ?_⟩
    · have h1 : c₁ * (t : ℝ) ^ (-β_fl) ≤
          (Real.exp (-2 * M - C₆ * E_sum) * (U : ℝ) ^ β_fl * S U) * (t : ℝ) ^ (-β_fl) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht_pos.le _)
      have h2 : (Real.exp (-2 * M - C₆ * E_sum) * (U : ℝ) ^ β_fl * S U) * (t : ℝ) ^ (-β_fl) ≤
          Real.exp (-critStaySum q b U t -
            ∑ s ∈ Finset.Ioc U t, C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) * S U := by
        have heq : (Real.exp (-2 * M - C₆ * E_sum) * (U : ℝ) ^ β_fl * S U) * (t : ℝ) ^ (-β_fl) =
            (Real.exp (-2 * M - C₆ * E_sum) *
              Real.exp (-β_fl * (Real.log (t : ℝ) - Real.log (U : ℝ)))) * S U := by
          rw [hexp_rpow]; ring
        rw [heq, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (survivalProb_nonneg q xT U)
        linarith
      exact h1.trans (h2.trans hboot_Ut.1)
    · have h1 : Real.exp (-critStaySum q b U t) * S U ≤
          (Real.exp (2 * M) * (U : ℝ) ^ β_fl * S U) * (t : ℝ) ^ (-β_fl) := by
        have heq : (Real.exp (2 * M) * (U : ℝ) ^ β_fl * S U) * (t : ℝ) ^ (-β_fl) =
            (Real.exp (2 * M) *
              Real.exp (-β_fl * (Real.log (t : ℝ) - Real.log (U : ℝ)))) * S U := by
          rw [hexp_rpow]; ring
        rw [heq, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (survivalProb_nonneg q xT U)
        linarith
      have h2 : (Real.exp (2 * M) * (U : ℝ) ^ β_fl * S U) * (t : ℝ) ^ (-β_fl) ≤
          c₂ * (t : ℝ) ^ (-β_fl) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _)
      exact hboot_Ut.2.trans (h1.trans h2)
  · have ht_lt_U : t ≤ U := by omega
    have ht_ge1_R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have ht_le_U_R : (t : ℝ) ≤ (U : ℝ) := by exact_mod_cast ht_lt_U
    refine ⟨?_, ?_⟩
    · have hpow_le1 : (t : ℝ) ^ (-β_fl) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one ht_ge1_R (neg_nonpos.mpr hβ_fl.le)
      calc c₁ * (t : ℝ) ^ (-β_fl) ≤ S U * (t : ℝ) ^ (-β_fl) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht_pos.le _)
        _ ≤ S U * 1 := mul_le_mul_of_nonneg_left hpow_le1 hSU_pos.le
        _ = S U := mul_one _
        _ ≤ S t := antitone_survivalProb q xT ht_lt_U
    · have hpow_ge : (U : ℝ) ^ (-β_fl) ≤ (t : ℝ) ^ (-β_fl) :=
        Real.rpow_le_rpow_of_nonpos ht_pos ht_le_U_R (neg_nonpos.mpr hβ_fl.le)
      have hU_cancel : (U : ℝ) ^ β_fl * (U : ℝ) ^ (-β_fl) = 1 := by
        rw [← Real.rpow_add hU_pos, add_neg_cancel, Real.rpow_zero]
      calc S t ≤ 1 := survivalProb_le_one q xT t
        _ = (U : ℝ) ^ β_fl * (U : ℝ) ^ (-β_fl) := hU_cancel.symm
        _ ≤ (U : ℝ) ^ β_fl * (t : ℝ) ^ (-β_fl) :=
            mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg hU_pos.le _)
        _ ≤ c₂ * (t : ℝ) ^ (-β_fl) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)

/-- Asymptotic power-law decay exponent `-log (S t) / log t → hodFlooredBeta q b` for the
discrete Sisyphus walk with the floored critical logarithmic trap. -/
theorem tendsto_neg_log_survivalProb_div_log_critLogTrap {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) :
    Tendsto (fun t : ℕ ↦
        -Real.log (survivalProb q (logFloorTrap (hodCritCoeff (q : ℝ)) b) t) / Real.log (t : ℝ))
      atTop (𝓝 (hodFlooredBeta (q : ℝ) b)) := by
  let a := hodCritCoeff (q : ℝ)
  let xT := logFloorTrap a b
  let S := survivalProb q xT
  let β_fl := hodFlooredBeta (q : ℝ) b
  have ha := hodCritCoeff_pos hq0 hq1
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := survivalProb_critLogTrap_bounds hq0 hq1 b
  have hlog_atTop : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim_lo : Tendsto (fun t : ℕ ↦ β_fl - Real.log c₂ / Real.log (t : ℝ)) atTop (𝓝 β_fl) := by
    have h0 : Tendsto (fun t : ℕ ↦ Real.log c₂ * (Real.log (t : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := Real.log c₂)).mul (tendsto_inv_atTop_zero.comp hlog_atTop)
    simpa only [div_eq_mul_inv, sub_zero] using (tendsto_const_nhds (x := β_fl)).sub h0
  have hlim_hi : Tendsto (fun t : ℕ ↦ β_fl - Real.log c₁ / Real.log (t : ℝ)) atTop (𝓝 β_fl) := by
    have h0 : Tendsto (fun t : ℕ ↦ Real.log c₁ * (Real.log (t : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := Real.log c₁)).mul (tendsto_inv_atTop_zero.comp hlog_atTop)
    simpa only [div_eq_mul_inv, sub_zero] using (tendsto_const_nhds (x := β_fl)).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have hSt_pos : 0 < S t := survivalProb_pos q xT t hq1 fun s _ ↦ logFloorTrap_pos ha s
    have hhi := (hbd t (by omega)).2
    have hlog_le : Real.log (S t) ≤ Real.log c₂ - β_fl * Real.log (t : ℝ) := by
      have h1 := Real.log_le_log hSt_pos hhi
      rw [Real.log_mul hc₂.ne' (Real.rpow_pos_of_pos ht_pos _).ne',
        Real.log_rpow ht_pos] at h1
      linarith
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hlog_pos]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
    have hlo := (hbd t (by omega)).1
    have hlog_ge : Real.log c₁ - β_fl * Real.log (t : ℝ) ≤ Real.log (S t) := by
      have h1 := Real.log_le_log (mul_pos hc₁ (Real.rpow_pos_of_pos ht_pos _)) hlo
      rw [Real.log_mul hc₁.ne' (Real.rpow_pos_of_pos ht_pos _).ne',
        Real.log_rpow ht_pos] at h1
      linarith
    rw [div_le_iff₀ hlog_pos, sub_mul, div_mul_cancel₀ _ hlog_pos.ne']
    linarith

/-- Vanishing of `t ^ (hodBeta q b) * survivalProb q (logFloorTrap (hodCritCoeff q) b) t` due
to the strict floor-induced exponent shift `hodBeta q b < hodFlooredBeta q b`. -/
theorem tendsto_rpow_hodBeta_mul_survivalProb_zero {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) :
    Tendsto (fun t : ℕ ↦
        (t : ℝ) ^ (hodBeta (q : ℝ) b) *
          survivalProb q (logFloorTrap (hodCritCoeff (q : ℝ)) b) t)
      atTop (𝓝 0) := by
  let a := hodCritCoeff (q : ℝ)
  let xT := logFloorTrap a b
  let S := survivalProb q xT
  let β := hodBeta (q : ℝ) b
  let β_fl := hodFlooredBeta (q : ℝ) b
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := survivalProb_critLogTrap_bounds hq0 hq1 b
  have hshift : 0 < β_fl - β := sub_pos.mpr (hodBeta_lt_hodFlooredBeta hq0 hq1)
  have hlim : Tendsto (fun t : ℕ ↦ c₂ * (t : ℝ) ^ (-(β_fl - β))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := c₂)).mul
      ((tendsto_rpow_neg_atTop hshift).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (survivalProb_nonneg q xT t)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have h1 : (t : ℝ) ^ β * S t ≤ (t : ℝ) ^ β * (c₂ * (t : ℝ) ^ (-β_fl)) :=
      mul_le_mul_of_nonneg_left (hbd t ht).2 (Real.rpow_nonneg ht_pos.le _)
    refine h1.trans_eq ?_
    rw [← mul_assoc, mul_comm ((t : ℝ) ^ β) c₂, mul_assoc, ← Real.rpow_add ht_pos]
    congr 2; ring

/-- Log-periodic oscillation: `(t : ℝ) ^ (hodFlooredBeta q b) * S t` does not converge to any
limit `α : ℝ` as `t → ∞`. -/
theorem not_tendsto_rpow_hodFlooredBeta_mul_survivalProb {q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) (b : ℝ) :
    ∀ α : ℝ, ¬ Tendsto (fun t : ℕ ↦
        (t : ℝ) ^ (hodFlooredBeta (q : ℝ) b) *
          survivalProb q (logFloorTrap (hodCritCoeff (q : ℝ)) b) t)
      atTop (𝓝 α) := by
  intro α hlim
  let a := hodCritCoeff (q : ℝ)
  let xT := logFloorTrap a b
  let S := survivalProb q xT
  let β := hodBeta (q : ℝ) b
  let β_fl := hodFlooredBeta (q : ℝ) b
  have ha := hodCritCoeff_pos hq0 hq1
  have hβ := hodBeta_pos (b := b) hq0 hq1
  have hβ_fl := hodFlooredBeta_pos (b := b) hq0 hq1
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hlog_pos : 0 < Real.log (1 / (q : ℝ)) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  obtain ⟨c₁, _, hc₁, _, hbd⟩ := survivalProb_critLogTrap_bounds hq0 hq1 b
  have hα_pos : 0 < α := by
    have h0 : 0 ≤ α := ge_of_tendsto' hlim fun s ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (survivalProb_nonneg q xT s)
    have h_ev := hlim.eventually (gt_mem_nhds (by linarith : α < α + c₁ / 2))
    obtain ⟨s, hs1, hs2⟩ := ((eventually_ge_atTop 1).and h_ev).exists
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    have hlow : c₁ ≤ (s : ℝ) ^ β_fl * S s := by
      have h1 : (s : ℝ) ^ β_fl * (c₁ * (s : ℝ) ^ (-β_fl)) ≤ (s : ℝ) ^ β_fl * S s :=
        mul_le_mul_of_nonneg_left (hbd s hs1).1 (Real.rpow_nonneg hs_pos.le _)
      have hcancel : (s : ℝ) ^ β_fl * (c₁ * (s : ℝ) ^ (-β_fl)) = c₁ := by
        rw [mul_left_comm, ← Real.rpow_add hs_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      linarith
    dsimp only [S, β_fl, xT, a] at hlow
    linarith
  let τ₀ : ℝ := (1 - (q : ℝ)) / ((q : ℝ) * Real.log (1 / (q : ℝ)))
  have hτ₀_gt1 : 1 < τ₀ := by
    have hlt : Real.log (1 / (q : ℝ)) < 1 / (q : ℝ) - 1 :=
      Real.log_lt_sub_one_of_pos (one_div_pos.mpr hq0) ((one_lt_div hq0).mpr hq1).ne'
    have hmul : (q : ℝ) * Real.log (1 / (q : ℝ)) < 1 - (q : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hlt hq0
      rwa [mul_sub, mul_one_div_cancel hq0.ne', mul_one] at h1
    exact (one_lt_div (mul_pos hq0 hlog_pos)).mpr hmul
  have hτ₀_lt_inv : τ₀ < 1 / (q : ℝ) := by
    have hlt : Real.log (q : ℝ) < (q : ℝ) - 1 := Real.log_lt_sub_one_of_pos hq0 hq1.ne
    have hlog_inv : Real.log (1 / (q : ℝ)) = -Real.log (q : ℝ) := by rw [one_div, Real.log_inv]
    have h1 : 1 - (q : ℝ) < Real.log (1 / (q : ℝ)) := by linarith
    dsimp only [τ₀]
    rw [div_lt_div_iff₀ (mul_pos hq0 hlog_pos) hq0]
    nlinarith
  have hlevel_atTop : Tendsto (fun k : ℕ ↦ critLevel q b k) atTop atTop := by
    have hq_inv_gt1 : 1 < 1 / (q : ℝ) := (one_lt_div hq0).mpr hq1
    have hpow := tendsto_pow_atTop_atTop_of_one_lt hq_inv_gt1
    have h1 := hpow.const_mul_atTop (Real.rpow_pos_of_pos hq0 b)
    refine h1.congr fun k ↦ ?_
    rw [critLevel_def, one_div, inv_pow]
  let tk : ℕ → ℕ := fun k ↦ critLevelTime q b k
  let mk : ℕ → ℕ := fun k ↦ Nat.ceil (τ₀ * critLevel q b k)
  have htk_atTop : Tendsto tk atTop atTop :=
    tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono (fun k ↦ Nat.le_ceil _) hlevel_atTop)
  have hmk_atTop : Tendsto mk atTop atTop :=
    tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono (fun k ↦ Nat.le_ceil _)
      (hlevel_atTop.const_mul_atTop (by linarith)))
  obtain ⟨T₂, C₆, hT₂_T₀, hC₆, hboot⟩ := critTrap_bootstrap_bounds hq0 hq1 b
  have hgap_atTop : Tendsto (fun k : ℕ ↦ (1 / (q : ℝ) - τ₀) * critLevel q b k) atTop atTop :=
    hlevel_atTop.const_mul_atTop (sub_pos.mpr hτ₀_lt_inv)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((htk_atTop.eventually_ge_atTop T₂).and (hgap_atTop.eventually_ge_atTop 2))
  have hstay_lim : Tendsto (fun k : ℕ ↦ critStaySum q b (tk k) (mk k)) atTop
      (𝓝 (β * (τ₀ - 1))) := by
    have hinv_level : Tendsto (fun k : ℕ ↦ (critLevel q b k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlevel_atTop
    have hlo : Tendsto (fun k : ℕ ↦ β * (τ₀ - 1) - β * (critLevel q b k)⁻¹) atTop
        (𝓝 (β * (τ₀ - 1))) := by
      simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds (x := β * (τ₀ - 1))).sub (hinv_level.const_mul β)
    have hhi : Tendsto (fun k : ℕ ↦ β * (τ₀ - 1) + β * (critLevel q b k)⁻¹) atTop
        (𝓝 (β * (τ₀ - 1))) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := β * (τ₀ - 1))).add (hinv_level.const_mul β)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    · filter_upwards [eventually_ge_atTop K₀] with k hk
      obtain ⟨hk_T₂, hk_gap⟩ := hK₀ k hk
      have hc_pos := critLevel_pos hq0 b k
      have htk_le_mk : tk k ≤ mk k :=
        Nat.ceil_mono (by nlinarith)
      have hmk_lt_next : mk k < critLevelTime q b (k + 1) := by
        have h1 : τ₀ * critLevel q b k + 1 < critLevel q b (k + 1) := by
          rw [critLevel_succ, div_eq_mul_inv, ← one_div]
          linarith
        have h2 : (mk k : ℝ) < critLevel q b (k + 1) :=
          (Nat.ceil_lt_add_one (mul_nonneg (by linarith) hc_pos.le)).trans h1
        have h3 : (mk k : ℝ) < (critLevelTime q b (k + 1) : ℝ) :=
          h2.trans_le (Nat.le_ceil _)
        exact_mod_cast h3
      have hall_stay : ∀ s ∈ Finset.Ioc (tk k) (mk k),
          xT s = xT (s - 1) ∧ critDelta q b s = (1 - (q : ℝ)) * (q : ℝ) ^ k := by
        intro s hs
        rw [Finset.mem_Ioc] at hs
        dsimp only [tk] at hs hk_T₂
        have hsT : logFloorThreshold (hodCritCoeff (q : ℝ)) b ≤ s := by omega
        have hs1T : logFloorThreshold (hodCritCoeff (q : ℝ)) b ≤ s - 1 := by omega
        have hxs : xT s = k :=
          (critTrap_eq_level_iff hq0 hq1 b hsT).mpr ⟨by omega, by omega⟩
        have hxs1 : xT (s - 1) = k :=
          (critTrap_eq_level_iff hq0 hq1 b hs1T).mpr ⟨by omega, by omega⟩
        refine ⟨hxs.trans hxs1.symm, ?_⟩
        rw [critDelta_def]
        change (1 - (q : ℝ)) * (q : ℝ) ^ (xT s) = _
        rw [hxs]
      have hstay_eq : critStaySum q b (tk k) (mk k) =
          ((mk k : ℝ) - (tk k : ℝ)) * ((1 - (q : ℝ)) * (q : ℝ) ^ k) := by
        rw [critStaySum_def]
        have hfilt : (Finset.Ioc (tk k) (mk k)).filter (fun s ↦ xT s = xT (s - 1)) =
            Finset.Ioc (tk k) (mk k) :=
          Finset.filter_true_of_mem fun s hs ↦ (hall_stay s hs).1
        rw [hfilt, Finset.sum_congr rfl fun s hs ↦ (hall_stay s hs).2,
          Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub htk_le_mk]
      have hlevel_prod : critLevel q b k * ((1 - (q : ℝ)) * (q : ℝ) ^ k) = β := by
        dsimp only [β]
        rw [critLevel_def, hodBeta_def]
        field_simp [(pow_pos hq0 k).ne']
      have htk_bd : critLevel q b k ≤ (tk k : ℝ) ∧ (tk k : ℝ) ≤ critLevel q b k + 1 :=
        ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one hc_pos.le).le⟩
      have hmk_bd : τ₀ * critLevel q b k ≤ (mk k : ℝ) ∧
          (mk k : ℝ) ≤ τ₀ * critLevel q b k + 1 :=
        ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (mul_nonneg (by linarith) hc_pos.le)).le⟩
      have hq_le1 : (1 - (q : ℝ)) * (q : ℝ) ^ k ≤ 1 := by
        calc (1 - (q : ℝ)) * (q : ℝ) ^ k ≤ 1 * 1 :=
              mul_le_mul (by linarith) (pow_le_one₀ q.2.1 q.2.2) (pow_nonneg q.2.1 k) zero_le_one
          _ = 1 := one_mul 1
      have hmul_eq : ((τ₀ - 1) * critLevel q b k) * ((1 - (q : ℝ)) * (q : ℝ) ^ k) =
          β * (τ₀ - 1) := by
        calc ((τ₀ - 1) * critLevel q b k) * ((1 - (q : ℝ)) * (q : ℝ) ^ k)
            = (τ₀ - 1) * (critLevel q b k * ((1 - (q : ℝ)) * (q : ℝ) ^ k)) := by ring
          _ = β * (τ₀ - 1) := by rw [hlevel_prod]; ring
      rw [hstay_eq]
      first
      | calc β * (τ₀ - 1) - β * (critLevel q b k)⁻¹
            = ((τ₀ - 1) * critLevel q b k - 1) * ((1 - (q : ℝ)) * (q : ℝ) ^ k) := by
              rw [sub_mul, hmul_eq, one_mul, ← hlevel_prod]
              field_simp [hc_pos.ne']
          _ ≤ ((mk k : ℝ) - (tk k : ℝ)) * ((1 - (q : ℝ)) * (q : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (mul_nonneg h1q.le (pow_nonneg q.2.1 k))
      | calc ((mk k : ℝ) - (tk k : ℝ)) * ((1 - (q : ℝ)) * (q : ℝ) ^ k)
            ≤ ((τ₀ - 1) * critLevel q b k + 1) * ((1 - (q : ℝ)) * (q : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (mul_nonneg h1q.le (pow_nonneg q.2.1 k))
          _ = β * (τ₀ - 1) + β * (critLevel q b k)⁻¹ := by
              rw [add_mul, hmul_eq, one_mul, ← hlevel_prod]
              field_simp [hc_pos.ne']
  have herr_lim : Tendsto (fun k : ℕ ↦
      ∑ s ∈ Finset.Ioc (tk k) (mk k), C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2)) atTop (𝓝 0) := by
    have htail_lim : Tendsto (fun n : ℕ ↦
        ∑' s : ℕ, Real.log (s : ℝ) / (s : ℝ) ^ 2 -
          ∑ s ∈ Finset.range n, Real.log (s : ℝ) / (s : ℝ) ^ 2) atTop (𝓝 0) := by
      have h1 := (hasSum_iff_tendsto_nat_of_nonneg log_nat_div_sq_nonneg _).mp
        summable_log_div_sq.hasSum
      have h2 := (tendsto_const_nhds (x := ∑' s : ℕ,
        Real.log (s : ℝ) / (s : ℝ) ^ 2)).sub h1
      rwa [sub_self] at h2
    have hhi : Tendsto (fun k : ℕ ↦ C₆ * (∑' s : ℕ, Real.log (s : ℝ) / (s : ℝ) ^ 2 -
        ∑ s ∈ Finset.range (tk k), Real.log (s : ℝ) / (s : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (htail_lim.comp htk_atTop).const_mul C₆
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Eventually.of_forall fun k ↦ Finset.sum_nonneg fun s _ ↦
        mul_nonneg hC₆ (log_nat_div_sq_nonneg s))
      (by
        filter_upwards [eventually_ge_atTop K₀] with k hk
        have htk_le_mk : tk k ≤ mk k := Nat.ceil_mono (by nlinarith [(critLevel_pos hq0 b k).le])
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hC₆
        have hsub : Finset.Ioc (tk k) (mk k) ⊆ Finset.range (mk k + 1) \ Finset.range (tk k) := by
          intro s hs; simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range] at hs ⊢; omega
        have hsum_sdiff : ∑ s ∈ Finset.range (mk k + 1) \ Finset.range (tk k),
            Real.log (s : ℝ) / (s : ℝ) ^ 2 =
            ∑ s ∈ Finset.range (mk k + 1), Real.log (s : ℝ) / (s : ℝ) ^ 2 -
              ∑ s ∈ Finset.range (tk k), Real.log (s : ℝ) / (s : ℝ) ^ 2 :=
          Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega))
        have hle_tsum := summable_log_div_sq.sum_le_tsum (Finset.range (mk k + 1)) fun s _ ↦
          log_nat_div_sq_nonneg s
        calc ∑ s ∈ Finset.Ioc (tk k) (mk k), Real.log (s : ℝ) / (s : ℝ) ^ 2
            ≤ ∑ s ∈ Finset.range (mk k + 1) \ Finset.range (tk k),
                Real.log (s : ℝ) / (s : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ log_nat_div_sq_nonneg s
          _ ≤ ∑' s : ℕ, Real.log (s : ℝ) / (s : ℝ) ^ 2 -
                ∑ s ∈ Finset.range (tk k), Real.log (s : ℝ) / (s : ℝ) ^ 2 := by linarith)
  have hS_ratio : Tendsto (fun k : ℕ ↦ S (mk k) / S (tk k)) atTop
      (𝓝 (Real.exp (-(β * (τ₀ - 1))))) := by
    have hlo : Tendsto (fun k : ℕ ↦ Real.exp (-critStaySum q b (tk k) (mk k) -
        ∑ s ∈ Finset.Ioc (tk k) (mk k), C₆ * (Real.log (s : ℝ) / (s : ℝ) ^ 2))) atTop
        (𝓝 (Real.exp (-(β * (τ₀ - 1))))) := by
      simpa only [Function.comp_def, sub_zero] using Real.continuous_exp.continuousAt.tendsto.comp
        (hstay_lim.neg.sub herr_lim)
    have hhi : Tendsto (fun k : ℕ ↦ Real.exp (-critStaySum q b (tk k) (mk k))) atTop
        (𝓝 (Real.exp (-(β * (τ₀ - 1))))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hstay_lim.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    · filter_upwards [eventually_ge_atTop K₀] with k hk
      obtain ⟨hk_T₂, _⟩ := hK₀ k hk
      have htk_le_mk : tk k ≤ mk k := Nat.ceil_mono (by nlinarith [(critLevel_pos hq0 b k).le])
      have hStk_pos : 0 < S (tk k) :=
        survivalProb_pos q xT (tk k) hq1 fun s _ ↦ logFloorTrap_pos ha s
      have hbt := hboot hk_T₂ htk_le_mk
      first
      | exact (le_div_iff₀ hStk_pos).mpr hbt.1
      | exact (div_le_iff₀ hStk_pos).mpr hbt.2
  have hm_ratio : Tendsto (fun k : ℕ ↦ (mk k : ℝ) / (tk k : ℝ)) atTop (𝓝 τ₀) := by
    have htk_div : Tendsto (fun k : ℕ ↦ (tk k : ℝ) / critLevel q b k) atTop (𝓝 1) := by
      have hinv_l := tendsto_inv_atTop_zero.comp hlevel_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [Function.comp_def, add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add hinv_l) ?_ ?_ <;>
      · filter_upwards [eventually_ge_atTop K₀] with k _
        have hc_pos := critLevel_pos hq0 b k
        first
        | exact (one_le_div hc_pos).mpr (Nat.le_ceil _)
        | exact (div_le_iff₀ hc_pos).mpr (by
            dsimp only [tk]
            rw [critLevelTime_def]
            have hceil := (Nat.ceil_lt_add_one hc_pos.le).le
            have hinv_mul : (1 + (critLevel q b k)⁻¹) * critLevel q b k =
                critLevel q b k + 1 := by
              rw [add_mul, one_mul, inv_mul_cancel₀ hc_pos.ne']
            linarith)
    have hmk_div : Tendsto (fun k : ℕ ↦ (mk k : ℝ) / critLevel q b k) atTop (𝓝 τ₀) := by
      have hinv_l := tendsto_inv_atTop_zero.comp hlevel_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [Function.comp_def, add_zero] using
          (tendsto_const_nhds (x := τ₀)).add hinv_l) ?_ ?_ <;>
      · filter_upwards [eventually_ge_atTop K₀] with k _
        have hc_pos := critLevel_pos hq0 b k
        first
        | exact (le_div_iff₀ hc_pos).mpr (Nat.le_ceil _)
        | exact (div_le_iff₀ hc_pos).mpr (by
            dsimp only [mk]
            have hτ₀_nonneg : 0 ≤ τ₀ := by linarith
            have hceil := (Nat.ceil_lt_add_one (mul_nonneg hτ₀_nonneg hc_pos.le)).le
            have hinv_mul : (τ₀ + (critLevel q b k)⁻¹) * critLevel q b k =
                τ₀ * critLevel q b k + 1 := by
              rw [add_mul, inv_mul_cancel₀ hc_pos.ne']
            linarith)
    simpa only [div_one] using (hmk_div.div htk_div one_ne_zero).congr fun k ↦ by
      have hc_pos := critLevel_pos hq0 b k
      have htk_pos : (0 : ℝ) < (tk k : ℝ) := hc_pos.trans_le (Nat.le_ceil _)
      dsimp only [Pi.div_apply]
      field_simp [hc_pos.ne', htk_pos.ne']
  have hsub_ratio1 : Tendsto (fun k : ℕ ↦
      ((mk k : ℝ) ^ β_fl * S (mk k)) / ((tk k : ℝ) ^ β_fl * S (tk k))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦
        ((mk k : ℝ) ^ β_fl * S (mk k)) / ((tk k : ℝ) ^ β_fl * S (tk k))) atTop (𝓝 (α / α)) :=
      (hlim.comp hmk_atTop).div (hlim.comp htk_atTop) hα_pos.ne'
    rwa [div_self hα_pos.ne'] at h1
  have hsub_ratio2 : Tendsto (fun k : ℕ ↦
      ((mk k : ℝ) ^ β_fl * S (mk k)) / ((tk k : ℝ) ^ β_fl * S (tk k))) atTop
      (𝓝 (τ₀ ^ β_fl * Real.exp (-(β * (τ₀ - 1))))) := by
    have hp := (Real.continuousAt_rpow_const τ₀ β_fl (Or.inl (by linarith : τ₀ ≠ 0))).tendsto.comp
      hm_ratio
    refine (hp.mul hS_ratio).congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with k _
    have hc_pos := critLevel_pos hq0 b k
    have htk_pos : (0 : ℝ) < (tk k : ℝ) := hc_pos.trans_le (Nat.le_ceil _)
    have hmk_pos : (0 : ℝ) < (mk k : ℝ) :=
      (mul_pos (by linarith) hc_pos).trans_le (Nat.le_ceil _)
    dsimp only [Function.comp_def]
    rw [Real.div_rpow hmk_pos.le htk_pos.le]
    ring
  have heq_one : τ₀ ^ β_fl * Real.exp (-(β * (τ₀ - 1))) = 1 :=
    tendsto_nhds_unique hsub_ratio2 hsub_ratio1
  have hstrict_gt1 : 1 < τ₀ ^ β_fl * Real.exp (-(β * (τ₀ - 1))) := by
    have hinv_lt1 : 1 / τ₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hlog_inv : Real.log (1 / τ₀) < 1 / τ₀ - 1 :=
      Real.log_lt_sub_one_of_pos (one_div_pos.mpr (by linarith)) hinv_lt1.ne
    have hlog_τ : 1 - 1 / τ₀ < Real.log τ₀ := by
      rw [one_div, Real.log_inv] at hlog_inv
      rw [one_div]
      linarith
    have hβ_fl_eq : β_fl = β * τ₀ := hodFlooredBeta_def (q : ℝ) b
    have hpos_exp : 0 < β_fl * Real.log τ₀ - β * (τ₀ - 1) := by
      rw [hβ_fl_eq]
      have h1 : (β * τ₀) * (1 - 1 / τ₀) < (β * τ₀) * Real.log τ₀ :=
        mul_lt_mul_of_pos_left hlog_τ (mul_pos hβ (by linarith))
      have h2 : (β * τ₀) * (1 - 1 / τ₀) = β * (τ₀ - 1) := by
        field_simp [(by linarith : τ₀ ≠ 0)]
      linarith
    have hlog_prod : Real.log (τ₀ ^ β_fl * Real.exp (-(β * (τ₀ - 1)))) =
        β_fl * Real.log τ₀ - β * (τ₀ - 1) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne' (Real.exp_pos _).ne',
        Real.log_rpow (by linarith), Real.log_exp]
      ring
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ < Real.exp (Real.log (τ₀ ^ β_fl * Real.exp (-(β * (τ₀ - 1))))) :=
          Real.exp_lt_exp.mpr (by rw [hlog_prod]; exact hpos_exp)
      _ = τ₀ ^ β_fl * Real.exp (-(β * (τ₀ - 1))) :=
          Real.exp_log (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _))
  linarith

end Papers.arxiv_2503_08171
