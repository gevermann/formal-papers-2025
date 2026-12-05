module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjie Yang, Pingzhi Fan, Zhiguo Ding,
   Jingqiu Gao, "Improved ALOHA-based URA with Index Modulation: Efficient Decoding and
   Analysis", arXiv:2505.01728 (v1), https://arxiv.org/abs/2505.01728. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_01728/README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Performance Analysis: Decodable Probability, Density Evolution, and Complexity

This module formalizes Section V and the analytical coherence calculations of Section VI of
Yang, Fan, Ding, and Gao, *Improved ALOHA-based URA with Index Modulation: Efficient Decoding
and Analysis* (`arXiv:2505.01728v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Section V.A (Eqs. (28)–(31)) & Appendix A (Eqs. (43)–(44)):
  `slotCollisionProb`, `decodableSubslotSum`, `atLeastOneDecodableProb`,
  `slotCollisionProb_ratio`, `slotCollisionProb_lt_pred`, `atLeastOneDecodableProb_lt_pred`,
  `atLeastOneDecodableProb_strictMono_peeling`, `hasDerivAt_slotCollisionProb`,
  `atLeastOneDecodableProb_strictMonoOn_nSlot`, `atLeastOneDecodableProb_lt_succ_nSlot`, and
  `proposition1_table1_witness`.
- Section V.B (Eqs. (32)–(41)):
  `cnDegreeBinomial`, `rightEdgeDist`, `sum_rightEdgeDist_eq_one`, `cnDegreePoisson`,
  `rightEdgePoisson`, `hasSum_rightEdgePoisson_one`, `deStepMode`, `deUnprunedProb`,
  `deThroughput`, `deStepMode_one_eq`, `deUnprunedProb_one_eq`, `deUnprunedProb_two_eq`,
  `sum_deStepMode_mem_Icc`, `deUnprunedProb_mem_Icc`, `deThroughput_mem_Icc`,
  `deUnprunedProb_antitone`, and `deThroughput_mono_M`.
- Section V.C (Eq. (42)) & Section VI:
  `decoderComplexity`, `sparseGraphComplexity`, `decoderComplexity_pos`,
  `decoderComplexity_eventually_lt_sparseGraph`, `maxDopplerHz`, `coherenceTimeSec`,
  `coherenceSymbols`, `coherenceSymbols_3kmh`, and `coherenceSymbols_30kmh`.

## Source correspondence

Corresponds to `main.tex` Section V (`\label{s5}`, Eqs. (28)–(42), Proposition 1), Appendix A
(Eqs. (43)–(44)), and Section VI (`\label{s6}`, coherence duration calculations).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01728

open Finset Filter

section DecodableProbability

/-- Probability that `m` out of `n` active users transmit on a fixed sub-slot when each user
independently picks `k` out of `nSlot` sub-slots (Eq. (28) for `n = N_a`, Eq. (30) for
`n = N_a - t`). -/
noncomputable def slotCollisionProb (n m k : ℕ) (nSlot : ℝ) : ℝ :=
  (n.choose m : ℝ) * (k / nSlot) ^ m * (1 - k / nSlot) ^ (n - m)

/-- Definitional equation for `slotCollisionProb`. -/
theorem slotCollisionProb_def (n m k : ℕ) (nSlot : ℝ) :
    slotCollisionProb n m k nSlot =
      (n.choose m : ℝ) * (k / nSlot) ^ m * (1 - k / nSlot) ^ (n - m) := by
  unfold slotCollisionProb
  rfl

/-- Probability that a single sub-slot carries between `1` and `M` superposed codewords and is
therefore decodable in the ideal spatial-diversity regime. -/
noncomputable def decodableSubslotSum (n M k : ℕ) (nSlot : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, slotCollisionProb n m k nSlot

/-- Definitional equation for `decodableSubslotSum`. -/
theorem decodableSubslotSum_def (n M k : ℕ) (nSlot : ℝ) :
    decodableSubslotSum n M k nSlot =
      ∑ m ∈ Finset.Icc 1 M, slotCollisionProb n m k nSlot := by
  unfold decodableSubslotSum
  rfl

/-- Probability that at least one of `nSlot` sub-slots has at most `M` superposed codewords
(Eqs. (29) and (31), defined via real exponentiation so `nSlot` varies continuously). -/
noncomputable def atLeastOneDecodableProb (n M k : ℕ) (nSlot : ℝ) : ℝ :=
  1 - (1 - decodableSubslotSum n M k nSlot) ^ nSlot

/-- Definitional equation for `atLeastOneDecodableProb`. -/
theorem atLeastOneDecodableProb_def (n M k : ℕ) (nSlot : ℝ) :
    atLeastOneDecodableProb n M k nSlot =
      1 - (1 - decodableSubslotSum n M k nSlot) ^ nSlot := by
  unfold atLeastOneDecodableProb
  rfl

/-- For natural `nSlot`, `atLeastOneDecodableProb` matches the natural-power formula in Eqs. (29)
and (31). -/
@[simp]
theorem atLeastOneDecodableProb_nat (n M k nSlot : ℕ) :
    atLeastOneDecodableProb n M k (nSlot : ℝ) =
      1 - (1 - decodableSubslotSum n M k (nSlot : ℝ)) ^ nSlot := by
  rw [atLeastOneDecodableProb_def, Real.rpow_natCast]

private lemma slotCollisionProb_nonneg {n m k : ℕ} {nSlot : ℝ}
    (hk : 0 ≤ (k : ℝ)) (hnSlot : 0 < nSlot) (hkn : (k : ℝ) ≤ nSlot) :
    0 ≤ slotCollisionProb n m k nSlot := by
  rw [slotCollisionProb_def]
  have hp : 0 ≤ (k : ℝ) / nSlot := div_nonneg hk hnSlot.le
  have hq : 0 ≤ 1 - (k : ℝ) / nSlot := sub_nonneg.mpr ((div_le_one hnSlot).mpr hkn)
  positivity

private lemma slotCollisionProb_pos {n m k : ℕ} {nSlot : ℝ}
    (hmn : m ≤ n) (hk : 1 ≤ k) (hnSlot : 0 < nSlot) (hkn : (k : ℝ) < nSlot) :
    0 < slotCollisionProb n m k nSlot := by
  rw [slotCollisionProb_def]
  have hc : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmn
  have hp : 0 < (k : ℝ) / nSlot := by
    have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact div_pos hk' hnSlot
  have hq : 0 < 1 - (k : ℝ) / nSlot := sub_pos.mpr ((div_lt_one hnSlot).mpr hkn)
  positivity

private lemma binomial_sum_eq_one (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m) = 1 := by
  have h := add_pow p (1 - p) n
  have h1 : p + (1 - p) = 1 := add_sub_cancel p 1
  rw [h1, one_pow] at h
  calc
    ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)
        = ∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
    _ = 1 := h.symm

private lemma decodableSubslotSum_lt_one {n M k : ℕ} {nSlot : ℝ}
    (hk : 1 ≤ k) (hnSlot : 0 < nSlot) (hkn : (k : ℝ) < nSlot) :
    decodableSubslotSum n M k nSlot < 1 := by
  rw [decodableSubslotSum_def]
  have hq : 0 < 1 - (k : ℝ) / nSlot := sub_pos.mpr ((div_lt_one hnSlot).mpr hkn)
  have hbinom :
      ∑ m ∈ Finset.range (n + 1), slotCollisionProb n m k nSlot = 1 := by
    simp_rw [slotCollisionProb_def]
    exact binomial_sum_eq_one n ((k : ℝ) / nSlot)
  have hIcc_le :
      ∑ m ∈ Finset.Icc 1 M, slotCollisionProb n m k nSlot ≤
        ∑ m ∈ Finset.Icc 1 n, slotCollisionProb n m k nSlot := by
    by_cases hMn : M ≤ n
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMn) fun m _ _ ↦
        slotCollisionProb_nonneg (by positivity) hnSlot hkn.le
    · have hnM : n < M := Nat.lt_of_not_le hMn
      have heq :
          ∑ m ∈ Finset.Icc 1 M, slotCollisionProb n m k nSlot =
            ∑ m ∈ Finset.Icc 1 n, slotCollisionProb n m k nSlot := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hnM.le) fun m hm hm' ↦ ?_
        rw [Finset.mem_Icc] at hm hm'
        have hnm : n < m := by omega
        simp [slotCollisionProb_def, Nat.choose_eq_zero_of_lt hnm]
      exact heq.le
  have hrange_split :
      ∑ m ∈ Finset.range (n + 1), slotCollisionProb n m k nSlot =
        slotCollisionProb n 0 k nSlot +
          ∑ m ∈ Finset.Icc 1 n, slotCollisionProb n m k nSlot := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    rw [show (0 + 1 : ℕ) = 1 from rfl, show n.succ = n + 1 from rfl,
      Finset.Ico_add_one_right_eq_Icc]
  have h0_pos : 0 < slotCollisionProb n 0 k nSlot := by
    rw [slotCollisionProb_def]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, tsub_zero, one_mul]
    exact pow_pos hq n
  linarith [hIcc_le, hbinom, hrange_split, h0_pos]

private lemma decodableSubslotSum_pos {n M k : ℕ} {nSlot : ℝ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hk : 1 ≤ k) (hnSlot : 0 < nSlot) (hkn : (k : ℝ) < nSlot) :
    0 < decodableSubslotSum n M k nSlot := by
  rw [decodableSubslotSum_def]
  have hmem : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
  have hnonneg : ∀ m ∈ Finset.Icc 1 M, 0 ≤ slotCollisionProb n m k nSlot := fun m _ ↦
    slotCollisionProb_nonneg (by positivity) hnSlot hkn.le
  have h1_pos : 0 < slotCollisionProb n 1 k nSlot := slotCollisionProb_pos hn hk hnSlot hkn
  exact lt_of_lt_of_le h1_pos (Finset.single_le_sum hnonneg hmem)

/-- Appendix A Eq. (43): ratio of `slotCollisionProb` before and after peeling one active user. -/
theorem slotCollisionProb_ratio {n m k : ℕ} {nSlot : ℝ}
    (hm : 1 ≤ m) (hmn : m < n) (hk : 1 ≤ k) (hnSlot : 0 < nSlot) (hkn : (k : ℝ) < nSlot) :
    slotCollisionProb n m k nSlot / slotCollisionProb (n - 1) m k nSlot =
      (1 - (k : ℝ) / nSlot) / (1 - (m : ℝ) / n) := by
  have hn_pos : 1 ≤ n := hm.trans hmn.le
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hnm_ne : (1 - (m : ℝ) / n) ≠ 0 := by
    have : (m : ℝ) < n := by exact_mod_cast hmn
    have : (m : ℝ) / n < 1 := (div_lt_one (by positivity)).mpr this
    linarith
  have hq_pos : 0 < 1 - (k : ℝ) / nSlot := sub_pos.mpr ((div_lt_one hnSlot).mpr hkn)
  have hchoose : ((n - 1).choose m : ℝ) * (n : ℝ) = (n.choose m : ℝ) * ((n - m : ℕ) : ℝ) := by
    have h := Nat.choose_mul_succ_eq (n - 1) m
    rw [Nat.sub_add_cancel hn_pos] at h
    exact_mod_cast h
  have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
    exact_mod_cast Nat.cast_sub hmn.le
  have hpow_q : (1 - (k : ℝ) / nSlot) ^ (n - m) =
      (1 - (k : ℝ) / nSlot) ^ (n - 1 - m) * (1 - (k : ℝ) / nSlot) := by
    have hexp : n - m = (n - 1 - m) + 1 := by omega
    rw [hexp, pow_succ]
  have hp_ne : ((k : ℝ) / nSlot) ^ m ≠ 0 := by
    have hk' : (k : ℝ) ≠ 0 := by positivity
    exact pow_ne_zero m (div_ne_zero hk' hnSlot.ne')
  have hc_ne : ((n - 1).choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m ≤ n - 1)).ne'
  have hq_ne : (1 - (k : ℝ) / nSlot) ^ (n - 1 - m) ≠ 0 := pow_ne_zero _ hq_pos.ne'
  rw [slotCollisionProb_def, slotCollisionProb_def, hpow_q]
  have hratio_choose :
      (n.choose m : ℝ) / ((n - 1).choose m : ℝ) = 1 / (1 - (m : ℝ) / n) := by
    have hmul : (n.choose m : ℝ) * (1 - (m : ℝ) / n) = ((n - 1).choose m : ℝ) := by
      have h1 : (n.choose m : ℝ) * ((n : ℝ) - (m : ℝ)) = (n : ℝ) * ((n - 1).choose m : ℝ) := by
        rw [← hnm_cast, ← hchoose]
        ring
      have hdiv := congrArg (· / (n : ℝ)) h1
      have hl : (n.choose m : ℝ) * ((n : ℝ) - (m : ℝ)) / (n : ℝ) =
          (n.choose m : ℝ) * (1 - (m : ℝ) / n) := by
        field_simp [hn_ne]
      have hr : (n : ℝ) * ((n - 1).choose m : ℝ) / (n : ℝ) = ((n - 1).choose m : ℝ) := by
        field_simp [hn_ne]
      rwa [hl, hr] at hdiv
    rw [← hmul]
    have hcn_ne : (n.choose m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hmn.le).ne'
    field_simp [hcn_ne, hnm_ne]
  calc
    ((n.choose m : ℝ) * ((k : ℝ) / nSlot) ^ m *
        ((1 - (k : ℝ) / nSlot) ^ (n - 1 - m) * (1 - (k : ℝ) / nSlot))) /
      (((n - 1).choose m : ℝ) * ((k : ℝ) / nSlot) ^ m * (1 - (k : ℝ) / nSlot) ^ (n - 1 - m))
        = ((n.choose m : ℝ) / ((n - 1).choose m : ℝ)) * (1 - (k : ℝ) / nSlot) := by
          field_simp [hp_ne, hc_ne, hq_ne]
    _ = (1 - (k : ℝ) / nSlot) / (1 - (m : ℝ) / n) := by
          rw [hratio_choose]
          ring

/-- Each term `m ∈ [1, M]` in the decodable sub-slot sum strictly increases when peeling one
active user, provided `M * nSlot < k * n`. -/
theorem slotCollisionProb_lt_pred {n M m k : ℕ} {nSlot : ℝ}
    (hm : 1 ≤ m) (hmM : m ≤ M) (hk : 1 ≤ k) (hnSlot : 0 < nSlot) (hkn : (k : ℝ) < nSlot)
    (hcond : (M : ℝ) * nSlot < (k : ℝ) * n) :
    slotCollisionProb n m k nSlot < slotCollisionProb (n - 1) m k nSlot := by
  have hm_lt_n : m < n := by
    have hM_le_n : (M : ℝ) * nSlot < (n : ℝ) * nSlot := by
      calc
        (M : ℝ) * nSlot < (k : ℝ) * n := hcond
        _ < nSlot * (n : ℝ) := by
          have hn_pos : (0 : ℝ) < n := by
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
            have hM_nn : (0 : ℝ) ≤ (M : ℝ) := by positivity
            have : (0 : ℝ) < (k : ℝ) * n := lt_of_le_of_lt (mul_nonneg hM_nn hnSlot.le) hcond
            exact pos_of_mul_pos_right this hk_pos.le
          exact mul_lt_mul_of_pos_right hkn hn_pos
        _ = (n : ℝ) * nSlot := mul_comm _ _
    have hMn : M < n := by exact_mod_cast (mul_lt_mul_iff_left₀ hnSlot).mp hM_le_n
    exact lt_of_le_of_lt hmM hMn
  have hden_pos : 0 < slotCollisionProb (n - 1) m k nSlot :=
    slotCollisionProb_pos (by omega) hk hnSlot hkn
  have hratio :
      slotCollisionProb n m k nSlot / slotCollisionProb (n - 1) m k nSlot =
        (1 - (k : ℝ) / nSlot) / (1 - (m : ℝ) / n) :=
    slotCollisionProb_ratio hm hm_lt_n hk hnSlot hkn
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hnm_pos : 0 < 1 - (m : ℝ) / n := by
    have : (m : ℝ) < n := by exact_mod_cast hm_lt_n
    exact sub_pos.mpr ((div_lt_one hn_pos).mpr this)
  have hratio_lt_one : (1 - (k : ℝ) / nSlot) / (1 - (m : ℝ) / n) < 1 := by
    rw [div_lt_one hnm_pos]
    have hm_cond : (m : ℝ) * nSlot < (k : ℝ) * n := by
      have hm_le : (m : ℝ) ≤ M := by exact_mod_cast hmM
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm_le hnSlot.le) hcond
    rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hn_pos hnSlot]
    linarith
  rw [← hratio] at hratio_lt_one
  exact (div_lt_one hden_pos).mp hratio_lt_one

/-- Proposition 1 (Part 1, single peeling step): when `M * nSlot < k * n`, removing one active
user strictly increases the probability `atLeastOneDecodableProb` of having at least one
decodable sub-slot. -/
theorem atLeastOneDecodableProb_lt_pred {n M k nSlot : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hnSlot : 1 ≤ nSlot) (hkn : k < nSlot)
    (hcond : (M : ℝ) * (nSlot : ℝ) < (k : ℝ) * n) :
    atLeastOneDecodableProb n M k (nSlot : ℝ) <
      atLeastOneDecodableProb (n - 1) M k (nSlot : ℝ) := by
  have hnSlot_pos : (0 : ℝ) < (nSlot : ℝ) := by exact_mod_cast hnSlot
  have hkn_real : (k : ℝ) < (nSlot : ℝ) := by exact_mod_cast hkn
  have hsum_lt :
      decodableSubslotSum n M k (nSlot : ℝ) < decodableSubslotSum (n - 1) M k (nSlot : ℝ) := by
    rw [decodableSubslotSum_def, decodableSubslotSum_def]
    refine Finset.sum_lt_sum (fun m hm ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, ?_⟩
    · rw [Finset.mem_Icc] at hm
      exact (slotCollisionProb_lt_pred hm.1 hm.2 hk hnSlot_pos hkn_real hcond).le
    · exact slotCollisionProb_lt_pred le_rfl hM hk hnSlot_pos hkn_real hcond
  have h1_nonneg : 0 ≤ 1 - decodableSubslotSum (n - 1) M k (nSlot : ℝ) :=
    sub_nonneg.mpr (decodableSubslotSum_lt_one hk hnSlot_pos hkn_real).le
  have hbase_lt :
      1 - decodableSubslotSum (n - 1) M k (nSlot : ℝ) <
        1 - decodableSubslotSum n M k (nSlot : ℝ) :=
    sub_lt_sub_left hsum_lt 1
  rw [atLeastOneDecodableProb_nat, atLeastOneDecodableProb_nat]
  have hpow_lt :
      (1 - decodableSubslotSum (n - 1) M k (nSlot : ℝ)) ^ nSlot <
        (1 - decodableSubslotSum n M k (nSlot : ℝ)) ^ nSlot :=
    pow_lt_pow_left₀ hbase_lt h1_nonneg (by omega)
  linarith

/-- Proposition 1 (Part 1, iterative peeling in `t`): as decoded users `t` are peeled off
(`t₁ < t₂`) while `M * nSlot < k * (na - t₂ + 1)`, `γ_t = atLeastOneDecodableProb (na - t) ...`
is strictly increasing in `t` (Eq. (30) indexes `n = N_a - t`). -/
theorem atLeastOneDecodableProb_strictMono_peeling {na M k nSlot t₁ t₂ : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hnSlot : 1 ≤ nSlot) (hkn : k < nSlot)
    (ht : t₁ < t₂) (hcond : (M : ℝ) * (nSlot : ℝ) < (k : ℝ) * ((na - (t₂ - 1) : ℕ) : ℝ)) :
    atLeastOneDecodableProb (na - t₁) M k (nSlot : ℝ) <
      atLeastOneDecodableProb (na - t₂) M k (nSlot : ℝ) := by
  induction t₂, ht using Nat.le_induction with
  | base =>
    have hstep :
        atLeastOneDecodableProb (na - t₁) M k (nSlot : ℝ) <
          atLeastOneDecodableProb (na - t₁ - 1) M k (nSlot : ℝ) := by
      refine atLeastOneDecodableProb_lt_pred hM hk hnSlot hkn ?_
      simpa [Nat.add_sub_cancel] using hcond
    simpa [Nat.sub_sub] using hstep
  | succ t₂ ht_le ih =>
    have hcond_prev :
        (M : ℝ) * (nSlot : ℝ) < (k : ℝ) * ((na - (t₂ - 1) : ℕ) : ℝ) := by
      refine lt_of_lt_of_le hcond ?_
      have hle : na - (t₂ + 1 - 1) ≤ na - (t₂ - 1) :=
        Nat.sub_le_sub_left (Nat.sub_le_sub_right (Nat.le_succ t₂) 1) na
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have hle_real : ((na - (t₂ + 1 - 1) : ℕ) : ℝ) ≤ ((na - (t₂ - 1) : ℕ) : ℝ) := by
        exact_mod_cast hle
      exact mul_le_mul_of_nonneg_left hle_real hk_nn
    have hprev := ih hcond_prev
    have hcond_step : (M : ℝ) * (nSlot : ℝ) < (k : ℝ) * ((na - t₂ : ℕ) : ℝ) := by
      simpa [Nat.add_sub_cancel] using hcond
    have hstep :
        atLeastOneDecodableProb (na - t₂) M k (nSlot : ℝ) <
          atLeastOneDecodableProb (na - t₂ - 1) M k (nSlot : ℝ) :=
      atLeastOneDecodableProb_lt_pred hM hk hnSlot hkn hcond_step
    simpa [Nat.sub_sub] using lt_trans hprev hstep

/-- Appendix A Eq. (44): derivative of `slotCollisionProb n m k x` with respect to `x = nSlot > 0`
for `1 ≤ m ≤ n - 1`. -/
theorem hasDerivAt_slotCollisionProb {n m k : ℕ} {x : ℝ}
    (hm : 1 ≤ m) (hmn : m + 1 ≤ n) (hx : 0 < x) :
    HasDerivAt (fun t ↦ slotCollisionProb n m k t)
      ((n.choose m : ℝ) * (k : ℝ) / x ^ 3 * (k / x) ^ (m - 1) *
        (1 - k / x) ^ (n - m - 1) * ((k : ℝ) * n - (m : ℝ) * x)) x := by
  have hx_ne : x ≠ 0 := hx.ne'
  have hc : HasDerivAt (fun t ↦ (k : ℝ) / t) (-(k : ℝ) / x ^ 2) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).inv hx_ne).const_mul (k : ℝ)
  have h1c : HasDerivAt (fun t ↦ 1 - (k : ℝ) / t) ((k : ℝ) / x ^ 2) x :=
    (hc.const_sub (1 : ℝ)).congr_deriv (by ring)
  have hp :
      HasDerivAt (fun t ↦ ((k : ℝ) / t) ^ m)
        ((m : ℝ) * ((k : ℝ) / x) ^ (m - 1) * (-(k : ℝ) / x ^ 2)) x :=
    ((hasDerivAt_pow m ((k : ℝ) / x)).comp x hc).congr_deriv (by ring)
  have hq :
      HasDerivAt (fun t ↦ (1 - (k : ℝ) / t) ^ (n - m))
        (((n - m : ℕ) : ℝ) * (1 - (k : ℝ) / x) ^ (n - m - 1) * ((k : ℝ) / x ^ 2)) x :=
    ((hasDerivAt_pow (n - m) (1 - (k : ℝ) / x)).comp x h1c).congr_deriv (by ring)
  have hprod := (hp.fun_mul hq).const_mul (n.choose m : ℝ)
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hnm_eq : n - m = (n - m - 1) + 1 := by omega
  have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
    exact_mod_cast Nat.cast_sub (by omega : m ≤ n)
  refine hprod.congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  · have hpow1 : ((k : ℝ) / x) ^ m = ((k : ℝ) / x) ^ (m - 1) * ((k : ℝ) / x) := by
      conv_lhs => rw [hm_eq]
      rw [pow_succ]
    have hpow2 : (1 - (k : ℝ) / x) ^ (n - m) =
        (1 - (k : ℝ) / x) ^ (n - m - 1) * (1 - (k : ℝ) / x) := by
      conv_lhs => rw [hnm_eq]
      rw [pow_succ]
    rw [hpow1, hpow2, hnm_cast]
    field_simp [hx_ne]
    ring
  · dsimp only
    rw [slotCollisionProb_def]
    ring

private lemma deriv_slotCollisionProb_pos {n m k : ℕ} {x : ℝ}
    (hm : 1 ≤ m) (hmn : m + 1 ≤ n) (hk : 1 ≤ k) (hkn : (k : ℝ) < x)
    (hcond : (m : ℝ) * x < (k : ℝ) * n) :
    0 < deriv (fun t ↦ slotCollisionProb n m k t) x := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hx_pos : 0 < x := lt_trans hk_pos hkn
  rw [(hasDerivAt_slotCollisionProb hm hmn hx_pos).deriv]
  have hchoose_pos : (0 : ℝ) < (n.choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ n)
  have hp_pos : 0 < (k : ℝ) / x := div_pos hk_pos hx_pos
  have hq_pos : 0 < 1 - (k : ℝ) / x := sub_pos.mpr ((div_lt_one hx_pos).mpr hkn)
  have hfac_pos : 0 < (k : ℝ) * n - (m : ℝ) * x := sub_pos.mpr hcond
  positivity

/-- Proposition 1 (Part 2): on the open convex domain `{x : ℝ | k < x ∧ M * x < k * n}` (with
`1 ≤ M`, `1 ≤ k`, `M + 1 ≤ n`), `x ↦ atLeastOneDecodableProb n M k x` is strictly increasing. -/
theorem atLeastOneDecodableProb_strictMonoOn_nSlot {n M k : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hn : M + 1 ≤ n) :
    StrictMonoOn (fun x ↦ atLeastOneDecodableProb n M k x)
      {x : ℝ | (k : ℝ) < x ∧ (M : ℝ) * x < (k : ℝ) * n} := by
  set D : Set ℝ := {x : ℝ | (k : ℝ) < x ∧ (M : ℝ) * x < (k : ℝ) * n}
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hD_eq : D = Set.Ioo (k : ℝ) ((k : ℝ) * n / M) := by
    ext x
    simp only [D, Set.mem_ofPred_eq, Set.mem_Ioo, lt_div_iff₀ hM_pos, mul_comm x (M : ℝ)]
  have hD_conv : Convex ℝ D := by
    rw [hD_eq]
    exact convex_Ioo _ _
  have hD_open : IsOpen D := by
    rw [hD_eq]
    exact isOpen_Ioo
  have hsum_deriv :
      ∀ x ∈ D,
        HasDerivAt (fun t ↦ decodableSubslotSum n M k t)
          (∑ m ∈ Finset.Icc 1 M, deriv (fun t ↦ slotCollisionProb n m k t) x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hk_pos hx.1
    have hterm :
        ∀ m ∈ Finset.Icc 1 M,
          HasDerivAt (fun t ↦ slotCollisionProb n m k t)
            (deriv (fun t ↦ slotCollisionProb n m k t) x) x := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hhd := hasDerivAt_slotCollisionProb (k := k) hm.1 (by omega : m + 1 ≤ n) hx_pos
      rwa [hhd.deriv]
    exact (HasDerivAt.fun_sum hterm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (decodableSubslotSum_def n M k t).symm)
  have hsum_deriv_pos :
      ∀ x ∈ D, 0 < deriv (fun t ↦ decodableSubslotSum n M k t) x := by
    intro x hx
    rw [(hsum_deriv x hx).deriv]
    refine Finset.sum_pos (fun m hm ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
    rw [Finset.mem_Icc] at hm
    have hm_cond : (m : ℝ) * x < (k : ℝ) * n := by
      have hm_le : (m : ℝ) ≤ M := by exact_mod_cast hm.2
      have hx_nn : 0 ≤ x := (lt_trans hk_pos hx.1).le
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm_le hx_nn) hx.2
    exact deriv_slotCollisionProb_pos hm.1 (by omega) hk hx.1 hm_cond
  have hf_deriv :
      ∀ x ∈ D,
        ∃ f', HasDerivAt (fun t ↦ atLeastOneDecodableProb n M k t) f' x ∧ 0 < f' := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hk_pos hx.1
    set s : ℝ → ℝ := fun t ↦ decodableSubslotSum n M k t
    have hs_pos : 0 < s x := decodableSubslotSum_pos hM (by omega) hk hx_pos hx.1
    have hs_lt : s x < 1 := decodableSubslotSum_lt_one hk hx_pos hx.1
    have hbase_pos : 0 < 1 - s x := sub_pos.mpr hs_lt
    have hbase_lt : 1 - s x < 1 := by linarith
    have hs_deriv : HasDerivAt s (deriv s x) x := by
      have hd := hsum_deriv x hx
      rw [hd.deriv]
      exact hd
    have hbase_deriv : HasDerivAt (fun t ↦ 1 - s t) (-deriv s x) x :=
      hs_deriv.const_sub (1 : ℝ)
    have hrpow_deriv :
        HasDerivAt (fun t ↦ (1 - s t) ^ t)
          ((-deriv s x) * x * (1 - s x) ^ (x - 1) +
            1 * (1 - s x) ^ x * Real.log (1 - s x)) x :=
      hbase_deriv.rpow (hasDerivAt_id x) hbase_pos
    have hgamma_deriv :
        HasDerivAt (fun t ↦ atLeastOneDecodableProb n M k t)
          (-((-deriv s x) * x * (1 - s x) ^ (x - 1) +
            1 * (1 - s x) ^ x * Real.log (1 - s x))) x :=
      (hrpow_deriv.const_sub (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ atLeastOneDecodableProb_def n M k t)
    have hlog_neg : Real.log (1 - s x) < 0 := Real.log_neg hbase_pos hbase_lt
    have hds_pos : 0 < deriv s x := hsum_deriv_pos x hx
    have hterm1 : 0 < deriv s x * x * (1 - s x) ^ (x - 1) := by
      have : 0 < (1 - s x) ^ (x - 1) := Real.rpow_pos_of_pos hbase_pos _
      positivity
    have hterm2 : 0 < (1 - s x) ^ x * (-Real.log (1 - s x)) := by
      have : 0 < (1 - s x) ^ x := Real.rpow_pos_of_pos hbase_pos _
      have : 0 < -Real.log (1 - s x) := neg_pos.mpr hlog_neg
      positivity
    exact ⟨_, hgamma_deriv, by linarith [hterm1, hterm2]⟩
  have hf_cont : ContinuousOn (fun x ↦ atLeastOneDecodableProb n M k x) D := by
    intro x hx
    obtain ⟨f', hderiv, _⟩ := hf_deriv x hx
    exact hderiv.continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos hD_conv hf_cont fun x hx ↦ ?_
  rw [hD_open.interior_eq] at hx
  obtain ⟨f', hderiv, hf'⟩ := hf_deriv x hx
  rwa [hderiv.deriv]

/-- Natural-number corollary of Proposition 1 (Part 2): increasing `nSlot` by `1` strictly
increases `atLeastOneDecodableProb` when `k < nSlot` and `M * (nSlot + 1) < k * n`. -/
theorem atLeastOneDecodableProb_lt_succ_nSlot {n M k nSlot : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hn : M + 1 ≤ n) (hkn : k < nSlot)
    (hcond : (M : ℝ) * ((nSlot + 1 : ℕ) : ℝ) < (k : ℝ) * n) :
    atLeastOneDecodableProb n M k (nSlot : ℝ) <
      atLeastOneDecodableProb n M k ((nSlot + 1 : ℕ) : ℝ) := by
  have hmono := atLeastOneDecodableProb_strictMonoOn_nSlot (n := n) hM hk hn
  have hx1 : (nSlot : ℝ) ∈ {x : ℝ | (k : ℝ) < x ∧ (M : ℝ) * x < (k : ℝ) * n} := by
    refine ⟨by exact_mod_cast hkn, ?_⟩
    have hle : (nSlot : ℝ) ≤ ((nSlot + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ nSlot
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity)) hcond
  have hx2 : ((nSlot + 1 : ℕ) : ℝ) ∈ {x : ℝ | (k : ℝ) < x ∧ (M : ℝ) * x < (k : ℝ) * n} :=
    ⟨by exact_mod_cast (Nat.lt_succ_of_lt hkn), hcond⟩
  have hlt : (nSlot : ℝ) < ((nSlot + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self nSlot
  exact hmono hx1 hx2 hlt

/-- Intended-domain non-vacuity witness at Table I parameters (`N_a = 100`, `K = 2`, `M = 4`,
`N_slot = 33`): the Proposition 1 threshold `K * N_a > M * N_slot` holds (`200 > 132`) and both
peeling monotonicity and `N_slot`-monotonicity apply strictly. -/
theorem proposition1_table1_witness :
    (4 : ℝ) * 33 < 2 * 100 ∧
      atLeastOneDecodableProb 100 4 2 33 < atLeastOneDecodableProb 99 4 2 33 ∧
      atLeastOneDecodableProb 100 4 2 33 < atLeastOneDecodableProb 100 4 2 34 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · exact atLeastOneDecodableProb_lt_pred (n := 100) (M := 4) (k := 2) (nSlot := 33)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact atLeastOneDecodableProb_lt_succ_nSlot (n := 100) (M := 4) (k := 2) (nSlot := 33)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end DecodableProbability

section DensityEvolution

/-- Binomial check-node (sub-slot) degree distribution `Π_j = Binomial(N_a, K / N_slot)`. -/
noncomputable def cnDegreeBinomial (na j k nSlot : ℕ) : ℝ :=
  slotCollisionProb na j k nSlot

/-- Definitional equation for `cnDegreeBinomial`. -/
theorem cnDegreeBinomial_def (na j k nSlot : ℕ) :
    cnDegreeBinomial na j k nSlot = slotCollisionProb na j k nSlot := by
  unfold cnDegreeBinomial
  rfl

/-- Right edge-perspective degree distribution `ρ_j = Π_j * j / (K * (N_a / N_slot))` (Eq. (32)).
-/
noncomputable def rightEdgeDist (na j k nSlot : ℕ) : ℝ :=
  cnDegreeBinomial na j k nSlot * j / ((k : ℝ) * ((na : ℝ) / nSlot))

/-- Definitional equation for `rightEdgeDist`. -/
theorem rightEdgeDist_def (na j k nSlot : ℕ) :
    rightEdgeDist na j k nSlot =
      cnDegreeBinomial na j k nSlot * j / ((k : ℝ) * ((na : ℝ) / nSlot)) := by
  unfold rightEdgeDist
  rfl

private lemma binomial_expectation (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * j = n * p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm :
        ∀ j ∈ Finset.range (n + 1),
          ((n + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n + 1 - (j + 1)) *
            ((j + 1 : ℕ) : ℝ) =
            (n + 1 : ℝ) * p * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by
      intro j _
      have hchoose : ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      calc
        ((n + 1).choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - j) * ((j + 1 : ℕ) : ℝ)
            = (((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
                (p * p ^ j * (1 - p) ^ (n - j)) := by ring
        _ = (((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ)) * (p * p ^ j * (1 - p) ^ (n - j)) := by
              rw [hchoose]
        _ = (n + 1 : ℝ) * p * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by
              push_cast
              ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_sum_eq_one n p, mul_one]
    push_cast
    ring

/-- Normalization of the finite-length right edge distribution: `∑_{j=1}^{N_a} ρ_j = 1`. -/
theorem sum_rightEdgeDist_eq_one {na k nSlot : ℕ}
    (hna : 1 ≤ na) (hk : 1 ≤ k) (hnSlot : k ≤ nSlot) :
    ∑ j ∈ Finset.Icc 1 na, rightEdgeDist na j k nSlot = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hna_ne : (na : ℝ) ≠ 0 := by positivity
  have hnSlot_ne : (nSlot : ℝ) ≠ 0 := by
    have : 1 ≤ nSlot := hk.trans hnSlot
    positivity
  have hden_ne : (k : ℝ) * ((na : ℝ) / nSlot) ≠ 0 :=
    mul_ne_zero hk_ne (div_ne_zero hna_ne hnSlot_ne)
  have hsum_range :
      ∑ j ∈ Finset.range (na + 1), cnDegreeBinomial na j k nSlot * j =
        ∑ j ∈ Finset.Icc 1 na, cnDegreeBinomial na j k nSlot * j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos na)]
    simp [Finset.Ico_add_one_right_eq_Icc]
  have hexp :
      ∑ j ∈ Finset.Icc 1 na, cnDegreeBinomial na j k nSlot * j =
        (k : ℝ) * ((na : ℝ) / nSlot) := by
    rw [← hsum_range]
    have h := binomial_expectation na ((k : ℝ) / nSlot)
    calc
      ∑ j ∈ Finset.range (na + 1), cnDegreeBinomial na j k nSlot * j
          = ∑ j ∈ Finset.range (na + 1),
              (na.choose j : ℝ) * ((k : ℝ) / nSlot) ^ j * (1 - (k : ℝ) / nSlot) ^ (na - j) *
                j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [cnDegreeBinomial_def, slotCollisionProb_def]
      _ = (na : ℝ) * ((k : ℝ) / nSlot) := h
      _ = (k : ℝ) * ((na : ℝ) / nSlot) := by ring
  calc
    ∑ j ∈ Finset.Icc 1 na, rightEdgeDist na j k nSlot
        = (∑ j ∈ Finset.Icc 1 na, cnDegreeBinomial na j k nSlot * j) /
            ((k : ℝ) * ((na : ℝ) / nSlot)) := by
          simp_rw [rightEdgeDist_def]
          exact (Finset.sum_div _ _ _).symm
    _ = 1 := by rw [hexp, div_self hden_ne]

/-- Poisson check-node degree distribution `Π_j = (K r)^j e^{-K r} / j!` (Eq. (33)). -/
noncomputable def cnDegreePoisson (r : ℝ) (k j : ℕ) : ℝ :=
  (k * r) ^ j * Real.exp (-(k * r)) / (j.factorial : ℝ)

/-- Definitional equation for `cnDegreePoisson`. -/
theorem cnDegreePoisson_def (r : ℝ) (k j : ℕ) :
    cnDegreePoisson r k j = (k * r) ^ j * Real.exp (-(k * r)) / (j.factorial : ℝ) := by
  unfold cnDegreePoisson
  rfl

/-- Poisson right edge distribution `ρ_j = (K r)^{j-1} e^{-K r} / (j-1)!` for `j ≥ 1` (Eq. (34)).
-/
noncomputable def rightEdgePoisson (r : ℝ) (k j : ℕ) : ℝ :=
  (k * r) ^ (j - 1) * Real.exp (-(k * r)) / ((j - 1).factorial : ℝ)

/-- Definitional equation for `rightEdgePoisson`. -/
theorem rightEdgePoisson_def (r : ℝ) (k j : ℕ) :
    rightEdgePoisson r k j = (k * r) ^ (j - 1) * Real.exp (-(k * r)) / ((j - 1).factorial : ℝ) := by
  unfold rightEdgePoisson
  rfl

/-- The Poisson right edge distribution sums to `1` over `j ≥ 1`. -/
theorem hasSum_rightEdgePoisson_one (r : ℝ) (k : ℕ) :
    HasSum (fun j : ℕ ↦ rightEdgePoisson r k (j + 1)) 1 := by
  have hexp : HasSum (fun j : ℕ ↦ (k * r) ^ j / (j.factorial : ℝ)) (Real.exp (k * r)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ((k : ℝ) * r)
  have hmul :
      HasSum (fun j : ℕ ↦ ((k * r) ^ j / (j.factorial : ℝ)) * Real.exp (-(k * r)))
        (Real.exp (k * r) * Real.exp (-(k * r))) :=
    hexp.mul_right (Real.exp (-(k * r)))
  have hid : Real.exp (k * r) * Real.exp (-(k * r)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hid] at hmul
  refine hmul.congr_fun fun j ↦ ?_
  rw [rightEdgePoisson_def, Nat.add_sub_cancel]
  ring

/-- Mode-`m` check-node peeling probability `q(m; z)` in density evolution (Eq. (39)). -/
noncomputable def deStepMode (na m k nSlot : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 na,
    rightEdgeDist na j k nSlot * ((j - 1).choose (m - 1) : ℝ) * z ^ (m - 1) * (1 - z) ^ (j - m)

/-- Definitional equation for `deStepMode`. -/
theorem deStepMode_def (na m k nSlot : ℕ) (z : ℝ) :
    deStepMode na m k nSlot z =
      ∑ j ∈ Finset.Icc 1 na,
        rightEdgeDist na j k nSlot * ((j - 1).choose (m - 1) : ℝ) *
          z ^ (m - 1) * (1 - z) ^ (j - m) := by
  unfold deStepMode
  rfl

/-- Density-evolution unpruned edge probability `Z_t` initialized at `Z_0 = 1` (Eq. (40)). -/
noncomputable def deUnprunedProb (na M k nSlot : ℕ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => (1 - ∑ m ∈ Finset.Icc 1 M, deStepMode na m k nSlot (deUnprunedProb na M k nSlot t)) ^
      (k - 1)

/-- Base value `Z_0 = 1` for `deUnprunedProb`. -/
@[simp]
theorem deUnprunedProb_zero (na M k nSlot : ℕ) :
    deUnprunedProb na M k nSlot 0 = 1 := by
  unfold deUnprunedProb
  rfl

/-- Step equation for `deUnprunedProb` (Eq. (40)). -/
@[simp]
theorem deUnprunedProb_succ (na M k nSlot t : ℕ) :
    deUnprunedProb na M k nSlot (t + 1) =
      (1 - ∑ m ∈ Finset.Icc 1 M, deStepMode na m k nSlot (deUnprunedProb na M k nSlot t)) ^
        (k - 1) := by
  rw [deUnprunedProb]

/-- Density-evolution throughput `T(r) = (N_a / N_slot) * (1 - Z_{t_max})` (Eq. (41)). -/
noncomputable def deThroughput (na M k nSlot tmax : ℕ) : ℝ :=
  ((na : ℝ) / nSlot) * (1 - deUnprunedProb na M k nSlot tmax)

/-- Definitional equation for `deThroughput`. -/
theorem deThroughput_def (na M k nSlot tmax : ℕ) :
    deThroughput na M k nSlot tmax =
      ((na : ℝ) / nSlot) * (1 - deUnprunedProb na M k nSlot tmax) := by
  unfold deThroughput
  rfl

/-- Specialization of `deStepMode` to `m = 1` (Eq. (35)). -/
theorem deStepMode_one_eq (na k nSlot : ℕ) (z : ℝ) :
    deStepMode na 1 k nSlot z =
      ∑ j ∈ Finset.Icc 1 na, rightEdgeDist na j k nSlot * (1 - z) ^ (j - 1) := by
  simp [deStepMode_def]

/-- Specialization of the `M = 1` density evolution step to Eqs. (35)–(36). -/
theorem deUnprunedProb_one_eq (na k nSlot t : ℕ) :
    deUnprunedProb na 1 k nSlot (t + 1) =
      (1 - ∑ j ∈ Finset.Icc 1 na,
        rightEdgeDist na j k nSlot * (1 - deUnprunedProb na 1 k nSlot t) ^ (j - 1)) ^
          (k - 1) := by
  simp [deStepMode_one_eq]

/-- Specialization of the `M = 2` density evolution step to Eqs. (37)–(38). -/
theorem deUnprunedProb_two_eq (na k nSlot t : ℕ) :
    deUnprunedProb na 2 k nSlot (t + 1) =
      (1 - (deStepMode na 1 k nSlot (deUnprunedProb na 2 k nSlot t) +
        ∑ j ∈ Finset.Icc 1 na,
          rightEdgeDist na j k nSlot * ((j - 1 : ℕ) : ℝ) * deUnprunedProb na 2 k nSlot t *
            (1 - deUnprunedProb na 2 k nSlot t) ^ (j - 2))) ^ (k - 1) := by
  have hIcc2 : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hsum :
      ∑ m ∈ Finset.Icc 1 2, deStepMode na m k nSlot (deUnprunedProb na 2 k nSlot t) =
        deStepMode na 1 k nSlot (deUnprunedProb na 2 k nSlot t) +
          deStepMode na 2 k nSlot (deUnprunedProb na 2 k nSlot t) := by
    rw [hIcc2, Finset.sum_pair (by decide)]
  have h2 :
      deStepMode na 2 k nSlot (deUnprunedProb na 2 k nSlot t) =
        ∑ j ∈ Finset.Icc 1 na,
          rightEdgeDist na j k nSlot * ((j - 1 : ℕ) : ℝ) * deUnprunedProb na 2 k nSlot t *
            (1 - deUnprunedProb na 2 k nSlot t) ^ (j - 2) := by
    rw [deStepMode_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Nat.choose_one_right, pow_one, mul_assoc]
  rw [deUnprunedProb_succ, hsum, h2]

private lemma rightEdgeDist_nonneg {na j k nSlot : ℕ} (hkn : k ≤ nSlot) :
    0 ≤ rightEdgeDist na j k nSlot := by
  rw [rightEdgeDist_def, cnDegreeBinomial_def]
  by_cases hnSlot : nSlot = 0
  · subst hnSlot
    have hk0 : k = 0 := by omega
    subst hk0
    simp [slotCollisionProb_def]
  · have hnSlot_pos : (0 : ℝ) < nSlot := by positivity
    have hkn_real : (k : ℝ) ≤ nSlot := by exact_mod_cast hkn
    have hsc :=
      slotCollisionProb_nonneg (n := na) (m := j) (k := k) (by positivity) hnSlot_pos hkn_real
    have hden_nn : 0 ≤ (k : ℝ) * ((na : ℝ) / nSlot) := by positivity
    exact div_nonneg (mul_nonneg hsc (by positivity)) hden_nn

private lemma binomial_mode_sum_le_one (d M : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∑ m ∈ Finset.Icc 1 M, (d.choose (m - 1) : ℝ) * z ^ (m - 1) * (1 - z) ^ (d - (m - 1)) ≤
      1 := by
  have hsum_shift :
      ∑ m ∈ Finset.Icc 1 M, (d.choose (m - 1) : ℝ) * z ^ (m - 1) * (1 - z) ^ (d - (m - 1)) =
        ∑ r ∈ Finset.range M, (d.choose r : ℝ) * z ^ r * (1 - z) ^ (d - r) := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    refine Finset.sum_nbij' (fun m ↦ m - 1) (fun r ↦ r + 1) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_range]
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Ico]
      omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      omega
    · intro r _
      omega
    · intro m _
      rfl
  rw [hsum_shift]
  have h1mz : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hnonneg : ∀ r : ℕ, 0 ≤ (d.choose r : ℝ) * z ^ r * (1 - z) ^ (d - r) := fun r ↦ by
    positivity
  have hle_min :
      ∑ r ∈ Finset.range M, (d.choose r : ℝ) * z ^ r * (1 - z) ^ (d - r) ≤
        ∑ r ∈ Finset.range (d + 1), (d.choose r : ℝ) * z ^ r * (1 - z) ^ (d - r) := by
    by_cases hM : M ≤ d + 1
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) fun r _ _ ↦ hnonneg r
    · have hdM : d + 1 ≤ M := by omega
      have heq :
          ∑ r ∈ Finset.range M, (d.choose r : ℝ) * z ^ r * (1 - z) ^ (d - r) =
            ∑ r ∈ Finset.range (d + 1), (d.choose r : ℝ) * z ^ r * (1 - z) ^ (d - r) := by
        symm
        refine Finset.sum_subset (Finset.range_mono hdM) fun r _ hr ↦ ?_
        rw [Finset.mem_range] at hr
        have hdr : d < r := by omega
        simp [Nat.choose_eq_zero_of_lt hdr]
      exact heq.le
  exact hle_min.trans_eq (binomial_sum_eq_one d z)

private lemma sum_Icc_deStepMode_eq {na M k nSlot : ℕ} (z : ℝ) :
    ∑ m ∈ Finset.Icc 1 M, deStepMode na m k nSlot z =
      ∑ j ∈ Finset.Icc 1 na,
        rightEdgeDist na j k nSlot *
          ∑ m ∈ Finset.Icc 1 M,
            ((j - 1).choose (m - 1) : ℝ) * z ^ (m - 1) * (1 - z) ^ (j - 1 - (m - 1)) := by
  simp_rw [deStepMode_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hexp : j - m = j - 1 - (m - 1) := by omega
  rw [hexp]
  ring

/-- For `z ∈ [0, 1]`, the summed mode probability `∑_{m=1}^M q(m; z)` lies in `[0, 1]`. -/
theorem sum_deStepMode_mem_Icc {na M k nSlot : ℕ} {z : ℝ}
    (hna : 1 ≤ na) (hk : 1 ≤ k) (hkn : k ≤ nSlot) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∑ m ∈ Finset.Icc 1 M, deStepMode na m k nSlot z) ∈ Set.Icc (0 : ℝ) 1 := by
  have hz0 : 0 ≤ z := hz.1
  have hz1 : z ≤ 1 := hz.2
  have h1mz : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hrho_nn : ∀ j, 0 ≤ rightEdgeDist na j k nSlot := fun j ↦ rightEdgeDist_nonneg hkn
  refine ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun m _ ↦ ?_
    rw [deStepMode_def]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have := hrho_nn j
    positivity
  · rw [sum_Icc_deStepMode_eq]
    have hterm_le :
        ∀ j ∈ Finset.Icc 1 na,
          rightEdgeDist na j k nSlot *
              ∑ m ∈ Finset.Icc 1 M,
                ((j - 1).choose (m - 1) : ℝ) * z ^ (m - 1) * (1 - z) ^ (j - 1 - (m - 1)) ≤
            rightEdgeDist na j k nSlot := fun j _ ↦
      mul_le_of_le_one_right (hrho_nn j) (binomial_mode_sum_le_one (j - 1) M hz0 hz1)
    have hle := Finset.sum_le_sum hterm_le
    rwa [sum_rightEdgeDist_eq_one hna hk hkn] at hle

/-- Invariant bounds: `0 ≤ Z_t ≤ 1` for all iterations `t ≥ 0`. -/
theorem deUnprunedProb_mem_Icc {na M k nSlot : ℕ}
    (hna : 1 ≤ na) (hk : 1 ≤ k) (hkn : k ≤ nSlot) (t : ℕ) :
    deUnprunedProb na M k nSlot t ∈ Set.Icc (0 : ℝ) 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsum := sum_deStepMode_mem_Icc (M := M) hna hk hkn ih
    have h0 : 0 ≤ 1 - ∑ m ∈ Finset.Icc 1 M,
        deStepMode na m k nSlot (deUnprunedProb na M k nSlot t) := sub_nonneg.mpr hsum.2
    have h1 : 1 - ∑ m ∈ Finset.Icc 1 M,
        deStepMode na m k nSlot (deUnprunedProb na M k nSlot t) ≤ 1 := sub_le_self 1 hsum.1
    rw [deUnprunedProb_succ]
    exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩

/-- Throughput bounds: `0 ≤ T(r) ≤ N_a / N_slot`. -/
theorem deThroughput_mem_Icc {na M k nSlot tmax : ℕ}
    (hna : 1 ≤ na) (hk : 1 ≤ k) (hkn : k ≤ nSlot) :
    deThroughput na M k nSlot tmax ∈ Set.Icc (0 : ℝ) ((na : ℝ) / nSlot) := by
  have hz := deUnprunedProb_mem_Icc (M := M) hna hk hkn tmax
  have hr_nn : 0 ≤ (na : ℝ) / nSlot := by positivity
  rw [deThroughput_def]
  refine ⟨mul_nonneg hr_nn (sub_nonneg.mpr hz.2), ?_⟩
  exact mul_le_of_le_one_right hr_nn (sub_le_self 1 hz.1)

private lemma binomial_mode_sum_antitone (d M : ℕ) :
    AntitoneOn
      (fun z : ℝ ↦
        ∑ m ∈ Finset.Icc 1 M, (d.choose (m - 1) : ℝ) * z ^ (m - 1) * (1 - z) ^ (d - (m - 1)))
      (Set.Icc (0 : ℝ) 1) := by
  have hshift :
      (fun z : ℝ ↦
        ∑ m ∈ Finset.Icc 1 M, (d.choose (m - 1) : ℝ) * z ^ (m - 1) * (1 - z) ^ (d - (m - 1))) =
        fun z : ℝ ↦ ∑ r ∈ Finset.range M, (d.choose r : ℝ) * z ^ r * (1 - z) ^ (d - r) := by
    ext z
    rw [← Finset.Ico_add_one_right_eq_Icc]
    refine Finset.sum_nbij' (fun m ↦ m - 1) (fun r ↦ r + 1) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.mem_range]
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Ico]
      omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      omega
    · intro r _
      omega
    · intro m _
      rfl
  rw [hshift]
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp [antitoneOn_const]
  by_cases hdM : d + 1 ≤ M
  · have hconst :
        ∀ z : ℝ,
          ∑ r ∈ Finset.range M, (d.choose r : ℝ) * z ^ r * (1 - z) ^ (d - r) = 1 := by
      intro z
      have hsub :
          ∑ r ∈ Finset.range M, (d.choose r : ℝ) * z ^ r * (1 - z) ^ (d - r) =
            ∑ r ∈ Finset.range (d + 1), (d.choose r : ℝ) * z ^ r * (1 - z) ^ (d - r) := by
        symm
        refine Finset.sum_subset (Finset.range_mono hdM) fun r _ hr ↦ ?_
        rw [Finset.mem_range] at hr
        simp [Nat.choose_eq_zero_of_lt (by omega : d < r)]
      exact hsub.trans (binomial_sum_eq_one d z)
    intro a _ b _ _
    dsimp only
    rw [hconst a, hconst b]
  have hM_le_d : M ≤ d := by omega
  set K : ℕ := M - 1
  have hM_eq : M = K + 1 := (Nat.sub_add_cancel hM_pos).symm
  have hKd : K < d := by omega
  have hterm_deriv :
      ∀ z : ℝ, ∀ r ∈ Finset.range M,
        HasDerivAt (fun t : ℝ ↦ (d.choose r : ℝ) * t ^ r * (1 - t) ^ (d - r))
          ((d.choose r : ℝ) * (r * z ^ (r - 1) * (1 - z) ^ (d - r) -
            (d - r : ℕ) * z ^ r * (1 - z) ^ (d - r - 1))) z := by
    intro z r _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ r) ((r : ℝ) * z ^ (r - 1)) z :=
      hasDerivAt_pow r z
    have h2 :
        HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (d - r))
          (-(((d - r : ℕ) : ℝ) * (1 - z) ^ (d - r - 1))) z := by
      have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z :=
        (hasDerivAt_id z).const_sub (1 : ℝ)
      exact ((hasDerivAt_pow (d - r) (1 - z)).comp z hs).congr_deriv (by ring)
    have hprod := (h1.fun_mul h2).const_mul (d.choose r : ℝ)
    refine hprod.congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    · ring
    · dsimp only
      ring
  have hderiv_eq :
      ∀ z : ℝ,
        HasDerivAt (fun t : ℝ ↦ ∑ r ∈ Finset.range M, (d.choose r : ℝ) * t ^ r * (1 - t) ^ (d - r))
          (-(d.choose K : ℝ) * ((d - K : ℕ) : ℝ) * z ^ K * (1 - z) ^ (d - K - 1)) z := by
    intro z
    have hsum := HasDerivAt.fun_sum fun r hr ↦ hterm_deriv z r hr
    refine hsum.congr_deriv ?_
    have htele :
        ∀ m : ℕ, m ≤ d →
          ∑ r ∈ Finset.range (m + 1),
            (d.choose r : ℝ) *
              (r * z ^ (r - 1) * (1 - z) ^ (d - r) -
                (d - r : ℕ) * z ^ r * (1 - z) ^ (d - r - 1)) =
            -(d.choose m : ℝ) * ((d - m : ℕ) : ℝ) * z ^ m * (1 - z) ^ (d - m - 1) := by
      intro m hm
      induction m with
      | zero =>
        simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm (by omega)]
        have hchoose :
            (d.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
              (d.choose m : ℝ) * ((d - m : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq d m
        have hexp : d - m - 1 = d - (m + 1) := by omega
        have hm1_eq : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hm1_eq, hexp]
        have hterm_eq :
            (d.choose (m + 1) : ℝ) *
                (((m + 1 : ℕ) : ℝ) * z ^ m * (1 - z) ^ (d - (m + 1)) -
                  ((d - (m + 1) : ℕ) : ℝ) * z ^ (m + 1) * (1 - z) ^ (d - (m + 1) - 1)) =
              ((d.choose m : ℝ) * ((d - m : ℕ) : ℝ)) * z ^ m * (1 - z) ^ (d - (m + 1)) -
                (d.choose (m + 1) : ℝ) * ((d - (m + 1) : ℕ) : ℝ) *
                  z ^ (m + 1) * (1 - z) ^ (d - (m + 1) - 1) := by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, hchoose]
          ring
        rw [hterm_eq]
        ring
    rw [hM_eq]
    exact htele K hKd.le
  have hcont :
      ContinuousOn (fun t : ℝ ↦ ∑ r ∈ Finset.range M, (d.choose r : ℝ) * t ^ r * (1 - t) ^ (d - r))
        (Set.Icc 0 1) := fun z _ ↦ (hderiv_eq z).continuousAt.continuousWithinAt
  have hdiff :
      DifferentiableOn ℝ
        (fun t : ℝ ↦ ∑ r ∈ Finset.range M, (d.choose r : ℝ) * t ^ r * (1 - t) ^ (d - r))
        (interior (Set.Icc 0 1)) := fun z _ ↦ (hderiv_eq z).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont hdiff fun z hz ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hz
  rw [(hderiv_eq z).deriv]
  have hz0 : 0 ≤ z := hz.1.le
  have h1mz : 0 ≤ 1 - z := sub_nonneg.mpr hz.2.le
  have hnonneg :
      0 ≤ (d.choose K : ℝ) * ((d - K : ℕ) : ℝ) * z ^ K * (1 - z) ^ (d - K - 1) := by
    positivity
  linarith

private lemma sum_deStepMode_antitoneOn (na M k nSlot : ℕ) (hkn : k ≤ nSlot) :
    AntitoneOn (fun z : ℝ ↦ ∑ m ∈ Finset.Icc 1 M, deStepMode na m k nSlot z) (Set.Icc 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hle
  dsimp only
  rw [sum_Icc_deStepMode_eq z₁, sum_Icc_deStepMode_eq z₂]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (rightEdgeDist_nonneg hkn)
  exact binomial_mode_sum_antitone (j - 1) M hz₁ hz₂ hle

private lemma deStep_monoOn {na M k nSlot : ℕ}
    (hna : 1 ≤ na) (hk : 1 ≤ k) (hkn : k ≤ nSlot) :
    MonotoneOn
      (fun z : ℝ ↦ (1 - ∑ m ∈ Finset.Icc 1 M, deStepMode na m k nSlot z) ^ (k - 1))
      (Set.Icc (0 : ℝ) 1) := by
  intro z₁ hz₁ z₂ hz₂ hle
  have hanti := sum_deStepMode_antitoneOn na M k nSlot hkn hz₁ hz₂ hle
  have hsum₁ := sum_deStepMode_mem_Icc (M := M) hna hk hkn hz₁
  have hbase_nn : 0 ≤ 1 - ∑ m ∈ Finset.Icc 1 M, deStepMode na m k nSlot z₁ :=
    sub_nonneg.mpr hsum₁.2
  have hbase_le :
      1 - ∑ m ∈ Finset.Icc 1 M, deStepMode na m k nSlot z₁ ≤
        1 - ∑ m ∈ Finset.Icc 1 M, deStepMode na m k nSlot z₂ :=
    sub_le_sub_left hanti 1
  exact pow_le_pow_left₀ hbase_nn hbase_le (k - 1)

/-- Monotonicity in iteration `t`: `deUnprunedProb na M k nSlot` is antitone in `t`
(`Z_{t+1} ≤ Z_t`). -/
theorem deUnprunedProb_antitone {na M k nSlot : ℕ}
    (hna : 1 ≤ na) (hk : 1 ≤ k) (hkn : k ≤ nSlot) :
    Antitone (deUnprunedProb na M k nSlot) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  induction t with
  | zero =>
    rw [deUnprunedProb_zero]
    exact (deUnprunedProb_mem_Icc hna hk hkn 1).2
  | succ t ih =>
    rw [deUnprunedProb_succ, deUnprunedProb_succ]
    exact deStep_monoOn hna hk hkn (deUnprunedProb_mem_Icc hna hk hkn (t + 1))
      (deUnprunedProb_mem_Icc hna hk hkn t) ih

/-- Monotonicity in `M`: increasing the spatial-diversity decoding capacity `M` decreases `Z_t`. -/
theorem deUnprunedProb_anti_M {na k nSlot M₁ M₂ : ℕ}
    (hna : 1 ≤ na) (hk : 1 ≤ k) (hkn : k ≤ nSlot) (hM : M₁ ≤ M₂) (t : ℕ) :
    deUnprunedProb na M₂ k nSlot t ≤ deUnprunedProb na M₁ k nSlot t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hzt₁ := deUnprunedProb_mem_Icc (M := M₁) hna hk hkn t
    have hzt₂ := deUnprunedProb_mem_Icc (M := M₂) hna hk hkn t
    have hde₂_step :
        deUnprunedProb na M₂ k nSlot (t + 1) ≤
          (1 - ∑ m ∈ Finset.Icc 1 M₂,
            deStepMode na m k nSlot (deUnprunedProb na M₁ k nSlot t)) ^ (k - 1) :=
      deStep_monoOn hna hk hkn hzt₂ hzt₁ ih
    have hmode_nn : ∀ m, 0 ≤ deStepMode na m k nSlot (deUnprunedProb na M₁ k nSlot t) := by
      intro m
      rw [deStepMode_def]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have hrho := rightEdgeDist_nonneg (na := na) (j := j) hkn
      have hz0 := hzt₁.1
      have h1mz := sub_nonneg.mpr hzt₁.2
      positivity
    have hsum_le :
        ∑ m ∈ Finset.Icc 1 M₁, deStepMode na m k nSlot (deUnprunedProb na M₁ k nSlot t) ≤
          ∑ m ∈ Finset.Icc 1 M₂, deStepMode na m k nSlot (deUnprunedProb na M₁ k nSlot t) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hM) fun m _ _ ↦ hmode_nn m
    have hsum₂_mem := sum_deStepMode_mem_Icc (M := M₂) hna hk hkn hzt₁
    have hbase₂_nn :
        0 ≤ 1 - ∑ m ∈ Finset.Icc 1 M₂, deStepMode na m k nSlot (deUnprunedProb na M₁ k nSlot t) :=
      sub_nonneg.mpr hsum₂_mem.2
    have hpow_le :
        (1 - ∑ m ∈ Finset.Icc 1 M₂,
            deStepMode na m k nSlot (deUnprunedProb na M₁ k nSlot t)) ^ (k - 1) ≤
          deUnprunedProb na M₁ k nSlot (t + 1) := by
      rw [deUnprunedProb_succ]
      exact pow_le_pow_left₀ hbase₂_nn (sub_le_sub_left hsum_le 1) (k - 1)
    exact le_trans hde₂_step hpow_le

/-- Monotonicity in `M`: increasing the spatial-diversity decoding capacity `M` increases
throughput `T(r)`. -/
theorem deThroughput_mono_M {na k nSlot tmax M₁ M₂ : ℕ}
    (hna : 1 ≤ na) (hk : 1 ≤ k) (hkn : k ≤ nSlot) (hM : M₁ ≤ M₂) :
    deThroughput na M₁ k nSlot tmax ≤ deThroughput na M₂ k nSlot tmax := by
  rw [deThroughput_def, deThroughput_def]
  have hr_nn : 0 ≤ (na : ℝ) / nSlot := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr_nn
  exact sub_le_sub_left (deUnprunedProb_anti_M hna hk hkn hM tmax) 1

end DensityEvolution

section ComplexityAndCoherence

/-- Asymptotic complexity formula `C_dec` of the proposed decoder (Eq. (42)). -/
noncomputable def decoderComplexity (lbp lp lbd k nSlot : ℕ) (r : ℝ) : ℝ :=
  (2 ^ lbp * lp ^ 2 * nSlot : ℝ) + (k * r) ^ ((7 : ℝ) / 2) * nSlot * lbd

/-- Definitional equation for `decoderComplexity`. -/
theorem decoderComplexity_def (lbp lp lbd k nSlot : ℕ) (r : ℝ) :
    decoderComplexity lbp lp lbd k nSlot r =
      (2 ^ lbp * lp ^ 2 * nSlot : ℝ) + (k * r) ^ ((7 : ℝ) / 2) * nSlot * lbd := by
  unfold decoderComplexity
  rfl

/-- Asymptotic complexity order `2^{K r} L_bd` of the sparse-graph URA baseline (Section V.C). -/
noncomputable def sparseGraphComplexity (k lbd : ℕ) (r : ℝ) : ℝ :=
  (2 : ℝ) ^ (k * r) * lbd

/-- Definitional equation for `sparseGraphComplexity`. -/
theorem sparseGraphComplexity_def (k lbd : ℕ) (r : ℝ) :
    sparseGraphComplexity k lbd r = (2 : ℝ) ^ (k * r) * lbd := by
  unfold sparseGraphComplexity
  rfl

/-- Decoder complexity is strictly positive for positive `l_p`, `nSlot`, and `r ≥ 0`. -/
theorem decoderComplexity_pos {lbp lp lbd k nSlot : ℕ} {r : ℝ}
    (hlp : 1 ≤ lp) (hnSlot : 1 ≤ nSlot) (hr : 0 ≤ r) :
    0 < decoderComplexity lbp lp lbd k nSlot r := by
  rw [decoderComplexity_def]
  have h1 : (0 : ℝ) < (2 ^ lbp * lp ^ 2 * nSlot : ℝ) := by
    have hlp_pos : (0 : ℝ) < lp := by exact_mod_cast hlp
    have hnSlot_pos : (0 : ℝ) < nSlot := by exact_mod_cast hnSlot
    positivity
  have h2 : 0 ≤ (k * r) ^ ((7 : ℝ) / 2) * nSlot * lbd := by
    have hkr : 0 ≤ (k : ℝ) * r := mul_nonneg (by positivity) hr
    have hrpow : 0 ≤ ((k : ℝ) * r) ^ ((7 : ℝ) / 2) := Real.rpow_nonneg hkr _
    positivity
  linarith

/-- Polynomial vs. exponential dominance (Section V.C): for fixed system parameters (`k ≥ 1`,
`lbd ≥ 1`), `decoderComplexity` is strictly smaller than `sparseGraphComplexity` for all
sufficiently large transmission rates `r`. -/
theorem decoderComplexity_eventually_lt_sparseGraph (lbp lp lbd k nSlot : ℕ)
    (hk : 1 ≤ k) (hlbd : 1 ≤ lbd) :
    ∃ R₀ > 0, ∀ r ≥ R₀,
      decoderComplexity lbp lp lbd k nSlot r < sparseGraphComplexity k lbd r := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlbd_pos : (0 : ℝ) < lbd := by exact_mod_cast hlbd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb_pos : 0 < (k : ℝ) * Real.log 2 := mul_pos hk_pos hlog2_pos
  have hexp_top : Tendsto (fun r : ℝ ↦ Real.exp ((k : ℝ) * Real.log 2 * r)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hb_pos).mpr tendsto_id)
  have ho_const :
      (fun _ : ℝ ↦ (2 ^ lbp * lp ^ 2 * nSlot : ℝ)) =o[atTop]
        fun r ↦ Real.exp ((k : ℝ) * Real.log 2 * r) := by
    refine (Asymptotics.isLittleO_const_left (c := (2 ^ lbp * lp ^ 2 * nSlot : ℝ))).mpr ?_
    right
    refine tendsto_atTop_mono (fun r ↦ ?_) hexp_top
    simp [Real.norm_of_nonneg (Real.exp_pos _).le]
  have ho_poly_raw :
      (fun r : ℝ ↦ r ^ ((7 : ℝ) / 2)) =o[atTop] fun r ↦ Real.exp ((k : ℝ) * Real.log 2 * r) :=
    isLittleO_rpow_exp_pos_mul_atTop ((7 : ℝ) / 2) hb_pos
  have ho_poly :
      (fun r : ℝ ↦ (k * r) ^ ((7 : ℝ) / 2) * nSlot * lbd) =o[atTop]
        fun r ↦ Real.exp ((k : ℝ) * Real.log 2 * r) := by
    have ho_scale :
        (fun r : ℝ ↦ ((k : ℝ) ^ ((7 : ℝ) / 2) * nSlot * lbd) * r ^ ((7 : ℝ) / 2)) =o[atTop]
          fun r ↦ Real.exp ((k : ℝ) * Real.log 2 * r) :=
      ho_poly_raw.const_mul_left ((k : ℝ) ^ ((7 : ℝ) / 2) * nSlot * lbd)
    refine ho_scale.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [Real.mul_rpow hk_pos.le hr]
    ring
  have ho_sum :
      (fun r : ℝ ↦ decoderComplexity lbp lp lbd k nSlot r) =o[atTop]
        fun r ↦ Real.exp ((k : ℝ) * Real.log 2 * r) := by
    refine (ho_const.add ho_poly).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact Filter.Eventually.of_forall fun r ↦ (decoderComplexity_def lbp lp lbd k nSlot r).symm
  have hev_bound :
      ∀ᶠ r in atTop,
        ‖decoderComplexity lbp lp lbd k nSlot r‖ ≤
          ((lbd : ℝ) / 2) * ‖Real.exp ((k : ℝ) * Real.log 2 * r)‖ :=
    ho_sum.bound (by positivity : (0 : ℝ) < (lbd : ℝ) / 2)
  rw [eventually_atTop] at hev_bound
  obtain ⟨R₁, hR₁⟩ := hev_bound
  refine ⟨max R₁ 1, by positivity, fun r hr ↦ ?_⟩
  have hr₁ : R₁ ≤ r := le_trans (le_max_left _ _) hr
  have hle := hR₁ r hr₁
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs] at hle
  have hdec_lt :
      decoderComplexity lbp lp lbd k nSlot r < (lbd : ℝ) * Real.exp ((k : ℝ) * Real.log 2 * r) := by
    have hexp_pos : 0 < Real.exp ((k : ℝ) * Real.log 2 * r) := Real.exp_pos _
    have hlt1 : decoderComplexity lbp lp lbd k nSlot r ≤
        ((lbd : ℝ) / 2) * Real.exp ((k : ℝ) * Real.log 2 * r) := le_trans (le_abs_self _) hle
    linarith [mul_pos hlbd_pos hexp_pos]
  have hrpow_eq : (2 : ℝ) ^ ((k : ℝ) * r) = Real.exp ((k : ℝ) * Real.log 2 * r) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [sparseGraphComplexity_def, hrpow_eq, mul_comm _ (lbd : ℝ)]
  exact hdec_lt

/-- Maximum Doppler spread `f_max = ((v / 3.6) * f_c) / 3e8` in Hz for velocity `v` (km/h) and
carrier frequency `f_c` (Hz) (Section VI). -/
noncomputable def maxDopplerHz (vKmh fc : ℝ) : ℝ :=
  ((vKmh / 3.6) * fc) / 3e8

/-- Definitional equation for `maxDopplerHz`. -/
theorem maxDopplerHz_def (vKmh fc : ℝ) :
    maxDopplerHz vKmh fc = ((vKmh / 3.6) * fc) / 3e8 := by
  unfold maxDopplerHz
  rfl

/-- Channel coherence time `T_c = 1 / (4 f_max)` in seconds (Section VI). -/
noncomputable def coherenceTimeSec (fmax : ℝ) : ℝ :=
  1 / (4 * fmax)

/-- Definitional equation for `coherenceTimeSec`. -/
theorem coherenceTimeSec_def (fmax : ℝ) :
    coherenceTimeSec fmax = 1 / (4 * fmax) := by
  unfold coherenceTimeSec
  rfl

/-- Number of symbols in one channel coherence interval `N_cd = B_c * T_c` (Section VI). -/
noncomputable def coherenceSymbols (bc tc : ℝ) : ℝ :=
  bc * tc

/-- Definitional equation for `coherenceSymbols`. -/
theorem coherenceSymbols_def (bc tc : ℝ) :
    coherenceSymbols bc tc = bc * tc := by
  unfold coherenceSymbols
  rfl

/-- Exact coherence symbol count at `v = 3 km/h`, `f_c = 2 GHz`, `B_c = 500 kHz` (`N_cd = 22500`).
-/
theorem coherenceSymbols_3kmh :
    coherenceSymbols 5e5 (coherenceTimeSec (maxDopplerHz 3 2e9)) = 22500 := by
  simp only [coherenceSymbols_def, coherenceTimeSec_def, maxDopplerHz_def]
  norm_num

/-- Exact coherence symbol count at `v = 30 km/h`, `f_c = 2 GHz`, `B_c = 500 kHz` (`N_cd = 2250`).
-/
theorem coherenceSymbols_30kmh :
    coherenceSymbols 5e5 (coherenceTimeSec (maxDopplerHz 30 2e9)) = 2250 := by
  simp only [coherenceSymbols_def, coherenceTimeSec_def, maxDopplerHz_def]
  norm_num

end ComplexityAndCoherence

end Papers.arxiv_2505_01728
