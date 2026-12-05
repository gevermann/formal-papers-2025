module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.GreedyApproxLemmas
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A (Part 2b): Greedy Maximality and Asymptotic Approximation Ratio

This module completes Appendix A (`main.tex:801-880`):

- `isGreedyLZSE_greedyApproxFact`: for every `m ≥ 3`, `greedyApproxFact m` satisfies
  `IsGreedyLZSE`.
- `greedyLZSESize_approxString`: exact greedy LZSE size `2 * m ^ 2 - 3 * m + 9` for `m ≥ 3`.
- `approxString_three_witness`: concrete `m = 3` witness (`18` vs. `2 * 3 ^ 2 - 2 * 3 + 7 = 19`;
  alternative size `15`).
- `greedy_approx_ratio_tendsto_two` and `exists_binary_family_greedy_approx_ratio_two`: the
  Appendix A theorem (`main.tex:802-804`) showing the approximation ratio converges to `2`.
-/

namespace Papers.arxiv_2506_20107

public section

private theorem greedyApprox_hAi_case {m k : ℕ} (hm : 3 ≤ m)
    (hk : k < (greedyApproxFact m).size) {i e : ℕ} (hi1 : 1 ≤ i) (him : i < m)
    (he : e = 2 ∨ (e = 3 ∧ 3 ≤ i))
    (hflk : (greedyApproxFact m).factorLen k = approxAiLen m i + 2 ^ e)
    (hdrop : ∃ rest, (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL k) =
      approxAi m i ++ List.replicate (2 ^ e + 1) true ++ false :: rest)
    (hk2 : e = 2 → k = gGrpBase m i) (hk3 : e = 3 → k = gGrpBase m i + 2)
    (l r : ℕ) (hlr : l ≤ r) (hrk : r < k)
    (hpre : (greedyApproxFact m).concatRange l r <+:
      (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL k)) :
    ((greedyApproxFact m).concatRange l r).length ≤ (greedyApproxFact m).factorLen k := by
  have hsz : (greedyApproxFact m).size = gTotalLen m := greedyApproxFact_size_eq hm
  have h2m4_lt : 2 * m + 4 < gTotalLen m := bEnd_lt_gTotalLen m
  have hfl_slot : ∀ t < gTotalLen m,
      (greedyApproxFact m).factorLen t = (slotStr m (classifyGreedy m t)).length := fun t ht ↦ by
    rw [LZSEFactorization.factorLen_eq_length_factorStr, greedyApproxFact_factorStr hm t (by omega)]
  rcases hdrop with ⟨rest, hdrop⟩
  by_contra hgt; push Not at hgt
  rw [hdrop] at hpre; rw [hflk] at hgt
  have hfl_pre := (factorStr_isPrefix_concatRange _ hlr).trans hpre
  have hfl := greedyApproxFact_factorStr hm l (by omega)
  have hspl := classifyGreedy_spec hm (k := l) (by omega)
  cases hcl : classifyGreedy m l <;> rw [hcl] at hspl hfl <;> dsimp only at hspl
  -- Cases starting with `true` contradict `approxAi m i` starting with `false`!
  case b0 | b1 | bPow | bEnd | g3B | gMidOdd | gMidEven | g1End | gEnd =>
    have hrep_cons : ∀ {n : ℕ}, 0 < n → ∃ s', List.replicate n true = true :: s' :=
      fun {n} hn ↦
        ⟨List.replicate (n - 1) true, by rw [← List.replicate_succ, Nat.sub_add_cancel hn]⟩
    have hT0 : ∃ s', (greedyApproxFact m).factorStr l = true :: s' := by
      rw [hfl]
      simp only [slotStr_b0, slotStr_b1, slotStr_bPow, slotStr_bEnd, slotStr_g3B,
        slotStr_gMidOdd, slotStr_gMidEven, slotStr_g1End, slotStr_gEnd]
      first
      | exact ⟨_, rfl⟩
      | exact hrep_cons (by positivity)
    rcases hT0 with ⟨s', hs'⟩
    rw [hs', approxAi_cons hi1 him] at hfl_pre
    exact not_prefix_of_getElem_ne hfl_pre (idx := 0) (by simp) (by simp) (by simp)
  -- `l ≤ m + 1` (inside `A`)!
  case a0 | a1 | aPow =>
    have hlA : l ≤ m + 1 := by omega
    have hallF_A : ∀ {u}, l ≤ u → u ≤ m + 1 →
        ∀ c ∈ (greedyApproxFact m).concatRange l u, c = false := by
      intro u h1 h2 c hc
      rcases (mem_concatRange_iff _ h1 c).mp hc with ⟨t, ht1, ht2, hct⟩
      have hft := greedyApproxFact_factorStr hm t (by omega)
      have hspt := classifyGreedy_spec hm (k := t) (by omega)
      have hget := classifyGreedy_ge_of_ge_bEnd hm (t := t) (by omega)
      cases hclt : classifyGreedy m t <;> rw [hclt] at hspt hget hft
      · rw [hft, slotStr_a0] at hct; simpa using hct
      · rw [hft, slotStr_a1] at hct; simpa using hct
      · rw [hft, slotStr_aPow] at hct; exact List.eq_of_mem_replicate hct
      all_goals omega
    have hr_ge : m + 2 ≤ r := by
      by_contra hlt
      have hle := prefix_all_eq_le (a := false) (b := true) (by decide)
        (hallF_A hlr (by omega)) (by
          rw [List.append_assoc, List.replicate_succ, List.cons_append] at hpre; exact hpre)
      have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
      omega
    have hA_len_eq : ((greedyApproxFact m).concatRange l (m + 1)).length = approxAiLen m i := by
      have hle : ((greedyApproxFact m).concatRange l (m + 1)).length ≤ approxAiLen m i := by
        have h1 : (greedyApproxFact m).concatRange l (m + 1) <+:
            (greedyApproxFact m).concatRange l r := by
          rw [concatRange_split _ (l := l) (mid := m + 1) (r := r) hlA (by omega)]
          exact List.prefix_append _ _
        have h2 := h1.trans hpre
        rw [List.append_assoc, List.replicate_succ, List.cons_append] at h2
        exact prefix_all_eq_le (a := false) (b := true) (by decide) (hallF_A hlA le_rfl) h2
      by_contra hne
      have hlt : ((greedyApproxFact m).concatRange l (m + 1)).length < approxAiLen m i := by omega
      have hm2_str : (greedyApproxFact m).factorStr (m + 2) = [true] := by
        rw [greedyApproxFact_factorStr hm (m + 2) (by omega), classifyGreedy_b0, slotStr_b0]
      have hsp_cr : (greedyApproxFact m).concatRange l r =
          (greedyApproxFact m).concatRange l (m + 1) ++ [true] ++
          if m + 2 = r then [] else (greedyApproxFact m).concatRange (m + 3) r := by
        rw [concatRange_split _ (l := l) (mid := m + 1) (r := r) hlA (by omega),
          show m + 1 + 1 = m + 2 by omega]
        by_cases hmr : m + 2 = r
        · simp only [← hmr, ite_true, LZSEFactorization.concatRange_self, hm2_str,
            List.append_nil]
        · simp only [hmr, ite_false]
          rw [concatRange_cons _ (l := m + 2) (by omega), hm2_str, List.append_assoc]
      have hL : ((greedyApproxFact m).concatRange l r)[
          ((greedyApproxFact m).concatRange l (m + 1)).length]'(by
            rw [hsp_cr]; simp) = true := by
        have hL' : ((greedyApproxFact m).concatRange l (m + 1) ++ [true] ++
            if m + 2 = r then [] else (greedyApproxFact m).concatRange (m + 3) r)[
            ((greedyApproxFact m).concatRange l (m + 1)).length]'(by simp) = true := by
          rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
        simpa only [← hsp_cr] using hL'
      have hR : (approxAi m i ++ List.replicate (2 ^ e + 1) true ++ false :: rest)[
          ((greedyApproxFact m).concatRange l (m + 1)).length]'(by
            rw [List.length_append, List.length_append, length_approxAi]; omega) =
          false := by
        rw [List.getElem_append_left
            (by rw [List.length_append, length_approxAi]; omega),
          List.getElem_append_left (by rw [length_approxAi]; exact hlt)]
        simp
      exact not_prefix_of_getElem_ne hpre _ _ (by rw [hL, hR]; decide)
    have hB_pre : (greedyApproxFact m).concatRange (m + 2) r <+:
        List.replicate (2 ^ e + 1) true ++ false :: rest := by
      rw [concatRange_split _ (l := l) (mid := m + 1) (r := r) hlA (by omega),
        show m + 1 + 1 = m + 2 by omega] at hpre
      have hA_eq : (greedyApproxFact m).concatRange l (m + 1) = approxAi m i :=
        List.eq_replicate_iff.mpr ⟨hA_len_eq, hallF_A hlA le_rfl⟩
      rw [hA_eq, List.append_assoc] at hpre
      exact (List.prefix_append_right_inj (approxAi m i)).mp hpre
    have hB_gt : 2 ^ e < ((greedyApproxFact m).concatRange (m + 2) r).length := by
      rw [concatRange_split _ (l := l) (mid := m + 1) (r := r) hlA (by omega),
        show m + 1 + 1 = m + 2 by omega, List.length_append, hA_len_eq] at hgt
      omega
    have hallT_B : ∀ {u}, m + 2 ≤ u → u ≤ 2 * m + 4 →
        ∀ t, m + 2 ≤ t → t ≤ u →
          ∀ c ∈ (greedyApproxFact m).factorStr t, c = true := by
      intro u _ hu2 t ht1 ht2 c hc
      have hft := greedyApproxFact_factorStr hm t (by omega)
      have hspt := classifyGreedy_spec hm (k := t) (by omega)
      have hget := classifyGreedy_ge_of_ge_bEnd hm (t := t) (by omega)
      cases hclt : classifyGreedy m t with
      | b0 => rw [hclt] at hft; rw [hft, slotStr_b0] at hc; simpa using hc
      | b1 => rw [hclt] at hft; rw [hft, slotStr_b1] at hc; simpa using hc
      | bPow e => rw [hclt] at hft; rw [hft, slotStr_bPow] at hc; exact List.eq_of_mem_replicate hc
      | bEnd => rw [hclt] at hft; rw [hft, slotStr_bEnd] at hc; simpa using hc
      | _ => rw [hclt] at hspt hget; omega
    have he_lt : e < m := by rcases he with rfl | ⟨rfl, _⟩ <;> omega
    have he_ge : 2 ≤ e := by rcases he with rfl | ⟨rfl, _⟩ <;> omega
    have hr_le : r ≤ 2 * m + 4 := by
      by_contra hgt_r
      have h1 : (greedyApproxFact m).concatRange (m + 2) (2 * m + 4) <+:
          List.replicate (2 ^ e + 1) true ++ false :: rest := by
        have hsub : (greedyApproxFact m).concatRange (m + 2) (2 * m + 4) <+:
            (greedyApproxFact m).concatRange (m + 2) r := by
          rw [concatRange_split _ (l := m + 2) (mid := 2 * m + 4) (r := r) (by omega) (by omega)]
          exact List.prefix_append _ _
        exact hsub.trans hB_pre
      have hle := prefix_all_eq_le (a := true) (b := false) (by decide) (fun c hc ↦ by
        rcases (mem_concatRange_iff _ (by omega) c).mp hc with ⟨t, h1, h2, hct⟩
        exact hallT_B (by omega) le_rfl t h1 h2 c hct) h1
      have hge : 2 ^ m + 1 ≤ ((greedyApproxFact m).concatRange (m + 2) (2 * m + 4)).length := by
        rw [(greedyApproxFact m).length_concatRange (by omega)]
        have hsub : ({2 * m + 3, 2 * m + 4} : Finset ℕ) ⊆ Finset.Icc (m + 2) (2 * m + 4) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp only [Finset.mem_Icc] <;> omega
        have hsum := Finset.sum_le_sum_of_subset (f := (greedyApproxFact m).factorLen) hsub
        rw [Finset.sum_pair (by omega), hfl_slot (2 * m + 3) (by omega),
          hfl_slot (2 * m + 4) (by omega), classifyGreedy_bPow_max (by omega),
          classifyGreedy_bEnd] at hsum
        simp at hsum; omega
      have : 2 ^ e < 2 ^ m := Nat.pow_lt_pow_right (by omega) he_lt
      omega
    have hB_le : ((greedyApproxFact m).concatRange (m + 2) r).length ≤ 2 ^ e + 1 :=
      prefix_all_eq_le (a := true) (b := false) (by decide) (fun c hc ↦ by
        rcases (mem_concatRange_iff _ hr_ge c).mp hc with ⟨t, h1, h2, hct⟩
        exact hallT_B hr_ge hr_le t h1 h2 c hct) hB_pre
    exact no_all_true_concat_len_pow_add_one (k := gBase0 m) (j := e) hm
      (by rw [hsz]; exact gBase0_lt_gTotalLen hm) he_ge he_lt hr_ge
      (by have := gBase0_gt_bEnd m; omega)
      (fun _ ↦ gBase0_le_gEnd1 hm) (hallT_B hr_ge hr_le) (by omega)
  -- `l` is `gStart i'` or `g3A8 i'`: forces `i' = i`, `e = 3`, `l = gGrpBase m i`, `r ≤ l + 1`.
  case gStart i' | g3A8 i' =>
    rw [hfl] at hfl_pre
    simp only [slotStr_gStart, slotStr_g3A8] at hfl_pre
    have hrep : List.replicate (2 ^ e + 1) true = true :: List.replicate (2 ^ e) true :=
      List.replicate_succ
    rw [List.append_assoc, hrep, List.cons_append] at hfl_pre
    have hii' : i' = i := approxAi_eq_of_prefix (by omega) hspl.2.1 hi1 him hfl_pre
    subst i'
    rcases he with rfl | ⟨rfl, hi3⟩
    · have := hk2 rfl; omega
    · have hk3' := hk3 rfl
      have hl_eq : l = gGrpBase m i := by omega
      have hle_sum : ((greedyApproxFact m).concatRange l r).length ≤
          (greedyApproxFact m).factorLen (gGrpBase m i) +
          (greedyApproxFact m).factorLen (gGrpBase m i + 1) := by
        rw [(greedyApproxFact m).length_concatRange hlr]
        have hsub : Finset.Icc l r ⊆ ({gGrpBase m i, gGrpBase m i + 1} : Finset ℕ) := by
          intro x hx; simp only [Finset.mem_Icc] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        calc ∑ t ∈ Finset.Icc l r, (greedyApproxFact m).factorLen t
            ≤ ∑ t ∈ ({gGrpBase m i, gGrpBase m i + 1} : Finset ℕ),
                (greedyApproxFact m).factorLen t := Finset.sum_le_sum_of_subset hsub
          _ = _ := Finset.sum_pair (by omega)
      have hfl0 : (greedyApproxFact m).factorLen (gGrpBase m i) = approxAiLen m i + 4 := by
        rw [← Nat.add_zero (gGrpBase m i), hfl_slot _ (gGrpBase_lt_gTotalLen hm hi1 him
          (by split_ifs <;> omega)), classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
        simp
      have hfl1 : (greedyApproxFact m).factorLen (gGrpBase m i + 1) = 1 := by
        rw [hfl_slot _ (gGrpBase_lt_gTotalLen hm hi1 him (by split_ifs <;> omega)),
          classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
        simp only [show ¬ (1 : ℕ) = 0 by omega, show ¬ i = 1 by omega,
          show ¬ (1 : ℕ) = 2 * m - 4 by omega, hi3, false_and, and_false, and_self,
          ite_false, ite_true, slotStr_g3B, List.length_singleton]
      omega

private theorem greedyApprox_gMidOdd_le {m k i j : ℕ} (hm : 3 ≤ m)
    (hk : k < (greedyApproxFact m).size) (hcl : classifyGreedy m k = .gMidOdd i j)
    (l r : ℕ) (hlr : l ≤ r) (hrk : r < k)
    (hpre : (greedyApproxFact m).concatRange l r <+:
      (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL k)) :
    ((greedyApproxFact m).concatRange l r).length ≤ (greedyApproxFact m).factorLen k := by
  have hsz : (greedyApproxFact m).size = gTotalLen m := greedyApproxFact_size_eq hm
  have hk_tot : k < gTotalLen m := hsz ▸ hk
  have hfl_slot : ∀ t < gTotalLen m,
      (greedyApproxFact m).factorLen t = (slotStr m (classifyGreedy m t)).length := fun t ht ↦ by
    rw [LZSEFactorization.factorLen_eq_length_factorStr, greedyApproxFact_factorStr hm t (by omega)]
  have hsp := classifyGreedy_spec hm hk_tot
  rw [hcl] at hsp
  rcases hsp with ⟨hi1, him, hj2, hjm, hi3j, hk_eq⟩
  by_contra hgt; push Not at hgt
  rw [hfl_slot k hk_tot, hcl, slotStr_gMidOdd] at hgt
  simp only [List.length_append, List.length_singleton, List.length_replicate,
    length_approxAi] at hgt
  have hdrop : ∃ rest, (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL k) =
      List.replicate 1 true ++ approxAi m i ++ List.replicate (2 ^ (j + 1) + 1) true ++ rest := by
    by_cases hlast : i ≥ 2 ∧ j = m - 1
    · rw [expand_drop_posL_cons _ hk,
        expand_drop_posL_cons _ (by
          rw [hsz, hk_eq, show gGrpBase m i + (2 * j - 3) + 1 = gGrpBase m i + (2 * m - 4) by
            omega]
          exact gGrpBase_lt_gTotalLen hm hi1 him (by split_ifs <;> omega)),
        greedyApproxFact_factorStr hm k hk, hcl,
        show k + 1 = gGrpBase m i + (2 * m - 4) by omega,
        greedyApproxFact_factorStr_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega),
        classifyGreedy_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega)]
      simp only [show ¬ 2 * m - 4 = 0 by omega, show ¬ i = 1 by omega, hlast.1,
        false_and, true_and, ite_false, ite_true, slotStr_gMidOdd, slotStr_gEnd]
      refine ⟨(greedyApproxFact m).expand.drop
        ((greedyApproxFact m).posL (gGrpBase m i + (2 * m - 4) + 1)), ?_⟩
      simp only [List.replicate_one, List.append_assoc]; congr 2
      rw [← List.append_assoc, ← List.replicate_add]; congr 2
      rw [hlast.2, Nat.pow_succ, Nat.mul_two]; omega
    · have hfk1 : (greedyApproxFact m).factorStr (k + 1) = List.replicate (2 ^ j) true := by
        rw [show k + 1 = gGrpBase m i + (2 * j - 2) by omega,
          greedyApproxFact_factorStr_group hm hi1 him (by split_ifs <;> omega),
          classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
        simp only [show ¬ 2 * j - 2 = 0 by omega,
          show ¬ (i = 1 ∧ 2 * j - 2 = 2 * m - 3) by omega,
          show ¬ (i ≥ 2 ∧ 2 * j - 2 = 2 * m - 4) by omega,
          show ¬ (i ≥ 3 ∧ 2 * j - 2 = 1) by omega,
          show ¬ (i ≥ 3 ∧ 2 * j - 2 = 2) by omega,
          show ¬ (2 * j - 2) % 2 = 1 by omega, ite_false, slotStr_gMidEven]
        congr 2; omega
      have hfk2 : ∃ s2, (greedyApproxFact m).factorStr (k + 2) = true :: s2 := by
        rw [show k + 2 = gGrpBase m i + (2 * j - 1) by omega,
          greedyApproxFact_factorStr_group hm hi1 him (by split_ifs <;> omega),
          classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
        by_cases he : i = 1 ∧ j = m - 1
        · rcases he with ⟨rfl, rfl⟩
          simp only [show 2 * (m - 1) - 1 = 2 * m - 3 by omega,
            show ¬ 2 * m - 3 = 0 by omega, and_self, ite_false, ite_true, slotStr_g1End]
          exact ⟨[], rfl⟩
        · simp only [show ¬ 2 * j - 1 = 0 by omega,
            show ¬ (i = 1 ∧ 2 * j - 1 = 2 * m - 3) by omega,
            show ¬ (i ≥ 2 ∧ 2 * j - 1 = 2 * m - 4) by omega,
            show ¬ (i ≥ 3 ∧ 2 * j - 1 = 1) by omega,
            show ¬ (i ≥ 3 ∧ 2 * j - 1 = 2) by omega,
            show (2 * j - 1) % 2 = 1 by omega, ite_false, ite_true, slotStr_gMidOdd]
          exact ⟨_, rfl⟩
      rcases hfk2 with ⟨s2, hs2⟩
      rw [expand_drop_posL_cons _ hk,
        expand_drop_posL_cons _ (by
          rw [hsz, hk_eq, show gGrpBase m i + (2 * j - 3) + 1 = gGrpBase m i + (2 * j - 2) by
            omega]
          exact gGrpBase_lt_gTotalLen hm hi1 him (by split_ifs <;> omega)),
        expand_drop_posL_cons _ (by
          rw [hsz, hk_eq, show gGrpBase m i + (2 * j - 3) + 1 + 1 = gGrpBase m i + (2 * j - 1) by
            omega]
          exact gGrpBase_lt_gTotalLen hm hi1 him (by split_ifs <;> omega)),
        greedyApproxFact_factorStr hm k hk, hcl, slotStr_gMidOdd, hfk1, hs2]
      refine ⟨s2 ++ (greedyApproxFact m).expand.drop
        ((greedyApproxFact m).posL (k + 1 + 1 + 1)), ?_⟩
      simp only [List.replicate_one, List.append_assoc, List.cons_append]
      congr 1; congr 1
      rw [show true :: (s2 ++ _) = List.replicate 1 true ++ (s2 ++ _) from rfl]
      have hsum : List.replicate (2 ^ j) true ++ List.replicate (2 ^ j) true ++
          List.replicate 1 true = List.replicate (2 ^ (j + 1) + 1) true := by
        rw [← List.replicate_add, ← List.replicate_add]
        congr 1; rw [Nat.pow_succ, Nat.mul_two]
      rw [← hsum]; simp only [List.append_assoc]
  rcases hdrop with ⟨rest, hdrop⟩
  rw [hdrop] at hpre
  have hpre' : (greedyApproxFact m).concatRange l r <+:
      List.replicate 1 true ++ approxAi m i ++
        true :: (List.replicate (2 ^ (j + 1)) true ++ rest) := by
    simpa only [List.replicate_succ, List.append_assoc, List.cons_append] using hpre
  have hgt1 : 1 < ((greedyApproxFact m).concatRange l r).length := by
    have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega); omega
  rcases prefix_true_pow_Ai_slot hm hk hlr hrk le_rfl hi1 him hpre' hgt1 with
    ⟨t, hlt, htr, ⟨hclt, hlt', hlen1, _⟩ | ⟨j', hclt, _, hpref⟩⟩
  · -- `t` is `gStart i` (`e = 2`) or `g3A8 i` (`e = 3`), with `|concatRange l (t-1)| = 1`!
    have hspt := classifyGreedy_spec hm (k := t) (by omega)
    have hcase_e : ∃ e : ℕ, e ≤ j ∧ (greedyApproxFact m).factorStr t =
        approxAi m i ++ List.replicate (2 ^ e) true ∧
        (e = j → t + 1 = k) ∧
        (e < j → (∃ s1, (greedyApproxFact m).factorStr (t + 1) = true :: false :: s1) ∨
          ((greedyApproxFact m).factorStr (t + 1) = [true] ∧
            ∃ s2, (greedyApproxFact m).factorStr (t + 2) = false :: s2)) := by
      rcases hclt with hclt | hclt
      · rw [hclt] at hspt
        refine ⟨2, hj2, by rw [greedyApproxFact_factorStr hm t (by omega), hclt]; rfl,
          fun hj2' ↦ by omega, fun hlt2 ↦ ?_⟩
        by_cases hi3 : i ≥ 3
        · right
          refine ⟨?_, ?_⟩
          · rw [show t + 1 = gGrpBase m i + 1 by omega,
              greedyApproxFact_factorStr_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega),
              classifyGreedy_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega)]
            simp only [show ¬ (1 : ℕ) = 0 by omega, show ¬ i = 1 by omega,
              show ¬ (1 : ℕ) = 2 * m - 4 by omega, hi3, false_and, and_false, and_self,
              ite_false, ite_true, slotStr_g3B]
          · rw [show t + 2 = gGrpBase m i + 2 by omega,
              greedyApproxFact_factorStr_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega),
              classifyGreedy_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega)]
            simp only [show ¬ (2 : ℕ) = 0 by omega, show ¬ i = 1 by omega,
              show ¬ (2 : ℕ) = 2 * m - 4 by omega, hi3, show ¬ (2 : ℕ) = 1 by omega,
              false_and, and_false, and_self, ite_false, ite_true, slotStr_g3A8,
              approxAi_cons hi1 him]
            exact ⟨_, rfl⟩
        · left
          rw [show t + 1 = gGrpBase m i + 1 by omega,
            greedyApproxFact_factorStr_group hm hi1 him (by split_ifs <;> omega),
            classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
          simp only [show ¬ (1 : ℕ) = 0 by omega, show ¬ (i = 1 ∧ 1 = 2 * m - 3) by omega,
            show ¬ (i ≥ 2 ∧ 1 = 2 * m - 4) by omega, hi3, false_and,
            show (1 : ℕ) % 2 = 1 by omega,
            ite_false, ite_true, slotStr_gMidOdd, approxAi_cons hi1 him]
          exact ⟨_, rfl⟩
      · rw [hclt] at hspt
        refine ⟨3, hi3j hspt.1, by rw [greedyApproxFact_factorStr hm t (by omega), hclt]; rfl,
          fun hj3' ↦ by omega, fun hlt3 ↦ Or.inl ?_⟩
        rw [show t + 1 = gGrpBase m i + 3 by omega,
          greedyApproxFact_factorStr_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega),
          classifyGreedy_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega)]
        simp only [show ¬ (3 : ℕ) = 0 by omega, show ¬ i = 1 by omega,
          show ¬ (3 : ℕ) = 2 * m - 4 by omega, show ¬ (3 : ℕ) = 1 by omega,
          show ¬ (3 : ℕ) = 2 by omega, false_and, and_false, show (3 : ℕ) % 2 = 1 by omega,
          ite_false, ite_true, slotStr_gMidOdd, approxAi_cons hi1 him]
        exact ⟨_, rfl⟩
    rcases hcase_e with ⟨e, hej, ht_str, hteq_k, htlt_k⟩
    by_cases hej' : e = j
    · have hrt : r = t := by have := hteq_k hej'; omega
      rw [hrt, concatRange_split _ (l := l) (mid := t - 1) (r := t) (by omega) (by omega),
        show t - 1 + 1 = t by omega, LZSEFactorization.concatRange_self,
        List.length_append, hlen1, ht_str, hej'] at hgt
      simp at hgt; omega
    · have he_pow : 2 ^ e + 1 ≤ 2 ^ j := by
        have : 2 ^ (e + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ] at this; have := Nat.one_le_pow e 2 (by omega); omega
      have h2j : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      by_cases hrt : r = t
      · rw [hrt, concatRange_split _ (l := l) (mid := t - 1) (r := t) (by omega) (by omega),
          show t - 1 + 1 = t by omega, LZSEFactorization.concatRange_self,
          List.length_append, hlen1, ht_str] at hgt
        simp at hgt; omega
      · set idx := 1 + approxAiLen m i + 2 ^ e + 1
        have hR : (List.replicate 1 true ++ approxAi m i ++
            List.replicate (2 ^ (j + 1) + 1) true ++ rest)[idx]'(by
              simp only [List.length_append, List.length_replicate, length_approxAi, idx]; omega) =
            true := by
          rw [List.getElem_append_left (by
              simp only [List.length_append, List.length_replicate, length_approxAi, idx]; omega),
            List.getElem_append_right (by
              have := Nat.one_le_pow e 2 (by omega)
              simp only [List.length_append, List.length_replicate, length_approxAi, idx]; omega)]
          simp
        rcases htlt_k (by omega) with ⟨s1, ht1_eq⟩ | ⟨ht1_eq, s2, ht2_eq⟩
        · have hsp_cr : (greedyApproxFact m).concatRange l r =
              (greedyApproxFact m).concatRange l (t - 1) ++
              (greedyApproxFact m).factorStr t ++ (greedyApproxFact m).factorStr (t + 1) ++
              if t + 1 = r then [] else (greedyApproxFact m).concatRange (t + 2) r := by
            rw [concatRange_split _ (l := l) (mid := t - 1) (r := r) (by omega) (by omega),
              show t - 1 + 1 = t by omega, concatRange_cons _ (l := t) (by omega)]
            by_cases hr1 : t + 1 = r
            · simp only [hr1, ite_true, LZSEFactorization.concatRange_self, List.append_nil,
                List.append_assoc]
            · simp only [hr1, ite_false]
              rw [concatRange_cons _ (l := t + 1) (by omega)]; simp only [List.append_assoc]
          have hL : ((greedyApproxFact m).concatRange l r)[idx]'(by
              rw [hsp_cr, ht_str, ht1_eq]; simp [hlen1, idx]; omega) = false := by
            have hL' : ((greedyApproxFact m).concatRange l (t - 1) ++
                (approxAi m i ++ List.replicate (2 ^ e) true) ++ (true :: false :: s1) ++
                if t + 1 = r then [] else (greedyApproxFact m).concatRange (t + 2) r)[idx]'(by
                  simp [hlen1, idx]; omega) = false := by
              have hp : ((greedyApproxFact m).concatRange l (t - 1) ++
                  (approxAi m i ++ List.replicate (2 ^ e) true)).length =
                  1 + approxAiLen m i + 2 ^ e := by simp [hlen1]; omega
              rw [List.getElem_append_left (by rw [List.length_append, hp]; simp [idx]),
                List.getElem_append_right (by omega)]
              have hsub : idx - ((greedyApproxFact m).concatRange l (t - 1) ++
                  (approxAi m i ++ List.replicate (2 ^ e) true)).length = 1 := by omega
              simp only [hsub]; rfl
            simpa only [← ht1_eq, ← ht_str, ← hsp_cr] using hL'
          exact not_prefix_of_getElem_ne hpre _ _ (by rw [hL, hR]; decide)
        · by_cases hrt1 : r = t + 1
          · rw [hrt1, concatRange_split _ (l := l) (mid := t - 1) (r := t + 1) (by omega)
                (by omega),
              show t - 1 + 1 = t by omega, concatRange_cons _ (l := t) (by omega),
              LZSEFactorization.concatRange_self, List.length_append, List.length_append,
              hlen1, ht_str, ht1_eq] at hgt
            simp at hgt; omega
          · have hsp_cr : (greedyApproxFact m).concatRange l r =
                (greedyApproxFact m).concatRange l (t - 1) ++
                (greedyApproxFact m).factorStr t ++ (greedyApproxFact m).factorStr (t + 1) ++
                (greedyApproxFact m).factorStr (t + 2) ++
                if t + 2 = r then [] else (greedyApproxFact m).concatRange (t + 3) r := by
              rw [concatRange_split _ (l := l) (mid := t - 1) (r := r) (by omega) (by omega),
                show t - 1 + 1 = t by omega, concatRange_cons _ (l := t) (by omega),
                concatRange_cons _ (l := t + 1) (by omega)]
              by_cases hr2 : t + 2 = r
              · simp only [hr2, ite_true, LZSEFactorization.concatRange_self, List.append_nil,
                  List.append_assoc]
              · simp only [hr2, ite_false]
                rw [concatRange_cons _ (l := t + 2) (by omega)]; simp only [List.append_assoc]
            have hL : ((greedyApproxFact m).concatRange l r)[idx]'(by
                rw [hsp_cr, ht_str, ht1_eq, ht2_eq]; simp [hlen1, idx]; omega) =
                false := by
              have hL' : ((greedyApproxFact m).concatRange l (t - 1) ++
                  (approxAi m i ++ List.replicate (2 ^ e) true) ++ [true] ++ (false :: s2) ++
                  if t + 2 = r then [] else (greedyApproxFact m).concatRange (t + 3) r)[idx]'(by
                    simp [hlen1, idx]; omega) = false := by
                have hp : ((greedyApproxFact m).concatRange l (t - 1) ++
                    (approxAi m i ++ List.replicate (2 ^ e) true) ++ [true]).length = idx := by
                  simp [hlen1, idx]; omega
                rw [List.getElem_append_left (by rw [List.length_append, hp]; simp),
                  List.getElem_append_right (by omega)]
                have hsub : idx - ((greedyApproxFact m).concatRange l (t - 1) ++
                    (approxAi m i ++ List.replicate (2 ^ e) true) ++ [true]).length = 0 := by omega
                simp only [hsub]; rfl
              simpa only [← ht2_eq, ← ht1_eq, ← ht_str, ← hsp_cr] using hL'
            exact not_prefix_of_getElem_ne hpre _ _ (by rw [hL, hR]; decide)
  · -- `t` is `gMidOdd i j'`, `l = t`!
    have hl_eq : l = t := by
      by_contra hne
      rcases hpref (by omega) with ⟨h0, _⟩
      rw [(greedyApproxFact m).length_concatRange (by omega)] at h0
      have := Finset.single_le_sum (f := (greedyApproxFact m).factorLen)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, (by omega : l ≤ t - 1)⟩)
      have := (greedyApproxFact m).factorLen_pos (i := l) (by omega)
      omega
    subst hl_eq
    have hspt := classifyGreedy_spec hm (k := l) (by omega)
    rw [hclt] at hspt
    have hl_str : (greedyApproxFact m).factorStr l =
        [true] ++ approxAi m i ++ List.replicate (2 ^ j') true := by
      rw [greedyApproxFact_factorStr hm l (by omega), hclt]; rfl
    have hl1_str : (greedyApproxFact m).factorStr (l + 1) = List.replicate (2 ^ j') true := by
      rw [show l + 1 = gGrpBase m i + (2 * j' - 2) by omega,
        greedyApproxFact_factorStr_group hm hi1 him (by split_ifs <;> omega),
        classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
      simp only [show ¬ 2 * j' - 2 = 0 by omega,
        show ¬ (i = 1 ∧ 2 * j' - 2 = 2 * m - 3) by omega,
        show ¬ (i ≥ 2 ∧ 2 * j' - 2 = 2 * m - 4) by omega,
        show ¬ (i ≥ 3 ∧ 2 * j' - 2 = 1) by omega,
        show ¬ (i ≥ 3 ∧ 2 * j' - 2 = 2) by omega,
        show ¬ (2 * j' - 2) % 2 = 1 by omega, ite_false, slotStr_gMidEven]
      congr 2; omega
    by_cases hrl1 : r ≤ l + 1
    · have hle : ((greedyApproxFact m).concatRange l r).length ≤
          (greedyApproxFact m).factorLen l + (greedyApproxFact m).factorLen (l + 1) := by
        rw [(greedyApproxFact m).length_concatRange hlr]
        have hsub : Finset.Icc l r ⊆ ({l, l + 1} : Finset ℕ) := by
          intro x hx; simp only [Finset.mem_Icc] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        exact le_trans (Finset.sum_le_sum_of_subset hsub) (by rw [Finset.sum_pair (by omega)])
      have hfl1 : (greedyApproxFact m).factorLen l = 1 + approxAiLen m i + 2 ^ j' := by
        simp [LZSEFactorization.factorLen_eq_length_factorStr, hl_str]; omega
      have hfl2 : (greedyApproxFact m).factorLen (l + 1) = 2 ^ j' := by
        simp [LZSEFactorization.factorLen_eq_length_factorStr, hl1_str]
      have hpow : 2 ^ j' + 2 ^ j' ≤ 2 ^ j := by
        rw [← Nat.mul_two, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · -- `r ≥ l + 2`, so `l + 2 < k`, meaning `j' + 1 < j` and `l + 2` is `gMidOdd i (j' + 1)`!
      have hl2_str : ∃ s2, (greedyApproxFact m).factorStr (l + 2) = true :: false :: s2 := by
        rw [show l + 2 = gGrpBase m i + (2 * j' - 1) by omega,
          greedyApproxFact_factorStr_group hm hi1 him (by split_ifs <;> omega),
          classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
        simp only [show ¬ 2 * j' - 1 = 0 by omega,
          show ¬ (i = 1 ∧ 2 * j' - 1 = 2 * m - 3) by omega,
          show ¬ (i ≥ 2 ∧ 2 * j' - 1 = 2 * m - 4) by omega,
          show ¬ (i ≥ 3 ∧ 2 * j' - 1 = 1) by omega,
          show ¬ (i ≥ 3 ∧ 2 * j' - 1 = 2) by omega,
          show (2 * j' - 1) % 2 = 1 by omega, ite_false, ite_true, slotStr_gMidOdd,
          approxAi_cons hi1 him]
        exact ⟨_, rfl⟩
      rcases hl2_str with ⟨s2, hs2⟩
      have hsp_cr : (greedyApproxFact m).concatRange l r =
          (greedyApproxFact m).factorStr l ++ (greedyApproxFact m).factorStr (l + 1) ++
          (greedyApproxFact m).factorStr (l + 2) ++
          if l + 2 = r then [] else (greedyApproxFact m).concatRange (l + 3) r := by
        rw [concatRange_cons _ (l := l) (by omega), concatRange_cons _ (l := l + 1) (by omega)]
        by_cases hr2 : l + 2 = r
        · simp only [hr2, ite_true, LZSEFactorization.concatRange_self, List.append_nil,
            List.append_assoc]
        · simp only [hr2, ite_false]
          rw [concatRange_cons _ (l := l + 2) (by omega)]; simp only [List.append_assoc]
      set idx := 1 + approxAiLen m i + 2 ^ j' + 2 ^ j' + 1
      have hpow : 2 ^ j' + 2 ^ j' + 1 ≤ 2 ^ j := by
        have : 2 ^ (j' + 1) < 2 ^ j := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [Nat.pow_succ, Nat.mul_two] at this; omega
      have h2j : 2 ^ j < 2 ^ (j + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      have hL : ((greedyApproxFact m).concatRange l r)[idx]'(by
          rw [hsp_cr, hl_str, hl1_str, hs2]; simp [idx]; omega) = false := by
        have hcr_eq : (greedyApproxFact m).concatRange l r =
            ([true] ++ approxAi m i ++ List.replicate (2 ^ j') true) ++
            List.replicate (2 ^ j') true ++ (true :: false :: s2) ++
            if l + 2 = r then [] else (greedyApproxFact m).concatRange (l + 3) r := by
          rw [hsp_cr, hl_str, hl1_str, hs2]
        have hL' : (([true] ++ approxAi m i ++ List.replicate (2 ^ j') true) ++
            List.replicate (2 ^ j') true ++ (true :: false :: s2) ++
            if l + 2 = r then [] else (greedyApproxFact m).concatRange (l + 3) r)[idx]'(by
              simp [idx]; omega) = false := by
          have hp : (([true] ++ approxAi m i ++ List.replicate (2 ^ j') true) ++
              List.replicate (2 ^ j') true).length = 1 + approxAiLen m i + 2 ^ j' + 2 ^ j' := by
            simp; omega
          rw [List.getElem_append_left (by rw [List.length_append, hp]; simp [idx]),
            List.getElem_append_right (by omega)]
          have hsub : idx - (([true] ++ approxAi m i ++ List.replicate (2 ^ j') true) ++
              List.replicate (2 ^ j') true).length = 1 := by omega
          simp only [hsub]; rfl
        simpa only [← hcr_eq] using hL'
      have hR : (List.replicate 1 true ++ approxAi m i ++
          List.replicate (2 ^ (j + 1) + 1) true ++ rest)[idx]'(by
            simp only [List.length_append, List.length_replicate, length_approxAi, idx]; omega) =
          true := by
        rw [List.getElem_append_left (by
            simp only [List.length_append, List.length_replicate, length_approxAi, idx]; omega),
          List.getElem_append_right (by
            have := Nat.one_le_pow j' 2 (by omega)
            simp only [List.length_append, List.length_replicate, length_approxAi, idx]; omega)]
        simp
      exact not_prefix_of_getElem_ne hpre _ _ (by rw [hL, hR]; decide)

private theorem greedyApprox_gMidEven_le {m k i j : ℕ} (hm : 3 ≤ m)
    (hk : k < (greedyApproxFact m).size) (hcl : classifyGreedy m k = .gMidEven i j)
    (l r : ℕ) (hlr : l ≤ r) (hrk : r < k)
    (hpre : (greedyApproxFact m).concatRange l r <+:
      (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL k)) :
    ((greedyApproxFact m).concatRange l r).length ≤ (greedyApproxFact m).factorLen k := by
  have hsz : (greedyApproxFact m).size = gTotalLen m := greedyApproxFact_size_eq hm
  have hk_tot : k < gTotalLen m := hsz ▸ hk
  have hfl_slot : ∀ t < gTotalLen m,
      (greedyApproxFact m).factorLen t = (slotStr m (classifyGreedy m t)).length := fun t ht ↦ by
    rw [LZSEFactorization.factorLen_eq_length_factorStr, greedyApproxFact_factorStr hm t (by omega)]
  have hslot_ge : ∀ {t c : ℕ}, t < gTotalLen m →
      (classifyGreedy m t = .gStart c ∨ classifyGreedy m t = .g3A8 c ∨
        ∃ j', classifyGreedy m t = .gMidOdd c j') → gGrpBase m c ≤ t := by
    intro t c ht hcl'
    have hspt := classifyGreedy_spec hm ht
    rcases hcl' with h | h | ⟨j', h⟩ <;> rw [h] at hspt <;> omega
  have hsp := classifyGreedy_spec hm hk_tot
  rw [hcl] at hsp
  rcases hsp with ⟨hi1, him, hj2, hjm, hi2j, hi3j, hk_eq⟩
  by_contra hgt; push Not at hgt
  rw [hfl_slot k hk_tot, hcl, slotStr_gMidEven, List.length_replicate] at hgt
  -- Next `a`-run is `A_c` where `c = 2` if `i = 1 ∧ j = m - 1`, else `c = i`!
  set c := if i = 1 ∧ j = m - 1 then 2 else i
  have hc1 : 1 ≤ c := by dsimp only [c]; split_ifs <;> omega
  have hcm : c < m := by dsimp only [c]; split_ifs <;> omega
  have hdrop : ∃ rest, (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL k) =
      List.replicate (2 ^ j + 1) true ++ approxAi m c ++ true :: rest := by
    by_cases he : i = 1 ∧ j = m - 1
    · rcases he with ⟨rfl, rfl⟩
      have hc_eq : c = 2 := by simp [c]
      rw [expand_drop_posL_cons _ hk,
        expand_drop_posL_cons _ (by
          rw [hsz, show k + 1 = gGrpBase m 1 + (2 * m - 3) by omega]
          exact gGrpBase_lt_gTotalLen hm le_rfl (by omega) (by simp; omega)),
        expand_drop_posL_cons _ (by
          rw [hsz, show k + 1 + 1 = gGrpBase m 2 + 0 by
            have h1 := gGrpBase_one_add_end hm
            have h2 := gEnd1_add_one_eq_gGrpBase_two m
            omega]
          exact gGrpBase_lt_gTotalLen hm (by omega) (by omega) (by simp; omega)),
        greedyApproxFact_factorStr hm k hk, hcl,
        show k + 1 = gGrpBase m 1 + (2 * m - 3) by omega,
        show gGrpBase m 1 + (2 * m - 3) + 1 = gGrpBase m 2 + 0 by
          rw [gGrpBase_one_add_end hm, gEnd1_add_one_eq_gGrpBase_two m, Nat.add_zero],
        greedyApproxFact_factorStr_group hm le_rfl (by omega) (by simp; omega),
        greedyApproxFact_factorStr_group hm (by omega) (by omega) (by simp; omega),
        classifyGreedy_group hm le_rfl (by omega) (by simp; omega),
        classifyGreedy_group hm (by omega) (by omega) (by simp; omega)]
      simp only [show ¬ 2 * m - 3 = 0 by omega, true_and, ite_false, ite_true,
        slotStr_gMidEven, slotStr_g1End, slotStr_gStart, hc_eq]
      refine ⟨List.replicate 3 true ++
        (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (gGrpBase m 2 + 0 + 1)), ?_⟩
      simp only [List.append_assoc]
      rw [show [true] = List.replicate 1 true from rfl, ← List.append_assoc,
        ← List.replicate_add]; rfl
    · have hc_eq : c = i := by simp [c, he]
      rw [expand_drop_posL_cons _ hk,
        expand_drop_posL_cons _ (by
          rw [hsz, hk_eq, show gGrpBase m i + (2 * j - 2) + 1 = gGrpBase m i + (2 * j - 1) by
            omega]
          exact gGrpBase_lt_gTotalLen hm hi1 him (by split_ifs <;> omega)),
        greedyApproxFact_factorStr hm k hk, hcl,
        show k + 1 = gGrpBase m i + (2 * j - 1) by omega,
        greedyApproxFact_factorStr_group hm hi1 him (by split_ifs <;> omega),
        classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
      simp only [show ¬ 2 * j - 1 = 0 by omega,
        show ¬ (i = 1 ∧ 2 * j - 1 = 2 * m - 3) by omega,
        show ¬ (i ≥ 2 ∧ 2 * j - 1 = 2 * m - 4) by omega,
        show ¬ (i ≥ 3 ∧ 2 * j - 1 = 1) by omega, show ¬ (i ≥ 3 ∧ 2 * j - 1 = 2) by omega,
        show (2 * j - 1) % 2 = 1 by omega, ite_false, ite_true, slotStr_gMidEven, slotStr_gMidOdd,
        hc_eq]
      have hrep : List.replicate (2 ^ ((2 * j - 1) / 2 + 2)) true =
          true :: List.replicate (2 ^ ((2 * j - 1) / 2 + 2) - 1) true := by
        have := Nat.one_le_pow ((2 * j - 1) / 2 + 2) 2 (by omega)
        conv_lhs =>
          rw [show 2 ^ ((2 * j - 1) / 2 + 2) = (2 ^ ((2 * j - 1) / 2 + 2) - 1) + 1 by omega,
            List.replicate_succ]
      rw [hrep]
      refine ⟨List.replicate (2 ^ ((2 * j - 1) / 2 + 2) - 1) true ++
        (greedyApproxFact m).expand.drop
          ((greedyApproxFact m).posL (gGrpBase m i + (2 * j - 1) + 1)), ?_⟩
      simp only [List.append_assoc]
      rw [show [true] = List.replicate 1 true from rfl, ← List.append_assoc,
        ← List.replicate_add]
      simp only [List.cons_append]
  rcases hdrop with ⟨rest, hdrop⟩
  rw [hdrop] at hpre
  have hguard : j = m - 1 → k ≤ gEnd1 m := fun hjm1 ↦ by
    have hi1' : i = 1 := by by_contra hne; have := hi2j (by omega); omega
    have h1 := gGrpBase_one_add_end hm
    rw [hk_eq, hi1']; omega
  by_cases hgt1 : 2 ^ j + 1 < ((greedyApproxFact m).concatRange l r).length
  · rcases prefix_true_pow_Ai_slot hm hk hlr hrk (Nat.succ_pos _) hc1 hcm hpre hgt1 with
      ⟨t, hlt, htr, ⟨hclt, hlt', hlen, hallT⟩ | ⟨j', hclt, hl_eq, hpref⟩⟩
    · by_cases he : i = 1 ∧ j = m - 1
      · have hc_eq : c = 2 := by simp [c, he]
        rw [hc_eq] at hclt
        have hge := hslot_ge (by omega) (hclt.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
        have h1 := gGrpBase_one_add_end hm
        have h2 := gEnd1_add_one_eq_gGrpBase_two m
        rw [hk_eq, he.1] at hrk; omega
      · have hjm1 : j < m - 1 := by
          by_cases hi1' : i = 1
          · omega
          · have := hi2j (by omega); omega
        exact no_all_true_concat_len_pow_add_one (k := t) (j := j) hm (by omega) hj2 hjm
          (by omega) (by omega) (fun h ↦ by omega) hallT hlen
    · by_cases he : i = 1 ∧ j = m - 1
      · have hc_eq : c = 2 := by simp [c, he]
        rw [hc_eq] at hclt
        have hge := hslot_ge (by omega) (Or.inr (Or.inr ⟨j', hclt⟩))
        have h1 := gGrpBase_one_add_end hm
        have h2 := gEnd1_add_one_eq_gGrpBase_two m
        rw [hk_eq, he.1] at hrk; omega
      · have hc_eq : c = i := by simp [c, he]
        rw [hc_eq] at hclt
        have h4 : 4 ≤ 2 ^ j :=
          le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hj2)
        have hlt' : l < t := by by_contra h; have := hl_eq (by omega); omega
        rcases hpref hlt' with ⟨hlen, hallT⟩
        have hspt := classifyGreedy_spec hm (k := t) (by omega)
        rw [hclt] at hspt
        -- `t - 1` is either `gStart`/`g3A8` (`false`) or `gMidEven` preceded by `gMidOdd`.
        by_cases hbase : (i ≤ 2 ∧ j' = 2) ∨ (i ≥ 3 ∧ j' = 3)
        · have hF1 : false ∈ (greedyApproxFact m).factorStr (t - 1) := by
            rcases hbase with ⟨hi2, rfl⟩ | ⟨hi3, rfl⟩
            · rw [show t - 1 = gGrpBase m i + 0 by omega,
                greedyApproxFact_factorStr_group hm hi1 him (by split_ifs <;> omega),
                classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
              simp only [ite_true, slotStr_gStart]; exact false_mem_approxAi_append hi1 him _
            · rw [show t - 1 = gGrpBase m i + 2 by omega,
                greedyApproxFact_factorStr_group hm hi1 him
                  (by simp [show ¬ i = 1 by omega]; omega),
                classifyGreedy_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega)]
              simp only [show ¬ (2 : ℕ) = 0 by omega, show ¬ i = 1 by omega,
                show ¬ (2 : ℕ) = 2 * m - 4 by omega, hi3, show ¬ (2 : ℕ) = 1 by omega,
                false_and, and_false, and_self, ite_false, ite_true, slotStr_g3A8]
              exact false_mem_approxAi_append hi1 him _
          exact Bool.false_ne_true (hallT (t - 1) (by omega) le_rfl false hF1)
        · have hl_eq' : l = t - 1 := by
            by_contra hne
            have hF2 : false ∈ (greedyApproxFact m).factorStr (t - 2) := by
              rw [show t - 2 = gGrpBase m i + (2 * j' - 5) by omega,
                greedyApproxFact_factorStr_group hm hi1 him (by split_ifs <;> omega),
                classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
              simp only [show ¬ 2 * j' - 5 = 0 by omega,
                show ¬ (i = 1 ∧ 2 * j' - 5 = 2 * m - 3) by omega,
                show ¬ (i ≥ 2 ∧ 2 * j' - 5 = 2 * m - 4) by omega,
                show ¬ (i ≥ 3 ∧ 2 * j' - 5 = 1) by omega,
                show ¬ (i ≥ 3 ∧ 2 * j' - 5 = 2) by omega,
                show (2 * j' - 5) % 2 = 1 by omega, ite_false, ite_true, slotStr_gMidOdd,
                List.append_assoc]
              exact List.mem_append_right _ (false_mem_approxAi_append hi1 him _)
            exact Bool.false_ne_true (hallT (t - 2) (by omega) (by omega) false hF2)
          rw [hl_eq', LZSEFactorization.concatRange_self,
            show t - 1 = gGrpBase m i + (2 * j' - 4) by omega,
            greedyApproxFact_factorStr_group hm hi1 him (by split_ifs <;> omega),
            classifyGreedy_group hm hi1 him (by split_ifs <;> omega)] at hlen
          simp only [show ¬ 2 * j' - 4 = 0 by omega,
            show ¬ (i = 1 ∧ 2 * j' - 4 = 2 * m - 3) by omega,
            show ¬ (i ≥ 2 ∧ 2 * j' - 4 = 2 * m - 4) by omega,
            show ¬ (i ≥ 3 ∧ 2 * j' - 4 = 1) by omega,
            show ¬ (i ≥ 3 ∧ 2 * j' - 4 = 2) by omega,
            show ¬ (2 * j' - 4) % 2 = 1 by omega, ite_false, slotStr_gMidEven,
            List.length_replicate] at hlen
          have hlt_pow : 2 ^ ((2 * j' - 4) / 2 + 1) < 2 ^ j :=
            Nat.pow_lt_pow_right (by omega) (by omega)
          omega
  · have hlen_eq : ((greedyApproxFact m).concatRange l r).length = 2 ^ j + 1 := by omega
    have hallT : ∀ t, l ≤ t → t ≤ r →
        ∀ b ∈ (greedyApproxFact m).factorStr t, b = true := by
      intro t ht1 ht2 b hb
      have hmem := (mem_concatRange_iff _ hlr b).mpr ⟨t, ht1, ht2, hb⟩
      rcases List.getElem_of_mem hmem with ⟨idx, hidx, rfl⟩
      rcases hpre with ⟨s', hs'⟩
      have h1 : ((greedyApproxFact m).concatRange l r)[idx]'hidx =
          (List.replicate (2 ^ j + 1) true ++ approxAi m c ++ true :: rest)[idx]'(by
            rw [← hs', List.length_append]; omega) := by
        simp only [← hs', List.getElem_append_left hidx]
      rw [h1, List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]; simp
    exact no_all_true_concat_len_pow_add_one hm hk hj2 hjm hlr hrk hguard hallT hlen_eq

/-- Every step of `greedyApproxFact m` (`m ≥ 3`) satisfies the greedy LZSE maximality
condition. -/
theorem isGreedyLZSE_greedyApproxFact {m : ℕ} (hm : 3 ≤ m) :
    IsGreedyLZSE (greedyApproxFact m) := by
  have hsz : (greedyApproxFact m).size = gTotalLen m := greedyApproxFact_size_eq hm
  have h2m4_lt : 2 * m + 4 < gTotalLen m := bEnd_lt_gTotalLen m
  have hfl_slot : ∀ t < gTotalLen m,
      (greedyApproxFact m).factorLen t = (slotStr m (classifyGreedy m t)).length := fun t ht ↦ by
    rw [LZSEFactorization.factorLen_eq_length_factorStr, greedyApproxFact_factorStr hm t (by omega)]
  have hposL_A : ∀ k, 1 ≤ k → k ≤ m + 2 → (greedyApproxFact m).posL k = 2 ^ (k - 1) := by
    intro k hk1 hk2
    have hcr := (greedyApproxFact m).concatRange_length_eq_posR_sub_posL (l := 0) (r := k - 1)
      (Nat.zero_le _)
    rw [LZSEFactorization.posL_zero, Nat.sub_zero, ← LZSEFactorization.posL_succ,
      show k - 1 + 1 = k by omega, (greedyApproxFact m).length_concatRange (Nat.zero_le _)] at hcr
    rw [← hcr]
    have h0 : (greedyApproxFact m).factorLen 0 = 1 := by
      rw [hfl_slot 0 (by omega)]; rfl
    by_cases hk1' : k = 1
    · subst hk1'; simp [h0]
    · have hIcc : Finset.Icc 0 (k - 1) = insert 0 (Finset.Icc 1 (k - 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), h0]
      have hcongr : ∑ t ∈ Finset.Icc 1 (k - 1), (greedyApproxFact m).factorLen t =
          ∑ t ∈ Finset.Icc 1 (k - 1), 2 ^ (t - 1) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        simp only [Finset.mem_Icc] at ht
        rw [hfl_slot t (by omega)]
        have hsp := classifyGreedy_spec hm (k := t) (by omega)
        have hge := classifyGreedy_ge_of_ge_bEnd hm (t := t) (by omega)
        cases hcl : classifyGreedy m t <;> rw [hcl] at hsp hge
        · omega
        · simp [hsp]
        · simp [hsp.1]
        all_goals omega
      rw [hcongr, sum_Icc_pow_two_sub 1 (k - 1) le_rfl (by omega)]
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
      simp only [Nat.sub_self, pow_zero]; omega
  have hl_ge_B : ∀ {k l r : ℕ} {s : List Bool}, k < (greedyApproxFact m).size →
      l ≤ r → r < k → (greedyApproxFact m).concatRange l r <+: true :: s → m + 2 ≤ l := by
    intro k l r s hk hlr hrk hpre
    by_contra hlt
    have h1 := (factorStr_isPrefix_concatRange _ hlr).trans hpre
    have hfl := greedyApproxFact_factorStr hm l (by omega)
    have hsp := classifyGreedy_spec hm (k := l) (by omega)
    have hF0 : ∃ s', (greedyApproxFact m).factorStr l = false :: s' := by
      have hge := classifyGreedy_ge_of_ge_bEnd hm (t := l) (by omega)
      cases hcl : classifyGreedy m l <;> rw [hcl] at hsp hge hfl
      · exact ⟨[], by rw [hfl, slotStr_a0]⟩
      · exact ⟨[], by rw [hfl, slotStr_a1]⟩
      · refine ⟨List.replicate (2 ^ (l - 1) - 1) false, ?_⟩
        rw [hfl, slotStr_aPow, hsp.1]
        have := Nat.one_le_pow (l - 1) 2 (by omega)
        conv_lhs => rw [show 2 ^ (l - 1) = (2 ^ (l - 1) - 1) + 1 by omega, List.replicate_succ]
      all_goals omega
    rcases hF0 with ⟨s', hs'⟩
    rw [hs'] at h1
    exact not_prefix_of_getElem_ne h1 (idx := 0) (by simp) (by simp) (by simp)
  intro k hk
  have hk_tot : k < gTotalLen m := hsz ▸ hk
  have hget : (greedyApproxFact m).factors[k]'hk = slotFactor m k (classifyGreedy m k) :=
    greedyApproxFact_getElem hm hk
  have hsp := classifyGreedy_spec hm hk_tot
  -- Helper: `gStart c` / `g3A8 c` / `gMidOdd c j'` cannot appear before `gGrpBase m c`!
  have hslot_ge : ∀ {t c : ℕ}, t < gTotalLen m →
      (classifyGreedy m t = .gStart c ∨ classifyGreedy m t = .g3A8 c ∨
        ∃ j', classifyGreedy m t = .gMidOdd c j') → gGrpBase m c ≤ t := by
    intro t c ht hcl
    have hspt := classifyGreedy_spec hm ht
    rcases hcl with h | h | ⟨j', h⟩ <;> rw [h] at hspt <;> omega
  -- Now dispatch ALL 14 slots of `classifyGreedy m k` cleanly!
  cases hcl : classifyGreedy m k <;> rw [hcl] at hsp hget
  · -- `a0` (`k = 0`)
    subst hsp; exact ⟨fun _ _ _ hrk _ ↦ by omega, fun _ _ _ _ _ hrk _ ↦ by omega⟩
  · -- `a1` (`k = 1`)
    subst hsp
    refine ⟨fun l r hlr hrk _ ↦ ?_, fun c hc ↦ by rw [hget] at hc; cases hc⟩
    have h1 := (greedyApproxFact m).concatRange_length_eq_posR_sub_posL hlr
    have h2 : (greedyApproxFact m).posR r ≤ (greedyApproxFact m).posL 1 := by
      rw [← LZSEFactorization.posL_succ]; exact (greedyApproxFact m).posL_mono (by omega)
    rw [hposL_A 1 le_rfl (by omega), hfl_slot 1 (by omega), hcl] at *
    simp at *; omega
  · -- `aPow` (`2 ≤ k ≤ m + 1`)
    refine ⟨fun l r hlr hrk _ ↦ ?_, fun c hc ↦ by rw [hget] at hc; cases hc⟩
    have h1 := (greedyApproxFact m).concatRange_length_eq_posR_sub_posL hlr
    have h2 : (greedyApproxFact m).posR r ≤ (greedyApproxFact m).posL k := by
      rw [← LZSEFactorization.posL_succ]; exact (greedyApproxFact m).posL_mono (by omega)
    rw [hposL_A k (by omega) (by omega), hfl_slot k hk_tot, hcl] at *
    simp [hsp.1] at *; omega
  · -- `b0` (`k = m + 2`)
    subst hsp
    have hdrop : (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (m + 2)) =
        true :: (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (m + 3)) := by
      rw [expand_drop_posL_cons _ hk, greedyApproxFact_factorStr hm (m + 2) hk, hcl]; rfl
    have hno : ∀ l r, l ≤ r → r < m + 2 →
        ¬ (greedyApproxFact m).concatRange l r <+:
            (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (m + 2)) := by
      intro l r hlr hrk hpre; rw [hdrop] at hpre; have := hl_ge_B hk hlr hrk hpre; omega
    exact ⟨fun l r hlr hrk hpre ↦ (hno l r hlr hrk hpre).elim, fun _ _ ↦ hno⟩
  · -- `b1` (`k = m + 3`)
    subst hsp
    refine ⟨fun l r hlr hrk hpre ↦ ?_, fun c hc ↦ by rw [hget] at hc; cases hc⟩
    have hdrop : (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (m + 3)) =
        true :: (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (m + 4)) := by
      rw [expand_drop_posL_cons _ hk, greedyApproxFact_factorStr hm (m + 3) hk, hcl]; rfl
    rw [hdrop] at hpre
    have hlge := hl_ge_B hk hlr hrk hpre
    have hlr_eq : l = m + 2 ∧ r = m + 2 := by omega
    rw [hlr_eq.1, hlr_eq.2, LZSEFactorization.concatRange_self,
      greedyApproxFact_factorStr hm (m + 2) (by omega), hfl_slot (m + 3) hk_tot, hcl,
      classifyGreedy_b0]
    simp
  · -- `bPow e` (`k = m + 3 + e`, `1 ≤ e ≤ m`)
    rename_i e
    refine ⟨fun l r hlr hrk hpre ↦ ?_, fun c hc ↦ by rw [hget] at hc; cases hc⟩
    have hdrop : ∃ s,
        (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL k) = true :: s := by
      rw [expand_drop_posL_cons _ hk, greedyApproxFact_factorStr hm k hk, hcl, slotStr_bPow]
      have : 1 ≤ 2 ^ e := Nat.one_le_pow _ 2 (by omega)
      rw [show 2 ^ e = (2 ^ e - 1) + 1 by omega, List.replicate_succ]; exact ⟨_, rfl⟩
    rcases hdrop with ⟨s, hs⟩; rw [hs] at hpre
    have hlge := hl_ge_B hk hlr hrk hpre
    rw [(greedyApproxFact m).length_concatRange hlr]
    have hsum_le := Finset.sum_le_sum_of_subset (f := (greedyApproxFact m).factorLen)
      (Finset.Icc_subset_Icc hlge (by omega : r ≤ k - 1))
    have hIcc : Finset.Icc (m + 2) (k - 1) = insert (m + 2) (Finset.Icc (m + 3) (k - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hsum_le
    have hm2_len : (greedyApproxFact m).factorLen (m + 2) = 1 := by
      rw [hfl_slot (m + 2) (by omega), classifyGreedy_b0]; rfl
    have hbi : ∑ t ∈ Finset.Icc (m + 3) (k - 1), (greedyApproxFact m).factorLen t =
        ∑ s ∈ Finset.range e, 2 ^ s := by
      refine Finset.sum_nbij (fun t ↦ t - (m + 3)) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
      · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        omega
      · intro s hs; simp only [Finset.mem_coe, Finset.mem_range] at hs
        exact ⟨m + 3 + s, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp; omega⟩
      · intro t ht; simp only [Finset.mem_Icc] at ht
        rw [hfl_slot t (by omega)]
        have hspt := classifyGreedy_spec hm (k := t) (by omega)
        have hget := classifyGreedy_ge_of_ge_bEnd hm (t := t) (by omega)
        cases hclt : classifyGreedy m t with
        | b1 => rw [hclt] at hspt; simp [hspt]
        | bPow e' => rw [hclt] at hspt; simp only [slotStr_bPow, List.length_replicate]
                     congr 1; omega
        | _ => rw [hclt] at hspt hget; omega
    rw [hm2_len, hbi, sum_pow_two_range] at hsum_le
    rw [hfl_slot k hk_tot, hcl]; simp only [slotStr_bPow, List.length_replicate]
    have : 1 ≤ 2 ^ e := Nat.one_le_pow _ 2 (by omega)
    omega
  · -- `bEnd` (`k = 2 * m + 4`): starts with `[true, false, ...]`, earlier factors are `a^x | b^y`.
    subst hsp
    refine ⟨fun l r hlr hrk hpre ↦ ?_, fun c hc ↦ by rw [hget] at hc; cases hc⟩
    have hdrop : ∃ s, (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (2 * m + 4)) =
        true :: false :: s := by
      rw [expand_drop_posL_cons _ hk,
        expand_drop_posL_cons _ (by
          rw [hsz, show 2 * m + 4 + 1 = gBase0 m by rfl]
          exact gBase0_lt_gTotalLen hm),
        greedyApproxFact_factorStr hm (2 * m + 4) hk, hcl,
        show 2 * m + 4 + 1 = gGrpBase m 1 + 0 by simp,
        greedyApproxFact_factorStr_group hm le_rfl (by omega) (by simp; omega),
        classifyGreedy_group hm le_rfl (by omega) (by simp; omega)]
      simp only [ite_true, slotStr_bEnd, slotStr_gStart,
        approxAi_cons (m := m) (i := 1) le_rfl (by omega)]
      exact ⟨_, rfl⟩
    rcases hdrop with ⟨s, hs⟩; rw [hs] at hpre
    have hlge := hl_ge_B hk hlr hrk hpre
    have hallT : ∀ c ∈ (greedyApproxFact m).concatRange l r, c = true := by
      intro c hc
      rcases (mem_concatRange_iff _ hlr c).mp hc with ⟨t, h1, h2, hct⟩
      have hft := greedyApproxFact_factorStr hm t (by omega)
      have hspt := classifyGreedy_spec hm (k := t) (by omega)
      have hget := classifyGreedy_ge_of_ge_bEnd hm (t := t) (by omega)
      cases hclt : classifyGreedy m t with
      | b0 => rw [hclt] at hft; rw [hft, slotStr_b0] at hct; simpa using hct
      | b1 => rw [hclt] at hft; rw [hft, slotStr_b1] at hct; simpa using hct
      | bPow e' => rw [hclt] at hft; rw [hft,
        slotStr_bPow] at hct; exact List.eq_of_mem_replicate hct
      | _ => rw [hclt] at hspt hget; omega
    rw [hfl_slot (2 * m + 4) hk_tot, hcl]
    exact prefix_all_eq_le (a := true) (b := false) (p := 1) (by decide) hallT hpre
  · -- `gStart i` (`A_i b^4`)
    rename_i i
    rcases hsp with ⟨hi1, him, hk_eq⟩
    refine ⟨?_, fun c hc ↦ by rw [hget] at hc; cases hc⟩
    refine greedyApprox_hAi_case hm hk (i := i) (e := 2) hi1 him (Or.inl rfl)
      (by rw [hfl_slot k hk_tot, hcl]; simp) ?_ (fun _ ↦ hk_eq) (by omega)
    by_cases hi3 : i ≥ 3
    · rw [expand_drop_posL_cons _ hk,
        expand_drop_posL_cons _ (by rw [hsz, hk_eq]; exact gGrpBase_lt_gTotalLen hm hi1 him (by
          simp [show ¬ i = 1 by omega]; omega)),
        expand_drop_posL_cons _ (by
          rw [hsz, hk_eq, show gGrpBase m i + 1 + 1 = gGrpBase m i + 2 by omega]
          exact gGrpBase_lt_gTotalLen hm hi1 him (by simp [show ¬ i = 1 by omega]; omega)),
        greedyApproxFact_factorStr hm k hk, hcl,
        show k + 1 = gGrpBase m i + 1 by omega,
        show gGrpBase m i + 1 + 1 = gGrpBase m i + 2 by omega,
        greedyApproxFact_factorStr_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega),
        greedyApproxFact_factorStr_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega),
        classifyGreedy_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega),
        classifyGreedy_group hm hi1 him (by simp [show ¬ i = 1 by omega]; omega)]
      simp only [show ¬ (1 : ℕ) = 0 by omega, show ¬ (2 : ℕ) = 0 by omega,
        show ¬ i = 1 by omega, show ¬ (1 : ℕ) = 2 * m - 4 by omega,
        show ¬ (2 : ℕ) = 2 * m - 4 by omega, hi3, show ¬ (2 : ℕ) = 1 by omega,
        false_and, and_false, and_self, ite_false, ite_true,
        slotStr_gStart, slotStr_g3B, slotStr_g3A8, approxAi_cons hi1 him]
      refine ⟨List.replicate (approxAiLen m i - 1) false ++ List.replicate 8 true ++
        (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (gGrpBase m i + 2 + 1)), ?_⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
    · rw [expand_drop_posL_cons _ hk,
        expand_drop_posL_cons _ (by rw [hsz, hk_eq]; exact gGrpBase_lt_gTotalLen hm hi1 him (by
          split_ifs <;> omega)),
        greedyApproxFact_factorStr hm k hk, hcl,
        show k + 1 = gGrpBase m i + 1 by omega,
        greedyApproxFact_factorStr_group hm hi1 him (by split_ifs <;> omega),
        classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
      simp only [show ¬ (1 : ℕ) = 0 by omega, show ¬ (i = 1 ∧ 1 = 2 * m - 3) by omega,
        show ¬ (i ≥ 2 ∧ 1 = 2 * m - 4) by omega, hi3, false_and,
        show (1 : ℕ) % 2 = 1 by omega,
        ite_false, ite_true, slotStr_gStart, slotStr_gMidOdd, approxAi_cons hi1 him]
      refine ⟨List.replicate (approxAiLen m i - 1) false ++ List.replicate 4 true ++
        (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (gGrpBase m i + 1 + 1)), ?_⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
  · -- `g3B i` (`i ≥ 3, off = 1`: `[true]`, followed by `A_i b^8`)
    rename_i i
    rcases hsp with ⟨hi3, him, hk_eq⟩
    refine ⟨fun l r hlr hrk hpre ↦ ?_, fun c hc ↦ by rw [hget] at hc; cases hc⟩
    by_contra hgt; push Not at hgt
    rw [hfl_slot k hk_tot, hcl, slotStr_g3B, List.length_singleton] at hgt
    have hdrop : (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL k) =
        List.replicate 1 true ++ approxAi m i ++ true :: (List.replicate 7 true ++
          (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (gGrpBase m i + 2 + 1))) := by
      rw [expand_drop_posL_cons _ hk,
        expand_drop_posL_cons _ (by
          rw [hsz, hk_eq, show gGrpBase m i + 1 + 1 = gGrpBase m i + 2 by omega]
          exact gGrpBase_lt_gTotalLen hm (by omega) him
            (by simp [show ¬ i = 1 by omega]; omega)),
        greedyApproxFact_factorStr hm k hk, hcl,
        show k + 1 = gGrpBase m i + 2 by omega,
        greedyApproxFact_factorStr_group hm (by omega) him
          (by simp [show ¬ i = 1 by omega]; omega),
        classifyGreedy_group hm (by omega) him (by simp [show ¬ i = 1 by omega]; omega)]
      simp only [show ¬ (2 : ℕ) = 0 by omega, show ¬ i = 1 by omega,
        show ¬ (2 : ℕ) = 2 * m - 4 by omega, hi3, show ¬ (2 : ℕ) = 1 by omega,
        false_and, and_false, and_self, ite_false, ite_true,
        slotStr_g3B, slotStr_g3A8, List.replicate_one, List.append_assoc]; rfl
    rw [hdrop] at hpre
    rcases prefix_true_pow_Ai_slot hm hk hlr hrk le_rfl (by omega) him hpre hgt with
      ⟨t, hlt, htr, ⟨hclt, hlt', hlen1, _⟩ | ⟨j', hclt, _, _⟩⟩
    · have ht_ge := hslot_ge (by omega) (hclt.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
      have ht_eq : t = gGrpBase m i := by omega
      have hprev_eq : t - 1 = gGrpBase m (i - 1) + (2 * m - 4) := by
        rw [ht_eq]; exact gGrpBase_pred_end hm hi3
      have ht1_len : (greedyApproxFact m).factorLen (t - 1) = 2 ^ (m - 1) + 1 := by
        rw [hprev_eq, hfl_slot _ (gGrpBase_lt_gTotalLen hm (by omega) (by omega)
            (by simp [show ¬ i - 1 = 1 by omega]; omega)),
          classifyGreedy_group hm (by omega) (by omega)
            (by simp [show ¬ i - 1 = 1 by omega]; omega)]
        simp only [show ¬ 2 * m - 4 = 0 by omega, show ¬ i - 1 = 1 by omega,
          show i - 1 ≥ 2 by omega,
          false_and, true_and, ite_false, ite_true, slotStr_gEnd, List.length_replicate]
      have hle_sum : (greedyApproxFact m).factorLen (t - 1) ≤
          ((greedyApproxFact m).concatRange l (t - 1)).length := by
        rw [(greedyApproxFact m).length_concatRange (by omega)]
        exact Finset.single_le_sum (f := (greedyApproxFact m).factorLen)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have : 4 ≤ 2 ^ (m - 1) :=
        le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    · have hspt := classifyGreedy_spec hm (k := t) (by omega)
      rw [hclt] at hspt
      have := hspt.2.2.2.2.1 hi3; omega
  · -- `g3A8 i` (`i ≥ 3, off = 2`: `A_i b^8`)
    rename_i i
    rcases hsp with ⟨hi3, him, hk_eq⟩
    refine ⟨?_, fun c hc ↦ by rw [hget] at hc; cases hc⟩
    refine greedyApprox_hAi_case hm hk (i := i) (e := 3) (by omega) him (Or.inr ⟨rfl, hi3⟩)
      (by rw [hfl_slot k hk_tot, hcl]; simp) ?_ (by omega) (fun _ ↦ hk_eq)
    rw [expand_drop_posL_cons _ hk,
      expand_drop_posL_cons _ (by
        rw [hsz, hk_eq, show gGrpBase m i + 2 + 1 = gGrpBase m i + 3 by omega]
        exact gGrpBase_lt_gTotalLen hm (by omega) him (by simp [show ¬ i = 1 by omega]; omega)),
      greedyApproxFact_factorStr hm k hk, hcl,
      show k + 1 = gGrpBase m i + 3 by omega,
      greedyApproxFact_factorStr_group hm (by omega) him
        (by simp [show ¬ i = 1 by omega]; omega),
      classifyGreedy_group hm (by omega) him (by simp [show ¬ i = 1 by omega]; omega)]
    simp only [show ¬ (3 : ℕ) = 0 by omega, show ¬ i = 1 by omega,
      show ¬ (3 : ℕ) = 2 * m - 4 by omega, show ¬ (3 : ℕ) = 1 by omega,
      show ¬ (3 : ℕ) = 2 by omega, false_and, and_false, show (3 : ℕ) % 2 = 1 by omega,
      ite_false, ite_true, slotStr_g3A8, slotStr_gMidOdd, approxAi_cons (by omega) him]
    refine ⟨List.replicate (approxAiLen m i - 1) false ++ List.replicate 8 true ++
      (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (gGrpBase m i + 3 + 1)), ?_⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
  · -- `gMidOdd i j` (`b A_i b^(2^j)`)
    rename_i i j
    exact ⟨greedyApprox_gMidOdd_le hm hk hcl, fun c hc ↦ by rw [hget] at hc; cases hc⟩
  · -- `gMidEven i j` (`b^(2^j)`)
    rename_i i j
    exact ⟨greedyApprox_gMidEven_le hm hk hcl, fun c hc ↦ by rw [hget] at hc; cases hc⟩
  · -- `g1End` (`k = gEnd1 m`: `[true]`, followed by `A_2 b^4`, no `A_2` before `gBase2 m`!)
    subst hsp
    refine ⟨fun l r hlr hrk hpre ↦ ?_, fun c hc ↦ by rw [hget] at hc; cases hc⟩
    by_contra hgt; push Not at hgt
    rw [hfl_slot (gEnd1 m) hk_tot, hcl, slotStr_g1End, List.length_singleton] at hgt
    have hdrop : (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (gEnd1 m)) =
        List.replicate 1 true ++ approxAi m 2 ++ true :: (List.replicate 3 true ++
          (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL (gGrpBase m 2 + 0 + 1))) := by
      rw [expand_drop_posL_cons _ hk,
        expand_drop_posL_cons _ (by
          rw [hsz, show gEnd1 m + 1 = gGrpBase m 2 + 0 by simp]
          exact gGrpBase_lt_gTotalLen hm (by omega) (by omega) (by simp; omega)),
        greedyApproxFact_factorStr hm (gEnd1 m) hk, hcl,
        show gEnd1 m + 1 = gGrpBase m 2 + 0 by simp,
        greedyApproxFact_factorStr_group hm (by omega) (by omega) (by simp; omega),
        classifyGreedy_group hm (by omega) (by omega) (by simp; omega)]
      simp only [ite_true, slotStr_g1End, slotStr_gStart, List.replicate_one,
        List.append_assoc]; rfl
    rw [hdrop] at hpre
    rcases prefix_true_pow_Ai_slot hm hk hlr hrk le_rfl (by omega) (by omega) hpre hgt with
      ⟨t, _, htr, ⟨hclt, _, _, _⟩ | ⟨j', hclt, _, _⟩⟩
    · have hge := hslot_ge (by omega) (hclt.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
      have := gEnd1_add_one_eq_gGrpBase_two m; omega
    · have hge := hslot_ge (by omega) (Or.inr (Or.inr ⟨j', hclt⟩))
      have := gEnd1_add_one_eq_gGrpBase_two m; omega
  · -- `gEnd i` (`b^(2^(m-1) + 1)`): either very last factor, or followed by `A_{i+1} b^4`!
    rename_i i
    rcases hsp with ⟨hi2, him, hk_eq⟩
    refine ⟨fun l r hlr hrk hpre ↦ ?_, fun c hc ↦ by rw [hget] at hc; cases hc⟩
    by_cases hlast : i + 1 = m
    · have hk_last : k + 1 = (greedyApproxFact m).size := by
        rw [hsz, hk_eq]; exact gGrpBase_last_eq_gTotalLen hm hlast
      have hdrop : (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL k) =
          (greedyApproxFact m).factorStr k := by
        rw [expand_drop_posL_cons _ hk, hk_last, LZSEFactorization.posL_size, List.drop_length,
          List.append_nil]
      rw [hdrop] at hpre; exact hpre.length_le
    · by_contra hgt; push Not at hgt
      rw [hfl_slot k hk_tot, hcl, slotStr_gEnd, List.length_replicate] at hgt
      have hk1_eq : k + 1 = gGrpBase m (i + 1) + 0 := by
        rw [hk_eq, Nat.add_zero]; exact gGrpBase_succ_eq hm hi2
      have hdrop : (greedyApproxFact m).expand.drop ((greedyApproxFact m).posL k) =
          List.replicate (2 ^ (m - 1) + 1) true ++ approxAi m (i + 1) ++
            true :: (List.replicate 3 true ++
              (greedyApproxFact m).expand.drop
                ((greedyApproxFact m).posL (gGrpBase m (i + 1) + 0 + 1))) := by
        rw [expand_drop_posL_cons _ hk,
          expand_drop_posL_cons _ (by
            rw [hsz, hk1_eq]
            exact gGrpBase_lt_gTotalLen hm (by omega) (by omega) (by split_ifs <;> omega)),
          greedyApproxFact_factorStr hm k hk, hcl, hk1_eq,
          greedyApproxFact_factorStr_group hm (by omega) (by omega) (by split_ifs <;> omega),
          classifyGreedy_group hm (by omega) (by omega) (by split_ifs <;> omega)]
        simp only [ite_true, slotStr_gEnd, slotStr_gStart, List.append_assoc]; rfl
      rw [hdrop] at hpre
      rcases prefix_true_pow_Ai_slot hm hk hlr hrk (Nat.succ_pos _) (by omega) (by omega) hpre
        hgt with
        ⟨t, _, htr, ⟨hclt, _, _, _⟩ | ⟨j', hclt, _, _⟩⟩
      · have := hslot_ge (by omega) (hclt.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
        omega
      · have := hslot_ge (by omega) (Or.inr (Or.inr ⟨j', hclt⟩)); omega

/-! ## Exact Greedy Size, Concrete `m = 3` Witness, and Asymptotic Ratio Theorem -/

/-- Exact size of the greedy LZSE factorization of `approxString m` for `m ≥ 3`. -/
theorem greedyLZSESize_approxString {m : ℕ} (hm : 3 ≤ m) :
    greedyLZSESize (approxString m) = 2 * m ^ 2 - 3 * m + 9 := by
  rw [← greedyApproxFact_expand hm, ← (isGreedyLZSE_greedyApproxFact hm).size_eq_greedyLZSESize,
    greedyApproxFact_size hm]

/-- Concrete `m = 3` witness illustrating the exact greedy count `18`
(vs. `2 * 3 ^ 2 - 2 * 3 + 7 = 19` in `main.tex:864`) and the alternative valid LZSE factorization
of size `15`. -/
theorem approxString_three_witness :
    greedyLZSESize (approxString 3) = 18 ∧
    greedyLZSESize (approxString 3) ≠ 2 * 3 ^ 2 - 2 * 3 + 7 ∧
    (altApproxFact 3).expand = approxString 3 ∧
    (altApproxFact 3).size = 15 := by
  refine ⟨?_, ?_, altApproxFact_expand (by omega), ?_⟩
  · simpa using greedyLZSESize_approxString (m := 3) le_rfl
  · rw [greedyLZSESize_approxString (m := 3) le_rfl]; decide
  · simpa using altApproxFact_size (m := 3) (by omega)

/-- **Appendix A Theorem (`main.tex:802-804`)** on the explicit binary string family
`approxString m`: the ratio between the greedy LZSE factorization size and the alternative valid
LZSE factorization `altApproxFact m` converges to `2` as `m → ∞`. -/
theorem greedy_approx_ratio_tendsto_two :
    Filter.Tendsto
      (fun m : ℕ ↦ (greedyLZSESize (approxString m) : ℝ) / ((altApproxFact m).size : ℝ))
      Filter.atTop (nhds 2) := by
  have hlim : Filter.Tendsto
      (fun m : ℕ ↦ (2 * (m : ℝ) ^ 2 - 3 * (m : ℝ) + 9) / ((m : ℝ) ^ 2 + 6))
      Filter.atTop (nhds 2) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (3 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 3
    have hsq : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 1
      have hmul : Filter.Tendsto (fun m : ℕ ↦ ((1 : ℝ) / (m : ℝ)) * ((1 : ℝ) / (m : ℝ)))
          Filter.atTop (nhds (0 * 0)) := hinv.mul hinv
      refine hmul.congr (fun m ↦ ?_) |> fun h ↦ by simpa only [mul_zero] using h
      simp only [one_div, sq, mul_inv]
    have h2 :
        Filter.Tendsto (fun m : ℕ ↦ (9 : ℝ) / ((m : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hsq.const_mul (9 : ℝ)
    have h3 :
        Filter.Tendsto (fun m : ℕ ↦ (6 : ℝ) / ((m : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hsq.const_mul (6 : ℝ)
    have hnum : Filter.Tendsto
        (fun m : ℕ ↦ (2 : ℝ) - 3 / (m : ℝ) + 9 / ((m : ℝ) ^ 2))
        Filter.atTop (nhds 2) := by
      simpa using ((tendsto_const_nhds.sub h1).add h2)
    have hden : Filter.Tendsto
        (fun m : ℕ ↦ (1 : ℝ) + 6 / ((m : ℝ) ^ 2)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.add h3)
    have hq : Filter.Tendsto
        (fun m : ℕ ↦
          ((2 : ℝ) - 3 / (m : ℝ) + 9 / ((m : ℝ) ^ 2)) / (1 + 6 / ((m : ℝ) ^ 2)))
        Filter.atTop (nhds 2) := by
      have hdiv : Filter.Tendsto
          (fun m : ℕ ↦
            ((2 : ℝ) - 3 / (m : ℝ) + 9 / ((m : ℝ) ^ 2)) / (1 + 6 / ((m : ℝ) ^ 2)))
          Filter.atTop (nhds (2 / 1)) := hnum.div hden (by norm_num)
      simpa only [div_one] using hdiv
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hden_ne : (m : ℝ) ^ 2 + 6 ≠ 0 := by positivity
    field_simp
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with m hm
  rw [greedyLZSESize_approxString hm, altApproxFact_size (by omega)]
  have hge : 3 * m ≤ 2 * m ^ 2 := by nlinarith
  push_cast [hge]
  ring

/-- Existential statement of the Appendix A Theorem (`main.tex:802-804`): there exists a family of
binary strings `T : ℕ → List Bool` and alternative valid LZSE factorizations `F_alt` such that
the ratio of greedy LZSE size to `(F_alt m).size` converges to `2` as `m → ∞` (and hence
`minLZSESize (T m) ≤ (F_alt m).size` for all `m ≥ 3`). -/
theorem exists_binary_family_greedy_approx_ratio_two :
    ∃ (T : ℕ → List Bool) (F_alt : ℕ → LZSEFactorization Bool),
      (∀ m ≥ 3, (F_alt m).expand = T m ∧ 0 < (F_alt m).size) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ (greedyLZSESize (T m) : ℝ) / ((F_alt m).size : ℝ))
        Filter.atTop (nhds 2) :=
  ⟨approxString, altApproxFact,
    fun m hm ↦
      ⟨altApproxFact_expand (by omega), by rw [altApproxFact_size (by omega)]; omega⟩,
    greedy_approx_ratio_tendsto_two⟩

end

end Papers.arxiv_2506_20107
