module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixuan Wang, Yinyu Ye, Zijie Zhou, "LLM
   Serving Optimization with Variable Prefill and Decode Lengths", arXiv:2508.06133 (v5),
   https://arxiv.org/abs/2508.06133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06133.NegativeResults

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Illustrative Examples and Online Competitive Ratio Lower Bound

Formalization of Examples 1 and 2 (`algorithm.tex`, `appendalg.tex`) and the online adversarial
competitive ratio lower bound under uniform prefill lengths (`Extension.tex`, citing Jaillet et
al.) from Wang, Ye, and Zhou (`arXiv:2508.06133v5`).

## Main declarations

- `exp1Instance`, `exp1_isValid`, `exp1_fMetric_type1`, `exp1_fMetric_type2`, `exp1_mcSF_tel`,
  `exp1_sortedF_tel`: concrete numerical Example 1 comparing `MC-SF` (TEL `64`) against `Sorted-F`
  (TEL `45`) on $M = 64$ with 1 Type 1 request `(63, 1)` and 21 Type 2 requests `(1, 2)`.
- `exp2_batch_order_iff`, `exp2Instance`, `exp2Instance_isValid`, `exp2Batch1FirstSchedule`,
  `exp2Batch2FirstSchedule`, `exp2_fMetric_comparison`, `exp2_fMetric_comparison_le`: symbolic
  two-batch Example 2 showing that prioritizing batch 1 over batch 2 minimizes TEL iff
  $F(\mathcal{X}_1) < F(\mathcal{X}_2)$ (and is no worse iff
  $F(\mathcal{X}_1) \le F(\mathcal{X}_2)$).
- `OnlineRequest`, `OnlineInstance`, `OnlineInstance.IsValid`, `OnlineInstance.HasUniformPrefill`,
  `OnlineSchedule`, `OnlineSchedule.IsCausal`, `OnlineSchedule.IsFeasible`, `OnlineSchedule.tel`,
  `OnlineInstance.optTel`, `OnlineInstance.optTel_pos`, `IsCausalOnlineAlg`,
  `onlineCausalAlg_nonvacuity_witness`, `thm_online_competitive_lower_bound`,
  `thm_online_competitive_lower_bound_ratio`: online arrival model, non-vacuity witness for
  deterministic causal online algorithms, and unconditional proof that no deterministic causal
  online algorithm achieves a constant competitive ratio even with uniform prefill $s_i = s$.

## Source correspondence

- `algorithm.tex` (`\label{exp1}`): `exp1Instance`,
  `exp1_fMetric_type1`, `exp1_fMetric_type2`, `exp1_mcSF_tel`, `exp1_sortedF_tel`.
- `appendalg.tex` (`\label{exp2}`): `exp2_batch_order_iff`,
  `exp2Instance`, `exp2_fMetric_comparison`, `exp2_fMetric_comparison_le`.
- `Extension.tex` (Theorem 4, Competitive Ratio Lower Bound):
  `OnlineInstance`, `OnlineInstance.optTel_pos`, `IsCausalOnlineAlg`,
  `thm_online_competitive_lower_bound`, `thm_online_competitive_lower_bound_ratio`.
-/

public section

namespace Papers.arxiv_2508_06133

/-! ### Example 1 (`algorithm.tex`, `\label{exp1}`) -/

/-- A 22-request separation instance with capacity $M = 64$, request `0` of Type 1 with
$(s, o) = (63, 1)$, and requests `1, ..., 21` of Type 2 with $(s, o) = (1, 2)$. -/
def exp1Instance : Instance :=
  ⟨22, fun i ↦ if i.1 = 0 then ⟨63, 1⟩ else ⟨1, 2⟩, 64⟩

/-- Definitional unfolding of `exp1Instance`. -/
lemma exp1Instance_def :
    exp1Instance = ⟨22, fun i ↦ if i.1 = 0 then ⟨63, 1⟩ else ⟨1, 2⟩, 64⟩ := by
  rfl

/-- `exp1Instance` is a valid instance. -/
theorem exp1_isValid : exp1Instance.IsValid := by
  rw [Instance.isValid_iff, exp1Instance_def]
  refine ⟨by decide, fun i ↦ ?_⟩
  dsimp only
  split_ifs <;> decide

private lemma exp1_n : exp1Instance.n = 22 := rfl

private lemma exp1_M : exp1Instance.M = 64 := rfl

private lemma exp1_req_zero :
    exp1Instance.req (⟨0, by decide⟩ : Fin exp1Instance.n) = ⟨63, 1⟩ := rfl

private lemma exp1_req_pos (i : Fin exp1Instance.n) (hi : i.1 ≠ 0) :
    exp1Instance.req i = ⟨1, 2⟩ := by
  change (if i.1 = 0 then (⟨63, 1⟩ : Request) else ⟨1, 2⟩) = ⟨1, 2⟩
  simp [hi]

/-- The Type 1 batch `{0}` in `exp1Instance` has $F$-metric equal to $1$. -/
theorem exp1_fMetric_type1 :
    exp1Instance.fMetric ({⟨0, by decide⟩} : Finset (Fin exp1Instance.n)) = 1 := by
  rw [Instance.fMetric_def, Instance.sumOutput_def, Finset.sum_singleton, Finset.card_singleton,
    exp1_req_zero]
  norm_num

/-- The Type 2 batch `Finset.univ.erase 0` in `exp1Instance` has $F$-metric equal to
$42 / 441 = 2 / 21$. -/
theorem exp1_fMetric_type2 :
    exp1Instance.fMetric (Finset.univ.erase (⟨0, by decide⟩ : Fin exp1Instance.n)) = 2 / 21 := by
  set z : Fin exp1Instance.n := ⟨0, by decide⟩
  set T2 : Finset (Fin exp1Instance.n) := Finset.univ.erase z
  have hcard : T2.card = 21 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
    rfl
  have hsum : exp1Instance.sumOutput T2 = 42 := by
    rw [Instance.sumOutput_def]
    calc ∑ i ∈ T2, (exp1Instance.req i).o
        = ∑ _i ∈ T2, 2 := Finset.sum_congr rfl fun i hi ↦ by
            have hne : i ≠ z := (Finset.mem_erase.mp hi).1
            rw [exp1_req_pos i (fun h ↦ hne (Fin.ext h))]
      _ = 2 * T2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 42 := by rw [hcard]
  rw [Instance.fMetric_def, hsum, hcard]
  norm_num

private lemma exp1_mcSFOrder_eq :
    exp1Instance.mcSFOrder = List.finRange exp1Instance.n := by
  rw [Instance.mcSFOrder_def, Instance.sortBatchByOutput_def]
  have hperm : (Finset.univ.sort (outputLe exp1Instance)).Perm (List.finRange exp1Instance.n) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_finRange _)).mpr ?_
    intro x
    simp [Finset.mem_sort]
  have hpw : (List.finRange exp1Instance.n).Pairwise (outputLe exp1Instance) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    rw [List.length_finRange] at ha hb
    rw [outputLe_def]
    have hval_a : ((List.finRange exp1Instance.n)[a]'(by simp [ha])).1 = a := by simp
    have hval_b : ((List.finRange exp1Instance.n)[b]'(by simp [hb])).1 = b := by simp
    by_cases ha0 : a = 0
    · left
      have heqa : (List.finRange exp1Instance.n)[a]'(by simp [ha]) = ⟨0, by decide⟩ :=
        Fin.ext (hval_a.trans ha0)
      rw [heqa, exp1_req_zero, exp1_req_pos _ (by rw [hval_b]; omega)]
      decide
    · right
      rw [exp1_req_pos _ (by rw [hval_a]; exact ha0), exp1_req_pos _ (by rw [hval_b]; omega)]
      refine ⟨rfl, Fin.le_def.mpr (by rw [hval_a, hval_b]; omega)⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ antisymm)
    (Finset.pairwise_sort _ _) hpw hperm

/-- On `exp1Instance`, `MC-SF` achieves total end-to-end latency `64` ($1 + 21 \times 3$). -/
theorem exp1_mcSF_tel : exp1Instance.mcSFSchedule.tel = 64 := by
  rw [Instance.mcSFSchedule_def, exp1_mcSFOrder_eq]
  set ord := List.finRange exp1Instance.n
  have hnd : ord.Nodup := List.nodup_finRange _
  obtain ⟨_, hle_spec, _⟩ := exp1Instance.phase2Schedule_spec exp1_isValid hnd
  have hfeas : (exp1Instance.phase2Schedule ord).IsFeasible :=
    exp1Instance.phase2Schedule_isFeasible exp1_isValid hnd (fun i ↦ List.mem_finRange i)
  set sched := exp1Instance.phase2Schedule ord
  have hlen : ord.length = 22 := by simp [ord, exp1_n]
  have hget : ∀ (k : ℕ) (hk : k < ord.length), (ord[k]'hk).1 = k := fun k hk ↦ by simp [ord]
  have hp0 : sched.start ⟨0, by decide⟩ = 0 := by
    have hk : 0 < ord.length := by omega
    have hord0 : ord[0]'hk = ⟨0, by decide⟩ := Fin.ext (hget 0 hk)
    have h0 := hle_spec 0 hk 0 (fun j hj ↦ by omega) (fun t' ↦ by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      rw [hord0, exp1_req_zero, exp1_M]; dsimp only; split_ifs <;> omega)
    rw [hord0] at h0
    exact Nat.eq_zero_of_le_zero h0
  have hp_pos : ∀ (k : ℕ) (hk : k < ord.length), 1 ≤ k → sched.start (ord[k]'hk) = 1 := by
    intro k hk hk1
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hge1 : 1 ≤ sched.start (ord[k]'hk) := by
        by_contra hlt1
        have h0 : sched.start (ord[k]'hk) = 0 := by omega
        have hmem := (Schedule.isFeasible_iff.mp hfeas) 1
        rw [Schedule.memAt_def, exp1_M] at hmem
        have hne : (⟨0, by decide⟩ : Fin exp1Instance.n) ≠ ord[k]'hk := fun h ↦ by
          have h1 := congrArg Fin.val h; rw [hget k hk] at h1; dsimp only at h1; omega
        have hsum := Finset.sum_le_sum_of_subset
          (f := fun i : Fin exp1Instance.n ↦
            if sched.start i < 1 ∧ 1 ≤ sched.start i + (exp1Instance.req i).o then
              (exp1Instance.req i).s + (1 - sched.start i) else 0)
          (Finset.subset_univ ({⟨0, by decide⟩, ord[k]'hk} : Finset (Fin exp1Instance.n)))
        rw [Finset.sum_pair hne] at hsum
        have hreqk := exp1_req_pos (ord[k]'hk) (by rw [hget k hk]; omega)
        have hterm0 :
            (if sched.start ⟨0, by decide⟩ < 1 ∧
                1 ≤ sched.start ⟨0, by decide⟩ + (exp1Instance.req ⟨0, by decide⟩).o then
              (exp1Instance.req ⟨0, by decide⟩).s + (1 - sched.start ⟨0, by decide⟩)
            else 0) = 64 := by
          rw [hp0, exp1_req_zero]; decide
        have htermk :
            (if sched.start (ord[k]'hk) < 1 ∧
                1 ≤ sched.start (ord[k]'hk) + (exp1Instance.req (ord[k]'hk)).o then
              (exp1Instance.req (ord[k]'hk)).s + (1 - sched.start (ord[k]'hk))
            else 0) = 2 := by
          rw [h0, hreqk]; decide
        rw [hterm0, htermk] at hsum
        omega
      have hle1 : sched.start (ord[k]'hk) ≤ 1 := by
        refine hle_spec k hk 1 (fun j hj ↦ ?_) (fun t' ↦ ?_)
        · by_cases hj0 : j = 0
          · have hordj : ord[j]'(hj.trans hk) = ⟨0, by decide⟩ := Fin.ext (by rw [hget]; omega)
            rw [hordj, hp0]; omega
          · rw [ih j hj (hj.trans hk) (by omega)]
        · have hreqk := exp1_req_pos (ord[k]'hk) (by rw [hget k hk]; omega)
          have hsum_le :
              (∑ j : Fin k,
                let r := ord[j.1]'(j.2.trans hk)
                let p := sched.start r
                if p < t' ∧ t' ≤ p + (exp1Instance.req r).o then
                  (exp1Instance.req r).s + (t' - p)
                else 0) ≤
              if 1 < t' ∧ t' ≤ 3 then (k - 1) * 3 else 64 := by
            by_cases ht' : 1 < t' ∧ t' ≤ 3
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht' h]
              calc _ ≤ ∑ j : Fin k, if j.1 ≠ 0 then 3 else 0 := Finset.sum_le_sum fun j _ ↦ by
                    by_cases hj0 : j.1 = 0
                    · have hordj : ord[j.1]'(j.2.trans hk) = ⟨0, by decide⟩ :=
                        Fin.ext (by rw [hget]; omega)
                      dsimp only; rw [hordj, hp0, exp1_req_zero]
                      simp only [hj0, ne_eq, not_true_eq_false, ↓reduceIte]
                      split_ifs <;> omega
                    · have hpj := ih j.1 j.2 (j.2.trans hk) (by omega)
                      have hreqj := exp1_req_pos (ord[j.1]'(j.2.trans hk)) (by rw [hget]; omega)
                      dsimp only; rw [hpj, hreqj]
                      simp only [hj0, ne_eq, not_false_eq_true, ↓reduceIte]
                      split_ifs <;> omega
                _ = (Finset.univ.filter fun j : Fin k ↦ j.1 ≠ 0).card * 3 := by
                    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                _ = (k - 1) * 3 := by
                    have heq : (Finset.univ.filter fun j : Fin k ↦ j.1 ≠ 0) =
                        Finset.univ.erase ⟨0, by omega⟩ := by ext j; simp [Fin.ext_iff]
                    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                      Fintype.card_fin]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht']
              by_cases ht1 : t' = 1
              · subst ht1
                calc _ ≤ ∑ j : Fin k, if j.1 = 0 then 64 else 0 := Finset.sum_le_sum fun j _ ↦ by
                      by_cases hj0 : j.1 = 0
                      · have hordj : ord[j.1]'(j.2.trans hk) = ⟨0, by decide⟩ :=
                          Fin.ext (by rw [hget]; omega)
                        dsimp only; rw [hordj, hp0, exp1_req_zero]; simp [hj0]
                      · have hpj := ih j.1 j.2 (j.2.trans hk) (by omega)
                        dsimp only; rw [hpj]; simp [hj0]
                  _ = 64 := by
                      rw [Finset.sum_eq_single ⟨0, by omega⟩]
                      · simp
                      · intro j _ hne; have : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
                      · intro h; exact absurd (Finset.mem_univ _) h
              · rw [Finset.sum_eq_zero fun j _ ↦ by
                  by_cases hj0 : j.1 = 0
                  · have hordj : ord[j.1]'(j.2.trans hk) = ⟨0, by decide⟩ :=
                      Fin.ext (by rw [hget]; omega)
                    dsimp only; rw [hordj, hp0, exp1_req_zero]
                    simp only [ite_eq_right_iff]; intro h; omega
                  · have hpj := ih j.1 j.2 (j.2.trans hk) (by omega)
                    have hreqj := exp1_req_pos (ord[j.1]'(j.2.trans hk)) (by rw [hget]; omega)
                    dsimp only; rw [hpj, hreqj]
                    simp only [ite_eq_right_iff]; intro h; omega]
                exact Nat.zero_le 64
          rw [hreqk, exp1_M]; dsimp only at hsum_le ⊢; split_ifs at hsum_le ⊢ <;> omega
      omega
  rw [Schedule.tel_def]
  have hterm : ∀ i : Fin exp1Instance.n, sched.completionTime i = if i.1 = 0 then 1 else 3 := by
    intro i; rw [Schedule.completionTime_apply]
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by decide⟩ := Fin.ext hi0; rw [hi, hp0, exp1_req_zero]; simp
    · have hik : i.1 < ord.length := by simp [ord]
      have hpi : sched.start i = 1 :=
        (Fin.ext (hget i.1 hik) : ord[i.1]'hik = i) ▸ hp_pos i.1 hik (by omega)
      rw [hpi, exp1_req_pos i hi0]; simp [hi0]
  calc ∑ i : Fin exp1Instance.n, sched.completionTime i
      = ∑ i : Fin exp1Instance.n, if i.1 = 0 then 1 else 3 :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = 64 := by decide

private lemma exp1_sortedFPhase1_eq :
    exp1Instance.sortedFPhase1 =
      [Finset.univ.erase (⟨0, by decide⟩ : Fin exp1Instance.n),
        ({⟨0, by decide⟩} : Finset (Fin exp1Instance.n))] := by
  set z : Fin exp1Instance.n := ⟨0, by decide⟩
  set T2 : Finset (Fin exp1Instance.n) := Finset.univ.erase z
  have hlen_pos : 0 < exp1Instance.sortedFPhase1.length := by
    by_contra h0
    have hemp : exp1Instance.sortedFPhase1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hun := exp1Instance.sortedFPhase1_union exp1_isValid
    rw [hemp, batchSuffixUnion_def, List.drop_zero, List.foldr_nil] at hun
    exact Finset.notMem_empty z (hun.symm ▸ Finset.mem_univ z)
  have h0_eq : exp1Instance.sortedFPhase1[0]'hlen_pos = T2 := by
    have hopt := exp1Instance.sortedFPhase1_isOptimal exp1_isValid 0 hlen_pos
    rw [exp1Instance.sortedFPhase1_union exp1_isValid] at hopt
    have hT2_ne : T2.Nonempty :=
      ⟨⟨1, by decide⟩, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩⟩
    have hT2_card : T2.card = 21 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]; rfl
    have hT2_feas : exp1Instance.IsBatchFeasible T2 := by
      apply Instance.IsPeakSumFeasible.isBatchFeasible
      rw [Instance.isPeakSumFeasible_iff]
      calc ∑ i ∈ T2, ((exp1Instance.req i).s + (exp1Instance.req i).o)
          = ∑ _i ∈ T2, 3 := Finset.sum_congr rfl fun i hi ↦ by
              rw [exp1_req_pos i (fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h))]; rfl
        _ = 3 * T2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ exp1Instance.M := by rw [hT2_card]; decide
    set X := exp1Instance.sortedFPhase1[0]'hlen_pos
    have hopt' := hopt; rw [Instance.isOptimalBatch_def] at hopt'
    have hX_ne : X.Nonempty := hopt'.1
    have hX_feas : exp1Instance.IsBatchFeasible X := hopt'.2.2.1
    have hX_le_T2 : exp1Instance.fMetric X ≤ exp1Instance.fMetric T2 :=
      hopt.fMetric_le (Finset.subset_univ T2) hT2_ne hT2_feas
    have hz_not_mem : z ∉ X := by
      intro hzX
      by_cases hother : ∃ j ∈ X, j ≠ z
      · obtain ⟨j, hjX, hjz⟩ := hother
        have hsub : ({z, j} : Finset (Fin exp1Instance.n)) ⊆ X := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hzX
          · rw [Finset.mem_singleton.mp hx']; exact hjX
        have hmem1 : exp1Instance.batchMem ({z, j} : Finset (Fin exp1Instance.n)) 1 ≤ 64 :=
          (exp1Instance.batchMem_mono hsub 1).trans ((Instance.isBatchFeasible_iff.mp hX_feas) 1)
        rw [Instance.batchMem_def, Finset.sum_pair hjz.symm, exp1_req_zero,
          exp1_req_pos j (fun h ↦ hjz (Fin.ext h))] at hmem1
        simp at hmem1
      · push Not at hother
        have hX_eq : X = {z} := by
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx ↦ hother x hx, fun hx ↦ hx ▸ hzX⟩
        rw [hX_eq, exp1_fMetric_type1, exp1_fMetric_type2] at hX_le_T2; norm_num at hX_le_T2
    have hX_sub : X ⊆ T2 := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxz ↦ hz_not_mem (hxz ▸ hx), Finset.mem_univ x⟩
    have hX_sum : exp1Instance.sumOutput X = 2 * X.card := by
      rw [Instance.sumOutput_def]
      calc ∑ i ∈ X, (exp1Instance.req i).o
          = ∑ _i ∈ X, 2 := Finset.sum_congr rfl fun i hi ↦ by
              rw [exp1_req_pos i (fun h ↦ (Finset.mem_erase.mp (hX_sub hi)).1 (Fin.ext h))]
        _ = 2 * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hX_f : exp1Instance.fMetric X = 2 / (X.card : ℝ) := by
      rw [Instance.fMetric_def, hX_sum]
      have hpos : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hX_ne.card_pos)
      push_cast; field_simp [hpos]
    rw [hX_f, exp1_fMetric_type2] at hX_le_T2
    have hpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX_ne.card_pos
    have h21_le : (21 : ℝ) ≤ X.card := by
      have hdiv := (div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 21)).mp hX_le_T2; linarith
    have hX_card_ge : 21 ≤ X.card := by exact_mod_cast h21_le
    exact Finset.eq_of_subset_of_card_le hX_sub (by omega)
  cases hs : exp1Instance.sortedFPhase1 with
  | nil => rw [hs] at hlen_pos; simp at hlen_pos
  | cons B0 rest =>
    have hB0 : B0 = T2 := by
      have := h0_eq; simp only [hs, List.getElem_cons_zero] at this; exact this
    subst hB0
    have hpw := exp1Instance.sortedFPhase1_pairwise_disjoint exp1_isValid
    rw [hs, List.pairwise_cons] at hpw
    have hun := exp1Instance.sortedFPhase1_union exp1_isValid
    rw [hs, batchSuffixUnion_def, List.drop_zero, List.foldr_cons] at hun
    cases rest with
    | nil =>
      exfalso
      have hzm : z ∈ T2 := by have := Finset.mem_univ z; rw [← hun] at this; simpa using this
      exact (Finset.mem_erase.mp hzm).1 rfl
    | cons B1 rest2 =>
      have hB1_ne : B1.Nonempty := exp1Instance.sortedFPhase1_nonempty exp1_isValid
        (by rw [hs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hB1_disj : Disjoint T2 B1 := hpw.1 B1 List.mem_cons_self
      have hB1_eq : B1 = {z} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx; by_contra hne
          exact Finset.disjoint_left.mp hB1_disj
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩) hx
        · rintro rfl; obtain ⟨y, hy⟩ := hB1_ne
          have hyz : y = z := by
            by_contra hne
            exact Finset.disjoint_left.mp hB1_disj
              (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩) hy
          exact hyz ▸ hy
      subst hB1_eq
      cases rest2 with
      | nil => rfl
      | cons B2 _ =>
        exfalso
        obtain ⟨y, hy⟩ := exp1Instance.sortedFPhase1_nonempty exp1_isValid
          (by rw [hs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hdisj0 : Disjoint T2 B2 := hpw.1 B2 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hdisj1 : Disjoint ({z} : Finset (Fin exp1Instance.n)) B2 :=
          (List.pairwise_cons.mp hpw.2).1 B2 List.mem_cons_self
        by_cases hyz : y = z
        · exact Finset.disjoint_left.mp hdisj1 (hyz ▸ Finset.mem_singleton_self z) hy
        · exact Finset.disjoint_left.mp hdisj0 (Finset.mem_erase.mpr ⟨hyz, Finset.mem_univ y⟩) hy

private lemma exp1_sortedFOrder_eq :
    exp1Instance.sortedFOrder =
      ((List.finRange exp1Instance.n).drop 1) ++ [⟨0, by decide⟩] := by
  set z : Fin exp1Instance.n := ⟨0, by decide⟩
  set T2 : Finset (Fin exp1Instance.n) := Finset.univ.erase z
  rw [Instance.sortedFOrder_def, exp1_sortedFPhase1_eq, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  have hsort1 : exp1Instance.sortBatchByOutput {z} = [z] := by
    rw [Instance.sortBatchByOutput_def]; exact Finset.sort_singleton (outputLe exp1Instance) z
  have hsort2 : exp1Instance.sortBatchByOutput T2 = (List.finRange exp1Instance.n).drop 1 := by
    rw [Instance.sortBatchByOutput_def]
    have hperm :
        (T2.sort (outputLe exp1Instance)).Perm ((List.finRange exp1Instance.n).drop 1) := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        ((List.nodup_finRange exp1Instance.n).drop)).mpr fun x ↦ ?_
      rw [Finset.mem_sort]
      constructor
      · intro hx
        have hne : x ≠ z := (Finset.mem_erase.mp hx).1
        have hx1 : 1 ≤ x.1 := by have : x.1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega
        have hk : x.1 - 1 < ((List.finRange exp1Instance.n).drop 1).length := by
          simp only [List.length_drop, List.length_finRange]; have := x.2; omega
        have hget : ((List.finRange exp1Instance.n).drop 1)[x.1 - 1]'hk = x := by
          rw [List.getElem_drop]; apply Fin.ext
          simp only [List.getElem_finRange, Fin.val_cast]; omega
        exact hget ▸ List.getElem_mem hk
      · intro hx
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
        have hval : x.1 = 1 + k := by
          have := congrArg Fin.val hget; rw [List.getElem_drop] at this
          simpa [List.getElem_finRange] using this.symm
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [z] at this; omega, Finset.mem_univ x⟩
    have hpw : ((List.finRange exp1Instance.n).drop 1).Pairwise (outputLe exp1Instance) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      have hval_a : (((List.finRange exp1Instance.n).drop 1)[a]'ha).1 = 1 + a := by
        rw [List.getElem_drop]; simp
      have hval_b : (((List.finRange exp1Instance.n).drop 1)[b]'hb).1 = 1 + b := by
        rw [List.getElem_drop]; simp
      rw [outputLe_def]; right
      rw [exp1_req_pos _ (by rw [hval_a]; omega), exp1_req_pos _ (by rw [hval_b]; omega)]
      exact ⟨rfl, Fin.le_def.mpr (by rw [hval_a, hval_b]; omega)⟩
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ antisymm)
      (Finset.pairwise_sort _ _) hpw hperm
  rw [hsort2, hsort1]

/-- On `exp1Instance`, `Sorted-F` achieves total end-to-end latency `45` ($21 \times 2 + 3$),
improving on `MC-SF` (`64`). -/
theorem exp1_sortedF_tel : exp1Instance.sortedFSchedule.tel = 45 := by
  rw [Instance.sortedFSchedule_def, exp1_sortedFOrder_eq]
  set ord : List (Fin exp1Instance.n) :=
    ((List.finRange exp1Instance.n).drop 1) ++ [⟨0, by decide⟩]
  have hdrop_len : ((List.finRange exp1Instance.n).drop 1).length = 21 := by simp [exp1_n]
  have hlen : ord.length = 22 := by
    dsimp only [ord]; rw [List.length_append, hdrop_len, List.length_singleton]
  have hget_lt : ∀ (k : ℕ) (hk : k < ord.length), k < 21 → (ord[k]'hk).1 = k + 1 := by
    intro k hk hk21
    have h1 : ord[k]'hk = ((List.finRange exp1Instance.n).drop 1)[k]'(by omega) :=
      List.getElem_append_left (by omega)
    rw [h1, List.getElem_drop]; simp only [List.getElem_finRange, Fin.val_cast]; omega
  have hget_last : ∀ hk : 21 < ord.length, ord[21]'hk = ⟨0, by decide⟩ := by
    intro hk
    have h1 : ord[21]'hk = ([⟨0, by decide⟩] : List (Fin exp1Instance.n))[21 - 21]'(by simp) :=
      List.getElem_append_right (by omega)
    simpa using h1
  have hnd : ord.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab; dsimp only at hab; apply Fin.ext; dsimp only
    by_cases ha21 : a < 21 <;> by_cases hb21 : b < 21
    · have h1 := congrArg Fin.val hab; rw [hget_lt a ha ha21, hget_lt b hb hb21] at h1; omega
    · have hb_eq : b = 21 := by omega
      subst hb_eq; have h1 := congrArg Fin.val hab
      rw [hget_lt a ha ha21, hget_last hb] at h1; dsimp only at h1; omega
    · have ha_eq : a = 21 := by omega
      subst ha_eq; have h1 := congrArg Fin.val hab
      rw [hget_last ha, hget_lt b hb hb21] at h1; dsimp only at h1; omega
    · omega
  have hcov : ∀ i : Fin exp1Instance.n, i ∈ ord := by
    intro i; have hi_lt : i.1 < 22 := i.2
    by_cases hi0 : i.1 = 0
    · have hk : 21 < ord.length := by omega
      exact ((hget_last hk).trans (Fin.ext hi0.symm)) ▸ List.getElem_mem hk
    · have hk : i.1 - 1 < ord.length := by omega
      have hordi : ord[i.1 - 1]'hk = i := Fin.ext (by rw [hget_lt _ hk (by omega)]; omega)
      exact hordi ▸ List.getElem_mem hk
  obtain ⟨_, hle_spec, _⟩ := exp1Instance.phase2Schedule_spec exp1_isValid hnd
  have hfeas : (exp1Instance.phase2Schedule ord).IsFeasible :=
    exp1Instance.phase2Schedule_isFeasible exp1_isValid hnd hcov
  set sched := exp1Instance.phase2Schedule ord
  have hp_lt : ∀ (k : ℕ) (hk : k < ord.length), k < 21 → sched.start (ord[k]'hk) = 0 := by
    intro k hk hk21
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have h0 : sched.start (ord[k]'hk) ≤ 0 := by
        refine hle_spec k hk 0 (fun j hj ↦ by rw [ih j hj (hj.trans hk) (by omega)]) (fun t' ↦ ?_)
        have hreqk := exp1_req_pos (ord[k]'hk) (by rw [hget_lt k hk hk21]; omega)
        have hsum_le :
            (∑ j : Fin k,
              let r := ord[j.1]'(j.2.trans hk)
              let p := sched.start r
              if p < t' ∧ t' ≤ p + (exp1Instance.req r).o then
                (exp1Instance.req r).s + (t' - p) else 0) ≤ k * 3 := by
          calc _ ≤ ∑ _j : Fin k, 3 := Finset.sum_le_sum fun j _ ↦ by
                have hpj := ih j.1 j.2 (j.2.trans hk) (by omega)
                have hreqj := exp1_req_pos (ord[j.1]'(j.2.trans hk))
                  (by rw [hget_lt j.1 (j.2.trans hk) (by omega)]; omega)
                dsimp only; rw [hpj, hreqj]; dsimp only; split_ifs <;> omega
            _ = k * 3 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [hreqk, exp1_M]; dsimp only at hsum_le ⊢; split_ifs <;> omega
      exact Nat.eq_zero_of_le_zero h0
  have hp_last : sched.start ⟨0, by decide⟩ = 2 := by
    have hk : 21 < ord.length := by omega
    have hge2 : 2 ≤ sched.start ⟨0, by decide⟩ := by
      by_contra hlt2
      let t' := sched.start ⟨0, by decide⟩ + 1
      have hmem := (Schedule.isFeasible_iff.mp hfeas) t'
      rw [Schedule.memAt_def, exp1_M] at hmem
      have hne : (⟨0, by decide⟩ : Fin exp1Instance.n) ≠ ord[0]'(by omega) := fun h ↦ by
        have h1 := congrArg Fin.val h; rw [hget_lt 0 (by omega) (by omega)] at h1
        dsimp only at h1; omega
      have hsum := Finset.sum_le_sum_of_subset
        (f := fun i : Fin exp1Instance.n ↦
          if sched.start i < t' ∧ t' ≤ sched.start i + (exp1Instance.req i).o then
            (exp1Instance.req i).s + (t' - sched.start i) else 0)
        (Finset.subset_univ ({⟨0, by decide⟩, ord[0]'(by omega)} : Finset (Fin exp1Instance.n)))
      rw [Finset.sum_pair hne] at hsum
      have hp1 := hp_lt 0 (by omega) (by omega)
      have hreq1 := exp1_req_pos (ord[0]'(by omega))
        (by rw [hget_lt 0 (by omega) (by omega)]; omega)
      have hterm0 :
          (if sched.start ⟨0, by decide⟩ < t' ∧
              t' ≤ sched.start ⟨0, by decide⟩ + (exp1Instance.req ⟨0, by decide⟩).o then
            (exp1Instance.req ⟨0, by decide⟩).s + (t' - sched.start ⟨0, by decide⟩)
          else 0) = 64 := by
        rw [exp1_req_zero]; dsimp only [t']; split_ifs <;> omega
      have hterm1 :
          (if sched.start (ord[0]'(by omega)) < t' ∧
              t' ≤ sched.start (ord[0]'(by omega)) + (exp1Instance.req (ord[0]'(by omega))).o then
            (exp1Instance.req (ord[0]'(by omega))).s + (t' - sched.start (ord[0]'(by omega)))
          else 0) = 1 + t' := by
        rw [hp1, hreq1]; dsimp only [t']; split_ifs <;> omega
      rw [hterm0, hterm1] at hsum; dsimp only [t'] at hsum hmem; omega
    have hle2 : sched.start (ord[21]'hk) ≤ 2 := by
      refine hle_spec 21 hk 2 (fun j hj ↦ by rw [hp_lt j (hj.trans hk) hj]; omega) (fun t' ↦ ?_)
      rw [hget_last hk, exp1_req_zero, exp1_M]
      by_cases ht' : 2 < t' ∧ t' ≤ 3
      · have hzero :
            (∑ j : Fin 21,
              let r := ord[j.1]'(j.2.trans hk)
              let p := sched.start r
              if p < t' ∧ t' ≤ p + (exp1Instance.req r).o then
                (exp1Instance.req r).s + (t' - p) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hpj := hp_lt j.1 (j.2.trans hk) j.2
          have hreqj := exp1_req_pos (ord[j.1]'(j.2.trans hk))
            (by rw [hget_lt j.1 (j.2.trans hk) j.2]; omega)
          dsimp only; rw [hpj, hreqj]; dsimp only; simp only [ite_eq_right_iff]; intro h; omega
        dsimp only at hzero ⊢; rw [hzero, zero_add]; split_ifs <;> omega
      · dsimp only
        have hnot : ¬ (2 < t' ∧ t' ≤ 2 + 1) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, add_zero]
        calc _ ≤ ∑ _j : Fin 21, 3 := Finset.sum_le_sum fun j _ ↦ by
              have hpj := hp_lt j.1 (j.2.trans hk) j.2
              have hreqj := exp1_req_pos (ord[j.1]'(j.2.trans hk))
                (by rw [hget_lt j.1 (j.2.trans hk) j.2]; omega)
              rw [hpj, hreqj]; dsimp only; split_ifs <;> omega
          _ ≤ 64 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; decide
    rw [hget_last hk] at hle2; omega
  rw [Schedule.tel_def]
  have hterm : ∀ i : Fin exp1Instance.n, sched.completionTime i = if i.1 = 0 then 3 else 2 := by
    intro i; rw [Schedule.completionTime_apply]; have hi_lt : i.1 < 22 := i.2
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by decide⟩ := Fin.ext hi0; rw [hi, hp_last, exp1_req_zero]; simp
    · have hk : i.1 - 1 < ord.length := by omega
      have hordi : ord[i.1 - 1]'hk = i := Fin.ext (by rw [hget_lt _ hk (by omega)]; omega)
      have hpi : sched.start i = 0 := hordi ▸ hp_lt (i.1 - 1) hk (by omega)
      rw [hpi, exp1_req_pos i hi0]; simp [hi0]
  calc ∑ i : Fin exp1Instance.n, sched.completionTime i
      = ∑ i : Fin exp1Instance.n, if i.1 = 0 then 3 else 2 :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = 45 := by decide

/-! ### Example 2 (`appendalg.tex`, `\label{exp2}`) -/

/-- Pure algebraic two-batch ordering comparison: ordering batch 1 before batch 2 achieves strictly
smaller TEL than ordering batch 2 before batch 1 iff $o_1 / n_1 < o_2 / n_2$. -/
theorem exp2_batch_order_iff {o₁ n₁ o₂ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    o₁ * n₁ + o₂ * n₂ + o₁ * n₂ < o₁ * n₁ + o₂ * n₂ + o₂ * n₁ ↔
      (o₁ : ℝ) / (n₁ : ℝ) < (o₂ : ℝ) / (n₂ : ℝ) := by
  have hn₁' : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂' : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  rw [div_lt_div_iff₀ hn₁' hn₂']
  constructor
  · intro h; have hlt : o₁ * n₂ < o₂ * n₁ := by omega
    exact_mod_cast hlt
  · intro h; have hlt : o₁ * n₂ < o₂ * n₁ := by exact_mod_cast h
    omega

/-- Two-batch homogeneous instance with `n₁` requests of `(s₁, o₁)` followed by `n₂` requests of
`(s₂, o₂)` and KV-cache capacity `M`. -/
def exp2Instance (s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ) : Instance :=
  ⟨n₁ + n₂, fun i ↦ if i.1 < n₁ then ⟨s₁, o₁⟩ else ⟨s₂, o₂⟩, M⟩

/-- Definitional unfolding of `exp2Instance`. -/
lemma exp2Instance_def (s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ) :
    exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M =
      ⟨n₁ + n₂, fun i ↦ if i.1 < n₁ then ⟨s₁, o₁⟩ else ⟨s₂, o₂⟩, M⟩ := by
  rfl

/-- Batch 1 index set `{i | i < n₁}` in `exp2Instance`. -/
def exp2Batch1 (s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ) : Finset (Fin (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).n) :=
  Finset.univ.filter fun i ↦ i.1 < n₁

/-- Batch 2 index set `{i | ¬ (i < n₁)}` in `exp2Instance`. -/
def exp2Batch2 (s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ) : Finset (Fin (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).n) :=
  Finset.univ.filter fun i ↦ ¬ (i.1 < n₁)

/-- `exp2Instance` is valid when `1 ≤ s₁, o₁, s₂, o₂`, `0 < n₁, n₂`, and each batch fits in `M`. -/
theorem exp2Instance_isValid {s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ}
    (hs₁ : 1 ≤ s₁) (ho₁ : 1 ≤ o₁) (hn₁ : 0 < n₁)
    (hs₂ : 1 ≤ s₂) (ho₂ : 1 ≤ o₂) (hn₂ : 0 < n₂)
    (hM₁ : n₁ * (s₁ + o₁) ≤ M) (hM₂ : n₂ * (s₂ + o₂) ≤ M) :
    (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).IsValid := by
  rw [Instance.isValid_iff, exp2Instance_def]
  have h1 : s₁ + o₁ ≤ n₁ * (s₁ + o₁) := Nat.le_mul_of_pos_left _ hn₁
  have h2 : s₂ + o₂ ≤ n₂ * (s₂ + o₂) := Nat.le_mul_of_pos_left _ hn₂
  dsimp only
  refine ⟨by omega, fun i ↦ ?_⟩
  split_ifs
  · dsimp only; exact ⟨hs₁, ho₁, by omega⟩
  · dsimp only; exact ⟨hs₂, ho₂, by omega⟩

/-- Schedule running batch 1 at `t = 0` and batch 2 at `t = o₁` in `exp2Instance`. -/
def exp2Batch1FirstSchedule (s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ) :
    Schedule (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M) :=
  ⟨fun i ↦ if i.1 < n₁ then 0 else o₁⟩

/-- Schedule running batch 2 at `t = 0` and batch 1 at `t = o₂` in `exp2Instance`. -/
def exp2Batch2FirstSchedule (s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ) :
    Schedule (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M) :=
  ⟨fun i ↦ if i.1 < n₁ then o₂ else 0⟩

private lemma card_exp2Batch1 (s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ) :
    (exp2Batch1 s₁ o₁ n₁ s₂ o₂ n₂ M).card = n₁ := by
  rw [exp2Batch1]
  have hbij : (Finset.univ.filter fun i : Fin (n₁ + n₂) ↦ i.1 < n₁).card =
      (Finset.range n₁).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro a _ b _ h; exact Fin.ext h
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
  exact hbij.trans (Finset.card_range n₁)

private lemma card_exp2Batch2 (s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ) :
    (exp2Batch2 s₁ o₁ n₁ s₂ o₂ n₂ M).card = n₂ := by
  rw [exp2Batch2]
  have hbij : (Finset.univ.filter fun i : Fin (n₁ + n₂) ↦ ¬ (i.1 < n₁)).card =
      (Finset.range n₂).card := by
    refine Finset.card_bij (fun i _ ↦ i.1 - n₁) ?_ ?_ ?_
    · intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      refine ⟨⟨n₁ + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
  exact hbij.trans (Finset.card_range n₂)

/-- `exp2Batch1FirstSchedule` is feasible whenever `n₁ * (s₁ + o₁) ≤ M` and `n₂ * (s₂ + o₂) ≤ M`. -/
theorem exp2Batch1FirstSchedule_isFeasible {s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ}
    (hM₁ : n₁ * (s₁ + o₁) ≤ M) (hM₂ : n₂ * (s₂ + o₂) ≤ M) :
    (exp2Batch1FirstSchedule s₁ o₁ n₁ s₂ o₂ n₂ M).IsFeasible := by
  rw [Schedule.isFeasible_iff]
  intro t
  rw [Schedule.memAt_def, exp2Batch1FirstSchedule]
  have hmem_le :
      (∑ i : Fin (n₁ + n₂),
        if (if i.1 < n₁ then 0 else o₁) < t ∧
            t ≤ (if i.1 < n₁ then 0 else o₁) +
              (if i.1 < n₁ then (⟨s₁, o₁⟩ : Request) else ⟨s₂, o₂⟩).o then
          (if i.1 < n₁ then (⟨s₁, o₁⟩ : Request) else ⟨s₂, o₂⟩).s +
            (t - if i.1 < n₁ then 0 else o₁)
        else 0) ≤ M := by
    by_cases ht : t ≤ o₁
    · calc _ ≤ ∑ i : Fin (n₁ + n₂), if i.1 < n₁ then s₁ + o₁ else 0 :=
            Finset.sum_le_sum fun i _ ↦ by
              by_cases hi : i.1 < n₁ <;> simp only [hi, ↓reduceIte] <;> split_ifs <;> omega
        _ = (exp2Batch1 s₁ o₁ n₁ s₂ o₂ n₂ M).card * (s₁ + o₁) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
        _ ≤ M := by rw [card_exp2Batch1]; exact hM₁
    · calc _ ≤ ∑ i : Fin (n₁ + n₂), if ¬ (i.1 < n₁) then s₂ + o₂ else 0 :=
            Finset.sum_le_sum fun i _ ↦ by
              by_cases hi : i.1 < n₁ <;> simp only [hi, ↓reduceIte, not_true_eq_false,
                not_false_eq_true] <;> split_ifs <;> omega
        _ = (exp2Batch2 s₁ o₁ n₁ s₂ o₂ n₂ M).card * (s₂ + o₂) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
        _ ≤ M := by rw [card_exp2Batch2]; exact hM₂
  exact hmem_le

/-- `exp2Batch2FirstSchedule` is feasible whenever `n₁ * (s₁ + o₁) ≤ M` and `n₂ * (s₂ + o₂) ≤ M`. -/
theorem exp2Batch2FirstSchedule_isFeasible {s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ}
    (hM₁ : n₁ * (s₁ + o₁) ≤ M) (hM₂ : n₂ * (s₂ + o₂) ≤ M) :
    (exp2Batch2FirstSchedule s₁ o₁ n₁ s₂ o₂ n₂ M).IsFeasible := by
  rw [Schedule.isFeasible_iff]
  intro t
  rw [Schedule.memAt_def, exp2Batch2FirstSchedule]
  have hmem_le :
      (∑ i : Fin (n₁ + n₂),
        if (if i.1 < n₁ then o₂ else 0) < t ∧
            t ≤ (if i.1 < n₁ then o₂ else 0) +
              (if i.1 < n₁ then (⟨s₁, o₁⟩ : Request) else ⟨s₂, o₂⟩).o then
          (if i.1 < n₁ then (⟨s₁, o₁⟩ : Request) else ⟨s₂, o₂⟩).s +
            (t - if i.1 < n₁ then o₂ else 0)
        else 0) ≤ M := by
    by_cases ht : t ≤ o₂
    · calc _ ≤ ∑ i : Fin (n₁ + n₂), if ¬ (i.1 < n₁) then s₂ + o₂ else 0 :=
            Finset.sum_le_sum fun i _ ↦ by
              by_cases hi : i.1 < n₁ <;> simp only [hi, ↓reduceIte, not_true_eq_false,
                not_false_eq_true] <;> split_ifs <;> omega
        _ = (exp2Batch2 s₁ o₁ n₁ s₂ o₂ n₂ M).card * (s₂ + o₂) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
        _ ≤ M := by rw [card_exp2Batch2]; exact hM₂
    · calc _ ≤ ∑ i : Fin (n₁ + n₂), if i.1 < n₁ then s₁ + o₁ else 0 :=
            Finset.sum_le_sum fun i _ ↦ by
              by_cases hi : i.1 < n₁ <;> simp only [hi, ↓reduceIte] <;> split_ifs <;> omega
        _ = (exp2Batch1 s₁ o₁ n₁ s₂ o₂ n₂ M).card * (s₁ + o₁) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
        _ ≤ M := by rw [card_exp2Batch1]; exact hM₁
  exact hmem_le

/-- Exact TEL of running batch 1 before batch 2 in `exp2Instance`:
$o_1 n_1 + o_2 n_2 + o_1 n_2$. -/
theorem exp2Batch1FirstSchedule_tel (s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ) :
    (exp2Batch1FirstSchedule s₁ o₁ n₁ s₂ o₂ n₂ M).tel = o₁ * n₁ + o₂ * n₂ + o₁ * n₂ := by
  rw [Schedule.tel_def, exp2Batch1FirstSchedule]
  have heq : (∑ i : Fin (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).n,
      (⟨fun i ↦ if i.1 < n₁ then 0 else o₁⟩ :
        Schedule (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M)).completionTime i) =
      ∑ i : Fin (n₁ + n₂), ((if i.1 < n₁ then 0 else o₁) + if i.1 < n₁ then o₁ else o₂) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Schedule.completionTime_apply]
    change (if i.1 < n₁ then 0 else o₁) +
      (if i.1 < n₁ then (⟨s₁, o₁⟩ : Request) else ⟨s₂, o₂⟩).o = _
    split_ifs <;> rfl
  rw [heq, Fin.sum_univ_add]
  have h1 : (∑ i : Fin n₁,
      ((if (Fin.castAdd n₂ i).1 < n₁ then 0 else o₁) +
        if (Fin.castAdd n₂ i).1 < n₁ then o₁ else o₂)) = n₁ * o₁ := by
    calc _ = ∑ _i : Fin n₁, o₁ := Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      _ = n₁ * o₁ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : (∑ i : Fin n₂,
      ((if (Fin.natAdd n₁ i).1 < n₁ then 0 else o₁) +
        if (Fin.natAdd n₁ i).1 < n₁ then o₁ else o₂)) = n₂ * (o₁ + o₂) := by
    calc _ = ∑ _i : Fin n₂, (o₁ + o₂) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hnot : ¬ (n₁ + i.1 < n₁) := by omega
            simp [hnot]
      _ = n₂ * (o₁ + o₂) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h1, h2]
  ring

/-- Exact TEL of running batch 2 before batch 1 in `exp2Instance`:
$o_1 n_1 + o_2 n_2 + o_2 n_1$. -/
theorem exp2Batch2FirstSchedule_tel (s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ) :
    (exp2Batch2FirstSchedule s₁ o₁ n₁ s₂ o₂ n₂ M).tel = o₁ * n₁ + o₂ * n₂ + o₂ * n₁ := by
  rw [Schedule.tel_def, exp2Batch2FirstSchedule]
  have heq : (∑ i : Fin (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).n,
      (⟨fun i ↦ if i.1 < n₁ then o₂ else 0⟩ :
        Schedule (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M)).completionTime i) =
      ∑ i : Fin (n₁ + n₂), ((if i.1 < n₁ then o₂ else 0) + if i.1 < n₁ then o₁ else o₂) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Schedule.completionTime_apply]
    change (if i.1 < n₁ then o₂ else 0) +
      (if i.1 < n₁ then (⟨s₁, o₁⟩ : Request) else ⟨s₂, o₂⟩).o = _
    split_ifs <;> rfl
  rw [heq, Fin.sum_univ_add]
  have h1 : (∑ i : Fin n₁,
      ((if (Fin.castAdd n₂ i).1 < n₁ then o₂ else 0) +
        if (Fin.castAdd n₂ i).1 < n₁ then o₁ else o₂)) = n₁ * (o₂ + o₁) := by
    calc _ = ∑ _i : Fin n₁, (o₂ + o₁) := Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      _ = n₁ * (o₂ + o₁) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : (∑ i : Fin n₂,
      ((if (Fin.natAdd n₁ i).1 < n₁ then o₂ else 0) +
        if (Fin.natAdd n₁ i).1 < n₁ then o₁ else o₂)) = n₂ * o₂ := by
    calc _ = ∑ _i : Fin n₂, o₂ :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hnot : ¬ (n₁ + i.1 < n₁) := by omega
            simp [hnot]
      _ = n₂ * o₂ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h1, h2]
  ring

/-- Exact $F$-metric values for the two homogeneous batches in `exp2Instance`. -/
theorem exp2_fMetric_values {s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).fMetric (exp2Batch1 s₁ o₁ n₁ s₂ o₂ n₂ M) =
      (o₁ : ℝ) / (n₁ : ℝ) ∧
    (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).fMetric (exp2Batch2 s₁ o₁ n₁ s₂ o₂ n₂ M) =
      (o₂ : ℝ) / (n₂ : ℝ) := by
  have hsum1 : (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).sumOutput (exp2Batch1 s₁ o₁ n₁ s₂ o₂ n₂ M) =
      n₁ * o₁ := by
    rw [Instance.sumOutput_def]
    calc ∑ i ∈ exp2Batch1 s₁ o₁ n₁ s₂ o₂ n₂ M, ((exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).req i).o
        = ∑ _i ∈ exp2Batch1 s₁ o₁ n₁ s₂ o₂ n₂ M, o₁ :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hlt : i.1 < n₁ := (Finset.mem_filter.mp hi).2
            change (if i.1 < n₁ then (⟨s₁, o₁⟩ : Request) else ⟨s₂, o₂⟩).o = o₁
            simp [hlt]
      _ = n₁ * o₁ := by rw [Finset.sum_const, smul_eq_mul, card_exp2Batch1]
  have hsum2 : (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).sumOutput (exp2Batch2 s₁ o₁ n₁ s₂ o₂ n₂ M) =
      n₂ * o₂ := by
    rw [Instance.sumOutput_def]
    calc ∑ i ∈ exp2Batch2 s₁ o₁ n₁ s₂ o₂ n₂ M, ((exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).req i).o
        = ∑ _i ∈ exp2Batch2 s₁ o₁ n₁ s₂ o₂ n₂ M, o₂ :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hnot : ¬ (i.1 < n₁) := (Finset.mem_filter.mp hi).2
            change (if i.1 < n₁ then (⟨s₁, o₁⟩ : Request) else ⟨s₂, o₂⟩).o = o₂
            simp [hnot]
      _ = n₂ * o₂ := by rw [Finset.sum_const, smul_eq_mul, card_exp2Batch2]
  have hn₁' : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn₁)
  have hn₂' : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn₂)
  constructor
  · rw [Instance.fMetric_def, hsum1, card_exp2Batch1]; push_cast; field_simp [hn₁']
  · rw [Instance.fMetric_def, hsum2, card_exp2Batch2]; push_cast; field_simp [hn₂']

/-- In the two-batch homogeneous instance `exp2Instance`, scheduling batch 1 before batch 2
achieves strictly smaller TEL than scheduling batch 2 before batch 1 if and only if
$F(\text{Batch 1}) < F(\text{Batch 2})$. -/
theorem exp2_fMetric_comparison {s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (exp2Batch1FirstSchedule s₁ o₁ n₁ s₂ o₂ n₂ M).tel <
      (exp2Batch2FirstSchedule s₁ o₁ n₁ s₂ o₂ n₂ M).tel ↔
      (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).fMetric (exp2Batch1 s₁ o₁ n₁ s₂ o₂ n₂ M) <
        (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).fMetric (exp2Batch2 s₁ o₁ n₁ s₂ o₂ n₂ M) := by
  rw [exp2Batch1FirstSchedule_tel, exp2Batch2FirstSchedule_tel,
    (exp2_fMetric_values hn₁ hn₂).1, (exp2_fMetric_values hn₁ hn₂).2]
  exact exp2_batch_order_iff hn₁ hn₂

/-- In the two-batch homogeneous instance `exp2Instance`, scheduling batch 1 before batch 2
achieves TEL no worse than scheduling batch 2 before batch 1 if and only if
$F(\text{Batch 1}) \le F(\text{Batch 2})$. -/
theorem exp2_fMetric_comparison_le {s₁ o₁ n₁ s₂ o₂ n₂ M : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (exp2Batch1FirstSchedule s₁ o₁ n₁ s₂ o₂ n₂ M).tel ≤
      (exp2Batch2FirstSchedule s₁ o₁ n₁ s₂ o₂ n₂ M).tel ↔
      (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).fMetric (exp2Batch1 s₁ o₁ n₁ s₂ o₂ n₂ M) ≤
        (exp2Instance s₁ o₁ n₁ s₂ o₂ n₂ M).fMetric (exp2Batch2 s₁ o₁ n₁ s₂ o₂ n₂ M) := by
  rw [exp2Batch1FirstSchedule_tel, exp2Batch2FirstSchedule_tel,
    (exp2_fMetric_values hn₁ hn₂).1, (exp2_fMetric_values hn₁ hn₂).2,
    div_le_div_iff₀ (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)]
  constructor
  · intro h
    exact_mod_cast (show o₁ * n₂ ≤ o₂ * n₁ by omega)
  · intro h
    have hle : o₁ * n₂ ≤ o₂ * n₁ := by exact_mod_cast h
    omega

/-! ### Online Adversarial Arrival Model and Competitive Ratio Lower Bound (`Extension.tex`) -/

/-- A request arriving online at time `arr` with prefill size `s` and decode length `o`. -/
@[ext]
structure OnlineRequest where
  /-- Arrival time $a_i \in \mathbb{N}$ of the request. -/
  arr : ℕ
  /-- Prefill (input prompt) token length $s_i$. -/
  s : ℕ
  /-- Decode (output response) token length $o_i$. -/
  o : ℕ
  deriving DecidableEq, Repr

/-- An online LLM serving instance with `n` arriving requests and KV-cache capacity `M`. -/
structure OnlineInstance where
  /-- Number of requests $n$. -/
  n : ℕ
  /-- Request parameters `(arr, s, o)` for each $i \in \mathrm{Fin}\ n$. -/
  req : Fin n → OnlineRequest
  /-- KV-cache memory capacity $M$. -/
  M : ℕ

/-- An online instance is valid when $M > 0$ and every request has $1 \le s_i, o_i$ and
$s_i + o_i \le M$. -/
def OnlineInstance.IsValid (I : OnlineInstance) : Prop :=
  0 < I.M ∧ ∀ i : Fin I.n, 1 ≤ (I.req i).s ∧ 1 ≤ (I.req i).o ∧ (I.req i).s + (I.req i).o ≤ I.M

/-- Definitional unfolding of `OnlineInstance.IsValid`. -/
lemma OnlineInstance.isValid_def (I : OnlineInstance) :
    I.IsValid =
      (0 < I.M ∧ ∀ i : Fin I.n,
        1 ≤ (I.req i).s ∧ 1 ≤ (I.req i).o ∧ (I.req i).s + (I.req i).o ≤ I.M) := by
  rfl

/-- Equivalence characterization of `OnlineInstance.IsValid`. -/
@[grind =]
lemma OnlineInstance.isValid_iff {I : OnlineInstance} :
    I.IsValid ↔
      0 < I.M ∧ ∀ i : Fin I.n,
        1 ≤ (I.req i).s ∧ 1 ≤ (I.req i).o ∧ (I.req i).s + (I.req i).o ≤ I.M := by
  rfl

/-- Predicate expressing that every request in `I` has the same prefill length `s`. -/
def OnlineInstance.HasUniformPrefill (I : OnlineInstance) (s : ℕ) : Prop :=
  ∀ i : Fin I.n, (I.req i).s = s

/-- Definitional unfolding of `OnlineInstance.HasUniformPrefill`. -/
lemma OnlineInstance.hasUniformPrefill_def (I : OnlineInstance) (s : ℕ) :
    I.HasUniformPrefill s = (∀ i : Fin I.n, (I.req i).s = s) := by
  rfl

/-- An online schedule assigning each request `i` a start time `start i`. -/
@[ext]
structure OnlineSchedule (I : OnlineInstance) where
  /-- Start time $p_i \in \mathbb{N}$ of request $i$. -/
  start : Fin I.n → ℕ

/-- Causality of an online schedule: no request starts before its arrival time. -/
def OnlineSchedule.IsCausal {I : OnlineInstance} (sched : OnlineSchedule I) : Prop :=
  ∀ i : Fin I.n, (I.req i).arr ≤ sched.start i

/-- Definitional unfolding of `OnlineSchedule.IsCausal`. -/
lemma OnlineSchedule.isCausal_def {I : OnlineInstance} (sched : OnlineSchedule I) :
    sched.IsCausal = (∀ i : Fin I.n, (I.req i).arr ≤ sched.start i) := by
  rfl

/-- KV-cache memory used by an online schedule `sched` at discrete processing step `t`. -/
def OnlineSchedule.memAt {I : OnlineInstance} (sched : OnlineSchedule I) (t : ℕ) : ℕ :=
  ∑ i : Fin I.n,
    if sched.start i < t ∧ t ≤ sched.start i + (I.req i).o then
      (I.req i).s + (t - sched.start i)
    else 0

/-- Definitional unfolding of `OnlineSchedule.memAt`. -/
lemma OnlineSchedule.memAt_def {I : OnlineInstance} (sched : OnlineSchedule I) (t : ℕ) :
    sched.memAt t =
      ∑ i : Fin I.n,
        if sched.start i < t ∧ t ≤ sched.start i + (I.req i).o then
          (I.req i).s + (t - sched.start i)
        else 0 := by
  rfl

/-- Feasibility of an online schedule: causality plus KV-cache memory bound at every step `t`. -/
def OnlineSchedule.IsFeasible {I : OnlineInstance} (sched : OnlineSchedule I) : Prop :=
  sched.IsCausal ∧ ∀ t : ℕ, sched.memAt t ≤ I.M

/-- Definitional unfolding of `OnlineSchedule.IsFeasible`. -/
lemma OnlineSchedule.isFeasible_def {I : OnlineInstance} (sched : OnlineSchedule I) :
    sched.IsFeasible = (sched.IsCausal ∧ ∀ t : ℕ, sched.memAt t ≤ I.M) := by
  rfl

/-- Total end-to-end latency (flow time) $\sum_i (p_i + o_i - a_i)$ of an online schedule. -/
def OnlineSchedule.tel {I : OnlineInstance} (sched : OnlineSchedule I) : ℕ :=
  ∑ i : Fin I.n, (sched.start i + (I.req i).o - (I.req i).arr)

/-- Definitional unfolding of `OnlineSchedule.tel`. -/
lemma OnlineSchedule.tel_def {I : OnlineInstance} (sched : OnlineSchedule I) :
    sched.tel = ∑ i : Fin I.n, (sched.start i + (I.req i).o - (I.req i).arr) := by
  rfl

/-- Offline optimal total end-to-end latency for an `OnlineInstance`. -/
noncomputable def OnlineInstance.optTel (I : OnlineInstance) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ∃ sched : OnlineSchedule I, sched.IsFeasible ∧ sched.tel = k then
    Nat.find h
  else 0

/-- Every feasible online schedule has TEL at least `I.optTel`. -/
theorem OnlineInstance.optTel_le_tel {I : OnlineInstance} (sched : OnlineSchedule I)
    (h : sched.IsFeasible) : I.optTel ≤ sched.tel := by
  classical
  have hex : ∃ k : ℕ, ∃ s : OnlineSchedule I, s.IsFeasible ∧ s.tel = k := ⟨sched.tel, sched, h, rfl⟩
  change (if h' : ∃ k : ℕ, ∃ s : OnlineSchedule I, s.IsFeasible ∧ s.tel = k then
    Nat.find h' else 0) ≤ _
  split_ifs
  exact Nat.find_min' hex ⟨sched, h, rfl⟩

/-- A deterministic causal (non-anticipative) online scheduling algorithm:
1. It produces a feasible schedule on every valid `OnlineInstance`.
2. (Prefix causality / non-anticipation) Whenever two valid instances `I₁`, `I₂` share the same
   capacity `M` and have identical prefixes of requests arriving at or before time `T` (via an
   order-preserving bijection on arrived indices), the algorithm's admission decisions at times
   `≤ T` coincide on those requests. -/
def IsCausalOnlineAlg (alg : (I : OnlineInstance) → OnlineSchedule I) : Prop :=
  (∀ I : OnlineInstance, I.IsValid → (alg I).IsFeasible) ∧
  ∀ (I₁ I₂ : OnlineInstance) (T : ℕ),
    I₁.IsValid → I₂.IsValid → I₁.M = I₂.M →
    ∀ e : {i : Fin I₁.n // (I₁.req i).arr ≤ T} ≃ {j : Fin I₂.n // (I₂.req j).arr ≤ T},
      (∀ x, I₂.req (e x).1 = I₁.req x.1) →
      (∀ x y, x.1 < y.1 ↔ (e x).1 < (e y).1) →
      ∀ x, ((alg I₁).start x.1 ≤ T ↔ (alg I₂).start (e x).1 ≤ T) ∧
        ((alg I₁).start x.1 ≤ T → (alg I₂).start (e x).1 = (alg I₁).start x.1)

/-- Definitional unfolding of `IsCausalOnlineAlg`. -/
lemma isCausalOnlineAlg_def (alg : (I : OnlineInstance) → OnlineSchedule I) :
    IsCausalOnlineAlg alg =
      ((∀ I : OnlineInstance, I.IsValid → (alg I).IsFeasible) ∧
      ∀ (I₁ I₂ : OnlineInstance) (T : ℕ),
        I₁.IsValid → I₂.IsValid → I₁.M = I₂.M →
        ∀ e : {i : Fin I₁.n // (I₁.req i).arr ≤ T} ≃ {j : Fin I₂.n // (I₂.req j).arr ≤ T},
          (∀ x, I₂.req (e x).1 = I₁.req x.1) →
          (∀ x y, x.1 < y.1 ↔ (e x).1 < (e y).1) →
          ∀ x, ((alg I₁).start x.1 ≤ T ↔ (alg I₂).start (e x).1 ≤ T) ∧
            ((alg I₁).start x.1 ≤ T → (alg I₂).start (e x).1 = (alg I₁).start x.1)) := by
  rfl

/-! #### Non-Vacuity Witness: Deterministic Online Sequential FCFS Admission -/

/-- Arrival-time-then-index total order on requests of an `OnlineInstance`. -/
private def onlineArrLe (I : OnlineInstance) (a b : Fin I.n) : Prop :=
  (I.req a).arr < (I.req b).arr ∨ ((I.req a).arr = (I.req b).arr ∧ a ≤ b)

private instance instDecidableRelOnlineArrLe (I : OnlineInstance) :
    DecidableRel (onlineArrLe I) :=
  fun _ _ ↦ by unfold onlineArrLe; infer_instance

private instance instStdTotalOnlineArrLe (I : OnlineInstance) : Std.Total (onlineArrLe I) where
  total a b := by
    rcases lt_trichotomy (I.req a).arr (I.req b).arr with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)

private instance instIsTransOnlineArrLe (I : OnlineInstance) :
    IsTrans (Fin I.n) (onlineArrLe I) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, a1⟩ <;> rcases hbc with h2 | ⟨h2, a2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, a1.trans a2⟩

private instance instStdAntisymmOnlineArrLe (I : OnlineInstance) :
    Std.Antisymm (onlineArrLe I) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, a1⟩ <;> rcases hba with h2 | ⟨h2, a2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h2 (ne_of_gt h1)
    · exact absurd h1 (ne_of_gt h2)
    · exact le_antisymm a1 a2

private def seqLookup {n : ℕ} : List (Fin n × ℕ) → Fin n → ℕ
  | [], _ => 0
  | (r, t) :: tl, i => if r = i then t else seqLookup tl i

private def seqFCFSAssign (I : OnlineInstance) (freeAt : ℕ) :
    List (Fin I.n) → List (Fin I.n × ℕ)
  | [] => []
  | r :: rest =>
      let st := max freeAt (I.req r).arr
      (r, st) :: seqFCFSAssign I (st + (I.req r).o) rest

private def onlineSeqFCFS (I : OnlineInstance) : OnlineSchedule I :=
  ⟨seqLookup (seqFCFSAssign I 0 (Finset.univ.sort (onlineArrLe I)))⟩

private lemma seqFCFSAssign_spec (I : OnlineInstance) :
    ∀ (ord : List (Fin I.n)) (freeAt : ℕ),
      ord.Nodup →
      let pairs := seqFCFSAssign I freeAt ord
      pairs.map Prod.fst = ord ∧
      (∀ rp ∈ pairs, max freeAt (I.req rp.1).arr ≤ rp.2) ∧
      pairs.Pairwise (fun a b ↦ a.2 + (I.req a.1).o ≤ b.2)
  | [], _, _ => ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | r :: rest, freeAt, hnd => by
    rw [List.nodup_cons] at hnd
    set st := max freeAt (I.req r).arr
    obtain ⟨hmap, hge, hpw⟩ := seqFCFSAssign_spec I rest (st + (I.req r).o) hnd.2
    refine ⟨?_, fun rp hrp ↦ ?_, ?_⟩
    · rw [seqFCFSAssign, List.map_cons]; exact congrArg (r :: ·) hmap
    · rcases List.mem_cons.mp hrp with rfl | htl
      · exact le_rfl
      · have h1 := hge rp htl
        have h2 : freeAt ≤ st + (I.req r).o := (le_max_left _ _).trans (Nat.le_add_right _ _)
        exact max_le (h2.trans ((le_max_left _ _).trans h1)) ((le_max_right _ _).trans h1)
    · rw [seqFCFSAssign, List.pairwise_cons]
      exact ⟨fun b hb ↦ (le_max_left _ _).trans (hge b hb), hpw⟩

private lemma seqLookup_of_mem {n : ℕ} {pairs : List (Fin n × ℕ)}
    (hnd : (pairs.map Prod.fst).Nodup) {r : Fin n} {t : ℕ} (hmem : (r, t) ∈ pairs) :
    seqLookup pairs r = t := by
  induction pairs with
  | nil => exact absurd hmem List.not_mem_nil
  | cons hd tl ih =>
    rcases hd with ⟨r₀, t₀⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with h | htl
    · injection h with hr ht; subst hr; subst ht; simp [seqLookup]
    · have hne : r₀ ≠ r := fun heq ↦ hnd.1 (heq ▸ List.mem_map.mpr ⟨(r, t), htl, rfl⟩)
      simp only [seqLookup, hne, ↓reduceIte]
      exact ih hnd.2 htl

private lemma seqFCFSAssign_append_prefix (I : OnlineInstance) :
    ∀ (pre suf : List (Fin I.n)) (freeAt : ℕ),
      ∃ f', seqFCFSAssign I freeAt (pre ++ suf) =
        seqFCFSAssign I freeAt pre ++ seqFCFSAssign I f' suf
  | [], _, freeAt => ⟨freeAt, rfl⟩
  | r :: rest, suf, freeAt => by
    let f₀ := max freeAt (I.req r).arr + (I.req r).o
    obtain ⟨f', hf'⟩ := seqFCFSAssign_append_prefix I rest suf f₀
    exact ⟨f', by simp [seqFCFSAssign, f₀, hf']⟩

private lemma seqFCFSAssign_corresp
    (I₁ I₂ : OnlineInstance) (T : ℕ)
    (e : {i : Fin I₁.n // (I₁.req i).arr ≤ T} ≃ {j : Fin I₂.n // (I₂.req j).arr ≤ T})
    (hreq : ∀ x, I₂.req (e x).1 = I₁.req x.1) :
    ∀ (l : List {i : Fin I₁.n // (I₁.req i).arr ≤ T}) (freeAt : ℕ),
      ∀ (x : {i : Fin I₁.n // (I₁.req i).arr ≤ T}) (t : ℕ),
        (x.1, t) ∈ seqFCFSAssign I₁ freeAt (l.map Subtype.val) ↔
        ((e x).1, t) ∈ seqFCFSAssign I₂ freeAt (l.map fun y ↦ (e y).1)
  | [], _, _, _ => by simp [seqFCFSAssign]
  | y :: rest, freeAt, x, t => by
    simp only [List.map_cons, seqFCFSAssign, List.mem_cons, hreq y, Prod.mk.injEq]
    constructor
    · rintro (⟨hxy, rfl⟩ | htl)
      · left; exact ⟨by rw [Subtype.ext hxy], rfl⟩
      · right; exact (seqFCFSAssign_corresp I₁ I₂ T e hreq rest _ x t).mp htl
    · rintro (⟨hxy, rfl⟩ | htl)
      · left; exact ⟨congrArg Subtype.val (e.injective (Subtype.ext hxy)), rfl⟩
      · right; exact (seqFCFSAssign_corresp I₁ I₂ T e hreq rest _ x t).mpr htl

private lemma pairwise_split_at_T (I : OnlineInstance) (T : ℕ) :
    ∀ L : List (Fin I.n), L.Pairwise (onlineArrLe I) →
      ∃ pre suf : List (Fin I.n),
        L = pre ++ suf ∧
        (∀ r ∈ pre, (I.req r).arr ≤ T) ∧
        (∀ r ∈ suf, T < (I.req r).arr)
  | [], _ => ⟨[], [], rfl, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  | a :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    by_cases ha : (I.req a).arr ≤ T
    · obtain ⟨pre, suf, hsp, hpre, hsuf⟩ := pairwise_split_at_T I T rest hpw.2
      refine ⟨a :: pre, suf, by rw [hsp]; rfl, fun r hr ↦ ?_, hsuf⟩
      rcases List.mem_cons.mp hr with rfl | h
      · exact ha
      · exact hpre r h
    · refine ⟨[], a :: rest, rfl, fun _ h ↦ absurd h List.not_mem_nil, fun r hr ↦ ?_⟩
      rcases List.mem_cons.mp hr with rfl | h
      · omega
      · rcases hpw.1 r h with hlt | ⟨heq, _⟩ <;> omega

/-- Helper: if at every step `t` at most one request is active, `sched.memAt t ≤ I.M`. -/
private lemma onlineMemAt_le_of_at_most_one_active {I : OnlineInstance} (hI : I.IsValid)
    (sched : OnlineSchedule I)
    (huniq : ∀ t : ℕ, ∀ i j : Fin I.n,
      (sched.start i < t ∧ t ≤ sched.start i + (I.req i).o) →
      (sched.start j < t ∧ t ≤ sched.start j + (I.req j).o) → j = i) :
    ∀ t : ℕ, sched.memAt t ≤ I.M := by
  intro t; rw [OnlineSchedule.memAt_def]
  by_cases hex : ∃ i : Fin I.n, sched.start i < t ∧ t ≤ sched.start i + (I.req i).o
  · obtain ⟨i₀, hi₀⟩ := hex
    have hsum : (∑ i : Fin I.n,
        if sched.start i < t ∧ t ≤ sched.start i + (I.req i).o then
          (I.req i).s + (t - sched.start i) else 0) = (I.req i₀).s + (t - sched.start i₀) := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro j _ hne; simp only [ite_eq_right_iff]; intro h; exact absurd (huniq t i₀ j hi₀ h) hne
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum]; have hpk := (hI.2 i₀).2.2; omega
  · push Not at hex
    have hzero : (∑ i : Fin I.n,
        if sched.start i < t ∧ t ≤ sched.start i + (I.req i).o then
          (I.req i).s + (t - sched.start i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [ite_eq_right_iff]; intro h; exact absurd h.2 (not_le.mpr (hex i h.1))
    rw [hzero]; exact Nat.zero_le _

/-- Non-vacuity witness for `IsCausalOnlineAlg`: deterministic online sequential FCFS admission
satisfies `IsCausalOnlineAlg`. -/
theorem onlineCausalAlg_nonvacuity_witness :
    ∃ alg : (I : OnlineInstance) → OnlineSchedule I, IsCausalOnlineAlg alg := by
  refine ⟨onlineSeqFCFS, ?_, ?_⟩
  · intro I hI
    set ord := Finset.univ.sort (onlineArrLe I)
    set pairs := seqFCFSAssign I 0 ord
    have hnd : ord.Nodup := Finset.sort_nodup _ _
    obtain ⟨hmap, hge, hpw⟩ := seqFCFSAssign_spec I ord 0 hnd
    have hnd_pairs : (pairs.map Prod.fst).Nodup := hmap ▸ hnd
    have hpair_mem : ∀ i : Fin I.n, (i, (onlineSeqFCFS I).start i) ∈ pairs := fun i ↦ by
      have hi : i ∈ pairs.map Prod.fst := by rw [hmap]; simp [ord, Finset.mem_sort]
      obtain ⟨⟨r, t⟩, hrt, hri⟩ := List.mem_map.mp hi
      dsimp only at hri; subst hri
      have hlook : (onlineSeqFCFS I).start r = t := seqLookup_of_mem hnd_pairs hrt
      rwa [hlook]
    refine ⟨fun i ↦ (le_max_right 0 _).trans (hge _ (hpair_mem i)),
      onlineMemAt_le_of_at_most_one_active hI (onlineSeqFCFS I) fun t i₀ j hi₀ hj ↦ ?_⟩
    by_contra hne
    obtain ⟨k₁, hk₁, heq₁⟩ := List.getElem_of_mem (hpair_mem i₀)
    obtain ⟨k₂, hk₂, heq₂⟩ := List.getElem_of_mem (hpair_mem j)
    have hk_ne : k₁ ≠ k₂ := fun hk ↦ by
      subst hk; exact hne (congrArg Prod.fst (heq₁.symm.trans heq₂)).symm
    have hpw' := List.pairwise_iff_getElem.mp hpw
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have h1 := hpw' k₁ k₂ hk₁ hk₂ hlt; rw [heq₁, heq₂] at h1; dsimp only at h1; omega
    · have h2 := hpw' k₂ k₁ hk₂ hk₁ hgt; rw [heq₁, heq₂] at h2; dsimp only at h2; omega
  · intro I₁ I₂ T _ _ _ e hreq hord x
    obtain ⟨pre₁, suf₁, hsplit₁, hpre₁, hsuf₁⟩ :=
      pairwise_split_at_T I₁ T (Finset.univ.sort (onlineArrLe I₁)) (Finset.pairwise_sort _ _)
    obtain ⟨pre₂, suf₂, hsplit₂, hpre₂, hsuf₂⟩ :=
      pairwise_split_at_T I₂ T (Finset.univ.sort (onlineArrLe I₂)) (Finset.pairwise_sort _ _)
    have hnd₁ : (Finset.univ.sort (onlineArrLe I₁)).Nodup := Finset.sort_nodup _ _
    have hnd₂ : (Finset.univ.sort (onlineArrLe I₂)).Nodup := Finset.sort_nodup _ _
    have hnd_pre₁ : pre₁.Nodup := (List.nodup_append.mp (hsplit₁ ▸ hnd₁)).1
    have hnd_pre₂ : pre₂.Nodup := (List.nodup_append.mp (hsplit₂ ▸ hnd₂)).1
    let lift₁ : List {i : Fin I₁.n // (I₁.req i).arr ≤ T} :=
      pre₁.attach.map fun ⟨r, hr⟩ ↦ ⟨r, hpre₁ r hr⟩
    have hlift_val : lift₁.map Subtype.val = pre₁ := by
      simp [lift₁, List.map_map, Function.comp_def]
    have hpre₂_eq : pre₂ = lift₁.map fun y ↦ (e y).1 := by
      have hnd_map : (lift₁.map fun y ↦ (e y).1).Nodup :=
        (List.Nodup.of_map Subtype.val (hlift_val ▸ hnd_pre₁)).map
          (fun _ _ h ↦ e.injective (Subtype.ext h))
      have hperm : pre₂.Perm (lift₁.map fun y ↦ (e y).1) := by
        refine (List.perm_ext_iff_of_nodup hnd_pre₂ hnd_map).mpr fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
        · let y : {j : Fin I₂.n // (I₂.req j).arr ≤ T} := ⟨j, hpre₂ j hj⟩
          have hx_mem : (e.symm y).1 ∈ pre₁ := by
            rcases List.mem_append.mp (by rw [← hsplit₁]; simp [Finset.mem_sort] :
              (e.symm y).1 ∈ pre₁ ++ suf₁) with h | h
            · exact h
            · exfalso; have := hsuf₁ _ h; have := (e.symm y).2; omega
          exact List.mem_map.mpr ⟨e.symm y,
            List.mem_map.mpr ⟨⟨(e.symm y).1, hx_mem⟩, List.mem_attach _ _, rfl⟩, by simp [y]⟩
        · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hj
          rcases List.mem_append.mp (by rw [← hsplit₂]; simp [Finset.mem_sort] :
            (e y).1 ∈ pre₂ ++ suf₂) with h | h
          · exact h
          · exfalso; have := hsuf₂ _ h; have := (e y).2; omega
      have hpw_pre₁ : pre₁.Pairwise (onlineArrLe I₁) :=
        (List.pairwise_append.mp (hsplit₁ ▸ Finset.pairwise_sort _ _)).1
      have hpw_pre₂ : pre₂.Pairwise (onlineArrLe I₂) :=
        (List.pairwise_append.mp (hsplit₂ ▸ Finset.pairwise_sort _ _)).1
      have hpw_map : (lift₁.map fun y ↦ (e y).1).Pairwise (onlineArrLe I₂) := by
        rw [List.pairwise_map]
        have hpw_lift : lift₁.Pairwise (fun a b ↦ onlineArrLe I₁ a.1 b.1) := by
          rw [← List.pairwise_map, hlift_val]; exact hpw_pre₁
        exact hpw_lift.imp fun {a b} hab ↦ by
          rcases hab with hlt | ⟨heq, hle⟩
          · exact Or.inl (by rw [hreq a, hreq b]; exact hlt)
          · refine Or.inr ⟨by rw [hreq a, hreq b]; exact heq, ?_⟩
            rcases eq_or_lt_of_le hle with h | h
            · rw [Subtype.ext h]
            · exact ((hord a b).mp h).le
      exact List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ antisymm) hpw_pre₂ hpw_map hperm
    have hx_pre₁ : x.1 ∈ pre₁ := by
      rcases List.mem_append.mp (by rw [← hsplit₁]; simp [Finset.mem_sort] :
        x.1 ∈ pre₁ ++ suf₁) with h | h
      · exact h
      · exfalso; have := hsuf₁ _ h; have := x.2; omega
    obtain ⟨f₁, hf₁⟩ := seqFCFSAssign_append_prefix I₁ pre₁ suf₁ 0
    obtain ⟨f₂, hf₂⟩ := seqFCFSAssign_append_prefix I₂ pre₂ suf₂ 0
    have hmem_pre₁ : x.1 ∈ (seqFCFSAssign I₁ 0 pre₁).map Prod.fst := by
      rw [(seqFCFSAssign_spec I₁ pre₁ 0 hnd_pre₁).1]; exact hx_pre₁
    obtain ⟨⟨r₁, t₁⟩, hrt₁, hri₁⟩ := List.mem_map.mp hmem_pre₁
    dsimp only at hri₁; subst hri₁
    have hrt₂ : ((e x).1, t₁) ∈ seqFCFSAssign I₂ 0 pre₂ := by
      rw [hpre₂_eq]
      exact (seqFCFSAssign_corresp I₁ I₂ T e hreq lift₁ 0 x t₁).mp (hlift_val.symm ▸ hrt₁)
    have hnd_p₁ :
        ((seqFCFSAssign I₁ 0 (Finset.univ.sort (onlineArrLe I₁))).map Prod.fst).Nodup := by
      rw [(seqFCFSAssign_spec I₁ _ 0 hnd₁).1]; exact hnd₁
    have hnd_p₂ :
        ((seqFCFSAssign I₂ 0 (Finset.univ.sort (onlineArrLe I₂))).map Prod.fst).Nodup := by
      rw [(seqFCFSAssign_spec I₂ _ 0 hnd₂).1]; exact hnd₂
    have hst₁ : (onlineSeqFCFS I₁).start x.1 = t₁ :=
      seqLookup_of_mem hnd_p₁ (by rw [hsplit₁, hf₁]; exact List.mem_append_left _ hrt₁)
    have hst₂ : (onlineSeqFCFS I₂).start (e x).1 = t₁ :=
      seqLookup_of_mem hnd_p₂ (by rw [hsplit₂, hf₂]; exact List.mem_append_left _ hrt₂)
    rw [hst₁, hst₂]
    exact ⟨Iff.rfl, fun _ ↦ rfl⟩

/-- For any valid online instance with at least one request, `0 < I.optTel`. -/
theorem OnlineInstance.optTel_pos {I : OnlineInstance} (hI : I.IsValid) (hn : 0 < I.n) :
    0 < I.optTel := by
  classical
  obtain ⟨alg, halg⟩ := onlineCausalAlg_nonvacuity_witness
  have hex : ∃ k : ℕ, ∃ sched : OnlineSchedule I, sched.IsFeasible ∧ sched.tel = k :=
    ⟨(alg I).tel, alg I, halg.1 I hI, rfl⟩
  obtain ⟨sched, hfeas, htel⟩ := Nat.find_spec hex
  have heq : I.optTel = Nat.find hex := by
    change (if h' : ∃ k : ℕ, ∃ s : OnlineSchedule I, s.IsFeasible ∧ s.tel = k then
      Nat.find h' else 0) = _
    split_ifs
    rfl
  have hsum : ∑ i : Fin I.n, (I.req i).o ≤ sched.tel := by
    rw [OnlineSchedule.tel_def]
    exact Finset.sum_le_sum fun i _ ↦ by have := hfeas.1 i; omega
  have h1 : 1 ≤ ∑ i : Fin I.n, (I.req i).o :=
    (hI.2 ⟨0, hn⟩).2.1.trans (Finset.single_le_sum (f := fun i : Fin I.n ↦ (I.req i).o)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hn⟩ : Fin I.n)))
  rw [heq, ← htel]
  exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans hsum)

/-! #### Adversary Lower Bound Proof (`Extension.tex`, Competitive Ratio Lower Bound) -/

/-- **Theorem (Competitive Ratio Lower Bound, `Extension.tex`, citing Jaillet et al. 2025)**:
Under online adversarial arrivals, even with uniform prefill size $s_i = s$ across all requests,
no deterministic causal online scheduling algorithm can achieve a constant competitive ratio. -/
theorem thm_online_competitive_lower_bound (C : ℝ) :
    ∃ s ≥ 1, ∃ M > 0, ∀ alg : (I : OnlineInstance) → OnlineSchedule I,
      IsCausalOnlineAlg alg →
      ∃ I : OnlineInstance, I.IsValid ∧ 0 < I.n ∧ I.HasUniformPrefill s ∧ I.M = M ∧
        C * (I.optTel : ℝ) < ((alg I).tel : ℝ) := by
  let N : ℕ := 5 * (Nat.ceil (max C 0) + 1) + 5
  have hN_ge : 10 ≤ N := by dsimp only [N]; omega
  let B : ℕ := N ^ 3
  let K : ℕ := N ^ 2
  have hB_pos : 1 ≤ B := Nat.one_le_pow 3 N (by omega)
  refine ⟨B, hB_pos, 2 * B, by omega, fun alg halg ↦ ?_⟩
  let I₁ : OnlineInstance := ⟨1, fun _ ↦ ⟨0, B, B⟩, 2 * B⟩
  have hI₁_val : I₁.IsValid := by
    rw [OnlineInstance.isValid_iff]; dsimp only [I₁]
    exact ⟨by omega, fun _ ↦ ⟨hB_pos, hB_pos, by omega⟩⟩
  have hI₁_unif : I₁.HasUniformPrefill B := fun _ ↦ rfl
  let z₁ : Fin I₁.n := ⟨0, Nat.zero_lt_one⟩
  let p₀ : ℕ := (alg I₁).start z₁
  by_cases hdelay : N * B ≤ p₀
  · refine ⟨I₁, hI₁_val, Nat.zero_lt_one, hI₁_unif, rfl, ?_⟩
    have hopt₁ : I₁.optTel ≤ B := by
      let s₀ : OnlineSchedule I₁ := ⟨fun _ ↦ 0⟩
      have hfeas₀ : s₀.IsFeasible := ⟨fun _ ↦ le_rfl, fun t ↦ by
        rw [OnlineSchedule.memAt_def, Fin.sum_univ_one]; dsimp only [s₀, I₁]; split_ifs <;> omega⟩
      calc I₁.optTel ≤ s₀.tel := I₁.optTel_le_tel s₀ hfeas₀
        _ = B := by rw [OnlineSchedule.tel_def, Fin.sum_univ_one]; simp [s₀, I₁]
    have halg₁ : (alg I₁).tel = p₀ + B := by rw [OnlineSchedule.tel_def, Fin.sum_univ_one]; rfl
    have hopt₁' : (I₁.optTel : ℝ) ≤ B := by exact_mod_cast hopt₁
    have hC0 : C * (I₁.optTel : ℝ) ≤ (max C 0) * (B : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hopt₁' (le_max_right C 0))
    have hmax_lt : (max C 0) * (B : ℝ) < ((N + 1) * B : ℝ) := by
      have hB' : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
      have hceil : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (max C 0) : ℝ) < (N : ℝ) + 1 := by
        exact_mod_cast (show Nat.ceil (max C 0) < N + 1 by dsimp only [N]; omega)
      nlinarith
    have htel_ge : ((N + 1) * B : ℝ) ≤ ((alg I₁).tel : ℝ) := by
      rw [halg₁]; exact_mod_cast (show (N + 1) * B ≤ p₀ + B by nlinarith)
    linarith
  · push Not at hdelay
    let I₂ : OnlineInstance :=
      ⟨1 + K, fun i ↦ if i.1 = 0 then ⟨0, B, B⟩ else ⟨p₀ + 1, B, 1⟩, 2 * B⟩
    have hI₂_val : I₂.IsValid := by
      rw [OnlineInstance.isValid_iff]; dsimp only [I₂]
      exact ⟨by omega, fun i ↦ by split_ifs <;> dsimp only <;> exact ⟨hB_pos, by omega, by omega⟩⟩
    have hI₂_unif : I₂.HasUniformPrefill B := fun i ↦ by dsimp only [I₂]; split_ifs <;> rfl
    have hI₂_pos : 0 < I₂.n := by change 0 < 1 + K; omega
    refine ⟨I₂, hI₂_val, hI₂_pos, hI₂_unif, rfl, ?_⟩
    let z₂ : Fin I₂.n := ⟨0, hI₂_pos⟩
    have hstart0 : (alg I₂).start z₂ = p₀ := by
      let e : {i : Fin I₁.n // (I₁.req i).arr ≤ p₀} ≃ {j : Fin I₂.n // (I₂.req j).arr ≤ p₀} :=
        { toFun := fun _ ↦ ⟨z₂, by simp [I₂, z₂]⟩
          invFun := fun _ ↦ ⟨z₁, by simp [I₁]⟩
          left_inv := fun ⟨⟨i, hi⟩, _⟩ ↦ by
            apply Subtype.ext; apply Fin.ext; have : i < 1 := hi; dsimp only [z₁]; omega
          right_inv := fun ⟨⟨j, hj⟩, hjarr⟩ ↦ by
            apply Subtype.ext; apply Fin.ext; dsimp only [z₂]; by_contra hne
            have hne' : j ≠ 0 := fun h ↦ hne h.symm
            change (if j = 0 then ({ arr := 0, s := B, o := B } : OnlineRequest)
              else { arr := p₀ + 1, s := B, o := 1 }).arr ≤ p₀ at hjarr
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne'] at hjarr; dsimp only at hjarr; omega }
      have hord : ∀ x y, x.1 < y.1 ↔ (e x).1 < (e y).1 := fun x y ↦ by
        have hx : x.1.1 = 0 := by have := x.1.2; change x.1.1 < 1 at this; omega
        have hy : y.1.1 = 0 := by have := y.1.2; change y.1.1 < 1 at this; omega
        exact iff_of_false (by rw [Fin.lt_def]; omega) (by dsimp only [e]; exact lt_irrefl _)
      exact (halg.2 I₁ I₂ p₀ hI₁_val hI₂_val rfl e (fun _ ↦ rfl) hord ⟨z₁, by simp [I₁]⟩).2 le_rfl
    have hfeas₂ := halg.1 I₂ hI₂_val
    have hshort_ge : ∀ i : Fin I₂.n, i.1 ≠ 0 → p₀ + B ≤ (alg I₂).start i := by
      intro i hi0
      have hcausal := hfeas₂.1 i
      have harr : (I₂.req i).arr = p₀ + 1 := by dsimp only [I₂]; simp [hi0]
      rw [harr] at hcausal
      by_contra hlt; push Not at hlt
      let t' : ℕ := (alg I₂).start i + 1
      have hi_ne : z₂ ≠ i := fun h ↦ hi0 (congrArg Fin.val h).symm
      have hsum_ge :
          (∑ j ∈ ({z₂, i} : Finset (Fin I₂.n)),
            if (alg I₂).start j < t' ∧ t' ≤ (alg I₂).start j + (I₂.req j).o then
              (I₂.req j).s + (t' - (alg I₂).start j) else 0) ≤ (alg I₂).memAt t' := by
        rw [OnlineSchedule.memAt_def]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair hi_ne] at hsum_ge
      have hact0 : (alg I₂).start z₂ < t' ∧ t' ≤ (alg I₂).start z₂ + (I₂.req z₂).o := by
        have ho0 : (I₂.req z₂).o = B := rfl
        rw [hstart0, ho0]; omega
      have hacti : (alg I₂).start i < t' ∧ t' ≤ (alg I₂).start i + (I₂.req i).o := by
        have hoi : (I₂.req i).o = 1 := by dsimp only [I₂]; simp [hi0]
        rw [hoi]; omega
      have hs0 : (I₂.req z₂).s = B := rfl
      have hsi : (I₂.req i).s = B := by dsimp only [I₂]; simp [hi0]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hact0 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hacti h, hs0, hsi] at hsum_ge
      have hmem' : (alg I₂).memAt t' ≤ 2 * B := hfeas₂.2 t'
      omega
    have halg₂_ge : K * B ≤ (alg I₂).tel := by
      rw [OnlineSchedule.tel_def]
      let Sshort : Finset (Fin I₂.n) := Finset.univ.filter fun i ↦ i.1 ≠ 0
      have hSshort_card : Sshort.card = K := by
        have hbij : Sshort.card = (Finset.range K).card := by
          refine Finset.card_bij (fun i _ ↦ i.1 - 1) ?_ ?_ ?_
          · intro i hi; have := (Finset.mem_filter.mp hi).2; have : i.1 < 1 + K := i.2
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb h; have := (Finset.mem_filter.mp ha).2
            have := (Finset.mem_filter.mp hb).2; exact Fin.ext (by omega)
          · intro r hr; have := Finset.mem_range.mp hr
            refine ⟨⟨r + 1, show r + 1 < 1 + K by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
        exact hbij.trans (Finset.card_range K)
      calc K * B = ∑ _i ∈ Sshort, B := by rw [Finset.sum_const, smul_eq_mul, hSshort_card]
        _ ≤ ∑ i ∈ Sshort, ((alg I₂).start i + (I₂.req i).o - (I₂.req i).arr) :=
            Finset.sum_le_sum fun i hi ↦ by
              have hne := (Finset.mem_filter.mp hi).2; have hge := hshort_ge i hne
              have hoi : (I₂.req i).o = 1 := by dsimp only [I₂]; simp [hne]
              have harri : (I₂.req i).arr = p₀ + 1 := by dsimp only [I₂]; simp [hne]
              rw [hoi, harri]; omega
        _ ≤ ∑ i : Fin I₂.n, ((alg I₂).start i + (I₂.req i).o - (I₂.req i).arr) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    let optSched : OnlineSchedule I₂ :=
      ⟨fun i ↦ if i.1 = 0 then p₀ + 1 + K else p₀ + i.1⟩
    have hopt_feas : optSched.IsFeasible :=
      ⟨fun i ↦ by
          dsimp only [optSched, I₂]; split_ifs with h0
          · exact Nat.zero_le _
          · dsimp only; omega,
       onlineMemAt_le_of_at_most_one_active hI₂_val optSched fun t i₀ j hi₀ hj ↦ by
        dsimp only [optSched, I₂] at hi₀ hj
        have hlt_j : j.1 < 1 + K := j.2; have hlt_i : i₀.1 < 1 + K := i₀.2
        split_ifs at hi₀ hj with h1 h2
        · exact Fin.ext (by omega)
        · dsimp only at hi₀ hj; exfalso; omega
        · dsimp only at hi₀ hj; exfalso; omega
        · dsimp only at hi₀ hj; exact Fin.ext (by omega)⟩
    have hopt₂_le : I₂.optTel ≤ K * K + (p₀ + 1 + K + B) := by
      have hK_lt : ∀ j : Fin K, j.1 + 1 < I₂.n := fun j ↦ show j.1 + 1 < 1 + K by omega
      calc I₂.optTel ≤ optSched.tel := I₂.optTel_le_tel optSched hopt_feas
        _ = (p₀ + 1 + K + B) +
            ∑ j : Fin K, (optSched.start ⟨j.1 + 1, hK_lt j⟩ +
              (I₂.req ⟨j.1 + 1, hK_lt j⟩).o - (I₂.req ⟨j.1 + 1, hK_lt j⟩).arr) := by
            rw [OnlineSchedule.tel_def]
            let e2 : Fin (K + 1) ≃ Fin I₂.n := finCongr (by change K + 1 = 1 + K; omega)
            rw [← Equiv.sum_comp e2, Fin.sum_univ_succ]; congr 1
        _ ≤ K * K + (p₀ + 1 + K + B) := by
            have hshort_le :
                (∑ j : Fin K, (optSched.start ⟨j.1 + 1, hK_lt j⟩ +
                  (I₂.req ⟨j.1 + 1, hK_lt j⟩).o - (I₂.req ⟨j.1 + 1, hK_lt j⟩).arr)) ≤ K * K := by
              calc _ ≤ ∑ _j : Fin K, K := Finset.sum_le_sum fun j _ ↦ by
                    dsimp only [optSched, I₂]
                    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega
                _ = K * K := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            omega
    have hopt_bound : I₂.optTel ≤ 5 * N ^ 4 := by
      have hKK : K * K = N ^ 4 := by dsimp only [K]; ring
      have hp0_le : p₀ ≤ N ^ 4 := by
        have : N * B = N ^ 4 := by dsimp only [B]; ring
        omega
      have hK_le : K ≤ N ^ 4 := by
        dsimp only [K]; have := Nat.le_mul_of_pos_right (N ^ 2) (show 0 < N ^ 2 by positivity)
        linarith [show N ^ 2 * N ^ 2 = N ^ 4 by ring]
      have hB_le : B ≤ N ^ 4 := by
        dsimp only [B]; have := Nat.le_mul_of_pos_right (N ^ 3) (show 0 < N by omega)
        linarith [show N ^ 3 * N = N ^ 4 by ring]
      have h1_le : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N (by omega)
      omega
    have hKB_eq : K * B = N ^ 5 := by dsimp only [K, B]; ring
    have hmax_lt : (max C 0) * (5 * (N : ℝ) ^ 4) < (N : ℝ) ^ 5 := by
      have hN4 : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
      have h5C : 5 * max C 0 < (N : ℝ) := by
        have hceil : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
        have hlt : 5 * (Nat.ceil (max C 0) : ℝ) < (N : ℝ) := by
          exact_mod_cast (show 5 * Nat.ceil (max C 0) < N by dsimp only [N]; omega)
        linarith
      rw [show (N : ℝ) ^ 5 = (N : ℝ) * (N : ℝ) ^ 4 by ring]; nlinarith
    have hC_opt : C * (I₂.optTel : ℝ) ≤ (max C 0) * (5 * (N : ℝ) ^ 4) :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hopt_bound) (le_max_right C 0))
    have halg' : (N : ℝ) ^ 5 ≤ ((alg I₂).tel : ℝ) := by exact_mod_cast (hKB_eq ▸ halg₂_ge)
    linarith

/-- Ratio form of the online competitive ratio lower bound (`Extension.tex`, citing Jaillet et
al.): for every deterministic causal online algorithm `alg` and bound `C : ℝ`, there exist
`s ≥ 1`, `M > 0`, and a nonempty valid uniform-prefill instance `I` with `I.M = M` on which
`C < (alg I).tel / I.optTel`. -/
theorem thm_online_competitive_lower_bound_ratio :
    ∀ alg : (I : OnlineInstance) → OnlineSchedule I, IsCausalOnlineAlg alg → ∀ C : ℝ,
      ∃ s ≥ 1, ∃ M > 0, ∃ I : OnlineInstance,
        I.IsValid ∧ 0 < I.n ∧ I.HasUniformPrefill s ∧ I.M = M ∧
        C < ((alg I).tel : ℝ) / (I.optTel : ℝ) := by
  intro alg halg C
  obtain ⟨s, hs, M, hM, hinst⟩ := thm_online_competitive_lower_bound C
  obtain ⟨I, hI, hn, hunif, hIM, hlt⟩ := hinst alg halg
  have hopt : (0 : ℝ) < I.optTel := Nat.cast_pos.mpr (I.optTel_pos hI hn)
  exact ⟨s, hs, M, hM, I, hI, hn, hunif, hIM, (lt_div_iff₀ hopt).mpr hlt⟩

end Papers.arxiv_2508_06133
