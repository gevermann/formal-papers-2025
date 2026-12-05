module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Basu, "Competing Bandits in Matching
   Markets via Super Stability", arXiv:2506.15926 (v2), https://arxiv.org/abs/2506.15926.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15926.LowerBound
public import Papers.arxiv_2506_15926.Centralized

import Mathlib.Tactic

/-!
# Uniformly Good `O_θ(1)`-Regret Policy for All-Locked Boundary Ranks (`arxiv-2506.15926v2`)

This module formalizes the constructive achievability half of Corollary 4
(`\label{corr:wide_sub_log}`, `appendix_lower_v2.tex:75–77`, `proof_app_lower.tex:78–87`) of Soumya
Basu, *"Competing Bandits in Matching Markets via Super Stability"* (`arXiv:2506.15926v2`) under
standard Lean axioms:

Given an interior instance `θ : BanditParams N K` (`N ≤ K`), an admissible partial rank
`P₀ ∈ admissiblePartialRanks θ.userRank θ.armRank`, a super-stable matching
`M₀ ∈ superStableMatchings P₀.1 P₀.2`, and the condition that every strict comparison in `P₀`
involves only locked pairs of `θ`, we construct a deterministic adaptive policy `π : Policy N K`
that:
1. is uniformly good on every interior instance `lam : BanditParams N K` (`IsUniformlyGood π`), and
2. achieves bounded expected binary stable regret at `θ`:
   `(fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T) =O[atTop] fun _ : ℕ ↦ (1 : ℝ)`.

## Main declarations

- `Papers.«arxiv-2506.15926».exists_uniformlyGood_O1_of_all_locked_partialRank`.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter GameTheory MeasureTheory ProbabilityTheory Relation

namespace Papers.arxiv_2506_15926

open scoped Papers.arxiv_2506_15926

private theorem finite_pequiv (α β : Type*) [Finite α] [Finite β] : Finite (α ≃. β) :=
  Finite.of_injective (fun M : α ≃. β ↦ (M : α → Option β)) fun _ _ h ↦ PEquiv.ext (congrFun h)

section SmallDimensions

private noncomputable def detPolicy {N K : ℕ}
    (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K)) : Policy N K :=
  fun t h ↦ PMF.pure (f t h)

private theorem trajWeight_ne_zero_step {N K : ℕ}
    (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K)) (lam : BanditParams N K) {T : ℕ}
    {ω : Traj N K T} (hω : trajWeight (detPolicy f) lam T ω ≠ 0) (t : Fin T) :
    (ω.step t).1 = f t.1 (trajPrefix ω t) := by
  rw [trajWeight_apply] at hω
  have hst : stepWeight (detPolicy f t.1 (trajPrefix ω t)) lam (ω.step t) ≠ 0 := fun hz ↦
    hω (Finset.prod_eq_zero (Finset.mem_univ t) hz)
  rw [stepWeight_apply] at hst
  simpa [detPolicy, PMF.pure_apply] using left_ne_zero_of_mul hst

private theorem trajMeasure_compl_supp_eq_zero {N K : ℕ}
    (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K)) (lam : BanditParams N K) (T : ℕ) :
    trajMeasure (detPolicy f) lam T {ω | trajWeight (detPolicy f) lam T ω = 0} = 0 := by
  classical
  rw [show {ω : Traj N K T | trajWeight (detPolicy f) lam T ω = 0} =
      ⋃ ω ∈ Finset.univ.filter fun ω ↦ trajWeight (detPolicy f) lam T ω = 0, ({ω} : Set _)
      from by ext ω; simp,
    measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_eq_zero fun ω hω ↦ by
    rw [trajMeasure_singleton]; exact (Finset.mem_filter.mp hω).2

private theorem expectedBinaryRegretPolicy_eq_zero_of_forall_mem {N K : ℕ}
    (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K)) {lam : BanditParams N K}
    (hmem : ∀ t h, f t h ∈ lam.stableMatchings) (T : ℕ) :
    expectedBinaryRegretPolicy (detPolicy f) lam T = 0 := by
  rw [expectedBinaryRegretPolicy_def]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hm0 : trajMeasure (detPolicy f) lam T {ω | (ω t).1 ∉ lam.stableMatchings} = 0 :=
    le_antisymm ((measure_mono (s := {ω | (ω t).1 ∉ lam.stableMatchings})
      (t := {ω | trajWeight (detPolicy f) lam T ω = 0}) fun ω hω ↦ by
        by_contra hne
        exact hω ((trajWeight_ne_zero_step f lam hne t) ▸ hmem t.1 (trajPrefix ω t))).trans_eq
      (trajMeasure_compl_supp_eq_zero f lam T)) bot_le
  rw [measureReal_def, hm0, ENNReal.toReal_zero]

private theorem exists_uniformlyGood_O1_of_forall_mem {N K : ℕ} (θ : BanditParams N K)
    (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K))
    (hmem : ∀ (lam : BanditParams N K) t h, f t h ∈ lam.stableMatchings) :
    ∃ π : Policy N K, IsUniformlyGood π ∧
      (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  have hz : ∀ lam, (fun T : ℕ ↦ expectedBinaryRegretPolicy (detPolicy f) lam T) = 0 := fun lam ↦
    funext fun T ↦ expectedBinaryRegretPolicy_eq_zero_of_forall_mem f (hmem lam) T
  exact ⟨detPolicy f, isUniformlyGood_iff.mpr fun lam _ α _ ↦ by
    rw [hz lam]; exact Asymptotics.isBigO_zero _ _, by rw [hz θ]; exact Asymptotics.isBigO_zero _ _⟩

private theorem exists_uniformlyGood_O1_zero {K : ℕ} (θ : BanditParams 0 K) :
    ∃ π : Policy 0 K, IsUniformlyGood π ∧
      (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
  exists_uniformlyGood_O1_of_forall_mem θ (fun _ _ ↦ ⊥) fun lam _ _ ↦ by
    obtain ⟨M, hM⟩ := lam.nonempty_stableMatchings
    exact (PEquiv.ext fun i ↦ Fin.elim0 i : (⊥ : Fin 0 ≃. Fin K) = M) ▸ hM

private theorem single_zero_zero_mem_stable {lam : BanditParams 1 1} :
    PEquiv.single (0 : Fin 1) (0 : Fin 1) ∈ lam.stableMatchings := by
  rw [lam.mem_stableMatchings_iff, isStableMatching_iff]; intro i j hbp
  rw [isBlockingPair_iff, userStrictlyPrefers_iff] at hbp; fin_cases i; fin_cases j
  exact ((lam.userRank 0).lt_iff_le_not_ge 0 0).mp (hbp.1 0 (by simp)) |>.2
    ((lam.userRank 0).le_refl 0)

private theorem exists_uniformlyGood_O1_one_one (θ : BanditParams 1 1) :
    ∃ π : Policy 1 1, IsUniformlyGood π ∧
      (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
  exists_uniformlyGood_O1_of_forall_mem θ (fun _ _ ↦ PEquiv.single 0 0)
    fun _ _ _ ↦ single_zero_zero_mem_stable

end SmallDimensions

section ValidationSchedule

private noncomputable def targetVal (Slen t : ℕ) : ℕ :=
  Slen * Nat.ceil ((Real.log ((t : ℝ) + 2)) ^ 2)

private theorem targetVal_mono (Slen : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    targetVal Slen t₁ ≤ targetVal Slen t₂ :=
  Nat.mul_le_mul_left Slen <| Nat.ceil_mono <| pow_le_pow_left₀
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t₁ + 2)))
    (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : t₁ + 2 ≤ t₂ + 2))) 2

private noncomputable def valCount (Slen : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => valCount Slen t + if valCount Slen t < targetVal Slen t then 1 else 0

private noncomputable def isValRound (Slen t : ℕ) : Bool :=
  decide (valCount Slen t < targetVal Slen t)

private theorem valCount_succ (Slen t : ℕ) :
    valCount Slen (t + 1) = valCount Slen t + if isValRound Slen t then 1 else 0 := by
  rw [valCount, isValRound]; by_cases h : valCount Slen t < targetVal Slen t <;> simp [h]

private theorem valCount_mono (Slen : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    valCount Slen t₁ ≤ valCount Slen t₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [valCount_succ]; omega)

private theorem valCount_le_targetVal (Slen t : ℕ) : valCount Slen t ≤ targetVal Slen t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [valCount_succ]; split_ifs with h
    · simp only [isValRound, decide_eq_true_eq] at h
      exact (Nat.succ_le_of_lt h).trans (targetVal_mono Slen (Nat.le_succ t))
    · exact ih.trans (targetVal_mono Slen (Nat.le_succ t))

private theorem valCount_eq_sum (Slen T : ℕ) :
    valCount Slen T = ∑ t ∈ Finset.range T, if isValRound Slen t then 1 else 0 := by
  induction T with | zero => simp [valCount] | succ T ih => rw [valCount_succ,
    Finset.sum_range_succ, ih]

private theorem exists_valCount_eq_of_lt {Slen : ℕ} :
    ∀ {t v : ℕ}, v < valCount Slen t →
      ∃ k < t, isValRound Slen k = true ∧ valCount Slen k = v
  | 0, _, hv => by simp [valCount] at hv
  | t + 1, v, hv => by
    rw [valCount_succ] at hv
    by_cases hval : isValRound Slen t = true
    · simp only [hval, ↓reduceIte] at hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
      · obtain ⟨k, hkt, hk1, hk2⟩ := exists_valCount_eq_of_lt hlt
        exact ⟨k, Nat.lt_succ_of_lt hkt, hk1, hk2⟩
      · exact ⟨t, Nat.lt_succ_self t, hval, rfl⟩
    · simp only [hval, Bool.false_eq_true, ↓reduceIte, add_zero] at hv
      obtain ⟨k, hkt, hk1, hk2⟩ := exists_valCount_eq_of_lt hv
      exact ⟨k, Nat.lt_succ_of_lt hkt, hk1, hk2⟩

private theorem valCount_isLittleO (Slen : ℕ) {α : ℝ} (hα : 0 < α) :
    (fun T : ℕ ↦ (valCount Slen T : ℝ)) =o[atTop] fun T : ℕ ↦ (T : ℝ) ^ α := by
  have h1 : (fun T : ℕ ↦ (valCount Slen T : ℝ)) =O[atTop]
      fun T : ℕ ↦ (Real.log ((T : ℝ) + 2)) ^ (2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound ((Slen : ℝ) * 2) ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hexp2 : Real.exp (1 / 2 : ℝ) ≤ 2 := (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp <| by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp4 : Real.exp 1 ≤ 4 := by
      have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hl : 1 ≤ Real.log ((T : ℝ) + 2) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1)
        (hexp4.trans (by exact_mod_cast (by omega : 4 ≤ T + 2)))
    have hlog1 : 1 ≤ Real.log ((T : ℝ) + 2) ^ 2 := by nlinarith
    have hvc : (valCount Slen T : ℝ) ≤ (Slen : ℝ) * ((Real.log ((T : ℝ) + 2)) ^ 2 + 1) :=
      (Nat.cast_le.mpr (valCount_le_targetVal Slen T)).trans <| by
        rw [targetVal, Nat.cast_mul]; gcongr; exact (Nat.ceil_lt_add_one (sq_nonneg _)).le
    have hpow2 : Real.log ((T : ℝ) + 2) ^ (2 : ℝ) = Real.log ((T : ℝ) + 2) ^ (2 : ℕ) := by
      norm_cast
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T + 2))) _), hpow2]
    nlinarith [show (0 : ℝ) ≤ Slen from Nat.cast_nonneg _]
  have h2 : (fun T : ℕ ↦ (Real.log ((T : ℝ) + 2)) ^ (2 : ℝ)) =o[atTop]
      fun T : ℕ ↦ ((T : ℝ) + 2) ^ α :=
    (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hα).comp_tendsto
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h3 : (fun T : ℕ ↦ ((T : ℝ) + 2) ^ α) =O[atTop] fun T : ℕ ↦ (T : ℝ) ^ α := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ α) ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hTpos.le _), ← Real.mul_rpow (by positivity) hTpos.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : T + 2 ≤ 2 * T)) hα.le
  exact h1.trans_isLittleO (h2.trans_isBigO h3)

private theorem eventually_log_sq_diff_lt_one (d : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      (Real.log ((t + d : ℝ) + 2)) ^ 2 - (Real.log ((t : ℝ) + 2)) ^ 2 < 1 := by
  have hlim : Tendsto (fun t : ℕ ↦
      Real.log ((t : ℝ) + (d : ℝ) + 2) / ((t : ℝ) + (d : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero
    have ht : Tendsto (fun t : ℕ ↦ (t : ℝ) + (d : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    simpa only [Function.comp_def, Real.rpow_one] using h.comp ht
  filter_upwards [(by simpa using tendsto_const_nhds.mul hlim :
      Tendsto (fun t : ℕ ↦ 2 * (d : ℝ) * ((d : ℝ) + 1) *
        (Real.log ((t : ℝ) + (d : ℝ) + 2) / ((t : ℝ) + (d : ℝ) + 2))) atTop (𝓝 0)).eventually
      (Iio_mem_nhds one_pos)] with t ht
  have hden_pos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have hdiff : Real.log ((t + d : ℝ) + 2) - Real.log ((t : ℝ) + 2) ≤ (d : ℝ) / ((t : ℝ) + 2) := by
    rw [← Real.log_div (by positivity) hden_pos.ne',
      show ((t + d : ℝ) + 2) / ((t : ℝ) + 2) = 1 + (d : ℝ) / ((t : ℝ) + 2) by
        field_simp [hden_pos.ne']; ring]
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (d : ℝ) / ((t : ℝ) + 2))]
  have hle_ab : Real.log ((t : ℝ) + 2) ≤ Real.log ((t + d : ℝ) + 2) :=
    Real.log_le_log hden_pos (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hsum : Real.log ((t + d : ℝ) + 2) + Real.log ((t : ℝ) + 2) ≤
      2 * Real.log ((t : ℝ) + (d : ℝ) + 2) := by
    rw [show (t + d : ℝ) + 2 = (t : ℝ) + (d : ℝ) + 2 by ring] at hle_ab ⊢; linarith
  have hratio : ((t : ℝ) + (d : ℝ) + 2) / ((t : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    rw [div_le_iff₀ hden_pos]; have : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hmul : (Real.log ((t + d : ℝ) + 2)) ^ 2 - (Real.log ((t : ℝ) + 2)) ^ 2 ≤
      2 * (d : ℝ) * ((d : ℝ) + 1) *
        (Real.log ((t : ℝ) + (d : ℝ) + 2) / ((t : ℝ) + (d : ℝ) + 2)) :=
    calc (Real.log ((t + d : ℝ) + 2)) ^ 2 - (Real.log ((t : ℝ) + 2)) ^ 2
        = (Real.log ((t + d : ℝ) + 2) - Real.log ((t : ℝ) + 2)) *
            (Real.log ((t + d : ℝ) + 2) + Real.log ((t : ℝ) + 2)) := by ring
      _ ≤ ((d : ℝ) / ((t : ℝ) + 2)) * (2 * Real.log ((t : ℝ) + (d : ℝ) + 2)) :=
          mul_le_mul hdiff hsum (by
            linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d] :
              1 ≤ (t + d : ℝ) + 2), Real.log_nonneg (by linarith : 1 ≤ (t : ℝ) + 2)])
            (by positivity)
      _ = 2 * (d : ℝ) * (((t : ℝ) + (d : ℝ) + 2) / ((t : ℝ) + 2)) *
            (Real.log ((t : ℝ) + (d : ℝ) + 2) / ((t : ℝ) + (d : ℝ) + 2)) := by
          field_simp [hden_pos.ne', (by positivity : (t : ℝ) + (d : ℝ) + 2 ≠ 0)]
      _ ≤ _ := by
          gcongr
          exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d]))
            (by positivity)
  exact hmul.trans_lt ht

private theorem valCount_add_of_lt (Slen a : ℕ) :
    ∀ k, (∀ j < k, valCount Slen (a + j) < targetVal Slen (a + j)) →
      valCount Slen (a + k) = valCount Slen a + k
  | 0, _ => rfl
  | k + 1, h => by
    rw [← Nat.add_assoc, valCount_succ, isValRound, decide_eq_true (h k (Nat.lt_succ_self k)),
      ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc),
      valCount_add_of_lt Slen a k fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]; ring

private theorem eventually_targetVal_sub_le_valCount {Slen : ℕ} (hS : 1 ≤ Slen) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, targetVal Slen t - Slen ≤ valCount Slen t := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (eventually_log_sq_diff_lt_one (2 * Slen))
  have hstep : ∀ u ≥ t₀, ∀ k ≤ 2 * Slen, targetVal Slen (u + k) ≤ targetVal Slen u + Slen := by
    intro u hu k hk
    refine (targetVal_mono Slen (Nat.add_le_add_left hk u)).trans ?_
    rw [targetVal, targetVal, ← Nat.mul_add_one]
    refine Nat.mul_le_mul_left Slen (Nat.ceil_le.mpr ?_); push_cast
    rw [show (u : ℝ) + 2 * (Slen : ℝ) + 2 = (u : ℝ) + ((2 * Slen : ℕ) : ℝ) + 2 by push_cast; ring]
    linarith [ht₀ u hu, Nat.le_ceil ((Real.log ((u : ℝ) + 2)) ^ 2)]
  have hreach : ∀ d t, t₀ ≤ t → targetVal Slen t - valCount Slen t = d →
      ∃ s ≥ t, valCount Slen s = targetVal Slen s := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t ht hd
      by_cases hd0 : d = 0
      · exact ⟨t, le_rfl, le_antisymm (valCount_le_targetVal Slen t) (by omega)⟩
      · by_cases hex : ∃ s ∈ Finset.Icc t (t + 2 * Slen), valCount Slen s = targetVal Slen s
        · obtain ⟨s, hs, hseq⟩ := hex; exact ⟨s, (Finset.mem_Icc.mp hs).1, hseq⟩
        · push Not at hex
          have := valCount_add_of_lt Slen t (2 * Slen) fun j hj ↦
            lt_of_le_of_ne (valCount_le_targetVal Slen _)
              (hex _ (Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩))
          have := hstep t ht (2 * Slen) le_rfl
          have := valCount_le_targetVal Slen (t + 2 * Slen)
          obtain ⟨s, hs, hseq⟩ := ih (targetVal Slen (t + 2 * Slen) -
            valCount Slen (t + 2 * Slen)) (by omega) (t + 2 * Slen) (by omega) rfl
          exact ⟨s, le_trans (Nat.le_add_right _ _) hs, hseq⟩
  obtain ⟨t₂, ht₂_ge, ht₂_eq⟩ := hreach _ t₀ le_rfl rfl
  refine ⟨t₂, fun t ht ↦ ?_⟩
  let F : Finset ℕ := (Finset.Icc t₂ t).filter fun s ↦ valCount Slen s = targetVal Slen s
  have ht₂_mem : t₂ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, ht₂_eq⟩
  let u := F.max' ⟨t₂, ht₂_mem⟩
  have hu_mem := Finset.max'_mem F ⟨t₂, ht₂_mem⟩
  have hu_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hu_mem).1
  have hu_eq : valCount Slen u = targetVal Slen u := (Finset.mem_filter.mp hu_mem).2
  by_cases hut : u = t
  · rw [← hut, hu_eq]; exact Nat.sub_le _ _
  · have hu_lt : u < t := lt_of_le_of_ne hu_icc.2 hut
    have hvc_u1 : valCount Slen (u + 1) = targetVal Slen u := by
      simp [valCount_succ, isValRound, hu_eq]
    have hle_uS : t ≤ u + Slen := by
      by_contra hgt; push Not at hgt
      have h1 := valCount_add_of_lt Slen (u + 1) Slen fun j hj ↦
        lt_of_le_of_ne (valCount_le_targetVal Slen _) fun heq ↦ by
          have := Finset.le_max' F (u + 1 + j)
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq⟩); omega
      rw [hvc_u1, show u + 1 + Slen = u + (Slen + 1) by ring] at h1
      have := hstep u (ht₂_ge.trans hu_icc.1) (Slen + 1) (by omega)
      have := valCount_le_targetVal Slen (u + (Slen + 1))
      have := Finset.le_max' F (u + (Slen + 1))
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩); omega
    have := (targetVal_mono Slen hle_uS).trans (hstep u (ht₂_ge.trans hu_icc.1) Slen (by omega))
    have := hu_eq ▸ valCount_mono Slen hu_icc.2
    omega

end ValidationSchedule

section DeterministicBanditBridge

private lemma exp_add_exp_neg_div_two_le (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2 / 2) :=
    fun y hy ↦ by
      have hmono : MonotoneOn (fun z : ℝ ↦
          z * (Real.exp z + Real.exp (-z)) / 2 - (Real.exp z - Real.exp (-z)) / 2) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun z hz ↦ by
          have h1 := (hasDerivAt_id z).mul ((Real.hasDerivAt_exp z).add (hasDerivAt_id z).neg.exp)
          have h2 := (Real.hasDerivAt_exp z).sub (hasDerivAt_id z).neg.exp
          have hd : HasDerivAt (fun w : ℝ ↦
              w * (Real.exp w + Real.exp (-w)) / 2 - (Real.exp w - Real.exp (-w)) / 2)
              (z * (Real.exp z - Real.exp (-z)) / 2) z := by
            convert (h1.div_const 2).sub (h2.div_const 2) using 1
            · funext w; simp
            · simp; ring
          rw [hd.deriv]
          have hz0 : 0 ≤ z := Set.mem_Ici.mp (interior_subset hz)
          exact div_nonneg (mul_nonneg hz0 (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))))
            (by norm_num)
      have hsinh : ∀ z : ℝ, 0 ≤ z →
          0 ≤ z * (Real.exp z + Real.exp (-z)) / 2 - (Real.exp z - Real.exp (-z)) / 2 :=
        fun z hz ↦ by simpa using hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hz hz
      let g : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2 / 2) * ((Real.exp z + Real.exp (-z)) / 2)
      have hanti : AntitoneOn g (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) fun z hz ↦ by
          have hl : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / 2) (-z) z := by
            convert (((hasDerivAt_pow 2 z).neg).div_const 2) using 1; ring
          have hd : HasDerivAt g (Real.exp (-z ^ 2 / 2) *
              ((Real.exp z - Real.exp (-z)) / 2 - z * (Real.exp z + Real.exp (-z)) / 2)) z := by
            convert hl.exp.mul (((Real.hasDerivAt_exp z).add
              (hasDerivAt_id z).neg.exp).div_const 2) using 1
            · funext w; simp [g]
            · simp; ring
          rw [hd.deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (sub_nonpos.mpr (by linarith [hsinh z (Set.mem_Ici.mp (interior_subset hz))]))
      have hle1 : g y ≤ g 0 := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
      rw [show g 0 = 1 by simp [g]] at hle1
      have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (y ^ 2 / 2)).le
      rw [← mul_assoc, ← Real.exp_add, show y ^ 2 / 2 + -y ^ 2 / 2 = 0 by ring,
        Real.exp_zero, one_mul, mul_one] at hmul
      exact hmul
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · simpa [neg_sq, add_comm] using hnonneg (-x) (neg_nonneg.mpr hx)

private lemma bernoulli_mgf_le (p : unitInterval) (lam : ℝ) :
    (p : ℝ) * Real.exp (lam * (1 - (p : ℝ))) +
      (1 - (p : ℝ)) * Real.exp (lam * (0 - (p : ℝ))) ≤ Real.exp (lam ^ 2 / 2) := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1; have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hconv (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
      Real.exp (lam * (x - (p : ℝ))) ≤ (1 - (x - (p : ℝ))) / 2 * Real.exp (-lam) +
        (1 + (x - (p : ℝ))) / 2 * Real.exp lam := by
    have h := convexOn_exp.2 (Set.mem_univ (-lam)) (Set.mem_univ lam)
      (by linarith : 0 ≤ (1 - (x - (p : ℝ))) / 2)
      (by linarith : 0 ≤ (1 + (x - (p : ℝ))) / 2) (by ring)
    simp only [smul_eq_mul] at h
    rwa [show (1 - (x - (p : ℝ))) / 2 * (-lam) + (1 + (x - (p : ℝ))) / 2 * lam =
      lam * (x - (p : ℝ)) by ring] at h
  have h1 := mul_le_mul_of_nonneg_left (hconv 1 zero_le_one le_rfl) hp0
  have h0 := mul_le_mul_of_nonneg_left (hconv 0 le_rfl zero_le_one) (sub_nonneg.mpr hp1)
  linarith [add_le_add h1 h0, exp_add_exp_neg_div_two_le lam]

private def trajTake {N K T : ℕ} (r : ℕ) (ω : Traj N K T) :
    Fin (min r T) → (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool) :=
  fun k ↦ ω.step ⟨k.1, k.2.trans_le (min_le_right r T)⟩

private def trajFiltration (N K T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Traj N K T)) where
  seq r := MeasurableSpace.comap (trajTake r) ⊤
  mono' r₁ r₂ hr := by
    dsimp only
    let Step := (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)
    let proj : (Fin (min r₂ T) → Step) → (Fin (min r₁ T) → Step) :=
      fun g k ↦ g ⟨k.1, k.2.trans_le (min_le_min_right T hr)⟩
    rw [show trajTake (N := N) (K := K) (T := T) r₁ = proj ∘ trajTake r₂ from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ := le_top

private def trajMatch {N K : ℕ} (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K)) (T r : ℕ)
    (ω : Traj N K T) : Fin N ≃. Fin K :=
  if hr : r < T then f r (trajPrefix ω ⟨r, hr⟩) else ⊥

private def trajUserY {N K : ℕ} (T r : ℕ) (i : Fin N) (ω : Traj N K T) : ℝ :=
  if hr : r < T then if (ω.step ⟨r, hr⟩).2.1 i then 1 else 0 else 0

private def trajArmY {N K : ℕ} (T r : ℕ) (j : Fin K) (ω : Traj N K T) : ℝ :=
  if hr : r < T then if (ω.step ⟨r, hr⟩).2.2 j then 1 else 0 else 0

private theorem trajMatch_eq_of_trajWeight_ne_zero {N K : ℕ}
    (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K)) (lam : BanditParams N K) {T : ℕ}
    {ω : Traj N K T} (hω : trajWeight (detPolicy f) lam T ω ≠ 0) {r : ℕ} (hr : r < T) :
    trajMatch f T r ω = (ω.step ⟨r, hr⟩).1 := by
  rw [trajMatch, dite_eq_left hr]; exact (trajWeight_ne_zero_step f lam hω ⟨r, hr⟩).symm

private def trajTrunc {N K T : ℕ} (k : ℕ) (hk : k ≤ T) (ω : Traj N K T) : Traj N K k :=
  ⟨fun t ↦ ω.step ⟨t.1, t.2.trans_le hk⟩⟩

private theorem trajMeasure_map_trajTrunc {N K T : ℕ} (π : Policy N K) (lam : BanditParams N K) :
    ∀ (d k : ℕ) (hk : k + d = T),
      (trajMeasure π lam T).map (trajTrunc k (by omega)) = trajMeasure π lam k
  | 0, k, hk => by
    rw [add_zero] at hk; subst hk
    rw [show trajTrunc (N := N) (K := K) (T := k) k le_rfl = id from
      funext fun ω ↦ Traj.ext <| funext fun t ↦ rfl, Measure.map_id]
  | d + 1, k, hk => by
    have hcomp : trajTrunc (N := N) (K := K) (T := T) k (by omega) =
        trajInit ∘ trajTrunc (k + 1) (by omega) :=
      funext fun ω ↦ Traj.ext <| funext fun t ↦ by simp [trajTrunc, trajInit_step]
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      trajMeasure_map_trajTrunc π lam d (k + 1) (by omega), trajMeasure_map_trajInit]

private theorem sum_prod_bernoulliWeight_toReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → unitInterval) :
    ∑ x : ι → Bool, ∏ k : ι, (bernoulliWeight (v k) (x k)).toReal = 1 := by
  rw [← Fintype.prod_sum fun k b ↦ (bernoulliWeight (v k) b).toReal]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [← ENNReal.toReal_sum (fun b _ ↦ by cases b <;> simp),
    sum_bernoulliWeight, ENNReal.toReal_one]

private theorem sum_prod_bernoulliWeight_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → unitInterval) (i₀ : ι) (φ : Bool → ℝ) :
    ∑ x : ι → Bool, (∏ k : ι, (bernoulliWeight (v k) (x k)).toReal) * φ (x i₀) =
      ∑ b : Bool, (bernoulliWeight (v i₀) b).toReal * φ b := by
  let g : ι → Bool → ℝ := fun k b ↦
    if k = i₀ then (bernoulliWeight (v i₀) b).toReal * φ b else (bernoulliWeight (v k) b).toReal
  have hg : ∀ x : ι → Bool,
      (∏ k : ι, (bernoulliWeight (v k) (x k)).toReal) * φ (x i₀) = ∏ k : ι, g k (x k) := fun x ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    calc ((bernoulliWeight (v i₀) (x i₀)).toReal *
            ∏ k ∈ Finset.univ.erase i₀, (bernoulliWeight (v k) (x k)).toReal) * φ (x i₀)
        = g i₀ (x i₀) * ∏ k ∈ Finset.univ.erase i₀, (bernoulliWeight (v k) (x k)).toReal := by
            simp [g]; ring
      _ = g i₀ (x i₀) * ∏ k ∈ Finset.univ.erase i₀, g k (x k) := by
            congr 1; exact Finset.prod_congr rfl fun k hk ↦ by simp [g, (Finset.mem_erase.mp hk).1]
  simp_rw [hg, ← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hother : ∏ k ∈ Finset.univ.erase i₀, ∑ b : Bool, g k b = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    simp_rw [show ∀ b, g k b = (bernoulliWeight (v k) b).toReal from fun b ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1]
    rw [← ENNReal.toReal_sum (fun b _ ↦ by cases b <;> simp),
      sum_bernoulliWeight, ENNReal.toReal_one]
  rw [hother, mul_one]; exact Finset.sum_congr rfl fun b _ ↦ by simp [g]

private theorem sum_obsWeight_user_coord {N K : ℕ} (lam : BanditParams N K) (M : Fin N ≃. Fin K)
    (i : Fin N) (φ : Bool → ℝ) :
    ∑ y : Fin N → Bool, ∑ z : Fin K → Bool, (obsWeight lam M y z).toReal * φ (y i) =
      ∑ b : Bool, (bernoulliWeight (userObsMean lam M i) b).toReal * φ b := by
  have heq : ∀ y z, (obsWeight lam M y z).toReal * φ (y i) =
      ((∏ i' : Fin N, (bernoulliWeight (userObsMean lam M i') (y i')).toReal) * φ (y i)) *
        (∏ j : Fin K, (bernoulliWeight (armObsMean lam M j) (z j)).toReal) := fun y z ↦ by
    rw [obsWeight_apply, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]; ring
  simp_rw [heq, ← Finset.mul_sum, sum_prod_bernoulliWeight_toReal, mul_one]
  exact sum_prod_bernoulliWeight_coord (userObsMean lam M) i φ

private theorem sum_obsWeight_arm_coord {N K : ℕ} (lam : BanditParams N K) (M : Fin N ≃. Fin K)
    (j : Fin K) (φ : Bool → ℝ) :
    ∑ y : Fin N → Bool, ∑ z : Fin K → Bool, (obsWeight lam M y z).toReal * φ (z j) =
      ∑ b : Bool, (bernoulliWeight (armObsMean lam M j) b).toReal * φ b := by
  have heq : ∀ y z, (obsWeight lam M y z).toReal * φ (z j) =
      (∏ i : Fin N, (bernoulliWeight (userObsMean lam M i) (y i)).toReal) *
        ((∏ j' : Fin K, (bernoulliWeight (armObsMean lam M j') (z j')).toReal) * φ (z j)) :=
    fun y z ↦ by
      rw [obsWeight_apply, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod]; ring
  simp_rw [heq, ← Finset.mul_sum, ← Finset.sum_mul, sum_prod_bernoulliWeight_toReal, one_mul]
  exact sum_prod_bernoulliWeight_coord (armObsMean lam M) j φ

private theorem measurable_const_on_fiber {α β γ : Type*} {u : α → β} {h : α → γ}
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (hm : Measurable[MeasurableSpace.comap u ⊤] h) {ω ω₀ : α} (hu : u ω = u ω₀) :
    h ω = h ω₀ := by
  obtain ⟨S, -, hS⟩ := hm (measurableSet_singleton (h ω₀))
  have h0 : u ω₀ ∈ S := by
    have : ω₀ ∈ h ⁻¹' {h ω₀} := rfl
    rwa [← hS] at this
  have h1 : u ω ∈ S := hu ▸ h0
  exact (by rw [← hS]; exact h1 : ω ∈ h ⁻¹' {h ω₀})

private theorem condExp_le_of_fiber_bound {N K T : ℕ} (π : Policy N K) (lam : BanditParams N K)
    (r : ℕ) {g : Traj N K T → ℝ} {c : ℝ}
    (hfib : ∀ ω₀ : Traj N K T, trajMeasure π lam T {ω | trajTake r ω = trajTake r ω₀} ≠ 0 →
      ∫ ω in {ω | trajTake r ω = trajTake r ω₀}, g ω ∂(trajMeasure π lam T) ≤
        c * (trajMeasure π lam T).real {ω | trajTake r ω = trajTake r ω₀}) :
    (trajMeasure π lam T)[g | (trajFiltration N K T) r] ≤ᵐ[trajMeasure π lam T] fun _ ↦ c := by
  classical
  let P := trajMeasure π lam T; let ℱ := trajFiltration N K T
  let B : Set (Traj N K T) := {ω | c < P[g | ℱ r] ω}
  change ∀ᵐ ω ∂P, P[g | ℱ r] ω ≤ c; rw [ae_iff]; by_contra hnz
  have hex : ∃ ω₀ ∈ B, P {ω₀} ≠ 0 := by
    by_contra hno; push Not at hno; apply hnz
    rw [show {a | ¬P[g | ℱ r] a ≤ c} = ⋃ ω ∈ Finset.univ.filter (· ∈ B), ({ω} : Set (Traj N K T))
      from by ext ω; simp [B], measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun _ _ ↦ measurableSet_singleton _)]
    exact Finset.sum_eq_zero fun ω hω ↦ hno ω (Finset.mem_filter.mp hω).2
  obtain ⟨ω₀, hω₀B, hω₀_nz⟩ := hex
  let fib : Set (Traj N K T) := {ω | trajTake r ω = trajTake r ω₀}
  have hfib_meas : MeasurableSet[ℱ r] fib := ⟨{trajTake r ω₀}, trivial, rfl⟩
  have hfib_nz : P fib ≠ 0 := fun hz ↦ hω₀_nz (le_antisymm
    ((measure_mono (Set.singleton_subset_iff.mpr (rfl : trajTake r ω₀ = trajTake r ω₀))).trans_eq
      hz) bot_le)
  have hfib_pos : 0 < P.real fib := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hfib_nz (measure_ne_top P fib)
  have hconst : ∀ ω ∈ fib, P[g | ℱ r] ω = P[g | ℱ r] ω₀ := fun ω hω ↦
    measurable_const_on_fiber stronglyMeasurable_condExp.measurable hω
  have hlt : c * P.real fib < ∫ ω in fib, P[g | ℱ r] ω ∂P := by
    rw [setIntegral_congr_fun (ℱ.le r _ hfib_meas) hconst, setIntegral_const, smul_eq_mul,
      mul_comm c]
    exact mul_lt_mul_of_pos_left hω₀B hfib_pos
  have heq_int : ∫ ω in fib, P[g | ℱ r] ω ∂P = ∫ ω in fib, g ω ∂P :=
    setIntegral_condExp (ℱ.le r) Integrable.of_finite hfib_meas
  linarith [hfib ω₀ hfib_nz]

private theorem setIntegral_trajTrunc_r {N K T : ℕ}
    (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K)) (lam : BanditParams N K)
    {r : ℕ} (hr : r < T) (ω₀ : Traj N K T) (ψ : ((Fin N → Bool) × (Fin K → Bool)) → ℝ) :
    let P := trajMeasure (detPolicy f) lam T
    let fib : Set (Traj N K T) := {ω | trajTake r ω = trajTake r ω₀}
    let h_r : Traj N K r := trajPrefix ω₀ ⟨r, hr⟩
    ∫ ω in fib, ψ (ω.step ⟨r, hr⟩).2 ∂P =
      (trajMeasure (detPolicy f) lam r).real {h_r} *
        ∑ y : Fin N → Bool, ∑ z : Fin K → Bool,
          (obsWeight lam (f r h_r) y z).toReal * ψ (y, z) := by
  classical
  have : Finite (Fin N ≃. Fin K) := finite_pequiv (Fin N) (Fin K)
  have : Fintype (Fin N ≃. Fin K) := Fintype.ofFinite _
  intro P fib h_r
  let tr : Traj N K T → Traj N K (r + 1) := trajTrunc (r + 1) hr
  let fib' : Set (Traj N K (r + 1)) := {η | trajInit η = h_r}
  have hfib_eq : fib = tr ⁻¹' fib' := by
    ext ω; simp only [fib, fib', Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h; apply Traj.ext; funext k
      simpa [trajTake, trajInit_step, tr, trajTrunc, h_r, trajPrefix_step] using
        congrFun h ⟨k.1, lt_min k.2 (k.2.trans hr)⟩
    · intro h; funext k
      have hk :=
        congrArg (fun η : Traj N K r ↦ η.step ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩) h
      simpa [trajTake, trajInit_step, tr, trajTrunc, h_r, trajPrefix_step] using hk
  have hmap : P.map tr = trajMeasure (detPolicy f) lam (r + 1) :=
    trajMeasure_map_trajTrunc (detPolicy f) lam (T - (r + 1)) (r + 1) (by omega)
  let ψ' : Traj N K (r + 1) → ℝ := fun η ↦ ψ (η.step (Fin.last r)).2
  rw [hfib_eq, show (fun ω : Traj N K T ↦ ψ (ω.step ⟨r, hr⟩).2) = ψ' ∘ tr from
    funext fun ω ↦ by simp [ψ', tr, trajTrunc]]
  change ∫ ω in tr ⁻¹' fib', ψ' (tr ω) ∂P = _
  rw [← setIntegral_map (Set.Finite.measurableSet (Set.toFinite fib'))
    (measurable_of_countable ψ').aestronglyMeasurable Measurable.of_discrete.aemeasurable, hmap,
    ← integral_indicator (Set.Finite.measurableSet (Set.toFinite fib')),
    integral_fintype Integrable.of_finite]
  have hsum_pre : ∑ η : Traj N K (r + 1), (trajMeasure (detPolicy f) lam (r + 1)).real {η} •
      fib'.indicator ψ' η =
      ∑ p : Traj N K r × (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool),
        if p.1 = h_r then ψ p.2.2 * (trajWeight (detPolicy f) lam r p.1 *
          stepWeight (detPolicy f r p.1) lam p.2).toReal else 0 := by
    rw [← (trajSnocEquiv N K r).sum_comp]
    refine Finset.sum_congr rfl fun ⟨h, M, y, z⟩ _ ↦ ?_
    have hinit : trajInit (trajSnoc h (M, y, z)) = h := Traj.ext <| funext fun k ↦ by simp
    simp only [trajSnocEquiv_apply, Set.indicator_apply, fib', Set.mem_ofPred_eq, hinit,
      ψ', trajSnoc_step_last, measureReal_def, trajMeasure_singleton, trajWeight_trajSnoc,
      smul_eq_mul]
    by_cases hh : h = h_r <;> simp [hh, mul_comm]
  rw [hsum_pre, Fintype.sum_prod_type, Finset.sum_eq_single h_r (fun h _ hne ↦ by simp [hne])
    (fun hn ↦ absurd (Finset.mem_univ _) hn)]
  simp only [↓reduceIte, Fintype.sum_prod_type, ENNReal.toReal_mul, stepWeight_apply,
    detPolicy, PMF.pure_apply]
  rw [Finset.sum_eq_single (f r h_r) (fun M _ hne ↦ by simp [hne])
    (fun hn ↦ absurd (Finset.mem_univ _) hn), measureReal_def, trajMeasure_singleton,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by simp only [↓reduceIte, ENNReal.toReal_one, one_mul]; ring

private theorem trajPrefix_eq_of_trajTake_eq {N K T r : ℕ} (hr : r < T) {ω ω₀ : Traj N K T}
    (hω : trajTake r ω = trajTake r ω₀) : trajPrefix ω ⟨r, hr⟩ = trajPrefix ω₀ ⟨r, hr⟩ :=
  Traj.ext <| funext fun k ↦ by
    simpa [trajPrefix_step, trajTake] using congrFun hω ⟨k.1, lt_min k.2 (k.2.trans hr)⟩

private theorem sum_obsWeight_toReal {N K : ℕ} (lam : BanditParams N K) (M : Fin N ≃. Fin K) :
    ∑ y : Fin N → Bool, ∑ z : Fin K → Bool, (obsWeight lam M y z).toReal = 1 := by
  have hne : ∀ y z, obsWeight lam M y z ≠ ⊤ := fun y z ↦ by
    rw [obsWeight_apply]
    exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ ↦ by cases y i <;> simp)
      (ENNReal.prod_ne_top fun j _ ↦ by cases z j <;> simp)
  simp_rw [← ENNReal.toReal_sum (fun z _ ↦ hne _ z)]
  rw [← ENNReal.toReal_sum (fun y _ ↦ ENNReal.sum_ne_top.mpr fun z _ ↦ hne y z),
    sum_obsWeight, ENNReal.toReal_one]

private theorem traj_mgf_step_le {N K : ℕ} (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K))
    (lam : BanditParams N K) {T : ℕ} (r : ℕ) (c : ℝ)
    (cond : (Fin N ≃. Fin K) → Prop) [DecidablePred cond] (hbot : ¬ cond ⊥)
    (yObs : Traj N K T → ℝ) (mval : ℝ)
    (ψ : ((Fin N → Bool) × (Fin K → Bool)) → ℝ)
    (hy : ∀ (hr : r < T) (ω : Traj N K T),
      Real.exp (c * if cond (trajMatch f T r ω) then yObs ω - mval else 0) =
        if cond (trajMatch f T r ω) then ψ (ω.step ⟨r, hr⟩).2 else 1)
    (hsum : ∀ M, cond M →
      ∑ y : Fin N → Bool, ∑ z : Fin K → Bool, (obsWeight lam M y z).toReal * ψ (y, z) ≤
        Real.exp (c ^ 2 / 2)) :
    (trajMeasure (detPolicy f) lam T)[fun ω ↦
        Real.exp (c * if cond (trajMatch f T r ω) then yObs ω - mval else 0) |
          (trajFiltration N K T) r] ≤ᵐ[trajMeasure (detPolicy f) lam T]
      fun _ ↦ Real.exp (c ^ 2 / 2) := by
  classical
  let P := trajMeasure (detPolicy f) lam T; let ℱ := trajFiltration N K T
  by_cases hr : r < T
  · refine condExp_le_of_fiber_bound (detPolicy f) lam r fun ω₀ _ ↦ ?_
    let fib : Set (Traj N K T) := {ω | trajTake r ω = trajTake r ω₀}
    have hfib_m : MeasurableSet[ℱ r] fib := ⟨{trajTake r ω₀}, trivial, rfl⟩
    let h_r : Traj N K r := trajPrefix ω₀ ⟨r, hr⟩
    have hfib_real : P.real fib = (trajMeasure (detPolicy f) lam r).real {h_r} := by
      simpa [P, fib, h_r, sum_obsWeight_toReal] using
        setIntegral_trajTrunc_r f lam hr ω₀ (fun _ ↦ (1 : ℝ))
    have hconst_m : ∀ ω ∈ fib, trajMatch f T r ω = f r h_r := fun ω hω ↦ by
      rw [trajMatch, dite_eq_left hr, trajPrefix_eq_of_trajTake_eq hr hω]
    by_cases hcM : cond (f r h_r)
    · rw [setIntegral_congr_fun (ℱ.le r _ hfib_m) (fun ω hω ↦ by
          rw [hy hr ω, hconst_m ω hω, ite_eq_left_iff.mpr fun h ↦ absurd hcM h]),
        setIntegral_trajTrunc_r f lam hr ω₀ ψ, ← hfib_real, mul_comm]
      exact mul_le_mul_of_nonneg_right (hsum (f r h_r) hcM) measureReal_nonneg
    · rw [setIntegral_congr_fun (ℱ.le r _ hfib_m) (fun ω hω ↦ by
          rw [hy hr ω, hconst_m ω hω, ite_eq_right_iff.mpr fun h ↦ absurd h hcM]),
        setIntegral_const, smul_eq_mul, mul_one]
      exact le_mul_of_one_le_left measureReal_nonneg (Real.one_le_exp (by positivity))
  · rw [show (fun ω ↦ Real.exp (c * if cond (trajMatch f T r ω) then yObs ω - mval else 0)) =
        fun _ ↦ 1 from funext fun ω ↦ by simp [trajMatch, dite_eq_right hr, hbot],
      condExp_const (ℱ.le r) 1]
    exact Filter.Eventually.of_forall fun _ ↦ Real.one_le_exp (by positivity)

private theorem traj_isTwoSidedSubGaussianBandit {N K : ℕ}
    (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K)) (lam : BanditParams N K) (T : ℕ) :
    IsTwoSidedSubGaussianBandit (trajFiltration N K T) (trajMeasure (detPolicy f) lam T)
      lam.userMeans lam.armMeans (trajMatch f T) (trajUserY T) (trajArmY T) := by
  classical
  let Step := (Fin N ≃. Fin K) × (Fin N → Bool) × (Fin K → Bool)
  let ℱ := trajFiltration N K T
  have hm_meas : ∀ (r : ℕ) (M : Fin N ≃. Fin K), MeasurableSet[ℱ r] {ω | trajMatch f T r ω = M} :=
    fun r M ↦ by
      by_cases hr : r < T
      · let g : (Fin (min r T) → Step) → (Fin N ≃. Fin K) := fun x ↦
          f r ⟨fun k ↦ x ⟨k.1, lt_min k.2 (k.2.trans hr)⟩⟩
        rw [show trajMatch f T r = g ∘ trajTake r from funext fun ω ↦ by
          simp only [Function.comp_def, trajMatch, g, trajTake, dite_eq_left hr]
          exact congrArg (f r) (Traj.ext <| funext fun k ↦ by simp [trajPrefix_step])]
        exact ⟨g ⁻¹' {M}, trivial, rfl⟩
      · rw [show trajMatch f T r = fun _ ↦ ⊥ from
          funext fun ω ↦ by rw [trajMatch, dite_eq_right hr]]
        by_cases hbot : (⊥ : Fin N ≃. Fin K) = M <;> simp [hbot]
  have hobs_meas : ∀ (r : ℕ) (p : Step → Bool), StronglyMeasurable[ℱ (r + 1)]
      (fun ω : Traj N K T ↦ if hr : r < T then if p (ω.step ⟨r, hr⟩) then (1 : ℝ) else 0 else 0) :=
    fun r p ↦ Measurable.stronglyMeasurable fun s _ ↦ by
      by_cases hr : r < T
      · let g : (Fin (min (r + 1) T) → Step) → ℝ := fun x ↦
          if p (x ⟨r, lt_min (Nat.lt_succ_self r) hr⟩) then 1 else 0
        rw [show (fun ω : Traj N K T ↦ if hr' : r < T then if p (ω.step ⟨r, hr'⟩) then (1 : ℝ)
            else 0 else 0) = g ∘ trajTake (r + 1) from funext fun ω ↦ by
          dsimp only [Function.comp_def, g, trajTake]; rw [dite_eq_left hr]; rfl]
        exact ⟨g ⁻¹' s, trivial, rfl⟩
      · rw [show (fun _ : Traj N K T ↦ if hr' : r < T then _ else (0 : ℝ)) = fun _ ↦ 0 from
          funext fun _ ↦ dite_eq_right hr]
        exact MeasurableSet.const _
  refine (isTwoSidedSubGaussianBandit_iff).mpr ⟨hm_meas,
    fun r i ↦ hobs_meas r (fun x ↦ x.2.1 i), fun r j ↦ hobs_meas r (fun x ↦ x.2.2 j),
    fun _ _ _ _ ↦ Integrable.of_finite, fun r i j c ↦ ?_,
    fun _ _ _ _ ↦ Integrable.of_finite, fun r j i c ↦ ?_⟩
  · refine traj_mgf_step_le f lam r c (fun M ↦ M i = some j) (by simp)
      (trajUserY T r i) (lam.userMeans i j)
      (fun yz ↦ Real.exp (c * ((if yz.1 i then 1 else 0) - lam.userMeans i j)))
      (fun hr ω ↦ by by_cases hm : trajMatch f T r ω i = some j <;>
        simp [hm, trajUserY, dite_eq_left hr]) fun M hMij ↦ ?_
    rw [sum_obsWeight_user_coord lam M i (fun b ↦ Real.exp (c * ((if b then 1 else 0) -
      lam.userMeans i j))), Fintype.sum_bool, userObsMean_some lam hMij,
      bernoulliWeight_true, bernoulliWeight_false, lam.userMeans_apply]
    simpa [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] using bernoulli_mgf_le (lam.μ i j) c
  · refine traj_mgf_step_le f lam r c (fun M ↦ M.symm j = some i) (by simp)
      (trajArmY T r j) (lam.armMeans j i)
      (fun yz ↦ Real.exp (c * ((if yz.2 j then 1 else 0) - lam.armMeans j i)))
      (fun hr ω ↦ by by_cases hm : (trajMatch f T r ω).symm j = some i <;>
        simp [hm, trajArmY, dite_eq_left hr]) fun M hMji ↦ ?_
    rw [sum_obsWeight_arm_coord lam M j (fun b ↦ Real.exp (c * ((if b then 1 else 0) -
      lam.armMeans j i))), Fintype.sum_bool, armObsMean_some lam hMji,
      bernoulliWeight_true, bernoulliWeight_false, lam.armMeans_apply]
    simpa [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] using bernoulli_mgf_le (lam.γ j i) c

end DeterministicBanditBridge

section WideSubLogPolicyConstruction

private def isCertified {N K : ℕ} (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N)))
    (Pu : Fin N → Digraph (Fin K)) (Pa : Fin K → Digraph (Fin N)) : Prop :=
  (∀ i j j', userStrictPref P₀.1 i j j' → userStrictPref Pu i j j') ∧
    (∀ j i i', armStrictPref P₀.2 j i i' → armStrictPref Pa j i i')

private noncomputable def isCertifiedB {N K : ℕ}
    (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N)))
    (Pu : Fin N → Digraph (Fin K)) (Pa : Fin K → Digraph (Fin N)) : Bool :=
  @decide (isCertified P₀ Pu Pa) (Classical.propDecidable _)

private theorem isCertifiedB_eq_true_iff {N K : ℕ}
    {P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)} :
    isCertifiedB P₀ Pu Pa = true ↔ isCertified P₀ Pu Pa :=
  (@decide_eq_true_eq _ (Classical.propDecidable _)).to_iff

private noncomputable def isNonValExplore {Ω : Type*} {N K : ℕ}
    (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))) (Slen : ℕ)
    (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ)
    (k : ℕ) (ω : Ω) : Bool :=
  !isValRound Slen k && !isCertifiedB P₀ (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) &&
    (extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω)).isNone

private theorem isNonValExplore_eq_true_iff {Ω : Type*} {N K : ℕ}
    {P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))} {Slen : ℕ}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    {k : ℕ} {ω : Ω} :
    isNonValExplore P₀ Slen m Y Ya k ω = true ↔
      isValRound Slen k = false ∧
        ¬ isCertified P₀ (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) ∧
        extendedGS (ucbLcbUserDag m Y k ω) (ucbLcbArmDag m Ya k ω) = none := by
  simp only [isNonValExplore, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    Bool.eq_false_iff, and_assoc, ne_eq, isCertifiedB_eq_true_iff]

private noncomputable def nonValExploreCount {Ω : Type*} {N K : ℕ}
    (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))) (Slen : ℕ)
    (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range r, if isNonValExplore P₀ Slen m Y Ya k ω then 1 else 0

private theorem nonValExploreCount_zero {Ω : Type*} {N K : ℕ}
    (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))) (Slen : ℕ)
    (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ)
    (ω : Ω) : nonValExploreCount P₀ Slen m Y Ya 0 ω = 0 := by
  simp [nonValExploreCount]

private theorem nonValExploreCount_succ {Ω : Type*} {N K : ℕ}
    (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))) (Slen : ℕ)
    (m : ℕ → Ω → (Fin N ≃. Fin K)) (Y : ℕ → Fin N → Ω → ℝ) (Ya : ℕ → Fin K → Ω → ℝ)
    (r : ℕ) (ω : Ω) :
    nonValExploreCount P₀ Slen m Y Ya (r + 1) ω = nonValExploreCount P₀ Slen m Y Ya r ω +
      if isNonValExplore P₀ Slen m Y Ya r ω then 1 else 0 := by
  dsimp only [nonValExploreCount]; rw [Finset.sum_range_succ]

private theorem exists_nonValExploreCount_eq_of_lt {Ω : Type*} {N K : ℕ}
    {P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))} {Slen : ℕ}
    {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ} {Ya : ℕ → Fin K → Ω → ℝ}
    {ω : Ω} : ∀ {r t : ℕ}, t < nonValExploreCount P₀ Slen m Y Ya r ω →
      ∃ k < r, isNonValExplore P₀ Slen m Y Ya k ω = true ∧
        nonValExploreCount P₀ Slen m Y Ya k ω = t
  | 0, _, ht => by rw [nonValExploreCount_zero] at ht; omega
  | r + 1, t, ht => by
    rw [nonValExploreCount_succ] at ht
    by_cases hcond : isNonValExplore P₀ Slen m Y Ya r ω = true
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc] at ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · obtain ⟨k, hkr, hk1, hk2⟩ := exists_nonValExploreCount_eq_of_lt hlt
        exact ⟨k, Nat.lt_succ_of_lt hkr, hk1, hk2⟩
      · exact ⟨r, Nat.lt_succ_self r, hcond, rfl⟩
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond, add_zero] at ht
      obtain ⟨k, hkr, hk1, hk2⟩ := exists_nonValExploreCount_eq_of_lt ht
      exact ⟨k, Nat.lt_succ_of_lt hkr, hk1, hk2⟩

private noncomputable def wideSubLogChoice {N K : ℕ} [NeZero K] (hNK : N ≤ K)
    (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))) (M₀ : Fin N ≃. Fin K)
    (S : List (Fin N ≃. Fin K)) (hS_pos : 0 < S.length) (t : ℕ) (h : Traj N K t) :
    Fin N ≃. Fin K :=
  let mH : ℕ → Unit → (Fin N ≃. Fin K) := fun k _ ↦ if hk : k < t then (h.step ⟨k, hk⟩).1 else ⊥
  let YH : ℕ → Fin N → Unit → ℝ := fun k i _ ↦
    if hk : k < t then if (h.step ⟨k, hk⟩).2.1 i then 1 else 0 else 0
  let YaH : ℕ → Fin K → Unit → ℝ := fun k j _ ↦
    if hk : k < t then if (h.step ⟨k, hk⟩).2.2 j then 1 else 0 else 0
  let Pu := ucbLcbUserDag mH YH t ()
  let Pa := ucbLcbArmDag mH YaH t ()
  if isValRound S.length t then
    S.get ⟨valCount S.length t % S.length, Nat.mod_lt _ hS_pos⟩
  else if isCertifiedB P₀ Pu Pa then M₀
  else match extendedGS Pu Pa with
    | some M => M
    | none => exploreMatching N K hNK (nonValExploreCount P₀ S.length mH YH YaH t ())

private theorem ucbLcb_congr_of_lt_unit {Ω₁ Ω₂ : Type*} {N K : ℕ}
    {m₁ : ℕ → Ω₁ → (Fin N ≃. Fin K)} {m₂ : ℕ → Ω₂ → (Fin N ≃. Fin K)}
    {Y₁ : ℕ → Fin N → Ω₁ → ℝ} {Y₂ : ℕ → Fin N → Ω₂ → ℝ}
    {Ya₁ : ℕ → Fin K → Ω₁ → ℝ} {Ya₂ : ℕ → Fin K → Ω₂ → ℝ}
    {P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))} {Slen r : ℕ}
    {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hm : ∀ k < r, m₁ k ω₁ = m₂ k ω₂) (hY : ∀ k < r, ∀ i, Y₁ k i ω₁ = Y₂ k i ω₂)
    (hYa : ∀ k < r, ∀ j, Ya₁ k j ω₁ = Ya₂ k j ω₂) :
    ucbLcbUserDag m₁ Y₁ r ω₁ = ucbLcbUserDag m₂ Y₂ r ω₂ ∧
      ucbLcbArmDag m₁ Ya₁ r ω₁ = ucbLcbArmDag m₂ Ya₂ r ω₂ ∧
      nonValExploreCount P₀ Slen m₁ Y₁ Ya₁ r ω₁ =
        nonValExploreCount P₀ Slen m₂ Y₂ Ya₂ r ω₂ := by
  classical
  have hc : ∀ k ≤ r, ∀ i j, pullCount m₁ k i j ω₁ = pullCount m₂ k i j ω₂ := fun k hk i j ↦ by
    simp only [pullCount_apply]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [hm t ((Finset.mem_range.mp ht).trans_le hk)]
  have hu : ∀ k ≤ r, ∀ i j, empUserSum m₁ Y₁ k i j ω₁ = empUserSum m₂ Y₂ k i j ω₂ :=
    fun k hk i j ↦ by
      simp only [empUserSum_apply]
      exact Finset.sum_congr rfl fun t ht ↦ by
        have ht' := (Finset.mem_range.mp ht).trans_le hk; rw [hm t ht', hY t ht' i]
  have ha : ∀ k ≤ r, ∀ j i, empArmSum m₁ Ya₁ k j i ω₁ = empArmSum m₂ Ya₂ k j i ω₂ :=
    fun k hk j i ↦ by
      simp only [empArmSum_apply]
      exact Finset.sum_congr rfl fun t ht ↦ by
        have ht' := (Finset.mem_range.mp ht).trans_le hk; rw [hm t ht', hYa t ht' j]
  have hud : ∀ k ≤ r, ucbLcbUserDag m₁ Y₁ k ω₁ = ucbLcbUserDag m₂ Y₂ k ω₂ := fun k hk ↦ by
    funext i; ext j' j
    simp only [ucbLcbUserDag_adj, userUCB_apply, userLCB_apply, empUserMean_apply, hc k hk, hu k hk]
  have had : ∀ k ≤ r, ucbLcbArmDag m₁ Ya₁ k ω₁ = ucbLcbArmDag m₂ Ya₂ k ω₂ := fun k hk ↦ by
    funext j; ext i' i
    simp only [ucbLcbArmDag_adj, armUCB_apply, armLCB_apply, empArmMean_apply, hc k hk, ha k hk]
  refine ⟨hud r le_rfl, had r le_rfl, Finset.sum_congr rfl fun k hk ↦ ?_⟩
  have heq : isNonValExplore P₀ Slen m₁ Y₁ Ya₁ k ω₁ = isNonValExplore P₀ Slen m₂ Y₂ Ya₂ k ω₂ := by
    have hk' := (Finset.mem_range.mp hk).le
    dsimp only [isNonValExplore]; rw [hud k hk', had k hk']
  rw [heq]

private theorem trajMatch_eq_wideSubLogChoice_of_supp {N K T : ℕ} [NeZero K] (hNK : N ≤ K)
    (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))) (M₀ : Fin N ≃. Fin K)
    (S : List (Fin N ≃. Fin K)) (hS_pos : 0 < S.length) (lam : BanditParams N K)
    {ω : Traj N K T}
    (hω : trajWeight (detPolicy (wideSubLogChoice hNK P₀ M₀ S hS_pos)) lam T ω ≠ 0)
    {r : ℕ} (hr : r < T) :
    let f := wideSubLogChoice hNK P₀ M₀ S hS_pos
    let m := trajMatch f T; let Y := trajUserY (N := N) (K := K) T
    let Ya := trajArmY (N := N) (K := K) T
    let Pu := ucbLcbUserDag m Y r ω; let Pa := ucbLcbArmDag m Ya r ω
    m r ω =
      if isValRound S.length r then S.get ⟨valCount S.length r % S.length, Nat.mod_lt _ hS_pos⟩
      else if isCertifiedB P₀ Pu Pa then M₀
      else match extendedGS Pu Pa with
        | some M => M
        | none => exploreMatching N K hNK (nonValExploreCount P₀ S.length m Y Ya r ω) := by
  intro f m Y Ya Pu Pa
  dsimp only [f, m, Y, Ya, Pu, Pa]
  rw [show trajMatch (wideSubLogChoice hNK P₀ M₀ S hS_pos) T r ω =
      wideSubLogChoice hNK P₀ M₀ S hS_pos r (trajPrefix ω ⟨r, hr⟩) from by
    rw [trajMatch, dite_eq_left hr]]
  have hcon := ucbLcb_congr_of_lt_unit (P₀ := P₀) (Slen := S.length) (r := r)
    (m₁ := fun k (_ : Unit) ↦ if hk : k < r then ((trajPrefix ω ⟨r, hr⟩).step ⟨k, hk⟩).1 else ⊥)
    (m₂ := trajMatch (wideSubLogChoice hNK P₀ M₀ S hS_pos) T)
    (Y₁ := fun k i (_ : Unit) ↦
      if hk : k < r then if ((trajPrefix ω ⟨r, hr⟩).step ⟨k, hk⟩).2.1 i then 1 else 0 else 0)
    (Y₂ := trajUserY (N := N) (K := K) T)
    (Ya₁ := fun k j (_ : Unit) ↦
      if hk : k < r then if ((trajPrefix ω ⟨r, hr⟩).step ⟨k, hk⟩).2.2 j then 1 else 0 else 0)
    (Ya₂ := trajArmY (N := N) (K := K) T) (ω₁ := ()) (ω₂ := ω)
    (fun k hk ↦ by
      rw [dite_eq_left hk, trajPrefix_step]
      exact (trajMatch_eq_of_trajWeight_ne_zero _ lam hω (hk.trans hr)).symm)
    (fun k hk i ↦ by dsimp only [trajUserY]; rw [dite_eq_left hk, dite_eq_left (hk.trans hr),
      trajPrefix_step])
    (fun k hk j ↦ by dsimp only [trajArmY]; rw [dite_eq_left hk, dite_eq_left (hk.trans hr),
      trajPrefix_step])
  dsimp only [wideSubLogChoice]; rw [hcon.1, hcon.2.1, hcon.2.2]

private theorem pullCount_ge_div_of_witness {Ω : Type*} {N K : ℕ} (m : ℕ → Ω → (Fin N ≃. Fin K))
    {r M d c : ℕ} (hM : 0 < M) {ω : Ω} {i : Fin N} {j : Fin K} (cnt : ℕ → ℕ)
    (hwit : ∀ q : Fin c, ∃ k < r, cnt k = q.1 * M + d ∧ m k ω i = some j) :
    c ≤ pullCount m r i j ω := by
  classical
  let pick : Fin c → ℕ := fun q ↦ (hwit q).choose
  let F : Finset ℕ := (Finset.range r).filter fun k ↦ m k ω i = some j
  have hpick_mem : ∀ q, pick q ∈ F := fun q ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hwit q).choose_spec.1, (hwit q).choose_spec.2.2⟩
  have hpick_inj : Function.Injective pick := fun q₁ q₂ hq ↦ Fin.ext <|
    Nat.eq_of_mul_eq_mul_right hM <| by
      have := (hwit q₁).choose_spec.2.1.symm.trans
        ((congrArg cnt hq).trans (hwit q₂).choose_spec.2.1)
      omega
  have hcard : c ≤ F.card := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective
      (fun q ↦ (⟨pick q, hpick_mem q⟩ : F)) fun q₁ q₂ h ↦ hpick_inj (congrArg Subtype.val h)
  exact (by rw [pullCount_apply, Finset.card_filter] : pullCount m r i j ω = F.card) ▸ hcard

private theorem pullCount_ge_div_of_nonValExplore {N K T : ℕ} [NeZero K] (hNK : N ≤ K)
    (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))) (M₀ : Fin N ≃. Fin K)
    (S : List (Fin N ≃. Fin K)) (hS_pos : 0 < S.length) (lam : BanditParams N K)
    {ω : Traj N K T}
    (hω : trajWeight (detPolicy (wideSubLogChoice hNK P₀ M₀ S hS_pos)) lam T ω ≠ 0)
    {r : ℕ} (hr : r ≤ T) (i : Fin N) (j : Fin K) :
    let m := trajMatch (wideSubLogChoice hNK P₀ M₀ S hS_pos) T
    nonValExploreCount P₀ S.length m (trajUserY T) (trajArmY T) r ω / K ≤
      pullCount m r i j ω := by
  classical
  intro m
  have hKpos : 0 < K := NeZero.pos K
  have hiK : i.1 < K := lt_of_lt_of_le i.2 hNK
  let d : ℕ := (j.1 + K - i.1) % K
  have hd_mod : (i.1 + d) % K = j.1 := by
    dsimp only [d]; rw [Nat.add_mod_mod, show i.1 + (j.1 + K - i.1) = j.1 + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  refine pullCount_ge_div_of_witness m hKpos (d := d)
    (fun k ↦ nonValExploreCount P₀ S.length m (trajUserY T) (trajArmY T) k ω) fun q ↦ ?_
  have hlt : q.1 * K + d < nonValExploreCount P₀ S.length m (trajUserY T) (trajArmY T) r ω := by
    have := Nat.mod_lt (j.1 + K - i.1) hKpos
    have h1 : q.1 * K + d < (q.1 + 1) * K := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le (h1.trans_le (Nat.mul_le_mul_right K q.2)) (Nat.div_mul_le_self _ K)
  obtain ⟨k, hkr, hk_exp, hcnt⟩ := exists_nonValExploreCount_eq_of_lt hlt
  obtain ⟨hnv, hnc, hnone⟩ := isNonValExplore_eq_true_iff.mp hk_exp
  refine ⟨k, hkr, hcnt, ?_⟩
  have hm_q := trajMatch_eq_wideSubLogChoice_of_supp hNK P₀ M₀ S hS_pos lam hω (hkr.trans_le hr)
  dsimp only at hm_q
  rw [show m k ω = trajMatch (wideSubLogChoice hNK P₀ M₀ S hS_pos) T k ω from rfl,
    hm_q, ite_eq_right_iff.mpr (by simp [hnv])]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd (isCertifiedB_eq_true_iff.mp h) hnc),
    hnone, hcnt, exploreMatching_apply, Option.some.injEq, Fin.ext_iff]
  dsimp only
  rw [show i.1 + (q.1 * K + d) = K * q.1 + (i.1 + d) by ring, Nat.mul_add_mod, hd_mod]

private theorem lt_nat_div_of_add_mul_lt {m K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : (K : ℝ) + (K : ℝ) * x < (m : ℝ) + 1) : x < ((m / K : ℕ) : ℝ) := by
  have hm_eq : (m : ℝ) = (K : ℝ) * ((m / K : ℕ) : ℝ) + ((m % K : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod m K).symm
  have hmod_le : ((m % K : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt m hK)
  exact (mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hK)).mp (by linarith)

private theorem abs_sub_lt_of_not_sep {m₁ m₂ e₁ e₂ r₁ r₂ Δ : ℝ}
    (hm1 : |m₁ - e₁| ≤ r₁) (hm2 : |m₂ - e₂| ≤ r₂) (hr1 : r₁ < Δ / 4) (hr2 : r₂ < Δ / 4)
    (h12 : e₂ - r₂ ≤ e₁ + r₁) (h21 : e₁ - r₁ ≤ e₂ + r₂) : |m₁ - m₂| < Δ := by
  have := abs_sub_le_iff.mp hm1; have := abs_sub_le_iff.mp hm2
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

private theorem measureReal_le_of_subset_compl_supp_union {N K T : ℕ}
    (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K)) (lam : BanditParams N K)
    {A B : Set (Traj N K T)}
    (hsub : A ⊆ {ω | trajWeight (detPolicy f) lam T ω = 0} ∪ B) :
    (trajMeasure (detPolicy f) lam T).real A ≤ (trajMeasure (detPolicy f) lam T).real B := by
  let P := trajMeasure (detPolicy f) lam T
  have hz : P.real {ω | trajWeight (detPolicy f) lam T ω = 0} = 0 := by
    rw [measureReal_def, trajMeasure_compl_supp_eq_zero, ENNReal.toReal_zero]
  calc P.real A ≤ P.real ({ω | trajWeight (detPolicy f) lam T ω = 0} ∪ B) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | trajWeight (detPolicy f) lam T ω = 0} + P.real B := measureReal_union_le _ _
    _ = P.real B := by rw [hz, zero_add]

private theorem sum_badEvent_le {N K : ℕ}
    (f : ∀ t : ℕ, Traj N K t → (Fin N ≃. Fin K)) (lam : BanditParams N K) (T : ℕ) :
    ∑ t : Fin T, (trajMeasure (detPolicy f) lam T).real
        (goodEvent (trajMatch f T) (trajUserY T) (trajArmY T) lam.userMeans lam.armMeans t.1)ᶜ ≤
      (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ (trajMeasure (detPolicy f) lam T).real
    (goodEvent (trajMatch f T) (trajUserY T) (trajArmY T) lam.userMeans lam.armMeans r)ᶜ) T]
  exact sum_lemm_bad_event_prob_le (traj_isTwoSidedSubGaussianBandit f lam T) T

private theorem lemm_admissible_nonVal {N K T : ℕ} [NeZero K] (hN : 1 ≤ N) (hNK : N ≤ K)
    (hK : 2 ≤ K) (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))) (M₀ : Fin N ≃. Fin K)
    (S : List (Fin N ≃. Fin K)) (hS_pos : 0 < S.length) (lam : BanditParams N K)
    {ω : Traj N K T}
    (hω_supp : trajWeight (detPolicy (wideSubLogChoice hNK P₀ M₀ S hS_pos)) lam T ω ≠ 0)
    {r : ℕ} (hr : r < T)
    (hω : ω ∈ goodEvent (trajMatch (wideSubLogChoice hNK P₀ M₀ S hS_pos) T)
      (trajUserY (N := N) (K := K) T) (trajArmY (N := N) (K := K) T) lam.userMeans lam.armMeans r)
    (hexp : (K : ℝ) + 96 * (K : ℝ) * Real.log (T : ℝ) /
        (admissibleGap lam.userMeans lam.armMeans lam.noTies_means) ^ 2 <
      (nonValExploreCount P₀ S.length (trajMatch (wideSubLogChoice hNK P₀ M₀ S hS_pos) T)
        (trajUserY (N := N) (K := K) T) (trajArmY (N := N) (K := K) T) r ω : ℝ) + 1) :
    (ucbLcbUserDag (trajMatch (wideSubLogChoice hNK P₀ M₀ S hS_pos) T)
        (trajUserY (N := N) (K := K) T) r ω,
      ucbLcbArmDag (trajMatch (wideSubLogChoice hNK P₀ M₀ S hS_pos) T)
        (trajArmY (N := N) (K := K) T) r ω) ∈
        admissiblePartialRanks (trueUserRank lam.userMeans lam.noTies_means)
          (trueArmRank lam.armMeans lam.noTies_means) := by
  let m := trajMatch (wideSubLogChoice hNK P₀ M₀ S hS_pos) T
  let Y : ℕ → Fin N → Traj N K T → ℝ := trajUserY T
  let Ya : ℕ → Fin K → Traj N K T → ℝ := trajArmY T
  let μ := lam.userMeans; let γ := lam.armMeans; let hnt := lam.noTies_means
  have hΔ_pos := admissibleGap_pos hN hK hnt
  have hT_ge2 : 2 ≤ T := by
    by_contra hlt; have hT1 : T = 1 := by omega
    subst hT1; obtain rfl : r = 0 := by omega
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div, add_zero,
      nonValExploreCount_zero, Nat.cast_zero, zero_add] at hexp
    have : K < 1 := by exact_mod_cast hexp
    omega
  have hdiv_lt : 96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 <
      ((nonValExploreCount P₀ S.length m Y Ya r ω / K : ℕ) : ℝ) := by
    rw [show (K : ℝ) + 96 * (K : ℝ) * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 =
      (K : ℝ) + (K : ℝ) * (96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2) by ring] at hexp
    exact lt_nat_div_of_add_mul_lt (by omega) hexp
  have hpull_rad : ∀ (i : Fin N) (j : Fin K), 0 < pullCount m r i j ω ∧
      confRadius r (pullCount m r i j ω) < admissibleGap μ γ hnt / 4 := fun i j ↦ by
    have hn_gt : 96 * Real.log (T : ℝ) / (admissibleGap μ γ hnt) ^ 2 < (pullCount m r i j ω : ℝ) :=
      hdiv_lt.trans_le (Nat.cast_le.mpr
        (pullCount_ge_div_of_nonValExplore hNK P₀ M₀ S hS_pos lam hω_supp hr.le i j))
    have hn_pos : (0 : ℝ) < (pullCount m r i j ω : ℝ) := lt_trans (div_pos
      (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hT_ge2)))
      (sq_pos_of_pos hΔ_pos)) hn_gt
    refine ⟨Nat.cast_pos.mp hn_pos, ?_⟩
    rw [confRadius_apply, Real.sqrt_lt' (by positivity)]
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (r : ℝ) + 1)
      (by exact_mod_cast Nat.succ_le_of_lt hr : (r : ℝ) + 1 ≤ T)
    have h6 : 6 * Real.log ((r : ℝ) + 1) / (pullCount m r i j ω : ℝ) ≤
        6 * Real.log (T : ℝ) / (pullCount m r i j ω : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hn_pos.le
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hΔ_pos)).mp hn_gt
    exact h6.trans_lt ((div_lt_iff₀ hn_pos).mpr (by nlinarith))
  let Pu := ucbLcbUserDag m Y r ω; let Pa := ucbLcbArmDag m Ya r ω
  have hP := isPartialRank_ucbLcbDag m Y Ya r ω
  have hcompat := lemm_contains_true (m := m) (Y := Y) (Ya := Ya) (r := r) hnt hω
  have hcomp_u : ∀ (i : Fin N) (j j' : Fin K), admissibleGap μ γ hnt ≤ |μ i j - μ i j'| →
      userStrictPref Pu i j j' ∨ userStrictPref Pu i j' j := fun i j j' hgap ↦ by
    by_contra hn; push Not at hn
    simp only [Pu, userStrictPref_ucbLcbUserDag_iff, ucbLcbUserDag_adj, userUCB_apply,
      userLCB_apply, not_and, not_lt] at hn
    obtain ⟨hj, hjr⟩ := hpull_rad i j; obtain ⟨hj', hj'r⟩ := hpull_rad i j'
    linarith [abs_sub_lt_of_not_sep (mem_goodEvent_iff.mp hω i j hj).1
      (mem_goodEvent_iff.mp hω i j' hj').1 hjr hj'r (hn.2 hj hj') (hn.1 hj' hj)]
  have hcomp_a : ∀ (j : Fin K) (i i' : Fin N), admissibleGap μ γ hnt ≤ |γ j i - γ j i'| →
      armStrictPref Pa j i i' ∨ armStrictPref Pa j i' i := fun j i i' hgap ↦ by
    by_contra hn; push Not at hn
    simp only [Pa, armStrictPref_ucbLcbArmDag_iff, ucbLcbArmDag_adj, armUCB_apply, armLCB_apply,
      not_and, not_lt] at hn
    obtain ⟨hi, hir⟩ := hpull_rad i j; obtain ⟨hi', hi'r⟩ := hpull_rad i' j
    linarith [abs_sub_lt_of_not_sep (mem_goodEvent_iff.mp hω i j hi).2
      (mem_goodEvent_iff.mp hω i' j hi').2 hir hi'r (hn.2 hi hi') (hn.1 hi' hi)]
  obtain ⟨P', hP'_adm, hP'_gap⟩ := exists_mem_admissible_minGap_eq_admissibleGap μ γ hnt
  rcases isAdmissiblePartialRank_iff.mp (mem_admissiblePartialRanks_iff.mp hP'_adm) with
    ⟨hP'_acyc, hP'_compat, hP'_ss⟩
  have hc := (isCompatibleFullRank_iff hP).mp (mem_compatibleFullRanks_iff.mp hcompat)
  have hc' := (isCompatibleFullRank_iff hP'_acyc).mp (mem_compatibleFullRanks_iff.mp hP'_compat)
  have hfull_sub : compatibleFullRanks Pu Pa ⊆ compatibleFullRanks P'.1 P'.2 := fun F hF ↦ by
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hP] at hF
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hP'_acyc]
    refine ⟨fun i j j' hp' ↦ hF.1 i j j' ?_, fun j i i' hp' ↦ hF.2 j i i' ?_⟩
    · rcases hcomp_u i j j' (hP'_gap ▸ minGap_le_user_of_strictPref hp') with h1 | h2
      · exact h1
      · have := (trueUserRank_lt_iff (hnt := hnt)).mp (hc'.1 i j j' hp')
        have := (trueUserRank_lt_iff (hnt := hnt)).mp (hc.1 i j' j h2); linarith
    · rcases hcomp_a j i i' (hP'_gap ▸ minGap_le_arm_of_strictPref hp') with h1 | h2
      · exact h1
      · have := (trueArmRank_lt_iff (hnt := hnt)).mp (hc'.2 j i i' hp')
        have := (trueArmRank_lt_iff (hnt := hnt)).mp (hc.2 j i' i h2); linarith
  have hss_sub : superStableMatchings P'.1 P'.2 ⊆ superStableMatchings Pu Pa := by
    rw [superStableMatchings_eq_iInter_compatibleFullRanks hP'_acyc,
      superStableMatchings_eq_iInter_compatibleFullRanks hP]
    exact Set.biInter_subset_biInter_left hfull_sub
  exact mem_admissiblePartialRanks_iff.mpr
    (isAdmissiblePartialRank_iff.mpr ⟨hP, hcompat, hP'_ss.mono hss_sub⟩)

private theorem mem_stable_of_certified_of_goodEvent {N K : ℕ}
    {P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))}
    (hP₀ : IsPartialRank P₀.1 P₀.2) {M₀ : Fin N ≃. Fin K}
    (hM₀ : M₀ ∈ superStableMatchings P₀.1 P₀.2) (lam : BanditParams N K)
    {Ω : Type*} {m : ℕ → Ω → (Fin N ≃. Fin K)} {Y : ℕ → Fin N → Ω → ℝ}
    {Ya : ℕ → Fin K → Ω → ℝ} {r : ℕ} {ω : Ω}
    (hω : ω ∈ goodEvent m Y Ya lam.userMeans lam.armMeans r)
    (hcert : isCertified P₀ (ucbLcbUserDag m Y r ω) (ucbLcbArmDag m Ya r ω)) :
    M₀ ∈ lam.stableMatchings := by
  have hc := (isCompatibleFullRank_iff (isPartialRank_ucbLcbDag m Y Ya r ω)).mp
    (mem_compatibleFullRanks_iff.mp (lemm_contains_true (m := m) (Y := Y) (Ya := Ya) (r := r)
      lam.noTies_means hω))
  have hcompat₀ : (lam.userRank, lam.armRank) ∈ compatibleFullRanks P₀.1 P₀.2 :=
    (mem_compatibleFullRanks_iff).mpr ((isCompatibleFullRank_iff hP₀).mpr
      ⟨fun i j j' h ↦ lam.userRank_lt_iff.mpr (by
          simpa [lam.userMeans_apply] using
            trueUserRank_lt_iff.mp (hc.1 i j j' (hcert.1 i j j' h))),
       fun j i i' h ↦ lam.armRank_lt_iff.mpr (by
          simpa [lam.armMeans_apply] using
            trueArmRank_lt_iff.mp (hc.2 j i i' (hcert.2 j i i' h)))⟩)
  rw [lam.stableMatchings_eq, prop_spieker hP₀] at *
  exact Set.mem_iInter₂.mp hM₀ (lam.userRank, lam.armRank) hcompat₀

private theorem mem_stableMatchings_of_mem_trueStableMatchings {N K : ℕ} {lam : BanditParams N K}
    {M : Fin N ≃. Fin K}
    (hM : M ∈ trueStableMatchings lam.userMeans lam.armMeans lam.noTies_means) :
    M ∈ lam.stableMatchings := by
  rw [lam.mem_stableMatchings_iff, isStableMatching_iff]
  have hts := isStableMatching_iff.mp ((mem_trueStableMatchings_iff).mp hM)
  intro i j hbp
  rw [isBlockingPair_iff] at hbp
  refine hts i j (isBlockingPair_iff.mpr ⟨?_, ?_⟩)
  · rw [userStrictlyPrefers_iff] at hbp ⊢
    exact fun j₀ hj₀ ↦ trueUserRank_lt_iff.mpr
      (by simpa [lam.userMeans_apply] using lam.userRank_lt_iff.mp (hbp.1 j₀ hj₀))
  · rw [armStrictlyPrefers_iff] at hbp ⊢
    exact fun i₀ hi₀ ↦ trueArmRank_lt_iff.mpr
      (by simpa [lam.armMeans_apply] using lam.armRank_lt_iff.mp (hbp.2 i₀ hi₀))

private theorem integral_finset_sum_fin {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] {P : Measure Ω} [IsFiniteMeasure P] {ι : Type*}
    (s : Finset ι) (f : ι → Ω → ℝ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (integral_add (Integrable.of_finite (f := f a) (μ := P))
      (Integrable.of_finite (f := fun ω ↦ ∑ i ∈ s, f i ω) (μ := P))).trans (by simp [ih])

private theorem wideSubLog_isUniformlyGood {N K : ℕ} [NeZero K] (hN : 1 ≤ N) (hNK : N ≤ K)
    (hK : 2 ≤ K) (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N)))
    (hP₀_acyc : IsPartialRank P₀.1 P₀.2) {M₀ : Fin N ≃. Fin K}
    (hM₀ : M₀ ∈ superStableMatchings P₀.1 P₀.2) (S : List (Fin N ≃. Fin K))
    (hS_pos : 0 < S.length) :
    IsUniformlyGood (detPolicy (wideSubLogChoice hNK P₀ M₀ S hS_pos)) := by
  classical
  rw [isUniformlyGood_iff]
  intro lam _ α hα
  let f := wideSubLogChoice hNK P₀ M₀ S hS_pos
  have hreg_le : ∀ T : ℕ, expectedBinaryRegretPolicy (detPolicy f) lam T ≤
      (valCount S.length T : ℝ) + (K : ℝ) + (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 +
        96 * (K : ℝ) * Real.log (T : ℝ) /
          (admissibleGap lam.userMeans lam.armMeans lam.noTies_means) ^ 2 := fun T ↦ by
    let P := trajMeasure (detPolicy f) lam T
    let m := trajMatch f T
    let Y : ℕ → Fin N → Traj N K T → ℝ := trajUserY T
    let Ya : ℕ → Fin K → Traj N K T → ℝ := trajArmY T
    let goodExplore : Fin T → Set (Traj N K T) := fun t ↦
      {ω | trajWeight (detPolicy f) lam T ω ≠ 0 ∧
        ω ∈ goodEvent m Y Ya lam.userMeans lam.armMeans t.1 ∧
        isValRound S.length t.1 = false ∧
        ¬ isCertified P₀ (ucbLcbUserDag m Y t.1 ω) (ucbLcbArmDag m Ya t.1 ω) ∧
        extendedGS (ucbLcbUserDag m Y t.1 ω) (ucbLcbArmDag m Ya t.1 ω) = none}
    let B₀ : ℝ := (K : ℝ) + 96 * (K : ℝ) * Real.log (T : ℝ) /
      (admissibleGap lam.userMeans lam.armMeans lam.noTies_means) ^ 2
    have hB₀_nonneg : 0 ≤ B₀ := by
      have hlogT : 0 ≤ Real.log (T : ℝ) := by
        rcases eq_or_ne T 0 with rfl | hT0
        · simp
        · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hT0))
      dsimp only [B₀]; positivity
    let c : Traj N K T → ℝ := fun ω ↦ ∑ t : Fin T, (goodExplore t).indicator (fun _ ↦ (1 : ℝ)) ω
    have hc_le : ∀ ω : Traj N K T, c ω ≤ B₀ := fun ω ↦ by
      let F : Finset (Fin T) := Finset.univ.filter fun t ↦ ω ∈ goodExplore t
      have hc_eq : c ω = (F.card : ℝ) := by
        dsimp only [c, F]; rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by by_cases ht : ω ∈ goodExplore t <;> simp [ht]
      rw [hc_eq]
      by_cases hF : F.Nonempty
      · let t₀ := F.max' hF; have ht₀_mem : t₀ ∈ F := Finset.max'_mem F hF
        obtain ⟨ht₀_supp, ht₀_good, _, _, ht₀_none⟩ := (Finset.mem_filter.mp ht₀_mem).2
        have hsub_img : (F.erase t₀).image Fin.val ⊆ (Finset.range t₀.1).filter fun k ↦
            isNonValExplore P₀ S.length m Y Ya k ω = true := fun k hk ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
          have ht_mem := (Finset.mem_erase.mp ht).2
          obtain ⟨_, _, hv, hnc, hnone⟩ := (Finset.mem_filter.mp ht_mem).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Fin.lt_def.mp (lt_of_le_of_ne
            (Finset.le_max' F t ht_mem) (Finset.mem_erase.mp ht).1)),
            isNonValExplore_eq_true_iff.mpr ⟨hv, hnc, hnone⟩⟩
        have hcard_le : F.card ≤ nonValExploreCount P₀ S.length m Y Ya t₀.1 ω + 1 := by
          have := (Finset.card_erase_add_one ht₀_mem).symm
          have := (Finset.card_image_of_injective (F.erase t₀) Fin.val_injective).symm
          have := Finset.card_le_card hsub_img
          dsimp only [nonValExploreCount] at *; rw [← Finset.card_filter]; omega
        by_contra hgt; push Not at hgt
        exact absurd (lemm_admissible_nonVal hN hNK hK P₀ M₀ S hS_pos lam ht₀_supp t₀.2 ht₀_good
          (hgt.trans_le (by exact_mod_cast hcard_le)))
          ((lemm_explore hNK lam.noTies_means ht₀_good).mp ht₀_none)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
        exact hB₀_nonneg
    have hexplore_sum_le : ∑ t : Fin T, P.real (goodExplore t) ≤ B₀ := by
      have hc_int_eq : ∫ ω, c ω ∂P = ∑ t : Fin T, P.real (goodExplore t) :=
        (integral_finset_sum_fin Finset.univ _).trans <| Finset.sum_congr rfl fun t _ ↦
          integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _))
      have hle := integral_mono (μ := P) Integrable.of_finite (integrable_const B₀) hc_le
      rwa [hc_int_eq, integral_const, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul] at hle
    have hround_le : ∀ t : Fin T, P.real {ω | (ω t).1 ∉ lam.stableMatchings} ≤
        (if isValRound S.length t.1 then (1 : ℝ) else 0) +
          P.real (goodEvent m Y Ya lam.userMeans lam.armMeans t.1)ᶜ +
          P.real (goodExplore t) := fun t ↦ by
      by_cases hval : isValRound S.length t.1 = true
      · simp only [hval, ↓reduceIte]
        linarith [measureReal_le_one (μ := P) (s := {ω | (ω t).1 ∉ lam.stableMatchings}),
          measureReal_nonneg (μ := P) (s := (goodEvent m Y Ya lam.userMeans lam.armMeans t.1)ᶜ),
          measureReal_nonneg (μ := P) (s := goodExplore t)]
      · simp only [Bool.not_eq_true] at hval
        simp only [hval, Bool.false_eq_true, ↓reduceIte, zero_add]
        refine (measureReal_le_of_subset_compl_supp_union f lam ?_).trans (measureReal_union_le _ _)
        intro ω hnot
        by_cases hsupp : trajWeight (detPolicy f) lam T ω = 0
        · exact Or.inl hsupp
        · refine Or.inr ?_
          by_cases hg : ω ∈ goodEvent m Y Ya lam.userMeans lam.armMeans t.1
          · have hm_eq := trajMatch_eq_wideSubLogChoice_of_supp hNK P₀ M₀ S hS_pos lam hsupp t.2
            dsimp only at hm_eq
            have hstep := trajMatch_eq_of_trajWeight_ne_zero f lam hsupp t.2
            by_cases hcert : isCertified P₀ (ucbLcbUserDag m Y t.1 ω) (ucbLcbArmDag m Ya t.1 ω)
            · rw [ite_eq_right_iff.mpr (by simp [hval])] at hm_eq
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd (isCertifiedB_eq_true_iff.mpr hcert) h)]
                at hm_eq
              exact absurd ((hstep.symm.trans hm_eq) ▸
                mem_stable_of_certified_of_goodEvent hP₀_acyc hM₀ lam hg hcert) hnot
            · refine Or.inr ⟨hsupp, hg, hval, hcert, ?_⟩
              cases hegs : extendedGS (ucbLcbUserDag m Y t.1 ω) (ucbLcbArmDag m Ya t.1 ω) with
              | none => rfl
              | some M =>
                rw [ite_eq_right_iff.mpr (by simp [hval])] at hm_eq
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd (isCertifiedB_eq_true_iff.mp h) hcert),
                  hegs] at hm_eq
                exact absurd ((hstep.symm.trans hm_eq) ▸
                  mem_stableMatchings_of_mem_trueStableMatchings
                    (mem_trueStableMatchings_of_goodEvent_of_extendedGS_eq_some
                      lam.noTies_means hg hegs)) hnot
          · exact Or.inl hg
    have hval_sum : ∑ t : Fin T, (if isValRound S.length t.1 then (1 : ℝ) else 0) =
        (valCount S.length T : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ if isValRound S.length t then (1 : ℝ) else 0) T,
        valCount_eq_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp
    rw [expectedBinaryRegretPolicy_def]
    calc ∑ t : Fin T, P.real {ω | (ω t).1 ∉ lam.stableMatchings}
        ≤ (∑ t : Fin T, if isValRound S.length t.1 then (1 : ℝ) else 0) +
            (∑ t : Fin T, P.real (goodEvent m Y Ya lam.userMeans lam.armMeans t.1)ᶜ) +
            ∑ t : Fin T, P.real (goodExplore t) := by
          refine (Finset.sum_le_sum fun t _ ↦ hround_le t).trans_eq ?_
          simp only [Finset.sum_add_distrib]
      _ ≤ (valCount S.length T : ℝ) + (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 + B₀ := by
          rw [hval_sum]
          exact add_le_add (add_le_add_right (sum_badEvent_le f lam T) _) hexplore_sum_le
      _ = _ := by dsimp only [B₀]; ring
  have hc_o : (fun _ : ℕ ↦ (K : ℝ) + (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3) =o[atTop]
      fun T : ℕ ↦ (T : ℝ) ^ α :=
    Asymptotics.isLittleO_const_left.mpr (Or.inr <|
      ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).congr fun T ↦
        (Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)).symm)
  have hlog_o : (fun T : ℕ ↦ 96 * (K : ℝ) * Real.log (T : ℝ) /
      (admissibleGap lam.userMeans lam.armMeans lam.noTies_means) ^ 2) =o[atTop]
      fun T : ℕ ↦ (T : ℝ) ^ α :=
    (((isLittleO_log_rpow_atTop hα).comp_tendsto tendsto_natCast_atTop_atTop).const_mul_left
      (96 * (K : ℝ) / (admissibleGap lam.userMeans lam.armMeans lam.noTies_means) ^ 2)).congr'
      (Eventually.of_forall fun T ↦ by simp only [Function.comp_def]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hsum_O : (fun T : ℕ ↦ (valCount S.length T : ℝ) + (K : ℝ) +
      (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 + 96 * (K : ℝ) * Real.log (T : ℝ) /
        (admissibleGap lam.userMeans lam.armMeans lam.noTies_means) ^ 2) =O[atTop]
      fun T : ℕ ↦ (T : ℝ) ^ α :=
    (((valCount_isLittleO S.length hα).add hc_o).add hlog_o).isBigO.congr'
      (Eventually.of_forall fun T ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun T ↦ ?_)).trans hsum_O
  rw [one_mul, Real.norm_of_nonneg (expectedBinaryRegretPolicy_nonneg _ _ _),
    Real.norm_of_nonneg ?_]
  · exact hreg_le T
  · rcases eq_or_ne T 0 with rfl | hT0
    · simp only [Nat.cast_zero, Real.log_zero, mul_zero, zero_div, add_zero]; positivity
    · have := Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hT0) :
        (1 : ℝ) ≤ T)
      positivity

private theorem pullCount_ge_valCount_div_of_supp {N K T : ℕ} [NeZero K] (hNK : N ≤ K)
    (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))) (M₀ : Fin N ≃. Fin K)
    (S : List (Fin N ≃. Fin K)) (hS_pos : 0 < S.length) (lam : BanditParams N K)
    {ω : Traj N K T}
    (hω : trajWeight (detPolicy (wideSubLogChoice hNK P₀ M₀ S hS_pos)) lam T ω ≠ 0)
    {r : ℕ} (hr : r ≤ T) {idx : Fin S.length} {i : Fin N} {j : Fin K}
    (hMij : (S.get idx) i = some j) :
    valCount S.length r / S.length ≤
      pullCount (trajMatch (wideSubLogChoice hNK P₀ M₀ S hS_pos) T) r i j ω := by
  let f := wideSubLogChoice hNK P₀ M₀ S hS_pos; let m := trajMatch f T
  refine pullCount_ge_div_of_witness m hS_pos (d := idx.1) (valCount S.length) fun q ↦ ?_
  have hlt : q.1 * S.length + idx.1 < valCount S.length r := by
    have h1 : q.1 * S.length + idx.1 < (q.1 + 1) * S.length := by
      rw [add_mul, one_mul]; exact Nat.add_lt_add_left idx.2 _
    exact lt_of_lt_of_le (h1.trans_le (Nat.mul_le_mul_right S.length q.2))
      (Nat.div_mul_le_self _ S.length)
  obtain ⟨k, hkr, hval, hcnt⟩ := exists_valCount_eq_of_lt hlt
  refine ⟨k, hkr, hcnt, ?_⟩
  have hm_q := trajMatch_eq_wideSubLogChoice_of_supp hNK P₀ M₀ S hS_pos lam hω (hkr.trans_le hr)
  dsimp only at hm_q
  have hmod : (q.1 * S.length + idx.1) % S.length = idx.1 := by
    rw [mul_comm q.1 S.length, Nat.mul_add_mod, Nat.mod_eq_of_lt idx.2]
  have hget : S.get ⟨(q.1 * S.length + idx.1) % S.length, Nat.mod_lt _ hS_pos⟩ = S.get idx := by
    congr 1; exact Fin.ext hmod
  rw [show m k ω = trajMatch (wideSubLogChoice hNK P₀ M₀ S hS_pos) T k ω from rfl,
    hm_q, ite_eq_left_iff.mpr (by simp [hval]), hcnt, hget, hMij]

private theorem wideSubLog_regret_O1 {N K : ℕ} [NeZero K] (hN : 1 ≤ N) (hNK : N ≤ K) (hK : 2 ≤ K)
    (θ : BanditParams N K) (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N)))
    (hP₀ : P₀ ∈ admissiblePartialRanks θ.userRank θ.armRank)
    {M₀ : Fin N ≃. Fin K} (hM₀ : M₀ ∈ superStableMatchings P₀.1 P₀.2)
    (hlocked : (∀ i j j', userStrictPref P₀.1 i j j' →
        (i, j) ∈ lockedPairs θ ∧ (i, j') ∈ lockedPairs θ) ∧
      (∀ j i i', armStrictPref P₀.2 j i i' → (i, j) ∈ lockedPairs θ ∧ (i', j) ∈ lockedPairs θ))
    (S : List (Fin N ≃. Fin K)) (hS_pos : 0 < S.length)
    (hS_stable : ∀ M ∈ S, M ∈ θ.stableMatchings)
    (hS_cover : ∀ p ∈ lockedPairs θ, ∃ M ∈ S, M p.1 = some p.2) :
    (fun T : ℕ ↦ expectedBinaryRegretPolicy (detPolicy (wideSubLogChoice hNK P₀ M₀ S hS_pos)) θ T)
      =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  classical
  let f := wideSubLogChoice hNK P₀ M₀ S hS_pos
  have hP₀_adm := (isAdmissiblePartialRank_iff).mp ((mem_admissiblePartialRanks_iff).mp hP₀)
  have hM₀_stable : M₀ ∈ θ.stableMatchings := by
    rw [θ.stableMatchings_eq]; exact corr_super_stable hP₀ hM₀
  have hΔ_pos :=
    minGap_pos_of_isPartialRank_of_superStable_nonempty hN hK hP₀_adm.1 ⟨M₀, hM₀⟩ θ.noTies_means
  obtain ⟨T₁, hT₁⟩ := eventually_targetVal_sub_le_valCount hS_pos
  have hlog : Tendsto (fun t : ℕ ↦ Real.log ((t : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_rad : Tendsto (fun t : ℕ ↦
      Real.sqrt (12 * Real.log ((t : ℝ) + 1) / (Real.log ((t : ℝ) + 2)) ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℕ ↦ Real.sqrt (12 / Real.log ((t : ℝ) + 2))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop hlog)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hl1 : 0 < Real.log ((t : ℝ) + 2) := Real.log_pos (by exact_mod_cast (by omega : 1 < t + 2))
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      (by linarith : (t : ℝ) + 1 ≤ (t : ℝ) + 2)
    refine Real.sqrt_le_sqrt <| (by gcongr : 12 * Real.log ((t : ℝ) + 1) /
      (Real.log ((t : ℝ) + 2)) ^ 2 ≤ 12 * Real.log ((t : ℝ) + 2) /
      (Real.log ((t : ℝ) + 2)) ^ 2).trans_eq (by rw [sq, mul_div_mul_right _ _ hl1.ne'])
  have hlog_ge : ∀ᶠ t : ℕ in atTop, (4 : ℝ) ≤ (Real.log ((t : ℝ) + 2)) ^ 2 :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog).eventually_ge_atTop 4
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (eventually_ge_atTop T₁ |>.and
    (hlog_ge.and (hlim_rad.eventually (Iio_mem_nhds (by positivity : 0 <
      minGap P₀.1 P₀.2 θ.userMeans θ.armMeans / 4)))))
  have hbound : ∀ T : ℕ, expectedBinaryRegretPolicy (detPolicy f) θ T ≤
      (T₀ : ℝ) + (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3 := fun T ↦ by
    let P := trajMeasure (detPolicy f) θ T; let m := trajMatch f T
    let Y : ℕ → Fin N → Traj N K T → ℝ := trajUserY T
    let Ya : ℕ → Fin K → Traj N K T → ℝ := trajArmY T
    have hround_ge : ∀ t : Fin T, T₀ ≤ t.1 →
        P.real {ω | (ω t).1 ∉ θ.stableMatchings} ≤
          P.real (goodEvent m Y Ya θ.userMeans θ.armMeans t.1)ᶜ := fun t ht ↦ by
      obtain ⟨ht_T1, ht_log4, ht_rad⟩ := hT₀ t.1 ht
      refine measureReal_le_of_subset_compl_supp_union f θ fun ω hnot ↦ ?_
      by_cases hsupp : trajWeight (detPolicy f) θ T ω = 0
      · exact Or.inl hsupp
      · refine Or.inr ?_; intro hg
        have hm_eq := trajMatch_eq_wideSubLogChoice_of_supp hNK P₀ M₀ S hS_pos θ hsupp t.2
        dsimp only at hm_eq
        have hstep := trajMatch_eq_of_trajWeight_ne_zero f θ hsupp t.2
        by_cases hval : isValRound S.length t.1 = true
        · exact hnot (((hstep.symm.trans (hm_eq.trans (ite_eq_left_iff.mpr (by simp [hval]))))) ▸
            hS_stable _ (List.get_mem _ _))
        · simp only [Bool.not_eq_true] at hval
          have hceil_ge : 2 ≤ Nat.ceil ((Real.log ((t.1 : ℝ) + 2)) ^ 2) := Nat.succ_le_of_lt
            (Nat.lt_ceil.mpr (by rw [Nat.cast_one]; linarith))
          have hdiv : Nat.ceil ((Real.log ((t.1 : ℝ) + 2)) ^ 2) - 1 ≤
              valCount S.length t.1 / S.length :=
            (Nat.mul_div_cancel_left _ hS_pos).symm.trans_le (Nat.div_le_div_right <| by
              rw [Nat.mul_sub_one]; exact hT₁ t.1 ht_T1)
          have hn_low : (Real.log ((t.1 : ℝ) + 2)) ^ 2 / 2 ≤
              ((valCount S.length t.1 / S.length : ℕ) : ℝ) := by
            have h2 : (Real.log ((t.1 : ℝ) + 2)) ^ 2 - 1 ≤
                ((Nat.ceil ((Real.log ((t.1 : ℝ) + 2)) ^ 2) - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
              linarith [Nat.le_ceil ((Real.log ((t.1 : ℝ) + 2)) ^ 2)]
            exact (by linarith : (Real.log ((t.1 : ℝ) + 2)) ^ 2 / 2 ≤
              (Real.log ((t.1 : ℝ) + 2)) ^ 2 - 1).trans (h2.trans (Nat.cast_le.mpr hdiv))
          have hlocked_rad : ∀ p ∈ lockedPairs θ, 0 < pullCount m t.1 p.1 p.2 ω ∧
              confRadius t.1 (pullCount m t.1 p.1 p.2 ω) <
                minGap P₀.1 P₀.2 θ.userMeans θ.armMeans / 4 := fun p hp ↦ by
            obtain ⟨M, hMS, hMij⟩ := hS_cover p hp
            obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hMS
            have hpc_real : (Real.log ((t.1 : ℝ) + 2)) ^ 2 / 2 ≤ (pullCount m t.1 p.1 p.2 ω : ℝ) :=
              hn_low.trans (Nat.cast_le.mpr
                (pullCount_ge_valCount_div_of_supp hNK P₀ M₀ S hS_pos θ hsupp t.2.le hMij))
            refine ⟨Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hpc_real), ?_⟩
            calc confRadius t.1 (pullCount m t.1 p.1 p.2 ω)
                = Real.sqrt (6 * Real.log ((t.1 : ℝ) + 1) / (pullCount m t.1 p.1 p.2 ω : ℝ)) :=
                  confRadius_apply _ _
              _ ≤ Real.sqrt (12 * Real.log ((t.1 : ℝ) + 1) / (Real.log ((t.1 : ℝ) + 2)) ^ 2) := by
                  rw [show 12 * Real.log ((t.1 : ℝ) + 1) / (Real.log ((t.1 : ℝ) + 2)) ^ 2 =
                    6 * Real.log ((t.1 : ℝ) + 1) / ((Real.log ((t.1 : ℝ) + 2)) ^ 2 / 2) by ring]
                  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (mul_nonneg (by norm_num)
                    (Real.log_nonneg (by exact_mod_cast Nat.succ_pos t.1)))
                    (by positivity) hpc_real)
              _ < minGap P₀.1 P₀.2 θ.userMeans θ.armMeans / 4 := ht_rad
          have hθ_comp :=
            (isCompatibleFullRank_iff hP₀_adm.1).mp (mem_compatibleFullRanks_iff.mp hP₀_adm.2.1)
          have hcert : isCertified P₀ (ucbLcbUserDag m Y t.1 ω) (ucbLcbArmDag m Ya t.1 ω) := by
            refine ⟨fun i j j' hp ↦ ?_, fun j i i' hp ↦ ?_⟩
            · obtain ⟨hp1, _⟩ := hlocked_rad (i, j) (hlocked.1 i j j' hp).1
              obtain ⟨hp2, _⟩ := hlocked_rad (i, j') (hlocked.1 i j j' hp).2
              have hlt : θ.userMeans i j' < θ.userMeans i j := by
                simpa [θ.userMeans_apply] using (θ.userRank_lt_iff).mp (hθ_comp.1 i j j' hp)
              have hgap := (abs_of_pos (sub_pos.mpr hlt)) ▸ minGap_le_user_of_strictPref
                (Pa := P₀.2) (μ := θ.userMeans) (γ := θ.armMeans) hp
              rw [userStrictPref_ucbLcbUserDag_iff, ucbLcbUserDag_adj]
              exact ⟨hp2, hp1, by rw [userUCB_apply, userLCB_apply]; linarith
                [(abs_sub_le_iff.mp (mem_goodEvent_iff.mp hg i j' hp2).1).2,
                 (abs_sub_le_iff.mp (mem_goodEvent_iff.mp hg i j hp1).1).1]⟩
            · obtain ⟨hp1, _⟩ := hlocked_rad (i, j) (hlocked.2 j i i' hp).1
              obtain ⟨hp2, _⟩ := hlocked_rad (i', j) (hlocked.2 j i i' hp).2
              have hlt : θ.armMeans j i' < θ.armMeans j i := by
                simpa [θ.armMeans_apply] using (θ.armRank_lt_iff).mp (hθ_comp.2 j i i' hp)
              have hgap := (abs_of_pos (sub_pos.mpr hlt)) ▸ minGap_le_arm_of_strictPref
                (Pu := P₀.1) (μ := θ.userMeans) (γ := θ.armMeans) hp
              rw [armStrictPref_ucbLcbArmDag_iff, ucbLcbArmDag_adj]
              exact ⟨hp2, hp1, by rw [armUCB_apply, armLCB_apply]; linarith
                [(abs_sub_le_iff.mp (mem_goodEvent_iff.mp hg i' j hp2).2).2,
                 (abs_sub_le_iff.mp (mem_goodEvent_iff.mp hg i j hp1).2).1]⟩
          rw [ite_eq_right_iff.mpr (by simp [hval])] at hm_eq
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (isCertifiedB_eq_true_iff.mpr hcert) h)] at hm_eq
          exact hnot ((hstep.symm.trans hm_eq) ▸ hM₀_stable)
    have hinit_sum : (∑ t : Fin T, if t.1 < T₀ then (1 : ℝ) else 0) ≤ (T₀ : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
        ((Finset.card_le_card fun k hk ↦ by
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2).trans_eq (Finset.card_range T₀))
    rw [expectedBinaryRegretPolicy_def]
    refine ((Finset.sum_le_sum fun t _ ↦ ?_).trans_eq Finset.sum_add_distrib).trans
      (add_le_add hinit_sum (sum_badEvent_le f θ T))
    by_cases ht : t.1 < T₀
    · simp only [ht, ↓reduceIte]
      linarith [measureReal_le_one (μ := P) (s := {ω | (ω t).1 ∉ θ.stableMatchings}),
        measureReal_nonneg (μ := P) (s := (goodEvent m Y Ya θ.userMeans θ.armMeans t.1)ᶜ)]
    · simp only [ht, ↓reduceIte, zero_add]; exact hround_ge t (Nat.le_of_not_lt ht)
  refine Asymptotics.IsBigO.of_bound ((T₀ : ℝ) + (N : ℝ) * (K : ℝ) * Real.pi ^ 2 / 3)
    (Eventually.of_forall fun T ↦ ?_)
  rw [Real.norm_of_nonneg (expectedBinaryRegretPolicy_nonneg _ _ _), norm_one, mul_one]
  exact hbound T

end WideSubLogPolicyConstruction

section MainTheorem

/-- **Corollary 4 (`\label{corr:wide_sub_log}`, `appendix_lower_v2.tex:75–77`,
`proof_app_lower.tex:78–87`)**: given an interior instance `θ : BanditParams N K` (`N ≤ K`),
an admissible partial ranking `P₀ ∈ admissiblePartialRanks θ.userRank θ.armRank`, a super-stable
matching `M₀ ∈ superStableMatchings P₀.1 P₀.2`, and the condition that every strict comparison in
`P₀` involves only locked pairs of `θ`, there exists a policy `π : Policy N K` that is uniformly
good across all interior instances and has `O_θ(1)` expected binary stable regret at `θ`. -/
theorem exists_uniformlyGood_O1_of_all_locked_partialRank {N K : ℕ} (hNK : N ≤ K)
    (θ : BanditParams N K) (_hθ : θ.isInterior)
    (P₀ : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N)))
    (hP₀ : P₀ ∈ admissiblePartialRanks θ.userRank θ.armRank)
    {M₀ : Fin N ≃. Fin K} (hM₀ : M₀ ∈ superStableMatchings P₀.1 P₀.2)
    (hlocked : (∀ i j j', userStrictPref P₀.1 i j j' →
        (i, j) ∈ lockedPairs θ ∧ (i, j') ∈ lockedPairs θ) ∧
      (∀ j i i', armStrictPref P₀.2 j i i' → (i, j) ∈ lockedPairs θ ∧ (i', j) ∈ lockedPairs θ)) :
    ∃ π : Policy N K, IsUniformlyGood π ∧
      (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact exists_uniformlyGood_O1_zero θ
  · by_cases hK : K ≤ 1
    · obtain ⟨rfl, rfl⟩ : N = 1 ∧ K = 1 := by omega
      exact exists_uniformlyGood_O1_one_one θ
    · have hK2 : 2 ≤ K := by omega
      have : NeZero K := ⟨by omega⟩
      let pickM (p : Fin N × Fin K) : Fin N ≃. Fin K :=
        if hp : p ∈ lockedPairs θ then Classical.choose ((mem_lockedPairs_iff).mp hp) else M₀
      let S : List (Fin N ≃. Fin K) :=
        M₀ :: ((Finset.univ.filter fun p ↦ p ∈ lockedPairs θ).toList.map pickM)
      have hS_pos : 0 < S.length := by simp [S]
      have hS_stable : ∀ M ∈ S, M ∈ θ.stableMatchings := fun M hM ↦ by
        rcases List.mem_cons.mp hM with rfl | hmem
        · rw [θ.stableMatchings_eq]; exact corr_super_stable hP₀ hM₀
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
          have hpl := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
          dsimp only [pickM]; rw [dite_eq_left hpl]
          exact (Classical.choose_spec ((mem_lockedPairs_iff).mp hpl)).1
      have hS_cover : ∀ p ∈ lockedPairs θ, ∃ M ∈ S, M p.1 = some p.2 := fun p hp ↦
        ⟨pickM p, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩), rfl⟩), by
          dsimp only [pickM]; rw [dite_eq_left hp]
          exact (Classical.choose_spec ((mem_lockedPairs_iff).mp hp)).2⟩
      exact ⟨detPolicy (wideSubLogChoice hNK P₀ M₀ S hS_pos),
        wideSubLog_isUniformlyGood hN hNK hK2 P₀ ((isAdmissiblePartialRank_iff).mp
          ((mem_admissiblePartialRanks_iff).mp hP₀)).1 hM₀ S hS_pos,
        wideSubLog_regret_O1 hN hNK hK2 θ P₀ hP₀ hM₀ hlocked S hS_pos hS_stable hS_cover⟩

end MainTheorem

end Papers.arxiv_2506_15926
