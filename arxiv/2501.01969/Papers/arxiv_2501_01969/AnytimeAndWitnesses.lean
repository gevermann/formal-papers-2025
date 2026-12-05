module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, Alexander Shen,
   Tomasz Steifer, "Optimal bounds for dissatisfaction in perpetual voting", arXiv:2501.01969,
   https://arxiv.org/abs/2501.01969. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01969.Defs
public import Papers.arxiv_2501_01969.LowerBounds
public import Papers.arxiv_2501_01969.ExponentialWeights
public import Papers.arxiv_2501_01969.Romashchenko
public import Papers.arxiv_2501_01969.KolmogorovBound

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anytime Strategy (Remark 1) and Non-Vacuity Witnesses

Formalizes **Remark 1** (`main.tex:291-293`) of Alexander Kozachinskiy, Alexander Shen, and
Tomasz Steifer, *Optimal bounds for dissatisfaction in perpetual voting* (`arXiv:2501.01969`),
removing prior knowledge of both the conflict bound `C` and the time horizon `T` via the doubling
trick, together with concrete non-degenerate joint-hypothesis witnesses for the headline
definitions and theorems.

## Main results

* `Papers.arxiv_2501_01969.remark_unknown_C_T_tuple_all`: single strategy independent of `T`
  and `C` achieving the smoothed-logarithm Theorem 1 bound in tuple `C`-conflict perpetual voting.
* `Papers.arxiv_2501_01969.remark_unknown_C_T_all`: subset-conflict version of the anytime
  smoothed-logarithm bound.
* `Papers.arxiv_2501_01969.remark_unknown_C_T_tuple`,
  `Papers.arxiv_2501_01969.remark_unknown_C_T`: literal **Remark 1** (`main.tex:291-293`)
  achieving `T ^ (1 - 1 / k) * C ^ (1 / k) * (Real.log N * Real.log C) ^ W` simultaneously for
  all `T` and `C` (with `1 < Real.log N * Real.log C`) via a single strategy independent of
  `T` and `C`.
* Concrete non-degenerate witnesses (`witness_isApprovalVote`,
  `witness_isPerpetualEquality_and_compassionate`, `witness_perpetual_voting_play`,
  `witness_thm_kolmogorov_params`, `witness_rom_gen_parallelepiped`).
-/

public section

namespace Papers.arxiv_2501_01969

/-! ### History Slicing, Padding, and Prefix Helpers -/

private theorem historyOfProfiles_congr {k N T₁ T₂ : ℕ} (σ : DMStrategy k N)
    (S₁ : Fin T₁ → Profile k N) (S₂ : Fin T₂ → Profile k N)
    (t : ℕ) (ht₁ : t ≤ T₁) (ht₂ : t ≤ T₂)
    (heq : ∀ (j : ℕ) (hj : j < t),
      S₁ ⟨j, lt_of_lt_of_le hj ht₁⟩ = S₂ ⟨j, lt_of_lt_of_le hj ht₂⟩) :
    historyOfProfiles σ S₁ t ht₁ = historyOfProfiles σ S₂ t ht₂ := by
  induction t with
  | zero =>
      rw [historyOfProfiles_zero, historyOfProfiles_zero]
  | succ t ih =>
      rw [historyOfProfiles_succ, historyOfProfiles_succ]
      have hprev := ih (Nat.le_of_succ_le ht₁) (Nat.le_of_succ_le ht₂)
        (fun j hj ↦ heq j (Nat.lt_succ_of_lt hj))
      have hlast : S₁ ⟨t, ht₁⟩ = S₂ ⟨t, ht₂⟩ := heq t (Nat.lt_succ_self t)
      rw [hprev, hlast]

private theorem take_historyOfProfiles {k N T : ℕ} (σ : DMStrategy k N)
    (S : Fin T → Profile k N) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    (historyOfProfiles σ S t₂ ht₂).take t₁ = historyOfProfiles σ S t₁ (h.trans ht₂) := by
  induction t₂ with
  | zero =>
      have h0 : t₁ = 0 := Nat.eq_zero_of_le_zero h
      subst h0
      simp
  | succ t₂ ih =>
      by_cases hle : t₁ ≤ t₂
      · rw [historyOfProfiles_succ, List.take_append_of_le_length
          (by rw [length_historyOfProfiles]; exact hle)]
        exact ih hle (Nat.le_of_succ_le ht₂)
      · have heq : t₁ = t₂ + 1 := by omega
        subst heq
        rw [List.take_of_length_le (by rw [length_historyOfProfiles])]

private theorem histDissatisfaction_historyOfProfiles_mono {k N T : ℕ} (σ : DMStrategy k N)
    (S : Fin T → Profile k N) (i : Fin N) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    histDissatisfaction (historyOfProfiles σ S t₁ (h.trans ht₂)) i ≤
      histDissatisfaction (historyOfProfiles σ S t₂ ht₂) i := by
  have hsplit : historyOfProfiles σ S t₂ ht₂ =
      historyOfProfiles σ S t₁ (h.trans ht₂) ++ (historyOfProfiles σ S t₂ ht₂).drop t₁ := by
    rw [← take_historyOfProfiles σ S h ht₂, List.take_append_drop]
  rw [hsplit, histDissatisfaction_append]
  exact Nat.le_add_right _ _

private theorem tupleConflictNumber_slice_le {k N T a len : ℕ} (h : a + len ≤ T)
    (S : Fin T → Profile k N) :
    tupleConflictNumber (fun r : Fin len ↦ S ⟨a + r.val, by omega⟩) ≤
      tupleConflictNumber S := by
  rw [tupleConflictNumber_le_iff]
  intro tup
  refine (le_trans ?_ (tupleConflictCount_le_tupleConflictNumber S tup))
  rw [tupleConflictCount_eq_card, tupleConflictCount_eq_card]
  refine Finset.card_le_card_of_injOn (fun r : Fin len ↦ (⟨a + r.val, by omega⟩ : Fin T)) ?_ ?_
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr
  · intro r₁ _ r₂ _ heq
    have hval : a + r₁.val = a + r₂.val := congrArg Fin.val heq
    exact Fin.ext (by omega)

private theorem tupleGuaranteesDissatisfaction_le_rounds {k N T T' C : ℕ} {B : ℝ}
    (hk : 0 < k) {σ : DMStrategy k N} (hσ : TupleGuaranteesDissatisfaction σ T C B)
    (hT : T' ≤ T) :
    TupleGuaranteesDissatisfaction σ T' C B := by
  rw [tupleGuaranteesDissatisfaction_iff] at hσ ⊢
  intro S' hS' i
  let S : Fin T → Profile k N :=
    fun r ↦ if h : r.val < T' then S' ⟨r.val, h⟩ else allApprove k N
  have hconf : tupleConflictNumber S ≤ C := by
    rw [tupleConflictNumber_le_iff]
    intro tup
    refine (le_trans ?_ ((tupleConflictCount_le_tupleConflictNumber S' tup).trans hS'))
    rw [tupleConflictCount_eq_card, tupleConflictCount_eq_card]
    have hsub : ∀ r : Fin T, TupleInConflict (S r) tup → r.val < T' := by
      intro r hr
      by_contra hge
      have hni := hr ⟨0, hk⟩
      simp only [S, hge, ↓reduceDIte, mem_allApprove, not_true_eq_false] at hni
    by_cases hT'0 : T' = 0
    · have hempty : (Finset.univ.filter fun r : Fin T ↦ TupleInConflict (S r) tup) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ hr
        have := hsub r hr
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hT'pos : 0 < T' := Nat.pos_of_ne_zero hT'0
      refine Finset.card_le_card_of_injOn
        (fun r : Fin T ↦ if h : r.val < T' then (⟨r.val, h⟩ : Fin T') else ⟨0, hT'pos⟩) ?_ ?_
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hlt := hsub r hr
        simp only [hlt, ↓reduceDIte]
        simpa only [S, hlt, ↓reduceDIte] using hr
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
        have hlt₁ := hsub r₁ hr₁
        have hlt₂ := hsub r₂ hr₂
        simp only [hlt₁, hlt₂, ↓reduceDIte] at heq
        have hval : r₁.val = r₂.val := congrArg (Fin.val : Fin T' → ℕ) heq
        exact Fin.ext hval
  have hhist : historyOfProfiles σ S T' hT = historyOfProfiles σ S' T' le_rfl :=
    historyOfProfiles_congr σ S S' T' hT le_rfl (fun j hj ↦ by simp [S, hj])
  have hdis_le :
      dissatisfaction (playOfProfiles σ S') i ≤ dissatisfaction (playOfProfiles σ S) i := by
    rw [← histDissatisfaction_historyOfProfiles, ← histDissatisfaction_historyOfProfiles, ← hhist]
    exact histDissatisfaction_historyOfProfiles_mono σ S i hT le_rfl
  exact (Nat.cast_le.mpr hdis_le).trans (hσ S hconf i)

/-! ### Base Rate and `k = 1` Case -/

/-- Base Theorem 1 smoothed-logarithm bound `T^(1 - 1/k) * C^(1/k) * (log(N+2) * log(C+2))^W`. -/
private noncomputable def fBase (k : ℕ) (W : ℝ) (N T C : ℕ) : ℝ :=
  (T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) *
    (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W

private theorem log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he

private theorem fBase_nonneg (k : ℕ) (W : ℝ) (N T C : ℕ) : 0 ≤ fBase k W N T C := by
  unfold fBase
  have hN2 : (2 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N + 2 by omega)
  have hC2 : (2 : ℝ) ≤ ((C + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ C + 2 by omega)
  have hlogN : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlogC : 0 ≤ Real.log ((C + 2 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  positivity

private theorem fBase_zero_conflict {k : ℕ} (hk : 0 < k) (W : ℝ) (N T : ℕ) :
    fBase k W N T 0 = 0 := by
  unfold fBase
  have hexp : (1 : ℝ) / (k : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_zero, Real.zero_rpow hexp, mul_zero, zero_mul]

private theorem one_le_log_add2_mul_log_add2 {N C : ℕ} (hN : 1 ≤ N) (hC : 1 ≤ C) :
    1 ≤ Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ) := by
  have hN3 : (3 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 2 by omega)
  have hC3 : (3 : ℝ) ≤ ((C + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ C + 2 by omega)
  have hlogN : 1 ≤ Real.log ((N + 2 : ℕ) : ℝ) :=
    log_three_gt_one.le.trans (Real.log_le_log (by norm_num) hN3)
  have hlogC : 1 ≤ Real.log ((C + 2 : ℕ) : ℝ) :=
    log_three_gt_one.le.trans (Real.log_le_log (by norm_num) hC3)
  nlinarith

private theorem one_le_fBase {k N T C : ℕ} {W : ℝ} (hk : 0 < k) (hW : 0 ≤ W)
    (hN : 1 ≤ N) (hT : 1 ≤ T) (hC : 1 ≤ C) :
    1 ≤ fBase k W N T C := by
  unfold fBase
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp1 : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
    linarith
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hTpow : 1 ≤ (T : ℝ) ^ (1 - 1 / (k : ℝ)) := Real.one_le_rpow hT1 hexp1
  have hCpow : 1 ≤ (C : ℝ) ^ (1 / (k : ℝ)) := Real.one_le_rpow hC1 (by positivity)
  have hprod : 1 ≤ Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ) :=
    one_le_log_add2_mul_log_add2 hN hC
  have hLpow : 1 ≤ (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W :=
    Real.one_le_rpow hprod hW
  have h1 : 1 ≤ (T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) := by nlinarith
  nlinarith

private theorem fBase_mono_C {k N T C₁ C₂ : ℕ} {W : ℝ} (hW : 0 ≤ W) (hC : C₁ ≤ C₂) :
    fBase k W N T C₁ ≤ fBase k W N T C₂ := by
  unfold fBase
  have hN2 : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 2 by omega)
  have hlogN : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) := Real.log_nonneg hN2
  have hlogC₁ : 0 ≤ Real.log ((C₁ + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ C₁ + 2 by omega))
  have hlogC_le : Real.log ((C₁ + 2 : ℕ) : ℝ) ≤ Real.log ((C₂ + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show C₁ + 2 ≤ C₂ + 2 by omega))
  have hC_le : (C₁ : ℝ) ^ (1 / (k : ℝ)) ≤ (C₂ : ℝ) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hC) (by positivity)
  have hL_le :
      (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C₁ + 2 : ℕ) : ℝ)) ^ W ≤
        (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C₂ + 2 : ℕ) : ℝ)) ^ W :=
    Real.rpow_le_rpow (mul_nonneg hlogN hlogC₁) (mul_le_mul_of_nonneg_left hlogC_le hlogN) hW
  exact mul_le_mul (mul_le_mul_of_nonneg_left hC_le (by positivity)) hL_le
    (Real.rpow_nonneg (mul_nonneg hlogN hlogC₁) W) (by positivity)

private theorem remark_unknown_C_T_tuple_all_one :
    ∃ W : ℝ, 0 < W ∧ ∀ N : ℕ, ∃ σ : DMStrategy 1 N, ∀ T C : ℕ,
      TupleGuaranteesDissatisfaction σ T C (fBase 1 W N T C) := by
  refine ⟨1, by norm_num, fun N ↦ ⟨fun _ _ ↦ ⟨0, Nat.zero_lt_one⟩, fun T C ↦ ?_⟩⟩
  rw [tupleGuaranteesDissatisfaction_iff]
  intro S hS i
  have hdis_le_C : dissatisfaction (playOfProfiles (fun _ _ ↦ ⟨0, Nat.zero_lt_one⟩) S) i ≤ C := by
    refine (le_trans ?_ ((tupleConflictCount_le_tupleConflictNumber S (fun _ ↦ i)).trans hS))
    rw [dissatisfaction_eq_card, tupleConflictCount_eq_card]
    refine Finset.card_le_card fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, playOfProfiles_profiles,
      playOfProfiles_choices] at hr ⊢
    intro θ
    have hθ : θ = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    rw [hθ]
    exact hr
  by_cases hC0 : C = 0
  · subst hC0
    have h0 : dissatisfaction (playOfProfiles (fun _ _ ↦ ⟨0, Nat.zero_lt_one⟩) S) i = 0 := by omega
    rw [h0, Nat.cast_zero]
    exact fBase_nonneg 1 1 N T 0
  · have hN1 : 1 ≤ N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
    have hprod : 1 ≤ Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ) :=
      one_le_log_add2_mul_log_add2 hN1 hC1
    have hf : fBase 1 1 N T C = (C : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ) *
        Real.log ((C + 2 : ℕ) : ℝ)) := by
      unfold fBase
      simp
    rw [hf]
    have hdisR : (dissatisfaction (playOfProfiles (fun _ _ ↦ ⟨0, Nat.zero_lt_one⟩) S) i : ℝ) ≤
        (C : ℝ) := Nat.cast_le.mpr hdis_le_C
    nlinarith [Nat.cast_nonneg (α := ℝ) C]

/-! ### Inner `C`-Doubling (Known `T`, Unknown `C`) -/

/-- Estimated conflict bound for doubling phase `m`: `0` in phase `0`, and `2^(m - 1)` in phase
`m ≥ 1`. -/
private def estC : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 ^ m

/-- One transition step of the `C`-doubling state `(phase, subHist)`. -/
private noncomputable def stepC {k N : ℕ} (thresh : ℕ → ℝ)
    (st : ℕ × List (Profile k N × Fin k)) (rc : Profile k N × Fin k) :
    ℕ × List (Profile k N × Fin k) := by
  classical
  let sub' := st.2 ++ [rc]
  exact if ∀ i : Fin N, (histDissatisfaction sub' i : ℝ) ≤ thresh st.1 then
    (st.1, sub')
  else
    (st.1 + 1, [])

/-- State `(phase, subHist)` after processing history `hist`. -/
private noncomputable def stateC {k N : ℕ} (thresh : ℕ → ℝ)
    (hist : List (Profile k N × Fin k)) : ℕ × List (Profile k N × Fin k) :=
  hist.foldl (stepC thresh) (0, [])

private theorem stateC_nil {k N : ℕ} (thresh : ℕ → ℝ) :
    stateC (k := k) (N := N) thresh [] = (0, []) := rfl

private theorem stateC_append_singleton {k N : ℕ} (thresh : ℕ → ℝ)
    (hist : List (Profile k N × Fin k)) (rc : Profile k N × Fin k) :
    stateC thresh (hist ++ [rc]) = stepC thresh (stateC thresh hist) rc := by
  simp [stateC, List.foldl_append]

/-- Decision Maker strategy that doubles its estimate of `C` on each dissatisfaction threshold
violation (first stage of **Remark 1**, `main.tex:291-293`). -/
private noncomputable def anytimeCStrat {k N : ℕ} (strat : ℕ → DMStrategy k N)
    (thresh : ℕ → ℝ) : DMStrategy k N :=
  fun hist p ↦
    let st := stateC thresh hist
    strat st.1 st.2 p

/-- Cumulative upper bound on dissatisfaction from all completed phases before phase `m`. -/
private def closedBound (thresh : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => closedBound thresh m + (thresh m + 1)

private theorem closedBound_succ_eq_sum (thresh : ℕ → ℝ) (h0 : thresh 0 = 0) (u : ℕ) :
    closedBound thresh (u + 1) = 1 + ∑ j ∈ Finset.range u, (thresh (j + 1) + 1) := by
  induction u with
  | zero => simp [closedBound, h0]
  | succ u ih =>
      rw [closedBound, ih, Finset.sum_range_succ]
      ring

private theorem anytimeCStrat_invariant {k N T T' C : ℕ} (hk : 0 < k) (hT' : T' ≤ T)
    (strat : ℕ → DMStrategy k N) (thresh : ℕ → ℝ) (h0 : 0 ≤ thresh 0)
    (hstrat : ∀ m, TupleGuaranteesDissatisfaction (strat m) T (estC m) (thresh m))
    (S : Fin T' → Profile k N) (hS : tupleConflictNumber S ≤ C) :
    ∀ (t : ℕ) (ht : t ≤ T'),
      let H := historyOfProfiles (anytimeCStrat strat thresh) S t ht
      let st := stateC thresh H
      ∃ s ≤ t,
        st.2 = historyOfProfiles (strat st.1)
          (fun r : Fin (t - s) ↦ S ⟨s + r.val, by omega⟩) (t - s) le_rfl ∧
        (∀ i : Fin N, (histDissatisfaction st.2 i : ℝ) ≤ thresh st.1) ∧
        (∀ i : Fin N, (histDissatisfaction H i : ℝ) ≤
          closedBound thresh st.1 + (histDissatisfaction st.2 i : ℝ)) ∧
        (st.1 = 0 ∨ estC (st.1 - 1) < C) := by
  classical
  intro t
  induction t with
  | zero =>
      intro ht
      refine ⟨0, le_rfl, ?_, ?_, ?_, Or.inl (by rw [historyOfProfiles_zero, stateC_nil])⟩
      · simp [historyOfProfiles_zero, stateC_nil]
      · intro i
        simpa [historyOfProfiles_zero, stateC_nil] using h0
      · intro i
        simp [historyOfProfiles_zero, stateC_nil, closedBound]
  | succ t ih =>
      intro ht
      obtain ⟨s, hst, hsub, hsub_le, hcum, hphase⟩ := ih (Nat.le_of_succ_le ht)
      let H := historyOfProfiles (anytimeCStrat strat thresh) S t (Nat.le_of_succ_le ht)
      let p := S ⟨t, ht⟩
      let θ := anytimeCStrat strat thresh H p
      let H' := historyOfProfiles (anytimeCStrat strat thresh) S (t + 1) ht
      have hH'_eq : H' = H ++ [(p, θ)] := historyOfProfiles_succ _ _ t ht
      let st := stateC thresh H
      have hθ_eq : θ = strat st.1 st.2 p := rfl
      let sub' := st.2 ++ [(p, θ)]
      have hsub'_eq : sub' = historyOfProfiles (strat st.1)
          (fun r : Fin (t + 1 - s) ↦ S ⟨s + r.val, by omega⟩) (t + 1 - s) le_rfl := by
        have hlen : t + 1 - s = (t - s) + 1 := by omega
        let S₁ : Fin (t - s) → Profile k N := fun r ↦ S ⟨s + r.val, by omega⟩
        let S₂ : Fin (t + 1 - s) → Profile k N := fun r ↦ S ⟨s + r.val, by omega⟩
        have hprev : historyOfProfiles (strat st.1) S₂ (t - s) (by omega) = st.2 := by
          rw [hsub]
          exact historyOfProfiles_congr (strat st.1) S₂ S₁ (t - s) (by omega) le_rfl
            (fun j hj ↦ rfl)
        have hstep := historyOfProfiles_succ (strat st.1) S₂ (t - s) (by omega)
        have hlast : S₂ ⟨t - s, by omega⟩ = p := by
          dsimp only [S₂, p]
          congr 1
          apply Fin.ext
          dsimp only
          omega
        have hcast : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ t + 1 - s) (hb : b ≤ t + 1 - s),
            historyOfProfiles (strat st.1) S₂ a ha = historyOfProfiles (strat st.1) S₂ b hb := by
          rintro a _ rfl _ _
          rfl
        rw [hcast (t + 1 - s) ((t - s) + 1) hlen le_rfl (by omega), hstep, hprev, hlast]
        rfl
      have hst'_eq : stateC thresh H' = stepC thresh st (p, θ) := by
        rw [hH'_eq, stateC_append_singleton]
      by_cases hok : ∀ i : Fin N, (histDissatisfaction sub' i : ℝ) ≤ thresh st.1
      · have hst'_val : stateC thresh H' = (st.1, sub') := by
          rw [hst'_eq]
          unfold stepC
          dsimp only
          split_ifs with h
          · rfl
          · exact absurd hok h
        refine ⟨s, by omega, ?_, ?_, ?_, ?_⟩
        · simpa [H', hst'_val] using hsub'_eq
        · intro i
          simpa [H', hst'_val] using hok i
        · intro i
          change (histDissatisfaction H' i : ℝ) ≤
            closedBound thresh (stateC thresh H').1 +
              (histDissatisfaction (stateC thresh H').2 i : ℝ)
          rw [hst'_val, hH'_eq, histDissatisfaction_append]
          have hsub'_dis : histDissatisfaction sub' i =
              histDissatisfaction st.2 i + histDissatisfaction [(p, θ)] i :=
            histDissatisfaction_append st.2 [(p, θ)] i
          rw [hsub'_dis, Nat.cast_add, Nat.cast_add]
          linarith [hcum i]
        · simpa [H', hst'_val] using hphase
      · have hst'_val : stateC thresh H' = (st.1 + 1, []) := by
          rw [hst'_eq]
          unfold stepC
          dsimp only
          split_ifs with h
          · exact absurd h hok
          · rfl
        have hest_lt : estC st.1 < C := by
          by_contra hge
          have hCle : C ≤ estC st.1 := by omega
          let S_slice : Fin (t + 1 - s) → Profile k N := fun r ↦ S ⟨s + r.val, by omega⟩
          have hslice_conf : tupleConflictNumber S_slice ≤ estC st.1 := by
            have h1 := tupleConflictNumber_slice_le (a := s) (len := t + 1 - s) (by omega) S
            exact h1.trans (hS.trans hCle)
          have hguard := tupleGuaranteesDissatisfaction_le_rounds hk (hstrat st.1)
            (show t + 1 - s ≤ T by omega)
          rw [tupleGuaranteesDissatisfaction_iff] at hguard
          apply hok
          intro i
          rw [hsub'_eq, histDissatisfaction_historyOfProfiles]
          exact hguard S_slice hslice_conf i
        refine ⟨t + 1, le_rfl, ?_, ?_, ?_, ?_⟩
        · change (stateC thresh H').2 =
            historyOfProfiles (strat (stateC thresh H').1) _ (t + 1 - (t + 1)) le_rfl
          rw [hst'_val]
          simp
        · intro i
          change (histDissatisfaction (stateC thresh H').2 i : ℝ) ≤ thresh (stateC thresh H').1
          rw [hst'_val, histDissatisfaction_nil, Nat.cast_zero]
          have hguard := hstrat (st.1 + 1)
          rw [tupleGuaranteesDissatisfaction_iff] at hguard
          have hconf0 : tupleConflictNumber (fun _ : Fin T ↦ allApprove k N) ≤ estC (st.1 + 1) := by
            rw [tupleConflictNumber_le_iff]
            intro tup
            rw [tupleConflictCount_eq_card]
            have hempty : (Finset.univ.filter fun _ : Fin T ↦
                TupleInConflict (allApprove k N) tup) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro _ _ hc
              exact hc ⟨0, hk⟩ (Finset.mem_univ _)
            rw [hempty, Finset.card_empty]
            exact Nat.zero_le _
          exact le_trans (Nat.cast_nonneg _) (hguard (fun _ ↦ allApprove k N) hconf0 i)
        · intro i
          change (histDissatisfaction H' i : ℝ) ≤
            closedBound thresh (stateC thresh H').1 +
              (histDissatisfaction (stateC thresh H').2 i : ℝ)
          rw [hst'_val, histDissatisfaction_nil, Nat.cast_zero, add_zero, closedBound,
            hH'_eq, histDissatisfaction_append, Nat.cast_add]
          have hstep1 : (histDissatisfaction [(p, θ)] i : ℝ) ≤ 1 := by
            rw [histDissatisfaction_singleton]
            split_ifs <;> norm_num
          linarith [hcum i, hsub_le i]
        · right
          change estC ((stateC thresh H').1 - 1) < C
          rw [hst'_val]
          simpa using hest_lt

private theorem exists_anytimeC_strategy {k : ℕ} (hk2 : 2 ≤ k) {W₁ : ℝ} (hW₁ : 1 ≤ W₁)
    (hbase : ∀ N T C : ℕ, ∃ σ : DMStrategy k N,
      TupleGuaranteesDissatisfaction σ T C (fBase k W₁ N T C)) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ N T : ℕ, 1 ≤ T →
      ∃ τ : DMStrategy k N, ∀ T' ≤ T, ∀ C : ℕ,
        TupleGuaranteesDissatisfaction τ T' C (K₁ * fBase k W₁ N T C) := by
  have hk : 0 < k := by omega
  let qC : ℝ := (2 : ℝ) ^ (1 / (k : ℝ))
  have hqC_gt1 : 1 < qC := Real.one_lt_rpow (by norm_num) (by positivity)
  have hqC_sub_pos : 0 < qC - 1 := by linarith
  let K₁ : ℝ := 2 * (2 : ℝ) ^ W₁ * (qC / (qC - 1)) * qC
  have h2W_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ W₁ := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ W₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hW₁
  have hqratio_gt1 : 1 < qC / (qC - 1) := by
    rw [one_lt_div hqC_sub_pos]
    linarith
  have hK₁_ge2 : 2 ≤ K₁ := by
    dsimp only [K₁]
    have h1 : (4 : ℝ) ≤ 2 * (2 : ℝ) ^ W₁ := by linarith
    have h2 : (1 : ℝ) ≤ qC / (qC - 1) * qC := by nlinarith
    nlinarith
  refine ⟨K₁, by linarith, fun N T hT1 ↦ ?_⟩
  choose strat hstrat using fun m : ℕ ↦ hbase N T (estC m)
  let thresh : ℕ → ℝ := fun m ↦ fBase k W₁ N T (estC m)
  refine ⟨anytimeCStrat strat thresh, fun T' hT' C ↦ ?_⟩
  rw [tupleGuaranteesDissatisfaction_iff]
  intro S hS i
  have hN1 : 1 ≤ N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hth0 : thresh 0 = 0 := fBase_zero_conflict hk W₁ N T
  obtain ⟨s, _, _, hsub_le, hcum, hphase⟩ :=
    anytimeCStrat_invariant hk hT' strat thresh (by rw [hth0]) hstrat S hS T' le_rfl
  rw [← histDissatisfaction_historyOfProfiles]
  have htot : (histDissatisfaction (historyOfProfiles (anytimeCStrat strat thresh) S T' le_rfl) i :
      ℝ) ≤ closedBound thresh (stateC thresh
        (historyOfProfiles (anytimeCStrat strat thresh) S T' le_rfl)).1 +
        thresh (stateC thresh
          (historyOfProfiles (anytimeCStrat strat thresh) S T' le_rfl)).1 := by
    linarith [hcum i, hsub_le i]
  refine htot.trans ?_
  set m := (stateC thresh (historyOfProfiles (anytimeCStrat strat thresh) S T' le_rfl)).1
  by_cases hm0 : m = 0
  · rw [hm0, closedBound, hth0, add_zero]
    exact mul_nonneg (by linarith) (fBase_nonneg k W₁ N T C)
  · have hphase' : estC (m - 1) < C := hphase.resolve_left hm0
    have hC1 : 1 ≤ C := by omega
    by_cases hm1 : m = 1
    · rw [hm1, closedBound, closedBound, hth0, zero_add, zero_add]
      have h1le : 1 ≤ thresh 1 := one_le_fBase hk (by linarith) hN1 hT1 (by decide : 1 ≤ estC 1)
      have hmono : thresh 1 ≤ fBase k W₁ N T C :=
        fBase_mono_C (by linarith) (by simpa [estC] using hC1)
      have hfnn := fBase_nonneg k W₁ N T C
      nlinarith
    · obtain ⟨d, hmd⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
      rw [hmd] at hphase' ⊢
      have hpow_lt : 2 ^ d < C := by simpa [estC] using hphase'
      have hpow_le_2C : 2 ^ (d + 1) ≤ 2 * C := by rw [pow_succ']; omega
      rw [closedBound_succ_eq_sum thresh hth0 (d + 1)]
      have hge1 : ∀ j : ℕ, 1 ≤ fBase k W₁ N T (2 ^ j) := fun j ↦
        one_le_fBase hk (by linarith) hN1 hT1 (Nat.one_le_two_pow)
      have hsum_le :
          1 + (∑ j ∈ Finset.range (d + 1), (thresh (j + 1) + 1)) + thresh (d + 2) ≤
            2 * ∑ j ∈ Finset.range (d + 2), fBase k W₁ N T (2 ^ j) := by
        have hterm : ∀ j ∈ Finset.range (d + 1),
            thresh (j + 1) + 1 ≤ 2 * fBase k W₁ N T (2 ^ j) := fun j _ ↦ by
          have := hge1 j
          dsimp only [thresh, estC]
          linarith
        have h1 : ∑ j ∈ Finset.range (d + 1), (thresh (j + 1) + 1) ≤
            ∑ j ∈ Finset.range (d + 1), (2 * fBase k W₁ N T (2 ^ j)) :=
          Finset.sum_le_sum hterm
        rw [← Finset.mul_sum] at h1
        conv_rhs => rw [Finset.sum_range_succ, mul_add]
        have hlast := hge1 (d + 1)
        change 1 + (∑ j ∈ Finset.range (d + 1), (thresh (j + 1) + 1)) +
          fBase k W₁ N T (2 ^ (d + 1)) ≤ _
        linarith
      have hterm_le : ∀ j ∈ Finset.range (d + 2),
          fBase k W₁ N T (2 ^ j) ≤
            (T : ℝ) ^ (1 - 1 / (k : ℝ)) * (2 : ℝ) ^ W₁ *
              (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W₁ * qC ^ j := by
        intro j hj
        have hjle : j ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h2j_le : 2 ^ j ≤ 2 * C :=
          (Nat.pow_le_pow_right Nat.zero_lt_two hjle).trans hpow_le_2C
        have hlog2C : Real.log ((2 ^ j + 2 : ℕ) : ℝ) ≤ 2 * Real.log ((C + 2 : ℕ) : ℝ) := by
          have hsq : ((2 ^ j + 2 : ℕ) : ℝ) ≤ ((C + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
            have hnat : 2 ^ j + 2 ≤ (C + 2) * (C + 2) := by nlinarith
            simpa [sq] using (Nat.cast_le (α := ℝ).mpr hnat)
          have hle := Real.log_le_log (by positivity) hsq
          rwa [Real.log_pow, Nat.cast_ofNat] at hle
        have hlogN_nn : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 2 by omega))
        have hlogC_nn : 0 ≤ Real.log ((C + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ C + 2 by omega))
        have hlog2j_nn : 0 ≤ Real.log ((2 ^ j + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (Nat.le_add_left 1 (2 ^ j + 1)))
        have hLpow_le :
            (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((2 ^ j + 2 : ℕ) : ℝ)) ^ W₁ ≤
              (2 : ℝ) ^ W₁ * (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W₁ := by
          have hmul : Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((2 ^ j + 2 : ℕ) : ℝ) ≤
              2 * (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hlog2C hlogN_nn
            linarith
          have hrp := Real.rpow_le_rpow (mul_nonneg hlogN_nn hlog2j_nn) hmul
            (by linarith : 0 ≤ W₁)
          rwa [Real.mul_rpow (by norm_num) (mul_nonneg hlogN_nn hlogC_nn)] at hrp
        have h2jrpow : ((2 ^ j : ℕ) : ℝ) ^ (1 / (k : ℝ)) = qC ^ j := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
        unfold fBase
        rw [h2jrpow]
        have hfac_nn : 0 ≤ (T : ℝ) ^ (1 - 1 / (k : ℝ)) * qC ^ j :=
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _) (pow_nonneg (by linarith) j)
        have h1 := mul_le_mul_of_nonneg_left hLpow_le hfac_nn
        linarith
      have hgeom : ∑ j ∈ Finset.range (d + 2), qC ^ j ≤
          (qC / (qC - 1)) * (qC * (C : ℝ) ^ (1 / (k : ℝ))) := by
        rw [geom_sum_eq hqC_gt1.ne']
        have h1 : (qC ^ (d + 2) - 1) / (qC - 1) ≤ qC ^ (d + 2) / (qC - 1) :=
          div_le_div_of_nonneg_right (by linarith) hqC_sub_pos.le
        have h2 : qC ^ (d + 2) / (qC - 1) = (qC / (qC - 1)) * qC ^ (d + 1) := by
          rw [pow_succ']
          ring
        have h3 : qC ^ (d + 1) ≤ qC * (C : ℝ) ^ (1 / (k : ℝ)) := by
          have heq : qC ^ (d + 1) = ((2 ^ (d + 1) : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rw [heq]
          have hle : ((2 ^ (d + 1) : ℕ) : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hpow_le_2C
          have h4 := Real.rpow_le_rpow (Nat.cast_nonneg _) hle
            (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
          rwa [Real.mul_rpow (by norm_num) (Nat.cast_nonneg C)] at h4
        calc
          (qC ^ (d + 2) - 1) / (qC - 1) ≤ (qC / (qC - 1)) * qC ^ (d + 1) := h1.trans_eq h2
          _ ≤ (qC / (qC - 1)) * (qC * (C : ℝ) ^ (1 / (k : ℝ))) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
      have hsum_f : ∑ j ∈ Finset.range (d + 2), fBase k W₁ N T (2 ^ j) ≤
          (T : ℝ) ^ (1 - 1 / (k : ℝ)) * (2 : ℝ) ^ W₁ *
            (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W₁ *
            ∑ j ∈ Finset.range (d + 2), qC ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm_le
      have hlogN_nn : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 2 by omega))
      have hlogC_nn : 0 ≤ Real.log ((C + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ C + 2 by omega))
      have hpref_nn : 0 ≤ (T : ℝ) ^ (1 - 1 / (k : ℝ)) * (2 : ℝ) ^ W₁ *
          (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W₁ := by
        have := Real.rpow_nonneg (mul_nonneg hlogN_nn hlogC_nn) W₁
        positivity
      calc
        1 + (∑ j ∈ Finset.range (d + 1), (thresh (j + 1) + 1)) + thresh (d + 2)
            ≤ 2 * ∑ j ∈ Finset.range (d + 2), fBase k W₁ N T (2 ^ j) := hsum_le
        _ ≤ 2 * ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (2 : ℝ) ^ W₁ *
              (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W₁ *
              ((qC / (qC - 1)) * (qC * (C : ℝ) ^ (1 / (k : ℝ))))) := by
              have hmul := hsum_f.trans (mul_le_mul_of_nonneg_left hgeom hpref_nn)
              linarith
        _ = K₁ * fBase k W₁ N T C := by
              unfold fBase
              dsimp only [K₁]
              ring

/-! ### Outer `T`-Doubling (Unknown `T` and Unknown `C`) -/

/-- Epoch-doubling wrapper that runs strategy `τ j` during rounds `[2^j - 1, 2^(j+1) - 1)`
(second stage of **Remark 1**, `main.tex:291-293`). -/
private def anytimeCTStrat {k N : ℕ} (τ : ℕ → DMStrategy k N) : DMStrategy k N :=
  fun hist p ↦
    let j := Nat.log 2 (hist.length + 1)
    τ j (hist.drop (2 ^ j - 1)) p

private theorem drop_historyOfProfiles_anytimeCT {k N T : ℕ} (τ : ℕ → DMStrategy k N)
    (S : Fin T → Profile k N) (j u : ℕ) (hu : u ≤ 2 ^ j) (hT : (2 ^ j - 1) + u ≤ T) :
    (historyOfProfiles (anytimeCTStrat τ) S ((2 ^ j - 1) + u) hT).drop (2 ^ j - 1) =
      historyOfProfiles (τ j) (fun r : Fin u ↦ S ⟨(2 ^ j - 1) + r.val, by omega⟩) u le_rfl := by
  induction u with
  | zero =>
      rw [historyOfProfiles_zero]
      exact List.drop_eq_nil_of_le (by rw [length_historyOfProfiles]; omega)
  | succ u ih =>
      have hu_lt : u < 2 ^ j := by omega
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hsum_eq : (2 ^ j - 1) + (u + 1) = ((2 ^ j - 1) + u) + 1 := by omega
      have hcast : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ T) (hb : b ≤ T),
          historyOfProfiles (anytimeCTStrat τ) S a ha =
            historyOfProfiles (anytimeCTStrat τ) S b hb := by
        rintro a _ rfl _ _
        rfl
      rw [hcast _ _ hsum_eq hT (by omega), historyOfProfiles_succ]
      have hlen_ge : 2 ^ j - 1 ≤
          (historyOfProfiles (anytimeCTStrat τ) S ((2 ^ j - 1) + u) (by omega)).length := by
        rw [length_historyOfProfiles]
        omega
      rw [List.drop_append_of_le_length hlen_ge]
      have hlog : Nat.log 2
          ((historyOfProfiles (anytimeCTStrat τ) S ((2 ^ j - 1) + u) (by omega)).length + 1) =
          j := by
        rw [length_historyOfProfiles, Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
        constructor
        · omega
        · rw [pow_succ']
          omega
      have hch : anytimeCTStrat τ
          (historyOfProfiles (anytimeCTStrat τ) S ((2 ^ j - 1) + u) (by omega))
          (S ⟨(2 ^ j - 1) + u, by omega⟩) =
          τ j ((historyOfProfiles (anytimeCTStrat τ) S ((2 ^ j - 1) + u) (by omega)).drop
            (2 ^ j - 1)) (S ⟨(2 ^ j - 1) + u, by omega⟩) := by
        simp only [anytimeCTStrat, hlog]
      rw [hch, ih (Nat.le_of_lt hu_lt) (by omega), historyOfProfiles_succ]
      let S₁ : Fin u → Profile k N := fun r ↦ S ⟨(2 ^ j - 1) + r.val, by omega⟩
      let S₂ : Fin (u + 1) → Profile k N := fun r ↦ S ⟨(2 ^ j - 1) + r.val, by omega⟩
      have hprev : historyOfProfiles (τ j) S₁ u le_rfl =
          historyOfProfiles (τ j) S₂ u (Nat.le_succ u) :=
        historyOfProfiles_congr (τ j) S₁ S₂ u le_rfl (Nat.le_succ u) (fun _ _ ↦ rfl)
      rw [hprev]

private theorem anytimeCT_prefix_sum_le {k N T C : ℕ} (τ : ℕ → DMStrategy k N) (B : ℕ → ℝ)
    (hB_nn : ∀ j, 0 ≤ B j)
    (hτ : ∀ j, ∀ T' ≤ 2 ^ j, TupleGuaranteesDissatisfaction (τ j) T' C (B j))
    (S : Fin T → Profile k N) (hS : tupleConflictNumber S ≤ C) (i : Fin N) :
    ∀ m : ℕ,
      (histDissatisfaction (historyOfProfiles (anytimeCTStrat τ) S (min (2 ^ m - 1) T)
        (min_le_right _ _)) i : ℝ) ≤ ∑ j ∈ Finset.range m, B j := by
  intro m
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases hTle : T ≤ 2 ^ m - 1
      · have h2le : 2 ^ m - 1 ≤ 2 ^ (m + 1) - 1 :=
          Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ m)) 1
        have hmin1 : min (2 ^ m - 1) T = T := min_eq_right hTle
        have hmin2 : min (2 ^ (m + 1) - 1) T = T := min_eq_right (hTle.trans h2le)
        have heq : historyOfProfiles (anytimeCTStrat τ) S (min (2 ^ (m + 1) - 1) T)
            (min_le_right _ _) =
            historyOfProfiles (anytimeCTStrat τ) S (min (2 ^ m - 1) T) (min_le_right _ _) := by
          have hcast : ∀ (a b : ℕ) (hab : a = b) (ha : a ≤ T) (hb : b ≤ T),
              historyOfProfiles (anytimeCTStrat τ) S a ha =
                historyOfProfiles (anytimeCTStrat τ) S b hb := by
            rintro a _ rfl _ _
            rfl
          exact hcast _ _ (hmin2.trans hmin1.symm) _ _
        rw [heq]
        linarith [hB_nn m]
      · let a := 2 ^ m - 1
        let b := min (2 ^ (m + 1) - 1) T
        let u := b - a
        have ha_lt : a < T := by omega
        have hab : a ≤ b := by
          dsimp only [a, b]
          have h2le : 2 ^ m - 1 ≤ 2 ^ (m + 1) - 1 :=
            Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ m)) 1
          exact le_min h2le ha_lt.le
        have hau : a + u = b := by omega
        have hu_le : u ≤ 2 ^ m := by
          have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ', two_mul]
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          dsimp only [u, b, a]
          omega
        have hsplit :
            historyOfProfiles (anytimeCTStrat τ) S b (min_le_right _ _) =
              historyOfProfiles (anytimeCTStrat τ) S a (ha_lt.le) ++
                (historyOfProfiles (anytimeCTStrat τ) S b (min_le_right _ _)).drop a := by
          rw [← take_historyOfProfiles (anytimeCTStrat τ) S hab (min_le_right _ _),
            List.take_append_drop]
        have hdrop :
            (historyOfProfiles (anytimeCTStrat τ) S b (min_le_right _ _)).drop a =
              historyOfProfiles (τ m) (fun r : Fin u ↦ S ⟨a + r.val, by omega⟩) u le_rfl := by
          have hcast : ∀ (x y : ℕ) (hxy : x = y) (hx : x ≤ T) (hy : y ≤ T),
              historyOfProfiles (anytimeCTStrat τ) S x hx =
                historyOfProfiles (anytimeCTStrat τ) S y hy := by
            rintro x _ rfl _ _
            rfl
          rw [hcast b (a + u) hau.symm (min_le_right _ _) (by omega)]
          exact drop_historyOfProfiles_anytimeCT τ S m u hu_le (by omega)
        have hslice_conf : tupleConflictNumber (fun r : Fin u ↦ S ⟨a + r.val, by omega⟩) ≤ C :=
          (tupleConflictNumber_slice_le (by omega) S).trans hS
        have hstep_le :
            (histDissatisfaction
              ((historyOfProfiles (anytimeCTStrat τ) S b (min_le_right _ _)).drop a) i : ℝ) ≤
              B m := by
          rw [hdrop, histDissatisfaction_historyOfProfiles]
          exact (tupleGuaranteesDissatisfaction_iff.mp (hτ m u hu_le)) _ hslice_conf i
        have hmin_a : min (2 ^ m - 1) T = a := min_eq_left ha_lt.le
        have hpre_eq : historyOfProfiles (anytimeCTStrat τ) S a ha_lt.le =
            historyOfProfiles (anytimeCTStrat τ) S (min (2 ^ m - 1) T) (min_le_right _ _) := by
          have hcast : ∀ (x y : ℕ) (hxy : x = y) (hx : x ≤ T) (hy : y ≤ T),
              historyOfProfiles (anytimeCTStrat τ) S x hx =
                historyOfProfiles (anytimeCTStrat τ) S y hy := by
            rintro x _ rfl _ _
            rfl
          exact hcast _ _ hmin_a.symm _ _
        change (histDissatisfaction (historyOfProfiles (anytimeCTStrat τ) S b (min_le_right _ _))
          i : ℝ) ≤ _
        rw [hsplit, histDissatisfaction_append, Nat.cast_add, hpre_eq]
        linarith

/-! ### Remark 1 (`main.tex:291-293`) -/

/-- **Remark 1 (smoothed-logarithm tuple-conflict form)** (`main.tex:291-293`):
For every `k ≥ 1`, there exists `W > 0` such that for every `N`, there is a single Decision Maker
strategy `σ : DMStrategy k N` independent of both `T` and `C` that guarantees dissatisfaction at
most `T ^ (1 - 1 / k) * C ^ (1 / k) * (Real.log (N + 2) * Real.log (C + 2)) ^ W` in tuple
`C`-conflict perpetual voting for all `T, C : ℕ`. -/
theorem remark_unknown_C_T_tuple_all {k : ℕ} (hk : 0 < k) :
    ∃ W : ℝ, 0 < W ∧ ∀ N : ℕ, ∃ σ : DMStrategy k N, ∀ T C : ℕ,
      TupleGuaranteesDissatisfaction σ T C
        ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) *
          (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W) := by
  by_cases hk1 : k = 1
  · subst hk1
    simpa [fBase] using remark_unknown_C_T_tuple_all_one
  have hk2 : 2 ≤ k := by omega
  obtain ⟨W₀, hW₀pos, hthm1⟩ := thm_kolmogorov_tuple_all hk
  let W₁ : ℝ := max W₀ 1
  have hW₁_ge1 : 1 ≤ W₁ := le_max_right W₀ 1
  have hW₀_le : W₀ ≤ W₁ := le_max_left W₀ 1
  have hbase : ∀ N T C : ℕ, ∃ σ : DMStrategy k N,
      TupleGuaranteesDissatisfaction σ T C (fBase k W₁ N T C) := by
    intro N T C
    obtain ⟨σ, hσ⟩ := hthm1 N T C
    refine ⟨σ, ?_⟩
    rw [tupleGuaranteesDissatisfaction_iff] at hσ ⊢
    intro S hS i
    have hN1 : 1 ≤ N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    by_cases hC0 : C = 0
    · subst hC0
      have h0 := hσ S hS i
      have hexp : (1 : ℝ) / (k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_zero, Real.zero_rpow hexp, mul_zero, zero_mul] at h0
      exact h0.trans (fBase_nonneg k W₁ N T 0)
    · have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
      have hL_ge1 : 1 ≤ Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ) :=
        one_le_log_add2_mul_log_add2 hN1 hC1
      have hrp : (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W₀ ≤
          (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W₁ :=
        Real.rpow_le_rpow_of_exponent_le hL_ge1 hW₀_le
      exact (hσ S hS i).trans (mul_le_mul_of_nonneg_left hrp (by positivity))
  obtain ⟨K₁, hK₁pos, hanyC⟩ := exists_anytimeC_strategy hk2 hW₁_ge1 hbase
  have hexpT_pos : 0 < 1 - 1 / (k : ℝ) := by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2R
    linarith
  let qT : ℝ := (2 : ℝ) ^ (1 - 1 / (k : ℝ))
  have hqT_gt1 : 1 < qT := Real.one_lt_rpow (by norm_num) hexpT_pos
  have hqT_sub_pos : 0 < qT - 1 := by linarith
  let K₂ : ℝ := max 1 (K₁ * (qT / (qT - 1)))
  have hK₂_ge1 : 1 ≤ K₂ := le_max_left _ _
  have hK₂_ge : K₁ * (qT / (qT - 1)) ≤ K₂ := le_max_right _ _
  have hlog3_sq : 1 < Real.log 3 * Real.log 3 := by nlinarith [log_three_gt_one]
  have hlog_base_pos : 0 < Real.log (Real.log 3 * Real.log 3) := Real.log_pos hlog3_sq
  let B : ℝ := Real.log K₂ / Real.log (Real.log 3 * Real.log 3)
  have hB_nn : 0 ≤ B := div_nonneg (Real.log_nonneg hK₂_ge1) hlog_base_pos.le
  refine ⟨W₁ + B, by linarith, fun N ↦ ?_⟩
  choose τ hτ using fun j : ℕ ↦ hanyC N (2 ^ j) Nat.one_le_two_pow
  refine ⟨anytimeCTStrat τ, fun T C ↦ ?_⟩
  rw [tupleGuaranteesDissatisfaction_iff]
  intro S hS i
  by_cases hT0 : T = 0
  · subst hT0
    have h0 : dissatisfaction (playOfProfiles (anytimeCTStrat τ) S) i = 0 :=
      Nat.eq_zero_of_le_zero (dissatisfaction_le_rounds _ _)
    rw [h0, Nat.cast_zero]
    simpa [fBase] using fBase_nonneg k (W₁ + B) N 0 C
  have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
  let J := Nat.log 2 T
  have hT_le_2J1 : T ≤ 2 ^ (J + 1) - 1 := by
    have hlt : T < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two T
    omega
  have h2J_le_T : 2 ^ J ≤ T := Nat.pow_log_le_self 2 hT0
  have hmin_eq : min (2 ^ (J + 1) - 1) T = T := min_eq_right hT_le_2J1
  have hpre := anytimeCT_prefix_sum_le τ (fun j ↦ K₁ * fBase k W₁ N (2 ^ j) C)
    (fun j ↦ mul_nonneg hK₁pos.le (fBase_nonneg k W₁ N (2 ^ j) C))
    (fun j T' hT' ↦ hτ j T' hT' C) S hS i (J + 1)
  have hdis_eq :
      histDissatisfaction (historyOfProfiles (anytimeCTStrat τ) S (min (2 ^ (J + 1) - 1) T)
        (min_le_right _ _)) i = dissatisfaction (playOfProfiles (anytimeCTStrat τ) S) i := by
    rw [← histDissatisfaction_historyOfProfiles]
    have hcast : ∀ (x y : ℕ) (hxy : x = y) (hx : x ≤ T) (hy : y ≤ T),
        historyOfProfiles (anytimeCTStrat τ) S x hx =
          historyOfProfiles (anytimeCTStrat τ) S y hy := by
      rintro x _ rfl _ _
      rfl
    rw [hcast _ _ hmin_eq _ _]
  rw [hdis_eq] at hpre
  by_cases hC0 : C = 0
  · subst hC0
    have hsum0 : (∑ j ∈ Finset.range (J + 1), K₁ * fBase k W₁ N (2 ^ j) 0) = 0 := by
      simp [fBase_zero_conflict hk]
    rw [hsum0] at hpre
    exact hpre.trans (by simpa [fBase] using fBase_nonneg k (W₁ + B) N T 0)
  have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
  have hN1 : 1 ≤ N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hsum_eq :
      (∑ j ∈ Finset.range (J + 1), K₁ * fBase k W₁ N (2 ^ j) C) =
        K₁ * (C : ℝ) ^ (1 / (k : ℝ)) *
          (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W₁ *
          ∑ j ∈ Finset.range (J + 1), qT ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold fBase
    have h2j : ((2 ^ j : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) = qT ^ j := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [h2j]
    ring
  have hgeom : ∑ j ∈ Finset.range (J + 1), qT ^ j ≤
      (qT / (qT - 1)) * (T : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    rw [geom_sum_eq hqT_gt1.ne']
    have h1 : (qT ^ (J + 1) - 1) / (qT - 1) ≤ qT ^ (J + 1) / (qT - 1) :=
      div_le_div_of_nonneg_right (by linarith) hqT_sub_pos.le
    have h2 : qT ^ (J + 1) / (qT - 1) = (qT / (qT - 1)) * qT ^ J := by
      rw [pow_succ']
      ring
    have h3 : qT ^ J ≤ (T : ℝ) ^ (1 - 1 / (k : ℝ)) := by
      have heq : qT ^ J = ((2 ^ J : ℕ) : ℝ) ^ (1 - 1 / (k : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [heq]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h2J_le_T) hexpT_pos.le
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hN3 : (3 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + 2 by omega)
  have hC3 : (3 : ℝ) ≤ ((C + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ C + 2 by omega)
  set L : ℝ := Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)
  have hL_ge : Real.log 3 * Real.log 3 ≤ L :=
    mul_le_mul (Real.log_le_log (by norm_num) hN3) (Real.log_le_log (by norm_num) hC3)
      (by linarith [log_three_gt_one])
      (by linarith [log_three_gt_one, Real.log_le_log (by norm_num) hN3])
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) hL_ge
  have hK₂_le_LB : K₂ ≤ L ^ B := by
    have heq : K₂ = (Real.log 3 * Real.log 3) ^ B := by
      rw [Real.rpow_def_of_pos (by linarith)]
      dsimp only [B]
      rw [mul_div_cancel₀ _ hlog_base_pos.ne', Real.exp_log (by linarith)]
    rw [heq]
    exact Real.rpow_le_rpow (by linarith) hL_ge hB_nn
  have hK₁_fac_nn : 0 ≤ K₁ * (C : ℝ) ^ (1 / (k : ℝ)) * L ^ W₁ := by positivity
  calc
    (dissatisfaction (playOfProfiles (anytimeCTStrat τ) S) i : ℝ)
        ≤ K₁ * (C : ℝ) ^ (1 / (k : ℝ)) * L ^ W₁ * ∑ j ∈ Finset.range (J + 1), qT ^ j := by
            rwa [hsum_eq] at hpre
    _ ≤ K₁ * (C : ℝ) ^ (1 / (k : ℝ)) * L ^ W₁ *
          ((qT / (qT - 1)) * (T : ℝ) ^ (1 - 1 / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hgeom hK₁_fac_nn
    _ = (K₁ * (qT / (qT - 1))) *
          ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) * L ^ W₁) := by ring
    _ ≤ K₂ * ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) * L ^ W₁) :=
          mul_le_mul_of_nonneg_right hK₂_ge (by positivity)
    _ ≤ L ^ B * ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) * L ^ W₁) :=
          mul_le_mul_of_nonneg_right hK₂_le_LB (by positivity)
    _ = (T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) * (L ^ W₁ * L ^ B) := by ring
    _ = (T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) * L ^ (W₁ + B) := by
          rw [← Real.rpow_add hL_pos]

/-- **Remark 1 (smoothed-logarithm subset-conflict form)** (`main.tex:291-293`):
Single strategy independent of `T` and `C` achieving the smoothed-logarithm Theorem 1 bound in
`C`-conflict perpetual voting. -/
theorem remark_unknown_C_T_all {k : ℕ} (hk : 0 < k) :
    ∃ W : ℝ, 0 < W ∧ ∀ N : ℕ, ∃ σ : DMStrategy k N, ∀ T C : ℕ,
      GuaranteesDissatisfaction σ T C
        ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) *
          (Real.log ((N + 2 : ℕ) : ℝ) * Real.log ((C + 2 : ℕ) : ℝ)) ^ W) := by
  obtain ⟨W, hWpos, hbound⟩ := remark_unknown_C_T_tuple_all hk
  refine ⟨W, hWpos, fun N ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hbound N
  exact ⟨σ, fun T C ↦ guaranteesDissatisfaction_of_tuple (hσ T C)⟩

/-- **Remark 1 (tuple-conflict form)** (`main.tex:291-293`):
For every `k ≥ 1`, there exists `W > 0` such that for every `N`, there exists a single Decision
Maker strategy `σ : DMStrategy k N` independent of `T` and `C` that simultaneously guarantees
dissatisfaction at most `T ^ (1 - 1 / k) * C ^ (1 / k) * (Real.log N * Real.log C) ^ W` in tuple
`C`-conflict perpetual voting for all `T, C` satisfying `1 < Real.log N * Real.log C`. -/
theorem remark_unknown_C_T_tuple {k : ℕ} (hk : 0 < k) :
    ∃ W : ℝ, 0 < W ∧ ∀ N : ℕ, ∃ σ : DMStrategy k N, ∀ T C : ℕ,
      1 < Real.log (N : ℝ) * Real.log (C : ℝ) →
        TupleGuaranteesDissatisfaction σ T C
          ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) *
            (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ W) := by
  obtain ⟨W₀, hW₀pos, hbound⟩ := remark_unknown_C_T_tuple_all hk
  obtain ⟨W, hWpos, hlog_le⟩ := exists_log_add2_rpow_le_log_rpow hW₀pos
  refine ⟨W, hWpos, fun N ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hbound N
  refine ⟨σ, fun T C hlog ↦ ?_⟩
  rw [tupleGuaranteesDissatisfaction_iff]
  intro S hS i
  exact (tupleGuaranteesDissatisfaction_iff.mp (hσ T C) S hS i).trans
    (mul_le_mul_of_nonneg_left (hlog_le N C hlog) (by positivity))

/-- **Remark 1** (`main.tex:291-293`):
For every `k ≥ 1`, there exists `W > 0` such that for every `N`, there exists a single Decision
Maker strategy `σ : DMStrategy k N` independent of both `T` and `C` that simultaneously guarantees
dissatisfaction at most `T ^ (1 - 1 / k) * C ^ (1 / k) * (Real.log N * Real.log C) ^ W` in
`C`-conflict perpetual voting for all `T, C` with `1 < Real.log N * Real.log C`. -/
theorem remark_unknown_C_T {k : ℕ} (hk : 0 < k) :
    ∃ W : ℝ, 0 < W ∧ ∀ N : ℕ, ∃ σ : DMStrategy k N, ∀ T C : ℕ,
      1 < Real.log (N : ℝ) * Real.log (C : ℝ) →
        GuaranteesDissatisfaction σ T C
          ((T : ℝ) ^ (1 - 1 / (k : ℝ)) * (C : ℝ) ^ (1 / (k : ℝ)) *
            (Real.log (N : ℝ) * Real.log (C : ℝ)) ^ W) := by
  obtain ⟨W, hWpos, hbound⟩ := remark_unknown_C_T_tuple hk
  refine ⟨W, hWpos, fun N ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hbound N
  exact ⟨σ, fun T C hlog ↦ guaranteesDissatisfaction_of_tuple (hσ T C hlog)⟩

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-vacuity witness for `IsApprovalVote` on the intended domain of Theorem 3 (`k = 2, N = 5`,
matching `2 * T + 1` at `T = 2`). -/
theorem witness_isApprovalVote :
    ∃ σ : DMStrategy 2 5, IsApprovalVote σ := by
  refine ⟨fun _ p ↦ if approvalCount p 0 ≤ approvalCount p 1 then 1 else 0, ?_⟩
  rw [isApprovalVote_iff]
  intro _ p θ'
  fin_cases θ'
  · change approvalCount p 0 ≤
      approvalCount p (if approvalCount p 0 ≤ approvalCount p 1 then 1 else 0)
    split_ifs <;> omega
  · change approvalCount p 1 ≤
      approvalCount p (if approvalCount p 0 ≤ approvalCount p 1 then 1 else 0)
    split_ifs <;> omega

/-- Non-vacuity witness for `IsPerpetualEquality` and `IsCompassionate` on the intended domain of
Theorem 3 (`k = 2, N = 4`, matching `T = 4`). -/
theorem witness_isPerpetualEquality_and_compassionate :
    ∃ σ : DMStrategy 2 4, IsPerpetualEquality σ ∧ IsCompassionate σ := by
  let σ : DMStrategy 2 4 := fun hist p ↦
    if ((maxDissatAgents hist).filter fun i ↦ (0 : Fin 2) ∈ p i).card ≤
        ((maxDissatAgents hist).filter fun i ↦ (1 : Fin 2) ∈ p i).card then 1 else 0
  have hPE : IsPerpetualEquality σ := by
    rw [isPerpetualEquality_iff]
    intro hist p θ'
    fin_cases θ'
    · change ((maxDissatAgents hist).filter fun i ↦ (0 : Fin 2) ∈ p i).card ≤
        ((maxDissatAgents hist).filter fun i ↦ σ hist p ∈ p i).card
      dsimp only [σ]
      split_ifs <;> omega
    · change ((maxDissatAgents hist).filter fun i ↦ (1 : Fin 2) ∈ p i).card ≤
        ((maxDissatAgents hist).filter fun i ↦ σ hist p ∈ p i).card
      dsimp only [σ]
      split_ifs <;> omega
  exact ⟨σ, hPE, isCompassionate_of_isPerpetualEquality hPE⟩

/-- Concrete non-degenerate `2`-option, `3`-agent, `4`-round perpetual voting play witnessing
`conflictNumber ≤ 2`, `tupleConflictNumber ≤ 2`, and non-zero dissatisfaction (`= 1`) under the
constant strategy choosing option `0`. -/
theorem witness_perpetual_voting_play :
    ∃ (S : Fin 4 → Profile 2 3) (σ : DMStrategy 2 3),
      conflictNumber S ≤ 2 ∧
      tupleConflictNumber S ≤ 2 ∧
      dissatisfaction (playOfProfiles σ S) ⟨0, by omega⟩ = 1 := by
  let pBad : Profile 2 3 :=
    fun i ↦ if i.val = 0 then {1} else if i.val = 1 then {0} else Finset.univ
  let S : Fin 4 → Profile 2 3 := fun r ↦ if r.val = 0 then pBad else allApprove 2 3
  let σ : DMStrategy 2 3 := fun _ _ ↦ 0
  have hconf : conflictNumber S ≤ 2 := by
    rw [conflictNumber_le_iff]
    intro A _
    rw [conflictCount_eq_card]
    have hsub : (Finset.univ.filter fun r : Fin 4 ↦ InConflict (S r) A) ⊆ {0} := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hr ⊢
      by_contra hne
      have hall : S r = allApprove 2 3 := by simp [S, hne]
      rw [hall] at hr
      exact not_inConflict_allApprove (by omega : 0 < 2) A hr
    calc
      (Finset.univ.filter fun r : Fin 4 ↦ InConflict (S r) A).card ≤ ({0} : Finset (Fin 4)).card :=
        Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ ≤ 2 := by omega
  have hdis : dissatisfaction (playOfProfiles σ S) ⟨0, by omega⟩ = 1 := by
    rw [dissatisfaction_eq_card]
    have heq : (Finset.univ.filter fun r : Fin 4 ↦
        (playOfProfiles σ S).choices r ∉ (playOfProfiles σ S).profiles r ⟨0, by omega⟩) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        playOfProfiles_profiles, playOfProfiles_choices, σ, S, pBad]
      fin_cases r <;> simp
    rw [heq, Finset.card_singleton]
  exact ⟨S, σ, hconf, (lemma_numbers S).trans hconf, hdis⟩

/-- Non-vacuity witness for the parameter hypotheses of **Theorem 1**, **Remark 1**, and
**Theorem 2** (`k = 2, N = 3, T = 4, C = 3`), verifying `0 < k`, `2 ≤ N`, and
`1 < Real.log N * Real.log C`. -/
theorem witness_thm_kolmogorov_params :
    0 < (2 : ℕ) ∧ 2 ≤ (3 : ℕ) ∧ 1 < Real.log (3 : ℝ) * Real.log (3 : ℝ) :=
  ⟨by omega, by omega, by nlinarith [log_three_gt_one]⟩

/-- Non-vacuity witness for **Proposition 2** (`rom_gen`): a concrete `2`-dimensional
parallelepiped of `2`-bit strings with `4` elements (`2` per coordinate) and an explicit member
tuple `x ∈ parallelepiped U`. -/
theorem witness_rom_gen_parallelepiped :
    ∃ (U : Fin 2 → Finset (Fin 2 → Bool)) (x : Fin 2 → (Fin 2 → Bool)),
      (parallelepiped U).card = 4 ∧ x ∈ parallelepiped U := by
  let s₀ : Fin 2 → Bool := fun _ ↦ false
  let s₁ : Fin 2 → Bool := fun i ↦ i.val == 0
  have hne : s₀ ≠ s₁ := by
    intro h
    have := congrFun h 0
    simp [s₀, s₁] at this
  let U : Fin 2 → Finset (Fin 2 → Bool) := fun _ ↦ {s₀, s₁}
  have hcardU : ∀ j : Fin 2, (U j).card = 2 := fun _ ↦ Finset.card_pair hne
  have hcardP : (parallelepiped U).card = 4 := by
    rw [card_parallelepiped]
    simp [hcardU]
  have hmem : (fun _ : Fin 2 ↦ s₀) ∈ parallelepiped U := by
    rw [mem_parallelepiped]
    intro _
    simp [U]
  exact ⟨U, fun _ ↦ s₀, hcardP, hmem⟩

end Papers.arxiv_2501_01969
