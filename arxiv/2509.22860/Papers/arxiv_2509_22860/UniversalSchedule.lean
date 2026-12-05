module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22860.BoundedDelay
public import Papers.arxiv_2509_22860.UniversalModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal-Model State-Machine Separation and Wall-Clock Round Bounds

Full server state-machine separation on the adversarial two-worker role-switching schedule
(`sMin = 1` vs `sMin = s + 1`) and inductive Phase-1 / Phase-2 wall-clock completion bounds
for Ringleader ASGD under arbitrary time-varying compute power, proved under standard Lean axioms.

## Main declarations

- **Role-switching state-machine separation**:
  `Papers.arxiv_2509_22860.roleSwitch_stepEvent_zero`,
  `Papers.arxiv_2509_22860.roleSwitch_batchSize_zero`,
  `Papers.arxiv_2509_22860.roleSwitch_harmonicBatch_zero`,
  `Papers.arxiv_2509_22860.roleSwitch_infHarmonicBatch_one_bounds`,
  `Papers.arxiv_2509_22860.roleSwitch_infHarmonicBatch_period_ge`,
  `Papers.arxiv_2509_22860.universalTimeSeq_roleSwitchPower_period`.
- **Universal wall-clock round & multi-round completion bounds**:
  `Papers.arxiv_2509_22860.universal_round_times_le`,
  `Papers.arxiv_2509_22860.universal_round_phase1_time_le`,
  `Papers.arxiv_2509_22860.universal_round_end_time_le`,
  `Papers.arxiv_2509_22860.universal_rounds_time_le`,
  `Papers.arxiv_2509_22860.universal_iter_time_le`,
  `Papers.arxiv_2509_22860.roleSwitch_rounds_time_le`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Appendix B.2 (adversarial two-worker role-switching
  suboptimality under unit Phase-1 threshold vs `s + 1` harmonic-mean threshold) and Appendix B.3
  (wall-clock round completion bounds in terms of the recursive threshold sequence `T^k`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open Filter MeasureTheory Metric Set Topology

/-! ### Adversarial Role-Switching Separation on the Ringleader State Machine -/

section RoleSwitchSeparation

private theorem floor_cumWork_roleSwitchPower_one (s : ℕ) :
    ⌊cumWork (roleSwitchPower s) 0 1⌋₊ = s ∧ ⌊cumWork (roleSwitchPower s) 1 1⌋₊ = 1 := by
  simpa [completedGrads_apply, cumWork_apply] using
    completedGrads_roleSwitchPower_even s Even.zero

private theorem universalCompTime_roleSwitchPower_one_zero {s : ℕ} (hs : 1 ≤ s) :
    universalCompTime (roleSwitchPower s) 1 0 = 1 := by
  have hp := isComputePower_roleSwitchPower hs
  have hfl := (floor_cumWork_roleSwitchPower_one s).2
  have hle : universalCompTime (roleSwitchPower s) 1 0 ≤ 1 :=
    (universalCompTime_le_iff_lt_floor hp 1 0 zero_le_one).2 (by omega)
  refine le_antisymm hle ?_
  by_contra hlt; push Not at hlt
  set T := universalCompTime (roleSwitchPower s) 1 0
  have hT0 : 0 ≤ T := universalCompTime_nonneg hp 1 0
  have hcw : cumWork (roleSwitchPower s) 1 T = 1 := by
    simpa only [Nat.cast_zero, zero_add] using cumWork_universalCompTime hp 1 0
  have hcongr : ∫ t in (0 : ℝ)..T, roleSwitchPower s 1 t = ∫ _ in (0 : ℝ)..T, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT0] at ht
    have hfl_t : ⌊max (0 : ℝ) t⌋₊ = 0 := by
      rw [max_eq_right ht.1]; exact Nat.floor_eq_zero.2 (ht.2.trans_lt hlt)
    rw [roleSwitchPower_apply, hfl_t]; simp
  rw [cumWork_apply, hcongr] at hcw; simp at hcw; linarith

private theorem clockEventRank_roleSwitch_worker0_lt {s : ℕ} (hs : 1 ≤ s) {m : ℕ} (hm : m < s) :
    let hclock := isWorkerClock_universalCompTime (isComputePower_roleSwitchPower hs)
    clockEventRank (universalCompTime (roleSwitchPower s)) hclock (m, 0) <
      clockEventRank (universalCompTime (roleSwitchPower s)) hclock (0, 1) := by
  intro hclock
  have hp := isComputePower_roleSwitchPower hs
  have hfl0 := (floor_cumWork_roleSwitchPower_one s).1
  have hm_le : universalCompTime (roleSwitchPower s) 0 m ≤ 1 :=
    (universalCompTime_le_iff_lt_floor hp 0 m zero_le_one).2 (by omega)
  rw [← universalCompTime_roleSwitchPower_one_zero hs] at hm_le
  refine clockEventRank_lt_of_prec hclock ?_
  rw [clockPrec_def]
  rcases hm_le.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Or.inl (by simp)⟩

private theorem clockEventRank_roleSwitch_worker0_gt {s : ℕ} (hs : 1 ≤ s) {m : ℕ} (hm : s ≤ m) :
    let hclock := isWorkerClock_universalCompTime (isComputePower_roleSwitchPower hs)
    clockEventRank (universalCompTime (roleSwitchPower s)) hclock (0, 1) <
      clockEventRank (universalCompTime (roleSwitchPower s)) hclock (m, 0) := by
  intro hclock
  have hp := isComputePower_roleSwitchPower hs
  have hfl0 := (floor_cumWork_roleSwitchPower_one s).1
  have hm_gt : 1 < universalCompTime (roleSwitchPower s) 0 m :=
    (lt_universalCompTime_iff_floor_le hp 0 m zero_le_one).2 (by omega)
  rw [← universalCompTime_roleSwitchPower_one_zero hs] at hm_gt
  exact clockEventRank_lt_of_time_lt hclock hm_gt

private theorem clockEventRank_roleSwitch_worker1_gt {s : ℕ} (hs : 1 ≤ s) {m : ℕ} (hm : 1 ≤ m) :
    let hclock := isWorkerClock_universalCompTime (isComputePower_roleSwitchPower hs)
    clockEventRank (universalCompTime (roleSwitchPower s)) hclock (0, 1) <
      clockEventRank (universalCompTime (roleSwitchPower s)) hclock (m, 1) := by
  intro hclock
  exact clockEventRank_lt_of_time_lt hclock ((isWorkerClock_iff.1 hclock).2.1 1 hm)

private theorem exists_rank_of_clockArrival {n : ℕ} (hn : 0 < n) {compTime : Fin n → ℕ → ℝ}
    (hclock : IsWorkerClock compTime) {e : ℕ} {i : Fin n}
    (harr : clockArrival hn compTime hclock e = i) :
    ∃ m : ℕ, clockEventRank compTime hclock (m, i) = e := by
  set q := nthClockEvent hn compTime hclock e
  have hq2 : q.2 = i := by rw [← clockArrival_apply]; exact harr
  have hq_eq : q = (q.1, i) := by ext <;> simp [hq2]
  exact ⟨q.1, by rw [← hq_eq, clockEventRank_nthClockEvent]⟩

private theorem filter_Iic_roleSwitch {s : ℕ} (hs : 1 ≤ s) :
    let hclock := isWorkerClock_universalCompTime (isComputePower_roleSwitchPower hs)
    let arrival := clockArrival (by decide : 0 < 2) (universalCompTime (roleSwitchPower s)) hclock
    let e₁ := clockEventRank (universalCompTime (roleSwitchPower s)) hclock (0, 1)
    (Finset.Iic e₁).filter (fun e ↦ arrival e = 0) =
        (Finset.range s).image
          (fun m ↦ clockEventRank (universalCompTime (roleSwitchPower s)) hclock (m, 0)) ∧
      (Finset.Iic e₁).filter (fun e ↦ arrival e = 1) = {e₁} ∧
      ((Finset.Iic e₁).filter (fun e ↦ arrival e = 0)).card = s ∧
      ((Finset.Iic e₁).filter (fun e ↦ arrival e = 1)).card = 1 := by
  intro hclock arrival e₁
  have hn : 0 < 2 := by decide
  have h0 : (Finset.Iic e₁).filter (fun e ↦ arrival e = 0) =
      (Finset.range s).image
        (fun m ↦ clockEventRank (universalCompTime (roleSwitchPower s)) hclock (m, 0)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨hle, harr⟩ ↦ ?_, fun ⟨m, hm, heq⟩ ↦ ?_⟩
    · obtain ⟨m, rfl⟩ := exists_rank_of_clockArrival hn hclock harr
      refine ⟨m, ?_, rfl⟩
      by_contra hge
      have hgt := clockEventRank_roleSwitch_worker0_gt hs (Nat.le_of_not_lt hge)
      dsimp only at hgt; omega
    · rw [← heq]
      exact ⟨(clockEventRank_roleSwitch_worker0_lt hs hm).le,
        clockArrival_rank hn (universalCompTime (roleSwitchPower s)) hclock m 0⟩
  have h1 : (Finset.Iic e₁).filter (fun e ↦ arrival e = 1) = {e₁} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
    refine ⟨fun ⟨hle, harr⟩ ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨m, rfl⟩ := exists_rank_of_clockArrival hn hclock harr
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rfl
      · have hgt := clockEventRank_roleSwitch_worker1_gt hs hpos
        dsimp only at hgt; omega
    · rw [heq]
      exact ⟨le_rfl, clockArrival_rank hn (universalCompTime (roleSwitchPower s)) hclock 0 1⟩
  have hc0 : ((Finset.Iic e₁).filter (fun e ↦ arrival e = 0)).card = s := by
    rw [h0, Finset.card_image_of_injective _ (fun m₁ m₂ heq ↦
      congrArg Prod.fst (clockEventRank_injective hclock heq)), Finset.card_range]
  exact ⟨h0, h1, hc0, by rw [h1, Finset.card_singleton]⟩

/-- Under unit Phase-1 threshold `sMin = 1`, the first Ringleader iteration under the two-worker
role-switching compute-power profile `roleSwitchPower s` (`1 ≤ s`) triggers at the exact arrival
rank of slow worker `1`'s first completed gradient `(0, 1)`. -/
theorem roleSwitch_stepEvent_zero {s : ℕ} (hs : 1 ≤ s) :
    let hp := isComputePower_roleSwitchPower hs
    let hclock := isWorkerClock_universalCompTime hp
    let arrival := clockArrival (by decide : 0 < 2) (universalCompTime (roleSwitchPower s)) hclock
    stepEvent arrival 1 0 =
      clockEventRank (universalCompTime (roleSwitchPower s)) hclock (0, 1) := by
  intro hp hclock arrival
  have hn : 0 < 2 := by decide
  have hfair := isFairArrival_clockArrival hn hclock
  set e₁ := clockEventRank (universalCompTime (roleSwitchPower s)) hclock (0, 1)
  have hf := filter_Iic_roleSwitch hs
  dsimp only at hf
  obtain ⟨_, h1, hc0, hc1⟩ := hf
  have hIcc : Finset.Icc 0 e₁ = Finset.Iic e₁ := by ext x; simp
  have hle : stepEvent arrival 1 0 ≤ e₁ := by
    refine stepEvent_round_start_le_of_count hn hfair 1 0 e₁ ?_
    simp only [↓reduceIte, hIcc, max_self]
    exact (one_le_harmonicMean_iff hn).2
      (Fin.forall_fin_two.2 ⟨hc0.symm ▸ hs, hc1.symm ▸ Nat.zero_lt_one⟩)
  refine le_antisymm hle ?_
  by_contra hlt
  have hlt' : stepEvent arrival 1 0 < e₁ := Nat.lt_of_not_le hlt
  have hb1 : 0 < batchSize arrival 1 0 1 := batchSize_pos hn hfair 1 0 1
  rw [batchSize_zero_eq_card_filter hn hfair 1 1] at hb1
  obtain ⟨e, he⟩ := Finset.card_pos.1 hb1
  obtain ⟨he_le, harr1⟩ := Finset.mem_filter.1 he
  have he_step : e ≤ stepEvent arrival 1 0 := Finset.mem_Iic.1 he_le
  have hmem1 : e ∈ (Finset.Iic e₁).filter (fun x ↦ arrival x = 1) :=
    Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (he_step.trans hlt'.le), harr1⟩
  rw [h1, Finset.mem_singleton] at hmem1
  subst hmem1
  exact Nat.lt_irrefl _ (he_step.trans_lt hlt')

/-- At iteration `0` under unit Phase-1 threshold `sMin = 1`, fast worker `0` contributes `s`
gradients while slow worker `1` contributes `1` gradient under `roleSwitchPower s`. -/
theorem roleSwitch_batchSize_zero {s : ℕ} (hs : 1 ≤ s) :
    let hp := isComputePower_roleSwitchPower hs
    let arrival := clockArrival (by decide : 0 < 2) (universalCompTime (roleSwitchPower s))
      (isWorkerClock_universalCompTime hp)
    batchSize arrival 1 0 0 = s ∧ batchSize arrival 1 0 1 = 1 := by
  intro hp arrival
  have hn : 0 < 2 := by decide
  have hfair := isFairArrival_clockArrival hn (isWorkerClock_universalCompTime hp)
  have hstep := roleSwitch_stepEvent_zero hs
  have hf := filter_Iic_roleSwitch hs
  dsimp only at hstep hf
  rw [batchSize_zero_eq_card_filter hn hfair 1 0, batchSize_zero_eq_card_filter hn hfair 1 1,
    hstep]
  exact ⟨hf.2.2.1, hf.2.2.2⟩

/-- At iteration `0` under unit Phase-1 threshold `sMin = 1`, the harmonic-mean batch size under
`roleSwitchPower s` equals `2s / (s + 1)`. -/
theorem roleSwitch_harmonicBatch_zero {s : ℕ} (hs : 1 ≤ s) :
    let hp := isComputePower_roleSwitchPower hs
    let arrival := clockArrival (by decide : 0 < 2) (universalCompTime (roleSwitchPower s))
      (isWorkerClock_universalCompTime hp)
    harmonicBatch arrival 1 0 = 2 * (s : ℝ) / ((s : ℝ) + 1) := by
  intro hp arrival
  have hbs := roleSwitch_batchSize_zero hs
  dsimp only at hbs
  obtain ⟨hb0, hb1⟩ := hbs
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  have hpos : ∀ i : Fin 2, 0 < batchSize arrival 1 0 i :=
    Fin.forall_fin_two.2 ⟨hb0.symm ▸ hs, hb1.symm ▸ Nat.zero_lt_one⟩
  rw [harmonicBatch_apply, harmonicMean_of_pos (by decide : 0 < 2) hpos, Fin.sum_univ_two,
    hb0, hb1]
  push_cast; field_simp [hs_pos.ne', hs1_pos.ne']; ring

/-- Under unit Phase-1 threshold `sMin = 1`, the infimum harmonic-mean batch size of Ringleader
ASGD on the adversarial two-worker role-switching schedule satisfies
`1 ≤ B ≤ 2s / (s + 1) ≤ 2` for every `s ≥ 1`. -/
theorem roleSwitch_infHarmonicBatch_one_bounds {s : ℕ} (hs : 1 ≤ s) :
    let hp := isComputePower_roleSwitchPower hs
    let arrival := clockArrival (by decide : 0 < 2) (universalCompTime (roleSwitchPower s))
      (isWorkerClock_universalCompTime hp)
    1 ≤ infHarmonicBatch arrival 1 ∧
      infHarmonicBatch arrival 1 ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) ∧
      infHarmonicBatch arrival 1 ≤ 2 := by
  intro hp arrival
  have hn : 0 < 2 := by decide
  have hfair := isFairArrival_clockArrival hn (isWorkerClock_universalCompTime hp)
  have hlo : 1 ≤ infHarmonicBatch arrival 1 := one_le_infHarmonicBatch hn hfair 1
  have hmid : infHarmonicBatch arrival 1 ≤ 2 * (s : ℝ) / ((s : ℝ) + 1) :=
    (infHarmonicBatch_le arrival 1 0).trans_eq (roleSwitch_harmonicBatch_zero hs)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have htwo : 2 * (s : ℝ) / ((s : ℝ) + 1) ≤ 2 := (div_le_iff₀ hs1_pos).2 (by linarith)
  exact ⟨hlo, hmid, hmid.trans htwo⟩

/-- Raising the Phase-1 harmonic-mean threshold to `sMin = s + 1` guarantees infimum harmonic-mean
batch size `B ≥ s + 1` across all iterations on the role-switching schedule. -/
theorem roleSwitch_infHarmonicBatch_period_ge {s : ℕ} (hs : 1 ≤ s) :
    let hp := isComputePower_roleSwitchPower hs
    let arrival := clockArrival (by decide : 0 < 2) (universalCompTime (roleSwitchPower s))
      (isWorkerClock_universalCompTime hp)
    (s : ℝ) + 1 ≤ infHarmonicBatch arrival ((s : ℝ) + 1) := by
  intro hp arrival
  have hfair := isFairArrival_clockArrival (by decide : 0 < 2) (isWorkerClock_universalCompTime hp)
  exact (le_max_right 1 ((s : ℝ) + 1)).trans
    (max_le_infHarmonicBatch (by decide : 0 < 2) hfair ((s : ℝ) + 1))

private theorem roleSwitchPower_nonneg (s : ℕ) (i : Fin 2) (t : ℝ) :
    0 ≤ roleSwitchPower s i t := by
  rw [roleSwitchPower_apply]; split_ifs
  · exact Nat.cast_nonneg s
  · exact zero_le_one

private theorem intervalIntegrable_and_integral_roleSwitch_subinterval (s m : ℕ) (i : Fin 2)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IntervalIntegrable (roleSwitchPower s i) volume (m : ℝ) ((m : ℝ) + δ) ∧
      ∫ t in (m : ℝ)..((m : ℝ) + δ), roleSwitchPower s i t =
        δ * if (m % 2 = 0 ↔ i = 0) then (s : ℝ) else 1 := by
  set c : ℝ := if (m % 2 = 0 ↔ i = 0) then (s : ℝ) else 1
  have hval_pt : ∀ t : ℝ, (m : ℝ) ≤ t → t < (m : ℝ) + 1 → roleSwitchPower s i t = c := by
    intro t hm_le ht_lt
    have ht0 : 0 ≤ t := (Nat.cast_nonneg m).trans hm_le
    have hfl : ⌊max (0 : ℝ) t⌋₊ = m := by
      rw [max_eq_right ht0]; exact (Nat.floor_eq_iff ht0).2 ⟨hm_le, ht_lt⟩
    simp only [roleSwitchPower_apply, hfl, c]
  have hint_Icc : IntegrableOn (roleSwitchPower s i) (Set.Icc (m : ℝ) ((m : ℝ) + δ)) volume :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
      (fun t ht ↦ (hval_pt t ht.1.le (ht.2.trans_le (by linarith))).symm)
      measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Icc.symm
  have hint : IntervalIntegrable (roleSwitchPower s i) volume (m : ℝ) ((m : ℝ) + δ) :=
    (hint_Icc.mono_set (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (m : ℝ) ((m : ℝ) + δ) →
      roleSwitchPower s i t = c := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton ((m : ℝ) + 1))] with t htne ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    exact hval_pt t ht.1.le (lt_of_le_of_ne (ht.2.trans (by linarith)) htne)
  exact ⟨hint, by rw [intervalIntegral.integral_congr_ae hae]; simp [smul_eq_mul]⟩

private theorem integral_roleSwitchPower_lt (s k : ℕ) (i : Fin 2) (hi : i = 0 ∨ 1 ≤ s) {T : ℝ}
    (hT : T < 2 * (k : ℝ) + 2) :
    ∫ t in (2 * (k : ℝ))..T, roleSwitchPower s i t < (s : ℝ) + 1 := by
  by_cases hle : T ≤ 2 * (k : ℝ)
  · have hnn : 0 ≤ ∫ t in T..(2 * (k : ℝ)), roleSwitchPower s i t :=
      intervalIntegral.integral_nonneg hle fun t _ ↦ roleSwitchPower_nonneg s i t
    rw [intervalIntegral.integral_symm]; linarith [Nat.cast_nonneg (α := ℝ) s]
  · push Not at hle
    have h2k : 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
    have hev : (2 * k) % 2 = 0 := by omega
    by_cases hmid : T ≤ 2 * (k : ℝ) + 1
    · set δ : ℝ := T - 2 * (k : ℝ)
      have hT_eq : T = ((2 * k : ℕ) : ℝ) + δ := by dsimp only [δ]; rw [← h2k]; ring
      obtain ⟨_, hval⟩ := intervalIntegrable_and_integral_roleSwitch_subinterval s (2 * k) i δ
        (sub_nonneg.2 hle.le) (by dsimp only [δ]; linarith)
      rw [h2k, hT_eq, hval]
      rcases hi with rfl | hs
      · simp only [hev, ↓reduceIte]; nlinarith [Nat.cast_nonneg (α := ℝ) s]
      · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        split_ifs <;> nlinarith
    · push Not at hmid
      set δ : ℝ := T - (2 * (k : ℝ) + 1)
      have hδ_lt : δ < 1 := by dsimp only [δ]; linarith
      have h2k1 : ((2 * k : ℕ) : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hT_eq : T = ((2 * k + 1 : ℕ) : ℝ) + δ := by dsimp only [δ]; rw [← h2k1, ← h2k]; ring
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      obtain ⟨hint1, hval1⟩ := intervalIntegrable_and_integral_roleSwitch_subinterval s (2 * k) i
        1 zero_le_one le_rfl
      obtain ⟨hint2, hval2⟩ := intervalIntegrable_and_integral_roleSwitch_subinterval
        s (2 * k + 1) i δ (sub_nonneg.2 hmid.le) hδ_lt.le
      have hsplit : ∫ t in ((2 * k : ℕ) : ℝ)..(((2 * k + 1 : ℕ) : ℝ) + δ),
          roleSwitchPower s i t =
          (∫ t in ((2 * k : ℕ) : ℝ)..((2 * k : ℕ) : ℝ) + 1, roleSwitchPower s i t) +
            ∫ t in ((2 * k + 1 : ℕ) : ℝ)..(((2 * k + 1 : ℕ) : ℝ) + δ), roleSwitchPower s i t := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (h2k1 ▸ hint1) hint2, h2k1]
      rw [h2k, hT_eq, hsplit, hval1, hval2]
      fin_cases i
      · simp only [Fin.zero_eta, hev, hodd, false_iff, not_true_eq_false, ↓reduceIte]; linarith
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
          rcases hi with h01 | hs
          · exact absurd h01 h10
          · exact_mod_cast hs
        simp only [Fin.mk_one, hev, hodd, h10, iff_false, not_true_eq_false, ↓reduceIte, mul_one]
        nlinarith

private theorem harmonicMean_roleSwitchPower_lt_of_lt (s k : ℕ) {T : ℝ}
    (hT : T < 2 * (k : ℝ) + 2) :
    harmonicMean (fun i ↦ completedGrads (roleSwitchPower s) i (2 * (k : ℝ)) T) < (s : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have h0_lt := integral_roleSwitchPower_lt 0 k 0 (Or.inl rfl) hT
    have hb0 : completedGrads (roleSwitchPower 0) 0 (2 * (k : ℝ)) T = 0 := by
      rw [completedGrads_apply]; exact Nat.floor_eq_zero.2 (by simpa using h0_lt)
    rw [harmonicMean_of_exists_zero ⟨0, hb0⟩]; positivity
  · have hb_le : ∀ i : Fin 2, completedGrads (roleSwitchPower s) i (2 * (k : ℝ)) T ≤ s := fun i ↦ by
      have hi_lt := integral_roleSwitchPower_lt s k i (Or.inr hs_pos) hT
      rw [completedGrads_apply]
      by_cases hnn : 0 ≤ ∫ t in (2 * (k : ℝ))..T, roleSwitchPower s i t
      · exact Nat.lt_succ_iff.1 ((Nat.floor_lt hnn).2 (by exact_mod_cast hi_lt))
      · rw [Nat.floor_of_nonpos (le_of_not_ge hnn)]; exact Nat.zero_le s
    have hconst : harmonicMean (fun _ : Fin 2 ↦ s) = (s : ℝ) := by
      rw [harmonicMean_of_pos (by decide : 0 < 2) (fun _ ↦ hs_pos), Fin.sum_univ_two]
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs_pos.ne'
      field_simp [hs0]; ring
    calc
      harmonicMean (fun i ↦ completedGrads (roleSwitchPower s) i (2 * (k : ℝ)) T)
          ≤ harmonicMean (fun _ : Fin 2 ↦ s) := harmonicMean_mono (by decide : 0 < 2) hb_le
      _ = (s : ℝ) := hconst
      _ < (s : ℝ) + 1 := lt_add_one _

/-- Under Phase-1 threshold `sMin = s + 1`, the `k`-th recursive threshold timestamp of
`roleSwitchPower s` equals `2k`. -/
theorem universalTimeSeq_roleSwitchPower_period (s k : ℕ) :
    universalTimeSeq (roleSwitchPower s) ((s : ℝ) + 1) k = 2 * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [universalTimeSeq_succ, ih]
    set S : Set ℝ := {T : ℝ | 0 ≤ T ∧ max 1 ((s : ℝ) + 1) ≤
      harmonicMean (fun i ↦ completedGrads (roleSwitchPower s) i (2 * (k : ℝ)) T)}
    have hmax : max 1 ((s : ℝ) + 1) = (s : ℝ) + 1 :=
      max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) s])
    have hmem : 2 * (k : ℝ) + 2 ∈ S :=
      ⟨by positivity, by rw [hmax, harmonicMean_roleSwitchPower_period]⟩
    have hle : sInf S ≤ 2 * (k : ℝ) + 2 := csInf_le ⟨0, fun _ hT ↦ hT.1⟩ hmem
    have hge : 2 * (k : ℝ) + 2 ≤ sInf S := by
      refine le_csInf ⟨2 * (k : ℝ) + 2, hmem⟩ fun T hT ↦ ?_
      by_contra hlt; push Not at hlt
      have hhm_lt := harmonicMean_roleSwitchPower_lt_of_lt s k hlt
      have hhm_ge : (s : ℝ) + 1 ≤
          harmonicMean (fun i ↦ completedGrads (roleSwitchPower s) i (2 * (k : ℝ)) T) := by
        simpa [hmax] using hT.2
      linarith
    have hgoal : 2 * ((k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
    rw [hgoal]; exact le_antisymm hle hge

end RoleSwitchSeparation

/-! ### Universal Wall-Clock Round and Multi-Round Completion Bounds -/

section UniversalCompletionBounds

private theorem universal_phase1_time_step {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) (r : ℕ)
    (hprev : (if r = 0 then (0 : ℝ) else
        clockEventTime hn (universalCompTime p) (isWorkerClock_universalCompTime hp)
          (stepEvent (clockArrival hn (universalCompTime p) (isWorkerClock_universalCompTime hp))
            sMin (r * n - 1))) ≤
      universalTimeSeq p sMin (2 * r)) :
    let hclock := isWorkerClock_universalCompTime hp
    let arrival := clockArrival hn (universalCompTime p) hclock
    clockEventTime hn (universalCompTime p) hclock (stepEvent arrival sMin (r * n)) ≤
      universalTimeSeq p sMin (2 * r + 1) := by
  intro hclock arrival
  have hfair := isFairArrival_clockArrival hn hclock
  set eStart : ℕ := if r = 0 then 0 else stepEvent arrival sMin (r * n - 1) + 1
  set tStart : ℝ := if r = 0 then 0 else
    clockEventTime hn (universalCompTime p) hclock (stepEvent arrival sMin (r * n - 1))
  have htStart0 : 0 ≤ tStart := by
    dsimp only [tStart]; split_ifs
    · exact le_rfl
    · exact (clockEventTime_pos hn hclock _).le
  set T₁ := universalTimeSeq p sMin (2 * r)
  set T₂ := universalTimeSeq p sMin (2 * r + 1)
  have hT₁0 : 0 ≤ T₁ := universalTimeSeq_nonneg p sMin (2 * r)
  have hT₁₂ : T₁ ≤ T₂ := universalTimeSeq_le_succ hn hp sMin (2 * r)
  have hT₂0 : 0 ≤ T₂ := universalTimeSeq_nonneg p sMin (2 * r + 1)
  set c : Fin n → ℕ := fun i ↦ completedGrads p i T₁ T₂
  have hc_pos : ∀ i : Fin n, 1 ≤ c i := one_le_completedGrads_universalTimeSeq hn hp sMin (2 * r)
  have hhm : max 1 sMin ≤ harmonicMean c := max_le_harmonicMean_universalTimeSeq hn hp sMin (2 * r)
  have hfl_bound : ∀ i : Fin n, c i + ⌊cumWork p i tStart⌋₊ ≤ ⌊cumWork p i T₂⌋₊ := fun i ↦ by
    have hfl_mono : ⌊cumWork p i tStart⌋₊ ≤ ⌊cumWork p i T₁⌋₊ :=
      Nat.floor_mono (monotoneOn_cumWork hp i htStart0 hT₁0 hprev)
    have hcg := completedGrads_add_floor_le hp i hT₁0 hT₁₂
    dsimp only [c]; omega
  have htime_gt : ∀ (i : Fin n) (u : ℕ),
      tStart < universalCompTime p i (⌊cumWork p i tStart⌋₊ + u) := fun i u ↦
    (lt_universalCompTime_iff_floor_le hp i _ htStart0).2 (Nat.le_add_right _ _)
  have hrank_ge : ∀ (i : Fin n) (u : ℕ),
      eStart ≤ clockEventRank (universalCompTime p) hclock (⌊cumWork p i tStart⌋₊ + u, i) := by
    intro i u
    by_cases hr : r = 0
    · simp [eStart, hr]
    · simp only [eStart, hr, ↓reduceIte]
      let m := ⌊cumWork p i tStart⌋₊ + u
      have ht : tStart < universalCompTime p i m := htime_gt i u
      have ht_eq : tStart =
          clockEventTime hn (universalCompTime p) hclock (stepEvent arrival sMin (r * n - 1)) := by
        simp [tStart, hr]
      rw [ht_eq, clockEventTime_apply] at ht
      have hlt := clockEventRank_lt_of_time_lt hclock
        (q₁ := nthClockEvent hn (universalCompTime p) hclock (stepEvent arrival sMin (r * n - 1)))
        (q₂ := (m, i)) ht
      rw [clockEventRank_nthClockEvent] at hlt
      exact Nat.succ_le_of_lt hlt
  have htime_le : ∀ (i : Fin n) {u : ℕ}, u < c i →
      universalCompTime p i (⌊cumWork p i tStart⌋₊ + u) ≤ T₂ := fun i {u} hu ↦ by
    refine (universalCompTime_le_iff_lt_floor hp i _ hT₂0).2 ?_
    have := hfl_bound i; omega
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let topRank : Fin n → ℕ := fun i ↦
    clockEventRank (universalCompTime p) hclock (⌊cumWork p i tStart⌋₊ + (c i - 1), i)
  set eStar := Finset.univ.sup' hne topRank
  have hcard_ge : ∀ i : Fin n,
      c i ≤ ((Finset.Icc eStart eStar).filter (fun e ↦ arrival e = i)).card := fun i ↦ by
    let φ : ℕ → ℕ := fun u ↦
      clockEventRank (universalCompTime p) hclock (⌊cumWork p i tStart⌋₊ + u, i)
    have hφ_inj : Function.Injective φ := fun u₁ u₂ heq ↦ by
      have hfst := congrArg Prod.fst (clockEventRank_injective hclock heq)
      dsimp only at hfst; omega
    have hsub : (Finset.range (c i)).image φ ⊆
        (Finset.Icc eStart eStar).filter (fun e ↦ arrival e = i) := by
      intro e he
      rcases Finset.mem_image.1 he with ⟨u, hu_mem, rfl⟩
      have hu : u < c i := Finset.mem_range.1 hu_mem
      have hle_top : φ u ≤ topRank i := by
        have hu_le : u ≤ c i - 1 := by omega
        rcases hu_le.eq_or_lt with rfl | hlt_u
        · exact le_rfl
        · exact (clockEventRank_lt_of_time_lt hclock
            ((isWorkerClock_iff.1 hclock).2.1 i (by omega))).le
      have htop_le : topRank i ≤ eStar := Finset.le_sup' topRank (Finset.mem_univ i)
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hrank_ge i u, hle_top.trans htop_le⟩,
        clockArrival_rank hn (universalCompTime p) hclock _ i⟩
    calc
      c i = ((Finset.range (c i)).image φ).card := by
        rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_range]
      _ ≤ ((Finset.Icc eStart eStar).filter (fun e ↦ arrival e = i)).card :=
        Finset.card_le_card hsub
  have hstep_le : stepEvent arrival sMin (r * n) ≤ eStar :=
    stepEvent_round_start_le_of_count hn hfair sMin r eStar
      (hhm.trans (harmonicMean_mono hn hcard_ge))
  obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hne topRank
  have heStar_time : clockEventTime hn (universalCompTime p) hclock eStar ≤ T₂ := by
    rw [show eStar = topRank i₀ from hi₀_eq]; dsimp only [topRank]; rw [clockEventTime_rank]
    exact htime_le i₀ (by have := hc_pos i₀; omega)
  exact (monotone_clockEventTime hn hclock hstep_le).trans heStar_time

private theorem universal_phase2_time_step {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) (r : ℕ)
    (hmid : clockEventTime hn (universalCompTime p) (isWorkerClock_universalCompTime hp)
        (stepEvent (clockArrival hn (universalCompTime p) (isWorkerClock_universalCompTime hp))
          sMin (r * n)) ≤
      universalTimeSeq p sMin (2 * r + 1)) :
    let hclock := isWorkerClock_universalCompTime hp
    let arrival := clockArrival hn (universalCompTime p) hclock
    clockEventTime hn (universalCompTime p) hclock
        (stepEvent arrival sMin ((r + 1) * n - 1)) ≤
      universalTimeSeq p sMin (2 * r + 2) := by
  intro hclock arrival
  have hfair := isFairArrival_clockArrival hn hclock
  set eMid := stepEvent arrival sMin (r * n)
  set tMid := clockEventTime hn (universalCompTime p) hclock eMid
  have htMid0 : 0 ≤ tMid := (clockEventTime_pos hn hclock eMid).le
  set T₂ := universalTimeSeq p sMin (2 * r + 1)
  set T₃ := universalTimeSeq p sMin (2 * r + 2)
  have hT₂0 : 0 ≤ T₂ := universalTimeSeq_nonneg p sMin (2 * r + 1)
  have hT₂₃ : T₂ ≤ T₃ := universalTimeSeq_le_succ hn hp sMin (2 * r + 1)
  have hT₃0 : 0 ≤ T₃ := universalTimeSeq_nonneg p sMin (2 * r + 2)
  let mMid : Fin n → ℕ := fun i ↦ ⌊cumWork p i tMid⌋₊
  let nextRank : Fin n → ℕ := fun i ↦
    clockEventRank (universalCompTime p) hclock (mMid i, i)
  have hgt_mid : ∀ i : Fin n, eMid < nextRank i := fun i ↦ by
    have ht : tMid < universalCompTime p i (mMid i) :=
      (lt_universalCompTime_iff_floor_le hp i (mMid i) htMid0).2 le_rfl
    rw [show tMid = clockEventTime hn (universalCompTime p) hclock eMid from rfl,
      clockEventTime_apply] at ht
    have hlt := clockEventRank_lt_of_time_lt hclock
      (q₁ := nthClockEvent hn (universalCompTime p) hclock eMid)
      (q₂ := (mMid i, i)) ht
    rwa [clockEventRank_nthClockEvent] at hlt
  have htime_le : ∀ i : Fin n, universalCompTime p i (mMid i) ≤ T₃ := fun i ↦ by
    have hc1 : 1 ≤ completedGrads p i T₂ T₃ :=
      one_le_completedGrads_universalTimeSeq hn hp sMin (2 * r + 1) i
    have hfl_mono : ⌊cumWork p i tMid⌋₊ ≤ ⌊cumWork p i T₂⌋₊ :=
      Nat.floor_mono (monotoneOn_cumWork hp i htMid0 hT₂0 hmid)
    have hcg := completedGrads_add_floor_le hp i hT₂0 hT₂₃
    exact (universalCompTime_le_iff_lt_floor hp i (mMid i) hT₃0).2 (by dsimp [mMid]; omega)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set eEnd := Finset.univ.sup' hne nextRank
  have hmid_le_end : eMid ≤ eEnd :=
    (hgt_mid ⟨0, hn⟩).le.trans (Finset.le_sup' nextRank (Finset.mem_univ ⟨0, hn⟩))
  have hstep_le : stepEvent arrival sMin ((r + 1) * n - 1) ≤ eEnd := by
    refine stepEvent_round_end_le_of_arrivals hn hfair sMin r eEnd hmid_le_end fun i _ ↦ ?_
    exact ⟨nextRank i, hgt_mid i, Finset.le_sup' nextRank (Finset.mem_univ i),
      clockArrival_rank hn (universalCompTime p) hclock (mMid i) i⟩
  obtain ⟨i₁, _, hi₁_eq⟩ := Finset.exists_mem_eq_sup' hne nextRank
  have heEnd_time : clockEventTime hn (universalCompTime p) hclock eEnd ≤ T₃ := by
    rw [show eEnd = nextRank i₁ from hi₁_eq]; dsimp only [nextRank]; rw [clockEventTime_rank]
    exact htime_le i₁
  exact (monotone_clockEventTime hn hclock hstep_le).trans heEnd_time

/-- In round `r` under any valid compute-power family `p`, Phase 1 (iteration `r * n`) completes
no later than `T^{2r + 1}` and Phase 2 (iteration `(r + 1) * n - 1`) completes no later than
`T^{2r + 2}`. -/
theorem universal_round_times_le {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) (r : ℕ) :
    let hclock := isWorkerClock_universalCompTime hp
    let arrival := clockArrival hn (universalCompTime p) hclock
    clockEventTime hn (universalCompTime p) hclock (stepEvent arrival sMin (r * n)) ≤
        universalTimeSeq p sMin (2 * r + 1) ∧
      clockEventTime hn (universalCompTime p) hclock
          (stepEvent arrival sMin ((r + 1) * n - 1)) ≤
        universalTimeSeq p sMin (2 * r + 2) := by
  induction r with
  | zero =>
    have hp1 := universal_phase1_time_step hn hp sMin 0 (by simp)
    exact ⟨hp1, universal_phase2_time_step hn hp sMin 0 hp1⟩
  | succ r ih =>
    have hprev : (if r + 1 = 0 then (0 : ℝ) else
        clockEventTime hn (universalCompTime p) (isWorkerClock_universalCompTime hp)
          (stepEvent (clockArrival hn (universalCompTime p) (isWorkerClock_universalCompTime hp))
            sMin ((r + 1) * n - 1))) ≤
        universalTimeSeq p sMin (2 * (r + 1)) := by
      simpa [Nat.mul_add] using ih.2
    have hp1 := universal_phase1_time_step hn hp sMin (r + 1) hprev
    exact ⟨hp1, universal_phase2_time_step hn hp sMin (r + 1) hp1⟩

/-- Wall-clock completion bound for Phase 1 of round `r` under the universal computation model. -/
theorem universal_round_phase1_time_le {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) (r : ℕ) :
    let hclock := isWorkerClock_universalCompTime hp
    let arrival := clockArrival hn (universalCompTime p) hclock
    clockEventTime hn (universalCompTime p) hclock (stepEvent arrival sMin (r * n)) ≤
      universalTimeSeq p sMin (2 * r + 1) :=
  (universal_round_times_le hn hp sMin r).1

/-- Wall-clock completion bound for the end of round `r` (iteration `(r + 1) * n - 1`) under the
universal computation model. -/
theorem universal_round_end_time_le {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) (r : ℕ) :
    let hclock := isWorkerClock_universalCompTime hp
    let arrival := clockArrival hn (universalCompTime p) hclock
    clockEventTime hn (universalCompTime p) hclock
        (stepEvent arrival sMin ((r + 1) * n - 1)) ≤
      universalTimeSeq p sMin (2 * r + 2) :=
  (universal_round_times_le hn hp sMin r).2

/-- Completing `R ≥ 1` full rounds (`R * n` global updates, through iteration `R * n - 1`) under
the universal computation model takes wall-clock time at most `T^{2R}`. -/
theorem universal_rounds_time_le {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) {R : ℕ} (hR : 1 ≤ R) :
    let hclock := isWorkerClock_universalCompTime hp
    let arrival := clockArrival hn (universalCompTime p) hclock
    clockEventTime hn (universalCompTime p) hclock (stepEvent arrival sMin (R * n - 1)) ≤
      universalTimeSeq p sMin (2 * R) := by
  have hend := universal_round_end_time_le hn hp sMin (R - 1)
  have hsub1 : R - 1 + 1 = R := Nat.sub_add_cancel hR
  have hsub2 : 2 * (R - 1) + 2 = 2 * R := by omega
  simpa [hsub1, hsub2] using hend

/-- Every global iteration `k < R * n` completes no later than `T^{2R}` under the universal
computation model. -/
theorem universal_iter_time_le {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ → ℝ}
    (hp : IsComputePower p) (sMin : ℝ) {k R : ℕ} (hk : k < R * n) :
    let hclock := isWorkerClock_universalCompTime hp
    let arrival := clockArrival hn (universalCompTime p) hclock
    clockEventTime hn (universalCompTime p) hclock (stepEvent arrival sMin k) ≤
      universalTimeSeq p sMin (2 * R) := by
  intro hclock arrival
  have hR : 1 ≤ R := by
    by_contra h0; have hR0 : R = 0 := by omega
    simp [hR0] at hk
  have hfair := isFairArrival_clockArrival hn hclock
  have hstep_le : stepEvent arrival sMin k ≤ stepEvent arrival sMin (R * n - 1) :=
    (strictMono_stepEvent hn hfair sMin).monotone (by omega)
  exact (monotone_clockEventTime hn hclock hstep_le).trans (universal_rounds_time_le hn hp sMin hR)

/-- On the two-worker role-switching schedule with Phase-1 threshold `sMin = s + 1` (`1 ≤ s`),
completing `R ≥ 1` full rounds (`2R` updates, collecting at least `s + 1` harmonic-mean batch size
per step) takes wall-clock time at most `4R`. -/
theorem roleSwitch_rounds_time_le {s : ℕ} (hs : 1 ≤ s) {R : ℕ} (hR : 1 ≤ R) :
    let hp := isComputePower_roleSwitchPower hs
    let hclock := isWorkerClock_universalCompTime hp
    let arrival := clockArrival (by decide : 0 < 2) (universalCompTime (roleSwitchPower s)) hclock
    clockEventTime (by decide : 0 < 2) (universalCompTime (roleSwitchPower s)) hclock
        (stepEvent arrival ((s : ℝ) + 1) (R * 2 - 1)) ≤
      4 * (R : ℝ) := by
  intro hp hclock arrival
  calc
    clockEventTime (by decide : 0 < 2) (universalCompTime (roleSwitchPower s)) hclock
        (stepEvent arrival ((s : ℝ) + 1) (R * 2 - 1))
        ≤ universalTimeSeq (roleSwitchPower s) ((s : ℝ) + 1) (2 * R) :=
          universal_rounds_time_le (by decide : 0 < 2) hp ((s : ℝ) + 1) hR
    _ = 2 * ((2 * R : ℕ) : ℝ) := universalTimeSeq_roleSwitchPower_period s (2 * R)
    _ = 4 * (R : ℝ) := by push_cast; ring

end UniversalCompletionBounds

end Papers.arxiv_2509_22860

end
