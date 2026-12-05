module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Armed Bandit Process, Stability, and History Filtrations

This module formalizes the sequential multi-armed bandit reward-tape environment, empirical means,
regret (`eqn:bandits`), Lai--Wei stability (`defn-stability`), history filtration
`histFiltration`, and tape-read independence (`indep_readSigma_tape` and
`indep_readSigma_futureTape`) for `arXiv:2511.18750v1`.

## Main declarations

* `Papers.«arxiv-2511.18750».tapeSum`, `Papers.«arxiv-2511.18750».tapeMean`: partial reward sums
  and empirical means on each arm's potential reward tape.
* `Papers.«arxiv-2511.18750».pullCount`, `Papers.«arxiv-2511.18750».obsReward`,
  `Papers.«arxiv-2511.18750».empMean`, `Papers.«arxiv-2511.18750».banditRegret`: sequential pull
  counts, observed rewards, empirical arm means, and regret.
* `Papers.«arxiv-2511.18750».IsStableBandit`: Lai--Wei stability (`defn-stability`).
* `Papers.«arxiv-2511.18750».histFiltration`, `Papers.«arxiv-2511.18750».readSigma`,
  `Papers.«arxiv-2511.18750».indep_readSigma_tape`,
  `Papers.«arxiv-2511.18750».indep_readSigma_futureTape`,
  `Papers.«arxiv-2511.18750».setIntegral_comp_tape_of_mem_histFiltration`: filtration adaptedness
  and independence of unread tape entries on the chosen arm.

## Source correspondence

* `defn-stability` (`main.tex:212-218`): `IsStableBandit`
* `eqn:bandits`, regret (`main.tex:199-206`): `obsReward`, `banditRegret`
* `eqn-indep` (`main.tex:2017-2039`): `indep_readSigma_tape`, `indep_readSigma_futureTape`,
  `setIntegral_comp_tape_of_mem_histFiltration`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section RewardTapes

variable {K : ℕ} {Ω : Type*}

/-- Sum of the first `m` potential rewards on arm `a`'s reward tape. -/
def tapeSum (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range m, tape a j ω

theorem tapeSum_def (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) (m : ℕ) (ω : Ω) :
    tapeSum tape a m ω = ∑ j ∈ Finset.range m, tape a j ω := by rfl

@[simp]
theorem tapeSum_zero (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) (ω : Ω) :
    tapeSum tape a 0 ω = 0 := by simp [tapeSum_def]

@[simp]
theorem tapeSum_succ (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) (m : ℕ) (ω : Ω) :
    tapeSum tape a (m + 1) ω = tapeSum tape a m ω + tape a m ω := by
  simp [tapeSum_def, Finset.sum_range_succ]

/-- Sample mean of the first `m` potential rewards on arm `a`'s tape (totalized to `0` at `m = 0`).
-/
noncomputable def tapeMean (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) (m : ℕ) (ω : Ω) : ℝ :=
  if m = 0 then 0 else (m : ℝ)⁻¹ * tapeSum tape a m ω

theorem tapeMean_def (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) (m : ℕ) (ω : Ω) :
    tapeMean tape a m ω = if m = 0 then 0 else (m : ℝ)⁻¹ * tapeSum tape a m ω := by rfl

@[simp]
theorem tapeMean_zero (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) (ω : Ω) :
    tapeMean tape a 0 ω = 0 := by simp [tapeMean_def]

theorem tapeMean_of_pos (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) {m : ℕ} (hm : 0 < m) (ω : Ω) :
    tapeMean tape a m ω = (m : ℝ)⁻¹ * tapeSum tape a m ω := by
  simp [tapeMean_def, hm.ne']

@[simp]
theorem tapeMean_succ (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) (m : ℕ) (ω : Ω) :
    tapeMean tape a (m + 1) ω =
      ((m : ℝ) * tapeMean tape a m ω + tape a m ω) / ((m : ℝ) + 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [tapeMean_def]
  · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [tapeMean_of_pos _ _ (Nat.succ_pos m), tapeMean_of_pos _ _ (Nat.pos_of_ne_zero hm),
      tapeSum_succ]
    push_cast
    field_simp

theorem measurable_tapeSum [MeasurableSpace Ω] {tape : Fin K → ℕ → Ω → ℝ}
    (htape : ∀ a j, Measurable (tape a j)) (a : Fin K) (m : ℕ) :
    Measurable (tapeSum tape a m) := by
  rw [show tapeSum tape a m = fun ω ↦ ∑ j ∈ Finset.range m, tape a j ω from
    funext (tapeSum_def tape a m)]
  exact Finset.measurable_fun_sum (Finset.range m) fun j _ ↦ htape a j

theorem measurable_tapeMean [MeasurableSpace Ω] {tape : Fin K → ℕ → Ω → ℝ}
    (htape : ∀ a j, Measurable (tape a j)) (a : Fin K) (m : ℕ) :
    Measurable (tapeMean tape a m) := by
  by_cases hm : m = 0
  · subst hm
    rw [show tapeMean tape a 0 = fun _ ↦ 0 from funext (tapeMean_zero tape a)]
    exact measurable_const
  · rw [show tapeMean tape a m = fun ω ↦ (m : ℝ)⁻¹ * tapeSum tape a m ω from
      funext (tapeMean_of_pos tape a (Nat.pos_of_ne_zero hm))]
    exact (measurable_tapeSum htape a m).const_mul _

end RewardTapes

section SequentialBandit

variable {K : ℕ} {Ω : Type*}

/-- Number of pulls of arm `a` strictly before round `t` (i.e., among rounds `0, ..., t - 1`). -/
def pullCount (act : ℕ → Ω → Fin K) (a : Fin K) (t : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range t).filter fun s ↦ act s ω = a).card

theorem pullCount_def (act : ℕ → Ω → Fin K) (a : Fin K) (t : ℕ) (ω : Ω) :
    pullCount act a t ω = ((Finset.range t).filter fun s ↦ act s ω = a).card := by rfl

@[simp]
theorem pullCount_zero (act : ℕ → Ω → Fin K) (a : Fin K) (ω : Ω) :
    pullCount act a 0 ω = 0 := by simp [pullCount_def]

@[simp]
theorem pullCount_succ (act : ℕ → Ω → Fin K) (a : Fin K) (t : ℕ) (ω : Ω) :
    pullCount act a (t + 1) ω =
      if act t ω = a then pullCount act a t ω + 1 else pullCount act a t ω := by
  classical
  simp only [pullCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

theorem pullCount_mono (act : ℕ → Ω → Fin K) (a : Fin K) {s t : ℕ} (hst : s ≤ t) (ω : Ω) :
    pullCount act a s ω ≤ pullCount act a t ω := by
  classical
  simpa only [pullCount_def] using
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hst))

theorem pullCount_le (act : ℕ → Ω → Fin K) (a : Fin K) (t : ℕ) (ω : Ω) :
    pullCount act a t ω ≤ t := by
  classical
  simpa only [pullCount_def, Finset.card_range] using
    Finset.card_filter_le (Finset.range t) (fun s ↦ act s ω = a)

@[simp]
theorem sum_pullCount (act : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    ∑ a : Fin K, pullCount act a t ω = t := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [pullCount_succ, Finset.sum_ite, Finset.sum_add_distrib]
    have hcard : (Finset.univ.filter fun x : Fin K ↦ act t ω = x).card = 1 := by
      rw [show Finset.univ.filter (fun x : Fin K ↦ act t ω = x) = {act t ω} by
        ext x; simp [eq_comm]]
      simp
    have hones : ∑ _x ∈ Finset.univ.filter (fun x : Fin K ↦ act t ω = x), (1 : ℕ) = 1 := by
      simpa using hcard
    have hsplit : ∑ x ∈ Finset.univ.filter (fun x : Fin K ↦ act t ω = x), pullCount act x t ω +
        ∑ x ∈ Finset.univ.filter (fun x : Fin K ↦ ¬ act t ω = x), pullCount act x t ω =
          ∑ x : Fin K, pullCount act x t ω :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    omega

/-- Observed reward at round `t`: reads arm `act t ω`'s potential reward tape at its current pull
count. -/
def obsReward (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) : ℝ :=
  tape (act t ω) (pullCount act (act t ω) t ω) ω

theorem obsReward_def (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K) (t : ℕ) (ω : Ω) :
    obsReward tape act t ω = tape (act t ω) (pullCount act (act t ω) t ω) ω := by rfl

/-- Sum of observed rewards from rounds `0, ..., t - 1` on arm `a` equals the tape prefix sum of
length `pullCount act a t ω`. -/
theorem sum_obsReward_eq_tapeSum (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (a : Fin K) (t : ℕ) (ω : Ω) :
    ∑ s ∈ Finset.range t, (if act s ω = a then obsReward tape act s ω else 0) =
      tapeSum tape a (pullCount act a t ω) ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, pullCount_succ]
    split_ifs with h
    · simp [obsReward_def, h]
    · simp

/-- Empirical mean of arm `a` after `t` rounds (`0` if never pulled). -/
noncomputable def empMean (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (a : Fin K) (t : ℕ) (ω : Ω) : ℝ :=
  tapeMean tape a (pullCount act a t ω) ω

theorem empMean_def (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (a : Fin K) (t : ℕ) (ω : Ω) :
    empMean tape act a t ω = tapeMean tape a (pullCount act a t ω) ω := by rfl

theorem empMean_eq_sum_div (tape : Fin K → ℕ → Ω → ℝ) (act : ℕ → Ω → Fin K)
    (a : Fin K) (t : ℕ) (ω : Ω) :
    empMean tape act a t ω =
      (pullCount act a t ω : ℝ)⁻¹ *
        ∑ s ∈ Finset.range t, (if act s ω = a then obsReward tape act s ω else 0) := by
  rw [sum_obsReward_eq_tapeSum, empMean_def, tapeMean_def]
  split_ifs with h
  · simp [h]
  · rfl

/-- Cumulative pseudo-regret `Reg(T) := ∑_{t=0}^{T-1} (μ⋆ - μ_{A_t})` (`eqn:bandits`). -/
noncomputable def banditRegret [NeZero K] (μ : Fin K → ℝ) (act : ℕ → Ω → Fin K)
    (T : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ Finset.range T, (Finset.univ.sup' Finset.univ_nonempty μ - μ (act s ω))

theorem banditRegret_def [NeZero K] (μ : Fin K → ℝ) (act : ℕ → Ω → Fin K) (T : ℕ) (ω : Ω) :
    banditRegret μ act T ω =
      ∑ s ∈ Finset.range T, (Finset.univ.sup' Finset.univ_nonempty μ - μ (act s ω)) := by rfl

theorem banditRegret_nonneg [NeZero K] (μ : Fin K → ℝ) (act : ℕ → Ω → Fin K) (T : ℕ) (ω : Ω) :
    0 ≤ banditRegret μ act T ω := by
  rw [banditRegret_def]
  refine Finset.sum_nonneg fun s _ ↦ sub_nonneg.mpr ?_
  exact Finset.le_sup' μ (Finset.mem_univ (act s ω))

/-- Lai--Wei stability criterion (`defn-stability`, `main.tex:212-218`): for every arm `a`, there
exist deterministic scalars `n*_{a,T} → ∞` with `n_{a,T} / n*_{a,T} →^P 1`. -/
def IsStableBandit [MeasurableSpace Ω] (P : Measure Ω) (nPull : ℕ → Fin K → Ω → ℕ) : Prop :=
  ∃ nStar : Fin K → ℕ → ℝ,
    (∀ a, Tendsto (nStar a) atTop atTop) ∧
    (∀ a ε, 0 < ε →
      Tendsto (fun T ↦ P.real {ω | ε ≤ |(nPull T a ω : ℝ) / nStar a T - 1|}) atTop (𝓝 0))

theorem isStableBandit_iff [MeasurableSpace Ω] (P : Measure Ω) (nPull : ℕ → Fin K → Ω → ℕ) :
    IsStableBandit P nPull ↔
      ∃ nStar : Fin K → ℕ → ℝ,
        (∀ a, Tendsto (nStar a) atTop atTop) ∧
        (∀ a ε, 0 < ε →
          Tendsto (fun T ↦ P.real {ω | ε ≤ |(nPull T a ω : ℝ) / nStar a T - 1|})
            atTop (𝓝 0)) := by
  rfl

end SequentialBandit

section HistoryFiltration

variable {K : ℕ} {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]

/-- History filtration `ℱ_t`: generated by auxiliary policy randomness `tie s` (`s ≤ t`) and
past action/reward observations `(act s, obs s)` (`s < t`). -/
def histFiltration (tie : ℕ → Ω → α) (act : ℕ → Ω → Fin K) (obs : ℕ → Ω → ℝ) :
    Filtration ℕ mΩ where
  seq t :=
    ((⨆ s ≤ t, MeasurableSpace.comap (tie s) inferInstance) ⊔
     (⨆ s < t, MeasurableSpace.comap (act s) inferInstance) ⊔
     (⨆ s < t, MeasurableSpace.comap (obs s) inferInstance)) ⊓ mΩ
  mono' _ _ hle := inf_le_inf_right mΩ <| sup_le_sup
    (sup_le_sup (iSup₂_mono' fun s hs ↦ ⟨s, hs.trans hle, le_rfl⟩)
      (iSup₂_mono' fun s hs ↦ ⟨s, lt_of_lt_of_le hs hle, le_rfl⟩))
    (iSup₂_mono' fun s hs ↦ ⟨s, lt_of_lt_of_le hs hle, le_rfl⟩)
  le' _ := inf_le_right

theorem histFiltration_le (tie : ℕ → Ω → α) (act : ℕ → Ω → Fin K) (obs : ℕ → Ω → ℝ) (t : ℕ) :
    histFiltration (mΩ := mΩ) tie act obs t ≤ mΩ :=
  inf_le_right

theorem measurable_tie_histFiltration {tie : ℕ → Ω → α}
    (htie : ∀ s, Measurable[mΩ] (tie s)) (act : ℕ → Ω → Fin K) (obs : ℕ → Ω → ℝ)
    {s t : ℕ} (hst : s ≤ t) :
    Measurable[histFiltration (mΩ := mΩ) tie act obs t] (tie s) := by
  refine measurable_iff_comap_le.mpr (le_inf ?_ (measurable_iff_comap_le.mp (htie s)))
  exact le_trans (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ MeasurableSpace.comap (tie s) inferInstance)
    s hst) (le_trans le_sup_left le_sup_left)

theorem measurable_act_histFiltration (tie : ℕ → Ω → α) {act : ℕ → Ω → Fin K}
    (obs : ℕ → Ω → ℝ) {s t : ℕ} (hact : Measurable[mΩ] (act s)) (hst : s < t) :
    Measurable[histFiltration (mΩ := mΩ) tie act obs t] (act s) := by
  refine measurable_iff_comap_le.mpr (le_inf ?_ (measurable_iff_comap_le.mp hact))
  exact le_trans (le_iSup₂ (f := fun s (_ : s < t) ↦ MeasurableSpace.comap (act s) inferInstance)
    s hst) (le_trans le_sup_right le_sup_left)

theorem measurable_obs_histFiltration (tie : ℕ → Ω → α) (act : ℕ → Ω → Fin K)
    {obs : ℕ → Ω → ℝ} {s t : ℕ} (hobs : Measurable[mΩ] (obs s)) (hst : s < t) :
    Measurable[histFiltration (mΩ := mΩ) tie act obs t] (obs s) := by
  refine measurable_iff_comap_le.mpr (le_inf ?_ (measurable_iff_comap_le.mp hobs))
  exact le_trans (le_iSup₂ (f := fun s (_ : s < t) ↦ MeasurableSpace.comap (obs s) inferInstance)
    s hst) le_sup_right

theorem measurable_pullCount_histFiltration (tie : ℕ → Ω → α) {act : ℕ → Ω → Fin K}
    (obs : ℕ → Ω → ℝ) (t : ℕ) (hact : ∀ s < t, Measurable[mΩ] (act s)) (a : Fin K) :
    Measurable[histFiltration (mΩ := mΩ) tie act obs t] (pullCount act a t) := by
  induction t with
  | zero =>
    rw [show pullCount act a 0 = fun _ ↦ 0 from funext (pullCount_zero act a)]
    exact measurable_const
  | succ t ih =>
    have iht : Measurable[histFiltration (mΩ := mΩ) tie act obs (t + 1)] (pullCount act a t) :=
      (ih fun s hs ↦ hact s (hs.trans (Nat.lt_succ_self t))).mono
        ((histFiltration (mΩ := mΩ) tie act obs).mono (Nat.le_succ t)) le_rfl
    have hact_t : Measurable[histFiltration (mΩ := mΩ) tie act obs (t + 1)] (act t) :=
      measurable_act_histFiltration tie obs (hact t (Nat.lt_succ_self t)) (Nat.lt_succ_self t)
    rw [show pullCount act a (t + 1) = fun ω ↦
      if act t ω = a then pullCount act a t ω + 1 else pullCount act a t ω from
      funext (pullCount_succ act a t)]
    refine Measurable.ite ?_ (iht.add measurable_const) iht
    exact (measurableSet_singleton a).preimage hact_t

theorem measurable_pullCount (act : ℕ → Ω → Fin K)
    (t : ℕ) (hact : ∀ s < t, Measurable[mΩ] (act s)) (a : Fin K) :
    Measurable[mΩ] (pullCount act a t) := by
  induction t with
  | zero =>
    rw [show pullCount act a 0 = fun _ ↦ 0 from funext (pullCount_zero act a)]
    exact measurable_const
  | succ t ih =>
    rw [show pullCount act a (t + 1) = fun ω ↦
      if act t ω = a then pullCount act a t ω + 1 else pullCount act a t ω from
      funext (pullCount_succ act a t)]
    exact Measurable.ite
      ((measurableSet_singleton a).preimage (hact t (Nat.lt_succ_self t)))
      ((ih fun s hs ↦ hact s (hs.trans (Nat.lt_succ_self t))).add measurable_const)
      (ih fun s hs ↦ hact s (hs.trans (Nat.lt_succ_self t)))

theorem measurable_obsReward {tape : Fin K → ℕ → Ω → ℝ} {act : ℕ → Ω → Fin K}
    (htape : ∀ b j, Measurable[mΩ] (tape b j)) (t : ℕ)
    (hact : ∀ s ≤ t, Measurable[mΩ] (act s)) :
    Measurable[mΩ] (obsReward tape act t) := by
  classical
  have heq : obsReward tape act t = fun ω ↦ ∑ b : Fin K, ∑ j ∈ Finset.range (t + 1),
      if act t ω = b ∧ pullCount act b t ω = j then tape b j ω else 0 := by
    ext ω
    rw [Finset.sum_eq_single (act t ω)]
    · rw [Finset.sum_eq_single (pullCount act (act t ω) t ω)]
      · simp [obsReward_def]
      · intro j _ hj; simp [hj.symm]
      · intro hj
        exfalso
        exact hj (Finset.mem_range.mpr (Nat.lt_succ_of_le (pullCount_le act _ t ω)))
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hb.symm]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  rw [heq]
  refine Finset.measurable_fun_sum _ fun b _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
  refine Measurable.ite ?_ (htape b j) measurable_const
  exact ((measurableSet_singleton b).preimage (hact t le_rfl)).inter
    ((measurableSet_singleton j).preimage
      (measurable_pullCount act t (fun s hs ↦ hact s hs.le) b))

theorem measurable_empMean_histFiltration (tie : ℕ → Ω → α) {tape : Fin K → ℕ → Ω → ℝ}
    {act : ℕ → Ω → Fin K} (htape : ∀ b j, Measurable[mΩ] (tape b j))
    (t : ℕ) (hact : ∀ s < t, Measurable[mΩ] (act s)) (a : Fin K) :
    Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t]
      (empMean tape act a t) := by
  classical
  have hobs : ∀ s < t, Measurable[mΩ] (obsReward tape act s) := fun s hs ↦
    measurable_obsReward htape s (fun r hr ↦ hact r (lt_of_le_of_lt hr hs))
  have hsum : Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t]
      (fun ω ↦ ∑ s ∈ Finset.range t,
        (if act s ω = a then obsReward tape act s ω else 0)) := by
    refine Finset.measurable_fun_sum _ fun s hs ↦ ?_
    have hst : s < t := Finset.mem_range.mp hs
    exact Measurable.ite
      ((measurableSet_singleton a).preimage
        (measurable_act_histFiltration tie _ (hact s hst) hst))
      (measurable_obs_histFiltration tie act (hobs s hst) hst) measurable_const
  have hpc := measurable_pullCount_histFiltration tie (obsReward tape act) t hact a
  have hcast : Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t]
      (fun ω ↦ (pullCount act a t ω : ℝ)⁻¹) :=
    Measurable.inv (measurable_from_top.comp hpc)
  rw [show empMean tape act a t = fun ω ↦ (pullCount act a t ω : ℝ)⁻¹ *
      ∑ s ∈ Finset.range t, (if act s ω = a then obsReward tape act s ω else 0) from
    funext (empMean_eq_sum_div tape act a t)]
  exact hcast.mul hsum

/-- Sub-σ-algebra of `mΩ` generated by all tie-breakers and all potential reward tape entries
other than `(a, j)` with `j ≥ k`. -/
@[instance_reducible]
def readSigma (tie : ℕ → Ω → α) (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) (k : ℕ) :
    MeasurableSpace Ω :=
  ((⨆ s, MeasurableSpace.comap (tie s) inferInstance) ⊔
   (⨆ p ∈ {p : Fin K × ℕ | p.1 ≠ a ∨ p.2 < k},
     MeasurableSpace.comap (tape p.1 p.2) inferInstance)) ⊓ mΩ

theorem readSigma_le (tie : ℕ → Ω → α) (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) (k : ℕ) :
    readSigma (mΩ := mΩ) tie tape a k ≤ mΩ :=
  inf_le_right

theorem readSigma_mono (tie : ℕ → Ω → α) (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K)
    {j k : ℕ} (hjk : j ≤ k) :
    readSigma (mΩ := mΩ) tie tape a j ≤ readSigma (mΩ := mΩ) tie tape a k := by
  refine inf_le_inf_right mΩ (sup_le_sup le_rfl ?_)
  exact iSup₂_mono' fun p hp ↦ ⟨p, hp.imp id (fun h ↦ lt_of_lt_of_le h hjk), le_rfl⟩

private theorem measurable_tie_readSigma {tie : ℕ → Ω → α}
    (htie : ∀ s, Measurable[mΩ] (tie s)) (tape : Fin K → ℕ → Ω → ℝ) (a : Fin K) (k s : ℕ) :
    Measurable[readSigma (mΩ := mΩ) tie tape a k] (tie s) := by
  refine measurable_iff_comap_le.mpr (le_inf ?_ (measurable_iff_comap_le.mp (htie s)))
  exact le_trans (le_iSup (fun r ↦ MeasurableSpace.comap (tie r) inferInstance) s) le_sup_left

private theorem measurable_tape_readSigma (tie : ℕ → Ω → α) {tape : Fin K → ℕ → Ω → ℝ}
    (htape : ∀ b j, Measurable[mΩ] (tape b j)) (a : Fin K) (k : ℕ) {b : Fin K} {j : ℕ}
    (hbj : b ≠ a ∨ j < k) :
    Measurable[readSigma (mΩ := mΩ) tie tape a k] (tape b j) := by
  refine measurable_iff_comap_le.mpr (le_inf ?_ (measurable_iff_comap_le.mp (htape b j)))
  refine le_trans ?_ le_sup_right
  exact le_iSup₂ (f := fun (q : Fin K × ℕ) (_ : q ∈ {p : Fin K × ℕ | p.1 ≠ a ∨ p.2 < k}) ↦
    MeasurableSpace.comap (tape q.1 q.2) inferInstance) (b, j) hbj

/-- Pull-out σ-algebra `{ B | MeasurableSet[m'] (B ∩ E) }` whenever `MeasurableSet[m'] E`. -/
@[instance_reducible]
private def restrictSigma {m' : MeasurableSpace Ω} {E : Set Ω} (hE : MeasurableSet[m'] E) :
    MeasurableSpace Ω where
  MeasurableSet' B := MeasurableSet[m'] (B ∩ E)
  measurableSet_empty := by simp
  measurableSet_compl s hs := by
    have hEq : sᶜ ∩ E = E \ (s ∩ E) := by ext ω; simp [and_comm]
    rw [hEq]
    exact hE.diff hs
  measurableSet_iUnion f hf := by
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion hf

/-- On the event `{pullCount act a t = k}`, every `histFiltration t`-measurable event lies in
`readSigma tie tape a k`. -/
theorem measurableSet_inter_pullCount_eq_readSigma
    {tie : ℕ → Ω → α} {tape : Fin K → ℕ → Ω → ℝ} {act : ℕ → Ω → Fin K}
    (htie : ∀ s, Measurable[mΩ] (tie s)) (htape : ∀ b j, Measurable[mΩ] (tape b j))
    (hcausal : ∀ t, Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] (act t))
    (a : Fin K) :
    ∀ t k : ℕ,
      MeasurableSet[readSigma (mΩ := mΩ) tie tape a k] {ω | pullCount act a t ω = k} ∧
      ∀ B, MeasurableSet[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] B →
        MeasurableSet[readSigma (mΩ := mΩ) tie tape a k]
          (B ∩ {ω | pullCount act a t ω = k}) := by
  have hact_top : ∀ s, Measurable[mΩ] (act s) := fun s ↦
    (hcausal s).mono (histFiltration_le _ _ _ s) le_rfl
  have hobs_top : ∀ s, Measurable[mΩ] (obsReward tape act s) :=
    fun s ↦ measurable_obsReward htape s (fun r _ ↦ hact_top r)
  intro t
  induction t with
  | zero =>
    intro k
    by_cases hk : k = 0
    · subst hk
      have hU : {ω | pullCount act a 0 ω = 0} = Set.univ := by ext; simp
      refine ⟨by rw [hU]; exact MeasurableSet.univ, fun B hB ↦ ?_⟩
      rw [hU, Set.inter_univ]
      have hle : histFiltration (mΩ := mΩ) tie act (obsReward tape act) 0 ≤
          readSigma (mΩ := mΩ) tie tape a 0 := by
        refine inf_le_inf_right mΩ (sup_le (sup_le ?_ ?_) ?_)
        · exact iSup₂_le fun s _ ↦ le_trans
            (le_iSup (fun r ↦ MeasurableSpace.comap (tie r) inferInstance) s) le_sup_left
        · exact iSup₂_le fun s hs ↦ absurd hs (Nat.not_lt_zero s)
        · exact iSup₂_le fun s hs ↦ absurd hs (Nat.not_lt_zero s)
      exact hle _ hB
    · have hE : {ω | pullCount act a 0 ω = k} = ∅ := by ext; simp [hk, eq_comm]
      rw [hE]
      exact ⟨@MeasurableSet.empty _ (readSigma (mΩ := mΩ) tie tape a k), fun _ _ ↦ by
        rw [Set.inter_empty]
        exact @MeasurableSet.empty _ (readSigma (mΩ := mΩ) tie tape a k)⟩
  | succ t ih =>
    have hE_succ : ∀ k, MeasurableSet[readSigma (mΩ := mΩ) tie tape a k]
        {ω | pullCount act a (t + 1) ω = k} := by
      intro k
      have hact_eq : MeasurableSet[readSigma (mΩ := mΩ) tie tape a k]
          ({ω | act t ω = a} ∩ {ω | pullCount act a t ω = k - 1}) :=
        readSigma_mono tie tape a (Nat.sub_le k 1) _ <|
          (ih (k - 1)).2 _ ((measurableSet_singleton a).preimage (hcausal t))
      have hact_ne : MeasurableSet[readSigma (mΩ := mΩ) tie tape a k]
          ({ω | act t ω ≠ a} ∩ {ω | pullCount act a t ω = k}) :=
        (ih k).2 _ ((measurableSet_singleton a).compl.preimage (hcausal t))
      by_cases hk : k = 0
      · subst hk
        have heq : {ω | pullCount act a (t + 1) ω = 0} =
            {ω | act t ω ≠ a} ∩ {ω | pullCount act a t ω = 0} := by
          ext ω; simp [pullCount_succ]; split_ifs <;> simp_all
        rw [heq]; exact hact_ne
      · have heq : {ω | pullCount act a (t + 1) ω = k} =
            ({ω | act t ω = a} ∩ {ω | pullCount act a t ω = k - 1}) ∪
            ({ω | act t ω ≠ a} ∩ {ω | pullCount act a t ω = k}) := by
          ext ω; simp [pullCount_succ]; split_ifs with h <;> simp_all; omega
        rw [heq]; exact hact_eq.union hact_ne
    have hsplit : ∀ k C,
        MeasurableSet[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] C →
        MeasurableSet[readSigma (mΩ := mΩ) tie tape a k]
          (C ∩ {ω | pullCount act a (t + 1) ω = k}) := by
      intro k C hC
      by_cases hk : k = 0
      · subst hk
        have heq : C ∩ {ω | pullCount act a (t + 1) ω = 0} =
            (C ∩ {ω | act t ω ≠ a}) ∩ {ω | pullCount act a t ω = 0} := by
          ext ω; simp [pullCount_succ]; split_ifs <;> simp_all
        rw [heq]
        exact (ih 0).2 _ (hC.inter ((measurableSet_singleton a).compl.preimage (hcausal t)))
      · have heq : C ∩ {ω | pullCount act a (t + 1) ω = k} =
            ((C ∩ {ω | act t ω = a}) ∩ {ω | pullCount act a t ω = k - 1}) ∪
            ((C ∩ {ω | act t ω ≠ a}) ∩ {ω | pullCount act a t ω = k}) := by
          ext ω; simp [pullCount_succ]; split_ifs <;> simp_all; omega
        rw [heq]
        have h1 := (ih (k - 1)).2 _ (hC.inter ((measurableSet_singleton a).preimage (hcausal t)))
        exact (readSigma_mono tie tape a (Nat.sub_le k 1) _ h1).union
          ((ih k).2 _ (hC.inter ((measurableSet_singleton a).compl.preimage (hcausal t))))
    intro k
    refine ⟨hE_succ k, fun B hB ↦ ?_⟩
    have hle_rs : histFiltration (mΩ := mΩ) tie act (obsReward tape act) (t + 1) ≤
        restrictSigma (hE_succ k) := by
      refine le_trans inf_le_left (sup_le (sup_le ?_ ?_) ?_)
      · refine iSup₂_le fun s _ ↦ ?_
        rintro B ⟨S, hS, rfl⟩
        exact ((measurable_tie_readSigma htie tape a k s) hS).inter (hE_succ k)
      · refine iSup₂_le fun s hs ↦ ?_
        rintro B ⟨S, hS, rfl⟩
        have hsle : s ≤ t := Nat.lt_succ_iff.mp hs
        have hact_s := ((hcausal s).mono ((histFiltration tie act (obsReward tape act)).mono hsle)
          le_rfl) hS
        exact hsplit k _ hact_s
      · refine iSup₂_le fun s hs ↦ ?_
        rintro B ⟨S, hS, rfl⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | hst
        · have hobs_s : MeasurableSet[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t]
              (obsReward tape act s ⁻¹' S) :=
            measurable_obs_histFiltration tie act (hobs_top s) hlt hS
          exact hsplit k _ hobs_s
        · rw [hst]
          have heq : (obsReward tape act t ⁻¹' S) ∩ {ω | pullCount act a (t + 1) ω = k} =
              (⋃ b : Fin K, ⋃ j ∈ Finset.range (t + 1),
                if b = a then
                  (if k = 0 then ∅ else
                    if j = k - 1 then
                      ({ω | act t ω = a} ∩ {ω | pullCount act a t ω = k - 1}) ∩
                        (tape a (k - 1) ⁻¹' S)
                    else ∅)
                else
                  (({ω | act t ω = b} ∩ {ω | pullCount act b t ω = j}) ∩
                    {ω | pullCount act a t ω = k}) ∩ (tape b j ⁻¹' S)) := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
              Finset.mem_range]
            constructor
            · rintro ⟨hSω, hkω⟩
              refine ⟨act t ω, pullCount act (act t ω) t ω,
                Nat.lt_succ_of_le (pullCount_le act _ t ω), ?_⟩
              split_ifs with hba hk0 hjk
              · subst hk0
                simp only [pullCount_succ, hba, ↓reduceIte] at hkω
                omega
              · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
                have hprev : pullCount act a t ω = k - 1 := by
                  simp only [pullCount_succ, hba, ↓reduceIte] at hkω
                  omega
                refine ⟨⟨hba, hprev⟩, ?_⟩
                simpa only [obsReward_def, hba, hprev] using hSω
              · exfalso
                apply hjk
                simp only [pullCount_succ, hba, ↓reduceIte] at hkω
                rw [hba]
                omega
              · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
                have hprev : pullCount act a t ω = k := by
                  simpa only [pullCount_succ, hba, ↓reduceIte] using hkω
                exact ⟨⟨⟨trivial, trivial⟩, hprev⟩, by simpa only [obsReward_def] using hSω⟩
            · rintro ⟨b, j, _, hω⟩
              split_ifs at hω with hba hk0 hjk
              · simp at hω
              · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq] at hω
                rcases hω with ⟨⟨hact, hpc⟩, hSω⟩
                refine ⟨?_, ?_⟩
                · simpa only [obsReward_def, hact, hpc] using hSω
                · simp only [pullCount_succ, hact, ↓reduceIte, hpc]
                  omega
              · simp at hω
              · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq] at hω
                rcases hω with ⟨⟨⟨hact, hpc⟩, hpca⟩, hSω⟩
                refine ⟨?_, ?_⟩
                · simpa only [obsReward_def, hact, hpc] using hSω
                · have hne : act t ω ≠ a := hact ▸ hba
                  simp only [pullCount_succ, hne, ↓reduceIte, hpca]
          change MeasurableSet[readSigma (mΩ := mΩ) tie tape a k]
            ((obsReward tape act t ⁻¹' S) ∩ {ω | pullCount act a (t + 1) ω = k})
          rw [heq]
          refine MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun j ↦
            MeasurableSet.iUnion fun _ ↦ ?_
          split_ifs with hba hk0 hjk
          · exact @MeasurableSet.empty _ (readSigma (mΩ := mΩ) tie tape a k)
          · have h1 := readSigma_mono tie tape a (Nat.sub_le k 1) _ <|
              (ih (k - 1)).2 _ ((measurableSet_singleton a).preimage (hcausal t))
            have hlt : k - 1 < k := Nat.pred_lt hk0
            exact h1.inter (measurable_tape_readSigma tie htape a k (Or.inr hlt) hS)
          · exact @MeasurableSet.empty _ (readSigma (mΩ := mΩ) tie tape a k)
          · have hC : MeasurableSet[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t]
                ({ω | act t ω = b} ∩ {ω | pullCount act b t ω = j}) :=
              ((measurableSet_singleton b).preimage (hcausal t)).inter
                ((measurableSet_singleton j).preimage
                  (measurable_pullCount_histFiltration tie _ t (fun r _ ↦ hact_top r) b))
            exact ((ih k).2 _ hC).inter (measurable_tape_readSigma tie htape a k (Or.inl hba) hS)
    exact hle_rs B hB

private theorem indep_sup_of_indep_right {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {m1 m2 m3 : MeasurableSpace Ω}
    (hm1 : m1 ≤ mΩ) (hm2 : m2 ≤ mΩ) (hm3 : m3 ≤ mΩ)
    (h123 : @Indep Ω m1 (m2 ⊔ m3) mΩ P) (h23 : @Indep Ω m2 m3 mΩ P) :
    @Indep Ω (m1 ⊔ m2) m3 mΩ P := by
  let p12 : Set (Set Ω) :=
    {s | ∃ a b, MeasurableSet[m1] a ∧ MeasurableSet[m2] b ∧ s = a ∩ b}
  let p3 : Set (Set Ω) := {s | MeasurableSet[m3] s}
  have hp12_pi : IsPiSystem p12 := by
    rintro _ ⟨a1, b1, ha1, hb1, rfl⟩ _ ⟨a2, b2, ha2, hb2, rfl⟩ _
    refine ⟨a1 ∩ a2, b1 ∩ b2, ha1.inter ha2, hb1.inter hb2, ?_⟩
    ext ω; simp only [Set.mem_inter_iff]; tauto
  have hp3_pi : IsPiSystem p3 := fun _ hs _ ht _ ↦ hs.inter ht
  have hm12 : m1 ⊔ m2 ≤ mΩ := @sup_le _ _ m1 m2 mΩ hm1 hm2
  have hgen12 : m1 ⊔ m2 = MeasurableSpace.generateFrom p12 := by
    refine le_antisymm (@sup_le _ _ m1 m2 (MeasurableSpace.generateFrom p12) ?_ ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · intro s hs
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨s, Set.univ, hs, @MeasurableSet.univ _ m2, by simp⟩
    · intro s hs
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, s, @MeasurableSet.univ _ m1, hs, by simp⟩
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      exact ((@le_sup_left _ _ m1 m2) _ ha).inter ((@le_sup_right _ _ m1 m2) _ hb)
  have hgen3 : m3 = MeasurableSpace.generateFrom p3 :=
    (@MeasurableSpace.generateFrom_measurableSet Ω m3).symm
  refine @IndepSets.indep Ω (m1 ⊔ m2) m3 mΩ P _ p12 p3 hm12 hm3 hp12_pi hp3_pi hgen12 hgen3 ?_
  rw [@IndepSets_iff Ω mΩ]
  rintro _ c ⟨a, b, ha, hb, rfl⟩ hc
  have hc' : MeasurableSet[m3] c := hc
  have hb23 : MeasurableSet[m2 ⊔ m3] b := (@le_sup_left _ _ m2 m3) _ hb
  have hc23 : MeasurableSet[m2 ⊔ m3] c := (@le_sup_right _ _ m2 m3) _ hc'
  have h1 := (@Indep_iff Ω m1 (m2 ⊔ m3) mΩ P).mp h123 a (b ∩ c) ha (hb23.inter hc23)
  have h2 := (@Indep_iff Ω m1 (m2 ⊔ m3) mΩ P).mp h123 a b ha hb23
  have h3 := (@Indep_iff Ω m2 m3 mΩ P).mp h23 b c hb hc'
  rw [Set.inter_assoc, h1, h3, h2, mul_assoc]

/-- The unread tape entry `tape a k` is independent of `readSigma tie tape a k`. -/
theorem indep_readSigma_tape {P : @Measure Ω mΩ} [hP : IsProbabilityMeasure P]
    {tie : ℕ → Ω → α} {tape : Fin K → ℕ → Ω → ℝ}
    (htie : ∀ s, Measurable[mΩ] (tie s)) (htape : ∀ b j, Measurable[mΩ] (tape b j))
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (a : Fin K) (k : ℕ) :
    Indep (readSigma (mΩ := mΩ) tie tape a k)
      (MeasurableSpace.comap (tape a k) inferInstance) P := by
  let mTie := ⨆ s, MeasurableSpace.comap (tie s) inferInstance
  let S : Set (Fin K × ℕ) := {p | p.1 ≠ a ∨ p.2 < k}
  let mTapeOther := ⨆ p ∈ S, MeasurableSpace.comap (tape p.1 p.2) inferInstance
  let mTapeAK := MeasurableSpace.comap (tape a k) inferInstance
  have hmTie : mTie ≤ mΩ := iSup_le fun s ↦ measurable_iff_comap_le.mp (htie s)
  have hmOther : mTapeOther ≤ mΩ := iSup₂_le fun p _ ↦ measurable_iff_comap_le.mp (htape p.1 p.2)
  have hmAK : mTapeAK ≤ mΩ := measurable_iff_comap_le.mp (htape a k)
  have hindep_other : @Indep Ω mTapeOther mTapeAK mΩ P := by
    have hdisj : Disjoint S {(a, k)} := by
      rw [Set.disjoint_singleton_right]
      rintro (h | h)
      · exact h rfl
      · exact lt_irrefl _ h
    have hi := indep_iSup_of_disjoint
      (fun p : Fin K × ℕ ↦ measurable_iff_comap_le.mp (htape p.1 p.2)) htape_indep hdisj
    refine indep_of_indep_of_le_right hi ?_
    exact le_iSup₂ (f := fun q (_ : q ∈ ({(a, k)} : Set (Fin K × ℕ))) ↦
      MeasurableSpace.comap (tape q.1 q.2) inferInstance) (a, k) rfl
  have hle_all : mTapeOther ⊔ mTapeAK ≤
      ⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance :=
    @sup_le _ _ mTapeOther mTapeAK _
      (iSup₂_le fun p _ ↦ le_iSup (fun q : Fin K × ℕ ↦
        MeasurableSpace.comap (tape q.1 q.2) inferInstance) p)
      (le_iSup (fun q : Fin K × ℕ ↦ MeasurableSpace.comap (tape q.1 q.2) inferInstance) (a, k))
  have h123 : @Indep Ω mTie (mTapeOther ⊔ mTapeAK) mΩ P :=
    indep_of_indep_of_le_right htie_indep hle_all
  exact indep_of_indep_of_le_left
    (@indep_sup_of_indep_right Ω mΩ P hP mTie mTapeOther mTapeAK
      hmTie hmOther hmAK h123 hindep_other) inf_le_left

/-- Integration factorization on `B ∩ {act t = a} ∩ {pullCount act a t = k}` for any
`histFiltration t`-measurable set `B` and measurable integrable function of `tape a k`. -/
theorem setIntegral_comp_tape_of_mem_histFiltration
    {P : Measure Ω} [IsProbabilityMeasure P]
    {tie : ℕ → Ω → α} {tape : Fin K → ℕ → Ω → ℝ} {act : ℕ → Ω → Fin K}
    (htie : ∀ s, Measurable[mΩ] (tie s)) (htape : ∀ b j, Measurable[mΩ] (tape b j))
    (hcausal : ∀ t, Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] (act t))
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    {t : ℕ} {B : Set Ω}
    (hB : MeasurableSet[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t] B)
    (a : Fin K) (k : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f (tape a k ω)) P) :
    ∫ ω in B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}, f (tape a k ω) ∂P =
      P.real (B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}) * ∫ ω, f (tape a k ω) ∂P := by
  classical
  let E := B ∩ {ω | act t ω = a} ∩ {ω | pullCount act a t ω = k}
  have hE_rs : MeasurableSet[readSigma (mΩ := mΩ) tie tape a k] E :=
    (measurableSet_inter_pullCount_eq_readSigma htie htape hcausal a t k).2
      (B ∩ {ω | act t ω = a}) (hB.inter ((measurableSet_singleton a).preimage (hcausal t)))
  have hE_m : MeasurableSet[mΩ] E := readSigma_le tie tape a k _ hE_rs
  have hind : IndepFun (E.indicator (fun _ ↦ (1 : ℝ))) (fun ω ↦ f (tape a k ω)) P := by
    have hind_s := indep_readSigma_tape htie htape htape_indep htie_indep a k
    refine indep_of_indep_of_le hind_s ?_ ?_
    · exact measurable_iff_comap_le.mp (measurable_const.indicator hE_rs)
    · exact measurable_iff_comap_le.mp (hf.comp (measurable_iff_comap_le.mpr le_rfl))
  have h1int : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hE_m
  have hmul := hind.integral_mul_eq_mul_integral
    h1int.aestronglyMeasurable hf_int.aestronglyMeasurable
  simp only [Pi.mul_apply] at hmul
  have hLHS : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω * f (tape a k ω) ∂P =
      ∫ ω in E, f (tape a k ω) ∂P := by
    rw [← integral_indicator hE_m]
    congr 1; ext ω; by_cases hω : ω ∈ E <;> simp [hω]
  have hRHS1 : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real E := by
    simp [integral_indicator_const, hE_m]
  rw [← hLHS, hmul, hRHS1]

/-- The entire unread suffix `(tape a (k + i))_{i : ℕ}` on arm `a` is independent of
`readSigma tie tape a k`. -/
theorem indep_readSigma_futureTape {P : @Measure Ω mΩ} [hP : IsProbabilityMeasure P]
    {tie : ℕ → Ω → α} {tape : Fin K → ℕ → Ω → ℝ}
    (htie : ∀ s, Measurable[mΩ] (tie s)) (htape : ∀ b j, Measurable[mΩ] (tape b j))
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (a : Fin K) (k : ℕ) :
    Indep (readSigma (mΩ := mΩ) tie tape a k)
      (⨆ i : ℕ, MeasurableSpace.comap (tape a (k + i)) inferInstance) P := by
  let mTie := ⨆ s, MeasurableSpace.comap (tie s) inferInstance
  let S : Set (Fin K × ℕ) := {p | p.1 ≠ a ∨ p.2 < k}
  let Tset : Set (Fin K × ℕ) := {p | p.1 = a ∧ k ≤ p.2}
  let mTapeOther := ⨆ p ∈ S, MeasurableSpace.comap (tape p.1 p.2) inferInstance
  let mTapeFut := ⨆ i : ℕ, MeasurableSpace.comap (tape a (k + i)) inferInstance
  have hmTie : mTie ≤ mΩ := iSup_le fun s ↦ measurable_iff_comap_le.mp (htie s)
  have hmOther : mTapeOther ≤ mΩ := iSup₂_le fun p _ ↦ measurable_iff_comap_le.mp (htape p.1 p.2)
  have hmFut : mTapeFut ≤ mΩ := iSup_le fun i ↦ measurable_iff_comap_le.mp (htape a (k + i))
  have hindep_other : @Indep Ω mTapeOther mTapeFut mΩ P := by
    have hdisj : Disjoint S Tset := by
      rw [Set.disjoint_left]
      rintro ⟨b, j⟩ hS ⟨rfl, hkj⟩
      rcases hS with hne | hlt
      · exact hne rfl
      · exact not_le_of_gt hlt hkj
    have hi := indep_iSup_of_disjoint
      (fun p : Fin K × ℕ ↦ measurable_iff_comap_le.mp (htape p.1 p.2)) htape_indep hdisj
    refine indep_of_indep_of_le_right hi (iSup_le fun i ↦ ?_)
    exact le_iSup₂ (f := fun q (_ : q ∈ Tset) ↦
      MeasurableSpace.comap (tape q.1 q.2) inferInstance) (a, k + i) ⟨rfl, Nat.le_add_right k i⟩
  have hle_all : mTapeOther ⊔ mTapeFut ≤
      ⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance :=
    @sup_le _ _ mTapeOther mTapeFut _
      (iSup₂_le fun p _ ↦ le_iSup (fun q : Fin K × ℕ ↦
        MeasurableSpace.comap (tape q.1 q.2) inferInstance) p)
      (iSup_le fun i ↦ le_iSup (fun q : Fin K × ℕ ↦
        MeasurableSpace.comap (tape q.1 q.2) inferInstance) (a, k + i))
  have h123 : @Indep Ω mTie (mTapeOther ⊔ mTapeFut) mΩ P :=
    indep_of_indep_of_le_right htie_indep hle_all
  exact indep_of_indep_of_le_left
    (@indep_sup_of_indep_right Ω mΩ P hP mTie mTapeOther mTapeFut
      hmTie hmOther hmFut h123 hindep_other) inf_le_left

end HistoryFiltration

end Papers.arxiv_2511_18750

