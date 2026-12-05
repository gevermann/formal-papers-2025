module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Imre Péter Tóth,
"Lonely passenger problem: the more buses there are, the more lonely passengers there will be",
arXiv:2501.05758 (v1), https://arxiv.org/abs/2501.05758v1.
Original paper copyright (c) 2025 Imre Péter Tóth, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2501_05758.Model

import PaperLib.Combinatorics.Enumerative.Twelvefold
import TauCeti.Probability.UniformSampling

/-!
# Conditional Trajectory Laws, First-Passenger-Lonely Functional, and Lonely-Count Coupling

This module formalizes the two-stage conditional construction of passenger configurations under
`noEmptyProb l n` ($\mathbb{P}^{\mathrm{NE}}_{l,n}$) given `tildeNPath l n`
($\tilde{N}^{(l,n)}_\bullet$) in Imre Péter Tóth's lonely passenger paper (`arXiv:2501.05758v1`):
uniform empty/nonempty step choices, the conditional product formula and pure-birth monotonicity of
`firstLonelyFactor`, the conditional Markov law `condLonelyLaw n u` and monotone-difference
coupling `condLonelyCoupling n v u` for `tildeLPath l n`, and the Stirling ratio formula
`S(n - 1, k - 1) / S(n, k)` for `firstPassengerLonelyEvent k n`.

## Main declarations

- `Papers.arxiv_2501_05758.tildeNPath`, `Papers.arxiv_2501_05758.tildeLPath`,
  `Papers.arxiv_2501_05758.IsBusBirthTrajectory`,
  `Papers.arxiv_2501_05758.busCompletionCount`,
  `Papers.arxiv_2501_05758.noEmptyProb_cond_step_of_succ_eq_add_one`,
  `Papers.arxiv_2501_05758.noEmptyProb_cond_step_of_succ_eq`.
- `Papers.arxiv_2501_05758.firstPassengerLonelyEvent`, `Papers.arxiv_2501_05758.stayTimes`,
  `Papers.arxiv_2501_05758.firstLonelyFactor`,
  `Papers.arxiv_2501_05758.noEmptyProb_cond_tildeNPath_firstPassengerLonely`,
  `Papers.arxiv_2501_05758.noEmptyProb_real_firstPassengerLonely_eq_integral`,
  `Papers.arxiv_2501_05758.firstLonelyFactor_mono`.
- `Papers.arxiv_2501_05758.condLonelyStep`, `Papers.arxiv_2501_05758.condLonelyLaw`,
  `Papers.arxiv_2501_05758.noEmptyProb_cond_map_tildeLPath`,
  `Papers.arxiv_2501_05758.noEmptyProb_map_tildeLPath_eq_bind`,
  `Papers.arxiv_2501_05758.condLonelyCoupling`,
  `Papers.arxiv_2501_05758.isCoupling_condLonelyCoupling`,
  `Papers.arxiv_2501_05758.ae_le_condLonelyCoupling`,
  `Papers.arxiv_2501_05758.exists_condLonelyCoupling`.
- `Papers.arxiv_2501_05758.noEmptyProb_real_firstPassengerLonely_eq_stirlingSecond_div`.

## Source correspondence

Source file: `main.tex` (`arXiv:2501.05758v1`):
- `\label{lem:first_passenger_lonely}`,
  `\label{eq:first_pasenger_lonely_total_prob}` (`§4`, lines 551–590): `firstPassengerLonelyEvent`,
  `stayTimes`, `firstLonelyFactor`, `noEmptyProb_cond_tildeNPath_firstPassengerLonely`,
  `noEmptyProb_real_firstPassengerLonely_eq_integral`, `firstLonelyFactor_mono`.
- `\label{prop:L_l_n_dominance}` (`§4`, lines 643–673): `condLonelyLaw`,
  `noEmptyProb_cond_map_tildeLPath`, `noEmptyProb_map_tildeLPath_eq_bind`, `condLonelyCoupling`,
  `isCoupling_condLonelyCoupling`, `ae_le_condLonelyCoupling`, `exists_condLonelyCoupling`.
- `\label{sec:Stirling}` (`Appendix A.2`, line 744):
  `noEmptyProb_real_firstPassengerLonely_eq_stirlingSecond_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_05758

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

/-! ### Full trajectories, birth-trajectory predicate, and completion-count uniformity -/

/-- The full nonempty-bus trajectory $\tilde{N}^{(l,n)}_\bullet$ (`m ↦ tildeN l n m ω`). -/
def tildeNPath (l n : ℕ) (ω : BusConfig l n) : Fin (n + 1) → ℕ := fun m ↦ tildeN l n m ω
theorem tildeNPath_def (l n : ℕ) : tildeNPath l n = fun ω m ↦ tildeN l n m ω := rfl
@[simp, grind =] theorem tildeNPath_apply (l n : ℕ) (ω : BusConfig l n) (m : Fin (n + 1)) :
    tildeNPath l n ω m = tildeN l n m ω := rfl
/-- The trajectory observable `tildeNPath l n` is measurable. -/
@[fun_prop] theorem measurable_tildeNPath (l n : ℕ) : Measurable (tildeNPath l n) :=
  measurable_pi_iff.mpr fun m ↦ measurable_tildeN l n m
theorem tildeNPath_zero (l n : ℕ) (ω : BusConfig l n) : tildeNPath l n ω 0 = 0 := by simp
/-- When `1 ≤ n`, every configuration has `tildeNPath l n ω ⟨1, _⟩ = 1`. -/
theorem tildeNPath_one {l n : ℕ} (hn : 1 ≤ n) (ω : BusConfig l n) :
    tildeNPath l n ω ⟨1, by omega⟩ = 1 := nonemptyBusCount_one hn ω

/-- The full lonely-passenger trajectory $\tilde{L}^{(l,n)}_\bullet$ (`m ↦ tildeL l n m ω`). -/
def tildeLPath (l n : ℕ) (ω : BusConfig l n) : Fin (n + 1) → ℕ := fun m ↦ tildeL l n m ω
theorem tildeLPath_def (l n : ℕ) : tildeLPath l n = fun ω m ↦ tildeL l n m ω := rfl
@[simp, grind =] theorem tildeLPath_apply (l n : ℕ) (ω : BusConfig l n) (m : Fin (n + 1)) :
    tildeLPath l n ω m = tildeL l n m ω := rfl
/-- The trajectory observable `tildeLPath l n` is measurable. -/
@[fun_prop] theorem measurable_tildeLPath (l n : ℕ) : Measurable (tildeLPath l n) :=
  measurable_pi_iff.mpr fun m ↦ measurable_tildeL l n m
theorem tildeLPath_zero (l n : ℕ) (ω : BusConfig l n) : tildeLPath l n ω 0 = 0 := by simp

/-- Predicate characterizing valid nonempty-bus pure-birth trajectories on `Fin (n + 1)`. -/
def IsBusBirthTrajectory (n : ℕ) (u : Fin (n + 1) → ℕ) : Prop :=
  u 0 = 0 ∧ (∀ m : Fin n, u m.castSucc ≤ u m.succ ∧ u m.succ ≤ u m.castSucc + 1) ∧
    ∀ m : Fin n, 0 < m.1 → 1 ≤ u m.castSucc
theorem isBusBirthTrajectory_def (n : ℕ) (u : Fin (n + 1) → ℕ) :
    IsBusBirthTrajectory n u = (u 0 = 0 ∧
      (∀ m : Fin n, u m.castSucc ≤ u m.succ ∧ u m.succ ≤ u m.castSucc + 1) ∧
      ∀ m : Fin n, 0 < m.1 → 1 ≤ u m.castSucc) := rfl
@[simp, grind =] theorem isBusBirthTrajectory_iff {n : ℕ} {u : Fin (n + 1) → ℕ} :
    IsBusBirthTrajectory n u ↔ u 0 = 0 ∧
      (∀ m : Fin n, u m.castSucc ≤ u m.succ ∧ u m.succ ≤ u m.castSucc + 1) ∧
      ∀ m : Fin n, 0 < m.1 → 1 ≤ u m.castSucc := Iff.rfl
/-- Every configuration `ω` induces a trajectory satisfying `IsBusBirthTrajectory`. -/
theorem isBusBirthTrajectory_tildeNPath (l n : ℕ) (ω : BusConfig l n) :
    IsBusBirthTrajectory n (tildeNPath l n ω) :=
  ⟨by simp, fun m ↦ nonemptyBusCount_le_step m.2 ω,
    fun m hm ↦ nonemptyBusCount_pos hm (lt_of_lt_of_le hm m.2.le) ω⟩
private theorem exists_mem_noEmptyEvent_of_ne_zero {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) :
    ∃ ω ∈ noEmptyEvent l n, tildeNPath l n ω = u := by
  by_contra hno; push Not at hno; apply hu
  rw [noEmptyProb_def, ← uniformOn_inter_self (Set.toFinite _),
    show noEmptyEvent l n ∩ tildeNPath l n ⁻¹' {u} = ∅ by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]; exact hno ω, measure_empty]
private theorem tildeNPath_preimage_subset {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) :
    tildeNPath l n ⁻¹' {u} ⊆ noEmptyEvent l n := by
  obtain ⟨ω₀, hω₀, rfl⟩ := exists_mem_noEmptyEvent_of_ne_zero hu
  intro ω hω; have hlast := congrFun (Set.mem_singleton_iff.mp hω) (Fin.last n)
  simp only [tildeNPath_apply, tildeN_apply, Fin.val_last] at hlast
  rw [mem_noEmptyEvent, hlast]; exact mem_noEmptyEvent.mp hω₀

/-- Any trajectory `u` with positive `noEmptyProb l n`-mass is a birth trajectory ending at `l`. -/
theorem isBusBirthTrajectory_of_noEmptyProb_ne_zero {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) :
    IsBusBirthTrajectory n u ∧ u (Fin.last n) = l := by
  obtain ⟨ω₀, hω₀, rfl⟩ := exists_mem_noEmptyEvent_of_ne_zero hu
  exact ⟨isBusBirthTrajectory_tildeNPath l n ω₀, mem_noEmptyEvent.mp hω₀⟩
private theorem ennreal_inv_div_mul_div {a b c : ℝ≥0∞}
    (hb0 : b ≠ 0) (hbT : b ≠ ⊤) (hc0 : c ≠ 0) (hcT : c ≠ ⊤) : (b / c)⁻¹ * (a / c) = a / b := by
  rw [show a / c = b / c * (a / b) by
      simp only [div_eq_mul_inv]; rw [mul_comm b c⁻¹, mul_assoc, mul_comm a b⁻¹, ← mul_assoc b b⁻¹,
        ENNReal.mul_inv_cancel hb0 hbT, one_mul, mul_comm],
    ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.div_ne_zero.mpr ⟨hb0, hcT⟩)
      (ENNReal.div_ne_top hbT hc0), one_mul]

/-- Conditioning `noEmptyProb l n` on `{tildeNPath l n = u}` yields `uniformOn` that fiber. -/
theorem noEmptyProb_cond_tildeNPath_eq_uniformOn {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) :
    (noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}] = uniformOn (tildeNPath l n ⁻¹' {u}) := by
  classical
  have hsub := tildeNPath_preimage_subset hu
  obtain ⟨ω₀, hω₀E, hω₀u⟩ := exists_mem_noEmptyEvent_of_ne_zero hu; ext A _
  let sE : Finset (BusConfig l n) := Finset.univ.filter (· ∈ noEmptyEvent l n)
  let sU : Finset (BusConfig l n) := Finset.univ.filter fun ω ↦ tildeNPath l n ω = u
  let sA : Finset (BusConfig l n) := Finset.univ.filter (· ∈ A)
  have hsUE : sE ∩ sU = sU := Finset.inter_eq_right.mpr fun ω hω ↦ by
    simp only [sE, sU, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact hsub hω
  have hE_ne : (#sE : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_ne_zero.mpr ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₀E⟩⟩)
  have hU_ne : (#sU : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_ne_zero.mpr ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₀u⟩⟩)
  rw [noEmptyProb_def, cond_apply MeasurableSet.of_discrete,
    show noEmptyEvent l n = (sE : Set (BusConfig l n)) by ext ω; simp [sE],
    show tildeNPath l n ⁻¹' {u} = (sU : Set (BusConfig l n)) by ext ω; simp [sU],
    show A = (sA : Set (BusConfig l n)) by ext ω; simp [sA], ← Finset.coe_inter,
    uniformOn_apply_finset, uniformOn_apply_finset, uniformOn_apply_finset, hsUE,
    ← Finset.inter_assoc, hsUE,
    ennreal_inv_div_mul_div hU_ne (ENNReal.natCast_ne_top _) hE_ne (ENNReal.natCast_ne_top _)]

/-- For a reachable trajectory `u`, `(noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}]` is a probability
measure. -/
theorem isProbabilityMeasure_noEmptyProb_cond_tildeNPath {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) :
    IsProbabilityMeasure ((noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}]) := by
  obtain ⟨ω₀, _, hω₀u⟩ := exists_mem_noEmptyEvent_of_ne_zero hu
  rw [noEmptyProb_cond_tildeNPath_eq_uniformOn hu]
  exact isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨ω₀, hω₀u⟩

/-- Consistency of a length-`k` prefix `pref : Fin k → Fin l` (`k ≤ n`) with `u` on `0, …, k`. -/
def IsConsistentBusPrefix (l n : ℕ) (u : Fin (n + 1) → ℕ) {k : ℕ} (hk : k ≤ n)
    (pref : Fin k → Fin l) : Prop :=
  ∀ j : Fin (k + 1), nonemptyBusCount l k j.1 pref = u (Fin.castLE (Nat.add_le_add_right hk 1) j)
theorem isConsistentBusPrefix_def (l n : ℕ) (u : Fin (n + 1) → ℕ) {k : ℕ} (hk : k ≤ n)
    (pref : Fin k → Fin l) : IsConsistentBusPrefix l n u hk pref = ∀ j : Fin (k + 1),
      nonemptyBusCount l k j.1 pref = u (Fin.castLE (Nat.add_le_add_right hk 1) j) := rfl
@[simp, grind =] theorem isConsistentBusPrefix_iff {l n : ℕ} {u : Fin (n + 1) → ℕ} {k : ℕ}
    {hk : k ≤ n} {pref : Fin k → Fin l} : IsConsistentBusPrefix l n u hk pref ↔ ∀ j : Fin (k + 1),
      nonemptyBusCount l k j.1 pref = u (Fin.castLE (Nat.add_le_add_right hk 1) j) := Iff.rfl

/-- Number of suffix completions from step `k` to `n` along a trajectory `u` on `l` buses. -/
def busCompletionCount (l n : ℕ) (u : Fin (n + 1) → ℕ) (k : ℕ) : ℕ :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1),
    if u r.succ = u r.castSucc then u r.castSucc else l - u r.castSucc
theorem busCompletionCount_def (l n : ℕ) (u : Fin (n + 1) → ℕ) (k : ℕ) :
    busCompletionCount l n u k = ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1),
      if u r.succ = u r.castSucc then u r.castSucc else l - u r.castSucc := rfl
private theorem busCompletionCount_of_lt (l : ℕ) {n k : ℕ} (hk : k < n) (u : Fin (n + 1) → ℕ) :
    busCompletionCount l n u k = (if u ⟨k + 1, Nat.succ_lt_succ hk⟩ = u ⟨k, Nat.lt_succ_of_lt hk⟩
      then u ⟨k, Nat.lt_succ_of_lt hk⟩ else l - u ⟨k, Nat.lt_succ_of_lt hk⟩) *
      busCompletionCount l n u (k + 1) := by
  rw [busCompletionCount_def, busCompletionCount_def, show (Finset.univ.filter fun r : Fin n ↦
      k ≤ r.1) = insert ⟨k, hk⟩ (Finset.univ.filter fun r : Fin n ↦ k + 1 ≤ r.1) by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega, Finset.prod_insert (by simp)]; rfl
private def snocPref {l k : ℕ} (pref : Fin k → Fin l) (b : Fin l) : Fin (k + 1) → Fin l :=
  Fin.snoc (α := fun _ ↦ Fin l) pref b
@[simp] private theorem snocPref_castSucc {l k : ℕ} (pref : Fin k → Fin l) (b : Fin l) (i : Fin k) :
    snocPref pref b i.castSucc = pref i := Fin.snoc_castSucc (α := fun _ ↦ Fin l) b pref i
@[simp] private theorem snocPref_last {l k : ℕ} (pref : Fin k → Fin l) (b : Fin l) :
    snocPref pref b (Fin.last k) = b := Fin.snoc_last (α := fun _ ↦ Fin l) b pref
private theorem occupiedBuses_eq_of_prefix {l n k j : ℕ} (hk : k ≤ n) (hj : j ≤ k)
    {ω : BusConfig l n} {pref : Fin k → Fin l} (hpref : ∀ i : Fin k, ω (Fin.castLE hk i) = pref i) :
    occupiedBuses l n j ω = occupiedBuses l k j pref := by
  ext b; simp only [mem_occupiedBuses]
  exact ⟨fun ⟨i, hij, hωb⟩ ↦ ⟨⟨i.1, lt_of_lt_of_le hij hj⟩, hij,
      (hpref ⟨i.1, lt_of_lt_of_le hij hj⟩).symm.trans hωb⟩,
    fun ⟨i, hij, hpb⟩ ↦ ⟨Fin.castLE hk i, hij, (hpref i).trans hpb⟩⟩
private theorem nonemptyBusCount_eq_of_prefix {l n k j : ℕ} (hk : k ≤ n) (hj : j ≤ k)
    {ω : BusConfig l n} {pref : Fin k → Fin l} (hpref : ∀ i : Fin k, ω (Fin.castLE hk i) = pref i) :
    nonemptyBusCount l n j ω = nonemptyBusCount l k j pref := by
  rw [nonemptyBusCount_def, nonemptyBusCount_def, occupiedBuses_eq_of_prefix hk hj hpref]
private theorem busOccupancy_eq_of_prefix {l n k j : ℕ} (hk : k ≤ n) (hj : j ≤ k)
    {ω : BusConfig l n} {pref : Fin k → Fin l} (hpref : ∀ i : Fin k, ω (Fin.castLE hk i) = pref i)
    (b : Fin l) : busOccupancy l n j ω b = busOccupancy l k j pref b := by
  rw [busOccupancy_def, busOccupancy_def]
  refine Finset.card_bij (fun i hi ↦ ⟨i.1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 hj⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) (fun i hi ↦ ?_)
  · obtain ⟨hij, hωb⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij,
      (hpref ⟨i.1, lt_of_lt_of_le hij hj⟩).symm.trans hωb⟩
  · obtain ⟨hij, hpb⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨Fin.castLE hk i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, (hpref i).trans hpb⟩, rfl⟩
private theorem lonelyCount_eq_of_prefix {l n k j : ℕ} (hk : k ≤ n) (hj : j ≤ k)
    {ω : BusConfig l n} {pref : Fin k → Fin l} (hpref : ∀ i : Fin k, ω (Fin.castLE hk i) = pref i) :
    lonelyCount l n j ω = lonelyCount l k j pref := by
  rw [lonelyCount_eq_card_busOccupancy_eq_one, lonelyCount_eq_card_busOccupancy_eq_one]
  congr 1; ext b; simp [busOccupancy_eq_of_prefix hk hj hpref b]
private theorem card_image_pref_eq_of_consistent {l n k : ℕ} {u : Fin (n + 1) → ℕ}
    {hk : k ≤ n} {pref : Fin k → Fin l} (hcons : IsConsistentBusPrefix l n u hk pref) :
    #(Finset.univ.image pref) = u ⟨k, Nat.lt_succ_of_le hk⟩ := by
  have h := hcons (Fin.last k); rwa [nonemptyBusCount_def, Fin.val_last, occupiedBuses_self] at h
private theorem isConsistentBusPrefix_snocPref_iff {l n k : ℕ} {u : Fin (n + 1) → ℕ}
    (hk : k < n) {pref : Fin k → Fin l} (hcons : IsConsistentBusPrefix l n u hk.le pref)
    (b : Fin l) : IsConsistentBusPrefix l n u hk (snocPref pref b) ↔
      #(insert b (Finset.univ.image pref)) = u ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
  have hsnoc : ∀ i : Fin k, snocPref pref b (Fin.castLE (Nat.le_succ k) i) = pref i :=
    snocPref_castSucc pref b
  have htop : snocPref pref b ⟨k, Nat.lt_succ_self k⟩ = b := snocPref_last pref b
  refine ⟨fun h ↦ ?_, fun hcard ↦ Fin.lastCases ?_ fun i ↦ ?_⟩
  · have hlast := h (Fin.last (k + 1))
    rwa [nonemptyBusCount_def, Fin.val_last, occupiedBuses_succ_of_lt (Nat.lt_succ_self k),
      occupiedBuses_eq_of_prefix (Nat.le_succ k) le_rfl hsnoc, occupiedBuses_self, htop] at hlast
  · rwa [nonemptyBusCount_def, Fin.val_last, occupiedBuses_succ_of_lt (Nat.lt_succ_self k),
      occupiedBuses_eq_of_prefix (Nat.le_succ k) le_rfl hsnoc, occupiedBuses_self, htop]
  · rw [Fin.val_castSucc,
      nonemptyBusCount_eq_of_prefix (Nat.le_succ k) (Nat.le_of_lt_succ i.2) hsnoc]; exact hcons i
private theorem forall_prefix_snocPref_iff {l n k : ℕ} (hk : k < n)
    (pref : Fin k → Fin l) (b : Fin l) (ω : BusConfig l n) :
    (∀ i : Fin (k + 1), ω (Fin.castLE hk i) = snocPref pref b i) ↔
      (∀ i : Fin k, ω (Fin.castLE hk.le i) = pref i) ∧ ω ⟨k, hk⟩ = b := by
  rw [Fin.forall_fin_succ']
  have hc : ∀ i : Fin k, ω (Fin.castLE hk i.castSucc) = snocPref pref b i.castSucc ↔
      ω (Fin.castLE hk.le i) = pref i := fun i ↦ by rw [snocPref_castSucc]; rfl
  have hl : ω (Fin.castLE hk (Fin.last k)) = snocPref pref b (Fin.last k) ↔ ω ⟨k, hk⟩ = b := by
    rw [snocPref_last]; rfl
  simp only [hc, hl]
private def avoidCompletionCount (l n : ℕ) (u : Fin (n + 1) → ℕ) (c k : ℕ) : ℕ :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ k ≤ r.1),
    if u r.succ = u r.castSucc then u r.castSucc - c else l - u r.castSucc
private theorem card_filter_tildeNPath_avoid_of_prefix {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : ∀ m : Fin n, u m.castSucc ≤ u m.succ ∧ u m.succ ≤ u m.castSucc + 1)
    {k : ℕ} (hk : k ≤ n) {pref : Fin k → Fin l}
    (hcons : IsConsistentBusPrefix l n u hk pref) {B : Finset (Fin l)}
    (hB : B ⊆ Finset.univ.image pref) :
    #(Finset.univ.filter fun ω : BusConfig l n ↦
        (∀ i : Fin k, ω (Fin.castLE hk i) = pref i) ∧
          tildeNPath l n ω = u ∧ ∀ r : Fin n, k ≤ r.1 → ω r ∉ B) =
      avoidCompletionCount l n u #B k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    obtain rfl : n = k := by omega
    rw [show avoidCompletionCount l n u #B n = 1 from Finset.prod_eq_one fun r hr ↦
          absurd (Finset.mem_filter.mp hr).2 (not_le.mpr r.2),
      show (Finset.univ.filter fun ω : BusConfig l n ↦
          (∀ i : Fin n, ω (Fin.castLE hk i) = pref i) ∧
            tildeNPath l n ω = u ∧ ∀ r : Fin n, n ≤ r.1 → ω r ∉ B) = {pref} by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨h, _⟩ ↦ funext fun i ↦ h i, fun h ↦ ?_⟩; subst h
        exact ⟨fun _ ↦ rfl, funext fun j ↦ by simpa using hcons j,
          fun r hr ↦ absurd hr (not_le.mpr r.2)⟩, Finset.card_singleton]
  | succ d ih =>
    have hlt : k < n := by omega
    let O : Finset (Fin l) := Finset.univ.image pref
    have hO_card : #O = u ⟨k, Nat.lt_succ_of_lt hlt⟩ := card_image_pref_eq_of_consistent hcons
    have hstep := hu ⟨k, hlt⟩
    let S := Finset.univ.filter fun ω : BusConfig l n ↦
      (∀ i : Fin k, ω (Fin.castLE hk i) = pref i) ∧
        tildeNPath l n ω = u ∧ ∀ r : Fin n, k ≤ r.1 → ω r ∉ B
    have hrec : avoidCompletionCount l n u #B k =
        (if u ⟨k + 1, Nat.succ_lt_succ hlt⟩ = u ⟨k, Nat.lt_succ_of_lt hlt⟩
          then u ⟨k, Nat.lt_succ_of_lt hlt⟩ - #B else l - u ⟨k, Nat.lt_succ_of_lt hlt⟩) *
          avoidCompletionCount l n u #B (k + 1) := by
      simp only [avoidCompletionCount]
      rw [show (Finset.univ.filter fun r : Fin n ↦ k ≤ r.1) =
          insert ⟨k, hlt⟩ (Finset.univ.filter fun r : Fin n ↦ k + 1 ≤ r.1) by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega, Finset.prod_insert (by simp)]; rfl
    change #S = avoidCompletionCount l n u #B k
    rw [Finset.card_eq_sum_card_fiberwise (fun ω (_ : ω ∈ S) ↦ Finset.mem_univ (ω ⟨k, hlt⟩)), hrec]
    have hfib : ∀ b : Fin l, #(S.filter fun ω ↦ ω ⟨k, hlt⟩ = b) =
        if b ∉ B ∧ #(insert b O) = u ⟨k + 1, Nat.succ_lt_succ hlt⟩
        then avoidCompletionCount l n u #B (k + 1) else 0 := fun b ↦ by
      by_cases hbB : b ∈ B
      · simp only [hbB, not_true_eq_false, false_and, ↓reduceIte, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        exact fun ω hω hωb ↦ ((Finset.mem_filter.mp hω).2.2.2 ⟨k, hlt⟩ le_rfl) (hωb ▸ hbB)
      · rw [show S.filter (fun ω ↦ ω ⟨k, hlt⟩ = b) = Finset.univ.filter fun ω : BusConfig l n ↦
            (∀ i : Fin (k + 1), ω (Fin.castLE hlt i) = snocPref pref b i) ∧
              tildeNPath l n ω = u ∧ ∀ r : Fin n, k + 1 ≤ r.1 → ω r ∉ B by
          ext ω; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
            forall_prefix_snocPref_iff hlt pref b ω]
          refine ⟨fun ⟨⟨hp, hu', hr⟩, hbk⟩ ↦ ⟨⟨hp, hbk⟩, hu', fun r hrk ↦ hr r (by omega)⟩,
            fun ⟨⟨hp, hbk⟩, hu', hr⟩ ↦ ⟨⟨hp, hu', fun r hrk ↦ ?_⟩, hbk⟩⟩
          rcases eq_or_lt_of_le hrk with heq | hgt
          · rw [(Fin.ext heq.symm : r = ⟨k, hlt⟩), hbk]; exact hbB
          · exact hr r hgt]
        by_cases hcard : #(insert b O) = u ⟨k + 1, Nat.succ_lt_succ hlt⟩
        · simp only [hbB, not_false_eq_true, hcard, and_self, ↓reduceIte]
          exact ih hlt ((isConsistentBusPrefix_snocPref_iff hlt hcons b).mpr hcard)
            (hB.trans fun x hx ↦ by
              rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
              exact Finset.mem_image.mpr
                ⟨i.castSucc, Finset.mem_univ _, snocPref_castSucc pref b i⟩) (by omega)
        · simp only [hbB, not_false_eq_true, hcard, and_false, ↓reduceIte, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro ω _ ⟨hωp, hωu, _⟩
          have hval := congrFun hωu ⟨k + 1, Nat.succ_lt_succ hlt⟩
          simp only [tildeNPath_apply, tildeN_apply] at hval
          rw [nonemptyBusCount_eq_of_prefix hlt le_rfl hωp, nonemptyBusCount_def,
            occupiedBuses_succ_of_lt (Nat.lt_succ_self k),
            occupiedBuses_eq_of_prefix (Nat.le_succ k) le_rfl (snocPref_castSucc pref b),
            occupiedBuses_self, show snocPref pref b ⟨k, Nat.lt_succ_self k⟩ = b from
              snocPref_last pref b] at hval
          exact hcard hval
    simp_rw [hfib]
    by_cases hstay : u ⟨k + 1, Nat.succ_lt_succ hlt⟩ = u ⟨k, Nat.lt_succ_of_lt hlt⟩
    · simp only [hstay, ↓reduceIte]
      have hcond : ∀ b : Fin l, (b ∉ B ∧ #(insert b O) = u ⟨k, Nat.lt_succ_of_lt hlt⟩) ↔
          b ∈ O \ B := fun b ↦ by
        rw [Finset.mem_sdiff]; by_cases hb : b ∈ O
        · simp [Finset.insert_eq_of_mem hb, hO_card, hb, and_comm]
        · simp [Finset.card_insert_of_notMem hb, hO_card, hb]
      simp_rw [hcond]; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
        Finset.card_sdiff_of_subset hB, hO_card]
    · simp only [hstay, ↓reduceIte]
      have hgrow : u ⟨k + 1, Nat.succ_lt_succ hlt⟩ = u ⟨k, Nat.lt_succ_of_lt hlt⟩ + 1 := by
        have : u ⟨k, Nat.lt_succ_of_lt hlt⟩ ≤ u ⟨k + 1, Nat.succ_lt_succ hlt⟩ := hstep.1
        have : u ⟨k + 1, Nat.succ_lt_succ hlt⟩ ≤ u ⟨k, Nat.lt_succ_of_lt hlt⟩ + 1 := hstep.2
        omega
      have hcond : ∀ b : Fin l, (b ∉ B ∧ #(insert b O) = u ⟨k + 1, Nat.succ_lt_succ hlt⟩) ↔
          b ∈ Oᶜ := fun b ↦ by
        rw [hgrow, Finset.mem_compl]; by_cases hb : b ∈ O
        · simp [Finset.insert_eq_of_mem hb, hO_card, hb]
        · have hbB : b ∉ B := fun h ↦ hb (hB h)
          simp [Finset.card_insert_of_notMem hb, hO_card, hb, hbB]
      simp_rw [hcond]; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
        Finset.card_compl, Fintype.card_fin, hO_card]

/-- Backward product-counting formula for suffix completions of a consistent prefix `pref`. -/
theorem card_filter_tildeNPath_eq_of_prefix {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : ∀ m : Fin n, u m.castSucc ≤ u m.succ ∧ u m.succ ≤ u m.castSucc + 1)
    {k : ℕ} (hk : k ≤ n) {pref : Fin k → Fin l} (hcons : IsConsistentBusPrefix l n u hk pref) :
    #(Finset.univ.filter fun ω : BusConfig l n ↦
        (∀ i : Fin k, ω (Fin.castLE hk i) = pref i) ∧ tildeNPath l n ω = u) =
      busCompletionCount l n u k := by
  simpa [avoidCompletionCount, busCompletionCount_def] using
    card_filter_tildeNPath_avoid_of_prefix hu hk hcons (Finset.empty_subset _)

/-- Total number of configurations realizing a bus birth trajectory `u`. -/
theorem card_filter_tildeNPath_eq {l n : ℕ} {u : Fin (n + 1) → ℕ} (hu : IsBusBirthTrajectory n u) :
    #(Finset.univ.filter fun ω : BusConfig l n ↦ tildeNPath l n ω = u) =
      busCompletionCount l n u 0 := by
  have hcons : IsConsistentBusPrefix l n u (Nat.zero_le n) Fin.elim0 := fun j ↦ by
    rw [(Fin.ext (by have := j.2; omega) : j = 0)]; simp [hu.1]
  simpa using card_filter_tildeNPath_eq_of_prefix hu.2.1 (Nat.zero_le n) hcons
private theorem busCompletionCount_pos {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) {k : ℕ} (hk : k ≤ n) :
    0 < busCompletionCount l n u k := by
  obtain ⟨ω₀, _, hω₀u⟩ := exists_mem_noEmptyEvent_of_ne_zero hu
  have hub := (isBusBirthTrajectory_of_noEmptyProb_ne_zero hu).1
  have hcons : IsConsistentBusPrefix l n u hk (fun i ↦ ω₀ (Fin.castLE hk i)) := fun j ↦ by
    rw [← nonemptyBusCount_eq_of_prefix hk (Nat.le_of_lt_succ j.2) (fun _ ↦ rfl)]
    simpa [tildeNPath_apply, tildeN_apply] using
      congrFun hω₀u (Fin.castLE (Nat.add_le_add_right hk 1) j)
  rw [← card_filter_tildeNPath_eq_of_prefix hub.2.1 hk hcons]
  exact Finset.card_pos.mpr ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl, hω₀u⟩⟩
private theorem noEmptyProb_cond_tildeNPath_apply_finset {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) (sA : Finset (BusConfig l n)) :
    ((noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}]) (sA : Set (BusConfig l n)) =
      (#(Finset.univ.filter fun ω : BusConfig l n ↦ tildeNPath l n ω = u ∧ ω ∈ sA) : ℝ≥0∞) /
        (busCompletionCount l n u 0 : ℝ≥0∞) := by
  classical
  let sU : Finset (BusConfig l n) := Finset.univ.filter fun ω ↦ tildeNPath l n ω = u
  rw [noEmptyProb_cond_tildeNPath_eq_uniformOn hu,
    show tildeNPath l n ⁻¹' {u} = (sU : Set (BusConfig l n)) by ext ω; simp [sU],
    uniformOn_apply_finset,
    card_filter_tildeNPath_eq (isBusBirthTrajectory_of_noEmptyProb_ne_zero hu).1,
    show sU ∩ sA = Finset.univ.filter fun ω : BusConfig l n ↦ tildeNPath l n ω = u ∧ ω ∈ sA by
      ext ω; simp [sU]]

private theorem noEmptyProb_cond_tildeNPath_prefix_apply {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) {k : ℕ} (hk : k ≤ n)
    {pref : Fin k → Fin l} (hcons : IsConsistentBusPrefix l n u hk pref) :
    ((noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}])
      {ω : BusConfig l n | ∀ i : Fin k, ω (Fin.castLE hk i) = pref i} =
      (busCompletionCount l n u k : ℝ≥0∞) / (busCompletionCount l n u 0 : ℝ≥0∞) := by
  classical
  have hub := (isBusBirthTrajectory_of_noEmptyProb_ne_zero hu).1.2.1
  let sP : Finset (BusConfig l n) :=
    Finset.univ.filter fun ω ↦ ∀ i : Fin k, ω (Fin.castLE hk i) = pref i
  rw [show {ω : BusConfig l n | ∀ i : Fin k, ω (Fin.castLE hk i) = pref i} =
        (sP : Set (BusConfig l n)) by ext ω; simp [sP],
    noEmptyProb_cond_tildeNPath_apply_finset hu sP,
    show (Finset.univ.filter fun ω : BusConfig l n ↦ tildeNPath l n ω = u ∧ ω ∈ sP) =
        Finset.univ.filter fun ω : BusConfig l n ↦
          (∀ i : Fin k, ω (Fin.castLE hk i) = pref i) ∧ tildeNPath l n ω = u by
      ext ω; simp [sP, and_comm],
    card_filter_tildeNPath_eq_of_prefix hub hk hcons]

/-- Every consistent prefix event has nonzero mass under `(noEmptyProb l n)[|tildeNPath = u]`. -/
theorem noEmptyProb_cond_tildeNPath_prefix_ne_zero {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) {k : ℕ} (hk : k ≤ n)
    {pref : Fin k → Fin l} (hcons : IsConsistentBusPrefix l n u hk pref) :
    ((noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}])
      {ω : BusConfig l n | ∀ i : Fin k, ω (Fin.castLE hk i) = pref i} ≠ 0 := by
  rw [noEmptyProb_cond_tildeNPath_prefix_apply hu hk hcons]
  exact ENNReal.div_ne_zero.mpr
    ⟨Nat.cast_ne_zero.mpr (busCompletionCount_pos hu hk).ne', ENNReal.natCast_ne_top _⟩

private theorem noEmptyProb_cond_step_ennreal {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) (m : Fin n)
    {pref : Fin m.1 → Fin l} (hcons : IsConsistentBusPrefix l n u m.2.le pref) (b : Fin l) :
    (((noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}])[|
      {ω : BusConfig l n | ∀ i : Fin m.1, ω (Fin.castLE m.2.le i) = pref i}])
      {ω : BusConfig l n | busChoice l n m ω = b} =
      if u m.succ = u m.castSucc then
        if b ∈ Finset.univ.image pref then 1 / (u m.castSucc : ℝ≥0∞) else 0
      else if b ∈ Finset.univ.image pref then 0 else 1 / ((l - u m.castSucc : ℕ) : ℝ≥0∞) := by
  classical
  set Q := (noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}] with hQ_def
  let C : Set (BusConfig l n) := {ω | ∀ i : Fin m.1, ω (Fin.castLE m.2.le i) = pref i}
  have hstep := (isBusBirthTrajectory_of_noEmptyProb_ne_zero hu).1.2.1 m
  have hQC := noEmptyProb_cond_tildeNPath_prefix_apply hu m.2.le hcons; rw [← hQ_def] at hQC
  have hrec : busCompletionCount l n u m.1 =
      (if u m.succ = u m.castSucc then u m.castSucc else l - u m.castSucc) *
        busCompletionCount l n u (m.1 + 1) := busCompletionCount_of_lt l m.2 u
  have hc0_ne : (busCompletionCount l n u 0 : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (busCompletionCount_pos hu (Nat.zero_le n)).ne'
  have hc1_ne : (busCompletionCount l n u (m.1 + 1) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (busCompletionCount_pos hu m.2).ne'
  have hcm_pos := busCompletionCount_pos hu m.2.le
  have hcm_ne : (busCompletionCount l n u m.1 : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcm_pos.ne'
  have hO_card : #(Finset.univ.image pref) = u m.castSucc := card_image_pref_eq_of_consistent hcons
  have hQ_zero : #(insert b (Finset.univ.image pref)) ≠ u m.succ →
      Q {ω | ∀ i : Fin (m.1 + 1), ω (Fin.castLE m.2 i) = snocPref pref b i} = 0 := fun hne ↦ by
    let sP : Finset (BusConfig l n) :=
      Finset.univ.filter fun ω ↦ ∀ i : Fin (m.1 + 1), ω (Fin.castLE m.2 i) = snocPref pref b i
    rw [hQ_def, show {ω : BusConfig l n |
          ∀ i : Fin (m.1 + 1), ω (Fin.castLE m.2 i) = snocPref pref b i} =
          (sP : Set (BusConfig l n)) by ext ω; simp [sP],
      noEmptyProb_cond_tildeNPath_apply_finset hu sP]
    have hemp : (Finset.univ.filter fun ω : BusConfig l n ↦ tildeNPath l n ω = u ∧ ω ∈ sP) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro ω _ ⟨hωu, hωp⟩
      have hval := congrFun hωu m.succ; simp only [tildeNPath_apply, tildeN_apply] at hval
      rw [Fin.val_succ, nonemptyBusCount_eq_of_prefix m.2 le_rfl (Finset.mem_filter.mp hωp).2,
        nonemptyBusCount_def, occupiedBuses_succ_of_lt (Nat.lt_succ_self m.1),
        occupiedBuses_eq_of_prefix (Nat.le_succ m.1) le_rfl (snocPref_castSucc pref b),
        occupiedBuses_self, show snocPref pref b ⟨m.1, Nat.lt_succ_self m.1⟩ = b from
          snocPref_last pref b] at hval
      exact hne hval
    rw [hemp, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
  have hQ_ratio : ∀ (k_ch : ℕ),
      busCompletionCount l n u m.1 = k_ch * busCompletionCount l n u (m.1 + 1) →
      #(insert b (Finset.univ.image pref)) = u m.succ →
      (Q C)⁻¹ * Q {ω | ∀ i : Fin (m.1 + 1), ω (Fin.castLE m.2 i) = snocPref pref b i} =
        1 / (k_ch : ℝ≥0∞) := fun k_ch hmul hcard_eq ↦ by
    have hk_ne : (k_ch : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_right (hmul ▸ hcm_pos)).ne'
    have hQn : Q {ω | ∀ i : Fin (m.1 + 1), ω (Fin.castLE m.2 i) = snocPref pref b i} =
        (busCompletionCount l n u (m.1 + 1) : ℝ≥0∞) / (busCompletionCount l n u 0 : ℝ≥0∞) := by
      rw [hQ_def]; exact noEmptyProb_cond_tildeNPath_prefix_apply hu m.2
        ((isConsistentBusPrefix_snocPref_iff m.2 hcons b).mpr hcard_eq)
    rw [hQC, hQn, ennreal_inv_div_mul_div hcm_ne (ENNReal.natCast_ne_top _) hc0_ne
        (ENNReal.natCast_ne_top _), hmul, Nat.cast_mul, div_eq_mul_inv,
      ENNReal.mul_inv (.inl hk_ne) (.inl (ENNReal.natCast_ne_top _)), mul_comm (k_ch : ℝ≥0∞)⁻¹,
      ← mul_assoc, ENNReal.mul_inv_cancel hc1_ne (ENNReal.natCast_ne_top _), one_mul, one_div]
  rw [cond_apply MeasurableSet.of_discrete,
    show C ∩ {ω : BusConfig l n | busChoice l n m ω = b} =
        {ω | ∀ i : Fin (m.1 + 1), ω (Fin.castLE m.2 i) = snocPref pref b i} by
      ext ω; simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, busChoice_apply,
        ← forall_prefix_snocPref_iff m.2 pref b ω]]
  by_cases hstay : u m.succ = u m.castSucc
  · simp only [hstay, ↓reduceIte] at hrec ⊢
    by_cases hb : b ∈ Finset.univ.image pref <;> simp only [hb, ↓reduceIte]
    · exact hQ_ratio _ hrec (by rw [Finset.insert_eq_of_mem hb, hO_card, hstay])
    · rw [hQ_zero (by rw [Finset.card_insert_of_notMem hb, hO_card]; omega), mul_zero]
  · simp only [hstay, ↓reduceIte] at hrec ⊢
    have hgrow : u m.succ = u m.castSucc + 1 := by omega
    by_cases hb : b ∈ Finset.univ.image pref <;> simp only [hb, ↓reduceIte]
    · rw [hQ_zero (by rw [Finset.insert_eq_of_mem hb, hO_card]; omega), mul_zero]
    · exact hQ_ratio _ hrec (by rw [Finset.card_insert_of_notMem hb, hO_card, hgrow])

/-- Uniform empty-bus choice on a growth step (`u m.succ = u m.castSucc + 1`). -/
theorem noEmptyProb_cond_step_of_succ_eq_add_one {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) (m : Fin n)
    (hgrow : u m.succ = u m.castSucc + 1) {pref : Fin m.1 → Fin l}
    (hcons : IsConsistentBusPrefix l n u m.2.le pref) (b : Fin l) :
    (((noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}])[|
      {ω : BusConfig l n | ∀ i : Fin m.1, ω (Fin.castLE m.2.le i) = pref i}]).real
      {ω : BusConfig l n | busChoice l n m ω = b} =
      if b ∈ Finset.univ.image pref then 0 else 1 / ((l - u m.castSucc : ℕ) : ℝ) := by
  have hne : u m.succ ≠ u m.castSucc := by omega
  rw [Measure.real, noEmptyProb_cond_step_ennreal hu m hcons b]; simp only [hne, ↓reduceIte]
  by_cases hb : b ∈ Finset.univ.image pref <;>
    simp only [hb, ↓reduceIte, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_zero]
/-- Uniform nonempty-bus choice on a stay step (`u m.succ = u m.castSucc`). -/
theorem noEmptyProb_cond_step_of_succ_eq {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) (m : Fin n)
    (hstay : u m.succ = u m.castSucc) {pref : Fin m.1 → Fin l}
    (hcons : IsConsistentBusPrefix l n u m.2.le pref) (b : Fin l) :
    (((noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}])[|
      {ω : BusConfig l n | ∀ i : Fin m.1, ω (Fin.castLE m.2.le i) = pref i}]).real
      {ω : BusConfig l n | busChoice l n m ω = b} =
      if b ∈ Finset.univ.image pref then 1 / (u m.castSucc : ℝ) else 0 := by
  rw [Measure.real, noEmptyProb_cond_step_ennreal hu m hcons b]; simp only [hstay, ↓reduceIte]
  by_cases hb : b ∈ Finset.univ.image pref <;>
    simp only [hb, ↓reduceIte, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_zero]

/-! ### First-passenger-lonely event, conditional product formula, and `R` monotonicity -/

/-- The event $\{B^{(l)}_1 \notin \{B^{(l)}_2, \dots, B^{(l)}_n\}\}$ that passenger `0` shares a
bus with none of the later arriving passengers. -/
def firstPassengerLonelyEvent (l n : ℕ) : Set (BusConfig l n) :=
  {ω | ∀ u v : Fin n, u.1 = 0 → 0 < v.1 → ω u ≠ ω v}
theorem firstPassengerLonelyEvent_def (l n : ℕ) :
    firstPassengerLonelyEvent l n = {ω | ∀ u v : Fin n, u.1 = 0 → 0 < v.1 → ω u ≠ ω v} := rfl
theorem mem_firstPassengerLonelyEvent_iff {l n : ℕ} {ω : BusConfig l n} :
    ω ∈ firstPassengerLonelyEvent l n ↔ ∀ u v : Fin n, u.1 = 0 → 0 < v.1 → ω u ≠ ω v := Iff.rfl
/-- Decidability of membership in `firstPassengerLonelyEvent l n`. -/
instance instDecidablePredMemFirstPassengerLonelyEvent (l n : ℕ) :
    DecidablePred (· ∈ firstPassengerLonelyEvent l n) :=
  fun ω ↦ inferInstanceAs (Decidable (∀ u v : Fin n, u.1 = 0 → 0 < v.1 → ω u ≠ ω v))
/-- Characterization of `firstPassengerLonelyEvent l n` via `busChoice` when `1 ≤ n`. -/
@[simp] theorem mem_firstPassengerLonelyEvent {l n : ℕ} (hn : 1 ≤ n) {ω : BusConfig l n} :
    ω ∈ firstPassengerLonelyEvent l n ↔
      busChoice l n ⟨0, hn⟩ ω ∉ ((Finset.univ.erase ⟨0, hn⟩).image fun v ↦ busChoice l n v ω) := by
  rw [mem_firstPassengerLonelyEvent_iff]; simp only [Finset.mem_image, Finset.mem_erase,
    Finset.mem_univ, and_true, busChoice_apply, not_exists, not_and]
  refine ⟨fun h v hv heq ↦ h ⟨0, hn⟩ v rfl (Nat.pos_of_ne_zero fun hv0 ↦ hv (Fin.ext hv0))
      heq.symm, fun h u v hu hv heq ↦ ?_⟩
  rw [(Fin.ext hu : u = ⟨0, hn⟩)] at heq; exact h v (fun hv0 ↦ by simp [hv0] at hv) heq.symm

/-- Arrival step indices `m ∈ {1, …, n - 1}` at which no new bus becomes occupied. -/
def stayTimes {n : ℕ} (u : Fin (n + 1) → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun m : Fin n ↦ 0 < m.1 ∧ u m.succ = u m.castSucc
theorem stayTimes_def {n : ℕ} (u : Fin (n + 1) → ℕ) :
    stayTimes u = Finset.univ.filter fun m : Fin n ↦ 0 < m.1 ∧ u m.succ = u m.castSucc := rfl
@[simp, grind =] theorem mem_stayTimes {n : ℕ} {u : Fin (n + 1) → ℕ} {m : Fin n} :
    m ∈ stayTimes u ↔ 0 < m.1 ∧ u m.succ = u m.castSucc := by simp [stayTimes_def]

/-- Conditional survival functional $R(u) = \prod_{m \in M(u)} (1 - 1 / u_{m+1})$. -/
noncomputable def firstLonelyFactor {n : ℕ} (u : Fin (n + 1) → ℕ) : ℝ :=
  ∏ m ∈ stayTimes u, (1 - 1 / (u m.succ : ℝ))
theorem firstLonelyFactor_def {n : ℕ} (u : Fin (n + 1) → ℕ) :
    firstLonelyFactor u = ∏ m ∈ stayTimes u, (1 - 1 / (u m.succ : ℝ)) := rfl
/-- On any bus birth trajectory `u`, `0 ≤ firstLonelyFactor u`. -/
theorem firstLonelyFactor_nonneg {n : ℕ} {u : Fin (n + 1) → ℕ} (hu : IsBusBirthTrajectory n u) :
    0 ≤ firstLonelyFactor u := by
  rw [firstLonelyFactor_def]; refine Finset.prod_nonneg fun m hm ↦ ?_
  obtain ⟨hm0, hstay⟩ := mem_stayTimes.mp hm
  have hdiv : 1 / (u m.succ : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (hstay ▸ hu.2.2 m hm0 : 1 ≤ u m.succ)) (by positivity)
  linarith
/-- On any bus birth trajectory `u`, `firstLonelyFactor u ≤ 1`. -/
theorem firstLonelyFactor_le_one {n : ℕ} {u : Fin (n + 1) → ℕ} (hu : IsBusBirthTrajectory n u) :
    firstLonelyFactor u ≤ 1 := by
  rw [firstLonelyFactor_def]; refine Finset.prod_le_one₀ (fun m hm ↦ ?_) (fun m _ ↦ ?_)
  · obtain ⟨hm0, hstay⟩ := mem_stayTimes.mp hm
    have hdiv : 1 / (u m.succ : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (hstay ▸ hu.2.2 m hm0 : 1 ≤ u m.succ)) (by positivity)
    linarith
  · have hpos : (0 : ℝ) ≤ 1 / (u m.succ : ℝ) := by positivity
    linarith

/-- Conditional probability product formula (Eq. 567) for `firstPassengerLonelyEvent l n` given
`tildeNPath l n = u`. -/
theorem noEmptyProb_cond_tildeNPath_firstPassengerLonely {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    {u : Fin (n + 1) → ℕ} (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) :
    ((noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}]).real (firstPassengerLonelyEvent l n) =
      firstLonelyFactor u := by
  classical
  have hn : 1 ≤ n := hl.trans hln
  obtain ⟨ω₀, _, hω₀u⟩ := exists_mem_noEmptyEvent_of_ne_zero hu
  have hub := (isBusBirthTrajectory_of_noEmptyProb_ne_zero hu).1
  have hu1 : u ⟨1, by omega⟩ = 1 := hω₀u ▸ tildeNPath_one hn ω₀
  let sF : Finset (BusConfig l n) := Finset.univ.filter (· ∈ firstPassengerLonelyEvent l n)
  rw [Measure.real, show firstPassengerLonelyEvent l n = (sF : Set (BusConfig l n)) by
      ext ω; simp [sF], noEmptyProb_cond_tildeNPath_apply_finset hu sF, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  let sUF := Finset.univ.filter fun ω : BusConfig l n ↦ tildeNPath l n ω = u ∧ ω ∈ sF
  have hnum_card : #sUF = l * avoidCompletionCount l n u 1 1 := by
    rw [Finset.card_eq_sum_card_fiberwise (fun ω (_ : ω ∈ sUF) ↦ Finset.mem_univ (ω ⟨0, hn⟩))]
    have hfib : ∀ b₀ : Fin l, #(sUF.filter fun ω ↦ ω ⟨0, hn⟩ = b₀) =
        avoidCompletionCount l n u 1 1 := fun b₀ ↦ by
      let pref : Fin 1 → Fin l := fun _ ↦ b₀
      have hcons : IsConsistentBusPrefix l n u hn pref :=
        Fin.lastCases (by rw [Fin.val_last, nonemptyBusCount_one le_rfl]; exact hu1.symm)
          (fun i ↦ by rw [(Subsingleton.elim i 0 : i = 0)]; simp [hub.1])
      rw [show (sUF.filter fun ω ↦ ω ⟨0, hn⟩ = b₀) = Finset.univ.filter fun ω : BusConfig l n ↦
            (∀ i : Fin 1, ω (Fin.castLE hn i) = pref i) ∧
              tildeNPath l n ω = u ∧ ∀ r : Fin n, 1 ≤ r.1 → ω r ∉ ({b₀} : Finset (Fin l)) by
          ext ω; simp only [sUF, sF, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, mem_firstPassengerLonelyEvent_iff, pref]
          refine ⟨fun ⟨⟨hωu, hlon⟩, hω0⟩ ↦ ⟨fun i ↦ ?_, hωu, fun r hr heq ↦ ?_⟩,
            fun ⟨hp, hωu, hlon⟩ ↦ ⟨⟨hωu, fun i r hi0 hr0 heq ↦ ?_⟩, hp 0⟩⟩
          · rw [(Subsingleton.elim i 0 : i = 0)]; exact hω0
          · exact hlon ⟨0, hn⟩ r rfl (by omega) (hω0.trans heq.symm)
          · exact hlon r (by omega) (heq.symm.trans ((Fin.ext hi0 : i = Fin.castLE hn 0) ▸ hp 0)),
        card_filter_tildeNPath_avoid_of_prefix hub.2.1 hn hcons
          (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem pref (Finset.mem_univ 0))),
        Finset.card_singleton]
    simp_rw [hfib]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hden_pos := busCompletionCount_pos hu hn
  change (#sUF : ℝ) / (busCompletionCount l n u 0 : ℝ) = _
  rw [hnum_card, show busCompletionCount l n u 0 = l * busCompletionCount l n u 1 by
      rw [busCompletionCount_of_lt l hn u]
      change (if u ⟨1, by omega⟩ = u 0 then u 0 else l - u 0) * busCompletionCount l n u 1 = _
      rw [hu1, hub.1]; simp,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity : (l : ℝ) ≠ 0)]
  let F1 : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ 1 ≤ r.1
  rw [avoidCompletionCount, busCompletionCount_def, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  change (∏ r ∈ F1, _) = _
  have hstay_sub : stayTimes u ⊆ F1 := fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, (mem_stayTimes.mp hr).1⟩
  rw [firstLonelyFactor_def, ← Finset.prod_subset hstay_sub]
  · refine Finset.prod_congr rfl fun r hr ↦ ?_
    obtain ⟨hr0, hstay⟩ := mem_stayTimes.mp hr; simp only [hstay, ↓reduceIte]
    have h1 := hub.2.2 r hr0
    rw [show ((u r.castSucc - 1 : ℕ) : ℝ) = (u r.castSucc : ℝ) - 1 by
        simpa using Nat.cast_sub (R := ℝ) h1,
      sub_div, div_self (by positivity : (u r.castSucc : ℝ) ≠ 0)]
  · intro r hrF hnot
    have hne : u r.succ ≠ u r.castSucc :=
      fun hs ↦ hnot (mem_stayTimes.mpr ⟨(Finset.mem_filter.mp hrF).2, hs⟩)
    have hprod_ne : (busCompletionCount l n u 1 : ℝ) ≠ 0 := by positivity
    rw [busCompletionCount_def, Nat.cast_prod] at hprod_ne
    have hne0 := Finset.prod_ne_zero_iff.mp hprod_ne r hrF
    simp only [hne, ↓reduceIte] at hne0 ⊢; exact div_self hne0

private theorem measure_eq_sum_image_preimage {Ω β : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [DecidableEq β] (μ : Measure Ω) (X : Ω → β) (A : Set Ω) :
    μ A = ∑ u ∈ (Finset.univ.image X).filter (fun u ↦ μ (X ⁻¹' {u}) ≠ 0), μ (X ⁻¹' {u} ∩ A) := by
  have hdisj : ((Finset.univ.image X : Finset β) : Set β).PairwiseDisjoint
      (fun u ↦ X ⁻¹' {u} ∩ A) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  conv_lhs => rw [show A = ⋃ u ∈ Finset.univ.image X, X ⁻¹' {u} ∩ A by ext ω; simp]
  rw [measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
    ← Finset.sum_subset (Finset.filter_subset (fun u ↦ μ (X ⁻¹' {u}) ≠ 0) _)]
  intro u huI huU; exact measure_mono_null Set.inter_subset_left (by simpa [huI] using huU)

private theorem sum_measure_singleton_filter {Ω β : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [DecidableEq β] (μ : Measure Ω) (X : Ω → β) (u : β) :
    (∑ ω ∈ Finset.univ.filter (fun ω ↦ X ω = u), μ {ω}) = μ (X ⁻¹' {u}) := by
  rw [show X ⁻¹' {u} = ⋃ ω ∈ Finset.univ.filter (fun ω ↦ X ω = u), ({ω} : Set Ω) by ext ω; simp,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete)]

/-- Total probability expectation formula (Eq. 585) for `firstPassengerLonelyEvent l n`. -/
theorem noEmptyProb_real_firstPassengerLonely_eq_integral {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    (noEmptyProb l n).real (firstPassengerLonelyEvent l n) =
      ∫ ω, firstLonelyFactor (tildeNPath l n ω) ∂(noEmptyProb l n) := by
  classical
  let _ := isProbabilityMeasure_noEmptyProb hl hln
  set μ := noEmptyProb l n with hμ_def; set X := tildeNPath l n with hX_def
  let U := (Finset.univ.image X).filter fun u ↦ μ (X ⁻¹' {u}) ≠ 0
  have hlhs : μ.real (firstPassengerLonelyEvent l n) =
      ∑ u ∈ U, μ.real (X ⁻¹' {u}) * firstLonelyFactor u := by
    rw [Measure.real, measure_eq_sum_image_preimage μ X (firstPassengerLonelyEvent l n),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_ne : μ (X ⁻¹' {u}) ≠ 0 := (Finset.mem_filter.mp hu).2; rw [hμ_def, hX_def] at hu_ne ⊢
    rw [← noEmptyProb_cond_tildeNPath_firstPassengerLonely hl hln hu_ne,
      Measure.real, Measure.real, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hu_ne, measure_ne_top _ _⟩), one_mul]
  have hrhs : ∫ ω, firstLonelyFactor (X ω) ∂μ =
      ∑ u ∈ U, μ.real (X ⁻¹' {u}) * firstLonelyFactor u := by
    rw [integral_fintype Integrable.of_finite, ← Finset.sum_fiberwise_of_maps_to
      (fun ω (_ : ω ∈ Finset.univ) ↦ Finset.mem_image_of_mem X (Finset.mem_univ ω))]
    have hfib : ∀ u ∈ Finset.univ.image X,
        (∑ ω ∈ Finset.univ.filter (fun ω ↦ X ω = u), μ.real {ω} • firstLonelyFactor (X ω)) =
          μ.real (X ⁻¹' {u}) * firstLonelyFactor u := fun u _ ↦ by
      rw [Finset.sum_congr rfl fun ω hω ↦ by rw [smul_eq_mul, (Finset.mem_filter.mp hω).2],
        ← Finset.sum_mul, Measure.real, ← sum_measure_singleton_filter μ X u,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)]; rfl
    rw [Finset.sum_congr rfl hfib,
      ← Finset.sum_subset (Finset.filter_subset (fun u ↦ μ (X ⁻¹' {u}) ≠ 0) _)]
    intro u huI huU; simp [Measure.real, show μ (X ⁻¹' {u}) = 0 by simpa [U, huI] using huU]
  exact hlhs.trans hrhs.symm

private theorem filter_lt_succ_of_mem {n : ℕ} {S : Finset (Fin n)} {m₀ : Fin n} (hm₀ : m₀ ∈ S) :
    (S.filter fun m : Fin n ↦ m.1 < m₀.1 + 1) =
      insert m₀ (S.filter fun m : Fin n ↦ m.1 < m₀.1) := by
  ext m; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
  exact ⟨fun ⟨hms, _⟩ ↦ (eq_or_lt_of_le (by omega : m.1 ≤ m₀.1)).imp id fun hlt ↦ ⟨hms, hlt⟩,
    fun h ↦ h.elim (fun heq ↦ ⟨(Fin.ext heq : m = m₀) ▸ hm₀, by omega⟩)
      fun ⟨hms, _⟩ ↦ ⟨hms, by omega⟩⟩

private theorem add_card_stayTimes_lt {n : ℕ} (hn : 1 ≤ n) {w : Fin (n + 1) → ℕ}
    (hw : IsBusBirthTrajectory n w) (hw1 : w ⟨1, by omega⟩ = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    w ⟨k, by omega⟩ + #((stayTimes w).filter fun m : Fin n ↦ m.1 < k) = k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction d with
  | zero =>
    rw [show ((stayTimes w).filter fun m : Fin n ↦ m.1 < 1) = ∅ by
      ext m; simp only [Finset.mem_filter, mem_stayTimes, Finset.notMem_empty, iff_false, not_and]
      intro ⟨hm0, _⟩; omega, Finset.card_empty, add_zero]; exact hw1
  | succ d ih =>
    have hlt : 1 + d < n := by omega
    have hstep := hw.2.1 ⟨1 + d, hlt⟩
    change w ⟨1 + d, Nat.lt_succ_of_lt hlt⟩ ≤ w ⟨1 + d + 1, Nat.succ_lt_succ hlt⟩ ∧
      w ⟨1 + d + 1, Nat.succ_lt_succ hlt⟩ ≤ w ⟨1 + d, Nat.lt_succ_of_lt hlt⟩ + 1 at hstep
    have hih := ih (by omega) (by omega)
    rw [show (⟨1 + (d + 1), by omega⟩ : Fin (n + 1)) = ⟨1 + d + 1, Nat.succ_lt_succ hlt⟩ from rfl]
    by_cases hstay : w ⟨1 + d + 1, Nat.succ_lt_succ hlt⟩ = w ⟨1 + d, Nat.lt_succ_of_lt hlt⟩
    · have hm₀ : (⟨1 + d, hlt⟩ : Fin n) ∈ stayTimes w :=
        mem_stayTimes.mpr ⟨show 0 < 1 + d by omega, hstay⟩
      rw [show 1 + (d + 1) = (⟨1 + d, hlt⟩ : Fin n).1 + 1 from rfl,
        filter_lt_succ_of_mem hm₀, Finset.card_insert_of_notMem (by simp)]
      change w ⟨1 + d + 1, Nat.succ_lt_succ hlt⟩ +
        (#((stayTimes w).filter fun m : Fin n ↦ m.1 < 1 + d) + 1) = 1 + (d + 1)
      rw [hstay, ← add_assoc, hih, add_assoc]
    · have hm₀ : (⟨1 + d, hlt⟩ : Fin n) ∉ stayTimes w := fun h ↦ hstay (mem_stayTimes.mp h).2
      rw [show ((stayTimes w).filter fun m : Fin n ↦ m.1 < 1 + (d + 1)) =
            (stayTimes w).filter (fun m : Fin n ↦ m.1 < 1 + d) by
          ext m; simp only [Finset.mem_filter]
          refine ⟨fun ⟨hms, _⟩ ↦ ⟨hms, ?_⟩, fun ⟨hms, _⟩ ↦ ⟨hms, by omega⟩⟩
          have : m.1 ≠ 1 + d := fun heq ↦ hm₀ ((Fin.ext heq : m = ⟨1 + d, hlt⟩) ▸ hms)
          omega,
        show w ⟨1 + d + 1, Nat.succ_lt_succ hlt⟩ = w ⟨1 + d, Nat.lt_succ_of_lt hlt⟩ + 1 by omega,
        add_right_comm, hih, add_assoc]

private theorem card_filter_lt_orderEmbOfFin {n : ℕ} (S : Finset (Fin n)) (i : Fin #S) :
    #(S.filter fun m : Fin n ↦ m.1 < (S.orderEmbOfFin rfl i).1) = i.1 := by
  let e := S.orderEmbOfFin rfl
  rw [show (S.filter fun m : Fin n ↦ m.1 < (e i).1) =
        (Finset.univ.filter fun j : Fin #S ↦ j < i).map e.toEmbedding by
      ext m; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      refine ⟨fun ⟨hmS, hlt⟩ ↦ ?_, fun ⟨j, hji, heq⟩ ↦
        ⟨heq ▸ Finset.orderEmbOfFin_mem S rfl j, heq ▸ e.lt_iff_lt.mpr hji⟩⟩
      obtain ⟨j, rfl⟩ : m ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
      exact ⟨j, e.lt_iff_lt.mp hlt, rfl⟩, Finset.card_map]
  exact (Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
    (Finset.card_range i.1)

private theorem apply_orderEmbOfFin_stayTimes_succ {n : ℕ} (hn : 1 ≤ n)
    {w : Fin (n + 1) → ℕ} (hw : IsBusBirthTrajectory n w) (hw1 : w ⟨1, by omega⟩ = 1)
    (i : Fin #(stayTimes w)) :
    w ((stayTimes w).orderEmbOfFin rfl i).succ =
      ((stayTimes w).orderEmbOfFin rfl i).1 - i.1 ∧
      w ((stayTimes w).orderEmbOfFin rfl i).succ + (i.1 + 1) =
        ((stayTimes w).orderEmbOfFin rfl i).1 + 1 := by
  set e := (stayTimes w).orderEmbOfFin rfl
  have hm_mem : e i ∈ stayTimes w := Finset.orderEmbOfFin_mem (stayTimes w) rfl i
  have hsum := add_card_stayTimes_lt hn hw hw1 (by omega : 1 ≤ (e i).1 + 1) (e i).2
  rw [filter_lt_succ_of_mem hm_mem, Finset.card_insert_of_notMem (by simp),
    card_filter_lt_orderEmbOfFin] at hsum
  change w (e i).succ + (i.1 + 1) = (e i).1 + 1 at hsum
  exact ⟨by omega, hsum⟩

/-- Synchronized pure-birth monotonicity of `firstLonelyFactor`: for `1 ≤ n` and birth trajectories
`u, v` passing through `1` at time `1` with `u ≤ v`, `firstLonelyFactor u ≤ firstLonelyFactor v`. -/
theorem firstLonelyFactor_mono {n : ℕ} (hn : 1 ≤ n) {u v : Fin (n + 1) → ℕ}
    (hu : IsBusBirthTrajectory n u) (hv : IsBusBirthTrajectory n v)
    (hu1 : u ⟨1, by omega⟩ = 1) (hv1 : v ⟨1, by omega⟩ = 1)
    (huv : ∀ m : Fin (n + 1), u m ≤ v m) :
    firstLonelyFactor u ≤ firstLonelyFactor v := by
  have htot_u : u (Fin.last n) + #(stayTimes u) = n := by
    have h := add_card_stayTimes_lt hn hu hu1 hn le_rfl
    rwa [Finset.filter_true_of_mem fun m _ ↦ m.2] at h
  have htot_v : v (Fin.last n) + #(stayTimes v) = n := by
    have h := add_card_stayTimes_lt hn hv hv1 hn le_rfl
    rwa [Finset.filter_true_of_mem fun m _ ↦ m.2] at h
  have hcard_le : #(stayTimes v) ≤ #(stayTimes u) := by have := huv (Fin.last n); omega
  set su := (stayTimes u).orderEmbOfFin rfl; set tv := (stayTimes v).orderEmbOfFin rfl
  have hpos_le : ∀ j : Fin #(stayTimes v),
      (su ⟨j.1, lt_of_lt_of_le j.2 hcard_le⟩).1 ≤ (tv j).1 := fun j ↦ by
    by_contra hgt
    have hcard_u : #((stayTimes u).filter fun m : Fin n ↦ m.1 < (tv j).1 + 1) ≤ j.1 :=
      (Finset.card_le_card (s := (stayTimes u).filter fun m : Fin n ↦ m.1 < (tv j).1 + 1)
        (t := (stayTimes u).filter fun m : Fin n ↦ m.1 < (su ⟨j.1, lt_of_lt_of_le j.2 hcard_le⟩).1)
        fun m hm ↦ by
          obtain ⟨hms, _⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_filter.mpr ⟨hms, by omega⟩).trans_eq
        (card_filter_lt_orderEmbOfFin (stayTimes u) ⟨j.1, lt_of_lt_of_le j.2 hcard_le⟩)
    have hsum_u := add_card_stayTimes_lt hn hu hu1 (by omega : 1 ≤ (tv j).1 + 1) (tv j).2
    change u (tv j).succ + #((stayTimes u).filter fun m : Fin n ↦ m.1 < (tv j).1 + 1) =
      (tv j).1 + 1 at hsum_u
    have hsum_v := (apply_orderEmbOfFin_stayTimes_succ hn hv hv1 j).2
    change v (tv j).succ + (j.1 + 1) = (tv j).1 + 1 at hsum_v
    have := huv (tv j).succ; omega
  rw [show firstLonelyFactor u = ∏ i : Fin #(stayTimes u), (1 - 1 / (u (su i).succ : ℝ)) by
      have hp := Finset.prod_map Finset.univ su.toEmbedding (fun m ↦ 1 - 1 / (u m.succ : ℝ))
      rwa [Finset.map_orderEmbOfFin_univ (stayTimes u) rfl] at hp,
    show firstLonelyFactor v = ∏ j : Fin #(stayTimes v), (1 - 1 / (v (tv j).succ : ℝ)) by
      have hp := Finset.prod_map Finset.univ tv.toEmbedding (fun m ↦ 1 - 1 / (v m.succ : ℝ))
      rwa [Finset.map_orderEmbOfFin_univ (stayTimes v) rfl] at hp]
  have hfac_u_01 : ∀ i : Fin #(stayTimes u),
      0 ≤ 1 - 1 / (u (su i).succ : ℝ) ∧ 1 - 1 / (u (su i).succ : ℝ) ≤ 1 := fun i ↦ by
    have hm_mem : su i ∈ stayTimes u := Finset.orderEmbOfFin_mem (stayTimes u) rfl i
    have h1 : 1 ≤ u (su i).succ :=
      (mem_stayTimes.mp hm_mem).2 ▸ hu.2.2 (su i) (mem_stayTimes.mp hm_mem).1
    have hdiv : 1 / (u (su i).succ : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast h1) (by positivity)
    have hpos : (0 : ℝ) ≤ 1 / (u (su i).succ : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  let S₁ := Finset.univ.filter fun i : Fin #(stayTimes u) ↦ i.1 < #(stayTimes v)
  refine (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ S₁)
    (fun i _ ↦ (hfac_u_01 i).1) (fun i _ _ ↦ (hfac_u_01 i).2)).trans ?_
  rw [show ∏ i ∈ S₁, (1 - 1 / (u (su i).succ : ℝ)) =
      ∏ j : Fin #(stayTimes v), (1 - 1 / (u (su ⟨j.1, lt_of_lt_of_le j.2 hcard_le⟩).succ : ℝ)) from
    (Finset.prod_bij (fun j _ ↦ ⟨j.1, lt_of_lt_of_le j.2 hcard_le⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm]
  refine Finset.prod_le_prod₀ (fun j _ ↦ (hfac_u_01 _).1) fun j _ ↦ ?_
  let i : Fin #(stayTimes u) := ⟨j.1, lt_of_lt_of_le j.2 hcard_le⟩
  have hm : su i ∈ stayTimes u := Finset.orderEmbOfFin_mem (stayTimes u) rfl i
  have hu_pos : 1 ≤ u (su i).succ := (mem_stayTimes.mp hm).2 ▸ hu.2.2 (su i) (mem_stayTimes.mp hm).1
  have huv_val : u (su i).succ ≤ v (tv j).succ := by
    rw [(apply_orderEmbOfFin_stayTimes_succ hn hu hu1 i).1,
      (apply_orderEmbOfFin_stayTimes_succ hn hv hv1 j).1]
    exact Nat.sub_le_sub_right (hpos_le j) j.1
  have hdiv : 1 / (v (tv j).succ : ℝ) ≤ 1 / (u (su i).succ : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast huv_val)
  linarith
/-- `firstLonelyFactor` is monotone on bus birth trajectories passing through `1` at time `1`. -/
theorem monotoneOn_firstLonelyFactor {n : ℕ} (hn : 1 ≤ n) :
    MonotoneOn (firstLonelyFactor (n := n))
      {u : Fin (n + 1) → ℕ | IsBusBirthTrajectory n u ∧ u ⟨1, by omega⟩ = 1} :=
  fun _ ⟨hu, hu1⟩ _ ⟨hv, hv1⟩ huv ↦ firstLonelyFactor_mono hn hu hv hu1 hv1 huv

/-! ### Conditional Markov law of `tildeL` and monotone-difference trajectory coupling -/

/-- One-step conditional Markov transition measure of `lonelyCount` from state `L` when the
nonempty-bus count moves from `a` to `b`. -/
noncomputable def condLonelyStep (a b L : ℕ) : Measure ℕ :=
  if b = a + 1 then Measure.dirac (L + 1)
  else if 1 ≤ a ∧ L ≤ a then ENNReal.ofReal ((L : ℝ) / (a : ℝ)) • Measure.dirac (L - 1) +
    ENNReal.ofReal (1 - (L : ℝ) / (a : ℝ)) • Measure.dirac L else Measure.dirac L
theorem condLonelyStep_def (a b L : ℕ) : condLonelyStep a b L =
    if b = a + 1 then Measure.dirac (L + 1)
    else if 1 ≤ a ∧ L ≤ a then ENNReal.ofReal ((L : ℝ) / (a : ℝ)) • Measure.dirac (L - 1) +
      ENNReal.ofReal (1 - (L : ℝ) / (a : ℝ)) • Measure.dirac L else Measure.dirac L := rfl

/-- `condLonelyStep a b L` is always a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_condLonelyStep (a b L : ℕ) :
    IsProbabilityMeasure (condLonelyStep a b L) := by
  rw [condLonelyStep_def]; split_ifs with _ hstay
  · infer_instance
  · refine ⟨?_⟩; obtain ⟨ha, hLa⟩ := hstay
    have h0 : 0 ≤ (L : ℝ) / (a : ℝ) := by positivity
    have h1 : (L : ℝ) / (a : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hLa) (by positivity)
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  · infer_instance
/-- Typeclass instance for `IsProbabilityMeasure (condLonelyStep a b L)`. -/
instance instIsProbabilityMeasureCondLonelyStep (a b L : ℕ) :
    IsProbabilityMeasure (condLonelyStep a b L) := isProbabilityMeasure_condLonelyStep a b L

/-- Explicit Markov trajectory law on `Fin (n + 1) → ℕ` describing the conditional distribution of
`tildeLPath l n` given `tildeNPath l n = u`. -/
noncomputable def condLonelyLaw : (n : ℕ) → (Fin (n + 1) → ℕ) → Measure (Fin (n + 1) → ℕ)
  | 0, _ => Measure.dirac (fun _ : Fin 1 ↦ 0)
  | k + 1, u => (condLonelyLaw k (u ∘ Fin.castSucc)).bind fun x ↦
      (condLonelyStep (u (Fin.last k).castSucc) (u (Fin.last (k + 1))) (x (Fin.last k))).map
        (Fin.snoc (α := fun _ ↦ ℕ) x)
@[simp] theorem condLonelyLaw_zero (u : Fin 1 → ℕ) :
    condLonelyLaw 0 u = Measure.dirac (fun _ : Fin 1 ↦ 0) := rfl
theorem condLonelyLaw_succ (k : ℕ) (u : Fin (k + 2) → ℕ) :
    condLonelyLaw (k + 1) u = (condLonelyLaw k (u ∘ Fin.castSucc)).bind fun x ↦
      (condLonelyStep (u (Fin.last k).castSucc) (u (Fin.last (k + 1))) (x (Fin.last k))).map
        (Fin.snoc (α := fun _ ↦ ℕ) x) := rfl

/-- For every `n` and every `u : Fin (n + 1) → ℕ`, `condLonelyLaw n u` is a probability measure. -/
theorem isProbabilityMeasure_condLonelyLaw (n : ℕ) (u : Fin (n + 1) → ℕ) :
    IsProbabilityMeasure (condLonelyLaw n u) := by
  induction n with
  | zero => rw [condLonelyLaw_zero]; infer_instance
  | succ k ih =>
    let _ := ih (u ∘ Fin.castSucc); refine ⟨?_⟩
    rw [condLonelyLaw_succ,
      Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    have h1 : ∀ x : Fin (k + 1) → ℕ,
        ((condLonelyStep (u (Fin.last k).castSucc) (u (Fin.last (k + 1))) (x (Fin.last k))).map
          (Fin.snoc (α := fun _ ↦ ℕ) x)) Set.univ = 1 := fun x ↦ by
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; exact measure_univ
    simp_rw [h1, lintegral_one, measure_univ]
/-- Typeclass instance for `IsProbabilityMeasure (condLonelyLaw n u)`. -/
instance instIsProbabilityMeasureCondLonelyLaw (n : ℕ) (u : Fin (n + 1) → ℕ) :
    IsProbabilityMeasure (condLonelyLaw n u) := isProbabilityMeasure_condLonelyLaw n u
/-- `condLonelyLaw n` is measurable as a kernel from `Fin (n + 1) → ℕ` to measures. -/
@[fun_prop] theorem measurable_condLonelyLaw (n : ℕ) : Measurable (condLonelyLaw n) :=
  Measurable.of_discrete

private theorem condLonelyLaw_succ_singleton (k : ℕ) (u : Fin (k + 2) → ℕ)
    (x : Fin (k + 1) → ℕ) (L' : ℕ) :
    condLonelyLaw (k + 1) u {Fin.snoc (α := fun _ ↦ ℕ) x L'} =
      condLonelyLaw k (u ∘ Fin.castSucc) {x} *
        condLonelyStep (u (Fin.last k).castSucc) (u (Fin.last (k + 1))) (x (Fin.last k)) {L'} := by
  rw [condLonelyLaw_succ,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  have hpre : ∀ y : Fin (k + 1) → ℕ,
      ((condLonelyStep (u (Fin.last k).castSucc) (u (Fin.last (k + 1))) (y (Fin.last k))).map
        (Fin.snoc (α := fun _ ↦ ℕ) y)) {Fin.snoc (α := fun _ ↦ ℕ) x L'} =
        Set.indicator ({x} : Set (Fin (k + 1) → ℕ)) (fun _ ↦
          condLonelyStep (u (Fin.last k).castSucc) (u (Fin.last (k + 1)))
            (x (Fin.last k)) {L'}) y := fun y ↦ by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    by_cases hyx : y = x
    · subst hyx
      rw [show (Fin.snoc (α := fun _ ↦ ℕ) y) ⁻¹' {Fin.snoc (α := fun _ ↦ ℕ) y L'} = {L'} by
          ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨fun h ↦ by simpa using congrFun h (Fin.last (k + 1)), fun h ↦ h ▸ rfl⟩,
        Set.indicator_of_mem (Set.mem_singleton y)]
    · rw [show (Fin.snoc (α := fun _ ↦ ℕ) y) ⁻¹' {Fin.snoc (α := fun _ ↦ ℕ) x L'} = ∅ by
          ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          exact fun h ↦ hyx (funext fun i ↦ by simpa using congrFun h i.castSucc),
        measure_empty, Set.indicator_of_notMem (by simpa using hyx)]
  simp_rw [hpre]; rw [lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
    Measure.restrict_apply_univ, mul_comm]

private theorem sum_ite_const_dirac {α : Type*} (S : Finset α) (f : α → ℕ) (a L' : ℕ) (c : ℝ≥0∞)
    (hf : ∀ x ∈ S, f x = a) :
    (∑ x ∈ S, if f x = L' then c else 0) = (#S : ℝ≥0∞) * c * Measure.dirac a {L'} := by
  have hc : ∀ x ∈ S, (if f x = L' then c else 0) = c * Measure.dirac a {L'} := fun x hx ↦ by
    rw [hf x hx]; by_cases h : a = L'
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_assoc]
private theorem sum_step_lonelyCount_eq_condLonelyStep {l n : ℕ} {u : Fin (n + 1) → ℕ}
    (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) (m : Fin n)
    {pref : Fin m.1 → Fin l} (hcons : IsConsistentBusPrefix l n u m.2.le pref) (L' : ℕ) :
    (∑ b : Fin l,
        if lonelyCount l (m.1 + 1) (m.1 + 1) (snocPref pref b) = L' then
          (((noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}])[|
            {ω : BusConfig l n | ∀ i : Fin m.1, ω (Fin.castLE m.2.le i) = pref i}])
            {ω : BusConfig l n | busChoice l n m ω = b}
        else 0) =
      condLonelyStep (u m.castSucc) (u m.succ) (lonelyCount l m.1 m.1 pref) {L'} := by
  classical
  set L := lonelyCount l m.1 m.1 pref
  let O : Finset (Fin l) := Finset.univ.image pref
  let g : Fin l → ℕ := fun b ↦ lonelyCount l (m.1 + 1) (m.1 + 1) (snocPref pref b)
  have hstep := (isBusBirthTrajectory_of_noEmptyProb_ne_zero hu).1.2.1 m
  have hO_card : #O = u m.castSucc := card_image_pref_eq_of_consistent hcons
  have hcm_pos := busCompletionCount_pos hu m.2.le
  have hrec : busCompletionCount l n u m.1 =
      (if u m.succ = u m.castSucc then u m.castSucc else l - u m.castSucc) *
        busCompletionCount l n u (m.1 + 1) := busCompletionCount_of_lt l m.2 u
  have hocc_snoc : ∀ b : Fin l, occupiedBuses l (m.1 + 1) m.1 (snocPref pref b) = O := fun b ↦ by
    rw [occupiedBuses_eq_of_prefix (Nat.le_succ m.1) le_rfl (snocPref_castSucc pref b),
      occupiedBuses_self]
  have hbusOcc_snoc : ∀ b c : Fin l,
      busOccupancy l (m.1 + 1) m.1 (snocPref pref b) c = busOccupancy l m.1 m.1 pref c :=
    fun b c ↦ busOccupancy_eq_of_prefix (Nat.le_succ m.1) le_rfl (snocPref_castSucc pref b) c
  have hL_snoc : ∀ b : Fin l, lonelyCount l (m.1 + 1) m.1 (snocPref pref b) = L :=
    fun b ↦ lonelyCount_eq_of_prefix (Nat.le_succ m.1) le_rfl (snocPref_castSucc pref b)
  have htop : ∀ b : Fin l, snocPref pref b ⟨m.1, Nat.lt_succ_self m.1⟩ = b := snocPref_last pref
  simp_rw [noEmptyProb_cond_step_ennreal hu m hcons]
  by_cases hstay : u m.succ = u m.castSucc
  · simp only [hstay, ↓reduceIte] at hrec ⊢
    let O₁ : Finset (Fin l) := Finset.univ.filter fun b : Fin l ↦ busOccupancy l m.1 m.1 pref b = 1
    have hO₁_sub : O₁ ⊆ O := fun b hb ↦ by
      have hb1 := (Finset.mem_filter.mp hb).2
      have hmem : b ∈ occupiedBuses l m.1 m.1 pref :=
        busOccupancy_pos_iff_mem_occupiedBuses.mp (by omega)
      rwa [occupiedBuses_self] at hmem
    have ha1 : 1 ≤ u m.castSucc := Nat.pos_of_mul_pos_right (hrec ▸ hcm_pos)
    have hO₁_card : #O₁ = L := (lonelyCount_eq_card_busOccupancy_eq_one l m.1 m.1 pref).symm
    have hLa : L ≤ u m.castSucc := hO₁_card ▸ hO_card ▸ Finset.card_le_card hO₁_sub
    rw [Finset.sum_congr rfl fun b _ ↦ (show
          (if g b = L' then if b ∈ O then 1 / (u m.castSucc : ℝ≥0∞) else 0 else 0) =
          if b ∈ O then if g b = L' then 1 / (u m.castSucc : ℝ≥0∞) else 0 else 0 by
        split_ifs <;> rfl), Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.sum_filter_add_sum_filter_not O (· ∈ O₁),
      show O.filter (· ∈ O₁) = O₁ from
        Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hO₁_sub),
      show O.filter (· ∉ O₁) = O \ O₁ by ext x; simp,
      sum_ite_const_dirac O₁ g (L - 1) L' _ (fun b hb1 ↦ by
        dsimp only [g]
        have h1 : busOccupancy l (m.1 + 1) m.1 (snocPref pref b)
            (snocPref pref b ⟨m.1, Nat.lt_succ_self m.1⟩) = 1 := by
          rw [htop, hbusOcc_snoc]; exact (Finset.mem_filter.mp hb1).2
        rw [lonelyCount_succ_of_busOccupancy_eq_one (Nat.lt_succ_self m.1) h1, hL_snoc]),
      sum_ite_const_dirac (O \ O₁) g L L' _ (fun b hb2 ↦ by
        dsimp only [g]; obtain ⟨hbO, hb1⟩ := Finset.mem_sdiff.mp hb2
        have hpos : 0 < busOccupancy l m.1 m.1 pref b := by
          rw [busOccupancy_pos_iff_mem_occupiedBuses, occupiedBuses_self]; exact hbO
        have hne1 : busOccupancy l m.1 m.1 pref b ≠ 1 :=
          fun h ↦ hb1 (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
        have h2 : 2 ≤ busOccupancy l (m.1 + 1) m.1 (snocPref pref b)
            (snocPref pref b ⟨m.1, Nat.lt_succ_self m.1⟩) := by rw [htop, hbusOcc_snoc]; omega
        rw [lonelyCount_succ_of_two_le_busOccupancy (Nat.lt_succ_self m.1) h2, hL_snoc]),
      hO₁_card, Finset.card_sdiff_of_subset hO₁_sub, hO₁_card, hO_card, condLonelyStep_def]
    have hne_add : u m.castSucc ≠ u m.castSucc + 1 := by omega
    simp only [hne_add, ↓reduceIte, ha1, hLa, and_self, add_apply, smul_apply, smul_eq_mul]
    rw [show (L : ℝ≥0∞) * (1 / (u m.castSucc : ℝ≥0∞)) =
          ENNReal.ofReal ((L : ℝ) / (u m.castSucc : ℝ)) by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast, mul_one_div],
      show ((u m.castSucc - L : ℕ) : ℝ≥0∞) * (1 / (u m.castSucc : ℝ≥0∞)) =
          ENNReal.ofReal (1 - (L : ℝ) / (u m.castSucc : ℝ)) by
        rw [show 1 - (L : ℝ) / (u m.castSucc : ℝ) =
            ((u m.castSucc - L : ℕ) : ℝ) / (u m.castSucc : ℝ) by
              rw [Nat.cast_sub hLa, sub_div, div_self (by positivity)],
          ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast, mul_one_div]]
  · simp only [hstay, ↓reduceIte] at hrec ⊢
    have hgrow : u m.succ = u m.castSucc + 1 := by omega
    have hsub_pos : 0 < l - u m.castSucc := Nat.pos_of_mul_pos_right (hrec ▸ hcm_pos)
    rw [Finset.sum_congr rfl fun b _ ↦ (show
          (if g b = L' then if b ∈ O then 0 else 1 / ((l - u m.castSucc : ℕ) : ℝ≥0∞) else 0) =
          if b ∈ Oᶜ then if g b = L' then 1 / ((l - u m.castSucc : ℕ) : ℝ≥0∞) else 0 else 0 by
        by_cases hb : b ∈ O
        · have hnc : b ∉ Oᶜ := by simp [hb]
          split_ifs <;> rfl
        · have hc : b ∈ Oᶜ := Finset.mem_compl.mpr hb
          split_ifs <;> rfl),
      Finset.sum_ite_mem, Finset.univ_inter,
      sum_ite_const_dirac Oᶜ g (L + 1) L' _ (fun b hbc ↦ by
        dsimp only [g]
        have hnotMem : snocPref pref b ⟨m.1, Nat.lt_succ_self m.1⟩ ∉
            occupiedBuses l (m.1 + 1) m.1 (snocPref pref b) := by
          rw [htop, hocc_snoc]; exact Finset.mem_compl.mp hbc
        rw [lonelyCount_succ_of_notMem_occupiedBuses (Nat.lt_succ_self m.1) hnotMem, hL_snoc]),
      Finset.card_compl, Fintype.card_fin, hO_card, mul_one_div,
      ENNReal.div_self (Nat.cast_ne_zero.mpr hsub_pos.ne') (ENNReal.natCast_ne_top _),
      one_mul, condLonelyStep_def]
    simp only [hgrow, ↓reduceIte]

/-- Conditional `tildeLPath` law theorem: for any reachable trajectory `u` with
`noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0`,
`((noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}]).map (tildeLPath l n) = condLonelyLaw n u`. -/
theorem noEmptyProb_cond_map_tildeLPath {l n : ℕ}
    {u : Fin (n + 1) → ℕ} (hu : noEmptyProb l n (tildeNPath l n ⁻¹' {u}) ≠ 0) :
    ((noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}]).map (tildeLPath l n) = condLonelyLaw n u := by
  classical
  set Q := (noEmptyProb l n)[|tildeNPath l n ⁻¹' {u}] with hQ_def
  let _ := isProbabilityMeasure_noEmptyProb_cond_tildeNPath hu
  have htrunc : ∀ (r : ℕ) (hr : r ≤ n),
      Q.map (fun (ω : BusConfig l n) (j : Fin (r + 1)) ↦ lonelyCount l n j.1 ω) =
        condLonelyLaw r (fun j ↦ u (Fin.castLE (Nat.add_le_add_right hr 1) j)) := by
    intro r; induction r with
    | zero =>
      intro _
      have hconst : (fun (ω : BusConfig l n) (j : Fin 1) ↦ lonelyCount l n j.1 ω) = fun _ _ ↦ 0 :=
        funext fun _ ↦ funext fun j ↦ by
          rw [(Subsingleton.elim j 0 : j = 0), Fin.val_zero, lonelyCount_zero]
      rw [hconst, condLonelyLaw_zero, Measure.map_const, measure_univ, one_smul]
    | succ r ih =>
      intro hr1; have hr : r ≤ n := Nat.le_of_succ_le hr1
      let Xr : BusConfig l n → (Fin (r + 1) → ℕ) := fun ω j ↦ lonelyCount l n j.1 ω
      let Xr1 : BusConfig l n → (Fin (r + 2) → ℕ) := fun ω j ↦ lonelyCount l n j.1 ω
      let ur1 : Fin (r + 2) → ℕ := fun j ↦ u (Fin.castLE (Nat.add_le_add_right hr1 1) j)
      let proj : BusConfig l n → (Fin r → Fin l) := fun ω i ↦ ω (Fin.castLE hr i)
      refine Measure.ext_of_singleton fun y ↦ ?_
      let x : Fin (r + 1) → ℕ := y ∘ Fin.castSucc
      let L' : ℕ := y (Fin.last (r + 1))
      rw [show y = Fin.snoc (α := fun _ ↦ ℕ) x L' from
          funext (Fin.lastCases (by simp [L']) (fun i ↦ by simp [x])),
        condLonelyLaw_succ_singleton r ur1 x L',
        show ur1 ∘ Fin.castSucc = fun j ↦ u (Fin.castLE (Nat.add_le_add_right hr 1) j) from rfl,
        ← ih hr, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      let Pcons : Finset (Fin r → Fin l) := Finset.univ.filter fun pref ↦
        IsConsistentBusPrefix l n u hr pref ∧ (fun j : Fin (r + 1) ↦ lonelyCount l r j.1 pref) = x
      have hQ_supp : ∀ (A : Set (BusConfig l n)), A ⊆ Xr ⁻¹' {x} →
          Q A = ∑ pref ∈ Pcons, Q (proj ⁻¹' {pref} ∩ A) := fun A hA ↦ by
        have hdisj : ((Finset.univ : Finset (Fin r → Fin l)) : Set _).PairwiseDisjoint
            (fun pref ↦ proj ⁻¹' {pref} ∩ A) :=
          fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
        conv_lhs => rw [show A = ⋃ pref ∈ (Finset.univ : Finset (Fin r → Fin l)),
          proj ⁻¹' {pref} ∩ A by ext ω; simp]
        rw [measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
          ← Finset.sum_subset (Finset.subset_univ Pcons)]
        intro pref _ hnot
        let sB : Finset (BusConfig l n) := Finset.univ.filter (· ∈ proj ⁻¹' {pref} ∩ A)
        rw [hQ_def, show proj ⁻¹' {pref} ∩ A = (sB : Set (BusConfig l n)) by ext ω; simp [sB],
          noEmptyProb_cond_tildeNPath_apply_finset hu sB,
          show (Finset.univ.filter fun ω : BusConfig l n ↦ tildeNPath l n ω = u ∧ ω ∈ sB) = ∅ by
            rw [Finset.filter_eq_empty_iff]; intro ω _ ⟨hωu, hωs⟩
            obtain ⟨hωp, hωA⟩ := (Finset.mem_filter.mp hωs).2; apply hnot
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_, funext fun j ↦ ?_⟩
            · rw [← nonemptyBusCount_eq_of_prefix hr (Nat.le_of_lt_succ j.2) (congrFun hωp)]
              simpa [tildeNPath_apply, tildeN_apply] using
                congrFun hωu (Fin.castLE (Nat.add_le_add_right hr 1) j)
            · rw [← lonelyCount_eq_of_prefix hr (Nat.le_of_lt_succ j.2) (congrFun hωp)]
              exact congrFun (hA hωA) j,
          Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
      have hsub_C : ∀ pref ∈ Pcons, proj ⁻¹' {pref} ⊆ Xr ⁻¹' {x} := fun pref hpref ω hω ↦ by
        ext j; change lonelyCount l n j.1 ω = x j
        rw [lonelyCount_eq_of_prefix hr (Nat.le_of_lt_succ j.2) (congrFun hω)]
        exact congrFun (Finset.mem_filter.mp hpref).2.2 j
      rw [show Xr1 ⁻¹' {Fin.snoc (α := fun _ ↦ ℕ) x L'} =
            Xr ⁻¹' {x} ∩ {ω | lonelyCount l n (r + 1) ω = L'} by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
            Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_succ']
          have hc : ∀ j : Fin (r + 1),
              Xr1 ω j.castSucc = Fin.snoc (α := fun _ ↦ ℕ) x L' j.castSucc ↔ Xr ω j = x j :=
            fun j ↦ by rw [Fin.snoc_castSucc]; rfl
          have hl' : Xr1 ω (Fin.last (r + 1)) = Fin.snoc (α := fun _ ↦ ℕ) x L' (Fin.last (r + 1)) ↔
              lonelyCount l n (r + 1) ω = L' := by rw [Fin.snoc_last]; rfl
          simp only [hc, hl'],
        hQ_supp _ Set.inter_subset_left, hQ_supp (Xr ⁻¹' {x}) Subset.rfl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun pref hpref ↦ ?_
      obtain ⟨hcons, hpx⟩ := (Finset.mem_filter.mp hpref).2
      rw [← Set.inter_assoc, Set.inter_eq_self_of_subset_left (hsub_C pref hpref),
        show proj ⁻¹' {pref} = {ω : BusConfig l n | ∀ i : Fin r, ω (Fin.castLE hr i) = pref i} by
          ext ω; simp [proj, funext_iff]]
      let m : Fin n := ⟨r, hr1⟩
      let Cpref : Set (BusConfig l n) := {ω | ∀ i : Fin r, ω (Fin.castLE hr i) = pref i}
      rw [show condLonelyStep (ur1 (Fin.last r).castSucc) (ur1 (Fin.last (r + 1)))
            (x (Fin.last r)) {L'} =
            condLonelyStep (u m.castSucc) (u m.succ) (lonelyCount l m.1 m.1 pref) {L'} by
          rw [← congrFun hpx (Fin.last r)]; rfl,
        ← sum_step_lonelyCount_eq_condLonelyStep hu m hcons L', Finset.mul_sum]
      change Q (Cpref ∩ {ω | lonelyCount l n (r + 1) ω = L'}) = _
      rw [show Cpref ∩ {ω : BusConfig l n | lonelyCount l n (r + 1) ω = L'} =
            ⋃ b : Fin l, if lonelyCount l (m.1 + 1) (m.1 + 1) (snocPref pref b) = L' then
              Cpref ∩ {ω | busChoice l n m ω = b} else ∅ by
          ext ω; simp only [Cpref, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
            busChoice_apply]
          refine ⟨fun ⟨hωp, hωL⟩ ↦ ⟨ω m, ?_⟩, fun ⟨b, hb⟩ ↦ ?_⟩
          · have hp1 := (forall_prefix_snocPref_iff m.2 pref (ω m) ω).mpr ⟨hωp, rfl⟩
            simp only [(lonelyCount_eq_of_prefix m.2 le_rfl hp1).symm.trans hωL, ↓reduceIte]
            exact ⟨hωp, rfl⟩
          · by_cases hL1 : lonelyCount l (m.1 + 1) (m.1 + 1) (snocPref pref b) = L'
            · simp only [hL1, ↓reduceIte] at hb
              exact ⟨hb.1, (lonelyCount_eq_of_prefix m.2 le_rfl
                ((forall_prefix_snocPref_iff m.2 pref b ω).mpr hb)).trans hL1⟩
            · simp [hL1] at hb,
        measure_iUnion (fun b₁ b₂ hne ↦ by
          change Disjoint (if _ then _ else _) (if _ then _ else _)
          split_ifs
          · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
          · exact disjoint_bot_right
          · exact disjoint_bot_left
          · exact disjoint_bot_left) (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs
      · have hQC_ne : Q Cpref ≠ 0 := noEmptyProb_cond_tildeNPath_prefix_ne_zero hu hr hcons
        change Q (Cpref ∩ {ω | busChoice l n m ω = b}) =
          Q Cpref * (Q[|Cpref]) {ω | busChoice l n m ω = b}
        rw [cond_apply (μ := Q) MeasurableSet.of_discrete, ← mul_assoc,
          ENNReal.mul_inv_cancel hQC_ne (measure_ne_top Q _), one_mul]
      · simp
  exact htrunc n le_rfl

/-- Disintegration identity: for all `l` and `n`,
`(noEmptyProb l n).map (tildeLPath l n) = ((noEmptyProb l n).map (tildeNPath l n)).bind
(condLonelyLaw n)`. -/
theorem noEmptyProb_map_tildeLPath_eq_bind (l n : ℕ) :
    (noEmptyProb l n).map (tildeLPath l n) =
      ((noEmptyProb l n).map (tildeNPath l n)).bind (condLonelyLaw n) := by
  classical
  set μ := noEmptyProb l n with hμ_def; set X := tildeNPath l n with hX_def
  let Y := tildeLPath l n; let U := (Finset.univ.image X).filter fun u ↦ μ (X ⁻¹' {u}) ≠ 0
  ext A hA
  rw [Measure.map_apply (measurable_tildeLPath l n) hA,
    Measure.bind_apply hA (measurable_condLonelyLaw n).aemeasurable,
    lintegral_map Measurable.of_discrete (measurable_tildeNPath l n)]
  have hlhs : μ (Y ⁻¹' A) = ∑ u ∈ U, μ (X ⁻¹' {u}) * condLonelyLaw n u A := by
    rw [measure_eq_sum_image_preimage μ X (Y ⁻¹' A)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_ne : μ (X ⁻¹' {u}) ≠ 0 := (Finset.mem_filter.mp hu).2; rw [hμ_def, hX_def] at hu_ne ⊢
    rw [← noEmptyProb_cond_map_tildeLPath hu_ne,
      Measure.map_apply (measurable_tildeLPath l n) hA, cond_apply MeasurableSet.of_discrete,
      ← mul_assoc, ENNReal.mul_inv_cancel hu_ne (measure_ne_top _ _), one_mul]
  have hrhs : (∫⁻ ω, condLonelyLaw n (X ω) A ∂μ) =
      ∑ u ∈ U, μ (X ⁻¹' {u}) * condLonelyLaw n u A := by
    rw [lintegral_fintype, ← Finset.sum_fiberwise_of_maps_to
      (fun ω (_ : ω ∈ Finset.univ) ↦ Finset.mem_image_of_mem X (Finset.mem_univ ω))]
    have hfib : ∀ u ∈ Finset.univ.image X,
        (∑ ω ∈ Finset.univ.filter (fun ω ↦ X ω = u), condLonelyLaw n (X ω) A * μ {ω}) =
          μ (X ⁻¹' {u}) * condLonelyLaw n u A := fun u _ ↦ by
      rw [Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2, mul_comm],
        ← Finset.sum_mul, sum_measure_singleton_filter μ X u]
    rw [Finset.sum_congr rfl hfib,
      ← Finset.sum_subset (Finset.filter_subset (fun u ↦ μ (X ⁻¹' {u}) ≠ 0) _)]
    intro u huI huU; rw [show μ (X ⁻¹' {u}) = 0 by simpa [U, huI] using huU, zero_mul]
  exact hlhs.trans hrhs.symm

/-- Synchronized one-step coupling of `condLonelyStep v₀ v₁ A` and `condLonelyStep u₀ u₁ B`. -/
noncomputable def condLonelyStepCoupling (v₀ v₁ u₀ u₁ A B : ℕ) : Measure (ℕ × ℕ) :=
  if v₁ ≠ v₀ + 1 ∧ u₁ ≠ u₀ + 1 ∧ A = B ∧ 1 ≤ u₀ ∧ u₀ ≤ v₀ ∧ A ≤ u₀ then
    ENNReal.ofReal ((A : ℝ) / (v₀ : ℝ)) • Measure.dirac (A - 1, A - 1) +
      ENNReal.ofReal ((A : ℝ) / (u₀ : ℝ) - (A : ℝ) / (v₀ : ℝ)) • Measure.dirac (A, A - 1) +
      ENNReal.ofReal (1 - (A : ℝ) / (u₀ : ℝ)) • Measure.dirac (A, A)
  else (condLonelyStep v₀ v₁ A).prod (condLonelyStep u₀ u₁ B)

private theorem isCoupling_condLonelyStepCoupling (v₀ v₁ u₀ u₁ A B : ℕ) :
    TauCeti.IsCoupling (condLonelyStepCoupling v₀ v₁ u₀ u₁ A B)
      (condLonelyStep v₀ v₁ A) (condLonelyStep u₀ u₁ B) := by
  rw [condLonelyStepCoupling]; split_ifs with hsync
  · obtain ⟨hv_ne, hu_ne, rfl, hu0, huv, hAu⟩ := hsync
    have hv0 : 1 ≤ v₀ := hu0.trans huv; have hAv : A ≤ v₀ := hAu.trans huv
    let pv : ℝ := (A : ℝ) / (v₀ : ℝ); let pu : ℝ := (A : ℝ) / (u₀ : ℝ)
    have hpv_nonneg : 0 ≤ pv := by positivity
    have hpu_le : pu ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hAu) (by positivity)
    have hpvu : pv ≤ pu :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast huv)
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst,
        Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst, condLonelyStep_def]
      simp only [hv_ne, ↓reduceIte, hv0, hAv, and_self]
      rw [add_assoc, ← add_smul, ← ENNReal.ofReal_add (by linarith) (by linarith),
        show pu - pv + (1 - pu) = 1 - pv by ring]
    · rw [Measure.snd, Measure.map_add _ _ measurable_snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd,
        Measure.map_dirac' measurable_snd, Measure.map_dirac' measurable_snd, condLonelyStep_def]
      simp only [hu_ne, ↓reduceIte, hu0, hAu, and_self]
      rw [← add_smul, ← ENNReal.ofReal_add hpv_nonneg (by linarith),
        show pv + (pu - pv) = pu by ring]
  · exact ⟨by simp [Measure.fst], by simp [Measure.snd]⟩

/-- Explicit Markov trajectory coupling of `condLonelyLaw n v` and `condLonelyLaw n u`. -/
noncomputable def condLonelyCoupling : (n : ℕ) → (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) →
    Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ))
  | 0, _, _ => Measure.dirac (fun _ : Fin 1 ↦ 0, fun _ : Fin 1 ↦ 0)
  | k + 1, v, u => (condLonelyCoupling k (v ∘ Fin.castSucc) (u ∘ Fin.castSucc)).bind fun z ↦
      (condLonelyStepCoupling (v (Fin.last k).castSucc) (v (Fin.last (k + 1)))
        (u (Fin.last k).castSucc) (u (Fin.last (k + 1))) (z.1 (Fin.last k)) (z.2 (Fin.last k))).map
        (fun p : ℕ × ℕ ↦ (Fin.snoc (α := fun _ ↦ ℕ) z.1 p.1, Fin.snoc (α := fun _ ↦ ℕ) z.2 p.2))
@[simp] theorem condLonelyCoupling_zero (v u : Fin 1 → ℕ) :
    condLonelyCoupling 0 v u = Measure.dirac (fun _ : Fin 1 ↦ 0, fun _ : Fin 1 ↦ 0) := rfl
theorem condLonelyCoupling_succ (k : ℕ) (v u : Fin (k + 2) → ℕ) :
    condLonelyCoupling (k + 1) v u =
      (condLonelyCoupling k (v ∘ Fin.castSucc) (u ∘ Fin.castSucc)).bind fun z ↦
        (condLonelyStepCoupling (v (Fin.last k).castSucc) (v (Fin.last (k + 1)))
          (u (Fin.last k).castSucc) (u (Fin.last (k + 1)))
          (z.1 (Fin.last k)) (z.2 (Fin.last k))).map (fun p : ℕ × ℕ ↦
            (Fin.snoc (α := fun _ ↦ ℕ) z.1 p.1, Fin.snoc (α := fun _ ↦ ℕ) z.2 p.2)) := rfl

/-- `condLonelyCoupling n v u` is always a coupling of `condLonelyLaw n v` and
`condLonelyLaw n u`. -/
theorem isCoupling_condLonelyCoupling (n : ℕ) (v u : Fin (n + 1) → ℕ) :
    TauCeti.IsCoupling (condLonelyCoupling n v u) (condLonelyLaw n v) (condLonelyLaw n u) := by
  induction n with
  | zero =>
    rw [condLonelyCoupling_zero, condLonelyLaw_zero, condLonelyLaw_zero]
    exact ⟨by rw [Measure.fst, Measure.map_dirac' measurable_fst],
      by rw [Measure.snd, Measure.map_dirac' measurable_snd]⟩
  | succ k ih =>
    have hih := ih (v ∘ Fin.castSucc) (u ∘ Fin.castSucc); refine ⟨?_, ?_⟩
    · rw [Measure.fst, condLonelyCoupling_succ, condLonelyLaw_succ,
        Measure.map_bind Measurable.of_discrete.aemeasurable measurable_fst.aemeasurable,
        ← hih.fst_eq, Measure.fst,
        Measure.bind_map measurable_fst.aemeasurable Measurable.of_discrete.aemeasurable]
      refine congrArg _ (funext fun z ↦ ?_)
      have hs := isCoupling_condLonelyStepCoupling (v (Fin.last k).castSucc) (v (Fin.last (k + 1)))
        (u (Fin.last k).castSucc) (u (Fin.last (k + 1))) (z.1 (Fin.last k)) (z.2 (Fin.last k))
      rw [Measure.map_map measurable_fst Measurable.of_discrete, ← hs.fst_eq, Measure.fst,
        Measure.map_map Measurable.of_discrete measurable_fst]; rfl
    · rw [Measure.snd, condLonelyCoupling_succ, condLonelyLaw_succ,
        Measure.map_bind Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable,
        ← hih.snd_eq, Measure.snd,
        Measure.bind_map measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable]
      refine congrArg _ (funext fun z ↦ ?_)
      have hs := isCoupling_condLonelyStepCoupling (v (Fin.last k).castSucc) (v (Fin.last (k + 1)))
        (u (Fin.last k).castSucc) (u (Fin.last (k + 1))) (z.1 (Fin.last k)) (z.2 (Fin.last k))
      rw [Measure.map_map measurable_snd Measurable.of_discrete, ← hs.snd_eq, Measure.snd,
        Measure.map_map Measurable.of_discrete measurable_snd]; rfl

/-- `condLonelyCoupling n v u` is always a probability measure. -/
theorem isProbabilityMeasure_condLonelyCoupling (n : ℕ) (v u : Fin (n + 1) → ℕ) :
    IsProbabilityMeasure (condLonelyCoupling n v u) :=
  (isCoupling_condLonelyCoupling n v u).isProbabilityMeasure
/-- Typeclass instance for `IsProbabilityMeasure (condLonelyCoupling n v u)`. -/
instance instIsProbabilityMeasureCondLonelyCoupling (n : ℕ) (v u : Fin (n + 1) → ℕ) :
    IsProbabilityMeasure (condLonelyCoupling n v u) := isProbabilityMeasure_condLonelyCoupling n v u
/-- `condLonelyCoupling n` is jointly measurable in the trajectory pair `(v, u)`. -/
@[fun_prop] theorem measurable_condLonelyCoupling (n : ℕ) :
    Measurable fun p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) ↦
      condLonelyCoupling n p.1 p.2 := Measurable.of_discrete

private theorem ae_add_of_ae {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {p : α → Prop}
    (hμ : ∀ᵐ x ∂μ, p x) (hν : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂(μ + ν), p x := by
  rw [ae_iff] at hμ hν ⊢; rw [add_apply, hμ, hν, add_zero]
private theorem ae_smul_dirac {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (c : ℝ≥0∞) (a : α) {p : α → Prop} (ha : p a) : ∀ᵐ x ∂(c • Measure.dirac a), p x := by
  rw [ae_iff, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_of_notMem (by simpa using ha), mul_zero]
private theorem ae_condLonelyStep_of_ne_add_one {a b L : ℕ} (hb : b ≠ a + 1) :
    ∀ᵐ L' ∂(condLonelyStep a b L), L - 1 ≤ L' ∧ L' ≤ L := by
  rw [condLonelyStep_def]; simp only [hb, ↓reduceIte]; split_ifs
  · exact ae_add_of_ae (ae_smul_dirac _ _ (by omega)) (ae_smul_dirac _ _ (by omega))
  · rw [ae_dirac_iff MeasurableSet.of_discrete]; omega

private theorem ae_condLonelyStepCoupling_inv {v₀ v₁ u₀ u₁ A B : ℕ}
    (hv_step : v₀ ≤ v₁ ∧ v₁ ≤ v₀ + 1) (hu_step : u₀ ≤ u₁ ∧ u₁ ≤ u₀ + 1)
    (huv0 : u₀ ≤ v₀) (huv1 : u₁ ≤ v₁) (hdiff : v₀ - u₀ ≤ v₁ - u₁)
    (hBA : B ≤ A) (hAv : A ≤ v₀) (hBu : B ≤ u₀) :
    ∀ᵐ p ∂(condLonelyStepCoupling v₀ v₁ u₀ u₁ A B), p.2 ≤ p.1 ∧ p.1 ≤ v₁ ∧ p.2 ≤ u₁ := by
  rw [condLonelyStepCoupling]; split_ifs with hsync
  · exact ae_add_of_ae (ae_add_of_ae
        (ae_smul_dirac _ _ (show A - 1 ≤ A - 1 ∧ A - 1 ≤ v₁ ∧ A - 1 ≤ u₁ by omega))
        (ae_smul_dirac _ _ (show A - 1 ≤ A ∧ A ≤ v₁ ∧ A - 1 ≤ u₁ by omega)))
      (ae_smul_dirac _ _ (show A ≤ A ∧ A ≤ v₁ ∧ A ≤ u₁ by omega))
  · rw [Measure.ae_prod_iff_ae_ae MeasurableSet.of_discrete]; by_cases hv1 : v₁ = v₀ + 1
    · rw [show condLonelyStep v₀ v₁ A = Measure.dirac (A + 1) by
          rw [condLonelyStep_def]; simp only [hv1, ↓reduceIte],
        ae_dirac_iff MeasurableSet.of_discrete]
      by_cases hu1 : u₁ = u₀ + 1
      · rw [show condLonelyStep u₀ u₁ B = Measure.dirac (B + 1) by
          rw [condLonelyStep_def]; simp only [hu1, ↓reduceIte],
          ae_dirac_iff MeasurableSet.of_discrete]; omega
      · filter_upwards [ae_condLonelyStep_of_ne_add_one hu1] with _ _; omega
    · have hu1 : u₁ ≠ u₀ + 1 := by omega
      rcases eq_or_ne u₀ 0 with hu0_z | hu0_nz
      · filter_upwards [ae_condLonelyStep_of_ne_add_one hv1] with _ _
        rw [show condLonelyStep u₀ u₁ B = Measure.dirac 0 by
          rw [condLonelyStep_def]; simp [hu0_z, show u₁ ≠ 1 by omega, show B = 0 by omega],
          ae_dirac_iff MeasurableSet.of_discrete]; omega
      · have hAB_ne : A ≠ B := fun hAB ↦ hsync ⟨hv1, hu1, hAB, by omega, huv0, hAB ▸ hBu⟩
        filter_upwards [ae_condLonelyStep_of_ne_add_one hv1] with _ _
        filter_upwards [ae_condLonelyStep_of_ne_add_one hu1] with _ _; omega
private theorem ae_condLonelyCoupling_inv {n : ℕ} {v u : Fin (n + 1) → ℕ}
    (hv0 : v 0 = 0) (hu0 : u 0 = 0)
    (hv_step : ∀ m : Fin n, v m.castSucc ≤ v m.succ ∧ v m.succ ≤ v m.castSucc + 1)
    (hu_step : ∀ m : Fin n, u m.castSucc ≤ u m.succ ∧ u m.succ ≤ u m.castSucc + 1)
    (huv : ∀ m : Fin (n + 1), u m ≤ v m) (hdiff : Monotone (fun m : Fin (n + 1) ↦ v m - u m)) :
    ∀ᵐ z ∂(condLonelyCoupling n v u),
      ∀ m : Fin (n + 1), z.2 m ≤ z.1 m ∧ z.1 m ≤ v m ∧ z.2 m ≤ u m := by
  induction n with
  | zero =>
    rw [condLonelyCoupling_zero, ae_dirac_iff MeasurableSet.of_discrete]
    intro m; rw [(Fin.ext (by have := m.2; omega) : m = 0)]; simp [hv0, hu0]
  | succ k ih =>
    have hih := ih hv0 hu0 (fun m ↦ hv_step m.castSucc) (fun m ↦ hu_step m.castSucc)
      (fun m ↦ huv m.castSucc) (fun a b hab ↦ hdiff (Fin.castSucc_le_castSucc_iff.mpr hab))
    rw [condLonelyCoupling_succ, ae_iff,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      lintegral_eq_zero_iff Measurable.of_discrete]
    filter_upwards [hih] with z hz
    change ((condLonelyStepCoupling _ _ _ _ _ _).map _) _ = 0; rw [← ae_iff]
    refine (ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete).mpr ?_
    have hz_last := hz (Fin.last k)
    filter_upwards [ae_condLonelyStepCoupling_inv (hv_step (Fin.last k)) (hu_step (Fin.last k))
      (huv (Fin.last k).castSucc) (huv (Fin.last (k + 1)))
      (hdiff (Fin.castSucc_le_succ (Fin.last k))) hz_last.1 hz_last.2.1 hz_last.2.2] with p hp
    exact Fin.lastCases (by simpa using hp) (fun i ↦ by simpa using hz i)

/-- Almost-sure coordinatewise dominance under `condLonelyCoupling` when `u ≤ v` and
`Monotone (v - u)`. -/
theorem ae_le_condLonelyCoupling {n : ℕ} {v u : Fin (n + 1) → ℕ}
    (hv : IsBusBirthTrajectory n v) (hu : IsBusBirthTrajectory n u)
    (huv : ∀ m : Fin (n + 1), u m ≤ v m) (hdiff : Monotone (fun m : Fin (n + 1) ↦ v m - u m)) :
    ∀ᵐ z ∂(condLonelyCoupling n v u), ∀ m : Fin (n + 1), z.2 m ≤ z.1 m := by
  filter_upwards [ae_condLonelyCoupling_inv hv.1 hu.1 hv.2.1 hu.2.1 huv hdiff] with z hz m
  exact (hz m).1
/-- Existence of an ordered pathwise coupling between `condLonelyLaw n v` and `condLonelyLaw n u`
when `v, u` are bus birth trajectories with `u ≤ v` and `Monotone (v - u)`. -/
theorem exists_condLonelyCoupling {n : ℕ} {v u : Fin (n + 1) → ℕ}
    (hv : IsBusBirthTrajectory n v) (hu : IsBusBirthTrajectory n u)
    (huv : ∀ m : Fin (n + 1), u m ≤ v m) (hdiff : Monotone (fun m : Fin (n + 1) ↦ v m - u m)) :
    ∃ π : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)),
      TauCeti.IsCoupling π (condLonelyLaw n v) (condLonelyLaw n u) ∧
        ∀ᵐ z ∂π, ∀ m : Fin (n + 1), z.2 m ≤ z.1 m :=
  ⟨condLonelyCoupling n v u, isCoupling_condLonelyCoupling n v u,
    ae_le_condLonelyCoupling hv hu huv hdiff⟩
/-- Binding any coupling `π` of trajectory laws `μ` and `ν` against `condLonelyCoupling n` yields a
coupling of `μ.bind (condLonelyLaw n)` and `ν.bind (condLonelyLaw n)`. -/
theorem isCoupling_bind_condLonelyCoupling {n : ℕ}
    {π : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ))}
    {μ ν : Measure (Fin (n + 1) → ℕ)} (hπ : TauCeti.IsCoupling π μ ν) :
    TauCeti.IsCoupling (π.bind fun p ↦ condLonelyCoupling n p.1 p.2)
      (μ.bind (condLonelyLaw n)) (ν.bind (condLonelyLaw n)) :=
  ⟨by rw [Measure.fst,
        Measure.map_bind (measurable_condLonelyCoupling n).aemeasurable measurable_fst.aemeasurable,
        ← hπ.fst_eq, Measure.fst,
        Measure.bind_map measurable_fst.aemeasurable (measurable_condLonelyLaw n).aemeasurable]
      exact congrArg _ (funext fun p ↦ (isCoupling_condLonelyCoupling n p.1 p.2).fst_eq),
   by rw [Measure.snd,
        Measure.map_bind (measurable_condLonelyCoupling n).aemeasurable measurable_snd.aemeasurable,
        ← hπ.snd_eq, Measure.snd,
        Measure.bind_map measurable_snd.aemeasurable (measurable_condLonelyLaw n).aemeasurable]
      exact congrArg _ (funext fun p ↦ (isCoupling_condLonelyCoupling n p.1 p.2).snd_eq)⟩

/-! ### Stirling ratio formula for the first passenger travelling alone (Appendix A.2) -/

/-- Exact count of surjective `k`-bus configurations (`1 ≤ k ≤ n`) where passenger `0` travels
alone: `k! * (n - 1).stirlingSecond (k - 1)`. -/
theorem card_filter_noEmptyEvent_inter_firstPassengerLonelyEvent {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    #(Finset.univ.filter fun ω : BusConfig k n ↦
        ω ∈ noEmptyEvent k n ∧ ω ∈ firstPassengerLonelyEvent k n) =
      k.factorial * (n - 1).stirlingSecond (k - 1) := by
  have hn : 1 ≤ n := hk.trans hkn
  let S := Finset.univ.filter fun ω : BusConfig k n ↦
    ω ∈ noEmptyEvent k n ∧ ω ∈ firstPassengerLonelyEvent k n
  rw [show #S = ∑ x, #(S.filter fun ω ↦ ω ⟨0, hn⟩ = x) from
    Finset.card_eq_sum_card_fiberwise (fun ω (_ : ω ∈ S) ↦ Finset.mem_univ (ω ⟨0, hn⟩))]
  have hdom : Fintype.card {v : Fin n // 0 < v.1} = n - 1 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun v : Fin n ↦ 0 < v.1) =
      Finset.univ.erase ⟨0, hn⟩ by ext v; simp [Fin.ext_iff]; omega,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hfib : ∀ b : Fin k, #(S.filter fun ω ↦ ω ⟨0, hn⟩ = b) =
      (k - 1).factorial * (n - 1).stirlingSecond (k - 1) := fun b ↦ by
    have hcod : Fintype.card {c : Fin k // c ≠ b} = k - 1 := by
      rw [Fintype.card_subtype, show (Finset.univ.filter fun c : Fin k ↦ c ≠ b) =
        Finset.univ.erase b by ext c; simp,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [show #(S.filter fun ω ↦ ω ⟨0, hn⟩ = b) =
          #(Finset.univ.filter fun f : {v : Fin n // 0 < v.1} → {c : Fin k // c ≠ b} ↦
            Function.Surjective f) by
        rw [Finset.filter_filter]
        refine Finset.card_bij
          (fun ω hω (v : {v : Fin n // 0 < v.1}) ↦ ⟨ω v.1, by
            obtain ⟨⟨_, hlon⟩, hω0⟩ := (Finset.mem_filter.mp hω).2
            exact fun hvb ↦ hlon ⟨0, hn⟩ v.1 rfl v.2 (hω0.trans hvb.symm)⟩)
          (fun ω hω ↦ ?_) (fun ω₁ hω₁ ω₂ hω₂ heq ↦ ?_) (fun f hf ↦ ?_)
        · obtain ⟨⟨hsurj, _⟩, hω0⟩ := (Finset.mem_filter.mp hω).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨c, hcb⟩ ↦ ?_⟩
          obtain ⟨u, rfl⟩ := mem_noEmptyEvent_iff_surjective.mp hsurj c
          exact ⟨⟨u, Nat.pos_of_ne_zero fun hu0 ↦ hcb ((Fin.ext hu0 : u = ⟨0, hn⟩) ▸ hω0)⟩,
            Subtype.ext rfl⟩
        · funext u; by_cases hu : 0 < u.1
          · exact congrArg Subtype.val (congrFun heq ⟨u, hu⟩)
          · rw [(Fin.ext (Nat.eq_zero_of_not_pos hu) : u = ⟨0, hn⟩),
              (Finset.mem_filter.mp hω₁).2.2, (Finset.mem_filter.mp hω₂).2.2]
        · have hfsurj := (Finset.mem_filter.mp hf).2
          let ω : BusConfig k n := fun u ↦ if h : 0 < u.1 then (f ⟨u, h⟩).1 else b
          have hω0 : ω ⟨0, hn⟩ = b := by simp [ω]
          refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨mem_noEmptyEvent_iff_surjective.mpr fun c ↦ if hcb : c = b then ⟨⟨0, hn⟩, hcb ▸ hω0⟩
              else let ⟨⟨v, hv⟩, hfv⟩ := hfsurj ⟨c, hcb⟩
                ⟨v, by simp only [ω, hv, ↓reduceDIte]; exact congrArg Subtype.val hfv⟩,
            mem_firstPassengerLonelyEvent_iff.mpr fun u v hu0 hv0 ↦ by
              rw [(Fin.ext hu0 : u = ⟨0, hn⟩), hω0]
              simp only [ω, hv0, ↓reduceDIte]; exact (f ⟨v, hv0⟩).2.symm⟩, hω0⟩,
            by ext ⟨v, hv⟩; simp [ω, hv]⟩, Finset.card_filter_surjective, hcod, hdom]
  simp_rw [hfib]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← mul_assoc, Nat.mul_factorial_pred (by omega)]

/-- Stirling ratio identity (Appendix A.2, line 744): for `1 ≤ k ≤ n`,
`(noEmptyProb k n).real (firstPassengerLonelyEvent k n) = S(n - 1, k - 1) / S(n, k)`. -/
theorem noEmptyProb_real_firstPassengerLonely_eq_stirlingSecond_div {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) : (noEmptyProb k n).real (firstPassengerLonelyEvent k n) =
      ((n - 1).stirlingSecond (k - 1) : ℝ) / (n.stirlingSecond k : ℝ) := by
  rw [noEmptyProb_real_apply hk hkn (firstPassengerLonelyEvent k n),
    card_filter_noEmptyEvent_inter_firstPassengerLonelyEvent hk hkn, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity : (k.factorial : ℝ) ≠ 0)]

end Papers.arxiv_2501_05758
