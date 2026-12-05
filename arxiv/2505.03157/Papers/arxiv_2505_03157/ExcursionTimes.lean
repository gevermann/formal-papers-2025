module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2505_03157.LyapunovHitting
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Excursion Stopping Times, Cycle Decomposition, and Strong Markov Integrals

Formalizes the strict post-stopping-time hitting operator `hittingStrictAfter`, the alternating
excursion stopping times `T_i` (`excursionExit`) and `Γ_i` (`excursionReturn`), the excursion count
`N` (`excursionCount`), the deterministic cycle decomposition `(17)` (`\eqref{eq215}`), stopping-
time measurability, and the Strong Markov Lebesgue integral identities used in Theorem 1 from
Section 2 (`lines 374–390`) of `main.tex` (`arXiv:2505.03157`).

## Main declarations

* `Papers.«arxiv-2505.03157».hittingStrictAfter`: first hitting time of `B` strictly after `σ`.
* `Papers.«arxiv-2505.03157».excursionPair`, `Papers.«arxiv-2505.03157».excursionReturn`,
  `Papers.«arxiv-2505.03157».excursionExit`, `Papers.«arxiv-2505.03157».excursionCount`:
  alternating excursion times `Γ_i`, `T_i`, and excursion count `N`.
* `Papers.«arxiv-2505.03157».cycleCostSum`, `Papers.«arxiv-2505.03157».excursionCostSum`:
  nonnegative `ℝ≥0∞`-valued cycle and single-excursion cost sums.
* `Papers.«arxiv-2505.03157».eq215_cycle_decomposition`,
  `Papers.«arxiv-2505.03157».eq215_cycle_decomposition_excursionCount`: equation `(17)`.
* `Papers.«arxiv-2505.03157».isStoppingTime_excursionReturn`,
  `Papers.«arxiv-2505.03157».isStoppingTime_excursionExit`,
  `Papers.«arxiv-2505.03157».measurableSet_lt_of_isStoppingTime`,
  `Papers.«arxiv-2505.03157».setLIntegral_stoppedValue_shift_iterate`,
  `Papers.«arxiv-2505.03157».setLIntegral_shift_iterate`: filtration measurability and Strong
  Markov `lintegral` identities.

## Source correspondence

* Section 2 (`lines 374–390`) and equation `(17)` (`\eqref{eq215}`) of
  `main.tex` (`arXiv:2505.03157`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2505_03157

section ExcursionTimes

variable {S : Type*}

/-- Non-`⊤` characterization in `WithTop ℕ` in terms of `Nat.cast`. -/
theorem withTop_ne_top_iff_exists_natCast {x : WithTop ℕ} :
    x ≠ ⊤ ↔ ∃ n : ℕ, x = (n : WithTop ℕ) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
    exact ⟨n, hn.symm.trans (Nat.cast_withTop n).symm⟩
  · rintro ⟨n, rfl⟩
    rw [Nat.cast_withTop]
    exact WithTop.coe_ne_top

private lemma hittingAfter_le_natCast_iff (B : Set S) (k n : ℕ) (ω : ℕ → S) :
    hittingAfter (fun j ω ↦ ω j) B k ω ≤ (n : WithTop ℕ) ↔ ∃ j ∈ Set.Icc k n, ω j ∈ B := by
  rw [Nat.cast_withTop, hittingAfter_le_iff]

/-- Lower bound `(k : WithTop ℕ) ≤ hittingAfter (fun j ω ↦ ω j) B k ω`. -/
theorem natCast_le_hittingAfter (B : Set S) (k : ℕ) (ω : ℕ → S) :
    (k : WithTop ℕ) ≤ hittingAfter (fun j ω ↦ ω j) B k ω := by
  rw [Nat.cast_withTop]
  exact le_hittingAfter ω

/-- First hitting time of `B` strictly after a random time `σ` (returning `⊤` if `σ ω = ⊤`). -/
noncomputable def hittingStrictAfter (B : Set S) (σ : (ℕ → S) → WithTop ℕ) (ω : ℕ → S) :
    WithTop ℕ :=
  match σ ω with
  | ⊤ => ⊤
  | (m : ℕ) => hittingAfter (fun k ω ↦ ω k) B (m + 1) ω

/-- `hittingStrictAfter B σ ω = ⊤` when `σ ω = ⊤`. -/
@[simp]
theorem hittingStrictAfter_of_eq_top (B : Set S) (σ : (ℕ → S) → WithTop ℕ) {ω : ℕ → S}
    (h : σ ω = ⊤) : hittingStrictAfter B σ ω = ⊤ := by
  simp [hittingStrictAfter, h]

/-- `hittingStrictAfter B σ ω` when `σ ω = (m : WithTop ℕ)`. -/
theorem hittingStrictAfter_of_eq_coe (B : Set S) (σ : (ℕ → S) → WithTop ℕ) {ω : ℕ → S} {m : ℕ}
    (h : σ ω = (m : WithTop ℕ)) :
    hittingStrictAfter B σ ω = hittingAfter (fun k ω ↦ ω k) B (m + 1) ω := by
  rw [Nat.cast_withTop] at h
  simp [hittingStrictAfter, h]

/-- Characterization of `hittingStrictAfter B σ ω ≤ (n : WithTop ℕ)`. -/
theorem hittingStrictAfter_le_coe_iff (B : Set S) (σ : (ℕ → S) → WithTop ℕ) (n : ℕ) (ω : ℕ → S) :
    hittingStrictAfter B σ ω ≤ (n : WithTop ℕ) ↔
      ∃ m < n, σ ω = (m : WithTop ℕ) ∧ ∃ k ∈ Set.Icc (m + 1) n, ω k ∈ B := by
  rcases eq_or_ne (σ ω) ⊤ with htop | hne
  · simp [htop]
  · obtain ⟨m, hm⟩ := withTop_ne_top_iff_exists_natCast.mp hne
    rw [hittingStrictAfter_of_eq_coe B σ hm, hittingAfter_le_natCast_iff]
    refine ⟨fun ⟨k, hk, hB⟩ ↦ ⟨m, by have := hk.1; have := hk.2; omega, hm, k, hk, hB⟩, ?_⟩
    rintro ⟨m', _, hm', k, hk, hB⟩
    have hmm : m = m' := Nat.cast_inj.mp (hm.symm.trans hm')
    subst hmm
    exact ⟨k, hk, hB⟩

/-- `σ ω ≤ hittingStrictAfter B σ ω` everywhere. -/
theorem le_hittingStrictAfter (B : Set S) (σ : (ℕ → S) → WithTop ℕ) (ω : ℕ → S) :
    σ ω ≤ hittingStrictAfter B σ ω := by
  rcases eq_or_ne (σ ω) ⊤ with htop | hne
  · simp [htop]
  · obtain ⟨m, hm⟩ := withTop_ne_top_iff_exists_natCast.mp hne
    rw [hittingStrictAfter_of_eq_coe B σ hm, hm]
    exact (Nat.cast_le.mpr (Nat.le_succ m)).trans (natCast_le_hittingAfter B (m + 1) ω)

/-- `σ ω < hittingStrictAfter B σ ω` whenever `σ ω ≠ ⊤`. -/
theorem lt_hittingStrictAfter_of_ne_top (B : Set S) (σ : (ℕ → S) → WithTop ℕ) {ω : ℕ → S}
    (h : σ ω ≠ ⊤) : σ ω < hittingStrictAfter B σ ω := by
  obtain ⟨m, hm⟩ := withTop_ne_top_iff_exists_natCast.mp h
  rw [hittingStrictAfter_of_eq_coe B σ hm, hm]
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) (natCast_le_hittingAfter B (m + 1) ω)

/-- At a finite value `hittingStrictAfter B σ ω = m`, `ω m ∈ B`. -/
theorem apply_mem_of_hittingStrictAfter_eq {B : Set S} {σ : (ℕ → S) → WithTop ℕ} {ω : ℕ → S}
    {m : ℕ} (hm : hittingStrictAfter B σ ω = (m : WithTop ℕ)) : ω m ∈ B := by
  rcases eq_or_ne (σ ω) ⊤ with htop | hne
  · rw [hittingStrictAfter_of_eq_top B σ htop, Nat.cast_withTop] at hm
    exact absurd hm WithTop.top_ne_coe
  · obtain ⟨k, hk⟩ := withTop_ne_top_iff_exists_natCast.mp hne
    rw [hittingStrictAfter_of_eq_coe B σ hk] at hm
    have hne' : hittingAfter (fun j ω ↦ ω j) B (k + 1) ω ≠ ⊤ := by
      rw [hm, Nat.cast_withTop]; exact WithTop.coe_ne_top
    have hmem := hittingAfter_mem_set_of_ne_top hne'
    have hu : (hittingAfter (fun j ω ↦ ω j) B (k + 1) ω).untopA = m := by
      rw [hm, Nat.cast_withTop]; rfl
    rwa [hu] at hmem

/-- Shift formula for `hittingAfter` starting from `m + 1`. -/
theorem hittingAfter_succ_eq_add_shift (B : Set S) (m : ℕ) (ω : ℕ → S) :
    hittingAfter (fun k ω ↦ ω k) B (m + 1) ω =
      (m : WithTop ℕ) + hittingAfter (fun k ω ↦ ω k) B 1 ((shift S)^[m] ω) := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (hittingAfter (fun k ω ↦ ω k) B 1 ((shift S)^[m] ω)) ⊤ with htop | hne
    · simp [htop]
    · obtain ⟨k, hk⟩ := withTop_ne_top_iff_exists_natCast.mp hne
      have hmem := hittingAfter_mem_set_of_ne_top hne
      have hu : (hittingAfter (fun j ω ↦ ω j) B 1 ((shift S)^[m] ω)).untopA = k := by
        rw [hk, Nat.cast_withTop]; rfl
      rw [hu, shift_iterate_apply] at hmem
      have hk1 : 1 ≤ k := Nat.cast_le.mp (hk ▸ natCast_le_hittingAfter B 1 ((shift S)^[m] ω))
      rw [hk, ← Nat.cast_add, hittingAfter_le_natCast_iff]
      exact ⟨m + k, ⟨by omega, le_rfl⟩, by rwa [Nat.add_comm] at hmem⟩
  · rcases eq_or_ne (hittingAfter (fun k ω ↦ ω k) B (m + 1) ω) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨n, hn⟩ := withTop_ne_top_iff_exists_natCast.mp hne
      have hmem := hittingAfter_mem_set_of_ne_top hne
      have hu : (hittingAfter (fun j ω ↦ ω j) B (m + 1) ω).untopA = n := by
        rw [hn, Nat.cast_withTop]; rfl
      rw [hu] at hmem
      have hmn : m + 1 ≤ n := Nat.cast_le.mp (hn ▸ natCast_le_hittingAfter B (m + 1) ω)
      have hle : hittingAfter (fun j ω ↦ ω j) B 1 ((shift S)^[m] ω) ≤
          ((n - m : ℕ) : WithTop ℕ) := by
        rw [hittingAfter_le_natCast_iff]
        refine ⟨n - m, ⟨by omega, le_rfl⟩, ?_⟩
        rw [shift_iterate_apply, Nat.sub_add_cancel (by omega)]
        exact hmem
      rw [hn]
      have hadd := add_le_add_left hle (m : WithTop ℕ)
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), add_comm] at hadd
      exact hadd

/-- When `ω 0 ∉ B`, `hittingAfter X B 1 ω = hitTime B ω`. -/
theorem hittingAfter_one_eq_hitTime {B : Set S} {ω : ℕ → S} (h0 : ω 0 ∉ B) :
    hittingAfter (fun k ω ↦ ω k) B 1 ω = hitTime B ω := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (hitTime B ω) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨n, hn⟩ := withTop_ne_top_iff_exists_natCast.mp hne
      have hne' : hittingAfter (fun j ω ↦ ω j) B 0 ω ≠ ⊤ := hitTime_def B ▸ hne
      have hmem := hittingAfter_mem_set_of_ne_top hne'
      have hu : (hittingAfter (fun j ω ↦ ω j) B 0 ω).untopA = n := by
        rw [← hitTime_def, hn, Nat.cast_withTop]; rfl
      rw [hu] at hmem
      have hn1 : 1 ≤ n := by
        rcases n with _ | n
        · exact absurd hmem h0
        · omega
      rw [hn, hittingAfter_le_natCast_iff]
      exact ⟨n, ⟨hn1, le_rfl⟩, hmem⟩
  · rcases eq_or_ne (hittingAfter (fun k ω ↦ ω k) B 1 ω) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨n, hn⟩ := withTop_ne_top_iff_exists_natCast.mp hne
      have hmem := hittingAfter_mem_set_of_ne_top hne
      have hu : (hittingAfter (fun j ω ↦ ω j) B 1 ω).untopA = n := by
        rw [hn, Nat.cast_withTop]; rfl
      rw [hu] at hmem
      rw [hn, hitTime_def, hittingAfter_le_natCast_iff]
      exact ⟨n, ⟨Nat.zero_le _, le_rfl⟩, hmem⟩

/-- Shift formula for `returnTime z`: if `m < returnTime z ω`, then
`returnTime z ω = m + returnTime z ((shift S)^[m] ω)`. -/
theorem returnTime_eq_add_shift {z : S} {m : ℕ} {ω : ℕ → S}
    (hm : (m : WithTop ℕ) < returnTime z ω) :
    returnTime z ω = (m : WithTop ℕ) + returnTime z ((shift S)^[m] ω) := by
  rw [returnTime_def, ← hittingAfter_succ_eq_add_shift]
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (hittingAfter (fun k ω ↦ ω k) {z} (m + 1) ω) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨n, hn⟩ := withTop_ne_top_iff_exists_natCast.mp hne
      have hmem := hittingAfter_mem_set_of_ne_top hne
      have hu : (hittingAfter (fun j ω ↦ ω j) {z} (m + 1) ω).untopA = n := by
        rw [hn, Nat.cast_withTop]; rfl
      rw [hu] at hmem
      have hmn : m + 1 ≤ n := Nat.cast_le.mp (hn ▸ natCast_le_hittingAfter {z} (m + 1) ω)
      rw [hn, hittingAfter_le_natCast_iff]
      exact ⟨n, ⟨by omega, le_rfl⟩, hmem⟩
  · rcases eq_or_ne (hittingAfter (fun k ω ↦ ω k) {z} 1 ω) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨n, hn⟩ := withTop_ne_top_iff_exists_natCast.mp hne
      have hlt : m < n := Nat.cast_lt.mp (by rw [← hn, ← returnTime_def]; exact hm)
      have hmem := hittingAfter_mem_set_of_ne_top hne
      have hu : (hittingAfter (fun j ω ↦ ω j) {z} 1 ω).untopA = n := by
        rw [hn, Nat.cast_withTop]; rfl
      rw [hu] at hmem
      rw [hn, hittingAfter_le_natCast_iff]
      exact ⟨n, ⟨by omega, le_rfl⟩, hmem⟩

/-- Recursive pair `(Γ_i, T_{i+1})` of excursion return and exit times:
`(Γ_0, T_1) = (0, exitTime A)`, `Γ_{i+1} = inf {n > T_{i+1} : X_n ∈ K}`,
`T_{i+2} = inf {n > Γ_{i+1} : X_n ∈ Aᶜ}`. -/
noncomputable def excursionPair (A K : Set S) :
    ℕ → ((ℕ → S) → WithTop ℕ) × ((ℕ → S) → WithTop ℕ)
  | 0 => (fun _ ↦ (0 : WithTop ℕ), exitTime A)
  | i + 1 =>
    let γ := hittingStrictAfter K (excursionPair A K i).2
    (γ, hittingStrictAfter Aᶜ γ)

/-- Excursion return time `Γ_i` into `K` (`Γ_0 = 0`, `Γ_i = inf {n > T_i : X_n ∈ K}`). -/
noncomputable def excursionReturn (A K : Set S) (i : ℕ) : (ℕ → S) → WithTop ℕ :=
  (excursionPair A K i).1

/-- Excursion exit time `T_i` out of `A` (`T_0 = 0`, `T_1 = exitTime A`,
`T_{i+1} = inf {n > Γ_i : X_n ∈ Aᶜ}` for `i ≥ 1`). -/
noncomputable def excursionExit (A K : Set S) : ℕ → (ℕ → S) → WithTop ℕ
  | 0 => fun _ ↦ (0 : WithTop ℕ)
  | i + 1 => (excursionPair A K i).2

/-- `Γ_0 = 0`. -/
@[simp]
theorem excursionReturn_zero (A K : Set S) (ω : ℕ → S) : excursionReturn A K 0 ω = 0 := rfl

/-- `T_1 = exitTime A`. -/
@[simp]
theorem excursionExit_one (A K : Set S) (ω : ℕ → S) :
    excursionExit A K 1 ω = exitTime A ω := rfl

/-- `Γ_1 = hittingStrictAfter K (exitTime A)`. -/
theorem excursionReturn_one (A K : Set S) :
    excursionReturn A K 1 = hittingStrictAfter K (exitTime A) := rfl

/-- `Γ_{i+1} = hittingStrictAfter K T_{i+1}`. -/
theorem excursionReturn_succ (A K : Set S) (i : ℕ) :
    excursionReturn A K (i + 1) = hittingStrictAfter K (excursionExit A K (i + 1)) := rfl

/-- `T_{i+2} = hittingStrictAfter Aᶜ Γ_{i+1}`. -/
theorem excursionExit_succ_succ (A K : Set S) (i : ℕ) :
    excursionExit A K (i + 2) = hittingStrictAfter Aᶜ (excursionReturn A K (i + 1)) := rfl

/-- `Γ_i ≤ T_{i+1}` everywhere. -/
theorem excursionReturn_le_excursionExit_succ (A K : Set S) (i : ℕ) (ω : ℕ → S) :
    excursionReturn A K i ω ≤ excursionExit A K (i + 1) ω := by
  cases i with
  | zero => exact bot_le
  | succ i => exact le_hittingStrictAfter Aᶜ (excursionReturn A K (i + 1)) ω

/-- `T_{i+1} ≤ Γ_{i+1}` everywhere. -/
theorem excursionExit_succ_le_excursionReturn_succ (A K : Set S) (i : ℕ) (ω : ℕ → S) :
    excursionExit A K (i + 1) ω ≤ excursionReturn A K (i + 1) ω :=
  le_hittingStrictAfter K (excursionExit A K (i + 1)) ω

/-- Monotonicity `Γ_i ≤ Γ_{i+1}`. -/
theorem excursionReturn_le_succ (A K : Set S) (i : ℕ) (ω : ℕ → S) :
    excursionReturn A K i ω ≤ excursionReturn A K (i + 1) ω :=
  (excursionReturn_le_excursionExit_succ A K i ω).trans
    (excursionExit_succ_le_excursionReturn_succ A K i ω)

/-- `Γ_i` is monotone in `i`. -/
theorem monotone_excursionReturn (A K : Set S) (ω : ℕ → S) :
    Monotone (fun i ↦ excursionReturn A K i ω) :=
  monotone_nat_of_le_succ fun i ↦ excursionReturn_le_succ A K i ω

/-- Strict growth: whenever `Γ_i ω ≠ ⊤`, `Γ_i ω < Γ_{i+1} ω`. -/
theorem excursionReturn_lt_succ_of_ne_top (A K : Set S) (i : ℕ) {ω : ℕ → S}
    (h : excursionReturn A K i ω ≠ ⊤) :
    excursionReturn A K i ω < excursionReturn A K (i + 1) ω := by
  by_cases hT : excursionExit A K (i + 1) ω = ⊤
  · rw [excursionReturn_succ, hittingStrictAfter_of_eq_top K _ hT]
    exact lt_top_iff_ne_top.mpr h
  · exact lt_of_le_of_lt (excursionReturn_le_excursionExit_succ A K i ω)
      (lt_hittingStrictAfter_of_ne_top K (excursionExit A K (i + 1)) hT)

/-- Linear growth lower bound: `(i : WithTop ℕ) ≤ Γ_i ω` for all `i : ℕ`. -/
theorem coe_le_excursionReturn (A K : Set S) (i : ℕ) (ω : ℕ → S) :
    (i : WithTop ℕ) ≤ excursionReturn A K i ω := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    by_cases htop : excursionReturn A K i ω = ⊤
    · have := excursionReturn_le_succ A K i ω
      rw [htop, top_le_iff] at this
      rw [this]; exact le_top
    · have hlt := lt_of_le_of_lt ih (excursionReturn_lt_succ_of_ne_top A K i htop)
      rcases eq_or_ne (excursionReturn A K (i + 1) ω) ⊤ with htop' | hne'
      · rw [htop']; exact le_top
      · obtain ⟨m, hm⟩ := withTop_ne_top_iff_exists_natCast.mp hne'
        rw [hm] at hlt ⊢
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt))

/-- At a finite `Γ_{i+1} ω = m`, the chain sits in `K`. -/
theorem apply_mem_core_of_excursionReturn_succ_eq {A K : Set S} {i : ℕ} {ω : ℕ → S} {m : ℕ}
    (hm : excursionReturn A K (i + 1) ω = (m : WithTop ℕ)) : ω m ∈ K :=
  apply_mem_of_hittingStrictAfter_eq hm

/-- At a finite `Γ_{i+1} ω = m` with `Γ_{i+1} ω < returnTime z ω`, `ω m ∈ K \ {z}`. -/
theorem apply_mem_core_diff_of_excursionReturn_succ_lt {A K : Set S} {z : S} {i : ℕ} {ω : ℕ → S}
    {m : ℕ} (hm : excursionReturn A K (i + 1) ω = (m : WithTop ℕ))
    (hlt : excursionReturn A K (i + 1) ω < returnTime z ω) : ω m ∈ K \ {z} := by
  refine ⟨apply_mem_core_of_excursionReturn_succ_eq hm, ?_⟩
  have hm1 : 1 ≤ m := by
    have h1 : ((1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) :=
      (Nat.cast_le.mpr (Nat.succ_pos i)).trans (hm ▸ coe_le_excursionReturn A K (i + 1) ω)
    exact Nat.cast_le.mp h1
  have hlt' : (m : WithTop ℕ) < returnTime z ω := hm ▸ hlt
  exact (lt_returnTime_iff z m ω).mp hlt' m ⟨hm1, le_rfl⟩

/-- Shift formula for `T_{i+2}` from `Γ_{i+1} = m` when `K ⊆ A`. -/
theorem excursionExit_succ_succ_eq_add_shift {A K : Set S} (hKA : K ⊆ A) (i : ℕ) {ω : ℕ → S}
    {m : ℕ} (hm : excursionReturn A K (i + 1) ω = (m : WithTop ℕ)) :
    excursionExit A K (i + 2) ω = (m : WithTop ℕ) + exitTime A ((shift S)^[m] ω) := by
  rw [excursionExit_succ_succ, hittingStrictAfter_of_eq_coe Aᶜ _ hm,
    hittingAfter_succ_eq_add_shift]
  congr 1
  have hmemA : ((shift S)^[m] ω) 0 ∉ Aᶜ := by
    rw [shift_iterate_apply, Nat.zero_add, Set.notMem_compl_iff]
    exact hKA (apply_mem_core_of_excursionReturn_succ_eq hm)
  exact hittingAfter_one_eq_hitTime hmemA

/-- Shift formula for `Γ_{i+2}` from `Γ_{i+1} = m` when `K ⊆ A`. -/
theorem excursionReturn_succ_succ_eq_add_shift {A K : Set S} (hKA : K ⊆ A) (i : ℕ) {ω : ℕ → S}
    {m : ℕ} (hm : excursionReturn A K (i + 1) ω = (m : WithTop ℕ)) :
    excursionReturn A K (i + 2) ω = (m : WithTop ℕ) + excursionReturn A K 1 ((shift S)^[m] ω) := by
  have hret : excursionReturn A K (i + 2) ω = hittingStrictAfter K (excursionExit A K (i + 2)) ω :=
    rfl
  rw [hret]
  have hT := excursionExit_succ_succ_eq_add_shift hKA i hm
  rcases eq_or_ne (exitTime A ((shift S)^[m] ω)) ⊤ with htop | hne
  · rw [hittingStrictAfter_of_eq_top K _ (by rw [hT, htop, WithTop.add_top]),
      excursionReturn_one, hittingStrictAfter_of_eq_top K _ htop, WithTop.add_top]
  · obtain ⟨k, hk⟩ := withTop_ne_top_iff_exists_natCast.mp hne
    have hsum : excursionExit A K (i + 2) ω = ((m + k : ℕ) : WithTop ℕ) := by
      rw [hT, hk, Nat.cast_add]
    rw [hittingStrictAfter_of_eq_coe K _ hsum, hittingAfter_succ_eq_add_shift K (m + k),
      excursionReturn_one, hittingStrictAfter_of_eq_coe K _ hk, hittingAfter_succ_eq_add_shift K k,
      Nat.cast_add, add_assoc, ← Function.iterate_add_apply, Nat.add_comm k m]

/-- Shift formula for `Γ_1` after one step when `ω 0 ∈ A` and `ω 1 ∈ A`. -/
theorem excursionReturn_one_eq_one_add_shift {A K : Set S} {ω : ℕ → S}
    (h0 : ω 0 ∈ A) (h1 : ω 1 ∈ A) :
    excursionReturn A K 1 ω = (1 : WithTop ℕ) + excursionReturn A K 1 ((shift S)^[1] ω) := by
  have hT : exitTime A ω = (1 : WithTop ℕ) + exitTime A ((shift S)^[1] ω) := by
    rw [exitTime_eq_hitTime_compl, ← hittingAfter_one_eq_hitTime (show ω 0 ∉ Aᶜ by simpa)]
    have h2 : hittingAfter (fun k ω ↦ ω k) Aᶜ 1 ω =
        (1 : WithTop ℕ) + hittingAfter (fun k ω ↦ ω k) Aᶜ 1 ((shift S)^[1] ω) := by
      have hs : hittingAfter (fun k ω ↦ ω k) Aᶜ 2 ω =
          (1 : WithTop ℕ) + hittingAfter (fun k ω ↦ ω k) Aᶜ 1 ((shift S)^[1] ω) := by
        simpa only [Nat.cast_one] using hittingAfter_succ_eq_add_shift Aᶜ 1 ω
      rw [← hs]
      refine le_antisymm ?_ ?_
      · rcases eq_or_ne (hittingAfter (fun k ω ↦ ω k) Aᶜ 2 ω) ⊤ with htop | hne
        · rw [htop]; exact le_top
        · obtain ⟨n, hn⟩ := withTop_ne_top_iff_exists_natCast.mp hne
          have hmem := hittingAfter_mem_set_of_ne_top hne
          have hu : (hittingAfter (fun j ω ↦ ω j) Aᶜ 2 ω).untopA = n := by
            rw [hn, Nat.cast_withTop]; rfl
          rw [hu] at hmem
          have hn2 : 2 ≤ n := Nat.cast_le.mp (hn ▸ natCast_le_hittingAfter Aᶜ 2 ω)
          rw [hn, hittingAfter_le_natCast_iff]
          exact ⟨n, ⟨by omega, le_rfl⟩, hmem⟩
      · rcases eq_or_ne (hittingAfter (fun k ω ↦ ω k) Aᶜ 1 ω) ⊤ with htop | hne
        · rw [htop]; exact le_top
        · obtain ⟨n, hn⟩ := withTop_ne_top_iff_exists_natCast.mp hne
          have hmem := hittingAfter_mem_set_of_ne_top hne
          have hu : (hittingAfter (fun j ω ↦ ω j) Aᶜ 1 ω).untopA = n := by
            rw [hn, Nat.cast_withTop]; rfl
          rw [hu] at hmem
          have hn1 : 1 ≤ n := Nat.cast_le.mp (hn ▸ natCast_le_hittingAfter Aᶜ 1 ω)
          have hn2 : 2 ≤ n := by
            rcases eq_or_lt_of_le hn1 with rfl | hlt
            · exact absurd h1 hmem
            · omega
          rw [hn, hittingAfter_le_natCast_iff]
          exact ⟨n, ⟨hn2, le_rfl⟩, hmem⟩
    rw [h2, hittingAfter_one_eq_hitTime (show ((shift S)^[1] ω) 0 ∉ Aᶜ by simpa)]
  rw [excursionReturn_one]
  rcases eq_or_ne (exitTime A ((shift S)^[1] ω)) ⊤ with htop | hne
  · rw [hittingStrictAfter_of_eq_top K _ (by rw [hT, htop, WithTop.add_top]),
      hittingStrictAfter_of_eq_top K _ htop, WithTop.add_top]
  · obtain ⟨k, hk⟩ := withTop_ne_top_iff_exists_natCast.mp hne
    have hsum : exitTime A ω = ((1 + k : ℕ) : WithTop ℕ) := by
      rw [hT, hk, Nat.cast_add, Nat.cast_one]
    rw [hittingStrictAfter_of_eq_coe K _ hsum, hittingAfter_succ_eq_add_shift K (1 + k),
      hittingStrictAfter_of_eq_coe K _ hk, hittingAfter_succ_eq_add_shift K k,
      Nat.cast_add, Nat.cast_one, add_assoc, ← Function.iterate_add_apply, Nat.add_comm k 1]

/-- Number of excursions `N = inf {n ≥ 1 : τ(z) < Γ_n}` before returning to `z`. -/
noncomputable def excursionCount (A K : Set S) (z : S) (ω : ℕ → S) : WithTop ℕ :=
  sInf ((fun n : ℕ ↦ (n : WithTop ℕ)) ''
    {n : ℕ | 1 ≤ n ∧ returnTime z ω < excursionReturn A K n ω})

/-- Nonnegative cycle cost sum `∑_{j=0}^{τ(z)-1} r(X_j)` in `ℝ≥0∞`. -/
noncomputable def cycleCostSum (z : S) (r : S → ℝ) (ω : ℕ → S) : ℝ≥0∞ :=
  ∑' j : ℕ, if (j : WithTop ℕ) < returnTime z ω then ENNReal.ofReal (r (ω j)) else 0

/-- Definitional expansion of `cycleCostSum`. -/
theorem cycleCostSum_def (z : S) (r : S → ℝ) (ω : ℕ → S) :
    cycleCostSum z r ω =
      ∑' j : ℕ, if (j : WithTop ℕ) < returnTime z ω then ENNReal.ofReal (r (ω j)) else 0 := rfl

/-- Single-excursion cost sum `∑_{j = Γ_i}^{(Γ_{i+1} ∧ τ(z)) - 1} r(X_j)` in `ℝ≥0∞`. -/
noncomputable def excursionCostSum (A K : Set S) (z : S) (r : S → ℝ) (i : ℕ) (ω : ℕ → S) :
    ℝ≥0∞ :=
  ∑' j : ℕ, if excursionReturn A K i ω ≤ (j : WithTop ℕ) ∧
      (j : WithTop ℕ) < min (excursionReturn A K (i + 1) ω) (returnTime z ω)
    then ENNReal.ofReal (r (ω j)) else 0

/-- Definitional expansion of `excursionCostSum`. -/
theorem excursionCostSum_def (A K : Set S) (z : S) (r : S → ℝ) (i : ℕ) (ω : ℕ → S) :
    excursionCostSum A K z r i ω =
      ∑' j : ℕ, if excursionReturn A K i ω ≤ (j : WithTop ℕ) ∧
          (j : WithTop ℕ) < min (excursionReturn A K (i + 1) ω) (returnTime z ω)
        then ENNReal.ofReal (r (ω j)) else 0 := rfl

/-- Deterministic pathwise cycle decomposition splitting `cycleCostSum z r ω` into excursion
contributions `excursionCostSum A K z r i ω` over intervals where
`excursionReturn A K i ω < returnTime z ω`. -/
theorem eq215_cycle_decomposition (A K : Set S) (z : S) (r : S → ℝ) (ω : ℕ → S) :
    cycleCostSum z r ω =
      ∑' i : ℕ, if excursionReturn A K i ω < returnTime z ω then
        excursionCostSum A K z r i ω else 0 := by
  classical
  simp only [cycleCostSum, excursionCostSum]
  have hpush : ∀ i : ℕ, (if excursionReturn A K i ω < returnTime z ω then
      ∑' j : ℕ, if excursionReturn A K i ω ≤ (j : WithTop ℕ) ∧
          (j : WithTop ℕ) < min (excursionReturn A K (i + 1) ω) (returnTime z ω)
        then ENNReal.ofReal (r (ω j)) else 0 else 0) =
      ∑' j : ℕ, if excursionReturn A K i ω < returnTime z ω ∧
          excursionReturn A K i ω ≤ (j : WithTop ℕ) ∧
          (j : WithTop ℕ) < min (excursionReturn A K (i + 1) ω) (returnTime z ω)
        then ENNReal.ofReal (r (ω j)) else 0 := fun i ↦ by
    by_cases hi : excursionReturn A K i ω < returnTime z ω <;> simp [hi]
  simp_rw [hpush]
  rw [tsum_comm]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : (j : WithTop ℕ) < returnTime z ω
  · rw [ite_eq_left hj]
    have hex : ∃ i : ℕ, (j : WithTop ℕ) < excursionReturn A K (i + 1) ω :=
      ⟨j, lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self j))
        (coe_le_excursionReturn A K (j + 1) ω)⟩
    let i₀ := Nat.find hex
    have hi₀_gt : (j : WithTop ℕ) < excursionReturn A K (i₀ + 1) ω := Nat.find_spec hex
    have hi₀_le : excursionReturn A K i₀ ω ≤ (j : WithTop ℕ) := by
      cases h : i₀ with
      | zero => exact bot_le
      | succ k =>
        have hmin := Nat.find_min hex (show k < i₀ by omega)
        exact not_lt.mp hmin
    have hi₀_lt : excursionReturn A K i₀ ω < returnTime z ω := lt_of_le_of_lt hi₀_le hj
    symm
    rw [tsum_eq_single i₀]
    · rw [ite_eq_left ⟨hi₀_lt, hi₀_le, lt_min hi₀_gt hj⟩]
    · intro i hi
      refine ite_eq_right fun ⟨_, hle, hlt⟩ ↦ ?_
      have hlt' : (j : WithTop ℕ) < excursionReturn A K (i + 1) ω :=
        lt_of_lt_of_le hlt (min_le_left _ _)
      rcases lt_or_gt_of_ne hi with hlt_i | hgt_i
      · exact not_lt.mpr (monotone_excursionReturn A K ω (Nat.succ_le_of_lt hlt_i))
          (lt_of_le_of_lt hi₀_le hlt')
      · exact not_lt.mpr (monotone_excursionReturn A K ω (Nat.succ_le_of_lt hgt_i))
          (lt_of_le_of_lt hle hi₀_gt)
  · rw [ite_eq_right hj]
    symm
    exact tsum_eq_zero_iff.mpr fun i ↦
      ite_eq_right fun ⟨_, _, hlt⟩ ↦ hj (lt_of_lt_of_le hlt (min_le_right _ _))

/-- Equivalent `excursionCount`-indexed form of `eq215_cycle_decomposition`, summing
`excursionCostSum A K z r i ω` over `i` satisfying
`((i + 1 : ℕ) : WithTop ℕ) ≤ excursionCount A K z ω`. -/
theorem eq215_cycle_decomposition_excursionCount (A K : Set S) (z : S) (r : S → ℝ) (ω : ℕ → S) :
    cycleCostSum z r ω =
      ∑' i : ℕ, if ((i + 1 : ℕ) : WithTop ℕ) ≤ excursionCount A K z ω then
        excursionCostSum A K z r i ω else 0 := by
  rw [eq215_cycle_decomposition A K z r ω]
  refine tsum_congr fun i ↦ ?_
  by_cases hlt : excursionReturn A K i ω < returnTime z ω
  · have hN : ((i + 1 : ℕ) : WithTop ℕ) ≤ excursionCount A K z ω := by
      rcases eq_or_ne (returnTime z ω) ⊤ with htop | hne
      · have hempty : {n : ℕ | 1 ≤ n ∧ returnTime z ω < excursionReturn A K n ω} = ∅ := by
          ext n; simp [htop]
        rw [excursionCount, hempty, Set.image_empty, sInf_empty]
        exact le_top
      · obtain ⟨m, hm⟩ := withTop_ne_top_iff_exists_natCast.mp hne
        refine le_csInf ?_ ?_
        · exact ⟨((m + 1 : ℕ) : WithTop ℕ), m + 1, ⟨by omega,
            lt_of_lt_of_le (hm ▸ Nat.cast_lt.mpr (Nat.lt_succ_self m))
              (coe_le_excursionReturn A K (m + 1) ω)⟩, rfl⟩
        · rintro _ ⟨n, ⟨_, hnt⟩, rfl⟩
          by_contra hlt_n
          have hni : n ≤ i := by
            have : n < i + 1 := Nat.cast_lt.mp (not_le.mp hlt_n)
            omega
          exact not_lt.mpr (monotone_excursionReturn A K ω hni) (lt_trans hlt hnt)
    rw [ite_eq_left hlt, ite_eq_left hN]
  · rw [ite_eq_right hlt]
    by_cases hN : ((i + 1 : ℕ) : WithTop ℕ) ≤ excursionCount A K z ω
    · rw [ite_eq_left hN]
      symm
      exact tsum_eq_zero_iff.mpr fun j ↦
        ite_eq_right fun ⟨hle, hj⟩ ↦ hlt (lt_of_le_of_lt hle (lt_of_lt_of_le hj (min_le_right _ _)))
    · rw [ite_eq_right hN]

section StoppingMeasurability

variable [MeasurableSpace S]

/-- `hittingStrictAfter B σ` is a stopping time of `Filtration.piLE` whenever `σ` is. -/
theorem isStoppingTime_hittingStrictAfter {B : Set S} (hB : MeasurableSet B)
    {σ : (ℕ → S) → WithTop ℕ}
    (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) σ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (hittingStrictAfter B σ) := by
  intro n
  have heq : {ω : ℕ → S | hittingStrictAfter B σ ω ≤ WithTop.some n} =
      ⋃ m ∈ Finset.range n,
        ({ω | σ ω = (m : WithTop ℕ)} ∩
          ⋃ k ∈ Finset.Icc (m + 1) n, {ω | ω k ∈ B}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff,
      Finset.mem_Icc, ← Nat.cast_withTop, hittingStrictAfter_le_coe_iff, Set.mem_Icc]
    constructor
    · rintro ⟨m, hmn, hm, k, hk, hBk⟩; exact ⟨m, hmn, hm, k, hk, hBk⟩
    · rintro ⟨m, hmn, hm, k, hk, hBk⟩; exact ⟨m, hmn, hm, k, hk, hBk⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.le_of_lt (Finset.mem_range.mp hm)
  refine ((Filtration.piLE (X := fun _ : ℕ ↦ S)).mono hmn _ ?_).inter ?_
  · simpa only [Nat.cast_withTop] using hσ.measurableSet_eq m
  · refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
    exact (Filtration.piLE (X := fun _ : ℕ ↦ S)).mono (Finset.mem_Icc.mp hk).2 _
      ((Filtration.adapted_piLE k) hB)

/-- Both `excursionReturn A K i` and `excursionExit A K (i + 1)` are stopping times of
`Filtration.piLE` when `A` and `K` are measurable. -/
theorem isStoppingTime_excursionPair {A K : Set S} (hA : MeasurableSet A) (hK : MeasurableSet K)
    (i : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (excursionReturn A K i) ∧
      IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (excursionExit A K (i + 1)) := by
  induction i with
  | zero => exact ⟨isStoppingTime_const _ 0, isStoppingTime_exitTime hA⟩
  | succ i ih =>
    have hγ := isStoppingTime_hittingStrictAfter hK ih.2
    exact ⟨hγ, isStoppingTime_hittingStrictAfter hA.compl hγ⟩

/-- `excursionReturn A K i` is a stopping time of `Filtration.piLE` when `A` and `K` are
measurable. -/
theorem isStoppingTime_excursionReturn {A K : Set S} (hA : MeasurableSet A) (hK : MeasurableSet K)
    (i : ℕ) : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (excursionReturn A K i) :=
  (isStoppingTime_excursionPair hA hK i).1

/-- `excursionExit A K i` is a stopping time of `Filtration.piLE` when `A` and `K` are
measurable. -/
theorem isStoppingTime_excursionExit {A K : Set S} (hA : MeasurableSet A) (hK : MeasurableSet K)
    (i : ℕ) : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (excursionExit A K i) := by
  cases i with
  | zero => exact isStoppingTime_const _ 0
  | succ i => exact (isStoppingTime_excursionPair hA hK i).2

/-- For any two stopping times `σ, τ` of `Filtration.piLE`, `{ω | σ ω < τ ω}` is measurable in
`hσ.measurableSpace`. -/
theorem measurableSet_lt_of_isStoppingTime {σ τ : (ℕ → S) → WithTop ℕ}
    (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) σ)
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ) :
    MeasurableSet[hσ.measurableSpace] {ω | σ ω < τ ω} := by
  rw [IsStoppingTime.measurableSet]
  have hstep : ∀ n : ℕ, MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) n]
      ({ω | σ ω < τ ω} ∩ {ω | σ ω ≤ WithTop.some n}) := fun n ↦ by
    have heq : {ω : ℕ → S | σ ω < τ ω} ∩ {ω | σ ω ≤ WithTop.some n} =
        ⋃ m ∈ Finset.range (n + 1),
          ({ω | σ ω = WithTop.some m} ∩ {ω | τ ω ≤ WithTop.some m}ᶜ) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
        Set.mem_compl_iff, not_le]
      refine ⟨fun ⟨hlt, hle⟩ ↦ ?_, ?_⟩
      · have hne : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
        obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
        have hmn : m < n + 1 := Nat.lt_succ_of_le (WithTop.coe_le_coe.mp (hm ▸ hle))
        exact ⟨m, hmn, hm.symm, hm ▸ hlt⟩
      · rintro ⟨m, hmn, hm, hlt⟩
        exact ⟨hm ▸ hlt, hm ▸ WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp hmn)⟩
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact (Filtration.piLE (X := fun _ : ℕ ↦ S)).mono hmn _
      ((hσ.measurableSet_eq m).inter (hτ m).compl)
  refine ⟨?_, hstep⟩
  have huni : {ω : ℕ → S | σ ω < τ ω} =
      ⋃ n : ℕ, ({ω | σ ω < τ ω} ∩ {ω | σ ω ≤ WithTop.some n}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hlt ↦ ?_, fun ⟨_, hlt, _⟩ ↦ hlt⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (show σ ω ≠ ⊤ from ne_top_of_lt hlt)
    exact ⟨n, hlt, hn ▸ le_rfl⟩
  rw [huni]
  exact MeasurableSet.iUnion fun n ↦
    le_iSup (Filtration.piLE (X := fun _ : ℕ ↦ S)) n _ (hstep n)

/-- Measurability of `excursionCostSum A K z r i` on a countable `[MeasurableSingletonClass S]`
space when `A` and `K` are measurable. -/
theorem measurable_excursionCostSum [Countable S] [MeasurableSingletonClass S]
    {A K : Set S} (hA : MeasurableSet A) (hK : MeasurableSet K) (z : S) (r : S → ℝ) (i : ℕ) :
    Measurable (excursionCostSum A K z r i) := by
  refine Measurable.tsum fun j ↦ ?_
  have h1 : MeasurableSet {ω : ℕ → S | excursionReturn A K i ω ≤ (j : WithTop ℕ)} :=
    measurableSet_le (isStoppingTime_excursionReturn hA hK i).measurable' measurable_const
  have h2 : MeasurableSet
      {ω : ℕ → S | (j : WithTop ℕ) < min (excursionReturn A K (i + 1) ω) (returnTime z ω)} :=
    measurableSet_lt measurable_const
      ((isStoppingTime_excursionReturn hA hK (i + 1)).measurable'.min (measurable_returnTime z))
  exact Measurable.ite (h1.inter h2)
    ((measurable_of_countable fun s ↦ ENNReal.ofReal (r s)).comp (measurable_pi_apply j))
    measurable_const

/-- Strong Markov `lintegral` formula for a Markov kernel `κ`, finite initial measure `ν`,
stopping time `τ` of `Filtration.piLE`, `hτ.measurableSpace`-measurable event `E`, and measurable
nonnegative functional `F`. -/
theorem setLIntegral_stoppedValue_shift_iterate {ν : Measure S} [IsFiniteMeasure ν]
    (κ : Kernel S S) [IsMarkovKernel κ] {τ : (ℕ → S) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ)
    {E : Set (ℕ → S)} (hE : MeasurableSet[hτ.measurableSpace] E)
    {F : (ℕ → S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω in E ∩ {ω | τ ω ≠ ⊤}, F (stoppedValue (fun n ↦ (shift S)^[n]) τ ω)
        ∂markovChainLaw ν κ =
      ∫⁻ ω in E ∩ {ω | τ ω ≠ ⊤},
        (∫⁻ η, F η ∂markovChainLaw (Measure.dirac (stoppedValue (fun n ω ↦ ω n) τ ω)) κ)
          ∂markovChainLaw ν κ := by
  have hθ : Measurable (stoppedValue (fun n ↦ (shift S)^[n]) τ) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hτ.measurable'
  have hY : Measurable (stoppedValue (fun n (ω : ℕ → S) ↦ ω n) τ) :=
    (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  rw [← lintegral_map hF hθ,
    Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate ν κ hτ hE,
    Measure.markovChainLaw_eq_comp, Measure.lintegral_bind (Kernel.aemeasurable _) hF.aemeasurable,
    lintegral_map hF.lintegral_kernel hY]
  simp only [Kernel.markovChainKernel_apply]

/-- Deterministic-time `lintegral` Markov property at time `n` for a Markov kernel `κ`, finite
initial measure `ν`, `Filtration.piLE n`-measurable event `E`, and measurable `F`. -/
theorem setLIntegral_shift_iterate {ν : Measure S} [IsFiniteMeasure ν]
    (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ)
    {E : Set (ℕ → S)} (hE : MeasurableSet[Filtration.piLE n] E)
    {F : (ℕ → S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω in E, F ((shift S)^[n] ω) ∂markovChainLaw ν κ =
      ∫⁻ ω in E, (∫⁻ η, F η ∂markovChainLaw (Measure.dirac (ω n)) κ) ∂markovChainLaw ν κ := by
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (fun _ ↦ WithTop.some n) :=
    isStoppingTime_const _ n
  have hE' : MeasurableSet[hτ.measurableSpace] E := by
    rwa [IsStoppingTime.measurableSpace_const]
  have h := setLIntegral_stoppedValue_shift_iterate (ν := ν) κ hτ hE' hF
  have huniv : E ∩ {ω : ℕ → S | WithTop.some n ≠ ⊤} = E := by ext ω; simp
  rw [huniv] at h
  dsimp only [stoppedValue] at h
  exact h

end StoppingMeasurability

end ExcursionTimes

end Papers.arxiv_2505_03157
