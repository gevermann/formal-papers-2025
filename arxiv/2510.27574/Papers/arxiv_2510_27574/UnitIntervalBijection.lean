module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camilo Barreto, Melissa Beerbower, Jennifer
   Elder, Pamela E. Harris, Lucy Martinez, José L. Ramírez, Samuel Ramírez, Grant Shirley,
   Julio C. Vásquez, "Lucky Cars in Fubini Rankings and Unit Fubini Rankings",
   arXiv:2510.27574, https://arxiv.org/abs/2510.27574. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27574.Defs

import Papers.arxiv_2510_27574.FubiniPartitions

/-!
# Unit Interval Parking Functions, Unit Fubini Rankings, and the Bijection `ψ : FR_n ≃ UPF_n`

Formalization of Section 3 of `arXiv:2510.27574` (`\label{def:unit interval pfs}`,
`[unit_pf, Thm 2.5, Lem 2.6]`), lines 641–678 of
`main.tex`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_27574

open Finset

/-! ### 1. Multiplicity bound in unit interval parking functions and witnesses -/

/-- Every unit interval parking function contains at most two occurrences of each preference. -/
theorem occupationCount_le_two_of_isUnitIntervalParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : Combinatorics.IsUnitIntervalParkingFunction x) (j : Fin n) :
    Combinatorics.occupationCount x j ≤ 2 :=
  Combinatorics.prefCount_eq_occupationCount x j ▸
    Combinatorics.prefCount_le_two_of_isUnitIntervalParkingFunction hx j

/-- Concrete witness in `Fin 4`: `(1, 1, 2, 3)` is a unit interval parking function. -/
theorem isUnitIntervalParkingFunction_witness_fin4 :
    Combinatorics.IsUnitIntervalParkingFunction (![0, 0, 1, 2] : Fin 4 → Fin 4) := by
  decide

/-- Concrete non-witness in `Fin 4`: `(1, 1, 3, 2)` is not a unit interval parking function. -/
theorem not_isUnitIntervalParkingFunction_witness_fin4 :
    ¬ Combinatorics.IsUnitIntervalParkingFunction (![0, 0, 2, 1] : Fin 4 → Fin 4) := by
  decide

/-- Unlike Fubini rankings, unit interval parking functions are not permutation-invariant. -/
theorem not_perm_invariant_isUnitIntervalParkingFunction :
    ∃ (x : Fin 4 → Fin 4) (σ : Equiv.Perm (Fin 4)),
      Combinatorics.IsUnitIntervalParkingFunction x ∧
        ¬ Combinatorics.IsUnitIntervalParkingFunction (x ∘ σ) := by
  refine ⟨![0, 0, 1, 2], Equiv.swap 2 3, isUnitIntervalParkingFunction_witness_fin4, ?_⟩
  rw [show (![0, 0, 1, 2] ∘ Equiv.swap 2 3 : Fin 4 → Fin 4) = ![0, 0, 2, 1] from
    funext fun i ↦ by fin_cases i <;> rfl]
  exact not_isUnitIntervalParkingFunction_witness_fin4

/-! ### 2. Parking behavior of Fubini rankings and `UFR_n = UPF_n ∩ FR_n` -/

private abbrev preTie {n : ℕ} (x : Fin n → Fin n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = x i

private lemma card_lt_of_subset_notMem {α : Type*} {s t : Finset α}
    (hst : s ⊆ t) {a : α} (hat : a ∈ t) (has : a ∉ s) : s.card < t.card :=
  card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hst, fun heq ↦ has (heq ▸ hat)⟩)

private lemma rank_add_occupationCount_le {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x)
    {r : Fin n} (hr : ∃ i : Fin n, x i = r) : r.1 + Combinatorics.occupationCount x r ≤ n := by
  have hunion : Finset.univ.filter (fun j : Fin n ↦ x j ≤ r) =
      Finset.univ.filter (fun j ↦ x j < r) ∪ Finset.univ.filter (fun j ↦ x j = r) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_union]; exact le_iff_lt_or_eq
  have hle : (Finset.univ.filter fun j : Fin n ↦ x j ≤ r).card ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  rwa [hunion, card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ ne_of_lt h₁ h₂),
    isFubiniRanking_iff_of_mem_range.mp hx r hr, ← Combinatorics.occupationCount_apply] at hle

private lemma le_of_gt_of_isFubiniRanking {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x)
    {r j : Fin n} (hpos : 0 < Combinatorics.occupationCount x r) (hrj : r < x j) :
    r.1 + Combinatorics.occupationCount x r ≤ (x j).1 := by
  by_contra hlt
  have hz := ((isFubiniRanking_iff_omitted_ranks.mp hx).2 r hpos).1
    (x j) (Fin.lt_def.mp hrj) (Nat.lt_of_not_ge hlt)
  rw [Combinatorics.occupationCount_apply, card_eq_zero, eq_empty_iff_forall_notMem] at hz
  exact hz j (mem_filter.mpr ⟨mem_univ j, rfl⟩)

private lemma preTie_lt_occupationCount {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    (preTie x i).card < Combinatorics.occupationCount x (x i) := by
  rw [Combinatorics.occupationCount_apply]
  exact card_lt_of_subset_notMem (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.2⟩)
    (mem_filter.mpr ⟨mem_univ _, rfl⟩) (fun hi ↦ lt_irrefl i (mem_filter.mp hi).2.1)

private lemma exists_preTie_eq {n : ℕ} (x : Fin n → Fin n) (i : Fin n) {u : ℕ}
    (hu : u < (preTie x i).card) : ∃ j : Fin n, j < i ∧ x j = x i ∧ (preTie x j).card = u := by
  let f : Fin n → ℕ := fun j ↦ (Finset.univ.filter fun l : Fin n ↦ l < j ∧ x l = x i).card
  have hlt : ∀ {a b : Fin n}, a < b → x a = x i → f a < f b := fun hab hax ↦
    card_lt_of_subset_notMem (fun l hl ↦ by
        simp only [mem_filter, mem_univ, true_and] at hl ⊢; exact ⟨hl.1.trans hab, hl.2⟩)
      (mem_filter.mpr ⟨mem_univ _, hab, hax⟩) (fun ha ↦ lt_irrefl _ (mem_filter.mp ha).2.1)
  have hinj : Set.InjOn f (preTie x i) := fun a ha b hb heq ↦ (lt_trichotomy a b).elim
    (fun h ↦ absurd heq (hlt h (mem_filter.mp ha).2.2).ne)
    (·.elim id fun h ↦ absurd heq.symm (hlt h (mem_filter.mp hb).2.2).ne)
  have hmaps : (preTie x i).image f ⊆ range (preTie x i).card := fun v hv ↦ by
    rcases mem_image.mp hv with ⟨j, hj, rfl⟩
    exact mem_range.mpr (hlt (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2)
  obtain ⟨j, hj, hfj⟩ := mem_image.mp ((eq_of_subset_of_card_le hmaps
    (by rw [card_image_of_injOn hinj, card_range])) ▸ mem_range.mpr hu)
  have hm := (mem_filter.mp hj).2
  exact ⟨j, hm.1, hm.2, by simpa only [f, preTie, hm.2] using hfj⟩

/-- In a Fubini ranking, car `i` is lucky if and only if no earlier car shares its rank. -/
theorem mem_luckyCars_iff_of_isFubiniRanking {n : ℕ} {x : Fin n → Fin n}
    (hx : IsFubiniRanking x) {i : Fin n} :
    i ∈ luckyCars x ↔ ∀ j : Fin n, j < i → x j ≠ x i := by
  rw [mem_luckyCars_iff_parkingOutcome_eq (isParkingFunction_of_isFubiniRanking hx),
    Fin.ext_iff, parkingOutcome_of_isFubiniRanking hx i, Nat.add_eq_left, card_eq_zero,
    eq_empty_iff_forall_notMem]
  simp only [mem_filter, mem_univ, true_and, not_and]

/-- A Fubini ranking is a unit interval PF if and only if each rank occurs at most twice. -/
theorem isUnitIntervalParkingFunction_iff_occupationCount_le_two_of_isFubiniRanking {n : ℕ}
    {x : Fin n → Fin n} (hx : IsFubiniRanking x) :
    Combinatorics.IsUnitIntervalParkingFunction x ↔
      ∀ j : Fin n, Combinatorics.occupationCount x j ≤ 2 := by
  refine ⟨fun h ↦ occupationCount_le_two_of_isUnitIntervalParkingFunction h, fun hle ↦ ?_⟩
  rw [isUnitIntervalParkingFunction_iff_parkingOutcome_le (isParkingFunction_of_isFubiniRanking hx)]
  intro i; rw [parkingOutcome_of_isFubiniRanking hx i]
  have hcard := card_le_card (show insert i (preTie x i) ⊆ Finset.univ.filter (x · = x i) from
    fun j hj ↦ (mem_insert.mp hj).elim (fun h ↦ mem_filter.mpr ⟨mem_univ _, h ▸ rfl⟩)
      fun hjP ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hjP).2.2⟩)
  rw [card_insert_of_notMem fun hi ↦ lt_irrefl i (mem_filter.mp hi).2.1,
    ← Combinatorics.occupationCount_apply] at hcard
  have hle2 := hle (x i); dsimp only [preTie] at hcard; omega

/-- Intersection characterization:
`IsUnitFubiniRanking x ↔ Combinatorics.IsUnitIntervalParkingFunction x ∧ IsFubiniRanking x`. -/
theorem isUnitFubiniRanking_iff_isUnitIntervalParkingFunction_and_isFubiniRanking {n : ℕ}
    {x : Fin n → Fin n} :
    IsUnitFubiniRanking x ↔
      Combinatorics.IsUnitIntervalParkingFunction x ∧ IsFubiniRanking x := by
  rw [isUnitFubiniRanking_iff]
  exact ⟨fun ⟨hFR, hle⟩ ↦
      ⟨(isUnitIntervalParkingFunction_iff_occupationCount_le_two_of_isFubiniRanking hFR).mpr hle,
        hFR⟩,
    fun ⟨hUPF, hFR⟩ ↦ ⟨hFR, occupationCount_le_two_of_isUnitIntervalParkingFunction hUPF⟩⟩

/-- Set-theoretic intersection identity `UFR_n = UPF_n ∩ FR_n`. -/
theorem unitFubiniRankings_eq_inter (n : ℕ) :
    unitFubiniRankings n = Combinatorics.unitIntervalParkingFunctions n ∩ fubiniRankings n := by
  ext x
  simp only [mem_unitFubiniRankings, mem_inter, Combinatorics.mem_unitIntervalParkingFunctions,
    mem_fubiniRankings]
  exact isUnitFubiniRanking_iff_isUnitIntervalParkingFunction_and_isFubiniRanking

/-- Weakly increasing intersection identity `UFR_n^↑ = UPF_n^↑ ∩ FR_n^↑`. -/
theorem weaklyIncUnitFubiniRankings_eq_inter (n : ℕ) :
    weaklyIncUnitFubiniRankings n = weaklyIncUnitIntervalPFs n ∩ weaklyIncFubiniRankings n := by
  ext x; simp only [mem_weaklyIncUnitFubiniRankings, mem_inter, mem_weaklyIncUnitIntervalPFs,
    mem_weaklyIncFubiniRankings,
    isUnitFubiniRanking_iff_isUnitIntervalParkingFunction_and_isFubiniRanking]
  tauto

/-- Concrete witness in `Fin 4`: `(1, 1, 4, 3)` is a unit Fubini ranking. -/
theorem isUnitFubiniRanking_witness_fin4 :
    IsUnitFubiniRanking (![0, 0, 3, 2] : Fin 4 → Fin 4) := by decide

/-- Concrete separation witness in `Fin 4`: `(1, 1, 2, 3)` lies in `UPF_4` but not `FR_4`. -/
theorem isUnitIntervalParkingFunction_not_isFubiniRanking_witness_fin4 :
    Combinatorics.IsUnitIntervalParkingFunction (![0, 0, 1, 2] : Fin 4 → Fin 4) ∧
      ¬ IsFubiniRanking (![0, 0, 1, 2] : Fin 4 → Fin 4) := by decide

/-- Concrete separation witness in `Fin 4`: `(1, 1, 1, 4)` lies in `FR_4` but not `UPF_4`. -/
theorem isFubiniRanking_not_isUnitIntervalParkingFunction_witness_fin4 :
    IsFubiniRanking (![0, 0, 0, 3] : Fin 4 → Fin 4) ∧
      ¬ Combinatorics.IsUnitIntervalParkingFunction (![0, 0, 0, 3] : Fin 4 → Fin 4) := by
  decide

/-! ### 3. Forward bijection map `ψ : FR_n → UPF_n` -/

/-- Bijection map `ψ : FR_n → UPF_n` shifting each `m`-th occurrence of rank `r` to
`r + (m - 2)` for `m ≥ 2` while keeping the first two occurrences at `r`. -/
def psiMap {n : ℕ} (x : Fin n → Fin n) (i : Fin n) : Fin n :=
  let m := (Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = x i).card
  if h : (x i).1 + (m - 1) < n then ⟨(x i).1 + (m - 1), h⟩ else x i

/-- Definitional unfolding of `psiMap`. -/
theorem psiMap_def {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    psiMap x i =
      let m := (Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = x i).card
      if h : (x i).1 + (m - 1) < n then ⟨(x i).1 + (m - 1), h⟩ else x i := by rfl

/-- Evaluation of `psiMap` on any Fubini ranking `x`. -/
theorem psiMap_apply {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x) (i : Fin n) :
    (psiMap x i).1 =
      (x i).1 + ((Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = x i).card - 1) := by
  have hm := preTie_lt_occupationCount x i; have hle := rank_add_occupationCount_le hx ⟨i, rfl⟩
  dsimp only [preTie] at hm; rw [psiMap_def]; dsimp only
  simp [show (x i).1 + ((preTie x i).card - 1) < n by dsimp only [preTie]; omega]

private lemma isParkingFunction_psiMap {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x) :
    Combinatorics.IsParkingFunction (psiMap x) := by
  let pf := isParkingFunction_of_isFubiniRanking hx
  let σ := Combinatorics.parkingOutcome pf
  refine (Combinatorics.isParkingFunction_iff_exists_perm_le (psiMap x)).mpr ⟨σ.symm, fun j ↦ ?_⟩
  have hle : psiMap x (σ.symm j) ≤ σ (σ.symm j) := by
    rw [Fin.le_def, psiMap_apply hx (σ.symm j), parkingOutcome_of_isFubiniRanking hx (σ.symm j)]
    omega
  simpa only [Equiv.apply_symm_apply] using hle

private lemma parkingOutcome_psiMap_eq {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x) :
    Combinatorics.parkingOutcome (isParkingFunction_psiMap hx) =
      Combinatorics.parkingOutcome (isParkingFunction_of_isFubiniRanking hx) := by
  let pf := isParkingFunction_of_isFubiniRanking hx
  let σ := Combinatorics.parkingOutcome pf
  refine (Combinatorics.parkingOutcome_eq_iff (isParkingFunction_psiMap hx) σ).mpr ⟨fun i ↦ ?_,
      fun i s hxs hslt ↦ ?_⟩
  · rw [Fin.le_def, psiMap_apply hx i, parkingOutcome_of_isFubiniRanking hx i]; omega
  · have hx_le : x i ≤ psiMap x i := by rw [Fin.le_def, psiMap_apply hx i]; omega
    exact Combinatorics.parkingOutcome_symm_lt_of_lt pf (hx_le.trans hxs) hslt

/-- For any Fubini ranking `x`, `psiMap x` is a unit interval parking function. -/
theorem isUnitIntervalParkingFunction_psiMap {n : ℕ} {x : Fin n → Fin n}
    (hx : IsFubiniRanking x) :
    Combinatorics.IsUnitIntervalParkingFunction (psiMap x) := by
  rw [isUnitIntervalParkingFunction_iff_parkingOutcome_le (isParkingFunction_psiMap hx)]
  intro i
  rw [parkingOutcome_psiMap_eq hx, parkingOutcome_of_isFubiniRanking hx i, psiMap_apply hx i]
  omega

/-- Under `psiMap x` for a Fubini ranking `x`, car `i` parks in the exact same slot as in `x`. -/
theorem parkingOutcome_psiMap {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x) (i : Fin n) :
    (Combinatorics.parkingOutcome
        (isUnitIntervalParkingFunction_psiMap hx).isParkingFunction i).1 =
      (x i).1 + (Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = x i).card := by
  have heq :
      Combinatorics.parkingOutcome (isUnitIntervalParkingFunction_psiMap hx).isParkingFunction =
        Combinatorics.parkingOutcome (isParkingFunction_psiMap hx) := rfl
  rw [heq, parkingOutcome_psiMap_eq hx, parkingOutcome_of_isFubiniRanking hx i]

/-- `psiMap` preserves the exact set of lucky cars on Fubini rankings. -/
theorem luckyCars_psiMap {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x) :
    luckyCars (psiMap x) = luckyCars x := by
  let hpf := (isUnitIntervalParkingFunction_psiMap hx).isParkingFunction
  ext i
  rw [mem_luckyCars_iff_parkingOutcome_eq hpf, mem_luckyCars_iff_of_isFubiniRanking hx,
    Fin.ext_iff, parkingOutcome_psiMap hx i, psiMap_apply hx i,
    show (x i).1 + (preTie x i).card = (x i).1 + ((preTie x i).card - 1) ↔
      (preTie x i).card = 0 by omega, card_eq_zero, eq_empty_iff_forall_notMem]
  simp only [mem_filter, mem_univ, true_and, not_and]

/-- `psiMap` preserves the number of lucky cars on Fubini rankings. -/
theorem luckyCount_psiMap {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x) :
    luckyCount (psiMap x) = luckyCount x := by
  rw [luckyCount_def, luckyCount_def, luckyCars_psiMap hx]

/-- `psiMap` preserves and reflects weak monotonicity on Fubini rankings. -/
theorem monotone_psiMap_iff {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x) :
    Monotone (psiMap x) ↔ Monotone x := by
  have hsep : ∀ {a b : Fin n}, x a < x b → psiMap x a < psiMap x b := fun {a b} hab ↦ by
    have hpos : 0 < Combinatorics.occupationCount x (x a) := by
      rw [Combinatorics.occupationCount_apply, card_pos]
      exact ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hge := le_of_gt_of_isFubiniRanking hx hpos hab
    have hm := preTie_lt_occupationCount x a; dsimp only [preTie] at hm
    rw [Fin.lt_def, psiMap_apply hx a, psiMap_apply hx b]; omega
  refine ⟨fun hm a b hab ↦ by by_contra hlt; exact (hsep (lt_of_not_ge hlt)).not_ge (hm hab),
    fun hm a b hab ↦ (lt_or_eq_of_le (hm hab)).elim (fun h ↦ (hsep h).le) fun heq ↦ ?_⟩
  rw [Fin.le_def, psiMap_apply hx a, psiMap_apply hx b, heq]
  have hcard : (Finset.univ.filter fun j : Fin n ↦ j < a ∧ x j = x b).card ≤
      (Finset.univ.filter fun j : Fin n ↦ j < b ∧ x j = x b).card := card_le_card fun j hj ↦ by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact ⟨hj.1.trans_le hab, hj.2⟩
  omega

/-! ### 4. Inverse map `ψ⁻¹ : UPF_n → FR_n` and bundled equivalences -/

/-- Largest index `≤ s` where Boolean predicate `b` holds, or `0` if none is positive. -/
def lastTrue (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | s + 1 => if b (s + 1) then s + 1 else lastTrue b s

/-- `lastTrue b s ≤ s` for all `s`. -/
theorem lastTrue_le (b : ℕ → Bool) (s : ℕ) : lastTrue b s ≤ s := by
  induction s with | zero => exact le_rfl | succ s _ => dsimp [lastTrue]; split_ifs <;> omega

/-- Boolean indicator testing whether slot `s` is occupied by a lucky car of `y`. -/
noncomputable def isLuckySlot {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y) (s : ℕ) : Bool :=
  if h : s < n then
    decide ((Combinatorics.parkingOutcome hy.isParkingFunction).symm ⟨s, h⟩ ∈ luckyCars y)
  else false

private noncomputable abbrev outOf {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y) : Equiv.Perm (Fin n) :=
  Combinatorics.parkingOutcome hy.isParkingFunction

private lemma lastTrue_mono (b : ℕ → Bool) {u v : ℕ} (huv : u ≤ v) :
    lastTrue b u ≤ lastTrue b v := by
  induction huv with
  | refl => exact le_rfl
  | @step k _ ih => dsimp [lastTrue]; split_ifs <;>
      [exact ih.trans ((lastTrue_le b k).trans (Nat.le_succ k)); exact ih]

private lemma lastTrue_eq_self {b : ℕ → Bool} {t : ℕ} (ht : b t = true) : lastTrue b t = t := by
  cases t with | zero => rfl | succ m => simp [lastTrue, ht]

private lemma lastTrue_lt_iff {b : ℕ → Bool} {t : ℕ} (ht : b t = true) (u : ℕ) :
    lastTrue b u < t ↔ u < t :=
  ⟨fun hlt ↦ by by_contra hge; exact not_le_of_gt hlt ((lastTrue_eq_self ht).symm.trans_le
      (lastTrue_mono b (not_lt.mp hge))), fun hlt ↦ lt_of_le_of_lt (lastTrue_le b u) hlt⟩

private lemma isLuckySlot_lastTrue {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y) :
    ∀ {s : ℕ}, s < n → isLuckySlot hy (lastTrue (isLuckySlot hy) s) = true
  | 0, hn => by
    let hpf := hy.isParkingFunction
    simp only [lastTrue, isLuckySlot, hn, ↓reduceDIte, decide_eq_true_eq,
      mem_luckyCars_iff_parkingOutcome_eq hpf]
    have h0 := (Combinatorics.parkingOutcome hpf).apply_symm_apply ⟨0, hn⟩
    have hle := Fin.le_def.mp (Combinatorics.le_parkingOutcome hpf
      ((Combinatorics.parkingOutcome hpf).symm ⟨0, hn⟩))
    exact Fin.ext (by have := congrArg Fin.val h0; dsimp at this; omega)
  | m + 1, hm1 => by
    by_cases hl : isLuckySlot hy (m + 1) = true <;>
      simp [lastTrue, hl, isLuckySlot_lastTrue hy (Nat.lt_of_succ_lt hm1)]

private lemma isLuckySlot_eq_true_iff {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y) {t : ℕ} (ht : t < n) :
    isLuckySlot hy t = true ↔ (outOf hy).symm ⟨t, ht⟩ ∈ luckyCars y := by
  simp [isLuckySlot, ht]

private lemma unlucky_slot_step {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y)
    {s : Fin n} (hnl : (outOf hy).symm s ∉ luckyCars y) :
    ∃ hs : 0 < s.1, (y ((outOf hy).symm s)).1 = s.1 - 1 ∧
      (outOf hy).symm ⟨s.1 - 1, by omega⟩ < (outOf hy).symm s := by
  let hpf := hy.isParkingFunction; let out := outOf hy; let i := out.symm s
  have hout_i : out i = s := out.apply_symm_apply s
  have hlt' : (y i).1 < s.1 := Fin.lt_def.mp (lt_of_le_of_ne
    (hout_i ▸ Combinatorics.le_parkingOutcome hpf i) fun h ↦
      hnl ((mem_luckyCars_iff_parkingOutcome_eq hpf).mpr (hout_i.trans h.symm)))
  have hle' : s.1 ≤ (y i).1 + 1 :=
    hout_i ▸ (isUnitIntervalParkingFunction_iff_parkingOutcome_le hpf).mp hy i
  have hs_pos : 0 < s.1 := by omega
  have hy_eq : (y i).1 = s.1 - 1 := by omega
  refine ⟨hs_pos, hy_eq, ?_⟩
  exact Combinatorics.parkingOutcome_symm_lt_of_lt hpf
    (Fin.le_def.mpr (by dsimp only; omega) : y i ≤ ⟨s.1 - 1, by omega⟩)
    (Fin.lt_def.mpr (by rw [hout_i]; exact Nat.sub_lt hs_pos Nat.one_pos))

private lemma car_lt_of_lt_of_lastTrue_le {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y)
    {a u : ℕ} (hau : a < u) (hu : u < n) (hla : lastTrue (isLuckySlot hy) u ≤ a) :
    (outOf hy).symm ⟨a, hau.trans hu⟩ < (outOf hy).symm ⟨u, hu⟩ := by
  induction u with
  | zero => omega
  | succ m ih =>
    have hm1_nl : isLuckySlot hy (m + 1) = false := Bool.eq_false_iff.mpr fun ht ↦ by
      have := lastTrue_eq_self ht; omega
    have hla_m : lastTrue (isLuckySlot hy) m ≤ a := by simpa [lastTrue, hm1_nl] using hla
    obtain ⟨_, _, hstep⟩ := unlucky_slot_step hy (fun hl ↦ by
      have := (isLuckySlot_eq_true_iff hy hu).mpr hl; simp_all)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hau) with hlt | rfl
    · exact (ih hlt (Nat.lt_of_succ_lt hu) hla_m).trans (by simpa using hstep)
    · simpa using hstep

/-- The inverse map `ψ⁻¹ : UPF_n → FR_n`, collapsing each unlucky car's slot back to the slot
of the preceding lucky car in its block. -/
noncomputable def psiInv {n : ℕ} (y : Fin n → Fin n) (i : Fin n) : Fin n :=
  if hy : Combinatorics.IsUnitIntervalParkingFunction y then
    let s := (Combinatorics.parkingOutcome hy.isParkingFunction i).1
    ⟨lastTrue (isLuckySlot hy) s, lt_of_le_of_lt (lastTrue_le _ s)
      (Combinatorics.parkingOutcome hy.isParkingFunction i).2⟩
  else y i

/-- Definitional unfolding of `psiInv`. -/
theorem psiInv_def {n : ℕ} (y : Fin n → Fin n) (i : Fin n) :
    psiInv y i =
      if hy : Combinatorics.IsUnitIntervalParkingFunction y then
        let s := (Combinatorics.parkingOutcome hy.isParkingFunction i).1
        ⟨lastTrue (isLuckySlot hy) s, lt_of_le_of_lt (lastTrue_le _ s)
          (Combinatorics.parkingOutcome hy.isParkingFunction i).2⟩
      else y i := by rfl

/-- Evaluation of `psiInv` on any unit interval parking function `y`. -/
theorem psiInv_apply {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y) (i : Fin n) :
    (psiInv y i).1 =
      lastTrue (isLuckySlot hy) (Combinatorics.parkingOutcome hy.isParkingFunction i).1 := by
  rw [psiInv_def]; simp only [hy, ↓reduceDIte]

/-- For every unit interval parking function `y`, `psiInv y` is a Fubini ranking. -/
theorem isFubiniRanking_psiInv {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y) :
    IsFubiniRanking (psiInv y) := by
  rw [isFubiniRanking_iff]; intro i; let out := outOf hy; let t := (psiInv y i).1
  have ht_lucky : isLuckySlot hy t = true := by
    simpa [t, psiInv_apply hy i] using isLuckySlot_lastTrue hy (out i).2
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ psiInv y j < psiInv y i) =
      Finset.univ.filter fun j : Fin n ↦ (out j).1 < t := by
    ext j; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, psiInv_apply hy j]
    exact lastTrue_lt_iff ht_lucky (out j).1
  rw [hfilt]; trans (range t).card
  · exact card_bij (fun j _ ↦ (out j).1) (fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ out.injective (Fin.ext h))
      (fun u hu ↦ ⟨out.symm ⟨u, (mem_range.mp hu).trans (psiInv y i).2⟩,
        mem_filter.mpr ⟨mem_univ _, by simpa using mem_range.mp hu⟩, by simp⟩)
  · exact card_range t

/-- Left inverse identity: `psiInv (psiMap x) = x` for every Fubini ranking `x`. -/
theorem psiInv_psiMap {n : ℕ} {x : Fin n → Fin n} (hx : IsFubiniRanking x) :
    psiInv (psiMap x) = x := by
  let hy := isUnitIntervalParkingFunction_psiMap hx; let out := outOf hy
  suffices hslot : ∀ s : ℕ, ∀ i : Fin n, (out i).1 = s →
      lastTrue (isLuckySlot hy) s = (x i).1 from
    funext fun i ↦ Fin.ext ((psiInv_apply hy i).trans (hslot (out i).1 i rfl))
  intro s; induction s using Nat.strong_induction_on with | ind s ih =>
  intro i his
  have hs_eq : s = (x i).1 + (preTie x i).card := his ▸ parkingOutcome_psiMap hx i
  have hs_lt : s < n := his ▸ (out i).2
  have hcar : out.symm ⟨s, hs_lt⟩ = i := out.symm_apply_eq.mpr (Fin.ext his.symm)
  have hlucky : i ∈ luckyCars (psiMap x) ↔ (preTie x i).card = 0 := by
    rw [luckyCars_psiMap hx, mem_luckyCars_iff_of_isFubiniRanking hx, card_eq_zero,
      eq_empty_iff_forall_notMem]
    simp [preTie]
  rcases Nat.eq_zero_or_pos (preTie x i).card with hm0 | hmpos
  · rw [lastTrue_eq_self ((isLuckySlot_eq_true_iff hy hs_lt).mpr (hcar ▸ hlucky.mpr hm0)),
      hs_eq, hm0, add_zero]
  · obtain ⟨j', _, hjx, hkj⟩ := exists_preTie_eq x i (Nat.sub_lt hmpos one_pos)
    have hj_out : (out j').1 = s - 1 := by rw [parkingOutcome_psiMap hx j', hkj, hjx]; omega
    have hnl : isLuckySlot hy s = false := Bool.eq_false_iff.mpr fun ht ↦
      Nat.not_lt_zero _ ((hlucky.mp (hcar ▸ (isLuckySlot_eq_true_iff hy hs_lt).mp ht)) ▸ hmpos)
    have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel (by omega)
    rw [← hs1]; simp [lastTrue, hs1, hnl, ih (s - 1) (Nat.sub_lt (by omega) one_pos) j' hj_out,
      hjx]

/-- Right inverse identity: `psiMap (psiInv y) = y` for every unit interval PF `y`. -/
theorem psiMap_psiInv {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y) :
    psiMap (psiInv y) = y := by
  let x := psiInv y; have hx : IsFubiniRanking x := isFubiniRanking_psiInv hy
  let hpf := hy.isParkingFunction; let out := outOf hy
  funext i; apply Fin.ext; let s := out i; let r := x i
  have hr_eq : r.1 = lastTrue (isLuckySlot hy) s.1 := psiInv_apply hy i
  have hrs : r.1 ≤ s.1 := hr_eq ▸ lastTrue_le _ s.1
  let P := Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = r
  have hm_eq : P.card = s.1 - r.1 := by
    rw [← Nat.card_Ico r.1 s.1]
    refine card_bij (fun j _ ↦ (out j).1) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ out.injective (Fin.ext h)) (fun u hu ↦ ?_)
    · have hj' := (mem_filter.mp hj).2
      have hxj_slot : lastTrue (isLuckySlot hy) (out j).1 = r.1 :=
        (psiInv_apply hy j) ▸ congrArg Fin.val hj'.2
      have hlt_us : (out j).1 < s.1 := by
        by_contra hnot
        have hne : (out j).1 ≠ s.1 := fun h ↦ (ne_of_lt hj'.1) (out.injective (Fin.ext h))
        exact not_lt_of_gt hj'.1 (by
          simpa [out, s] using car_lt_of_lt_of_lastTrue_le hy
            (lt_of_le_of_ne (not_lt.mp hnot) hne.symm) (out j).2 (by omega))
      exact mem_Ico.mpr ⟨hxj_slot ▸ lastTrue_le _ (out j).1, hlt_us⟩
    · rw [mem_Ico] at hu
      refine ⟨out.symm ⟨u, hu.2.trans s.2⟩, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by simp⟩
      · simpa [out, s] using car_lt_of_lt_of_lastTrue_le hy hu.2 s.2 (hr_eq ▸ hu.1)
      · apply Fin.ext; rw [psiInv_apply hy]
        have hlu : isLuckySlot hy r.1 = true := by
          simpa [hr_eq] using isLuckySlot_lastTrue hy s.2
        have h1 := (lastTrue_eq_self hlu).symm.trans_le (lastTrue_mono (isLuckySlot hy) hu.1)
        have h2 := lastTrue_mono (isLuckySlot hy) hu.2.le
        simpa [out] using show lastTrue (isLuckySlot hy) u = r.1 by omega
  rw [psiMap_apply hx i]; change r.1 + (P.card - 1) = (y i).1; rw [hm_eq]
  rcases eq_or_lt_of_le hrs with heq | hlt
  · have hls : isLuckySlot hy s.1 = true := by
      simpa [← hr_eq, heq] using isLuckySlot_lastTrue hy s.2
    have hval : (y i).1 = s.1 := congrArg Fin.val
      ((mem_luckyCars_iff_parkingOutcome_eq hpf).mp
        (by simpa [out, s] using (isLuckySlot_eq_true_iff hy s.2).mp hls)).symm
    omega
  · have hnl' : out.symm s ∉ luckyCars y := fun hl ↦ by
      have := lastTrue_eq_self ((isLuckySlot_eq_true_iff hy s.2).mpr (by simpa [out, s] using hl))
      omega
    obtain ⟨_, hy_eq, _⟩ := unlucky_slot_step hy hnl'
    have hy_eq' : (y i).1 = s.1 - 1 := by simpa [out, s] using hy_eq
    omega

/-- `psiInv` preserves the exact set of lucky cars on unit interval parking functions. -/
theorem luckyCars_psiInv {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y) :
    luckyCars (psiInv y) = luckyCars y := by
  rw [← luckyCars_psiMap (isFubiniRanking_psiInv hy), psiMap_psiInv hy]

/-- `psiInv` preserves the number of lucky cars on unit interval parking functions. -/
theorem luckyCount_psiInv {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y) :
    luckyCount (psiInv y) = luckyCount y := by
  rw [luckyCount_def, luckyCount_def, luckyCars_psiInv hy]

/-- `psiInv` preserves and reflects weak monotonicity on unit interval parking functions. -/
theorem monotone_psiInv_iff {n : ℕ} {y : Fin n → Fin n}
    (hy : Combinatorics.IsUnitIntervalParkingFunction y) :
    Monotone (psiInv y) ↔ Monotone y := by
  have h := monotone_psiMap_iff (isFubiniRanking_psiInv hy)
  rw [psiMap_psiInv hy] at h; exact h.symm

/-- Bijection `ψ : FR_n ≃ UPF_n` between Fubini rankings and unit interval parking functions. -/
noncomputable def fubiniEquivUnitIntervalPFs (n : ℕ) :
    {x : Fin n → Fin n // x ∈ fubiniRankings n} ≃
      {y : Fin n → Fin n // y ∈ Combinatorics.unitIntervalParkingFunctions n} where
  toFun x :=
    ⟨psiMap x.1, Combinatorics.mem_unitIntervalParkingFunctions.mpr
      (isUnitIntervalParkingFunction_psiMap (mem_fubiniRankings.mp x.2))⟩
  invFun y :=
    ⟨psiInv y.1, mem_fubiniRankings.mpr
      (isFubiniRanking_psiInv (Combinatorics.mem_unitIntervalParkingFunctions.mp y.2))⟩
  left_inv x := Subtype.ext (psiInv_psiMap (mem_fubiniRankings.mp x.2))
  right_inv y := Subtype.ext (psiMap_psiInv (Combinatorics.mem_unitIntervalParkingFunctions.mp y.2))

/-- Underlying function of `fubiniEquivUnitIntervalPFs`. -/
theorem fubiniEquivUnitIntervalPFs_apply (n : ℕ)
    (x : {x : Fin n → Fin n // x ∈ fubiniRankings n}) :
    (fubiniEquivUnitIntervalPFs n x).1 = psiMap x.1 := by rfl

/-- Underlying function of `(fubiniEquivUnitIntervalPFs n).symm`. -/
theorem fubiniEquivUnitIntervalPFs_symm_apply (n : ℕ)
    (y : {y : Fin n → Fin n // y ∈ Combinatorics.unitIntervalParkingFunctions n}) :
    ((fubiniEquivUnitIntervalPFs n).symm y).1 = psiInv y.1 := by rfl

/-- `fubiniEquivUnitIntervalPFs` preserves `luckyCars`. -/
@[simp] theorem luckyCars_fubiniEquivUnitIntervalPFs (n : ℕ)
    (x : {x : Fin n → Fin n // x ∈ fubiniRankings n}) :
    luckyCars (fubiniEquivUnitIntervalPFs n x).1 = luckyCars x.1 :=
  fubiniEquivUnitIntervalPFs_apply n x ▸ luckyCars_psiMap (mem_fubiniRankings.mp x.2)

/-- `fubiniEquivUnitIntervalPFs` preserves `luckyCount`. -/
@[simp] theorem luckyCount_fubiniEquivUnitIntervalPFs (n : ℕ)
    (x : {x : Fin n → Fin n // x ∈ fubiniRankings n}) :
    luckyCount (fubiniEquivUnitIntervalPFs n x).1 = luckyCount x.1 :=
  fubiniEquivUnitIntervalPFs_apply n x ▸ luckyCount_psiMap (mem_fubiniRankings.mp x.2)

/-- `(fubiniEquivUnitIntervalPFs n).symm` preserves `luckyCars`. -/
@[simp] theorem luckyCars_fubiniEquivUnitIntervalPFs_symm (n : ℕ)
    (y : {y : Fin n → Fin n // y ∈ Combinatorics.unitIntervalParkingFunctions n}) :
    luckyCars ((fubiniEquivUnitIntervalPFs n).symm y).1 = luckyCars y.1 :=
  fubiniEquivUnitIntervalPFs_symm_apply n y ▸
    luckyCars_psiInv (Combinatorics.mem_unitIntervalParkingFunctions.mp y.2)

/-- `(fubiniEquivUnitIntervalPFs n).symm` preserves `luckyCount`. -/
@[simp] theorem luckyCount_fubiniEquivUnitIntervalPFs_symm (n : ℕ)
    (y : {y : Fin n → Fin n // y ∈ Combinatorics.unitIntervalParkingFunctions n}) :
    luckyCount ((fubiniEquivUnitIntervalPFs n).symm y).1 = luckyCount y.1 :=
  fubiniEquivUnitIntervalPFs_symm_apply n y ▸
    luckyCount_psiInv (Combinatorics.mem_unitIntervalParkingFunctions.mp y.2)

/-- Bijection `ψ : FR_n^↑ ≃ UPF_n^↑` between weakly increasing Fubini rankings and weakly
increasing unit interval parking functions. -/
noncomputable def weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs (n : ℕ) :
    {x : Fin n → Fin n // x ∈ weaklyIncFubiniRankings n} ≃
      {y : Fin n → Fin n // y ∈ weaklyIncUnitIntervalPFs n} where
  toFun x := let hx := mem_weaklyIncFubiniRankings.mp x.2
    ⟨psiMap x.1, mem_weaklyIncUnitIntervalPFs.mpr
      ⟨isUnitIntervalParkingFunction_psiMap hx.1, (monotone_psiMap_iff hx.1).mpr hx.2⟩⟩
  invFun y := let hy := mem_weaklyIncUnitIntervalPFs.mp y.2
    ⟨psiInv y.1, mem_weaklyIncFubiniRankings.mpr
      ⟨isFubiniRanking_psiInv hy.1, (monotone_psiInv_iff hy.1).mpr hy.2⟩⟩
  left_inv x := Subtype.ext (psiInv_psiMap (mem_weaklyIncFubiniRankings.mp x.2).1)
  right_inv y := Subtype.ext (psiMap_psiInv (mem_weaklyIncUnitIntervalPFs.mp y.2).1)

/-- Underlying function of `weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs`. -/
theorem weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs_apply (n : ℕ)
    (x : {x : Fin n → Fin n // x ∈ weaklyIncFubiniRankings n}) :
    (weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n x).1 = psiMap x.1 := by rfl

/-- Underlying function of `(weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n).symm`. -/
theorem weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs_symm_apply (n : ℕ)
    (y : {y : Fin n → Fin n // y ∈ weaklyIncUnitIntervalPFs n}) :
    ((weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n).symm y).1 = psiInv y.1 := by rfl

/-- `weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs` preserves `luckyCars`. -/
@[simp] theorem luckyCars_weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs (n : ℕ)
    (x : {x : Fin n → Fin n // x ∈ weaklyIncFubiniRankings n}) :
    luckyCars (weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n x).1 = luckyCars x.1 :=
  weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs_apply n x ▸
    luckyCars_psiMap (mem_weaklyIncFubiniRankings.mp x.2).1

/-- `weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs` preserves `luckyCount`. -/
@[simp] theorem luckyCount_weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs (n : ℕ)
    (x : {x : Fin n → Fin n // x ∈ weaklyIncFubiniRankings n}) :
    luckyCount (weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n x).1 = luckyCount x.1 :=
  weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs_apply n x ▸
    luckyCount_psiMap (mem_weaklyIncFubiniRankings.mp x.2).1

/-- `(weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n).symm` preserves `luckyCars`. -/
@[simp] theorem luckyCars_weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs_symm (n : ℕ)
    (y : {y : Fin n → Fin n // y ∈ weaklyIncUnitIntervalPFs n}) :
    luckyCars ((weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n).symm y).1 = luckyCars y.1 :=
  weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs_symm_apply n y ▸
    luckyCars_psiInv (mem_weaklyIncUnitIntervalPFs.mp y.2).1

/-- `(weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n).symm` preserves `luckyCount`. -/
@[simp] theorem luckyCount_weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs_symm (n : ℕ)
    (y : {y : Fin n → Fin n // y ∈ weaklyIncUnitIntervalPFs n}) :
    luckyCount ((weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n).symm y).1 = luckyCount y.1 :=
  weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs_symm_apply n y ▸
    luckyCount_psiInv (mem_weaklyIncUnitIntervalPFs.mp y.2).1

/-! ### 5. Enumerative transfer identities between `FR_n` and `UPF_n` -/

private lemma card_unitIntervalParkingFunctions_filter_eq {n : ℕ} (p : (Fin n → Fin n) → Prop)
    [DecidablePred p] (hp : ∀ x, IsFubiniRanking x → (p (psiMap x) ↔ p x)) :
    ((Combinatorics.unitIntervalParkingFunctions n).filter p).card =
      ((fubiniRankings n).filter p).card :=
  card_bij (fun y _ ↦ psiInv y)
    (fun _ hy ↦ by
      simp only [mem_filter, Combinatorics.mem_unitIntervalParkingFunctions,
        mem_fubiniRankings] at hy ⊢
      exact ⟨isFubiniRanking_psiInv hy.1,
        (hp _ (isFubiniRanking_psiInv hy.1)).mp (by simpa [psiMap_psiInv hy.1] using hy.2)⟩)
    (fun _ hy₁ _ hy₂ h ↦ by
      rw [← psiMap_psiInv (Combinatorics.mem_unitIntervalParkingFunctions.mp (mem_filter.mp hy₁).1),
        ← psiMap_psiInv (Combinatorics.mem_unitIntervalParkingFunctions.mp (mem_filter.mp hy₂).1),
        h])
    (fun x hx ↦ by
      simp only [mem_filter, mem_fubiniRankings,
        Combinatorics.mem_unitIntervalParkingFunctions] at hx ⊢
      exact ⟨psiMap x, ⟨isUnitIntervalParkingFunction_psiMap hx.1, (hp x hx.1).mpr hx.2⟩,
        psiInv_psiMap hx.1⟩)

/-- Total cardinality equality `|UPF_n| = |FR_n|`. -/
theorem card_unitIntervalParkingFunctions_eq_card_fubiniRankings (n : ℕ) :
    (Combinatorics.unitIntervalParkingFunctions n).card = (fubiniRankings n).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (fubiniEquivUnitIntervalPFs n)).symm

/-- `f_UPF(n, k) = f_FR(n, k)`. -/
theorem upfLuckyCount_eq_fubiniLuckyCount (n k : ℕ) :
    upfLuckyCount n k = fubiniLuckyCount n k := by
  rw [upfLuckyCount_def, fubiniLuckyCount_def]
  exact card_unitIntervalParkingFunctions_filter_eq (fun x ↦ luckyCount x = k)
    fun x hx ↦ by rw [luckyCount_psiMap hx]

/-- Weakly increasing cardinality equality `|UPF_n^↑| = |FR_n^↑|`. -/
theorem card_weaklyIncUnitIntervalPFs_eq_card_weaklyIncFubiniRankings (n : ℕ) :
    (weaklyIncUnitIntervalPFs n).card = (weaklyIncFubiniRankings n).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n)).symm

/-- `f_UPF^↑(n, k) = f_FR^↑(n, k)`. -/
theorem weakIncUpfLuckyCount_eq_weakIncFubiniLuckyCount (n k : ℕ) :
    weakIncUpfLuckyCount n k = weakIncFubiniLuckyCount n k := by
  rw [weakIncUpfLuckyCount_def, weakIncFubiniLuckyCount_def, weaklyIncUnitIntervalPFs_def,
    weaklyIncFubiniRankings_def, filter_filter, filter_filter]
  exact card_unitIntervalParkingFunctions_filter_eq (fun x ↦ Monotone x ∧ luckyCount x = k)
    fun x hx ↦ by rw [monotone_psiMap_iff hx, luckyCount_psiMap hx]

end Papers.arxiv_2510_27574
