module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Ferreri, Pamela E. Harris, Lucy
   Martinez, Eric Swartz, "Enumerating Vector Parking Functions and their Outcomes Based on
   Specified Lucky Cars", arXiv:2508.13917, https://arxiv.org/abs/2508.13917. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13917.ClassicalOutcomes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Prod.Lex.Basic

/-!
# Outcomes of `(m, n)`-Parking Functions with a Fixed Set of Lucky Cars

This module formalizes the fixed-lucky-set `(m, n)`-parking outcome results in Section 2
(`L405–500`) of Ferreri–Harris–Martinez–Swartz (`arXiv:2508.13917`), characterizing and enumerating
the parking outcomes of `(m, n)`-parking functions (`1 ≤ m ≤ n`) for a fixed lucky car set
`I : Finset (Fin m)`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_13917.mnParkPrefix`, `Papers.arxiv_2508_13917.mnParkCar?`,
  `Papers.arxiv_2508_13917.IsMNParkingFunction`, `Papers.arxiv_2508_13917.mnParkSpotOf`,
  `Papers.arxiv_2508_13917.mnLuckySet`, `Papers.arxiv_2508_13917.mnLuckyPF`:
  sequential `(m, n)`-parking process, parked spot map, lucky car sets, and `m = n` bridges.
* `Papers.arxiv_2508_13917.mnMultisetPerms`, `Papers.arxiv_2508_13917.mnOutcome`,
  `Papers.arxiv_2508_13917.mnOutcomeSet`:
  Definition 2.6, representing outcomes in `Sym_{m, n}` as
  functions `Fin n → Option (Fin m)` with `none` denoting a vacant spot.
* `Papers.arxiv_2508_13917.mem_mnOutcomeSet_iff`,
  `Papers.arxiv_2508_13917.mnOutcomeSet_nonempty_iff`:
  Theorem 2.7, characterizing outcomes of
  `(m, n)`-parking functions with lucky set `I`.
* `Papers.arxiv_2508_13917.card_mnOutcomeSet`,
  `Papers.arxiv_2508_13917.card_mnOutcomeSet_pow`,
  `Papers.arxiv_2508_13917.card_mnOutcomeSet_pow_two`,
  `Papers.arxiv_2508_13917.card_mnOutcomeSet_Iio`:
  Theorem 2.8 and Corollary 2.8.1.

## Source correspondence

* `Article.tex` (`arXiv:2508.13917`):
  - Section 2 (`L405–500`): Definition 2.6,
    Theorem 2.7,
    Theorem 2.8, and
    Corollary 2.8.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_13917

open Combinatorics

/-! ### Sequential `(m, n)`-parking process and lucky car sets -/

section MNParkingProcess

/-- Sequential occupied-spot finset after the first `k` cars (`k ≤ m`) of preference tuple
`α : Fin m → Fin n` attempt to park on `n` spots, returning `none` if any car fails to park. -/
def mnParkPrefix {m n : ℕ} (α : Fin m → Fin n) : (k : ℕ) → k ≤ m → Option (Finset (Fin n))
  | 0, _ => some ∅
  | k + 1, hk =>
    (mnParkPrefix α k (Nat.le_of_succ_le hk)).bind fun occ ↦
      (parkSpot? occ (α ⟨k, hk⟩)).map fun s ↦ insert s occ

/-- At `k = 0`, `mnParkPrefix` returns the empty occupied set `some ∅`. -/
@[simp, grind =]
theorem mnParkPrefix_zero {m n : ℕ} (α : Fin m → Fin n) (h0 : 0 ≤ m := Nat.zero_le m) :
    mnParkPrefix α 0 h0 = some ∅ := by rfl

/-- Step recurrence for `mnParkPrefix` as car `⟨k, hk⟩` attempts to park via `parkSpot?`. -/
theorem mnParkPrefix_succ {m n : ℕ} (α : Fin m → Fin n) {k : ℕ} (hk : k + 1 ≤ m) :
    mnParkPrefix α (k + 1) hk =
      (mnParkPrefix α k (Nat.le_of_succ_le hk)).bind fun occ ↦
        (parkSpot? occ (α ⟨k, hk⟩)).map fun s ↦ insert s occ := by rfl

/-- Optional spot assigned to car `i : Fin m` under preference tuple `α : Fin m → Fin n`. -/
def mnParkCar? {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) : Option (Fin n) :=
  (mnParkPrefix α i.1 i.isLt.le).bind fun occ ↦ parkSpot? occ (α i)

/-- Definitional unfolding of `mnParkCar?`. -/
theorem mnParkCar?_def {m n : ℕ} (α : Fin m → Fin n) (i : Fin m) :
    mnParkCar? α i = (mnParkPrefix α i.1 i.isLt.le).bind fun occ ↦ parkSpot? occ (α i) := by rfl

private lemma mnParkPrefix_isSome_mono {m n : ℕ} {α : Fin m → Fin n} {j k : ℕ}
    {hj : j ≤ m} {hk : k ≤ m} (hjk : j ≤ k) :
    (mnParkPrefix α k hk).isSome → (mnParkPrefix α j hj).isSome := by
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0; intro _; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact id
    · intro hs
      rw [mnParkPrefix_succ, Option.isSome_iff_exists] at hs
      obtain ⟨_, hs⟩ := hs; rw [Option.bind_eq_some_iff] at hs
      obtain ⟨occ, hocc, _⟩ := hs
      exact ih (hk := Nat.le_of_succ_le hk) (Nat.lt_succ_iff.mp hlt) (by simp [hocc])

private lemma mem_mnParkPrefix_iff {m n : ℕ} {α : Fin m → Fin n} {k : ℕ} {hk : k ≤ m}
    {occ : Finset (Fin n)} (h : mnParkPrefix α k hk = some occ) (s : Fin n) :
    s ∈ occ ↔ ∃ i : Fin m, i.1 < k ∧ mnParkCar? α i = some s := by
  induction k generalizing occ with
  | zero =>
    rw [mnParkPrefix_zero] at h; cases Option.some.inj h; simp
  | succ k ih =>
    rw [mnParkPrefix_succ, Option.bind_eq_some_iff] at h
    obtain ⟨occ₀, hocc₀, hmap⟩ := h
    rw [Option.map_eq_some_iff] at hmap
    obtain ⟨s₀, hs₀, rfl⟩ := hmap
    have hcar_k : mnParkCar? α ⟨k, hk⟩ = some s₀ := by
      rw [mnParkCar?_def]; dsimp only
      have hproof : (⟨k, hk⟩ : Fin m).isLt.le = Nat.le_of_succ_le hk := rfl
      rw [hproof, hocc₀, Option.bind_some, hs₀]
    rw [Finset.mem_insert, ih hocc₀]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, hik, hi⟩)
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hcar_k⟩
      · exact ⟨i, Nat.lt_succ_of_lt hik, hi⟩
    · rintro ⟨i, hik, hi⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hik) with hik_eq | hik_lt
      · have hieq : i = ⟨k, hk⟩ := Fin.ext hik_eq
        subst hieq; exact Or.inl (Option.some.inj (hi.symm.trans hcar_k))
      · exact Or.inr ⟨i, hik_lt, hi⟩

/-- Predicate asserting that `α : Fin m → Fin n` is an `(m, n)`-parking function, meaning all `m`
cars successfully park on the `n` spots under sequential greedy parking. -/
def IsMNParkingFunction {m n : ℕ} (α : Fin m → Fin n) : Prop :=
  (mnParkPrefix α m le_rfl).isSome

/-- Definitional equality for `IsMNParkingFunction`. -/
theorem isMNParkingFunction_def {m n : ℕ} (α : Fin m → Fin n) :
    IsMNParkingFunction α = (mnParkPrefix α m le_rfl).isSome := by rfl

/-- Characterization of `IsMNParkingFunction` via `(mnParkPrefix α m le_rfl).isSome`. -/
@[grind =]
theorem isMNParkingFunction_iff {m n : ℕ} {α : Fin m → Fin n} :
    IsMNParkingFunction α ↔ (mnParkPrefix α m le_rfl).isSome := by rfl

/-- Decidability of `IsMNParkingFunction`. -/
instance instDecidablePredIsMNParkingFunction {m n : ℕ} :
    DecidablePred (@IsMNParkingFunction m n) :=
  fun α ↦ inferInstanceAs (Decidable ((mnParkPrefix α m le_rfl).isSome = true))

/-- The finset `PF_{m, n}` of all `(m, n)`-parking functions `Fin m → Fin n`. -/
def mnParkingFunctions (m n : ℕ) : Finset (Fin m → Fin n) :=
  Finset.univ.filter IsMNParkingFunction

/-- Definitional unfolding of `mnParkingFunctions`. -/
theorem mnParkingFunctions_def (m n : ℕ) :
    mnParkingFunctions m n = Finset.univ.filter IsMNParkingFunction := by rfl

/-- Membership characterization for `mnParkingFunctions`. -/
@[simp, grind =]
theorem mem_mnParkingFunctions {m n : ℕ} {α : Fin m → Fin n} :
    α ∈ mnParkingFunctions m n ↔ IsMNParkingFunction α := by
  simp [mnParkingFunctions_def]

/-- Every car parks successfully under an `(m, n)`-parking function. -/
theorem mnParkCar?_isSome_of_isMNParkingFunction {m n : ℕ} {α : Fin m → Fin n}
    (hα : IsMNParkingFunction α) (i : Fin m) :
    (mnParkCar? α i).isSome := by
  have hs := mnParkPrefix_isSome_mono (hj := i.isLt) (hk := le_rfl) i.isLt hα
  rw [mnParkPrefix_succ, Option.isSome_iff_exists] at hs
  obtain ⟨_, hs⟩ := hs; rw [Option.bind_eq_some_iff] at hs
  obtain ⟨occ, hocc, hmap⟩ := hs; rw [Option.map_eq_some_iff] at hmap
  obtain ⟨s, hs_eq, _⟩ := hmap
  rw [mnParkCar?_def]
  have hproof : i.isLt.le = Nat.le_of_succ_le i.isLt := rfl
  rw [hproof, hocc, Option.bind_some]
  have hfin : (⟨i.1, i.isLt⟩ : Fin m) = i := Fin.ext rfl
  rw [hfin] at hs_eq; simp [hs_eq]

/-- The spot in `Fin n` where car `i : Fin m` parks under `(m, n)`-parking function `α`. -/
def mnParkSpotOf {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α) (i : Fin m) :
    Fin n :=
  (mnParkCar? α i).get (mnParkCar?_isSome_of_isMNParkingFunction hα i)

/-- Under an `(m, n)`-parking function, `mnParkCar? α i` evaluates to `some (mnParkSpotOf hα i)`. -/
@[simp, grind =]
theorem mnParkCar?_eq_some_mnParkSpotOf {m n : ℕ} {α : Fin m → Fin n}
    (hα : IsMNParkingFunction α) (i : Fin m) :
    mnParkCar? α i = some (mnParkSpotOf hα i) :=
  (Option.some_get _).symm

private lemma exists_occ_parkSpot?_mnParkSpotOf {m n : ℕ} {α : Fin m → Fin n}
    (hα : IsMNParkingFunction α) (i : Fin m) :
    ∃ occ : Finset (Fin n),
      mnParkPrefix α i.1 i.isLt.le = some occ ∧
        parkSpot? occ (α i) = some (mnParkSpotOf hα i) := by
  have h := mnParkCar?_eq_some_mnParkSpotOf hα i
  rwa [mnParkCar?_def, Option.bind_eq_some_iff] at h

/-- Every car parks at or to the right of its preferred spot under `mnParkSpotOf`. -/
theorem le_mnParkSpotOf {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α) (i : Fin m) :
    α i ≤ mnParkSpotOf hα i := by
  obtain ⟨occ, _, hs⟩ := exists_occ_parkSpot?_mnParkSpotOf hα i
  exact ((parkSpot?_eq_some_iff occ (α i) (mnParkSpotOf hα i)).mp hs).1

/-- Distinct cars park in distinct spots under `mnParkSpotOf`. -/
theorem mnParkSpotOf_injective {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α) :
    Function.Injective (mnParkSpotOf hα) := by
  have hlt_ne : ∀ {j i : Fin m}, j < i → mnParkSpotOf hα j ≠ mnParkSpotOf hα i := by
    intro j i hji heq
    obtain ⟨occ, hocc, hs⟩ := exists_occ_parkSpot?_mnParkSpotOf hα i
    have hnot : mnParkSpotOf hα i ∉ occ :=
      ((parkSpot?_eq_some_iff occ (α i) (mnParkSpotOf hα i)).mp hs).2.1
    exact hnot ((mem_mnParkPrefix_iff hocc _).mpr
      ⟨j, hji, by rw [mnParkCar?_eq_some_mnParkSpotOf hα, heq]⟩)
  intro i₁ i₂ heq
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq (hlt_ne hlt)
  · rfl
  · exact absurd heq.symm (hlt_ne hgt)

/-- Existence of an `(m, n)`-parking function forces `m ≤ n`. -/
theorem le_of_isMNParkingFunction {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α) :
    m ≤ n := by
  simpa using Fintype.card_le_of_injective (mnParkSpotOf hα) (mnParkSpotOf_injective hα)

/-- Any spot strictly between car `i`'s preference `α i` and its parked spot `mnParkSpotOf hα i`
is occupied by some earlier car `j < i`. -/
theorem exists_lt_mnParkSpotOf_eq {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α)
    {i : Fin m} {s : Fin n} (hαs : α i ≤ s) (hslt : s < mnParkSpotOf hα i) :
    ∃ j : Fin m, j < i ∧ mnParkSpotOf hα j = s := by
  obtain ⟨occ, hocc, hs⟩ := exists_occ_parkSpot?_mnParkSpotOf hα i
  have hmem : s ∈ occ :=
    ((parkSpot?_eq_some_iff occ (α i) (mnParkSpotOf hα i)).mp hs).2.2 s hαs hslt
  obtain ⟨j, hji, hjcar⟩ := (mem_mnParkPrefix_iff hocc s).mp hmem
  rw [mnParkCar?_eq_some_mnParkSpotOf hα] at hjcar
  exact ⟨j, hji, Option.some.inj hjcar⟩

/-- Uniqueness characterization of `mnParkSpotOf`: `mnParkSpotOf hα = f` if and only if `f` is
injective, dominates `α` pointwise, and every spot in `[α i, f i)` is occupied by some earlier
car `j < i`. -/
theorem mnParkSpotOf_eq_iff {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α)
    (f : Fin m → Fin n) :
    mnParkSpotOf hα = f ↔
      Function.Injective f ∧ (∀ i : Fin m, α i ≤ f i) ∧
        ∀ (i : Fin m) (s : Fin n), α i ≤ s → s < f i → ∃ j : Fin m, j < i ∧ f j = s := by
  constructor
  · rintro rfl
    exact ⟨mnParkSpotOf_injective hα, le_mnParkSpotOf hα,
      fun i s h1 h2 ↦ exists_lt_mnParkSpotOf_eq hα h1 h2⟩
  · rintro ⟨hinj, hle, hmin⟩
    funext i
    suffices h : ∀ (v : ℕ) (hv : v < m), mnParkSpotOf hα ⟨v, hv⟩ = f ⟨v, hv⟩ from h i.1 i.2
    intro v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro hv
      let iv : Fin m := ⟨v, hv⟩
      rcases lt_trichotomy (mnParkSpotOf hα iv) (f iv) with hlt | heq | hgt
      · obtain ⟨j, hji, hj_eq⟩ := hmin iv (mnParkSpotOf hα iv) (le_mnParkSpotOf hα iv) hlt
        have hj_ih := ih j.1 (Fin.lt_def.mp hji) j.2
        exact absurd (mnParkSpotOf_injective hα (hj_ih.trans hj_eq)) hji.ne
      · exact heq
      · obtain ⟨j, hji, hj_eq⟩ := exists_lt_mnParkSpotOf_eq hα (hle iv) hgt
        have hj_ih := ih j.1 (Fin.lt_def.mp hji) j.2
        exact absurd (hinj (hj_ih.symm.trans hj_eq)) hji.ne

/-- A preference tuple `α : Fin m → Fin n` is an `(m, n)`-parking function if and only if there
exists an injective spot assignment `f : Fin m → Fin n` dominating `α` pointwise. -/
theorem isMNParkingFunction_iff_exists_injective_le {m n : ℕ} (α : Fin m → Fin n) :
    IsMNParkingFunction α ↔ ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ i : Fin m, α i ≤ f i := by
  refine ⟨fun hα ↦ ⟨mnParkSpotOf hα, mnParkSpotOf_injective hα, le_mnParkSpotOf hα⟩, ?_⟩
  rintro ⟨f, hf, hle⟩
  rw [isMNParkingFunction_iff]
  suffices h : ∀ (k : ℕ) (hk : k ≤ m), (mnParkPrefix α k hk).isSome from h m le_rfl
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    rw [Option.isSome_iff_exists] at hprev
    obtain ⟨occ, hocc⟩ := hprev
    rw [mnParkPrefix_succ, hocc, Option.bind_some]
    by_contra hnot
    have hnone : parkSpot? occ (α ⟨k, hk⟩) = none := by
      cases hp : parkSpot? occ (α ⟨k, hk⟩) with
      | none => rfl
      | some s => simp [hp] at hnot
    have hall : ∀ s : Fin n, α ⟨k, hk⟩ ≤ s → s ∈ occ :=
      (parkSpot?_eq_none_iff occ (α ⟨k, hk⟩)).mp hnone
    let B : Finset (Fin n) := Finset.univ.filter fun b : Fin n ↦ ∀ s : Fin n, b ≤ s → s ∈ occ
    have hBne : B.Nonempty := ⟨α ⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
    let b₀ : Fin n := B.min' hBne
    have hb₀_le : b₀ ≤ α ⟨k, hk⟩ :=
      Finset.min'_le B (α ⟨k, hk⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    have hb₀_mem : ∀ s : Fin n, b₀ ≤ s → s ∈ occ :=
      (Finset.mem_filter.mp (Finset.min'_mem B hBne)).2
    have hcar_ge : ∀ (j : Fin m) (s : Fin n),
        j.1 < k → mnParkCar? α j = some s → b₀ ≤ s → b₀ ≤ α j := by
      intro j s hjk hjcar hbs
      by_contra hlt_raw
      have hlt : α j < b₀ := not_le.mp hlt_raw
      have hb₀_pos : 0 < b₀.1 := Nat.pos_of_ne_zero fun hz ↦ by
        have := Fin.lt_def.mp hlt; omega
      let prev : Fin n := ⟨b₀.1 - 1, by omega⟩
      have hprev_lt : prev < b₀ := Fin.lt_def.mpr (by dsimp only [prev]; omega)
      have hprev_not_occ : prev ∉ occ := fun hmem ↦ by
        have hprev_B : prev ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t hpt ↦ by
          rcases eq_or_lt_of_le hpt with rfl | hlt_t
          · exact hmem
          · refine hb₀_mem t (Fin.le_def.mpr ?_)
            have := Fin.lt_def.mp hlt_t; dsimp [prev] at this; omega⟩
        exact not_le_of_gt hprev_lt (Finset.min'_le B prev hprev_B)
      rw [mnParkCar?_def, Option.bind_eq_some_iff] at hjcar
      obtain ⟨occ_j, hocc_j, hs_j⟩ := hjcar
      have hα_prev : α j ≤ prev := Fin.le_def.mpr (by
        have := Fin.lt_def.mp hlt; dsimp [prev]; omega)
      have hprev_in_j : prev ∈ occ_j :=
        ((parkSpot?_eq_some_iff occ_j (α j) s).mp hs_j).2.2 prev hα_prev (hprev_lt.trans_le hbs)
      obtain ⟨i, hij, hicar⟩ := (mem_mnParkPrefix_iff hocc_j prev).mp hprev_in_j
      exact hprev_not_occ ((mem_mnParkPrefix_iff hocc prev).mpr ⟨i, hij.trans hjk, hicar⟩)
    let U : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ b₀ ≤ s
    let C : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 ≤ k ∧ b₀ ≤ α i
    have hk_mem : ⟨k, hk⟩ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hb₀_le⟩
    have hU_le : U.card ≤ (C.erase ⟨k, hk⟩).card := by
      have hex : ∀ s ∈ U, ∃ j : Fin m, j.1 < k ∧ mnParkCar? α j = some s := fun s hs ↦
        (mem_mnParkPrefix_iff hocc s).mp (hb₀_mem s (Finset.mem_filter.mp hs).2)
      choose g hg_lt hg_car using hex
      refine Finset.card_le_card_of_injOn (fun s ↦ if hs : s ∈ U then g s hs else ⟨k, hk⟩)
        (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
      · simp only [Finset.mem_coe] at hs
        simp only [hs, ↓reduceDIte]
        refine Finset.mem_erase.mpr ⟨fun h ↦ (hg_lt s hs).ne (congrArg Fin.val h), ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hg_lt s hs).le,
          hcar_ge _ s (hg_lt s hs) (hg_car s hs) (Finset.mem_filter.mp hs).2⟩
      · simp only [Finset.mem_coe] at hs₁ hs₂
        simp only [hs₁, hs₂, ↓reduceDIte] at heq
        exact Option.some.inj ((hg_car s₁ hs₁).symm.trans
          ((congrArg (mnParkCar? α) heq).trans (hg_car s₂ hs₂)))
    have hC_le : C.card ≤ U.card :=
      Finset.card_le_card_of_injOn f
        (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2.trans (hle i)⟩)
        (fun _ _ _ _ h ↦ hf h)
    have hC_erase : (C.erase ⟨k, hk⟩).card + 1 = C.card := Finset.card_erase_add_one hk_mem
    omega

private lemma mnParkPrefix_self_eq_parkPrefix {n : ℕ} (x : Fin n → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n), mnParkPrefix x k hk = parkPrefix x k hk
  | 0, _ => by rw [mnParkPrefix_zero, parkPrefix_zero]
  | k + 1, hk => by
    rw [mnParkPrefix_succ, parkPrefix_succ,
      mnParkPrefix_self_eq_parkPrefix x k (Nat.le_of_succ_le hk)]

private lemma mnParkCar?_self_eq_parkCar? {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    mnParkCar? x i = parkCar? x i := by
  rw [mnParkCar?_def, parkCar?_def, mnParkPrefix_self_eq_parkPrefix]

/-- At `m = n`, `IsMNParkingFunction x` agrees with the classical predicate
`IsParkingFunction x`. -/
theorem isMNParkingFunction_self_iff {n : ℕ} (x : Fin n → Fin n) :
    IsMNParkingFunction x ↔ IsParkingFunction x := by
  rw [isMNParkingFunction_iff, mnParkPrefix_self_eq_parkPrefix,
    parkPrefix_isSome_iff_isParkingFunction]

/-- At `m = n`, `mnParkSpotOf` agrees pointwise with `Combinatorics.parkingOutcome`. -/
theorem mnParkSpotOf_self_eq_parkingOutcome {n : ℕ} {x : Fin n → Fin n}
    (hmn : IsMNParkingFunction x) (hx : IsParkingFunction x) (i : Fin n) :
    mnParkSpotOf hmn i = parkingOutcome hx i := by
  apply Option.some.inj
  rw [← mnParkCar?_eq_some_mnParkSpotOf, mnParkCar?_self_eq_parkCar?,
    parkCar?_eq_some_parkingOutcome]

/-- The lucky set `Lucky(α)` of cars that park in their preferred spot under `α`. -/
def mnLuckySet {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ mnParkSpotOf hα i = α i

/-- Definitional unfolding of `mnLuckySet`. -/
theorem mnLuckySet_def {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α) :
    mnLuckySet hα = Finset.univ.filter fun i : Fin m ↦ mnParkSpotOf hα i = α i := by rfl

/-- Membership characterization for `mnLuckySet`. -/
@[simp, grind =]
theorem mem_mnLuckySet {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α) (i : Fin m) :
    i ∈ mnLuckySet hα ↔ mnParkSpotOf hα i = α i := by simp [mnLuckySet_def]

/-- Car `0` is always lucky in any `(m, n)`-parking function when `0 < m`. -/
theorem zero_mem_mnLuckySet {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α)
    (hm : 0 < m) : ⟨0, hm⟩ ∈ mnLuckySet hα := by
  rw [mem_mnLuckySet]
  apply Option.some.inj
  rw [← mnParkCar?_eq_some_mnParkSpotOf, mnParkCar?_def]
  dsimp only
  rw [mnParkPrefix_zero, Option.bind_some, parkSpot?_eq_some_iff]
  exact ⟨le_rfl, Finset.notMem_empty _, fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl _)⟩

/-- The finset of `(m, n)`-parking functions having exact lucky set `I : Finset (Fin m)`. -/
def mnLuckyPF (m n : ℕ) (I : Finset (Fin m)) : Finset (Fin m → Fin n) :=
  (mnParkingFunctions m n).filter fun α ↦
    if hα : IsMNParkingFunction α then mnLuckySet hα = I else False

/-- Definitional unfolding of `mnLuckyPF`. -/
theorem mnLuckyPF_def (m n : ℕ) (I : Finset (Fin m)) :
    mnLuckyPF m n I = (mnParkingFunctions m n).filter fun α ↦
      if hα : IsMNParkingFunction α then mnLuckySet hα = I else False := by rfl

/-- Membership characterization for `mnLuckyPF`. -/
@[simp, grind =]
theorem mem_mnLuckyPF {m n : ℕ} {I : Finset (Fin m)} {α : Fin m → Fin n} :
    α ∈ mnLuckyPF m n I ↔ ∃ hα : IsMNParkingFunction α, mnLuckySet hα = I := by
  rw [mnLuckyPF_def, Finset.mem_filter, mem_mnParkingFunctions]
  constructor
  · rintro ⟨hα, hc⟩
    split_ifs at hc
    exact ⟨hα, hc⟩
  · rintro ⟨hα, hI⟩
    refine ⟨hα, ?_⟩
    split_ifs
    exact hI

end MNParkingProcess

/-! ### Multiset permutation outcomes and outcome sets -/

section MNOutcomeCharacterization

/-- The finset `Sym_{m, n}` of `(m, n)`-outcome words `π : Fin n → Option (Fin m)`, where `none`
represents a vacant spot and each car `c : Fin m` appears at a unique spot `s : Fin n`. -/
noncomputable def mnMultisetPerms (m n : ℕ) : Finset (Fin n → Option (Fin m)) :=
  @Finset.filter (Fin n → Option (Fin m))
    (fun π ↦ ∀ c : Fin m, ∃! s : Fin n, π s = some c)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `mnMultisetPerms`. -/
theorem mnMultisetPerms_def (m n : ℕ) :
    mnMultisetPerms m n =
      @Finset.filter (Fin n → Option (Fin m))
        (fun π ↦ ∀ c : Fin m, ∃! s : Fin n, π s = some c)
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `mnMultisetPerms`. -/
@[simp, grind =]
theorem mem_mnMultisetPerms {m n : ℕ} {π : Fin n → Option (Fin m)} :
    π ∈ mnMultisetPerms m n ↔ ∀ c : Fin m, ∃! s : Fin n, π s = some c := by
  rw [mnMultisetPerms_def]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (by simp)

private noncomputable def spotOfPerm {m n : ℕ} {π : Fin n → Option (Fin m)}
    (hπ : π ∈ mnMultisetPerms m n) : Fin m ↪ Fin n where
  toFun c := ((mem_mnMultisetPerms.mp hπ c).exists).choose
  inj' c₁ c₂ heq := by
    have h1 : π (((mem_mnMultisetPerms.mp hπ c₁).exists).choose) = some c₁ :=
      ((mem_mnMultisetPerms.mp hπ c₁).exists).choose_spec
    have h2 : π (((mem_mnMultisetPerms.mp hπ c₂).exists).choose) = some c₂ :=
      ((mem_mnMultisetPerms.mp hπ c₂).exists).choose_spec
    exact Option.some.inj ((h1.symm.trans (congrArg π heq)).trans h2)

private lemma apply_spotOfPerm {m n : ℕ} {π : Fin n → Option (Fin m)}
    (hπ : π ∈ mnMultisetPerms m n) (c : Fin m) :
    π (spotOfPerm hπ c) = some c :=
  ((mem_mnMultisetPerms.mp hπ c).exists).choose_spec

private lemma eq_some_iff_spotOfPerm {m n : ℕ} {π : Fin n → Option (Fin m)}
    (hπ : π ∈ mnMultisetPerms m n) (s : Fin n) (c : Fin m) :
    π s = some c ↔ spotOfPerm hπ c = s := by
  refine ⟨fun hs ↦ ?_, fun h ↦ h ▸ apply_spotOfPerm hπ c⟩
  obtain ⟨s₀, hs₀, huniq⟩ := mem_mnMultisetPerms.mp hπ c
  exact (huniq (spotOfPerm hπ c) (apply_spotOfPerm hπ c)).trans (huniq s hs).symm

/-- Every `π ∈ mnMultisetPerms m n` has `m ≤ n` and exactly `n - m` vacant spots (`π s = none`). -/
theorem card_filter_none_of_mem_mnMultisetPerms {m n : ℕ} {π : Fin n → Option (Fin m)}
    (hπ : π ∈ mnMultisetPerms m n) :
    (Finset.univ.filter fun s : Fin n ↦ π s = none).card = n - m := by
  have hcompl : (Finset.univ.filter fun s : Fin n ↦ π s = none) =
      Finset.univ \ (Finset.univ : Finset (Fin m)).map (spotOfPerm hπ) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_map]
    cases hs : π s with
    | none =>
      refine ⟨fun _ ⟨c, hc⟩ ↦ ?_, fun _ ↦ rfl⟩
      have h := apply_spotOfPerm hπ c; rw [hc, hs] at h; cases h
    | some c =>
      simp only [reduceCtorEq, false_iff, not_not]
      exact ⟨c, (eq_some_iff_spotOfPerm hπ s c).mp hs⟩
  rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The parking outcome `O(α) : Fin n → Option (Fin m)` of an `(m, n)`-parking function `α`,
mapping spot `s` to `some c` if car `c` parked in spot `s` and `none` if spot `s` remained
vacant. -/
def mnOutcome {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α) (s : Fin n) :
    Option (Fin m) :=
  (List.finRange m).find? fun c ↦ mnParkSpotOf hα c == s

/-- Definitional unfolding of `mnOutcome`. -/
theorem mnOutcome_def {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α) (s : Fin n) :
    mnOutcome hα s = (List.finRange m).find? fun c ↦ mnParkSpotOf hα c == s := by rfl

/-- Spot `s` in `mnOutcome hα` contains `some c` if and only if car `c` parked in spot `s`. -/
@[simp, grind =]
theorem mnOutcome_eq_some_iff {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α)
    (s : Fin n) (c : Fin m) :
    mnOutcome hα s = some c ↔ mnParkSpotOf hα c = s := by
  rw [mnOutcome_def]
  constructor
  · intro h
    have h' := List.find?_some h
    exact beq_iff_eq.mp h'
  · intro hcs
    have hisSome : ((List.finRange m).find? fun c' ↦ mnParkSpotOf hα c' == s).isSome :=
      List.find?_isSome.mpr ⟨c, List.mem_finRange c, beq_iff_eq.mpr hcs⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hisSome
    rw [hc', Option.some.injEq]
    have hc'' := List.find?_some hc'
    exact mnParkSpotOf_injective hα ((beq_iff_eq.mp hc'').trans hcs.symm)

/-- Spot `s` in `mnOutcome hα` is `none` if and only if no car parked in spot `s`. -/
theorem mnOutcome_eq_none_iff {m n : ℕ} {α : Fin m → Fin n} (hα : IsMNParkingFunction α)
    (s : Fin n) :
    mnOutcome hα s = none ↔ ∀ c : Fin m, mnParkSpotOf hα c ≠ s := by
  cases ho : mnOutcome hα s with
  | none =>
    simp only [true_iff]
    intro c hc
    have := (mnOutcome_eq_some_iff hα s c).mpr hc
    rw [ho] at this; cases this
  | some c =>
    simp only [reduceCtorEq, false_iff, not_forall, not_ne_iff]
    exact ⟨c, (mnOutcome_eq_some_iff hα s c).mp ho⟩

/-- Every `mnOutcome hα` lies in `mnMultisetPerms m n`. -/
theorem mnOutcome_mem_mnMultisetPerms {m n : ℕ} {α : Fin m → Fin n}
    (hα : IsMNParkingFunction α) :
    mnOutcome hα ∈ mnMultisetPerms m n := by
  rw [mem_mnMultisetPerms]
  intro c
  exact ⟨mnParkSpotOf hα c, (mnOutcome_eq_some_iff hα _ c).mpr rfl,
    fun s hs ↦ ((mnOutcome_eq_some_iff hα s c).mp hs).symm⟩

/-- The finset `O_{m, n}(I)` of outcomes of `(m, n)`-parking functions with lucky car set `I`. -/
def mnOutcomeSet (m n : ℕ) (I : Finset (Fin m)) : Finset (Fin n → Option (Fin m)) :=
  (mnLuckyPF m n I).attach.image fun α ↦ mnOutcome (mem_mnLuckyPF.mp α.2).1

/-- Definitional unfolding of `mnOutcomeSet`. -/
theorem mnOutcomeSet_def (m n : ℕ) (I : Finset (Fin m)) :
    mnOutcomeSet m n I =
      (mnLuckyPF m n I).attach.image fun α ↦ mnOutcome (mem_mnLuckyPF.mp α.2).1 := by rfl

/-- Membership characterization for `mnOutcomeSet`. -/
@[simp, grind =]
theorem mem_mnOutcomeSet {m n : ℕ} {I : Finset (Fin m)} {π : Fin n → Option (Fin m)} :
    π ∈ mnOutcomeSet m n I ↔
      ∃ (α : Fin m → Fin n) (hα : IsMNParkingFunction α),
        mnLuckySet hα = I ∧ mnOutcome hα = π := by
  rw [mnOutcomeSet_def, Finset.mem_image]
  refine ⟨?_, fun ⟨α, hα, hI, hπ⟩ ↦
    ⟨⟨α, mem_mnLuckyPF.mpr ⟨hα, hI⟩⟩, Finset.mem_attach _ _, hπ⟩⟩
  rintro ⟨α, _, rfl⟩
  exact ⟨α.1, (mem_mnLuckyPF.mp α.2).1, (mem_mnLuckyPF.mp α.2).2, rfl⟩

/-- Reduced characterization of `mnOutcomeSet m n I` for `1 ≤ m ≤ n`: `π ∈ mnOutcomeSet m n I`
if and only if `π ∈ mnMultisetPerms m n`, any car at spot `0` or immediately following a vacant
spot lies in `I`, and any adjacent car descent `c₂ < c₁` lands in `I`. -/
theorem mem_mnOutcomeSet_iff_one_three {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (I : Finset (Fin m)) (π : Fin n → Option (Fin m)) :
    π ∈ mnOutcomeSet m n I ↔
      π ∈ mnMultisetPerms m n ∧
        (∀ c : Fin m, π ⟨0, lt_of_lt_of_le hm hmn⟩ = some c → c ∈ I) ∧
        (∀ (s : Fin n) (hs : s.1 + 1 < n) (c : Fin m),
          π s = none → π ⟨s.1 + 1, hs⟩ = some c → c ∈ I) ∧
        (∀ (s : Fin n) (hs : s.1 + 1 < n) (c₁ c₂ : Fin m),
          π s = some c₁ → π ⟨s.1 + 1, hs⟩ = some c₂ → c₂ < c₁ → c₂ ∈ I) := by
  let hn : 0 < n := lt_of_lt_of_le hm hmn
  rw [mem_mnOutcomeSet]
  constructor
  · rintro ⟨α, hα, rfl, rfl⟩
    refine ⟨mnOutcome_mem_mnMultisetPerms hα, ?_, ?_, ?_⟩
    · intro c hc
      rw [mem_mnLuckySet]
      have hsp := (mnOutcome_eq_some_iff hα ⟨0, hn⟩ c).mp hc
      exact hsp.trans (le_antisymm (Fin.le_def.mpr (Nat.zero_le _))
        (hsp ▸ le_mnParkSpotOf hα c))
    · intro s hs c hnone hsome
      rw [mem_mnLuckySet]
      have hsp := (mnOutcome_eq_some_iff hα ⟨s.1 + 1, hs⟩ c).mp hsome
      by_contra hne
      have hαs : α c ≤ s := by
        have hle := Fin.le_def.mp (le_mnParkSpotOf hα c)
        rw [hsp] at hle
        have hnev : (α c).1 ≠ s.1 + 1 := fun heq ↦ hne (hsp.trans (Fin.ext heq.symm))
        exact Fin.le_def.mpr (by dsimp only at hle; omega)
      have hslt : s < mnParkSpotOf hα c := by
        rw [hsp]; exact Fin.lt_def.mpr (Nat.lt_succ_self s.1)
      obtain ⟨j, _, hj⟩ := exists_lt_mnParkSpotOf_eq hα hαs hslt
      exact (mnOutcome_eq_none_iff hα s).mp hnone j hj
    · intro s hs c₁ c₂ hs₁ hs₂ hlt
      rw [mem_mnLuckySet]
      have hsp₁ := (mnOutcome_eq_some_iff hα s c₁).mp hs₁
      have hsp₂ := (mnOutcome_eq_some_iff hα ⟨s.1 + 1, hs⟩ c₂).mp hs₂
      by_contra hne
      have hαs : α c₂ ≤ s := by
        have hle := Fin.le_def.mp (le_mnParkSpotOf hα c₂)
        rw [hsp₂] at hle
        have hnev : (α c₂).1 ≠ s.1 + 1 := fun heq ↦ hne (hsp₂.trans (Fin.ext heq.symm))
        exact Fin.le_def.mpr (by dsimp only at hle; omega)
      have hslt : s < mnParkSpotOf hα c₂ := by
        rw [hsp₂]; exact Fin.lt_def.mpr (Nat.lt_succ_self s.1)
      obtain ⟨j, hjc₂, hj⟩ := exists_lt_mnParkSpotOf_eq hα hαs hslt
      have hjc₁ : j = c₁ := mnParkSpotOf_injective hα (hj.trans hsp₁.symm)
      exact absurd (hjc₁ ▸ hjc₂) (not_lt_of_gt hlt)
  · rintro ⟨hπ, h1a, h1b, h3⟩
    classical
    let f : Fin m → Fin n := spotOfPerm hπ
    have hf0 : ∀ c : Fin m, c ∉ I → (f c).1 ≠ 0 := fun c hc h0 ↦ hc (h1a c (by
      have heq : f c = ⟨0, hn⟩ := Fin.ext h0
      simpa [f, heq] using apply_spotOfPerm hπ c))
    let α : Fin m → Fin n := fun c ↦
      if c ∈ I then f c else ⟨(f c).1 - 1, Nat.sub_lt_of_lt (f c).2⟩
    have hα_le : ∀ c : Fin m, α c ≤ f c := fun c ↦ by
      dsimp only [α]; split_ifs; · exact le_rfl
      · exact Fin.le_def.mpr (Nat.sub_le _ _)
    have hα : IsMNParkingFunction α :=
      (isMNParkingFunction_iff_exists_injective_le α).mpr ⟨f, (spotOfPerm hπ).injective, hα_le⟩
    have hspot : mnParkSpotOf hα = f := by
      rw [mnParkSpotOf_eq_iff hα f]
      refine ⟨(spotOfPerm hπ).injective, hα_le, fun c s hαs hslt ↦ ?_⟩
      by_cases hcI : c ∈ I
      · simp only [α, hcI, ↓reduceIte] at hαs
        exact absurd (hαs.trans_lt hslt) (lt_irrefl _)
      · have hnz := hf0 c hcI
        simp only [α, hcI, ↓reduceIte] at hαs
        have hs1 : s.1 + 1 < n := by
          have := (f c).2; have := Fin.le_def.mp hαs; dsimp only at this; omega
        have hfc : (⟨s.1 + 1, hs1⟩ : Fin n) = f c := by
          apply Fin.ext
          have h1 := Fin.le_def.mp hαs; have h2 := Fin.lt_def.mp hslt
          dsimp only at h1 ⊢; omega
        have hπ_fc : π ⟨s.1 + 1, hs1⟩ = some c := by rw [hfc]; exact apply_spotOfPerm hπ c
        cases hπs : π s with
        | none => exact absurd (h1b s hs1 c hπs hπ_fc) hcI
        | some j =>
          have hfj : f j = s := (eq_some_iff_spotOfPerm hπ s j).mp hπs
          have hjne : j ≠ c := fun h ↦ hslt.ne (hfj.symm.trans (congrArg f h))
          have hjlt : j < c := lt_of_le_of_ne (not_lt.mp fun hgt ↦
            hcI (h3 s hs1 j c hπs hπ_fc hgt)) hjne
          exact ⟨j, hjlt, hfj⟩
    refine ⟨α, hα, ?_, ?_⟩
    · ext c
      rw [mem_mnLuckySet, hspot]
      dsimp only [α]
      split_ifs with hcI
      · simp [hcI]
      · refine iff_of_false (fun heq ↦ ?_) hcI
        have hnz := hf0 c hcI
        have := congrArg Fin.val heq; dsimp only at this; omega
    · funext s
      cases hπs : π s with
      | none =>
        rw [mnOutcome_eq_none_iff]
        intro c hc
        rw [hspot] at hc
        dsimp only [f] at hc
        have := apply_spotOfPerm hπ c
        rw [hc, hπs] at this; cases this
      | some c =>
        exact (mnOutcome_eq_some_iff hα s c).mpr
          (hspot.symm ▸ (eq_some_iff_spotOfPerm hπ s c).mp hπs)

/-- Full characterization of `mnOutcomeSet m n I` for `1 ≤ m ≤ n`: `π ∈ mnOutcomeSet m n I`
if and only if `π ∈ mnMultisetPerms m n` and prepending a vacant spot at `0` satisfies:
(1) every car at spot `0` or immediately after `none` belongs to `I`,
(2) whenever `c₁ ∈ I` is immediately followed by a car `c₂ ∉ I`, we have `c₁ < c₂`, and
(3) whenever car `c₁` is immediately followed by `c₂ < c₁`, we have `c₂ ∈ I`. -/
theorem mem_mnOutcomeSet_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (I : Finset (Fin m)) (π : Fin n → Option (Fin m)) :
    π ∈ mnOutcomeSet m n I ↔
      π ∈ mnMultisetPerms m n ∧
        ((∀ c : Fin m, π ⟨0, lt_of_lt_of_le hm hmn⟩ = some c → c ∈ I) ∧
          ∀ (s : Fin n) (hs : s.1 + 1 < n) (c : Fin m),
            π s = none → π ⟨s.1 + 1, hs⟩ = some c → c ∈ I) ∧
        (∀ (s : Fin n) (hs : s.1 + 1 < n) (c₁ c₂ : Fin m),
          π s = some c₁ → c₁ ∈ I → π ⟨s.1 + 1, hs⟩ = some c₂ → c₂ ∉ I → c₁ < c₂) ∧
        (∀ (s : Fin n) (hs : s.1 + 1 < n) (c₁ c₂ : Fin m),
          π s = some c₁ → π ⟨s.1 + 1, hs⟩ = some c₂ → c₂ < c₁ → c₂ ∈ I) := by
  rw [mem_mnOutcomeSet_iff_one_three hm hmn I π]
  refine ⟨fun ⟨hπ, h1a, h1b, h3⟩ ↦ ⟨hπ, ⟨h1a, h1b⟩, ?_, h3⟩,
    fun ⟨hπ, ⟨h1a, h1b⟩, _, h3⟩ ↦ ⟨hπ, h1a, h1b, h3⟩⟩
  intro s hs c₁ c₂ hs₁ _ hs₂ hc₂
  have hle : c₁ ≤ c₂ := not_lt.mp fun hlt ↦ hc₂ (h3 s hs c₁ c₂ hs₁ hs₂ hlt)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  subst heq
  have hsp1 := (eq_some_iff_spotOfPerm hπ s c₁).mp hs₁
  have hsp2 := (eq_some_iff_spotOfPerm hπ ⟨s.1 + 1, hs⟩ c₁).mp hs₂
  have := congrArg Fin.val (hsp1.symm.trans hsp2); dsimp only at this; omega

/-- If `π ∈ mnMultisetPerms m n` (`1 ≤ m ≤ n`) satisfies the vacant-spot and descent conditions
for `I`, then car `0` belongs to `I`. -/
theorem zero_mem_of_mnOutcome_cond {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {I : Finset (Fin m)}
    {π : Fin n → Option (Fin m)} (hπ : π ∈ mnMultisetPerms m n)
    (h1a : ∀ c : Fin m, π ⟨0, lt_of_lt_of_le hm hmn⟩ = some c → c ∈ I)
    (h1b : ∀ (s : Fin n) (hs : s.1 + 1 < n) (c : Fin m),
      π s = none → π ⟨s.1 + 1, hs⟩ = some c → c ∈ I)
    (h3 : ∀ (s : Fin n) (hs : s.1 + 1 < n) (c₁ c₂ : Fin m),
      π s = some c₁ → π ⟨s.1 + 1, hs⟩ = some c₂ → c₂ < c₁ → c₂ ∈ I) :
    ⟨0, hm⟩ ∈ I := by
  let c₀ : Fin m := ⟨0, hm⟩
  let p : Fin n := spotOfPerm hπ c₀
  have hp_some : π p = some c₀ := apply_spotOfPerm hπ c₀
  by_cases hp0 : p.1 = 0
  · have hp : p = ⟨0, lt_of_lt_of_le hm hmn⟩ := Fin.ext hp0
    exact h1a c₀ (hp ▸ hp_some)
  · let prev : Fin n := ⟨p.1 - 1, by omega⟩
    have hprev : prev.1 + 1 < n := by dsimp only [prev]; omega
    have hsucc : (⟨prev.1 + 1, hprev⟩ : Fin n) = p := Fin.ext (by dsimp only [prev]; omega)
    have hnext : π ⟨prev.1 + 1, hprev⟩ = some c₀ := hsucc ▸ hp_some
    cases hπ_prev : π prev with
    | none => exact h1b prev hprev c₀ hπ_prev hnext
    | some c₁ =>
      have hc₁_ne : c₁ ≠ c₀ := fun h ↦ by
        have h1 := (eq_some_iff_spotOfPerm hπ prev c₀).mp (h ▸ hπ_prev)
        have := congrArg Fin.val h1; dsimp only [p, prev] at this; omega
      have hc₀_lt : c₀ < c₁ := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hc₁_ne (Fin.ext h))
      exact h3 prev hprev c₁ c₀ hπ_prev hnext hc₀_lt

/-- For `1 ≤ m ≤ n`, `mnOutcomeSet m n I` is nonempty if and only if `⟨0, hm⟩ ∈ I`. -/
theorem mnOutcomeSet_nonempty_iff {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (I : Finset (Fin m)) :
    (mnOutcomeSet m n I).Nonempty ↔ ⟨0, hm⟩ ∈ I := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨hperm, h1a, h1b, h3⟩ := (mem_mnOutcomeSet_iff_one_three hm hmn I π).mp hπ
    exact zero_mem_of_mnOutcome_cond hm hmn hperm h1a h1b h3
  · intro h0
    let π : Fin n → Option (Fin m) := fun s ↦ if hs : s.1 < m then some ⟨s.1, hs⟩ else none
    refine ⟨π, (mem_mnOutcomeSet_iff_one_three hm hmn I π).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [mem_mnMultisetPerms]
      intro c
      refine ⟨⟨c.1, lt_of_lt_of_le c.2 hmn⟩, by simp [π, c.2], fun s hs ↦ ?_⟩
      dsimp only [π] at hs
      split_ifs at hs with hsm
      have hval : s.1 = c.1 := congrArg Fin.val (Option.some.inj hs)
      exact Fin.ext hval
    · intro c hc
      dsimp only [π] at hc
      split_ifs at hc with h0m
      have hc_eq : c = ⟨0, hm⟩ := (Option.some.inj hc).symm
      exact hc_eq ▸ h0
    · intro s hs c hnone hsome
      dsimp only [π] at hnone hsome
      split_ifs at hnone with hsm
      split_ifs at hsome with hs1m
      omega
    · intro s hs c₁ c₂ hs₁ hs₂ hlt
      dsimp only [π] at hs₁ hs₂
      split_ifs at hs₁ with h1; split_ifs at hs₂ with h2
      cases Option.some.inj hs₁; cases Option.some.inj hs₂
      exact absurd (Fin.lt_def.mp hlt) (by dsimp only; omega)

end MNOutcomeCharacterization

/-! ### Enumeration of `mnOutcomeSet m n I` -/

section MNOutcomeEnumeration

private lemma factorial_sub_dvd_factorial_add (m n k : ℕ) :
    (n - m).factorial ∣ (k + (n - m)).factorial :=
  Nat.factorial_dvd_factorial (Nat.le_add_left (n - m) k)

private lemma factorial_add_div_eq_descFactorial (m n k : ℕ) :
    (k + (n - m)).factorial / (n - m).factorial = (k + (n - m)).descFactorial k := by
  rw [Nat.descFactorial_eq_div (Nat.le_add_right k (n - m)), Nat.add_sub_cancel_left]

private lemma exists_preceding_mn_I {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {I : Finset (Fin m)}
    {π : Fin n → Option (Fin m)} (hπ : π ∈ mnMultisetPerms m n)
    (h1a : ∀ c : Fin m, π ⟨0, lt_of_lt_of_le hm hmn⟩ = some c → c ∈ I)
    (h1b : ∀ (s : Fin n) (hs : s.1 + 1 < n) (c : Fin m),
      π s = none → π ⟨s.1 + 1, hs⟩ = some c → c ∈ I)
    (j : {j : Fin m // j ∉ I}) :
    (Finset.univ.filter fun s : Fin n ↦
      s < spotOfPerm hπ j.1 ∧ ∃ x ∈ I, π s = some x).Nonempty := by
  let p := spotOfPerm hπ j.1
  have hp_some : π p = some j.1 := apply_spotOfPerm hπ j.1
  suffices h : ∀ (v : ℕ) (hv : v < n),
      (∀ c : Fin m, π ⟨v, hv⟩ = some c → c ∉ I) → π ⟨v, hv⟩ ≠ none →
      ∃ s : Fin n, s < ⟨v, hv⟩ ∧ ∃ x ∈ I, π s = some x by
    obtain ⟨s, hslt, hx⟩ := h p.1 p.2
      (fun c hc hcI ↦ j.2 ((Option.some.inj (hp_some.symm.trans hc)) ▸ hcI))
      (by rw [show (⟨p.1, p.2⟩ : Fin n) = p from rfl, hp_some]; simp)
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hslt, hx⟩⟩
  intro v
  induction v with
  | zero =>
    intro hv hnot hne
    cases h0 : π ⟨0, hv⟩ with
    | none => exact absurd h0 hne
    | some c => exact absurd (h1a c h0) (hnot c h0)
  | succ v ih =>
    intro hv hnot hne
    cases hv_eq : π ⟨v + 1, hv⟩ with
    | none => exact absurd hv_eq hne
    | some c =>
      have hc_not : c ∉ I := hnot c hv_eq
      let prev : Fin n := ⟨v, Nat.lt_of_succ_lt hv⟩
      cases hp_eq : π prev with
      | none => exact absurd (h1b prev hv c hp_eq hv_eq) hc_not
      | some c' =>
        by_cases hc'I : c' ∈ I
        · exact ⟨prev, Fin.lt_def.mpr (Nat.lt_succ_self v), c', hc'I, hp_eq⟩
        · obtain ⟨s, hs_lt, hx⟩ := ih (Nat.lt_of_succ_lt hv)
            (fun d hd ↦ by cases Option.some.inj (hp_eq.symm.trans hd); exact hc'I)
            (by rw [hp_eq]; simp)
          exact ⟨s, hs_lt.trans (Fin.lt_def.mpr (Nat.lt_succ_self v)), hx⟩

private lemma mono_on_nonB_interval {m n : ℕ} {I : Finset (Fin m)}
    {π : Fin n → Option (Fin m)}
    (h3 : ∀ (s : Fin n) (hs : s.1 + 1 < n) (c₁ c₂ : Fin m),
      π s = some c₁ → π ⟨s.1 + 1, hs⟩ = some c₂ → c₂ < c₁ → c₂ ∈ I)
    {a b : Fin n} {ca cb : Fin m} (hab : a ≤ b) (ha : π a = some ca) (hb : π b = some cb)
    (hnot : ∀ t : Fin n, a < t → t ≤ b → π t ≠ none ∧ ∀ x ∈ I, π t ≠ some x) :
    ca ≤ cb := by
  have hstep : ∀ (d : ℕ) (hd : a.1 + d ≤ b.1),
      ∃ cd : Fin m, π ⟨a.1 + d, lt_of_le_of_lt hd b.2⟩ = some cd ∧ ca ≤ cd := by
    intro d
    induction d with
    | zero =>
      intro _
      have heq : (⟨a.1 + 0, lt_of_le_of_lt (by omega) b.2⟩ : Fin n) = a := Fin.ext (by simp)
      exact ⟨ca, by simpa [heq] using ha, le_rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨cd, hcd, hle⟩ := ih (Nat.le_of_succ_le hd)
      have hlt_n : (a.1 + d) + 1 < n := lt_of_le_of_lt hd b.2
      let t1 : Fin n := ⟨a.1 + d + 1, hlt_n⟩
      have ht1 := hnot t1 (Fin.lt_def.mpr (by dsimp [t1]; omega)) (Fin.le_def.mpr hd)
      cases ht1_eq : π t1 with
      | none => exact absurd ht1_eq ht1.1
      | some cd1 =>
        refine ⟨cd1, rfl, hle.trans (not_lt.mp fun hgt ↦ ?_)⟩
        exact ht1.2 cd1 (h3 ⟨a.1 + d, Nat.lt_of_succ_lt hlt_n⟩ hlt_n cd cd1 hcd ht1_eq hgt) ht1_eq
  obtain ⟨cd, hcd, hle⟩ := hstep (b.1 - a.1) (by have := Fin.le_def.mp hab; omega)
  have hbeq : (⟨a.1 + (b.1 - a.1), lt_of_le_of_lt (by have := Fin.le_def.mp hab; omega) b.2⟩ :
      Fin n) = b := Fin.ext (by have := Fin.le_def.mp hab; dsimp only; omega)
  rw [hbeq, hb] at hcd
  exact (Option.some.inj hcd) ▸ hle

private lemma card_blockStarts_eq {m n : ℕ} {I : Finset (Fin m)} {π : Fin n → Option (Fin m)}
    (hπ : π ∈ mnMultisetPerms m n) :
    (Finset.univ.filter fun s : Fin n ↦ π s = none ∨ ∃ x ∈ I, π s = some x).card =
      I.card + (n - m) := by
  have hunion : (Finset.univ.filter fun s : Fin n ↦ π s = none ∨ ∃ x ∈ I, π s = some x) =
      I.map (spotOfPerm hπ) ∪ Finset.univ.filter fun s : Fin n ↦ π s = none := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro (hnone | ⟨x, hxI, hxs⟩)
      · exact Or.inr hnone
      · exact Or.inl ⟨x, hxI, (eq_some_iff_spotOfPerm hπ s x).mp hxs⟩
    · rintro (⟨x, hxI, rfl⟩ | hnone)
      · exact Or.inr ⟨x, hxI, apply_spotOfPerm hπ x⟩
      · exact Or.inl hnone
  have hdisj : Disjoint (I.map (spotOfPerm hπ))
      (Finset.univ.filter fun s : Fin n ↦ π s = none) := by
    rw [Finset.disjoint_left]
    rintro s hs hnone
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hs
    have h1 := apply_spotOfPerm hπ x
    rw [(Finset.mem_filter.mp hnone).2] at h1; cases h1
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    card_filter_none_of_mem_mnMultisetPerms hπ]

private lemma notMem_blockStarts_between {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {I : Finset (Fin m)}
    {π : Fin n → Option (Fin m)} (hπ : π ∈ mnMultisetPerms m n)
    (h1a : ∀ c : Fin m, π ⟨0, lt_of_lt_of_le hm hmn⟩ = some c → c ∈ I)
    (h1b : ∀ (s : Fin n) (hs : s.1 + 1 < n) (c : Fin m),
      π s = none → π ⟨s.1 + 1, hs⟩ = some c → c ∈ I)
    (j : {j : Fin m // j ∉ I}) (t : Fin n)
    (hst : (Finset.univ.filter fun s : Fin n ↦
      s < spotOfPerm hπ j.1 ∧ ∃ x ∈ I, π s = some x).max'
        (exists_preceding_mn_I hm hmn hπ h1a h1b j) < t)
    (htp : t ≤ spotOfPerm hπ j.1) :
    π t ≠ none ∧ ∀ x ∈ I, π t ≠ some x := by
  let p := spotOfPerm hπ j.1
  let A := Finset.univ.filter fun s : Fin n ↦ s < p ∧ ∃ x ∈ I, π s = some x
  refine ⟨fun hnone ↦ ?_, fun x hxI htx ↦ ?_⟩
  · have htp_lt : t < p := lt_of_le_of_ne htp fun h ↦ by
      rw [h, apply_spotOfPerm hπ j.1] at hnone; cases hnone
    let Nset := Finset.univ.filter fun u : Fin n ↦ t ≤ u ∧ u < p ∧ π u = none
    have hNne : Nset.Nonempty :=
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, htp_lt, hnone⟩⟩
    let u := Nset.max' hNne
    have hu := (Finset.mem_filter.mp (Finset.max'_mem Nset hNne)).2
    have hu1 : u.1 + 1 < n := lt_of_le_of_lt (Fin.lt_def.mp hu.2.1) p.2
    let u_next : Fin n := ⟨u.1 + 1, hu1⟩
    cases hun_eq : π u_next with
    | none =>
      have hup : u_next < p := lt_of_le_of_ne (Fin.le_def.mpr (Fin.lt_def.mp hu.2.1))
        fun h ↦ by rw [h, apply_spotOfPerm hπ j.1] at hun_eq; cases hun_eq
      have hmem : u_next ∈ Nset := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hu.1.trans (Fin.le_def.mpr (Nat.le_succ u.1)), hup, hun_eq⟩
      have := Fin.le_def.mp (Finset.le_max' Nset u_next hmem)
      dsimp [u_next] at this; omega
    | some c =>
      have hcI : c ∈ I := h1b u hu1 c hu.2.2 hun_eq
      rcases eq_or_lt_of_le (Fin.le_def.mpr (Fin.lt_def.mp hu.2.1) : u_next ≤ p) with heq | hlt
      · rw [heq, apply_spotOfPerm hπ j.1] at hun_eq
        exact j.2 ((Option.some.inj hun_eq) ▸ hcI)
      · have hmemA : u_next ∈ A :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, c, hcI, hun_eq⟩
        have hle_max := Finset.le_max' A u_next hmemA
        dsimp only [A, p] at hle_max
        have h1 := Fin.lt_def.mp hst; have h2 := Fin.le_def.mp hu.1
        have h3 := Fin.le_def.mp hle_max; dsimp only [u, u_next] at h2 h3; omega
  · rcases eq_or_lt_of_le htp with rfl | htp_lt
    · rw [apply_spotOfPerm hπ j.1] at htx
      exact j.2 ((Option.some.inj htx).symm ▸ hxI)
    · exact not_le_of_gt hst (Finset.le_max' A t
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htp_lt, x, hxI, htx⟩))

private noncomputable def mnRunToFun {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (I : Finset (Fin m))
    (w : {π : Fin n → Option (Fin m) // π ∈ mnOutcomeSet m n I}) :
    ({x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m))) ×
      (∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)}) :=
  let π := w.1
  let hc := (mem_mnOutcomeSet_iff_one_three hm hmn I π).mp w.2
  let B := Finset.univ.filter fun s : Fin n ↦ π s = none ∨ ∃ x ∈ I, π s = some x
  let eB : Fin (I.card + (n - m)) ≃o B := B.orderIsoOfFin (card_blockStarts_eq hc.1)
  let e : {x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m)) :=
    { toFun := fun x ↦ eB.symm ⟨spotOfPerm hc.1 x.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨x.1, x.2, apply_spotOfPerm hc.1 x.1⟩⟩⟩
      inj' := fun _ _ h ↦ Subtype.ext ((spotOfPerm hc.1).injective
        (congrArg Subtype.val (eB.symm.injective h))) }
  let f : ∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)} := fun j ↦
    let p := spotOfPerm hc.1 j.1
    let A := Finset.univ.filter fun s : Fin n ↦ s < p ∧ ∃ x ∈ I, π s = some x
    let hAne := exists_preceding_mn_I hm hmn hc.1 hc.2.1 hc.2.2.1 j
    let s_j := A.max' hAne
    have hs_mem : s_j ∈ A := Finset.max'_mem A hAne
    let x_j : Fin m := ((Finset.mem_filter.mp hs_mem).2.2).choose
    have hx_spec := ((Finset.mem_filter.mp hs_mem).2.2).choose_spec
    have hle_j : x_j ≤ j.1 := mono_on_nonB_interval hc.2.2.2
      (Finset.mem_filter.mp hs_mem).2.1.le hx_spec.2 (apply_spotOfPerm hc.1 j.1)
      (notMem_blockStarts_between hm hmn hc.1 hc.2.1 hc.2.2.1 j)
    ⟨x_j, Finset.mem_filter.mpr ⟨hx_spec.1, hle_j⟩⟩
  (e, f)

private def mnRunHead {m : ℕ} (I : Finset (Fin m))
    (f : ∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)})
    (c : Fin m) : {x : Fin m // x ∈ I} :=
  if hc : c ∈ I then ⟨c, hc⟩
  else ⟨(f ⟨c, hc⟩).1, (Finset.mem_filter.mp (f ⟨c, hc⟩).2).1⟩

private noncomputable def mnVacantOrderIso {m n : ℕ} (I : Finset (Fin m))
    (e : {x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m))) :
    Fin (n - m) ≃o ↥((Finset.univ : Finset (Fin (I.card + (n - m)))) \ Finset.univ.map e) :=
  ((Finset.univ : Finset (Fin (I.card + (n - m)))) \ Finset.univ.map e).orderIsoOfFin (by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_map, Finset.card_univ, Fintype.card_coe, Nat.add_sub_cancel_left])

private noncomputable def mnTokenLexEmb {m n : ℕ} (I : Finset (Fin m))
    (e : {x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m)))
    (f : ∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)}) :
    Fin m ⊕ Fin (n - m) → Fin (I.card + (n - m)) ×ₗ Fin (m + 1)
  | Sum.inl c => toLex (e (mnRunHead I f c), c.succ)
  | Sum.inr r => toLex ((mnVacantOrderIso I e r).1, 0)

private lemma mnTokenLexEmb_injective {m n : ℕ} (I : Finset (Fin m))
    (e : {x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m)))
    (f : ∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)}) :
    Function.Injective (mnTokenLexEmb I e f) := by
  rintro (c₁ | r₁) (c₂ | r₂) h
  · exact congrArg Sum.inl (Fin.succ_injective _ (congrArg (fun p ↦ (ofLex p).2) h))
  · exact absurd (congrArg (fun p ↦ (ofLex p).2) h) (Fin.succ_ne_zero c₁)
  · exact absurd (congrArg (fun p ↦ (ofLex p).2) h).symm (Fin.succ_ne_zero c₂)
  · exact congrArg Sum.inr ((mnVacantOrderIso I e).injective
      (Subtype.ext (congrArg (fun p ↦ (ofLex p).1) h)))

private lemma card_image_mnTokenLexEmb {m n : ℕ} (hmn : m ≤ n) (I : Finset (Fin m))
    (e : {x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m)))
    (f : ∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)}) :
    ((Finset.univ : Finset (Fin m ⊕ Fin (n - m))).image (mnTokenLexEmb I e f)).card = n := by
  rw [Finset.card_image_of_injective _ (mnTokenLexEmb_injective I e f), Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

private noncomputable def mnRunLexIso {m n : ℕ} (hmn : m ≤ n) (I : Finset (Fin m))
    (e : {x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m)))
    (f : ∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)}) :
    Fin n ≃o ↥((Finset.univ : Finset (Fin m ⊕ Fin (n - m))).image (mnTokenLexEmb I e f)) :=
  ((Finset.univ : Finset (Fin m ⊕ Fin (n - m))).image (mnTokenLexEmb I e f)).orderIsoOfFin
    (card_image_mnTokenLexEmb hmn I e f)

private noncomputable def mnRunWord {m n : ℕ} (hmn : m ≤ n) (I : Finset (Fin m))
    (e : {x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m)))
    (f : ∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)}) (s : Fin n) :
    Option (Fin m) :=
  Fin.cases none some (ofLex (mnRunLexIso hmn I e f s).1).2

private lemma mnRunWord_eq_some_iff {m n : ℕ} (hmn : m ≤ n) (I : Finset (Fin m))
    (e : {x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m)))
    (f : ∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)})
    (s : Fin n) (c : Fin m) :
    mnRunWord hmn I e f s = some c ↔
      mnTokenLexEmb I e f (Sum.inl c) = (mnRunLexIso hmn I e f s).1 := by
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (mnRunLexIso hmn I e f s).2
  refine ⟨fun hs ↦ ?_, fun h ↦ by dsimp only [mnRunWord]; rw [← h]; simp [mnTokenLexEmb]⟩
  dsimp only [mnRunWord] at hs; rw [← ht] at hs
  cases t with
  | inl c' =>
    simp only [mnTokenLexEmb, ofLex_toLex, Fin.cases_succ, Option.some.injEq] at hs
    exact hs ▸ ht
  | inr r => simp [mnTokenLexEmb] at hs

private lemma mnRunWord_eq_none_iff {m n : ℕ} (hmn : m ≤ n) (I : Finset (Fin m))
    (e : {x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m)))
    (f : ∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)}) (s : Fin n) :
    mnRunWord hmn I e f s = none ↔
      ∃ r : Fin (n - m), mnTokenLexEmb I e f (Sum.inr r) = (mnRunLexIso hmn I e f s).1 := by
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (mnRunLexIso hmn I e f s).2
  refine ⟨fun hs ↦ ?_, fun ⟨r, hr⟩ ↦ by
    dsimp only [mnRunWord]; rw [← hr]; simp [mnTokenLexEmb]⟩
  dsimp only [mnRunWord] at hs; rw [← ht] at hs
  cases t with
  | inl c => simp [mnTokenLexEmb] at hs
  | inr r => exact ⟨r, ht⟩

private lemma mnRunWord_mem_mnMultisetPerms {m n : ℕ} (hmn : m ≤ n) (I : Finset (Fin m))
    (e : {x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m)))
    (f : ∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)}) :
    mnRunWord hmn I e f ∈ mnMultisetPerms m n := by
  rw [mem_mnMultisetPerms]
  intro c
  let emb := mnTokenLexEmb I e f
  let e_lex := mnRunLexIso hmn I e f
  let s₀ : Fin n := e_lex.symm ⟨emb (Sum.inl c), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩
  refine ⟨s₀, (mnRunWord_eq_some_iff hmn I e f s₀ c).mpr (by simp [s₀, e_lex, emb]), fun s hs ↦ ?_⟩
  have h1 := (mnRunWord_eq_some_iff hmn I e f s c).mp hs
  exact e_lex.injective (Subtype.ext (h1.symm.trans (by simp [s₀, e_lex, emb])))

private lemma mnRunWord_mem_mnOutcomeSet {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (I : Finset (Fin m))
    (e : {x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m)))
    (f : ∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)}) :
    mnRunWord hmn I e f ∈ mnOutcomeSet m n I := by
  let emb := mnTokenLexEmb I e f
  let e_lex := mnRunLexIso hmn I e f
  let π := mnRunWord hmn I e f
  have hlt_spot_of_notI : ∀ (t : Fin n) (c : Fin m), π t = some c → c ∉ I →
      ∃ s_x : Fin n, s_x < t ∧
        (e_lex s_x).1 = toLex (e (mnRunHead I f c), (mnRunHead I f c).1.succ) ∧
        (e_lex t).1 = toLex (e (mnRunHead I f c), c.succ) := by
    intro t c htc hcI
    let x := mnRunHead I f c
    have hxI : x.1 ∈ I := x.2
    have hx_lt : x.1 < c := by
      have hle : x.1 ≤ c := by
        dsimp only [x, mnRunHead]; simp only [hcI, ↓reduceDIte]
        exact (Finset.mem_filter.mp (f ⟨c, hcI⟩).2).2
      exact lt_of_le_of_ne hle fun heq ↦ hcI (heq ▸ hxI)
    have hx_head : mnRunHead I f x.1 = x := by
      apply Subtype.ext; dsimp only [mnRunHead]; simp [hxI]
    let s_x : Fin n :=
      e_lex.symm ⟨emb (Sum.inl x.1), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩
    have hsx_val : (e_lex s_x).1 = toLex (e x, x.1.succ) := by
      simp only [s_x, OrderIso.apply_symm_apply]
      dsimp only [emb, mnTokenLexEmb]; rw [hx_head]
    have ht_val : (e_lex t).1 = toLex (e x, c.succ) :=
      ((mnRunWord_eq_some_iff hmn I e f t c).mp htc).symm
    have hlex_lt : (e_lex s_x).1 < (e_lex t).1 := by
      rw [hsx_val, ht_val]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Fin.succ_lt_succ_iff.mpr hx_lt⟩)
    exact ⟨s_x, e_lex.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr hlex_lt), hsx_val, ht_val⟩
  refine (mem_mnOutcomeSet_iff_one_three hm hmn I π).mpr
    ⟨mnRunWord_mem_mnMultisetPerms hmn I e f, ?_, ?_, ?_⟩
  · intro c hc
    by_contra hcI
    obtain ⟨s_x, hsx_lt, _, _⟩ := hlt_spot_of_notI ⟨0, lt_of_lt_of_le hm hmn⟩ c hc hcI
    exact absurd (Fin.lt_def.mp hsx_lt) (Nat.not_lt_zero _)
  · intro s hs c hnone hsome
    by_contra hcI
    obtain ⟨s_x, hsx_lt, hsx_val, ht_val⟩ := hlt_spot_of_notI ⟨s.1 + 1, hs⟩ c hsome hcI
    obtain ⟨r, hr⟩ := (mnRunWord_eq_none_iff hmn I e f s).mp hnone
    have hsx_le_s : s_x ≤ s := Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hsx_lt))
    have hle1 : (e_lex s_x).1 ≤ (e_lex s).1 := Subtype.mk_le_mk.mp (e_lex.le_iff_le.mpr hsx_le_s)
    have hlt2 : (e_lex s).1 < (e_lex ⟨s.1 + 1, hs⟩).1 :=
      Subtype.mk_lt_mk.mp (e_lex.lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self s.1)))
    rw [hsx_val, ← hr] at hle1
    rw [← hr, ht_val] at hlt2
    dsimp only [emb, mnTokenLexEmb] at hle1 hlt2
    have hb1 : e (mnRunHead I f c) ≤ (mnVacantOrderIso I e r).1 := by
      rcases Prod.Lex.toLex_le_toLex.mp hle1 with h | ⟨h, h2⟩
      · exact h.le
      · exact absurd h2 (not_le_of_gt (Fin.succ_pos _))
    have hb2 : (mnVacantOrderIso I e r).1 ≤ e (mnRunHead I f c) := by
      rcases Prod.Lex.toLex_lt_toLex.mp hlt2 with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have hbeq := le_antisymm hb2 hb1
    have hmem := (Finset.mem_sdiff.mp (mnVacantOrderIso I e r).2).2
    exact hmem (Finset.mem_map.mpr ⟨mnRunHead I f c, Finset.mem_univ _, hbeq.symm⟩)
  · intro s hs c₁ c₂ hs₁ hs₂ hc₂₁
    by_contra hc₂I
    obtain ⟨s_x, hsx_lt, hsx_val, ht_val⟩ := hlt_spot_of_notI ⟨s.1 + 1, hs⟩ c₂ hs₂ hc₂I
    have hs₁_val : (e_lex s).1 = toLex (e (mnRunHead I f c₁), c₁.succ) :=
      ((mnRunWord_eq_some_iff hmn I e f s c₁).mp hs₁).symm
    have hsx_le_s : s_x ≤ s := Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hsx_lt))
    have hle1 : (e_lex s_x).1 ≤ (e_lex s).1 := Subtype.mk_le_mk.mp (e_lex.le_iff_le.mpr hsx_le_s)
    have hlt2 : (e_lex s).1 < (e_lex ⟨s.1 + 1, hs⟩).1 :=
      Subtype.mk_lt_mk.mp (e_lex.lt_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_succ_self s.1)))
    rw [hsx_val, hs₁_val] at hle1
    rw [hs₁_val, ht_val] at hlt2
    have hb1 : e (mnRunHead I f c₂) ≤ e (mnRunHead I f c₁) := by
      rcases Prod.Lex.toLex_le_toLex.mp hle1 with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    rcases Prod.Lex.toLex_lt_toLex.mp hlt2 with hlt_b | ⟨heq_b, hlt_c⟩
    · exact absurd (hb1.trans_lt hlt_b) (lt_irrefl _)
    · exact absurd (Fin.succ_lt_succ_iff.mp hlt_c) (not_lt_of_gt hc₂₁)

private noncomputable def mnRunInvFun {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (I : Finset (Fin m))
    (p : ({x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m))) ×
      (∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)})) :
    {π : Fin n → Option (Fin m) // π ∈ mnOutcomeSet m n I} :=
  ⟨mnRunWord hmn I p.1 p.2, mnRunWord_mem_mnOutcomeSet hm hmn I p.1 p.2⟩

private lemma mnRun_left_inv {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (I : Finset (Fin m))
    (w : {π : Fin n → Option (Fin m) // π ∈ mnOutcomeSet m n I}) :
    mnRunInvFun hm hmn I (mnRunToFun hm hmn I w) = w := by
  ext1; funext s
  let π := w.1
  have hc := (mem_mnOutcomeSet_iff_one_three hm hmn I π).mp w.2
  let B := Finset.univ.filter fun t : Fin n ↦ π t = none ∨ ∃ x ∈ I, π t = some x
  let eB : Fin (I.card + (n - m)) ≃o B := B.orderIsoOfFin (card_blockStarts_eq hc.1)
  let V := Finset.univ.filter fun t : Fin n ↦ π t = none
  let eV : Fin (n - m) ≃o V := V.orderIsoOfFin (card_filter_none_of_mem_mnMultisetPerms hc.1)
  let pair := mnRunToFun hm hmn I w; let e := pair.1; let f := pair.2
  let emb := mnTokenLexEmb I e f
  have he_val : ∀ y : {x : Fin m // x ∈ I}, (eB (e y)).1 = spotOfPerm hc.1 y.1 :=
    fun y ↦ congrArg Subtype.val (eB.apply_symm_apply _)
  have hvac_eq : ∀ r : Fin (n - m), (mnVacantOrderIso I e r).1 =
      eB.symm ⟨(eV r).1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp (eV r).2).2⟩⟩ := fun r ↦ by
    have hcard : ((Finset.univ : Finset (Fin (I.card + (n - m)))) \ Finset.univ.map e).card =
        n - m := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_map, Finset.card_univ, Fintype.card_coe, Nat.add_sub_cancel_left]
    have hmem : ∀ r' : Fin (n - m),
        eB.symm ⟨(eV r').1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp (eV r').2).2⟩⟩ ∈
          (Finset.univ : Finset (Fin (I.card + (n - m)))) \ Finset.univ.map e := fun r' ↦ by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm_map ↦ ?_⟩
      obtain ⟨x, _, hx_eq⟩ := Finset.mem_map.mp hm_map
      have heB := congrArg Subtype.val (eB.symm.injective hx_eq)
      dsimp only at heB
      have h1 := apply_spotOfPerm hc.1 x.1
      rw [heB, (Finset.mem_filter.mp (eV r').2).2] at h1; cases h1
    have hmono : StrictMono (fun r' : Fin (n - m) ↦
        eB.symm ⟨(eV r').1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp (eV r').2).2⟩⟩) :=
      fun r₁ r₂ h12 ↦ eB.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (eV.lt_iff_lt.mpr h12))
    exact (congrFun (Finset.orderEmbOfFin_unique hcard hmem hmono) r).symm
  let tok : Fin n → Fin m ⊕ Fin (n - m) := fun t ↦
    match h : π t with
    | none => Sum.inr (eV.symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    | some c => Sum.inl c
  have htok_none : ∀ (t : Fin n) (h : π t = none),
      tok t = Sum.inr (eV.symm ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩) := by
    intro t h; dsimp only [tok]; split
    · rfl
    · next c hc => rw [h] at hc; cases hc
  have htok_some : ∀ (t : Fin n) (c : Fin m), π t = some c → tok t = Sum.inl c := by
    intro t c h; dsimp only [tok]; split
    · next hn => rw [h] at hn; cases hn
    · next c' hc => exact congrArg Sum.inl (Option.some.inj (hc.symm.trans h))
  have hbase : ∀ t : Fin n, (eB (ofLex (emb (tok t))).1).1 ≤ t ∧
      ∀ u : Fin n, (eB (ofLex (emb (tok t))).1).1 < u → u ≤ t → u ∉ B := fun t ↦ by
    cases hs : π t with
    | none =>
      rw [htok_none t hs]; dsimp only [emb, mnTokenLexEmb, ofLex_toLex]
      rw [hvac_eq]; simp only [OrderIso.apply_symm_apply, Subtype.coe_mk]
      exact ⟨le_rfl, fun _ h1 h2 ↦ absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)⟩
    | some c =>
      rw [htok_some t c hs]; dsimp only [emb, mnTokenLexEmb, ofLex_toLex]
      have hsp : spotOfPerm hc.1 c = t := (eq_some_iff_spotOfPerm hc.1 t c).mp hs
      by_cases hcI : c ∈ I
      · rw [show mnRunHead I f c = ⟨c, hcI⟩ by simp [mnRunHead, hcI], he_val ⟨c, hcI⟩, hsp]
        exact ⟨le_rfl, fun _ h1 h2 ↦ absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)⟩
      · let A := Finset.univ.filter fun u : Fin n ↦ u < spotOfPerm hc.1 c ∧ ∃ x ∈ I, π u = some x
        have hAne := exists_preceding_mn_I hm hmn hc.1 hc.2.1 hc.2.2.1 ⟨c, hcI⟩
        let s_c := A.max' hAne
        have hsc_mem : s_c ∈ A := Finset.max'_mem A hAne
        have hx_spec := ((Finset.mem_filter.mp hsc_mem).2.2).choose_spec
        have hsp_x : spotOfPerm hc.1 (f ⟨c, hcI⟩).1 = s_c :=
          (eq_some_iff_spotOfPerm hc.1 s_c _).mp hx_spec.2
        have hhead : (eB (e (mnRunHead I f c))).1 = s_c := by
          dsimp only [mnRunHead]; simp only [hcI, ↓reduceDIte]; rw [he_val _, hsp_x]
        rw [hhead]
        refine ⟨(hsp ▸ (Finset.mem_filter.mp hsc_mem).2.1).le, fun u h1 h2 huB ↦ ?_⟩
        have hnot := notMem_blockStarts_between hm hmn hc.1 hc.2.1 hc.2.2.1 ⟨c, hcI⟩ u h1
          (hsp.symm ▸ h2)
        rcases (Finset.mem_filter.mp huB).2 with hun | ⟨x, hxI, hux⟩
        · exact hnot.1 hun
        · exact hnot.2 x hxI hux
  have hmono_emb : StrictMono (fun t : Fin n ↦ emb (tok t)) := fun s₁ s₂ h12 ↦ by
    dsimp only
    rw [← toLex_ofLex (emb (tok s₁)), ← toLex_ofLex (emb (tok s₂)), Prod.Lex.toLex_lt_toLex]
    obtain ⟨h1_le, _⟩ := hbase s₁; obtain ⟨h2_le, h2_not⟩ := hbase s₂
    have hb_le : (ofLex (emb (tok s₁))).1 ≤ (ofLex (emb (tok s₂))).1 := by
      by_contra hgt; push Not at hgt
      exact h2_not _ (eB.lt_iff_lt.mpr hgt) (h1_le.trans h12.le) (eB _).2
    rcases eq_or_lt_of_le hb_le with heq | hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hnot_int : ∀ u : Fin n, s₁ < u → u ≤ s₂ → π u ≠ none ∧ ∀ x ∈ I, π u ≠ some x := by
        intro u hu1 hu2
        have huB : u ∉ B := h2_not u (heq ▸ h1_le.trans_lt hu1) hu2
        exact ⟨fun hn ↦ huB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hn⟩),
          fun x hxI hx ↦ huB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨x, hxI, hx⟩⟩)⟩
      cases hs₂ : π s₂ with
      | none => exact absurd hs₂ (hnot_int s₂ h12 le_rfl).1
      | some c₂ =>
        cases hs₁ : π s₁ with
        | none =>
          rw [htok_none s₁ hs₁, htok_some s₂ c₂ hs₂] at heq
          dsimp only [emb, mnTokenLexEmb, ofLex_toLex] at heq
          exact absurd (Finset.mem_map.mpr ⟨mnRunHead I f c₂, Finset.mem_univ _, heq.symm⟩)
            (Finset.mem_sdiff.mp (mnVacantOrderIso I e _).2).2
        | some c₁ =>
          rw [htok_some s₁ c₁ hs₁, htok_some s₂ c₂ hs₂]
          dsimp only [emb, mnTokenLexEmb, ofLex_toLex]
          have hle_c : c₁ ≤ c₂ := mono_on_nonB_interval hc.2.2.2 h12.le hs₁ hs₂ hnot_int
          have hne_c : c₁ ≠ c₂ := fun h ↦ h12.ne
            (((eq_some_iff_spotOfPerm hc.1 s₁ c₁).mp hs₁).symm.trans
              (h ▸ (eq_some_iff_spotOfPerm hc.1 s₂ c₂).mp hs₂))
          exact Fin.succ_lt_succ_iff.mpr (lt_of_le_of_ne hle_c hne_c)
    · exact Or.inl hlt
  have hemb_eq := Finset.orderEmbOfFin_unique (card_image_mnTokenLexEmb hmn I e f)
    (fun t ↦ Finset.mem_image_of_mem emb (Finset.mem_univ (tok t))) hmono_emb
  change Fin.cases none some (ofLex (mnRunLexIso hmn I e f s).1).2 = π s
  have hval := congrFun hemb_eq s
  change emb (tok s) = (mnRunLexIso hmn I e f s).1 at hval
  rw [← hval]
  cases hs : π s with
  | none => rw [htok_none s hs]; rfl
  | some c => rw [htok_some s c hs]; rfl

private lemma mnRun_right_inv {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (I : Finset (Fin m))
    (p : ({x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m))) ×
      (∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)})) :
    mnRunToFun hm hmn I (mnRunInvFun hm hmn I p) = p := by
  classical
  rcases p with ⟨e, f⟩
  let w := mnRunInvFun hm hmn I (e, f)
  let π := w.1
  have hc := (mem_mnOutcomeSet_iff_one_three hm hmn I π).mp w.2
  let emb := mnTokenLexEmb I e f
  let e_lex := mnRunLexIso hmn I e f
  have hspot_c : ∀ c : Fin m, spotOfPerm hc.1 c =
      e_lex.symm ⟨emb (Sum.inl c), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩ := fun c ↦
    (eq_some_iff_spotOfPerm hc.1 _ c).mp
      ((mnRunWord_eq_some_iff hmn I e f _ c).mpr (by simp [e_lex, emb]))
  let B := Finset.univ.filter fun s : Fin n ↦ π s = none ∨ ∃ x ∈ I, π s = some x
  let eB : Fin (I.card + (n - m)) ≃o B := B.orderIsoOfFin (card_blockStarts_eq hc.1)
  let tokB : Fin (I.card + (n - m)) → Fin m ⊕ Fin (n - m) := fun b ↦
    if hb : b ∈ (Finset.univ : Finset {x : Fin m // x ∈ I}).map e then
      Sum.inl (Finset.mem_map.mp hb).choose.1
    else
      Sum.inr ((mnVacantOrderIso I e).symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩)
  have htokB_fst : ∀ b : Fin (I.card + (n - m)), (ofLex (emb (tokB b))).1 = b := fun b ↦ by
    dsimp only [tokB]; split_ifs with hb
    · have hspec := (Finset.mem_map.mp hb).choose_spec
      let x := (Finset.mem_map.mp hb).choose
      have hx_head : mnRunHead I f x.1 = x := by simp [mnRunHead, x.2]
      dsimp only [emb, mnTokenLexEmb, ofLex_toLex]; rw [hx_head]; exact hspec.2
    · dsimp only [emb, mnTokenLexEmb, ofLex_toLex]
      exact congrArg Subtype.val ((mnVacantOrderIso I e).apply_symm_apply _)
  let posB : Fin (I.card + (n - m)) → Fin n := fun b ↦
    e_lex.symm ⟨emb (tokB b), Finset.mem_image_of_mem emb (Finset.mem_univ _)⟩
  have hposB_mem : ∀ b : Fin (I.card + (n - m)), posB b ∈ B := fun b ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [posB, tokB]; split_ifs with hb
    · let x := (Finset.mem_map.mp hb).choose
      exact Or.inr ⟨x.1, x.2,
        (mnRunWord_eq_some_iff hmn I e f _ x.1).mpr (by simp [e_lex, emb, x])⟩
    · exact Or.inl ((mnRunWord_eq_none_iff hmn I e f _).mpr ⟨_, by simp [e_lex, emb]; rfl⟩)
  have hposB_mono : StrictMono posB := fun b₁ b₂ h12 ↦ by
    refine e_lex.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr ?_)
    rw [← toLex_ofLex (emb (tokB b₁)), ← toLex_ofLex (emb (tokB b₂)), Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by rw [htokB_fst, htokB_fst]; exact h12)
  have heB_eq : ∀ b : Fin (I.card + (n - m)), (eB b).1 = posB b := fun b ↦
    (congrFun (Finset.orderEmbOfFin_unique (card_blockStarts_eq hc.1) hposB_mem hposB_mono) b).symm
  have he_eq : (mnRunToFun hm hmn I w).1 = e := by
    ext x
    have hex_mem : e x ∈ (Finset.univ : Finset {x : Fin m // x ∈ I}).map e :=
      Finset.mem_map_of_mem e (Finset.mem_univ x)
    have hchoose : (Finset.mem_map.mp hex_mem).choose = x :=
      e.injective (Finset.mem_map.mp hex_mem).choose_spec.2
    have hpos_x : (eB (e x)).1 = spotOfPerm hc.1 x.1 := by
      rw [heB_eq (e x), hspot_c x.1]
      dsimp only [posB, tokB]; simp only [hex_mem, ↓reduceDIte, hchoose]
    change (eB.symm ⟨spotOfPerm hc.1 x.1, _⟩).1 = (e x).1
    exact congrArg Fin.val (eB.symm_apply_eq.mpr (Subtype.ext hpos_x.symm))
  have hf_eq : (mnRunToFun hm hmn I w).2 = f := by
    funext j; apply Subtype.ext
    let lx := (f j).1; have hlx_I : lx ∈ I := (Finset.mem_filter.mp (f j).2).1
    have hlx_lt : lx < j.1 :=
      lt_of_le_of_ne (Finset.mem_filter.mp (f j).2).2 fun h ↦ j.2 (h ▸ hlx_I)
    have hhead_lx : mnRunHead I f lx = ⟨lx, hlx_I⟩ := by simp [mnRunHead, hlx_I]
    have hhead_j : mnRunHead I f j.1 = ⟨lx, hlx_I⟩ := by simp [mnRunHead, j.2, lx]
    have hlt_spot : spotOfPerm hc.1 lx < spotOfPerm hc.1 j.1 := by
      rw [hspot_c lx, hspot_c j.1]
      refine e_lex.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr ?_)
      dsimp only [emb, mnTokenLexEmb]; rw [hhead_lx, hhead_j]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Fin.succ_lt_succ_iff.mpr hlx_lt⟩)
    let A := Finset.univ.filter fun s : Fin n ↦ s < spotOfPerm hc.1 j.1 ∧ ∃ x ∈ I, π s = some x
    have hmax_eq : A.max' (exists_preceding_mn_I hm hmn hc.1 hc.2.1 hc.2.2.1 j) =
        spotOfPerm hc.1 lx := by
      refine le_antisymm (Finset.max'_le _ _ _ fun t ht ↦ ?_)
        (Finset.le_max' A _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hlt_spot, lx, hlx_I, apply_spotOfPerm hc.1 lx⟩))
      obtain ⟨htj, y, hyI, hty⟩ := (Finset.mem_filter.mp ht).2
      have ht_eq : t = spotOfPerm hc.1 y := ((eq_some_iff_spotOfPerm hc.1 t y).mp hty).symm
      by_contra hgt; push Not at hgt
      have h1 : emb (Sum.inl lx) < emb (Sum.inl y) := by
        have hlt1 := e_lex.lt_iff_lt.mpr (ht_eq ▸ hgt)
        rwa [hspot_c lx, hspot_c y, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
          Subtype.mk_lt_mk] at hlt1
      have h2 : emb (Sum.inl y) < emb (Sum.inl j.1) := by
        have hlt2 := e_lex.lt_iff_lt.mpr (ht_eq ▸ htj)
        rwa [hspot_c y, hspot_c j.1, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
          Subtype.mk_lt_mk] at hlt2
      have hhead_y : mnRunHead I f y = ⟨y, hyI⟩ := by simp [mnRunHead, hyI]
      have hfst1 := Prod.Lex.monotone_fst _ _ h1.le
      have hfst2 := Prod.Lex.monotone_fst _ _ h2.le
      dsimp only [emb, mnTokenLexEmb, ofLex_toLex] at hfst1 hfst2
      rw [hhead_lx, hhead_y] at hfst1; rw [hhead_y, hhead_j] at hfst2
      have hy_lx : y = lx := congrArg Subtype.val (e.injective (le_antisymm hfst2 hfst1))
      exact (ht_eq ▸ hgt).ne (congrArg (spotOfPerm hc.1) hy_lx.symm)
    let y_choose := ((Finset.mem_filter.mp (Finset.max'_mem A
      (exists_preceding_mn_I hm hmn hc.1 hc.2.1 hc.2.2.1 j))).2.2).choose
    have h1 : π (A.max' (exists_preceding_mn_I hm hmn hc.1 hc.2.1 hc.2.2.1 j)) = some y_choose :=
      ((Finset.mem_filter.mp (Finset.max'_mem A
        (exists_preceding_mn_I hm hmn hc.1 hc.2.1 hc.2.2.1 j))).2.2).choose_spec.2
    change y_choose = lx
    rw [hmax_eq, apply_spotOfPerm hc.1 lx] at h1
    exact (Option.some.inj h1).symm
  exact Prod.ext he_eq hf_eq

private noncomputable def mnRunEquiv {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (I : Finset (Fin m)) :
    {π : Fin n → Option (Fin m) // π ∈ mnOutcomeSet m n I} ≃
      ({x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m))) ×
        (∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)}) :=
  ⟨mnRunToFun hm hmn I, mnRunInvFun hm hmn I, mnRun_left_inv hm hmn I, mnRun_right_inv hm hmn I⟩

/-- Product formula for the cardinality of `mnOutcomeSet m n I` when `1 ≤ m ≤ n`, expressing
`(mnOutcomeSet m n I).card` as `((I.card + (n - m))! / (n - m)!)` times the product over
`j ∉ I` of `(I.filter (· ≤ j)).card`. -/
theorem card_mnOutcomeSet {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (I : Finset (Fin m)) :
    (mnOutcomeSet m n I).card =
      ((I.card + (n - m)).factorial / (n - m).factorial) *
        ∏ j ∈ Finset.univ \ I, (I.filter (· ≤ j)).card := by
  classical
  have hcard := Fintype.card_congr (mnRunEquiv hm hmn I)
  rw [Fintype.card_coe, Fintype.card_prod] at hcard
  have hemb : Fintype.card ({x : Fin m // x ∈ I} ↪ Fin (I.card + (n - m))) =
      (I.card + (n - m)).factorial / (n - m).factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
      factorial_add_div_eq_descFactorial]
  have hpi : Fintype.card (∀ j : {j : Fin m // j ∉ I}, {x : Fin m // x ∈ I.filter (· ≤ j.1)}) =
      ∏ j ∈ Finset.univ \ I, (I.filter (· ≤ j)).card := by
    rw [Fintype.card_pi]; simp only [Fintype.card_coe]
    let eJ : {j : Fin m // j ∉ I} ≃ ↥(Finset.univ \ I) :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, j.2⟩⟩,
       fun j ↦ ⟨j.1, (Finset.mem_sdiff.mp j.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (Equiv.prod_comp eJ (fun j : ↥(Finset.univ \ I) ↦ (I.filter (· ≤ j.1)).card)).trans
      (Finset.prod_coe_sort (Finset.univ \ I) fun j ↦ (I.filter (· ≤ j)).card)
  rw [hcard, hemb, hpi]

/-- Ordered-gap power formula for `(mnOutcomeSet m n I).card` when `1 ≤ m ≤ n` and
`⟨0, hm⟩ ∈ I`, indexed over `Fin (I.card - 1)`. -/
theorem card_mnOutcomeSet_pow {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {I : Finset (Fin m)}
    (h0 : ⟨0, hm⟩ ∈ I) :
    let k := I.card
    let i_ord : Fin k → ℕ := fun r ↦ (I.orderIsoOfFin rfl r).1 + 1
    (mnOutcomeSet m n I).card =
      (∏ r : Fin (k - 1),
          (r.1 + 1) ^ (i_ord ⟨r.1 + 1, Nat.add_lt_of_lt_sub r.2⟩ -
            i_ord ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le k 1)⟩ - 1)) *
        k ^ (m - i_ord ⟨k - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨⟨0, hm⟩, h0⟩) Nat.one_pos⟩) *
        ((n - m + k).factorial / (n - m).factorial) := by
  extract_lets k i_ord
  rw [card_mnOutcomeSet hm hmn I, mul_comm, show I.card + (n - m) = n - m + k by omega]
  congr 1
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
  have hclass := (card_classicalOutcomeSet hm I).symm.trans (card_classicalOutcomeSet_pow hm h0)
  dsimp only at hclass
  change k.factorial * ∏ j ∈ Finset.univ \ I, (I.filter (· ≤ j)).card = _
  rw [show k.factorial = I.card.factorial from rfl, hclass]
  change (∏ r : Fin (k - 1), (r.1 + 1) ^
      (i_ord ⟨r.1 + 1, Nat.add_lt_of_lt_sub r.2⟩ -
        i_ord ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le k 1)⟩)) *
      k ^ (m + 1 - i_ord ⟨k - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨⟨0, hm⟩, h0⟩) Nat.one_pos⟩) = _
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨⟨0, hm⟩, h0⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hfact : k.factorial = (∏ r : Fin (k - 1), (r.1 + 1)) * k := by
    rw [hd, Nat.factorial_succ, ← Finset.prod_range_add_one_eq_factorial,
      ← Fin.prod_univ_eq_prod_range, mul_comm]; rfl
  rw [hfact, mul_assoc, mul_left_comm k, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hlt : i_ord ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le k 1)⟩ <
        i_ord ⟨r.1 + 1, Nat.add_lt_of_lt_sub r.2⟩ := by
      dsimp only [i_ord]
      exact Nat.add_lt_add_right (Fin.lt_def.mp ((I.orderIsoOfFin rfl).lt_iff_lt.mpr
        (Fin.lt_def.mpr (Nat.lt_succ_self r.1)))) 1
    rw [← pow_succ']; congr 1; omega
  · rw [← pow_succ']; congr 1
    dsimp only [i_ord]
    have := (I.orderIsoOfFin rfl ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩).1.2; omega

/-- Ordered-gap power formula for `(mnOutcomeSet m n I).card` when `1 ≤ m ≤ n`, `⟨0, hm⟩ ∈ I`,
and `2 ≤ I.card`, starting the product at base `2`. -/
theorem card_mnOutcomeSet_pow_two {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {I : Finset (Fin m)}
    (h0 : ⟨0, hm⟩ ∈ I) (hk2 : 2 ≤ I.card) :
    let k := I.card
    let i_ord : Fin k → ℕ := fun r ↦ (I.orderIsoOfFin rfl r).1 + 1
    (mnOutcomeSet m n I).card =
      (∏ r : Fin (k - 2),
          (r.1 + 2) ^ (i_ord ⟨r.1 + 2, by omega⟩ - i_ord ⟨r.1 + 1, by omega⟩ - 1)) *
        k ^ (m - i_ord ⟨k - 1, by omega⟩) *
        ((n - m + k).factorial / (n - m).factorial) := by
  extract_lets k i_ord; rw [card_mnOutcomeSet_pow hm hmn h0]
  change (∏ r : Fin (k - 1),
      (r.1 + 1) ^ (i_ord ⟨r.1 + 1, Nat.add_lt_of_lt_sub r.2⟩ -
        i_ord ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le k 1)⟩ - 1)) *
      k ^ (m - i_ord ⟨k - 1, Nat.sub_lt (Finset.card_pos.mpr ⟨⟨0, hm⟩, h0⟩) Nat.one_pos⟩) *
      ((n - m + k).factorial / (n - m).factorial) = _
  congr 2
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - 1 ≠ 0)
  let e : Fin (k - 1) ≃ Fin (d + 1) := finCongr hd
  let e2 : Fin (k - 2) ≃ Fin d := finCongr (by omega : k - 2 = d)
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_succ]
  have h0_pow : ((e.symm 0).1 + 1) ^
      (i_ord ⟨(e.symm 0).1 + 1, Nat.add_lt_of_lt_sub (e.symm 0).2⟩ -
        i_ord ⟨(e.symm 0).1, lt_of_lt_of_le (e.symm 0).2 (Nat.sub_le k 1)⟩ - 1) = 1 := by
    convert one_pow _ using 2; simp [e]
  rw [h0_pow, one_mul, ← Equiv.prod_comp e2.symm]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have h1 : i_ord ⟨(e.symm r.succ).1 + 1, Nat.add_lt_of_lt_sub (e.symm r.succ).2⟩ =
      i_ord ⟨(e2.symm r).1 + 2, by omega⟩ := congrArg i_ord (Fin.ext (by simp [e, e2]))
  have h2 : i_ord ⟨(e.symm r.succ).1, lt_of_lt_of_le (e.symm r.succ).2 (Nat.sub_le k 1)⟩ =
      i_ord ⟨(e2.symm r).1 + 1, by omega⟩ := congrArg i_ord (Fin.ext (by simp [e, e2]))
  rw [h1, h2, show (e.symm r.succ).1 + 1 = (e2.symm r).1 + 2 by simp [e, e2]]

/-- For `1 ≤ k ≤ m ≤ n` and the prefix lucky set `I = {0, ..., k - 1}`,
`(mnOutcomeSet m n I).card = k ^ (m - k) * ((n - m + k)! / (n - m)!)`. -/
theorem card_mnOutcomeSet_Iio {m n k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    (mnOutcomeSet m n (Finset.univ.filter fun j : Fin m ↦ j.1 < k)).card =
      k ^ (m - k) * ((n - m + k).factorial / (n - m).factorial) := by
  let I : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k
  have hm : 1 ≤ m := hk1.trans hkm
  have hIcard : I.card = k := by
    rw [← Finset.card_range k]
    exact Finset.card_bij (fun j _ ↦ j.1)
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_range.mp ha).trans_le hkm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
  rw [card_mnOutcomeSet hm hmn I, hIcard, mul_comm, show k + (n - m) = n - m + k by omega]
  congr 1
  have hprod : ∀ j ∈ Finset.univ \ I, (I.filter (· ≤ j)).card = k := fun j hj ↦ by
    have hj_not : ¬ j.1 < k := by simpa [I] using (Finset.mem_sdiff.mp hj).2
    have hfull : I.filter (· ≤ j) = I := Finset.filter_eq_self.mpr fun x hx ↦
      Fin.le_def.mpr (by have := (Finset.mem_filter.mp hx).2; omega)
    rw [hfull, hIcard]
  rw [Finset.prod_congr rfl hprod, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, hIcard]

end MNOutcomeEnumeration

end Papers.arxiv_2508_13917
