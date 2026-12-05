module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Lybitina
   Koene, Ilana Lavene, Lucy Martinez, Molly Oldham, "Pullback parking functions",
   arXiv:2503.17256v1, https://arxiv.org/abs/2503.17256 (American Journal of Combinatorics 4
   (2025), 1-22, DOI: https://doi.org/10.63151/amjc.v4i.21). Original paper copyright (c) 2025 The
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17256.Protocol

import Mathlib.Algebra.BigOperators.Fin

/-!
# Parking Outcome Vectors and Outcome Fibers

This module formalizes parking outcome vectors `π ∈ mathfrak{S}_{m,n}`, their multiset
permutation characterization, their canonical bijection with injective car-position embeddings
`Fin m ↪ Fin n`, the outcome map `O` of the `(k, ℓ)`-pullback parking rule, and outcome fibers
`O⁻¹(π)` from `arXiv:2503.17256v1` under standard Lean axioms.

Parking outcomes are modeled as `π : Fin n → Fin (m + 1)`, where `0` indicates a vacant spot and
`c.succ` indicates that car `c : Fin m` parked in spot `i`.

## Main declarations

* `Papers.arxiv_2503_17256.IsParkingOutcome`,
  `Papers.arxiv_2503_17256.parkingOutcomes`,
  `Papers.arxiv_2503_17256.isParkingOutcome_iff_multiset`: parking outcome vectors
  `mathfrak{S}_{m,n}` and their multiset permutation characterization.
* `Papers.arxiv_2503_17256.outcomeOfPos`,
  `Papers.arxiv_2503_17256.posOfOutcome`,
  `Papers.arxiv_2503_17256.parkingOutcomesEquivEmbedding`: equivalence between
  `parkingOutcomes m n` and `Fin m ↪ Fin n`.
* `Papers.arxiv_2503_17256.pullbackOutcome`,
  `Papers.arxiv_2503_17256.pullbackOutcome_eq_some_iff`,
  `Papers.arxiv_2503_17256.outcomeFiber`,
  `Papers.arxiv_2503_17256.pairwiseDisjoint_outcomeFiber`,
  `Papers.arxiv_2503_17256.biUnion_outcomeFiber`: outcome map `O(α)` and outcome fibers `O⁻¹(π)`.

## Source correspondence

* `arXiv:2503.17256v1`, Section 2, Definitions `\label{def:outcome}` and `\label{def:set Smn}`,
  and `\label{lem:parking functions for perm pi}`: parking outcome set `mathfrak{S}_{m,n}`,
  outcome map `O`, and outcome fibers `O⁻¹(π)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17256

/-! ### Outcome vectors `mathfrak{S}_{m,n}` and outcome fibers `O⁻¹(π)` -/

/-- A vector `π : Fin n → Fin (m + 1)` is a valid `(m, n)`-parking outcome (`π ∈ mathfrak{S}_{m,n}`)
if each car `c : Fin m` appears as `c.succ` in a unique spot `i : Fin n` (with `0` marking vacant
spots). -/
def IsParkingOutcome {m n : ℕ} (π : Fin n → Fin (m + 1)) : Prop :=
  ∀ c : Fin m, ∃! i : Fin n, π i = c.succ

/-- Definitional unfolding of `IsParkingOutcome`. -/
theorem isParkingOutcome_def {m n : ℕ} (π : Fin n → Fin (m + 1)) :
    IsParkingOutcome π = ∀ c : Fin m, ∃! i : Fin n, π i = c.succ := rfl

@[simp, grind =]
theorem isParkingOutcome_iff {m n : ℕ} {π : Fin n → Fin (m + 1)} :
    IsParkingOutcome π ↔ ∀ c : Fin m, ∃! i : Fin n, π i = c.succ := Iff.rfl

/-- Characterization of `IsParkingOutcome` via singleton spot fibers for every car `c : Fin m`. -/
theorem isParkingOutcome_iff_card_filter_eq_one {m n : ℕ} (π : Fin n → Fin (m + 1)) :
    IsParkingOutcome π ↔
      ∀ c : Fin m, (Finset.univ.filter fun i : Fin n ↦ π i = c.succ).card = 1 := by
  refine forall_congr' fun c ↦ ?_
  rw [Finset.card_eq_one]
  refine ⟨fun ⟨i, hi, huniq⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_, fun j hj ↦ ?_⟩⟩
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq j, fun hj ↦ hj ▸ hi⟩
  · have hm : i ∈ ({i} : Finset (Fin n)) := Finset.mem_singleton_self i
    rw [← hi] at hm; exact (Finset.mem_filter.mp hm).2
  · have hm : j ∈ Finset.univ.filter (fun k : Fin n ↦ π k = c.succ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hi] at hm; exact Finset.mem_singleton.mp hm

/-- Decidability instance for `IsParkingOutcome`. -/
instance instDecidableIsParkingOutcome {m n : ℕ} (π : Fin n → Fin (m + 1)) :
    Decidable (IsParkingOutcome π) :=
  decidable_of_iff
    (∀ c : Fin m, (Finset.univ.filter fun i : Fin n ↦ π i = c.succ).card = 1)
    (isParkingOutcome_iff_card_filter_eq_one π).symm

/-- The finset `mathfrak{S}_{m,n}` of all `(m, n)`-parking outcome vectors. -/
def parkingOutcomes (m n : ℕ) : Finset (Fin n → Fin (m + 1)) :=
  Finset.univ.filter IsParkingOutcome

/-- Definitional unfolding of `parkingOutcomes`. -/
theorem parkingOutcomes_def (m n : ℕ) :
    parkingOutcomes m n = Finset.univ.filter IsParkingOutcome := rfl

@[simp, grind =]
theorem mem_parkingOutcomes {m n : ℕ} {π : Fin n → Fin (m + 1)} :
    π ∈ parkingOutcomes m n ↔ IsParkingOutcome π := by simp [parkingOutcomes_def]

private theorem count_map_val {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (b : β) :
    (s.val.map f).count b = (s.filter fun a ↦ f a = b).card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.cons_val, Multiset.map_cons, Multiset.count_cons, ih, Finset.filter_cons]
    by_cases h : f a = b
    · subst h; simp
    · have hne : b ≠ f a := fun hb ↦ h hb.symm
      simp [h, hne]

/-- Multiset permutation characterization of `IsParkingOutcome`: for `m ≤ n`, `π` is a parking
outcome if and only if the multiset of entries of `π` consists of `n - m` zeros together with
`1, …, m` each appearing once. -/
theorem isParkingOutcome_iff_multiset {m n : ℕ} (hmn : m ≤ n) (π : Fin n → Fin (m + 1)) :
    IsParkingOutcome π ↔
      Finset.univ.val.map π = Multiset.replicate (n - m) 0 + Finset.univ.val.map Fin.succ := by
  have hsum_filters :
      ∑ y : Fin (m + 1), (Finset.univ.filter fun i : Fin n ↦ π i = y).card = n := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ : Finset (Fin (m + 1))).biUnion
          (fun y ↦ Finset.univ.filter fun i : Fin n ↦ π i = y) = Finset.univ := by ext i; simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro y₁ _ y₂ _ hne
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  have hsucc_filter : ∀ c : Fin m,
      (Finset.univ.filter fun d : Fin m ↦ d.succ = c.succ).card = 1 := fun c ↦ by
    have hsing : (Finset.univ.filter fun d : Fin m ↦ d.succ = c.succ) = {c} := by ext d; simp
    rw [hsing, Finset.card_singleton]
  rw [isParkingOutcome_iff_card_filter_eq_one, Multiset.ext]
  simp only [Multiset.count_add, Multiset.count_replicate, count_map_val]
  constructor
  · intro hc y
    refine Fin.cases ?_ (fun c ↦ ?_) y
    · rw [Fin.sum_univ_succ] at hsum_filters
      have hsum_succ :
          ∑ c : Fin m, (Finset.univ.filter fun i : Fin n ↦ π i = c.succ).card = m := by simp [hc]
      have hzero_f : (Finset.univ.filter fun d : Fin m ↦ d.succ = 0).card = 0 := by simp
      rw [hsum_succ] at hsum_filters
      rw [hzero_f]
      simp only [↓reduceIte, add_zero]
      omega
    · have h0ne : (0 : Fin (m + 1)) ≠ c.succ := (Fin.succ_ne_zero c).symm
      simp only [h0ne, ↓reduceIte, zero_add, hc c, hsucc_filter c]
  · intro hall c
    have hc := hall c.succ
    have h0ne : (0 : Fin (m + 1)) ≠ c.succ := (Fin.succ_ne_zero c).symm
    simpa only [h0ne, ↓reduceIte, zero_add, hsucc_filter c] using hc

/-- Outcome vector induced by an injective car-position embedding `pos : Fin m ↪ Fin n`, mapping
each occupied spot `pos c` to `c.succ` and every unoccupied spot to `0`. -/
def outcomeOfPos {m n : ℕ} (pos : Fin m ↪ Fin n) (i : Fin n) : Fin (m + 1) :=
  let s := Finset.univ.filter fun c : Fin m ↦ pos c = i
  if hs : s.Nonempty then (s.min' hs).succ else 0

/-- Definitional unfolding of `outcomeOfPos`. -/
theorem outcomeOfPos_def {m n : ℕ} (pos : Fin m ↪ Fin n) (i : Fin n) :
    outcomeOfPos pos i =
      let s := Finset.univ.filter fun c : Fin m ↦ pos c = i
      if hs : s.Nonempty then (s.min' hs).succ else 0 := rfl

@[simp, grind =]
theorem outcomeOfPos_apply_pos {m n : ℕ} (pos : Fin m ↪ Fin n) (c : Fin m) :
    outcomeOfPos pos (pos c) = c.succ := by
  rw [outcomeOfPos_def]
  let s := Finset.univ.filter fun d : Fin m ↦ pos d = pos c
  have hs : s.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩
  change (if hs' : s.Nonempty then (s.min' hs').succ else 0) = c.succ
  simp only [hs, ↓reduceDIte, Fin.succ_inj]
  exact pos.injective (Finset.mem_filter.mp (Finset.min'_mem s hs)).2

/-- Spot `i` has outcome entry `0` under `outcomeOfPos pos` if and only if no car parks at `i`. -/
@[simp, grind =]
theorem outcomeOfPos_eq_zero_iff {m n : ℕ} (pos : Fin m ↪ Fin n) (i : Fin n) :
    outcomeOfPos pos i = 0 ↔ ∀ c : Fin m, pos c ≠ i := by
  rw [outcomeOfPos_def]
  let s := Finset.univ.filter fun c : Fin m ↦ pos c = i
  change (if hs : s.Nonempty then (s.min' hs).succ else 0) = 0 ↔ _
  split_ifs with hs
  · obtain ⟨c, hc⟩ := hs
    simp only [Fin.succ_ne_zero, false_iff, not_forall, not_not]
    exact ⟨c, (Finset.mem_filter.mp hc).2⟩
  · exact ⟨fun _ c hc ↦ hs ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩, fun _ ↦ rfl⟩

@[simp, grind =]
theorem outcomeOfPos_eq_succ_iff {m n : ℕ} (pos : Fin m ↪ Fin n) (i : Fin n) (c : Fin m) :
    outcomeOfPos pos i = c.succ ↔ pos c = i := by
  constructor
  · intro h
    rw [outcomeOfPos_def] at h
    let s := Finset.univ.filter fun d : Fin m ↦ pos d = i
    change (if hs : s.Nonempty then (s.min' hs).succ else 0) = c.succ at h
    split_ifs at h with hs
    · exact (Fin.succ_inj.mp h) ▸ (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    · exact absurd h.symm (Fin.succ_ne_zero c)
  · rintro rfl; exact outcomeOfPos_apply_pos pos c

/-- Every injective position embedding `pos : Fin m ↪ Fin n` induces a valid parking outcome. -/
theorem isParkingOutcome_outcomeOfPos {m n : ℕ} (pos : Fin m ↪ Fin n) :
    IsParkingOutcome (outcomeOfPos pos) := fun c ↦
  ⟨pos c, outcomeOfPos_apply_pos pos c, fun i hi ↦ ((outcomeOfPos_eq_succ_iff pos i c).mp hi).symm⟩

/-- Computable extraction of the injective car-position embedding `Fin m ↪ Fin n` from a valid
parking outcome `π`. -/
def posOfOutcome {m n : ℕ} (π : Fin n → Fin (m + 1)) (hπ : IsParkingOutcome π) : Fin m ↪ Fin n where
  toFun c :=
    let spots := Finset.univ.filter fun i : Fin n ↦ π i = c.succ
    have hne : spots.Nonempty :=
      let ⟨i, hi, _⟩ := hπ c; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    spots.min' hne
  inj' c₁ c₂ heq := by
    dsimp only at heq
    let s₁ := Finset.univ.filter fun i : Fin n ↦ π i = c₁.succ
    let s₂ := Finset.univ.filter fun i : Fin n ↦ π i = c₂.succ
    have hne₁ : s₁.Nonempty :=
      let ⟨i, hi, _⟩ := hπ c₁; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hne₂ : s₂.Nonempty :=
      let ⟨i, hi, _⟩ := hπ c₂; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have h₁ : π (s₁.min' hne₁) = c₁.succ := (Finset.mem_filter.mp (Finset.min'_mem s₁ hne₁)).2
    have h₂ : π (s₂.min' hne₂) = c₂.succ := (Finset.mem_filter.mp (Finset.min'_mem s₂ hne₂)).2
    rw [heq] at h₁
    exact Fin.succ_inj.mp (h₁.symm.trans h₂)

/-- Spot `posOfOutcome π hπ c` carries label `c.succ` in `π`. -/
theorem apply_posOfOutcome {m n : ℕ} {π : Fin n → Fin (m + 1)} (hπ : IsParkingOutcome π)
    (c : Fin m) : π (posOfOutcome π hπ c) = c.succ := by
  dsimp [posOfOutcome]
  let spots := Finset.univ.filter fun i : Fin n ↦ π i = c.succ
  have hne : spots.Nonempty :=
    let ⟨i, hi, _⟩ := hπ c; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem spots hne)).2

@[simp]
theorem posOfOutcome_eq_iff {m n : ℕ} {π : Fin n → Fin (m + 1)} (hπ : IsParkingOutcome π)
    (c : Fin m) (i : Fin n) : posOfOutcome π hπ c = i ↔ π i = c.succ := by
  refine ⟨fun h ↦ h ▸ apply_posOfOutcome hπ c, fun hi ↦ ?_⟩
  obtain ⟨j, _, huniq⟩ := hπ c
  exact (huniq _ (apply_posOfOutcome hπ c)).trans (huniq i hi).symm

/-- Canonical equivalence between the set `mathfrak{S}_{m,n}` of `(m, n)`-parking outcomes and
injective car-position embeddings `Fin m ↪ Fin n`. -/
def parkingOutcomesEquivEmbedding (m n : ℕ) :
    {π // π ∈ parkingOutcomes m n} ≃ (Fin m ↪ Fin n) where
  toFun π := posOfOutcome π.1 (mem_parkingOutcomes.mp π.2)
  invFun pos := ⟨outcomeOfPos pos, mem_parkingOutcomes.mpr (isParkingOutcome_outcomeOfPos pos)⟩
  left_inv := fun ⟨π, hπ⟩ ↦ by
    have hpo := mem_parkingOutcomes.mp hπ
    refine Subtype.ext (funext fun i ↦ ?_)
    dsimp only
    rcases Fin.eq_zero_or_eq_succ (π i) with h0 | ⟨c, hc⟩
    · rw [h0]
      exact (outcomeOfPos_eq_zero_iff _ i).mpr fun c hc' ↦
        Fin.succ_ne_zero c (h0.symm.trans ((posOfOutcome_eq_iff hpo c i).mp hc')).symm
    · rw [hc]
      exact (outcomeOfPos_eq_succ_iff _ i c).mpr ((posOfOutcome_eq_iff hpo c i).mpr hc)
  right_inv pos := by
    ext c
    exact congrArg Fin.val ((posOfOutcome_eq_iff (isParkingOutcome_outcomeOfPos pos) c (pos c)).mpr
      (outcomeOfPos_apply_pos pos c))

@[simp, grind =]
theorem parkingOutcomesEquivEmbedding_apply {m n : ℕ} (π : {π // π ∈ parkingOutcomes m n}) :
    parkingOutcomesEquivEmbedding m n π = posOfOutcome π.1 (mem_parkingOutcomes.mp π.2) := rfl

@[simp, grind =]
theorem parkingOutcomesEquivEmbedding_symm_apply {m n : ℕ} (pos : Fin m ↪ Fin n) :
    (parkingOutcomesEquivEmbedding m n).symm pos =
      ⟨outcomeOfPos pos, mem_parkingOutcomes.mpr (isParkingOutcome_outcomeOfPos pos)⟩ := rfl

@[simp, grind =]
theorem coe_parkingOutcomesEquivEmbedding_symm_apply {m n : ℕ} (pos : Fin m ↪ Fin n) :
    ((parkingOutcomesEquivEmbedding m n).symm pos : Fin n → Fin (m + 1)) = outcomeOfPos pos := rfl

/-- Parking outcome `O(α) ∈ mathfrak{S}_{m,n}` of a preference tuple `α : Fin m → Fin n` under the
`(k, ℓ)`-pullback parking rule, returning `none` if some car fails to park. -/
def pullbackOutcome {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) : Option (Fin n → Fin (m + 1)) :=
  (pullbackPositions k ℓ α).map fun pos i ↦
    let s := Finset.univ.filter fun c : Fin m ↦ pos c = i
    if hs : s.Nonempty then (s.min' hs).succ else 0

/-- Definitional unfolding of `pullbackOutcome`. -/
theorem pullbackOutcome_def {m n : ℕ} (k ℓ : ℕ) (α : Fin m → Fin n) :
    pullbackOutcome k ℓ α =
      (pullbackPositions k ℓ α).map fun pos i ↦
        let s := Finset.univ.filter fun c : Fin m ↦ pos c = i
        if hs : s.Nonempty then (s.min' hs).succ else 0 := rfl

/-- When `pullbackPositions k ℓ α = some pos`, `pullbackOutcome` evaluates to `outcomeOfPos` on the
induced position embedding. -/
theorem pullbackOutcome_eq_some_outcomeOfPos {m n : ℕ} {k ℓ : ℕ} {α : Fin m → Fin n}
    {pos : Fin m → Fin n} (h : pullbackPositions k ℓ α = some pos) :
    pullbackOutcome k ℓ α =
      some (outcomeOfPos ⟨pos, injective_of_pullbackPositions_eq_some h⟩) := by
  simp only [pullbackOutcome_def, h, Option.map_some]
  rfl

@[simp, grind =]
theorem pullbackOutcome_isSome_iff {m n : ℕ} {k ℓ : ℕ} {α : Fin m → Fin n} :
    (pullbackOutcome k ℓ α).isSome ↔ IsPullbackPF k ℓ α := by
  rw [pullbackOutcome_def, Option.isSome_map, isPullbackPF_def]

/-- Any outcome returned by `pullbackOutcome` belongs to `parkingOutcomes m n`. -/
theorem mem_parkingOutcomes_of_pullbackOutcome_eq_some {m n : ℕ} {k ℓ : ℕ} {α : Fin m → Fin n}
    {π : Fin n → Fin (m + 1)} (h : pullbackOutcome k ℓ α = some π) :
    π ∈ parkingOutcomes m n := by
  cases hp : pullbackPositions k ℓ α with
  | none => simp [pullbackOutcome_def, hp] at h
  | some pos =>
    rw [pullbackOutcome_eq_some_outcomeOfPos hp, Option.some.injEq] at h
    exact h ▸ mem_parkingOutcomes.mpr (isParkingOutcome_outcomeOfPos _)

private theorem filter_outcome_lt_eq_image {m n : ℕ} {π : Fin n → Fin (m + 1)}
    (hπ : IsParkingOutcome π) (c : Fin m) :
    (Finset.univ.filter fun t : Fin n ↦ 0 < (π t : ℕ) ∧ π t < π (posOfOutcome π hπ c)) =
      (Finset.univ.filter (· < c)).image (posOfOutcome π hπ) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨htpos, hlt⟩
    rcases Fin.eq_zero_or_eq_succ (π t) with h0 | ⟨d, hd⟩
    · rw [h0] at htpos; simp at htpos
    · refine ⟨d, ?_, (posOfOutcome_eq_iff hπ d t).mpr hd⟩
      rw [hd, apply_posOfOutcome hπ c] at hlt
      exact Fin.succ_lt_succ_iff.mp hlt
  · rintro ⟨d, hdc, rfl⟩
    rw [apply_posOfOutcome hπ d, apply_posOfOutcome hπ c]
    exact ⟨Nat.succ_pos _, Fin.succ_lt_succ_iff.mpr hdc⟩

/-- Direct outcome-level characterization of `pullbackOutcome k ℓ α = some π`: `π` is a valid
parking outcome and every car `c` placed at `i` (`π i = c.succ`) arrives at `i` via `pullbackStep`
against the set of spots occupied by strictly earlier cars (`0 < π t < π i`). -/
theorem pullbackOutcome_eq_some_iff {m n : ℕ} {k ℓ : ℕ} {α : Fin m → Fin n}
    {π : Fin n → Fin (m + 1)} :
    pullbackOutcome k ℓ α = some π ↔
      IsParkingOutcome π ∧
        ∀ i : Fin n, ∀ c : Fin m, π i = c.succ →
          pullbackStep k ℓ (Finset.univ.filter fun t : Fin n ↦ 0 < (π t : ℕ) ∧ π t < π i) (α c) =
            some i := by
  constructor
  · intro h
    cases hp : pullbackPositions k ℓ α with
    | none => simp [pullbackOutcome_def, hp] at h
    | some pos =>
      rw [pullbackOutcome_eq_some_outcomeOfPos hp, Option.some.injEq] at h
      subst h
      let emb : Fin m ↪ Fin n := ⟨pos, injective_of_pullbackPositions_eq_some hp⟩
      have hpo := isParkingOutcome_outcomeOfPos emb
      have hemb : posOfOutcome (outcomeOfPos emb) hpo = emb :=
        (parkingOutcomesEquivEmbedding m n).right_inv emb
      refine ⟨hpo, fun i c hic ↦ ?_⟩
      have hi : posOfOutcome (outcomeOfPos emb) hpo c = i := (posOfOutcome_eq_iff hpo c i).mpr hic
      rw [← hi, filter_outcome_lt_eq_image hpo c, hemb]
      exact (pullbackPositions_eq_some_iff.mp hp) c
  · rintro ⟨hπ, hall⟩
    let emb := posOfOutcome π hπ
    have hpos : pullbackPositions k ℓ α = some emb := by
      refine pullbackPositions_eq_some_iff.mpr fun c ↦ ?_
      have hc := hall (emb c) c (apply_posOfOutcome hπ c)
      rwa [filter_outcome_lt_eq_image hπ c] at hc
    rw [pullbackOutcome_eq_some_outcomeOfPos hpos, Option.some.injEq]
    have hleft := (parkingOutcomesEquivEmbedding m n).left_inv ⟨π, mem_parkingOutcomes.mpr hπ⟩
    exact congrArg Subtype.val hleft

/-- The outcome fiber `O⁻¹(π) = {α ∈ PF_{m,n}(k, ℓ) | O(α) = π}` of `(k, ℓ)`-pullback parking
functions producing outcome `π`. -/
def outcomeFiber (m n k ℓ : ℕ) (π : Fin n → Fin (m + 1)) : Finset (Fin m → Fin n) :=
  (pullbackPF m n k ℓ).filter fun α ↦ pullbackOutcome k ℓ α = some π

/-- Definitional unfolding of `outcomeFiber`. -/
theorem outcomeFiber_def (m n k ℓ : ℕ) (π : Fin n → Fin (m + 1)) :
    outcomeFiber m n k ℓ π =
      (pullbackPF m n k ℓ).filter fun α ↦ pullbackOutcome k ℓ α = some π := rfl

@[simp, grind =]
theorem mem_outcomeFiber {m n k ℓ : ℕ} {π : Fin n → Fin (m + 1)} {α : Fin m → Fin n} :
    α ∈ outcomeFiber m n k ℓ π ↔ pullbackOutcome k ℓ α = some π := by
  rw [outcomeFiber_def, Finset.mem_filter, mem_pullbackPF, ← pullbackOutcome_isSome_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h], h⟩⟩

/-- Outcome fibers for distinct outcome vectors are disjoint. -/
theorem pairwiseDisjoint_outcomeFiber (m n k ℓ : ℕ) :
    (Set.univ : Set (Fin n → Fin (m + 1))).PairwiseDisjoint (outcomeFiber m n k ℓ) := by
  intro π₁ _ π₂ _ hne
  exact Finset.disjoint_left.mpr fun α h₁ h₂ ↦
    hne (Option.some.inj ((mem_outcomeFiber.mp h₁).symm.trans (mem_outcomeFiber.mp h₂)))

/-- The disjoint union of `outcomeFiber m n k ℓ π` over all `π ∈ parkingOutcomes m n` equals
`pullbackPF m n k ℓ`. -/
theorem biUnion_outcomeFiber (m n k ℓ : ℕ) :
    (parkingOutcomes m n).biUnion (outcomeFiber m n k ℓ) = pullbackPF m n k ℓ := by
  ext α
  simp only [Finset.mem_biUnion, mem_outcomeFiber, mem_pullbackPF, ← pullbackOutcome_isSome_iff,
    Option.isSome_iff_exists]
  exact ⟨fun ⟨π, _, h⟩ ↦ ⟨π, h⟩,
    fun ⟨π, h⟩ ↦ ⟨π, mem_parkingOutcomes_of_pullbackOutcome_eq_some h, h⟩⟩

end Papers.arxiv_2503_17256
