module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuanglong Kan, Anthony W. Lin, "Certified
   Symbolic Finite Transducers: Formalization and Applications to String Analysis",
   arXiv:2504.07203, https://arxiv.org/abs/2504.07203. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.SuccPred.Basic
public import Mathlib.Order.SuccPred.Int

/-! # Interval Lists and Canonical Interval Algebra

Formalizes Section 4.1 (`sec_alg_refinement`, "Intervals") of Kan and Lin,
*Certified Symbolic Finite Transducers: Formalization and Applications to String Analysis*
(`arXiv:2504.07203`).

## Main definitions

- `IntervalList`: list of closed-interval endpoints `[(i₁, j₁), ..., (iₙ, jₙ)]`.
- `semIs`: set semantics `⋃_k { e | i_k ≤ e ≤ j_k }`.
- `emptyIs`, `nemptyIs`: computable emptiness and non-emptiness predicates on interval lists.
- `intersectIs`: canonical intersection of interval lists over any `[LinearOrder α]`.
- `diffIs`: canonical set difference of interval lists over any discrete linear order
  `[LinearOrder α] [SuccOrder α] [PredOrder α]`.
- `Canonical`: the two-property canonical form invariant (`i_k ≤ j_k` and `j_k < i_{k+1}`).

## Main results

- `canonical_iff_index`: exact equivalence between `Canonical` and the paper's indexed
  two-condition characterization (`i_k ≤ j_k` and `j_k < i_{k+1}`).
- `emptyIs_eq_true_iff`, `nemptyIs_eq_true_iff`: exact set-theoretic correctness of
  `emptyIs` and `nemptyIs`.
- `canonical_intersectIs`, `semIs_intersectIs`: `intersectIs` preserves `Canonical` and
  computes exact set intersection.
- `canonical_diffIs`, `semIs_diffIs`: `diffIs` preserves `Canonical` and computes exact
  set difference.
- `diffIs_example_paper`: verifies `diffIs [(1, 5)] [(3, 4)] = [(1, 2), (5, 5)]`.
-/

public section

namespace Papers.arxiv_2504_07203

/-- An interval list `[(i₁, j₁), ..., (iₙ, jₙ)]` representing a finite union of closed
intervals (Section 4.1). -/
public abbrev IntervalList (α : Type*) := List (α × α)

/-! ## Interval Semantics and Emptiness Operations -/

/-- Set-theoretic interpretation `semIs` of an interval list as the union of its closed
intervals `{ e | i ≤ e ≤ j }` (Section 4.1). -/
@[expose]
public def semIs {α : Type*} [Preorder α] : IntervalList α → Set α
  | [] => ∅
  | (i, j) :: rest => Set.Icc i j ∪ semIs rest

/-- Membership characterization for `semIs`. -/
public theorem mem_semIs_iff {α : Type*} [Preorder α] {l : IntervalList α} {e : α} :
    e ∈ semIs l ↔ ∃ p ∈ l, p.1 ≤ e ∧ e ≤ p.2 := by
  induction l with
  | nil => simp [semIs]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    simp [semIs, Set.mem_Icc, ih]

/-- Computable emptiness test `emptyIs` on interval lists (Section 4.1). -/
@[expose]
public def emptyIs {α : Type*} [LinearOrder α] (l : IntervalList α) : Bool :=
  l.all (fun p ↦ decide (p.2 < p.1))

/-- Computable non-emptiness test `nemptyIs` on interval lists (Section 4.1). -/
@[expose]
public def nemptyIs {α : Type*} [LinearOrder α] (l : IntervalList α) : Bool :=
  !emptyIs l

/-- Correctness of `emptyIs`: `emptyIs l = true` iff `semIs l = ∅` (Section 4.1). -/
public theorem emptyIs_eq_true_iff {α : Type*} [LinearOrder α] (l : IntervalList α) :
    emptyIs l = true ↔ semIs l = ∅ := by
  rw [emptyIs, List.all_eq_true]
  constructor
  · intro h
    ext e
    simp only [mem_semIs_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro p hp h1 h2
    have hlt : p.2 < p.1 := of_decide_eq_true (h p hp)
    exact not_lt_of_ge (h1.trans h2) hlt
  · intro h p hp
    apply decide_eq_true
    by_contra hnot
    have hle : p.1 ≤ p.2 := le_of_not_gt hnot
    have hmem : p.1 ∈ semIs l := mem_semIs_iff.mpr ⟨p, hp, le_rfl, hle⟩
    rw [h] at hmem
    exact hmem

/-- Correctness of `nemptyIs`: `nemptyIs l = true` iff `(semIs l).Nonempty` (Section 4.1). -/
public theorem nemptyIs_eq_true_iff {α : Type*} [LinearOrder α] (l : IntervalList α) :
    nemptyIs l = true ↔ (semIs l).Nonempty := by
  rw [nemptyIs, Bool.not_eq_true', Bool.eq_false_iff, Set.nonempty_iff_ne_empty]
  exact not_congr (emptyIs_eq_true_iff l)

/-! ## Canonical Form Invariant (Section 4.1) -/

/-- Canonical form of an interval list (Section 4.1): each interval `(i, j)` satisfies
`i ≤ j`, and intervals are strictly ordered and non-overlapping (`j_k < i_{k+1}`). -/
public def Canonical {α : Type*} [LinearOrder α] : IntervalList α → Prop
  | [] => True
  | (i, j) :: rest => i ≤ j ∧ (∀ p ∈ rest, j < p.1) ∧ Canonical rest

/-- Every interval `(i, j)` in a canonical list satisfies `i ≤ j`. -/
public theorem Canonical.mem_le {α : Type*} [LinearOrder α] {l : IntervalList α}
    (h : Canonical l) {p : α × α} (hp : p ∈ l) : p.1 ≤ p.2 := by
  induction l with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨i, j⟩
    rcases h with ⟨hij, _, hrest⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hij
    · exact ih hrest hp'

/-- The tail of a canonical interval list is canonical. -/
public theorem Canonical.tail {α : Type*} [LinearOrder α] {p : α × α} {rest : IntervalList α}
    (h : Canonical (p :: rest)) : Canonical rest := by
  rcases p with ⟨i, j⟩
  exact h.2.2

/-- Every element in `semIs rest` is strictly greater than `j` when `(i, j) :: rest` is
canonical. -/
public theorem Canonical.lt_of_mem_semIs {α : Type*} [LinearOrder α]
    {i j : α} {rest : IntervalList α} (h : Canonical ((i, j) :: rest))
    {e : α} (he : e ∈ semIs rest) : j < e := by
  rcases mem_semIs_iff.mp he with ⟨p, hp, h1, _⟩
  exact lt_of_lt_of_le (h.2.1 p hp) h1

/-- Every element in `semIs ((i, j) :: rest)` is at least `i` when `(i, j) :: rest` is
canonical. -/
public theorem Canonical.le_of_mem_semIs {α : Type*} [LinearOrder α]
    {i j : α} {rest : IntervalList α} (h : Canonical ((i, j) :: rest))
    {e : α} (he : e ∈ semIs ((i, j) :: rest)) : i ≤ e := by
  rcases he with he | he
  · exact he.1
  · exact le_trans h.1 (le_of_lt (h.lt_of_mem_semIs he))

/-- Equivalence between `Canonical` and the paper's indexed two-condition formulation
(`i_k ≤ j_k` for all `k`, and `j_k < i_{k+1}` for all `k + 1 < l.length`). -/
public theorem canonical_iff_index {α : Type*} [LinearOrder α] (l : IntervalList α) :
    Canonical l ↔
      (∀ (k : ℕ) (hk : k < l.length), l[k].1 ≤ l[k].2) ∧
      (∀ (k : ℕ) (hk : k + 1 < l.length), l[k].2 < l[k + 1].1) := by
  induction l with
  | nil =>
    simp [Canonical]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    constructor
    · intro h
      rcases h with ⟨hij, hlt, hrest⟩
      rcases ih.mp hrest with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · intro k hk
        cases k with
        | zero => exact hij
        | succ k' => exact h1 k' (Nat.lt_of_succ_lt_succ hk)
      · intro k hk
        cases k with
        | zero => exact hlt (rest[0]'(Nat.lt_of_succ_lt_succ hk)) (List.getElem_mem _)
        | succ k' => exact h2 k' (Nat.lt_of_succ_lt_succ hk)
    · rintro ⟨h1, h2⟩
      have hij : i ≤ j := h1 0 (Nat.zero_lt_succ _)
      have hrest : Canonical rest := ih.mpr
        ⟨fun k hk ↦ h1 (k + 1) (Nat.succ_lt_succ hk),
         fun k hk ↦ h2 (k + 1) (Nat.succ_lt_succ hk)⟩
      refine ⟨hij, ?_, hrest⟩
      intro q hq
      rcases List.mem_iff_getElem.mp hq with ⟨m, hm, rfl⟩
      have h0 : j < rest[0].1 := h2 0 (Nat.succ_lt_succ (Nat.zero_lt_of_lt hm))
      have hmono : ∀ (n : ℕ) (hn : n < rest.length), rest[0].1 ≤ rest[n].1 := by
        intro n
        induction n with
        | zero => intro _; exact le_rfl
        | succ n' ihn =>
          intro hn
          have hn' : n' < rest.length := Nat.lt_of_succ_lt hn
          have hle1 : rest[n'].1 ≤ rest[n'].2 := h1 (n' + 1) (Nat.succ_lt_succ hn')
          have hlt2 : rest[n'].2 < rest[n' + 1].1 := h2 (n' + 1) (Nat.succ_lt_succ hn)
          exact le_trans (ihn hn') (le_trans hle1 (le_of_lt hlt2))
      exact lt_of_lt_of_le h0 (hmono m hm)

/-- On canonical interval lists, `emptyIs` coincides with `List.isEmpty`. -/
public theorem emptyIs_eq_isEmpty_of_canonical {α : Type*} [LinearOrder α]
    {l : IntervalList α} (h : Canonical l) :
    emptyIs l = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨i, j⟩
    have hnot : ¬ (j < i) := not_lt_of_ge h.1
    simp [emptyIs, hnot]

/-! ## Interval Intersection (`intersectIs`) -/

/-- Canonical intersection `intersectIs` of two interval lists (Section 4.1). -/
@[expose]
public def intersectIs {α : Type*} [LinearOrder α] :
    IntervalList α → IntervalList α → IntervalList α
  | [], _ => []
  | _, [] => []
  | (i₁, j₁) :: r₁, (i₂, j₂) :: r₂ =>
    let lo := max i₁ i₂
    let hi := min j₁ j₂
    let tail :=
      if j₁ ≤ j₂ then intersectIs r₁ ((i₂, j₂) :: r₂)
      else intersectIs ((i₁, j₁) :: r₁) r₂
    if lo ≤ hi then (lo, hi) :: tail else tail
termination_by l₁ l₂ => l₁.length + l₂.length

private theorem intersectIs_lower_bound {α : Type*} [LinearOrder α] :
    ∀ (l₁ l₂ : IntervalList α) {p : α × α},
      p ∈ intersectIs l₁ l₂ →
      (∃ q ∈ l₁, q.1 ≤ p.1) ∧ (∃ q ∈ l₂, q.1 ≤ p.1)
  | [], _, _, hp => by simp [intersectIs] at hp
  | _ :: _, [], _, hp => by simp [intersectIs] at hp
  | (i₁, j₁) :: r₁, (i₂, j₂) :: r₂, p, hp => by
    unfold intersectIs at hp
    dsimp only at hp
    by_cases hj : j₁ ≤ j₂
    · simp only [hj, ↓reduceIte] at hp
      by_cases hlo : max i₁ i₂ ≤ min j₁ j₂
      · simp only [hlo, ↓reduceIte] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨⟨(i₁, j₁), List.mem_cons_self, le_max_left _ _⟩,
            ⟨(i₂, j₂), List.mem_cons_self, le_max_right _ _⟩⟩
        · rcases intersectIs_lower_bound r₁ ((i₂, j₂) :: r₂) hp' with ⟨⟨q₁, hq₁, h1⟩, h2⟩
          exact ⟨⟨q₁, List.mem_cons_of_mem _ hq₁, h1⟩, h2⟩
      · simp only [hlo, ↓reduceIte] at hp
        rcases intersectIs_lower_bound r₁ ((i₂, j₂) :: r₂) hp with ⟨⟨q₁, hq₁, h1⟩, h2⟩
        exact ⟨⟨q₁, List.mem_cons_of_mem _ hq₁, h1⟩, h2⟩
    · simp only [hj, ↓reduceIte] at hp
      by_cases hlo : max i₁ i₂ ≤ min j₁ j₂
      · simp only [hlo, ↓reduceIte] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨⟨(i₁, j₁), List.mem_cons_self, le_max_left _ _⟩,
            ⟨(i₂, j₂), List.mem_cons_self, le_max_right _ _⟩⟩
        · rcases intersectIs_lower_bound ((i₁, j₁) :: r₁) r₂ hp' with ⟨h1, ⟨q₂, hq₂, h2⟩⟩
          exact ⟨h1, ⟨q₂, List.mem_cons_of_mem _ hq₂, h2⟩⟩
      · simp only [hlo, ↓reduceIte] at hp
        rcases intersectIs_lower_bound ((i₁, j₁) :: r₁) r₂ hp with ⟨h1, ⟨q₂, hq₂, h2⟩⟩
        exact ⟨h1, ⟨q₂, List.mem_cons_of_mem _ hq₂, h2⟩⟩
termination_by l₁ l₂ => l₁.length + l₂.length

/-- `intersectIs` preserves the canonical form invariant (Section 4.1). -/
public theorem canonical_intersectIs {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : IntervalList α},
      Canonical l₁ → Canonical l₂ → Canonical (intersectIs l₁ l₂)
  | [], _, _, _ => by simp [intersectIs, Canonical]
  | _ :: _, [], _, _ => by simp [intersectIs, Canonical]
  | (i₁, j₁) :: r₁, (i₂, j₂) :: r₂, h₁, h₂ => by
    unfold intersectIs
    dsimp only
    by_cases hj : j₁ ≤ j₂
    · simp only [hj, ↓reduceIte]
      by_cases hlo : max i₁ i₂ ≤ min j₁ j₂
      · simp only [hlo, ↓reduceIte]
        refine ⟨hlo, ?_, canonical_intersectIs h₁.2.2 h₂⟩
        intro p hp
        rcases (intersectIs_lower_bound r₁ ((i₂, j₂) :: r₂) hp).1 with ⟨q₁, hq₁, hq1p⟩
        exact lt_of_le_of_lt (min_le_left j₁ j₂) (lt_of_lt_of_le (h₁.2.1 q₁ hq₁) hq1p)
      · simp only [hlo, ↓reduceIte]
        exact canonical_intersectIs h₁.2.2 h₂
    · simp only [hj, ↓reduceIte]
      by_cases hlo : max i₁ i₂ ≤ min j₁ j₂
      · simp only [hlo, ↓reduceIte]
        refine ⟨hlo, ?_, canonical_intersectIs h₁ h₂.2.2⟩
        intro p hp
        rcases (intersectIs_lower_bound ((i₁, j₁) :: r₁) r₂ hp).2 with ⟨q₂, hq₂, hq2p⟩
        exact lt_of_le_of_lt (min_le_right j₁ j₂) (lt_of_lt_of_le (h₂.2.1 q₂ hq₂) hq2p)
      · simp only [hlo, ↓reduceIte]
        exact canonical_intersectIs h₁ h₂.2.2
termination_by l₁ l₂ => l₁.length + l₂.length

/-- Semantic correctness of `intersectIs` on canonical interval lists:
`semIs (intersectIs l₁ l₂) = semIs l₁ ∩ semIs l₂` (Section 4.1). -/
public theorem semIs_intersectIs {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : IntervalList α},
      Canonical l₁ → Canonical l₂ →
      semIs (intersectIs l₁ l₂) = semIs l₁ ∩ semIs l₂
  | [], _, _, _ => by simp [intersectIs, semIs]
  | _ :: _, [], _, _ => by simp [intersectIs, semIs]
  | (i₁, j₁) :: r₁, (i₂, j₂) :: r₂, h₁, h₂ => by
    unfold intersectIs
    dsimp only
    by_cases hj : j₁ ≤ j₂
    · have hih := semIs_intersectIs h₁.2.2 h₂
      have hdisj : Set.Icc i₁ j₁ ∩ semIs r₂ = ∅ := by
        ext e
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
        intro ⟨_, he2⟩ hr2
        exact not_lt_of_ge (le_trans he2 hj) (h₂.lt_of_mem_semIs hr2)
      have hsplit : semIs ((i₁, j₁) :: r₁) ∩ semIs ((i₂, j₂) :: r₂) =
          (Set.Icc i₁ j₁ ∩ Set.Icc i₂ j₂) ∪ (semIs r₁ ∩ semIs ((i₂, j₂) :: r₂)) := by
        ext e
        simp only [semIs, Set.mem_inter_iff, Set.mem_union]
        constructor
        · rintro ⟨he1 | he1, he2 | he2⟩
          · exact Or.inl ⟨he1, he2⟩
          · exact False.elim (by
              have : e ∈ Set.Icc i₁ j₁ ∩ semIs r₂ := ⟨he1, he2⟩
              rw [hdisj] at this
              exact this)
          · exact Or.inr ⟨he1, Or.inl he2⟩
          · exact Or.inr ⟨he1, Or.inr he2⟩
        · rintro (⟨he1, he2⟩ | ⟨he1, he2⟩)
          · exact ⟨Or.inl he1, Or.inl he2⟩
          · exact ⟨Or.inr he1, he2⟩
      simp only [hj, ↓reduceIte]
      rw [hsplit, ← hih, Set.Icc_inter_Icc]
      by_cases hlo : max i₁ i₂ ≤ min j₁ j₂
      · simp only [hlo, ↓reduceIte, semIs]
      · simp only [hlo, ↓reduceIte, Set.Icc_eq_empty hlo, Set.empty_union]
    · have hj' : j₂ < j₁ := lt_of_not_ge hj
      have hih := semIs_intersectIs h₁ h₂.2.2
      have hdisj : semIs r₁ ∩ Set.Icc i₂ j₂ = ∅ := by
        ext e
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
        intro hr1 _ he2
        exact not_lt_of_ge (le_trans he2 (le_of_lt hj')) (h₁.lt_of_mem_semIs hr1)
      have hsplit : semIs ((i₁, j₁) :: r₁) ∩ semIs ((i₂, j₂) :: r₂) =
          (Set.Icc i₁ j₁ ∩ Set.Icc i₂ j₂) ∪ (semIs ((i₁, j₁) :: r₁) ∩ semIs r₂) := by
        ext e
        simp only [semIs, Set.mem_inter_iff, Set.mem_union]
        constructor
        · rintro ⟨he1 | he1, he2 | he2⟩
          · exact Or.inl ⟨he1, he2⟩
          · exact Or.inr ⟨Or.inl he1, he2⟩
          · exact False.elim (by
              have : e ∈ semIs r₁ ∩ Set.Icc i₂ j₂ := ⟨he1, he2⟩
              rw [hdisj] at this
              exact this)
          · exact Or.inr ⟨Or.inr he1, he2⟩
        · rintro (⟨he1, he2⟩ | ⟨he1, he2⟩)
          · exact ⟨Or.inl he1, Or.inl he2⟩
          · exact ⟨he1, Or.inr he2⟩
      simp only [hj, ↓reduceIte]
      rw [hsplit, ← hih, Set.Icc_inter_Icc]
      by_cases hlo : max i₁ i₂ ≤ min j₁ j₂
      · simp only [hlo, ↓reduceIte, semIs]
      · simp only [hlo, ↓reduceIte, Set.Icc_eq_empty hlo, Set.empty_union]
termination_by l₁ l₂ => l₁.length + l₂.length

/-! ## Interval Difference (`diffIs`) -/

/-- Canonical set difference `diffIs` of two interval lists over a discrete linear order
`[LinearOrder α] [SuccOrder α] [PredOrder α]` (Section 4.1). -/
@[expose]
public def diffIs {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α] :
    IntervalList α → IntervalList α → IntervalList α
  | [], _ => []
  | l₁, [] => l₁
  | (i₁, j₁) :: r₁, (i₂, j₂) :: r₂ =>
    if j₁ < i₂ then
      (i₁, j₁) :: diffIs r₁ ((i₂, j₂) :: r₂)
    else if j₂ < i₁ then
      diffIs ((i₁, j₁) :: r₁) r₂
    else
      let rest :=
        if j₂ < j₁ then diffIs ((Order.succ j₂, j₁) :: r₁) r₂
        else diffIs r₁ ((i₂, j₂) :: r₂)
      if i₁ < i₂ then (i₁, Order.pred i₂) :: rest else rest
termination_by l₁ l₂ => l₁.length + l₂.length

private theorem diffIs_lower_bound {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α] :
    ∀ (l₁ l₂ : IntervalList α) {p : α × α},
      p ∈ diffIs l₁ l₂ → ∃ q ∈ l₁, q.1 ≤ p.1
  | [], _, _, hp => by simp [diffIs] at hp
  | (i₁, j₁) :: r₁, [], p, hp => by
    simp only [diffIs] at hp
    exact ⟨p, hp, le_rfl⟩
  | (i₁, j₁) :: r₁, (i₂, j₂) :: r₂, p, hp => by
    unfold diffIs at hp
    dsimp only at hp
    by_cases h1 : j₁ < i₂
    · simp only [h1, ↓reduceIte] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨(i₁, j₁), List.mem_cons_self, le_rfl⟩
      · rcases diffIs_lower_bound r₁ ((i₂, j₂) :: r₂) hp' with ⟨q, hq, hle⟩
        exact ⟨q, List.mem_cons_of_mem _ hq, hle⟩
    · simp only [h1, ↓reduceIte] at hp
      by_cases h2 : j₂ < i₁
      · simp only [h2, ↓reduceIte] at hp
        exact diffIs_lower_bound ((i₁, j₁) :: r₁) r₂ hp
      · simp only [h2, ↓reduceIte] at hp
        have hi₁j₂ : i₁ ≤ j₂ := le_of_not_gt h2
        have hrest_lb : ∀ {p' : α × α},
            p' ∈ (if j₂ < j₁ then diffIs ((Order.succ j₂, j₁) :: r₁) r₂
                  else diffIs r₁ ((i₂, j₂) :: r₂)) →
            ∃ q ∈ (i₁, j₁) :: r₁, q.1 ≤ p'.1 := by
          intro p' hp'
          by_cases hj : j₂ < j₁
          · simp only [hj, ↓reduceIte] at hp'
            rcases diffIs_lower_bound ((Order.succ j₂, j₁) :: r₁) r₂ hp' with ⟨q, hq, hle⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨(i₁, j₁), List.mem_cons_self, le_trans hi₁j₂ (le_trans (Order.le_succ j₂) hle)⟩
            · exact ⟨q, List.mem_cons_of_mem _ hq', hle⟩
          · simp only [hj, ↓reduceIte] at hp'
            rcases diffIs_lower_bound r₁ ((i₂, j₂) :: r₂) hp' with ⟨q, hq, hle⟩
            exact ⟨q, List.mem_cons_of_mem _ hq, hle⟩
        by_cases hi : i₁ < i₂
        · simp only [hi, ↓reduceIte] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨(i₁, j₁), List.mem_cons_self, le_rfl⟩
          · exact hrest_lb hp'
        · simp only [hi, ↓reduceIte] at hp
          exact hrest_lb hp
termination_by l₁ l₂ => l₁.length + l₂.length

/-- `diffIs` preserves the canonical form invariant (Section 4.1). -/
public theorem canonical_diffIs {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α] :
    ∀ {l₁ l₂ : IntervalList α},
      Canonical l₁ → Canonical l₂ → Canonical (diffIs l₁ l₂)
  | [], _, _, _ => by simp [diffIs, Canonical]
  | (i₁, j₁) :: r₁, [], h₁, _ => by simpa [diffIs] using h₁
  | (i₁, j₁) :: r₁, (i₂, j₂) :: r₂, h₁, h₂ => by
    unfold diffIs
    dsimp only
    by_cases hlt1 : j₁ < i₂
    · simp only [hlt1, ↓reduceIte]
      refine ⟨h₁.1, ?_, canonical_diffIs h₁.2.2 h₂⟩
      intro p hp
      rcases diffIs_lower_bound r₁ ((i₂, j₂) :: r₂) hp with ⟨q, hq, hle⟩
      exact lt_of_lt_of_le (h₁.2.1 q hq) hle
    · simp only [hlt1, ↓reduceIte]
      by_cases hlt2 : j₂ < i₁
      · simp only [hlt2, ↓reduceIte]
        exact canonical_diffIs h₁ h₂.2.2
      · simp only [hlt2, ↓reduceIte]
        have hi₂j₁ : i₂ ≤ j₁ := le_of_not_gt hlt1
        have hrest_can : Canonical
            (if j₂ < j₁ then diffIs ((Order.succ j₂, j₁) :: r₁) r₂
             else diffIs r₁ ((i₂, j₂) :: r₂)) := by
          by_cases hj : j₂ < j₁
          · simp only [hj, ↓reduceIte]
            have hcan' : Canonical ((Order.succ j₂, j₁) :: r₁) :=
              ⟨Order.succ_le_of_lt hj, h₁.2.1, h₁.2.2⟩
            exact canonical_diffIs hcan' h₂.2.2
          · simp only [hj, ↓reduceIte]
            exact canonical_diffIs h₁.2.2 h₂
        by_cases hi : i₁ < i₂
        · simp only [hi, ↓reduceIte]
          have hnotMin : ¬ IsMin i₂ := not_isMin_of_lt hi
          have hpred_lt : Order.pred i₂ < i₂ := Order.pred_lt_of_not_isMin hnotMin
          refine ⟨Order.le_pred_of_lt hi, ?_, hrest_can⟩
          intro p hp
          by_cases hj : j₂ < j₁
          · simp only [hj, ↓reduceIte] at hp
            have hnotMax : ¬ IsMax j₂ := not_isMax_of_lt hj
            have hlt_succ : j₂ < Order.succ j₂ := Order.lt_succ_of_not_isMax hnotMax
            rcases diffIs_lower_bound ((Order.succ j₂, j₁) :: r₁) r₂ hp with ⟨q, hq, hle⟩
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact lt_of_lt_of_le (lt_of_lt_of_le hpred_lt (le_trans h₂.1 (le_of_lt hlt_succ))) hle
            · exact lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_of_lt hpred_lt) hi₂j₁)
                (h₁.2.1 q hq')) hle
          · simp only [hj, ↓reduceIte] at hp
            rcases diffIs_lower_bound r₁ ((i₂, j₂) :: r₂) hp with ⟨q, hq, hle⟩
            exact lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_of_lt hpred_lt) hi₂j₁)
              (h₁.2.1 q hq)) hle
        · simp only [hi, ↓reduceIte]
          exact hrest_can
termination_by l₁ l₂ => l₁.length + l₂.length

/-- Semantic correctness of `diffIs` on canonical interval lists:
`semIs (diffIs l₁ l₂) = semIs l₁ \ semIs l₂` (Section 4.1). -/
public theorem semIs_diffIs {α : Type*} [LinearOrder α] [SuccOrder α] [PredOrder α] :
    ∀ {l₁ l₂ : IntervalList α},
      Canonical l₁ → Canonical l₂ →
      semIs (diffIs l₁ l₂) = semIs l₁ \ semIs l₂
  | [], _, _, _ => by simp [diffIs, semIs]
  | (i₁, j₁) :: r₁, [], _, _ => by simp [diffIs, semIs]
  | (i₁, j₁) :: r₁, (i₂, j₂) :: r₂, h₁, h₂ => by
    unfold diffIs
    dsimp only
    by_cases hlt1 : j₁ < i₂
    · simp only [hlt1, ↓reduceIte]
      have hih := semIs_diffIs h₁.2.2 h₂
      ext e
      simp only [semIs, Set.mem_union, Set.mem_sdiff, hih]
      constructor
      · rintro (he | ⟨her1, hnot⟩)
        · refine ⟨Or.inl he, fun hmem ↦ ?_⟩
          exact not_lt_of_ge (le_trans (h₂.le_of_mem_semIs hmem) he.2) hlt1
        · exact ⟨Or.inr her1, hnot⟩
      · rintro ⟨he | her1, hnot⟩
        · exact Or.inl he
        · exact Or.inr ⟨her1, hnot⟩
    · simp only [hlt1, ↓reduceIte]
      by_cases hlt2 : j₂ < i₁
      · simp only [hlt2, ↓reduceIte]
        rw [semIs_diffIs h₁ h₂.2.2]
        ext e
        simp only [Set.mem_sdiff, semIs, Set.mem_union]
        constructor
        · rintro ⟨he1, hnot2⟩
          refine ⟨he1, ?_⟩
          rintro (hIcc | hr2)
          · exact not_lt_of_ge (le_trans (h₁.le_of_mem_semIs he1) hIcc.2) hlt2
          · exact hnot2 hr2
        · rintro ⟨he1, hnot⟩
          exact ⟨he1, fun hr2 ↦ hnot (Or.inr hr2)⟩
      · simp only [hlt2, ↓reduceIte]
        have hi₂j₁ : i₂ ≤ j₁ := le_of_not_gt hlt1
        have hi₁j₂ : i₁ ≤ j₂ := le_of_not_gt hlt2
        by_cases hj : j₂ < j₁
        · have hnotMax : ¬ IsMax j₂ := not_isMax_of_lt hj
          have hcan' : Canonical ((Order.succ j₂, j₁) :: r₁) :=
            ⟨Order.succ_le_of_lt hj, h₁.2.1, h₁.2.2⟩
          have hih := semIs_diffIs hcan' h₂.2.2
          by_cases hi : i₁ < i₂
          · have hnotMin : ¬ IsMin i₂ := not_isMin_of_lt hi
            simp only [hj, hi, ↓reduceIte]
            ext e
            simp only [semIs, Set.mem_union, Set.mem_sdiff, hih]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩ | her1, hnotr2⟩)
              · have he_lt : e < i₂ := lt_of_le_of_lt h2 (Order.pred_lt_of_not_isMin hnotMin)
                refine ⟨Or.inl ⟨h1, le_trans (le_of_lt he_lt) hi₂j₁⟩, ?_⟩
                rintro (hIcc | hr2)
                · exact not_lt_of_ge hIcc.1 he_lt
                · exact not_lt_of_ge (le_trans (le_of_lt he_lt) h₂.1) (h₂.lt_of_mem_semIs hr2)
              · have hj2_lt : j₂ < e := (Order.succ_le_iff_of_not_isMax hnotMax).mp h1
                refine ⟨Or.inl ⟨le_trans hi₁j₂ (le_of_lt hj2_lt), h2⟩, ?_⟩
                rintro (hIcc | hr2)
                · exact not_lt_of_ge hIcc.2 hj2_lt
                · exact hnotr2 hr2
              · refine ⟨Or.inr her1, ?_⟩
                rintro (hIcc | hr2)
                · exact not_lt_of_ge (le_trans hIcc.2 (le_of_lt hj)) (h₁.lt_of_mem_semIs her1)
                · exact hnotr2 hr2
            · rintro ⟨⟨h1, h2⟩ | her1, hnot⟩
              · have hnotIcc : ¬ (i₂ ≤ e ∧ e ≤ j₂) := fun h ↦ hnot (Or.inl h)
                have hnotr2 : e ∉ semIs r₂ := fun h ↦ hnot (Or.inr h)
                by_cases hei2 : e < i₂
                · exact Or.inl ⟨h1, Order.le_pred_of_lt hei2⟩
                · have hj2e : j₂ < e := by
                    by_contra hle
                    exact hnotIcc ⟨le_of_not_gt hei2, le_of_not_gt hle⟩
                  exact Or.inr ⟨Or.inl ⟨Order.succ_le_of_lt hj2e, h2⟩, hnotr2⟩
              · exact Or.inr ⟨Or.inr her1, fun hr2 ↦ hnot (Or.inr hr2)⟩
          · simp only [hj, hi, ↓reduceIte]
            have hi₂i₁ : i₂ ≤ i₁ := le_of_not_gt hi
            ext e
            simp only [hih, semIs, Set.mem_union, Set.mem_sdiff]
            constructor
            · rintro ⟨⟨h1, h2⟩ | her1, hnotr2⟩
              · have hj2_lt : j₂ < e := (Order.succ_le_iff_of_not_isMax hnotMax).mp h1
                refine ⟨Or.inl ⟨le_trans hi₁j₂ (le_of_lt hj2_lt), h2⟩, ?_⟩
                rintro (hIcc | hr2)
                · exact not_lt_of_ge hIcc.2 hj2_lt
                · exact hnotr2 hr2
              · refine ⟨Or.inr her1, ?_⟩
                rintro (hIcc | hr2)
                · exact not_lt_of_ge (le_trans hIcc.2 (le_of_lt hj)) (h₁.lt_of_mem_semIs her1)
                · exact hnotr2 hr2
            · rintro ⟨⟨h1, h2⟩ | her1, hnot⟩
              · have hnotIcc : ¬ (i₂ ≤ e ∧ e ≤ j₂) := fun h ↦ hnot (Or.inl h)
                have hj2e : j₂ < e := by
                  by_contra hle
                  exact hnotIcc ⟨le_trans hi₂i₁ h1, le_of_not_gt hle⟩
                exact ⟨Or.inl ⟨Order.succ_le_of_lt hj2e, h2⟩, fun hr2 ↦ hnot (Or.inr hr2)⟩
              · exact ⟨Or.inr her1, fun hr2 ↦ hnot (Or.inr hr2)⟩
        · have hj₁j₂ : j₁ ≤ j₂ := le_of_not_gt hj
          have hih := semIs_diffIs h₁.2.2 h₂
          by_cases hi : i₁ < i₂
          · have hnotMin : ¬ IsMin i₂ := not_isMin_of_lt hi
            simp only [hj, hi, ↓reduceIte]
            ext e
            simp only [semIs, Set.mem_union, Set.mem_sdiff, hih]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨her1, hnot⟩)
              · have he_lt : e < i₂ := lt_of_le_of_lt h2 (Order.pred_lt_of_not_isMin hnotMin)
                refine ⟨Or.inl ⟨h1, le_trans (le_of_lt he_lt) hi₂j₁⟩, ?_⟩
                rintro (hIcc | hr2)
                · exact not_lt_of_ge hIcc.1 he_lt
                · exact not_lt_of_ge (le_trans (le_of_lt he_lt) h₂.1) (h₂.lt_of_mem_semIs hr2)
              · exact ⟨Or.inr her1, hnot⟩
            · rintro ⟨⟨h1, h2⟩ | her1, hnot⟩
              · have he_lt : e < i₂ := by
                  by_contra hge
                  exact hnot (Or.inl ⟨le_of_not_gt hge, le_trans h2 hj₁j₂⟩)
                exact Or.inl ⟨h1, Order.le_pred_of_lt he_lt⟩
              · exact Or.inr ⟨her1, hnot⟩
          · simp only [hj, hi, ↓reduceIte]
            have hi₂i₁ : i₂ ≤ i₁ := le_of_not_gt hi
            ext e
            simp only [hih, semIs, Set.mem_union, Set.mem_sdiff]
            constructor
            · rintro ⟨her1, hnot⟩
              exact ⟨Or.inr her1, hnot⟩
            · rintro ⟨⟨h1, h2⟩ | her1, hnot⟩
              · exact False.elim (hnot (Or.inl ⟨le_trans hi₂i₁ h1, le_trans h2 hj₁j₂⟩))
              · exact ⟨her1, hnot⟩
termination_by l₁ l₂ => l₁.length + l₂.length

/-! ## Concrete Verification of Section 4.1 Example -/

/-- Verification of the paper's interval difference example (Section 4.1):
`diffIs [(1, 5)] [(3, 4)] = [(1, 2), (5, 5)]`. -/
public theorem diffIs_example_paper :
    diffIs (α := ℤ) [(1, 5)] [(3, 4)] = [(1, 2), (5, 5)] := by
  simp [diffIs]

/-- Verification of `intersectIs` and `nemptyIs` on canonical integer interval lists. -/
public theorem intersectIs_example :
    intersectIs (α := ℤ) [(1, 5), (8, 12)] [(3, 9)] = [(3, 5), (8, 9)] ∧
    nemptyIs (α := ℤ) [(3, 5), (8, 9)] = true := by
  simp [intersectIs, nemptyIs, emptyIs]

end Papers.arxiv_2504_07203
