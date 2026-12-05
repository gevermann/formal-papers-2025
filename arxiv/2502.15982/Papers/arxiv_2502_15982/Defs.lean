module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Boundary

import Mathlib.Order.KonigLemma
import Mathlib.Order.Lattice.Nat

/-!
# Game Definitions and Hunting Numbers (`arXiv:2502.15982`, Section 2)

Formalizes the Hunters and Rabbit game on symmetric graphs with optional loops (`Digraph V` with
`D.IsSymmetric`, embedding simple graphs via `SimpleGraph.toDigraph`), rabbit territories,
winning and bounded-time strategies, finite and infinite escape walks (including the König's
infinity lemma equivalence), restricted/unrestricted/bounded hunting numbers, and exact hunting
numbers for complete graphs `K_n` and looped complete graphs `K_n^\circ`.
-/

public section

namespace Papers.arxiv_2502_15982

/-! ### Section 1: Rabbit Territory, Winning Strategies, and Escape Walks -/

/-- Rabbit territory `R_t` (0-indexed: `t = 0` corresponds to round 1 in the paper) for initial
allowed positions `S` and hunter strategy `W` on `D`. -/
def rabbitTerritory {V : Type*} (D : Digraph V) (S : Set V) (W : ℕ → Set V) : ℕ → Set V
  | 0 => S \ W 0
  | t + 1 => D.outImage (rabbitTerritory D S W t) \ W (t + 1)

@[simp]
lemma rabbitTerritory_zero {V : Type*} (D : Digraph V) (S : Set V) (W : ℕ → Set V) :
    rabbitTerritory D S W 0 = S \ W 0 := by rfl

@[simp]
lemma rabbitTerritory_succ {V : Type*} (D : Digraph V) (S : Set V) (W : ℕ → Set V) (t : ℕ) :
    rabbitTerritory D S W (t + 1) = D.outImage (rabbitTerritory D S W t) \ W (t + 1) := by rfl

lemma rabbitTerritory_mono_start {V : Type*} (D : Digraph V) {S₁ S₂ : Set V} (hS : S₁ ⊆ S₂)
    (W : ℕ → Set V) (t : ℕ) :
    rabbitTerritory D S₁ W t ⊆ rabbitTerritory D S₂ W t := by
  induction t with
  | zero => exact Set.sdiff_subset_sdiff_left hS
  | succ t ih => exact Set.sdiff_subset_sdiff_left (D.outImage_mono ih)

lemma rabbitTerritory_mono_digraph {V : Type*} {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂)
    (S : Set V) (W : ℕ → Set V) (t : ℕ) :
    rabbitTerritory D₁ S W t ⊆ rabbitTerritory D₂ S W t := by
  induction t with
  | zero => exact Set.Subset.rfl
  | succ t ih =>
    refine Set.sdiff_subset_sdiff_left ?_
    rintro y ⟨x, hx, hadj⟩
    exact ⟨x, ih hx, hD hadj⟩

lemma rabbitTerritory_empty_succ {V : Type*} {D : Digraph V} {S : Set V} {W : ℕ → Set V}
    {t : ℕ} (h : rabbitTerritory D S W t = ∅) :
    rabbitTerritory D S W (t + 1) = ∅ := by
  simp [rabbitTerritory_succ, h]

lemma rabbitTerritory_empty_of_le {V : Type*} {D : Digraph V} {S : Set V} {W : ℕ → Set V}
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h : rabbitTerritory D S W t₁ = ∅) :
    rabbitTerritory D S W t₂ = ∅ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using h
  | succ d ih => exact rabbitTerritory_empty_succ (ih (Nat.le_add_right t₁ d))

lemma rabbitTerritory_eq_of_agree {V : Type*} (D : Digraph V) (S : Set V)
    {W₁ W₂ : ℕ → Set V} {t : ℕ} (h : ∀ s ≤ t, W₁ s = W₂ s) :
    rabbitTerritory D S W₁ t = rabbitTerritory D S W₂ t := by
  induction t with
  | zero => simp [h 0 le_rfl]
  | succ t ih =>
    simp [rabbitTerritory_succ, ih (fun s hs ↦ h s (Nat.le_succ_of_le hs)), h (t + 1) le_rfl]

/-- Predicate that a hunter strategy `W` uses at most `k` shots at every round. -/
def StrategyUses {V : Type*} (W : ℕ → Set V) (k : ℕ) : Prop :=
  ∀ t : ℕ, (W t).Finite ∧ (W t).ncard ≤ k

lemma strategyUses_iff {V : Type*} {W : ℕ → Set V} {k : ℕ} :
    StrategyUses W k ↔ ∀ t : ℕ, (W t).Finite ∧ (W t).ncard ≤ k := by rfl

lemma StrategyUses.mono {V : Type*} {W : ℕ → Set V} {k₁ k₂ : ℕ}
    (h : StrategyUses W k₁) (hle : k₁ ≤ k₂) : StrategyUses W k₂ :=
  fun t ↦ ⟨(h t).1, (h t).2.trans hle⟩

lemma strategyUses_of_finite {V : Type*} [Finite V] {W : ℕ → Set V} {k : ℕ} :
    StrategyUses W k ↔ ∀ t : ℕ, (W t).ncard ≤ k :=
  ⟨fun h t ↦ (h t).2, fun h t ↦ ⟨Set.toFinite _, h t⟩⟩

/-- Predicate that strategy `W` catches any rabbit starting in `S` in finitely many rounds. -/
def IsWinningStrategy {V : Type*} (D : Digraph V) (S : Set V) (W : ℕ → Set V) : Prop :=
  ∃ T : ℕ, rabbitTerritory D S W T = ∅

lemma isWinningStrategy_iff {V : Type*} {D : Digraph V} {S : Set V} {W : ℕ → Set V} :
    IsWinningStrategy D S W ↔ ∃ T : ℕ, rabbitTerritory D S W T = ∅ := by rfl

lemma exists_winning_strategy_finite_iff {V : Type*} (D : Digraph V) (S : Set V) (k : ℕ) :
    (∃ W : ℕ → Set V, StrategyUses W k ∧ IsWinningStrategy D S W) ↔
      ∃ (T : ℕ) (W : ℕ → Set V),
        (∀ t ≤ T, (W t).Finite ∧ (W t).ncard ≤ k) ∧ rabbitTerritory D S W T = ∅ := by
  constructor
  · rintro ⟨W, hW, T, hT⟩
    exact ⟨T, W, fun t _ ↦ hW t, hT⟩
  · rintro ⟨T, W, hW, hT⟩
    refine ⟨fun t ↦ if t ≤ T then W t else ∅, fun t ↦ ?_, T, ?_⟩
    · by_cases ht : t ≤ T
      · simp [ht, hW t ht]
      · simp [ht]
    · rw [← hT]
      refine rabbitTerritory_eq_of_agree D S fun s hs ↦ ?_
      simp [hs]

/-- Existence of a winning strategy with at most `k` hunters finishing within `l` rounds
(`l ≥ 1`, 0-indexed rounds `0, ..., l - 1`). -/
def IsBoundedWinningStrategy {V : Type*} (D : Digraph V) (S : Set V) (k l : ℕ) : Prop :=
  ∃ W : ℕ → Set V,
    (∀ t < l, (W t).Finite ∧ (W t).ncard ≤ k) ∧ ∃ t < l, rabbitTerritory D S W t = ∅

lemma isBoundedWinningStrategy_iff {V : Type*} {D : Digraph V} {S : Set V} {k l : ℕ} :
    IsBoundedWinningStrategy D S k l ↔
      ∃ W : ℕ → Set V,
        (∀ t < l, (W t).Finite ∧ (W t).ncard ≤ k) ∧ ∃ t < l, rabbitTerritory D S W t = ∅ := by
  rfl

lemma isBoundedWinningStrategy_iff_last {V : Type*} {D : Digraph V} {S : Set V}
    {k l : ℕ} (hl : 1 ≤ l) :
    IsBoundedWinningStrategy D S k l ↔
      ∃ W : ℕ → Set V,
        (∀ t < l, (W t).Finite ∧ (W t).ncard ≤ k) ∧ rabbitTerritory D S W (l - 1) = ∅ := by
  constructor
  · rintro ⟨W, hW, t, ht, hR⟩
    exact ⟨W, hW, rabbitTerritory_empty_of_le (Nat.le_pred_of_lt ht) hR⟩
  · rintro ⟨W, hW, hR⟩
    exact ⟨W, hW, l - 1, Nat.sub_lt hl one_pos, hR⟩

lemma isBoundedWinningStrategy_mono_time {V : Type*} {D : Digraph V} {S : Set V}
    {k l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) (h : IsBoundedWinningStrategy D S k l₁) :
    IsBoundedWinningStrategy D S k l₂ := by
  rcases h with ⟨W, hW, t, ht, hR⟩
  refine ⟨fun s ↦ if s < l₁ then W s else ∅, fun s hs ↦ ?_, t, lt_of_lt_of_le ht hle, ?_⟩
  · by_cases hs1 : s < l₁
    · simp [hs1, hW s hs1]
    · simp [hs1]
  · rw [← hR]
    exact rabbitTerritory_eq_of_agree D S fun s hs ↦ by
      simp [lt_of_le_of_lt hs ht]

lemma isBoundedWinningStrategy_mono_hunters {V : Type*} {D : Digraph V} {S : Set V}
    {k₁ k₂ l : ℕ} (hle : k₁ ≤ k₂) (h : IsBoundedWinningStrategy D S k₁ l) :
    IsBoundedWinningStrategy D S k₂ l := by
  rcases h with ⟨W, hW, t, ht, hR⟩
  exact ⟨W, fun s hs ↦ ⟨(hW s hs).1, (hW s hs).2.trans hle⟩, t, ht, hR⟩

lemma IsBoundedWinningStrategy.to_unbounded {V : Type*} {D : Digraph V} {S : Set V}
    {k l : ℕ} (h : IsBoundedWinningStrategy D S k l) :
    ∃ W : ℕ → Set V, StrategyUses W k ∧ IsWinningStrategy D S W := by
  rcases h with ⟨W, hW, t, ht, hR⟩
  refine ⟨fun s ↦ if s < l then W s else ∅, fun s ↦ ?_, t, ?_⟩
  · by_cases hs : s < l
    · simp [hs, hW s hs]
    · simp [hs]
  · rw [← hR]
    exact rabbitTerritory_eq_of_agree D S fun s hs ↦ by
      simp [lt_of_le_of_lt hs ht]

/-- A finite walk `(v 0, ..., v T)` starting in `S` and avoiding `W t` for all `t ≤ T`. -/
def IsFiniteEscapeWalk {V : Type*} (D : Digraph V) (S : Set V) (W : ℕ → Set V)
    (T : ℕ) (v : ℕ → V) : Prop :=
  v 0 ∈ S ∧ (∀ t ≤ T, v t ∉ W t) ∧ (∀ t < T, D.Adj (v t) (v (t + 1)))

lemma isFiniteEscapeWalk_iff {V : Type*} {D : Digraph V} {S : Set V} {W : ℕ → Set V}
    {T : ℕ} {v : ℕ → V} :
    IsFiniteEscapeWalk D S W T v ↔
      v 0 ∈ S ∧ (∀ t ≤ T, v t ∉ W t) ∧ (∀ t < T, D.Adj (v t) (v (t + 1))) := by rfl

theorem mem_rabbitTerritory_iff_exists_finiteEscapeWalk {V : Type*} (D : Digraph V)
    (S : Set V) (W : ℕ → Set V) (T : ℕ) (x : V) :
    x ∈ rabbitTerritory D S W T ↔
      ∃ v : ℕ → V, IsFiniteEscapeWalk D S W T v ∧ v T = x := by
  induction T generalizing x with
  | zero =>
    simp only [rabbitTerritory_zero, Set.mem_sdiff, isFiniteEscapeWalk_iff]
    constructor
    · rintro ⟨hxS, hxW⟩
      exact ⟨fun _ ↦ x, ⟨hxS, fun t ht ↦ Nat.le_zero.mp ht ▸ hxW,
        fun t ht ↦ (Nat.not_lt_zero t ht).elim⟩, rfl⟩
    · rintro ⟨v, ⟨hv0, hvW, _⟩, rfl⟩
      exact ⟨hv0, hvW 0 le_rfl⟩
  | succ T ih =>
    simp only [rabbitTerritory_succ, Set.mem_sdiff, Digraph.mem_outImage_iff]
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hxW⟩
      obtain ⟨v, ⟨hv0, hvW, hvA⟩, rfl⟩ := (ih y).mp hy
      let v' : ℕ → V := fun t ↦ if t ≤ T then v t else x
      refine ⟨v', ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩, ?_⟩
      · simp [v', hv0]
      · by_cases htT : t ≤ T
        · simp [v', htT, hvW t htT]
        · obtain rfl : t = T + 1 := by omega
          simpa [v', htT] using hxW
      · by_cases ht1 : t + 1 ≤ T
        · have htT : t ≤ T := by omega
          simp [v', htT, ht1, hvA t (by omega)]
        · obtain rfl : t = T := by omega
          simpa [v'] using hyx
      · simp [v']
    · rintro ⟨v, ⟨hv0, hvW, hvA⟩, rfl⟩
      refine ⟨⟨v T, (ih (v T)).mpr ⟨v, ⟨hv0, fun t ht ↦ hvW t (by omega),
        fun t ht ↦ hvA t (by omega)⟩, rfl⟩, hvA T (lt_add_one T)⟩, hvW (T + 1) le_rfl⟩

theorem rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk {V : Type*} (D : Digraph V)
    (S : Set V) (W : ℕ → Set V) (T : ℕ) :
    (rabbitTerritory D S W T).Nonempty ↔
      ∃ v : ℕ → V, IsFiniteEscapeWalk D S W T v := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨v, hv, _⟩ := (mem_rabbitTerritory_iff_exists_finiteEscapeWalk D S W T x).mp hx
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v T, (mem_rabbitTerritory_iff_exists_finiteEscapeWalk D S W T (v T)).mpr ⟨v, hv, rfl⟩⟩

/-- Infinite escape walk of the rabbit surviving hunter strategy `W`. -/
def IsEscapeWalk {V : Type*} (D : Digraph V) (S : Set V) (W : ℕ → Set V)
    (v : ℕ → V) : Prop :=
  v 0 ∈ S ∧ (∀ t : ℕ, v t ∉ W t) ∧ (∀ t : ℕ, D.Adj (v t) (v (t + 1)))

lemma isEscapeWalk_iff {V : Type*} {D : Digraph V} {S : Set V} {W : ℕ → Set V} {v : ℕ → V} :
    IsEscapeWalk D S W v ↔
      v 0 ∈ S ∧ (∀ t : ℕ, v t ∉ W t) ∧ (∀ t : ℕ, D.Adj (v t) (v (t + 1))) := by rfl

/-- Characterization (`mainTCS.tex`, Section 2): on any finite graph, a strategy `W` fails to
be winning if and only if there exists an infinite escape walk of the rabbit (by König's infinity
lemma). -/
theorem not_isWinningStrategy_iff_exists_escapeWalk {V : Type*} [Finite V] (D : Digraph V)
    (S : Set V) (W : ℕ → Set V) :
    ¬ IsWinningStrategy D S W ↔ ∃ v : ℕ → V, IsEscapeWalk D S W v := by
  constructor
  · intro hnot
    simp only [IsWinningStrategy, not_exists, ← Set.nonempty_iff_ne_empty] at hnot
    let α : ℕ → Type _ := fun n ↦
      { u : Fin (n + 1) → V //
        u 0 ∈ S ∧ (∀ t : Fin (n + 1), u t ∉ W t.1) ∧
          (∀ t : Fin n, D.Adj (u t.castSucc) (u t.succ)) }
    have : ∀ n, Finite (α n) := fun _ ↦ Subtype.finite
    have : ∀ n, Nonempty (α n) := fun n ↦ by
      obtain ⟨v, hv0, hvW, hvA⟩ :=
        (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk D S W n).mp (hnot n)
      exact ⟨⟨fun t ↦ v t.1, hv0, fun t ↦ hvW t.1 (Nat.lt_succ_iff.mp t.2),
        fun t ↦ hvA t.1 t.2⟩⟩
    let π : {i j : ℕ} → (i ≤ j) → α j → α i := fun {i j} hij u ↦
      ⟨fun t ↦ u.1 ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.add_le_add_right hij 1)⟩,
        u.2.1, fun t ↦ u.2.2.1 ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.add_le_add_right hij 1)⟩,
        fun t ↦ u.2.2.2 ⟨t.1, Nat.lt_of_lt_of_le t.2 hij⟩⟩
    obtain ⟨seq, hseq⟩ := exists_seq_forall_proj_of_forall_finite π
      (fun _ _ ↦ Subtype.ext rfl) (fun _ _ _ _ _ _ ↦ Subtype.ext rfl)
      (fun _ _ ↦ Set.toFinite _)
    refine ⟨fun t ↦ (seq t).1 ⟨t, lt_add_one t⟩, (seq 0).2.1,
      fun t ↦ (seq t).2.2.1 ⟨t, lt_add_one t⟩, fun t ↦ ?_⟩
    have hcompat : π (Nat.le_succ t) (seq (t + 1)) = seq t := hseq (Nat.le_succ t)
    have hval := congrArg (fun a : α t ↦ a.1 ⟨t, lt_add_one t⟩) hcompat
    dsimp only [π] at hval
    dsimp only
    rw [← hval]
    exact (seq (t + 1)).2.2.2 ⟨t, lt_add_one t⟩
  · rintro ⟨v, hv0, hvW, hvA⟩ ⟨T, hT⟩
    have hne : (rabbitTerritory D S W T).Nonempty :=
      (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk D S W T).mpr
        ⟨v, hv0, fun t _ ↦ hvW t, fun t _ ↦ hvA t⟩
    rw [hT] at hne
    exact Set.not_nonempty_empty hne

/-! ### Section 2: Hunting Numbers -/

private lemma exists_winning_strategy_univ {V : Type*} [Finite V] (D : Digraph V) (S : Set V) :
    ∃ k : ℕ, ∃ W : ℕ → Set V, StrategyUses W k ∧ IsWinningStrategy D S W := by
  refine ⟨Nat.card V, fun _ ↦ Set.univ, fun _ ↦ ⟨Set.toFinite _, by simp⟩, 0, ?_⟩
  simp

private lemma exists_bounded_winning_strategy_univ {V : Type*} [Finite V] (D : Digraph V)
    (S : Set V) {l : ℕ} (hl : 1 ≤ l) :
    ∃ k : ℕ, IsBoundedWinningStrategy D S k l := by
  refine ⟨Nat.card V, fun _ ↦ Set.univ, fun _ _ ↦ ⟨Set.toFinite _, by simp⟩, 0, hl, ?_⟩
  simp

/-- Minimum number of hunters needed to catch a rabbit starting in `S` on finite graph `D`. -/
noncomputable def restrictedHuntingNumber {V : Type*} [Finite V] (D : Digraph V) (S : Set V) :
    ℕ :=
  let _ := Classical.decPred fun k ↦ ∃ W : ℕ → Set V, StrategyUses W k ∧ IsWinningStrategy D S W
  Nat.find (exists_winning_strategy_univ D S)

/-- Minimum number of hunters needed to catch a rabbit starting anywhere on finite graph `D`. -/
noncomputable def huntingNumber {V : Type*} [Finite V] (D : Digraph V) : ℕ :=
  restrictedHuntingNumber D Set.univ

/-- Minimum number of hunters needed to catch a rabbit on `D` within time limit `l` (`1 ≤ l`). -/
noncomputable def boundedHuntingNumber {V : Type*} [Finite V] (D : Digraph V) (l : ℕ) : ℕ :=
  let _ := Classical.decPred fun k ↦ IsBoundedWinningStrategy D Set.univ k l
  if hl : 1 ≤ l then Nat.find (exists_bounded_winning_strategy_univ D Set.univ hl) else 0

lemma restrictedHuntingNumber_le_iff {V : Type*} [Finite V] (D : Digraph V) (S : Set V)
    (k : ℕ) :
    restrictedHuntingNumber D S ≤ k ↔
      ∃ W : ℕ → Set V, StrategyUses W k ∧ IsWinningStrategy D S W := by
  classical
  constructor
  · intro hle
    obtain ⟨W, hW, hwin⟩ := Nat.find_spec (exists_winning_strategy_univ D S)
    exact ⟨W, hW.mono hle, hwin⟩
  · intro h
    exact Nat.find_le h

lemma le_restrictedHuntingNumber_iff {V : Type*} [Finite V] (D : Digraph V) (S : Set V)
    (k : ℕ) :
    k ≤ restrictedHuntingNumber D S ↔
      ∀ m < k, ¬ ∃ W : ℕ → Set V, StrategyUses W m ∧ IsWinningStrategy D S W := by
  classical
  exact Nat.le_find_iff (exists_winning_strategy_univ D S) k

lemma huntingNumber_eq_restrictedHuntingNumber {V : Type*} [Finite V] (D : Digraph V) :
    huntingNumber D = restrictedHuntingNumber D Set.univ := by rfl

lemma huntingNumber_le_iff {V : Type*} [Finite V] (D : Digraph V) (k : ℕ) :
    huntingNumber D ≤ k ↔
      ∃ W : ℕ → Set V, StrategyUses W k ∧ IsWinningStrategy D Set.univ W :=
  restrictedHuntingNumber_le_iff D Set.univ k

lemma le_huntingNumber_iff {V : Type*} [Finite V] (D : Digraph V) (k : ℕ) :
    k ≤ huntingNumber D ↔
      ∀ m < k, ¬ ∃ W : ℕ → Set V, StrategyUses W m ∧ IsWinningStrategy D Set.univ W :=
  le_restrictedHuntingNumber_iff D Set.univ k

lemma boundedHuntingNumber_le_iff {V : Type*} [Finite V] (D : Digraph V) {l : ℕ} (hl : 1 ≤ l)
    (k : ℕ) :
    boundedHuntingNumber D l ≤ k ↔ IsBoundedWinningStrategy D Set.univ k l := by
  classical
  simp only [boundedHuntingNumber, hl, ↓reduceDIte]
  constructor
  · intro hle
    have hspec : IsBoundedWinningStrategy D Set.univ
        (Nat.find (exists_bounded_winning_strategy_univ D Set.univ hl)) l :=
      Nat.find_spec (exists_bounded_winning_strategy_univ D Set.univ hl)
    exact isBoundedWinningStrategy_mono_hunters hle hspec
  · intro h
    exact Nat.find_le h

lemma le_boundedHuntingNumber_iff {V : Type*} [Finite V] (D : Digraph V) {l : ℕ} (hl : 1 ≤ l)
    (k : ℕ) :
    k ≤ boundedHuntingNumber D l ↔ ∀ m < k, ¬ IsBoundedWinningStrategy D Set.univ m l := by
  classical
  simp only [boundedHuntingNumber, hl, ↓reduceDIte]
  exact Nat.le_find_iff (exists_bounded_winning_strategy_univ D Set.univ hl) k

lemma boundedHuntingNumber_antitone {V : Type*} [Finite V] (D : Digraph V)
    {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hle : l₁ ≤ l₂) :
    boundedHuntingNumber D l₂ ≤ boundedHuntingNumber D l₁ := by
  rw [boundedHuntingNumber_le_iff D (hl₁.trans hle)]
  have h1 : IsBoundedWinningStrategy D Set.univ (boundedHuntingNumber D l₁) l₁ :=
    (boundedHuntingNumber_le_iff D hl₁ _).mp le_rfl
  exact isBoundedWinningStrategy_mono_time hle h1

lemma huntingNumber_le_boundedHuntingNumber {V : Type*} [Finite V] (D : Digraph V)
    {l : ℕ} (hl : 1 ≤ l) :
    huntingNumber D ≤ boundedHuntingNumber D l := by
  rw [huntingNumber_le_iff]
  have h1 : IsBoundedWinningStrategy D Set.univ (boundedHuntingNumber D l) l :=
    (boundedHuntingNumber_le_iff D hl _).mp le_rfl
  exact h1.to_unbounded

lemma restrictedHuntingNumber_le_start_ncard {V : Type*} [Finite V] (D : Digraph V) (S : Set V) :
    restrictedHuntingNumber D S ≤ S.ncard := by
  rw [restrictedHuntingNumber_le_iff]
  refine ⟨fun _ ↦ S, fun _ ↦ ⟨Set.toFinite S, le_rfl⟩, 0, ?_⟩
  simp

lemma restrictedHuntingNumber_le_card {V : Type*} [Finite V] (D : Digraph V) (S : Set V) :
    restrictedHuntingNumber D S ≤ Nat.card V := by
  have hsub : S.ncard ≤ (Set.univ : Set V).ncard :=
    Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
  simpa using (restrictedHuntingNumber_le_start_ncard D S).trans hsub

lemma huntingNumber_le_card {V : Type*} [Finite V] (D : Digraph V) :
    huntingNumber D ≤ Nat.card V :=
  restrictedHuntingNumber_le_card D Set.univ

lemma boundedHuntingNumber_one {V : Type*} [Finite V] (D : Digraph V) :
    boundedHuntingNumber D 1 = Nat.card V := by
  refine le_antisymm ?_ ?_
  · rw [boundedHuntingNumber_le_iff D le_rfl]
    exact ⟨fun _ ↦ Set.univ, fun _ _ ↦ ⟨Set.toFinite _, by simp⟩, 0, one_pos, by simp⟩
  · rw [le_boundedHuntingNumber_iff D le_rfl]
    intro m hm ⟨W, hW, t, ht, hR⟩
    obtain rfl : t = 0 := by omega
    have hW0 : W 0 = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      by_contra hx
      have hxR : x ∈ rabbitTerritory D Set.univ W 0 := ⟨Set.mem_univ _, hx⟩
      rw [hR] at hxR
      exact hxR
    have hle := (hW 0 one_pos).2
    rw [hW0, Set.ncard_univ] at hle
    omega

lemma restrictedHuntingNumber_mono_start {V : Type*} [Finite V] (D : Digraph V)
    {S₁ S₂ : Set V} (hS : S₁ ⊆ S₂) :
    restrictedHuntingNumber D S₁ ≤ restrictedHuntingNumber D S₂ := by
  rw [restrictedHuntingNumber_le_iff]
  obtain ⟨W, hW, T, hT⟩ := (restrictedHuntingNumber_le_iff D S₂ _).mp le_rfl
  exact ⟨W, hW, T, Set.subset_empty_iff.mp (hT ▸ rabbitTerritory_mono_start D hS W T)⟩

lemma restrictedHuntingNumber_mono_digraph {V : Type*} [Finite V] {D₁ D₂ : Digraph V}
    (hD : D₁ ≤ D₂) (S : Set V) :
    restrictedHuntingNumber D₁ S ≤ restrictedHuntingNumber D₂ S := by
  rw [restrictedHuntingNumber_le_iff]
  obtain ⟨W, hW, T, hT⟩ := (restrictedHuntingNumber_le_iff D₂ S _).mp le_rfl
  exact ⟨W, hW, T, Set.subset_empty_iff.mp (hT ▸ rabbitTerritory_mono_digraph hD S W T)⟩

lemma huntingNumber_mono {V : Type*} [Finite V] {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) :
    huntingNumber D₁ ≤ huntingNumber D₂ :=
  restrictedHuntingNumber_mono_digraph hD Set.univ

lemma rabbitTerritory_map_iso {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (S : Set V) (f : ℕ → Set V) (t : ℕ) :
    rabbitTerritory E (φ '' S) (fun s ↦ φ '' f s) t = φ '' rabbitTerritory D S f t := by
  induction t with
  | zero =>
    simp [rabbitTerritory_zero, Set.image_sdiff φ.injective]
  | succ t ih =>
    have himg : E.outImage (φ '' rabbitTerritory D S f t) =
        φ '' D.outImage (rabbitTerritory D S f t) := by
      ext y
      simp only [Digraph.mem_outImage_iff, Set.mem_image]
      constructor
      · rintro ⟨x', ⟨x, hx, rfl⟩, hadj⟩
        refine ⟨φ.symm y, ⟨x, hx, ?_⟩, φ.apply_symm_apply y⟩
        exact (φ.map_rel_iff).mp (by simpa using hadj)
      · rintro ⟨y₀, ⟨x, hx, hadj⟩, rfl⟩
        exact ⟨φ x, ⟨x, hx, rfl⟩, (φ.map_rel_iff).mpr hadj⟩
    simp [rabbitTerritory_succ, ih, himg, Set.image_sdiff φ.injective]

lemma restrictedHuntingNumber_congr_iso {V W : Type*} [Finite V] [Finite W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (S : Set V) :
    restrictedHuntingNumber E (φ '' S) = restrictedHuntingNumber D S := by
  refine le_antisymm ?_ ?_
  · rw [restrictedHuntingNumber_le_iff]
    obtain ⟨f, hf, T, hT⟩ := (restrictedHuntingNumber_le_iff D S _).mp le_rfl
    refine ⟨fun s ↦ φ '' f s, fun s ↦ ⟨(hf s).1.image _, ?_⟩, T, ?_⟩
    · rw [Set.ncard_image_of_injective _ φ.injective]; exact (hf s).2
    · rw [rabbitTerritory_map_iso, hT, Set.image_empty]
  · rw [restrictedHuntingNumber_le_iff]
    obtain ⟨g, hg, T, hT⟩ := (restrictedHuntingNumber_le_iff E (φ '' S) _).mp le_rfl
    have hpre : φ.symm '' (φ '' S) = S := by
      rw [← Set.image_comp]; ext x; simp
    refine ⟨fun s ↦ φ.symm '' g s, fun s ↦ ⟨(hg s).1.image _, ?_⟩, T, ?_⟩
    · rw [Set.ncard_image_of_injective _ φ.symm.injective]; exact (hg s).2
    · rw [← hpre, rabbitTerritory_map_iso φ.symm, hT, Set.image_empty]

lemma huntingNumber_congr_iso {V W : Type*} [Finite V] [Finite W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    huntingNumber E = huntingNumber D := by
  have huniv : φ '' (Set.univ : Set V) = Set.univ :=
    Set.image_univ.trans φ.toEquiv.range_eq_univ
  simpa [huntingNumber, huniv] using restrictedHuntingNumber_congr_iso φ Set.univ

lemma boundedHuntingNumber_congr_iso {V W : Type*} [Finite V] [Finite W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (l : ℕ) :
    boundedHuntingNumber E l = boundedHuntingNumber D l := by
  by_cases hl : 1 ≤ l
  · have huniv : φ '' (Set.univ : Set V) = Set.univ :=
      Set.image_univ.trans φ.toEquiv.range_eq_univ
    have huniv' : φ.symm '' (Set.univ : Set W) = Set.univ :=
      Set.image_univ.trans φ.symm.toEquiv.range_eq_univ
    refine le_antisymm ?_ ?_
    · rw [boundedHuntingNumber_le_iff E hl]
      obtain ⟨f, hf, t, ht, hT⟩ := (boundedHuntingNumber_le_iff D hl _).mp le_rfl
      refine ⟨fun s ↦ φ '' f s, fun s hs ↦ ⟨(hf s hs).1.image _, ?_⟩, t, ht, ?_⟩
      · rw [Set.ncard_image_of_injective _ φ.injective]; exact (hf s hs).2
      · rw [← huniv, rabbitTerritory_map_iso, hT, Set.image_empty]
    · rw [boundedHuntingNumber_le_iff D hl]
      obtain ⟨g, hg, t, ht, hT⟩ := (boundedHuntingNumber_le_iff E hl _).mp le_rfl
      refine ⟨fun s ↦ φ.symm '' g s, fun s hs ↦ ⟨(hg s hs).1.image _, ?_⟩, t, ht, ?_⟩
      · rw [Set.ncard_image_of_injective _ φ.symm.injective]; exact (hg s hs).2
      · rw [← huniv', rabbitTerritory_map_iso φ.symm, hT, Set.image_empty]
  · simp [boundedHuntingNumber, hl]

lemma le_huntingNumber_of_exists_escapeWalk {V : Type*} [Finite V] (D : Digraph V) {k : ℕ}
    (h : ∀ W : ℕ → Set V, StrategyUses W k → ∃ v : ℕ → V, IsEscapeWalk D Set.univ W v) :
    k + 1 ≤ huntingNumber D := by
  rw [le_huntingNumber_iff]
  intro m hm ⟨W, hW, hwin⟩
  obtain ⟨v, hv⟩ := h W (hW.mono (by omega))
  exact (not_isWinningStrategy_iff_exists_escapeWalk D Set.univ W).mpr ⟨v, hv⟩ hwin

lemma huntingNumber_completeLoopedGraph (n : ℕ) :
    huntingNumber (⊤ : Digraph (Fin n)) = n := by
  refine le_antisymm (by simpa using huntingNumber_le_card (⊤ : Digraph (Fin n))) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · suffices (n - 1) + 1 ≤ huntingNumber (⊤ : Digraph (Fin n)) by omega
    refine le_huntingNumber_of_exists_escapeWalk _ fun W hW ↦ ?_
    have hex : ∀ t : ℕ, ∃ v : Fin n, v ∉ W t := fun t ↦ by
      by_contra hnone
      push Not at hnone
      have hcard : (W t).ncard = n := by
        rw [Set.eq_univ_iff_forall.mpr hnone, Set.ncard_univ, Nat.card_fin]
      have hle := (hW t).2
      omega
    exact ⟨fun t ↦ Classical.choose (hex t), Set.mem_univ _,
      fun t ↦ Classical.choose_spec (hex t), fun _ ↦ trivial⟩

lemma huntingNumber_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    huntingNumber (⊤ : SimpleGraph (Fin n)).toDigraph = n - 1 := by
  refine le_antisymm ?_ ?_
  · rw [huntingNumber_le_iff]
    let v0 : Fin n := ⟨0, by omega⟩
    let S : Set (Fin n) := {v0}ᶜ
    have hScard : S.ncard = n - 1 := by
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
    refine ⟨fun _ ↦ S, fun _ ↦ ⟨Set.toFinite _, hScard.le⟩, 1, ?_⟩
    ext x
    simp only [rabbitTerritory_succ, rabbitTerritory_zero, Set.mem_sdiff, Set.mem_univ,
      true_and, Digraph.mem_outImage_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and, not_not, S]
    rintro ⟨y, hy, hadj⟩
    by_contra hx
    exact ((SimpleGraph.toDigraph_adj _ _ _).mp hadj) (hy.trans hx.symm)
  · have hge : (n - 2) + 1 ≤ huntingNumber (⊤ : SimpleGraph (Fin n)).toDigraph := by
      refine le_huntingNumber_of_exists_escapeWalk _ fun W hW ↦ ?_
      have hex2 : ∀ t : ℕ, ∃ a b : Fin n, a ≠ b ∧ a ∉ W t ∧ b ∉ W t := fun t ↦ by
        classical
        let F : Finset (Fin n) := Finset.univ.filter (· ∉ W t)
        have hFset : (F : Set (Fin n)) = (W t)ᶜ := by ext x; simp [F]
        have hcomp : (W t).ncard + (W t)ᶜ.ncard = n := by
          simpa [Nat.card_fin] using Set.ncard_add_ncard_compl (W t)
        have hFcard : 1 < F.card := by
          rw [← Set.ncard_coe_finset, hFset]
          have hle := (hW t).2
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hFcard
        exact ⟨a, b, hab, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
      choose a b hab haW hbW using hex2
      let v : ℕ → Fin n := Nat.rec (a 0) fun t prev ↦
        if prev = a (t + 1) then b (t + 1) else a (t + 1)
      have hv_ab : ∀ t, v t = a t ∨ v t = b t := fun t ↦ by
        cases t with
        | zero => exact Or.inl rfl
        | succ t =>
          by_cases h : v t = a (t + 1)
          · right; simp [v, h]
          · left; simp [v, h]
      have hv_ne : ∀ t, v t ≠ v (t + 1) := fun t ↦ by
        change v t ≠ if v t = a (t + 1) then b (t + 1) else a (t + 1)
        by_cases h : v t = a (t + 1)
        · simp [h, hab (t + 1)]
        · simp [h]
      refine ⟨v, Set.mem_univ _, fun t ↦ ?_, fun t ↦ ?_⟩
      · rcases hv_ab t with h | h <;> rw [h]
        · exact haW t
        · exact hbW t
      · exact (SimpleGraph.toDigraph_adj _ _ _).mpr (hv_ne t)
    omega

end Papers.arxiv_2502_15982
