module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bertram, "Online Metric TSP",
   arXiv:2504.17716, https://arxiv.org/abs/2504.17716. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2504_17716.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Lower-Bound Combinatorics (`ObtainedFrom`, Gap Regimes, and Claims 1–3)

Provides the unified combinatorial and backward-induction engine underlying both the generalized
$\Omega(\sqrt{n})$ lower bound (Section 4, Corollary `generalized-lb` & Theorem `known-lb`) and
the impossibility lower bound (Section 5 & Appendix A.2, Lemma `impossibility-lb` & Claims 1–3) in
Christian Bertram, *Online Metric TSP* (`arXiv:2504.17716`, `main.tex:397-423, 530-630`).

## Main definitions

- `ObtainedFrom`: partial-array extension relation $T_2$ obtained from $T_1$ (`main.tex:546`).
- `costDiff`: incremental cost $c(T_1, T_2) = c(T_2) - c(T_1)$ (`main.tex:547`).
- `fillRemaining` / `fillRemainingArray`: filling all empty cells of $T$ with $x$ (`main.tex:571`).
- `newCells` & `EpochTransition`: insertion of one epoch $U$ into $T_1$ (`main.tex:549-552`).
- `LowGaps` & `HighGaps`: gap regimes $\mathcal{L}$ and $\mathcal{H}$ (`main.tex:554`).

## Main results

- `costDiff_nonneg_of_obtainedFrom`: $c(T_1, T_2) \ge 0$ whenever $T_2$ extends $T_1$.
- `claim1_low_to_low`: generalized Claim 1 (adapted from Lemma 9, `main.tex:556-569`).
- `claim2_fillRemaining_ge`: generalized single-point Claim 2 (adapted from Lemma 10,
  `main.tex:573-580`, with the sharp `0 < occupiedCount T` hypothesis).
- `claim2_empty_counterexample`: exact counterexample showing Claim 2 fails at $T = \emptyset$.
- `claim2_fillRemaining_two_point`: two-point averaged Claim 2 for Corollary `generalized-lb`.
- `claim3_recurrence_min`: abstract backward induction for `Low(i)` / `High(i)`
  (`main.tex:595-627`).
- `claim3_trajectory_bound`: trajectory-level backward induction for a fixed algorithm's epoch
  sequence.
-/

public section

namespace Papers.arxiv_2504_17716

/-! ### Partial-Array Extensions, Incremental Cost, and Epoch Transitions (`main.tex:541-555`) -/

/-- `ObtainedFrom T₁ T₂` holds when `T₂` extends `T₁`: every cell occupied in `T₁` retains the
exact same element in `T₂` (`main.tex:546`). -/
@[expose] def ObtainedFrom {α : Type*} {n : ℕ} (T₁ T₂ : Fin n → Option α) : Prop :=
  ∀ (i : Fin n) (x : α), T₁ i = some x → T₂ i = some x

/-- Incremental cost $c(T_1, T_2) = c(T_2) - c(T_1)$ (`main.tex:547`). -/
def costDiff {M : Type*} [PseudoMetricSpace M] {n : ℕ} (T₁ T₂ : Fin n → Option M) : ℝ :=
  partialCost T₂ - partialCost T₁

/-- Formula for `costDiff`. -/
theorem costDiff_eq {M : Type*} [PseudoMetricSpace M] {n : ℕ} (T₁ T₂ : Fin n → Option M) :
    costDiff T₁ T₂ = partialCost T₂ - partialCost T₁ := by
  unfold costDiff; rfl

/-- Telescoping additivity of `costDiff`. -/
theorem costDiff_add {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (T₁ T₂ T₃ : Fin n → Option M) :
    costDiff T₁ T₂ + costDiff T₂ T₃ = costDiff T₁ T₃ := by
  rw [costDiff_eq, costDiff_eq, costDiff_eq]; ring

/-- Full array obtained by filling every empty cell of `T` with `x` (`main.tex:571`). -/
def fillRemainingArray {α : Type*} {n : ℕ} (T : Fin n → Option α) (x : α) : Fin n → α :=
  fun i ↦ match T i with
  | some y => y
  | none => x

/-- Partially filled (in fact full) array `(T + x)` obtained by filling every empty cell of `T`
with `x` (`main.tex:571`). -/
def fillRemaining {α : Type*} {n : ℕ} (T : Fin n → Option α) (x : α) : Fin n → Option α :=
  fun i ↦ some (fillRemainingArray T x i)

/-- Value of `fillRemainingArray` at an occupied cell. -/
theorem fillRemainingArray_of_some {α : Type*} {n : ℕ} {T : Fin n → Option α} {x y : α}
    {i : Fin n} (h : T i = some y) :
    fillRemainingArray T x i = y := by
  unfold fillRemainingArray; rw [h]

/-- Value of `fillRemainingArray` at an empty cell. -/
theorem fillRemainingArray_of_none {α : Type*} {n : ℕ} {T : Fin n → Option α} {x : α}
    {i : Fin n} (h : T i = none) :
    fillRemainingArray T x i = x := by
  unfold fillRemainingArray; rw [h]

/-- `fillRemaining T x` equals `fun i ↦ some (fillRemainingArray T x i)`. -/
theorem fillRemaining_apply {α : Type*} {n : ℕ} (T : Fin n → Option α) (x : α) (i : Fin n) :
    fillRemaining T x i = some (fillRemainingArray T x i) := by
  unfold fillRemaining; rfl

/-- `fillRemaining T x` is obtained from `T`. -/
theorem obtainedFrom_fillRemaining {α : Type*} {n : ℕ} (T : Fin n → Option α) (x : α) :
    ObtainedFrom T (fillRemaining T x) := by
  intro i y hy
  rw [fillRemaining_apply, fillRemainingArray_of_some hy]

/-- `partialCost (fillRemaining T x)` equals `arrayCost (fillRemainingArray T x)`. -/
theorem partialCost_fillRemaining {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (T : Fin n → Option M) (x : M) :
    partialCost (fillRemaining T x) = arrayCost (fillRemainingArray T x) := by
  have h : fillRemaining T x = fun i ↦ some (fillRemainingArray T x i) :=
    funext (fillRemaining_apply T x)
  rw [h, partialCost_some]

/-- Pointwise pair cost in a partially filled array `T` at index `i`. -/
private def pairTerm {M : Type*} [PseudoMetricSpace M] {n : ℕ} (T : Fin n → Option M)
    (i : Fin n) : ℝ :=
  if h : i.1 + 1 < n then
    match T i, T ⟨i.1 + 1, h⟩ with
    | some a, some b => dist a b
    | _, _ => 0
  else 0

/-- `pairTerm` is monotone under `ObtainedFrom`. -/
private theorem pairTerm_le_of_obtainedFrom {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {T₁ T₂ : Fin n → Option M} (h : ObtainedFrom T₁ T₂) (i : Fin n) :
    pairTerm T₁ i ≤ pairTerm T₂ i := by
  unfold pairTerm
  split_ifs with hlt
  · cases h1 : T₁ i with
    | none =>
      cases T₂ i <;> cases T₂ ⟨i.1 + 1, hlt⟩ <;> simp [dist_nonneg]
    | some a =>
      rw [h i a h1]
      cases h2 : T₁ ⟨i.1 + 1, hlt⟩ with
      | none =>
        cases T₂ ⟨i.1 + 1, hlt⟩ <;> simp [dist_nonneg]
      | some b =>
        rw [h ⟨i.1 + 1, hlt⟩ b h2]
  · exact le_rfl

/-- `costDiff T₁ T₂` equals the sum of pointwise pair-term differences. -/
private theorem costDiff_eq_sum_pairTerm {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (T₁ T₂ : Fin n → Option M) :
    costDiff T₁ T₂ = ∑ i : Fin n, (pairTerm T₂ i - pairTerm T₁ i) := by
  rw [costDiff_eq, partialCost_eq_sum, partialCost_eq_sum, Finset.sum_sub_distrib]
  rfl

/-- Incremental cost `costDiff T₁ T₂` is nonnegative whenever `T₂` is obtained from `T₁`. -/
theorem costDiff_nonneg_of_obtainedFrom {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {T₁ T₂ : Fin n → Option M} (h : ObtainedFrom T₁ T₂) :
    0 ≤ costDiff T₁ T₂ := by
  rw [costDiff_eq_sum_pairTerm]
  exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (pairTerm_le_of_obtainedFrom h i)

/-- Set of cells newly filled when passing from `T₁` to `T₂`. -/
def newCells {α : Type*} {n : ℕ} (T₁ T₂ : Fin n → Option α) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (T₁ i).isNone ∧ (T₂ i).isSome

/-- Membership characterization for `newCells`. -/
theorem mem_newCells {α : Type*} {n : ℕ} {T₁ T₂ : Fin n → Option α} {i : Fin n} :
    i ∈ newCells T₁ T₂ ↔ (T₁ i).isNone ∧ (T₂ i).isSome := by
  unfold newCells
  simp [Finset.mem_filter]

/-- `EpochTransition T₁ T₂ U` states that `T₂ ∈ T(T₁)` is obtained from `T₁` by inserting one copy
of every point of `U` into `|U|` previously empty cells (`main.tex:549-552`). -/
@[expose] def EpochTransition {α : Type*} {n : ℕ} (T₁ T₂ : Fin n → Option α) (U : Finset α) :
    Prop :=
  ObtainedFrom T₁ T₂ ∧
  (newCells T₁ T₂).card = U.card ∧
  (∀ i ∈ newCells T₁ T₂, ∃ u ∈ U, T₂ i = some u) ∧
  (∀ i ∈ newCells T₁ T₂, ∀ j ∈ newCells T₁ T₂, T₂ i = T₂ j → i = j)

/-- An epoch transition increases `occupiedCount` by `U.card`. -/
theorem EpochTransition.occupiedCount_eq {α : Type*} {n : ℕ} {T₁ T₂ : Fin n → Option α}
    {U : Finset α} (h : EpochTransition T₁ T₂ U) :
    occupiedCount T₂ = occupiedCount T₁ + U.card := by
  rw [occupiedCount_eq_card_isSome, occupiedCount_eq_card_isSome, ← h.2.1]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ (T₁ i).isSome) (newCells T₁ T₂) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (mem_newCells.mp hi2).1
    cases hti : T₁ i <;> simp [hti] at h1 h2
  have hunion :
      (Finset.univ.filter fun i : Fin n ↦ (T₂ i).isSome) =
        (Finset.univ.filter fun i : Fin n ↦ (T₁ i).isSome) ∪ newCells T₁ T₂ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_newCells]
    constructor
    · intro h2
      cases h1 : T₁ i with
      | none => exact Or.inr ⟨rfl, h2⟩
      | some _ => exact Or.inl rfl
    · rintro (h1 | ⟨_, h2⟩)
      · cases hti : T₁ i with
        | none => simp [hti] at h1
        | some y => rw [h.1 i y hti]; rfl
      · exact h2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Low-gap regime $\mathcal{L} = \{T \mid G(T) \le m / 8\}$ (`main.tex:554`). -/
@[expose] def LowGaps (m : ℕ) {α : Type*} {n : ℕ} (T : Fin n → Option α) : Prop :=
  (gapCount T : ℝ) ≤ (m : ℝ) / 8

/-- Characterization of `LowGaps m T`. -/
theorem lowGaps_iff (m : ℕ) {α : Type*} {n : ℕ} {T : Fin n → Option α} :
    LowGaps m T ↔ (gapCount T : ℝ) ≤ (m : ℝ) / 8 := Iff.rfl

/-- High-gap regime $\mathcal{H} = \{T \mid G(T) > m / 8\}$ (`main.tex:554`). -/
@[expose] def HighGaps (m : ℕ) {α : Type*} {n : ℕ} (T : Fin n → Option α) : Prop :=
  (m : ℝ) / 8 < (gapCount T : ℝ)

/-- Characterization of `HighGaps m T`. -/
theorem highGaps_iff (m : ℕ) {α : Type*} {n : ℕ} {T : Fin n → Option α} :
    HighGaps m T ↔ (m : ℝ) / 8 < (gapCount T : ℝ) := Iff.rfl

/-! ### Generalized Claim 1 (Adapted from Lemma 9 in [online-tsp], `main.tex:556-569`) -/

/-- Generalized Claim 1 (`main.tex:556-569`): if $T_1, T_2 \in \mathcal{L}$ (with threshold $m/8$,
$m = |U|$) and $T_2 \in \mathcal{T}(T_1)$ inserts an epoch $U$ of pairwise $\delta$-separated points
($\delta \ge 0$), then $c(T_1, T_2) \ge 3 m \delta / 16$. -/
theorem claim1_low_to_low {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {T₁ T₂ : Fin n → Option M} {U : Finset M} {δ : ℝ}
    (hδ : 0 ≤ δ) (hsep : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → δ ≤ dist u v)
    (hepoch : EpochTransition T₁ T₂ U)
    (hlow₁ : LowGaps U.card T₁) (hlow₂ : LowGaps U.card T₂) :
    3 * (U.card : ℝ) * δ / 16 ≤ costDiff T₁ T₂ := by
  classical
  set S : Finset (Fin n) := newCells T₁ T₂
  by_cases hm0 : U.card = 0
  · rw [hm0]; simp [costDiff_nonneg_of_obtainedFrom hepoch.1]
  · have hm_pos : 0 < U.card := Nat.pos_of_ne_zero hm0
    have hS_ne : S.Nonempty := Finset.card_pos.mp (hepoch.2.1.symm ▸ hm_pos)
    obtain ⟨j₀, hj₀⟩ := hS_ne
    have hg1_pos : 0 < gapCount T₁ :=
      gapCount_pos_of_exists_none ⟨j₀, Option.isNone_iff_eq_none.mp (mem_newCells.mp hj₀).1⟩
    have hm_ge8 : (8 : ℝ) ≤ (U.card : ℝ) := by
      have hg1_r : (1 : ℝ) ≤ (gapCount T₁ : ℝ) := by exact_mod_cast hg1_pos
      unfold LowGaps at hlow₁
      linarith
    -- Newly filled cells whose immediate left neighbor is also newly filled
    let S_adj : Finset (Fin n) := S.filter fun j : Fin n ↦
      ∃ h : 0 < j.1, (⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ : Fin n) ∈ S
    -- Bound `(S \ S_adj).card ≤ 1 + gapCount T₁ + gapCount T₂`
    let B₀ : Finset (Fin n) := S.filter fun j : Fin n ↦ j.1 = 0
    let B₁ : Finset (Fin n) := Finset.univ.filter (IsGapStart T₁)
    let B₂ : Finset (Fin n) := (S \ S_adj).filter fun j : Fin n ↦
      ∃ h : 0 < j.1, (T₁ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩).isNone
    have hsub_compl : S \ S_adj ⊆ B₀ ∪ (B₁ ∪ B₂) := by
      intro j hj
      have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
      by_cases hj0 : j.1 = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjS, hj0⟩)
      · have hpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        let jprev : Fin n := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
        cases hprev : T₁ jprev with
        | none =>
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hj, hpos, by simp [jprev, hprev]⟩))
        | some _ =>
          refine Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (mem_newCells.mp hjS).1, fun _ ↦ ?_⟩))
          simp [jprev, hprev]
    have hB0_card : B₀.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      exact Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hB1_card : B₁.card = gapCount T₁ := (gapCount_eq_card_gapStart T₁).symm
    have hB2_card : B₂.card ≤ gapCount T₂ := by
      let prevFin : Fin n → Fin n := fun j ↦
        ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
      have hprev_inj : Set.InjOn prevFin ↑B₂ := by
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : 0 < j₁.1 := (Finset.mem_filter.mp hj₁).2.1
        have h2 : 0 < j₂.1 := (Finset.mem_filter.mp hj₂).2.1
        have hv : j₁.1 - 1 = j₂.1 - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      have hprev_sub : B₂.image prevFin ⊆ Finset.univ.filter (IsGapEnd T₂) := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        have hjsd : j ∈ S \ S_adj := (Finset.mem_filter.mp hj).1
        have hjS : j ∈ S := (Finset.mem_sdiff.mp hjsd).1
        have hjnot : j ∉ S_adj := (Finset.mem_sdiff.mp hjsd).2
        obtain ⟨hpos, hprev_n1⟩ := (Finset.mem_filter.mp hj).2
        have hprev_notS : prevFin j ∉ S := fun hmem ↦
          hjnot (Finset.mem_filter.mpr ⟨hjS, hpos, hmem⟩)
        have hprev_n2 : (T₂ (prevFin j)).isNone := by
          cases h2 : T₂ (prevFin j) with
          | none => rfl
          | some _ =>
            exact absurd (mem_newCells.mpr ⟨hprev_n1, by rw [h2]; rfl⟩) hprev_notS
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev_n2, fun hlt ↦ ?_⟩
        have hsucc : (⟨(prevFin j).1 + 1, hlt⟩ : Fin n) = j := Fin.ext (by dsimp [prevFin]; omega)
        rw [hsucc]
        exact (mem_newCells.mp hjS).2
      rw [gapCount_eq_card_gapEnd, ← Finset.card_image_of_injOn hprev_inj]
      exact Finset.card_le_card hprev_sub
    have hsdiff_card : (S \ S_adj).card ≤ 1 + gapCount T₁ + gapCount T₂ := by
      have h1 := Finset.card_le_card hsub_compl
      have h2 := Finset.card_union_le B₀ (B₁ ∪ B₂)
      have h3 := Finset.card_union_le B₁ B₂
      omega
    have hSadj_sub : S_adj ⊆ S := Finset.filter_subset _ _
    have hSadj_card_nat : U.card ≤ S_adj.card + (1 + gapCount T₁ + gapCount T₂) := by
      have hadd := Finset.card_sdiff_add_card_eq_card hSadj_sub
      rw [hepoch.2.1] at hadd
      omega
    have hSadj_ge : 3 * (U.card : ℝ) / 16 ≤ (S_adj.card : ℝ) := by
      have hreal :
          (U.card : ℝ) ≤ (S_adj.card : ℝ) + (1 + (gapCount T₁ : ℝ) + (gapCount T₂ : ℝ)) := by
        exact_mod_cast hSadj_card_nat
      unfold LowGaps at hlow₁ hlow₂
      linarith
    -- Map `j ∈ S_adj` injectively to pair index `j - 1`, each contributing `≥ δ` to `costDiff`
    let prevFin : Fin n → Fin n := fun j ↦
      ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
    have hprev_inj : Set.InjOn prevFin ↑S_adj := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : 0 < j₁.1 := (Finset.mem_filter.mp hj₁).2.1
      have h2 : 0 < j₂.1 := (Finset.mem_filter.mp hj₂).2.1
      have hv : j₁.1 - 1 = j₂.1 - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    have hpair_ge : ∀ i ∈ S_adj.image prevFin, δ ≤ pairTerm T₂ i - pairTerm T₁ i := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
      obtain ⟨hpos, hprevS⟩ := (Finset.mem_filter.mp hj).2
      have hlt : (prevFin j).1 + 1 < n := by dsimp [prevFin]; omega
      have hsucc : (⟨(prevFin j).1 + 1, hlt⟩ : Fin n) = j := Fin.ext (by dsimp [prevFin]; omega)
      have hne : prevFin j ≠ j := by
        intro heq
        have := congrArg Fin.val heq
        dsimp [prevFin] at this; omega
      obtain ⟨u₁, hu₁U, hu₁eq⟩ := hepoch.2.2.1 (prevFin j) hprevS
      obtain ⟨u₂, hu₂U, hu₂eq⟩ := hepoch.2.2.1 j hjS
      have hu_ne : u₁ ≠ u₂ := fun heq ↦
        hne (hepoch.2.2.2 (prevFin j) hprevS j hjS (hu₁eq.trans (heq ▸ hu₂eq.symm)))
      have hT1_none : T₁ (prevFin j) = none :=
        Option.isNone_iff_eq_none.mp (mem_newCells.mp hprevS).1
      have h1 : pairTerm T₁ (prevFin j) = 0 := by
        unfold pairTerm; simp [hlt, hT1_none]
      have h2 : pairTerm T₂ (prevFin j) = dist u₁ u₂ := by
        unfold pairTerm; simp only [hlt, ↓reduceDIte, hsucc, hu₁eq, hu₂eq]
      rw [h1, h2, sub_zero]
      exact hsep u₁ hu₁U u₂ hu₂U hu_ne
    rw [costDiff_eq_sum_pairTerm]
    calc
      3 * (U.card : ℝ) * δ / 16 = (3 * (U.card : ℝ) / 16) * δ := by ring
      _ ≤ (S_adj.card : ℝ) * δ := mul_le_mul_of_nonneg_right hSadj_ge hδ
      _ = ((S_adj.image prevFin).card : ℝ) * δ := by
            rw [Finset.card_image_of_injOn hprev_inj]
      _ = ∑ _i ∈ S_adj.image prevFin, δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S_adj.image prevFin, (pairTerm T₂ i - pairTerm T₁ i) :=
            Finset.sum_le_sum hpair_ge
      _ ≤ ∑ i : Fin n, (pairTerm T₂ i - pairTerm T₁ i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
              sub_nonneg.mpr (pairTerm_le_of_obtainedFrom hepoch.1 i)

/-! ### Generalized Claim 2 (Adapted from Lemma 10 in [online-tsp], `main.tex:573-580`) -/

/-- Core boundary-edge injection for Claim 2: whenever `T` has at least one occupied cell, there is
a set `E` of `gapCount T` adjacent pairs `(i, i + 1)` in `T` such that every `i ∈ E` has one empty
cell and one occupied cell in `T`. -/
private theorem exists_gap_boundary_pairs {α : Type*} {n : ℕ} (T : Fin n → Option α)
    (hocc : 0 < occupiedCount T) :
    ∃ E : Finset (Fin n), E.card = gapCount T ∧
      ∀ i ∈ E, ∃ (h : i.1 + 1 < n) (y : α),
        (T i = some y ∧ T ⟨i.1 + 1, h⟩ = none) ∨ (T i = none ∧ T ⟨i.1 + 1, h⟩ = some y) := by
  classical
  let Occ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (T i).isSome
  have hOcc_ne : Occ.Nonempty := by
    rw [← Finset.card_pos, ← occupiedCount_eq_card_isSome]
    exact hocc
  let k₀ : Fin n := Occ.min' hOcc_ne
  have hk₀_some : (T k₀).isSome := (Finset.mem_filter.mp (Finset.min'_mem Occ hOcc_ne)).2
  let G : Finset (Fin n) := Finset.univ.filter (IsGapStart T)
  -- For `j ∈ G`: if `0 < j`, map to `j - 1` (`some, none`);
  -- if `j = 0`, map to `k₀ - 1` (`none, some`).
  let φ : Fin n → Fin n := fun j ↦
    if 0 < j.1 then ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
    else ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.2⟩
  have hk₀_pos_of_zero : ∀ j ∈ G, j.1 = 0 → 0 < k₀.1 := by
    intro j hj hj0
    by_contra hk0
    have hk0' : k₀.1 = 0 := Nat.eq_zero_of_not_pos hk0
    have heq : j = k₀ := Fin.ext (hj0.trans hk0'.symm)
    have hnone := (Finset.mem_filter.mp hj).2.1
    rw [heq] at hnone
    cases hk : T k₀ <;> simp [hk] at hnone hk₀_some
  have hk₀_prev_none : ∀ j ∈ G, j.1 = 0 →
      T ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.2⟩ = none := by
    intro j hj hj0
    have hpos : 0 < k₀.1 := hk₀_pos_of_zero j hj hj0
    let p : Fin n := ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.2⟩
    cases hp : T p with
    | none => rfl
    | some _ =>
      have hp_occ : p ∈ Occ := Finset.mem_filter.mpr ⟨Finset.mem_univ p, by simp [hp]⟩
      have hle : k₀ ≤ p := Finset.min'_le Occ p hp_occ
      have : k₀.1 ≤ k₀.1 - 1 := hle
      omega
  have hφ_inj : Set.InjOn φ ↑G := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_cases h1 : 0 < j₁.1 <;> by_cases h2 : 0 < j₂.1
    · simp only [φ, h1, h2, ↓reduceIte] at heq
      have hv : j₁.1 - 1 = j₂.1 - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · exfalso
      have h20 : j₂.1 = 0 := Nat.eq_zero_of_not_pos h2
      simp only [φ, h1, h2, ↓reduceIte] at heq
      have hsome1 : (T ⟨j₁.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₁.2⟩).isSome :=
        (Finset.mem_filter.mp hj₁).2.2 h1
      have hnone2 : T ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.2⟩ = none :=
        hk₀_prev_none j₂ hj₂ h20
      rw [heq, hnone2] at hsome1
      simp at hsome1
    · exfalso
      have h10 : j₁.1 = 0 := Nat.eq_zero_of_not_pos h1
      simp only [φ, h1, h2, ↓reduceIte] at heq
      have hsome2 : (T ⟨j₂.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j₂.2⟩).isSome :=
        (Finset.mem_filter.mp hj₂).2.2 h2
      have hnone1 : T ⟨k₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₀.2⟩ = none :=
        hk₀_prev_none j₁ hj₁ h10
      rw [← heq, hnone1] at hsome2
      simp at hsome2
    · exact Fin.ext (by omega)
  refine ⟨G.image φ, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hφ_inj, gapCount_eq_card_gapStart]
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    by_cases hpos : 0 < j.1
    · simp only [φ, hpos, ↓reduceIte]
      have hlt : (j.1 - 1) + 1 < n := by omega
      have hsucc : (⟨j.1 - 1 + 1, hlt⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      have hsome := (Finset.mem_filter.mp hj).2.2 hpos
      have hnone := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hj).2.1
      cases hval : T ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ with
      | none => simp [hval] at hsome
      | some y =>
        refine ⟨hlt, y, Or.inl ⟨rfl, ?_⟩⟩
        rw [hsucc]; exact hnone
    · have hj0 : j.1 = 0 := Nat.eq_zero_of_not_pos hpos
      have hk0_pos : 0 < k₀.1 := hk₀_pos_of_zero j hj hj0
      simp only [φ, hpos, ↓reduceIte]
      have hlt : (k₀.1 - 1) + 1 < n := by omega
      have hsucc : (⟨k₀.1 - 1 + 1, hlt⟩ : Fin n) = k₀ := Fin.ext (by dsimp; omega)
      have hnone := hk₀_prev_none j hj hj0
      cases hval : T k₀ with
      | none => simp [hval] at hk₀_some
      | some y =>
        refine ⟨hlt, y, Or.inr ⟨hnone, ?_⟩⟩
        rw [hsucc]; exact hval

/-- Generalized single-point Claim 2 (repaired Lemma 10, `main.tex:573-580`): if `T` is a
non-empty partially filled array (`0 < occupiedCount T`) whose every occupied entry `y` lies at
distance at least `D` from `x`, then $c(T, (T + x)) \ge G(T) \cdot D$. -/
theorem claim2_fillRemaining_ge {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {T : Fin n → Option M} {x : M} {D : ℝ}
    (hocc : 0 < occupiedCount T) (hdist : ∀ (i : Fin n) (y : M), T i = some y → D ≤ dist y x) :
    (gapCount T : ℝ) * D ≤ costDiff T (fillRemaining T x) := by
  classical
  obtain ⟨E, hE_card, hE_spec⟩ := exists_gap_boundary_pairs T hocc
  have hE_term : ∀ i ∈ E, D ≤ pairTerm (fillRemaining T x) i - pairTerm T i := by
    intro i hi
    obtain ⟨hlt, y, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hE_spec i hi
    · have ht1 : pairTerm T i = 0 := by unfold pairTerm; simp [hlt, h2]
      have ht2 : pairTerm (fillRemaining T x) i = dist y x := by
        unfold pairTerm
        simp only [hlt, ↓reduceDIte, fillRemaining_apply, fillRemainingArray_of_some h1,
          fillRemainingArray_of_none h2]
      rw [ht1, ht2, sub_zero]
      exact hdist i y h1
    · have ht1 : pairTerm T i = 0 := by unfold pairTerm; simp [hlt, h1]
      have ht2 : pairTerm (fillRemaining T x) i = dist x y := by
        unfold pairTerm
        simp only [hlt, ↓reduceDIte, fillRemaining_apply, fillRemainingArray_of_none h1,
          fillRemainingArray_of_some h2]
      rw [ht1, ht2, sub_zero, dist_comm]
      exact hdist ⟨i.1 + 1, hlt⟩ y h2
  rw [costDiff_eq_sum_pairTerm]
  calc
    (gapCount T : ℝ) * D = (E.card : ℝ) * D := by rw [hE_card]
    _ = ∑ _i ∈ E, D := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ E, (pairTerm (fillRemaining T x) i - pairTerm T i) := Finset.sum_le_sum hE_term
    _ ≤ ∑ i : Fin n, (pairTerm (fillRemaining T x) i - pairTerm T i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
            sub_nonneg.mpr (pairTerm_le_of_obtainedFrom (obtainedFrom_fillRemaining T x) i)

/-- Counterexample showing that the unguarded statement of Appendix A.2 Claim 2
(`main.tex:573-576`), omitting `0 < occupiedCount T`, fails on the completely empty array
`T = fun _ ↦ none` for every `n > 0` and every `D > 0`: $G(\emptyset) = 1$ while
$c(\emptyset, \emptyset + x) = 0 < D$. -/
theorem claim2_empty_counterexample {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (hn : 0 < n) (x : M) {D : ℝ} (hD : 0 < D) :
    let T : Fin n → Option M := fun _ ↦ none
    (∀ i : Fin n, T i ≠ some x) ∧
    costDiff T (fillRemaining T x) < (gapCount T : ℝ) * D := by
  intro T
  refine ⟨fun _ ↦ by simp [T], ?_⟩
  have hg : gapCount T = 1 := gapCount_empty hn
  have hc1 : partialCost T = 0 := partialCost_none
  have hc2 : partialCost (fillRemaining T x) = 0 := by
    rw [partialCost_fillRemaining, arrayCost_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hlt
    · rw [fillRemainingArray_of_none rfl, fillRemainingArray_of_none rfl, dist_self]
    · rfl
  rw [costDiff_eq, hc1, hc2, hg]
  push_cast
  linarith

/-- Generalized two-point averaged Claim 2 (for Corollary `generalized-lb` & Theorem `known-lb`):
if `0 < occupiedCount T` and every occupied entry `y` of `T` satisfies
$\ell \le d(a_0, y) + d(y, a_1)$, then
$G(T)\,\ell \le c(T, (T + a_0)) + c(T, (T + a_1))$. -/
theorem claim2_fillRemaining_two_point {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    {T : Fin n → Option M} {a₀ a₁ : M} {ℓ : ℝ}
    (hocc : 0 < occupiedCount T)
    (hdist : ∀ (i : Fin n) (y : M), T i = some y → ℓ ≤ dist a₀ y + dist y a₁) :
    (gapCount T : ℝ) * ℓ ≤
      costDiff T (fillRemaining T a₀) + costDiff T (fillRemaining T a₁) := by
  classical
  obtain ⟨E, hE_card, hE_spec⟩ := exists_gap_boundary_pairs T hocc
  let diffSum : Fin n → ℝ := fun i ↦
    (pairTerm (fillRemaining T a₀) i - pairTerm T i) +
    (pairTerm (fillRemaining T a₁) i - pairTerm T i)
  have hdiff_nn : ∀ i : Fin n, 0 ≤ diffSum i := fun i ↦
    add_nonneg (sub_nonneg.mpr (pairTerm_le_of_obtainedFrom (obtainedFrom_fillRemaining T a₀) i))
      (sub_nonneg.mpr (pairTerm_le_of_obtainedFrom (obtainedFrom_fillRemaining T a₁) i))
  have hE_term : ∀ i ∈ E, ℓ ≤ diffSum i := by
    intro i hi
    obtain ⟨hlt, y, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hE_spec i hi
    · have ht1 : pairTerm T i = 0 := by unfold pairTerm; simp [hlt, h2]
      have hta0 : pairTerm (fillRemaining T a₀) i = dist y a₀ := by
        unfold pairTerm
        simp only [hlt, ↓reduceDIte, fillRemaining_apply, fillRemainingArray_of_some h1,
          fillRemainingArray_of_none h2]
      have hta1 : pairTerm (fillRemaining T a₁) i = dist y a₁ := by
        unfold pairTerm
        simp only [hlt, ↓reduceDIte, fillRemaining_apply, fillRemainingArray_of_some h1,
          fillRemainingArray_of_none h2]
      dsimp only [diffSum]
      rw [ht1, hta0, hta1, sub_zero, sub_zero, dist_comm y a₀]
      exact hdist i y h1
    · have ht1 : pairTerm T i = 0 := by unfold pairTerm; simp [hlt, h1]
      have hta0 : pairTerm (fillRemaining T a₀) i = dist a₀ y := by
        unfold pairTerm
        simp only [hlt, ↓reduceDIte, fillRemaining_apply, fillRemainingArray_of_none h1,
          fillRemainingArray_of_some h2]
      have hta1 : pairTerm (fillRemaining T a₁) i = dist a₁ y := by
        unfold pairTerm
        simp only [hlt, ↓reduceDIte, fillRemaining_apply, fillRemainingArray_of_none h1,
          fillRemainingArray_of_some h2]
      dsimp only [diffSum]
      rw [ht1, hta0, hta1, sub_zero, sub_zero, dist_comm a₁ y]
      exact hdist ⟨i.1 + 1, hlt⟩ y h2
  rw [costDiff_eq_sum_pairTerm, costDiff_eq_sum_pairTerm, ← Finset.sum_add_distrib]
  calc
    (gapCount T : ℝ) * ℓ = (E.card : ℝ) * ℓ := by rw [hE_card]
    _ = ∑ _i ∈ E, ℓ := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ E, diffSum i := Finset.sum_le_sum hE_term
    _ ≤ ∑ i : Fin n, diffSum i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hdiff_nn i

/-! ### Generalized Claim 3: Backward Recurrence Induction (`main.tex:591-627`) -/

/-- Abstract backward-induction recurrence matching Appendix A.2 Claim 3 (`main.tex:595-625`):
if `Low 0, High 0 ≥ 0` and for `1 ≤ i ≤ m`,
- `Low i ≥ (1 - p) * min (3 Δ / 16 + Low (i - 1)) (High (i - 1))`,
- `High i ≥ Δ / 8 + (1 - p) * min (Low (i - 1)) (High (i - 1))`,
then for all `i ≤ m`,
`High i ≥ i Δ (1 - p)^i / 16` and `Low i ≥ (i - 1) Δ (1 - p)^i / 16`. -/
theorem claim3_recurrence_min {m : ℕ} {p Δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hΔ : 0 ≤ Δ)
    (Low High : ℕ → ℝ) (hL0 : 0 ≤ Low 0) (hH0 : 0 ≤ High 0)
    (hLstep : ∀ i, 1 ≤ i → i ≤ m →
      (1 - p) * min (3 * Δ / 16 + Low (i - 1)) (High (i - 1)) ≤ Low i)
    (hHstep : ∀ i, 1 ≤ i → i ≤ m →
      Δ / 8 + (1 - p) * min (Low (i - 1)) (High (i - 1)) ≤ High i) :
    ∀ i ≤ m,
      (i : ℝ) * Δ * (1 - p) ^ i / 16 ≤ High i ∧
      ((i : ℝ) - 1) * Δ * (1 - p) ^ i / 16 ≤ Low i := by
  have h1p_nn : 0 ≤ 1 - p := by linarith
  have h1p_le : 1 - p ≤ 1 := by linarith
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_sub, pow_zero, mul_one]
    exact ⟨hH0, by linarith⟩
  | succ k ih =>
    intro hk
    obtain ⟨ihH, ihL⟩ := ih (Nat.le_of_succ_le hk)
    have hpow_le : (1 - p) ^ k ≤ 1 := pow_le_one₀ h1p_nn h1p_le
    have hpow_succ_le : (1 - p) ^ (k + 1) ≤ 1 := pow_le_one₀ h1p_nn h1p_le
    have hpow_nn : 0 ≤ (1 - p) ^ k := pow_nonneg h1p_nn k
    have hmin_LH : ((k : ℝ) - 1) * Δ * (1 - p) ^ k / 16 ≤ min (Low k) (High k) := by
      refine le_min ihL ?_
      have : ((k : ℝ) - 1) * Δ * (1 - p) ^ k / 16 ≤ (k : ℝ) * Δ * (1 - p) ^ k / 16 := by
        nlinarith [mul_nonneg hΔ hpow_nn]
      exact le_trans this ihH
    have hH_succ : ((k + 1 : ℕ) : ℝ) * Δ * (1 - p) ^ (k + 1) / 16 ≤ High (k + 1) := by
      have hstep := hHstep (k + 1) (Nat.succ_pos k) hk
      simp only [Nat.add_sub_cancel] at hstep
      have h1 : (1 - p) * (((k : ℝ) - 1) * Δ * (1 - p) ^ k / 16) ≤
          (1 - p) * min (Low k) (High k) := mul_le_mul_of_nonneg_left hmin_LH h1p_nn
      have h2 : (1 - p) * (((k : ℝ) - 1) * Δ * (1 - p) ^ k / 16) =
          ((k : ℝ) - 1) * Δ * (1 - p) ^ (k + 1) / 16 := by
        rw [pow_succ]; ring
      have h3 : 2 * Δ * (1 - p) ^ (k + 1) / 16 ≤ Δ / 8 := by
        have : Δ * (1 - p) ^ (k + 1) ≤ Δ * 1 := mul_le_mul_of_nonneg_left hpow_succ_le hΔ
        linarith
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
    have hL_succ : (((k + 1 : ℕ) : ℝ) - 1) * Δ * (1 - p) ^ (k + 1) / 16 ≤ Low (k + 1) := by
      have hstep := hLstep (k + 1) (Nat.succ_pos k) hk
      simp only [Nat.add_sub_cancel] at hstep
      have hbr1 : (k : ℝ) * Δ * (1 - p) ^ k / 16 ≤ 3 * Δ / 16 + Low k := by
        have : Δ * (1 - p) ^ k ≤ Δ := by nlinarith
        linarith
      have hmin2 : (k : ℝ) * Δ * (1 - p) ^ k / 16 ≤ min (3 * Δ / 16 + Low k) (High k) :=
        le_min hbr1 ihH
      have h1 : (1 - p) * ((k : ℝ) * Δ * (1 - p) ^ k / 16) ≤
          (1 - p) * min (3 * Δ / 16 + Low k) (High k) := mul_le_mul_of_nonneg_left hmin2 h1p_nn
      have h2 : (1 - p) * ((k : ℝ) * Δ * (1 - p) ^ k / 16) =
          (((k + 1 : ℕ) : ℝ) - 1) * Δ * (1 - p) ^ (k + 1) / 16 := by
        rw [pow_succ]; push_cast; ring
      linarith
    exact ⟨hH_succ, hL_succ⟩

/-- Trajectory-level backward induction for a fixed deterministic algorithm's sequence of partial
arrays `Arr i` (indexed by `i = 0, ..., m` remaining epochs) and expected remaining costs `F i`:
directly yields `(m - 1) Δ (1 - p)^m / 16 ≤ F m` whenever `Arr m` is in `LowGaps`. -/
theorem claim3_trajectory_bound {α : Type*} {n m u : ℕ} {p Δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hΔ : 0 ≤ Δ)
    (Arr : ℕ → Fin n → Option α) (F : ℕ → ℝ) (hF0 : 0 ≤ F 0)
    (hLL : ∀ i, 1 ≤ i → i ≤ m → LowGaps u (Arr i) → LowGaps u (Arr (i - 1)) →
      (1 - p) * (3 * Δ / 16 + F (i - 1)) ≤ F i)
    (hLH : ∀ i, 1 ≤ i → i ≤ m → LowGaps u (Arr i) → HighGaps u (Arr (i - 1)) →
      (1 - p) * F (i - 1) ≤ F i)
    (hH : ∀ i, 1 ≤ i → i ≤ m → HighGaps u (Arr i) →
      Δ / 8 + (1 - p) * F (i - 1) ≤ F i) :
    ∀ i ≤ m,
      (HighGaps u (Arr i) → (i : ℝ) * Δ * (1 - p) ^ i / 16 ≤ F i) ∧
      (LowGaps u (Arr i) → ((i : ℝ) - 1) * Δ * (1 - p) ^ i / 16 ≤ F i) := by
  have h1p_nn : 0 ≤ 1 - p := by linarith
  have h1p_le : 1 - p ≤ 1 := by linarith
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_sub, pow_zero, mul_one]
    exact ⟨fun _ ↦ hF0, fun _ ↦ by linarith⟩
  | succ k ih =>
    intro hk
    obtain ⟨ihH, ihL⟩ := ih (Nat.le_of_succ_le hk)
    have hpow_le : (1 - p) ^ k ≤ 1 := pow_le_one₀ h1p_nn h1p_le
    have hpow_succ_le : (1 - p) ^ (k + 1) ≤ 1 := pow_le_one₀ h1p_nn h1p_le
    have hpow_nn : 0 ≤ (1 - p) ^ k := pow_nonneg h1p_nn k
    have hFk_ge : ((k : ℝ) - 1) * Δ * (1 - p) ^ k / 16 ≤ F k := by
      by_cases hlow : LowGaps u (Arr k)
      · exact ihL hlow
      · have hhigh : HighGaps u (Arr k) := lt_of_not_ge hlow
        have hlt : ((k : ℝ) - 1) * Δ * (1 - p) ^ k / 16 ≤ (k : ℝ) * Δ * (1 - p) ^ k / 16 := by
          nlinarith [mul_nonneg hΔ hpow_nn]
        exact le_trans hlt (ihH hhigh)
    refine ⟨fun hhigh ↦ ?_, fun hlow ↦ ?_⟩
    · have hstep := hH (k + 1) (Nat.succ_pos k) hk hhigh
      simp only [Nat.add_sub_cancel] at hstep
      have h1 : (1 - p) * (((k : ℝ) - 1) * Δ * (1 - p) ^ k / 16) ≤ (1 - p) * F k :=
        mul_le_mul_of_nonneg_left hFk_ge h1p_nn
      have h2 : (1 - p) * (((k : ℝ) - 1) * Δ * (1 - p) ^ k / 16) =
          ((k : ℝ) - 1) * Δ * (1 - p) ^ (k + 1) / 16 := by
        rw [pow_succ]; ring
      have h3 : 2 * Δ * (1 - p) ^ (k + 1) / 16 ≤ Δ / 8 := by
        have : Δ * (1 - p) ^ (k + 1) ≤ Δ * 1 := mul_le_mul_of_nonneg_left hpow_succ_le hΔ
        linarith
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
    · by_cases hlow_prev : LowGaps u (Arr k)
      · have hstep := hLL (k + 1) (Nat.succ_pos k) hk hlow hlow_prev
        simp only [Nat.add_sub_cancel] at hstep
        have hbr : (k : ℝ) * Δ * (1 - p) ^ k / 16 ≤ 3 * Δ / 16 + F k := by
          have : Δ * (1 - p) ^ k ≤ Δ := by nlinarith
          linarith [ihL hlow_prev]
        have h1 : (1 - p) * ((k : ℝ) * Δ * (1 - p) ^ k / 16) ≤
            (1 - p) * (3 * Δ / 16 + F k) := mul_le_mul_of_nonneg_left hbr h1p_nn
        have h2 : (1 - p) * ((k : ℝ) * Δ * (1 - p) ^ k / 16) =
            (((k + 1 : ℕ) : ℝ) - 1) * Δ * (1 - p) ^ (k + 1) / 16 := by
          rw [pow_succ]; push_cast; ring
        linarith
      · have hhigh_prev : HighGaps u (Arr k) := lt_of_not_ge hlow_prev
        have hstep := hLH (k + 1) (Nat.succ_pos k) hk hlow hhigh_prev
        simp only [Nat.add_sub_cancel] at hstep
        have h1 : (1 - p) * ((k : ℝ) * Δ * (1 - p) ^ k / 16) ≤ (1 - p) * F k :=
          mul_le_mul_of_nonneg_left (ihH hhigh_prev) h1p_nn
        have h2 : (1 - p) * ((k : ℝ) * Δ * (1 - p) ^ k / 16) =
            (((k + 1 : ℕ) : ℝ) - 1) * Δ * (1 - p) ^ (k + 1) / 16 := by
          rw [pow_succ]; push_cast; ring
        linarith

/-! ### Partial-Array Prefix Snapshots of Online Algorithms -/

/-- Partially filled array produced by a deterministic fixed-space online algorithm `A` after
observing the first `t` points of stream `x : Fin n → M`. -/
noncomputable def partialArr {M : Type*} {n : ℕ} (A : FixedOnlineTSPAlg M n)
    (x : Fin n → M) (t : ℕ) : Fin n → Option M :=
  fun cell ↦
    let k := (A.placePerm x).symm cell
    if k.1 < t then some (x k) else none

/-- At `t = 0`, `partialArr` is the completely empty array. -/
theorem partialArr_zero {M : Type*} {n : ℕ} (A : FixedOnlineTSPAlg M n) (x : Fin n → M) :
    partialArr A x 0 = fun _ ↦ none := by
  funext cell; unfold partialArr; simp

/-- At `t = n`, `partialArr` is the full array `some ∘ A.finalArray x`. -/
theorem partialArr_full {M : Type*} {n : ℕ} (A : FixedOnlineTSPAlg M n) (x : Fin n → M) :
    partialArr A x n = fun cell ↦ some (A.finalArray x cell) := by
  funext cell
  unfold partialArr
  rw [A.finalArray_apply]
  simp

/-- `partialCost (partialArr A x n)` equals `A.algCost x`. -/
theorem partialCost_partialArr_full {M : Type*} [PseudoMetricSpace M] {n : ℕ}
    (A : FixedOnlineTSPAlg M n) (x : Fin n → M) :
    partialCost (partialArr A x n) = A.algCost x := by
  rw [partialArr_full, partialCost_some, A.algCost_eq_arrayCost]

/-- `partialArr A x t₂` is obtained from `partialArr A x t₁` whenever `t₁ ≤ t₂`. -/
theorem obtainedFrom_partialArr {M : Type*} {n : ℕ} (A : FixedOnlineTSPAlg M n) (x : Fin n → M)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    ObtainedFrom (partialArr A x t₁) (partialArr A x t₂) := by
  intro cell y hy
  unfold partialArr at hy ⊢
  dsimp only at hy ⊢
  split_ifs at hy with h1
  · have h2 : ((A.placePerm x).symm cell).1 < t₂ := Nat.lt_of_lt_of_le h1 hle
    simp only [h2, ↓reduceIte]
    exact hy

/-- Every occupied entry of `partialArr A x t` is `x k` for some `k < t`. -/
theorem partialArr_eq_some_iff {M : Type*} {n : ℕ} (A : FixedOnlineTSPAlg M n) (x : Fin n → M)
    (t : ℕ) (cell : Fin n) (y : M) :
    partialArr A x t cell = some y ↔
      ((A.placePerm x).symm cell).1 < t ∧ x ((A.placePerm x).symm cell) = y := by
  unfold partialArr
  dsimp only
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Occupied count of `partialArr A x t` equals `min t n`. -/
theorem occupiedCount_partialArr {M : Type*} {n : ℕ} (A : FixedOnlineTSPAlg M n) (x : Fin n → M)
    {t : ℕ} (ht : t ≤ n) :
    occupiedCount (partialArr A x t) = t := by
  classical
  rw [occupiedCount_eq_card_isSome]
  let f : Fin t → Fin n := fun k ↦ A.placePerm x ⟨k.1, Nat.lt_of_lt_of_le k.2 ht⟩
  have hf_inj : Function.Injective f := fun a b h ↦
    Fin.ext (congrArg (fun i : Fin n ↦ i.1) ((A.placePerm x).injective h))
  have himg : (Finset.univ.filter fun cell : Fin n ↦ (partialArr A x t cell).isSome) =
      Finset.univ.image f := by
    ext cell
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · intro hs
      unfold partialArr at hs
      dsimp only at hs
      split_ifs at hs with hlt
      · refine ⟨⟨((A.placePerm x).symm cell).1, hlt⟩, ?_⟩
        exact (A.placePerm x).apply_symm_apply cell
      · simp at hs
    · rintro ⟨k, rfl⟩
      unfold partialArr
      simp [Equiv.symm_apply_apply, k.2]
  rw [himg, Finset.card_image_of_injective _ hf_inj]
  simp

/-- Prefix causality + constant suffix: if `x` and `y` agree on the first `t` points and `y`
serves the constant point `z` for all `k ≥ t`, then `A.finalArray y` equals
`fillRemainingArray (partialArr A x t) z`. -/
theorem finalArray_eq_fillRemainingArray_of_prefix_eq {M : Type*} {n : ℕ}
    (A : FixedOnlineTSPAlg M n) {x y : Fin n → M} {t : ℕ} {z : M}
    (hpref : ∀ k : Fin n, k.1 < t → y k = x k)
    (hsuf : ∀ k : Fin n, t ≤ k.1 → y k = z) :
    A.finalArray y = fillRemainingArray (partialArr A x t) z := by
  have hperm_eq : ∀ k : Fin n, k.1 < t → A.placePerm y k = A.placePerm x k := by
    intro k hk
    rw [A.placePerm_apply, A.placePerm_apply]
    congr 1
    funext i
    exact hpref ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ (Nat.lt_of_lt_of_le i.2 hk)
  funext cell
  rw [A.finalArray_apply]
  set k₁ := (A.placePerm x).symm cell
  set k₂ := (A.placePerm y).symm cell
  by_cases h1 : k₁.1 < t
  · have hk2 : k₂ = k₁ := by
      apply (A.placePerm y).injective
      rw [Equiv.apply_symm_apply, hperm_eq k₁ h1, Equiv.apply_symm_apply]
    have hpa : partialArr A x t cell = some (x k₁) := by
      rw [partialArr_eq_some_iff]; exact ⟨h1, rfl⟩
    rw [hk2, fillRemainingArray_of_some hpa, hpref k₁ h1]
  · have h2 : t ≤ k₂.1 := by
      by_contra hlt
      have hlt' : k₂.1 < t := Nat.lt_of_not_ge hlt
      have hk12 : k₂ = k₁ := by
        apply (A.placePerm x).injective
        rw [← hperm_eq k₂ hlt', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      omega
    have hpa : partialArr A x t cell = none := by
      unfold partialArr; simp [k₁, h1]
    rw [fillRemainingArray_of_none hpa, hsuf k₂ h2]

/-- If stream `x` serves a bijection `eU : Fin U.card ≃ U` during `[t, t + U.card)` (with
`t + U.card ≤ n`), then passing from `partialArr A x t` to `partialArr A x (t + U.card)` is an
`EpochTransition` for `U`. -/
theorem epochTransition_partialArr {M : Type*} {n : ℕ} (A : FixedOnlineTSPAlg M n)
    (x : Fin n → M) (U : Finset M) (t : ℕ) (ht : t + U.card ≤ n)
    (eU : Fin U.card ≃ U)
    (hepoch : ∀ r : Fin U.card, x ⟨t + r.1, by omega⟩ = (eU r).1) :
    EpochTransition (partialArr A x t) (partialArr A x (t + U.card)) U := by
  classical
  refine ⟨obtainedFrom_partialArr A x (Nat.le_add_right t U.card), ?_, ?_, ?_⟩
  · let f : Fin U.card → Fin n := fun r ↦ A.placePerm x ⟨t + r.1, by omega⟩
    have hf_inj : Function.Injective f := fun a b h ↦ by
      have hv := congrArg Fin.val ((A.placePerm x).injective h)
      dsimp only at hv
      exact Fin.ext (by omega)
    have hnc : newCells (partialArr A x t) (partialArr A x (t + U.card)) =
        Finset.univ.image f := by
      ext cell
      simp only [mem_newCells, Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨hn1, hs2⟩
        unfold partialArr at hn1 hs2
        dsimp only at hn1 hs2
        have hge : t ≤ ((A.placePerm x).symm cell).1 := by
          by_contra hlt
          simp [Nat.lt_of_not_ge hlt] at hn1
        have hlt : ((A.placePerm x).symm cell).1 < t + U.card := by
          by_contra hge2
          simp [hge2] at hs2
        refine ⟨⟨((A.placePerm x).symm cell).1 - t, by omega⟩, ?_⟩
        have hfin : (⟨t + (((A.placePerm x).symm cell).1 - t), by omega⟩ : Fin n) =
            (A.placePerm x).symm cell := Fin.ext (by dsimp; omega)
        rw [hfin, Equiv.apply_symm_apply]
      · rintro ⟨r, rfl⟩
        unfold partialArr
        simp only [Equiv.symm_apply_apply]
        have h1 : ¬(t + r.1 < t) := by omega
        have h2 : t + r.1 < t + U.card := by omega
        simp [h1, h2]
    rw [hnc, Finset.card_image_of_injective _ hf_inj]
    simp
  · intro cell hcell
    obtain ⟨hn1, hs2⟩ := mem_newCells.mp hcell
    unfold partialArr at hn1 hs2 ⊢
    dsimp only at hn1 hs2 ⊢
    have hge : t ≤ ((A.placePerm x).symm cell).1 := by
      by_contra hlt; simp [Nat.lt_of_not_ge hlt] at hn1
    have hlt : ((A.placePerm x).symm cell).1 < t + U.card := by
      by_contra hge2; simp [hge2] at hs2
    let r : Fin U.card := ⟨((A.placePerm x).symm cell).1 - t, by omega⟩
    have hfin : (A.placePerm x).symm cell = ⟨t + r.1, by omega⟩ :=
      Fin.ext (by dsimp [r]; omega)
    refine ⟨(eU r).1, (eU r).2, ?_⟩
    rw [hfin, hepoch r]
    simp [Nat.add_lt_add_left r.2 t]
  · intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨hn1, hs1⟩ := mem_newCells.mp hc₁
    obtain ⟨hn2, hs2⟩ := mem_newCells.mp hc₂
    unfold partialArr at hn1 hs1 hn2 hs2 heq
    dsimp only at hn1 hs1 hn2 hs2 heq
    have hge1 : t ≤ ((A.placePerm x).symm c₁).1 := by
      by_contra hlt; simp [Nat.lt_of_not_ge hlt] at hn1
    have hlt1 : ((A.placePerm x).symm c₁).1 < t + U.card := by
      by_contra hge; simp [hge] at hs1
    have hge2 : t ≤ ((A.placePerm x).symm c₂).1 := by
      by_contra hlt; simp [Nat.lt_of_not_ge hlt] at hn2
    have hlt2 : ((A.placePerm x).symm c₂).1 < t + U.card := by
      by_contra hge; simp [hge] at hs2
    simp only [hlt1, hlt2, ↓reduceIte, Option.some.injEq] at heq
    let r₁ : Fin U.card := ⟨((A.placePerm x).symm c₁).1 - t, by omega⟩
    let r₂ : Fin U.card := ⟨((A.placePerm x).symm c₂).1 - t, by omega⟩
    have hf1 : (A.placePerm x).symm c₁ = ⟨t + r₁.1, by omega⟩ := Fin.ext (by dsimp [r₁]; omega)
    have hf2 : (A.placePerm x).symm c₂ = ⟨t + r₂.1, by omega⟩ := Fin.ext (by dsimp [r₂]; omega)
    rw [hf1, hf2, hepoch r₁, hepoch r₂] at heq
    have hr : r₁ = r₂ := eU.injective (Subtype.ext heq)
    have hsymm : (A.placePerm x).symm c₁ = (A.placePerm x).symm c₂ :=
      Fin.ext (by rw [hf1, hf2]; dsimp; rw [hr])
    exact (A.placePerm x).symm.injective hsymm

end Papers.arxiv_2504_17716
