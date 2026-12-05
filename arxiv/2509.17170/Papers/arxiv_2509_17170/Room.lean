module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Theo Koss, Nicholas Mayers, and Alex Moon, "Two combinatorial puzzles arising from the theory
of Kohnert polynomials", arXiv:2509.17170 (v1), https://arxiv.org/abs/2509.17170v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2509_17170.Defs
public import Papers.arxiv_2509_17170.Basic
public import Papers.arxiv_2509_17170.Poset
public import Papers.arxiv_2509_17170.Labelings

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Blockers, Room, Moved-Row Sets, and Room Monotonicity

Blockers, room, and zone of attack for Kohnert diagrams, the moved-row set `R_Γ(D₀, r, c)` along a
Kohnert chain, Equation (1) expressing the length of a Kohnert chain as the sum of moved-row
cardinalities, room monotonicity along the Kohnert partial order (Lemma 3.2), and the room upper
bound on moved rows (Proposition 3.3).

## Main declarations

- **Blockers, room, and zone of attack**: `Papers.arxiv_2509_17170.blockers`,
  `Papers.arxiv_2509_17170.maxBlockers`, `Papers.arxiv_2509_17170.room`,
  `Papers.arxiv_2509_17170.IsInZoneOfAttack`, `Papers.arxiv_2509_17170.maxBlockers_le_row`,
  `Papers.arxiv_2509_17170.room_add_maxBlockers`,
  `Papers.arxiv_2509_17170.exists_card_blockers_eq_maxBlockers`.
- **Moved-row sets and room monotonicity**: `Papers.arxiv_2509_17170.movedRows`,
  `Papers.arxiv_2509_17170.length_sub_one_eq_sum_card_movedRows`,
  `Papers.arxiv_2509_17170.room_le_of_kohnertLe`,
  `Papers.arxiv_2509_17170.card_movedRows_le_room`.

## Source correspondence

- `Paper.tex` (Section `\label{sec:max}`, lines 320–380):
  - Blockers and room (`\label{thm:max}`, lines 322–330): `blockers`, `maxBlockers`, `room`.
  - Moved-row set and Equation (1) (`\label{eq:max}`, lines 348–354): `movedRows`,
    `length_sub_one_eq_sum_card_movedRows`.
  - Zone of attack and room monotonicity (`\label{lem:roomdecreasing}`, lines 357–368):
    `IsInZoneOfAttack`, `room_le_of_kohnertLe`.
  - Upper bound on moved rows (`\label{prop:upperbound}`, lines 370–380):
    `card_movedRows_le_room`.
-/

public section

namespace Papers.arxiv_2509_17170

/-! ### Blockers, Room, and Zone of Attack -/

/-- The blockers of row `r` in column `c'` of diagram `D`: all cells `(r', c') ∈ D` with
`r' ≤ r`. In the source paper this set is written `blockers_{D, c'}(r, c)` (which depends on
`r` and `c'`, not on `c`). -/
@[expose] def blockers (D : Diagram) (c' r : ℕ+) : Finset (ℕ+ × ℕ+) :=
  D.filter (fun p ↦ p.2 = c' ∧ p.1 ≤ r)

theorem blockers_def (D : Diagram) (c' r : ℕ+) :
    blockers D c' r = D.filter (fun p ↦ p.2 = c' ∧ p.1 ≤ r) := rfl

@[simp, grind =]
theorem mem_blockers_iff {D : Diagram} {c' r : ℕ+} {p : ℕ+ × ℕ+} :
    p ∈ blockers D c' r ↔ p ∈ D ∧ p.2 = c' ∧ p.1 ≤ r := Finset.mem_filter

private theorem card_Icc_one_pnat (r : ℕ+) : (Finset.Icc (1 : ℕ+) r).card = (r : ℕ) := by
  have hImg : (Finset.Icc (1 : ℕ+) r).image (fun x : ℕ+ ↦ (x : ℕ)) = Finset.Icc 1 (r : ℕ) := by
    ext n; simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨fun ⟨x, ⟨h1, hr⟩, hx⟩ ↦ hx ▸ ⟨(PNat.coe_le_coe _ _).mpr h1,
      (PNat.coe_le_coe _ _).mpr hr⟩, fun ⟨h1, hr⟩ ↦ ⟨⟨n, h1⟩, ⟨h1, hr⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ PNat.coe_injective, hImg, Nat.card_Icc]
  have := r.pos; omega

private theorem card_blockers_eq_card_colCells_filter_le (D : Diagram) (c' r : ℕ+) :
    (blockers D c' r).card = ((colCells D c').filter (· ≤ r)).card := by
  have hImg : (blockers D c' r).image Prod.fst = (colCells D c').filter (· ≤ r) := by
    ext s; simp only [Finset.mem_image, mem_blockers_iff, Finset.mem_filter, mem_colCells_iff,
      Prod.exists]
    exact ⟨fun ⟨_, _, ⟨hmem, hb, ha⟩, hs⟩ ↦ hs ▸ hb ▸ ⟨hmem, ha⟩,
      fun ⟨hmem, hs⟩ ↦ ⟨s, c', ⟨hmem, rfl, hs⟩, rfl⟩⟩
  rw [← hImg]
  refine (Finset.card_image_of_injOn fun p hp q hq hpq ↦ ?_).symm
  rw [Finset.mem_coe, mem_blockers_iff] at hp hq
  exact Prod.ext hpq (hp.2.1.trans hq.2.1.symm)

/-- The number of blockers in any column `c'` weakly below row `r` is at most `r`. -/
theorem card_blockers_le_row (D : Diagram) (c' r : ℕ+) : (blockers D c' r).card ≤ (r : ℕ) := by
  rw [card_blockers_eq_card_colCells_filter_le, ← card_Icc_one_pnat r]
  exact Finset.card_le_card fun s hs ↦ Finset.mem_Icc.mpr ⟨one_le, (Finset.mem_filter.mp hs).2⟩

/-- Column `c'` has exactly `r` blockers weakly below row `r` iff every position `(r', c')` with
`r' ≤ r` is occupied in `D`. -/
theorem card_blockers_eq_row_iff (D : Diagram) (c' r : ℕ+) :
    (blockers D c' r).card = (r : ℕ) ↔ ∀ r' : ℕ+, r' ≤ r → (r', c') ∈ D := by
  rw [card_blockers_eq_card_colCells_filter_le, ← card_Icc_one_pnat r]
  have hSub : (colCells D c').filter (· ≤ r) ⊆ Finset.Icc (1 : ℕ+) r := fun s hs ↦
    Finset.mem_Icc.mpr ⟨one_le, (Finset.mem_filter.mp hs).2⟩
  refine ⟨fun hEq r' hr' ↦ ?_, fun hall ↦ ?_⟩
  · have hSet := Finset.eq_of_subset_of_card_le hSub (le_of_eq hEq.symm)
    exact mem_colCells_iff.mp
      (Finset.mem_filter.mp (hSet.symm ▸ Finset.mem_Icc.mpr ⟨one_le, hr'⟩)).1
  · have hEq : (colCells D c').filter (· ≤ r) = Finset.Icc (1 : ℕ+) r := by
      ext s; simp only [Finset.mem_filter, mem_colCells_iff, Finset.mem_Icc, one_le, true_and]
      exact ⟨And.right, fun hs ↦ ⟨hall s hs, hs⟩⟩
    rw [hEq]

private theorem card_blockers_eq_zero_of_notMem_nonemptyCols {D : Diagram} {c' r : ℕ+}
    (hc' : c' ∉ nonemptyCols D) : (blockers D c' r).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; obtain ⟨hpD, hpcol, _⟩ := mem_blockers_iff.mp hp
  exact hc' (mem_nonemptyCols_iff.mpr ⟨p.1, hpcol ▸ hpD⟩)

/-- The maximum number of blockers of row `r` over all columns `c' ≥ c` in diagram `D`. -/
@[expose] def maxBlockers (D : Diagram) (r c : ℕ+) : ℕ :=
  ((nonemptyCols D).filter (c ≤ ·)).sup (fun c' ↦ (blockers D c' r).card)

theorem maxBlockers_def (D : Diagram) (r c : ℕ+) :
    maxBlockers D r c =
      ((nonemptyCols D).filter (c ≤ ·)).sup (fun c' ↦ (blockers D c' r).card) := rfl

/-- For every column `c' ≥ c`, the number of blockers in column `c'` below row `r` is at most
`maxBlockers D r c`. -/
theorem card_blockers_le_maxBlockers (D : Diagram) (r c c' : ℕ+) (hcc' : c ≤ c') :
    (blockers D c' r).card ≤ maxBlockers D r c := by
  by_cases hc' : c' ∈ nonemptyCols D
  · exact Finset.le_sup (f := fun col ↦ (blockers D col r).card) (Finset.mem_filter.mpr ⟨hc', hcc'⟩)
  · rw [card_blockers_eq_zero_of_notMem_nonemptyCols hc']; exact Nat.zero_le _

theorem maxBlockers_le_iff {D : Diagram} {r c : ℕ+} {k : ℕ} :
    maxBlockers D r c ≤ k ↔ ∀ c' : ℕ+, c ≤ c' → (blockers D c' r).card ≤ k :=
  ⟨fun h c' hcc' ↦ le_trans (card_blockers_le_maxBlockers D r c c' hcc') h, fun h ↦ by
    rw [maxBlockers_def, Finset.sup_le_iff]
    exact fun c' hc' ↦ h c' (Finset.mem_filter.mp hc').2⟩

/-- `maxBlockers D r c` never exceeds the row index `r`. -/
theorem maxBlockers_le_row (D : Diagram) (r c : ℕ+) : maxBlockers D r c ≤ (r : ℕ) :=
  maxBlockers_le_iff.mpr fun c' _ ↦ card_blockers_le_row D c' r

/-- If `(r, c) ∈ D`, then `maxBlockers D r c` is positive and attained by some column `c' ≥ c`. -/
theorem exists_card_blockers_eq_maxBlockers {D : Diagram} {r c : ℕ+} (h : (r, c) ∈ D) :
    ∃ c' : ℕ+, c ≤ c' ∧ (blockers D c' r).card = maxBlockers D r c ∧ 1 ≤ maxBlockers D r c := by
  have hne : ((nonemptyCols D).filter (c ≤ ·)).Nonempty :=
    ⟨c, Finset.mem_filter.mpr ⟨mem_nonemptyCols_iff.mpr ⟨r, h⟩, le_rfl⟩⟩
  obtain ⟨c', hc'mem, hsup⟩ :=
    Finset.exists_mem_eq_sup _ hne (fun col ↦ (blockers D col r).card)
  have h1 : 1 ≤ maxBlockers D r c := le_trans
    (Finset.card_pos.mpr ⟨(r, c), mem_blockers_iff.mpr ⟨h, rfl, le_rfl⟩⟩)
    (card_blockers_le_maxBlockers D r c c le_rfl)
  exact ⟨c', (Finset.mem_filter.mp hc'mem).2, hsup.symm, h1⟩

/-- The room `room_D(r, c) = r - max_{c' ≥ c} |blockers_{D, c'}(r, c)|` of position `(r, c)` in
diagram `D`. -/
@[expose] def room (D : Diagram) (r c : ℕ+) : ℕ := (r : ℕ) - maxBlockers D r c
theorem room_def (D : Diagram) (r c : ℕ+) : room D r c = (r : ℕ) - maxBlockers D r c := rfl

/-- The natural-number subtraction in `room D r c` is exact:
`room D r c + maxBlockers D r c = r`. -/
theorem room_add_maxBlockers (D : Diagram) (r c : ℕ+) :
    room D r c + maxBlockers D r c = (r : ℕ) := Nat.sub_add_cancel (maxBlockers_le_row D r c)

/-- If `(r, c) ∈ D` and row `r` admits no nontrivial Kohnert move, then `room D r c = 0`. -/
theorem room_eq_zero_of_kohnertMove_eq_self {D : Diagram} {r c : ℕ+}
    (hmem : (r, c) ∈ D) (hfix : kohnertMove D r = D) : room D r c = 0 := by
  obtain ⟨c', hrm, _⟩ := existsUnique_isRightmostInRow_of_mem hmem
  have hcard : (blockers D c' r).card = (r : ℕ) := (card_blockers_eq_row_iff D c' r).mpr
    fun r' hr' ↦ (lt_or_eq_of_le hr').elim (kohnertMove_eq_self_iff_forall.mp hfix c' hrm r')
      (· ▸ hrm.mem)
  have hge : (r : ℕ) ≤ maxBlockers D r c :=
    hcard ▸ card_blockers_le_maxBlockers D r c c' (hrm.le_of_mem hmem)
  have hle := maxBlockers_le_row D r c; rw [room_def]; omega

/-- A cell `(r', c') ∈ D` lies in the zone of attack of `(r, c)` if `(r', c') ≠ (r, c)`,
`r' ≤ r`, and `c ≤ c'`. -/
@[expose] def IsInZoneOfAttack (D : Diagram) (r c r' c' : ℕ+) : Prop :=
  (r', c') ∈ D ∧ (r', c') ≠ (r, c) ∧ r' ≤ r ∧ c ≤ c'
theorem isInZoneOfAttack_def (D : Diagram) (r c r' c' : ℕ+) :
    IsInZoneOfAttack D r c r' c' ↔ (r', c') ∈ D ∧ (r', c') ≠ (r, c) ∧ r' ≤ r ∧ c ≤ c' := Iff.rfl

/-! ### Moved-Row Set `R_Γ(D₀, r, c)` and Equation (1) -/

/-- Every diagram in a Kohnert chain starting at `D₀` is reachable from `D₀`. -/
theorem isKohnertChain_kohnertLe {D₀ : Diagram} {L : List Diagram}
    (hchain : IsKohnertChain L) (hhead : L.head? = some D₀) : ∀ D ∈ L, KohnertLe D D₀ := by
  have hEq : L.head hchain.1 = D₀ := by
    cases L with
    | nil => exact absurd rfl hchain.1
    | cons d _ =>
      simp only [List.head_cons]
      simpa only [List.head?_cons, Option.some.injEq] using hhead
  intro D hD; exact hEq ▸ hchain.head_kohnertLe_of_mem hD

/-- The finite set `R_Γ(D₀, r, c)` of rows at which Kohnert moves along the chain `L` act directly
on the standard `r`-cell in column `c` (relative to `D₀`). Returns `∅` if `(r, c) ∉ D₀`. -/
@[expose] def movedRows (D₀ : Diagram) :
    (L : List Diagram) → (∀ D ∈ L, KohnertLe D D₀) → ℕ+ → ℕ+ → Finset ℕ+
  | [], _, _, _ => ∅
  | [_], _, _, _ => ∅
  | D₁ :: D₂ :: rest, hsub, r, c =>
    let tail := movedRows D₀ (D₂ :: rest) (fun D hD ↦ hsub D (List.mem_cons_of_mem D₁ hD)) r c
    if hrc : (r, c) ∈ D₀ then
      let r₁ := standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc
      if D₂ = kohnertMove D₁ r₁ ∧ D₂ ≠ D₁ ∧ (∀ c' ∈ rowCells D₁ r₁, c' ≤ c) then
        insert r₁ tail
      else tail
    else ∅

@[simp, grind =]
theorem movedRows_nil (D₀ : Diagram) (hsub : ∀ D ∈ ([] : List Diagram), KohnertLe D D₀)
    (r c : ℕ+) : movedRows D₀ [] hsub r c = ∅ := rfl

@[simp, grind =]
theorem movedRows_singleton (D₀ D₁ : Diagram) (hsub : ∀ D ∈ [D₁], KohnertLe D D₀) (r c : ℕ+) :
    movedRows D₀ [D₁] hsub r c = ∅ := rfl

/-- Defining step equation of `movedRows` on a chain with at least two diagrams. -/
theorem movedRows_cons_cons (D₀ D₁ D₂ : Diagram) (rest : List Diagram)
    (hsub : ∀ D ∈ D₁ :: D₂ :: rest, KohnertLe D D₀) (r c : ℕ+) :
    movedRows D₀ (D₁ :: D₂ :: rest) hsub r c =
      let tail :=
        movedRows D₀ (D₂ :: rest) (fun D hD ↦ hsub D (List.mem_cons_of_mem D₁ hD)) r c
      if hrc : (r, c) ∈ D₀ then
        let r₁ := standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc
        if D₂ = kohnertMove D₁ r₁ ∧ D₂ ≠ D₁ ∧ (∀ c' ∈ rowCells D₁ r₁, c' ≤ c) then
          insert r₁ tail
        else tail
      else ∅ := rfl

theorem movedRows_congr {D₀ : Diagram} {L₁ L₂ : List Diagram} (hL : L₁ = L₂)
    (h₁ : ∀ D ∈ L₁, KohnertLe D D₀) (h₂ : ∀ D ∈ L₂, KohnertLe D D₀) (r c : ℕ+) :
    movedRows D₀ L₁ h₁ r c = movedRows D₀ L₂ h₂ r c := by subst hL; rfl

theorem movedRows_cons_cons_hit {D₀ D₁ D₂ : Diagram} {rest : List Diagram}
    {hsub : ∀ D ∈ D₁ :: D₂ :: rest, KohnertLe D D₀} {r c : ℕ+} (hrc : (r, c) ∈ D₀)
    (hstep : D₂ = kohnertMove D₁
      (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc))
    (hne : D₂ ≠ D₁)
    (hrm : IsRightmostInRow D₁
      (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc) c) :
    movedRows D₀ (D₁ :: D₂ :: rest) hsub r c =
      insert (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc)
        (movedRows D₀ (D₂ :: rest) (fun D hD ↦ hsub D (List.mem_cons_of_mem D₁ hD)) r c) := by
  have hall : ∀ c' ∈ rowCells D₁ (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc),
      c' ≤ c := fun c' hc' ↦ hrm.le_of_mem (mem_rowCells_iff.mp hc')
  rw [movedRows, dite_eq_left hrc]; exact ite_eq_left ⟨hstep, hne, hall⟩

theorem movedRows_cons_cons_miss {D₀ D₁ D₂ : Diagram} {rest : List Diagram}
    {hsub : ∀ D ∈ D₁ :: D₂ :: rest, KohnertLe D D₀} {r c : ℕ+} (hrc : (r, c) ∈ D₀)
    (hmiss : ¬ (D₂ = kohnertMove D₁
        (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc) ∧
      D₂ ≠ D₁ ∧
      IsRightmostInRow D₁ (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc) c)) :
    movedRows D₀ (D₁ :: D₂ :: rest) hsub r c =
      movedRows D₀ (D₂ :: rest) (fun D hD ↦ hsub D (List.mem_cons_of_mem D₁ hD)) r c := by
  have hcond : ¬ (D₂ = kohnertMove D₁
        (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc) ∧
      D₂ ≠ D₁ ∧
      ∀ c' ∈ rowCells D₁ (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc),
        c' ≤ c) := fun ⟨h1, h2, h3⟩ ↦
    hmiss ⟨h1, h2, (isRightmostInRow_def _ _ _).mpr
      ⟨standardCellRow_mem D₀ D₁ _ r c hrc, fun c' hc' ↦ h3 c' (mem_rowCells_iff.mpr hc')⟩⟩
  rw [movedRows, dite_eq_left hrc]; exact ite_eq_right hcond

private theorem mem_movedRows_le_standardCellRow {D₀ D₁ : Diagram} {rest : List Diagram}
    (hchain : IsKohnertChain (D₁ :: rest))
    (hsub : ∀ D ∈ D₁ :: rest, KohnertLe D D₀) {r c s : ℕ+} (hrc : (r, c) ∈ D₀)
    (hs : s ∈ movedRows D₀ (D₁ :: rest) hsub r c) :
    s ≤ standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc := by
  induction rest generalizing D₁ with
  | nil => simp only [movedRows_singleton, Finset.notMem_empty] at hs
  | cons D₂ rest' ih =>
    obtain ⟨hstep, htail⟩ := isKohnertChain_cons_cons.mp hchain
    have hsub' : ∀ D ∈ D₂ :: rest', KohnertLe D D₀ :=
      fun D hD ↦ hsub D (List.mem_cons_of_mem D₁ hD)
    have hdec := standardCellRow_le_of_kohnertStep (hsub D₁ (List.mem_cons_self ..)) hstep r c hrc
    rw [movedRows, dite_eq_left hrc] at hs
    dsimp only at hs
    split_ifs at hs with hcond
    · exact (Finset.mem_insert.mp hs).elim (· ▸ le_rfl) fun h ↦ le_trans (ih htail hsub' h) hdec
    · exact le_trans (ih htail hsub' hs) hdec

theorem card_movedRows_cons_cons_hit {D₀ D₁ D₂ : Diagram} {rest : List Diagram}
    (hchain : IsKohnertChain (D₁ :: D₂ :: rest))
    (hsub : ∀ D ∈ D₁ :: D₂ :: rest, KohnertLe D D₀) {r c : ℕ+} (hrc : (r, c) ∈ D₀)
    (hstep : D₂ = kohnertMove D₁
      (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc))
    (hne : D₂ ≠ D₁)
    (hrm : IsRightmostInRow D₁
      (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc) c) :
    (movedRows D₀ (D₁ :: D₂ :: rest) hsub r c).card =
      (movedRows D₀ (D₂ :: rest)
        (fun D hD ↦ hsub D (List.mem_cons_of_mem D₁ hD)) r c).card + 1 := by
  rw [movedRows_cons_cons_hit hrc hstep hne hrm]
  set r₁ := standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc
  have hsub' : ∀ D ∈ D₂ :: rest, KohnertLe D D₀ := fun D hD ↦ hsub D (List.mem_cons_of_mem D₁ hD)
  obtain ⟨c', s', hrm', htgt', hEq'⟩ :=
    exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne (hstep ▸ hne)
  have hc' : c' = c := hrm'.unique hrm
  rw [hc'] at htgt' hEq'
  have hdec := standardCellRow_step_of_eq_col_between
    (hsub D₁ (List.mem_cons_self ..)) (hsub' D₂ (List.mem_cons_self ..)) hrc
    htgt' (hstep.trans hEq') htgt'.lt le_rfl
  refine Finset.card_insert_of_notMem fun hmem ↦ ?_
  have hle := mem_movedRows_le_standardCellRow (isKohnertChain_cons_cons.mp hchain).2 hsub' hrc hmem
  have hlt : (standardCellRow D₀ D₂ (hsub' D₂ (List.mem_cons_self ..)) r c hrc : ℕ) < (r₁ : ℕ) := by
    change _ < (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc : ℕ); omega
  have := (PNat.coe_le_coe _ _).mpr hle; omega

/-- For any Kohnert chain `L` in `P(D₀)`, the number of moves `L.length - 1` equals the sum over
all cells `(r, c) ∈ D₀` of `|R_L(D₀, r, c)|`. -/
theorem length_sub_one_eq_sum_card_movedRows {D₀ : Diagram} {L : List Diagram}
    (hchain : IsKohnertChain L) (hsub : ∀ D ∈ L, KohnertLe D D₀) :
    L.length - 1 = ∑ p ∈ D₀, (movedRows D₀ L hsub p.1 p.2).card := by
  match L with
  | [] => exact absurd rfl hchain.1
  | [D₁] =>
    simp only [List.length_singleton, Nat.sub_self, movedRows_singleton, Finset.card_empty,
      Finset.sum_const_zero]
  | D₁ :: D₂ :: rest =>
    obtain ⟨hstep, htail⟩ := isKohnertChain_cons_cons.mp hchain
    have hsub' : ∀ D ∈ D₂ :: rest, KohnertLe D D₀ :=
      fun D hD ↦ hsub D (List.mem_cons_of_mem D₁ hD)
    have ih := length_sub_one_eq_sum_card_movedRows htail hsub'
    obtain ⟨s, hrEq, hne⟩ := hstep
    obtain ⟨c₀, _, hrm, _, _⟩ :=
      exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne (hrEq.symm ▸ hne)
    have hD₁ : KohnertLe D₁ D₀ := hsub D₁ (List.mem_cons_self ..)
    set r₀ := standardLabeling D₀ D₁ hD₁ ⟨(s, c₀), hrm.mem⟩
    have hr₀c₀ : (r₀, c₀) ∈ D₀ := by
      rw [← mem_colCells_iff, ← colLabelSet_superStandardLabeling,
        ← isColEquiv_standardLabeling_superStandard D₀ D₁ hD₁ c₀, mem_colLabelSet_iff]
      exact ⟨s, hrm.mem, rfl⟩
    have hrowEq : standardCellRow D₀ D₁ hD₁ r₀ c₀ hr₀c₀ = s :=
      (standardCellRow_eq_iff hD₁ hr₀c₀ hrm.mem).mpr rfl
    have hhit : (movedRows D₀ (D₁ :: D₂ :: rest) hsub r₀ c₀).card =
        (movedRows D₀ (D₂ :: rest) hsub' r₀ c₀).card + 1 :=
      card_movedRows_cons_cons_hit hchain hsub hr₀c₀ (hrowEq.symm ▸ hrEq.symm) hne
        (hrowEq.symm ▸ hrm)
    have hother : ∀ p ∈ D₀.erase (r₀, c₀),
        (movedRows D₀ (D₁ :: D₂ :: rest) hsub p.1 p.2).card =
          (movedRows D₀ (D₂ :: rest) hsub' p.1 p.2).card := by
      intro ⟨r, c⟩ hp
      obtain ⟨hpne, hpD₀⟩ := Finset.mem_erase.mp hp
      rw [movedRows_cons_cons_miss hpD₀]
      rintro ⟨hstep', _, hrm'⟩
      have hsEq : standardCellRow D₀ D₁ hD₁ r c hpD₀ = s :=
        kohnertMove_injective_row (hstep'.symm.trans hrEq.symm) (hstep' ▸ hne)
      have hcEq : c = c₀ := (hsEq ▸ hrm').unique hrm
      subst hcEq
      have hrEq' : r = r₀ := by
        have h1 := standardLabeling_standardCellRow D₀ D₁ hD₁ r c hpD₀
        rw [← h1]; congr 1; exact Subtype.ext (Prod.ext hsEq rfl)
      exact hpne (Prod.ext hrEq' rfl)
    rw [← Finset.add_sum_erase _ _ hr₀c₀, hhit, Finset.sum_congr rfl hother]
    rw [← Finset.add_sum_erase D₀ (fun p ↦ (movedRows D₀ (D₂ :: rest) hsub' p.1 p.2).card) hr₀c₀]
      at ih
    simp only [List.length_cons] at ih ⊢; omega

/-! ### Room Monotonicity (Lemma 3.2) and Upper Bound (Proposition 3.3) -/

private theorem blockers_insert_erase_ne_col {D₁ D₂ : Diagram} {s s' d c' r : ℕ+}
    (hEq : D₂ = insert (s', d) (D₁.erase (s, d))) (hdc' : d ≠ c') :
    blockers D₂ c' r = blockers D₁ c' r := by
  ext ⟨a, b⟩
  simp only [mem_blockers_iff, hEq, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
  exact ⟨fun ⟨hx, hb, hle⟩ ↦ hx.elim (fun h ↦ absurd (h.2.symm.trans hb) hdc')
      fun ⟨_, hmem⟩ ↦ ⟨hmem, hb, hle⟩,
    fun ⟨hmem, hb, hle⟩ ↦ ⟨Or.inr ⟨fun h ↦ hdc' (h.2.symm.trans hb), hmem⟩, hb, hle⟩⟩

private theorem card_blockers_insert_erase_same_col_of_le {D₁ D₂ : Diagram} {s s' d r : ℕ+}
    (hrm : IsRightmostInRow D₁ s d) (htgt : IsKohnertTarget D₁ s s' d)
    (hEq : D₂ = insert (s', d) (D₁.erase (s, d))) (hsr : s ≤ r) :
    (blockers D₂ d r).card = (blockers D₁ d r).card := by
  have hSet : blockers D₂ d r = insert (s', d) ((blockers D₁ d r).erase (s, d)) := by
    ext ⟨a, b⟩
    simp only [mem_blockers_iff, hEq, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
    exact ⟨fun ⟨hx, hb, hle⟩ ↦ hx.elim (fun ⟨rfl, rfl⟩ ↦ Or.inl ⟨rfl, rfl⟩)
        fun ⟨hne, hmem⟩ ↦ Or.inr ⟨hne, hmem, hb, hle⟩,
      fun hx ↦ hx.elim (fun ⟨rfl, rfl⟩ ↦ ⟨Or.inl ⟨rfl, rfl⟩, rfl, le_trans (le_of_lt htgt.lt) hsr⟩)
        fun ⟨hne, hmem, hb, hle⟩ ↦ ⟨Or.inr ⟨hne, hmem⟩, hb, hle⟩⟩
  have hs'not : (s', d) ∉ (blockers D₁ d r).erase (s, d) := fun h ↦
    htgt.notMem (mem_blockers_iff.mp (Finset.mem_of_mem_erase h)).1
  have hsin : (s, d) ∈ blockers D₁ d r := mem_blockers_iff.mpr ⟨hrm.mem, rfl, hsr⟩
  rw [hSet, Finset.card_insert_of_notMem hs'not, Finset.card_erase_add_one hsin]

private theorem maxBlockers_eq_of_card_eq {D₁ D₂ : Diagram} {r₁ r₂ c : ℕ+}
    (hcol : ∀ c' : ℕ+, c ≤ c' → (blockers D₂ c' r₂).card = (blockers D₁ c' r₁).card) :
    maxBlockers D₂ r₂ c = maxBlockers D₁ r₁ c := by
  apply le_antisymm <;> rw [maxBlockers_le_iff] <;> intro c' hcc'
  · rw [hcol c' hcc']; exact card_blockers_le_maxBlockers D₁ r₁ c c' hcc'
  · rw [← hcol c' hcc']; exact card_blockers_le_maxBlockers D₂ r₂ c c' hcc'

theorem room_eq_of_kohnertStep_of_row_le {D₀ D₁ D₂ : Diagram} {s s' d r c : ℕ+}
    (h₁ : KohnertLe D₁ D₀) (h₂ : KohnertLe D₂ D₀) (hrc : (r, c) ∈ D₀)
    (hrm : IsRightmostInRow D₁ s d) (htgt : IsKohnertTarget D₁ s s' d)
    (hEq : D₂ = insert (s', d) (D₁.erase (s, d)))
    (hsle : s ≤ standardCellRow D₀ D₁ h₁ r c hrc)
    (hneq : (s, d) ≠ (standardCellRow D₀ D₁ h₁ r c hrc, c)) :
    room D₂ (standardCellRow D₀ D₂ h₂ r c hrc) c =
      room D₁ (standardCellRow D₀ D₁ h₁ r c hrc) c := by
  set r₁ := standardCellRow D₀ D₁ h₁ r c hrc
  have hr₂ : standardCellRow D₀ D₂ h₂ r c hrc = r₁ := by
    by_cases hdc : d = c
    · subst hdc
      exact standardCellRow_step_of_eq_col_outside h₁ h₂ hrc hrm htgt hEq
        (Or.inr (lt_of_le_of_ne hsle fun h ↦ hneq (Prod.ext h rfl)))
    · exact standardCellRow_step_of_ne_col h₁ h₂ hrc hEq hdc
  have hmax : maxBlockers D₂ r₁ c = maxBlockers D₁ r₁ c := maxBlockers_eq_of_card_eq fun c' _ ↦ by
    by_cases hdc' : d = c'
    · subst hdc'; exact card_blockers_insert_erase_same_col_of_le hrm htgt hEq hsle
    · rw [blockers_insert_erase_ne_col hEq hdc']
  rw [hr₂, room_def, room_def, hmax]

private theorem card_blockers_step_gt {D₁ D₂ : Diagram} {r₁ r₂ s' c c' : ℕ+}
    (hrm : IsRightmostInRow D₁ r₁ c) (hEq : D₂ = insert (s', c) (D₁.erase (r₁, c)))
    (hr₂ : (r₂ : ℕ) + 1 = (r₁ : ℕ)) (hgt : c < c') :
    blockers D₂ c' r₂ = blockers D₁ c' r₁ := by
  rw [blockers_insert_erase_ne_col hEq (ne_of_lt hgt)]
  ext ⟨a, b⟩; simp only [mem_blockers_iff]
  refine ⟨fun ⟨hmem, hb, hle⟩ ↦ ⟨hmem, hb, le_trans hle ((PNat.coe_le_coe _ _).mp (by omega))⟩,
    fun ⟨hmem, hb, hle⟩ ↦ ⟨hmem, hb, (PNat.coe_le_coe _ _).mp ?_⟩⟩
  have hne : a ≠ r₁ := fun hEq' ↦ not_le_of_gt hgt (hrm.le_of_mem (hb ▸ hEq' ▸ hmem))
  have h1 := (PNat.coe_le_coe _ _).mpr hle
  have h2 : (a : ℕ) ≠ (r₁ : ℕ) := fun h ↦ hne (PNat.eq h); omega

theorem room_add_one_of_kohnertStep_hit {D₀ D₁ D₂ : Diagram} {s' r c : ℕ+}
    (h₁ : KohnertLe D₁ D₀) (h₂ : KohnertLe D₂ D₀) (hrc : (r, c) ∈ D₀)
    (hrm : IsRightmostInRow D₁ (standardCellRow D₀ D₁ h₁ r c hrc) c)
    (htgt : IsKohnertTarget D₁ (standardCellRow D₀ D₁ h₁ r c hrc) s' c)
    (hEq : D₂ = insert (s', c) (D₁.erase (standardCellRow D₀ D₁ h₁ r c hrc, c))) :
    room D₂ (standardCellRow D₀ D₂ h₂ r c hrc) c + 1 =
      room D₁ (standardCellRow D₀ D₁ h₁ r c hrc) c := by
  set r₁ := standardCellRow D₀ D₁ h₁ r c hrc; set r₂ := standardCellRow D₀ D₂ h₂ r c hrc
  have hr₂ : (r₂ : ℕ) + 1 = (r₁ : ℕ) :=
    standardCellRow_step_of_eq_col_between h₁ h₂ hrc htgt hEq htgt.lt le_rfl
  have hmax : maxBlockers D₂ r₂ c = maxBlockers D₁ r₁ c :=
    maxBlockers_eq_of_card_eq fun c' hcc' ↦ by
      rcases eq_or_lt_of_le hcc' with rfl | hgt
      · have hSet : blockers D₂ c r₂ = insert (s', c) ((blockers D₁ c r₁).erase (r₁, c)) := by
          ext ⟨a, b⟩
          simp only [mem_blockers_iff, hEq, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
          refine ⟨fun ⟨hx, hb, hle⟩ ↦ ?_, fun hx ↦ ?_⟩
          · rcases hx with ⟨rfl, rfl⟩ | ⟨hne, hmem⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨hne, hmem, hb, le_trans hle ((PNat.coe_le_coe _ _).mp (by omega))⟩
          · rcases hx with ⟨rfl, rfl⟩ | ⟨hne, hmem, hb, hle⟩
            · exact ⟨Or.inl ⟨rfl, rfl⟩, rfl, (PNat.coe_le_coe _ _).mp
                (by have := (PNat.coe_lt_coe _ _).mpr htgt.lt; omega)⟩
            · have ha : a ≤ r₂ := (PNat.coe_le_coe _ _).mp (by
                have h1 := (PNat.coe_le_coe _ _).mpr hle
                have h2 : (a : ℕ) ≠ (r₁ : ℕ) := fun h ↦ hne (Prod.ext (PNat.eq h) hb); omega)
              exact ⟨Or.inr ⟨hne, hmem⟩, hb, ha⟩
        have hs'not : (s', c) ∉ (blockers D₁ c r₁).erase (r₁, c) := fun h ↦
          htgt.notMem (mem_blockers_iff.mp (Finset.mem_of_mem_erase h)).1
        have hr₁in : (r₁, c) ∈ blockers D₁ c r₁ := mem_blockers_iff.mpr ⟨hrm.mem, rfl, le_rfl⟩
        rw [hSet, Finset.card_insert_of_notMem hs'not, Finset.card_erase_add_one hr₁in]
      · rw [card_blockers_step_gt hrm hEq hr₂ hgt]
  have h1 := room_add_maxBlockers D₁ r₁ c; have h2 := room_add_maxBlockers D₂ r₂ c; omega

theorem room_le_of_kohnertStep {D₀ D₁ D₂ : Diagram}
    (h₁ : KohnertLe D₁ D₀) (hstep : KohnertStep D₁ D₂) (r c : ℕ+) (hrc : (r, c) ∈ D₀) :
    room D₂ (standardCellRow D₀ D₂ (hstep.kohnertLe.trans h₁) r c hrc) c ≤
      room D₁ (standardCellRow D₀ D₁ h₁ r c hrc) c := by
  set h₂ := hstep.kohnertLe.trans h₁
  set r₁ := standardCellRow D₀ D₁ h₁ r c hrc; set r₂ := standardCellRow D₀ D₂ h₂ r c hrc
  obtain ⟨s, d, s', hrm, htgt, hEq⟩ := hstep.exists_isRightmostInRow_isKohnertTarget
  rcases lt_trichotomy d c with hdc | rfl | hcd
  · have hrEq : r₂ = r₁ := standardCellRow_step_of_ne_col h₁ h₂ hrc hEq (ne_of_lt hdc)
    have hmax : maxBlockers D₂ r₁ c = maxBlockers D₁ r₁ c := maxBlockers_eq_of_card_eq fun c' hcc' ↦
      by rw [blockers_insert_erase_ne_col hEq (ne_of_lt (lt_of_lt_of_le hdc hcc'))]
    rw [hrEq, room_def, room_def, hmax]
  · by_cases hbt : s' < r₁ ∧ r₁ ≤ s
    · have hrdec : (r₂ : ℕ) + 1 = (r₁ : ℕ) :=
        standardCellRow_step_of_eq_col_between h₁ h₂ hrc htgt hEq hbt.1 hbt.2
      have hmax : maxBlockers D₁ r₁ d ≤ maxBlockers D₂ r₂ d + 1 := by
        rw [maxBlockers_le_iff]; intro c' hcc'
        rcases eq_or_lt_of_le hcc' with rfl | hgt
        · have hSplit : ∀ (D : Diagram) (t : ℕ+), (t, d) ∈ D →
              (blockers D d t).card = ((colCells D d).filter (· < t)).card + 1 := fun D t ht ↦ by
            rw [card_blockers_eq_card_colCells_filter_le]
            have hEqSet :
                (colCells D d).filter (· ≤ t) = insert t ((colCells D d).filter (· < t)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨hx, hle⟩ ↦ (eq_or_lt_of_le hle).elim Or.inl (fun h ↦ Or.inr ⟨hx, h⟩),
                fun h ↦ h.elim (fun hEq' ↦ hEq'.symm ▸ ⟨mem_colCells_iff.mpr ht, le_rfl⟩)
                  (fun ⟨hx, hlt⟩ ↦ ⟨hx, le_of_lt hlt⟩)⟩
            rw [hEqSet, Finset.card_insert_of_notMem (by simp only [Finset.mem_filter, lt_irrefl,
              and_false, not_false_eq_true])]
          have hrank : ((colCells D₂ d).filter (· < r₂)).card =
              ((colCells D₁ d).filter (· < r₁)).card :=
            ((standardCellRow_eq_iff_card_filter_lt h₂ hrc
              (standardCellRow_mem D₀ D₂ h₂ r d hrc)).mp rfl).symm.trans
              ((standardCellRow_eq_iff_card_filter_lt h₁ hrc
                (standardCellRow_mem D₀ D₁ h₁ r d hrc)).mp rfl)
          have hcardEq : (blockers D₁ d r₁).card = (blockers D₂ d r₂).card := by
            rw [hSplit D₁ r₁ (standardCellRow_mem D₀ D₁ h₁ r d hrc),
              hSplit D₂ r₂ (standardCellRow_mem D₀ D₂ h₂ r d hrc), hrank]
          exact le_trans (hcardEq ▸ card_blockers_le_maxBlockers D₂ r₂ d d le_rfl) (Nat.le_succ _)
        · have hSet : blockers D₂ c' r₂ = (blockers D₁ c' r₁).erase (r₁, c') := by
            rw [blockers_insert_erase_ne_col hEq (ne_of_lt hgt)]
            ext ⟨a, b⟩; simp only [mem_blockers_iff, Finset.mem_erase]
            refine ⟨fun ⟨hmem, hb, hle⟩ ↦ ⟨fun h ↦ by
                have ha := (Prod.mk.inj h).1; have := (PNat.coe_le_coe _ _).mpr hle
                subst ha; omega,
              hmem, hb, le_trans hle ((PNat.coe_le_coe _ _).mp (by omega))⟩,
              fun ⟨hne, hmem, hb, hle⟩ ↦ ⟨hmem, hb, (PNat.coe_le_coe _ _).mp ?_⟩⟩
            have h1 := (PNat.coe_le_coe _ _).mpr hle
            have h2 : (a : ℕ) ≠ (r₁ : ℕ) := fun h ↦ hne (Prod.ext (PNat.eq h) hb); omega
          have hle1 : (blockers D₁ c' r₁).card ≤ (blockers D₂ c' r₂).card + 1 := by
            rw [hSet]; by_cases hmem : (r₁, c') ∈ blockers D₁ c' r₁
            · rw [Finset.card_erase_add_one hmem]
            · rw [Finset.erase_eq_of_notMem hmem]; exact Nat.le_succ _
          exact le_trans hle1 (Nat.add_le_add_right
            (card_blockers_le_maxBlockers D₂ r₂ d c' (le_of_lt hgt)) 1)
      have hrm1 := room_add_maxBlockers D₁ r₁ d; have hrm2 := room_add_maxBlockers D₂ r₂ d; omega
    · have hout : r₁ ≤ s' ∨ s < r₁ :=
        (le_or_gt r₁ s').imp_right fun hgt ↦ lt_of_not_ge fun hs ↦ hbt ⟨hgt, hs⟩
      have hrEq : r₂ = r₁ := standardCellRow_step_of_eq_col_outside h₁ h₂ hrc hrm htgt hEq hout
      have hmax : maxBlockers D₂ r₁ d = maxBlockers D₁ r₁ d :=
        maxBlockers_eq_of_card_eq fun c' hcc' ↦ by
          rcases eq_or_lt_of_le hcc' with rfl | hgt
          · rcases hout with hle | hgt'
            · have hlt : r₁ < s' := lt_of_le_of_ne hle fun h ↦
                htgt.notMem (h ▸ standardCellRow_mem D₀ D₁ h₁ r d hrc)
              have hSet : blockers D₂ d r₁ = blockers D₁ d r₁ := by
                ext ⟨a, b⟩
                simp only [mem_blockers_iff, hEq, Finset.mem_insert, Finset.mem_erase,
                  Prod.mk.injEq]
                refine ⟨fun ⟨hx, hb, hal⟩ ↦ ?_, fun ⟨hmem, hb, hal⟩ ↦ ⟨Or.inr ⟨fun h ↦
                  ne_of_lt (lt_of_le_of_lt hal (lt_trans hlt htgt.lt)) (congrArg Prod.fst h),
                  hmem⟩, hb, hal⟩⟩
                rcases hx with ⟨rfl, _⟩ | ⟨_, hmem⟩
                · exact absurd (lt_of_le_of_lt hal hlt) (lt_irrefl _)
                · exact ⟨hmem, hb, hal⟩
              rw [hSet]
            · exact card_blockers_insert_erase_same_col_of_le hrm htgt hEq (le_of_lt hgt')
          · rw [blockers_insert_erase_ne_col hEq (ne_of_lt hgt)]
      rw [hrEq, room_def, room_def, hmax]
  · have hrEq : r₂ = r₁ := standardCellRow_step_of_ne_col h₁ h₂ hrc hEq (ne_of_gt hcd)
    have hmax : maxBlockers D₁ r₁ c ≤ maxBlockers D₂ r₁ c := by
      rw [maxBlockers_le_iff]; intro c' hcc'
      by_cases hdc' : d = c'
      · subst hdc'
        by_cases hsr : s ≤ r₁
        · rw [← card_blockers_insert_erase_same_col_of_le hrm htgt hEq hsr]
          exact card_blockers_le_maxBlockers D₂ r₁ c d hcc'
        · have hSub : blockers D₁ d r₁ ⊆ blockers D₂ d r₁ := fun ⟨a, b⟩ hp ↦ by
            obtain ⟨hmem, rfl, hal⟩ := mem_blockers_iff.mp hp
            exact mem_blockers_iff.mpr ⟨hEq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h ↦ hsr ((Prod.mk.inj h).1 ▸ hal), hmem⟩), rfl, hal⟩
          exact le_trans (Finset.card_le_card hSub) (card_blockers_le_maxBlockers D₂ r₁ c d hcc')
      · rw [← blockers_insert_erase_ne_col hEq hdc']
        exact card_blockers_le_maxBlockers D₂ r₁ c c' hcc'
    have hrm1 := room_add_maxBlockers D₁ r₁ c; have hrm2 := room_add_maxBlockers D₂ r₁ c
    rw [hrEq]; omega

/-- Room monotonicity along the Kohnert partial order: if `D₂ ⪯ D₁ ⪯ D₀`, then the room of the
standard `r`-cell in column `c` of `D₂` is at most that in `D₁`. -/
theorem room_le_of_kohnertLe (D₀ D₁ D₂ : Diagram) (h₁ : KohnertLe D₁ D₀) (h₂ : KohnertLe D₂ D₁)
    (r c : ℕ+) (hrc : (r, c) ∈ D₀) :
    room D₂ (standardCellRow D₀ D₂ (h₂.trans h₁) r c hrc) c ≤
      room D₁ (standardCellRow D₀ D₁ h₁ r c hrc) c := by
  rw [kohnertLe_def] at h₂
  induction h₂ with
  | refl => exact le_rfl
  | tail hpath hstep ih =>
    exact le_trans (room_le_of_kohnertStep
      (((kohnertLe_def _ _).mpr hpath).trans h₁) hstep r c hrc)
      (ih ((kohnertLe_def _ _).mpr hpath))

private theorem card_movedRows_le_room_aux {D₀ D₁ : Diagram} {rest : List Diagram}
    (hchain : IsKohnertChain (D₁ :: rest)) (hsub : ∀ D ∈ D₁ :: rest, KohnertLe D D₀)
    {r c : ℕ+} (hrc : (r, c) ∈ D₀) :
    (movedRows D₀ (D₁ :: rest) hsub r c).card ≤
      room D₁ (standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc) c := by
  induction rest generalizing D₁ with
  | nil => simp only [movedRows_singleton, Finset.card_empty, Nat.zero_le]
  | cons D₂ rest' ih =>
    obtain ⟨hstep, htail⟩ := isKohnertChain_cons_cons.mp hchain
    have hsub' : ∀ D ∈ D₂ :: rest', KohnertLe D D₀ :=
      fun D hD ↦ hsub D (List.mem_cons_of_mem D₁ hD)
    have ih' := ih htail hsub'
    set r₁ := standardCellRow D₀ D₁ (hsub D₁ (List.mem_cons_self ..)) r c hrc
    by_cases hhit : D₂ = kohnertMove D₁ r₁ ∧ D₂ ≠ D₁ ∧ IsRightmostInRow D₁ r₁ c
    · obtain ⟨hrEq, hne, hrm⟩ := hhit
      rw [card_movedRows_cons_cons_hit hchain hsub hrc hrEq hne hrm]
      obtain ⟨c', s', hrm', htgt', hEq'⟩ :=
        exists_isRightmostInRow_isKohnertTarget_of_kohnertMove_ne (hrEq ▸ hne)
      have hc' : c' = c := hrm'.unique hrm
      rw [hc'] at htgt' hEq'
      have hdrop := room_add_one_of_kohnertStep_hit
        (hsub D₁ (List.mem_cons_self ..)) (hsub' D₂ (List.mem_cons_self ..)) hrc
        hrm htgt' (hrEq.trans hEq')
      have hsub_le : (movedRows D₀ (D₂ :: rest') hsub' r c).card + 1 ≤ room D₁ r₁ c := by
        change (movedRows D₀ (D₂ :: rest') hsub' r c).card ≤
          room D₂ (standardCellRow D₀ D₂ _ r c hrc) c at ih'
        change room D₂ (standardCellRow D₀ D₂ _ r c hrc) c + 1 = room D₁ r₁ c at hdrop
        omega
      exact hsub_le
    · rw [movedRows_cons_cons_miss hrc hhit]
      exact le_trans ih' (room_le_of_kohnertStep (hsub D₁ (List.mem_cons_self ..)) hstep r c hrc)

/-- Upper bound on moved rows: for any Kohnert chain `L` starting at `D₀` and any cell
`(r, c) ∈ D₀`, the number of moves in `L` acting directly on the standard `r`-cell in column `c`
is at most `room D₀ r c`. -/
theorem card_movedRows_le_room (D₀ : Diagram) (L : List Diagram)
    (hchain : IsKohnertChain L) (hhead : L.head? = some D₀) (r c : ℕ+) (hrc : (r, c) ∈ D₀) :
    (movedRows D₀ L (isKohnertChain_kohnertLe hchain hhead) r c).card ≤ room D₀ r c := by
  cases L with
  | nil => exact absurd rfl hchain.1
  | cons D₁ rest =>
    have hD₁ : D₁ = D₀ := by simpa only [List.head?_cons, Option.some.injEq] using hhead
    subst hD₁
    simpa only [standardCellRow_self] using
      card_movedRows_le_room_aux hchain (isKohnertChain_kohnertLe hchain hhead) hrc

end Papers.arxiv_2509_17170
