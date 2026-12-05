module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.SwitchingOverview
import Mathlib.Tactic.FinCases

/-!
# Appendix WQH Switching Construction and Literal Block-Matrix Erratum

This module formalizes the Appendix construction (lines 1150–1167) and Erratum 4 for Abiad,
van de Berg, and Simoens, *Counting cospectral graphs obtained via switching* (`arXiv:2503.08627`),
under standard Lean axioms:

1. **Erratum 4 (`appendixLiteralGraph`, lines 1152–1155)**: defines `appendixLiteralGraph`
   mirroring the literal block matrix `A` (with `O` blocks at `(1,5), (2,6), (3,4)`) and proves
   `appendixLiteralGraph_not_isWQHSwitchingPair` (plus the concrete `k = 2, l = 2, t = 1` witness
   `appendixLiteralGraph_two_two_not_isWQHSwitchingPair`).
2. **Repaired Appendix construction (`appendixWQHGraph`, `appendixWQHSwitchedGraph`)**: replaces
   those three `O` blocks with `V₂` (taking `B` of order `l ≥ 2` and `k ≥ 2`), proves
   `appendixWQHGraph_isWQHSwitchingPair`, `appendixWQHGraph_wqhSwitch_eq`,
   `appendixWQHGraph_iso_switched`, and `appendixWQHGraph_no_fixing_iso`.

## Main declarations

- `Papers.«arxiv-2503.08627».AppendixVert`, `Papers.«arxiv-2503.08627».appendixSwitchEmb`,
  `Papers.«arxiv-2503.08627».appendixLiteralGraph`,
  `Papers.«arxiv-2503.08627».appendixLiteralGraph_not_isWQHSwitchingPair`,
  `Papers.«arxiv-2503.08627».appendixLiteralGraph_two_two_not_isWQHSwitchingPair`,
  `Papers.«arxiv-2503.08627».appendixWQHGraph`,
  `Papers.«arxiv-2503.08627».appendixWQHSwitchedGraph`,
  `Papers.«arxiv-2503.08627».appendixWQHGraph_isWQHSwitchingPair`,
  `Papers.«arxiv-2503.08627».appendixWQHGraph_wqhSwitch_eq`,
  `Papers.«arxiv-2503.08627».appendixWQHGraph_iso_switched`,
  `Papers.«arxiv-2503.08627».appendixWQHGraph_no_fixing_iso`

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`),
Appendix (lines 1146–1167).

## Formalization notes

Appendix (lines 1150–1167) writes `B` of order `k` (instead of `l`) and places `O` blocks at
`(1,5), (2,6), (3,4)` in `A`, violating the `WQH_{2k}`-switching condition; replacing those
three blocks with `V_2` repairs the construction.
-/

public section

namespace Papers.arxiv_2503_08627

open scoped Finset Matrix

/-- Six-block vertex type `(C₀ ∪ C₁ ∪ C₂) ⊕ (C₃ ∪ C₄ ∪ C₅)` for the Appendix WQH construction
(`C₀, C₁, C₂` of size `k`; `C₃, C₄, C₅` of size `l`). -/
abbrev AppendixVert (k l : ℕ) : Type := (Fin 3 × Fin k) ⊕ (Fin 3 × Fin l)

theorem appendixVert_def (k l : ℕ) :
    AppendixVert k l = ((Fin 3 × Fin k) ⊕ (Fin 3 × Fin l)) := by rfl

/-- Canonical embedding of the `2 * k` switching vertices onto `C₀ ∪ C₁ ⊆ Fin 3 × Fin k`. -/
def appendixSwitchEmb (k l : ℕ) : Fin (2 * k) ↪ AppendixVert k l where
  toFun i :=
    if h : i.1 < k then Sum.inl (0, ⟨i.1, h⟩)
    else Sum.inl (1, ⟨i.1 - k, by have := i.2; omega⟩)
  inj' i₁ i₂ h := Fin.ext <| by
    by_cases h₁ : i₁.1 < k <;> by_cases h₂ : i₂.1 < k <;>
      simp only [h₁, h₂, ↓reduceDIte, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at h
    · exact h.2
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · have := i₁.2; have := i₂.2; omega

theorem appendixSwitchEmb_apply_lt {k l : ℕ} {i : Fin (2 * k)} (h : i.1 < k) :
    appendixSwitchEmb k l i = Sum.inl (0, ⟨i.1, h⟩) := by
  simp only [appendixSwitchEmb]
  exact dite_eq_left h

theorem appendixSwitchEmb_apply_ge {k l : ℕ} {i : Fin (2 * k)} (h : ¬ i.1 < k) :
    appendixSwitchEmb k l i = Sum.inl (1, ⟨i.1 - k, by have := i.2; omega⟩) := by
  simp only [appendixSwitchEmb]
  exact dite_eq_right h

theorem mem_range_appendixSwitchEmb_iff (k l : ℕ) (v : AppendixVert k l) :
    v ∈ Set.range (appendixSwitchEmb k l) ↔
      ∃ (r : Fin 3) (i : Fin k), v = Sum.inl (r, i) ∧ (r = 0 ∨ r = 1) := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 < k
    · exact ⟨0, ⟨i.1, hi⟩, appendixSwitchEmb_apply_lt hi, Or.inl rfl⟩
    · exact ⟨1, ⟨i.1 - k, by have := i.2; omega⟩,
        appendixSwitchEmb_apply_ge hi, Or.inr rfl⟩
  · rintro ⟨r, i, rfl, rfl | rfl⟩
    · exact ⟨⟨i.1, by omega⟩, appendixSwitchEmb_apply_lt i.2⟩
    · refine ⟨⟨k + i.1, by omega⟩, ?_⟩
      have hge : ¬ k + i.1 < k := by omega
      rw [appendixSwitchEmb_apply_ge hge]
      simp

private lemma not_mem_range_inl_eq_two {k l : ℕ} {r : Fin 3} {c : Fin k}
    (hw : (Sum.inl (r, c) : AppendixVert k l) ∉ Set.range (appendixSwitchEmb k l)) : r = 2 := by
  fin_cases r
  · exact False.elim (hw ((mem_range_appendixSwitchEmb_iff k l _).mpr ⟨0, c, rfl, Or.inl rfl⟩))
  · exact False.elim (hw ((mem_range_appendixSwitchEmb_iff k l _).mpr ⟨1, c, rfl, Or.inr rfl⟩))
  · rfl

private def appendixLowerAdj {l : ℕ} (B : SimpleGraph (Fin l)) (s₁ s₂ : Fin 3)
    (j₁ j₂ : Fin l) : Prop :=
  if s₁ = s₂ then B.Adj j₁ j₂
  else if s₂ = s₁ + 1 then decide (j₁.1 = 0) = true
  else decide (j₂.1 = 0) = true

private lemma appendixLowerAdj_symm {l : ℕ} (B : SimpleGraph (Fin l)) {s₁ s₂ : Fin 3}
    {j₁ j₂ : Fin l} (h : appendixLowerAdj B s₁ s₂ j₁ j₂) :
    appendixLowerAdj B s₂ s₁ j₂ j₁ := by
  dsimp only [appendixLowerAdj] at h ⊢
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
      Fin.reduceAdd, zero_add, one_ne_zero, zero_ne_one, ↓reduceIte, decide_eq_true_eq] at h ⊢ <;>
    first | exact B.adj_symm h | exact h

private def mkAppendixGraph {k l : ℕ} (leftAdj : Fin 3 → Fin 3 → Bool)
    (hleft_symm : ∀ r₁ r₂, leftAdj r₁ r₂ = leftAdj r₂ r₁)
    (hleft_irrefl : ∀ r, leftAdj r r = false)
    (crossAdj : Fin 3 → Fin 3 → Fin k → Fin l → Bool)
    (B : SimpleGraph (Fin l)) : SimpleGraph (AppendixVert k l) where
  Adj u v := match u, v with
    | Sum.inl (r₁, _), Sum.inl (r₂, _) => leftAdj r₁ r₂ = true
    | Sum.inl (r, i), Sum.inr (s, j) => crossAdj r s i j = true
    | Sum.inr (s, j), Sum.inl (r, i) => crossAdj r s i j = true
    | Sum.inr (s₁, j₁), Sum.inr (s₂, j₂) => appendixLowerAdj B s₁ s₂ j₁ j₂
  symm := ⟨fun u v h ↦ by
    rcases u with ⟨r₁, i₁⟩ | ⟨s₁, j₁⟩ <;> rcases v with ⟨r₂, i₂⟩ | ⟨s₂, j₂⟩
    · simpa [hleft_symm r₁ r₂] using h
    · exact h
    · exact h
    · exact appendixLowerAdj_symm B h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with ⟨r, i⟩ | ⟨s, j⟩
    · simp [hleft_irrefl r] at h
    · simp [appendixLowerAdj] at h⟩

/-- Verbatim matrix `A` from Appendix lines 1152–1155 (`O` at `(0,4), (1,5), (2,3)` i.e. 1-based
`(1,5), (2,6), (3,4)`, `V₁` at `(0,3), (1,4), (2,5)`, `V₂` at `(0,5), (1,3), (2,4)`). -/
def appendixLiteralGraph (k l : ℕ) (V₁ V₂ : Fin k → Fin l → Bool)
    (B : SimpleGraph (Fin l)) : SimpleGraph (AppendixVert k l) :=
  mkAppendixGraph
    (fun r₁ r₂ ↦ decide ((r₁ = 0 ∧ (r₂ = 1 ∨ r₂ = 2)) ∨ (r₂ = 0 ∧ (r₁ = 1 ∨ r₁ = 2))))
    (fun r₁ r₂ ↦ by fin_cases r₁ <;> fin_cases r₂ <;> decide)
    (fun r ↦ by fin_cases r <;> decide)
    (fun r s i j ↦ if r = s then V₁ i j else if s = r + 1 then false else V₂ i j)
    B

@[simp]
theorem appendixLiteralGraph_adj_inl_inr {k l : ℕ} (V₁ V₂ : Fin k → Fin l → Bool)
    (B : SimpleGraph (Fin l)) (r s : Fin 3) (i : Fin k) (j : Fin l) :
    (appendixLiteralGraph k l V₁ V₂ B).Adj (Sum.inl (r, i)) (Sum.inr (s, j)) ↔
      (if r = s then V₁ i j else if s = r + 1 then false else V₂ i j) = true := by rfl

instance instDecidableRelAppendixLiteralGraph {k l : ℕ} (V₁ V₂ : Fin k → Fin l → Bool)
    (B : SimpleGraph (Fin l)) [DecidableRel B.Adj] :
    DecidableRel (appendixLiteralGraph k l V₁ V₂ B).Adj :=
  fun u v ↦ match u, v with
    | Sum.inl (r₁, _), Sum.inl (r₂, _) =>
      inferInstanceAs (Decidable (decide ((r₁ = 0 ∧ (r₂ = 1 ∨ r₂ = 2)) ∨
        (r₂ = 0 ∧ (r₁ = 1 ∨ r₁ = 2))) = true))
    | Sum.inl (r, i), Sum.inr (s, j) =>
      inferInstanceAs (Decidable
        ((if r = s then V₁ i j else if s = r + 1 then false else V₂ i j) = true))
    | Sum.inr (s, j), Sum.inl (r, i) =>
      inferInstanceAs (Decidable
        ((if r = s then V₁ i j else if s = r + 1 then false else V₂ i j) = true))
    | Sum.inr (s₁, j₁), Sum.inr (s₂, j₂) =>
      inferInstanceAs (Decidable (if s₁ = s₂ then B.Adj j₁ j₂ else
        if s₂ = s₁ + 1 then decide (j₁.1 = 0) = true else decide (j₂.1 = 0) = true))

/-- **Erratum 4 (Appendix, lines 1152–1155)**: the literal block matrix `A` violates the
`WQH_{2k}`-switching condition on `C₀ ∪ C₁` whenever `2 ≤ k`, `2 ≤ l`, `1 ≤ t ≤ k - 1`, and
each column of `V₁` has `t` ones, because `Sum.inr (1, 0)` in `C₅` (`s = 1`) has `0` neighbors
in `C₀` and `t` neighbors in `C₁`, failing `0 ≡ t [MOD k]`. -/
theorem appendixLiteralGraph_not_isWQHSwitchingPair {k l t : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (ht1 : 1 ≤ t) (ht2 : t ≤ k - 1) (V₁ V₂ : Fin k → Fin l → Bool)
    (hV₁ : ∀ j, (Finset.univ.filter fun i ↦ V₁ i j = true).card = t)
    (B : SimpleGraph (Fin l)) [DecidableRel (appendixLiteralGraph k l V₁ V₂ B).Adj] :
    ¬ IsWQHSwitchingPair (appendixLiteralGraph k l V₁ V₂ B) k (appendixSwitchEmb k l) := by
  intro hpair
  let w : AppendixVert k l := Sum.inr (1, ⟨0, by omega⟩)
  have hw : w ∉ Set.range (appendixSwitchEmb k l) := by
    rw [mem_range_appendixSwitchEmb_iff]; rintro ⟨_, _, h, _⟩; dsimp [w] at h; cases h
  have hmod := ((isWQHSwitchingPair_iff _ _ _).mp hpair).2 w hw
  have h0 : (Finset.univ.filter fun j : Fin (2 * k) ↦
      j.1 < k ∧ (appendixLiteralGraph k l V₁ V₂ B).Adj (appendixSwitchEmb k l j) w).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hj, hadj⟩
    rw [appendixSwitchEmb_apply_lt hj] at hadj
    change (if (0 : Fin 3) = 1 then _ else if (1 : Fin 3) = 0 + 1 then false else _) = true
      at hadj
    simp at hadj
  have h1 : (Finset.univ.filter fun j : Fin (2 * k) ↦
      ¬ j.1 < k ∧ (appendixLiteralGraph k l V₁ V₂ B).Adj (appendixSwitchEmb k l j) w).card =
        t := by
    let f : Fin k ↪ Fin (2 * k) :=
      ⟨fun i ↦ ⟨k + i.1, by omega⟩, fun a b h ↦ Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩
    have himg : (Finset.univ.filter fun j : Fin (2 * k) ↦
        ¬ j.1 < k ∧ (appendixLiteralGraph k l V₁ V₂ B).Adj (appendixSwitchEmb k l j) w) =
        (Finset.univ.filter fun i : Fin k ↦ V₁ i ⟨0, by omega⟩ = true).map f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨hj, hadj⟩
        rw [appendixSwitchEmb_apply_ge hj] at hadj
        change (if (1 : Fin 3) = 1 then V₁ _ _ else _) = true at hadj
        simp only [↓reduceIte] at hadj
        exact ⟨⟨j.1 - k, by omega⟩, hadj, Fin.ext (by change k + (j.1 - k) = j.1; omega)⟩
      · rintro ⟨i, hi, rfl⟩
        have hj : ¬ (f i).1 < k := by change ¬ k + i.1 < k; omega
        refine ⟨hj, ?_⟩
        rw [appendixSwitchEmb_apply_ge hj]
        change (if (1 : Fin 3) = 1 then V₁ _ _ else _) = true
        simp only [↓reduceIte]
        have hsub : (⟨(f i).1 - k, by have := (f i).2; omega⟩ : Fin k) = i :=
          Fin.ext (by change (k + i.1) - k = i.1; omega)
        rwa [hsub]
    rw [himg, Finset.card_map, hV₁ ⟨0, by omega⟩]
  rw [h0, h1] at hmod
  have hle := Nat.le_of_dvd ht1 (Nat.modEq_zero_iff_dvd.mp hmod.symm)
  omega

/-- Concrete `k = 2, l = 2, t = 1` counterexample to the literal Appendix matrix `A`. -/
theorem appendixLiteralGraph_two_two_not_isWQHSwitchingPair :
    ¬ IsWQHSwitchingPair
      (appendixLiteralGraph 2 2
        (fun i _ ↦ decide (i.1 = 0)) (fun i _ ↦ decide (i.1 = 1)) (⊥ : SimpleGraph (Fin 2)))
      2 (appendixSwitchEmb 2 2) :=
  appendixLiteralGraph_not_isWQHSwitchingPair (k := 2) (l := 2) (t := 1)
    (by decide) (by decide) (by decide) (by decide)
    (fun i _ ↦ decide (i.1 = 0)) (fun i _ ↦ decide (i.1 = 1))
    (fun _ ↦ by decide) (⊥ : SimpleGraph (Fin 2))

/-- Repaired Appendix graph `G` replacing the three missing `O` blocks `(0,4), (1,5), (2,3)`
with `V₂`, taking `V₁ i j = decide (i.1 = 0)`, `V₂ i j = decide (i.1 = 1)`, and
`N i j = decide (i.1 = 0)`. -/
def appendixWQHGraph (k l : ℕ) (B : SimpleGraph (Fin l)) : SimpleGraph (AppendixVert k l) :=
  mkAppendixGraph
    (fun r₁ r₂ ↦ decide ((r₁ = 0 ∧ (r₂ = 1 ∨ r₂ = 2)) ∨ (r₂ = 0 ∧ (r₁ = 1 ∨ r₁ = 2))))
    (fun r₁ r₂ ↦ by fin_cases r₁ <;> fin_cases r₂ <;> decide)
    (fun r ↦ by fin_cases r <;> decide)
    (fun r s i _ ↦ if r = s then decide (i.1 = 0) else decide (i.1 = 1))
    B

/-- Repaired Appendix switched graph `G'` (`C₂` adjacent to `C₁` instead of `C₀`). -/
def appendixWQHSwitchedGraph (k l : ℕ) (B : SimpleGraph (Fin l)) :
    SimpleGraph (AppendixVert k l) :=
  mkAppendixGraph
    (fun r₁ r₂ ↦ decide ((r₁ = 1 ∧ (r₂ = 0 ∨ r₂ = 2)) ∨ (r₂ = 1 ∧ (r₁ = 0 ∨ r₁ = 2))))
    (fun r₁ r₂ ↦ by fin_cases r₁ <;> fin_cases r₂ <;> decide)
    (fun r ↦ by fin_cases r <;> decide)
    (fun r s i _ ↦ if r = s then decide (i.1 = 0) else decide (i.1 = 1))
    B

@[simp]
theorem appendixWQHGraph_adj_inl_inl {k l : ℕ} (B : SimpleGraph (Fin l))
    (r₁ r₂ : Fin 3) (i₁ i₂ : Fin k) :
    (appendixWQHGraph k l B).Adj (Sum.inl (r₁, i₁)) (Sum.inl (r₂, i₂)) ↔
      (r₁ = 0 ∧ (r₂ = 1 ∨ r₂ = 2)) ∨ (r₂ = 0 ∧ (r₁ = 1 ∨ r₁ = 2)) := by
  simp [appendixWQHGraph, mkAppendixGraph]

@[simp]
theorem appendixWQHGraph_adj_inl_inr {k l : ℕ} (B : SimpleGraph (Fin l))
    (r s : Fin 3) (i : Fin k) (j : Fin l) :
    (appendixWQHGraph k l B).Adj (Sum.inl (r, i)) (Sum.inr (s, j)) ↔
      (if r = s then i.1 = 0 else i.1 = 1) := by
  change (if r = s then decide (i.1 = 0) else decide (i.1 = 1)) = true ↔ _
  by_cases h : r = s <;> simp [h]

@[simp]
theorem appendixWQHGraph_adj_inr_inl {k l : ℕ} (B : SimpleGraph (Fin l))
    (s r : Fin 3) (j : Fin l) (i : Fin k) :
    (appendixWQHGraph k l B).Adj (Sum.inr (s, j)) (Sum.inl (r, i)) ↔
      (if r = s then i.1 = 0 else i.1 = 1) := by
  rw [(appendixWQHGraph k l B).adj_comm, appendixWQHGraph_adj_inl_inr]

@[simp]
theorem appendixWQHGraph_adj_inr_inr {k l : ℕ} (B : SimpleGraph (Fin l))
    (s₁ s₂ : Fin 3) (j₁ j₂ : Fin l) :
    (appendixWQHGraph k l B).Adj (Sum.inr (s₁, j₁)) (Sum.inr (s₂, j₂)) ↔
      if s₁ = s₂ then B.Adj j₁ j₂ else if s₂ = s₁ + 1 then j₁.1 = 0 else j₂.1 = 0 := by
  change appendixLowerAdj B s₁ s₂ j₁ j₂ ↔ _; simp [appendixLowerAdj]

@[simp]
theorem appendixWQHSwitchedGraph_adj_inl_inl {k l : ℕ} (B : SimpleGraph (Fin l))
    (r₁ r₂ : Fin 3) (i₁ i₂ : Fin k) :
    (appendixWQHSwitchedGraph k l B).Adj (Sum.inl (r₁, i₁)) (Sum.inl (r₂, i₂)) ↔
      (r₁ = 1 ∧ (r₂ = 0 ∨ r₂ = 2)) ∨ (r₂ = 1 ∧ (r₁ = 0 ∨ r₁ = 2)) := by
  simp [appendixWQHSwitchedGraph, mkAppendixGraph]

@[simp]
theorem appendixWQHSwitchedGraph_adj_inl_inr {k l : ℕ} (B : SimpleGraph (Fin l))
    (r s : Fin 3) (i : Fin k) (j : Fin l) :
    (appendixWQHSwitchedGraph k l B).Adj (Sum.inl (r, i)) (Sum.inr (s, j)) ↔
      (if r = s then i.1 = 0 else i.1 = 1) := by
  change (if r = s then decide (i.1 = 0) else decide (i.1 = 1)) = true ↔ _
  by_cases h : r = s <;> simp [h]

@[simp]
theorem appendixWQHSwitchedGraph_adj_inr_inl {k l : ℕ} (B : SimpleGraph (Fin l))
    (s r : Fin 3) (j : Fin l) (i : Fin k) :
    (appendixWQHSwitchedGraph k l B).Adj (Sum.inr (s, j)) (Sum.inl (r, i)) ↔
      (if r = s then i.1 = 0 else i.1 = 1) := by
  rw [(appendixWQHSwitchedGraph k l B).adj_comm, appendixWQHSwitchedGraph_adj_inl_inr]

@[simp]
theorem appendixWQHSwitchedGraph_adj_inr_inr {k l : ℕ} (B : SimpleGraph (Fin l))
    (s₁ s₂ : Fin 3) (j₁ j₂ : Fin l) :
    (appendixWQHSwitchedGraph k l B).Adj (Sum.inr (s₁, j₁)) (Sum.inr (s₂, j₂)) ↔
      if s₁ = s₂ then B.Adj j₁ j₂ else if s₂ = s₁ + 1 then j₁.1 = 0 else j₂.1 = 0 := by
  change appendixLowerAdj B s₁ s₂ j₁ j₂ ↔ _; simp [appendixLowerAdj]

private lemma card_filter_lt_eq (k : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k).card = k := by
  have himg : Finset.univ.filter (fun j : Fin (2 * k) ↦ j.1 < k) = Finset.univ.map
      ⟨fun j : Fin k ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨⟨j, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_not_lt_eq (k : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k).card = k := by
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
    (p := fun j : Fin (2 * k) ↦ j.1 < k)
  rw [card_filter_lt_eq k, Finset.card_univ, Fintype.card_fin] at hc; omega

private lemma appendixWQHGraph_adj_switch_inr {k l : ℕ} (hk : 2 ≤ k) (B : SimpleGraph (Fin l))
    (s : Fin 3) (c : Fin l) (j : Fin (2 * k)) :
    (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inr (s, c)) ↔
      j = (if s = 0 then (⟨0, by omega⟩ : Fin (2 * k)) else ⟨1, by omega⟩) ∨
      j = (if s = 1 then (⟨k, by omega⟩ : Fin (2 * k)) else ⟨k + 1, by omega⟩) := by
  by_cases hj : j.1 < k
  · have hne1 : j ≠ (if s = 1 then (⟨k, by omega⟩ : Fin (2 * k)) else ⟨k + 1, by omega⟩) := by
      intro h; have := congrArg Fin.val h; split_ifs at this <;> dsimp at this <;> omega
    rw [appendixSwitchEmb_apply_lt hj, appendixWQHGraph_adj_inl_inr]
    simp only [hne1, or_false]
    by_cases hs : s = 0
    · subst hs; simp [Fin.ext_iff]
    · have hs' : (0 : Fin 3) ≠ s := Ne.symm hs; simp [hs, hs', Fin.ext_iff]
  · have hne0 : j ≠ (if s = 0 then (⟨0, by omega⟩ : Fin (2 * k)) else ⟨1, by omega⟩) := by
      intro h; have := congrArg Fin.val h; split_ifs at this <;> dsimp at this <;> omega
    have hj2 := j.2
    rw [appendixSwitchEmb_apply_ge hj, appendixWQHGraph_adj_inl_inr]
    simp only [hne0, false_or]
    by_cases hs : s = 1
    · subst hs; simp only [↓reduceIte, Fin.ext_iff]; constructor <;> omega
    · have hs' : (1 : Fin 3) ≠ s := Ne.symm hs
      simp only [hs, hs', ↓reduceIte, Fin.ext_iff]; constructor <;> omega

private lemma appendixWQHGraph_deg_inr {k l : ℕ} (hk : 2 ≤ k) (B : SimpleGraph (Fin l))
    [DecidableRel (appendixWQHGraph k l B).Adj] (s : Fin 3) (c : Fin l) :
    (Finset.univ.filter fun j : Fin (2 * k) ↦
      j.1 < k ∧ (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inr (s, c))).card = 1
    ∧ (Finset.univ.filter fun j : Fin (2 * k) ↦
      ¬ j.1 < k ∧ (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inr (s, c))).card =
        1 := by
  let m₀ : Fin (2 * k) := if s = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let m₁ : Fin (2 * k) := if s = 1 then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩
  have hm₀ : m₀.1 < k := by dsimp [m₀]; split_ifs <;> dsimp <;> omega
  have hm₁ : ¬ m₁.1 < k := by dsimp [m₁]; split_ifs <;> dsimp <;> omega
  have h1 : (Finset.univ.filter fun j : Fin (2 * k) ↦
      j.1 < k ∧ (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inr (s, c))) =
      {m₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      appendixWQHGraph_adj_switch_inr hk B s c j]
    exact ⟨fun ⟨hj, h⟩ ↦ h.elim id (fun h ↦ absurd hj (h ▸ hm₁)), fun h ↦ ⟨h ▸ hm₀, Or.inl h⟩⟩
  have h2 : (Finset.univ.filter fun j : Fin (2 * k) ↦
      ¬ j.1 < k ∧ (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inr (s, c))) =
      {m₁} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      appendixWQHGraph_adj_switch_inr hk B s c j]
    exact ⟨fun ⟨hj, h⟩ ↦ h.elim (fun h ↦ absurd (h ▸ hm₀) hj) id, fun h ↦ ⟨h ▸ hm₁, Or.inr h⟩⟩
  rw [h1, h2, Finset.card_singleton, Finset.card_singleton]; exact ⟨rfl, rfl⟩

private lemma appendixWQHGraph_card_inl {k l : ℕ} (B : SimpleGraph (Fin l))
    [DecidableRel (appendixWQHGraph k l B).Adj] (r : Fin 3) (c : Fin k) :
    (Finset.univ.filter fun j : Fin (2 * k) ↦
      j.1 < k ∧ (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inl (r, c))).card =
        (if r = 0 then 0 else k) ∧
    (Finset.univ.filter fun j : Fin (2 * k) ↦
      ¬ j.1 < k ∧ (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inl (r, c))).card =
        (if r = 0 then k else 0) := by
  have heq : ∀ (P : Fin (2 * k) → Prop) [DecidablePred P]
      (hP : ∀ j, P j → (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inl (r, c))),
      (Finset.univ.filter fun j ↦
        P j ∧ (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inl (r, c))) =
        Finset.univ.filter P := fun P _ hP ↦ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, hP j hp⟩⟩
  have hemp : ∀ (P : Fin (2 * k) → Prop) [DecidablePred P]
      (hP : ∀ j, P j → ¬ (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inl (r, c))),
      (Finset.univ.filter fun j ↦
        P j ∧ (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inl (r, c))).card = 0 :=
    fun P _ hP ↦ by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ ⟨hp, ha⟩; exact hP j hp ha
  fin_cases r
  · refine ⟨hemp _ fun j hj ha ↦ ?_, ?_⟩
    · rw [appendixSwitchEmb_apply_lt hj, appendixWQHGraph_adj_inl_inl] at ha; revert ha; decide
    · rw [heq _ fun j hj ↦ ?_, card_filter_not_lt_eq]
      · rfl
      · rw [appendixSwitchEmb_apply_ge hj, appendixWQHGraph_adj_inl_inl]
        exact Or.inr ⟨rfl, Or.inl rfl⟩
  · refine ⟨?_, hemp _ fun j hj ha ↦ ?_⟩
    · rw [heq _ fun j hj ↦ ?_, card_filter_lt_eq]
      · rfl
      · rw [appendixSwitchEmb_apply_lt hj, appendixWQHGraph_adj_inl_inl]
        exact Or.inl ⟨rfl, Or.inl rfl⟩
    · rw [appendixSwitchEmb_apply_ge hj, appendixWQHGraph_adj_inl_inl] at ha; revert ha; decide
  · refine ⟨?_, hemp _ fun j hj ha ↦ ?_⟩
    · rw [heq _ fun j hj ↦ ?_, card_filter_lt_eq]
      · rfl
      · rw [appendixSwitchEmb_apply_lt hj, appendixWQHGraph_adj_inl_inl]
        exact Or.inl ⟨rfl, Or.inr rfl⟩
    · rw [appendixSwitchEmb_apply_ge hj, appendixWQHGraph_adj_inl_inl] at ha; revert ha; decide

/-- The repaired Appendix graph satisfies `IsWQHSwitchingPair` on `appendixSwitchEmb k l`
for all `k ≥ 2`, `l : ℕ`, and any `B : SimpleGraph (Fin l)`. -/
theorem appendixWQHGraph_isWQHSwitchingPair {k l : ℕ} (hk : 2 ≤ k)
    (B : SimpleGraph (Fin l)) [DecidableRel (appendixWQHGraph k l B).Adj] :
    IsWQHSwitchingPair (appendixWQHGraph k l B) k (appendixSwitchEmb k l) := by
  rw [isWQHSwitchingPair_iff]
  refine ⟨⟨(k : ℤ), fun i ↦ ?_⟩, fun w hw ↦ ?_⟩
  · have hi2 := i.2
    by_cases hi : i.1 < k
    · obtain ⟨h0, h1⟩ := appendixWQHGraph_card_inl B 0 ⟨i.1, hi⟩
      simp_rw [(appendixWQHGraph k l B).adj_comm (appendixSwitchEmb k l i)]
      simp only [hi, ↓reduceIte]
      rw [appendixSwitchEmb_apply_lt hi, h0, h1]
      simp
    · obtain ⟨h0, h1⟩ := appendixWQHGraph_card_inl B 1 (⟨i.1 - k, by omega⟩ : Fin k)
      simp_rw [(appendixWQHGraph k l B).adj_comm (appendixSwitchEmb k l i)]
      simp only [hi, ↓reduceIte]
      rw [appendixSwitchEmb_apply_ge hi, h0, h1]
      simp
  · rcases w with ⟨r, c⟩ | ⟨s, c⟩
    · obtain rfl := not_mem_range_inl_eq_two hw
      obtain ⟨h0, h1⟩ := appendixWQHGraph_card_inl B 2 c
      rw [h0, h1]; simp [Nat.ModEq]
    · obtain ⟨h0, h1⟩ := appendixWQHGraph_deg_inr hk B s c; rw [h0, h1]

private lemma sum_filter_qWQH_bool {k : ℕ} (hk : 2 ≤ k) (b : Bool) (j : Fin (2 * k)) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * k) ↦ decide (x.1 < k) = b), qWQH k x j =
      if decide (j.1 < k) = b then 0 else 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let s := Finset.univ.filter fun x : Fin (2 * k) ↦ decide (x.1 < k) = b
  have hs_card : s.card = k := by
    cases b
    · simpa [s] using card_filter_not_lt_eq k
    · simpa [s] using card_filter_lt_eq k
  by_cases hj : decide (j.1 < k) = b
  · simp only [hj, ↓reduceIte]
    have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hcard : (s.erase j).card = k - 1 := by rw [Finset.card_erase_of_mem hjmem, hs_card]
    rw [← Finset.add_sum_erase s (fun x ↦ qWQH k x j) hjmem]
    have hrest : ∑ x ∈ s.erase j, qWQH k x j = ((k - 1 : ℕ) : ℝ) * (-(1 : ℝ) / k) := by
      calc ∑ x ∈ s.erase j, qWQH k x j
          = ∑ _x ∈ s.erase j, (-(1 : ℝ) / k) := Finset.sum_congr rfl fun x hx ↦ by
            have hxne : x ≠ j := (Finset.mem_erase.mp hx).1
            have hxb : decide (x.1 < k) = b := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
            have hiff : x.1 < k ↔ j.1 < k := decide_eq_decide.mp (hxb.trans hj.symm)
            simp [qWQH_apply, hxne, hiff]
        _ = ((k - 1 : ℕ) : ℝ) * (-(1 : ℝ) / k) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hrest, qWQH_apply]; simp only [↓reduceIte, Nat.cast_sub (by omega : 1 ≤ k)]
    field_simp [hk0]; ring
  · simp only [hj, ↓reduceIte]
    calc ∑ x ∈ s, qWQH k x j
        = ∑ _x ∈ s, ((1 : ℝ) / k) := Finset.sum_congr rfl fun x hx ↦ by
          have hxb : decide (x.1 < k) = b := (Finset.mem_filter.mp hx).2
          have hxne : x ≠ j := fun h ↦ hj (h ▸ hxb)
          have hiff : ¬ (x.1 < k ↔ j.1 < k) := fun h ↦
            hj (by rw [← hxb]; exact decide_eq_decide.mpr h.symm)
          simp [qWQH_apply, hxne, hiff]
      _ = (k : ℝ) * ((1 : ℝ) / k) := by rw [Finset.sum_const, hs_card, nsmul_eq_mul]
      _ = 1 := by field_simp [hk0]

private lemma qWQH_two_ones_iff {k : ℕ} (hk : 2 ≤ k) {m₀ m₁ i : Fin (2 * k)}
    (hm₀ : m₀.1 < k) (hm₁ : ¬ m₁.1 < k) :
    (qWQH k m₀ i + qWQH k m₁ i = 1) ↔ (i = m₀ ∨ i = m₁) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm₀₁ : m₀ ≠ m₁ := fun h ↦ hm₁ (h ▸ hm₀)
  by_cases hi0 : i = m₀
  · have h1 : qWQH k m₀ i = ((k : ℝ) - 1) / k := by rw [hi0]; simp [qWQH_apply]
    have h2 : qWQH k m₁ i = (1 : ℝ) / k := by
      rw [hi0]; simp [qWQH_apply, hm₀₁.symm, hm₁, hm₀]
    rw [h1, h2]; simp only [hi0, true_or, iff_true]; field_simp [hk0]; ring
  · by_cases hi1 : i = m₁
    · have h1 : qWQH k m₀ i = (1 : ℝ) / k := by
        rw [hi1]; simp [qWQH_apply, hm₀₁, hm₀, hm₁]
      have h2 : qWQH k m₁ i = ((k : ℝ) - 1) / k := by rw [hi1]; simp [qWQH_apply]
      rw [h1, h2]; simp only [hi1, or_true, iff_true]; field_simp [hk0]; ring
    · simp only [hi0, hi1, or_self, iff_false]
      by_cases hi : i.1 < k
      · have h1 : qWQH k m₀ i = -(1 : ℝ) / k := by simp [qWQH_apply, Ne.symm hi0, hm₀, hi]
        have h2 : qWQH k m₁ i = (1 : ℝ) / k := by simp [qWQH_apply, Ne.symm hi1, hm₁, hi]
        rw [h1, h2, show -(1 : ℝ) / k + (1 : ℝ) / k = 0 by ring]; norm_num
      · have h1 : qWQH k m₀ i = (1 : ℝ) / k := by simp [qWQH_apply, Ne.symm hi0, hm₀, hi]
        have h2 : qWQH k m₁ i = -(1 : ℝ) / k := by simp [qWQH_apply, Ne.symm hi1, hm₁, hi]
        rw [h1, h2, show (1 : ℝ) / k + -(1 : ℝ) / k = 0 by ring]; norm_num

/-- Applying `wqhSwitch` to `appendixWQHGraph k l B` along `appendixSwitchEmb k l` yields
`appendixWQHSwitchedGraph k l B` for all `k ≥ 2`, `l : ℕ`, and any `B : SimpleGraph (Fin l)`. -/
theorem appendixWQHGraph_wqhSwitch_eq {k l : ℕ} (hk : 2 ≤ k)
    (B : SimpleGraph (Fin l)) [DecidableRel (appendixWQHGraph k l B).Adj] :
    wqhSwitch (appendixWQHGraph k l B) k (appendixSwitchEmb k l) =
      appendixWQHSwitchedGraph k l B := by
  classical
  let G := appendixWQHGraph k l B
  let X := appendixSwitchEmb k l
  rw [wqhSwitch_eq_qSwitch (by omega : 1 ≤ k) (appendixWQHGraph_isWQHSwitchingPair hk B)]
  have hQ_T : ∀ (i j : Fin (2 * k)), qWQH k i j = qWQH k j i := fun i j ↦
    congrFun (congrFun (qWQH_transpose k) j) i
  have hout : ∀ (i : Fin (2 * k)) {w : AppendixVert k l} (hw : w ∉ Set.range X),
      (G.qSwitch (qWQH k) X).Adj (X i) w ↔ (appendixWQHSwitchedGraph k l B).Adj (X i) w := by
    intro i w hw
    rw [SimpleGraph.qSwitch_adj_tuple_outside G (qWQH k) X i hw]
    rcases w with ⟨r, c⟩ | ⟨s, c⟩
    · obtain rfl := not_mem_range_inl_eq_two hw
      have hmul : ((qWQH k)ᵀ *ᵥ fun j : Fin (2 * k) ↦
          if G.Adj (X j) (Sum.inl (2, c)) then (1 : ℝ) else 0) i =
          if i.1 < k then 0 else 1 := by
        rw [qWQH_transpose, Matrix.mulVec, dotProduct]
        have hf : ∀ j : Fin (2 * k), qWQH k i j *
            (if G.Adj (X j) (Sum.inl (2, c)) then (1 : ℝ) else 0) =
            if decide (j.1 < k) = true then qWQH k j i else 0 := fun j ↦ by
          by_cases hj : j.1 < k
          · have hadj : G.Adj (X j) (Sum.inl (2, c)) := by
              change (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) _
              rw [appendixSwitchEmb_apply_lt hj, appendixWQHGraph_adj_inl_inl]
              exact Or.inl ⟨rfl, Or.inr rfl⟩
            simp only [hadj, ↓reduceIte, mul_one, hj, decide_true, hQ_T]
          · have hadj : ¬ G.Adj (X j) (Sum.inl (2, c)) := by
              change ¬ (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) _
              rw [appendixSwitchEmb_apply_ge hj, appendixWQHGraph_adj_inl_inl]; decide
            simp only [hadj, ↓reduceIte, mul_zero, hj, decide_false, Bool.false_eq_true]
        simp_rw [hf, ← Finset.sum_filter]
        simpa using sum_filter_qWQH_bool hk true i
      rw [hmul]
      by_cases hi : i.1 < k <;> simp [hi, X, appendixSwitchEmb_apply_lt, appendixSwitchEmb_apply_ge]
    · let m₀ : Fin (2 * k) := if s = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      let m₁ : Fin (2 * k) := if s = 1 then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩
      have hm₀_lt : m₀.1 < k := by dsimp [m₀]; split_ifs <;> dsimp <;> omega
      have hm₁_ge : ¬ m₁.1 < k := by dsimp [m₁]; split_ifs <;> dsimp <;> omega
      have hm₀₁ : m₀ ≠ m₁ := fun h ↦ hm₁_ge (h ▸ hm₀_lt)
      have hadj_iff := appendixWQHGraph_adj_switch_inr hk B s c
      have hmul : ((qWQH k)ᵀ *ᵥ fun j : Fin (2 * k) ↦
          if G.Adj (X j) (Sum.inr (s, c)) then (1 : ℝ) else 0) i = qWQH k m₀ i + qWQH k m₁ i := by
        rw [qWQH_transpose, Matrix.mulVec, dotProduct, Finset.sum_eq_add m₀ m₁ hm₀₁
          (fun j _ ⟨hj₀, hj₁⟩ ↦ by
            have hnot : ¬ G.Adj (X j) (Sum.inr (s, c)) := by
              change ¬ (appendixWQHGraph k l B).Adj (appendixSwitchEmb k l j) (Sum.inr (s, c))
              rw [hadj_iff j]
              exact fun h ↦ h.elim hj₀ hj₁
            simp [hnot])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        have ha0 : G.Adj (X m₀) (Sum.inr (s, c)) := by
          dsimp only [G, X]; rw [hadj_iff m₀]; exact Or.inl rfl
        have ha1 : G.Adj (X m₁) (Sum.inr (s, c)) := by
          dsimp only [G, X]; rw [hadj_iff m₁]; exact Or.inr rfl
        simp only [ha0, ha1, ↓reduceIte, mul_one]
        rw [hQ_T i m₀, hQ_T i m₁]
      have hsw_iff : (appendixWQHSwitchedGraph k l B).Adj (X i) (Sum.inr (s, c)) ↔
          i = m₀ ∨ i = m₁ := by
        rw [← hadj_iff i]
        by_cases hi : i.1 < k <;> simp [X, appendixSwitchEmb_apply_lt,
          appendixSwitchEmb_apply_ge, hi]
      rw [hmul, qWQH_two_ones_iff hk hm₀_lt hm₁_ge, hsw_iff]
  ext u v
  by_cases hu : u ∈ Set.range X <;> by_cases hv : v ∈ Set.range X
  · obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    change ((G.qSwitch (qWQH k) X).comap X).Adj i j ↔ _
    rw [SimpleGraph.comap_qSwitch_adj_iff]
    have hadj_comap : ∀ a b : Fin (2 * k),
        (G.comap X).adjMatrix ℝ a b = if (a.1 < k ↔ b.1 < k) then 0 else 1 := fun a b ↦ by
      simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj, G, X]
      by_cases ha : a.1 < k <;> by_cases hb : b.1 < k <;>
        simp [ha, hb, appendixSwitchEmb_apply_lt, appendixSwitchEmb_apply_ge]
    have hmul_row : ∀ (c₀ c₁ : ℝ) (M : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ),
        (∀ x y, M x y = if (x.1 < k ↔ y.1 < k) then c₀ else c₁) → ∀ a b : Fin (2 * k),
        (qWQH k * M) a b = if (a.1 < k ↔ b.1 < k) then c₁ else c₀ := fun c₀ c₁ M hM a b ↦ by
      rw [Matrix.mul_apply]
      have hsum : ∀ y : Fin (2 * k), qWQH k a y * M y b =
          (if decide (y.1 < k) = decide (b.1 < k) then c₀ * qWQH k y a else 0) +
          (if decide (y.1 < k) = !(decide (b.1 < k)) then c₁ * qWQH k y a else 0) := fun y ↦ by
        rw [hM y b, hQ_T a y]
        by_cases hy : y.1 < k <;> by_cases hb : b.1 < k <;> simp [hy, hb, mul_comm]
      simp_rw [hsum, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum,
        sum_filter_qWQH_bool hk]
      by_cases ha : a.1 < k <;> by_cases hb : b.1 < k <;> simp [ha, hb]
    have hqA_symm : (qWQH k * (G.comap X).adjMatrix ℝ)ᵀ = qWQH k * (G.comap X).adjMatrix ℝ := by
      ext a b
      rw [Matrix.transpose_apply, hmul_row 0 1 _ hadj_comap b a, hmul_row 0 1 _ hadj_comap a b]
      simp only [iff_comm]
    have hsw : Matrix.switchedAdjMatrix (qWQH k) (G.comap X) = (G.comap X).adjMatrix ℝ := by
      ext a b
      rw [Matrix.switchedAdjMatrix_def, qWQH_transpose]
      have hT : (qWQH k * (G.comap X).adjMatrix ℝ * qWQH k) a b =
          (qWQH k * (qWQH k * (G.comap X).adjMatrix ℝ)) b a := by
        rw [← Matrix.transpose_apply (qWQH k * (G.comap X).adjMatrix ℝ * qWQH k) b a,
          Matrix.transpose_mul, qWQH_transpose, hqA_symm]
      rw [hT, hmul_row 1 0 _ (hmul_row 0 1 _ hadj_comap) b a, hadj_comap a b]
      simp only [iff_comm]
    rw [hsw, hadj_comap i j]
    by_cases hij : i = j
    · subst hij; simp [X]
    · simp only [hij, ne_eq, not_false_eq_true, true_and]
      by_cases hi : i.1 < k <;> by_cases hj : j.1 < k <;>
        simp [hi, hj, X, appendixSwitchEmb_apply_lt, appendixSwitchEmb_apply_ge]
  · obtain ⟨i, rfl⟩ := hu; exact hout i hv
  · obtain ⟨j, rfl⟩ := hv
    rw [(G.qSwitch (qWQH k) X).adj_comm, (appendixWQHSwitchedGraph k l B).adj_comm]; exact hout j hu
  · rw [SimpleGraph.qSwitch_adj_outside G (qWQH k) X hu hv]
    rcases u with ⟨r₁, i₁⟩ | ⟨s₁, j₁⟩ <;> rcases v with ⟨r₂, i₂⟩ | ⟨s₂, j₂⟩
    · obtain rfl := not_mem_range_inl_eq_two hu; obtain rfl := not_mem_range_inl_eq_two hv; simp [G]
    · rfl
    · rfl
    · rfl

/-- Explicit graph isomorphism `appendixWQHGraph k l B ≃g appendixWQHSwitchedGraph k l B` acting
by `Prod.map (· + 1) id` on both `Fin 3 × Fin k` and `Fin 3 × Fin l`. -/
def appendixWQHGraph_iso_switched (k l : ℕ) (B : SimpleGraph (Fin l)) :
    appendixWQHGraph k l B ≃g appendixWQHSwitchedGraph k l B where
  toEquiv :=
    Equiv.sumCongr
      (Equiv.prodCongr (Equiv.addRight (1 : Fin 3)) (Equiv.refl (Fin k)))
      (Equiv.prodCongr (Equiv.addRight (1 : Fin 3)) (Equiv.refl (Fin l)))
  map_rel_iff' := by
    intro u v
    rcases u with ⟨r₁, i₁⟩ | ⟨s₁, j₁⟩ <;> rcases v with ⟨r₂, i₂⟩ | ⟨s₂, j₂⟩
    · change (appendixWQHSwitchedGraph k l B).Adj (Sum.inl (r₁ + 1, i₁)) (Sum.inl (r₂ + 1, i₂)) ↔
        (appendixWQHGraph k l B).Adj (Sum.inl (r₁, i₁)) (Sum.inl (r₂, i₂))
      rw [appendixWQHSwitchedGraph_adj_inl_inl, appendixWQHGraph_adj_inl_inl]
      fin_cases r₁ <;> fin_cases r₂ <;> decide
    · change (appendixWQHSwitchedGraph k l B).Adj (Sum.inl (r₁ + 1, i₁)) (Sum.inr (s₂ + 1, j₂)) ↔
        (appendixWQHGraph k l B).Adj (Sum.inl (r₁, i₁)) (Sum.inr (s₂, j₂))
      rw [appendixWQHSwitchedGraph_adj_inl_inr, appendixWQHGraph_adj_inl_inr]
      simp
    · change (appendixWQHSwitchedGraph k l B).Adj (Sum.inr (s₁ + 1, j₁)) (Sum.inl (r₂ + 1, i₂)) ↔
        (appendixWQHGraph k l B).Adj (Sum.inr (s₁, j₁)) (Sum.inl (r₂, i₂))
      rw [appendixWQHSwitchedGraph_adj_inr_inl, appendixWQHGraph_adj_inr_inl]
      simp
    · change (appendixWQHSwitchedGraph k l B).Adj (Sum.inr (s₁ + 1, j₁)) (Sum.inr (s₂ + 1, j₂)) ↔
        (appendixWQHGraph k l B).Adj (Sum.inr (s₁, j₁)) (Sum.inr (s₂, j₂))
      rw [appendixWQHSwitchedGraph_adj_inr_inr, appendixWQHGraph_adj_inr_inr]
      have hsucc : (s₂ + 1 = s₁ + 1 + 1) ↔ (s₂ = s₁ + 1) := by
        rw [add_right_comm, add_right_cancel_iff]
      simp [hsucc]

private lemma appendix_no_fixing_step {k l : ℕ} (hk : 2 ≤ k)
    (B : SimpleGraph (Fin l)) (φ : appendixWQHGraph k l B ≃g appendixWQHSwitchedGraph k l B)
    (hfix : ∀ i : Fin (2 * k),
      φ (appendixSwitchEmb k l i) ∈ Set.range (appendixSwitchEmb k l)) :
    (∀ i : Fin k, ∃ i', φ (Sum.inl (0, i)) = Sum.inl (1, i')) ∧
    (∀ i : Fin k, ∃ i', φ (Sum.inl (1, i)) = Sum.inl (0, i')) ∧
    (∀ s : Fin 3, ∀ j : Fin l, ∃ s' j', φ (Sum.inr (s, j)) = Sum.inr (s', j')) := by
  classical
  let G' := appendixWQHSwitchedGraph k l B
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hS_mem : ∀ r : Fin 3, r = 0 ∨ r = 1 → ∀ i : Fin k,
      ∃ r' i', φ (Sum.inl (r, i)) = Sum.inl (r', i') ∧ (r' = 0 ∨ r' = 1) := fun r hr i ↦ by
    obtain ⟨m, hm⟩ := (mem_range_appendixSwitchEmb_iff k l (Sum.inl (r, i))).mpr ⟨r, i, rfl, hr⟩
    exact (mem_range_appendixSwitchEmb_iff k l _).mp (hm ▸ hfix m)
  obtain ⟨r₀, i₀', hφ0, hr₀⟩ := hS_mem 0 (Or.inl rfl) i0
  let r₁ : Fin 3 := if r₀ = 0 then 1 else 0
  have hr₁ : r₁ = 0 ∨ r₁ = 1 := by dsimp [r₁]; split_ifs <;> simp
  have hadj'_01 : ∀ (a b : Fin 3), (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      ∀ i' j', G'.Adj (Sum.inl (a, i')) (Sum.inl (b, j')) ↔ a ≠ b := fun a b ha hb i' j' ↦ by
    rw [appendixWQHSwitchedGraph_adj_inl_inl]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  have h1 : ∀ i : Fin k, ∃ i', φ (Sum.inl (1, i)) = Sum.inl (r₁, i') := fun i ↦ by
    obtain ⟨r', i', hφ, hr'⟩ := hS_mem 1 (Or.inr rfl) i
    have hadj : G'.Adj (Sum.inl (r₀, i₀')) (Sum.inl (r', i')) := by
      rw [← hφ0, ← hφ]; exact φ.map_rel_iff.mpr (by simp)
    have hne : r₀ ≠ r' := (hadj'_01 r₀ r' hr₀ hr' i₀' i').mp hadj
    have hr'_eq : r' = r₁ := by
      rcases hr₀ with rfl | rfl <;> rcases hr' with rfl | rfl <;> simp_all [r₁]
    exact ⟨i', hr'_eq ▸ hφ⟩
  have h0 : ∀ i : Fin k, ∃ i', φ (Sum.inl (0, i)) = Sum.inl (r₀, i') := fun i ↦ by
    obtain ⟨r', i', hφ, hr'⟩ := hS_mem 0 (Or.inl rfl) i
    obtain ⟨j', hj'⟩ := h1 i0
    have hadj : G'.Adj (Sum.inl (r₁, j')) (Sum.inl (r', i')) := by
      rw [← hj', ← hφ]; exact φ.map_rel_iff.mpr (by simp)
    have hne : r₁ ≠ r' := (hadj'_01 r₁ r' hr₁ hr' j' i').mp hadj
    have hr'_eq : r' = r₀ := by
      rcases hr₀ with rfl | rfl <;> rcases hr' with rfl | rfl <;> simp_all [r₁]
    exact ⟨i', hr'_eq ▸ hφ⟩
  have hS_surj : ∀ r' : Fin 3, r' = 0 ∨ r' = 1 → ∀ i' : Fin k,
      ∃ x ∈ Set.range (appendixSwitchEmb k l), φ x = Sum.inl (r', i') := by
    let fS : Fin (2 * k) → Set.range (appendixSwitchEmb k l) :=
      fun m ↦ ⟨φ (appendixSwitchEmb k l m), hfix m⟩
    have hfS_surj := (Fintype.bijective_iff_injective_and_card fS).mpr
      ⟨fun m₁ m₂ h ↦ (appendixSwitchEmb k l).injective (φ.injective (Subtype.mk.inj h)),
        (Fintype.card_range (appendixSwitchEmb k l)).symm⟩ |>.2
    intro r' hr' i'
    obtain ⟨y, hy⟩ :=
      (mem_range_appendixSwitchEmb_iff k l (Sum.inl (r', i'))).mpr ⟨r', i', rfl, hr'⟩
    obtain ⟨m, hm⟩ := hfS_surj ⟨Sum.inl (r', i'), ⟨y, hy⟩⟩
    exact ⟨appendixSwitchEmb k l m, ⟨m, rfl⟩, Subtype.mk.inj hm⟩
  have hC2 : ∀ c : Fin k, ∃ c' : Fin k, φ (Sum.inl (2, c)) = Sum.inl (2, c') := fun c ↦ by
    have hnotS : φ (Sum.inl (2, c)) ∉ Set.range (appendixSwitchEmb k l) := fun hmem ↦ by
      obtain ⟨r', i', heq, hr'⟩ := (mem_range_appendixSwitchEmb_iff k l _).mp hmem
      obtain ⟨x, hx, hφx⟩ := hS_surj r' hr' i'
      obtain ⟨r, _, hri, hr01⟩ := (mem_range_appendixSwitchEmb_iff k l _).mp
        ((φ.injective (hφx.trans heq.symm)) ▸ hx)
      have h2r : (2 : Fin 3) = r := (Prod.ext_iff.mp (Sum.inl.inj hri)).1
      rcases hr01 with rfl | rfl <;> simp at h2r
    rcases hφc : φ (Sum.inl (2, c)) with ⟨r₂, c'⟩ | ⟨s, j⟩
    · have hr₂ : r₂ = 2 := by
        fin_cases r₂
        · exact False.elim (hnotS ((mem_range_appendixSwitchEmb_iff k l _).mpr
            ⟨0, c', hφc, Or.inl rfl⟩))
        · exact False.elim (hnotS ((mem_range_appendixSwitchEmb_iff k l _).mpr
            ⟨1, c', hφc, Or.inr rfl⟩))
        · rfl
      subst hr₂; exact ⟨c', rfl⟩
    · exfalso
      obtain ⟨a₀, ha₀⟩ := h0 i0; obtain ⟨a₁, ha₁⟩ := h0 i1
      have hadj0 : G'.Adj (Sum.inr (s, j)) (Sum.inl (r₀, a₀)) ∧
          G'.Adj (Sum.inr (s, j)) (Sum.inl (r₀, a₁)) := by
        rw [← hφc, ← ha₀, ← ha₁]; exact ⟨φ.map_rel_iff.mpr (by simp), φ.map_rel_iff.mpr (by simp)⟩
      rw [appendixWQHSwitchedGraph_adj_inr_inl, appendixWQHSwitchedGraph_adj_inr_inl] at hadj0
      have hval : ∀ a : Fin k, (if r₀ = s then a.1 = 0 else a.1 = 1) →
          a = ⟨if r₀ = s then 0 else 1, by split_ifs <;> omega⟩ := fun a ha ↦
        Fin.ext (by by_cases hs : r₀ = s <;> simp only [hs, ↓reduceIte] at ha ⊢ <;> exact ha)
      have heq : φ (Sum.inl (0, i0)) = φ (Sum.inl (0, i1)) :=
        ha₀.trans (by rw [hval a₀ hadj0.1, ← hval a₁ hadj0.2, ← ha₁])
      exact hi01 (Prod.ext_iff.mp (Sum.inl.inj (φ.injective heq))).2
  have hr₀_eq : r₀ = 1 := by
    rcases hr₀ with rfl | rfl
    · exfalso
      obtain ⟨c', hc'⟩ := hC2 i0; obtain ⟨a₀, ha₀⟩ := h0 i0
      have hadj : G'.Adj (Sum.inl (2, c')) (Sum.inl (0, a₀)) := by
        rw [← hc', ← ha₀]; exact φ.map_rel_iff.mpr (by simp)
      rw [appendixWQHSwitchedGraph_adj_inl_inl] at hadj; simp at hadj
    · rfl
  have hr₁_eq : r₁ = 0 := by simp [r₁, hr₀_eq]
  refine ⟨hr₀_eq ▸ h0, hr₁_eq ▸ h1, fun s j ↦ ?_⟩
  let gC2 : Fin k → Fin k := fun c ↦ (hC2 c).choose
  have hgC2_spec : ∀ c : Fin k, φ (Sum.inl (2, c)) = Sum.inl (2, gC2 c) :=
    fun c ↦ (hC2 c).choose_spec
  have hgC2_surj : Function.Surjective gC2 := Finite.surjective_of_injective fun c₁ c₂ h ↦
    (Prod.ext_iff.mp (Sum.inl.inj (φ.injective ((hgC2_spec c₁).trans
      ((congrArg (fun x ↦ Sum.inl ((2 : Fin 3), x)) h).trans (hgC2_spec c₂).symm))))).2
  rcases hφs : φ (Sum.inr (s, j)) with ⟨r', i'⟩ | ⟨s', j'⟩
  · exfalso
    by_cases hr'2 : r' = 2
    · subst hr'2
      obtain ⟨c, hc⟩ := hgC2_surj i'
      have hceq : Sum.inl ((2 : Fin 3), c) = Sum.inr (s, j) :=
        φ.injective ((hgC2_spec c).trans (by rw [hc, ← hφs]))
      cases hceq
    · obtain ⟨x, hx, hφx⟩ := hS_surj r' (by omega) i'
      obtain ⟨_, _, hri, _⟩ := (mem_range_appendixSwitchEmb_iff k l _).mp
        ((φ.injective (hφx.trans hφs.symm)) ▸ hx)
      cases hri
  · exact ⟨s', j', rfl⟩

/-- No isomorphism `appendixWQHGraph k l B ≃g appendixWQHSwitchedGraph k l B` fixes the
switching set `Set.range (appendixSwitchEmb k l)` setwise (`2 ≤ k`, `2 ≤ l`). -/
theorem appendixWQHGraph_no_fixing_iso {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (B : SimpleGraph (Fin l)) :
    ¬ ∃ φ : appendixWQHGraph k l B ≃g appendixWQHSwitchedGraph k l B,
      ∀ i : Fin (2 * k), φ (appendixSwitchEmb k l i) ∈ Set.range (appendixSwitchEmb k l) := by
  classical
  rintro ⟨φ, hfix⟩
  obtain ⟨hC0, hC1, hInr⟩ := appendix_no_fixing_step hk B φ hfix
  let G := appendixWQHGraph k l B
  let G' := appendixWQHSwitchedGraph k l B
  have houtDeg : ∀ (v : AppendixVert k l),
      (Finset.univ.filter fun p : Fin 3 × Fin l ↦ G'.Adj (φ v) (Sum.inr p)).card =
      (Finset.univ.filter fun p : Fin 3 × Fin l ↦ G.Adj v (Sum.inr p)).card := fun v ↦ by
    let ψ₀ : Fin 3 × Fin l → Fin 3 × Fin l :=
      fun p ↦ ((hInr p.1 p.2).choose, (hInr p.1 p.2).choose_spec.choose)
    have hψ₀_eq : ∀ p : Fin 3 × Fin l, φ (Sum.inr p) = Sum.inr (ψ₀ p) :=
      fun p ↦ (hInr p.1 p.2).choose_spec.choose_spec
    have hψ₀_inj : Function.Injective ψ₀ := fun p₁ p₂ h ↦
      Sum.inr.inj (φ.injective ((hψ₀_eq p₁).trans ((congrArg Sum.inr h).trans (hψ₀_eq p₂).symm)))
    let ψ : Equiv.Perm (Fin 3 × Fin l) :=
      Equiv.ofBijective ψ₀ ((Finite.injective_iff_bijective).mp hψ₀_inj)
    have himg : (Finset.univ.filter fun p : Fin 3 × Fin l ↦ G'.Adj (φ v) (Sum.inr p)) =
        (Finset.univ.filter fun q : Fin 3 × Fin l ↦ G.Adj v (Sum.inr q)).map ψ.toEmbedding := by
      ext p; rw [Finset.mem_map_equiv]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      conv_lhs => rw [← ψ.apply_symm_apply p]
      change G'.Adj (φ v) (Sum.inr (ψ₀ (ψ.symm p))) ↔ _
      rw [← hψ₀_eq (ψ.symm p)]; exact φ.map_rel_iff
    rw [himg, Finset.card_map]
  let i0 : Fin k := ⟨0, by omega⟩
  have card_zero_univ : ∀ s₀ : Fin 3,
      (Finset.univ.filter fun p : Fin 3 × Fin l ↦ p.1 = s₀).card = l := fun s₀ ↦ by
    have himg : (Finset.univ.filter fun p : Fin 3 × Fin l ↦ p.1 = s₀) =
        Finset.univ.map ⟨fun j : Fin l ↦ (s₀, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
      ext ⟨s, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun h ↦ ⟨j, Prod.ext h.symm rfl⟩, fun ⟨_, hs⟩ ↦ (Prod.ext_iff.mp hs).1.symm⟩
    rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have card_ne_univ : ∀ s₀ : Fin 3,
      (Finset.univ.filter fun p : Fin 3 × Fin l ↦ p.1 ≠ s₀).card = 2 * l := fun s₀ ↦ by
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3 × Fin l))) (p := fun p ↦ p.1 = s₀)
    rw [card_zero_univ s₀, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at hc; simp only [ne_eq]; omega
  have hL_deg : ∀ r : Fin 3,
      (Finset.univ.filter fun p : Fin 3 × Fin l ↦ G.Adj (Sum.inl (r, i0)) (Sum.inr p)).card =
        l := fun r ↦ by
    rw [show (Finset.univ.filter fun p : Fin 3 × Fin l ↦ G.Adj (Sum.inl (r, i0)) (Sum.inr p)) =
        Finset.univ.filter fun p : Fin 3 × Fin l ↦ p.1 = r from by
      ext ⟨s, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G,
        appendixWQHGraph_adj_inl_inr, i0]; by_cases hs : r = s <;> simp [hs, Ne.symm],
      card_zero_univ]
  have hR_zero : ∀ (r : Fin 3) (j' : Fin k),
      (Finset.univ.filter fun p : Fin 3 × Fin l ↦
        G'.Adj (Sum.inl (r, j')) (Sum.inr p)).card = l → j' = i0 := fun r j' hR ↦ by
    by_cases hj0 : j'.1 = 0
    · exact Fin.ext hj0
    · exfalso
      by_cases hj1 : j'.1 = 1
      · have hf : (Finset.univ.filter fun p : Fin 3 × Fin l ↦
            G'.Adj (Sum.inl (r, j')) (Sum.inr p)) =
            Finset.univ.filter fun p : Fin 3 × Fin l ↦ p.1 ≠ r := by
          ext ⟨s, j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, G',
            appendixWQHSwitchedGraph_adj_inl_inr]
          by_cases hs : r = s <;> simp [hs, Ne.symm, hj1]
        rw [hf, card_ne_univ] at hR; omega
      · have hf : (Finset.univ.filter fun p : Fin 3 × Fin l ↦
            G'.Adj (Sum.inl (r, j')) (Sum.inr p)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro ⟨s, j⟩ _ hadj
          rw [appendixWQHSwitchedGraph_adj_inl_inr] at hadj; split_ifs at hadj <;> contradiction
        rw [hf, Finset.card_empty] at hR; omega
  have hφ00 : φ (Sum.inl (0, i0)) = Sum.inl (1, i0) := by
    obtain ⟨j', hj'⟩ := hC0 i0
    have hcard := (houtDeg (Sum.inl (0, i0))).trans (hL_deg 0)
    rw [hj'] at hcard; rw [hj', hR_zero 1 j' hcard]
  have hφ10 : φ (Sum.inl (1, i0)) = Sum.inl (0, i0) := by
    obtain ⟨j', hj'⟩ := hC1 i0
    have hcard := (houtDeg (Sum.inl (1, i0))).trans (hL_deg 1)
    rw [hj'] at hcard; rw [hj', hR_zero 0 j' hcard]
  let j0 : Fin l := ⟨0, by omega⟩
  let j1 : Fin l := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; simp [j0, j1] at this
  have hInr_eq : ∀ (r₀ r₁ : Fin 3) (j : Fin l), φ (Sum.inl (r₀, i0)) = Sum.inl (r₁, i0) →
      ∃ k', φ (Sum.inr (r₀, j)) = Sum.inr (r₁, k') := fun r₀ r₁ j hφr ↦ by
    obtain ⟨s', k', hsk⟩ := hInr r₀ j
    have hadj : G'.Adj (Sum.inl (r₁, i0)) (Sum.inr (s', k')) := by
      rw [← hφr, ← hsk]; exact φ.map_rel_iff.mpr (by simp [i0])
    rw [appendixWQHSwitchedGraph_adj_inl_inr] at hadj
    have hrs : r₁ = s' := by by_contra hne; simp [hne, i0] at hadj
    exact ⟨k', hrs ▸ hsk⟩
  obtain ⟨k₀, h00⟩ := hInr_eq 0 1 j0 hφ00
  obtain ⟨k₁, h10⟩ := hInr_eq 1 0 j0 hφ10
  obtain ⟨k₂, h11⟩ := hInr_eq 1 0 j1 hφ10
  have hadj_00_10 : G'.Adj (Sum.inr (1, k₀)) (Sum.inr (0, k₁)) := by
    rw [← h00, ← h10]; exact φ.map_rel_iff.mpr (by rw [appendixWQHGraph_adj_inr_inr]; simp [j0])
  have hadj_00_11 : G'.Adj (Sum.inr (1, k₀)) (Sum.inr (0, k₂)) := by
    rw [← h00, ← h11]; exact φ.map_rel_iff.mpr (by rw [appendixWQHGraph_adj_inr_inr]; simp [j0])
  rw [appendixWQHSwitchedGraph_adj_inr_inr] at hadj_00_10 hadj_00_11
  simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 + 1 by decide] at hadj_00_10 hadj_00_11
  have hk₁ : k₁ = j0 := Fin.ext hadj_00_10
  have hk₂ : k₂ = j0 := Fin.ext hadj_00_11
  have heq_inj : φ (Sum.inr (1, j0)) = φ (Sum.inr (1, j1)) := by rw [h10, h11, hk₁, hk₂]
  exact hj01 (Prod.ext_iff.mp (Sum.inr.inj (φ.injective heq_inj))).2

end Papers.arxiv_2503_08627
