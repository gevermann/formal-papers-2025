module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxi Nie, Yibo Ren, Hehui Wu,
   "Decomposition of Cliques into $k$-Star-Forests", arXiv:2509.18567,
   https://arxiv.org/abs/2509.18567. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18567.LowerBounds
public import Mathlib.Data.ZMod.Basic

/-!
# Impossibility at $n = 9, 18$, $27$-Vertex Construction, Blowup Lemma, and `thm:3-star`

This module formalizes (under standard Lean axioms) the impossibility of achieving $F_3(n) =
5n/9$ at $n = 9$ and $n = 18$, the explicit $15$-forest $3$-star-forest decomposition of $K_{27}$,
the general blowup lemma $F_k(tn) \le t m$, and the headline theorem $F_3(n) = 5n/9$ for positive
multiples $n$ of $27$ from `main.tex` (Theorem `\label{thm:3-star}`,
Subsection `\label{subsec:n=27}`, and Subsection `\label{subsec:blowup}`).

## Main declarations

- **Impossibility at $n = 9$ and $n = 18$**:
  `Papers.arxiv_2509_18567.completeKStarForestNumber_three_nine_gt`,
  `Papers.arxiv_2509_18567.completeKStarForestNumber_three_eighteen_gt`.
- **The $n = 27$ construction**: `V27`, `card_V27`, `F27`, `card_F27`, `centers27`,
  `centers27_def`, `mem_centers27_fS`, `mem_centers27_fX`, `mem_centers27_fY`, `card_centers27_le`,
  `parent27`, `parent27_def`, `parent27_fS`, `parent27_fX`, `parent27_fY`, `forest27`,
  `forest27_def`, `forest27_adj`, `isKStarForest_forest27`, `iSup_forest27_eq_top`, and
  `completeKStarForestNumber_three_27_eq`.
- **Blowup lemma and headline theorem**:
  `Papers.arxiv_2509_18567.lem_blowup`,
  `Papers.arxiv_2509_18567.thm_3_star`.

## Source correspondence

Corresponds to `main.tex`:
- Line 181: `completeKStarForestNumber_three_nine_gt`,
  `completeKStarForestNumber_three_eighteen_gt`.
- Subsection `\label{subsec:n=27}` (lines 183–300): `V27`, `F27`, `centers27`, `parent27`,
  `forest27`, `isKStarForest_forest27`, `iSup_forest27_eq_top`,
  `completeKStarForestNumber_three_27_eq`.
- Subsection `\label{subsec:blowup}` (`\label{lem:blowup}`, lines 307–327): `lem_blowup`.
- Section 1 (`\label{thm:3-star}`, lines 86–88 and line 329): `thm_3_star`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_18567

/-! ### 1. Impossibility at `n = 9` and `n = 18` -/

/-- No `5`-forest `3`-star-forest decomposition of `K_9` exists (`72 ≤ 60` is false). -/
theorem completeKStarForestNumber_three_nine_gt :
    5 < SimpleGraph.completeKStarForestNumber 3 9 := by
  by_contra hlt
  have hge := completeKStarForestNumber_three_ge (by decide : 3 ≤ 9)
  have hle : SimpleGraph.completeKStarForestNumber 3 9 ≤ 5 := by omega
  rw [SimpleGraph.completeKStarForestNumber_def,
    SimpleGraph.kStarForestNumber_le_iff (by decide : 1 ≤ 3)] at hle
  obtain ⟨F, hSF, _, hSup, _⟩ := hle
  have hbound := threeStar_extremal_edge_bound (n := 9) (m := 5) (by decide) rfl F hSF hSup
  omega

/-- No `10`-forest `3`-star-forest decomposition of `K_{18}` exists (`306 ≤ 300` is false). -/
theorem completeKStarForestNumber_three_eighteen_gt :
    10 < SimpleGraph.completeKStarForestNumber 3 18 := by
  by_contra hlt
  have hge := completeKStarForestNumber_three_ge (by decide : 3 ≤ 18)
  have hle : SimpleGraph.completeKStarForestNumber 3 18 ≤ 10 := by omega
  rw [SimpleGraph.completeKStarForestNumber_def,
    SimpleGraph.kStarForestNumber_le_iff (by decide : 1 ≤ 3)] at hle
  obtain ⟨F, hSF, _, hSup, _⟩ := hle
  have hbound := threeStar_extremal_edge_bound (n := 18) (m := 10) (by decide) rfl F hSF hSup
  omega

/-! ### 2. Explicit `15`-Forest `3`-Star-Forest Decomposition of `K_{27}` -/

private lemma z3_cases (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  match t with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

/-- The `27`-element vertex set `ZMod 3 × ZMod 3 × ZMod 3` of `K_{27}`. -/
abbrev V27 : Type := ZMod 3 × ZMod 3 × ZMod 3

/-- The cardinality of `V27` is `27`. -/
theorem card_V27 : Fintype.card V27 = 27 := by
  simp [V27, ZMod.card]

private noncomputable def v27Equiv : V27 ≃ Fin 27 :=
  Fintype.equivFinOfCardEq card_V27

/-- The `15`-element index type for the `3`-star-forests in the `n = 27` construction:
`fS i j` (`S_{ij}`), `fX j` (`S_{X_j}`), and `fY i` (`S_{Y_i}`). -/
inductive F27 : Type
  | fS (i j : ZMod 3)
  | fX (j : ZMod 3)
  | fY (i : ZMod 3)
  deriving DecidableEq, Fintype

/-- The cardinality of `F27` is `15`. -/
theorem card_F27 : Fintype.card F27 = 15 := by
  decide

private noncomputable def f27Equiv : F27 ≃ Fin 15 :=
  Fintype.equivFinOfCardEq card_F27

/-- The center set of each `3`-star-forest in the `n = 27` construction. -/
def centers27 : F27 → Finset V27
  | .fS i j => {(i, j, 0), (i, j, 1), (i, j, 2)}
  | .fX j => {(0, j, 1), (1, j, 1), (2, j, 1)}
  | .fY i => {(i, 0, 2), (i, 1, 2), (i, 2, 2)}

/-- Definitional expansion of `centers27`. -/
lemma centers27_def (f : F27) :
    centers27 f = match f with
      | .fS i j => {(i, j, 0), (i, j, 1), (i, j, 2)}
      | .fX j => {(0, j, 1), (1, j, 1), (2, j, 1)}
      | .fY i => {(i, 0, 2), (i, 1, 2), (i, 2, 2)} := by
  cases f <;> rfl

/-- Every star forest in the `n = 27` construction has at most `3` centers. -/
theorem card_centers27_le (f : F27) : (centers27 f).card ≤ 3 := by
  rcases f with ⟨i, j⟩ | j | i <;>
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))

/-- Membership characterization for `centers27 (.fS i₀ j₀)`. -/
@[simp, grind =]
lemma mem_centers27_fS (i₀ j₀ a b c : ZMod 3) :
    (a, b, c) ∈ centers27 (.fS i₀ j₀) ↔ a = i₀ ∧ b = j₀ := by
  simp only [centers27, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩) <;> exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rcases z3_cases c with rfl | rfl | rfl <;> simp

/-- Membership characterization for `centers27 (.fX j₀)`. -/
@[simp, grind =]
lemma mem_centers27_fX (j₀ a b c : ZMod 3) :
    (a, b, c) ∈ centers27 (.fX j₀) ↔ b = j₀ ∧ c = 1 := by
  simp only [centers27, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) <;> exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rcases z3_cases a with rfl | rfl | rfl <;> simp

/-- Membership characterization for `centers27 (.fY i₀)`. -/
@[simp, grind =]
lemma mem_centers27_fY (i₀ a b c : ZMod 3) :
    (a, b, c) ∈ centers27 (.fY i₀) ↔ a = i₀ ∧ c = 2 := by
  simp only [centers27, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩) <;> exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rcases z3_cases b with rfl | rfl | rfl <;> simp

/-- The parent map assigning each non-center vertex of `V27` to its center in `f` (or to an
off-center vertex for isolated vertices `(i, b, 1)` in `S_{Y_i}`). -/
def parent27 : F27 → V27 → V27
  | .fS i j => fun (a, b, c) ↦
    let da := a - i
    let db := b - j
    if c = 0 then
      if (da = 2 ∧ db = 0) ∨ (da = 1 ∧ db = 1) then (i, j, 1)
      else if (da = 0 ∧ db = 2) ∨ (da = 2 ∧ db = 1) then (i, j, 2)
      else (i, j, 0)
    else
      if (da = 1 ∧ db = 0) ∨ (da = 2 ∧ db = 2) then (i, j, 1)
      else if (da = 0 ∧ db = 1) ∨ (da = 1 ∧ db = 2) then (i, j, 2)
      else (i, j, 0)
  | .fX j => fun (a, b, c) ↦
    let db := b - j
    if c = 0 then
      if db = 1 then (a + 1, j, 1) else (a, j, 1)
    else
      if db = 2 then (a - 1, j, 1) else (a, j, 1)
  | .fY i => fun (a, b, c) ↦
    let da := a - i
    if c = 0 then
      if da = 1 then (i, b - 1, 2) else (i, b, 2)
    else if c = 1 ∧ da = 0 then
      (i, b, 1)
    else
      if da = 2 then (i, b + 1, 2) else (i, b, 2)

/-- Definitional expansion of `parent27`. -/
lemma parent27_def (f : F27) (u : V27) :
    parent27 f u = match f, u with
      | .fS i j, (a, b, c) =>
        let da := a - i
        let db := b - j
        if c = 0 then
          if (da = 2 ∧ db = 0) ∨ (da = 1 ∧ db = 1) then (i, j, 1)
          else if (da = 0 ∧ db = 2) ∨ (da = 2 ∧ db = 1) then (i, j, 2)
          else (i, j, 0)
        else
          if (da = 1 ∧ db = 0) ∨ (da = 2 ∧ db = 2) then (i, j, 1)
          else if (da = 0 ∧ db = 1) ∨ (da = 1 ∧ db = 2) then (i, j, 2)
          else (i, j, 0)
      | .fX j, (a, b, c) =>
        let db := b - j
        if c = 0 then
          if db = 1 then (a + 1, j, 1) else (a, j, 1)
        else
          if db = 2 then (a - 1, j, 1) else (a, j, 1)
      | .fY i, (a, b, c) =>
        let da := a - i
        if c = 0 then
          if da = 1 then (i, b - 1, 2) else (i, b, 2)
        else if c = 1 ∧ da = 0 then
          (i, b, 1)
        else
          if da = 2 then (i, b + 1, 2) else (i, b, 2) := by
  rcases u with ⟨a, b, c⟩
  cases f <;> rfl

/-- Evaluation of `parent27` on `S_{ij}`. -/
@[simp, grind =]
lemma parent27_fS (i j a b c : ZMod 3) :
    parent27 (.fS i j) (a, b, c) =
      let da := a - i
      let db := b - j
      if c = 0 then
        if (da = 2 ∧ db = 0) ∨ (da = 1 ∧ db = 1) then (i, j, 1)
        else if (da = 0 ∧ db = 2) ∨ (da = 2 ∧ db = 1) then (i, j, 2)
        else (i, j, 0)
      else
        if (da = 1 ∧ db = 0) ∨ (da = 2 ∧ db = 2) then (i, j, 1)
        else if (da = 0 ∧ db = 1) ∨ (da = 1 ∧ db = 2) then (i, j, 2)
        else (i, j, 0) := by rfl

/-- Evaluation of `parent27` on `S_{X_j}`. -/
@[simp, grind =]
lemma parent27_fX (j a b c : ZMod 3) :
    parent27 (.fX j) (a, b, c) =
      let db := b - j
      if c = 0 then
        if db = 1 then (a + 1, j, 1) else (a, j, 1)
      else
        if db = 2 then (a - 1, j, 1) else (a, j, 1) := by rfl

/-- Evaluation of `parent27` on `S_{Y_i}`. -/
@[simp, grind =]
lemma parent27_fY (i a b c : ZMod 3) :
    parent27 (.fY i) (a, b, c) =
      let da := a - i
      if c = 0 then
        if da = 1 then (i, b - 1, 2) else (i, b, 2)
      else if c = 1 ∧ da = 0 then
        (i, b, 1)
      else
        if da = 2 then (i, b + 1, 2) else (i, b, 2) := by rfl

/-- The `f`-th `3`-star-forest on `V27` in the `n = 27` construction. -/
def forest27 (f : F27) : SimpleGraph V27 :=
  SimpleGraph.starForestOfMap (centers27 f) (parent27 f)

/-- Definitional expansion of `forest27`. -/
lemma forest27_def (f : F27) :
    forest27 f = SimpleGraph.starForestOfMap (centers27 f) (parent27 f) := by rfl

/-- Adjacency characterization of `forest27`. -/
@[simp, grind =]
lemma forest27_adj (f : F27) (u v : V27) :
    (forest27 f).Adj u v ↔
      u ≠ v ∧ ((u ∈ centers27 f ∧ v ∉ centers27 f ∧ parent27 f v = u) ∨
        (v ∈ centers27 f ∧ u ∉ centers27 f ∧ parent27 f u = v)) := by
  rw [forest27_def, SimpleGraph.starForestOfMap_adj]

/-- Every graph `forest27 f` is a `3`-star-forest. -/
theorem isKStarForest_forest27 (f : F27) : (forest27 f).IsKStarForest 3 :=
  SimpleGraph.isKStarForest_starForestOfMap_of_le (centers27 f) (parent27 f)
    (card_centers27_le f)

private def shift27 (i j : ZMod 3) : V27 → V27
  | (a, b, c) => (a + i, b + j, c)

private def translateF27 (i j : ZMod 3) : F27 → F27
  | .fS i₀ j₀ => .fS (i₀ + i) (j₀ + j)
  | .fX j₀ => .fX (j₀ + j)
  | .fY i₀ => .fY (i₀ + i)

private lemma shift27_injective (i j : ZMod 3) : Function.Injective (shift27 i j) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [shift27, Prod.mk.injEq] at h
  exact Prod.ext (add_right_cancel h.1) (Prod.ext (add_right_cancel h.2.1) h.2.2)

private lemma mem_centers27_translate (i j : ZMod 3) (f : F27) (u : V27) :
    shift27 i j u ∈ centers27 (translateF27 i j f) ↔ u ∈ centers27 f := by
  rcases u with ⟨a, b, c⟩
  rcases f with ⟨i₀, j₀⟩ | j₀ | i₀ <;>
    simp only [shift27, translateF27, mem_centers27_fS, mem_centers27_fX, mem_centers27_fY,
      add_right_cancel_iff]

private lemma parent27_translate (i j : ZMod 3) (f : F27) (u : V27) :
    parent27 (translateF27 i j f) (shift27 i j u) = shift27 i j (parent27 f u) := by
  rcases u with ⟨a, b, c⟩
  rcases f with ⟨i₀, j₀⟩ | j₀ | i₀
  · simp only [translateF27, shift27, parent27, add_sub_add_right_eq_sub]
    split_ifs <;> rfl
  · simp only [translateF27, shift27, parent27, add_sub_add_right_eq_sub]
    have h1 : a + i + 1 = a + 1 + i := add_right_comm a i 1
    have h2 : a + i - 1 = a - 1 + i := by
      rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
    split_ifs <;> simp [h1, h2]
  · simp only [translateF27, shift27, parent27, add_sub_add_right_eq_sub]
    have h1 : b + j + 1 = b + 1 + j := add_right_comm b j 1
    have h2 : b + j - 1 = b - 1 + j := by
      rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
    split_ifs <;> simp [h1, h2]

private lemma adj_forest27_translate (i j : ZMod 3) (f : F27) (u v : V27) :
    (forest27 (translateF27 i j f)).Adj (shift27 i j u) (shift27 i j v) ↔
      (forest27 f).Adj u v := by
  simp only [forest27_adj, (shift27_injective i j).ne_iff, mem_centers27_translate,
    parent27_translate, (shift27_injective i j).eq_iff]

private def witness27 (k d₁ d₂ k' : ZMod 3) : F27 :=
  if k = 0 ∧ k' = 0 then
    if (d₁ = 0 ∧ d₂ = 1) ∨ (d₁ = 1 ∧ d₂ = 0) ∨ (d₁ = 1 ∧ d₂ = 2) ∨ (d₁ = 2 ∧ d₂ = 2) then
      .fS 0 0
    else
      .fS d₁ d₂
  else if k = 0 ∧ k' = 1 then
    if (d₁ = 0 ∧ d₂ = 2) ∨ (d₁ = 2 ∧ d₂ = 0) ∨ (d₁ = 2 ∧ d₂ = 1) ∨ (d₁ = 1 ∧ d₂ = 1) then
      .fS 0 0
    else if (d₁ = 1 ∧ d₂ = 0) ∨ (d₁ = 2 ∧ d₂ = 2) then
      .fS d₁ d₂
    else
      .fX d₂
  else if k = 0 ∧ k' = 2 then
    if (d₁ = 0 ∧ d₂ = 2) ∨ (d₁ = 2 ∧ d₂ = 0) ∨ (d₁ = 2 ∧ d₂ = 1) ∨ (d₁ = 1 ∧ d₂ = 1) then
      .fS 0 0
    else if (d₁ = 0 ∧ d₂ = 1) ∨ (d₁ = 1 ∧ d₂ = 2) then
      .fS d₁ d₂
    else
      .fY d₁
  else if k = 1 ∧ k' = 1 then
    if (d₁ = 1 ∧ d₂ = 0) ∨ (d₁ = 2 ∧ d₂ = 2) then
      .fS 0 0
    else if (d₁ = 2 ∧ d₂ = 0) ∨ (d₁ = 1 ∧ d₂ = 1) then
      .fS d₁ d₂
    else if (d₁ = 1 ∧ d₂ = 2) ∨ (d₁ = 0 ∧ d₂ = 1) then
      .fX 0
    else
      .fX d₂
  else if k = 1 ∧ k' = 2 then
    if (d₁ = 1 ∧ d₂ = 0) ∨ (d₁ = 2 ∧ d₂ = 2) then
      .fS 0 0
    else if (d₁ = 1 ∧ d₂ = 2) ∨ (d₁ = 0 ∧ d₂ = 1) ∨ (d₁ = 0 ∧ d₂ = 0) then
      .fX 0
    else if (d₁ = 0 ∧ d₂ = 2) ∨ (d₁ = 2 ∧ d₂ = 1) then
      .fS d₁ d₂
    else
      .fY d₁
  else
    if (d₁ = 0 ∧ d₂ = 1) ∨ (d₁ = 1 ∧ d₂ = 2) then
      .fS 0 0
    else if (d₁ = 0 ∧ d₂ = 2) ∨ (d₁ = 2 ∧ d₂ = 1) then
      .fS d₁ d₂
    else if (d₁ = 1 ∧ d₂ = 0) ∨ (d₁ = 2 ∧ d₂ = 2) then
      .fY 0
    else
      .fY d₁

private lemma cover27_zero_of_le (k d₁ d₂ k' : ZMod 3) (hk : k.val ≤ k'.val)
    (hne : ((0, 0, k) : V27) ≠ (d₁, d₂, k')) :
    ∃ f : F27, (forest27 f).Adj (0, 0, k) (d₁, d₂, k') := by
  refine ⟨witness27 k d₁ d₂ k', ?_⟩
  rw [forest27_adj]
  rcases z3_cases k with rfl | rfl | rfl <;>
    rcases z3_cases k' with rfl | rfl | rfl <;>
    first
    | (exfalso; revert hk; decide)
    | (rcases z3_cases d₁ with rfl | rfl | rfl <;>
        rcases z3_cases d₂ with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | decide)

/-- The `15` star forests `forest27 f` cover all edges of the complete graph on `V27`. -/
theorem iSup_forest27_eq_top : ⨆ f : F27, forest27 f = ⊤ := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
  refine ⟨fun ⟨f, hf⟩ ↦ (forest27 f).ne_of_adj hf, fun hne ↦ ?_⟩
  have hcover_le : ∀ a b c a' b' c' : ZMod 3, c.val ≤ c'.val →
      ((a, b, c) : V27) ≠ (a', b', c') →
      ∃ f : F27, (forest27 f).Adj (a, b, c) (a', b', c') := by
    intro a b c a' b' c' hc hne'
    have hne0 : ((0, 0, c) : V27) ≠ (a' - a, b' - b, c') := by
      intro heq
      apply hne'
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (eq_of_sub_eq_zero heq.1.symm).symm
        (Prod.ext (eq_of_sub_eq_zero heq.2.1.symm).symm heq.2.2)
    obtain ⟨f, hf⟩ := cover27_zero_of_le c (a' - a) (b' - b) c' hc hne0
    refine ⟨translateF27 a b f, ?_⟩
    have h1 : shift27 a b (0, 0, c) = (a, b, c) := by simp [shift27]
    have h2 : shift27 a b (a' - a, b' - b, c') = (a', b', c') := by
      simp [shift27, sub_add_cancel]
    rwa [← h1, ← h2, adj_forest27_translate]
  by_cases hk : k.val ≤ k'.val
  · exact hcover_le i j k i' j' k' hk hne
  · obtain ⟨f, hf⟩ := hcover_le i' j' k' i j k (by omega) hne.symm
    exact ⟨f, hf.symm⟩

/-- Exact `3`-star-forest number of `K_{27}`: `F_3(27) = 15`. -/
theorem completeKStarForestNumber_three_27_eq :
    SimpleGraph.completeKStarForestNumber 3 27 = 15 := by
  have hge : 15 ≤ SimpleGraph.completeKStarForestNumber 3 27 := by
    have h := completeKStarForestNumber_three_ge (by decide : 3 ≤ 27)
    omega
  refine le_antisymm ?_ hge
  let iso : (⊤ : SimpleGraph V27) ≃g (⊤ : SimpleGraph (Fin 27)) :=
    { toEquiv := v27Equiv
      map_rel_iff' := fun {u v} ↦ by simp [SimpleGraph.top_adj] }
  rw [SimpleGraph.completeKStarForestNumber_def, ← iso.kStarForestNumber_eq (by decide)]
  refine SimpleGraph.kStarForestNumber_le_of_cover (by decide)
    (fun j : Fin 15 ↦ forest27 (f27Equiv.symm j))
    (fun j ↦ isKStarForest_forest27 (f27Equiv.symm j)) (fun _ ↦ le_top) ?_
  ext u v
  rw [SimpleGraph.iSup_adj]
  constructor
  · rintro ⟨j, hj⟩
    exact (forest27 _).ne_of_adj hj
  · intro huv
    have huv' : (⨆ f : F27, forest27 f).Adj u v := iSup_forest27_eq_top ▸ huv
    rw [SimpleGraph.iSup_adj] at huv'
    obtain ⟨f, hf⟩ := huv'
    exact ⟨f27Equiv f, by simpa using hf⟩

/-! ### 3. Blowup Lemma and Headline Theorem `thm:3-star` -/

/-- **Blowup lemma**: for integers `k, n, m, t ≥ 1`, if `m + 2 ≤ n` and `F_k(n) ≤ m`, then
`F_k(t * n) ≤ t * m`. -/
theorem lem_blowup {k n m t : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hmn : m + 2 ≤ n) (hle : SimpleGraph.completeKStarForestNumber k n ≤ m) :
    SimpleGraph.completeKStarForestNumber k (t * n) ≤ t * m := by
  classical
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [SimpleGraph.completeKStarForestNumber_def,
    SimpleGraph.kStarForestNumber_le_iff hk] at hle
  obtain ⟨F, hSF, _, hSup, _⟩ := hle
  let hSF' : ∀ j, (F j).IsStarForest := fun j ↦ (hSF j).isStarForest
  let B := SimpleGraph.starForestRootHypergraph F hSF'
  have hmin : ∀ a : Fin (n' + 1), 1 ≤ B.degree a :=
    prop_no_isolated_vertex_fin F hSF' hSup (by omega)
  have hex : ∀ a : Fin (n' + 1), ∃ j : Fin (m' + 1), a ∈ B.inc j := by
    intro a
    have hdeg := hmin a
    rw [MultiHypergraph.degree_def] at hdeg
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < #(B.incEdges a))
    exact ⟨j, (MultiHypergraph.mem_incEdges_iff.mp hj).2⟩
  let favForest : Fin (n' + 1) → Fin (m' + 1) := fun a ↦ (hex a).choose
  have hfav : ∀ a : Fin (n' + 1), a ∈ B.inc (favForest a) := fun a ↦ (hex a).choose_spec
  let R : Fin (m' + 1) × Fin (t' + 1) → Finset (Fin (n' + 1) × Fin (t' + 1)) :=
    fun (j, b) ↦ (B.inc j).image fun a ↦ (a, b)
  let π : Fin (m' + 1) × Fin (t' + 1) → Fin (n' + 1) × Fin (t' + 1) →
      Fin (n' + 1) × Fin (t' + 1) := fun (j, b) (u, _) ↦
    if u ∈ B.inc j then (u, b)
    else if h : ∃ a : Fin (n' + 1), (F j).Adj u a then (h.choose, b)
    else (u, b)
  let tildeF : Fin (m' + 1) × Fin (t' + 1) → SimpleGraph (Fin (n' + 1) × Fin (t' + 1)) :=
    fun jb ↦ SimpleGraph.starForestOfMap (R jb) (π jb)
  have hR_mem : ∀ (j : Fin (m' + 1)) (b b' : Fin (t' + 1)) (a : Fin (n' + 1)),
      (a, b') ∈ R (j, b) ↔ a ∈ B.inc j ∧ b' = b := by
    intro j b b' a
    simp only [R, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨x, hx, hxa, hbb'⟩ ↦ ⟨hxa ▸ hx, hbb'.symm⟩,
      fun ⟨ha, hb⟩ ↦ ⟨a, ha, rfl, hb.symm⟩⟩
  have hR_card : ∀ jb : Fin (m' + 1) × Fin (t' + 1), (R jb).card ≤ k := by
    rintro ⟨j, b⟩
    exact Finset.card_image_le.trans (SimpleGraph.starForestRootHypergraph_card_inc_le F hSF j)
  have htilde_SF : ∀ jb : Fin (m' + 1) × Fin (t' + 1), (tildeF jb).IsKStarForest k := fun jb ↦
    SimpleGraph.isKStarForest_starForestOfMap_of_le (R jb) (π jb) (hR_card jb)
  have htilde_cov : ⨆ jb : Fin (m' + 1) × Fin (t' + 1), tildeF jb = ⊤ := by
    ext ⟨u, b₁⟩ ⟨v, b₂⟩
    rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
    refine ⟨fun ⟨jb, hjb⟩ ↦ (tildeF jb).ne_of_adj hjb, fun hne ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      have hb : b₁ ≠ b₂ := fun heq ↦ hne (Prod.ext rfl heq)
      refine ⟨(favForest u, b₁), SimpleGraph.starForestOfMap_adj_of_mem
        ((hR_mem _ _ _ _).mpr ⟨hfav u, rfl⟩)
        (fun hmem ↦ hb ((hR_mem _ _ _ _).mp hmem).2.symm) ?_⟩
      dsimp only [π]
      exact ite_eq_left (hfav u)
    · have htop : (⊤ : SimpleGraph (Fin (n' + 1))).Adj u v := huv
      rw [← hSup, SimpleGraph.iSup_adj] at htop
      obtain ⟨j, hadj⟩ := htop
      rcases SimpleGraph.starForestRootHypergraph_adj_mem F hSF' hadj with
        ⟨hu_mem, hv_uniq⟩ | ⟨hv_mem, hu_uniq⟩
      · have hv_not : v ∉ B.inc j := fun hv_mem ↦
          SimpleGraph.starForestRootHypergraph_not_reachable F hSF'
            hu_mem hv_mem huv hadj.reachable
        refine ⟨(j, b₁), SimpleGraph.starForestOfMap_adj_of_mem
          ((hR_mem _ _ _ _).mpr ⟨hu_mem, rfl⟩)
          (fun hmem ↦ hv_not ((hR_mem _ _ _ _).mp hmem).1) ?_⟩
        dsimp only [π]
        have hEx : ∃ a : Fin (n' + 1), (F j).Adj v a := ⟨u, hadj.symm⟩
        rw [ite_eq_right hv_not, dite_eq_left hEx]
        exact Prod.ext (hv_uniq _ hEx.choose_spec) rfl
      · have hu_not : u ∉ B.inc j := fun hu_mem ↦
          SimpleGraph.starForestRootHypergraph_not_reachable F hSF'
            hv_mem hu_mem (Ne.symm huv) hadj.symm.reachable
        refine ⟨(j, b₂), (SimpleGraph.starForestOfMap_adj_of_mem
          ((hR_mem _ _ _ _).mpr ⟨hv_mem, rfl⟩)
          (fun hmem ↦ hu_not ((hR_mem _ _ _ _).mp hmem).1) ?_).symm⟩
        dsimp only [π]
        have hEx : ∃ a : Fin (n' + 1), (F j).Adj u a := ⟨v, hadj⟩
        rw [ite_eq_right hu_not, dite_eq_left hEx]
        exact Prod.ext (hu_uniq _ hEx.choose_spec) rfl
  have hcardV : Fintype.card (Fin (n' + 1) × Fin (t' + 1)) = (t' + 1) * (n' + 1) := by
    simp [Fintype.card_prod, Nat.mul_comm]
  have hcardE : Fintype.card (Fin (m' + 1) × Fin (t' + 1)) = (t' + 1) * (m' + 1) := by
    simp [Fintype.card_prod, Nat.mul_comm]
  let eV := Fintype.equivFinOfCardEq hcardV
  let eE := Fintype.equivFinOfCardEq hcardE
  let iso :
      (⊤ : SimpleGraph (Fin (n' + 1) × Fin (t' + 1))) ≃g
        (⊤ : SimpleGraph (Fin ((t' + 1) * (n' + 1)))) :=
    { toEquiv := eV
      map_rel_iff' := fun {x y} ↦ by simp [SimpleGraph.top_adj] }
  rw [SimpleGraph.completeKStarForestNumber_def, ← iso.kStarForestNumber_eq hk]
  refine SimpleGraph.kStarForestNumber_le_of_cover hk
    (fun idx : Fin ((t' + 1) * (m' + 1)) ↦ tildeF (eE.symm idx))
    (fun idx ↦ htilde_SF (eE.symm idx)) (fun _ ↦ le_top) ?_
  ext x y
  rw [SimpleGraph.iSup_adj]
  constructor
  · rintro ⟨idx, hidx⟩
    exact (tildeF _).ne_of_adj hidx
  · intro hxy
    have hxy' :
        (⨆ jb : Fin (m' + 1) × Fin (t' + 1), tildeF jb).Adj x y := htilde_cov ▸ hxy
    rw [SimpleGraph.iSup_adj] at hxy'
    obtain ⟨jb, hjb⟩ := hxy'
    exact ⟨eE jb, by simpa using hjb⟩

/-- Exact `3`-star-forest number for all positive multiples of `27`: if `0 < n` and `27 ∣ n`,
then `F_3(n) = 5 * n / 9`. -/
theorem thm_3_star {n : ℕ} (hn_pos : 0 < n) (hdvd : 27 ∣ n) :
    SimpleGraph.completeKStarForestNumber 3 n = 5 * n / 9 := by
  obtain ⟨t, rfl⟩ := hdvd
  have ht : 1 ≤ t := by
    by_contra hlt
    have ht0 : t = 0 := by omega
    subst ht0
    simp at hn_pos
  have hge := completeKStarForestNumber_three_ge (by omega : 3 ≤ 27 * t)
  have hblow : SimpleGraph.completeKStarForestNumber 3 (t * 27) ≤ t * 15 :=
    lem_blowup (by decide) (by decide) (by decide) ht (by decide)
      completeKStarForestNumber_three_27_eq.le
  rw [Nat.mul_comm t 27, Nat.mul_comm t 15] at hblow
  omega

end Papers.arxiv_2509_18567
