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

public import PaperLib.Combinatorics.SimpleGraph.StarForest
public import Mathlib.Data.ZMod.Basic

/-!
# 4-Star-Forest Decomposition for $n = 16$

This module formalizes (under standard Lean axioms) the explicit $10$-forest $4$-star-forest
decomposition of $K_{16}$ from `main.tex` (Section 3, Subsection
`\label{subsec:16}` and Figure `\label{fig:A0A1}`).

## Main declarations

- **Vertex and forest carriers**: `Papers.arxiv_2509_18567.Block16`,
  `Papers.arxiv_2509_18567.V16`, `Papers.arxiv_2509_18567.card_V16`,
  `Papers.arxiv_2509_18567.F16`, `Papers.arxiv_2509_18567.card_F16`.
- **Centers, parents, and forests**: `Papers.arxiv_2509_18567.centers16`,
  `Papers.arxiv_2509_18567.centers16_def`, `Papers.arxiv_2509_18567.mem_centers16_fB`,
  `Papers.arxiv_2509_18567.mem_centers16_fC`, `Papers.arxiv_2509_18567.mem_centers16_fX`,
  `Papers.arxiv_2509_18567.mem_centers16_fY`, `Papers.arxiv_2509_18567.mem_centers16_fZ`,
  `Papers.arxiv_2509_18567.card_centers16_le`, `Papers.arxiv_2509_18567.parent16`,
  `Papers.arxiv_2509_18567.parent16_def`, `Papers.arxiv_2509_18567.parent16_fB`,
  `Papers.arxiv_2509_18567.parent16_fC`, `Papers.arxiv_2509_18567.parent16_fX`,
  `Papers.arxiv_2509_18567.parent16_fY`, `Papers.arxiv_2509_18567.parent16_fZ`,
  `Papers.arxiv_2509_18567.forest16`, `Papers.arxiv_2509_18567.forest16_def`,
  `Papers.arxiv_2509_18567.forest16_adj`.
- **Covering and upper bound**: `Papers.arxiv_2509_18567.isKStarForest_forest16`,
  `Papers.arxiv_2509_18567.iSup_forest16_eq_top`,
  `Papers.arxiv_2509_18567.completeKStarForestNumber_four_16_le`.

## Source correspondence

Corresponds to Section 3 (`\label{subsec:16}` and `\label{fig:A0A1}`, lines 336–429) of
`main.tex`:
- Block decomposition `A₀ ⊔ B ⊔ C ⊔ A₁` and forest index `S_B, S_C, S_{X_i}, S_{Y_i}, S_{Z_i}`:
  `Block16`, `V16`, `F16`, `centers16`, `parent16`, `forest16`.
- Upper bound `F_4(16) ≤ 10`: `isKStarForest_forest16`, `iSup_forest16_eq_top`,
  `completeKStarForestNumber_four_16_le`.

## Formalization Notes

None (the `n = 16` construction matches the compiled source verbatim).
-/

public section

open scoped Finset

namespace Papers.arxiv_2509_18567

private lemma z4_cases (t : ZMod 4) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  match t with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))

/-- The four 4-vertex blocks `A₀, B, C, A₁` partitioning the vertices of `K₁₆`. -/
inductive Block16 : Type
  | A0
  | B
  | C
  | A1
  deriving DecidableEq

instance : Fintype Block16 where
  elems := {.A0, .B, .C, .A1}
  complete x := by cases x <;> simp

/-- The 16-vertex carrier `A₀ ⊔ B ⊔ C ⊔ A₁` for the `n = 16` 4-star-forest decomposition. -/
abbrev V16 : Type := Block16 × ZMod 4

/-- The cardinality of `V16` is `16`. -/
theorem card_V16 : Fintype.card V16 = 16 := by
  decide

private noncomputable def v16Equiv : V16 ≃ Fin 16 :=
  Fintype.equivFinOfCardEq card_V16

/-- Index type for the 10 star forests covering `K₁₆`: `S_B`, `S_C`, `S_{X_i}` (`i : ZMod 4`),
`S_{Y_i}` (`i : Fin 2`), and `S_{Z_i}` (`i : Fin 2`). -/
inductive F16 : Type
  | fB
  | fC
  | fX (i : ZMod 4)
  | fY (i : Fin 2)
  | fZ (i : Fin 2)
  deriving DecidableEq, Fintype

/-- The cardinality of `F16` is `10`. -/
theorem card_F16 : Fintype.card F16 = 10 := by
  decide

private noncomputable def f16Equiv : F16 ≃ Fin 10 :=
  Fintype.equivFinOfCardEq card_F16

private def yBase (i : Fin 2) : ZMod 4 :=
  if i = 0 then 0 else 2

private def zBase (i : Fin 2) : ZMod 4 :=
  if i = 0 then 0 else 1

/-- The center set of each star forest in the `n = 16` construction. -/
def centers16 : F16 → Finset V16
  | .fB => {(.B, 0), (.B, 1), (.B, 2), (.B, 3)}
  | .fC => {(.C, 0), (.C, 1), (.C, 2), (.C, 3)}
  | .fX i => {(.A0, i), (.B, i), (.C, i), (.A1, i)}
  | .fY i => {(.A0, yBase i), (.A0, yBase i + 1)}
  | .fZ i => {(.A1, zBase i), (.A1, zBase i + 2)}

/-- Definitional expansion of `centers16`. -/
lemma centers16_def (f : F16) :
    centers16 f = match f with
      | .fB => {(.B, 0), (.B, 1), (.B, 2), (.B, 3)}
      | .fC => {(.C, 0), (.C, 1), (.C, 2), (.C, 3)}
      | .fX i => {(.A0, i), (.B, i), (.C, i), (.A1, i)}
      | .fY i =>
        let y₀ : ZMod 4 := if i = 0 then 0 else 2
        {(.A0, y₀), (.A0, y₀ + 1)}
      | .fZ i =>
        let z₀ : ZMod 4 := if i = 0 then 0 else 1
        {(.A1, z₀), (.A1, z₀ + 2)} := by
  cases f <;> rfl

/-- Membership characterization for `centers16 .fB`. -/
@[simp, grind =]
lemma mem_centers16_fB (b : Block16) (t : ZMod 4) :
    (b, t) ∈ centers16 .fB ↔ b = .B := by
  rw [centers16_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases b <;> rcases z4_cases t with rfl | rfl | rfl | rfl <;> decide

/-- Membership characterization for `centers16 .fC`. -/
@[simp, grind =]
lemma mem_centers16_fC (b : Block16) (t : ZMod 4) :
    (b, t) ∈ centers16 .fC ↔ b = .C := by
  rw [centers16_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases b <;> rcases z4_cases t with rfl | rfl | rfl | rfl <;> decide

/-- Membership characterization for `centers16 (.fX i)`. -/
@[simp, grind =]
lemma mem_centers16_fX (i : ZMod 4) (b : Block16) (t : ZMod 4) :
    (b, t) ∈ centers16 (.fX i) ↔ t = i := by
  rw [centers16_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  cases b
  · simp [eq_comm]
  · simp [eq_comm]
  · simp [eq_comm]
  · simp [eq_comm]

/-- Membership characterization for `centers16 (.fY i)`. -/
@[simp, grind =]
lemma mem_centers16_fY (i : Fin 2) (b : Block16) (t : ZMod 4) :
    (b, t) ∈ centers16 (.fY i) ↔
      b = .A0 ∧ (if i = 0 then t = 0 ∨ t = 1 else t = 2 ∨ t = 3) := by
  rw [centers16_def]
  fin_cases i <;> cases b <;> rcases z4_cases t with rfl | rfl | rfl | rfl <;> decide

/-- Membership characterization for `centers16 (.fZ i)`. -/
@[simp, grind =]
lemma mem_centers16_fZ (i : Fin 2) (b : Block16) (t : ZMod 4) :
    (b, t) ∈ centers16 (.fZ i) ↔
      b = .A1 ∧ (if i = 0 then t = 0 ∨ t = 2 else t = 1 ∨ t = 3) := by
  rw [centers16_def]
  fin_cases i <;> cases b <;> rcases z4_cases t with rfl | rfl | rfl | rfl <;> decide

/-- Every star forest in the `n = 16` construction has at most `4` centers. -/
theorem card_centers16_le (f : F16) : (centers16 f).card ≤ 4 := by
  fin_cases f <;> decide

private def parent16Y (i : Fin 2) : V16 → V16
  | (.A0, t) => (.A0, yBase i + if t = 0 ∨ t = 2 then 0 else 1)
  | (.B, t) => (.A0, yBase i + if t = 1 ∨ t = 3 then 0 else 1)
  | (.C, t) => (.A0, yBase i + if t = 0 ∨ t = 2 then 0 else 1)
  | (.A1, t) => (.A0, yBase i + if t = 0 ∨ t = 1 then 0 else 1)

private def parent16Z (i : Fin 2) : V16 → V16
  | (.A0, t) => if t = 1 ∨ t = 3 then (.A1, zBase i) else (.A1, zBase i + 2)
  | (.B, t) =>
    let d := t - zBase i
    if d = 1 ∨ d = 2 then (.A1, zBase i) else (.A1, zBase i + 2)
  | (.C, t) =>
    let d := t - zBase i
    if d = 2 ∨ d = 3 then (.A1, zBase i) else (.A1, zBase i + 2)
  | (.A1, t) => (.A1, t - 1)

private def parent16X (i : ZMod 4) : V16 → V16
  | (.A0, t) =>
    let d := t - i
    if d = 3 then (.A0, i) else if d = 2 then (.B, i) else (.C, i)
  | (.B, t) =>
    let d := t - i
    if d = 2 ∨ d = 3 then (.B, i) else (.C, i)
  | (.C, t) =>
    let d := t - i
    if d = 1 then (.B, i) else (.C, i)
  | (.A1, t) =>
    let d := t - i
    if d = 1 then (.B, i) else if d = 3 then (.C, i) else (.A1, i)

/-- The parent map assigning each non-center vertex of `V16` to its star center in `f`. -/
def parent16 : F16 → V16 → V16
  | .fB => fun
    | (.C, t) => (.B, t + 2)
    | (_, t) => (.B, t)
  | .fC => fun
    | (.A0, t) => (.C, t + 1)
    | (_, t) => (.C, t)
  | .fX i => parent16X i
  | .fY i => parent16Y i
  | .fZ i => parent16Z i

/-- Definitional expansion of `parent16`. -/
lemma parent16_def (f : F16) (u : V16) :
    parent16 f u = match f, u with
      | .fB, (.C, t) => (.B, t + 2)
      | .fB, (_, t) => (.B, t)
      | .fC, (.A0, t) => (.C, t + 1)
      | .fC, (_, t) => (.C, t)
      | .fX i, (.A0, t) =>
        let d := t - i
        if d = 3 then (.A0, i) else if d = 2 then (.B, i) else (.C, i)
      | .fX i, (.B, t) =>
        let d := t - i
        if d = 2 ∨ d = 3 then (.B, i) else (.C, i)
      | .fX i, (.C, t) =>
        let d := t - i
        if d = 1 then (.B, i) else (.C, i)
      | .fX i, (.A1, t) =>
        let d := t - i
        if d = 1 then (.B, i) else if d = 3 then (.C, i) else (.A1, i)
      | .fY i, (b, t) =>
        let y₀ : ZMod 4 := if i = 0 then 0 else 2
        match b with
        | .A0 => (.A0, y₀ + if t = 0 ∨ t = 2 then 0 else 1)
        | .B => (.A0, y₀ + if t = 1 ∨ t = 3 then 0 else 1)
        | .C => (.A0, y₀ + if t = 0 ∨ t = 2 then 0 else 1)
        | .A1 => (.A0, y₀ + if t = 0 ∨ t = 1 then 0 else 1)
      | .fZ i, (b, t) =>
        let z₀ : ZMod 4 := if i = 0 then 0 else 1
        let d := t - z₀
        match b with
        | .A0 => if t = 1 ∨ t = 3 then (.A1, z₀) else (.A1, z₀ + 2)
        | .B => if d = 1 ∨ d = 2 then (.A1, z₀) else (.A1, z₀ + 2)
        | .C => if d = 2 ∨ d = 3 then (.A1, z₀) else (.A1, z₀ + 2)
        | .A1 => (.A1, t - 1) := by
  rcases u with ⟨b, t⟩
  cases f <;> cases b <;> rfl

/-- Evaluation of `parent16` on `.fB`. -/
@[simp, grind =]
lemma parent16_fB (b : Block16) (t : ZMod 4) :
    parent16 .fB (b, t) = if b = .C then (.B, t + 2) else (.B, t) := by
  cases b <;> rfl

/-- Evaluation of `parent16` on `.fC`. -/
@[simp, grind =]
lemma parent16_fC (b : Block16) (t : ZMod 4) :
    parent16 .fC (b, t) = if b = .A0 then (.C, t + 1) else (.C, t) := by
  cases b <;> rfl

/-- Evaluation of `parent16` on `.fX i`. -/
@[simp, grind =]
lemma parent16_fX (i : ZMod 4) (b : Block16) (t : ZMod 4) :
    parent16 (.fX i) (b, t) =
      let d := t - i
      match b with
      | .A0 => if d = 3 then (.A0, i) else if d = 2 then (.B, i) else (.C, i)
      | .B => if d = 2 ∨ d = 3 then (.B, i) else (.C, i)
      | .C => if d = 1 then (.B, i) else (.C, i)
      | .A1 => if d = 1 then (.B, i) else if d = 3 then (.C, i) else (.A1, i) := by
  cases b <;> rfl

/-- Evaluation of `parent16` on `.fY i`. -/
@[simp, grind =]
lemma parent16_fY (i : Fin 2) (b : Block16) (t : ZMod 4) :
    parent16 (.fY i) (b, t) =
      let y₀ : ZMod 4 := if i = 0 then 0 else 2
      match b with
      | .A0 => (.A0, y₀ + if t = 0 ∨ t = 2 then 0 else 1)
      | .B => (.A0, y₀ + if t = 1 ∨ t = 3 then 0 else 1)
      | .C => (.A0, y₀ + if t = 0 ∨ t = 2 then 0 else 1)
      | .A1 => (.A0, y₀ + if t = 0 ∨ t = 1 then 0 else 1) := by
  cases b <;> rfl

/-- Evaluation of `parent16` on `.fZ i`. -/
@[simp, grind =]
lemma parent16_fZ (i : Fin 2) (b : Block16) (t : ZMod 4) :
    parent16 (.fZ i) (b, t) =
      let z₀ : ZMod 4 := if i = 0 then 0 else 1
      let d := t - z₀
      match b with
      | .A0 => if t = 1 ∨ t = 3 then (.A1, z₀) else (.A1, z₀ + 2)
      | .B => if d = 1 ∨ d = 2 then (.A1, z₀) else (.A1, z₀ + 2)
      | .C => if d = 2 ∨ d = 3 then (.A1, z₀) else (.A1, z₀ + 2)
      | .A1 => (.A1, t - 1) := by
  cases b <;> rfl

/-- The `f`-th `4`-star-forest on `V16` in the `n = 16` construction. -/
def forest16 (f : F16) : SimpleGraph V16 :=
  SimpleGraph.starForestOfMap (centers16 f) (parent16 f)

/-- Definitional expansion of `forest16`. -/
lemma forest16_def (f : F16) :
    forest16 f = SimpleGraph.starForestOfMap (centers16 f) (parent16 f) := by rfl

/-- Adjacency characterization of `forest16`. -/
@[simp, grind =]
lemma forest16_adj (f : F16) (u v : V16) :
    (forest16 f).Adj u v ↔
      u ≠ v ∧ ((u ∈ centers16 f ∧ v ∉ centers16 f ∧ parent16 f v = u) ∨
        (v ∈ centers16 f ∧ u ∉ centers16 f ∧ parent16 f u = v)) := by
  rw [forest16_def, SimpleGraph.starForestOfMap_adj]

/-- Each `forest16 f` is a `4`-star-forest. -/
theorem isKStarForest_forest16 (f : F16) : (forest16 f).IsKStarForest 4 :=
  SimpleGraph.isKStarForest_starForestOfMap_of_le (centers16 f) (parent16 f)
    (card_centers16_le f)

private def witness16 (b₁ b₂ : Block16) (t₁ t₂ : ZMod 4) : F16 :=
  let d := t₂ - t₁
  let y1 : F16 := .fY (if t₁ = 0 ∨ t₁ = 1 then 0 else 1)
  let z1 : F16 := .fZ (if t₁ = 0 ∨ t₁ = 2 then 0 else 1)
  let z2 : F16 := .fZ (if t₂ = 0 ∨ t₂ = 2 then 0 else 1)
  match b₁, b₂ with
  | .A0, .A0 => if d = 1 then .fX t₂ else if d = 3 then .fX t₁ else y1
  | .A0, .B => if d = 0 then .fB else if d = 2 then .fX t₂ else y1
  | .A0, .C => if d = 1 then .fC else if d = 3 then .fX t₂ else y1
  | .A0, .A1 => if (t₁.val % 2 == t₂.val / 2) then y1 else z2
  | .B, .B => if d = 1 then .fX t₂ else .fX t₁
  | .B, .C => if d = 0 then .fC else if d = 1 then .fX t₁ else if d = 2 then .fB else .fX t₂
  | .B, .A1 => if d = 0 then .fB else if d = 1 then .fX t₁ else z2
  | .C, .C => if d = 1 then .fX t₂ else .fX t₁
  | .C, .A1 => if d = 0 then .fC else if d = 3 then .fX t₁ else z2
  | .A1, .A1 => if d = 1 then z1 else if d = 3 then z2 else .fX t₁
  | _, _ => .fB

private lemma adj_forest16_of_mem_or {f : F16} {u v : V16}
    (h : (u ∈ centers16 f ∧ v ∉ centers16 f ∧ parent16 f v = u) ∨
      (v ∈ centers16 f ∧ u ∉ centers16 f ∧ parent16 f u = v)) :
    (forest16 f).Adj u v := by
  rcases h with ⟨hu, hv, hπ⟩ | ⟨hv, hu, hπ⟩
  · exact SimpleGraph.starForestOfMap_adj_of_mem hu hv hπ
  · exact (SimpleGraph.starForestOfMap_adj_of_mem hv hu hπ).symm

private lemma cover16_of_le (b₁ b₂ : Block16) (t₁ t₂ : ZMod 4)
    (hle : b₁ = .A0 ∨ (b₁ = .B ∧ b₂ ≠ .A0) ∨ (b₁ = .C ∧ (b₂ = .C ∨ b₂ = .A1)) ∨
      (b₁ = .A1 ∧ b₂ = .A1))
    (hne : (b₁, t₁) ≠ (b₂, t₂)) :
    ∃ f : F16, (forest16 f).Adj (b₁, t₁) (b₂, t₂) := by
  refine ⟨witness16 b₁ b₂ t₁ t₂, adj_forest16_of_mem_or ?_⟩
  rcases hle with rfl | ⟨rfl, hb₂⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · cases b₂ <;>
      · rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
          rcases z4_cases t₂ with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hne | decide
  · cases b₂
    · exact absurd rfl hb₂
    · rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
        rcases z4_cases t₂ with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
        rcases z4_cases t₂ with rfl | rfl | rfl | rfl <;> decide
    · rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
        rcases z4_cases t₂ with rfl | rfl | rfl | rfl <;> decide
  · rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
      rcases z4_cases t₂ with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
      rcases z4_cases t₂ with rfl | rfl | rfl | rfl <;> decide
  · rcases z4_cases t₁ with rfl | rfl | rfl | rfl <;>
      rcases z4_cases t₂ with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide

/-- The 10 star forests `forest16 f` cover all edges of the complete graph on `V16`. -/
theorem iSup_forest16_eq_top : ⨆ f : F16, forest16 f = ⊤ := by
  ext ⟨b₁, t₁⟩ ⟨b₂, t₂⟩
  rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
  refine ⟨fun ⟨f, hf⟩ ↦ (forest16 f).ne_of_adj hf, fun hne ↦ ?_⟩
  rcases b₁ with _ | _ | _ | _ <;> rcases b₂ with _ | _ | _ | _
  · exact cover16_of_le .A0 .A0 t₁ t₂ (Or.inl rfl) hne
  · exact cover16_of_le .A0 .B t₁ t₂ (Or.inl rfl) hne
  · exact cover16_of_le .A0 .C t₁ t₂ (Or.inl rfl) hne
  · exact cover16_of_le .A0 .A1 t₁ t₂ (Or.inl rfl) hne
  · obtain ⟨f, hf⟩ := cover16_of_le .A0 .B t₂ t₁ (Or.inl rfl) (Ne.symm hne)
    exact ⟨f, hf.symm⟩
  · exact cover16_of_le .B .B t₁ t₂ (Or.inr (Or.inl ⟨rfl, by decide⟩)) hne
  · exact cover16_of_le .B .C t₁ t₂ (Or.inr (Or.inl ⟨rfl, by decide⟩)) hne
  · exact cover16_of_le .B .A1 t₁ t₂ (Or.inr (Or.inl ⟨rfl, by decide⟩)) hne
  · obtain ⟨f, hf⟩ := cover16_of_le .A0 .C t₂ t₁ (Or.inl rfl) (Ne.symm hne)
    exact ⟨f, hf.symm⟩
  · obtain ⟨f, hf⟩ := cover16_of_le .B .C t₂ t₁ (Or.inr (Or.inl ⟨rfl, by decide⟩)) (Ne.symm hne)
    exact ⟨f, hf.symm⟩
  · exact cover16_of_le .C .C t₁ t₂ (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))) hne
  · exact cover16_of_le .C .A1 t₁ t₂ (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))) hne
  · obtain ⟨f, hf⟩ := cover16_of_le .A0 .A1 t₂ t₁ (Or.inl rfl) (Ne.symm hne)
    exact ⟨f, hf.symm⟩
  · obtain ⟨f, hf⟩ := cover16_of_le .B .A1 t₂ t₁ (Or.inr (Or.inl ⟨rfl, by decide⟩)) (Ne.symm hne)
    exact ⟨f, hf.symm⟩
  · obtain ⟨f, hf⟩ := cover16_of_le .C .A1 t₂ t₁
      (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))) (Ne.symm hne)
    exact ⟨f, hf.symm⟩
  · exact cover16_of_le .A1 .A1 t₁ t₂ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hne

/-- Upper bound `F_4(16) ≤ 10` via the 10 explicit 4-star-forests on `V16`. -/
theorem completeKStarForestNumber_four_16_le :
    SimpleGraph.completeKStarForestNumber 4 16 ≤ 10 := by
  let iso : (⊤ : SimpleGraph V16) ≃g (⊤ : SimpleGraph (Fin 16)) :=
    { toEquiv := v16Equiv
      map_rel_iff' := fun {u v} ↦ by simp [SimpleGraph.top_adj] }
  rw [SimpleGraph.completeKStarForestNumber_def, ← iso.kStarForestNumber_eq (by decide)]
  refine SimpleGraph.kStarForestNumber_le_of_cover (by decide)
    (fun j : Fin 10 ↦ forest16 (f16Equiv.symm j))
    (fun j ↦ isKStarForest_forest16 (f16Equiv.symm j)) (fun _ ↦ le_top) ?_
  ext u v
  rw [SimpleGraph.iSup_adj]
  constructor
  · rintro ⟨j, hj⟩
    exact (forest16 _).ne_of_adj hj
  · intro huv
    have huv' : (⨆ f : F16, forest16 f).Adj u v := iSup_forest16_eq_top ▸ huv
    rw [SimpleGraph.iSup_adj] at huv'
    obtain ⟨f, hf⟩ := huv'
    exact ⟨f16Equiv f, by simpa using hf⟩

end Papers.arxiv_2509_18567
