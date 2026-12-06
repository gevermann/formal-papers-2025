module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2501_07646.MiddleLink

/-!
# Witnesses for Table 1 (Girth Pair `(3, 3)`)

Explicit full even-or-odd product structures and orientations satisfying conditions
$\mathsf{T}_1$--$\mathsf{T}_3$ with girth pair `(3, 3)` for all remaining base sizes
`(4, 5)`, `(4, 6)`, `(4, 7)`, `(4, 8)`, `(4, 9)`, `(5, 5)`, `(5, 6)`, `(5, 7)`, and `(6, 6)` in
Table 1 of Section 5.2 (`main.tex:1770--1849`) of Manisha Garg and Igor Mineyev, *"On zero-divisors
and units in group rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean
axioms. Together with `exampleTaiko4x4` and `ProductSubstructure.transpose`, these witness all 17
green `(3, 3)` pairs reported in Table 1.

## Main declarations

- **Base Table 1 witnesses (`(4, 5)` through `(6, 6)`)**:
  `table33_witness_4x5`, `table33_witness_4x6`, `table33_witness_4x7`,
  `table33_witness_4x8`, `table33_witness_4x9`, `table33_witness_5x5`,
  `table33_witness_5x6`, `table33_witness_5x7`, `table33_witness_6x6` (in
  `Papers.arxiv_2501_07646`).

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 5.2 (Table 1, lines 1770--1849): explicit witnesses for the green `(3, 3)` entries
    `(4, 5)`, `(4, 6)`, `(4, 7)`, `(4, 8)`, `(4, 9)`, `(5, 5)`, `(5, 6)`, `(5, 7)`, and `(6, 6)`.

## Source discrepancies

- `main.tex:1770--1849` only writes out the `(4, 4)` construction explicitly (`Example 10` at
  `main.tex:336--357`) and reports the remaining 16 green pairs of Table 1 via computer search;
  this module supplies verified explicit witnesses for all base sizes (with the 7 remaining pairs
  obtained by transpose symmetry in `ComputationalResults.lean`).
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

section Table1WitnessBuilder

private def lookupCol (cs : List ((ℕ × ℕ) × ℕ)) (x y : ℕ) : ℕ :=
  let p := if x ≤ y then (x, y) else (y, x)
  ((cs.find? fun q ↦ q.1 == p).map Prod.snd).getD 0

private lemma lookupCol_symm (cs : List ((ℕ × ℕ) × ℕ)) (x y : ℕ) :
    lookupCol cs x y = lookupCol cs y x := by
  dsimp only [lookupCol]
  by_cases hxy : x ≤ y
  · by_cases hyx : y ≤ x
    · have h : x = y := le_antisymm hxy hyx
      subst h; rfl
    · simp [hxy, hyx]
  · have hyx : y ≤ x := Nat.le_of_not_ge hxy
    simp [hxy, hyx]

private def flatPoints {m n : ℕ} (twoCells : List ((Fin m × Fin n) × (Fin m × Fin n)))
    (oneCell : Option (Fin m × Fin n)) : List (Fin m × Fin n) :=
  (twoCells.flatMap fun p ↦ [p.1, p.2]) ++ oneCell.toList

private def cellList {m n : ℕ} (twoCells : List ((Fin m × Fin n) × (Fin m × Fin n)))
    (oneCell : Option (Fin m × Fin n)) : List (Finset (Fin m × Fin n)) :=
  (twoCells.map fun p ↦ ({p.1, p.2} : Finset (Fin m × Fin n))) ++
    (oneCell.toList.map fun x ↦ ({x} : Finset (Fin m × Fin n)))

private def rawArcTag {m n : ℕ} (dirA : List (Fin m × Fin m)) (dirB : List (Fin n × Fin n))
    (colA colB : List ((ℕ × ℕ) × ℕ)) : (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Option (ℕ × Bool)
  | .inl a, .inl a' =>
    if (a, a') ∈ dirA then some (lookupCol colA a.1 a'.1, true)
    else if (a', a) ∈ dirA then some (lookupCol colA a'.1 a.1, false) else none
  | .inr b, .inr b' =>
    if (b, b') ∈ dirB then some (lookupCol colB b.1 b'.1, true)
    else if (b', b) ∈ dirB then some (lookupCol colB b'.1 b.1, false) else none
  | _, _ => none

private def tagsOfVert {m n : ℕ} (dirA : List (Fin m × Fin m)) (dirB : List (Fin n × Fin n))
    (colA colB : List ((ℕ × ℕ) × ℕ)) : (Fin m ⊕ Fin n) → List (ℕ × Bool)
  | .inl a => (List.finRange m).filterMap fun a' ↦
      rawArcTag dirA dirB colA colB (.inl a) (.inl a')
  | .inr b => (List.finRange n).filterMap fun b' ↦
      rawArcTag dirA dirB colA colB (.inr b) (.inr b')

private def checkTable33Data (m n : ℕ)
    (twoCells : List ((Fin m × Fin n) × (Fin m × Fin n)))
    (oneCell : Option (Fin m × Fin n))
    (dirA : List (Fin m × Fin m)) (dirB : List (Fin n × Fin n))
    (colA colB : List ((ℕ × ℕ) × ℕ)) : Bool :=
  let flat := flatPoints twoCells oneCell
  let allPts := (List.finRange m).flatMap fun a ↦ (List.finRange n).map fun b ↦ (a, b)
  let allA := (List.finRange m).flatMap fun a₁ ↦ (List.finRange m).map fun a₂ ↦ (a₁, a₂)
  let allB := (List.finRange n).flatMap fun b₁ ↦ (List.finRange n).map fun b₂ ↦ (b₁, b₂)
  let allV : List (Fin m ⊕ Fin n) :=
    (List.finRange m).map Sum.inl ++ (List.finRange n).map Sum.inr
  allPts.all (fun x ↦ flat.count x == 1) &&
  twoCells.all (fun p ↦ p.1.1 != p.2.1 && p.1.2 != p.2.2) &&
  allA.all (fun p ↦
    !(decide (p ∈ dirA) && decide ((p.2, p.1) ∈ dirA)) &&
    ((decide (p ∈ dirA) || decide ((p.2, p.1) ∈ dirA)) ==
      twoCells.any fun c ↦
        (c.1.1 == p.1 && c.2.1 == p.2) || (c.1.1 == p.2 && c.2.1 == p.1))) &&
  allB.all (fun p ↦
    !(decide (p ∈ dirB) && decide ((p.2, p.1) ∈ dirB)) &&
    ((decide (p ∈ dirB) || decide ((p.2, p.1) ∈ dirB)) ==
      twoCells.any fun c ↦
        (c.1.2 == p.1 && c.2.2 == p.2) || (c.1.2 == p.2 && c.2.2 == p.1))) &&
  twoCells.all (fun c ↦
    (decide ((c.1.1, c.2.1) ∈ dirA) && decide ((c.1.2, c.2.2) ∈ dirB)) ||
    (decide ((c.2.1, c.1.1) ∈ dirA) && decide ((c.2.2, c.1.2) ∈ dirB))) &&
  twoCells.all (fun c ↦
    lookupCol colA c.1.1.1 c.2.1.1 == lookupCol colB c.1.2.1 c.2.2.1) &&
  allV.all (fun v ↦ (tagsOfVert dirA dirB colA colB v).Nodup) &&
  allV.all (fun v₁ ↦ allV.all fun v₂ ↦
    v₁ == v₂ ||
    ((tagsOfVert dirA dirB colA colB v₁).countP
      (fun t ↦ (tagsOfVert dirA dirB colA colB v₂).elem t) < 2))

private lemma nodup_of_count_eq_one {α : Type*} [DecidableEq α] {l : List α}
    (hc : ∀ x : α, l.count x = 1) : l.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro a
  rw [hc a]

private lemma flat_count_eq_one_imp {m n : ℕ}
    {twoCells : List ((Fin m × Fin n) × (Fin m × Fin n))}
    {oneCell : Option (Fin m × Fin n)}
    (hflat : ∀ x : Fin m × Fin n, (flatPoints twoCells oneCell).count x = 1) :
    (flatPoints twoCells oneCell).Nodup :=
  nodup_of_count_eq_one hflat

private lemma pairwise_disjoint_forall {α : Type} {l : List (Finset α)}
    (h : l.Pairwise Disjoint) {C₁ C₂ : Finset α} (h₁ : C₁ ∈ l) (h₂ : C₂ ∈ l)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  induction h with
  | nil => cases h₁
  | @cons a t ha _ ih =>
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
    · exact absurd rfl hne
    · exact ha C₂ h₂
    · exact (ha C₁ h₁).symm
    · exact ih h₁ h₂

private lemma pairwise_disjoint_cellList {m n : ℕ}
    {twoCells : List ((Fin m × Fin n) × (Fin m × Fin n))}
    {oneCell : Option (Fin m × Fin n)}
    (hflat : (flatPoints twoCells oneCell).Nodup) :
    (cellList twoCells oneCell).Pairwise Disjoint := by
  have htwo_pw : ∀ (ts : List ((Fin m × Fin n) × (Fin m × Fin n))),
      (ts.flatMap fun p ↦ [p.1, p.2]).Nodup →
      (ts.map fun p ↦ ({p.1, p.2} : Finset (Fin m × Fin n))).Pairwise Disjoint := by
    intro ts hnd
    induction ts with
    | nil => simp
    | cons p ts ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      rcases hnd with ⟨hp1, hp2, hts⟩
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun C hC ↦ ?_, ih hts⟩
      rcases List.mem_map.mp hC with ⟨q, hq, rfl⟩
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hx_in : x ∈ (ts.flatMap fun r ↦ [r.1, r.2]) := by
        rw [List.mem_flatMap]
        refine ⟨q, hq, ?_⟩
        simpa using Finset.mem_insert.mp hx₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁
      rcases hx₁ with rfl | rfl
      · exact hp1 (List.mem_cons_of_mem _ hx_in)
      · exact hp2 hx_in
  rw [cellList, List.pairwise_append]
  have hnd_app := List.nodup_append.mp hflat
  refine ⟨htwo_pw twoCells hnd_app.1, ?_, ?_⟩
  · cases oneCell with
    | none => simp
    | some x => simp
  · intro C hC D hD
    rcases List.mem_map.mp hC with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hD with ⟨x, hx, rfl⟩
    rw [Finset.disjoint_right]
    intro y hy hyC
    rw [Finset.mem_singleton] at hy
    subst hy
    have hy1 : y ∈ twoCells.flatMap fun q ↦ [q.1, q.2] := by
      rw [List.mem_flatMap]
      refine ⟨p, hp, ?_⟩
      simpa using Finset.mem_insert.mp hyC
    exact hnd_app.2.2 y hy1 y hx rfl

private lemma isOrientationOf_of_pairs {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hanti : ∀ x y : V, ¬ (D.Adj x y ∧ D.Adj y x))
    (hsup : ∀ x y : V, D.Adj x y ∨ D.Adj y x ↔ G.Adj x y) :
    D.IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  exact ⟨by ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
      iff_false]; exact hanti x y,
    by ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
       exact hsup x y⟩

private lemma nodup_filterMap_inj {α β : Type*} {l : List α} {f : α → Option β}
    (hnd : (l.filterMap f).Nodup) {a₁ a₂ : α} (ha₁ : a₁ ∈ l) (ha₂ : a₂ ∈ l)
    {b : β} (hb₁ : f a₁ = some b) (hb₂ : f a₂ = some b) : a₁ = a₂ := by
  induction l with
  | nil => cases ha₁
  | cons a l ih =>
    simp only [List.mem_cons] at ha₁ ha₂
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa] at hnd
      rcases ha₁ with rfl | ha₁
      · rw [hfa] at hb₁; cases hb₁
      rcases ha₂ with rfl | ha₂
      · rw [hfa] at hb₂; cases hb₂
      exact ih hnd ha₁ ha₂
    | some b₀ =>
      simp only [List.filterMap_cons, hfa, List.nodup_cons] at hnd
      rcases ha₁ with rfl | ha₁ <;> rcases ha₂ with rfl | ha₂
      · rfl
      · rw [hfa] at hb₁; cases hb₁
        exact absurd (List.mem_filterMap.mpr ⟨a₂, ha₂, hb₂⟩) hnd.1
      · rw [hfa] at hb₂; cases hb₂
        exact absurd (List.mem_filterMap.mpr ⟨a₁, ha₁, hb₁⟩) hnd.1
      · exact ih hnd.2 ha₁ ha₂

private lemma two_distinct_elem_countP_ge_two {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    {x₁ x₂ : α} (hne : x₁ ≠ x₂) (hx₁ : x₁ ∈ l₁) (hx₂ : x₂ ∈ l₁)
    (hy₁ : x₁ ∈ l₂) (hy₂ : x₂ ∈ l₂) :
    2 ≤ l₁.countP (fun t ↦ l₂.elem t) := by
  induction l₁ with
  | nil => cases hx₁
  | cons a l₁ ih =>
    simp only [List.mem_cons] at hx₁ hx₂
    simp only [List.countP_cons]
    rcases hx₁ with rfl | hx₁ <;> rcases hx₂ with rfl | hx₂
    · exact absurd rfl hne
    · have hel : l₂.elem x₁ = true := List.elem_eq_true_of_mem hy₁
      have hpos : 1 ≤ l₁.countP (fun t ↦ l₂.elem t) :=
        Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨x₂, hx₂, List.elem_eq_true_of_mem hy₂⟩)
      simp only [hel, ↓reduceIte]; omega
    · have hel : l₂.elem x₂ = true := List.elem_eq_true_of_mem hy₂
      have hpos : 1 ≤ l₁.countP (fun t ↦ l₂.elem t) :=
        Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨x₁, hx₁, List.elem_eq_true_of_mem hy₁⟩)
      simp only [hel, ↓reduceIte]; omega
    · have ih' := ih hx₁ hx₂
      split_ifs <;> omega

private theorem exists_table33_of_check {m n : ℕ}
    (twoCells : List ((Fin m × Fin n) × (Fin m × Fin n)))
    (oneCell : Option (Fin m × Fin n))
    (dirA : List (Fin m × Fin m)) (dirB : List (Fin n × Fin n))
    (colA colB : List ((ℕ × ℕ) × ℕ))
    (hchk : checkTable33Data m n twoCells oneCell dirA dirB colA colB = true) :
    ∃ P : ProductSubstructure (Fin m) (Fin n),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 := by
  classical
  simp only [checkTable33Data, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨h_flat, h_disj⟩, h_oriA⟩, h_oriB⟩, h_compat⟩, h_col⟩, h_noFold⟩,
    h_noPat⟩
  have hflat_cnt : ∀ x : Fin m × Fin n, (flatPoints twoCells oneCell).count x = 1 := by
    intro ⟨a, b⟩
    have hmem : (a, b) ∈ (List.finRange m).flatMap fun a ↦
        (List.finRange n).map fun b ↦ (a, b) :=
      List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
    exact beq_iff_eq.mp (h_flat (a, b) hmem)
  have hflat_nd : (flatPoints twoCells oneCell).Nodup := flat_count_eq_one_imp hflat_cnt
  have hpw_list : (cellList twoCells oneCell).Pairwise Disjoint :=
    pairwise_disjoint_cellList hflat_nd
  have hne_pair : ∀ p ∈ twoCells, p.1 ≠ p.2 := by
    intro p hp heq
    have hd := h_disj p hp
    simp only [bne_iff_ne, ne_eq] at hd
    exact hd.1 (congrArg Prod.fst heq)
  let P : ProductSubstructure (Fin m) (Fin n) :=
    { cells := (cellList twoCells oneCell).toFinset
      pairwiseDisjoint C₁ hC₁ C₂ hC₂ hne := by
        rw [Finset.mem_coe, List.mem_toFinset] at hC₁ hC₂
        exact pairwise_disjoint_forall hpw_list hC₁ hC₂ hne
      nonempty_of_mem C hC := by
        rw [List.mem_toFinset, cellList, List.mem_append] at hC
        rcases hC with hC | hC
        · rcases List.mem_map.mp hC with ⟨p, _, rfl⟩
          exact ⟨p.1, Finset.mem_insert_self _ _⟩
        · rcases List.mem_map.mp hC with ⟨x, _, rfl⟩
          exact ⟨x, Finset.mem_singleton_self _⟩
      disjointVertex C hC := by
        rw [List.mem_toFinset, cellList, List.mem_append] at hC
        rcases hC with hC | hC
        · rcases List.mem_map.mp hC with ⟨p, hp, rfl⟩
          have hd := h_disj p hp
          simp only [bne_iff_ne, ne_eq] at hd
          exact isDisjointVertexCell_pair hd.1 hd.2
        · rcases List.mem_map.mp hC with ⟨x, _, rfl⟩
          exact isDisjointVertexCell_singleton x }
  have hmem_cells_iff : ∀ C, C ∈ P.cells ↔
      (∃ p ∈ twoCells, ({p.1, p.2} : Finset _) = C) ∨
        (∃ x ∈ oneCell.toList, ({x} : Finset _) = C) := by
    intro C
    simp [P, cellList]
  have hfull : P.IsFullPartition := by
    rw [ProductSubstructure.isFullPartition_iff]
    intro x
    have hcnt := hflat_cnt x
    have hx_in : x ∈ flatPoints twoCells oneCell := List.count_pos_iff.mp (by omega)
    rw [flatPoints, List.mem_append] at hx_in
    rcases hx_in with hx_in | hx_in
    · rcases List.mem_flatMap.mp hx_in with ⟨p, hp, hxp⟩
      refine ⟨{p.1, p.2}, (hmem_cells_iff _).mpr (.inl ⟨p, hp, rfl⟩), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
      simpa using hxp
    · exact ⟨{x}, (hmem_cells_iff _).mpr (.inr ⟨x, hx_in, rfl⟩), Finset.mem_singleton_self x⟩
  have heo : P.IsEvenOrOdd := by
    rw [ProductSubstructure.isEvenOrOdd_iff]
    cases hone : oneCell with
    | none =>
      refine .inl (P.isEven_iff.mpr fun C hC ↦ ?_)
      rcases (hmem_cells_iff C).mp hC with ⟨p, hp, rfl⟩ | ⟨x, hx, _⟩
      · exact Finset.card_pair (hne_pair p hp)
      · simp [hone] at hx
    | some x₀ =>
      refine .inr ⟨⟨{x₀}, ⟨(hmem_cells_iff _).mpr (.inr ⟨x₀, by simp [hone], rfl⟩),
        Finset.card_singleton x₀⟩, fun C ⟨hC, hc1⟩ ↦ ?_⟩, fun C hC ↦ ?_⟩
      · rcases (hmem_cells_iff C).mp hC with ⟨p, hp, rfl⟩ | ⟨x, hx, rfl⟩
        · have h2 := Finset.card_pair (hne_pair p hp); omega
        · simp only [hone, Option.toList_some, List.mem_singleton] at hx
          subst hx; rfl
      · rcases (hmem_cells_iff C).mp hC with ⟨p, hp, rfl⟩ | ⟨x, hx, rfl⟩
        · exact .inr (Finset.card_pair (hne_pair p hp))
        · exact .inl (Finset.card_singleton x)
  have hadjA_iff : ∀ a₁ a₂ : Fin m, P.undirHorizGraphA.Adj a₁ a₂ ↔
      twoCells.any (fun c ↦
        (c.1.1 == a₁ && c.2.1 == a₂) || (c.1.1 == a₂ && c.2.1 == a₁)) = true := by
    intro a₁ a₂
    rw [ProductSubstructure.undirHorizGraphA_adj]
    constructor
    · rintro ⟨b₁, b₂, C, hC, hc2, h1, h2, hne⟩
      rcases (hmem_cells_iff C).mp hC with ⟨p, hp, rfl⟩ | ⟨x, _, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        refine List.any_eq_true.mpr ⟨p, hp, ?_⟩
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · have ha1 : p.1.1 = a₁ := (congrArg Prod.fst h1).symm
          have ha2 : p.2.1 = a₂ := (congrArg Prod.fst h2).symm
          simp [ha1, ha2]
        · have ha1 : p.2.1 = a₁ := (congrArg Prod.fst h1).symm
          have ha2 : p.1.1 = a₂ := (congrArg Prod.fst h2).symm
          simp [ha1, ha2]
        · exact absurd (h1.trans h2.symm) hne
      · simp at hc2
    · intro h
      rcases List.any_eq_true.mp h with ⟨p, hp, hmatch⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨p.1.2, p.2.2, {p.1, p.2}, (hmem_cells_iff _).mpr (.inl ⟨p, hp, rfl⟩),
          Finset.card_pair (hne_pair p hp), Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne_pair p hp⟩
      · exact ⟨p.2.2, p.1.2, {p.1, p.2}, (hmem_cells_iff _).mpr (.inl ⟨p, hp, rfl⟩),
          Finset.card_pair (hne_pair p hp), Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.mem_insert_self _ _, (hne_pair p hp).symm⟩
  have hadjB_iff : ∀ b₁ b₂ : Fin n, P.undirHorizGraphB.Adj b₁ b₂ ↔
      twoCells.any (fun c ↦
        (c.1.2 == b₁ && c.2.2 == b₂) || (c.1.2 == b₂ && c.2.2 == b₁)) = true := by
    intro b₁ b₂
    rw [ProductSubstructure.undirHorizGraphB_adj]
    constructor
    · rintro ⟨a₁, a₂, C, hC, hc2, h1, h2, hne⟩
      rcases (hmem_cells_iff C).mp hC with ⟨p, hp, rfl⟩ | ⟨x, _, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        refine List.any_eq_true.mpr ⟨p, hp, ?_⟩
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · have hb1 : p.1.2 = b₁ := (congrArg Prod.snd h1).symm
          have hb2 : p.2.2 = b₂ := (congrArg Prod.snd h2).symm
          simp [hb1, hb2]
        · have hb1 : p.2.2 = b₁ := (congrArg Prod.snd h1).symm
          have hb2 : p.1.2 = b₂ := (congrArg Prod.snd h2).symm
          simp [hb1, hb2]
        · exact absurd (h1.trans h2.symm) hne
      · simp at hc2
    · intro h
      rcases List.any_eq_true.mp h with ⟨p, hp, hmatch⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨p.1.1, p.2.1, {p.1, p.2}, (hmem_cells_iff _).mpr (.inl ⟨p, hp, rfl⟩),
          Finset.card_pair (hne_pair p hp), Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne_pair p hp⟩
      · exact ⟨p.2.1, p.1.1, {p.1, p.2}, (hmem_cells_iff _).mpr (.inl ⟨p, hp, rfl⟩),
          Finset.card_pair (hne_pair p hp), Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          Finset.mem_insert_self _ _, (hne_pair p hp).symm⟩
  let O : P.Orientation :=
    { horizA := ⟨fun a₁ a₂ ↦ (a₁, a₂) ∈ dirA⟩
      horizB := ⟨fun b₁ b₂ ↦ (b₁, b₂) ∈ dirB⟩
      isOrientationA := isOrientationOf_of_pairs
        (fun a₁ a₂ ⟨h₁, h₂⟩ ↦ by
          have hm : (a₁, a₂) ∈ (List.finRange m).flatMap fun a ↦
              (List.finRange m).map fun b ↦ (a, b) :=
            List.mem_flatMap.mpr
              ⟨a₁, List.mem_finRange _, List.mem_map.mpr ⟨a₂, List.mem_finRange _, rfl⟩⟩
          have ho := h_oriA (a₁, a₂) hm
          simp only [Bool.not_eq_true',
            Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_false_iff_not] at ho
          rcases ho.1 with h | h <;> contradiction)
        (fun a₁ a₂ ↦ by
          have hm : (a₁, a₂) ∈ (List.finRange m).flatMap fun a ↦
              (List.finRange m).map fun b ↦ (a, b) :=
            List.mem_flatMap.mpr
              ⟨a₁, List.mem_finRange _, List.mem_map.mpr ⟨a₂, List.mem_finRange _, rfl⟩⟩
          have ho := h_oriA (a₁, a₂) hm
          simp only [beq_iff_eq] at ho
          rw [hadjA_iff, ← ho.2]
          simp)
      isOrientationB := isOrientationOf_of_pairs
        (fun b₁ b₂ ⟨h₁, h₂⟩ ↦ by
          have hm : (b₁, b₂) ∈ (List.finRange n).flatMap fun a ↦
              (List.finRange n).map fun b ↦ (a, b) :=
            List.mem_flatMap.mpr
              ⟨b₁, List.mem_finRange _, List.mem_map.mpr ⟨b₂, List.mem_finRange _, rfl⟩⟩
          have ho := h_oriB (b₁, b₂) hm
          simp only [Bool.not_eq_true',
            Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_false_iff_not] at ho
          rcases ho.1 with h | h <;> contradiction)
        (fun b₁ b₂ ↦ by
          have hm : (b₁, b₂) ∈ (List.finRange n).flatMap fun a ↦
              (List.finRange n).map fun b ↦ (a, b) :=
            List.mem_flatMap.mpr
              ⟨b₁, List.mem_finRange _, List.mem_map.mpr ⟨b₂, List.mem_finRange _, rfl⟩⟩
          have ho := h_oriB (b₁, b₂) hm
          simp only [beq_iff_eq] at ho
          rw [hadjB_iff, ← ho.2]
          simp)
      compat C hC hc a a' b b' h1 h2 hne := by
        rcases (hmem_cells_iff C).mp hC with ⟨p, hp, rfl⟩ | ⟨x, _, rfl⟩
        · have hc' := h_compat p hp
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc'
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · have ha1 : a = p.1.1 := congrArg Prod.fst h1
            have hb1 : b = p.1.2 := congrArg Prod.snd h1
            have ha2 : a' = p.2.1 := congrArg Prod.fst h2
            have hb2 : b' = p.2.2 := congrArg Prod.snd h2
            simpa [ha1, hb1, ha2, hb2] using hc'
          · have ha1 : a = p.2.1 := congrArg Prod.fst h1
            have hb1 : b = p.2.2 := congrArg Prod.snd h1
            have ha2 : a' = p.1.1 := congrArg Prod.fst h2
            have hb2 : b' = p.1.2 := congrArg Prod.snd h2
            simpa [ha1, hb1, ha2, hb2] using hc'.symm
          · exact absurd (h1.trans h2.symm) hne
        · simp at hc }
  let rawSymA (e : Sym2 (Fin m)) : ℕ :=
    Sym2.lift ⟨fun x y ↦ lookupCol colA x.1 y.1, fun _ _ ↦ lookupCol_symm _ _ _⟩ e
  let rawSymB (e : Sym2 (Fin n)) : ℕ :=
    Sym2.lift ⟨fun x y ↦ lookupCol colB x.1 y.1, fun _ _ ↦ lookupCol_symm _ _ _⟩ e
  let rawEdge : P.HorizEdge → ℕ
    | .inl e => rawSymA e.1
    | .inr e => rawSymB e.1
  have hraw_congr : ∀ {e₁ e₂ : P.HorizEdge},
      Relation.EqvGen P.CellLinked e₁ e₂ → rawEdge e₁ = rawEdge e₂ := by
    have hstep : ∀ {C : Finset (Fin m × Fin n)} (_ : C ∈ P.cells) (_ : C.card = 2)
        {a a' : Fin m} {b b' : Fin n},
        (a, b) ∈ C → (a', b') ∈ C → (a, b) ≠ (a', b') →
          rawSymA s(a, a') = rawSymB s(b, b') := by
      intro C hC hc a a' b b' h1 h2 hne
      rcases (hmem_cells_iff C).mp hC with ⟨p, hp, rfl⟩ | ⟨x, _, rfl⟩
      · have hcol := beq_iff_eq.mp (h_col p hp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · have ha1 : a = p.1.1 := congrArg Prod.fst h1
          have hb1 : b = p.1.2 := congrArg Prod.snd h1
          have ha2 : a' = p.2.1 := congrArg Prod.fst h2
          have hb2 : b' = p.2.2 := congrArg Prod.snd h2
          simpa [rawSymA, rawSymB, ha1, hb1, ha2, hb2] using hcol
        · have ha1 : a = p.2.1 := congrArg Prod.fst h1
          have hb1 : b = p.2.2 := congrArg Prod.snd h1
          have ha2 : a' = p.1.1 := congrArg Prod.fst h2
          have hb2 : b' = p.1.2 := congrArg Prod.snd h2
          simpa [rawSymA, rawSymB, ha1, hb1, ha2, hb2] using
            (lookupCol_symm colA _ _).trans (hcol.trans (lookupCol_symm colB _ _))
        · exact absurd (h1.trans h2.symm) hne
      · simp at hc
    intro e₁ e₂ h
    induction h with
    | rel _ _ hcl =>
      rw [ProductSubstructure.cellLinked_def] at hcl
      rcases hcl with ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩ |
          ⟨_, _, _, _, _, hC, hc, h1, h2, hne, rfl, rfl⟩
      exacts [hstep hC hc h1 h2 hne, (hstep hC hc h1 h2 hne).symm]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  let liftCol : P.Color → ℕ := Quotient.lift rawEdge fun _ _ ↦ hraw_congr
  let dirBool : MiddleDir → Bool | .inDir => false | .outDir => true
  have harc_imp : ∀ {v w : Fin m ⊕ Fin n} {mv : P.MiddleVert},
      O.HasIncidentArcTag v w mv →
        rawArcTag dirA dirB colA colB v w = some (liftCol mv.1, dirBool mv.2) := by
    intro v w mv ht
    rcases v with a | b <;> rcases w with a' | b' <;> rcases mv with ⟨c, d⟩
    · cases d with
      | inDir =>
        rcases ht with ⟨hadj, hdir, rfl⟩
        have hnot : ¬ (a, a') ∈ dirA := O.isOrientationA.isOriented.not_adj_symm hdir
        have hmem : (a', a) ∈ dirA := hdir
        simp only [rawArcTag, hnot, ↓reduceIte, hmem, dirBool, liftCol,
          ProductSubstructure.colorMap_def]
        erw [Quotient.lift_mk]
        simp only [rawEdge, rawSymA, Sym2.lift_mk]
      | outDir =>
        rcases ht with ⟨hadj, hdir, rfl⟩
        have hmem : (a, a') ∈ dirA := hdir
        simp only [rawArcTag, hmem, ↓reduceIte, dirBool, liftCol,
          ProductSubstructure.colorMap_def]
        erw [Quotient.lift_mk]
        simp only [rawEdge, rawSymA, Sym2.lift_mk]
    · exact ht.elim
    · exact ht.elim
    · cases d with
      | inDir =>
        rcases ht with ⟨hadj, hdir, rfl⟩
        have hnot : ¬ (b, b') ∈ dirB := O.isOrientationB.isOriented.not_adj_symm hdir
        have hmem : (b', b) ∈ dirB := hdir
        simp only [rawArcTag, hnot, ↓reduceIte, hmem, dirBool, liftCol,
          ProductSubstructure.colorMap_def]
        erw [Quotient.lift_mk]
        simp only [rawEdge, rawSymB, Sym2.lift_mk]
      | outDir =>
        rcases ht with ⟨hadj, hdir, rfl⟩
        have hmem : (b, b') ∈ dirB := hdir
        simp only [rawArcTag, hmem, ↓reduceIte, dirBool, liftCol,
          ProductSubstructure.colorMap_def]
        erw [Quotient.lift_mk]
        simp only [rawEdge, rawSymB, Sym2.lift_mk]
  have hnf : O.HasNoFold := by
    rw [ProductSubstructure.Orientation.hasNoFold_iff_arcTag_inj]
    intro v w₁ w₂ mv ht₁ ht₂
    have ha₁ := harc_imp ht₁
    have ha₂ := harc_imp ht₂
    rcases v with a | b
    · have hv : (Sum.inl a : Fin m ⊕ Fin n) ∈ (List.finRange m).map Sum.inl ++
          (List.finRange n).map Sum.inr :=
        List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩)
      have hnd := h_noFold (.inl a) hv
      rcases w₁ with a₁ | b₁ <;> rcases w₂ with a₂ | b₂
      · exact congrArg Sum.inl (nodup_filterMap_inj hnd
          (List.mem_finRange a₁) (List.mem_finRange a₂) ha₁ ha₂)
      · exact ht₂.elim
      · exact ht₁.elim
      · exact ht₁.elim
    · have hv : (Sum.inr b : Fin m ⊕ Fin n) ∈ (List.finRange m).map Sum.inl ++
          (List.finRange n).map Sum.inr :=
        List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_finRange _, rfl⟩)
      have hnd := h_noFold (.inr b) hv
      rcases w₁ with a₁ | b₁ <;> rcases w₂ with a₂ | b₂
      · exact ht₁.elim
      · exact ht₁.elim
      · exact ht₂.elim
      · exact congrArg Sum.inr (nodup_filterMap_inj hnd
          (List.mem_finRange b₁) (List.mem_finRange b₂) ha₁ ha₂)
  have hmem_tags : ∀ {v w : Fin m ⊕ Fin n} {mv : P.MiddleVert},
      O.HasIncidentArcTag v w mv →
        (liftCol mv.1, dirBool mv.2) ∈ tagsOfVert dirA dirB colA colB v := by
    intro v w mv ht
    have ha := harc_imp ht
    rcases v with a | b <;> rcases w with a' | b'
    · exact List.mem_filterMap.mpr ⟨a', List.mem_finRange _, ha⟩
    · exact ht.elim
    · exact ht.elim
    · exact List.mem_filterMap.mpr ⟨b', List.mem_finRange _, ha⟩
  have hnp : O.HasNoPattern := by
    rw [ProductSubstructure.Orientation.hasNoPattern_def]
    intro v₁ v₂ p ⟨w₁, w₂, hw, m₁, m₂, hp₁, ht₁, ht₂⟩ ⟨u₁, u₂, hu, n₁, n₂, hp₂, hs₁, hs₂⟩
    by_contra hne_v
    have htag₁ : (liftCol m₁.1, dirBool m₁.2) ∈ tagsOfVert dirA dirB colA colB v₁ :=
      hmem_tags ht₁
    have htag₂ : (liftCol m₂.1, dirBool m₂.2) ∈ tagsOfVert dirA dirB colA colB v₁ :=
      hmem_tags ht₂
    have htag_ne : (liftCol m₁.1, dirBool m₁.2) ≠ (liftCol m₂.1, dirBool m₂.2) := by
      intro heq
      have ha₁ := harc_imp ht₁
      have ha₂ := (harc_imp ht₂).trans (congrArg some heq.symm)
      rcases v₁ with a | b
      · have hv : (Sum.inl a : Fin m ⊕ Fin n) ∈ (List.finRange m).map Sum.inl ++
            (List.finRange n).map Sum.inr :=
          List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩)
        rcases w₁ with a₁ | b₁ <;> rcases w₂ with a₂ | b₂
        · exact hw (congrArg Sum.inl (nodup_filterMap_inj (h_noFold (.inl a) hv)
            (List.mem_finRange a₁) (List.mem_finRange a₂) ha₁ ha₂))
        · exact ht₂.elim
        · exact ht₁.elim
        · exact ht₁.elim
      · have hv : (Sum.inr b : Fin m ⊕ Fin n) ∈ (List.finRange m).map Sum.inl ++
            (List.finRange n).map Sum.inr :=
          List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_finRange _, rfl⟩)
        rcases w₁ with a₁ | b₁ <;> rcases w₂ with a₂ | b₂
        · exact ht₁.elim
        · exact ht₁.elim
        · exact ht₂.elim
        · exact hw (congrArg Sum.inr (nodup_filterMap_inj (h_noFold (.inr b) hv)
            (List.mem_finRange b₁) (List.mem_finRange b₂) ha₁ ha₂))
    have htag₁' : (liftCol m₁.1, dirBool m₁.2) ∈ tagsOfVert dirA dirB colA colB v₂ := by
      rcases Sym2.eq_iff.mp (hp₁.symm.trans hp₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hmem_tags hs₁, hmem_tags hs₂]
    have htag₂' : (liftCol m₂.1, dirBool m₂.2) ∈ tagsOfVert dirA dirB colA colB v₂ := by
      rcases Sym2.eq_iff.mp (hp₁.symm.trans hp₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hmem_tags hs₂, hmem_tags hs₁]
    have hge2 := two_distinct_elem_countP_ge_two htag_ne htag₁ htag₂ htag₁' htag₂'
    have hv₁_mem : v₁ ∈ (List.finRange m).map Sum.inl ++ (List.finRange n).map Sum.inr := by
      rcases v₁ with a | b
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_finRange _, rfl⟩)
    have hv₂_mem : v₂ ∈ (List.finRange m).map Sum.inl ++ (List.finRange n).map Sum.inr := by
      rcases v₂ with a | b
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_finRange _, rfl⟩)
    have hp := h_noPat v₁ hv₁_mem v₂ hv₂_mem
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    rcases hp with rfl | hp
    · exact hne_v rfl
    · omega
  have hgp : O.HasGirthPair 3 3 := by
    rw [O.hasGirthPair_def]
    refine ⟨?_, (hnf.hasNoPattern_iff_three_le_halfGirth).mp hnp⟩
    rw [O.ugirth_horizAB]
    exact le_min three_le_egirth three_le_egirth
  exact ⟨P, hfull, heo, ⟨O, hnf⟩, O, hnf, hnp, hgp⟩

end Table1WitnessBuilder

section Table1BaseWitnesses

/-- Table 1 `(4, 5)` witness: a full even product structure on `Fin 4 × Fin 5` satisfying
$\mathsf{T}_1$--$\mathsf{T}_3$ and girth pair `(3, 3)`. -/
theorem table33_witness_4x5 :
    ∃ P : ProductSubstructure (Fin 4) (Fin 5),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 :=
  exists_table33_of_check
    [((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (2, 0)), ((0, 3), (2, 2)), ((0, 4), (3, 0)),
     ((1, 0), (2, 3)), ((1, 3), (3, 1)), ((1, 4), (3, 3)), ((2, 1), (3, 4)), ((2, 4), (3, 2))]
    none
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    [(0, 1), (0, 3), (1, 2), (1, 4), (2, 0), (3, 1), (3, 2), (4, 0), (4, 2), (4, 3)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 2), ((1, 2), 3), ((1, 3), 4), ((2, 3), 5)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 3), ((0, 4), 2), ((1, 2), 0),
     ((1, 3), 4), ((1, 4), 5), ((2, 3), 1), ((2, 4), 5), ((3, 4), 4)]
    (by decide)

/-- Table 1 `(4, 6)` witness: a full even product structure on `Fin 4 × Fin 6` satisfying
$\mathsf{T}_1$--$\mathsf{T}_3$ and girth pair `(3, 3)`. -/
theorem table33_witness_4x6 :
    ∃ P : ProductSubstructure (Fin 4) (Fin 6),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 :=
  exists_table33_of_check
    [((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (2, 0)), ((0, 3), (2, 2)), ((0, 4), (3, 0)),
     ((0, 5), (3, 3)), ((1, 0), (3, 5)), ((1, 3), (2, 1)), ((1, 4), (3, 2)), ((1, 5), (2, 4)),
     ((2, 3), (3, 1)), ((2, 5), (3, 4))]
    none
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    [(0, 1), (0, 5), (1, 2), (2, 0), (3, 1), (3, 2), (4, 0), (4, 2), (5, 3), (5, 4)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 2), ((1, 2), 3), ((1, 3), 4), ((2, 3), 3)]
    [((0, 1), 0), ((0, 2), 1), ((0, 4), 2), ((0, 5), 4), ((1, 2), 0),
     ((1, 3), 3), ((2, 3), 1), ((2, 4), 4), ((3, 5), 2), ((4, 5), 3)]
    (by decide)

/-- Table 1 `(4, 7)` witness: a full even product structure on `Fin 4 × Fin 7` satisfying
$\mathsf{T}_1$--$\mathsf{T}_3$ and girth pair `(3, 3)`. -/
theorem table33_witness_4x7 :
    ∃ P : ProductSubstructure (Fin 4) (Fin 7),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 :=
  exists_table33_of_check
    [((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (2, 0)), ((0, 3), (1, 4)), ((0, 4), (3, 5)),
     ((0, 5), (2, 6)), ((0, 6), (3, 4)), ((1, 0), (2, 5)), ((1, 3), (3, 6)), ((1, 5), (2, 3)),
     ((1, 6), (3, 2)), ((2, 1), (3, 0)), ((2, 2), (3, 1)), ((2, 4), (3, 3))]
    none
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (3, 2)]
    [(0, 1), (0, 5), (1, 2), (2, 0), (3, 4), (3, 6), (4, 5), (5, 3), (5, 6), (6, 2), (6, 4)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 2), ((1, 2), 3), ((1, 3), 4), ((2, 3), 0)]
    [((0, 1), 0), ((0, 2), 1), ((0, 5), 3), ((1, 2), 0), ((2, 6), 4), ((3, 4), 0),
     ((3, 5), 3), ((3, 6), 4), ((4, 5), 2), ((4, 6), 2), ((5, 6), 1)]
    (by decide)

/-- Table 1 `(4, 8)` witness: a full even product structure on `Fin 4 × Fin 8` satisfying
$\mathsf{T}_1$--$\mathsf{T}_3$ and girth pair `(3, 3)`. -/
theorem table33_witness_4x8 :
    ∃ P : ProductSubstructure (Fin 4) (Fin 8),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 :=
  exists_table33_of_check
    [((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (2, 0)), ((0, 3), (1, 4)), ((0, 4), (3, 0)),
     ((0, 5), (2, 4)), ((0, 6), (2, 5)), ((0, 7), (3, 2)), ((1, 0), (3, 3)), ((1, 3), (2, 6)),
     ((1, 5), (2, 1)), ((1, 6), (3, 4)), ((1, 7), (3, 6)), ((2, 2), (3, 5)), ((2, 3), (3, 7)),
     ((2, 7), (3, 1))]
    none
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    [(0, 1), (0, 3), (1, 2), (2, 0), (2, 5), (3, 4), (3, 6), (3, 7), (4, 0), (5, 1), (5, 4),
     (6, 4), (6, 5), (7, 1), (7, 2), (7, 6)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 2), ((1, 2), 3), ((1, 3), 4), ((2, 3), 5)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 4), ((0, 4), 2), ((1, 2), 0), ((1, 5), 3), ((1, 7), 5),
     ((2, 5), 5), ((2, 7), 2), ((3, 4), 0), ((3, 6), 3), ((3, 7), 5), ((4, 5), 1), ((4, 6), 4),
     ((5, 6), 1), ((6, 7), 4)]
    (by decide)

/-- Table 1 `(4, 9)` witness: a full even product structure on `Fin 4 × Fin 9` satisfying
$\mathsf{T}_1$--$\mathsf{T}_3$ and girth pair `(3, 3)`. -/
theorem table33_witness_4x9 :
    ∃ P : ProductSubstructure (Fin 4) (Fin 9),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 :=
  exists_table33_of_check
    [((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (2, 0)), ((0, 3), (1, 4)), ((0, 4), (3, 0)),
     ((0, 5), (2, 2)), ((0, 6), (2, 7)), ((0, 7), (3, 4)), ((0, 8), (3, 5)), ((1, 0), (2, 3)),
     ((1, 3), (3, 2)), ((1, 5), (3, 3)), ((1, 6), (2, 4)), ((1, 7), (3, 8)), ((1, 8), (2, 6)),
     ((2, 1), (3, 6)), ((2, 5), (3, 7)), ((2, 8), (3, 1))]
    none
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    [(0, 1), (0, 3), (1, 2), (1, 6), (2, 0), (3, 2), (3, 4), (4, 0), (5, 2), (5, 3), (5, 7),
     (6, 4), (6, 7), (7, 4), (7, 8), (8, 1), (8, 5), (8, 6)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 2), ((1, 2), 3), ((1, 3), 4), ((2, 3), 5)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 3), ((0, 4), 2), ((1, 2), 0), ((1, 6), 5), ((1, 8), 5),
     ((2, 3), 4), ((2, 5), 1), ((3, 4), 0), ((3, 5), 4), ((4, 6), 3), ((4, 7), 2), ((5, 7), 5),
     ((5, 8), 2), ((6, 7), 1), ((6, 8), 3), ((7, 8), 4)]
    (by decide)

/-- Table 1 `(5, 5)` witness: a full odd product structure on `Fin 5 × Fin 5` satisfying
$\mathsf{T}_1$--$\mathsf{T}_3$ and girth pair `(3, 3)`. -/
theorem table33_witness_5x5 :
    ∃ P : ProductSubstructure (Fin 5) (Fin 5),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 :=
  exists_table33_of_check
    [((0, 1), (1, 0)), ((0, 2), (1, 1)), ((0, 3), (2, 0)), ((0, 4), (2, 3)), ((1, 2), (3, 4)),
     ((1, 3), (3, 1)), ((1, 4), (4, 1)), ((2, 1), (4, 3)), ((2, 2), (3, 3)), ((2, 4), (4, 2)),
     ((3, 0), (4, 4)), ((3, 2), (4, 0))]
    (some (0, 0))
    [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (3, 4), (4, 2)]
    [(0, 4), (1, 0), (2, 0), (2, 1), (2, 3), (2, 4), (3, 0), (3, 1), (4, 1), (4, 3)]
    [((0, 1), 0), ((0, 2), 1), ((1, 3), 2), ((1, 4), 3), ((2, 3), 4), ((2, 4), 2), ((3, 4), 5)]
    [((0, 1), 0), ((0, 2), 5), ((0, 3), 1), ((0, 4), 5), ((1, 2), 0), ((1, 3), 2), ((1, 4), 3),
     ((2, 3), 4), ((2, 4), 2), ((3, 4), 1)]
    (by decide)

/-- Table 1 `(5, 6)` witness: a full even product structure on `Fin 5 × Fin 6` satisfying
$\mathsf{T}_1$--$\mathsf{T}_3$ and girth pair `(3, 3)`. -/
theorem table33_witness_5x6 :
    ∃ P : ProductSubstructure (Fin 5) (Fin 6),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 :=
  exists_table33_of_check
    [((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (2, 0)), ((0, 3), (1, 4)), ((0, 4), (3, 0)),
     ((0, 5), (4, 0)), ((1, 0), (2, 2)), ((1, 3), (3, 1)), ((1, 5), (4, 4)), ((2, 1), (3, 4)),
     ((2, 3), (4, 5)), ((2, 4), (4, 1)), ((2, 5), (3, 3)), ((3, 2), (4, 3)), ((3, 5), (4, 2))]
    none
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 1), (2, 3), (3, 4), (4, 2)]
    [(0, 1), (1, 2), (1, 4), (2, 0), (2, 3), (3, 1), (3, 4), (4, 0), (5, 0), (5, 2), (5, 3),
     (5, 4)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 2), ((0, 4), 3), ((1, 2), 1), ((1, 3), 4), ((1, 4), 5),
     ((2, 3), 6), ((2, 4), 6), ((3, 4), 7)]
    [((0, 1), 0), ((0, 2), 1), ((0, 4), 2), ((0, 5), 3), ((1, 2), 0), ((1, 3), 4), ((1, 4), 6),
     ((2, 3), 7), ((2, 5), 7), ((3, 4), 0), ((3, 5), 6), ((4, 5), 5)]
    (by decide)

/-- Table 1 `(5, 7)` witness: a full odd product structure on `Fin 5 × Fin 7` satisfying
$\mathsf{T}_1$--$\mathsf{T}_3$ and girth pair `(3, 3)`. -/
theorem table33_witness_5x7 :
    ∃ P : ProductSubstructure (Fin 5) (Fin 7),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 :=
  exists_table33_of_check
    [((1, 1), (0, 2)), ((2, 3), (0, 1)), ((3, 4), (0, 3)), ((4, 5), (0, 4)), ((1, 6), (0, 5)),
     ((2, 0), (1, 2)), ((3, 6), (1, 0)), ((4, 1), (0, 6)), ((2, 2), (1, 3)), ((3, 5), (2, 1)),
     ((4, 4), (2, 6)), ((3, 0), (2, 4)), ((4, 2), (1, 5)), ((3, 1), (4, 0)), ((3, 3), (4, 6)),
     ((1, 4), (3, 2)), ((2, 5), (4, 3))]
    (some (0, 0))
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
    [(0, 6), (1, 0), (1, 3), (1, 5), (2, 0), (2, 1), (3, 2), (3, 4), (3, 6), (4, 0), (4, 2),
     (4, 5), (5, 2), (5, 3), (5, 6), (6, 1), (6, 4)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 2), ((0, 4), 3), ((1, 2), 4), ((1, 3), 5), ((1, 4), 6),
     ((2, 3), 7), ((2, 4), 8), ((3, 4), 9)]
    [((0, 1), 9), ((0, 2), 4), ((0, 4), 7), ((0, 6), 5), ((1, 2), 0), ((1, 3), 1), ((1, 5), 7),
     ((1, 6), 3), ((2, 3), 4), ((2, 4), 5), ((2, 5), 6), ((3, 4), 2), ((3, 5), 8), ((3, 6), 9),
     ((4, 5), 3), ((4, 6), 8), ((5, 6), 0)]
    (by decide)

/-- Table 1 `(6, 6)` witness: a full even product structure on `Fin 6 × Fin 6` satisfying
$\mathsf{T}_1$--$\mathsf{T}_3$ and girth pair `(3, 3)`. -/
theorem table33_witness_6x6 :
    ∃ P : ProductSubstructure (Fin 6) (Fin 6),
      P.IsFullPartition ∧ P.IsEvenOrOdd ∧ P.SatisfiesT2 ∧
        ∃ O : P.Orientation, O.HasNoFold ∧ O.HasNoPattern ∧ O.HasGirthPair 3 3 :=
  exists_table33_of_check
    [((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (2, 0)), ((0, 3), (1, 4)), ((0, 4), (3, 0)),
     ((0, 5), (2, 2)), ((1, 0), (2, 3)), ((1, 3), (3, 1)), ((1, 5), (4, 4)), ((2, 1), (3, 5)),
     ((2, 4), (4, 2)), ((2, 5), (5, 0)), ((3, 2), (5, 3)), ((3, 3), (5, 5)), ((3, 4), (4, 5)),
     ((4, 0), (5, 1)), ((4, 1), (5, 2)), ((4, 3), (5, 4))]
    none
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5), (4, 3),
     (4, 5)]
    [(0, 1), (0, 3), (1, 2), (1, 5), (2, 0), (2, 3), (3, 1), (3, 4), (3, 5), (4, 0), (4, 2),
     (5, 0), (5, 2), (5, 4)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 2), ((1, 2), 3), ((1, 3), 4), ((1, 4), 5), ((2, 3), 6),
     ((2, 4), 7), ((2, 5), 8), ((3, 4), 5), ((3, 5), 9), ((4, 5), 0)]
    [((0, 1), 0), ((0, 2), 1), ((0, 3), 3), ((0, 4), 2), ((0, 5), 8), ((1, 2), 0), ((1, 3), 4),
     ((1, 5), 6), ((2, 3), 9), ((2, 4), 7), ((2, 5), 1), ((3, 4), 0), ((3, 5), 9), ((4, 5), 5)]
    (by decide)

end Table1BaseWitnesses

end Papers.arxiv_2501_07646
