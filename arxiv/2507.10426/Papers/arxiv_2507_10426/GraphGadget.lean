module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Rahul Ilango, Bruno Loff,
   "Communication Complexity is NP-hard", arXiv:2507.10426, https://arxiv.org/abs/2507.10426.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10426.PartitionLowerBound
import CslibFrontier.Computability.Communication.FoolingSet
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# The Jiang–Ravikumar Graph Gadget Theorem (`main.tex:58-101, 155-158`)

Formalizes Lemma 3.3 of Jiang and Ravikumar (1993) in the communication-matrix formulation of
`arXiv:2507.10426` (`main.tex:58-101`), together with the padded `1`-partition identity
(`main.tex:155-158`):

* `onePartitionNumber_graphMatrix_le_of_isVertexCover` (`main.tex:76-82`): every vertex cover
  `C ⊆ Fin n` of `G` yields a disjoint `1`-partition of `f_G` of size `n + 4|E| + |C|`.
* `onePartitionNumber_graphMatrix_eq` (`main.tex:60-62, 76-101`):
  `χ₁(f_G) = n + 4|E| + κ(G)`.
* `onePartitionNumber_paddedGraphMatrix_eq` and `onePartitionNumber_paddedGraphMatrix_add_eq`
  (`main.tex:155-158`): `χ₁(f_G') = χ₁(f_G) + d` and `χ₁(f_G') + k = 2^(ℓ + 1) + κ(G)`.
-/

public section

namespace Papers.arxiv_2507_10426

open Cslib Cslib.Communication Finset

/-! ### Finite `8 × 5` single-edge gadget helper (`main.tex:79-82, 100` & `f_G.pdf`) -/

/-- Local `8 × 5` submatrix of an edge `e = (i < j)` (`main.tex:81`, `f_G.pdf`), with rows
`0, 1` = `(i, 0), (i, 1)`, rows `2, 3` = `(j, 0), (j, 1)`, and rows `4..7` = `(e, 0..3)`. -/
private def localEdgeMatrix (r : Fin 8) (c : Fin 5) : Bool :=
  match r.val with
  | 0 => decide (c.val = 0)
  | 1 => decide (c.val = 1)
  | 2 => decide (c.val = 2)
  | 3 => decide (c.val = 3)
  | k + 4 => if h : k < 4 then edgeBottomEntry ⟨k, h⟩ c else false

private theorem graphMatrix_eq_localEdgeMatrix {n : ℕ} {G : SimpleGraph (Fin n)}
    (e : OrderedEdge G) :
    (∀ b : Fin 2, ∀ c : Fin 5,
      graphMatrix G (.inl (e.fst, b)) (.inr (e, c)) = localEdgeMatrix ⟨b.val, by omega⟩ c) ∧
    (∀ b : Fin 2, ∀ c : Fin 5,
      graphMatrix G (.inl (e.snd, b)) (.inr (e, c)) = localEdgeMatrix ⟨b.val + 2, by omega⟩ c) ∧
    (∀ er : Fin 4, ∀ c : Fin 5,
      graphMatrix G (.inr (e, er)) (.inr (e, c)) = localEdgeMatrix ⟨er.val + 4, by omega⟩ c) := by
  have hne : e.fst ≠ e.snd := e.lt.ne
  refine ⟨fun b c ↦ ?_, fun b c ↦ ?_, fun er c ↦ ?_⟩
  · fin_cases b <;> fin_cases c <;> simp [localEdgeMatrix, hne]
  · fin_cases b <;> fin_cases c <;> simp [localEdgeMatrix, hne.symm]
  · fin_cases er <;> fin_cases c <;> simp [localEdgeMatrix]

/-- Row predicate of local 4-rectangle cover when `i ∈ C` and `j ∈ C`. -/
private def localRectBothRow (t : Fin 4) (r : Fin 8) : Bool :=
  decide (r.val = t.val + 4)

/-- Column predicate of local 4-rectangle cover when `i ∈ C` and `j ∈ C`. -/
private def localRectBothCol (t : Fin 4) (c : Fin 5) : Bool :=
  edgeBottomEntry t c

/-- Row predicate of local 4-rectangle cover when `i ∈ C` and `j ∉ C` (`main.tex:81`). -/
private def localRectLeftRow (t : Fin 4) (r : Fin 8) : Bool :=
  match t.val with
  | 0 => decide (r.val = 2 ∨ r.val = 4 ∨ r.val = 6)
  | 1 => decide (r.val = 3 ∨ r.val = 5 ∨ r.val = 7)
  | 2 => decide (r.val = 4 ∨ r.val = 5)
  | _ => decide (r.val = 6 ∨ r.val = 7)

/-- Column predicate of local 4-rectangle cover when `i ∈ C` and `j ∉ C` (`main.tex:81`). -/
private def localRectLeftCol (t : Fin 4) (c : Fin 5) : Bool :=
  match t.val with
  | 0 => decide (c.val = 2)
  | 1 => decide (c.val = 3)
  | 2 => decide (c.val = 0 ∨ c.val = 4)
  | _ => decide (c.val = 1 ∨ c.val = 4)

/-- Row predicate of local 4-rectangle cover when `i ∉ C` and `j ∈ C` (`main.tex:81`). -/
private def localRectRightRow (t : Fin 4) (r : Fin 8) : Bool :=
  match t.val with
  | 0 => decide (r.val = 0 ∨ r.val = 4 ∨ r.val = 5)
  | 1 => decide (r.val = 1 ∨ r.val = 6 ∨ r.val = 7)
  | 2 => decide (r.val = 4 ∨ r.val = 6)
  | _ => decide (r.val = 5 ∨ r.val = 7)

/-- Column predicate of local 4-rectangle cover when `i ∉ C` and `j ∈ C` (`main.tex:81`). -/
private def localRectRightCol (t : Fin 4) (c : Fin 5) : Bool :=
  match t.val with
  | 0 => decide (c.val = 0)
  | 1 => decide (c.val = 1)
  | 2 => decide (c.val = 2 ∨ c.val = 4)
  | _ => decide (c.val = 3 ∨ c.val = 4)

private def localRectBoth (t : Fin 4) (r : Fin 8) (c : Fin 5) : Bool :=
  localRectBothRow t r && localRectBothCol t c

private def localRectLeftOnly (t : Fin 4) (r : Fin 8) (c : Fin 5) : Bool :=
  localRectLeftRow t r && localRectLeftCol t c

private def localRectRightOnly (t : Fin 4) (r : Fin 8) (c : Fin 5) : Bool :=
  localRectRightRow t r && localRectRightCol t c

private def findBoth (r : Fin 8) (c : Fin 5) : Fin 4 :=
  ((List.finRange 4).find? fun t ↦ localRectBoth t r c).getD 0

private def findLeft (r : Fin 8) (c : Fin 5) : Fin 4 :=
  ((List.finRange 4).find? fun t ↦ localRectLeftOnly t r c).getD 0

private def findRight (r : Fin 8) (c : Fin 5) : Fin 4 :=
  ((List.finRange 4).find? fun t ↦ localRectRightOnly t r c).getD 0

private def colWitnessLeft (t : Fin 4) : Fin 5 :=
  if t.val = 0 then 2 else if t.val = 1 then 3 else 4

private def colWitnessRight (t : Fin 4) : Fin 5 :=
  if t.val = 0 then 0 else if t.val = 1 then 1 else 4

private def checkLocalSpecsBool : Bool :=
  (List.finRange 4).all (fun t ↦
    localRectBothCol t 4 && localRectLeftCol t (colWitnessLeft t) &&
      localRectRightCol t (colWitnessRight t)) &&
  (List.finRange 4).all (fun t ↦ (List.finRange 8).all fun r ↦ (List.finRange 5).all fun c ↦
    !(localRectBoth t r c) || (localEdgeMatrix r c && decide (4 ≤ r.val))) &&
  (List.finRange 8).all (fun r ↦ !decide (4 ≤ r.val) || (List.finRange 5).all fun c ↦
    !(localEdgeMatrix r c) ||
      (localRectBoth (findBoth r c) r c &&
        (List.finRange 4).all fun t₁ ↦ (List.finRange 4).all fun t₂ ↦
          !(localRectBoth t₁ r c && localRectBoth t₂ r c) || decide (t₁ = t₂))) &&
  (List.finRange 4).all (fun t ↦ (List.finRange 8).all fun r ↦ (List.finRange 5).all fun c ↦
    !(localRectLeftOnly t r c) || (localEdgeMatrix r c && decide (2 ≤ r.val))) &&
  (List.finRange 8).all (fun r ↦ !decide (2 ≤ r.val) || (List.finRange 5).all fun c ↦
    !(localEdgeMatrix r c) ||
      (localRectLeftOnly (findLeft r c) r c &&
        (List.finRange 4).all fun t₁ ↦ (List.finRange 4).all fun t₂ ↦
          !(localRectLeftOnly t₁ r c && localRectLeftOnly t₂ r c) || decide (t₁ = t₂))) &&
  (List.finRange 4).all (fun t ↦ (List.finRange 8).all fun r ↦ (List.finRange 5).all fun c ↦
    !(localRectRightOnly t r c) ||
      (localEdgeMatrix r c && decide (r.val ≠ 2) && decide (r.val ≠ 3))) &&
  (List.finRange 8).all (fun r ↦
    !(decide (r.val ≠ 2) && decide (r.val ≠ 3)) || (List.finRange 5).all fun c ↦
      !(localEdgeMatrix r c) ||
        (localRectRightOnly (findRight r c) r c &&
          (List.finRange 4).all fun t₁ ↦ (List.finRange 4).all fun t₂ ↦
            !(localRectRightOnly t₁ r c && localRectRightOnly t₂ r c) || decide (t₁ = t₂)))

private theorem checkLocalSpecsBool_eq_true : checkLocalSpecsBool = true := by decide

private theorem localRect_specs :
    (∀ t : Fin 4, localRectBothCol t 4 = true ∧
      localRectLeftCol t (colWitnessLeft t) = true ∧
      localRectRightCol t (colWitnessRight t) = true) ∧
    (∀ t r c, localRectBoth t r c = true → localEdgeMatrix r c = true ∧ 4 ≤ r.val) ∧
    (∀ r : Fin 8, 4 ≤ r.val → ∀ c : Fin 5, localEdgeMatrix r c = true →
      localRectBoth (findBoth r c) r c = true ∧
        ∀ t₁ t₂ : Fin 4, localRectBoth t₁ r c = true → localRectBoth t₂ r c = true → t₁ = t₂) ∧
    (∀ t r c, localRectLeftOnly t r c = true → localEdgeMatrix r c = true ∧ 2 ≤ r.val) ∧
    (∀ r : Fin 8, 2 ≤ r.val → ∀ c : Fin 5, localEdgeMatrix r c = true →
      localRectLeftOnly (findLeft r c) r c = true ∧
        ∀ t₁ t₂ : Fin 4,
          localRectLeftOnly t₁ r c = true → localRectLeftOnly t₂ r c = true → t₁ = t₂) ∧
    (∀ t r c, localRectRightOnly t r c = true →
      localEdgeMatrix r c = true ∧ r.val ≠ 2 ∧ r.val ≠ 3) ∧
    (∀ r : Fin 8, r.val ≠ 2 → r.val ≠ 3 → ∀ c : Fin 5, localEdgeMatrix r c = true →
      localRectRightOnly (findRight r c) r c = true ∧
        ∀ t₁ t₂ : Fin 4,
          localRectRightOnly t₁ r c = true → localRectRightOnly t₂ r c = true → t₁ = t₂) := by
  have h := checkLocalSpecsBool_eq_true
  simp only [checkLocalSpecsBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_true_left, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨fun t ↦ ⟨(h1 t).1.1, (h1 t).1.2, (h1 t).2⟩,
    fun t r c ht ↦ (h2 t r c).resolve_left (by simp [ht]),
    fun r hr c hc ↦ ?_,
    fun t r c ht ↦ (h4 t r c).resolve_left (by simp [ht]),
    fun r hr c hc ↦ ?_,
    fun t r c ht ↦ ?_,
    fun r hr2 hr3 c hc ↦ ?_⟩
  · have hrc := ((h3 r).resolve_left (by simp [hr]) c).resolve_left (by simp [hc])
    exact ⟨hrc.1, fun t₁ t₂ ht₁ ht₂ ↦
      (hrc.2 t₁ t₂).resolve_left (by simp [ht₁, ht₂])⟩
  · have hrc := ((h5 r).resolve_left (by simp [hr]) c).resolve_left (by simp [hc])
    exact ⟨hrc.1, fun t₁ t₂ ht₁ ht₂ ↦
      (hrc.2 t₁ t₂).resolve_left (by simp [ht₁, ht₂])⟩
  · have htc := (h6 t r c).resolve_left (by simp [ht])
    exact ⟨htc.1.1, htc.1.2, htc.2⟩
  · have hrc := ((h7 r).resolve_left (by simp [hr2, hr3]) c).resolve_left (by simp [hc])
    exact ⟨hrc.1, fun t₁ t₂ ht₁ ht₂ ↦
      (hrc.2 t₁ t₂).resolve_left (by simp [ht₁, ht₂])⟩

/-! ### Upper bound `χ₁(f_G) ≤ n + 4|E| + |C|` (`main.tex:76-82`) -/

/-- Map a row of `GraphRow G` relevant to edge `e` into `Option (Fin 8)`. -/
private def rowToLocal {n : ℕ} {G : SimpleGraph (Fin n)} (e : OrderedEdge G) :
    GraphRow G → Option (Fin 8)
  | .inl (v, b) =>
    if v = e.fst then some ⟨b.val, by omega⟩
    else if v = e.snd then some ⟨b.val + 2, by omega⟩
    else none
  | .inr (e', er) =>
    if e' = e then some ⟨er.val + 4, by omega⟩ else none

private def edgeRowPred {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n))
    (e : OrderedEdge G) (t : Fin 4) (r : Fin 8) : Bool :=
  if e.fst ∈ C then
    if e.snd ∈ C then localRectBothRow t r else localRectLeftRow t r
  else localRectRightRow t r

private def edgeColPred {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n))
    (e : OrderedEdge G) (t : Fin 4) (c : Fin 5) : Bool :=
  if e.fst ∈ C then
    if e.snd ∈ C then localRectBothCol t c else localRectLeftCol t c
  else localRectRightCol t c

private def edgeRectPred {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n))
    (e : OrderedEdge G) (t : Fin 4) (r : Fin 8) (c : Fin 5) : Bool :=
  if e.fst ∈ C then
    if e.snd ∈ C then localRectBoth t r c else localRectLeftOnly t r c
  else localRectRightOnly t r c

private theorem edgeRowPred_and_colPred {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n))
    (e : OrderedEdge G) (t : Fin 4) (r : Fin 8) (c : Fin 5) :
    (edgeRowPred C e t r && edgeColPred C e t c) = edgeRectPred C e t r c := by
  by_cases hf : e.fst ∈ C <;> by_cases hs : e.snd ∈ C <;>
    simp [edgeRowPred, edgeColPred, edgeRectPred, localRectBoth, localRectLeftOnly,
      localRectRightOnly, hf, hs]

/-- Lift one of the 4 local edge rectangles to a Cartesian rectangle `(A, B)` of
`GraphRow G × GraphCol G`. -/
private def liftEdgeRect {n : ℕ} {G : SimpleGraph (Fin n)} (C : Finset (Fin n))
    (e : OrderedEdge G) (t : Fin 4) : Set (GraphRow G) × Set (GraphCol G) :=
  ({x | ∃ r : Fin 8, rowToLocal e x = some r ∧ edgeRowPred C e t r = true},
   {y | ∃ c : Fin 5, y = .inr (e, c) ∧ edgeColPred C e t c = true})

private theorem mem_liftEdgeRect_iff {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {e : OrderedEdge G} {t : Fin 4} {x : GraphRow G} {y : GraphCol G} :
    (x ∈ (liftEdgeRect C e t).1 ∧ y ∈ (liftEdgeRect C e t).2) ↔
      ∃ (r : Fin 8) (c : Fin 5), rowToLocal e x = some r ∧ y = .inr (e, c) ∧
        edgeRectPred C e t r c = true := by
  constructor
  · rintro ⟨⟨r, hr, hrow⟩, ⟨c, rfl, hcol⟩⟩
    refine ⟨r, c, hr, rfl, ?_⟩
    rw [← edgeRowPred_and_colPred, Bool.and_eq_true]
    exact ⟨hrow, hcol⟩
  · rintro ⟨r, c, hr, rfl, hrect⟩
    rw [← edgeRowPred_and_colPred, Bool.and_eq_true] at hrect
    exact ⟨⟨r, hr, hrect.1⟩, ⟨c, rfl, hrect.2⟩⟩

/-- Index type of the `n + 4|E| + |C|` rectangles in the upper-bound `1`-partition
(`main.tex:77-82`). -/
private abbrev UpperRectIndex {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Type :=
  {v : Fin n // v ∉ C} ⊕ ({v : Fin n // v ∈ C} × Fin 2) ⊕ (OrderedEdge G × Fin 4)

/-- Explicit `1`-partition family constructed from a vertex cover `C` (`main.tex:77-82`). -/
private def upperRectFamily {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) :
    UpperRectIndex G C → Set (GraphRow G) × Set (GraphCol G)
  | .inl ⟨v, _⟩ => ({.inl (v, 0), .inl (v, 1)}, {.inl v})
  | .inr (.inl (⟨v, _⟩, b)) => ({.inl (v, b)}, {y | graphMatrix G (.inl (v, b)) y = true})
  | .inr (.inr (e, t)) => liftEdgeRect C e t

/-- **Upper bound (`main.tex:76-82`):** for any vertex cover `C ⊆ Fin n` of `G`,
`χ₁(f_G) ≤ n + 4|E| + |C|`. -/
public theorem onePartitionNumber_graphMatrix_le_of_isVertexCover {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {C : Finset (Fin n)}
    (hC : G.IsVertexCover (C : Set (Fin n))) :
    onePartitionNumber (graphMatrix G) ≤
      (n + 4 * Fintype.card (OrderedEdge G) + C.card : ℕ) := by
  have hcover_edge := isVertexCover_coe_iff.mp hC
  obtain ⟨sColNe, sBoth1, sBoth2, sLeft1, sLeft2, sRight1, sRight2⟩ := localRect_specs
  have hrow_eq : ∀ (e : OrderedEdge G) (x : GraphRow G) (r : Fin 8) (c : Fin 5),
      rowToLocal e x = some r → graphMatrix G x (.inr (e, c)) = localEdgeMatrix r c := by
    intro e x r c hr
    obtain ⟨h1, h2, h3⟩ := graphMatrix_eq_localEdgeMatrix e
    rcases x with ⟨v, b⟩ | ⟨e', er⟩
    · simp only [rowToLocal] at hr
      split_ifs at hr with hv1 hv2
      · subst hv1; simp only [Option.some.injEq] at hr; subst hr; exact h1 b c
      · subst hv2; simp only [Option.some.injEq] at hr; subst hr; exact h2 b c
    · simp only [rowToLocal] at hr
      split_ifs at hr with he
      · subst he; simp only [Option.some.injEq] at hr; subst hr; exact h3 er c
  have hpart : Nondeterministic.IsPartitionCover true
      (fun x y b ↦ graphMatrix G x y = b) Set.univ Set.univ (upperRectFamily G C) := by
    refine (isDisjointOnePartition_iff_isPartitionCover _ _).mp (isDisjointOnePartition_iff.mpr ⟨?_,
      ?_, ?_⟩)
    · -- 1-monochromatic
      intro w x hx y hy
      rcases w with ⟨v, hv⟩ | ⟨⟨v, hv⟩, b⟩ | ⟨e, t⟩
      · simp only [upperRectFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        subst hy
        rcases hx with rfl | rfl <;> simp
      · simp only [upperRectFamily, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hx hy
        subst hx; exact hy
      · obtain ⟨r, c, hr, rfl, hloc⟩ := mem_liftEdgeRect_iff.mp ⟨hx, hy⟩
        rw [hrow_eq e x r c hr]
        by_cases hf : e.fst ∈ C
        · by_cases hs : e.snd ∈ C
          · simp only [edgeRectPred, hf, hs, ↓reduceIte] at hloc
            exact (sBoth1 t r c hloc).1
          · simp only [edgeRectPred, hf, hs, ↓reduceIte] at hloc
            exact (sLeft1 t r c hloc).1
        · simp only [edgeRectPred, hf, ↓reduceIte] at hloc
          exact (sRight1 t r c hloc).1
    · -- Pairwise disjoint
      intro w₁ w₂ x y hx₁ hy₁ hx₂ hy₂
      have hedge_not_inC : ∀ (e : OrderedEdge G) (t : Fin 4) (v : Fin n) (b : Fin 2),
          v ∈ C → Sum.inl (v, b) ∉ (liftEdgeRect C e t).1 := by
        intro e t v b hv hmem
        have hex_y : ∃ y, y ∈ (liftEdgeRect C e t).2 := by
          obtain ⟨hcB, hcL, hcR⟩ := sColNe t
          by_cases hf : e.fst ∈ C
          · by_cases hs : e.snd ∈ C
            · exact ⟨.inr (e, 4), 4, rfl, by simp [edgeColPred, hf, hs, hcB]⟩
            · exact ⟨.inr (e, colWitnessLeft t), colWitnessLeft t, rfl,
                by simp [edgeColPred, hf, hs, hcL]⟩
          · exact ⟨.inr (e, colWitnessRight t), colWitnessRight t, rfl,
              by simp [edgeColPred, hf, hcR]⟩
        obtain ⟨y₀, hy₀⟩ := hex_y
        obtain ⟨r, c, hr, _, hloc⟩ := mem_liftEdgeRect_iff.mp ⟨hmem, hy₀⟩
        have hb_lt := b.isLt
        simp only [rowToLocal] at hr
        split_ifs at hr with hv1 hv2
        · subst hv1
          simp only [Option.some.injEq] at hr; subst hr
          by_cases hs : e.snd ∈ C
          · simp only [edgeRectPred, hv, hs, ↓reduceIte] at hloc
            have hge := (sBoth1 t _ c hloc).2
            dsimp only at hge; omega
          · simp only [edgeRectPred, hv, hs, ↓reduceIte] at hloc
            have hge := (sLeft1 t _ c hloc).2
            dsimp only at hge; omega
        · subst hv2
          simp only [Option.some.injEq] at hr; subst hr
          by_cases hf : e.fst ∈ C
          · simp only [edgeRectPred, hf, hv, ↓reduceIte] at hloc
            have hge := (sBoth1 t _ c hloc).2
            dsimp only at hge; omega
          · simp only [edgeRectPred, hf, ↓reduceIte] at hloc
            have hne23 := (sRight1 t _ c hloc).2
            dsimp only at hne23; omega
      rcases w₁ with ⟨v₁, hv₁⟩ | ⟨⟨v₁, hv₁⟩, b₁⟩ | ⟨e₁, t₁⟩ <;>
        rcases w₂ with ⟨v₂, hv₂⟩ | ⟨⟨v₂, hv₂⟩, b₂⟩ | ⟨e₂, t₂⟩
      · simp only [upperRectFamily, Set.mem_singleton_iff] at hy₁ hy₂
        subst hy₁; cases hy₂; rfl
      · simp only [upperRectFamily, Set.mem_singleton_iff, Set.mem_insert_iff] at hx₁ hy₁ hx₂
        subst hx₂
        rcases hx₁ with h | h <;> cases h <;> exact absurd hv₂ hv₁
      · simp only [upperRectFamily, Set.mem_singleton_iff] at hy₁
        obtain ⟨_, _, _, hyeq, _⟩ := mem_liftEdgeRect_iff.mp ⟨hx₂, hy₂⟩
        exact absurd (hy₁.symm.trans hyeq) (by simp)
      · simp only [upperRectFamily, Set.mem_singleton_iff, Set.mem_insert_iff] at hx₁ hx₂
        subst hx₁
        rcases hx₂ with h | h <;> cases h <;> exact absurd hv₁ hv₂
      · simp only [upperRectFamily, Set.mem_singleton_iff] at hx₁ hx₂
        subst hx₁; cases hx₂; rfl
      · simp only [upperRectFamily, Set.mem_singleton_iff] at hx₁
        subst hx₁
        exact absurd hx₂ (hedge_not_inC e₂ t₂ v₁ b₁ hv₁)
      · simp only [upperRectFamily, Set.mem_singleton_iff] at hy₂
        obtain ⟨_, _, _, hyeq, _⟩ := mem_liftEdgeRect_iff.mp ⟨hx₁, hy₁⟩
        exact absurd (hy₂.symm.trans hyeq) (by simp)
      · simp only [upperRectFamily, Set.mem_singleton_iff] at hx₂
        subst hx₂
        exact absurd hx₁ (hedge_not_inC e₁ t₁ v₂ b₂ hv₂)
      · obtain ⟨r₁, c₁, hr₁, hyeq₁, hloc₁⟩ := mem_liftEdgeRect_iff.mp ⟨hx₁, hy₁⟩
        obtain ⟨r₂, c₂, hr₂, hyeq₂, hloc₂⟩ := mem_liftEdgeRect_iff.mp ⟨hx₂, hy₂⟩
        have hec : (e₁, c₁) = (e₂, c₂) := Sum.inr.inj (hyeq₁.symm.trans hyeq₂)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hec
        have hreq : r₁ = r₂ := Option.some.inj (hr₁.symm.trans hr₂)
        subst hreq
        simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]
        by_cases hf : e₁.fst ∈ C
        · by_cases hs : e₁.snd ∈ C
          · simp only [edgeRectPred, hf, hs, ↓reduceIte] at hloc₁ hloc₂
            obtain ⟨hm, hge⟩ := sBoth1 t₁ r₁ c₁ hloc₁
            exact (sBoth2 r₁ hge c₁ hm).2 t₁ t₂ hloc₁ hloc₂
          · simp only [edgeRectPred, hf, hs, ↓reduceIte] at hloc₁ hloc₂
            obtain ⟨hm, hge⟩ := sLeft1 t₁ r₁ c₁ hloc₁
            exact (sLeft2 r₁ hge c₁ hm).2 t₁ t₂ hloc₁ hloc₂
        · simp only [edgeRectPred, hf, ↓reduceIte] at hloc₁ hloc₂
          obtain ⟨hm, hne2, hne3⟩ := sRight1 t₁ r₁ c₁ hloc₁
          exact (sRight2 r₁ hne2 hne3 c₁ hm).2 t₁ t₂ hloc₁ hloc₂
    · -- Covers all 1-entries
      intro x y hxy
      rcases x with ⟨v, b⟩ | ⟨e, er⟩
      · rcases y with w | ⟨e, c⟩
        · simp only [graphMatrix_inl_inl, decide_eq_true_eq] at hxy
          subst hxy
          by_cases hv : v ∈ C
          · exact ⟨.inr (.inl (⟨v, hv⟩, b)), rfl, by simp [upperRectFamily]⟩
          · refine ⟨.inl ⟨v, hv⟩, ?_, rfl⟩
            fin_cases b <;> simp [upperRectFamily]
        · by_cases hv : v ∈ C
          · exact ⟨.inr (.inl (⟨v, hv⟩, b)), rfl, hxy⟩
          · have hmem_e : v = e.fst ∨ v = e.snd := by
              simp only [graphMatrix_inl_inr, Bool.or_eq_true, Bool.and_eq_true,
                decide_eq_true_eq] at hxy
              exact hxy.imp And.left And.left
            have hb_lt := b.isLt
            rcases hmem_e with rfl | rfl
            · have hr : rowToLocal e (.inl (e.fst, b)) = some ⟨b.val, by omega⟩ := by
                simp [rowToLocal]
              have hloc : localEdgeMatrix ⟨b.val, by omega⟩ c = true := by
                rwa [← hrow_eq e (.inl (e.fst, b)) _ c hr]
              have ht :=
                (sRight2 ⟨b.val, by omega⟩ (by simp; omega) (by simp; omega) c hloc).1
              exact ⟨.inr (.inr (e, findRight ⟨b.val, by omega⟩ c)), mem_liftEdgeRect_iff.mpr
                ⟨⟨b.val, by omega⟩, c, hr, rfl, by simp [edgeRectPred, hv, ht]⟩⟩
            · have hfst : e.fst ∈ C := (hcover_edge e).resolve_right hv
              have hne : e.snd ≠ e.fst := e.lt.ne.symm
              have hr : rowToLocal e (.inl (e.snd, b)) = some ⟨b.val + 2, by omega⟩ := by
                simp [rowToLocal, hne]
              have hloc : localEdgeMatrix ⟨b.val + 2, by omega⟩ c = true := by
                rwa [← hrow_eq e (.inl (e.snd, b)) _ c hr]
              have ht := (sLeft2 ⟨b.val + 2, by omega⟩ (by simp) c hloc).1
              exact ⟨.inr (.inr (e, findLeft ⟨b.val + 2, by omega⟩ c)), mem_liftEdgeRect_iff.mpr
                ⟨⟨b.val + 2, by omega⟩, c, hr, rfl, by simp [edgeRectPred, hfst, hv, ht]⟩⟩
      · rcases y with w | ⟨e', c⟩
        · simp at hxy
        · have hxy_orig := hxy
          simp only [graphMatrix_inr_inr, Bool.and_eq_true, decide_eq_true_eq] at hxy
          obtain ⟨rfl, _⟩ := hxy
          have her_lt := er.isLt
          have hr : rowToLocal e (.inr (e, er)) = some ⟨er.val + 4, by omega⟩ := by
            simp [rowToLocal]
          have hloc : localEdgeMatrix ⟨er.val + 4, by omega⟩ c = true := by
            rwa [← hrow_eq e (.inr (e, er)) _ c hr]
          by_cases hf : e.fst ∈ C
          · by_cases hs : e.snd ∈ C
            · have ht := (sBoth2 ⟨er.val + 4, by omega⟩ (by simp) c hloc).1
              exact ⟨.inr (.inr (e, findBoth ⟨er.val + 4, by omega⟩ c)), mem_liftEdgeRect_iff.mpr
                ⟨⟨er.val + 4, by omega⟩, c, hr, rfl, by simp [edgeRectPred, hf, hs, ht]⟩⟩
            · have ht := (sLeft2 ⟨er.val + 4, by omega⟩ (by simp) c hloc).1
              exact ⟨.inr (.inr (e, findLeft ⟨er.val + 4, by omega⟩ c)), mem_liftEdgeRect_iff.mpr
                ⟨⟨er.val + 4, by omega⟩, c, hr, rfl, by simp [edgeRectPred, hf, hs, ht]⟩⟩
          · have ht := (sRight2 ⟨er.val + 4, by omega⟩ (by simp) (by simp) c hloc).1
            exact ⟨.inr (.inr (e, findRight ⟨er.val + 4, by omega⟩ c)), mem_liftEdgeRect_iff.mpr
              ⟨⟨er.val + 4, by omega⟩, c, hr, rfl, by simp [edgeRectPred, hf, ht]⟩⟩
  refine hpart.partitionCoverNumber_le.trans_eq ?_
  have hcardC : Fintype.card {v : Fin n // v ∈ C} = C.card := Fintype.card_coe C
  have hcardNC : Fintype.card {v : Fin n // v ∉ C} = n - C.card := by
    have hsum := Fintype.card_subtype_compl (fun v : Fin n ↦ v ∈ C)
    simp only [Fintype.card_fin, hcardC] at hsum
    omega
  have hle : C.card ≤ n := (C.card_le_univ).trans_eq (Fintype.card_fin n)
  simp only [UpperRectIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    hcardC, hcardNC]
  exact_mod_cast (by omega : n - C.card + (C.card * 2 + Fintype.card (OrderedEdge G) * 4) =
    n + 4 * Fintype.card (OrderedEdge G) + C.card)

/-! ### Fooling sets inside each edge gadget (`main.tex:100` & `f_G.pdf`) -/

/-- The 5-element fooling set inside an uncovered edge gadget `e` (`main.tex:100`, shaded in
`f_G.pdf`). -/
private def edgeFoolingSet5 {n : ℕ} {G : SimpleGraph (Fin n)} (e : OrderedEdge G) :
    Finset (GraphRow G × GraphCol G) :=
  {(.inl (e.fst, 0), .inr (e, 0)),
   (.inl (e.fst, 1), .inr (e, 1)),
   (.inl (e.snd, 0), .inr (e, 2)),
   (.inl (e.snd, 1), .inr (e, 3)),
   (.inr (e, 0), .inr (e, 4))}

private theorem isFoolingSet_edgeFoolingSet5 {n : ℕ} {G : SimpleGraph (Fin n)}
    (e : OrderedEdge G) :
    IsFoolingSet (graphMatrix G) true (edgeFoolingSet5 e) ∧ (edgeFoolingSet5 e).card = 5 := by
  have hne : e.fst ≠ e.snd := e.lt.ne
  refine ⟨⟨fun q hq ↦ ?_, fun q hq q' hq' h1 h2 ↦ ?_⟩, ?_⟩
  · simp only [edgeFoolingSet5, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      simp [edgeBottomEntry_eq_bool, hne, hne.symm]
  · simp only [edgeFoolingSet5, mem_insert, mem_singleton] at hq hq'
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      rcases hq' with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [edgeBottomEntry_eq_bool, hne.symm]
  · simp [edgeFoolingSet5, hne]

/-- The 4-element fooling set inside the `4 × 5` bottom submatrix of an edge gadget `e`
(`main.tex:100`). -/
private def edgeBottomFoolingSet4 {n : ℕ} {G : SimpleGraph (Fin n)} (e : OrderedEdge G) :
    Finset (GraphRow G × GraphCol G) :=
  {(.inr (e, 0), .inr (e, 0)),
   (.inr (e, 1), .inr (e, 3)),
   (.inr (e, 2), .inr (e, 2)),
   (.inr (e, 3), .inr (e, 1))}

private theorem isFoolingSet_edgeBottomFoolingSet4 {n : ℕ} {G : SimpleGraph (Fin n)}
    (e : OrderedEdge G) :
    IsFoolingSet (graphMatrix G) true (edgeBottomFoolingSet4 e) ∧
      (edgeBottomFoolingSet4 e).card = 4 := by
  refine ⟨⟨fun q hq ↦ ?_, fun q hq q' hq' h1 h2 ↦ ?_⟩, ?_⟩
  · simp only [edgeBottomFoolingSet4, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp [edgeBottomEntry_eq_bool]
  · simp only [edgeBottomFoolingSet4, mem_insert, mem_singleton] at hq hq'
    rcases hq with rfl | rfl | rfl | rfl <;>
      rcases hq' with rfl | rfl | rfl | rfl <;>
      simp_all [edgeBottomEntry_eq_bool]
  · simp [edgeBottomFoolingSet4]

/-! ### Lower bound `χ₁(f_G) ≥ n + 4|E| + κ(G)` (`main.tex:93-101`) -/

/-- No edge column `.inr (e, c)` has `1` in BOTH `.inl (v, 0)` and `.inl (v, 1)`. -/
private theorem not_both_vertex_rows_on_edgeCol {n : ℕ} {G : SimpleGraph (Fin n)}
    (v : Fin n) (e : OrderedEdge G) (c : Fin 5) :
    ¬(graphMatrix G (.inl (v, 0)) (.inr (e, c)) = true ∧
      graphMatrix G (.inl (v, 1)) (.inr (e, c)) = true) := by
  fin_cases c <;> simp

/-- If row `x` has `1` in both `.inr (e₁, c₁)` and `.inr (e₂, c₂)` for `e₁ ≠ e₂`, then `x` is a
vertex row `.inl (v, b)` with `v ∈ {e₁.fst, e₁.snd} ∩ {e₂.fst, e₂.snd}`. -/
private theorem row_of_two_distinct_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    {e₁ e₂ : OrderedEdge G} (hne : e₁ ≠ e₂) {c₁ c₂ : Fin 5} {x : GraphRow G}
    (h₁ : graphMatrix G x (.inr (e₁, c₁)) = true)
    (h₂ : graphMatrix G x (.inr (e₂, c₂)) = true) :
    ∃ (v : Fin n) (b : Fin 2), x = .inl (v, b) ∧
      (v = e₁.fst ∨ v = e₁.snd) ∧ (v = e₂.fst ∨ v = e₂.snd) := by
  rcases x with ⟨v, b⟩ | ⟨e, er⟩
  · refine ⟨v, b, rfl, ?_, ?_⟩
    · simp only [graphMatrix_inl_inr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₁
      exact h₁.imp And.left And.left
    · simp only [graphMatrix_inl_inr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h₂
      exact h₂.imp And.left And.left
  · simp only [graphMatrix_inr_inr, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
    exact absurd (h₁.1.symm.trans h₂.1) hne

/-- Two distinct `OrderedEdge`s share at most one endpoint. -/
private theorem unique_common_endpoint {n : ℕ} {G : SimpleGraph (Fin n)}
    {e₁ e₂ : OrderedEdge G} (hne : e₁ ≠ e₂) {u v : Fin n}
    (hu₁ : u = e₁.fst ∨ u = e₁.snd) (hu₂ : u = e₂.fst ∨ u = e₂.snd)
    (hv₁ : v = e₁.fst ∨ v = e₁.snd) (hv₂ : v = e₂.fst ∨ v = e₂.snd) : u = v := by
  by_contra huv
  have hlt₁ := e₁.lt
  have hlt₂ := e₂.lt
  have heq : e₁ = e₂ := by
    ext <;>
    · rcases hu₁ with rfl | rfl <;> rcases hv₁ with h1 | h1 <;>
        rcases hu₂ with h2 | h2 <;> rcases hv₂ with h3 | h3 <;> omega
  exact hne heq

/-- Unique node rectangle index covering `((v, b), v)` in a disjoint `1`-partition `R`
(`main.tex:93`). -/
private noncomputable def nodeRectIdx {n r : ℕ} {G : SimpleGraph (Fin n)}
    {R : Fin r → Set (GraphRow G) × Set (GraphCol G)}
    (hR : IsDisjointOnePartition (graphMatrix G) R) (v : Fin n) (b : Fin 2) : Fin r :=
  ((isDisjointOnePartition_iff.mp hR).2.2 (.inl (v, b)) (.inl v) (by simp)).choose

private theorem nodeRectIdx_mem {n r : ℕ} {G : SimpleGraph (Fin n)}
    {R : Fin r → Set (GraphRow G) × Set (GraphCol G)}
    (hR : IsDisjointOnePartition (graphMatrix G) R) (v : Fin n) (b : Fin 2) :
    Sum.inl (v, b) ∈ (R (nodeRectIdx hR v b)).1 ∧
      Sum.inl v ∈ (R (nodeRectIdx hR v b)).2 :=
  ((isDisjointOnePartition_iff.mp hR).2.2 (.inl (v,
    b)) (.inl v) (by simp)).choose_spec

private theorem nodeRectIdx_eq_iff {n r : ℕ} {G : SimpleGraph (Fin n)}
    {R : Fin r → Set (GraphRow G) × Set (GraphCol G)}
    (hR : IsDisjointOnePartition (graphMatrix G) R) {v : Fin n} {b : Fin 2} {w : Fin r} :
    nodeRectIdx hR v b = w ↔ Sum.inl (v, b) ∈ (R w).1 ∧ Sum.inl v ∈ (R w).2 := by
  refine ⟨fun h ↦ h ▸ nodeRectIdx_mem hR v b, fun ⟨hx, hy⟩ ↦ ?_⟩
  have hm := nodeRectIdx_mem hR v b
  exact (isDisjointOnePartition_iff.mp hR).2.1 _ w (.inl (v, b)) (.inl v) hm.1 hm.2 hx hy

/-- Extracted vertex set `C'` of vertices whose `(v, 0)` and `(v, 1)` entries in column `v` lie in
distinct node rectangles (`main.tex:93`). -/
private noncomputable def splitVertices {n r : ℕ} {G : SimpleGraph (Fin n)}
    {R : Fin r → Set (GraphRow G) × Set (GraphCol G)}
    (hR : IsDisjointOnePartition (graphMatrix G) R) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v ↦ nodeRectIdx hR v 0 ≠ nodeRectIdx hR v 1

/-- **Lower bound (`main.tex:93-101`):** `n + 4|E| + κ(G) ≤ χ₁(f_G)`. -/
public theorem le_onePartitionNumber_graphMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((n + 4 * Fintype.card (OrderedEdge G) + minVertexCoverSize G : ℕ) : ℕ∞) ≤
      onePartitionNumber (graphMatrix G) := by
  classical
  -- `onePartitionNumber (graphMatrix G)` is finite via the full cover `Finset.univ`.
  have hfin_le := onePartitionNumber_graphMatrix_le_of_isVertexCover G (C := Finset.univ) (by simp)
  obtain ⟨r₀, hr₀⟩ :=
    ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hfin_le)
  rw [← hr₀]
  -- Choose a size-`r₀` disjoint `1`-partition `R` maximizing `(splitVertices hR).card`
  -- (`main.tex:96-99`).
  obtain ⟨R₀, hR₀⟩ := onePartitionNumber_le_iff.mp hr₀.ge
  let scores : Finset ℕ := (Finset.range (n + 1)).filter fun s : ℕ ↦
    ∃ R : Fin r₀ → Set (GraphRow G) × Set (GraphCol G),
      ∃ hR : IsDisjointOnePartition (graphMatrix G) R, (splitVertices hR).card = s
  have hscores_ne : scores.Nonempty := by
    refine ⟨(splitVertices hR₀).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, R₀, hR₀, rfl⟩⟩
    have hle := (Finset.card_le_univ (splitVertices hR₀)).trans_eq (Fintype.card_fin n)
    omega
  let sMax := scores.max' hscores_ne
  have hsMax_mem := scores.max'_mem hscores_ne
  obtain ⟨_, R, hR, hsR⟩ := Finset.mem_filter.mp hsMax_mem
  have hmax_split : ∀ (R' : Fin r₀ → Set (GraphRow G) × Set (GraphCol G))
      (hR' : IsDisjointOnePartition (graphMatrix G) R'),
      (splitVertices hR').card ≤ (splitVertices hR).card := by
    intro R' hR'
    rw [hsR]
    refine scores.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, R', hR', rfl⟩)
    have hle := (Finset.card_le_univ (splitVertices hR')).trans_eq (Fintype.card_fin n)
    omega
  set C' : Finset (Fin n) := splitVertices hR
  let isNode (w : Fin r₀) : Prop := ∃ v b, nodeRectIdx hR v b = w
  -- Step 1: Node rectangles of distinct vertices are distinct.
  have hnode_vertex_inj : ∀ v₁ b₁ v₂ b₂,
      nodeRectIdx hR v₁ b₁ = nodeRectIdx hR v₂ b₂ → v₁ = v₂ := by
    intro v₁ b₁ v₂ b₂ heq
    have hm₁ := nodeRectIdx_mem hR v₁ b₁
    have hm₂ := nodeRectIdx_mem hR v₂ b₂
    rw [heq] at hm₁
    have h1 := (isDisjointOnePartition_iff.mp hR).1 _ _ hm₁.1 _ hm₂.2
    simpa using h1
  -- Step 2: Count node rectangles: `#{w | isNode w} = n + C'.card`.
  let nodeSet : Finset (Fin r₀) := Finset.univ.filter isNode
  have hnodeSet_card : nodeSet.card = n + C'.card := by
    have hbiU : nodeSet = Finset.univ.biUnion fun v : Fin n ↦
        ({nodeRectIdx hR v 0, nodeRectIdx hR v 1} : Finset (Fin r₀)) := by
      ext w
      simp only [nodeSet, mem_filter, mem_univ, true_and, isNode, mem_biUnion, mem_insert,
        mem_singleton]
      constructor
      · rintro ⟨v, b, rfl⟩
        fin_cases b <;> [exact ⟨v, Or.inl rfl⟩; exact ⟨v, Or.inr rfl⟩]
      · rintro ⟨v, rfl | rfl⟩
        · exact ⟨v, 0, rfl⟩
        · exact ⟨v, 1, rfl⟩
    rw [hbiU, Finset.card_biUnion]
    · have hsum :
          (∑ v : Fin n, ({nodeRectIdx hR v 0, nodeRectIdx hR v 1} : Finset (Fin r₀)).card) =
            ∑ v : Fin n, (1 + if v ∈ C' then 1 else 0) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ C'
        · have hne : nodeRectIdx hR v 0 ≠ nodeRectIdx hR v 1 := (Finset.mem_filter.mp hv).2
          simp [hv, Finset.card_pair hne]
        · have heq : nodeRectIdx hR v 0 = nodeRectIdx hR v 1 := by
            simpa [C', splitVertices] using hv
          simp [hv, heq]
      rw [hsum, Finset.sum_add_distrib]
      simp
    · intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
      simp only [mem_insert, mem_singleton] at hw₁ hw₂
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;>
        exact hnode_vertex_inj _ _ _ _ h
  -- Step 3: Shape of node rectangles (`v ∉ C'` touches NO edge columns; `v ∈ C'` has singleton
  -- row).
  have hnode_not_inC' : ∀ v ∉ C', ∀ b e c,
      Sum.inr (e, c) ∉ (R (nodeRectIdx hR v b)).2 := by
    intro v hv b e c hy
    have heq : nodeRectIdx hR v 0 = nodeRectIdx hR v 1 := by
      simpa [C', splitVertices] using hv
    have hm0 := (nodeRectIdx_mem hR v 0).1
    have hm1 := heq ▸ (nodeRectIdx_mem hR v 1).1
    have hy0 : Sum.inr (e, c) ∈ (R (nodeRectIdx hR v 0)).2 := by
      fin_cases b
      · exact hy
      · rwa [heq]
    exact not_both_vertex_rows_on_edgeCol v e c
      ⟨(isDisjointOnePartition_iff.mp hR).1 _ _ hm0 _ hy0,
        (isDisjointOnePartition_iff.mp hR).1 _ _ hm1 _ hy0⟩
  have hnode_inC'_row : ∀ v ∈ C', ∀ b x,
      x ∈ (R (nodeRectIdx hR v b)).1 → x = .inl (v, b) := by
    intro v hv b x hx
    have hne : nodeRectIdx hR v 0 ≠ nodeRectIdx hR v 1 := (Finset.mem_filter.mp hv).2
    have hy := (nodeRectIdx_mem hR v b).2
    have h1 := (isDisjointOnePartition_iff.mp hR).1 _ x hx (.inl v) hy
    rcases x with ⟨v', b'⟩ | ⟨e, er⟩
    · simp only [graphMatrix_inl_inl, decide_eq_true_eq] at h1
      subst h1
      by_cases hbb : b' = b
      · simp [hbb]
      · have hidx := (nodeRectIdx_eq_iff hR).mpr ⟨hx, hy⟩
        fin_cases b <;> fin_cases b' <;> simp_all
    · simp at h1
  have hnode_no_edgeRow : ∀ w ∈ nodeSet, ∀ e er, Sum.inr (e, er) ∉ (R w).1 := by
    intro w hw e er hx
    obtain ⟨v, b, rfl⟩ := (Finset.mem_filter.mp hw).2
    have h1 := (isDisjointOnePartition_iff.mp hR).1 _ (.inr (e,
      er)) hx (.inl v) (nodeRectIdx_mem hR v b).2
    simp at h1
  -- Step 4 (`main.tex:96-99` WLOG + minimality): no non-node rectangle `w ∉ nodeSet` covers `1`s
  -- in two distinct edge gadgets `e₁ ≠ e₂`!
  let touchesEdge (e : OrderedEdge G) (w : Fin r₀) : Prop :=
    w ∉ nodeSet ∧ ∃ x c, x ∈ (R w).1 ∧ Sum.inr (e, c) ∈ (R w).2
  have hdisj_edges : ∀ e₁ e₂ : OrderedEdge G, e₁ ≠ e₂ →
      ∀ w : Fin r₀, ¬(touchesEdge e₁ w ∧ touchesEdge e₂ w) := by
    rintro e₁ e₂ hne w ⟨⟨hwnode, x₁, c₁, hx₁, hy₁⟩, ⟨_, x₂, c₂, _, hy₂⟩⟩
    obtain ⟨v₀, b₀, rfl, hv₀₁, hv₀₂⟩ :=
      row_of_two_distinct_edges hne ((isDisjointOnePartition_iff.mp hR).1 w x₁ hx₁ _ hy₁)
        ((isDisjointOnePartition_iff.mp hR).1 w x₁ hx₁ _ hy₂)
    -- Every `x ∈ (R w).1` must equal `.inl (v₀, b₀)`.
    have hw_rows : ∀ x ∈ (R w).1, x = .inl (v₀, b₀) := by
      intro x hx
      obtain ⟨v, b, rfl, hv₁, hv₂⟩ :=
        row_of_two_distinct_edges hne ((isDisjointOnePartition_iff.mp hR).1 w x hx _ hy₁)
          ((isDisjointOnePartition_iff.mp hR).1 w x hx _ hy₂)
      have hvv : v = v₀ := unique_common_endpoint hne hv₁ hv₂ hv₀₁ hv₀₂
      subst hvv
      by_cases hbb : b = b₀
      · simp [hbb]
      · exfalso
        have h1a := (isDisjointOnePartition_iff.mp hR).1 w (.inl (v, b)) hx _ hy₁
        have h1b := (isDisjointOnePartition_iff.mp hR).1 w (.inl (v, b₀)) hx₁ _ hy₁
        fin_cases b <;> fin_cases b₀
        · exact absurd rfl hbb
        · exact not_both_vertex_rows_on_edgeCol v e₁ c₁ ⟨h1a, h1b⟩
        · exact not_both_vertex_rows_on_edgeCol v e₁ c₁ ⟨h1b, h1a⟩
        · exact absurd rfl hbb
    -- Also `(R w).2` contains NO vertex column `.inl u`.
    have hw_no_vcol : ∀ u : Fin n, Sum.inl u ∉ (R w).2 := by
      intro u hu
      have h1 := (isDisjointOnePartition_iff.mp hR).1 w (.inl (v₀, b₀)) hx₁ (.inl u) hu
      simp only [graphMatrix_inl_inl, decide_eq_true_eq] at h1
      subst h1
      exact hwnode (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀, b₀,
        (nodeRectIdx_eq_iff hR).mpr ⟨hx₁, hu⟩⟩)
    by_cases hv₀C : v₀ ∈ C'
    · -- `v₀ ∈ C'`: merge `R w` with `R (nodeRectIdx hR v₀ b₀)` to contradict minimality of `r₀`!
      let s := nodeRectIdx hR v₀ b₀
      have hsw : s ≠ w :=
        fun h ↦ hwnode (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀, b₀, rfl⟩)
      rcases r₀ with _ | m
      · exact s.elim0
      · obtain ⟨i_s, hi_s⟩ : ∃ i : Fin m, w.succAbove i = s := by
          rcases lt_or_gt_of_ne hsw with hlt | hgt
          · refine ⟨⟨s.val, by omega⟩, ?_⟩
            ext; simp [Fin.succAbove, hlt]
          · refine ⟨⟨s.val - 1, by omega⟩, ?_⟩
            rw [Fin.succAbove_of_le_castSucc]
            · ext; simp; omega
            · simp [Fin.le_def]; omega
        let R_small : Fin m → Set (GraphRow G) × Set (GraphCol G) := fun i ↦
          let u := w.succAbove i
          if u = s then ({.inl (v₀, b₀)}, (R s).2 ∪ (R w).2) else R u
        have hsmall : IsDisjointOnePartition (graphMatrix G) R_small := by
          refine isDisjointOnePartition_iff.mpr ⟨fun i x hx y hy ↦ ?_,
            fun i₁ i₂ x y h1x' h1y' h2x' h2y' ↦ ?_, fun x y hxy ↦ ?_⟩
          · dsimp only [R_small] at hx hy
            split_ifs at hx hy with hu
            · simp only [Set.mem_singleton_iff] at hx
              subst hx
              rcases hy with hys | hyw
              · exact (isDisjointOnePartition_iff.mp hR).1 s _ (nodeRectIdx_mem hR v₀ b₀).1 y hys
              · exact (isDisjointOnePartition_iff.mp hR).1 w _ hx₁ y hyw
            · exact (isDisjointOnePartition_iff.mp hR).1 _ x hx y hy
          · have map_orig : ∀ i, x ∈ (R_small i).1 → y ∈ (R_small i).2 →
                ∃ u : Fin (m + 1), (u = w → i = i_s) ∧ (u ≠ w → w.succAbove i = u) ∧
                  x ∈ (R u).1 ∧ y ∈ (R u).2 := by
              intro i hxi hyi
              dsimp only [R_small] at hxi hyi
              by_cases hu : w.succAbove i = s
              · simp only [hu, ↓reduceIte, Set.mem_singleton_iff] at hxi hyi
                have hi_eq : i = i_s := Fin.succAbove_right_injective (hu.trans hi_s.symm)
                rcases hyi with hys | hyw
                · exact ⟨s, fun h ↦ absurd h hsw, fun _ ↦ hu,
                    hxi ▸ (nodeRectIdx_mem hR v₀ b₀).1, hys⟩
                · exact ⟨w, fun _ ↦ hi_eq, fun h ↦ absurd rfl h, hxi ▸ hx₁, hyw⟩
              · simp only [hu, ↓reduceIte] at hxi hyi
                exact ⟨_, fun h ↦ absurd h (Fin.succAbove_ne w i), fun _ ↦ rfl, hxi, hyi⟩
            obtain ⟨u₁, h₁w, h₁nw, hxu₁, hyu₁⟩ := map_orig i₁ h1x' h1y'
            obtain ⟨u₂, h₂w, h₂nw, hxu₂, hyu₂⟩ := map_orig i₂ h2x' h2y'
            have hueq : u₁ = u₂ :=
              (isDisjointOnePartition_iff.mp hR).2.1 u₁ u₂ x y hxu₁ hyu₁ hxu₂ hyu₂
            subst hueq
            by_cases huw : u₁ = w
            · exact (h₁w huw).trans (h₂w huw).symm
            · exact Fin.succAbove_right_injective ((h₁nw huw).trans (h₂nw huw).symm)
          · obtain ⟨u, hxu, hyu⟩ := (isDisjointOnePartition_iff.mp hR).2.2 x y hxy
            by_cases huw : u = w
            · subst u
              refine ⟨i_s, ?_⟩
              dsimp only [R_small]
              simp only [hi_s, ↓reduceIte]
              exact ⟨hw_rows x hxu, Or.inr hyu⟩
            · obtain ⟨i, hi⟩ : ∃ i : Fin m, w.succAbove i = u := by
                rcases lt_or_gt_of_ne huw with hlt | hgt
                · refine ⟨⟨u.val, by omega⟩, ?_⟩; ext; simp [Fin.succAbove, hlt]
                · refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
                  rw [Fin.succAbove_of_le_castSucc]
                  · ext; simp; omega
                  · simp [Fin.le_def]; omega
              refine ⟨i, ?_⟩
              dsimp only [R_small]
              rw [hi]
              by_cases hus : u = s
              · subst hus
                simp only [↓reduceIte]
                exact ⟨hnode_inC'_row v₀ hv₀C b₀ x hxu, Or.inl hyu⟩
              · simp only [hus, ↓reduceIte]
                exact ⟨hxu, hyu⟩
        have hle_small : onePartitionNumber (graphMatrix G) ≤ (m : ℕ) :=
          onePartitionNumber_le_iff.mpr ⟨R_small, hsmall⟩
        rw [← hr₀] at hle_small
        have : m + 1 ≤ m := by exact_mod_cast hle_small
        omega
    · -- `v₀ ∉ C'` (`main.tex:98`): move `((v₀, b₀), v₀)` from `R s` into `R w`!
      let s := nodeRectIdx hR v₀ b₀
      have hs01 : nodeRectIdx hR v₀ 0 = nodeRectIdx hR v₀ 1 := by
        simpa [C', splitVertices] using hv₀C
      have hsw : s ≠ w :=
        fun h ↦ hwnode (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀, b₀, rfl⟩)
      -- Characterize `R s`: `(R s).2 = {.inl v₀}` and `(R s).1 = {.inl (v₀, 0), .inl (v₀, 1)}`.
      have hs_cols : ∀ y ∈ (R s).2, y = .inl v₀ := by
        intro y hy
        rcases y with u | ⟨e, c⟩
        · have h1 := (isDisjointOnePartition_iff.mp hR).1 s _
            (nodeRectIdx_mem hR v₀ b₀).1 (.inl u) hy
          simp only [graphMatrix_inl_inl, decide_eq_true_eq] at h1
          simp [h1]
        · exact absurd hy (hnode_not_inC' v₀ hv₀C b₀ e c)
      have hs_rows : ∀ x ∈ (R s).1, x = .inl (v₀, 0) ∨ x = .inl (v₀, 1) := by
        intro x hx
        have h1 := (isDisjointOnePartition_iff.mp hR).1 s x hx (.inl v₀)
          (nodeRectIdx_mem hR v₀ b₀).2
        rcases x with ⟨u, b⟩ | ⟨e, er⟩
        · simp only [graphMatrix_inl_inl, decide_eq_true_eq] at h1
          subst h1
          fin_cases b <;> simp
        · simp at h1
      let bOther : Fin 2 := 1 - b₀
      have hbOther_ne : bOther ≠ b₀ := by fin_cases b₀ <;> decide
      let R' : Fin r₀ → Set (GraphRow G) × Set (GraphCol G) := fun u ↦
        if u = s then ({.inl (v₀, bOther)}, {.inl v₀})
        else if u = w then ({.inl (v₀, b₀)}, (R w).2 ∪ {.inl v₀})
        else R u
      have hR' : IsDisjointOnePartition (graphMatrix G) R' := by
        refine isDisjointOnePartition_iff.mpr ⟨fun u x hx y hy ↦ ?_,
          fun u₁ u₂ x y h1x' h1y' h2x' h2y' ↦ ?_, fun x y hxy ↦ ?_⟩
        · dsimp only [R'] at hx hy
          split_ifs at hx hy with hus huw
          · simp only [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; simp
          · simp only [Set.mem_singleton_iff, Set.mem_union] at hx hy
            subst hx
            rcases hy with hyw | rfl
            · exact (isDisjointOnePartition_iff.mp hR).1 w _ hx₁ y hyw
            · simp
          · exact (isDisjointOnePartition_iff.mp hR).1 u x hx y hy
        · -- Map `(u, x, y)` in `R'` back to unique owner in `R` unless `(x, y) = ((v₀, b₀), v₀)`.
          by_cases hspecial : x = .inl (v₀, b₀) ∧ y = .inl v₀
          · obtain ⟨rfl, rfl⟩ := hspecial
            have h_only_w : ∀ u, Sum.inl (v₀, b₀) ∈ (R' u).1 → Sum.inl v₀ ∈ (R' u).2 → u = w := by
              intro u hxu hyu
              dsimp only [R'] at hxu hyu
              split_ifs at hxu hyu with hus huw
              · simp only [Set.mem_singleton_iff, Sum.inl.injEq, Prod.mk.injEq] at hxu
                exact absurd hxu.2.symm hbOther_ne
              · exact huw
              · have := (nodeRectIdx_eq_iff hR).mpr ⟨hxu, hyu⟩
                exact absurd this.symm hus
            exact (h_only_w u₁ h1x' h1y').trans (h_only_w u₂ h2x' h2y').symm
          · have orig_mem : ∀ u, x ∈ (R' u).1 → y ∈ (R' u).2 → x ∈ (R u).1 ∧ y ∈ (R u).2 := by
              intro u hxu hyu
              dsimp only [R'] at hxu hyu
              split_ifs at hxu hyu with hus huw
              · subst hus
                simp only [Set.mem_singleton_iff] at hxu hyu
                subst hxu; subst hyu
                have hidx : nodeRectIdx hR v₀ bOther = s := by
                  fin_cases b₀ <;> simp [s, bOther, hs01]
                exact hidx ▸ nodeRectIdx_mem hR v₀ bOther
              · subst huw
                simp only [Set.mem_singleton_iff, Set.mem_union] at hxu hyu
                rcases hyu with hyw | hy0
                · exact ⟨hxu ▸ hx₁, hyw⟩
                · exact absurd ⟨hxu, hy0⟩ hspecial
              · exact ⟨hxu, hyu⟩
            obtain ⟨h1x, h1y⟩ := orig_mem u₁ h1x' h1y'
            obtain ⟨h2x, h2y⟩ := orig_mem u₂ h2x' h2y'
            exact (isDisjointOnePartition_iff.mp hR).2.1 u₁ u₂ x y h1x h1y h2x h2y
        · obtain ⟨u, hxu, hyu⟩ := (isDisjointOnePartition_iff.mp hR).2.2 x y hxy
          by_cases hus : u = s
          · subst u
            have hy_eq := hs_cols y hyu
            subst hy_eq
            rcases hs_rows x hxu with rfl | rfl
            · fin_cases b₀
              · exact ⟨w, by simp [R', hsw.symm]⟩
              · exact ⟨s, by simp [R', bOther]⟩
            · fin_cases b₀
              · exact ⟨s, by simp [R', bOther]⟩
              · exact ⟨w, by simp [R', hsw.symm]⟩
          · by_cases huw : u = w
            · subst u
              exact ⟨w, by simp [R', hsw.symm, hw_rows x hxu, hyu]⟩
            · exact ⟨u, by simp [R', hus, huw, hxu, hyu]⟩
      -- Show `C' ⊂ splitVertices hR'`, contradicting `hmax_split`!
      have hsub : C' ⊆ splitVertices hR' := by
        intro u hu
        have huv₀ : u ≠ v₀ := fun h ↦ hv₀C (h ▸ hu)
        have hne_u : nodeRectIdx hR u 0 ≠ nodeRectIdx hR u 1 := (Finset.mem_filter.mp hu).2
        have hsame : ∀ b : Fin 2, nodeRectIdx hR' u b = nodeRectIdx hR u b := by
          intro b
          have hm := nodeRectIdx_mem hR u b
          have hns : nodeRectIdx hR u b ≠ s := fun h ↦
            huv₀ (hnode_vertex_inj u b v₀ b₀ h)
          have hnw : nodeRectIdx hR u b ≠ w := fun h ↦
            hw_no_vcol u (h ▸ hm.2)
          exact (nodeRectIdx_eq_iff hR').mpr (by simp [R', hns, hnw, hm.1, hm.2])
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hsame 0, hsame 1]⟩
      have hv₀_in : v₀ ∈ splitVertices hR' := by
        have h_b₀ : nodeRectIdx hR' v₀ b₀ = w :=
          (nodeRectIdx_eq_iff hR').mpr (by simp [R', hsw.symm])
        have h_other : nodeRectIdx hR' v₀ bOther = s :=
          (nodeRectIdx_eq_iff hR').mpr (by simp [R'])
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Fin.eq_zero_or_eq_succ b₀ with rfl | ⟨j, rfl⟩
        · have hb1 : bOther = 1 := rfl
          rw [hb1] at h_other
          rw [h_b₀, h_other]
          exact hsw.symm
        · have hj0 : j = 0 := Subsingleton.elim j 0
          subst hj0
          have hb0 : bOther = 0 := rfl
          have h1eq : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
          rw [hb0] at h_other
          rw [h1eq] at h_b₀
          change nodeRectIdx hR' v₀ 0 ≠ nodeRectIdx hR' v₀ 1
          rw [h_other, h_b₀]
          exact hsw
      have hlt_card : C'.card < (splitVertices hR').card :=
        Finset.card_lt_card ⟨hsub, fun h ↦ hv₀C (h hv₀_in)⟩
      exact absurd (hmax_split R' hR') (not_le.mpr hlt_card)
  -- Step 5: Lower bound edge sets `M_e := Finset.univ.filter (touchesEdge e)`.
  let M (e : OrderedEdge G) : Finset (Fin r₀) := Finset.univ.filter (touchesEdge e)
  let E₁ : Finset (OrderedEdge G) := Finset.univ.filter fun e ↦ e.fst ∉ C' ∧ e.snd ∉ C'
  let E₂ : Finset (OrderedEdge G) := Finset.univ.filter fun e ↦ ¬(e.fst ∉ C' ∧ e.snd ∉ C')
  have hM_E₁ : ∀ e ∈ E₁, 5 ≤ (M e).card := by
    intro e he
    obtain ⟨hfst, hsnd⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨hS5, hcard5⟩ := isFoolingSet_edgeFoolingSet5 e
    rw [← hcard5, ← Fintype.card_coe (M e)]
    refine hS5.card_le_cover (fun w : M e ↦ (R w.val).1) (fun w : M e ↦ (R w.val).2)
      (fun w x hx y hy ↦ (isDisjointOnePartition_iff.mp hR).1 w.val x hx y hy) fun q hq ↦ ?_
    obtain ⟨w, hxw, hyw⟩ := (isDisjointOnePartition_iff.mp hR).2.2 q.1 q.2 (hS5.1 q hq)
    -- Show `w ∉ nodeSet`!
    have hwnot : w ∉ nodeSet := by
      intro hwn
      obtain ⟨v, b, rfl⟩ := (Finset.mem_filter.mp hwn).2
      simp only [edgeFoolingSet5, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · by_cases hvC : v ∈ C'
        · have heq := (Prod.mk.inj (Sum.inl.inj (hnode_inC'_row v hvC b _ hxw))).1
          exact hfst (heq ▸ hvC)
        · exact hnode_not_inC' v hvC b e 0 hyw
      · by_cases hvC : v ∈ C'
        · have heq := (Prod.mk.inj (Sum.inl.inj (hnode_inC'_row v hvC b _ hxw))).1
          exact hfst (heq ▸ hvC)
        · exact hnode_not_inC' v hvC b e 1 hyw
      · by_cases hvC : v ∈ C'
        · have heq := (Prod.mk.inj (Sum.inl.inj (hnode_inC'_row v hvC b _ hxw))).1
          exact hsnd (heq ▸ hvC)
        · exact hnode_not_inC' v hvC b e 2 hyw
      · by_cases hvC : v ∈ C'
        · have heq := (Prod.mk.inj (Sum.inl.inj (hnode_inC'_row v hvC b _ hxw))).1
          exact hsnd (heq ▸ hvC)
        · exact hnode_not_inC' v hvC b e 3 hyw
      · exact hnode_no_edgeRow _ hwn e 0 hxw
    have hcol : ∃ c, q.2 = .inr (e, c) := by
      simp only [edgeFoolingSet5, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := hcol
    refine ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnot, q.1, c, hxw, hc ▸ hyw⟩⟩, hxw, hyw⟩
  have hM_E₂ : ∀ e ∈ E₂, 4 ≤ (M e).card := by
    intro e _
    obtain ⟨hS4, hcard4⟩ := isFoolingSet_edgeBottomFoolingSet4 e
    rw [← hcard4, ← Fintype.card_coe (M e)]
    refine hS4.card_le_cover (fun w : M e ↦ (R w.val).1) (fun w : M e ↦ (R w.val).2)
      (fun w x hx y hy ↦ (isDisjointOnePartition_iff.mp hR).1 w.val x hx y hy) fun q hq ↦ ?_
    obtain ⟨w, hxw, hyw⟩ := (isDisjointOnePartition_iff.mp hR).2.2 q.1 q.2 (hS4.1 q hq)
    have hwnot : w ∉ nodeSet := by
      intro hwn
      simp only [edgeBottomFoolingSet4, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact hnode_no_edgeRow w hwn e _ hxw
    have hcol : ∃ c, q.2 = .inr (e, c) := by
      simp only [edgeBottomFoolingSet4, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := hcol
    refine ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnot, q.1, c, hxw, hc ▸ hyw⟩⟩, hxw, hyw⟩
  -- Step 6: Sum disjoint subsets in `Fin r₀` and construct vertex cover `C' ∪ E₁.image fst`.
  have hdisj_node_M : Disjoint nodeSet (Finset.univ.biUnion M) := by
    refine Finset.disjoint_left.mpr fun w hwn hwb ↦ ?_
    obtain ⟨e, _, hwe⟩ := Finset.mem_biUnion.mp hwb
    exact (Finset.mem_filter.mp hwe).2.1 hwn
  have hcard_biU : (Finset.univ.biUnion M).card = ∑ e : OrderedEdge G, (M e).card := by
    refine Finset.card_biUnion fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    exact hdisj_edges e₁ e₂ hne w ⟨(Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2⟩
  have htotal_le : nodeSet.card + ∑ e : OrderedEdge G, (M e).card ≤ r₀ := by
    calc nodeSet.card + ∑ e : OrderedEdge G, (M e).card
        = (nodeSet ∪ Finset.univ.biUnion M).card := by
          rw [Finset.card_union_of_disjoint hdisj_node_M, hcard_biU]
      _ ≤ (Finset.univ : Finset (Fin r₀)).card := Finset.card_le_univ _
      _ = r₀ := Fintype.card_fin r₀
  have hsplit_E : (∑ e : OrderedEdge G, (M e).card) ≥ 5 * E₁.card + 4 * E₂.card := by
    have hunion : E₁ ∪ E₂ = Finset.univ := by
      ext e; simp [E₁, E₂]; tauto
    have hdisjE : Disjoint E₁ E₂ :=
      Finset.disjoint_left.mpr fun e h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← hunion, Finset.sum_union hdisjE]
    have h1 : 5 * E₁.card ≤ ∑ e ∈ E₁, (M e).card := by
      simpa [mul_comm] using Finset.card_nsmul_le_sum E₁ _ 5 hM_E₁
    have h2 : 4 * E₂.card ≤ ∑ e ∈ E₂, (M e).card := by
      simpa [mul_comm] using Finset.card_nsmul_le_sum E₂ _ 4 hM_E₂
    omega
  have hcard_E : E₁.card + E₂.card = Fintype.card (OrderedEdge G) := by
    have hunion : E₁ ∪ E₂ = Finset.univ := by ext e; simp [E₁, E₂]; tauto
    have hdisjE : Disjoint E₁ E₂ :=
      Finset.disjoint_left.mpr fun e h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisjE, hunion, Finset.card_univ]
  -- Extend `C'` to a vertex cover `C'' := C' ∪ E₁.image OrderedEdge.fst` (`main.tex:100-101`).
  let C'' : Finset (Fin n) := C' ∪ E₁.image OrderedEdge.fst
  have hC''_vc : G.IsVertexCover (C'' : Set (Fin n)) := by
    refine isVertexCover_coe_iff.mpr fun e ↦ ?_
    by_cases he : e.fst ∉ C' ∧ e.snd ∉ C'
    · exact Or.inl (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩))
    · simp only [not_and_or, not_not] at he
      exact he.imp (Finset.mem_union_left _) (Finset.mem_union_left _)
  have hvc_le : minVertexCoverSize G ≤ C'.card + E₁.card := by
    have hle_enat := hC''_vc.vertexCoverNum_le
    rw [Set.encard_coe_eq_coe_finsetCard] at hle_enat
    have h1 : minVertexCoverSize G ≤ C''.card := by
      rw [minVertexCoverSize_eq]
      exact ENat.toNat_le_of_le_natCast hle_enat
    have h2 : C''.card ≤ C'.card + E₁.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact h1.trans h2
  exact_mod_cast (by omega :
    n + 4 * Fintype.card (OrderedEdge G) + minVertexCoverSize G ≤ r₀)

/-- **Jiang–Ravikumar Theorem (`main.tex:60-62, 76-101`):**
for every finite simple graph `G : SimpleGraph (Fin n)`,
`χ₁(f_G) = n + 4|E| + κ(G)`. -/
public theorem onePartitionNumber_graphMatrix_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    onePartitionNumber (graphMatrix G) =
      (n + 4 * Fintype.card (OrderedEdge G) + minVertexCoverSize G : ℕ) := by
  apply le_antisymm
  · obtain ⟨C, hC_vc, hC_card⟩ := exists_minVertexCover_finset G
    exact hC_card ▸ onePartitionNumber_graphMatrix_le_of_isVertexCover G hC_vc
  · exact le_onePartitionNumber_graphMatrix G

/-! ### Padded `1`-partition identities (`main.tex:155-158`) -/

/-- Padding arithmetic bounds: `n + 2|E| + k ≤ 2^ℓ` and `2|E| ≤ 2^ℓ` (`main.tex:144`). -/
public theorem le_two_pow_padExp (n numEdges k : ℕ) :
    n + 2 * numEdges + k ≤ 2 ^ padExp n numEdges k ∧
      2 * numEdges ≤ 2 ^ padExp n numEdges k := by
  have h : n + 2 * numEdges + k ≤ 2 ^ padExp n numEdges k :=
    Nat.le_pow_clog Nat.one_lt_two (n + 2 * numEdges + k)
  exact ⟨h, by omega⟩

/-- Additivity `χ₁(f_G') = χ₁(f_G) + d` (`main.tex:155`). -/
public theorem onePartitionNumber_paddedGraphMatrix_eq_add {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) :
    onePartitionNumber (paddedGraphMatrix G k) =
      onePartitionNumber (graphMatrix G) + padDim n (Fintype.card (OrderedEdge G)) k := by
  rw [paddedGraphMatrix_eq_directSum, onePartitionNumber_directSum,
    onePartitionNumber_identityMatrix]

/-- Exact `ℕ` form of `χ₁(f_G') = 2^(ℓ + 1) + κ(G) - k` (`main.tex:157`):
`χ₁(f_G') = (2^(ℓ + 1) + κ(G) - k : ℕ)` and `χ₁(f_G') + k = 2^(ℓ + 1) + κ(G)`. -/
public theorem onePartitionNumber_paddedGraphMatrix_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) :
    onePartitionNumber (paddedGraphMatrix G k) =
      ((2 ^ (padExp n (Fintype.card (OrderedEdge G)) k + 1) + minVertexCoverSize G - k : ℕ) :
        ℕ∞) ∧
    (onePartitionNumber (paddedGraphMatrix G k)).toNat + k =
      2 ^ (padExp n (Fintype.card (OrderedEdge G)) k + 1) + minVertexCoverSize G := by
  let m := Fintype.card (OrderedEdge G)
  have hd_add := padDim_eq_add n m k
  have hl_eq := add_padLeft_eq_two_pow n m k
  have hr_eq := two_mul_add_padRight_eq_two_pow n m k
  have hpow : 2 ^ (padExp n m k + 1) = 2 ^ padExp n m k * 2 :=
    Nat.pow_succ 2 (padExp n m k)
  have hval : n + 4 * m + minVertexCoverSize G + padDim n m k =
      2 ^ (padExp n m k + 1) + minVertexCoverSize G - k := by
    omega
  have hadd : (2 ^ (padExp n m k + 1) + minVertexCoverSize G - k) + k =
      2 ^ (padExp n m k + 1) + minVertexCoverSize G := by
    omega
  rw [onePartitionNumber_paddedGraphMatrix_eq_add, onePartitionNumber_graphMatrix_eq]
  refine ⟨?_, ?_⟩
  · exact_mod_cast hval
  · rw [← Nat.cast_add, ENat.toNat_natCast, hval, hadd]

end Papers.arxiv_2507_10426
