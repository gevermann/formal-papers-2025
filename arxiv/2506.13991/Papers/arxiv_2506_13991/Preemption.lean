module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Krapivensky, "glass: ordered set
   data structure for client-side order books", arXiv:2506.13991,
   https://arxiv.org/abs/2506.13991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13991.OrderedSet
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith

/-!
# Preemption Principle, Tree Restructuring, Counterexamples, and Sharp Repair

Formalization of Section 4.5 (`main.tex:400-680`) of Viktor Krapivensky, *"glass: ordered set
data structure for client-side order books"* (`arXiv:2506.13991`).

By parameterizing over an arbitrary `[LinearOrder α]`, both min-orderbooks (`π₁ ◁ π₂ ↔ π₁ < π₂`,
`∞̂ = ⊤`) and max-orderbooks (instantiated on `OrderDual α`, where `π₁ ◁ π₂ ↔ π₁ > π₂` and
`∞̂ = ⊤` in `WithTop (OrderDual α)`) are treated uniformly.

## Main definitions

* `Papers.arxiv_2506_13991.PreemptedState`: state `(maxSize, glass, overflow, thres)` modeling
  `(S, Γ, χ, π_thres)`.
* `Papers.arxiv_2506_13991.PreemptedState.literalInsert`, `obErase`, `obFind`:
  literal translations of Procedures `ob-insert`, `ob-erase`, `ob-find` (`main.tex:551-605`).
* `Papers.arxiv_2506_13991.PreemptedState.Valid`: partition and size invariant.
* `Papers.arxiv_2506_13991.PreemptedState.obInit`, `obInsert`, `obErase`, `obFind`,
  `obRestructure`, `obBest`, `obNextBestAfter`: repaired preemption and tree-restructuring
  procedures preserving `Valid` and exact `OrderedMap` semantics.

## Main results

* `Papers.arxiv_2506_13991.PreemptedState.literalObInsert_breaks_find_and_erase`: concrete
  counterexample (`S = 2`, keys `10, 20, 15`) showing that the literal `ob-insert` (`main.tex:564`)
  breaks `ob-find`, `ob-erase`, and `ob-next-best-after` whenever a key better than `max(Γ)`
  arrives at full capacity.
* `Papers.arxiv_2506_13991.PreemptedState.obErase_threshold_not_iff_overflow_nonempty`:
  concrete counterexample refuting the parenthetical equivalence `π_thres ≠ ∞̂ ↔ χ ≠ ∅`
  (`main.tex:507`) after erasing the last preempted key.
* `Papers.arxiv_2506_13991.PreemptedState.obInsert_valid`, `obInsert_combinedMap`,
  `obErase_valid`, `obErase_combinedMap`, `obRestructure_valid`, `obRestructure_combinedMap`:
  the repaired procedures preserve `Valid` and implement exact `OrderedMap` semantics.
* `Papers.arxiv_2506_13991.PreemptedState.obBest_spec`,
  `Papers.arxiv_2506_13991.PreemptedState.obNextBestAfter_spec`: full correctness of
  `ob-best` and `ob-next-best-after` (for queries within the best `B < S` prices), proving
  `n_unpreempt = S - σ > 0` (`main.tex:514-520`) and no exceptional situation on retry
  (`main.tex:531`).
-/

public section

namespace Papers.arxiv_2506_13991

/-- State of a preempted order book (`main.tex:465-487, 536-679`):
maximum `glass` capacity `maxSize = S`, in-trie map `glass = Γ`, overflow hash table `overflow = χ`,
and preemption threshold `thres = π_thres ∈ WithTop α` (with `⊤` representing `∞̂`). -/
@[ext]
structure PreemptedState (α : Type*) (β : Type*) where
  /-- Maximum allowed size `S` of the in-trie `glass`. -/
  maxSize : ℕ
  /-- In-trie ordered map `Γ`. -/
  glass : OrderedMap α β
  /-- Preempted overflow hash table `χ`. -/
  overflow : OrderedMap α β
  /-- Preemption threshold `π_thres` (`⊤` represents `∞̂`). -/
  thres : WithTop α

namespace PreemptedState

section LiteralProcedures

variable {α β : Type*} [LinearOrder α]

/-- Procedure `ob-init()` (`main.tex:536-549`): initializes empty `Γ`, empty `χ`, and
`π_thres = ∞̂`. -/
def obInit (S : ℕ) : PreemptedState α β where
  maxSize := S
  glass := OrderedMap.empty
  overflow := OrderedMap.empty
  thres := ⊤

/-- Literal Procedure `ob-insert(π, a)` from `main.tex:551-571`. -/
def literalInsert (st : PreemptedState α β) (π : α) (a : β) : PreemptedState α β :=
  if (π : WithTop α) < st.thres then
    if st.glass.size < st.maxSize then
      { st with glass := st.glass.insert π a }
    else
      { st with overflow := st.overflow.insert π a, thres := (π : WithTop α) }
  else
    { st with overflow := st.overflow.insert π a }

/-- Procedure `ob-erase(π)` (`main.tex:573-588`). -/
def obErase (st : PreemptedState α β) (π : α) : PreemptedState α β :=
  if (π : WithTop α) < st.thres then
    { st with glass := st.glass.erase π }
  else
    { st with overflow := st.overflow.erase π }

/-- Procedure `ob-find(π)` (`main.tex:590-605`). -/
def obFind (st : PreemptedState α β) (π : α) : Option β :=
  if (π : WithTop α) < st.thres then
    st.glass.find π
  else
    st.overflow.find π

private theorem literalInsert_10_20 :
    let st0 : PreemptedState ℕ ℤ := obInit 2
    let st1 := st0.literalInsert 10 1
    let st2 := st1.literalInsert 20 2
    st2 = PreemptedState.mk 2 ((OrderedMap.empty.insert 10 1).insert 20 2) OrderedMap.empty ⊤ ∧
    st2.glass.size = 2 := by
  intro st0 st1 st2
  have hst1_eq : st1 =
      PreemptedState.mk 2 (OrderedMap.empty.insert 10 1) OrderedMap.empty ⊤ := by
    simp [st1, st0, obInit, literalInsert]
  have hst1_sz : (OrderedMap.empty.insert (10 : ℕ) (1 : ℤ)).size = 1 := by
    rw [OrderedMap.size_insert_of_not_mem (by simp), OrderedMap.size_empty]
  have hst2_eq : st2 =
      PreemptedState.mk 2 ((OrderedMap.empty.insert 10 1).insert 20 2) OrderedMap.empty ⊤ := by
    rw [show st2 = st1.literalInsert 20 2 from rfl, literalInsert, hst1_eq]
    simp [hst1_sz]
  have h20_not1 : (20 : ℕ) ∉ (OrderedMap.empty.insert (10 : ℕ) (1 : ℤ)).dom := by
    simp [OrderedMap.dom_insert]
  have hst2_sz : st2.glass.size = 2 := by
    rw [hst2_eq, OrderedMap.size_insert_of_not_mem h20_not1, hst1_sz]
  exact ⟨hst2_eq, hst2_sz⟩

/-- Counterexample to the literal `ob-insert` (`main.tex:488-493, 551-571`):
for `S = 2` on a min-orderbook, inserting `10`, `20`, `15` leaves `20 ∈ glass.dom` while setting
`thres = 15`, so `obFind 20 = none` (missing an inserted key), `obErase 20` fails to remove `20`
from `glass`, and `glass.nextKey 10 = some 20` skips the strictly better key `15 ∈ overflow.dom`. -/
theorem literalObInsert_breaks_find_and_erase :
    let st0 : PreemptedState ℕ ℤ := obInit 2
    let st1 := st0.literalInsert 10 1
    let st2 := st1.literalInsert 20 2
    let st3 := st2.literalInsert 15 3
    20 ∈ st3.glass.dom ∧
    15 ∈ st3.overflow.dom ∧
    st3.obFind 20 = none ∧
    20 ∈ (st3.obErase 20).glass.dom ∧
    st3.glass.nextKey 10 = some 20 := by
  intro st0 st1 st2 st3
  have hst2_eq : st2 =
      PreemptedState.mk 2 ((OrderedMap.empty.insert 10 1).insert 20 2) OrderedMap.empty ⊤ :=
    literalInsert_10_20.1
  have hst2_sz : st2.glass.size = 2 := literalInsert_10_20.2
  have hst3_eq : st3 =
      PreemptedState.mk 2 ((OrderedMap.empty.insert 10 1).insert 20 2)
        (OrderedMap.empty.insert 15 3) (15 : WithTop ℕ) := by
    have hnot_sz : ¬ ((OrderedMap.empty.insert (10 : ℕ) (1 : ℤ)).insert 20 2).size < 2 := by
      have : ¬ st2.glass.size < 2 := by omega
      simpa [hst2_eq] using this
    rw [show st3 = st2.literalInsert 15 3 from rfl, literalInsert, hst2_eq]
    simp [hnot_sz]
  have hnotlt : ¬ (((20 : ℕ) : WithTop ℕ) < st3.thres) := by
    rw [hst3_eq]
    decide
  have h20_in : 20 ∈ st3.glass.dom := by
    rw [hst3_eq, OrderedMap.dom_insert]
    simp
  have h15_in : 15 ∈ st3.overflow.dom := by
    rw [hst3_eq, OrderedMap.dom_insert]
    simp
  have hfind20 : st3.obFind 20 = none := by
    unfold obFind
    split_ifs with h
    · exact False.elim (hnotlt h)
    · rw [hst3_eq]
      exact (OrderedMap.find_insert_ne OrderedMap.empty (by decide : (20 : ℕ) ≠ 15) 3).trans
        (OrderedMap.find_empty 20)
  have herase20 : 20 ∈ (st3.obErase 20).glass.dom := by
    unfold obErase
    split_ifs with h
    · exact False.elim (hnotlt h)
    · exact h20_in
  have hnext10 : st3.glass.nextKey 10 = some 20 := by
    rw [OrderedMap.nextKey_eq_some_iff]
    refine ⟨h20_in, by decide, fun b hb h10b ↦ ?_⟩
    rw [hst3_eq, OrderedMap.dom_insert, OrderedMap.dom_insert] at hb
    simp only [OrderedMap.dom_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at hb
    omega
  exact ⟨h20_in, h15_in, hfind20, herase20, hnext10⟩

/-- Counterexample to the parenthetical equivalence `π_thres ≠ ∞̂ ↔ χ ≠ ∅` (`main.tex:507`):
inserting `10, 20, 30` into a capacity-`2` order book sets `π_thres = 30` and `χ = {30}`;
subsequently erasing `30` via `obErase` empties `χ` while leaving `π_thres = 30 ≠ ⊤`. -/
theorem obErase_threshold_not_iff_overflow_nonempty :
    let st0 : PreemptedState ℕ ℤ := obInit 2
    let st1 := st0.literalInsert 10 1
    let st2 := st1.literalInsert 20 2
    let st3 := st2.literalInsert 30 3
    let st4 := st3.obErase 30
    st4.overflow.dom = ∅ ∧ st4.thres ≠ ⊤ := by
  intro st0 st1 st2 st3 st4
  have hst2_eq : st2 =
      PreemptedState.mk 2 ((OrderedMap.empty.insert 10 1).insert 20 2) OrderedMap.empty ⊤ :=
    literalInsert_10_20.1
  have hst2_sz : st2.glass.size = 2 := literalInsert_10_20.2
  have hst3_eq : st3 =
      PreemptedState.mk 2 ((OrderedMap.empty.insert 10 1).insert 20 2)
        (OrderedMap.empty.insert 30 3) (30 : WithTop ℕ) := by
    have hnot_sz : ¬ ((OrderedMap.empty.insert (10 : ℕ) (1 : ℤ)).insert 20 2).size < 2 := by
      have : ¬ st2.glass.size < 2 := by omega
      simpa [hst2_eq] using this
    rw [show st3 = st2.literalInsert 30 3 from rfl, literalInsert, hst2_eq]
    simp [hnot_sz]
  have hnotlt : ¬ (((30 : ℕ) : WithTop ℕ) < st3.thres) := by
    rw [hst3_eq]
    exact lt_irrefl _
  refine ⟨?_, ?_⟩
  · change (st3.obErase 30).overflow.dom = ∅
    unfold obErase
    split_ifs with h
    · exact False.elim (hnotlt h)
    · rw [hst3_eq]
      simp [OrderedMap.dom_erase, OrderedMap.dom_insert]
  · change (st3.obErase 30).thres ≠ ⊤
    unfold obErase
    split_ifs with h
    · exact False.elim (hnotlt h)
    · rw [hst3_eq]
      exact WithTop.coe_ne_top

end LiteralProcedures

section RepairedPreemption

variable {α β : Type*} [LinearOrder α]

/-- Partition and capacity invariant for a preempted order book (`main.tex:465-532`):
1. `st.glass.size ≤ st.maxSize`;
2. every key in `st.glass` is strictly better than `st.thres`;
3. every key in `st.overflow` is at least as bad as `st.thres`;
4. whenever `st.overflow` is non-empty, `st.thres ≠ ⊤`. -/
structure Valid (st : PreemptedState α β) : Prop where
  /-- In-trie size never exceeds `maxSize`. -/
  size_le : st.glass.size ≤ st.maxSize
  /-- Every key in `glass` is strictly better than `thres`. -/
  glass_lt : ∀ g ∈ st.glass.dom, (g : WithTop α) < st.thres
  /-- Every key in `overflow` is no better than `thres`. -/
  overflow_ge : ∀ h ∈ st.overflow.dom, st.thres ≤ (h : WithTop α)
  /-- Non-empty overflow implies a finite preemption threshold. -/
  overflow_nonempty_imp : st.overflow.dom.Nonempty → st.thres ≠ ⊤

/-- Under `Valid st`, the domains of `glass` and `overflow` are disjoint. -/
theorem Valid.disjoint {st : PreemptedState α β} (hv : st.Valid) :
    Disjoint st.glass.dom st.overflow.dom := by
  rw [Finset.disjoint_left]
  intro k hkg hko
  have h1 := hv.glass_lt k hkg
  have h2 := hv.overflow_ge k hko
  exact not_lt_of_ge h2 h1

/-- The logical combined ordered map represented by a valid `PreemptedState`. -/
def combinedMap (st : PreemptedState α β) (hv : st.Valid) : OrderedMap α β where
  dom := st.glass.dom ∪ st.overflow.dom
  lookup := st.obFind
  mem_dom_iff_isSome := fun k ↦ by
    unfold obFind
    rw [Finset.mem_union]
    by_cases hlt : (k : WithTop α) < st.thres
    · simp only [hlt, ↓reduceIte]
      have hnoto : k ∉ st.overflow.dom := fun hko ↦ not_lt_of_ge (hv.overflow_ge k hko) hlt
      simp [hnoto, OrderedMap.mem_dom_iff_find_isSome]
    · simp only [hlt, ↓reduceIte]
      have hnotg : k ∉ st.glass.dom := fun hkg ↦ hlt (hv.glass_lt k hkg)
      simp [hnotg, OrderedMap.mem_dom_iff_find_isSome]

/-- `obFind` equals `find` on the combined map. -/
theorem obFind_eq_combinedMap {st : PreemptedState α β} (hv : st.Valid) (π : α) :
    st.obFind π = (st.combinedMap hv).find π := by rfl

/-- `obInit S` satisfies `Valid` and represents `OrderedMap.empty`. -/
theorem obInit_valid (S : ℕ) : (obInit S : PreemptedState α β).Valid where
  size_le := by simp [obInit]
  glass_lt := fun _ h ↦ by simp [obInit] at h
  overflow_ge := fun _ h ↦ by simp [obInit] at h
  overflow_nonempty_imp := fun h ↦ by simp [obInit] at h

/-- `obInit S` has combined map `OrderedMap.empty`. -/
theorem obInit_combinedMap (S : ℕ) :
    (obInit S : PreemptedState α β).combinedMap (obInit_valid S) = OrderedMap.empty := by
  apply OrderedMap.ext
  · simp [combinedMap, obInit]
  · funext k
    change (obInit S : PreemptedState α β).obFind k = (OrderedMap.empty : OrderedMap α β).find k
    simp [obFind, obInit]

/-- Sharp repair of `ob-insert(π, a)`:
when `π < thres`, `π ∉ glass`, and `glass.size = maxSize > 0`, let `w = max(glass)`.
If `π < w`, evict `(w, v_w)` from `glass` into `overflow`, insert `(π, a)` into `glass`, and set
`thres := w`; otherwise (`w ≤ π`), insert `(π, a)` into `overflow` and set `thres := π`. -/
def obInsert (st : PreemptedState α β) (π : α) (a : β) : PreemptedState α β :=
  if (π : WithTop α) < st.thres then
    if π ∈ st.glass.dom then
      st
    else if st.glass.size < st.maxSize then
      { st with glass := st.glass.insert π a }
    else
      match st.glass.maxKey with
      | none => { st with overflow := st.overflow.insert π a, thres := (π : WithTop α) }
      | some w =>
        if π < w then
          match st.glass.find w with
          | none => st
          | some vw =>
            { st with
              glass := (st.glass.erase w).insert π a
              overflow := st.overflow.insert w vw
              thres := (w : WithTop α) }
        else
          { st with overflow := st.overflow.insert π a, thres := (π : WithTop α) }
  else
    { st with overflow := st.overflow.insert π a }

/-- The repaired `obInsert` preserves `Valid`. -/
theorem obInsert_valid {st : PreemptedState α β} (hv : st.Valid) (π : α) (a : β) :
    (st.obInsert π a).Valid := by
  unfold obInsert
  by_cases hlt : (π : WithTop α) < st.thres
  · rw [ite_eq_left hlt]
    by_cases hmem : π ∈ st.glass.dom
    · rw [ite_eq_left hmem]
      exact hv
    · rw [ite_eq_right hmem]
      by_cases hsz : st.glass.size < st.maxSize
      · rw [ite_eq_left hsz]
        refine ⟨?_, ?_, hv.overflow_ge, hv.overflow_nonempty_imp⟩
        · rw [OrderedMap.size_insert_of_not_mem hmem]
          exact hsz
        · intro g hg
          rw [OrderedMap.dom_insert, Finset.mem_insert] at hg
          rcases hg with rfl | hg
          · exact hlt
          · exact hv.glass_lt g hg
      · rw [ite_eq_right hsz]
        cases hmax : st.glass.maxKey with
        | none =>
          have hempty : st.glass.dom = ∅ := (OrderedMap.maxKey_eq_none_iff st.glass).mp hmax
          refine ⟨hv.size_le, fun g hg ↦ by simp [hempty] at hg, ?_, fun _ ↦ WithTop.coe_ne_top⟩
          intro h hh
          rw [OrderedMap.dom_insert, Finset.mem_insert] at hh
          rcases hh with rfl | hh
          · exact le_refl _
          · exact le_trans (le_of_lt hlt) (hv.overflow_ge h hh)
        | some w =>
          dsimp only
          have hw_spec := (OrderedMap.maxKey_eq_some_iff st.glass w).mp hmax
          have hw_mem : w ∈ st.glass.dom := hw_spec.1
          have hw_max : ∀ b ∈ st.glass.dom, b ≤ w := hw_spec.2
          have hw_lt : (w : WithTop α) < st.thres := hv.glass_lt w hw_mem
          by_cases hπw : π < w
          · rw [ite_eq_left hπw]
            rcases OrderedMap.mem_dom_iff.mp hw_mem with ⟨vw, hvw⟩
            rw [hvw]
            dsimp only
            have hnot_er : π ∉ (st.glass.erase w).dom := by
              simp [hmem]
            have hsz_pos : 0 < st.glass.size := Finset.card_pos.mpr ⟨w, hw_mem⟩
            refine ⟨?_, ?_, ?_, fun _ ↦ WithTop.coe_ne_top⟩
            · rw [OrderedMap.size_insert_of_not_mem hnot_er,
                OrderedMap.size_erase_of_mem hw_mem]
              have hle_sz : st.glass.size ≤ st.maxSize := hv.size_le
              change st.glass.size - 1 + 1 ≤ st.maxSize
              omega
            · intro g hg
              rw [OrderedMap.dom_insert, Finset.mem_insert, OrderedMap.dom_erase,
                Finset.mem_erase] at hg
              rcases hg with rfl | ⟨hne, hg⟩
              · exact WithTop.coe_lt_coe.mpr hπw
              · exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne (hw_max g hg) hne)
            · intro h hh
              rw [OrderedMap.dom_insert, Finset.mem_insert] at hh
              rcases hh with rfl | hh
              · exact le_refl _
              · exact le_trans (le_of_lt hw_lt) (hv.overflow_ge h hh)
          · rw [ite_eq_right hπw]
            refine ⟨hv.size_le, ?_, ?_, fun _ ↦ WithTop.coe_ne_top⟩
            · intro g hg
              have hgw : g ≤ w := hw_max g hg
              have hne : g ≠ π := fun h ↦ hmem (h ▸ hg)
              have hlt' : g < π := lt_of_le_of_ne (le_trans hgw (not_lt.mp hπw)) hne
              exact WithTop.coe_lt_coe.mpr hlt'
            · intro h hh
              rw [OrderedMap.dom_insert, Finset.mem_insert] at hh
              rcases hh with rfl | hh
              · exact le_refl _
              · exact le_trans (le_of_lt hlt) (hv.overflow_ge h hh)
  · rw [ite_eq_right hlt]
    have hge : st.thres ≤ (π : WithTop α) := not_lt.mp hlt
    have hne_top : st.thres ≠ ⊤ := by
      intro htop
      rw [htop] at hge
      exact WithTop.coe_ne_top (top_le_iff.mp hge)
    refine ⟨hv.size_le, hv.glass_lt, ?_, fun _ ↦ hne_top⟩
    intro h hh
    rw [OrderedMap.dom_insert, Finset.mem_insert] at hh
    rcases hh with rfl | hh
    · exact hge
    · exact hv.overflow_ge h hh

/-- The repaired `obInsert` implements exact `OrderedMap.insert` on the combined map. -/
theorem obInsert_combinedMap {st : PreemptedState α β} (hv : st.Valid) (π : α) (a : β) :
    (st.obInsert π a).combinedMap (obInsert_valid hv π a) = (st.combinedMap hv).insert π a := by
  have hv' := obInsert_valid hv π a
  apply OrderedMap.ext
  · -- Domains coincide
    rw [OrderedMap.dom_insert]
    change (st.obInsert π a).glass.dom ∪ (st.obInsert π a).overflow.dom =
      Insert.insert π (st.glass.dom ∪ st.overflow.dom)
    unfold obInsert
    by_cases hlt : (π : WithTop α) < st.thres
    · rw [ite_eq_left hlt]
      by_cases hmem : π ∈ st.glass.dom
      · rw [ite_eq_left hmem]
        exact (Finset.insert_eq_of_mem (Finset.mem_union_left _ hmem)).symm
      · rw [ite_eq_right hmem]
        by_cases hsz : st.glass.size < st.maxSize
        · rw [ite_eq_left hsz]
          simp [OrderedMap.dom_insert, Finset.insert_union]
        · rw [ite_eq_right hsz]
          cases hmax : st.glass.maxKey with
          | none =>
            simp [OrderedMap.dom_insert, Finset.union_insert]
          | some w =>
            dsimp only
            have hw_mem : w ∈ st.glass.dom := ((OrderedMap.maxKey_eq_some_iff st.glass w).mp hmax).1
            by_cases hπw : π < w
            · rw [ite_eq_left hπw]
              rcases OrderedMap.mem_dom_iff.mp hw_mem with ⟨vw, hvw⟩
              rw [hvw]
              dsimp only
              ext x
              simp only [OrderedMap.dom_insert, OrderedMap.dom_erase, Finset.mem_union,
                Finset.mem_insert, Finset.mem_erase]
              by_cases hxw : x = w
              · subst hxw
                simp [hw_mem]
              · simp [hxw, or_assoc]
            · rw [ite_eq_right hπw]
              simp [OrderedMap.dom_insert, Finset.union_insert]
    · rw [ite_eq_right hlt]
      simp [OrderedMap.dom_insert, Finset.union_insert]
  · -- Lookups coincide at every key `k`
    funext k
    change (st.obInsert π a).obFind k = ((st.combinedMap hv).insert π a).find k
    have hmem_comb_iff : π ∈ (st.combinedMap hv).dom ↔
        π ∈ st.glass.dom ∨ π ∈ st.overflow.dom := Finset.mem_union
    unfold obInsert
    by_cases hlt : (π : WithTop α) < st.thres
    · rw [ite_eq_left hlt]
      have hnot_ov : π ∉ st.overflow.dom := fun h ↦ not_lt_of_ge (hv.overflow_ge π h) hlt
      by_cases hmem : π ∈ st.glass.dom
      · rw [ite_eq_left hmem]
        have hcomb : π ∈ (st.combinedMap hv).dom := Finset.mem_union_left _ hmem
        rw [OrderedMap.insert_of_mem hcomb]
        rfl
      · rw [ite_eq_right hmem]
        have hnot_comb : π ∉ (st.combinedMap hv).dom := by simp [hmem_comb_iff, hmem, hnot_ov]
        by_cases hsz : st.glass.size < st.maxSize
        · rw [ite_eq_left hsz]
          by_cases hkπ : k = π
          · subst hkπ
            rw [OrderedMap.find_insert_of_not_mem hnot_comb]
            simp [obFind, hlt, OrderedMap.find_insert_of_not_mem hmem]
          · rw [OrderedMap.find_insert_ne _ hkπ, ← obFind_eq_combinedMap hv]
            unfold obFind
            dsimp only
            split_ifs
            · exact OrderedMap.find_insert_ne _ hkπ _
            · rfl
        · rw [ite_eq_right hsz]
          cases hmax : st.glass.maxKey with
          | none =>
            have hempty : st.glass.dom = ∅ := (OrderedMap.maxKey_eq_none_iff st.glass).mp hmax
            by_cases hkπ : k = π
            · subst hkπ
              rw [OrderedMap.find_insert_of_not_mem hnot_comb]
              simp [obFind, OrderedMap.find_insert_of_not_mem hnot_ov]
            · rw [OrderedMap.find_insert_ne _ hkπ]
              change _ = st.obFind k
              unfold obFind
              by_cases hkg : (k : WithTop α) < (π : WithTop α)
              · have hklt : (k : WithTop α) < st.thres := lt_trans hkg hlt
                simp [hkg, hklt]
              · simp only [hkg, ↓reduceIte, OrderedMap.find_insert_ne _ hkπ]
                by_cases hklt : (k : WithTop α) < st.thres
                · simp only [hklt, ↓reduceIte]
                  have hg0 : st.glass.find k = none :=
                    OrderedMap.not_mem_dom_iff.mp (by simp [hempty])
                  have ho0 : st.overflow.find k = none :=
                    OrderedMap.not_mem_dom_iff.mp (fun h ↦ not_lt_of_ge (hv.overflow_ge k h) hklt)
                  rw [hg0, ho0]
                · simp [hklt]
          | some w =>
            dsimp only
            have hw_spec := (OrderedMap.maxKey_eq_some_iff st.glass w).mp hmax
            have hw_mem : w ∈ st.glass.dom := hw_spec.1
            have hw_max : ∀ b ∈ st.glass.dom, b ≤ w := hw_spec.2
            have hw_lt : (w : WithTop α) < st.thres := hv.glass_lt w hw_mem
            have hw_not_ov : w ∉ st.overflow.dom :=
              fun h ↦ not_lt_of_ge (hv.overflow_ge w h) hw_lt
            by_cases hπw : π < w
            · rw [ite_eq_left hπw]
              rcases OrderedMap.mem_dom_iff.mp hw_mem with ⟨vw, hvw⟩
              rw [hvw]
              dsimp only
              by_cases hkπ : k = π
              · subst hkπ
                rw [OrderedMap.find_insert_of_not_mem hnot_comb]
                have hnot_er : k ∉ (st.glass.erase w).dom := by simp [hmem]
                simp [obFind, WithTop.coe_lt_coe.mpr hπw, OrderedMap.find_insert_of_not_mem hnot_er]
              · rw [OrderedMap.find_insert_ne _ hkπ]
                change _ = st.obFind k
                unfold obFind
                by_cases hkw : k = w
                · subst hkw
                  simp [hw_lt, hvw, OrderedMap.find_insert_of_not_mem hw_not_ov]
                · by_cases hkw_lt : (k : WithTop α) < (w : WithTop α)
                  · have hklt : (k : WithTop α) < st.thres := lt_trans hkw_lt hw_lt
                    simp [hkw_lt, hklt, OrderedMap.find_insert_ne _ hkπ,
                      OrderedMap.find_erase_ne _ hkw]
                  · simp only [hkw_lt, ↓reduceIte, OrderedMap.find_insert_ne _ hkw]
                    by_cases hklt : (k : WithTop α) < st.thres
                    · simp only [hklt, ↓reduceIte]
                      have hg0 : st.glass.find k = none := by
                        apply OrderedMap.not_mem_dom_iff.mp
                        intro hkg
                        have hle := hw_max k hkg
                        have hlt' : (k : WithTop α) < (w : WithTop α) :=
                          WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hle hkw)
                        exact hkw_lt hlt'
                      have ho0 : st.overflow.find k = none :=
                        OrderedMap.not_mem_dom_iff.mp
                          (fun h ↦ not_lt_of_ge (hv.overflow_ge k h) hklt)
                      rw [hg0, ho0]
                    · simp [hklt]
            · rw [ite_eq_right hπw]
              by_cases hkπ : k = π
              · subst hkπ
                rw [OrderedMap.find_insert_of_not_mem hnot_comb]
                simp [obFind, OrderedMap.find_insert_of_not_mem hnot_ov]
              · rw [OrderedMap.find_insert_ne _ hkπ]
                change _ = st.obFind k
                unfold obFind
                by_cases hkg : (k : WithTop α) < (π : WithTop α)
                · have hklt : (k : WithTop α) < st.thres := lt_trans hkg hlt
                  simp [hkg, hklt]
                · simp only [hkg, ↓reduceIte, OrderedMap.find_insert_ne _ hkπ]
                  by_cases hklt : (k : WithTop α) < st.thres
                  · simp only [hklt, ↓reduceIte]
                    have hg0 : st.glass.find k = none := by
                      apply OrderedMap.not_mem_dom_iff.mp
                      intro hkg'
                      have hle : k ≤ π := le_trans (hw_max k hkg') (not_lt.mp hπw)
                      exact hkg (WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hle hkπ))
                    have ho0 : st.overflow.find k = none :=
                      OrderedMap.not_mem_dom_iff.mp (fun h ↦ not_lt_of_ge (hv.overflow_ge k h) hklt)
                    rw [hg0, ho0]
                  · simp [hklt]
    · rw [ite_eq_right hlt]
      have hnot_gl : π ∉ st.glass.dom := fun h ↦ hlt (hv.glass_lt π h)
      by_cases hkπ : k = π
      · subst hkπ
        by_cases hov : k ∈ st.overflow.dom
        · have hcomb : k ∈ (st.combinedMap hv).dom := Finset.mem_union_right _ hov
          rw [OrderedMap.find_insert_of_mem hcomb]
          change ({ st with overflow := st.overflow.insert k a }).obFind k = st.obFind k
          simp [obFind, hlt, OrderedMap.find_insert_of_mem hov]
        · have hnot_comb : k ∉ (st.combinedMap hv).dom := by simp [hmem_comb_iff, hnot_gl, hov]
          rw [OrderedMap.find_insert_of_not_mem hnot_comb]
          simp [obFind, hlt, OrderedMap.find_insert_of_not_mem hov]
      · rw [OrderedMap.find_insert_ne _ hkπ]
        change _ = st.obFind k
        unfold obFind
        split_ifs
        · rfl
        · exact OrderedMap.find_insert_ne _ hkπ _

/-- `obErase` preserves `Valid`. -/
theorem obErase_valid {st : PreemptedState α β} (hv : st.Valid) (π : α) :
    (st.obErase π).Valid := by
  unfold obErase
  by_cases hlt : (π : WithTop α) < st.thres
  · rw [ite_eq_left hlt]
    refine ⟨?_, ?_, hv.overflow_ge, hv.overflow_nonempty_imp⟩
    · exact le_trans (OrderedMap.size_erase_le st.glass π) hv.size_le
    · intro g hg
      rw [OrderedMap.dom_erase] at hg
      exact hv.glass_lt g (Finset.mem_of_mem_erase hg)
  · rw [ite_eq_right hlt]
    refine ⟨hv.size_le, hv.glass_lt, ?_, ?_⟩
    · intro h hh
      rw [OrderedMap.dom_erase] at hh
      exact hv.overflow_ge h (Finset.mem_of_mem_erase hh)
    · intro hne
      rcases hne with ⟨h, hh⟩
      rw [OrderedMap.dom_erase] at hh
      exact hv.overflow_nonempty_imp ⟨h, Finset.mem_of_mem_erase hh⟩

/-- `obErase` implements exact `OrderedMap.erase` on the combined map. -/
theorem obErase_combinedMap {st : PreemptedState α β} (hv : st.Valid) (π : α) :
    (st.obErase π).combinedMap (obErase_valid hv π) = (st.combinedMap hv).erase π := by
  apply OrderedMap.ext
  · rw [OrderedMap.dom_erase]
    change (st.obErase π).glass.dom ∪ (st.obErase π).overflow.dom =
      (st.glass.dom ∪ st.overflow.dom).erase π
    unfold obErase
    by_cases hlt : (π : WithTop α) < st.thres
    · rw [ite_eq_left hlt]
      have hnot_ov : π ∉ st.overflow.dom := fun h ↦ not_lt_of_ge (hv.overflow_ge π h) hlt
      ext x
      simp only [OrderedMap.dom_erase, Finset.mem_union, Finset.mem_erase]
      by_cases hx : x = π
      · subst hx; simp [hnot_ov]
      · simp [hx]
    · rw [ite_eq_right hlt]
      have hnot_gl : π ∉ st.glass.dom := fun h ↦ hlt (hv.glass_lt π h)
      ext x
      simp only [OrderedMap.dom_erase, Finset.mem_union, Finset.mem_erase]
      by_cases hx : x = π
      · subst hx; simp [hnot_gl]
      · simp [hx]
  · funext k
    change (st.obErase π).obFind k = ((st.combinedMap hv).erase π).find k
    unfold obErase
    by_cases hkπ : k = π
    · subst hkπ
      rw [OrderedMap.find_erase_self]
      by_cases hlt : (k : WithTop α) < st.thres
      · simp [obFind, hlt]
      · simp [obFind, hlt]
    · rw [OrderedMap.find_erase_ne _ hkπ]
      change _ = st.obFind k
      by_cases hlt : (π : WithTop α) < st.thres
      · rw [ite_eq_left hlt]
        unfold obFind
        split_ifs
        · exact OrderedMap.find_erase_ne _ hkπ
        · rfl
      · rw [ite_eq_right hlt]
        unfold obFind
        split_ifs
        · rfl
        · exact OrderedMap.find_erase_ne _ hkπ

/-- Helper: select the `k` best (smallest) keys from a finite set `s`. -/
noncomputable def bestNKeys (s : Finset α) (k : ℕ) : Finset α :=
  ((s.sort (· ≤ ·)).take k).toFinset

private theorem bestNKeys_subset (s : Finset α) (k : ℕ) : bestNKeys s k ⊆ s := by
  intro x hx
  unfold bestNKeys at hx
  rw [List.mem_toFinset] at hx
  exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.mem_of_mem_take hx)

private theorem bestNKeys_card (s : Finset α) (k : ℕ) : (bestNKeys s k).card = min k s.card := by
  unfold bestNKeys
  have hnd : ((s.sort (· ≤ ·)).take k).Nodup := (s.sort_nodup (· ≤ ·)).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]

private theorem bestNKeys_lt_rest (s : Finset α) (k : ℕ) {b h : α}
    (hb : b ∈ bestNKeys s k) (hh : h ∈ s \ bestNKeys s k) : b < h := by
  rcases Finset.mem_sdiff.mp hh with ⟨hhs, hhnot⟩
  unfold bestNKeys at hb hhnot
  rw [List.mem_toFinset] at hb hhnot
  set L := s.sort (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hnd : L.Nodup := s.sort_nodup (· ≤ ·)
  have hhL : h ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr hhs
  rcases List.getElem_of_mem hb with ⟨i, hi, hbi⟩
  have hik : i < k := by
    have := List.length_take (i := k) (l := L)
    omega
  have hiL : i < L.length := by
    have := List.length_take (i := k) (l := L)
    omega
  have hbi' : L[i]'hiL = b := by
    simpa [List.getElem_take] using hbi
  rcases List.getElem_of_mem hhL with ⟨j, hjL, hhj⟩
  have hj_ge : k ≤ j := by
    by_contra hjlt
    have hlt_take : j < (L.take k).length := by
      rw [List.length_take]
      omega
    have : h ∈ L.take k := by
      rw [← hhj]
      have hget : (L.take k)[j]'hlt_take = L[j]'hjL := List.getElem_take
      rw [← hget]
      exact List.getElem_mem hlt_take
    exact hhnot this
  have hij : i < j := by omega
  have hle : b ≤ h := by
    rw [← hbi', ← hhj]
    exact List.pairwise_iff_getElem.mp hsorted i j hiL hjL hij
  have hne : b ≠ h := fun heq ↦ hhnot (heq ▸ hb)
  exact lt_of_le_of_ne hle hne

/-- Procedure `ob-restructure()` (`main.tex:652-679`): moves the `min (S - σ) |χ|` best keys from
`overflow` into `glass` and updates `thres` to the best remaining key in `overflow` (or `⊤`). -/
noncomputable def obRestructure (st : PreemptedState α β) : PreemptedState α β :=
  let nAvail := st.maxSize - st.glass.size
  let B := bestNKeys st.overflow.dom nAvail
  let newGlass : OrderedMap α β :=
    { dom := st.glass.dom ∪ B
      lookup := fun k ↦ if k ∈ st.glass.dom then st.glass.find k
        else if k ∈ B then st.overflow.find k else none
      mem_dom_iff_isSome := fun k ↦ by
        rw [Finset.mem_union]
        by_cases hkg : k ∈ st.glass.dom
        · simp only [hkg, ↓reduceIte, true_or, true_iff]
          exact (st.glass.mem_dom_iff_isSome k).mp hkg
        · by_cases hkB : k ∈ B
          · have hko : k ∈ st.overflow.dom := bestNKeys_subset _ _ hkB
            simp only [hkg, hkB, ↓reduceIte, false_or, true_iff]
            exact (st.overflow.mem_dom_iff_isSome k).mp hko
          · simp [hkg, hkB] }
  let newOverflow : OrderedMap α β :=
    { dom := st.overflow.dom \ B
      lookup := fun k ↦ if k ∈ B then none else st.overflow.find k
      mem_dom_iff_isSome := fun k ↦ by
        rw [Finset.mem_sdiff]
        by_cases hkB : k ∈ B
        · simp [hkB]
        · simp only [hkB, not_false_eq_true, and_true, ↓reduceIte]
          exact st.overflow.mem_dom_iff_isSome k }
  let newThres : WithTop α :=
    match newOverflow.minKey with
    | none => ⊤
    | some π₀ => (π₀ : WithTop α)
  { st with glass := newGlass, overflow := newOverflow, thres := newThres }

private theorem obRestructure_thres_eq_top_of_overflow_empty {st : PreemptedState α β}
    (ho : st.overflow.dom = ∅) : st.obRestructure.thres = ⊤ := by
  unfold obRestructure
  dsimp only
  set newOv : OrderedMap α β :=
    { dom := st.overflow.dom \ bestNKeys st.overflow.dom (st.maxSize - st.glass.size)
      lookup := fun k ↦ if k ∈ bestNKeys st.overflow.dom (st.maxSize - st.glass.size) then none
        else st.overflow.find k
      mem_dom_iff_isSome := fun k ↦ by
        rw [Finset.mem_sdiff]
        by_cases hkB : k ∈ bestNKeys st.overflow.dom (st.maxSize - st.glass.size)
        · simp [hkB]
        · simp only [hkB, not_false_eq_true, and_true, ↓reduceIte]
          exact st.overflow.mem_dom_iff_isSome k }
  have hm : newOv.minKey = none := by
    rw [OrderedMap.minKey_eq_none_iff]
    change st.overflow.dom \ bestNKeys st.overflow.dom (st.maxSize - st.glass.size) = ∅
    simp [ho]
  change (match newOv.minKey with | none => ⊤ | some π₀ => (π₀ : WithTop α)) = ⊤
  rw [hm]

/-- `obRestructure` preserves `Valid` (`main.tex:510-531`). -/
theorem obRestructure_valid {st : PreemptedState α β} (hv : st.Valid) :
    (st.obRestructure).Valid := by
  unfold obRestructure
  set nAvail := st.maxSize - st.glass.size
  set B := bestNKeys st.overflow.dom nAvail
  set newOverflow : OrderedMap α β :=
    { dom := st.overflow.dom \ B
      lookup := fun k ↦ if k ∈ B then none else st.overflow.find k
      mem_dom_iff_isSome := fun k ↦ by
        rw [Finset.mem_sdiff]
        by_cases hkB : k ∈ B
        · simp [hkB]
        · simp only [hkB, not_false_eq_true, and_true, ↓reduceIte]
          exact st.overflow.mem_dom_iff_isSome k }
  have hBsub : B ⊆ st.overflow.dom := bestNKeys_subset _ _
  have hdisj : Disjoint st.glass.dom B := Disjoint.mono_right hBsub hv.disjoint
  have hsz : (st.glass.dom ∪ B).card ≤ st.maxSize := by
    rw [Finset.card_union_of_disjoint hdisj, bestNKeys_card]
    have hle : st.glass.dom.card ≤ st.maxSize := hv.size_le
    change st.glass.dom.card + min (st.maxSize - st.glass.dom.card) st.overflow.dom.card ≤
      st.maxSize
    omega
  cases hmin : newOverflow.minKey with
  | none =>
    have hempty : st.overflow.dom \ B = ∅ := (OrderedMap.minKey_eq_none_iff newOverflow).mp hmin
    refine ⟨hsz, ?_, fun h hh ↦ by
        change h ∈ st.overflow.dom \ B at hh; simp [hempty] at hh,
      fun hne ↦ by
        change (st.overflow.dom \ B).Nonempty at hne; simp [hempty] at hne⟩
    intro g _
    change (g : WithTop α) < (match newOverflow.minKey with | none => ⊤ | some π₀ => ↑π₀)
    rw [hmin]
    exact WithTop.coe_lt_top g
  | some π₀ =>
    have hπ₀_spec := (OrderedMap.minKey_eq_some_iff newOverflow π₀).mp hmin
    have hπ₀_sdiff : π₀ ∈ st.overflow.dom \ B := hπ₀_spec.1
    have hπ₀_ov : π₀ ∈ st.overflow.dom := (Finset.mem_sdiff.mp hπ₀_sdiff).1
    refine ⟨hsz, ?_, ?_, ?_⟩
    · intro g hg
      change (g : WithTop α) < (match newOverflow.minKey with | none => ⊤ | some π₀ => ↑π₀)
      rw [hmin]
      change g ∈ st.glass.dom ∪ B at hg
      rw [Finset.mem_union] at hg
      rcases hg with hkg | hkB
      · exact lt_of_lt_of_le (hv.glass_lt g hkg) (hv.overflow_ge π₀ hπ₀_ov)
      · exact WithTop.coe_lt_coe.mpr (bestNKeys_lt_rest _ _ hkB hπ₀_sdiff)
    · intro h hh
      change (match newOverflow.minKey with | none => ⊤ | some π₀ => ↑π₀) ≤ (h : WithTop α)
      rw [hmin]
      exact WithTop.coe_le_coe.mpr (hπ₀_spec.2 h hh)
    · intro _
      change (match newOverflow.minKey with | none => (⊤ : WithTop α) | some π₀ => ↑π₀) ≠ ⊤
      rw [hmin]
      exact WithTop.coe_ne_top

/-- `obRestructure` leaves the logical combined ordered map completely invariant. -/
theorem obRestructure_combinedMap {st : PreemptedState α β} (hv : st.Valid) :
    st.obRestructure.combinedMap (obRestructure_valid hv) = st.combinedMap hv := by
  have hv' := obRestructure_valid hv
  set nAvail := st.maxSize - st.glass.size
  set B := bestNKeys st.overflow.dom nAvail
  have hBsub : B ⊆ st.overflow.dom := bestNKeys_subset _ _
  apply OrderedMap.ext
  · change (st.glass.dom ∪ B) ∪ (st.overflow.dom \ B) = st.glass.dom ∪ st.overflow.dom
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hxB : x ∈ B
    · simp [hxB, hBsub hxB]
    · simp [hxB]
  · funext k
    change st.obRestructure.obFind k = st.obFind k
    by_cases hkg : k ∈ st.glass.dom
    · have hk1 : k ∈ st.obRestructure.glass.dom := Finset.mem_union_left _ hkg
      have hlt1 : (k : WithTop α) < st.obRestructure.thres := hv'.glass_lt k hk1
      have hlt0 : (k : WithTop α) < st.thres := hv.glass_lt k hkg
      simp only [obFind, hlt1, hlt0, ↓reduceIte]
      change (if k ∈ st.glass.dom then st.glass.find k
        else if k ∈ B then st.overflow.find k else none) = st.glass.find k
      simp [hkg]
    · by_cases hkB : k ∈ B
      · have hko : k ∈ st.overflow.dom := hBsub hkB
        have hk1 : k ∈ st.obRestructure.glass.dom := Finset.mem_union_right _ hkB
        have hlt1 : (k : WithTop α) < st.obRestructure.thres := hv'.glass_lt k hk1
        have hnotlt0 : ¬ ((k : WithTop α) < st.thres) := not_lt_of_ge (hv.overflow_ge k hko)
        simp only [obFind, hlt1, hnotlt0, ↓reduceIte]
        change (if k ∈ st.glass.dom then st.glass.find k
          else if k ∈ B then st.overflow.find k else none) = st.overflow.find k
        simp [hkg, hkB]
      · by_cases hko : k ∈ st.overflow.dom
        · have hk1 : k ∈ st.obRestructure.overflow.dom := Finset.mem_sdiff.mpr ⟨hko, hkB⟩
          have hnotlt1 : ¬ ((k : WithTop α) < st.obRestructure.thres) :=
            not_lt_of_ge (hv'.overflow_ge k hk1)
          have hnotlt0 : ¬ ((k : WithTop α) < st.thres) := not_lt_of_ge (hv.overflow_ge k hko)
          simp only [obFind, hnotlt1, hnotlt0, ↓reduceIte]
          change (if k ∈ B then none else st.overflow.find k) = st.overflow.find k
          simp [hkB]
        · have hnot1 : k ∉ (st.obRestructure.combinedMap hv').dom := by
            change k ∉ (st.glass.dom ∪ B) ∪ (st.overflow.dom \ B)
            simp [hkg, hkB, hko]
          have hnot0 : k ∉ (st.combinedMap hv).dom := by
            change k ∉ st.glass.dom ∪ st.overflow.dom
            simp [hkg, hko]
          have h1 : st.obRestructure.obFind k = none :=
            OrderedMap.not_mem_dom_iff.mp hnot1
          have h0 : st.obFind k = none := OrderedMap.not_mem_dom_iff.mp hnot0
          rw [h1, h0]

/-- Procedure `ob-best()` (`main.tex:607-625`): restructures if `glass` is empty and `thres ≠ ⊤`,
then returns `glass.minKey` (the minimum key for min-orderbooks, or maximum key via `OrderDual`). -/
noncomputable def obBest (st : PreemptedState α β) : PreemptedState α β × Option α :=
  let st' := if st.glass.size = 0 ∧ st.thres ≠ ⊤ then st.obRestructure else st
  (st', st'.glass.minKey)

/-- Correctness of `ob-best()` (`main.tex:516, 607-625`): whenever `0 < st.maxSize`, `obBest`
preserves `Valid` and the combined map, eliminates any exceptional situation (`main.tex:531`),
and returns the exact `minKey` of the combined order book. -/
theorem obBest_spec {st : PreemptedState α β} (hv : st.Valid) (hS : 0 < st.maxSize) :
    let res := st.obBest
    ∃ hv' : res.1.Valid,
      res.1.combinedMap hv' = st.combinedMap hv ∧
      ¬ (res.1.glass.size = 0 ∧ res.1.thres ≠ ⊤) ∧
      res.2 = (st.combinedMap hv).minKey := by
  dsimp only [obBest]
  by_cases hex : st.glass.size = 0 ∧ st.thres ≠ ⊤
  · rw [ite_eq_left hex]
    have hv' := obRestructure_valid hv
    have hcomb := obRestructure_combinedMap hv
    refine ⟨hv', hcomb, ?_, ?_⟩
    · intro ⟨hsz0, hth⟩
      by_cases hov : st.overflow.dom.Nonempty
      · have hcard_pos : 0 < (bestNKeys st.overflow.dom (st.maxSize - st.glass.size)).card := by
          rw [bestNKeys_card]
          have : 0 < st.overflow.dom.card := Finset.card_pos.mpr hov
          omega
        have hpos : 0 < st.obRestructure.glass.size := by
          change 0 < (st.glass.dom ∪ bestNKeys st.overflow.dom (st.maxSize - st.glass.size)).card
          exact lt_of_lt_of_le hcard_pos (Finset.card_le_card Finset.subset_union_right)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hov
        exact hth (obRestructure_thres_eq_top_of_overflow_empty hov)
    · rw [← hcomb]
      cases hm : st.obRestructure.glass.minKey with
      | none =>
        have hg_empty : st.obRestructure.glass.dom = ∅ :=
          (OrderedMap.minKey_eq_none_iff _).mp hm
        have ho_empty : st.obRestructure.overflow.dom = ∅ := by
          by_contra hne
          have hov_orig : st.overflow.dom.Nonempty := by
            rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
            exact ⟨x, (Finset.mem_sdiff.mp hx).1⟩
          have hcard_pos : 0 < (bestNKeys st.overflow.dom (st.maxSize - st.glass.size)).card := by
            rw [bestNKeys_card]
            have : 0 < st.overflow.dom.card := Finset.card_pos.mpr hov_orig
            omega
          have hpos : 0 < st.obRestructure.glass.dom.card :=
            lt_of_lt_of_le hcard_pos (Finset.card_le_card Finset.subset_union_right)
          simp [hg_empty] at hpos
        symm
        rw [OrderedMap.minKey_eq_none_iff]
        change st.obRestructure.glass.dom ∪ st.obRestructure.overflow.dom = ∅
        simp [hg_empty, ho_empty]
      | some a =>
        have ha_spec := (OrderedMap.minKey_eq_some_iff _ a).mp hm
        symm
        rw [OrderedMap.minKey_eq_some_iff]
        refine ⟨Finset.mem_union_left _ ha_spec.1, fun b hb ↦ ?_⟩
        change b ∈ st.obRestructure.glass.dom ∪ st.obRestructure.overflow.dom at hb
        rw [Finset.mem_union] at hb
        rcases hb with hbg | hbo
        · exact ha_spec.2 b hbg
        · exact le_of_lt (WithTop.coe_lt_coe.mp
            (lt_of_lt_of_le (hv'.glass_lt a ha_spec.1) (hv'.overflow_ge b hbo)))
  · rw [ite_eq_right hex]
    refine ⟨hv, rfl, hex, ?_⟩
    cases hm : st.glass.minKey with
    | none =>
      have hg_empty : st.glass.dom = ∅ := (OrderedMap.minKey_eq_none_iff _).mp hm
      have hsz0 : st.glass.size = 0 := (OrderedMap.size_eq_zero_iff st.glass).mpr hg_empty
      have hth_top : st.thres = ⊤ := by
        by_contra hne
        exact hex ⟨hsz0, hne⟩
      have ho_empty : st.overflow.dom = ∅ := by
        by_contra hne
        exact hv.overflow_nonempty_imp (Finset.nonempty_iff_ne_empty.mpr hne) hth_top
      symm
      rw [OrderedMap.minKey_eq_none_iff]
      change st.glass.dom ∪ st.overflow.dom = ∅
      simp [hg_empty, ho_empty]
    | some a =>
      have ha_spec := (OrderedMap.minKey_eq_some_iff _ a).mp hm
      symm
      rw [OrderedMap.minKey_eq_some_iff]
      refine ⟨Finset.mem_union_left _ ha_spec.1, fun b hb ↦ ?_⟩
      change b ∈ st.glass.dom ∪ st.overflow.dom at hb
      rw [Finset.mem_union] at hb
      rcases hb with hbg | hbo
      · exact ha_spec.2 b hbg
      · exact le_of_lt (WithTop.coe_lt_coe.mp
          (lt_of_lt_of_le (hv.glass_lt a ha_spec.1) (hv.overflow_ge b hbo)))

/-- Procedure `ob-next-best-after(π)` (`main.tex:627-649`): queries `glass.nextKey π`; in an
exceptional situation (`r = none ∧ thres ≠ ⊤`), restructures and retries. -/
noncomputable def obNextBestAfter (st : PreemptedState α β) (π : α) :
    PreemptedState α β × Option α :=
  match st.glass.nextKey π with
  | some r => (st, some r)
  | none =>
    if st.thres ≠ ⊤ then
      let st' := st.obRestructure
      (st', st'.glass.nextKey π)
    else
      (st, none)

/-- Key rank bound (`main.tex:517-520`): if `π` is within the best `B < S` keys of the order book
(i.e. at most `B` keys in the book are `≤ π`) and `st.glass.nextKey π = none`, then
`st.glass.size ≤ B < st.maxSize`, so `n_unpreempt = st.maxSize - st.glass.size ≥ 1`. -/
theorem glass_size_lt_of_rank_bound {st : PreemptedState α β} (hv : st.Valid) {π : α} {B : ℕ}
    (hB : B < st.maxSize) (hrank : ((st.combinedMap hv).dom.filter (· ≤ π)).card ≤ B)
    (hnone : st.glass.nextKey π = none) :
    st.glass.size ≤ B ∧ st.glass.size < st.maxSize := by
  have hall : ∀ g ∈ st.glass.dom, g ≤ π := (OrderedMap.nextKey_eq_none_iff st.glass π).mp hnone
  have hsub : st.glass.dom ⊆ (st.combinedMap hv).dom.filter (· ≤ π) := by
    intro g hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hg, hall g hg⟩
  have hle : st.glass.size ≤ B := le_trans (Finset.card_le_card hsub) hrank
  exact ⟨hle, lt_of_le_of_lt hle hB⟩

/-- Full correctness of `ob-next-best-after(π)` (`main.tex:502-531, 627-649`):
for any key `π` whose rank satisfies `|{x ∈ ob | x ≤ π}| ≤ B < st.maxSize`:
1. `obNextBestAfter st π` preserves `Valid` and the combined map;
2. on retry, no exceptional situation can arise (`main.tex:531`);
3. the returned key equals the exact `(st.combinedMap hv).nextKey π`. -/
theorem obNextBestAfter_spec {st : PreemptedState α β} (hv : st.Valid) {π : α} {B : ℕ}
    (hB : B < st.maxSize)
    (hrank : ((st.combinedMap hv).dom.filter (· ≤ π)).card ≤ B) :
    let res := st.obNextBestAfter π
    ∃ hv' : res.1.Valid,
      res.1.combinedMap hv' = st.combinedMap hv ∧
      ¬ (res.2 = none ∧ res.1.thres ≠ ⊤) ∧
      res.2 = (st.combinedMap hv).nextKey π := by
  dsimp only [obNextBestAfter]
  cases hn : st.glass.nextKey π with
  | some r =>
    have hr_spec := (OrderedMap.nextKey_eq_some_iff st.glass π r).mp hn
    refine ⟨hv, rfl, by simp, ?_⟩
    symm
    rw [OrderedMap.nextKey_eq_some_iff]
    refine ⟨Finset.mem_union_left _ hr_spec.1, hr_spec.2.1, fun b hb hπb ↦ ?_⟩
    change b ∈ st.glass.dom ∪ st.overflow.dom at hb
    rw [Finset.mem_union] at hb
    rcases hb with hbg | hbo
    · exact hr_spec.2.2 b hbg hπb
    · exact le_of_lt (WithTop.coe_lt_coe.mp
        (lt_of_lt_of_le (hv.glass_lt r hr_spec.1) (hv.overflow_ge b hbo)))
  | none =>
    by_cases hth : st.thres ≠ ⊤
    · rw [ite_eq_left hth]
      have hv' := obRestructure_valid hv
      have hcomb := obRestructure_combinedMap hv
      have hall : ∀ g ∈ st.glass.dom, g ≤ π :=
        (OrderedMap.nextKey_eq_none_iff st.glass π).mp hn
      have hdisj_le : Disjoint st.glass.dom (st.overflow.dom.filter (· ≤ π)) :=
        Disjoint.mono_right (Finset.filter_subset _ _) hv.disjoint
      have hunion_le : st.glass.dom ∪ st.overflow.dom.filter (· ≤ π) ⊆
          (st.combinedMap hv).dom.filter (· ≤ π) := by
        intro x hx
        rw [Finset.mem_union] at hx
        rcases hx with hxg | hxo
        · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxg, hall x hxg⟩
        · have hxm := Finset.mem_filter.mp hxo
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hxm.1, hxm.2⟩
      have hov_le_lt : (st.overflow.dom.filter (· ≤ π)).card < st.maxSize - st.glass.size := by
        have hsum : st.glass.size + (st.overflow.dom.filter (· ≤ π)).card ≤ B := by
          change st.glass.dom.card + (st.overflow.dom.filter (· ≤ π)).card ≤ B
          rw [← Finset.card_union_of_disjoint hdisj_le]
          exact le_trans (Finset.card_le_card hunion_le) hrank
        omega
      have hex_gt_of_gt : (st.overflow.dom.filter (π < ·)).Nonempty →
          ∃ b ∈ st.obRestructure.glass.dom, π < b := by
        intro ⟨y, hy⟩
        have hyo := (Finset.mem_filter.mp hy).1
        have hygt : π < y := (Finset.mem_filter.mp hy).2
        have hsub : st.overflow.dom.filter (· ≤ π) ⊂ st.overflow.dom := by
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨y, hyo, fun hle ↦ not_lt_of_ge (Finset.mem_filter.mp hle).2 hygt⟩
        have hlt_ov : (st.overflow.dom.filter (· ≤ π)).card < st.overflow.dom.card :=
          Finset.card_lt_card hsub
        have hBcard_gt : (st.overflow.dom.filter (· ≤ π)).card <
            (bestNKeys st.overflow.dom (st.maxSize - st.glass.size)).card := by
          rw [bestNKeys_card]
          exact lt_min hov_le_lt hlt_ov
        have hnsub : ¬ bestNKeys st.overflow.dom (st.maxSize - st.glass.size) ⊆
            st.overflow.dom.filter (· ≤ π) := by
          intro hsub'
          exact not_lt_of_ge (Finset.card_le_card hsub') hBcard_gt
        rcases Finset.not_subset.mp hnsub with ⟨b, hbB, hbnot⟩
        have hbo : b ∈ st.overflow.dom := bestNKeys_subset _ _ hbB
        have hπb : π < b := by
          by_contra hle
          exact hbnot (Finset.mem_filter.mpr ⟨hbo, not_lt.mp hle⟩)
        exact ⟨b, Finset.mem_union_right _ hbB, hπb⟩
      have h_empty_of_not_gt : ¬ (st.overflow.dom.filter (π < ·)).Nonempty →
          st.obRestructure.overflow.dom = ∅ ∧ st.obRestructure.thres = ⊤ := by
        intro hnot
        have hfeq : st.overflow.dom.filter (· ≤ π) = st.overflow.dom := by
          ext x
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hx
          by_contra hle
          exact hnot ⟨x, Finset.mem_filter.mpr ⟨hx, not_le.mp hle⟩⟩
        have hcard_le : st.overflow.dom.card ≤ st.maxSize - st.glass.size := by
          rw [← hfeq]
          omega
        have hBeq : bestNKeys st.overflow.dom (st.maxSize - st.glass.size) = st.overflow.dom :=
          Finset.eq_of_subset_of_card_le (bestNKeys_subset _ _)
            (by rw [bestNKeys_card, min_eq_right hcard_le])
        unfold obRestructure
        dsimp only
        set newOv : OrderedMap α β :=
          { dom := st.overflow.dom \ bestNKeys st.overflow.dom (st.maxSize - st.glass.size)
            lookup := fun k ↦
              if k ∈ bestNKeys st.overflow.dom (st.maxSize - st.glass.size) then none
              else st.overflow.find k
            mem_dom_iff_isSome := fun k ↦ by
              rw [Finset.mem_sdiff]
              by_cases hkB : k ∈ bestNKeys st.overflow.dom (st.maxSize - st.glass.size)
              · simp [hkB]
              · simp only [hkB, not_false_eq_true, and_true, ↓reduceIte]
                exact st.overflow.mem_dom_iff_isSome k }
        have hdom : newOv.dom = ∅ := by
          change st.overflow.dom \ bestNKeys st.overflow.dom (st.maxSize - st.glass.size) = ∅
          rw [hBeq, Finset.sdiff_self]
        have hm : newOv.minKey = none := (OrderedMap.minKey_eq_none_iff _).mpr hdom
        refine ⟨hdom, ?_⟩
        change (match newOv.minKey with | none => ⊤ | some π₀ => (π₀ : WithTop α)) = ⊤
        rw [hm]
      refine ⟨hv', hcomb, ?_, ?_⟩
      · intro ⟨hnone', hth'⟩
        by_cases hgt : (st.overflow.dom.filter (π < ·)).Nonempty
        · rcases hex_gt_of_gt hgt with ⟨b, hb_in, hπ_lt_b⟩
          have hle := (OrderedMap.nextKey_eq_none_iff st.obRestructure.glass π).mp hnone' b hb_in
          exact not_lt_of_ge hle hπ_lt_b
        · exact hth' (h_empty_of_not_gt hgt).2
      · rw [← hcomb]
        cases hn' : st.obRestructure.glass.nextKey π with
        | none =>
          have hall' := (OrderedMap.nextKey_eq_none_iff st.obRestructure.glass π).mp hn'
          have hnotgt : ¬ (st.overflow.dom.filter (π < ·)).Nonempty := by
            intro hgt
            rcases hex_gt_of_gt hgt with ⟨b, hb_in, hπ_lt_b⟩
            exact not_lt_of_ge (hall' b hb_in) hπ_lt_b
          have ho_empty : st.obRestructure.overflow.dom = ∅ := (h_empty_of_not_gt hnotgt).1
          symm
          rw [OrderedMap.nextKey_eq_none_iff]
          intro b hb
          change b ∈ st.obRestructure.glass.dom ∪ st.obRestructure.overflow.dom at hb
          rw [Finset.mem_union, ho_empty] at hb
          rcases hb with hbg | hbo
          · exact hall' b hbg
          · simp at hbo
        | some r =>
          have hr_spec := (OrderedMap.nextKey_eq_some_iff st.obRestructure.glass π r).mp hn'
          symm
          rw [OrderedMap.nextKey_eq_some_iff]
          refine ⟨Finset.mem_union_left _ hr_spec.1, hr_spec.2.1, fun b hb hπb ↦ ?_⟩
          change b ∈ st.obRestructure.glass.dom ∪ st.obRestructure.overflow.dom at hb
          rw [Finset.mem_union] at hb
          rcases hb with hbg | hbo
          · exact hr_spec.2.2 b hbg hπb
          · exact le_of_lt (WithTop.coe_lt_coe.mp
              (lt_of_lt_of_le (hv'.glass_lt r hr_spec.1) (hv'.overflow_ge b hbo)))
    · rw [ite_eq_right hth]
      push Not at hth
      have ho_empty : st.overflow.dom = ∅ := by
        by_contra hne
        exact hv.overflow_nonempty_imp (Finset.nonempty_iff_ne_empty.mpr hne) hth
      refine ⟨hv, rfl, by simp [hth], ?_⟩
      symm
      rw [OrderedMap.nextKey_eq_none_iff]
      intro b hb
      change b ∈ st.glass.dom ∪ st.overflow.dom at hb
      rw [Finset.mem_union] at hb
      rcases hb with hbg | hbo
      · exact (OrderedMap.nextKey_eq_none_iff st.glass π).mp hn b hbg
      · simp [ho_empty] at hbo

/-- Max-orderbook specialization (`main.tex:473-477, 500-501`): instantiating `PreemptedState` on
`OrderDual α` turns `obBest` into the exact maximum key and `obNextBestAfter` into the exact
predecessor (`prevKey`). -/
theorem maxOrderBook_best_eq_maxKey {st : PreemptedState (OrderDual α) β} (hv : st.Valid)
    (hS : 0 < st.maxSize) :
    let res := st.obBest
    res.2.map OrderDual.ofDual =
      Cslib.DataStructure.OrderedSet.greatest
        ((st.combinedMap hv).dom.image OrderDual.ofDual) := by
  have hspec := obBest_spec hv hS
  rcases hspec with ⟨_, _, _, hres⟩
  dsimp only
  rw [hres]
  cases hm : (st.combinedMap hv).minKey with
  | none =>
    have hempty : (st.combinedMap hv).dom = ∅ := (OrderedMap.minKey_eq_none_iff _).mp hm
    symm
    rw [Cslib.DataStructure.OrderedSet.greatest_eq_iff]
    dsimp only [Cslib.DataStructure.OrderedSet.GreatestResult]
    simp [hempty]
  | some a =>
    have ha_spec := (OrderedMap.minKey_eq_some_iff _ a).mp hm
    symm
    rw [Cslib.DataStructure.OrderedSet.greatest_eq_iff]
    dsimp only [Cslib.DataStructure.OrderedSet.GreatestResult]
    refine ⟨Finset.mem_image_of_mem _ ha_spec.1, fun b hb ↦ ?_⟩
    rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
    exact ha_spec.2 x hx

/-- Non-degenerate joint witness on the repaired preempted order book (`S = 2`, keys `10, 20, 15`):
unlike the literal `ob-insert`, the repaired `obInsert` finds `20`, finds `15`, and returns
`nextBestAfter 10 = some 15`. -/
theorem repairedPreemption_witness :
    let st0 : PreemptedState ℕ ℤ := obInit 2
    let st1 := st0.obInsert 10 1
    let st2 := st1.obInsert 20 2
    let st3 := st2.obInsert 15 3
    st3.Valid ∧
    st3.obFind 20 = some 2 ∧
    st3.obFind 15 = some 3 ∧
    (st3.obNextBestAfter 10).2 = some 15 := by
  intro st0 st1 st2 st3
  have hv0 : st0.Valid := obInit_valid 2
  have hv1 : st1.Valid := obInsert_valid hv0 10 1
  have hv2 : st2.Valid := obInsert_valid hv1 20 2
  have hv3 : st3.Valid := obInsert_valid hv2 15 3
  have hc0 : st0.combinedMap hv0 = OrderedMap.empty := obInit_combinedMap 2
  have hc1 : st1.combinedMap hv1 = OrderedMap.empty.insert 10 1 := by
    rw [obInsert_combinedMap hv0, hc0]
  have hc2 : st2.combinedMap hv2 = (OrderedMap.empty.insert 10 1).insert 20 2 := by
    rw [obInsert_combinedMap hv1, hc1]
  have hc3 : st3.combinedMap hv3 = ((OrderedMap.empty.insert 10 1).insert 20 2).insert 15 3 := by
    rw [obInsert_combinedMap hv2, hc2]
  have h10_0 : (10 : ℕ) ∉ (OrderedMap.empty : OrderedMap ℕ ℤ).dom := by simp
  have h20_1 : (20 : ℕ) ∉ (OrderedMap.empty.insert (10 : ℕ) (1 : ℤ)).dom := by
    simp [OrderedMap.dom_insert]
  have h15_2 : (15 : ℕ) ∉ ((OrderedMap.empty.insert (10 : ℕ) (1 : ℤ)).insert 20 2).dom := by
    simp [OrderedMap.dom_insert]
  have hf20 : st3.obFind 20 = some 2 := by
    rw [obFind_eq_combinedMap hv3, hc3, OrderedMap.find_insert_ne _ (by decide : (20 : ℕ) ≠ 15),
      OrderedMap.find_insert_of_not_mem h20_1]
  have hf15 : st3.obFind 15 = some 3 := by
    rw [obFind_eq_combinedMap hv3, hc3, OrderedMap.find_insert_of_not_mem h15_2]
  have hst1_eq : st1 =
      PreemptedState.mk 2 (OrderedMap.empty.insert 10 1) OrderedMap.empty ⊤ := by
    simp [st1, st0, obInit, obInsert]
  have hst1_sz : st1.glass.size = 1 := by
    rw [hst1_eq, OrderedMap.size_insert_of_not_mem (by simp), OrderedMap.size_empty]
  have h20_not1 : (20 : ℕ) ∉ (OrderedMap.empty.insert (10 : ℕ) (1 : ℤ)).dom := by
    simp [OrderedMap.dom_insert]
  have hst2_eq : st2 =
      PreemptedState.mk 2 ((OrderedMap.empty.insert 10 1).insert 20 2) OrderedMap.empty ⊤ := by
    have hsz : (OrderedMap.empty.insert (10 : ℕ) (1 : ℤ)).size < 2 := by
      have : st1.glass.size < 2 := by omega
      simpa [hst1_eq] using this
    rw [show st2 = st1.obInsert 20 2 from rfl, obInsert, hst1_eq]
    simp [h20_not1, hsz]
  have hst2_sz : st2.glass.size = 2 := by
    rw [hst2_eq, OrderedMap.size_insert_of_not_mem h20_not1,
      OrderedMap.size_insert_of_not_mem (by simp), OrderedMap.size_empty]
  have h20_max : ((OrderedMap.empty.insert (10 : ℕ) (1 : ℤ)).insert 20 2).maxKey = some 20 := by
    rw [OrderedMap.maxKey_eq_some_iff, OrderedMap.dom_insert, OrderedMap.dom_insert,
      OrderedMap.dom_empty]
    refine ⟨by simp, fun b hb ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb
    omega
  have h20_find :
      ((OrderedMap.empty.insert (10 : ℕ) (1 : ℤ)).insert 20 2).find 20 = some 2 :=
    OrderedMap.find_insert_of_not_mem h20_not1 2
  have hst3_eq : st3 =
      PreemptedState.mk 2
        ((((OrderedMap.empty.insert 10 1).insert 20 2).erase 20).insert 15 3)
        (OrderedMap.empty.insert 20 2) (20 : WithTop ℕ) := by
    have hnot_sz : ¬ ((OrderedMap.empty.insert (10 : ℕ) (1 : ℤ)).insert 20 2).size < 2 := by
      have : ¬ st2.glass.size < 2 := by omega
      simpa [hst2_eq] using this
    rw [show st3 = st2.obInsert 15 3 from rfl, obInsert, hst2_eq]
    simp [h15_2, hnot_sz, h20_max, h20_find]
  have hmax3 : 1 < st3.maxSize := by
    rw [hst3_eq]
    decide
  have hdom : (st3.combinedMap hv3).dom = {15, 20, 10} := by
    rw [hc3, OrderedMap.dom_insert, OrderedMap.dom_insert, OrderedMap.dom_insert,
      OrderedMap.dom_empty]
    rfl
  have hrank : ((st3.combinedMap hv3).dom.filter (· ≤ 10)).card ≤ 1 := by
    rw [hdom]
    decide
  rcases obNextBestAfter_spec hv3 (π := (10 : ℕ)) (B := 1) hmax3 hrank with
    ⟨_, _, _, hnext⟩
  refine ⟨hv3, hf20, hf15, ?_⟩
  rw [hnext, OrderedMap.nextKey_eq_some_iff, hdom]
  refine ⟨by simp, by decide, fun b hb h10b ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  omega

end RepairedPreemption

end PreemptedState

end Papers.arxiv_2506_13991
