module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.LeviEquivalences
public import PaperLib.Geometry.Incidence.GeneralizedQuadrangle.Basic

/-!
# Symplectic Quadrangle `W(2)` Regularity Witness

Verification that the thick generalised quadrangle `W(2)` (`SymplecticTwoPoint`,
`SymplecticTwoLine`) of order `(2, 2)` is regular
(`IsRegularPolygon SymplecticTwoPoint SymplecticTwoLine 2 2`), proved completely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For every pair of opposite points `x, y` in `W(2)`, we construct an explicit `3 × 3` grid
subgeometry (`GridThreePoint`, `GridThreeLine`, a weak generalised `4`-gon of order `(1, 2)`)
embedded in `W(2)` and containing `x` and `y`.

## Main declarations

- `Papers.arxiv_2511_07697.isRegularPolygon_symplecticTwo`

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`):
  - Regularity examples (lines 222–224): `isRegularPolygon_symplecticTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

section SymplecticTwoRegularity

private structure GridThreePoint where
  side : Bool
  idx : Fin 3
  deriving DecidableEq

private structure GridThreeLine where
  fst : Fin 3
  snd : Fin 3
  deriving DecidableEq

private local instance instMembershipGridThree : Membership GridThreePoint GridThreeLine where
  mem l p := if p.side then l.snd = p.idx else l.fst = p.idx

private local instance instFintypeGridThreePoint : Fintype GridThreePoint :=
  Fintype.ofEquiv (Bool × Fin 3)
    ⟨fun ⟨b, i⟩ ↦ ⟨b, i⟩, fun ⟨b, i⟩ ↦ ⟨b, i⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private local instance instFintypeGridThreeLine : Fintype GridThreeLine :=
  Fintype.ofEquiv (Fin 3 × Fin 3)
    ⟨fun ⟨i, j⟩ ↦ ⟨i, j⟩, fun ⟨i, j⟩ ↦ ⟨i, j⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private lemma gridThree_isWeakGeneralizedPolygon :
    IsWeakGeneralizedPolygon GridThreePoint GridThreeLine 4 := by
  classical
  have hord : ∀ u v : GridThreePoint ⊕ GridThreeLine,
      ∃ (p : Fin 4 → GridThreePoint) (l : Fin 4 → GridThreeLine),
        Function.Injective p ∧ Function.Injective l ∧
        (∀ i : Fin 4, p i ∈ l i ∧ p ⟨(i.val + 1) % 4, Nat.mod_lt _ i.pos⟩ ∈ l i) ∧
        u ∈ Set.range (Sum.inl ∘ p) ∪ Set.range (Sum.inr ∘ l) ∧
        v ∈ Set.range (Sum.inl ∘ p) ∪ Set.range (Sum.inr ∘ l) := by
    let mk4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 →
        (Fin 4 → GridThreePoint) × (Fin 4 → GridThreeLine) :=
      fun a₀ a₁ b₀ b₁ ↦
        (fun i ↦ match i with
          | ⟨0, _⟩ => ⟨false, a₀⟩ | ⟨1, _⟩ => ⟨true, b₀⟩
          | ⟨2, _⟩ => ⟨false, a₁⟩ | ⟨3, _⟩ => ⟨true, b₁⟩,
         fun i ↦ match i with
          | ⟨0, _⟩ => ⟨a₀, b₀⟩ | ⟨1, _⟩ => ⟨a₁, b₀⟩
          | ⟨2, _⟩ => ⟨a₁, b₁⟩ | ⟨3, _⟩ => ⟨a₀, b₁⟩)
    have hmk4 : ∀ a₀ a₁ b₀ b₁ : Fin 3, a₀ ≠ a₁ → b₀ ≠ b₁ →
        let pl := mk4 a₀ a₁ b₀ b₁
        Function.Injective pl.1 ∧ Function.Injective pl.2 ∧
        (∀ i : Fin 4, pl.1 i ∈ pl.2 i ∧
          pl.1 ⟨(i.val + 1) % 4, Nat.mod_lt _ i.pos⟩ ∈ pl.2 i) := by
      intro a₀ a₁ b₀ b₁ ha hb
      refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp only [mk4] at hij
        · rfl
        · exact absurd (congrArg GridThreePoint.side hij) (by simp)
        · exact absurd (congrArg GridThreePoint.idx hij) ha
        · exact absurd (congrArg GridThreePoint.side hij) (by simp)
        · exact absurd (congrArg GridThreePoint.side hij) (by simp)
        · rfl
        · exact absurd (congrArg GridThreePoint.side hij) (by simp)
        · exact absurd (congrArg GridThreePoint.idx hij) hb
        · exact absurd (congrArg GridThreePoint.idx hij) ha.symm
        · exact absurd (congrArg GridThreePoint.side hij) (by simp)
        · rfl
        · exact absurd (congrArg GridThreePoint.side hij) (by simp)
        · exact absurd (congrArg GridThreePoint.side hij) (by simp)
        · exact absurd (congrArg GridThreePoint.idx hij) hb.symm
        · exact absurd (congrArg GridThreePoint.side hij) (by simp)
        · rfl
      · fin_cases i <;> fin_cases j <;> simp only [mk4] at hij
        · rfl
        · exact absurd (congrArg GridThreeLine.fst hij) ha
        · exact absurd (congrArg GridThreeLine.fst hij) ha
        · exact absurd (congrArg GridThreeLine.snd hij) hb
        · exact absurd (congrArg GridThreeLine.fst hij) ha.symm
        · rfl
        · exact absurd (congrArg GridThreeLine.snd hij) hb
        · exact absurd (congrArg GridThreeLine.snd hij) hb
        · exact absurd (congrArg GridThreeLine.fst hij) ha.symm
        · exact absurd (congrArg GridThreeLine.snd hij) hb.symm
        · rfl
        · exact absurd (congrArg GridThreeLine.fst hij) ha.symm
        · exact absurd (congrArg GridThreeLine.snd hij) hb.symm
        · exact absurd (congrArg GridThreeLine.snd hij) hb.symm
        · exact absurd (congrArg GridThreeLine.fst hij) ha
        · rfl
      · fin_cases i <;> simp [mk4, Membership.mem]
    intro u v
    -- Pick a₀ ≠ a₁ and b₀ ≠ b₁ covering indices appearing in u and v!
    have hpair : ∀ x y : Fin 3, ∃ c₀ c₁ : Fin 3, c₀ ≠ c₁ ∧ (x = c₀ ∨ x = c₁) ∧
        (y = c₀ ∨ y = c₁) := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        exact ⟨x, ⟨(x.val + 1) % 3, Nat.mod_lt _ (by omega)⟩,
          fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
          Or.inl rfl, Or.inl rfl⟩
      · exact ⟨x, y, hxy, Or.inl rfl, Or.inr rfl⟩
    let idxA : GridThreePoint ⊕ GridThreeLine → Fin 3 := fun
      | Sum.inl ⟨false, i⟩ => i
      | Sum.inl ⟨true, _⟩ => 0
      | Sum.inr ⟨i, _⟩ => i
    let idxB : GridThreePoint ⊕ GridThreeLine → Fin 3 := fun
      | Sum.inl ⟨false, _⟩ => 0
      | Sum.inl ⟨true, j⟩ => j
      | Sum.inr ⟨_, j⟩ => j
    obtain ⟨a₀, a₁, ha, ha_u, ha_v⟩ := hpair (idxA u) (idxA v)
    obtain ⟨b₀, b₁, hb, hb_u, hb_v⟩ := hpair (idxB u) (idxB v)
    obtain ⟨hp, hl, hinc⟩ := hmk4 a₀ a₁ b₀ b₁ ha hb
    refine ⟨(mk4 a₀ a₁ b₀ b₁).1, (mk4 a₀ a₁ b₀ b₁).2, hp, hl, hinc, ?_, ?_⟩
    · rcases u with ⟨s, k⟩ | ⟨i, j⟩
      · cases s
        · left; simp only [idxA] at ha_u
          rcases ha_u with rfl | rfl
          · exact ⟨⟨0, by decide⟩, rfl⟩
          · exact ⟨⟨2, by decide⟩, rfl⟩
        · left; simp only [idxB] at hb_u
          rcases hb_u with rfl | rfl
          · exact ⟨⟨1, by decide⟩, rfl⟩
          · exact ⟨⟨3, by decide⟩, rfl⟩
      · right; simp only [idxA, idxB] at ha_u hb_u
        rcases ha_u with rfl | rfl <;> rcases hb_u with rfl | rfl
        · exact ⟨⟨0, by decide⟩, rfl⟩
        · exact ⟨⟨3, by decide⟩, rfl⟩
        · exact ⟨⟨1, by decide⟩, rfl⟩
        · exact ⟨⟨2, by decide⟩, rfl⟩
    · rcases v with ⟨s, k⟩ | ⟨i, j⟩
      · cases s
        · left; simp only [idxA] at ha_v
          rcases ha_v with rfl | rfl
          · exact ⟨⟨0, by decide⟩, rfl⟩
          · exact ⟨⟨2, by decide⟩, rfl⟩
        · left; simp only [idxB] at hb_v
          rcases hb_v with rfl | rfl
          · exact ⟨⟨1, by decide⟩, rfl⟩
          · exact ⟨⟨3, by decide⟩, rfl⟩
      · right; simp only [idxA, idxB] at ha_v hb_v
        rcases ha_v with rfl | rfl <;> rcases hb_v with rfl | rfl
        · exact ⟨⟨0, by decide⟩, rfl⟩
        · exact ⟨⟨3, by decide⟩, rfl⟩
        · exact ⟨⟨1, by decide⟩, rfl⟩
        · exact ⟨⟨2, by decide⟩, rfl⟩
  refine ⟨by omega, ⟨Sum.inl ⟨false, 0⟩⟩, fun k hk2 hk4 hhas ↦ ?_, fun u v ↦ ?_⟩
  · obtain ⟨_, p, l, hp, hl, hinc⟩ := hasOrdinaryPolygon_iff.mp hhas
    have hk_eq : k = 2 ∨ k = 3 := by omega
    rcases hk_eq with rfl | rfl
    · have h0 := hinc ⟨0, by decide⟩
      have h1 := hinc ⟨1, by decide⟩
      have hp01 : p ⟨0, by decide⟩ ≠ p ⟨1, by decide⟩ := hp.ne (by decide)
      have hl01 : l ⟨0, by decide⟩ ≠ l ⟨1, by decide⟩ := hl.ne (by decide)
      rcases h0 with ⟨h00, h01⟩; rcases h1 with ⟨h11, h10⟩
      change (if (p 0).side then (l 0).snd = (p 0).idx else (l 0).fst = (p 0).idx) at h00
      change (if (p 1).side then (l 0).snd = (p 1).idx else (l 0).fst = (p 1).idx) at h01
      change (if (p 1).side then (l 1).snd = (p 1).idx else (l 1).fst = (p 1).idx) at h11
      change (if (p 0).side then (l 1).snd = (p 0).idx else (l 1).fst = (p 0).idx) at h10
      cases hs0 : (p 0).side <;> cases hs1 : (p 1).side <;>
        simp only [hs0, hs1] at h00 h01 h11 h10
      · exact hp01 (by cases p0 : p 0; cases p1 : p 1; simp_all)
      · exact hl01 (by cases l0 : l 0; cases l1 : l 1; simp_all)
      · exact hl01 (by cases l0 : l 0; cases l1 : l 1; simp_all)
      · exact hp01 (by cases p0 : p 0; cases p1 : p 1; simp_all)
    · have h0 := hinc ⟨0, by decide⟩
      have h1 := hinc ⟨1, by decide⟩
      have h2 := hinc ⟨2, by decide⟩
      have hp01 : p 0 ≠ p 1 := hp.ne (by decide)
      have hp12 : p 1 ≠ p 2 := hp.ne (by decide)
      have hp02 : p 0 ≠ p 2 := hp.ne (by decide)
      -- On any line `l`, the 2 points have opposite `side`, so a 3-cycle is impossible.
      have hside_ne : ∀ {q₁ q₂ : GridThreePoint} {m : GridThreeLine},
          q₁ ≠ q₂ → q₁ ∈ m → q₂ ∈ m → q₁.side ≠ q₂.side := by
        intro q₁ q₂ m hne hq1 hq2 hseq
        have hq1' : (if q₁.side then m.snd = q₁.idx else m.fst = q₁.idx) := hq1
        have hq2' : (if q₂.side then m.snd = q₂.idx else m.fst = q₂.idx) := hq2
        cases hs : q₁.side <;> simp only [hs, ← hseq] at hq1' hq2'
        · exact hne (by cases q₁; cases q₂; simp_all)
        · exact hne (by cases q₁; cases q₂; simp_all)
      have hs01 := hside_ne hp01 h0.1 h0.2
      have hs12 := hside_ne hp12 h1.1 h1.2
      have hs02 := hside_ne hp02 h2.2 h2.1
      cases hs0 : (p 0).side <;> cases hs1 : (p 1).side <;> cases hs2 : (p 2).side
      · exact hs01 (hs0.trans hs1.symm)
      · exact hs01 (hs0.trans hs1.symm)
      · exact hs02 (hs0.trans hs2.symm)
      · exact hs12 (hs1.trans hs2.symm)
      · exact hs12 (hs1.trans hs2.symm)
      · exact hs02 (hs0.trans hs2.symm)
      · exact hs01 (hs0.trans hs1.symm)
      · exact hs01 (hs0.trans hs1.symm)
  · obtain ⟨p, l, hp, hl, hinc, hu, hv⟩ := hord u v
    refine ⟨_, (isOrdinaryPolygonSubgeometry_def 4 _).mpr ⟨by decide, p, l, hp, hl, hinc, rfl⟩,
      hu, hv⟩

private lemma gridThree_hasPolygonOrder :
    HasPolygonOrder GridThreePoint GridThreeLine 1 2 := by
  refine HasPolygonOrder.of_pointCount_eq_of_lineCount_eq (fun l ↦ ?_) (fun p ↦ ?_)
  · have heq : {p : GridThreePoint | p ∈ l} = {⟨false, l.fst⟩, ⟨true, l.snd⟩} := by
      ext ⟨s, k⟩
      cases s
      · change l.fst = k ↔ _; simp [eq_comm]
      · change l.snd = k ↔ _; simp [eq_comm]
    refine (Nat.card_coe_set_eq {p : GridThreePoint | p ∈ l}).trans ?_
    rw [heq, Set.ncard_pair (by simp)]
  · have heq : {l : GridThreeLine | p ∈ l} =
        if p.side then Set.range (fun i : Fin 3 ↦ ⟨i, p.idx⟩)
        else Set.range (fun j : Fin 3 ↦ ⟨p.idx, j⟩) := by
      ext ⟨i, j⟩
      rcases p with ⟨s, k⟩
      cases s
      · change i = k ↔ _; simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_range]
        exact ⟨fun h ↦ ⟨j, by subst h; rfl⟩, fun ⟨_, h⟩ ↦ (congrArg GridThreeLine.fst h).symm⟩
      · change j = k ↔ _; simp only [↓reduceIte, Set.mem_range]
        exact ⟨fun h ↦ ⟨i, by subst h; rfl⟩, fun ⟨_, h⟩ ↦ (congrArg GridThreeLine.snd h).symm⟩
    refine (Nat.card_coe_set_eq {l : GridThreeLine | p ∈ l}).trans ?_
    rw [heq]
    split_ifs
    · rw [Set.ncard_range_of_injective (fun a b h ↦ congrArg GridThreeLine.fst h), Nat.card_fin]
    · rw [Set.ncard_range_of_injective (fun a b h ↦ congrArg GridThreeLine.snd h), Nat.card_fin]

private def sympTwoFormB (p q : Fin 15) : Bool :=
  let u := symplecticTwoVec p; let v := symplecticTwoVec q
  u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 == 0

private def sympGridBs (x y : Fin 15) : Fin 3 → Fin 15 :=
  let ls := (List.finRange 15).filter fun b ↦ sympTwoFormB x b && sympTwoFormB y b
  fun j ↦ ls.getD j.val 0

private def sympGridAs (x y : Fin 15) : Fin 3 → Fin 15 :=
  let bs := sympGridBs x y
  let ls := (List.finRange 15).filter fun a ↦
    a != x && a != y && sympTwoFormB a (bs 0) && sympTwoFormB a (bs 1) && sympTwoFormB a (bs 2)
  fun | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => ls.getD 0 0

private def sympGridLine (a b : Fin 15) : Fin 15 :=
  ((List.finRange 15).find? fun l ↦ symplecticTwoInc a l && symplecticTwoInc b l).getD 0

private lemma sympTwoFormB_iff_collinear (p q : Fin 15) :
    sympTwoFormB p q = true ↔ ∃ l : SymplecticTwoLine, p ∈ l ∧ q ∈ l := by
  have h : sympTwoFormB p q = true ↔ ∃ i : Fin 15,
      symplecticTwoInc p i = true ∧ symplecticTwoInc q i = true := by
    fin_cases p <;> revert q <;> decide
  exact h.trans ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i⟩, hi⟩, fun ⟨⟨i⟩, hi⟩ ↦ ⟨i, hi⟩⟩

private lemma sympGrid_props (x y : Fin 15) (hnc : sympTwoFormB x y = false) :
    Function.Injective (sympGridAs x y) ∧
    Function.Injective (sympGridBs x y) ∧
    (∀ i j : Fin 3, sympGridAs x y i ≠ sympGridBs x y j) ∧
    (∀ i j : Fin 3,
      symplecticTwoInc (sympGridAs x y i) (sympGridLine (sympGridAs x y i) (sympGridBs x y j)) =
        true ∧
      symplecticTwoInc (sympGridBs x y j) (sympGridLine (sympGridAs x y i) (sympGridBs x y j)) =
        true) ∧
    (∀ i₁ j₁ i₂ j₂ : Fin 3,
      sympGridLine (sympGridAs x y i₁) (sympGridBs x y j₁) =
        sympGridLine (sympGridAs x y i₂) (sympGridBs x y j₂) →
      i₁ = i₂ ∧ j₁ = j₂) := by
  revert hnc; fin_cases x <;> revert y <;> decide

private lemma isWeakGeneralizedPolygon_iso {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁]
    [Membership P₂ L₂] (e : Configuration.Iso P₁ L₁ P₂ L₂) {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P₁ L₁ n] : IsWeakGeneralizedPolygon P₂ L₂ n := by
  have hL : ∀ {k : ℕ} {S : Set (P₂ ⊕ L₂)},
      IsOrdinaryPolygonSubgeometry P₂ L₂ k S →
      IsOrdinaryPolygonSubgeometry P₁ L₁ k (Sum.map e.pointEquiv e.lineEquiv ⁻¹' S) := by
    intro k S hS
    obtain ⟨hk, p, l, hp, hl, hinc, rfl⟩ := (isOrdinaryPolygonSubgeometry_def k S).mp hS
    refine (isOrdinaryPolygonSubgeometry_def k _).mpr
      ⟨hk, e.pointEquiv.symm ∘ p, e.lineEquiv.symm ∘ l,
        e.pointEquiv.symm.injective.comp hp, e.lineEquiv.symm.injective.comp hl, fun i ↦ ?_, ?_⟩
    · have hi := hinc i
      exact ⟨e.mem_iff.mp (by simpa using hi.1), e.mem_iff.mp (by simpa using hi.2)⟩
    · ext u; rcases u with x | m
      · simp only [Set.mem_preimage, Sum.map_inl, Set.mem_union, Set.mem_range,
          Function.comp_apply, Sum.inl.injEq, reduceCtorEq, exists_false, or_false]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
        · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩
      · simp only [Set.mem_preimage, Sum.map_inr, Set.mem_union, Set.mem_range,
          Function.comp_apply, reduceCtorEq, exists_false, Sum.inr.injEq, false_or]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; simp⟩
        · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩
  refine ⟨hW.three_le_gonality, hW.nonempty_elements.map (Sum.map e.pointEquiv e.lineEquiv),
    fun k hk2 hkn hhas ↦ hW.no_short_polygon hk2 hkn (by
      obtain ⟨S, hS⟩ := (hasOrdinaryPolygon_def k).mp hhas
      exact (hasOrdinaryPolygon_def k).mpr ⟨_, hL hS⟩), fun u v ↦ ?_⟩
  obtain ⟨S, hS, hu, hv⟩ :=
    hW.exists_polygon_containing (Sum.map e.pointEquiv.symm e.lineEquiv.symm u)
      (Sum.map e.pointEquiv.symm e.lineEquiv.symm v)
  obtain ⟨hk, p, l, hp, hl, hinc, rfl⟩ := (isOrdinaryPolygonSubgeometry_def n S).mp hS
  refine ⟨Set.range (Sum.inl ∘ (e.pointEquiv ∘ p)) ∪ Set.range (Sum.inr ∘ (e.lineEquiv ∘ l)),
    (isOrdinaryPolygonSubgeometry_def n _).mpr ⟨hk, e.pointEquiv ∘ p, e.lineEquiv ∘ l,
      e.pointEquiv.injective.comp hp, e.lineEquiv.injective.comp hl,
      fun i ↦ ⟨e.mem_iff.mpr (hinc i).1, e.mem_iff.mpr (hinc i).2⟩, rfl⟩, ?_, ?_⟩
  · rcases u with x | m
    · simp only [Sum.map_inl, Set.mem_union, Set.mem_range, Function.comp_apply,
        Sum.inl.injEq, reduceCtorEq, exists_false, or_false] at hu ⊢
      obtain ⟨i, hi⟩ := hu; exact ⟨i, by rw [hi]; simp⟩
    · simp only [Sum.map_inr, Set.mem_union, Set.mem_range, Function.comp_apply,
        reduceCtorEq, exists_false, Sum.inr.injEq, false_or] at hu ⊢
      obtain ⟨i, hi⟩ := hu; exact ⟨i, by rw [hi]; simp⟩
  · rcases v with x | m
    · simp only [Sum.map_inl, Set.mem_union, Set.mem_range, Function.comp_apply,
        Sum.inl.injEq, reduceCtorEq, exists_false, or_false] at hv ⊢
      obtain ⟨i, hi⟩ := hv; exact ⟨i, by rw [hi]; simp⟩
    · simp only [Sum.map_inr, Set.mem_union, Set.mem_range, Function.comp_apply,
        reduceCtorEq, exists_false, Sum.inr.injEq, false_or] at hv ⊢
      obtain ⟨i, hi⟩ := hv; exact ⟨i, by rw [hi]; simp⟩

/-- **Regularity Witness on `W(2)` (`main.tex`, lines 222–224)**:
The thick generalised quadrangle `W(2)` (`SymplecticTwoPoint`, `SymplecticTwoLine`) of order
`(2, 2)` is regular (`IsRegularPolygon SymplecticTwoPoint SymplecticTwoLine 2 2`). -/
theorem isRegularPolygon_symplecticTwo :
    IsRegularPolygon SymplecticTwoPoint SymplecticTwoLine 2 2 := by
  classical
  let _ := gridThree_isWeakGeneralizedPolygon
  let _ := gridThree_hasPolygonOrder
  let _ : IsGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine 4 :=
    IsGeneralizedQuadrangle.isGeneralizedPolygon_four
  have _ : IsThickGeneralizedPolygon SymplecticTwoPoint SymplecticTwoLine 4 :=
    IsThickGeneralizedPolygon.of_isGeneralizedPolygon
  rw [isRegularPolygon_def]
  intro x y hopp
  have hnc : sympTwoFormB x y = false := by
    by_contra h
    have htrue : sympTwoFormB x y = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨l, hxl, hyl⟩ := (sympTwoFormB_iff_collinear x y).mp htrue
    have hed : (leviGraph SymplecticTwoPoint SymplecticTwoLine).edist
        (Sum.inl x) (Sum.inl y) ≤ 2 := by
      have h1 : (leviGraph SymplecticTwoPoint SymplecticTwoLine).edist
          (Sum.inl x) (Sum.inr l) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inl_inr.mpr hxl)
      have h2 : (leviGraph SymplecticTwoPoint SymplecticTwoLine).edist
          (Sum.inr l) (Sum.inl y) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inr_inl.mpr hyl)
      calc (leviGraph SymplecticTwoPoint SymplecticTwoLine).edist (Sum.inl x) (Sum.inl y)
          ≤ (leviGraph SymplecticTwoPoint SymplecticTwoLine).edist (Sum.inl x) (Sum.inr l) +
            (leviGraph SymplecticTwoPoint SymplecticTwoLine).edist (Sum.inr l) (Sum.inl y) :=
            (leviGraph SymplecticTwoPoint SymplecticTwoLine).edist_triangle
        _ = 2 := by rw [h1, h2]; norm_num
    rw [isOpposite_iff.mp hopp] at hed
    exact absurd hed (by decide)
  obtain ⟨ha_inj, hb_inj, hab_disj, hinc, hline_inj⟩ := sympGrid_props x y hnc
  let ptMap : GridThreePoint → SymplecticTwoPoint := fun
    | ⟨false, i⟩ => sympGridAs x y i
    | ⟨true, j⟩ => sympGridBs x y j
  let lnMap : GridThreeLine → SymplecticTwoLine := fun ⟨i, j⟩ ↦
    ⟨sympGridLine (sympGridAs x y i) (sympGridBs x y j)⟩
  have hpt_inj : Function.Injective ptMap := fun p₁ p₂ heq ↦ by
    rcases p₁ with ⟨s₁, i₁⟩; rcases p₂ with ⟨s₂, i₂⟩
    cases s₁ <;> cases s₂ <;> simp only [ptMap] at heq
    · exact congrArg (GridThreePoint.mk false) (ha_inj heq)
    · exact False.elim (hab_disj i₁ i₂ heq)
    · exact False.elim (hab_disj i₂ i₁ heq.symm)
    · exact congrArg (GridThreePoint.mk true) (hb_inj heq)
  have hln_inj : Function.Injective lnMap := fun l₁ l₂ heq ↦ by
    rcases l₁ with ⟨i₁, j₁⟩; rcases l₂ with ⟨i₂, j₂⟩
    obtain ⟨hi, hj⟩ := hline_inj i₁ j₁ i₂ j₂ (congrArg SymplecticTwoLine.idx heq)
    subst hi hj; rfl
  let P' : Set SymplecticTwoPoint := Set.range ptMap
  let L' : Set SymplecticTwoLine := Set.range lnMap
  have hxP' : x ∈ P' := ⟨⟨false, ⟨0, by decide⟩⟩, rfl⟩
  have hyP' : y ∈ P' := ⟨⟨false, ⟨1, by decide⟩⟩, rfl⟩
  have hmem_iff : ∀ (p : GridThreePoint) (l : GridThreeLine),
      ptMap p ∈ lnMap l ↔ p ∈ l := by
    intro ⟨s, k⟩ ⟨i, j⟩
    have hPL := IsGeneralizedPolygon.instPartialLinear
      (P := SymplecticTwoPoint) (L := SymplecticTwoLine) (n := 4)
    cases s <;> simp only [Membership.mem, ptMap, lnMap, Bool.false_eq_true, ↓reduceIte]
    · constructor
      · intro hmem
        by_contra hki
        have hln_eq :=
          hPL.eq_of_ne_point (hab_disj k j) (hinc k j).1 (hinc k j).2 hmem (hinc i j).2
        have hln_ne : sympGridLine (sympGridAs x y k) (sympGridBs x y j) ≠
            sympGridLine (sympGridAs x y i) (sympGridBs x y j) := fun heq ↦
          hki (hline_inj k j i j heq).1.symm
        exact hln_ne (congrArg SymplecticTwoLine.idx hln_eq)
      · rintro rfl; exact (hinc i j).1
    · constructor
      · intro hmem
        by_contra hkj
        have hln_eq := hPL.eq_of_ne_point (hab_disj i k).symm (hinc i k).2 (hinc i k).1
          hmem (hinc i j).1
        have hln_ne : sympGridLine (sympGridAs x y i) (sympGridBs x y k) ≠
            sympGridLine (sympGridAs x y i) (sympGridBs x y j) := fun heq ↦
          hkj (hline_inj i k i j heq).2.symm
        exact hln_ne (congrArg SymplecticTwoLine.idx hln_eq)
      · rintro rfl; exact (hinc i j).2
  let e : Configuration.Iso GridThreePoint GridThreeLine
      ↥P' (SubgeometryLine SymplecticTwoPoint P' L') :=
    { pointEquiv := Equiv.ofInjective ptMap hpt_inj
      lineEquiv :=
        { toFun := fun l ↦ ⟨lnMap l, ⟨l, rfl⟩⟩
          invFun := fun l ↦ Classical.choose (l.property : l.val ∈ L')
          left_inv := fun l ↦ hln_inj (Classical.choose_spec (⟨l, rfl⟩ : lnMap l ∈ L'))
          right_inv := fun l ↦
            SubgeometryLine.ext (Classical.choose_spec (l.property : l.val ∈ L')) }
      mem_iff' := fun {p l} ↦ hmem_iff p l }
  exact ⟨P', L', hxP', hyP', isWeakGeneralizedPolygon_iso e, e.hasPolygonOrder⟩

end SymplecticTwoRegularity

end Papers.arxiv_2511_07697
