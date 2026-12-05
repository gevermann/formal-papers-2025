module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "Adjoining universal
   inverses to families of elements of free monoids", arXiv:2510.07617,
   https://arxiv.org/abs/2510.07617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07617.UniversalInverses
public import PaperLib.GroupTheory.Monoid.Rewriting.KnuthBendix
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite Overlap-Free Reduction and Normal Forms for $\langle X : \mathbf{i}(T)\rangle$

This module formalizes the finite overlap-elimination procedure and the Knuth–Bendix normal-form
theorem for universal two-sided inverses adjoined to subsets of free monoids:

1. **Finite overlap-free reduction**:
   computable decidability of word overlaps and overlap-freeness on finite subsets over alphabets
   with decidable equality, the weight function $\mathrm{wt}(U) = \sum_{w \in U} (|w| - 1)$, a
   terminating overlap-elimination algorithm `reduceListOverlapFree`, and existence of a finite
   overlap-free subset inverse-equivalent to any finite subset $S \subseteq \langle X\rangle$.
2. **Convergence and normal forms for $\langle X : \mathbf{i}(T)\rangle$**:
   length-reduction, termination, triviality of all critical pairs when $T$ is overlap-free,
   Knuth–Bendix convergence of `freeAdjoinInvRel X T`, existence of normal-form representatives for
   arbitrary $T$, and uniqueness of normal forms `normalFormWord` when $T$ is overlap-free.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_07617.wordSetWeight`, `Papers.arxiv_2510_07617.instDecidableOverlapsRight`,
  `Papers.arxiv_2510_07617.instDecidableWordsOverlap`,
  `Papers.arxiv_2510_07617.instDecidableIsOverlapFreeFinset`,
  `Papers.arxiv_2510_07617.reduceListOverlapFree`,
  `Papers.arxiv_2510_07617.isOverlapFreeSet_coe_reduceListOverlapFree`,
  `Papers.arxiv_2510_07617.isInverseEquiv_coe_reduceListOverlapFree`,
  `Papers.arxiv_2510_07617.exists_finite_overlapFree_isInverseEquiv`.
- `Papers.arxiv_2510_07617.isLengthReducing_freeAdjoinInvRel`,
  `Papers.arxiv_2510_07617.isTerminatingSystem_freeAdjoinInvRel`,
  `Papers.arxiv_2510_07617.eq_of_isCriticalPair_freeAdjoinInvRel`,
  `Papers.arxiv_2510_07617.isCriticalPairJoinable_freeAdjoinInvRel`,
  `Papers.arxiv_2510_07617.isConvergentSystem_freeAdjoinInvRel`,
  `Papers.arxiv_2510_07617.IsNormalFormWord`, `Papers.arxiv_2510_07617.exists_isNormalFormWord`,
  `Papers.arxiv_2510_07617.existsUnique_isNormalFormWord`,
  `Papers.arxiv_2510_07617.normalFormWord`.

## Source correspondence

- `monoids_and_invs.tex`:
  - Section 3 (`\label{S.main}`, lines 335–515):
    - Proposition 3.2 and Display `(3.1)`: `wordSetWeight`,
      `instDecidableOverlapsRight`, `instDecidableWordsOverlap`,
      `instDecidableIsOverlapFreeFinset`, `reduceListOverlapFree`,
      `isOverlapFreeSet_coe_reduceListOverlapFree`, `isInverseEquiv_coe_reduceListOverlapFree`,
      `exists_finite_overlapFree_isInverseEquiv`
    - Proposition 3.3 and Display `(3.2)`:
      `isLengthReducing_freeAdjoinInvRel`, `isTerminatingSystem_freeAdjoinInvRel`,
      `eq_of_isCriticalPair_freeAdjoinInvRel`, `isCriticalPairJoinable_freeAdjoinInvRel`,
      `isConvergentSystem_freeAdjoinInvRel`, `IsNormalFormWord`, `exists_isNormalFormWord`,
      `existsUnique_isNormalFormWord`, `normalFormWord`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07617

universe u

section OverlapFreeReduction

variable {X : Type u}

/-- Weight $\mathrm{wt}(U) = \sum_{w \in U} (|w| - 1)$ of a finite subset $U \subseteq
\langle X\rangle$. -/
def wordSetWeight (U : Finset (FreeMonoid X)) : ℕ :=
  ∑ w ∈ U, (w.toList.length - 1)

lemma wordSetWeight_def (U : Finset (FreeMonoid X)) :
    wordSetWeight U = ∑ w ∈ U, (w.toList.length - 1) := by rfl

@[simp, grind =] lemma wordSetWeight_empty :
    wordSetWeight (∅ : Finset (FreeMonoid X)) = 0 := Finset.sum_empty

private lemma eq_take_drop_of_mul_eq {u a b : FreeMonoid X} (h : u = a * b) :
    a = FreeMonoid.ofList (u.toList.take a.toList.length) ∧
      b = FreeMonoid.ofList (u.toList.drop a.toList.length) ∧
      a.toList.length < u.toList.length + 1 := by
  have hl : u.toList = a.toList ++ b.toList := congrArg FreeMonoid.toList h
  refine ⟨FreeMonoid.ext ?_, FreeMonoid.ext ?_, ?_⟩
  · rw [hl, List.take_left, FreeMonoid.toList_ofList]
  · rw [hl, List.drop_left, FreeMonoid.toList_ofList]
  · rw [hl, List.length_append]; omega

private lemma overlapsRight_iff_exists_range (u v : FreeMonoid X) :
    OverlapsRight u v ↔
      ∃ i ∈ Finset.range (u.toList.length + 1),
      ∃ j ∈ Finset.range (v.toList.length + 1),
        (u.toList.drop i = v.toList.take j ∧ u.toList.drop i ≠ [] ∧
          (u.toList.take i ≠ [] ∨ v.toList.drop j ≠ [])) := by
  rw [overlapsRight_iff]
  constructor
  · rintro ⟨a, b, c, hb, hac, hu, hv⟩
    rcases eq_take_drop_of_mul_eq hu with ⟨ha_eq, hb_eq, hi⟩
    rcases eq_take_drop_of_mul_eq hv with ⟨hb'_eq, hc_eq, hj⟩
    refine ⟨a.toList.length, Finset.mem_range.mpr hi, b.toList.length, Finset.mem_range.mpr hj, ?_⟩
    refine ⟨congrArg FreeMonoid.toList (hb_eq.symm.trans hb'_eq), ?_, ?_⟩
    · intro hnil; exact hb (hb_eq.trans (FreeMonoid.ext hnil))
    · exact hac.imp (fun ha hnil ↦ ha (ha_eq.trans (FreeMonoid.ext hnil)))
        (fun hc hnil ↦ hc (hc_eq.trans (FreeMonoid.ext hnil)))
  · rintro ⟨i, _, j, _, hbb', hb, hac⟩
    refine ⟨FreeMonoid.ofList (u.toList.take i), FreeMonoid.ofList (u.toList.drop i),
      FreeMonoid.ofList (v.toList.drop j),
      fun h ↦ hb (congrArg FreeMonoid.toList h),
      hac.imp (fun ha h ↦ ha (congrArg FreeMonoid.toList h))
        (fun hc h ↦ hc (congrArg FreeMonoid.toList h)), ?_, ?_⟩
    · exact FreeMonoid.ext (List.take_append_drop i u.toList).symm
    · rw [show FreeMonoid.ofList (u.toList.drop i) = FreeMonoid.ofList (v.toList.take j) from
        congrArg FreeMonoid.ofList hbb']
      exact FreeMonoid.ext (List.take_append_drop j v.toList).symm

/-- Computable decidability of directed word overlap `OverlapsRight u v` when `[DecidableEq X]`. -/
instance instDecidableOverlapsRight [DecidableEq X] (u v : FreeMonoid X) :
    Decidable (OverlapsRight u v) :=
  decidable_of_iff
    (((List.range (u.toList.length + 1)).any fun i ↦
        (List.range (v.toList.length + 1)).any fun j ↦
          decide (u.toList.drop i = v.toList.take j ∧ u.toList.drop i ≠ [] ∧
            (u.toList.take i ≠ [] ∨ v.toList.drop j ≠ []))) = true)
    (by
      rw [overlapsRight_iff_exists_range]
      simp only [List.any_eq_true, List.mem_range, Finset.mem_range, decide_eq_true_eq])

/-- Computable decidability of symmetric word overlap `WordsOverlap u v` when `[DecidableEq X]`. -/
instance instDecidableWordsOverlap [DecidableEq X] (u v : FreeMonoid X) :
    Decidable (WordsOverlap u v) :=
  decidable_of_iff (OverlapsRight u v ∨ OverlapsRight v u) (by exact wordsOverlap_iff.symm)

/-- Computable decidability of `IsOverlapFreeSet (U : Set (FreeMonoid X))` on a finite set `U`
when `[DecidableEq X]`. -/
instance instDecidableIsOverlapFreeFinset [DecidableEq X] (U : Finset (FreeMonoid X)) :
    Decidable (IsOverlapFreeSet (U : Set (FreeMonoid X))) :=
  decidable_of_iff ((∀ w ∈ U, w.toList ≠ []) ∧ ∀ u ∈ U, ∀ v ∈ U, ¬ WordsOverlap u v)
    (by simp only [isOverlapFreeSet_iff, Finset.mem_coe, ne_eq, FreeMonoid.ext_iff,
      FreeMonoid.toList_one])

private def decEqFreeMonoid [DecidableEq X] : DecidableEq (FreeMonoid X) :=
  fun u v ↦ decidable_of_iff (u.toList = v.toList) FreeMonoid.ext_iff.symm

private lemma length_pos_of_ne_one {w : FreeMonoid X} (hw : w ≠ 1) : 0 < w.toList.length :=
  Nat.pos_of_ne_zero fun h ↦ hw (FreeMonoid.ext (List.length_eq_zero_iff.mp h))

private lemma wordSetWeight_insert_le [DecidableEq (FreeMonoid X)]
    (U : Finset (FreeMonoid X)) (w : FreeMonoid X) :
    wordSetWeight (insert w U) ≤ wordSetWeight U + (w.toList.length - 1) := by
  by_cases hw : w ∈ U
  · rw [Finset.insert_eq_of_mem hw]; omega
  · rw [wordSetWeight_def, wordSetWeight_def, Finset.sum_insert hw]; omega

private lemma wordSetWeight_erase_add [DecidableEq (FreeMonoid X)]
    {U : Finset (FreeMonoid X)} {w : FreeMonoid X} (hw : w ∈ U) :
    wordSetWeight (U.erase w) + (w.toList.length - 1) = wordSetWeight U := by
  rw [wordSetWeight_def, wordSetWeight_def, Finset.sum_erase_add _ _ hw]

private def overlapStepSet [DecidableEq (FreeMonoid X)] (U : Finset (FreeMonoid X))
    (u v a b c : FreeMonoid X) : Finset (FreeMonoid X) :=
  if a = 1 then insert c (U.erase v)
  else if c = 1 then insert a (U.erase u)
  else insert a (insert b (U.erase u))

private lemma isInverseEquiv_insert_right_erase_mul [DecidableEq (FreeMonoid X)]
    {U : Finset (FreeMonoid X)} {b c v : FreeMonoid X}
    (hb_ne : b ≠ 1) (hc_ne : c ≠ 1) (hb : b ∈ (U : Set (FreeMonoid X))) (hv_eq : v = b * c)
    (hv : v ∈ U) :
    IsInverseEquiv (↑(insert c (U.erase v)) : Set (FreeMonoid X)) (U : Set (FreeMonoid X)) := by
  have hbc : b * c ∈ (U : Set (FreeMonoid X)) := hv_eq ▸ hv
  have h_uc : IsInverseEquiv ((U : Set (FreeMonoid X)) ∪ {c}) (U : Set (FreeMonoid X)) :=
    ⟨fun w hw ↦ AdjoinInv.isUnit_of_mem _ (Or.inl hw), fun w hw ↦ by
      rcases hw with hwU | rfl
      · exact AdjoinInv.isUnit_of_mem _ hwU
      · have hub := AdjoinInv.isUnit_of_mem (U : Set (FreeMonoid X)) hb
        have hubc := AdjoinInv.isUnit_of_mem (U : Set (FreeMonoid X)) hbc
        have hfac : AdjoinInv.of (U : Set (FreeMonoid X)) w =
            ↑(hub.unit⁻¹) * AdjoinInv.of (U : Set (FreeMonoid X)) (b * w) := by
          rw [map_mul, ← mul_assoc, hub.val_inv_mul, one_mul]
        exact hfac ▸ (Units.isUnit _).mul hubc⟩
  have hlen_b := length_pos_of_ne_one hb_ne; have hlen_c := length_pos_of_ne_one hc_ne
  have hne_b : b * c ≠ b := fun h ↦ by
    have := congrArg (fun x : FreeMonoid X ↦ x.toList.length) h
    rw [FreeMonoid.toList_mul, List.length_append] at this; omega
  have hne_c : b * c ≠ c := fun h ↦ by
    have := congrArg (fun x : FreeMonoid X ↦ x.toList.length) h
    rw [FreeMonoid.toList_mul, List.length_append] at this; omega
  have hset : (↑(insert c (U.erase v)) : Set (FreeMonoid X)) =
      (((U : Set (FreeMonoid X)) ∪ {c}) \ {b * c}) := by
    ext x; simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_union, Set.mem_singleton_iff, hv_eq]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨Or.inr hx, hx ▸ hne_c.symm⟩) (fun hx ↦ ⟨Or.inl hx.1, hx.2⟩),
      fun ⟨h1, h2⟩ ↦ h1.elim (fun hx ↦ Or.inr ⟨hx, h2⟩) Or.inl⟩
  rw [hset]
  exact (isInverseEquiv_diff_mul (Or.inl hb) (Or.inr rfl) hne_b hne_c).symm.trans h_uc

private lemma isInverseEquiv_insert_left_diff_mul {S : Set (FreeMonoid X)} {a b : FreeMonoid X}
    (ha_ne : a ≠ 1) (hb_ne : b ≠ 1) (hb : b ∈ S) (hab : a * b ∈ S) :
    IsInverseEquiv ((S ∪ {a}) \ {a * b}) S := by
  have h_sa : IsInverseEquiv (S ∪ {a}) S :=
    ⟨fun w hw ↦ AdjoinInv.isUnit_of_mem _ (Or.inl hw), fun w hw ↦ by
      rcases hw with hwS | rfl
      · exact AdjoinInv.isUnit_of_mem _ hwS
      · have hub := AdjoinInv.isUnit_of_mem S hb
        have huab := AdjoinInv.isUnit_of_mem S hab
        have hfac : AdjoinInv.of S w = AdjoinInv.of S (w * b) * ↑(hub.unit⁻¹) := by
          rw [map_mul, mul_assoc, hub.mul_val_inv, mul_one]
        exact hfac ▸ huab.mul (Units.isUnit _)⟩
  have hlen_a := length_pos_of_ne_one ha_ne; have hlen_b := length_pos_of_ne_one hb_ne
  have hne_a : a * b ≠ a := fun h ↦ by
    have := congrArg (fun x : FreeMonoid X ↦ x.toList.length) h
    rw [FreeMonoid.toList_mul, List.length_append] at this; omega
  have hne_b : a * b ≠ b := fun h ↦ by
    have := congrArg (fun x : FreeMonoid X ↦ x.toList.length) h
    rw [FreeMonoid.toList_mul, List.length_append] at this; omega
  exact (isInverseEquiv_diff_mul (Or.inr rfl) (Or.inl hb) hne_a hne_b).symm.trans h_sa

private lemma overlapStepSet_props [DecidableEq (FreeMonoid X)]
    {U : Finset (FreeMonoid X)} {u v a b c : FreeMonoid X}
    (hu : u ∈ U) (hv : v ∈ U) (hb : b ≠ 1) (hac : a ≠ 1 ∨ c ≠ 1)
    (hu_eq : u = a * b) (hv_eq : v = b * c) (hU1 : ∀ w ∈ U, w ≠ 1) :
    (∀ w ∈ overlapStepSet U u v a b c, w ≠ 1) ∧
      wordSetWeight (overlapStepSet U u v a b c) < wordSetWeight U ∧
      IsInverseEquiv (overlapStepSet U u v a b c : Set (FreeMonoid X))
        (U : Set (FreeMonoid X)) := by
  have hlen_b : 0 < b.toList.length := length_pos_of_ne_one hb
  unfold overlapStepSet
  by_cases ha1 : a = 1
  · simp only [ha1, ↓reduceIte]
    have hc : c ≠ 1 := hac.resolve_left (not_not.mpr ha1)
    have hlen_c := length_pos_of_ne_one hc
    have hlen_v : v.toList.length = b.toList.length + c.toList.length := by
      rw [hv_eq, FreeMonoid.toList_mul, List.length_append]
    refine ⟨fun w hw ↦ (Finset.mem_insert.mp hw).elim (· ▸ hc)
        (fun hw' ↦ hU1 w (Finset.mem_of_mem_erase hw')),
      by have := wordSetWeight_insert_le (U.erase v) c; have := wordSetWeight_erase_add hv; omega,
      isInverseEquiv_insert_right_erase_mul hb hc (by simpa [hu_eq, ha1] using hu) hv_eq hv⟩
  · simp only [ha1, ↓reduceIte]
    have ha : a ≠ 1 := ha1
    have hlen_a := length_pos_of_ne_one ha
    have hlen_u : u.toList.length = a.toList.length + b.toList.length := by
      rw [hu_eq, FreeMonoid.toList_mul, List.length_append]
    have hne_a : a * b ≠ a := fun h ↦ by
      have := congrArg (fun x : FreeMonoid X ↦ x.toList.length) h
      rw [FreeMonoid.toList_mul, List.length_append] at this; omega
    have hne_b : a * b ≠ b := fun h ↦ by
      have := congrArg (fun x : FreeMonoid X ↦ x.toList.length) h
      rw [FreeMonoid.toList_mul, List.length_append] at this; omega
    by_cases hc1 : c = 1
    · simp only [hc1, ↓reduceIte]
      have hset : (↑(insert a (U.erase u)) : Set (FreeMonoid X)) =
          (((U : Set (FreeMonoid X)) ∪ {a}) \ {a * b}) := by
        ext x; simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
          Finset.mem_coe, Set.mem_union, Set.mem_singleton_iff, hu_eq]
        exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨Or.inr hx, hx ▸ hne_a.symm⟩)
            (fun hx ↦ ⟨Or.inl hx.1, hx.2⟩),
          fun ⟨h1, h2⟩ ↦ h1.elim (fun hx ↦ Or.inr ⟨hx, h2⟩) Or.inl⟩
      refine ⟨fun w hw ↦ (Finset.mem_insert.mp hw).elim (· ▸ ha)
          (fun hw' ↦ hU1 w (Finset.mem_of_mem_erase hw')),
        by have := wordSetWeight_insert_le (U.erase u) a; have := wordSetWeight_erase_add hu; omega,
        ?_⟩
      rw [hset]
      exact isInverseEquiv_insert_left_diff_mul ha hb (by simpa [hv_eq, hc1] using hv) (hu_eq ▸ hu)
    · simp only [hc1, ↓reduceIte]
      have h_ub : IsInverseEquiv ((U : Set (FreeMonoid X)) ∪ {b}) (U : Set (FreeMonoid X)) :=
        isInverseEquiv_union_singleton_of_divisors (hv_eq ▸ hv) (hu_eq ▸ hu) ⟨c, rfl⟩ ⟨a, rfl⟩
      have hset : (↑(insert a (insert b (U.erase u))) : Set (FreeMonoid X)) =
          ((((U : Set (FreeMonoid X)) ∪ {b}) ∪ {a}) \ {a * b}) := by
        ext x; simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
          Finset.mem_coe, Set.mem_union, Set.mem_singleton_iff, hu_eq]
        exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨Or.inr hx, hx ▸ hne_a.symm⟩)
            (fun h' ↦ h'.elim (fun hx ↦ ⟨Or.inl (Or.inr hx), hx ▸ hne_b.symm⟩)
              (fun hx ↦ ⟨Or.inl (Or.inl hx.1), hx.2⟩)),
          fun ⟨h1, h2⟩ ↦ h1.elim
            (fun h' ↦ h'.elim (fun hx ↦ Or.inr (Or.inr ⟨hx, h2⟩)) (fun hx ↦ Or.inr (Or.inl hx)))
            Or.inl⟩
      refine ⟨fun w hw ↦ (Finset.mem_insert.mp hw).elim (· ▸ ha)
          (fun hw' ↦ (Finset.mem_insert.mp hw').elim (· ▸ hb)
            (fun hw'' ↦ hU1 w (Finset.mem_of_mem_erase hw''))),
        by have := wordSetWeight_insert_le (insert b (U.erase u)) a
           have := wordSetWeight_insert_le (U.erase u) b
           have := wordSetWeight_erase_add hu; omega, ?_⟩
      rw [hset]
      exact (isInverseEquiv_insert_left_diff_mul ha hb (Or.inr rfl)
        (Or.inl (hu_eq ▸ hu))).trans h_ub

private def findOverlapInList [DecidableEq X] (L : List (FreeMonoid X)) :
    Option (FreeMonoid X × FreeMonoid X × FreeMonoid X × FreeMonoid X × FreeMonoid X) :=
  L.findSome? fun u ↦
    L.findSome? fun v ↦
      (List.range (u.toList.length + 1)).findSome? fun i ↦
        (List.range (v.toList.length + 1)).findSome? fun j ↦
          if u.toList.drop i = v.toList.take j ∧ u.toList.drop i ≠ [] ∧
              (u.toList.take i ≠ [] ∨ v.toList.drop j ≠ []) then
            some (u, v, FreeMonoid.ofList (u.toList.take i),
              FreeMonoid.ofList (u.toList.drop i), FreeMonoid.ofList (v.toList.drop j))
          else none

private lemma findOverlapInList_some [DecidableEq X] {L : List (FreeMonoid X)}
    {u v a b c : FreeMonoid X} (h : findOverlapInList L = some (u, v, a, b, c)) :
    u ∈ L ∧ v ∈ L ∧ b ≠ 1 ∧ (a ≠ 1 ∨ c ≠ 1) ∧ u = a * b ∧ v = b * c := by
  unfold findOverlapInList at h
  rcases List.exists_of_findSome?_eq_some h with ⟨u', hu', h1⟩
  rcases List.exists_of_findSome?_eq_some h1 with ⟨v', hv', h2⟩
  rcases List.exists_of_findSome?_eq_some h2 with ⟨i, _, h3⟩
  rcases List.exists_of_findSome?_eq_some h3 with ⟨j, _, h4⟩
  split_ifs at h4 with hcond
  injection h4 with heq
  rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
  rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
  rcases Prod.mk.inj heq2 with ⟨rfl, heq3⟩
  rcases Prod.mk.inj heq3 with ⟨rfl, rfl⟩
  rcases hcond with ⟨hbb', hb, hac⟩
  refine ⟨hu', hv', fun h0 ↦ hb (congrArg FreeMonoid.toList h0),
    hac.imp (fun ha h0 ↦ ha (congrArg FreeMonoid.toList h0))
      (fun hc h0 ↦ hc (congrArg FreeMonoid.toList h0)), ?_, ?_⟩
  · exact FreeMonoid.ext (List.take_append_drop i u'.toList).symm
  · rw [show FreeMonoid.ofList (u'.toList.drop i) = FreeMonoid.ofList (v'.toList.take j) from
      congrArg FreeMonoid.ofList hbb']
    exact FreeMonoid.ext (List.take_append_drop j v'.toList).symm

private lemma findOverlapInList_none [DecidableEq X] {U : Finset (FreeMonoid X)}
    {L : List (FreeMonoid X)} (hLU : ∀ x, x ∈ L ↔ x ∈ U)
    (h1 : ∀ w ∈ U, w ≠ 1) (h : findOverlapInList L = none) :
    IsOverlapFreeSet (U : Set (FreeMonoid X)) := by
  rw [isOverlapFreeSet_iff]
  refine ⟨fun w hw ↦ h1 w hw, fun u hu v hv hov ↦ ?_⟩
  have not_ovR : ∀ x ∈ U, ∀ y ∈ U, ¬ OverlapsRight x y := by
    intro x hx y hy hxy
    rcases (overlapsRight_iff_exists_range x y).mp hxy with ⟨i, hi, j, hj, hcond⟩
    unfold findOverlapInList at h
    have hnone1 := List.findSome?_eq_none_iff.mp h x ((hLU x).mpr hx)
    have hnone2 := List.findSome?_eq_none_iff.mp hnone1 y ((hLU y).mpr hy)
    have hnone3 := List.findSome?_eq_none_iff.mp hnone2 i
      (List.mem_range.mpr (Finset.mem_range.mp hi))
    have hnone4 := List.findSome?_eq_none_iff.mp hnone3 j
      (List.mem_range.mpr (Finset.mem_range.mp hj))
    rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hcond))] at hnone4
    cases hnone4
  rcases wordsOverlap_iff.mp hov with huv | hvu
  · exact not_ovR u hu v hv huv
  · exact not_ovR v hv u hu hvu

private def overlapStepList [DecidableEq X] (L : List (FreeMonoid X))
    (u v a b c : FreeMonoid X) : List (FreeMonoid X) :=
  let _ : DecidableEq (FreeMonoid X) := decEqFreeMonoid
  if a = 1 then c :: L.filter (· ≠ v)
  else if c = 1 then a :: L.filter (· ≠ u)
  else a :: b :: L.filter (· ≠ u)

private lemma toFinset_overlapStepList [DecidableEq X] (L : List (FreeMonoid X))
    (u v a b c : FreeMonoid X) :
    let _ : DecidableEq (FreeMonoid X) := decEqFreeMonoid
    (overlapStepList L u v a b c).toFinset = overlapStepSet L.toFinset u v a b c := by
  let _ : DecidableEq (FreeMonoid X) := decEqFreeMonoid
  unfold overlapStepList overlapStepSet
  split_ifs <;>
    (ext x; simp only [List.toFinset_cons, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      Finset.mem_insert, Finset.mem_erase, and_comm])

private def reduceListAux [DecidableEq X] (L : List (FreeMonoid X))
    (hL1 : ∀ w ∈ L, w ≠ 1) :
    { T : Finset (FreeMonoid X) //
      IsOverlapFreeSet (T : Set (FreeMonoid X)) ∧
        IsInverseEquiv (T : Set (FreeMonoid X)) ({w | w ∈ L} : Set (FreeMonoid X)) } :=
  let _ : DecidableEq (FreeMonoid X) := decEqFreeMonoid
  have hsetL : (L.toFinset : Set (FreeMonoid X)) = {w | w ∈ L} := by ext; simp
  match hfind : findOverlapInList L with
  | none =>
    ⟨L.toFinset,
      findOverlapInList_none (fun _ ↦ List.mem_toFinset.symm)
        (fun w hw ↦ hL1 w (List.mem_toFinset.mp hw)) hfind,
      hsetL ▸ IsInverseEquiv.refl _⟩
  | some (u, v, a, b, c) =>
    have hp := findOverlapInList_some hfind
    have huU : u ∈ L.toFinset := List.mem_toFinset.mpr hp.1
    have hvU : v ∈ L.toFinset := List.mem_toFinset.mpr hp.2.1
    have hU1 : ∀ w ∈ L.toFinset, w ≠ 1 := fun w hw ↦ hL1 w (List.mem_toFinset.mp hw)
    have hstep := overlapStepSet_props huU hvU hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hU1
    have htf : (overlapStepList L u v a b c).toFinset = overlapStepSet L.toFinset u v a b c :=
      toFinset_overlapStepList L u v a b c
    have hwt_lt : wordSetWeight (overlapStepList L u v a b c).toFinset <
        wordSetWeight L.toFinset := htf ▸ hstep.2.1
    have hL'1 : ∀ w ∈ overlapStepList L u v a b c, w ≠ 1 :=
      fun w hw ↦ hstep.1 w (htf ▸ List.mem_toFinset.mpr hw)
    let res := reduceListAux (overlapStepList L u v a b c) hL'1
    have hsetL' : ({w | w ∈ overlapStepList L u v a b c} : Set (FreeMonoid X)) =
        (overlapStepSet L.toFinset u v a b c : Set (FreeMonoid X)) := by
      rw [← htf]; ext; simp
    ⟨res.1, res.2.1, res.2.2.trans (hsetL' ▸ hsetL ▸ hstep.2.2)⟩
termination_by
  let _ : DecidableEq (FreeMonoid X) := decEqFreeMonoid
  wordSetWeight L.toFinset
decreasing_by exact hwt_lt

/-- Computable overlap-elimination algorithm on a finite list $L$ of words in $\langle X\rangle$,
returning a finite overlap-free subset $T \subseteq \langle X\rangle \setminus \{1\}$
inverse-equivalent to the set of elements of $L$. -/
def reduceListOverlapFree [DecidableEq X] (L : List (FreeMonoid X)) : Finset (FreeMonoid X) :=
  (reduceListAux (L.filter (fun w ↦ w.toList ≠ []))
    (fun _ hw ↦ fun h0 ↦ of_decide_eq_true (List.mem_filter.mp hw).2
      (congrArg FreeMonoid.toList h0))).1

/-- `reduceListOverlapFree L` is overlap-free. -/
theorem isOverlapFreeSet_coe_reduceListOverlapFree [DecidableEq X] (L : List (FreeMonoid X)) :
    IsOverlapFreeSet (reduceListOverlapFree L : Set (FreeMonoid X)) := by
  unfold reduceListOverlapFree
  exact (reduceListAux (L.filter (fun w ↦ w.toList ≠ [])) _).2.1

/-- `reduceListOverlapFree L` is inverse-equivalent to `{w | w ∈ L}`. -/
theorem isInverseEquiv_coe_reduceListOverlapFree [DecidableEq X] (L : List (FreeMonoid X)) :
    IsInverseEquiv (reduceListOverlapFree L : Set (FreeMonoid X))
      ({w | w ∈ L} : Set (FreeMonoid X)) := by
  have h1 : IsInverseEquiv (reduceListOverlapFree L : Set (FreeMonoid X))
      ({w | w ∈ L.filter (fun w ↦ w.toList ≠ [])} : Set (FreeMonoid X)) := by
    unfold reduceListOverlapFree
    exact (reduceListAux (L.filter (fun w ↦ w.toList ≠ [])) _).2.2
  have hset : ({w | w ∈ L.filter (fun w ↦ w.toList ≠ [])} : Set (FreeMonoid X)) =
      ({w | w ∈ L} : Set (FreeMonoid X)) \ {1} := by
    ext x; simp only [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, Set.mem_sdiff,
      Set.mem_singleton_iff, ne_eq, FreeMonoid.ext_iff, FreeMonoid.toList_one]
  rw [hset] at h1
  exact h1.trans (isInverseEquiv_diff_singleton_one _)

/-- Every finite subset $S \subseteq \langle X\rangle$ admits a finite overlap-free subset
$T \subseteq \langle X\rangle \setminus \{1\}$ inverse-equivalent to $S$. -/
theorem exists_finite_overlapFree_isInverseEquiv {S : Set (FreeMonoid X)} (hS : S.Finite) :
    ∃ T : Set (FreeMonoid X), T.Finite ∧ IsOverlapFreeSet T ∧ IsInverseEquiv T S := by
  classical
  let L := hS.toFinset.toList
  have hset : ({w | w ∈ L} : Set (FreeMonoid X)) = S := by
    ext x; simp [L]
  exact ⟨(reduceListOverlapFree L : Set (FreeMonoid X)), Finset.finite_toSet _,
    isOverlapFreeSet_coe_reduceListOverlapFree L,
    hset ▸ isInverseEquiv_coe_reduceListOverlapFree L⟩

end OverlapFreeReduction

/-! ### 2. Convergence and Normal Forms for $\langle X : \mathbf{i}(T)\rangle$ -/

section NormalForms

variable {X : Type u}

/-- The inverse-cancellation rewriting system `freeAdjoinInvRel X T` on `FreeMonoid (X ⊕ T)` is
length-reducing for every subset $T \subseteq \langle X\rangle$. -/
theorem isLengthReducing_freeAdjoinInvRel (T : Set (FreeMonoid X)) :
    PaperLib.FreeMonoid.IsLengthReducing (freeAdjoinInvRel X T) := by
  rw [PaperLib.FreeMonoid.isLengthReducing_iff]
  intro l r hlr
  rcases freeAdjoinInvRel_iff.mp hlr with ⟨s, hls | hls, rfl⟩
  · subst hls
    simp only [FreeMonoid.toList_one, List.length_nil, FreeMonoid.toList_mul, List.length_append,
      toList_embedWord, List.length_map, toList_invGen, List.length_singleton]
    omega
  · subst hls
    simp only [FreeMonoid.toList_one, List.length_nil, FreeMonoid.toList_mul, List.length_append,
      toList_embedWord, List.length_map, toList_invGen, List.length_singleton]
    omega

/-- The rewriting system `freeAdjoinInvRel X T` is terminating for every subset
$T \subseteq \langle X\rangle$. -/
theorem isTerminatingSystem_freeAdjoinInvRel (T : Set (FreeMonoid X)) :
    PaperLib.FreeMonoid.IsTerminatingSystem (freeAdjoinInvRel X T) :=
  (isLengthReducing_freeAdjoinInvRel T).isTerminatingSystem

/-- Monoid homomorphism counting occurrences of formal-inverse generators in a word on $X \oplus T$.
-/
def inrCount {T : Set (FreeMonoid X)} : FreeMonoid (X ⊕ T) →* Multiplicative ℕ :=
  FreeMonoid.lift fun z ↦ match z with
    | .inl _ => 1
    | .inr _ => Multiplicative.ofAdd 1

lemma toAdd_inrCount_mul {T : Set (FreeMonoid X)} (u v : FreeMonoid (X ⊕ T)) :
    Multiplicative.toAdd (inrCount (u * v)) =
      Multiplicative.toAdd (inrCount u) + Multiplicative.toAdd (inrCount v) := by
  rw [map_mul, toAdd_mul]

lemma toAdd_inrCount_one {T : Set (FreeMonoid X)} :
    Multiplicative.toAdd (inrCount (1 : FreeMonoid (X ⊕ T))) = 0 := by
  rw [map_one, toAdd_one]

lemma toAdd_inrCount_invGen {T : Set (FreeMonoid X)} (t : T) :
    Multiplicative.toAdd (inrCount (invGen T t)) = 1 := by
  rw [invGen_def, inrCount, FreeMonoid.lift_eval_of, toAdd_ofAdd]

lemma toAdd_inrCount_embedWord {T : Set (FreeMonoid X)} (w : FreeMonoid X) :
    Multiplicative.toAdd (inrCount (embedWord X T w)) = 0 := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one, toAdd_inrCount_one]
  | of_mul x u ih =>
    have hx : Multiplicative.toAdd (inrCount (embedWord X T (FreeMonoid.of x))) = 0 := by
      rw [embedWord_of, inrCount, FreeMonoid.lift_eval_of, toAdd_one]
    rw [map_mul, toAdd_inrCount_mul, hx, ih, zero_add]

private lemma toAdd_inrCount_rule {T : Set (FreeMonoid X)} {l r : FreeMonoid (X ⊕ T)}
    (h : freeAdjoinInvRel X T l r) : Multiplicative.toAdd (inrCount l) = 1 := by
  rcases freeAdjoinInvRel_iff.mp h with ⟨s, rfl | rfl, rfl⟩
  · rw [toAdd_inrCount_mul, toAdd_inrCount_embedWord, toAdd_inrCount_invGen, zero_add]
  · rw [toAdd_inrCount_mul, toAdd_inrCount_invGen, toAdd_inrCount_embedWord, add_zero]

lemma eq_embedWord_of_toAdd_inrCount_eq_zero {T : Set (FreeMonoid X)}
    {u : FreeMonoid (X ⊕ T)} (h : Multiplicative.toAdd (inrCount u) = 0) :
    ∃ w : FreeMonoid X, u = embedWord X T w := by
  induction u using FreeMonoid.inductionOn' with
  | one => exact ⟨1, (map_one _).symm⟩
  | of_mul z v ih =>
    rw [toAdd_inrCount_mul] at h
    rcases z with x | t
    · rw [inrCount, FreeMonoid.lift_eval_of, toAdd_one, zero_add] at h
      rcases ih h with ⟨w, rfl⟩
      exact ⟨FreeMonoid.of x * w, by rw [map_mul, embedWord_of]⟩
    · exfalso
      have ht : Multiplicative.toAdd (inrCount (FreeMonoid.of (.inr t))) = 1 := by
        rw [inrCount, FreeMonoid.lift_eval_of, toAdd_ofAdd]
      rw [ht] at h
      omega

private lemma eq_one_of_length_eq_zero {α : Type*} {w : FreeMonoid α}
    (h : w.toList.length = 0) : w = 1 :=
  FreeMonoid.ext (List.length_eq_zero_iff.mp h)

lemma invGen_not_mem_embedWord {T : Set (FreeMonoid X)} (t : T) (w : FreeMonoid X) :
    Sum.inr t ∉ (embedWord X T w).toList := by
  rw [toList_embedWord, List.mem_map]
  rintro ⟨_, _, h⟩
  cases h

lemma eq_of_mul_invGen_eq_mul_invGen {T : Set (FreeMonoid X)}
    {u₁ u₂ : FreeMonoid (X ⊕ T)} {t₁ t₂ : T}
    (h : u₁ * invGen T t₁ = u₂ * invGen T t₂) : u₁ = u₂ ∧ t₁ = t₂ := by
  have hl : u₁.toList ++ [Sum.inr t₁] = u₂.toList ++ [Sum.inr t₂] := by
    simpa only [FreeMonoid.toList_mul, toList_invGen] using congrArg FreeMonoid.toList h
  have hlen : u₁.toList.length = u₂.toList.length := by
    have := congrArg List.length hl
    simp only [List.length_append, List.length_singleton] at this
    omega
  rcases List.append_inj hl hlen with ⟨hu, ht⟩
  exact ⟨FreeMonoid.ext hu, Sum.inr.inj (List.singleton_inj.mp ht)⟩

lemma eq_of_invGen_mul_eq_invGen_mul {T : Set (FreeMonoid X)}
    {u₁ u₂ : FreeMonoid (X ⊕ T)} {t₁ t₂ : T}
    (h : invGen T t₁ * u₁ = invGen T t₂ * u₂) : t₁ = t₂ ∧ u₁ = u₂ := by
  have hl : Sum.inr t₁ :: u₁.toList = Sum.inr t₂ :: u₂.toList := by
    simpa only [FreeMonoid.toList_mul, toList_invGen, List.singleton_append] using
      congrArg FreeMonoid.toList h
  injection hl with ht hu
  exact ⟨Sum.inr.inj ht, FreeMonoid.ext hu⟩

lemma split_head_invGen {T : Set (FreeMonoid X)} {u v : FreeMonoid (X ⊕ T)} {t : T}
    (hu : u ≠ 1) (h : (u * v).toList.head? = some (Sum.inr t)) :
    ∃ u' : FreeMonoid (X ⊕ T), u = invGen T t * u' := by
  have hu_nil : u.toList ≠ [] := List.length_pos_iff_ne_nil.mp (length_pos_of_ne_one hu)
  rw [FreeMonoid.toList_mul, List.head?_append_of_ne_nil _ hu_nil] at h
  cases hu_list : u.toList with
  | nil => exact False.elim (hu_nil hu_list)
  | cons hd tl =>
    rw [hu_list] at h; injection h with hhd
    exact ⟨FreeMonoid.ofList tl, FreeMonoid.ext (by simp [invGen_def, hu_list, hhd])⟩

lemma split_last_invGen {T : Set (FreeMonoid X)} {u v : FreeMonoid (X ⊕ T)} {t : T}
    (hv : v ≠ 1) (h : (u * v).toList.getLast? = some (Sum.inr t)) :
    ∃ v' : FreeMonoid (X ⊕ T), v = v' * invGen T t := by
  have hv_nil : v.toList ≠ [] := List.length_pos_iff_ne_nil.mp (length_pos_of_ne_one hv)
  rw [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hv_nil,
    List.getLast?_eq_some_getLast hv_nil] at h
  refine ⟨FreeMonoid.ofList v.toList.dropLast, FreeMonoid.ext ?_⟩
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, toList_invGen, ← Option.some.inj h,
    List.dropLast_append_getLast hv_nil]

lemma head_invGen_mul {T : Set (FreeMonoid X)} (t : T) (u : FreeMonoid (X ⊕ T)) :
    (invGen T t * u).toList.head? = some (Sum.inr t) := by
  rw [FreeMonoid.toList_mul, toList_invGen]; rfl

lemma getLast_mul_invGen {T : Set (FreeMonoid X)} (u : FreeMonoid (X ⊕ T)) (t : T) :
    (u * invGen T t).toList.getLast? = some (Sum.inr t) := by
  rw [FreeMonoid.toList_mul, toList_invGen,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl

lemma not_head_embedWord_mul {T : Set (FreeMonoid X)} {w : FreeMonoid X}
    (hw : w ≠ 1) (u : FreeMonoid (X ⊕ T)) (t : T) :
    (embedWord X T w * u).toList.head? ≠ some (Sum.inr t) := by
  intro h
  have hnil : (embedWord X T w).toList ≠ [] :=
    List.length_pos_iff_ne_nil.mp (length_pos_of_ne_one (by simpa using hw))
  rw [FreeMonoid.toList_mul, List.head?_append_of_ne_nil _ hnil] at h
  exact invGen_not_mem_embedWord t w (List.mem_of_head? h)

lemma not_getLast_mul_embedWord {T : Set (FreeMonoid X)} (u : FreeMonoid (X ⊕ T))
    {w : FreeMonoid X} (hw : w ≠ 1) (t : T) :
    (u * embedWord X T w).toList.getLast? ≠ some (Sum.inr t) := by
  intro h
  have hnil : (embedWord X T w).toList ≠ [] :=
    List.length_pos_iff_ne_nil.mp (length_pos_of_ne_one (by simpa using hw))
  rw [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hnil] at h
  exact invGen_not_mem_embedWord t w (List.mem_of_getLast? h)

/-- Every critical pair `(u, v)` (inclusion or overlap) of `freeAdjoinInvRel X T` for an
overlap-free subset $T \subseteq \langle X\rangle \setminus \{1\}$ satisfies `u = v`. -/
theorem eq_of_isCriticalPair_freeAdjoinInvRel {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {u v : FreeMonoid (X ⊕ T)}
    (hcp : PaperLib.FreeMonoid.IsCriticalPair (freeAdjoinInvRel X T) u v) : u = v := by
  rcases PaperLib.FreeMonoid.isCriticalPair_iff.mp hcp with hov | hinc
  · rcases PaperLib.FreeMonoid.isOverlapCriticalPair_iff.mp hov with
      ⟨l₁, r₁, l₂, r₂, a, b, c, h₁, h₂, hb, hl₁, hl₂, rfl, rfl⟩
    have hc₁ := toAdd_inrCount_rule h₁; have hc₂ := toAdd_inrCount_rule h₂
    rcases freeAdjoinInvRel_iff.mp h₁ with ⟨t₁, ht₁, rfl⟩
    rcases freeAdjoinInvRel_iff.mp h₂ with ⟨t₂, ht₂, rfl⟩
    rw [one_mul, mul_one]
    have hca : Multiplicative.toAdd (inrCount a) + Multiplicative.toAdd (inrCount b) = 1 := by
      simpa only [hl₁, toAdd_inrCount_mul] using hc₁
    have hcb : Multiplicative.toAdd (inrCount b) + Multiplicative.toAdd (inrCount c) = 1 := by
      simpa only [hl₂, toAdd_inrCount_mul] using hc₂
    rcases (by omega : Multiplicative.toAdd (inrCount b) = 0 ∨
        Multiplicative.toAdd (inrCount b) = 1) with hb0 | hb1
    · rcases eq_embedWord_of_toAdd_inrCount_eq_zero hb0 with ⟨bw, rfl⟩
      have hbw_ne : bw ≠ 1 := fun h0 ↦ hb (by rw [h0, map_one])
      rcases ht₁ with hl₁_eq | hl₁_eq
      · exact False.elim (not_getLast_mul_embedWord a hbw_ne t₁
          (hl₁ ▸ hl₁_eq ▸ getLast_mul_invGen _ _))
      · rcases ht₂ with hl₂_eq | hl₂_eq
        · have ha_ne : a ≠ 1 := fun ha1 ↦ by rw [ha1, toAdd_inrCount_one, zero_add] at hca; omega
          have hc_ne : c ≠ 1 := fun hc1 ↦ by rw [hc1, toAdd_inrCount_one, add_zero] at hcb; omega
          rcases split_head_invGen ha_ne (hl₁ ▸ hl₁_eq ▸ head_invGen_mul _ _) with ⟨a', rfl⟩
          rcases split_last_invGen hc_ne (hl₂ ▸ hl₂_eq ▸ getLast_mul_invGen _ _) with ⟨c', rfl⟩
          have ha'0 : Multiplicative.toAdd (inrCount a') = 0 := by
            rw [toAdd_inrCount_mul, toAdd_inrCount_invGen] at hca; omega
          have hc'0 : Multiplicative.toAdd (inrCount c') = 0 := by
            rw [toAdd_inrCount_mul, toAdd_inrCount_invGen] at hcb; omega
          rcases eq_embedWord_of_toAdd_inrCount_eq_zero ha'0 with ⟨aw, rfl⟩
          rcases eq_embedWord_of_toAdd_inrCount_eq_zero hc'0 with ⟨cw, rfl⟩
          have ht₁_eq : t₁.1 = aw * bw := embedWord_injective X T <| by
            rw [map_mul]
            exact mul_left_cancel (a := invGen T t₁) (by rw [← hl₁_eq, hl₁, mul_assoc])
          have ht₂_eq : t₂.1 = bw * cw := embedWord_injective X T <| by
            rw [map_mul]
            exact mul_right_cancel (b := invGen T t₂) (by rw [← hl₂_eq, hl₂, ← mul_assoc])
          by_cases hacw : aw = 1 ∧ cw = 1
          · rcases hacw with ⟨rfl, rfl⟩
            rw [one_mul] at ht₁_eq; rw [mul_one] at ht₂_eq
            cases Subtype.ext (ht₁_eq.trans ht₂_eq.symm)
            rw [map_one, one_mul, mul_one]
          · exfalso
            have hac_or : aw ≠ 1 ∨ cw ≠ 1 := by
              by_cases haw : aw = 1
              exacts [Or.inr fun hcw ↦ hacw ⟨haw, hcw⟩, Or.inl haw]
            exact hT.not_wordsOverlap t₁.2 t₂.2
              (wordsOverlap_iff.mpr (Or.inl ⟨aw, bw, cw, hbw_ne, hac_or, ht₁_eq, ht₂_eq⟩))
        · exact False.elim (not_head_embedWord_mul hbw_ne c t₂
            (hl₂ ▸ hl₂_eq ▸ head_invGen_mul _ _))
    · have ha0 : Multiplicative.toAdd (inrCount a) = 0 := by omega
      have hc0 : Multiplicative.toAdd (inrCount c) = 0 := by omega
      rcases eq_embedWord_of_toAdd_inrCount_eq_zero ha0 with ⟨aw, rfl⟩
      rcases eq_embedWord_of_toAdd_inrCount_eq_zero hc0 with ⟨cw, rfl⟩
      rcases ht₁ with hl₁_eq | hl₁_eq <;> rcases ht₂ with hl₂_eq | hl₂_eq
      · by_cases hcw1 : cw = 1
        · subst hcw1; rw [map_one] at hl₂ ⊢; rw [mul_one] at hl₂
          have ht₁_eq : t₁.1 = aw * t₂.1 ∧ t₁ = t₂ := by
            rcases eq_of_mul_invGen_eq_mul_invGen
                (hl₁_eq.symm.trans (by rw [hl₁, ← hl₂, hl₂_eq, ← mul_assoc])) with ⟨hemb, htt⟩
            exact ⟨embedWord_injective X T (by rw [map_mul]; exact hemb), htt⟩
          rcases ht₁_eq with ⟨ht₁_eq, rfl⟩
          have haw1 : aw = 1 := eq_one_of_length_eq_zero <| by
            have := congrArg (fun w : FreeMonoid X ↦ w.toList.length) ht₁_eq
            rw [FreeMonoid.toList_mul, List.length_append] at this; omega
          rw [haw1, map_one]
        · exact False.elim (not_getLast_mul_embedWord b hcw1 t₂
            (hl₂ ▸ hl₂_eq ▸ getLast_mul_invGen _ _))
      · rcases split_head_invGen hb (hl₂ ▸ hl₂_eq ▸ head_invGen_mul _ _) with ⟨b', rfl⟩
        have hb'0 : Multiplicative.toAdd (inrCount b') = 0 := by
          rw [toAdd_inrCount_mul, toAdd_inrCount_invGen] at hb1; omega
        rcases eq_embedWord_of_toAdd_inrCount_eq_zero hb'0 with ⟨bw, rfl⟩
        have hbw1 : bw = 1 := by
          by_contra hbw_ne
          exact not_getLast_mul_embedWord (embedWord X T aw * invGen T t₂) hbw_ne t₁
            (by simpa only [mul_assoc, ← hl₁, hl₁_eq] using getLast_mul_invGen _ _)
        subst hbw1; rw [map_one, mul_one] at hl₁ hl₂
        rcases eq_of_mul_invGen_eq_mul_invGen (hl₁_eq.symm.trans hl₁) with ⟨ht₁_eq, rfl⟩
        rcases eq_of_invGen_mul_eq_invGen_mul (hl₂_eq.symm.trans hl₂) with ⟨_, ht₂_eq⟩
        exact ht₂_eq.symm.trans ht₁_eq
      · exfalso
        by_cases haw1 : aw = 1
        · subst haw1; rw [map_one, one_mul] at hl₁
          by_cases hcw1 : cw = 1
          · subst hcw1; rw [map_one, mul_one] at hl₂
            exact not_head_embedWord_mul (hT.ne_one t₂.2) (invGen T t₂) t₁
              (hl₂_eq ▸ hl₂.trans hl₁.symm ▸ hl₁_eq ▸ head_invGen_mul _ _)
          · exact not_getLast_mul_embedWord b hcw1 t₂ (hl₂ ▸ hl₂_eq ▸ getLast_mul_invGen _ _)
        · exact not_head_embedWord_mul haw1 b t₁ (hl₁ ▸ hl₁_eq ▸ head_invGen_mul _ _)
      · by_cases haw1 : aw = 1
        · subst haw1; rw [map_one, one_mul] at hl₁; rw [map_one]
          rcases eq_of_invGen_mul_eq_invGen_mul
              (hl₂_eq.symm.trans (by rw [hl₂, ← hl₁, hl₁_eq, mul_assoc])) with ⟨rfl, hemb⟩
          have ht₂_eq : t₂.1 = t₂.1 * cw := embedWord_injective X T (by rw [map_mul, ← hemb])
          have hcw1 : cw = 1 := eq_one_of_length_eq_zero <| by
            have := congrArg (fun w : FreeMonoid X ↦ w.toList.length) ht₂_eq
            rw [FreeMonoid.toList_mul, List.length_append] at this; omega
          rw [hcw1, map_one]
        · exact False.elim (not_head_embedWord_mul haw1 b t₁
            (hl₁ ▸ hl₁_eq ▸ head_invGen_mul _ _))
  · rcases PaperLib.FreeMonoid.isInclusionCriticalPair_iff.mp hinc with
      ⟨l₁, r₁, l₂, r₂, a, c, h₁, h₂, hl₁, rfl, rfl⟩
    have hc₁ := toAdd_inrCount_rule h₁; have hc₂ := toAdd_inrCount_rule h₂
    rcases freeAdjoinInvRel_iff.mp h₁ with ⟨t₁, ht₁, rfl⟩
    rcases freeAdjoinInvRel_iff.mp h₂ with ⟨t₂, ht₂, rfl⟩
    rw [mul_one]
    have hsum : Multiplicative.toAdd (inrCount a) + 1 + Multiplicative.toAdd (inrCount c) = 1 := by
      have h := hc₁; rw [hl₁, toAdd_inrCount_mul, toAdd_inrCount_mul, hc₂] at h; exact h
    have ha0 : Multiplicative.toAdd (inrCount a) = 0 := by omega
    have hc0 : Multiplicative.toAdd (inrCount c) = 0 := by omega
    rcases eq_embedWord_of_toAdd_inrCount_eq_zero ha0 with ⟨aw, rfl⟩
    rcases eq_embedWord_of_toAdd_inrCount_eq_zero hc0 with ⟨cw, rfl⟩
    rcases ht₁ with hl₁_eq | hl₁_eq <;> rcases ht₂ with hl₂_eq | hl₂_eq
    · by_cases hcw1 : cw = 1
      · subst hcw1; rw [map_one, mul_one, hl₂_eq, ← mul_assoc, ← map_mul] at hl₁
        rcases eq_of_mul_invGen_eq_mul_invGen (hl₁_eq.symm.trans hl₁) with ⟨hemb, rfl⟩
        have ht_eq : t₁.1 = aw * t₁.1 := embedWord_injective X T hemb
        have haw1 : aw = 1 := eq_one_of_length_eq_zero <| by
          have := congrArg (fun w : FreeMonoid X ↦ w.toList.length) ht_eq
          rw [FreeMonoid.toList_mul, List.length_append] at this; omega
        simp [haw1]
      · exact False.elim (not_getLast_mul_embedWord (embedWord X T aw * l₂) hcw1 t₁
          (hl₁ ▸ hl₁_eq ▸ getLast_mul_invGen _ _))
    · exfalso
      have htc_ne : t₂.1 * cw ≠ 1 := fun h0 ↦ hT.ne_one t₂.2
        (eq_one_of_length_eq_zero (by
          have := congrArg (fun w : FreeMonoid X ↦ w.toList.length) h0
          simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
            List.length_nil] at this; omega))
      have hgl : ((embedWord X T aw * invGen T t₂) * embedWord X T (t₂.1 * cw)).toList.getLast? =
          some (Sum.inr t₁) := by
        have heq : (embedWord X T aw * invGen T t₂) * embedWord X T (t₂.1 * cw) =
            embedWord X T t₁.1 * invGen T t₁ := by
          rw [map_mul, ← hl₁_eq, hl₁, hl₂_eq]; simp only [mul_assoc]
        rw [heq]; exact getLast_mul_invGen _ _
      exact not_getLast_mul_embedWord (embedWord X T aw * invGen T t₂) htc_ne t₁ hgl
    · exfalso
      have hat_ne : aw * t₂.1 ≠ 1 := fun h0 ↦ hT.ne_one t₂.2
        (eq_one_of_length_eq_zero (by
          have := congrArg (fun w : FreeMonoid X ↦ w.toList.length) h0
          simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
            List.length_nil] at this; omega))
      have hhd : (embedWord X T (aw * t₂.1) * (invGen T t₂ * embedWord X T cw)).toList.head? =
          some (Sum.inr t₁) := by
        have heq : embedWord X T (aw * t₂.1) * (invGen T t₂ * embedWord X T cw) =
            invGen T t₁ * embedWord X T t₁.1 := by
          rw [map_mul, ← hl₁_eq, hl₁, hl₂_eq]; simp only [mul_assoc]
        rw [heq]; exact head_invGen_mul _ _
      exact not_head_embedWord_mul hat_ne (invGen T t₂ * embedWord X T cw) t₁ hhd
    · by_cases haw1 : aw = 1
      · subst haw1; rw [map_one, one_mul, hl₂_eq, mul_assoc, ← map_mul] at hl₁
        rcases eq_of_invGen_mul_eq_invGen_mul (hl₁_eq.symm.trans hl₁) with ⟨rfl, hemb⟩
        have ht_eq : t₁.1 = t₁.1 * cw := embedWord_injective X T hemb
        have hcw1 : cw = 1 := eq_one_of_length_eq_zero <| by
          have := congrArg (fun w : FreeMonoid X ↦ w.toList.length) ht_eq
          rw [FreeMonoid.toList_mul, List.length_append] at this; omega
        simp [hcw1]
      · exfalso
        have hhd : (embedWord X T aw * (l₂ * embedWord X T cw)).toList.head? =
            some (Sum.inr t₁) := by
          rw [← mul_assoc, ← hl₁, hl₁_eq]; exact head_invGen_mul _ _
        exact not_head_embedWord_mul haw1 (l₂ * embedWord X T cw) t₁ hhd

/-- When $T \subseteq \langle X\rangle \setminus \{1\}$ is overlap-free, `freeAdjoinInvRel X T` is
critical-pair joinable. -/
theorem isCriticalPairJoinable_freeAdjoinInvRel {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T) :
    PaperLib.FreeMonoid.IsCriticalPairJoinable (freeAdjoinInvRel X T) := by
  rw [PaperLib.FreeMonoid.isCriticalPairJoinable_iff]
  intro u v hcp
  rw [eq_of_isCriticalPair_freeAdjoinInvRel hT hcp]
  exact PaperLib.FreeMonoid.RewriteJoinable.refl v

/-- When $T \subseteq \langle X\rangle \setminus \{1\}$ is overlap-free, the string rewriting system
`freeAdjoinInvRel X T` is convergent (terminating and confluent). -/
theorem isConvergentSystem_freeAdjoinInvRel {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T) :
    PaperLib.FreeMonoid.IsConvergentSystem (freeAdjoinInvRel X T) :=
  (PaperLib.FreeMonoid.isConvergentSystem_iff_isCriticalPairJoinable
    (isTerminatingSystem_freeAdjoinInvRel T)).mpr (isCriticalPairJoinable_freeAdjoinInvRel hT)

/-- A word $u \in \langle X \oplus T\rangle$ is in normal form relative to $T$ if it contains no
factor $t \cdot \mathbf{i}(t)$ or $\mathbf{i}(t) \cdot t$ with $t \in T$. -/
def IsNormalFormWord (T : Set (FreeMonoid X)) (u : FreeMonoid (X ⊕ T)) : Prop :=
  ∀ (p q : FreeMonoid (X ⊕ T)) (t : T),
    u ≠ p * (embedWord X T t.1 * invGen T t) * q ∧
      u ≠ p * (invGen T t * embedWord X T t.1) * q

lemma isNormalFormWord_def (T : Set (FreeMonoid X)) (u : FreeMonoid (X ⊕ T)) :
    IsNormalFormWord T u = ∀ (p q : FreeMonoid (X ⊕ T)) (t : T),
      u ≠ p * (embedWord X T t.1 * invGen T t) * q ∧
        u ≠ p * (invGen T t * embedWord X T t.1) * q := by rfl

@[grind =] lemma isNormalFormWord_iff {T : Set (FreeMonoid X)} {u : FreeMonoid (X ⊕ T)} :
    IsNormalFormWord T u ↔
      ∀ (p q : FreeMonoid (X ⊕ T)) (t : T),
        u ≠ p * (embedWord X T t.1 * invGen T t) * q ∧
          u ≠ p * (invGen T t * embedWord X T t.1) * q := by exact Iff.rfl

/-- `IsNormalFormWord T u` coincides with rewrite-irreducibility under `freeAdjoinInvRel X T`. -/
theorem isNormalFormWord_iff_isRewriteIrreducible {T : Set (FreeMonoid X)}
    {u : FreeMonoid (X ⊕ T)} :
    IsNormalFormWord T u ↔
      PaperLib.FreeMonoid.IsRewriteIrreducible (freeAdjoinInvRel X T) u := by
  rw [isNormalFormWord_iff, PaperLib.FreeMonoid.isRewriteIrreducible_iff_forall_ne_mul]
  constructor
  · intro h p q l r hlr
    rcases freeAdjoinInvRel_iff.mp hlr with ⟨t, rfl | rfl, rfl⟩
    · exact (h p q t).1
    · exact (h p q t).2
  · intro h p q t
    exact ⟨h p q _ 1 (freeAdjoinInvRel_iff.mpr ⟨t, Or.inl rfl, rfl⟩),
      h p q _ 1 (freeAdjoinInvRel_iff.mpr ⟨t, Or.inr rfl, rfl⟩)⟩

/-- Every word `embedWord X T w` coming from $\langle X\rangle$ is in normal form for any subset
$T \subseteq \langle X\rangle$. -/
theorem isNormalFormWord_embedWord (T : Set (FreeMonoid X)) (w : FreeMonoid X) :
    IsNormalFormWord T (embedWord X T w) := by
  rw [isNormalFormWord_iff]
  intro p q t
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (fun z ↦ Multiplicative.toAdd (inrCount z)) h
    rw [toAdd_inrCount_embedWord, toAdd_inrCount_mul, toAdd_inrCount_mul, toAdd_inrCount_mul,
      toAdd_inrCount_invGen] at hc
    omega
  · have hc := congrArg (fun z ↦ Multiplicative.toAdd (inrCount z)) h
    rw [toAdd_inrCount_embedWord, toAdd_inrCount_mul, toAdd_inrCount_mul, toAdd_inrCount_mul,
      toAdd_inrCount_invGen] at hc
    omega

/-- The empty word $1$ is in normal form for every subset $T \subseteq \langle X\rangle$. -/
theorem isNormalFormWord_one (T : Set (FreeMonoid X)) : IsNormalFormWord T 1 := by
  simpa only [map_one] using isNormalFormWord_embedWord T 1

/-- Every formal inverse generator $\mathbf{i}(t)$ is in normal form when $T$ is overlap-free. -/
theorem isNormalFormWord_invGen {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T) (t : T) :
    IsNormalFormWord T (invGen T t) := by
  rw [isNormalFormWord_iff]
  intro p q s
  have hs_pos : 0 < (embedWord X T s.1).toList.length :=
    length_pos_of_ne_one (by simpa using hT.ne_one s.2)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlen := congrArg (fun w : FreeMonoid (X ⊕ T) ↦ w.toList.length) h
    simp only [toList_invGen, List.length_singleton, FreeMonoid.toList_mul,
      List.length_append] at hlen
    omega
  · have hlen := congrArg (fun w : FreeMonoid (X ⊕ T) ↦ w.toList.length) h
    simp only [toList_invGen, List.length_singleton, FreeMonoid.toList_mul,
      List.length_append] at hlen
    omega

/-- For any subset $T \subseteq \langle X\rangle$ (not necessarily overlap-free), every element of
$\langle X : \mathbf{i}(T)\rangle$ can be represented by a word in normal form. -/
theorem exists_isNormalFormWord (T : Set (FreeMonoid X)) (x : FreeAdjoinInv X T) :
    ∃ u : FreeMonoid (X ⊕ T), IsNormalFormWord T u ∧ FreeAdjoinInv.mk T u = x := by
  rcases FreeAdjoinInv.mk_surjective T x with ⟨w, rfl⟩
  have hnf := (isTerminatingSystem_freeAdjoinInvRel T).hasNormalForm_normalForm w
  refine ⟨(isTerminatingSystem_freeAdjoinInvRel T).normalForm w,
    isNormalFormWord_iff_isRewriteIrreducible.mpr hnf.2, ?_⟩
  exact (PaperLib.FreeMonoid.presentedMonoid_mk_eq_of_rewritesTo hnf.1).symm

/-- When $T \subseteq \langle X\rangle \setminus \{1\}$ is overlap-free, every element of
$\langle X : \mathbf{i}(T)\rangle$ has a unique normal-form word representative in
$\langle X \oplus T\rangle$. -/
theorem existsUnique_isNormalFormWord {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    (x : FreeAdjoinInv X T) :
    ∃! u : FreeMonoid (X ⊕ T), IsNormalFormWord T u ∧ FreeAdjoinInv.mk T u = x := by
  rcases exists_isNormalFormWord T x with ⟨u, hu_nf, rfl⟩
  refine ⟨u, ⟨hu_nf, rfl⟩, fun v ⟨hv_nf, hv_eq⟩ ↦ ?_⟩
  have hconv := isConvergentSystem_freeAdjoinInvRel hT
  have heq : hconv.normalForm v = hconv.normalForm u :=
    hconv.presentedMonoid_mk_eq_iff_normalForm_eq.mp hv_eq
  rwa [hconv.normalForm_eq_self_of_isRewriteIrreducible
      (isNormalFormWord_iff_isRewriteIrreducible.mp hv_nf),
    hconv.normalForm_eq_self_of_isRewriteIrreducible
      (isNormalFormWord_iff_isRewriteIrreducible.mp hu_nf)] at heq

/-- Canonical normal-form word representative in $\langle X \oplus T\rangle$ of an element
$x \in \langle X : \mathbf{i}(T)\rangle$ when $T$ is overlap-free. -/
noncomputable def normalFormWord {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    (x : FreeAdjoinInv X T) : FreeMonoid (X ⊕ T) :=
  ((isConvergentSystem_freeAdjoinInvRel hT).irreducibleEquivPresentedMonoid.symm x).1

@[simp] theorem isNormalFormWord_normalFormWord {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) (x : FreeAdjoinInv X T) :
    IsNormalFormWord T (normalFormWord hT x) := by
  exact isNormalFormWord_iff_isRewriteIrreducible.mpr
    ((isConvergentSystem_freeAdjoinInvRel hT).irreducibleEquivPresentedMonoid.symm x).2

@[simp, grind =] theorem mk_normalFormWord {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    (x : FreeAdjoinInv X T) :
    FreeAdjoinInv.mk T (normalFormWord hT x) = x := by
  exact (isConvergentSystem_freeAdjoinInvRel hT).irreducibleEquivPresentedMonoid.apply_symm_apply x

theorem normalFormWord_mk_eq_normalForm {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    (u : FreeMonoid (X ⊕ T)) :
    normalFormWord hT (FreeAdjoinInv.mk T u) =
      (isConvergentSystem_freeAdjoinInvRel hT).normalForm u := by rfl

/-- If $u \in \langle X \oplus T\rangle$ is already in normal form, then the normal form of
`FreeAdjoinInv.mk T u` is $u$. -/
theorem normalFormWord_mk_of_isNormalFormWord {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {u : FreeMonoid (X ⊕ T)} (hu : IsNormalFormWord T u) :
    normalFormWord hT (FreeAdjoinInv.mk T u) = u := by
  exact (isConvergentSystem_freeAdjoinInvRel hT).normalForm_eq_self_of_isRewriteIrreducible
    (isNormalFormWord_iff_isRewriteIrreducible.mp hu)

@[simp, grind =] theorem normalFormWord_one {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T) :
    normalFormWord hT 1 = 1 :=
  normalFormWord_mk_of_isNormalFormWord hT (isNormalFormWord_one T)

@[simp, grind =] theorem normalFormWord_of {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    (w : FreeMonoid X) :
    normalFormWord hT (FreeAdjoinInv.of T w) = embedWord X T w :=
  normalFormWord_mk_of_isNormalFormWord hT (isNormalFormWord_embedWord T w)

/-- Two words in $\langle X \oplus T\rangle$ represent the same element of
$\langle X : \mathbf{i}(T)\rangle$ if and only if they have the same normal form. -/
theorem mk_eq_mk_iff_normalFormWord_eq {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {u v : FreeMonoid (X ⊕ T)} :
    FreeAdjoinInv.mk T u = FreeAdjoinInv.mk T v ↔
      normalFormWord hT (FreeAdjoinInv.mk T u) = normalFormWord hT (FreeAdjoinInv.mk T v) :=
  ⟨congrArg (normalFormWord hT), fun h ↦ by
    rw [← mk_normalFormWord hT (FreeAdjoinInv.mk T u), h, mk_normalFormWord]⟩

theorem isNormalFormWord_of_mul_mid {T : Set (FreeMonoid X)} {p u q : FreeMonoid (X ⊕ T)}
    (h : IsNormalFormWord T (p * u * q)) : IsNormalFormWord T u :=
  isNormalFormWord_iff_isRewriteIrreducible.mpr
    (isNormalFormWord_iff_isRewriteIrreducible.mp h).of_mul_mid

theorem isNormalFormWord_of_mul_left {T : Set (FreeMonoid X)} {u v : FreeMonoid (X ⊕ T)}
    (h : IsNormalFormWord T (u * v)) : IsNormalFormWord T u :=
  isNormalFormWord_iff_isRewriteIrreducible.mpr
    (isNormalFormWord_iff_isRewriteIrreducible.mp h).of_mul_left

theorem isNormalFormWord_of_mul_right {T : Set (FreeMonoid X)} {u v : FreeMonoid (X ⊕ T)}
    (h : IsNormalFormWord T (u * v)) : IsNormalFormWord T v :=
  isNormalFormWord_iff_isRewriteIrreducible.mpr
    (isNormalFormWord_iff_isRewriteIrreducible.mp h).of_mul_right

lemma embedWord_split_of_mul_eq {T : Set (FreeMonoid X)} {t : FreeMonoid X}
    {m₁ m₂ : FreeMonoid (X ⊕ T)} (h : embedWord X T t = m₁ * m₂) :
    ∃ w₁ w₂ : FreeMonoid X, m₁ = embedWord X T w₁ ∧ m₂ = embedWord X T w₂ ∧ t = w₁ * w₂ := by
  have hc := congrArg (fun z ↦ Multiplicative.toAdd (inrCount z)) h
  rw [toAdd_inrCount_embedWord, toAdd_inrCount_mul] at hc
  rcases eq_embedWord_of_toAdd_inrCount_eq_zero (by omega : Multiplicative.toAdd (inrCount m₁) = 0)
    with ⟨w₁, rfl⟩
  rcases eq_embedWord_of_toAdd_inrCount_eq_zero (by omega : Multiplicative.toAdd (inrCount m₂) = 0)
    with ⟨w₂, rfl⟩
  exact ⟨w₁, w₂, rfl, rfl, embedWord_injective X T (by rw [map_mul, ← h])⟩

/-- If $u$ and $v$ are normal-form words in $\langle X \oplus T\rangle$ whose concatenation $u v$ is
not in normal form, then a redex $t \cdot \mathbf{i}(t)$ or $\mathbf{i}(t) \cdot t$ ($t \in T$)
straddles the boundary between $u$ and $v$. -/
theorem normalForm_mul_redex_cases {T : Set (FreeMonoid X)}
    {u v : FreeMonoid (X ⊕ T)} (hu : IsNormalFormWord T u) (hv : IsNormalFormWord T v)
    (hnot : ¬ IsNormalFormWord T (u * v)) :
    (∃ (u' v' : FreeMonoid (X ⊕ T)) (t : T) (w₁ w₂ : FreeMonoid X),
        w₁ ≠ 1 ∧ t.1 = w₁ * w₂ ∧ u = u' * embedWord X T w₁ ∧
        v = embedWord X T w₂ * invGen T t * v') ∨
    (∃ (u' v' : FreeMonoid (X ⊕ T)) (t : T) (w₁ w₂ : FreeMonoid X),
        w₂ ≠ 1 ∧ t.1 = w₁ * w₂ ∧ u = u' * invGen T t * embedWord X T w₁ ∧
        v = embedWord X T w₂ * v') := by
  rw [isNormalFormWord_iff] at hnot
  simp only [not_forall, not_and_or, not_ne_iff] at hnot
  rcases hnot with ⟨p, q, t, hpq | hpq⟩
  · rcases le_or_gt u.toList.length p.toList.length with hup | hpu
    · exfalso
      have hpq' : u * v = p * ((embedWord X T t.1 * invGen T t) * q) := by
        simpa only [mul_assoc] using hpq
      rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hpq' hup with ⟨m, rfl, rfl⟩
      exact ((isNormalFormWord_iff.mp hv) m q t).1 (by simp only [mul_assoc])
    · have hpq' : p * ((embedWord X T t.1 * invGen T t) * q) = u * v := by
        simpa only [mul_assoc] using hpq.symm
      rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hpq' hpu.le with ⟨m₁, rfl, hm₁⟩
      have hm₁_pos : 0 < m₁.toList.length := by
        simp only [FreeMonoid.toList_mul, List.length_append] at hpu; omega
      rcases le_or_gt (embedWord X T t.1 * invGen T t).toList.length m₁.toList.length with
          hlm | hml
      · exfalso
        rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hm₁ hlm with ⟨m₂, rfl, _⟩
        exact ((isNormalFormWord_iff.mp hu) p m₂ t).1 (by simp only [mul_assoc])
      · rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hm₁.symm hml.le with ⟨m₂, hsplit, rfl⟩
        have hm₂_pos : 0 < m₂.toList.length := by
          have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) hsplit
          simp only [FreeMonoid.toList_mul, List.length_append] at hml this; omega
        have hm₂_ne : m₂ ≠ 1 := fun h0 ↦ by simp [h0] at hm₂_pos
        rcases split_last_invGen hm₂_ne (hsplit ▸ getLast_mul_invGen _ _) with ⟨m₂', rfl⟩
        rcases eq_of_mul_invGen_eq_mul_invGen (by simpa only [← mul_assoc] using hsplit) with
          ⟨hemb, _⟩
        rcases embedWord_split_of_mul_eq hemb with ⟨w₁, w₂, rfl, rfl, htw⟩
        have hw₁_ne : w₁ ≠ 1 := fun h0 ↦ by simp [h0] at hm₁_pos
        exact Or.inl ⟨p, q, t, w₁, w₂, hw₁_ne, htw, rfl, by simp only [mul_assoc]⟩
  · rcases le_or_gt u.toList.length p.toList.length with hup | hpu
    · exfalso
      have hpq' : u * v = p * ((invGen T t * embedWord X T t.1) * q) := by
        simpa only [mul_assoc] using hpq
      rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hpq' hup with ⟨m, rfl, rfl⟩
      exact ((isNormalFormWord_iff.mp hv) m q t).2 (by simp only [mul_assoc])
    · have hpq' : p * ((invGen T t * embedWord X T t.1) * q) = u * v := by
        simpa only [mul_assoc] using hpq.symm
      rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hpq' hpu.le with ⟨m₁, rfl, hm₁⟩
      have hm₁_pos : 0 < m₁.toList.length := by
        simp only [FreeMonoid.toList_mul, List.length_append] at hpu; omega
      rcases le_or_gt (invGen T t * embedWord X T t.1).toList.length m₁.toList.length with
          hlm | hml
      · exfalso
        rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hm₁ hlm with ⟨m₂, rfl, _⟩
        exact ((isNormalFormWord_iff.mp hu) p m₂ t).2 (by simp only [mul_assoc])
      · rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hm₁.symm hml.le with ⟨m₂, hsplit, rfl⟩
        have hm₂_pos : 0 < m₂.toList.length := by
          have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) hsplit
          simp only [FreeMonoid.toList_mul, List.length_append] at hml this; omega
        have hm₁_ne : m₁ ≠ 1 := fun h0 ↦ by simp [h0] at hm₁_pos
        rcases split_head_invGen hm₁_ne (hsplit ▸ head_invGen_mul _ _) with ⟨m₁', rfl⟩
        rcases eq_of_invGen_mul_eq_invGen_mul (by simpa only [mul_assoc] using hsplit) with
          ⟨_, hemb⟩
        rcases embedWord_split_of_mul_eq hemb with ⟨w₁, w₂, rfl, rfl, htw⟩
        have hw₂_ne : w₂ ≠ 1 := fun h0 ↦ by simp [h0] at hm₂_pos
        exact Or.inr ⟨p, q, t, w₁, w₂, hw₂_ne, htw, by simp only [mul_assoc], rfl⟩

end NormalForms

end Papers.arxiv_2510_07617
