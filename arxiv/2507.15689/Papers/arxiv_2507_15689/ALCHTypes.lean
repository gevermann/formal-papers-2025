module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.ALCHQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime

/-!
# Executable ALCH Precomputation and Type Elimination

This module implements bitmask-based executable ALCH precomputation (`rawSubListALCH`,
`subListALCH`, `allRolesALCH`, `superRolesExec`, `viableSuccExec`, `isLocConsExec`) and
executable ALCH type elimination (`alchTypeElimExec`), proves exact soundness and completeness
against `IsRealizableTypeALCH`, and certifies polynomial-time computability on padded inputs.

## Main definitions

* `Papers.arxiv_2507_15689.subListALCH`: deduplicated prefix-token list of `sub(O, C₀, ¬D₀)`.
* `Papers.arxiv_2507_15689.superRolesExec`: executable reflexive-transitive role closure.
* `Papers.arxiv_2507_15689.viableSuccExec`: executable check for `t_{/_r} ⊆ t'`.
* `Papers.arxiv_2507_15689.alchTypeElimExec`: executable bitmask-based ALCH type elimination.
* `Papers.arxiv_2507_15689.decodeTypeALCH`, `Papers.arxiv_2507_15689.encodeTypeALCH`: bijection
  between bitmasks `< 2 ^ |sub|` and subsets of `sub(O, C₀, ¬D₀)`.

## Main results

* `Papers.arxiv_2507_15689.mem_alchTypeElimExec_iff_realizable`: exact characterization of
  realizable ALCH types via executable type elimination.
* `Papers.arxiv_2507_15689.computableInPolyTime_alchTypeElimExec`: polynomial-time certificate
  on padded inputs `(raw, pad)`.
-/

public section

namespace Papers.arxiv_2507_15689

open Turing.MultiTapeTM

universe u

/-! ### Executable ALCH Precomputation and Type Elimination -/

/-- Raw subconcepts (as deduplicated prefix token lists) for `(O, C₀, ¬D₀)`. -/
def rawSubListALCH (raw : RawALCH) : List (List ConceptToken) :=
  dedupList
    (rawSubTokens raw.2.1.1 ++ rawSubTokens ((2, 0, 0) :: raw.2.1.2) ++
      raw.1.1.flatMap (fun p => rawSubTokens p.1 ++ rawSubTokens p.2))

/-- Negation-closed subconcept list `sub(O, C₀, ¬D₀)` as deduplicated prefix token lists. -/
def subListALCH (raw : RawALCH) : List (List ConceptToken) :=
  let r := rawSubListALCH raw
  dedupList (r ++ r.map dotNegTokens)

/-- All role names appearing in `raw`. -/
def allRolesALCH (raw : RawALCH) : List ℕ :=
  dedupList (raw.2.2.2 ++ raw.1.2.flatMap (fun p => [p.1, p.2]) ++
    (subListALCH raw).flatMap (fun w =>
      if (w.headD (0, 0, 0)).1 == 4 then [(w.headD (0, 0, 0)).2.2] else []))

/-- Executable reflexive-transitive closure of role inclusions from `r`. -/
def superRolesExec (ris : List (ℕ × ℕ)) (roles : List ℕ) (r : ℕ) : List ℕ :=
  (fun acc =>
    dedupList (acc ++ (ris.filter (fun p => acc.contains p.1)).map Prod.snd))^[roles.length] [r]

/-- Executable check for `t /_r ⊆ t'` on bitmasks over `sub`. -/
def viableSuccExec (sub : List (List ConceptToken)) (ris : List (ℕ × ℕ)) (roles : List ℕ)
    (tMask r t'Mask : ℕ) : Bool :=
  let sup := superRolesExec ris roles r
  (List.range sub.length).all fun i =>
    let w := sub.getD i []
    let hd := w.headD (0, 0, 0)
    if hd.1 == 4 && hd.2.1 == 1 && sup.contains hd.2.2 && !tMask.testBit i then
      t'Mask.testBit (sub.idxOf (dotNegTokens w.tail))
    else true

/-- Executable local consistency check for a bitmask `mask` over `sub`. -/
def isLocConsExec (raw : RawALCH) (rawSub sub : List (List ConceptToken)) (mask : ℕ) : Bool :=
  let topOk :=
    if rawSub.contains [(0, 0, 0)] then mask.testBit (sub.idxOf [(0, 0, 0)]) else true
  let dotOk := rawSub.all fun w =>
    mask.testBit (sub.idxOf (dotNegTokens w)) == !(mask.testBit (sub.idxOf w))
  let andOk := rawSub.all fun w1 => rawSub.all fun w2 =>
    let conj := (3, 0, 0) :: (w1 ++ w2)
    if rawSub.contains conj then
      mask.testBit (sub.idxOf conj) == (mask.testBit (sub.idxOf w1) && mask.testBit (sub.idxOf w2))
    else true
  let ciOk := raw.1.1.all fun p =>
    !(mask.testBit (sub.idxOf p.1)) || mask.testBit (sub.idxOf p.2)
  topOk && dotOk && andOk && ciOk

/-- One round of executable ALCH type elimination. -/
def typeElimStepExec (sub : List (List ConceptToken)) (ris : List (ℕ × ℕ)) (roles : List ℕ)
    (active : List ℕ) : List ℕ :=
  active.filter fun tMask =>
    (List.range sub.length).all fun i =>
      let w := sub.getD i []
      let hd := w.headD (0, 0, 0)
      if hd.1 == 4 && hd.2.1 == 1 && tMask.testBit i then
        let cIdx := sub.idxOf w.tail
        active.any fun t'Mask =>
          t'Mask.testBit cIdx && viableSuccExec sub ris roles tMask hd.2.2 t'Mask
      else true

/-- Executable ALCH type elimination on `(raw, pad)`: returns the list of bitmasks `< 2 ^ |sub|`
representing all realizable ALCH types when `2 ^ |sub| ≤ pad`. -/
def alchTypeElimExec (raw : RawALCH) (pad : ℕ) : List ℕ :=
  let rawSub := rawSubListALCH raw
  let sub := subListALCH raw
  let roles := allRolesALCH raw
  let nSub := cappedTwoPow sub.length pad
  let init := (List.range nSub).filter (isLocConsExec raw rawSub sub)
  (typeElimStepExec sub raw.1.2 roles)^[init.length] init

/-! ### Correctness of Executable ALCH Precomputation and Type Elimination -/

/-- Decode a bitmask `mask` over `subListALCH q.toRaw` back to a `Finset (Concept ℕ ℕ)`. -/
noncomputable def decodeTypeALCH (q : ALCHQuery) (mask : ℕ) : Finset (Concept ℕ ℕ) := by
  classical
  let sub := subListALCH q.toRaw
  exact (alchSub q.toOntology q.C₀ (.neg q.D₀)).filter
    (fun E => mask.testBit (sub.idxOf E.toPrefixTokens))

theorem mem_rawSubListALCH_iff (q : ALCHQuery) (E : Concept ℕ ℕ) :
    E.toPrefixTokens ∈ rawSubListALCH q.toRaw ↔ E ∈ alchRawSub q.toOntology q.C₀ (.neg q.D₀) := by
  unfold rawSubListALCH
  rw [mem_dedupList_iff, ALCHQuery.toRaw_eq, alchRawSub_eq]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, ALCHQuery.toOntology_cis,
    Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  have h1 : E.toPrefixTokens ∈ rawSubTokens q.C₀.toPrefixTokens ↔ E ∈ q.C₀.rawSubconcepts :=
    mem_rawSubTokens_iff q.C₀ E
  have h2 : E.toPrefixTokens ∈ rawSubTokens ((2, 0, 0) :: q.D₀.toPrefixTokens) ↔
      E ∈ q.D₀.neg.rawSubconcepts := by
    rw [← Concept.toPrefixTokens_neg]
    exact mem_rawSubTokens_iff (.neg q.D₀) E
  constructor
  · rintro ((h | h) | ⟨⟨l, r⟩, ⟨ci, hci, hEq⟩, h | h⟩)
    · exact Or.inl (Or.inl (h1.mp h))
    · exact Or.inl (Or.inr (h2.mp h))
    · simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact Or.inr ⟨ci, hci, Or.inl ((mem_rawSubTokens_iff ci.lhs E).mp h)⟩
    · simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact Or.inr ⟨ci, hci, Or.inr ((mem_rawSubTokens_iff ci.rhs E).mp h)⟩
  · rintro ((h | h) | ⟨ci, hci, h | h⟩)
    · exact Or.inl (Or.inl (h1.mpr h))
    · exact Or.inl (Or.inr (h2.mpr h))
    · exact Or.inr ⟨(ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens), ⟨ci, hci, rfl⟩,
        Or.inl ((mem_rawSubTokens_iff ci.lhs E).mpr h)⟩
    · exact Or.inr ⟨(ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens), ⟨ci, hci, rfl⟩,
        Or.inr ((mem_rawSubTokens_iff ci.rhs E).mpr h)⟩

theorem mem_rawSubListALCH_exists (q : ALCHQuery) {w : List ConceptToken}
    (hw : w ∈ rawSubListALCH q.toRaw) :
    ∃ E ∈ alchRawSub q.toOntology q.C₀ (.neg q.D₀), E.toPrefixTokens = w := by
  unfold rawSubListALCH at hw
  rw [mem_dedupList_iff, ALCHQuery.toRaw_eq] at hw
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hw
  rcases hw with (h | h) | ⟨⟨l, r⟩, ⟨ci, hci, hEq⟩, h | h⟩
  · rcases mem_rawSubTokens_exists q.C₀ h with ⟨E, hE, rfl⟩
    exact ⟨E, by rw [alchRawSub_eq]; simp [hE], rfl⟩
  · rw [← Concept.toPrefixTokens_neg] at h
    rcases mem_rawSubTokens_exists (.neg q.D₀) h with ⟨E, hE, rfl⟩
    exact ⟨E, by rw [alchRawSub_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hE),
      rfl⟩
  · simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
    rcases mem_rawSubTokens_exists ci.lhs h with ⟨E, hE, rfl⟩
    refine ⟨E, ?_, rfl⟩
    rw [alchRawSub_eq]
    simp only [ALCHQuery.toOntology_cis, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    exact Or.inr ⟨ci, hci, Or.inl hE⟩
  · simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
    rcases mem_rawSubTokens_exists ci.rhs h with ⟨E, hE, rfl⟩
    refine ⟨E, ?_, rfl⟩
    rw [alchRawSub_eq]
    simp only [ALCHQuery.toOntology_cis, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    exact Or.inr ⟨ci, hci, Or.inr hE⟩

theorem mem_subListALCH_iff (q : ALCHQuery) (E : Concept ℕ ℕ) :
    E.toPrefixTokens ∈ subListALCH q.toRaw ↔ E ∈ alchSub q.toOntology q.C₀ (.neg q.D₀) := by
  unfold subListALCH
  rw [mem_dedupList_iff, List.mem_append, List.mem_map, alchSub_eq, Concept.mem_negClosure_iff,
    mem_rawSubListALCH_iff]
  constructor
  · rintro (h | ⟨w, hw, hEq⟩)
    · exact Or.inl h
    · rcases mem_rawSubListALCH_exists q hw with ⟨F, hF, rfl⟩
      rw [dotNegTokens_toPrefixTokens] at hEq
      exact Or.inr ⟨F, hF, Concept.toPrefixTokens_injective hEq⟩
  · rintro (h | ⟨F, hF, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨F.toPrefixTokens, (mem_rawSubListALCH_iff q F).mpr hF,
        dotNegTokens_toPrefixTokens F⟩

theorem mem_subListALCH_exists (q : ALCHQuery) {w : List ConceptToken}
    (hw : w ∈ subListALCH q.toRaw) :
    ∃ E ∈ alchSub q.toOntology q.C₀ (.neg q.D₀), E.toPrefixTokens = w := by
  unfold subListALCH at hw
  rw [mem_dedupList_iff, List.mem_append, List.mem_map] at hw
  rcases hw with h | ⟨w', hw', rfl⟩
  · rcases mem_rawSubListALCH_exists q h with ⟨E, hE, rfl⟩
    exact ⟨E, by rw [alchSub_eq]; exact Concept.subset_negClosure _ hE, rfl⟩
  · rcases mem_rawSubListALCH_exists q hw' with ⟨F, hF, rfl⟩
    exact ⟨Concept.dotNeg F, by
      rw [alchSub_eq]; exact Concept.mem_negClosure_iff.mpr (Or.inr ⟨F, hF, rfl⟩),
      (dotNegTokens_toPrefixTokens F).symm⟩

theorem nodup_subListALCH (raw : RawALCH) : (subListALCH raw).Nodup :=
  nodup_dedupList _

theorem length_subListALCH_le (q : ALCHQuery) :
    (subListALCH q.toRaw).length ≤ 2 * (q.wordSize + 1) := by
  have hnodup : (subListALCH q.toRaw).Nodup := nodup_subListALCH _
  have hcard : (subListALCH q.toRaw).length = (subListALCH q.toRaw).toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  have hsub : (subListALCH q.toRaw).toFinset ⊆
      (alchSub q.toOntology q.C₀ (.neg q.D₀)).image Concept.toPrefixTokens := by
    intro w hw
    rcases mem_subListALCH_exists q (List.mem_toFinset.mp hw) with ⟨E, hE, rfl⟩
    exact Finset.mem_image_of_mem _ hE
  have hle1 : (subListALCH q.toRaw).length ≤ (alchSub q.toOntology q.C₀ (.neg q.D₀)).card := by
    rw [hcard]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hle2 : (alchSub q.toOntology q.C₀ (.neg q.D₀)).card ≤
      2 * (alchRawSub q.toOntology q.C₀ (.neg q.D₀)).card := by
    rw [alchSub_eq]; exact Concept.card_negClosure_le _
  have hraw : (alchRawSub q.toOntology q.C₀ (.neg q.D₀)).card ≤ q.wordSize + 1 := by
    rw [alchRawSub_eq, ALCHQuery.wordSize_eq, ALCHOntology.wordSize_eq]
    have h1 := Finset.card_union_le
      (q.C₀.rawSubconcepts ∪ q.D₀.neg.rawSubconcepts)
      (q.toOntology.cis.biUnion fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts)
    have h2 := Finset.card_union_le q.C₀.rawSubconcepts q.D₀.neg.rawSubconcepts
    have h3 : (q.toOntology.cis.biUnion
          fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts).card ≤
        ∑ ci ∈ q.toOntology.cis, (ci.lhs.wordSize + ci.rhs.wordSize + 1) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ci _ => ?_)
      have hu := Finset.card_union_le ci.lhs.rawSubconcepts ci.rhs.rawSubconcepts
      have hl :=
        (Concept.card_rawSubconcepts_le_astSize ci.lhs).trans (Concept.astSize_le_wordSize _)
      have hr :=
        (Concept.card_rawSubconcepts_le_astSize ci.rhs).trans (Concept.astSize_le_wordSize _)
      omega
    have hC := (Concept.card_rawSubconcepts_le_astSize q.C₀).trans (Concept.astSize_le_wordSize _)
    have hD :=
      (Concept.card_rawSubconcepts_le_astSize q.D₀.neg).trans (Concept.astSize_le_wordSize _)
    simp only [Concept.wordSize_neg] at hD
    omega
  omega

theorem mem_superRolesExec_iff (q : ALCHQuery) (r s : ℕ) :
    s ∈ superRolesExec q.toRaw.1.2 (allRolesALCH q.toRaw) r ↔ EntailsRISyn q.toOntology r s := by
  let ris := q.toRaw.1.2
  let roles := allRolesALCH q.toRaw
  let step : List ℕ → List ℕ :=
    fun acc => dedupList (acc ++ (ris.filter (fun p => acc.contains p.1)).map Prod.snd)
  have hstep_mem : ∀ acc x, x ∈ step acc ↔
      x ∈ acc ∨ ∃ u ∈ acc, (⟨u, x⟩ : RoleInclusion ℕ) ∈ q.toOntology.ris := by
    intro acc x
    simp only [step, mem_dedupList_iff, List.mem_append, List.mem_map, List.mem_filter,
      List.contains_iff_mem, ris, ALCHQuery.toRaw_eq, ALCHQuery.toOntology_ris, List.mem_toFinset]
    constructor
    · rintro (h | ⟨⟨u, v⟩, ⟨⟨ri, hri, hEq⟩, hu⟩, rfl⟩)
      · exact Or.inl h
      · simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
        exact Or.inr ⟨ri.lhs, hu, hri⟩
    · rintro (h | ⟨u, hu, hri⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(u, x), ⟨⟨⟨u, x⟩, hri, rfl⟩, hu⟩, rfl⟩
  have hsound : ∀ k x, x ∈ step^[k] [r] → EntailsRISyn q.toOntology r x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hx
      rw [hx]; exact entailsRISyn_refl _ _
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      rcases (hstep_mem _ x).mp hx with h | ⟨u, hu, hri⟩
      · exact ih x h
      · exact entailsRISyn_trans (ih u hu) (entailsRISyn_of_mem hri)
  have hmono : ∀ k x, x ∈ step^[k] [r] → x ∈ step^[k + 1] [r] := fun k x hx => by
    rw [Function.iterate_succ_apply']
    exact (hstep_mem _ x).mpr (Or.inl hx)
  have hsub_roles : ∀ k x, x ∈ step^[k] [r] → x = r ∨ x ∈ roles := by
    intro k
    induction k with
    | zero => intro x hx; left; simpa using hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      rcases (hstep_mem _ x).mp hx with h | ⟨u, _, hri⟩
      · exact ih x h
      · right
        simp only [roles, allRolesALCH, mem_dedupList_iff, List.mem_append, List.mem_flatMap,
          ALCHQuery.toRaw_eq, List.mem_map, ALCHQuery.toOntology_ris, List.mem_toFinset] at hri ⊢
        exact Or.inl (Or.inr ⟨(u, x), ⟨⟨u, x⟩, hri, rfl⟩, by simp⟩)
  have hstable : ∀ x, x ∈ step^[roles.length + 1] [r] → x ∈ step^[roles.length] [r] := by
    have hcard : ∀ k, (∀ j < k, (step^[j] [r]).toFinset.card < (step^[j + 1] [r]).toFinset.card) →
        1 + k ≤ (step^[k] [r]).toFinset.card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hdec
        have h1 := ih fun j hj => hdec j (Nat.lt_succ_of_lt hj)
        have h2 := hdec k (Nat.lt_succ_self k)
        omega
    have hex : ∃ j ≤ roles.length, (step^[j + 1] [r]).toFinset = (step^[j] [r]).toFinset := by
      by_contra hall
      push Not at hall
      have hinc : ∀ j < roles.length + 1,
          (step^[j] [r]).toFinset.card < (step^[j + 1] [r]).toFinset.card := by
        intro j hj
        refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨?_, (hall j (by omega)).symm⟩)
        intro x hx
        exact List.mem_toFinset.mpr (hmono j x (List.mem_toFinset.mp hx))
      have hge := hcard (roles.length + 1) hinc
      have hle : (step^[roles.length + 1] [r]).toFinset.card ≤ roles.length + 1 := by
        have hsub : (step^[roles.length + 1] [r]).toFinset ⊆ insert r roles.toFinset := by
          intro x hx
          rcases hsub_roles _ x (List.mem_toFinset.mp hx) with rfl | hx'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx')
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (List.toFinset_card_le _) 1))
      omega
    rcases hex with ⟨j, hj, heq⟩
    have hstep_eq : ∀ a b, (∀ x, x ∈ a ↔ x ∈ b) → ∀ x, x ∈ step a ↔ x ∈ step b := by
      intro a b hab x
      rw [hstep_mem, hstep_mem]
      constructor
      · rintro (h | ⟨u, hu, hri⟩)
        · exact Or.inl ((hab x).mp h)
        · exact Or.inr ⟨u, (hab u).mp hu, hri⟩
      · rintro (h | ⟨u, hu, hri⟩)
        · exact Or.inl ((hab x).mpr h)
        · exact Or.inr ⟨u, (hab u).mpr hu, hri⟩
    have hconst : ∀ m x, x ∈ step^[j + m] [r] ↔ x ∈ step^[j] [r] := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [show j + (m + 1) = (j + m) + 1 by omega, Function.iterate_succ_apply']
        rw [hstep_eq _ _ ih]
        have heq' : ∀ y, y ∈ step (step^[j] [r]) ↔ y ∈ step^[j] [r] := fun y => by
          rw [← Function.iterate_succ_apply' step j]
          simpa using congrArg (y ∈ ·) heq
        exact heq' x
    intro x hx
    have h1 := (hconst (roles.length - j + 1) x).mp (by
      have : j + (roles.length - j + 1) = roles.length + 1 := by omega
      rwa [this])
    have he2 : j + (roles.length - j) = roles.length := by omega
    rw [← he2]
    exact (hconst (roles.length - j) x).mpr h1
  constructor
  · exact hsound roles.length s
  · intro hSyn
    refine entailsRISyn_closed (P := fun x => x ∈ step^[roles.length] [r]) ?_ ?_ hSyn
    · have h0 : r ∈ step^[0] [r] := by simp
      clear hsound hstable hSyn
      induction roles.length with
      | zero => exact h0
      | succ k ih => exact hmono k r ih
    · intro u v hu hri
      exact hstable v (by
        rw [Function.iterate_succ_apply']
        exact (hstep_mem _ v).mpr (Or.inr ⟨u, hu, hri⟩))

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem list_idxOf_getElem {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnodup : l.Nodup) (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := by
  have hmem : l[i] ∈ l := List.getElem_mem hi
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_of_mem hmem
  exact (List.Nodup.getElem_inj_iff hnodup).mp (List.getElem_idxOf hlt)

/-- Helper lemma: `testBit` of a bitmask built by folding `acc + 2 ^ i` over `List.range n`. -/
theorem testBit_encodeList (n : ℕ) (P : ℕ → Bool) :
    let m := (List.range n).foldl (fun acc i => if P i then acc + 2 ^ i else acc) 0
    m < 2 ^ n ∧ ∀ i < n, m.testBit i = P i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨hlt, hbit⟩
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set m := (List.range n).foldl (fun acc i => if P i then acc + 2 ^ i else acc) 0
    by_cases hP : P n = true
    · simp only [hP, ↓reduceIte]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      refine ⟨by omega, fun i hi => ?_⟩
      by_cases hin : i = n
      · subst hin
        rw [Nat.testBit_eq_decide_div_mod_eq, hP]
        have hdiv : (m + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt]
        rw [hdiv]
        rfl
      · have hlt' : i < n := by omega
        have hmul : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt')]
        have hdiv : (m + 2 ^ n) / 2 ^ i = m / 2 ^ i + 2 ^ (n - i) := by
          rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
        have heven : 2 ^ (n - i) % 2 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
          rw [hk, Nat.pow_succ]
          omega
        rw [← hbit i hlt', Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
        have hmod : (m / 2 ^ i + 2 ^ (n - i)) % 2 = (m / 2 ^ i) % 2 := by omega
        rw [hmod]
    · have hPf : P n = false := Bool.eq_false_iff.mpr hP
      simp only [hPf, Bool.false_eq_true, ↓reduceIte]
      have hpow : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
      refine ⟨hlt.trans_le hpow, fun i hi => ?_⟩
      by_cases hin : i = n
      · subst hin
        have hm0 : m.testBit i = false := Nat.testBit_lt_two_pow hlt
        rw [hm0, hPf]
      · exact hbit i (by omega)

theorem decodeTypeALCH_mem_iff (q : ALCHQuery) (mask : ℕ) (E : Concept ℕ ℕ) :
    E ∈ decodeTypeALCH q mask ↔
      E ∈ alchSub q.toOntology q.C₀ (.neg q.D₀) ∧
        mask.testBit ((subListALCH q.toRaw).idxOf E.toPrefixTokens) = true := by
  classical
  simp [decodeTypeALCH]

private noncomputable def hasEncodedMem (t : Finset (Concept ℕ ℕ))
    (w : List ConceptToken) : Bool := by
  classical
  exact decide (∃ E ∈ t, E.toPrefixTokens = w)

private theorem hasEncodedMem_eq_true (t : Finset (Concept ℕ ℕ)) (w : List ConceptToken) :
    hasEncodedMem t w = true ↔ ∃ E ∈ t, E.toPrefixTokens = w := by
  classical
  simp [hasEncodedMem]

/-- Encode any subset `t ⊆ alchSub` as its unique bitmask `< 2 ^ |subListALCH|`. -/
noncomputable def encodeTypeALCH (q : ALCHQuery) (t : Finset (Concept ℕ ℕ)) : ℕ :=
  let sub := subListALCH q.toRaw
  (List.range sub.length).foldl
    (fun acc i => if hasEncodedMem t (sub.getD i []) then acc + 2 ^ i else acc) 0

theorem encodeTypeALCH_lt (q : ALCHQuery) (t : Finset (Concept ℕ ℕ)) :
    encodeTypeALCH q t < 2 ^ (subListALCH q.toRaw).length := by
  unfold encodeTypeALCH
  exact (testBit_encodeList (subListALCH q.toRaw).length
    (fun i => hasEncodedMem t ((subListALCH q.toRaw).getD i []))).1

theorem decodeTypeALCH_encodeTypeALCH (q : ALCHQuery) {t : Finset (Concept ℕ ℕ)}
    (ht : t ⊆ alchSub q.toOntology q.C₀ (.neg q.D₀)) :
    decodeTypeALCH q (encodeTypeALCH q t) = t := by
  classical
  ext E
  rw [decodeTypeALCH_mem_iff]
  have hbit : ∀ i < (subListALCH q.toRaw).length,
      (encodeTypeALCH q t).testBit i = hasEncodedMem t ((subListALCH q.toRaw).getD i []) :=
    (testBit_encodeList (subListALCH q.toRaw).length
      (fun i => hasEncodedMem t ((subListALCH q.toRaw).getD i []))).2
  constructor
  · rintro ⟨hES, hT⟩
    have hmem : E.toPrefixTokens ∈ subListALCH q.toRaw := (mem_subListALCH_iff q E).mpr hES
    have hidx : (subListALCH q.toRaw).idxOf E.toPrefixTokens < (subListALCH q.toRaw).length :=
      List.idxOf_lt_length_of_mem hmem
    have hget : (subListALCH q.toRaw).getD ((subListALCH q.toRaw).idxOf E.toPrefixTokens) [] =
        E.toPrefixTokens := by
      rw [list_getD_eq_getElem _ _ _ hidx, List.getElem_idxOf hidx]
    rw [hbit _ hidx, hget, hasEncodedMem_eq_true] at hT
    rcases hT with ⟨F, hFt, hEq⟩
    rwa [Concept.toPrefixTokens_injective hEq] at hFt
  · intro hEt
    have hES := ht hEt
    refine ⟨hES, ?_⟩
    have hmem : E.toPrefixTokens ∈ subListALCH q.toRaw := (mem_subListALCH_iff q E).mpr hES
    have hidx : (subListALCH q.toRaw).idxOf E.toPrefixTokens < (subListALCH q.toRaw).length :=
      List.idxOf_lt_length_of_mem hmem
    have hget : (subListALCH q.toRaw).getD ((subListALCH q.toRaw).idxOf E.toPrefixTokens) [] =
        E.toPrefixTokens := by
      rw [list_getD_eq_getElem _ _ _ hidx, List.getElem_idxOf hidx]
    rw [hbit _ hidx, hget, hasEncodedMem_eq_true]
    exact ⟨E, hEt, rfl⟩

theorem encodeTypeALCH_decodeTypeALCH (q : ALCHQuery) {mask : ℕ}
    (hmask : mask < 2 ^ (subListALCH q.toRaw).length) :
    encodeTypeALCH q (decodeTypeALCH q mask) = mask := by
  classical
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < (subListALCH q.toRaw).length
  · have hbit : (encodeTypeALCH q (decodeTypeALCH q mask)).testBit i =
        hasEncodedMem (decodeTypeALCH q mask) ((subListALCH q.toRaw).getD i []) :=
      (testBit_encodeList (subListALCH q.toRaw).length
        (fun k => hasEncodedMem (decodeTypeALCH q mask) ((subListALCH q.toRaw).getD k []))).2 i hi
    rw [hbit]
    have hw : (subListALCH q.toRaw).getD i [] ∈ subListALCH q.toRaw := by
      rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
    rcases mem_subListALCH_exists q hw with ⟨E, hES, hEq⟩
    have hnodup : (subListALCH q.toRaw).Nodup := nodup_subListALCH _
    have hidxEq : (subListALCH q.toRaw).idxOf E.toPrefixTokens = i := by
      rw [hEq, list_getD_eq_getElem _ _ _ hi]
      exact list_idxOf_getElem hnodup i hi
    cases htb : mask.testBit i
    · rw [Bool.eq_false_iff]
      intro h
      rw [hasEncodedMem_eq_true] at h
      rcases h with ⟨F, hF, hFEq⟩
      have hF' := (decodeTypeALCH_mem_iff q mask F).mp hF
      have hFE : F = E := Concept.toPrefixTokens_injective (hFEq.trans hEq.symm)
      subst hFE
      rw [hidxEq, htb] at hF'
      exact Bool.noConfusion hF'.2
    · rw [hasEncodedMem_eq_true]
      exact ⟨E, (decodeTypeALCH_mem_iff q mask E).mpr ⟨hES, by rw [hidxEq]; exact htb⟩, hEq⟩
  · have hlt1 : encodeTypeALCH q (decodeTypeALCH q mask) < 2 ^ i :=
      (encodeTypeALCH_lt q _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt2 : mask < 2 ^ i := hmask.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem viableSuccExec_iff (q : ALCHQuery) (tMask r t'Mask : ℕ) :
    viableSuccExec (subListALCH q.toRaw) q.toRaw.1.2 (allRolesALCH q.toRaw) tMask r t'Mask = true ↔
      alchViableSucc q.toOntology (alchSub q.toOntology q.C₀ (.neg q.D₀))
        (decodeTypeALCH q tMask) r (decodeTypeALCH q t'Mask) := by
  classical
  set sub := subListALCH q.toRaw
  unfold viableSuccExec
  rw [alchViableSucc_iff]
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro hall E hE
    rw [mem_alchSlash_iff] at hE
    rcases hE with ⟨F, hFS, ⟨u, hru, huS, hunt⟩, rfl⟩
    have hmem : (Concept.existsRole u F).toPrefixTokens ∈ sub := (mem_subListALCH_iff q _).mpr huS
    let i := sub.idxOf (Concept.existsRole u F).toPrefixTokens
    have hi : i < sub.length := List.idxOf_lt_length_of_mem hmem
    have hget : sub.getD i [] = (4, 1, u) :: F.toPrefixTokens := by
      rw [list_getD_eq_getElem _ _ _ hi, List.getElem_idxOf hi, ← Concept.atLeast_one_eq_existsRole,
        Concept.toPrefixTokens_atLeast]
    have hnot : tMask.testBit i = false := by
      cases h : tMask.testBit i
      · rfl
      · exfalso
        exact hunt ((decodeTypeALCH_mem_iff q tMask _).mpr ⟨huS, h⟩)
    have hsup : (superRolesExec q.toRaw.1.2 (allRolesALCH q.toRaw) r).contains u = true :=
      List.contains_iff_mem.mpr ((mem_superRolesExec_iff q r u).mpr hru)
    have hiOk := hall i hi
    rw [hget] at hiOk
    simp only [List.headD_cons, List.tail_cons, beq_self_eq_true, Bool.true_and, hsup,
      hnot, Bool.not_false, ↓reduceIte, dotNegTokens_toPrefixTokens] at hiOk
    have hdotS : Concept.dotNeg F ∈ alchSub q.toOntology q.C₀ (.neg q.D₀) := by
      rw [alchSub_eq] at hFS ⊢
      exact Concept.dotNeg_mem_negClosure_of_closed
        (fun D hD => alchRawSub_sub hD (Concept.mem_rawSubconcepts_neg D)) hFS
    exact (decodeTypeALCH_mem_iff q t'Mask _).mpr ⟨hdotS, hiOk⟩
  · intro hsub i hi
    have hw : sub.getD i [] ∈ sub := by
      rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
    rcases mem_subListALCH_exists q hw with ⟨E, hES, hEq⟩
    rw [← hEq]
    cases E with
    | top => simp [Concept.toPrefixTokens_top]
    | atom A => simp [Concept.toPrefixTokens_atom]
    | neg C => simp [Concept.toPrefixTokens_neg]
    | and C D => simp [Concept.toPrefixTokens_and]
    | atLeast n u F =>
      simp only [Concept.toPrefixTokens_atLeast, List.headD_cons, List.tail_cons,
        beq_self_eq_true, Bool.true_and, dotNegTokens_toPrefixTokens]
      split_ifs with hcond
      · simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨hn1, hsup⟩, hnot⟩
        simp only [beq_iff_eq] at hn1; subst hn1
        rw [List.contains_iff_mem, mem_superRolesExec_iff] at hsup
        rw [Concept.atLeast_one_eq_existsRole] at hES
        have hnodup : sub.Nodup := nodup_subListALCH _
        have hidxEq : sub.idxOf (Concept.existsRole u F).toPrefixTokens = i := by
          rw [← Concept.atLeast_one_eq_existsRole, hEq, list_getD_eq_getElem _ _ _ hi]
          exact list_idxOf_getElem hnodup i hi
        have hunt : Concept.existsRole u F ∉ decodeTypeALCH q tMask := by
          intro hIn
          have htb := ((decodeTypeALCH_mem_iff q tMask _).mp hIn).2
          rw [hidxEq] at htb
          simp [htb] at hnot
        have hExRaw : Concept.existsRole u F ∈ alchRawSub q.toOntology q.C₀ (.neg q.D₀) := by
          rw [alchSub_eq] at hES
          exact Concept.mem_of_mem_negClosure_not_neg
            (fun D hD => alchRawSub_sub hD (Concept.mem_rawSubconcepts_neg D))
            (fun D h => by rw [← Concept.atLeast_one_eq_existsRole] at h; cases h) hES
        have hFS : F ∈ alchSub q.toOntology q.C₀ (.neg q.D₀) := by
          rw [alchSub_eq]
          exact Concept.subset_negClosure _
            (alchRawSub_sub hExRaw (Concept.mem_rawSubconcepts_existsRole u F))
        have hdotSlash : Concept.dotNeg F ∈
            alchSlash q.toOntology (alchSub q.toOntology q.C₀ (.neg q.D₀))
              (decodeTypeALCH q tMask) r :=
          mem_alchSlash_iff.mpr ⟨F, hFS, ⟨u, hsup, hES, hunt⟩, rfl⟩
        exact ((decodeTypeALCH_mem_iff q t'Mask _).mp (hsub hdotSlash)).2
      · rfl

/-- Exact soundness and completeness of `alchTypeElimExec`: whenever `2 ^ |sub| ≤ pad`,
`mask ∈ alchTypeElimExec q.toRaw pad` iff `mask < 2 ^ |sub|` and `decodeTypeALCH q mask` is a
realizable type of `q.toOntology`. -/
theorem mem_alchTypeElimExec_iff_realizable (q : ALCHQuery) {pad : ℕ}
    (hpad : 2 ^ (subListALCH q.toRaw).length ≤ pad) (mask : ℕ) :
    mask ∈ alchTypeElimExec q.toRaw pad ↔
      mask < 2 ^ (subListALCH q.toRaw).length ∧
        IsRealizableTypeALCH.{u} q.toOntology (alchSub q.toOntology q.C₀ (.neg q.D₀))
          (decodeTypeALCH q mask) := by
  classical
  let rawSub := rawSubListALCH q.toRaw
  let sub := subListALCH q.toRaw
  let roles := allRolesALCH q.toRaw
  let O := q.toOntology
  let R := alchRawSub O q.C₀ (.neg q.D₀)
  let S := alchSub O q.C₀ (.neg q.D₀)
  have hRawToS : ∀ E, E ∈ R → E ∈ S := fun E hE => by
    dsimp only [S]; rw [alchSub_eq]; exact Concept.subset_negClosure _ hE
  have hDotToS : ∀ E, E ∈ R → Concept.dotNeg E ∈ S := fun E hE => by
    dsimp only [S]; rw [alchSub_eq]; exact Concept.mem_negClosure_iff.mpr (Or.inr ⟨E, hE, rfl⟩)
  let init := (List.range (2 ^ sub.length)).filter (isLocConsExec q.toRaw rawSub sub)
  let step := typeElimStepExec sub q.toRaw.1.2 roles
  have halg : alchTypeElimExec q.toRaw pad = step^[init.length] init := by
    simp [alchTypeElimExec, rawSub, sub, roles, init, step, cappedTwoPow_eq_of_le hpad]
  rw [halg]
  have hreal_locCons : ∀ (I : Interpretation.{u} ℕ ℕ) (hI : I.ModelsALCH O) (d : I.Domain),
      encodeTypeALCH q (typeOf S I d) ∈ init := by
    intro I hI d
    set m := encodeTypeALCH q (typeOf S I d)
    have hdec : decodeTypeALCH q m = typeOf S I d :=
      decodeTypeALCH_encodeTypeALCH q (typeOf_subset S I d)
    have htb : ∀ E ∈ S, m.testBit (sub.idxOf E.toPrefixTokens) = true ↔ d ∈ E.eval I := by
      intro E hES
      have h1 := decodeTypeALCH_mem_iff q m E
      rw [hdec, mem_typeOf_iff] at h1
      exact ⟨fun h => (h1.mpr ⟨hES, h⟩).2, fun h => (h1.mp ⟨hES, h⟩).2⟩
    simp only [init, List.mem_filter, List.mem_range]
    refine ⟨encodeTypeALCH_lt q _, ?_⟩
    unfold isLocConsExec
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · split_ifs with htop
      · rw [← Concept.toPrefixTokens_top] at htop ⊢
        have htopRaw : Concept.top ∈ R := (mem_rawSubListALCH_iff q .top).mp htop
        exact (htb .top (hRawToS .top htopRaw)).mpr (by simp)
      · rfl
    · intro w hw
      rcases mem_rawSubListALCH_exists q hw with ⟨E, hER, rfl⟩
      rw [dotNegTokens_toPrefixTokens]
      have hES : E ∈ S := hRawToS E hER
      have hdS : Concept.dotNeg E ∈ S := hDotToS E hER
      rw [beq_iff_eq]
      cases h1 : m.testBit (sub.idxOf E.toPrefixTokens)
      · simp only [Bool.not_false]
        refine (htb _ hdS).mpr (Concept.mem_eval_dotNeg.mpr fun hdE => ?_)
        have := (htb _ hES).mpr hdE
        simp [h1] at this
      · simp only [Bool.not_true]
        cases h2 : m.testBit (sub.idxOf (Concept.dotNeg E).toPrefixTokens)
        · rfl
        · exfalso
          exact (Concept.mem_eval_dotNeg.mp ((htb _ hdS).mp h2)) ((htb _ hES).mp h1)
    · intro w1 hw1 w2 hw2
      split_ifs with hconj
      · rcases mem_rawSubListALCH_exists q hw1 with ⟨E1, hE1, rfl⟩
        rcases mem_rawSubListALCH_exists q hw2 with ⟨E2, hE2, rfl⟩
        rw [← Concept.toPrefixTokens_and] at hconj ⊢
        have hAndR : Concept.and E1 E2 ∈ R := (mem_rawSubListALCH_iff q _).mp hconj
        have hAndS : Concept.and E1 E2 ∈ S := hRawToS _ hAndR
        have h1S : E1 ∈ S := hRawToS _ hE1
        have h2S : E2 ∈ S := hRawToS _ hE2
        rw [beq_iff_eq]
        by_cases hA : d ∈ (Concept.and E1 E2).eval I
        · have hA' := hA
          rw [Concept.eval_and, Set.mem_inter_iff] at hA'
          rw [(htb _ hAndS).mpr hA, (htb _ h1S).mpr hA'.1, (htb _ h2S).mpr hA'.2]; rfl
        · have hA1 : m.testBit (sub.idxOf (Concept.and E1 E2).toPrefixTokens) = false := by
            cases h : m.testBit (sub.idxOf (Concept.and E1 E2).toPrefixTokens)
            · rfl
            · exact False.elim (hA ((htb _ hAndS).mp h))
          rw [hA1]
          cases h1' : m.testBit (sub.idxOf E1.toPrefixTokens)
          · rfl
          · cases h2' : m.testBit (sub.idxOf E2.toPrefixTokens)
            · rfl
            · exfalso
              exact hA (by
                rw [Concept.eval_and, Set.mem_inter_iff]
                exact ⟨(htb _ h1S).mp h1', (htb _ h2S).mp h2'⟩)
      · rfl
    · intro p hp
      rw [ALCHQuery.toRaw_eq] at hp
      simp only [List.mem_map] at hp
      rcases hp with ⟨ci, hci, rfl⟩
      have hL : ci.lhs ∈ S := hRawToS _ (by
        dsimp only [R, O]; rw [alchRawSub_eq]
        simp only [ALCHQuery.toOntology_cis, Finset.mem_union, Finset.mem_biUnion,
          List.mem_toFinset]
        exact Or.inr ⟨ci, hci, Or.inl ci.lhs.self_mem_rawSubconcepts⟩)
      have hR : ci.rhs ∈ S := hRawToS _ (by
        dsimp only [R, O]; rw [alchRawSub_eq]
        simp only [ALCHQuery.toOntology_cis, Finset.mem_union, Finset.mem_biUnion,
          List.mem_toFinset]
        exact Or.inr ⟨ci, hci, Or.inr ci.rhs.self_mem_rawSubconcepts⟩)
      cases h1 : m.testBit (sub.idxOf ci.lhs.toPrefixTokens)
      · simp
      · simp only [Bool.not_true, Bool.false_or]
        have hdL := (htb _ hL).mp h1
        have hciMem : ci ∈ O.cis := by
          rw [ALCHQuery.toOntology_cis]; exact List.mem_toFinset.mpr hci
        exact (htb _ hR).mpr ((Interpretation.satisfiesCI_iff.mp (hI.cis ci hciMem)) d hdL)
  have hstep_sub : ∀ xs m, m ∈ step xs → m ∈ xs := fun xs m hm => (List.mem_filter.mp hm).1
  have hiter_sub : ∀ k m, m ∈ step^[k] init → m ∈ init := by
    intro k
    induction k with
    | zero => intro m hm; exact hm
    | succ k ih =>
      intro m hm; rw [Function.iterate_succ_apply'] at hm; exact ih m (hstep_sub _ _ hm)
  have hfixed : ∀ m, m ∈ step^[init.length] init → m ∈ step^[init.length + 1] init := by
    have hcard : ∀ k, (∀ j < k, (step^[j + 1] init).length < (step^[j] init).length) →
        (step^[k] init).length + k ≤ init.length := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hdec
        have h1 := ih fun j hj => hdec j (Nat.lt_succ_of_lt hj)
        have h2 := hdec k (Nat.lt_succ_self k)
        omega
    have hex : ∃ j ≤ init.length, step^[j + 1] init = step^[j] init := by
      by_contra hall
      push Not at hall
      have hdec : ∀ j < init.length + 1, (step^[j + 1] init).length < (step^[j] init).length := by
        intro j hj
        have hne := hall j (by omega)
        rw [Function.iterate_succ_apply'] at hne ⊢
        have hle : (step (step^[j] init)).length ≤ (step^[j] init).length :=
          List.length_filter_le _ _
        by_contra hge
        have heqLen : (step (step^[j] init)).length = (step^[j] init).length := by omega
        exact hne (List.Sublist.eq_of_length (List.filter_sublist) heqLen)
      have hle := hcard (init.length + 1) hdec
      omega
    rcases hex with ⟨j, hj, heq⟩
    have hconst : ∀ k, step^[j + k] init = step^[j] init := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show j + (k + 1) = (j + k) + 1 by omega, Function.iterate_succ_apply', ih,
          ← Function.iterate_succ_apply' step j]
        exact heq
    have hfin : step^[init.length + 1] init = step^[init.length] init := by
      have h1 := hconst (init.length - j + 1)
      have h2 := hconst (init.length - j)
      have he1 : j + (init.length - j + 1) = init.length + 1 := by omega
      have he2 : j + (init.length - j) = init.length := by omega
      rw [he1] at h1; rw [he2] at h2
      exact h1.trans h2.symm
    intro m hm; rwa [hfin]
  constructor
  · intro hMem
    let Tstar := step^[init.length] init
    have hInitMem : mask ∈ init := hiter_sub init.length mask hMem
    have hMaskLt : mask < 2 ^ sub.length := List.mem_range.mp (List.mem_filter.mp hInitMem).1
    refine ⟨hMaskLt, ?_⟩
    have hPos : 0 < Tstar.length := List.length_pos_of_mem hMem
    let I₀ : Interpretation.{0} ℕ ℕ :=
      { Domain := Fin Tstar.length
        nonempty := ⟨⟨0, hPos⟩⟩
        interpC := fun A => {x | Concept.atom A ∈ decodeTypeALCH q Tstar[x.1]}
        interpR := fun r x y =>
          alchViableSucc O S (decodeTypeALCH q Tstar[x.1]) r (decodeTypeALCH q Tstar[y.1]) }
    have hLocOf : ∀ x : I₀.Domain, isLocConsExec q.toRaw rawSub sub Tstar[x.1] = true := fun x =>
      (List.mem_filter.mp (hiter_sub init.length _ (List.getElem_mem x.2))).2
    have hTruthRaw : ∀ E ∈ R, ∀ x : I₀.Domain,
        x ∈ E.eval I₀ ↔ E ∈ decodeTypeALCH q Tstar[x.1] := by
      intro E
      induction E with
      | top =>
        intro hRaw x
        have hloc := hLocOf x
        unfold isLocConsExec at hloc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hloc
        have htopMem : Concept.top.toPrefixTokens ∈ rawSub :=
          (mem_rawSubListALCH_iff q .top).mpr hRaw
        rw [Concept.toPrefixTokens_top] at htopMem
        have htopBit : Tstar[x.1].testBit (sub.idxOf [(0, 0, 0)]) = true := by
          have := hloc.1.1.1
          simpa [htopMem] using this
        simp only [Concept.eval_top, Set.mem_univ, true_iff]
        exact (decodeTypeALCH_mem_iff q _ .top).mpr
          ⟨hRawToS .top hRaw, by rw [Concept.toPrefixTokens_top]; exact htopBit⟩
      | atom A =>
        intro _ x
        simp only [Concept.eval_atom, I₀]
        rfl
      | neg C ih =>
        intro hRaw x
        have hCRaw : C ∈ R := alchRawSub_sub hRaw (Concept.mem_rawSubconcepts_neg C)
        rw [Concept.eval_neg, Set.mem_compl_iff, ih hCRaw x]
        have hloc := hLocOf x
        unfold isLocConsExec at hloc
        simp only [Bool.and_eq_true, List.all_eq_true] at hloc
        have hdot := hloc.1.1.2 (Concept.neg C).toPrefixTokens
          ((mem_rawSubListALCH_iff q (.neg C)).mpr hRaw)
        rw [dotNegTokens_toPrefixTokens, Concept.dotNeg_neg, beq_iff_eq] at hdot
        rw [decodeTypeALCH_mem_iff, decodeTypeALCH_mem_iff]
        have hCS : C ∈ alchSub q.toOntology q.C₀ q.D₀.neg := hRawToS C hCRaw
        have hnCS : C.neg ∈ alchSub q.toOntology q.C₀ q.D₀.neg := hRawToS C.neg hRaw
        dsimp only [sub] at hdot
        cases h1 : Tstar[x.1].testBit ((subListALCH q.toRaw).idxOf C.neg.toPrefixTokens)
        · simp only [h1, Bool.not_false] at hdot
          simp [hCS, hdot]
        · simp only [h1, Bool.not_true] at hdot
          simp [hnCS, hdot]
      | and C D ihC ihD =>
        intro hRaw x
        have hCRaw := alchRawSub_sub hRaw (Concept.mem_rawSubconcepts_and_left C D)
        have hDRaw := alchRawSub_sub hRaw (Concept.mem_rawSubconcepts_and_right C D)
        rw [Concept.eval_and, Set.mem_inter_iff, ihC hCRaw x, ihD hDRaw x]
        have hloc := hLocOf x
        unfold isLocConsExec at hloc
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hloc
        have hand := hloc.1.2 C.toPrefixTokens ((mem_rawSubListALCH_iff q C).mpr hCRaw)
          D.toPrefixTokens ((mem_rawSubListALCH_iff q D).mpr hDRaw)
        have hconjMem : (3, 0, 0) :: (C.toPrefixTokens ++ D.toPrefixTokens) ∈ rawSub := by
          rw [← Concept.toPrefixTokens_and]; exact (mem_rawSubListALCH_iff q (.and C D)).mpr hRaw
        simp only [hconjMem, ↓reduceIte, beq_iff_eq] at hand
        rw [← Concept.toPrefixTokens_and] at hand
        dsimp only [sub] at hand
        rw [decodeTypeALCH_mem_iff, decodeTypeALCH_mem_iff, decodeTypeALCH_mem_iff]
        have hCS : C ∈ alchSub q.toOntology q.C₀ q.D₀.neg := hRawToS C hCRaw
        have hDS : D ∈ alchSub q.toOntology q.C₀ q.D₀.neg := hRawToS D hDRaw
        have hCDS : Concept.and C D ∈ alchSub q.toOntology q.C₀ q.D₀.neg := hRawToS _ hRaw
        rw [hand]; simp [hCS, hDS, hCDS]
      | atLeast n r C ih =>
        intro hRaw x
        have hALC := alchRawSub_isALC q.C₀_isALC (Concept.isALC_neg.mpr q.D₀_isALC)
          (.atLeast n r C) hRaw
        obtain ⟨rfl, _⟩ := Concept.isALC_atLeast_iff.mp hALC
        have hCRaw := alchRawSub_sub hRaw (Concept.mem_rawSubconcepts_atLeast 1 r C)
        rw [Concept.atLeast_one_eq_existsRole] at hRaw ⊢
        rw [Concept.mem_eval_existsRole]
        constructor
        · rintro ⟨y, hViable, hCy⟩
          have hCt' : C ∈ decodeTypeALCH q Tstar[y.1] := (ih hCRaw y).mp hCy
          by_contra hnotEx
          have hCS : C ∈ S := hRawToS C hCRaw
          have hExS : Concept.existsRole r C ∈ S := hRawToS _ hRaw
          have hdotSlash : Concept.dotNeg C ∈ alchSlash O S (decodeTypeALCH q Tstar[x.1]) r :=
            mem_alchSlash_iff.mpr ⟨C, hCS, ⟨r, entailsRISyn_refl O r, hExS, hnotEx⟩, rfl⟩
          have hdotMem : Concept.dotNeg C ∈ decodeTypeALCH q Tstar[y.1] :=
            (alchViableSucc_iff.mp hViable) hdotSlash
          have hloc := hLocOf y
          unfold isLocConsExec at hloc
          simp only [Bool.and_eq_true, List.all_eq_true] at hloc
          have hdot := hloc.1.1.2 C.toPrefixTokens ((mem_rawSubListALCH_iff q C).mpr hCRaw)
          rw [dotNegTokens_toPrefixTokens, beq_iff_eq] at hdot
          have h1 := ((decodeTypeALCH_mem_iff q Tstar[y.1] C).mp hCt').2
          have h2 := ((decodeTypeALCH_mem_iff q Tstar[y.1] _).mp hdotMem).2
          rw [hdot, h1] at h2
          exact Bool.noConfusion h2
        · intro hEx
          have hxFix := hfixed Tstar[x.1] (List.getElem_mem x.2)
          rw [Function.iterate_succ_apply'] at hxFix
          have hSat := (List.mem_filter.mp hxFix).2
          simp only [List.all_eq_true, List.mem_range] at hSat
          have hExS : Concept.existsRole r C ∈ S := hRawToS _ hRaw
          have hmemSub : (Concept.existsRole r C).toPrefixTokens ∈ sub :=
            (mem_subListALCH_iff q _).mpr hExS
          let idx := sub.idxOf (Concept.existsRole r C).toPrefixTokens
          have hidx : idx < sub.length := List.idxOf_lt_length_of_mem hmemSub
          have hget : sub.getD idx [] = (4, 1, r) :: C.toPrefixTokens := by
            rw [list_getD_eq_getElem _ _ _ hidx, List.getElem_idxOf hidx,
              ← Concept.atLeast_one_eq_existsRole, Concept.toPrefixTokens_atLeast]
          have htb : Tstar[x.1].testBit idx = true := ((decodeTypeALCH_mem_iff q _ _).mp hEx).2
          have hExOk := hSat idx hidx
          rw [hget] at hExOk
          simp only [List.headD_cons, List.tail_cons, beq_self_eq_true, Bool.true_and,
            htb, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at hExOk
          rcases hExOk with ⟨t'Mask, ht'Mem, ht'C, hViableB⟩
          obtain ⟨yIdx, hyLt, hyEq⟩ := List.getElem_of_mem ht'Mem
          refine ⟨⟨yIdx, hyLt⟩, ?_, ?_⟩
          · have hV := (viableSuccExec_iff q Tstar[x.1] r t'Mask).mp hViableB
            dsimp only [I₀]
            rw [hyEq]
            exact hV
          · rw [ih hCRaw ⟨yIdx, hyLt⟩, decodeTypeALCH_mem_iff]
            exact ⟨hRawToS C hCRaw, by rw [hyEq]; exact ht'C⟩
    have hTruthS : ∀ E ∈ S, ∀ x : I₀.Domain,
        x ∈ E.eval I₀ ↔ E ∈ decodeTypeALCH q Tstar[x.1] := by
      intro E hES x
      have hES' : E ∈ Concept.negClosure R := by
        dsimp only [S] at hES; rwa [alchSub_eq] at hES
      rcases Concept.mem_negClosure_iff.mp hES' with hRaw | ⟨F, hFRaw, rfl⟩
      · exact hTruthRaw E hRaw x
      · rw [Concept.mem_eval_dotNeg, hTruthRaw F hFRaw x]
        have hloc := hLocOf x
        unfold isLocConsExec at hloc
        simp only [Bool.and_eq_true, List.all_eq_true] at hloc
        have hdot := hloc.1.1.2 F.toPrefixTokens ((mem_rawSubListALCH_iff q F).mpr hFRaw)
        rw [dotNegTokens_toPrefixTokens, beq_iff_eq] at hdot
        dsimp only [sub] at hdot
        rw [decodeTypeALCH_mem_iff, decodeTypeALCH_mem_iff]
        have hFS : F ∈ alchSub q.toOntology q.C₀ q.D₀.neg := hRawToS F hFRaw
        have hES'' : F.dotNeg ∈ alchSub q.toOntology q.C₀ q.D₀.neg := hES
        cases h1 : Tstar[x.1].testBit ((subListALCH q.toRaw).idxOf F.toPrefixTokens)
        · simp only [h1, Bool.not_false] at hdot; simp [hES'', hdot]
        · simp only [h1, Bool.not_true] at hdot; simp [hFS, hdot]
    have hI₀ : I₀.ModelsALCH O := by
      refine ⟨fun ci hci => ?_, fun ri hri => ?_⟩
      · rw [Interpretation.satisfiesCI_iff]
        intro x hx
        have hciL : ci ∈ q.cis := by
          rw [ALCHQuery.toOntology_cis] at hci; exact List.mem_toFinset.mp hci
        have hL : ci.lhs ∈ R := by
          dsimp only [R, O]; rw [alchRawSub_eq]
          simp only [ALCHQuery.toOntology_cis, Finset.mem_union, Finset.mem_biUnion,
            List.mem_toFinset]
          exact Or.inr ⟨ci, hciL, Or.inl ci.lhs.self_mem_rawSubconcepts⟩
        have hR : ci.rhs ∈ R := by
          dsimp only [R, O]; rw [alchRawSub_eq]
          simp only [ALCHQuery.toOntology_cis, Finset.mem_union, Finset.mem_biUnion,
            List.mem_toFinset]
          exact Or.inr ⟨ci, hciL, Or.inr ci.rhs.self_mem_rawSubconcepts⟩
        have hxL : ci.lhs ∈ decodeTypeALCH q Tstar[x.1] := (hTruthRaw ci.lhs hL x).mp hx
        have hloc := hLocOf x
        unfold isLocConsExec at hloc
        simp only [Bool.and_eq_true, List.all_eq_true] at hloc
        have hciOk := hloc.2 (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens) (by
          rw [ALCHQuery.toRaw_eq]; exact List.mem_map.mpr ⟨ci, hciL, rfl⟩)
        have htbL : Tstar[x.1].testBit (sub.idxOf ci.lhs.toPrefixTokens) = true :=
          ((decodeTypeALCH_mem_iff q _ _).mp hxL).2
        simp only [htbL, Bool.not_true, Bool.false_or] at hciOk
        exact (hTruthRaw ci.rhs hR x).mpr
          ((decodeTypeALCH_mem_iff q _ _).mpr ⟨hRawToS _ hR, hciOk⟩)
      · rw [Interpretation.satisfiesRI_iff]
        intro x y hViable
        exact alchViableSucc_iff.mpr
          ((alchSlash_mono_role (entailsRISyn_of_mem hri)).trans (alchViableSucc_iff.mp hViable))
    obtain ⟨mIdx, hmLt, hmEq⟩ := List.getElem_of_mem hMem
    let I := Interpretation.ulift.{0, u} I₀
    rw [isRealizableTypeALCH_iff]
    refine ⟨I, Interpretation.uliftPt.{0, u} I₀ ⟨mIdx, hmLt⟩,
      Interpretation.modelsALCH_ulift hI₀, ?_⟩
    ext E
    rw [mem_typeOf_iff, Interpretation.mem_eval_uliftPt]
    by_cases hES : E ∈ S
    · rw [hTruthS E hES ⟨mIdx, hmLt⟩, hmEq]
      exact ⟨fun h => ⟨hES, h⟩, fun h => h.2⟩
    · exact ⟨fun h => False.elim (hES ((decodeTypeALCH_mem_iff q mask E).mp h).1),
        fun h => False.elim (hES h.1)⟩
  · rintro ⟨hLt, hReal⟩
    rw [isRealizableTypeALCH_iff] at hReal
    rcases hReal with ⟨I, d, hI, hEq⟩
    have hMaskEq : mask = encodeTypeALCH q (typeOf S I d) := by
      rw [← hEq, encodeTypeALCH_decodeTypeALCH q hLt]
    rw [hMaskEq]
    have hAllSurvive : ∀ k (e : I.Domain), encodeTypeALCH q (typeOf S I e) ∈ step^[k] init := by
      intro k
      induction k with
      | zero => intro e; exact hreal_locCons I hI e
      | succ k ih =>
        intro e
        rw [Function.iterate_succ_apply']
        refine List.mem_filter.mpr ⟨ih e, ?_⟩
        simp only [List.all_eq_true, List.mem_range]
        intro i hi
        have hw : sub.getD i [] ∈ sub := by
          rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
        rcases mem_subListALCH_exists q hw with ⟨E, hES, hEEq⟩
        rw [← hEEq]
        cases E with
        | top => simp [Concept.toPrefixTokens_top]
        | atom A => simp [Concept.toPrefixTokens_atom]
        | neg C => simp [Concept.toPrefixTokens_neg]
        | and C D => simp [Concept.toPrefixTokens_and]
        | atLeast n r C =>
          simp only [Concept.toPrefixTokens_atLeast, List.headD_cons, List.tail_cons,
            beq_self_eq_true, Bool.true_and]
          split_ifs with hcond
          · simp only [Bool.and_eq_true] at hcond
            rcases hcond with ⟨hn1, htb⟩
            simp only [beq_iff_eq] at hn1; subst hn1
            rw [Concept.atLeast_one_eq_existsRole] at hES
            have hnodup : sub.Nodup := nodup_subListALCH _
            have hidxEq : sub.idxOf (Concept.existsRole r C).toPrefixTokens = i := by
              rw [← Concept.atLeast_one_eq_existsRole, hEEq, list_getD_eq_getElem _ _ _ hi]
              exact list_idxOf_getElem hnodup i hi
            have heMem : Concept.existsRole r C ∈ typeOf S I e := by
              rw [← decodeTypeALCH_encodeTypeALCH q (typeOf_subset S I e), decodeTypeALCH_mem_iff]
              exact ⟨hES, by rw [hidxEq]; exact htb⟩
            have heEval := (mem_typeOf_iff.mp heMem).2
            rw [Concept.mem_eval_existsRole] at heEval
            rcases heEval with ⟨e', hre', hCe'⟩
            simp only [List.any_eq_true, Bool.and_eq_true]
            refine ⟨encodeTypeALCH q (typeOf S I e'), ih e', ?_, ?_⟩
            · have hExRaw : Concept.existsRole r C ∈ R := by
                have hES' : Concept.existsRole r C ∈ Concept.negClosure R := by
                  rwa [alchSub_eq] at hES
                exact Concept.mem_of_mem_negClosure_not_neg
                  (fun F hF => alchRawSub_sub hF (Concept.mem_rawSubconcepts_neg F))
                  (fun F h => by rw [← Concept.atLeast_one_eq_existsRole] at h; cases h) hES'
              have hCS : C ∈ S :=
                hRawToS C (alchRawSub_sub hExRaw (Concept.mem_rawSubconcepts_existsRole r C))
              have hCe'Mem : C ∈ decodeTypeALCH q (encodeTypeALCH q (typeOf S I e')) := by
                rw [decodeTypeALCH_encodeTypeALCH q (typeOf_subset S I e'), mem_typeOf_iff]
                exact ⟨hCS, hCe'⟩
              exact ((decodeTypeALCH_mem_iff q _ _).mp hCe'Mem).2
            · rw [viableSuccExec_iff, decodeTypeALCH_encodeTypeALCH q (typeOf_subset S I e),
                decodeTypeALCH_encodeTypeALCH q (typeOf_subset S I e'), alchViableSucc_iff]
              exact alchSlash_subset_typeOf hI hre'
          · rfl
    exact hAllSurvive init.length d

/-! ### Polynomial-Time Certificates for ALCH Precomputation and Type Elimination -/

theorem computableInPolyTime_testBit_unary :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
      (encPair encUnary encUnary) encBool :=
  ComputableInPolyTime.binary_testBit
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary))
    (ComputableInPolyTime.snd encUnary encUnary)

theorem computableInPolyTime_testBit_unary_apply {α : Type} {encIn : α ↪ List Bool}
    {m i : α → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a => (m a).testBit (i a)) encIn encBool :=
  computableInPolyTime_testBit_unary.comp (ComputableInPolyTime.pair hm hi)

theorem computableInPolyTime_testBit_idxOf {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {l : α → List (List ConceptToken)} {w : α → List ConceptToken}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encList (encList encToken)))
    (hw : ComputableInPolyTime w encIn (encList encToken)) :
    ComputableInPolyTime (fun a => (m a).testBit ((l a).idxOf (w a))) encIn encBool :=
  computableInPolyTime_testBit_unary_apply hm
    (ComputableInPolyTime.of_enc_eq
      ((ComputableInPolyTime.idxOf (encList encToken)).comp (ComputableInPolyTime.pair hl hw))
      (fun a => by
        dsimp only [Function.comp]
        congr 1
        simp only [List.idxOf]
        congr 1
        funext x
        simp))

theorem computableInPolyTime_rawSubListALCH :
    ComputableInPolyTime rawSubListALCH encRawALCH (encList (encList encToken)) := by
  have hraw := computableInPolyTime_rawSubTokens
  have hdedup := computableInPolyTime_dedupList (encList encToken)
  have hconst2 : ComputableInPolyTime (fun _ : RawALCH => (2, 0, 0)) encRawALCH encToken :=
    ComputableInPolyTime.const (2, 0, 0)
  unfold rawSubListALCH
  polytime

theorem computableInPolyTime_subListALCH :
    ComputableInPolyTime subListALCH encRawALCH (encList (encList encToken)) := by
  have hraw := computableInPolyTime_rawSubListALCH
  have hdot := computableInPolyTime_dotNegTokens
  have hdedup := computableInPolyTime_dedupList (encList encToken)
  unfold subListALCH
  polytime

theorem computableInPolyTime_allRolesALCH :
    ComputableInPolyTime allRolesALCH encRawALCH (encList encNat) := by
  have hsub := computableInPolyTime_subListALCH
  have hdedup := computableInPolyTime_dedupList encNat
  have hhd : ComputableInPolyTime (fun w : List ConceptToken => w.headD (0, 0, 0))
      (encList encToken) encToken :=
    ComputableInPolyTime.headD (encA := encToken) (0, 0, 0)
  have hflat1 : ComputableInPolyTime
      (fun l : List (ℕ × ℕ) => l.flatMap (fun p => [p.1, p.2]))
      (encList (encPair encNat encNat)) (encList encNat) := by
    polytime
  have hflat2 : ComputableInPolyTime
      (fun l : List (List ConceptToken) =>
        l.flatMap (fun w => if (w.headD (0, 0, 0)).1 == 4 then [(w.headD (0, 0, 0)).2.2] else []))
      (encList (encList encToken)) (encList encNat) := by
    have hbody : ComputableInPolyTime
        (fun w : List ConceptToken =>
          if (w.headD (0, 0, 0)).1 == 4 then [(w.headD (0, 0, 0)).2.2] else [])
        (encList encToken) (encList encNat) := by
      have h1 : ComputableInPolyTime (fun w : List ConceptToken => (w.headD (0, 0, 0)).1)
          (encList encToken) encNat := by polytime
      have h2 : ComputableInPolyTime (fun w : List ConceptToken => (w.headD (0, 0, 0)).2.2)
          (encList encToken) encNat := by polytime
      have hnil : ComputableInPolyTime (fun _ : List ConceptToken => ([] : List ℕ))
          (encList encToken) (encList encNat) := ComputableInPolyTime.const []
      polytime
    exact ComputableInPolyTime.flatMapWith (encP := encBool)
      (par := fun _ : List (List ConceptToken) => false)
      (f := fun p : Bool × List ConceptToken =>
        if (p.2.headD (0, 0, 0)).1 == 4 then [(p.2.headD (0, 0, 0)).2.2] else [])
      (hbody.comp (ComputableInPolyTime.snd encBool (encList encToken)))
      (by polytime) ComputableInPolyTime.id'
  unfold allRolesALCH
  polytime

theorem computableInPolyTime_superRolesExec :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ => superRolesExec p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) encNat)
      (encList encNat) := by
  have hdedup := computableInPolyTime_dedupList encNat
  unfold superRolesExec
  have hstep : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × List ℕ =>
        dedupList (q.2 ++ (q.1.filter (fun p => q.2.contains p.1)).map Prod.snd))
      (encPair (encList (encPair encNat encNat)) (encList encNat)) (encList encNat) := by
    polytime
  refine ComputableInPolyTime.iterateWith
    (encPar := encList (encPair encNat encNat)) (encState := encList encNat)
    (par := fun p : (List (ℕ × ℕ) × List ℕ) × ℕ => p.1.1)
    (count := fun p : (List (ℕ × ℕ) × List ℕ) × ℕ => p.1.2.length)
    (init := fun p : (List (ℕ × ℕ) × List ℕ) × ℕ => [p.2])
    (step := fun ris acc =>
      dedupList (acc ++ (ris.filter (fun p => acc.contains p.1)).map Prod.snd))
    (by polytime) (by polytime) (by polytime) hstep
    (bound := fun p =>
      4 * ((encPair (encPair (encList (encPair encNat encNat)) (encList encNat))
        encNat p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 4 2 fun _ => le_rfl) (fun p i _ => ?_)
  set stepFn : List ℕ → List ℕ :=
    fun acc => dedupList (acc ++ (p.1.1.filter (fun e => acc.contains e.1)).map Prod.snd)
  have hsub : ∀ k x, x ∈ stepFn^[k] [p.2] → x = p.2 ∨ ∃ e ∈ p.1.1, e.2 = x := by
    intro k
    induction k with
    | zero => intro x hx; left; simpa using hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      simp only [stepFn, mem_dedupList_iff, List.mem_append, List.mem_map, List.mem_filter] at hx
      rcases hx with h | ⟨e, ⟨he, _⟩, rfl⟩
      · exact ih x h
      · exact Or.inr ⟨e, he, rfl⟩
  have hnodup : (stepFn^[i] [p.2]).Nodup := by
    cases i with
    | zero => simp
    | succ k => rw [Function.iterate_succ_apply']; exact nodup_dedupList _
  have hset : (stepFn^[i] [p.2]).toFinset ⊆ insert p.2 (p.1.1.map Prod.snd).toFinset := by
    intro x hx
    rcases hsub i x (List.mem_toFinset.mp hx) with rfl | ⟨e, he, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hsum : (encList encNat (stepFn^[i] [p.2])).length ≤
      (2 * (encNat p.2).length + 1) + (encList (encPair encNat encNat) p.1.1).length := by
    rw [length_encList, list_sum_map_eq_finset_sum _ hnodup]
    refine (Finset.sum_le_sum_of_subset hset).trans ?_
    have hins : ∑ x ∈ insert p.2 (p.1.1.map Prod.snd).toFinset, (2 * (encNat x).length + 1) ≤
        (2 * (encNat p.2).length + 1) +
          ∑ x ∈ (p.1.1.map Prod.snd).toFinset, (2 * (encNat x).length + 1) := by
      by_cases h : p.2 ∈ (p.1.1.map Prod.snd).toFinset
      · rw [Finset.insert_eq_of_mem h]; omega
      · rw [Finset.sum_insert h]
    have hris : ∑ x ∈ (p.1.1.map Prod.snd).toFinset, (2 * (encNat x).length + 1) ≤
        (encList (encPair encNat encNat) p.1.1).length := by
      rw [length_encList]
      induction p.1.1 with
      | nil => simp
      | cons e es ihes =>
        simp only [List.map_cons, List.toFinset_cons, List.sum_cons]
        by_cases h : e.2 ∈ (es.map Prod.snd).toFinset
        · rw [Finset.insert_eq_of_mem h]
          exact ihes.trans (Nat.le_add_left _ _)
        · rw [Finset.sum_insert h]
          have hle : 2 * (encNat e.2).length + 1 ≤
              2 * (encPair encNat encNat e).length + 1 := by
            rw [length_encPair]; omega
          exact Nat.add_le_add hle ihes
    omega
  have hP : (encPair (encPair (encList (encPair encNat encNat)) (encList encNat)) encNat p).length =
      2 * (2 * (encList (encPair encNat encNat) p.1.1).length + 1 + (encList encNat p.1.2).length) +
        1 + (encNat p.2).length := by
    simp only [length_encPair]
  nlinarith

theorem computableInPolyTime_viableSuccExec :
    ComputableInPolyTime
      (fun p : ((List (List ConceptToken) × List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ × ℕ)) =>
        viableSuccExec p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair
        (encPair (encList (encList encToken))
          (encPair (encList (encPair encNat encNat)) (encList encNat)))
        (encPair encUnary (encPair encNat encUnary)))
      encBool := by
  have hsup := computableInPolyTime_superRolesExec
  have hdot := computableInPolyTime_dotNegTokens
  have hhd : ComputableInPolyTime (fun w : List ConceptToken => w.headD (0, 0, 0))
      (encList encToken) encToken :=
    ComputableInPolyTime.headD (encA := encToken) (0, 0, 0)
  have hgetSub : ComputableInPolyTime
      (fun q : List (List ConceptToken) × ℕ => q.1.getD q.2 [])
      (encPair (encList (encList encToken)) encUnary) (encList encToken) :=
    ComputableInPolyTime.listGetD (encA := encList encToken) []
  let encP := encPair
    (encPair (encList (encList encToken))
      (encPair (encList (encPair encNat encNat)) (encList encNat)))
    (encPair encUnary (encPair encNat encUnary))
  unfold viableSuccExec
  refine ComputableInPolyTime.allWithInput (encA := encUnary) (by polytime) ?_
  let P := ((List (List ConceptToken) × List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ × ℕ)) × ℕ
  have hwArg : ComputableInPolyTime (fun q : P => (q.1.1.1, q.2)) (encPair encP encUnary)
      (encPair (encList (encList encToken)) encUnary) := by polytime
  have hw : ComputableInPolyTime (fun q : P => q.1.1.1.getD q.2 []) (encPair encP encUnary)
      (encList encToken) := hgetSub.comp hwArg
  have hhdw : ComputableInPolyTime (fun q : P => (q.1.1.1.getD q.2 []).headD (0, 0, 0))
      (encPair encP encUnary) encToken := hhd.comp hw
  have h1 : ComputableInPolyTime (fun q : P => q.1.2.1.testBit q.2)
      (encPair encP encUnary) encBool :=
    computableInPolyTime_testBit_unary_apply (by polytime) (by polytime)
  have h2 : ComputableInPolyTime
      (fun q : P => q.1.2.2.2.testBit (q.1.1.1.idxOf (dotNegTokens (q.1.1.1.getD q.2 []).tail)))
      (encPair encP encUnary) encBool :=
    computableInPolyTime_testBit_idxOf (by polytime) (by polytime) (by polytime)
  have hcond : ComputableInPolyTime
      (fun q : P => let hd := (q.1.1.1.getD q.2 []).headD (0, 0, 0)
        hd.1 == 4 && hd.2.1 == 1 &&
          (superRolesExec q.1.1.2.1 q.1.1.2.2 q.1.2.2.1).contains hd.2.2 &&
            !(q.1.2.1.testBit q.2))
      (encPair encP encUnary) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.beq (encB := encNat) (by polytime) (ComputableInPolyTime.const 4))
          (ComputableInPolyTime.beq (encB := encNat) (by polytime) (ComputableInPolyTime.const 1)))
        (ComputableInPolyTime.contains (encA := encNat) (by polytime) (by polytime)))
      (ComputableInPolyTime.bool_not.comp h1)
  exact ComputableInPolyTime.ite' hcond h2 (ComputableInPolyTime.const true)

theorem computableInPolyTime_isLocConsExec :
    ComputableInPolyTime
      (fun p : (RawALCH × List (List ConceptToken) × List (List ConceptToken)) × ℕ =>
        isLocConsExec p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair
        (encPair encRawALCH (encPair (encList (encList encToken)) (encList (encList encToken))))
        encUnary)
      encBool := by
  have hdot := computableInPolyTime_dotNegTokens
  let T := (RawALCH × List (List ConceptToken) × List (List ConceptToken)) × ℕ
  let encIn : T ↪ List Bool := encPair
    (encPair encRawALCH (encPair (encList (encList encToken)) (encList (encList encToken))))
    encUnary
  have hc0 : ComputableInPolyTime (fun _ : T => ([(0, 0, 0)] : List ConceptToken))
      encIn (encList encToken) := ComputableInPolyTime.const [(0, 0, 0)]
  have htop : ComputableInPolyTime
      (fun p : T =>
        if p.1.2.1.contains [(0, 0, 0)] then p.2.testBit (p.1.2.2.idxOf [(0, 0, 0)]) else true)
      encIn encBool := by
    have ht0 : ComputableInPolyTime
        (fun p : T => p.2.testBit (p.1.2.2.idxOf [(0, 0, 0)])) encIn encBool :=
      computableInPolyTime_testBit_idxOf (by polytime) (by polytime) hc0
    polytime
  have hdotOk : ComputableInPolyTime
      (fun p : T => p.1.2.1.all fun w =>
        p.2.testBit (p.1.2.2.idxOf (dotNegTokens w)) == !(p.2.testBit (p.1.2.2.idxOf w)))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encList encToken) (by polytime) ?_
    have h1 : ComputableInPolyTime
        (fun q : T × List ConceptToken => q.1.2.testBit (q.1.1.2.2.idxOf (dotNegTokens q.2)))
        (encPair encIn (encList encToken)) encBool :=
      computableInPolyTime_testBit_idxOf (by polytime) (by polytime) (by polytime)
    have h2 : ComputableInPolyTime
        (fun q : T × List ConceptToken => q.1.2.testBit (q.1.1.2.2.idxOf q.2))
        (encPair encIn (encList encToken)) encBool :=
      computableInPolyTime_testBit_idxOf (by polytime) (by polytime) (by polytime)
    polytime
  have handOk : ComputableInPolyTime
      (fun p : T => p.1.2.1.all fun w1 => p.1.2.1.all fun w2 =>
        if p.1.2.1.contains ((3, 0, 0) :: (w1 ++ w2)) then
          p.2.testBit (p.1.2.2.idxOf ((3, 0, 0) :: (w1 ++ w2))) ==
            (p.2.testBit (p.1.2.2.idxOf w1) && p.2.testBit (p.1.2.2.idxOf w2))
        else true)
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encList encToken) (by polytime) ?_
    refine ComputableInPolyTime.allWithInput (encA := encList encToken) (by polytime) ?_
    let encIn2 := encPair (encPair encIn (encList encToken)) (encList encToken)
    have hc3 : ComputableInPolyTime
        (fun _ : (T × List ConceptToken) × List ConceptToken => ((3, 0, 0) : ConceptToken))
        encIn2 encToken := ComputableInPolyTime.const (3, 0, 0)
    have hconj : ComputableInPolyTime
        (fun q : (T × List ConceptToken) × List ConceptToken => (3, 0, 0) :: (q.1.2 ++ q.2))
        encIn2 (encList encToken) := by polytime
    have h1 : ComputableInPolyTime
        (fun q : (T × List ConceptToken) × List ConceptToken =>
          q.1.1.2.testBit (q.1.1.1.2.2.idxOf ((3, 0, 0) :: (q.1.2 ++ q.2)))) encIn2 encBool :=
      computableInPolyTime_testBit_idxOf (by polytime) (by polytime) hconj
    have h2 : ComputableInPolyTime
        (fun q : (T × List ConceptToken) × List ConceptToken =>
          q.1.1.2.testBit (q.1.1.1.2.2.idxOf q.1.2)) encIn2 encBool :=
      computableInPolyTime_testBit_idxOf (by polytime) (by polytime) (by polytime)
    have h3 : ComputableInPolyTime
        (fun q : (T × List ConceptToken) × List ConceptToken =>
          q.1.1.2.testBit (q.1.1.1.2.2.idxOf q.2)) encIn2 encBool :=
      computableInPolyTime_testBit_idxOf (by polytime) (by polytime) (by polytime)
    polytime
  have hciOk : ComputableInPolyTime
      (fun p : T => p.1.1.1.1.all fun ci =>
        !(p.2.testBit (p.1.2.2.idxOf ci.1)) || p.2.testBit (p.1.2.2.idxOf ci.2))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput
      (encA := encPair (encList encToken) (encList encToken)) (by polytime) ?_
    let encCI := encPair encIn (encPair (encList encToken) (encList encToken))
    have h1 : ComputableInPolyTime
        (fun q : T × (List ConceptToken × List ConceptToken) =>
          q.1.2.testBit (q.1.1.2.2.idxOf q.2.1)) encCI encBool :=
      computableInPolyTime_testBit_idxOf (by polytime) (by polytime) (by polytime)
    have h2 : ComputableInPolyTime
        (fun q : T × (List ConceptToken × List ConceptToken) =>
          q.1.2.testBit (q.1.1.2.2.idxOf q.2.2)) encCI encBool :=
      computableInPolyTime_testBit_idxOf (by polytime) (by polytime) (by polytime)
    polytime
  unfold isLocConsExec
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' htop hdotOk) handOk) hciOk

private theorem typeElimStepExec_iter_sublist (raw : RawALCH) (pad k : ℕ) :
    ((typeElimStepExec (subListALCH raw) raw.1.2 (allRolesALCH raw))^[k]
      ((List.range (cappedTwoPow (subListALCH raw).length pad)).filter
        (isLocConsExec raw (rawSubListALCH raw) (subListALCH raw)))).Sublist
      (List.range (cappedTwoPow (subListALCH raw).length pad)) := by
  induction k with
  | zero => exact List.filter_sublist
  | succ k ih => rw [Function.iterate_succ_apply']; exact List.filter_sublist.trans ih

theorem alchTypeElimExec_sublist_range (raw : RawALCH) (pad : ℕ) :
    (alchTypeElimExec raw pad).Sublist (List.range (cappedTwoPow (subListALCH raw).length pad)) :=
  typeElimStepExec_iter_sublist raw pad _

theorem length_alchTypeElimExec_le (raw : RawALCH) (pad : ℕ) :
    (alchTypeElimExec raw pad).length ≤ cappedTwoPow (subListALCH raw).length pad := by
  simpa using (alchTypeElimExec_sublist_range raw pad).length_le

theorem computableInPolyTime_alchTypeElimExec :
    ComputableInPolyTime (fun p : RawALCH × ℕ => alchTypeElimExec p.1 p.2)
      (encPair encRawALCH encUnary) (encList encUnary) := by
  have hraw := computableInPolyTime_rawSubListALCH
  have hsub := computableInPolyTime_subListALCH
  have hroles := computableInPolyTime_allRolesALCH
  have hcap := computableInPolyTime_cappedTwoPow
  have hloc := computableInPolyTime_isLocConsExec
  have hviab := computableInPolyTime_viableSuccExec
  have hhd : ComputableInPolyTime (fun w : List ConceptToken => w.headD (0, 0, 0))
      (encList encToken) encToken :=
    ComputableInPolyTime.headD (encA := encToken) (0, 0, 0)
  have hgetSub : ComputableInPolyTime
      (fun q : List (List ConceptToken) × ℕ => q.1.getD q.2 [])
      (encPair (encList (encList encToken)) encUnary) (encList encToken) :=
    ComputableInPolyTime.listGetD (encA := encList encToken) []
  have hstep : ComputableInPolyTime
      (fun q : (List (List ConceptToken) × List (ℕ × ℕ) × List ℕ) × List ℕ =>
        typeElimStepExec q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair
        (encPair (encList (encList encToken))
          (encPair (encList (encPair encNat encNat)) (encList encNat)))
        (encList encUnary))
      (encList encUnary) := by
    unfold typeElimStepExec
    let encQ := encPair
      (encPair (encList (encList encToken))
        (encPair (encList (encPair encNat encNat)) (encList encNat)))
      (encList encUnary)
    have hpred : ComputableInPolyTime
        (fun r : ((List (List ConceptToken) × List (ℕ × ℕ) × List ℕ) × List ℕ) × ℕ =>
          (List.range r.1.1.1.length).all fun i =>
            let w := r.1.1.1.getD i []
            let hd := w.headD (0, 0, 0)
            if hd.1 == 4 && hd.2.1 == 1 && r.2.testBit i then
              let cIdx := r.1.1.1.idxOf w.tail
              r.1.2.any fun t'Mask =>
                t'Mask.testBit cIdx && viableSuccExec r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.2 hd.2.2 t'Mask
            else true)
        (encPair encQ encUnary) encBool := by
      refine ComputableInPolyTime.allWithInput (encA := encUnary) (by polytime) ?_
      let S := (((List (List ConceptToken) × List (ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × ℕ
      let encS : S ↪ List Bool := encPair (encPair encQ encUnary) encUnary
      have hwArg : ComputableInPolyTime (fun s : S => (s.1.1.1.1, s.2)) encS
          (encPair (encList (encList encToken)) encUnary) := by polytime
      have hw : ComputableInPolyTime (fun s : S => s.1.1.1.1.getD s.2 []) encS
          (encList encToken) := hgetSub.comp hwArg
      have hhdw : ComputableInPolyTime (fun s : S => (s.1.1.1.1.getD s.2 []).headD (0, 0, 0))
          encS encToken := hhd.comp hw
      have hbitI : ComputableInPolyTime (fun s : S => s.1.2.testBit s.2) encS encBool :=
        computableInPolyTime_testBit_unary_apply (by polytime) (by polytime)
      have hany : ComputableInPolyTime
          (fun s : S => s.1.1.2.any fun t'Mask =>
            t'Mask.testBit (s.1.1.1.1.idxOf (s.1.1.1.1.getD s.2 []).tail) &&
              viableSuccExec s.1.1.1.1 s.1.1.1.2.1 s.1.1.1.2.2 s.1.2
                ((s.1.1.1.1.getD s.2 []).headD (0, 0, 0)).2.2 t'Mask)
          encS encBool := by
        refine ComputableInPolyTime.anyWithInput (encA := encUnary) (by polytime) ?_
        have ht'c : ComputableInPolyTime
            (fun u : S × ℕ => u.2.testBit (u.1.1.1.1.1.idxOf (u.1.1.1.1.1.getD u.1.2 []).tail))
            (encPair encS encUnary) encBool :=
          computableInPolyTime_testBit_idxOf (by polytime) (by polytime) (by polytime)
        polytime
      have hcond : ComputableInPolyTime
          (fun s : S => let hd := (s.1.1.1.1.getD s.2 []).headD (0, 0, 0)
            hd.1 == 4 && hd.2.1 == 1 && s.1.2.testBit s.2) encS encBool :=
        ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.beq (encB := encNat) (by polytime) (ComputableInPolyTime.const 4))
            (ComputableInPolyTime.beq (encB := encNat) (by polytime)
              (ComputableInPolyTime.const 1))) hbitI
      exact ComputableInPolyTime.ite' hcond hany (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.filterWith
      (encP := encQ) (encA := encUnary)
      (par := fun q => q) (list := fun q => q.2)
      hpred ComputableInPolyTime.id' (by polytime)
  have hinit : ComputableInPolyTime
      (fun p : RawALCH × ℕ =>
        let rawSub := rawSubListALCH p.1
        let sub := subListALCH p.1
        let nSub := cappedTwoPow sub.length p.2
        (List.range nSub).filter (isLocConsExec p.1 rawSub sub))
      (encPair encRawALCH encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWith
      (par := fun p : RawALCH × ℕ => (p.1, rawSubListALCH p.1, subListALCH p.1))
      (list := fun p : RawALCH × ℕ => List.range (cappedTwoPow (subListALCH p.1).length p.2))
      hloc (by polytime) (by polytime)
  unfold alchTypeElimExec
  refine ComputableInPolyTime.iterateWith
    (encPar := encPair (encList (encList encToken))
      (encPair (encList (encPair encNat encNat)) (encList encNat)))
    (encState := encList encUnary)
    (par := fun p : RawALCH × ℕ => (subListALCH p.1, p.1.1.2, allRolesALCH p.1))
    (count := fun p : RawALCH × ℕ =>
      ((List.range (cappedTwoPow (subListALCH p.1).length p.2)).filter
        (isLocConsExec p.1 (rawSubListALCH p.1) (subListALCH p.1))).length)
    (init := fun p : RawALCH × ℕ =>
      (List.range (cappedTwoPow (subListALCH p.1).length p.2)).filter
        (isLocConsExec p.1 (rawSubListALCH p.1) (subListALCH p.1)))
    (step := fun par active => typeElimStepExec par.1 par.2.1 par.2.2 active)
    (by polytime) (by polytime) hinit hstep
    (bound := fun p => 4 * ((encPair encRawALCH encUnary p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 4 2 fun _ => le_rfl) (fun p i _ => ?_)
  have hlen_sub : ∀ {xs ys : List ℕ}, xs.Sublist ys →
      (encList encUnary xs).length ≤ (encList encUnary ys).length := by
    intro xs ys h
    rw [length_encList, length_encList]
    induction h with
    | slnil => simp
    | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
    | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  have hrange : ∀ n, (encList encUnary (List.range n)).length ≤ n * (2 * n + 1) := by
    intro n
    rw [length_encList]
    have h1 : ∀ a ∈ List.range n, 2 * (encUnary a).length + 1 ≤ 2 * n + 1 := by
      intro a ha
      simp only [List.mem_range, encUnary_apply, List.length_replicate] at ha ⊢
      omega
    have hsum : ((List.range n).map fun a => 2 * (encUnary a).length + 1).sum ≤
        (List.range n).length * (2 * n + 1) := by
      have : ∀ (l : List ℕ), (∀ a ∈ l, 2 * (encUnary a).length + 1 ≤ 2 * n + 1) →
          (l.map fun a => 2 * (encUnary a).length + 1).sum ≤ l.length * (2 * n + 1) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ihx =>
          intro hall
          have hx := hall x (by simp)
          have hxs := ihx fun y hy => hall y (by simp [hy])
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          nlinarith
      exact this (List.range n) h1
    simpa using hsum
  have hcap_le : cappedTwoPow (subListALCH p.1).length p.2 ≤ p.2 := cappedTwoPow_le _ _
  have hp2_le : p.2 ≤ (encPair encRawALCH encUnary p).length := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  calc (encList encUnary _).length
      ≤ (encList encUnary (List.range (cappedTwoPow (subListALCH p.1).length p.2))).length :=
        hlen_sub (typeElimStepExec_iter_sublist p.1 p.2 i)
    _ ≤ cappedTwoPow (subListALCH p.1).length p.2 *
          (2 * cappedTwoPow (subListALCH p.1).length p.2 + 1) := hrange _
    _ ≤ p.2 * (2 * p.2 + 1) := Nat.mul_le_mul hcap_le (by omega)
    _ ≤ 4 * ((encPair encRawALCH encUnary p).length + 1) ^ 2 := by nlinarith

end Papers.arxiv_2507_15689
