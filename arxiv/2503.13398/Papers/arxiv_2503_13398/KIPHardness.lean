module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.Basic
public import Papers.arxiv_2503_13398.KIPGraph
public import Papers.arxiv_2503_13398.KIPBackward
public import Papers.arxiv_2503_13398.CubicVertexCover
public import PaperLib.Computability.Complexity.SetCover
public import PaperLib.Computability.Complexity.IndependentSet

/-!
# $\mathrm{NP}$-Hardness of $k$-IP for Every Fixed $k \ge 3$

Formalizes Theorem `thm:kip` and the Section 3 Claim of De Carufel, Maheshwari, Odak, Roy, Smid,
and Vicuna (`arXiv:2503.13398v1`, Section 3, lines 432–504, and `figs/gadget2.pdf`):

1. **Score threshold equivalence (`kipReduction_score_iff`)**: in `kipReductionGraph k I` (`k ≥ 3`),
   an edge-disjoint `k`-path collection achieves score at least `log₂ (kipReductionTarget k I)`
   iff it contains at least `2n + m - τ` paths.
2. **$(3,2)$-Set-Cover to $k$-IP equivalence (`kipReduction_mem_kipLanguage_iff`)**: for every
   fixed `k ≥ 3` and every valid $(3,2)$-Set-Cover instance `I`, `kipReduction k I ∈ kipLanguage k`
   iff `I ∈ setCoverLanguage`.
3. **Cubic Vertex Cover to $k$-IP equivalence (`cubicVertexCoverToKIP_mem_iff`)** and concrete
   non-vacuity witnesses on $K_4$ (`exists_mem_and_not_mem_kipLanguage`).

## Main declarations

- `Papers.arxiv_2503_13398.kipReduction_score_iff`,
  `Papers.arxiv_2503_13398.kipReduction_of_mem_setCoverLanguage`,
  `Papers.arxiv_2503_13398.mem_setCoverLanguage_of_kipReduction`,
  `Papers.arxiv_2503_13398.kipReduction_mem_kipLanguage_iff`,
  `Papers.arxiv_2503_13398.kipReduction_mem_kipLanguage_iff_mem_threeTwoSetCoverLanguage`
- `Papers.arxiv_2503_13398.cubicVertexCoverToKIP_mem_iff`,
  `Papers.arxiv_2503_13398.exists_mem_and_not_mem_kipLanguage`

## Source correspondence

- `main.tex` (Section 3, lines 432–504) and
  `figs/gadget2.pdf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

/-! ### Section 3.4: Score Threshold Equivalence -/

/-- In `kipReductionGraph k I` (`k ≥ 3`), an edge-disjoint collection `paths` of `k`-paths achieves
score at least `log₂ (kipReductionTarget k I)` if and only if `paths.length ≥ 2n + m - τ`. -/
theorem kipReduction_score_iff {k : ℕ} (hk : 3 ≤ k) (I : SetCoverDecisionInstance)
    {paths : List (List (Fin (kipReductionGraph k I).numVerts))}
    (hpaths : IsEdgeDisjointKPaths (kipReductionGraph k I) k paths) :
    Real.logb 2 (kipReductionTarget k I : ℝ) ≤
        collectionScore (kipReductionGraph k I) paths ↔
      2 * I.1.numElems + I.1.numSets - I.2 ≤ paths.length := by
  have hfact_ge : 24 ≤ Nat.factorial (k + 1) := by
    have h4 : 4 ≤ k + 1 := by omega
    exact Nat.factorial_le h4
  have hfact_gt1 : (1 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by
    exact_mod_cast (by omega : 1 < Nat.factorial (k + 1))
  have hlog_pos : 0 < Real.logb 2 ((Nat.factorial (k + 1) : ℕ) : ℝ) :=
    Real.logb_pos (by norm_num) hfact_gt1
  have hscore_eq : collectionScore (kipReductionGraph k I) paths =
      (paths.length : ℝ) * Real.logb 2 ((Nat.factorial (k + 1) : ℕ) : ℝ) := by
    induction paths with
    | nil =>
      rw [collectionScore_nil, List.length_nil, Nat.cast_zero, zero_mul]
    | cons P rest ih =>
      rw [isEdgeDisjointKPaths_iff] at hpaths
      have hPlen : P.length = k + 1 := (hpaths.1 P (List.mem_cons_self ..)).2
      have harcs_len : (Digraph.listArcs P).length = k :=
        length_listArcs_of_length_eq (by omega) hPlen
      rw [collectionScore_cons, pathScore_unit_eq_logb_factorial _ _ (fun _ _ ↦ rfl), harcs_len,
        ih (isEdgeDisjointKPaths_iff.mpr ⟨fun Q hQ ↦ hpaths.1 Q (List.mem_cons_of_mem _ hQ),
          (List.nodup_append.mp (List.flatMap_cons ▸ hpaths.2)).2.1⟩)]
      simp only [List.length_cons, Nat.cast_succ]
      ring
  have htarget_eq : Real.logb 2 (kipReductionTarget k I : ℝ) =
      ((2 * I.1.numElems + I.1.numSets - I.2 : ℕ) : ℝ) *
        Real.logb 2 ((Nat.factorial (k + 1) : ℕ) : ℝ) := by
    rw [kipReductionTarget, Nat.cast_pow, Real.logb_pow]
  rw [hscore_eq, htarget_eq, mul_le_mul_iff_left₀ hlog_pos, Nat.cast_le]

/-! ### Section 3.5: Forward Direction (`(3,2)-Set-Cover → k-IP`) -/

private lemma mem_listArcs_finRange_map {V : Type*} (n : ℕ) (f : Fin n → V) (e : V × V)
    (he : e ∈ Digraph.listArcs ((List.finRange n).map f)) :
    ∃ (a : ℕ) (ha : a + 1 < n), e = (f ⟨a, by omega⟩, f ⟨a + 1, ha⟩) := by
  induction n generalizing e with
  | zero => simp at he
  | succ n ih =>
    rcases n with _ | n'
    · cases hl : (List.finRange 1).map f with
      | nil => simp [hl] at he
      | cons x tl => cases tl with
        | nil => simp [hl] at he
        | cons y tl' => have hlen := congrArg List.length hl; simp at hlen
    · have hdecomp : (List.finRange (n' + 2)).map f =
          f ⟨0, by omega⟩ :: f ⟨1, by omega⟩ ::
            ((List.finRange n').map fun t ↦ f ⟨t.1 + 2, by omega⟩) := by
        apply List.ext_getElem (by simp)
        intro i hi _; rcases i with _ | _ | i' <;> simp
      rw [hdecomp, Digraph.listArcs_cons_cons, List.mem_cons] at he
      rcases he with rfl | hrest
      · exact ⟨0, by omega, rfl⟩
      · have hdecomp2 : f ⟨1, by omega⟩ ::
            ((List.finRange n').map fun t ↦ f ⟨t.1 + 2, by omega⟩) =
            (List.finRange (n' + 1)).map fun t ↦ f ⟨t.1 + 1, by omega⟩ := by
          apply List.ext_getElem (by simp)
          intro i hi _; rcases i with _ | i' <;> simp
        rw [hdecomp2] at hrest
        obtain ⟨a, ha, rfl⟩ := ih (fun t ↦ f ⟨t.1 + 1, by omega⟩) e hrest
        exact ⟨a + 1, by omega, rfl⟩

private lemma mem_listArcs_append_iff {V : Type*} {L₁ L₂ : List V} (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ [])
    {e : V × V} :
    e ∈ Digraph.listArcs (L₁ ++ L₂) ↔
      e ∈ Digraph.listArcs L₁ ∨ e = (L₁.getLast hne₁, L₂.head hne₂) ∨ e ∈ Digraph.listArcs L₂ := by
  induction L₁ with
  | nil => exact absurd rfl hne₁
  | cons u tl ih =>
    cases tl with
    | nil =>
      cases L₂ with
      | nil => exact absurd rfl hne₂
      | cons v rest => simp
    | cons w rest =>
      have hih := ih (List.cons_ne_nil w rest)
      rw [List.cons_append] at hih
      rw [List.cons_append, List.cons_append, Digraph.listArcs_cons_cons, List.mem_cons,
        Digraph.listArcs_cons_cons, List.mem_cons, List.getLast_cons_cons, hih]
      tauto

private lemma kipSetGadgetPath_arc_mem {k : ℕ} (I : SetCoverDecisionInstance)
    (j : Fin I.1.numSets) {e : Fin (kipNumVerts k I) × Fin (kipNumVerts k I)}
    (he : e ∈ Digraph.listArcs (kipSetGadgetPath k I j)) :
    match (kipVertexEquiv k I).symm e.1 with
    | .setTail j' _ => j' = j
    | .setNode j' _ => j' = j
    | _ => False := by
  by_cases hd0 : k - 3 = 0
  · have hfr : List.finRange (k - 3) = [] := by rw [hd0]; rfl
    rw [kipSetGadgetPath_def, hfr] at he
    simp only [List.map_nil, List.nil_append] at he
    obtain ⟨a, _, rfl⟩ := mem_listArcs_finRange_map 4 _ e he
    simp
  · have hne₁ : ((List.finRange (k - 3)).map
        fun t ↦ kipVertexEquiv k I (.setTail j t)) ≠ [] := by
      simp [List.finRange_eq_nil_iff, hd0]
    have hne₂ : ((List.finRange 4).map fun s ↦ kipVertexEquiv k I (.setNode j s)) ≠ [] := by simp
    rw [kipSetGadgetPath_def, mem_listArcs_append_iff hne₁ hne₂] at he
    rcases he with h1 | rfl | h2
    · obtain ⟨a, _, rfl⟩ := mem_listArcs_finRange_map (k - 3) _ e h1
      simp
    · obtain ⟨t, _, ht⟩ := List.mem_map.mp (List.getLast_mem hne₁)
      rw [← ht, Equiv.symm_apply_apply]
    · obtain ⟨a, _, rfl⟩ := mem_listArcs_finRange_map 4 _ e h2
      simp

private lemma kipElemBranch1Path_arc_mem {k : ℕ} (I : SetCoverDecisionInstance)
    (i : Fin I.1.numElems) (j : Fin I.1.numSets)
    {e : Fin (kipNumVerts k I) × Fin (kipNumVerts k I)}
    (he : e ∈ Digraph.listArcs (kipElemBranch1Path k I i j)) :
    (∃ t, (kipVertexEquiv k I).symm e.1 = .elemTail1 i t) ∨
      (kipVertexEquiv k I).symm e.1 = .elemNode i 0 ∨
      (kipVertexEquiv k I).symm e.1 = .elemNode i 2 ∨
      e = (kipVertexEquiv k I (.elemNode i 3),
        kipVertexEquiv k I (.setNode j (elemSlot I.1 j i).castSucc)) := by
  have htail_mem : ∀ e' ∈ Digraph.listArcs
      ((List.finRange (k - 3)).map fun t ↦ kipVertexEquiv k I (.elemTail1 i t)),
      ∃ t, (kipVertexEquiv k I).symm e'.1 = .elemTail1 i t := by
    intro e' he'
    obtain ⟨a, ha, rfl⟩ := mem_listArcs_finRange_map (k - 3) _ e' he'
    exact ⟨⟨a, by omega⟩, by simp⟩
  by_cases hd0 : k - 3 = 0
  · have hfr : List.finRange (k - 3) = [] := by rw [hd0]; rfl
    rw [kipElemBranch1Path_def, hfr] at he
    simp only [List.map_nil, List.nil_append, Digraph.listArcs_cons_cons,
      Digraph.listArcs_singleton, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · right; left; simp
    · right; right; left; simp
    · right; right; right; rfl
  · have hne₁ : ((List.finRange (k - 3)).map
        fun t ↦ kipVertexEquiv k I (.elemTail1 i t)) ≠ [] := by
      simp [List.finRange_eq_nil_iff, hd0]
    rw [kipElemBranch1Path_def, mem_listArcs_append_iff hne₁ (by simp)] at he
    rcases he with h1 | rfl | h2
    · left; exact htail_mem e h1
    · obtain ⟨t, _, ht⟩ := List.mem_map.mp (List.getLast_mem hne₁)
      left; exact ⟨t, by rw [← ht, Equiv.symm_apply_apply]⟩
    · simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · right; left; simp
      · right; right; left; simp
      · right; right; right; rfl

private lemma kipElemBranch2Path_arc_mem {k : ℕ} (I : SetCoverDecisionInstance)
    (i : Fin I.1.numElems) (j : Fin I.1.numSets)
    {e : Fin (kipNumVerts k I) × Fin (kipNumVerts k I)}
    (he : e ∈ Digraph.listArcs (kipElemBranch2Path k I i j)) :
    (∃ t, (kipVertexEquiv k I).symm e.1 = .elemTail2 i t) ∨
      (kipVertexEquiv k I).symm e.1 = .elemNode i 1 ∨
      e = (kipVertexEquiv k I (.elemNode i 3),
        kipVertexEquiv k I (.setNode j (elemSlot I.1 j i).castSucc)) ∨
      e = (kipVertexEquiv k I (.setNode j (elemSlot I.1 j i).castSucc),
        kipVertexEquiv k I (.setNode j ⟨(elemSlot I.1 j i).1 + 1, by omega⟩)) := by
  have htail_mem : ∀ e' ∈ Digraph.listArcs
      ((List.finRange (k - 3)).map fun t ↦ kipVertexEquiv k I (.elemTail2 i t)),
      ∃ t, (kipVertexEquiv k I).symm e'.1 = .elemTail2 i t := by
    intro e' he'
    obtain ⟨a, ha, rfl⟩ := mem_listArcs_finRange_map (k - 3) _ e' he'
    exact ⟨⟨a, by omega⟩, by simp⟩
  by_cases hd0 : k - 3 = 0
  · have hfr : List.finRange (k - 3) = [] := by rw [hd0]; rfl
    rw [kipElemBranch2Path_def, hfr] at he
    simp only [List.map_nil, List.nil_append, Digraph.listArcs_cons_cons,
      Digraph.listArcs_singleton, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · right; left; simp
    · right; right; left; rfl
    · right; right; right; rfl
  · have hne₁ : ((List.finRange (k - 3)).map
        fun t ↦ kipVertexEquiv k I (.elemTail2 i t)) ≠ [] := by
      simp [List.finRange_eq_nil_iff, hd0]
    rw [kipElemBranch2Path_def, mem_listArcs_append_iff hne₁ (by simp)] at he
    rcases he with h1 | rfl | h2
    · left; exact htail_mem e h1
    · obtain ⟨t, _, ht⟩ := List.mem_map.mp (List.getLast_mem hne₁)
      left; exact ⟨t, by rw [← ht, Equiv.symm_apply_apply]⟩
    · simp only [Digraph.listArcs_cons_cons, Digraph.listArcs_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · right; left; simp
      · right; right; left; rfl
      · right; right; right; rfl

/-- Forward direction of the Section 3 Claim: if `I ∈ setCoverLanguage` (assuming
`IsThreeTwoSetCover`), then `kipReduction k I ∈ kipLanguage k` for every `k ≥ 3`. -/
theorem kipReduction_of_mem_setCoverLanguage {k : ℕ} (hk : 3 ≤ k)
    {I : SetCoverDecisionInstance} (hI : IsThreeTwoSetCover I) (hcov : I ∈ setCoverLanguage) :
    kipReduction k I ∈ kipLanguage k := by
  obtain ⟨_, hτm, hset3, helem2⟩ := hI
  obtain ⟨C, hC_cov, hC_card⟩ := mem_setCoverLanguage_iff.mp hcov
  let s0 : Fin I.1.numElems → Fin I.1.numSets := fun i ↦
    (coveringSetsList I.1 i)[0]'(by rw [coveringSetsList_length_eq_two (helem2 i)]; omega)
  let s1 : Fin I.1.numElems → Fin I.1.numSets := fun i ↦
    (coveringSetsList I.1 i)[1]'(by rw [coveringSetsList_length_eq_two (helem2 i)]; omega)
  let covSet : Fin I.1.numElems → Fin I.1.numSets := fun i ↦ if s0 i ∈ C then s0 i else s1 i
  let othSet : Fin I.1.numElems → Fin I.1.numSets := fun i ↦ if s0 i ∈ C then s1 i else s0 i
  have hcov_mem : ∀ i, covSet i ∈ C := by
    intro i; dsimp only [covSet]
    split_ifs with h1
    · exact h1
    · obtain ⟨j, hjC, hij⟩ := hC_cov i
      have hlen := coveringSetsList_length_eq_two (helem2 i)
      dsimp only [s0, s1] at h1 ⊢
      rcases (mem_sets_iff_eq_firstSet_or_secondSet (helem2 i) j).mp hij with hj0 | hj1
      · rw [firstSet_def, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hj0
        rw [← hj0] at h1; exact (h1 hjC).elim
      · rw [secondSet_def, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hj1
        rw [← hj1]; exact hjC
  have hcov_inc : ∀ i, i ∈ I.1.sets (covSet i) := fun i ↦ by
    dsimp only [covSet]; split_ifs
    · exact mem_sets_firstSet (helem2 i)
    · exact mem_sets_secondSet (helem2 i)
  have hoth_inc : ∀ i, i ∈ I.1.sets (othSet i) := fun i ↦ by
    dsimp only [othSet]; split_ifs
    · exact mem_sets_secondSet (helem2 i)
    · exact mem_sets_firstSet (helem2 i)
  have hcov_ne_oth : ∀ i, covSet i ≠ othSet i := fun i ↦ by
    have hlt := firstSet_lt_secondSet (helem2 i)
    dsimp only [covSet, othSet]; split_ifs
    · exact ne_of_lt hlt
    · exact ne_of_gt hlt
  let uncov : List (Fin I.1.numSets) :=
    (List.finRange I.1.numSets).filter fun j ↦ decide (j ∉ C)
  let setPaths := uncov.map (kipSetGadgetPath k I)
  let elemPaths1 := (List.finRange I.1.numElems).map fun i ↦ kipElemBranch1Path k I i (othSet i)
  let elemPaths2 := (List.finRange I.1.numElems).map fun i ↦ kipElemBranch2Path k I i (covSet i)
  let paths : List (List (Fin (kipReductionGraph k I).numVerts)) :=
    setPaths ++ elemPaths1 ++ elemPaths2
  have hkpaths : IsEdgeDisjointKPaths (kipReductionGraph k I) k paths := by
    rw [isEdgeDisjointKPaths_iff]
    simp only [kipReductionGraph_numVerts, kipReductionGraph_digraph]
    change (∀ P ∈ setPaths ++ elemPaths1 ++ elemPaths2,
        (kipReductionDigraph k I).IsDirectedPath P ∧ P.length = k + 1) ∧
      ((setPaths ++ elemPaths1 ++ elemPaths2).flatMap Digraph.listArcs).Nodup
    refine ⟨?_, ?_⟩
    · intro P hP
      dsimp only [setPaths, elemPaths1, elemPaths2] at hP
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hP
      rcases hP with (⟨j, _, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact ⟨kipSetGadgetPath_isDirectedPath hk I j, kipSetGadgetPath_length hk I j⟩
      · refine ⟨kipElemBranch1Path_isDirectedPath hk I i (othSet i) ?_,
          kipElemBranch1Path_length hk I i (othSet i)⟩
        exact (mem_sets_iff_eq_firstSet_or_secondSet (helem2 i) (othSet i)).mp (hoth_inc i)
      · refine ⟨kipElemBranch2Path_isDirectedPath hk I i (covSet i) ?_,
          kipElemBranch2Path_length hk I i (covSet i)⟩
        exact (mem_sets_iff_eq_firstSet_or_secondSet (helem2 i) (covSet i)).mp (hcov_inc i)
    · rw [List.nodup_flatMap]
      refine ⟨fun P hP ↦ ?_, ?_⟩
      · dsimp only [paths, setPaths, elemPaths1, elemPaths2] at hP
        simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hP
        rcases hP with (⟨j, _, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
        · exact Digraph.nodup_listArcs_of_nodup (kipSetGadgetPath_isDirectedPath hk I j).nodup
        · refine Digraph.nodup_listArcs_of_nodup
            (kipElemBranch1Path_isDirectedPath hk I i (othSet i) ?_).nodup
          exact (mem_sets_iff_eq_firstSet_or_secondSet (helem2 i) (othSet i)).mp (hoth_inc i)
        · refine Digraph.nodup_listArcs_of_nodup
            (kipElemBranch2Path_isDirectedPath hk I i (covSet i) ?_).nodup
          exact (mem_sets_iff_eq_firstSet_or_secondSet (helem2 i) (covSet i)).mp (hcov_inc i)
      · have hpw_set : setPaths.Pairwise
            (fun P₁ P₂ ↦ List.Disjoint (Digraph.listArcs P₁) (Digraph.listArcs P₂)) := by
          refine List.Pairwise.map _ (fun j₁ j₂ hne e he₁ he₂ ↦ ?_)
            ((List.nodup_finRange _).filter _)
          have h1 := kipSetGadgetPath_arc_mem I j₁ he₁
          have h2 := kipSetGadgetPath_arc_mem I j₂ he₂
          cases hu : (kipVertexEquiv k I).symm e.1 <;> simp only [hu] at h1 h2
          all_goals exact hne (h1.symm.trans h2)
        have hpw_e1 : elemPaths1.Pairwise
            (fun P₁ P₂ ↦ List.Disjoint (Digraph.listArcs P₁) (Digraph.listArcs P₂)) := by
          refine List.Pairwise.map _ (fun i₁ i₂ hne e he₁ he₂ ↦ ?_) (List.nodup_finRange _)
          rcases kipElemBranch1Path_arc_mem I i₁ (othSet i₁) he₁ with
            ⟨t, h1⟩ | h1 | h1 | heq₁ <;>
            rcases kipElemBranch1Path_arc_mem I i₂ (othSet i₂) he₂ with
              ⟨t', h2⟩ | h2 | h2 | heq₂ <;>
            simp_all
        have hpw_e2 : elemPaths2.Pairwise
            (fun P₁ P₂ ↦ List.Disjoint (Digraph.listArcs P₁) (Digraph.listArcs P₂)) := by
          refine List.Pairwise.map _ (fun i₁ i₂ hne e he₁ he₂ ↦ ?_) (List.nodup_finRange _)
          rcases kipElemBranch2Path_arc_mem I i₁ (covSet i₁) he₁ with
            ⟨t, h1⟩ | h1 | heq₁ | heq₁' <;>
            rcases kipElemBranch2Path_arc_mem I i₂ (covSet i₂) he₂ with
              ⟨t', h2⟩ | h2 | heq₂ | heq₂'
          all_goals try (simp_all; done)
          rw [heq₁'] at heq₂'
          have hinv := congrArg (kipVertexEquiv k I).symm (Prod.mk.inj heq₂').1
          simp only [Equiv.symm_apply_apply, KIPVertex.setNode.injEq, Fin.castSucc_inj] at hinv
          rcases hinv with ⟨hj, hslot⟩; rw [← hj] at hslot
          exact hne (elemSlot_injOn (hset3 _) (hcov_inc i₁) (hj ▸ hcov_inc i₂) hslot)
        have hdisj_set_e1 : ∀ P₁ ∈ setPaths, ∀ P₂ ∈ elemPaths1,
            List.Disjoint (Digraph.listArcs P₁) (Digraph.listArcs P₂) := by
          intro P₁ hP₁ P₂ hP₂ e he₁ he₂
          simp only [setPaths, List.mem_map] at hP₁
          simp only [elemPaths1, List.mem_map, List.mem_finRange, true_and] at hP₂
          obtain ⟨j, _, rfl⟩ := hP₁; obtain ⟨i, rfl⟩ := hP₂
          have h1 := kipSetGadgetPath_arc_mem I j he₁
          rcases kipElemBranch1Path_arc_mem I i (othSet i) he₂ with
            ⟨t, h2⟩ | h2 | h2 | heq₂ <;> simp_all
        have hdisj_set_e2 : ∀ P₁ ∈ setPaths, ∀ P₂ ∈ elemPaths2,
            List.Disjoint (Digraph.listArcs P₁) (Digraph.listArcs P₂) := by
          intro P₁ hP₁ P₂ hP₂ e he₁ he₂
          simp only [setPaths, uncov, List.mem_map, List.mem_filter, List.mem_finRange,
            decide_eq_true_eq, true_and] at hP₁
          simp only [elemPaths2, List.mem_map, List.mem_finRange, true_and] at hP₂
          obtain ⟨j, hj_notC, rfl⟩ := hP₁; obtain ⟨i, rfl⟩ := hP₂
          have h1 := kipSetGadgetPath_arc_mem I j he₁
          rcases kipElemBranch2Path_arc_mem I i (covSet i) he₂ with ⟨t, h2⟩ | h2 | heq₂ | heq₂'
          · simp only [h2] at h1
          · simp only [h2] at h1
          · rw [heq₂] at h1; simp only [Equiv.symm_apply_apply] at h1
          · rw [heq₂'] at h1; simp only [Equiv.symm_apply_apply] at h1
            exact hj_notC (by rw [← h1]; exact hcov_mem i)
        have hdisj_e1_e2 : ∀ P₁ ∈ elemPaths1, ∀ P₂ ∈ elemPaths2,
            List.Disjoint (Digraph.listArcs P₁) (Digraph.listArcs P₂) := by
          intro P₁ hP₁ P₂ hP₂ e he₁ he₂
          simp only [elemPaths1, List.mem_map, List.mem_finRange, true_and] at hP₁
          simp only [elemPaths2, List.mem_map, List.mem_finRange, true_and] at hP₂
          obtain ⟨i₁, rfl⟩ := hP₁; obtain ⟨i₂, rfl⟩ := hP₂
          rcases kipElemBranch1Path_arc_mem I i₁ (othSet i₁) he₁ with
            ⟨t, h1⟩ | h1 | h1 | heq₁ <;>
            rcases kipElemBranch2Path_arc_mem I i₂ (covSet i₂) he₂ with
              ⟨t', h2⟩ | h2 | heq₂ | heq₂'
          all_goals try (simp_all; done)
          rw [heq₁] at heq₂
          have hinv1 := congrArg (kipVertexEquiv k I).symm (Prod.mk.inj heq₂).1
          have hinv2 := congrArg (kipVertexEquiv k I).symm (Prod.mk.inj heq₂).2
          simp only [Equiv.symm_apply_apply, KIPVertex.elemNode.injEq, KIPVertex.setNode.injEq,
            and_true] at hinv1 hinv2
          subst hinv1; exact hcov_ne_oth i₁ hinv2.1.symm
        rw [List.pairwise_append, List.pairwise_append]
        exact ⟨⟨hpw_set, hpw_e1, hdisj_set_e1⟩, hpw_e2, fun P₁ hP₁ P₂ hP₂ ↦
          (List.mem_append.mp hP₁).elim (fun h1 ↦ hdisj_set_e2 P₁ h1 P₂ hP₂)
            (fun h2 ↦ hdisj_e1_e2 P₁ h2 P₂ hP₂)⟩
  have huncov_len : I.1.numSets - I.2 ≤ uncov.length := by
    have htoFinset : uncov.toFinset = Finset.univ \ C := by ext j; simp [uncov]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), htoFinset,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hlen : 2 * I.1.numElems + I.1.numSets - I.2 ≤ paths.length := by
    change 2 * I.1.numElems + I.1.numSets - I.2 ≤ (setPaths ++ elemPaths1 ++ elemPaths2).length
    simp only [setPaths, elemPaths1, elemPaths2, List.length_append, List.length_map,
      List.length_finRange]
    omega
  rw [mem_kipLanguage_iff]
  simp only [kipReduction_graph, kipReduction_target]
  exact ⟨kipReductionGraph_isDAG k I, Nat.pow_pos (Nat.factorial_pos (k + 1)), paths, hkpaths,
    (kipReduction_score_iff hk I hkpaths).mpr hlen⟩

/-! ### Section 3.6: Backward Direction (`k-IP → (3,2)-Set-Cover`) & Main Theorem -/

/-- Backward direction of the Section 3 Claim: if `kipReduction k I ∈ kipLanguage k` (under
`IsThreeTwoSetCover` and `k ≥ 3`), then `I ∈ setCoverLanguage`. -/
theorem mem_setCoverLanguage_of_kipReduction {k : ℕ} (hk : 3 ≤ k)
    {I : SetCoverDecisionInstance} (hI : IsThreeTwoSetCover I)
    (hkip : kipReduction k I ∈ kipLanguage k) :
    I ∈ setCoverLanguage := by
  obtain ⟨_, hτm, hset3, helem2⟩ := hI
  rw [mem_kipLanguage_iff] at hkip
  simp only [kipReduction_graph, kipReduction_target] at hkip
  obtain ⟨_, _, paths₀, hkpaths₀, hscore₀⟩ := hkip
  let paths : List (List (Fin (kipNumVerts k I))) := paths₀
  have hkpaths : IsEdgeDisjointKPaths (kipReductionGraph k I) k paths := hkpaths₀
  have hlen_ge : 2 * I.1.numElems + I.1.numSets - I.2 ≤ paths.length :=
    (kipReduction_score_iff hk I hkpaths).mp hscore₀
  have hnodup_paths : paths.Nodup := nodup_of_isEdgeDisjointKPaths (by omega) hkpaths
  rw [isEdgeDisjointKPaths_iff, List.nodup_flatMap] at hkpaths
  simp only [kipReductionGraph_numVerts, kipReductionGraph_digraph] at hkpaths
  obtain ⟨hvalid, _, hpw_disj⟩ := hkpaths
  have hdisj_ne : ∀ P₁ ∈ paths, ∀ P₂ ∈ paths, P₁ ≠ P₂ →
      List.Disjoint (Digraph.listArcs P₁) (Digraph.listArcs P₂) := by
    intro P₁ hP₁ P₂ hP₂ hne
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hP₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hP₂
    rcases lt_or_gt_of_ne (fun h : i₁ = i₂ ↦ hne (by subst h; rfl)) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw_disj i₁ i₂ hi₁ hi₂ hlt
    · exact (List.pairwise_iff_getElem.mp hpw_disj i₂ i₁ hi₂ hi₁ hgt).symm
  have hPlen : ∀ P ∈ paths, P.length = k + 1 := fun P hP ↦ (hvalid P hP).2
  let isSetPath : List (Fin (kipNumVerts k I)) → Bool := fun P ↦
    if hP : P.length = k + 1 then
      match (kipVertexEquiv k I).symm (P[0]'(by omega)) with
      | .setTail _ _ | .setNode _ _ => true
      | _ => false
    else false
  let isElemPath : List (Fin (kipNumVerts k I)) → Bool := fun P ↦
    if hP : P.length = k + 1 then
      match (kipVertexEquiv k I).symm (P[0]'(by omega)) with
      | .elemTail1 _ _ | .elemTail2 _ _ | .elemNode _ _ => true
      | _ => false
    else false
  let Pset := paths.toFinset.filter fun P ↦ isSetPath P = true
  let Pelem := paths.toFinset.filter fun P ↦ isElemPath P = true
  have hPset_mem : ∀ {P}, P ∈ Pset → P ∈ paths := fun hP ↦
    List.mem_toFinset.mp (Finset.mem_filter.mp hP).1
  have hPelem_mem : ∀ {P}, P ∈ Pelem → P ∈ paths := fun hP ↦
    List.mem_toFinset.mp (Finset.mem_filter.mp hP).1
  have hpart_card : paths.length = Pset.card + Pelem.card := by
    rw [← List.toFinset_card_of_nodup hnodup_paths]
    have hunion : paths.toFinset = Pset ∪ Pelem := by
      ext P
      dsimp only [Pset, Pelem, isSetPath, isElemPath]
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      refine ⟨fun hP ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have hlenP := hPlen P hP
      cases hu : (kipVertexEquiv k I).symm (P[0]'(by omega))
      all_goals simp [hP, hlenP, hu]
    have hdisj : Disjoint Pset Pelem := by
      rw [Finset.disjoint_left]
      intro P h1 h2
      dsimp only [Pset, Pelem, isSetPath, isElemPath] at h1 h2
      simp only [Finset.mem_filter, List.mem_toFinset] at h1 h2
      have hlenP := hPlen P h1.1
      cases hu : (kipVertexEquiv k I).symm (P[0]'(by omega))
      all_goals simp [hlenP, hu] at h1 h2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  let setIdxOf : List (Fin (kipNumVerts k I)) → Option (Fin I.1.numSets) := fun P ↦
    if hP : P.length = k + 1 then
      match (kipVertexEquiv k I).symm (P[0]'(by omega)) with
      | .setTail j _ | .setNode j _ => some j
      | _ => none
    else none
  have hsetIdx_some : ∀ P, ∀ hP : P ∈ Pset, ∃ j, setIdxOf P = some j ∧
      inSetGadget j ((kipVertexEquiv k I).symm
        (P[0]'(by have := hPlen P (hPset_mem hP); omega))) := by
    intro P hP
    have hPin : P ∈ paths := hPset_mem hP
    have hPcond := (Finset.mem_filter.mp hP).2
    dsimp only [isSetPath, setIdxOf] at hPcond ⊢
    simp only [hPlen P hPin, ↓reduceDIte] at hPcond ⊢
    generalize hu_def :
      (kipVertexEquiv k I).symm (P[0]'(by have := hPlen P hPin; omega)) = u at hPcond ⊢
    cases u <;> simp_all [inSetGadget_def]
  let setUsed : Finset (Fin I.1.numSets) := Pset.biUnion fun P ↦ (setIdxOf P).toFinset
  have hsetUsed_spec : ∀ j ∈ setUsed, ∃ P ∈ Pset, setIdxOf P = some j := by
    intro j hj; simp only [setUsed, Finset.mem_biUnion, Option.mem_toFinset] at hj; exact hj
  have hsetUsed_card : setUsed.card = Pset.card := by
    rcases Pset.eq_empty_or_nonempty with hPemp | ⟨P₀, hP₀⟩
    · simp [setUsed, hPemp]
    · obtain ⟨j₀, _, _⟩ := hsetIdx_some P₀ hP₀
      have hbi : setUsed = Pset.image (fun P ↦ (setIdxOf P).getD j₀) := by
        ext j
        simp only [setUsed, Finset.mem_biUnion, Option.mem_toFinset, Finset.mem_image]
        refine ⟨fun ⟨P, hP, hj⟩ ↦ ⟨P, hP, by rw [hj]; rfl⟩, fun ⟨P, hP, heq⟩ ↦ ?_⟩
        obtain ⟨j', hj', _⟩ := hsetIdx_some P hP
        simp only [hj', Option.getD_some] at heq; exact ⟨P, hP, heq ▸ hj'⟩
      rw [hbi]
      refine Finset.card_image_of_injOn fun P₁ hP₁ P₂ hP₂ heq ↦ ?_
      obtain ⟨j₁, hj₁, h1in⟩ := hsetIdx_some P₁ hP₁
      obtain ⟨j₂, hj₂, h2in⟩ := hsetIdx_some P₂ hP₂
      simp only [hj₁, hj₂, Option.getD_some] at heq; subst heq
      by_contra hne
      have hPin₁ := hPset_mem hP₁; have hPin₂ := hPset_mem hP₂
      exact hdisj_ne P₁ hPin₁ P₂ hPin₂ hne
        (setPath_arcs hk (hvalid P₁ hPin₁).1 (hPlen P₁ hPin₁) h1in).1
        (setPath_arcs hk (hvalid P₂ hPin₂).1 (hPlen P₂ hPin₂) h2in).1
  let elemIdxOf : List (Fin (kipNumVerts k I)) → Option (Fin I.1.numElems) := fun P ↦
    if hP : P.length = k + 1 then
      match (kipVertexEquiv k I).symm (P[0]'(by omega)) with
      | .elemTail1 i _ | .elemTail2 i _ | .elemNode i _ => some i
      | _ => none
    else none
  have helemIdx_some : ∀ P, ∀ hP : P ∈ Pelem, ∃ i, elemIdxOf P = some i ∧
      inElemGadget i ((kipVertexEquiv k I).symm
        (P[0]'(by have := hPlen P (hPelem_mem hP); omega))) := by
    intro P hP
    have hPin : P ∈ paths := hPelem_mem hP
    have hPcond := (Finset.mem_filter.mp hP).2
    dsimp only [isElemPath, elemIdxOf] at hPcond ⊢
    simp only [hPlen P hPin, ↓reduceDIte] at hPcond ⊢
    generalize hu_def :
      (kipVertexEquiv k I).symm (P[0]'(by have := hPlen P hPin; omega)) = u at hPcond ⊢
    cases u <;> simp_all [inElemGadget_def]
  let E_of : Fin I.1.numElems → Finset (List (Fin (kipNumVerts k I))) := fun i ↦
    Pelem.filter fun P ↦ elemIdxOf P = some i
  have hPelem_sum : Pelem.card = ∑ i : Fin I.1.numElems, (E_of i).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext P
      simp only [E_of, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hP ↦ let ⟨i, hi, _⟩ := helemIdx_some P hP; ⟨i, hP, hi⟩, fun ⟨_, hP, _⟩ ↦ hP⟩
    · intro i₁ _ i₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro P h1 h2
      simp only [E_of, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2; exact hne rfl
  let s0 : Fin I.1.numElems → Fin I.1.numSets := fun i ↦
    (coveringSetsList I.1 i)[0]'(by rw [coveringSetsList_length_eq_two (helem2 i)]; omega)
  let s1 : Fin I.1.numElems → Fin I.1.numSets := fun i ↦
    (coveringSetsList I.1 i)[1]'(by rw [coveringSetsList_length_eq_two (helem2 i)]; omega)
  have hE_le_two : ∀ i : Fin I.1.numElems, (E_of i).card ≤ 2 := by
    intro i
    let arc0 := (kipVertexEquiv k I (.elemNode i 3),
      kipVertexEquiv k I (.setNode (s0 i) (elemSlot I.1 (s0 i) i).castSucc))
    let arc1 := (kipVertexEquiv k I (.elemNode i 3),
      kipVertexEquiv k I (.setNode (s1 i) (elemSlot I.1 (s1 i) i).castSucc))
    let tag : List (Fin (kipNumVerts k I)) → Fin 2 := fun P ↦
      if arc0 ∈ Digraph.listArcs P then 0 else 1
    have hcard_le : (E_of i).card ≤ (Finset.univ : Finset (Fin 2)).card := by
      refine Finset.card_le_card_of_injOn tag (fun _ _ ↦ Finset.mem_univ _) ?_
      intro P₁ hP₁ P₂ hP₂ htag
      have hP₁' := Finset.mem_filter.mp hP₁; have hP₂' := Finset.mem_filter.mp hP₂
      obtain ⟨i₁, hi₁, h1in⟩ := helemIdx_some P₁ hP₁'.1
      obtain ⟨i₂, hi₂, h2in⟩ := helemIdx_some P₂ hP₂'.1
      simp only [hP₁'.2, Option.some.injEq] at hi₁; subst hi₁
      simp only [hP₂'.2, Option.some.injEq] at hi₂; subst hi₂
      have hPin₁ := hPelem_mem hP₁'.1; have hPin₂ := hPelem_mem hP₂'.1
      have hconn : ∀ (P : List (Fin (kipNumVerts k I))) (hPin : P ∈ paths)
          (hin : inElemGadget i ((kipVertexEquiv k I).symm
            (P[0]'(by have := hPlen P hPin; omega)))),
          arc0 ∈ Digraph.listArcs P ∨ arc1 ∈ Digraph.listArcs P := by
        intro P hPin hin
        have hlenP := hPlen P hPin
        obtain ⟨r, hr, j, hj, hvr, hvr1⟩ := elemPath_connector hk (hvalid P hPin).1 hlenP hin
        have harc := getElem_pair_mem_listArcs P r (by omega)
        rw [← (kipVertexEquiv k I).apply_symm_apply (P[r]'(by omega)),
          ← (kipVertexEquiv k I).apply_symm_apply (P[r + 1]'(by omega)), hvr, hvr1] at harc
        have hlen := coveringSetsList_length_eq_two (helem2 i)
        rcases hj with hj0 | hj1
        · rw [firstSet_def, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hj0
          left; subst hj0; exact harc
        · rw [secondSet_def, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hj1
          right; subst hj1; exact harc
      have hc1 := hconn P₁ hPin₁ h1in; have hc2 := hconn P₂ hPin₂ h2in
      by_contra hne
      by_cases ha1 : arc0 ∈ Digraph.listArcs P₁ <;> by_cases ha2 : arc0 ∈ Digraph.listArcs P₂ <;>
        simp only [tag, ha1, ha2, ↓reduceIte] at htag
      · exact hdisj_ne P₁ hPin₁ P₂ hPin₂ hne ha1 ha2
      · cases htag
      · cases htag
      · rcases hc1 with h | h
        · exact ha1 h
        · rcases hc2 with h' | h'
          · exact ha2 h'
          · exact hdisj_ne P₁ hPin₁ P₂ hPin₂ hne h h'
    simpa using hcard_le
  let bothUsed : Finset (Fin I.1.numElems) :=
    Finset.univ.filter fun i ↦ s0 i ∈ setUsed ∧ s1 i ∈ setUsed
  have hE_le_one : ∀ i ∈ bothUsed, (E_of i).card ≤ 1 := by
    intro i hi
    simp only [bothUsed, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [Finset.card_le_one]
    intro P₁ hP₁ P₂ hP₂
    have hP₁' := Finset.mem_filter.mp hP₁; have hP₂' := Finset.mem_filter.mp hP₂
    obtain ⟨i₁, hi₁, h1in⟩ := helemIdx_some P₁ hP₁'.1
    obtain ⟨i₂, hi₂, h2in⟩ := helemIdx_some P₂ hP₂'.1
    simp only [hP₁'.2, Option.some.injEq] at hi₁; subst hi₁
    simp only [hP₂'.2, Option.some.injEq] at hi₂; subst hi₂
    have hPin₁ := hPelem_mem hP₁'.1; have hPin₂ := hPelem_mem hP₂'.1
    have hno_set : ∀ P (hPin : P ∈ paths), P ∈ Pelem →
        ∀ j : Fin I.1.numSets,
          (some j = firstSet I.1 i ∨ some j = secondSet I.1 i) →
          ∀ s : Fin 3,
            (kipVertexEquiv k I (.setNode j s.castSucc),
              kipVertexEquiv k I (.setNode j ⟨s.1 + 1, by omega⟩)) ∉ Digraph.listArcs P := by
      intro P hPin hPelem j hj s harc
      have hlen := coveringSetsList_length_eq_two (helem2 i)
      have hj_used : j ∈ setUsed := by
        rcases hj with hj0 | hj1
        · rw [firstSet_def, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hj0
          rw [hj0]; exact hi.1
        · rw [secondSet_def, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hj1
          rw [hj1]; exact hi.2
      obtain ⟨Q, hQset, hQidx⟩ := hsetUsed_spec j hj_used
      obtain ⟨j', hj', hQin⟩ := hsetIdx_some Q hQset
      simp only [hQidx, Option.some.injEq] at hj'; subst hj'
      have hQin_paths := hPset_mem hQset
      have hPQ_ne : P ≠ Q := by
        intro rfl
        have hPset_cond := (Finset.mem_filter.mp hQset).2
        have hPelem_cond := (Finset.mem_filter.mp hPelem).2
        dsimp only [isSetPath] at hPset_cond; dsimp only [isElemPath] at hPelem_cond
        simp only [hPlen P hPin, ↓reduceDIte] at hPset_cond hPelem_cond
        generalize hu_def :
          (kipVertexEquiv k I).symm (P[0]'(by have := hPlen P hPin; omega)) = u
            at hPset_cond hPelem_cond
        cases u <;> simp at hPset_cond hPelem_cond
      exact hdisj_ne P hPin Q hQin_paths hPQ_ne harc
        ((setPath_arcs hk (hvalid Q hQin_paths).1 (hPlen Q hQin_paths) hQin).2 s)
    by_contra hne
    exact hdisj_ne P₁ hPin₁ P₂ hPin₂ hne
      (elemPath_elemNode23 hk (hvalid P₁ hPin₁).1 (hPlen P₁ hPin₁) h1in (hno_set P₁ hPin₁ hP₁'.1))
      (elemPath_elemNode23 hk (hvalid P₂ hPin₂).1 (hPlen P₂ hPin₂) h2in (hno_set P₂ hPin₂ hP₂'.1))
  have hPelem_le : Pelem.card + bothUsed.card ≤ 2 * I.1.numElems := by
    rw [hPelem_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ bothUsed)]
    have hfilt1 : Finset.univ.filter (fun i ↦ i ∈ bothUsed) = bothUsed := by ext; simp
    have hfilt2 : Finset.univ.filter (fun i ↦ i ∉ bothUsed) = Finset.univ \ bothUsed := by ext; simp
    rw [hfilt1, hfilt2]
    have hsum1 : (∑ i ∈ bothUsed, (E_of i).card) ≤ bothUsed.card * 1 := by
      simpa using Finset.sum_le_sum hE_le_one
    have hsum2 : (∑ i ∈ Finset.univ \ bothUsed, (E_of i).card) ≤
        (Finset.univ \ bothUsed).card * 2 := by simpa using Finset.sum_le_sum fun i _ ↦ hE_le_two i
    have hcompl : (Finset.univ \ bothUsed).card = I.1.numElems - bothUsed.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hboth_le : bothUsed.card ≤ I.1.numElems := by simpa using Finset.card_le_univ bothUsed
    omega
  let C : Finset (Fin I.1.numSets) := (Finset.univ \ setUsed) ∪ bothUsed.image s0
  have hC_card : C.card ≤ I.2 := by
    have h1 : C.card ≤ (Finset.univ \ setUsed).card + (bothUsed.image s0).card :=
      Finset.card_union_le _ _
    have h2 : (bothUsed.image s0).card ≤ bothUsed.card := Finset.card_image_le
    have h3 : (Finset.univ \ setUsed).card = I.1.numSets - setUsed.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hset_le : setUsed.card ≤ I.1.numSets := by simpa using Finset.card_le_univ setUsed
    have hc_eq : 2 * I.1.numElems + I.1.numSets - I.2 + I.2 = 2 * I.1.numElems + I.1.numSets :=
      Nat.sub_add_cancel (by omega)
    have hj_eq : I.1.numSets - setUsed.card + setUsed.card = I.1.numSets :=
      Nat.sub_add_cancel hset_le
    omega
  have hC_cov : I.1.IsCover C := by
    intro i
    by_cases h0 : s0 i ∈ setUsed
    · by_cases h1 : s1 i ∈ setUsed
      · exact ⟨s0 i, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, by simp [bothUsed, h0, h1],
          rfl⟩), mem_sets_firstSet (helem2 i)⟩
      · exact ⟨s1 i, Finset.mem_union_left _ (by simp [h1]), mem_sets_secondSet (helem2 i)⟩
    · exact ⟨s0 i, Finset.mem_union_left _ (by simp [h0]), mem_sets_firstSet (helem2 i)⟩
  exact mem_setCoverLanguage_iff.mpr ⟨C, hC_cov, hC_card⟩

/-- For every fixed `k ≥ 3` and every valid $(3,2)$-Set-Cover instance `I`,
`kipReduction k I ∈ kipLanguage k ↔ I ∈ setCoverLanguage`. -/
theorem kipReduction_mem_kipLanguage_iff {k : ℕ} (hk : 3 ≤ k)
    {I : SetCoverDecisionInstance} (hI : IsThreeTwoSetCover I) :
    kipReduction k I ∈ kipLanguage k ↔ I ∈ setCoverLanguage :=
  ⟨mem_setCoverLanguage_of_kipReduction hk hI, kipReduction_of_mem_setCoverLanguage hk hI⟩

/-- Language-level corollary: on valid $(3,2)$-Set-Cover instances, `kipReduction k` reduces
`threeTwoSetCoverLanguage` to `kipLanguage k` for every `k ≥ 3`. -/
theorem kipReduction_mem_kipLanguage_iff_mem_threeTwoSetCoverLanguage {k : ℕ} (hk : 3 ≤ k)
    {I : SetCoverDecisionInstance} (hI : IsThreeTwoSetCover I) :
    kipReduction k I ∈ kipLanguage k ↔ I ∈ threeTwoSetCoverLanguage := by
  rw [kipReduction_mem_kipLanguage_iff hk hI, mem_threeTwoSetCoverLanguage_iff]
  exact ⟨fun h ↦ ⟨hI, h⟩, fun h ↦ h.2⟩

/-- For every fixed `k ≥ 3` and every cubic finite simple graph instance `I`,
`kipReduction k (cubicVertexCoverToThreeTwoSetCover I) ∈ kipLanguage k` if and only if
`I ∈ cubicVertexCoverLanguage`. -/
theorem cubicVertexCoverToKIP_mem_iff {k : ℕ} (hk : 3 ≤ k)
    {I : IndependentSetInstance} (hG : IsCubicFinGraph I.1) :
    kipReduction k (cubicVertexCoverToThreeTwoSetCover I) ∈ kipLanguage k ↔
      I ∈ cubicVertexCoverLanguage := by
  have h32 := isThreeTwoSetCover_cubicVertexCoverToThreeTwoSetCover hG
  rw [kipReduction_mem_kipLanguage_iff hk h32, cubicVertexCoverToThreeTwoSetCover_mem_iff hG]

/-- Non-vacuity witness for every `k ≥ 3`: the reduction on `(K_4, 3)` produces a genuine DAG
instance in `kipLanguage k`, while the reduction on `(K_4, 2)` produces a genuine DAG instance
outside `kipLanguage k`. -/
theorem exists_mem_and_not_mem_kipLanguage {k : ℕ} (hk : 3 ≤ k) :
    ∃ I_yes I_no : KIPInstance, I_yes.graph.IsDAG ∧ I_yes ∈ kipLanguage k ∧
      I_no.graph.IsDAG ∧ I_no ∉ kipLanguage k :=
  ⟨kipReduction k (cubicVertexCoverToThreeTwoSetCover ⟨k4FinGraph, 3⟩),
    kipReduction k (cubicVertexCoverToThreeTwoSetCover ⟨k4FinGraph, 2⟩),
    kipReductionGraph_isDAG k _, (cubicVertexCoverToKIP_mem_iff hk isCubicFinGraph_k4FinGraph).mpr
      k4_mem_cubicVertexCoverLanguage, kipReductionGraph_isDAG k _,
    (by rw [cubicVertexCoverToKIP_mem_iff hk isCubicFinGraph_k4FinGraph]
        exact k4_not_mem_cubicVertexCoverLanguage)⟩

end Papers.arxiv_2503_13398
