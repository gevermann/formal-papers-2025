module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17417.Defs
public import Papers.arxiv_2504_17417.HosoeLower
public import Papers.arxiv_2504_17417.HosoeUpper

/-!
# Hosoe's Generic Controllability Dimension Theorem and X/Y-Network Characterizations

This module re-exports Hosoe's theorem on the generic dimension of the controllable subspace of a
structured linear system (`HosoeUpper`, `HosoeLower`) and proves its critical-interconnection
corollary for structural uncontrollability and foundational structural properties of Y-networks
from Sections III.A, IV.B, and IV.D of Marco Peruzzo, Giacomo Baggio, and Francesco Ticozzi,
*"Obtaining Structural Network Controllability with Higher-Order Local Dynamics"*
(`arXiv:2504.17417`).

## Main declarations

- `Papers.arxiv_2504_17417.StructuredSystem.controllabilityRank_le_maxDisjointCoverSize`
  (Theorem 1 upper bound, unconditionally without input-accessibility).
- `Papers.arxiv_2504_17417.StructuredSystem.genericControllabilityDim_le_maxDisjointCoverSize`
  (Theorem 1 generic upper bound, unconditionally without input-accessibility).
- `Papers.arxiv_2504_17417.StructuredSystem.maxDisjointCoverSize_le_genericControllabilityDim`,
  `Papers.arxiv_2504_17417.StructuredSystem.genericControllabilityDim_eq_maxDisjointCoverSize`,
  `Papers.arxiv_2504_17417.StructuredSystem.isStructurallyControllable_iff_exists_cover`
  (Theorem 1).
- `Papers.arxiv_2504_17417.StemCycleCover.nodup_of_isVertexDisjoint`,
  `Papers.arxiv_2504_17417.StemCycleCover.isVertexDisjoint_iff_not_critical`,
  `Papers.arxiv_2504_17417.StructuredSystem.not_isStructurallyControllable_iff_forall_cover`,
  `Papers.arxiv_2504_17417.FirstOrderNetwork.not_isStructurallyControllable_iff_forall_cover`
  and `FirstOrderNetwork.not_isStructurallyControllable_iff_forall_nodup_cover` (Corollary 1).
- `Papers.arxiv_2504_17417.FirstOrderNetwork.IsYNetwork.not_isStructurallyControllable`,
  `Papers.arxiv_2504_17417.FirstOrderNetwork.IsYNetwork.isAcyclic`,
  `Papers.arxiv_2504_17417.FirstOrderNetwork.IsYNetwork.stems_disjoint_of_diff_input`
  (Y-network properties).

## Source correspondence

- Section III.A, Theorem 1 (`\label{thm:gen_dim}`, lines 181–183):
  `StructuredSystem.controllabilityRank_le_maxDisjointCoverSize`,
  `StructuredSystem.genericControllabilityDim_le_maxDisjointCoverSize`,
  `StructuredSystem.maxDisjointCoverSize_le_genericControllabilityDim`,
  `StructuredSystem.genericControllabilityDim_eq_maxDisjointCoverSize`,
  `StructuredSystem.isStructurallyControllable_iff_exists_cover`.
- Section IV.B, Corollary 1 (`\label{cor:ctrb_cases}`, lines 260–274):
  `StemCycleCover.nodup_of_isVertexDisjoint`,
  `StemCycleCover.isVertexDisjoint_iff_not_critical`,
  `StructuredSystem.not_isStructurallyControllable_iff_forall_cover`,
  `FirstOrderNetwork.not_isStructurallyControllable_iff_forall_cover`,
  `FirstOrderNetwork.not_isStructurallyControllable_iff_forall_nodup_cover`.
- Section IV.B, lines 301–303, and Section IV.D, lines 392–398:
  `FirstOrderNetwork.IsYNetwork.not_isStructurallyControllable`,
  `FirstOrderNetwork.IsYNetwork.isAcyclic`,
  `FirstOrderNetwork.IsYNetwork.stems_disjoint_of_diff_input`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_17417

/-! ### Critical Interconnections (Corollary 1) and Y-Network Properties -/

section CorollaryAndYNetworks

/-- In any valid vertex-disjoint stem-cycle cover, both the stem list and the cycle list are
duplicate-free. -/
theorem StemCycleCover.nodup_of_isVertexDisjoint
    {V U : Type*} {D : Digraph (SystemNode V U)} {C : StemCycleCover V U}
    (hval : C.IsValidIn D) (hdisj : C.IsVertexDisjoint) :
    C.stems.Nodup ∧ C.cycles.Nodup := by
  have hpw := List.pairwise_append.mp hdisj
  refine ⟨?_, ?_⟩
  · refine hpw.1.imp_of_mem fun {S₁ S₂} hS₁ _ hdisjS heq ↦ ?_
    subst heq; have hne : S₁ ≠ [] := (hval.1 S₁ hS₁).1.ne_nil
    exact hdisjS (List.head_mem hne) (List.head_mem hne)
  · refine hpw.2.1.imp_of_mem fun {Q₁ Q₂} hQ₁ _ hdisjQ heq ↦ ?_
    subst heq; have hne : Q₁ ≠ [] := (hval.2 Q₁ hQ₁).ne_nil
    exact hdisjQ (List.head_mem hne) (List.head_mem hne)

/-- A valid stem-cycle cover in `sys.systemDigraph` is vertex-disjoint if and only if it avoids
all four critical intersection patterns (stem-cycle intersection, cycle-cycle intersection,
different-input stem intersection, and same-input stems). -/
theorem StemCycleCover.isVertexDisjoint_iff_not_critical
    {V U P : Type*} {sys : StructuredSystem V U P} {C : StemCycleCover V U}
    (hval : C.IsValidIn sys.systemDigraph) :
    C.IsVertexDisjoint ↔
      ¬ (C.HasStemCycleInter ∨ C.HasCycleCycleInter ∨
          C.HasDiffInputStemInter ∨ C.HasSameInputStems) := by
  constructor
  · intro hdisj hcrit
    have hpw := List.pairwise_append.mp hdisj
    have hpwS := List.pairwise_iff_getElem.mp hpw.1
    have hpwC := List.pairwise_iff_getElem.mp hpw.2.1
    rcases hcrit with ⟨S, hS, Q, hQ, w, hwS, hwQ⟩
      | ⟨i, j, hij, w, hwi, hwj⟩
      | ⟨i, j, u₁, u₂, hune, _, _, w, hwi, hwj⟩
      | ⟨i, j, u, hij, hui, huj⟩
    · exact hpw.2.2 S hS Q hQ hwS hwQ
    · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact hpwC i.1 j.1 i.isLt j.isLt hlt hwi hwj
      · exact hpwC j.1 i.1 j.isLt i.isLt hlt hwj hwi
    · have hij : i ≠ j := fun h ↦ by subst h; simp_all
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact hpwS i.1 j.1 i.isLt j.isLt hlt hwi hwj
      · exact hpwS j.1 i.1 j.isLt i.isLt hlt hwj hwi
    · have hmi : Sum.inr u ∈ C.stems[i] := List.mem_of_head? hui
      have hmj : Sum.inr u ∈ C.stems[j] := List.mem_of_head? huj
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact hpwS i.1 j.1 i.isLt j.isLt hlt hmi hmj
      · exact hpwS j.1 i.1 j.isLt i.isLt hlt hmj hmi
  · intro hnot; push Not at hnot
    rcases hnot with ⟨hSC, hCC, hDiff, hSame⟩
    change (C.stems ++ C.cycles).Pairwise List.Disjoint
    rw [List.pairwise_append]
    refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hlt w hwi hwj ↦ ?_,
      List.pairwise_iff_getElem.mpr fun i j hi hj hlt w hwi hwj ↦ ?_,
      fun S hS Q hQ w hwS hwQ ↦ hSC ⟨S, hS, Q, hQ, w, hwS, hwQ⟩⟩
    · have hij : (⟨i, hi⟩ : Fin C.stems.length) ≠ ⟨j, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      obtain ⟨u₁, hu₁⟩ := (hval.1 C.stems[i] (List.getElem_mem hi)).2.1
      obtain ⟨u₂, hu₂⟩ := (hval.1 C.stems[j] (List.getElem_mem hj)).2.1
      by_cases hu : u₁ = u₂
      · subst hu; exact hSame ⟨⟨i, hi⟩, ⟨j, hj⟩, u₁, hij, hu₁, hu₂⟩
      · exact hDiff ⟨⟨i, hi⟩, ⟨j, hj⟩, u₁, u₂, hu, hu₁, hu₂, w, hwi, hwj⟩
    · have hij : (⟨i, hi⟩ : Fin C.cycles.length) ≠ ⟨j, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      exact hCC ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, w, hwi, hwj⟩

/-- Under input-accessibility, a structured system fails to be structurally controllable if and
only if every valid stem-cycle cover spanning all state nodes exhibits at least one of the four
critical intersection patterns. -/
theorem StructuredSystem.not_isStructurallyControllable_iff_forall_cover
    {V U P : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {sys : StructuredSystem V U P} (hacc : sys.IsInputAccessible) :
    ¬ sys.IsStructurallyControllable ↔
      ∀ C : StemCycleCover V U,
        C.IsValidIn sys.systemDigraph → C.CoversAllStates →
          C.HasStemCycleInter ∨ C.HasCycleCycleInter ∨
            C.HasDiffInputStemInter ∨ C.HasSameInputStems := by
  rw [sys.isStructurallyControllable_iff_exists_cover hacc]
  constructor
  · intro hnot C hval hcov
    by_contra hncrit
    exact hnot ⟨C, hval, (StemCycleCover.isVertexDisjoint_iff_not_critical hval).mpr hncrit, hcov⟩
  · rintro hall ⟨C, hval, hdisj, hcov⟩
    exact (StemCycleCover.isVertexDisjoint_iff_not_critical hval).mp hdisj (hall C hval hcov)

/-- Under input-accessibility, a first-order network fails to be structurally controllable if and
only if every valid stem-cycle cover spanning all state nodes exhibits at least one of the four
critical intersection patterns. -/
theorem FirstOrderNetwork.not_isStructurallyControllable_iff_forall_cover
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hacc : net.IsInputAccessible) :
    ¬ net.IsStructurallyControllable ↔
      ∀ C : StemCycleCover V U,
        C.IsValidIn net.systemDigraph → C.CoversAllStates →
          C.HasStemCycleInter ∨ C.HasCycleCycleInter ∨
            C.HasDiffInputStemInter ∨ C.HasSameInputStems :=
  StructuredSystem.not_isStructurallyControllable_iff_forall_cover hacc

/-- Set-cover formulation of the critical-interconnection characterization for input-accessible
first-order networks, quantifying over duplicate-free collections of stems and cycles. -/
theorem FirstOrderNetwork.not_isStructurallyControllable_iff_forall_nodup_cover
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hacc : net.IsInputAccessible) :
    ¬ net.IsStructurallyControllable ↔
      ∀ C : StemCycleCover V U,
        C.stems.Nodup → C.cycles.Nodup →
        C.IsValidIn net.systemDigraph → C.CoversAllStates →
          C.HasStemCycleInter ∨ C.HasCycleCycleInter ∨
            C.HasDiffInputStemInter ∨ C.HasSameInputStems := by
  rw [net.not_isStructurallyControllable_iff_forall_cover hacc]
  constructor
  · intro hall C _ _ hval hcov; exact hall C hval hcov
  · intro hall C hval hcov
    classical
    let C' : StemCycleCover V U := ⟨C.stems.dedup, C.cycles.dedup⟩
    have hval' : C'.IsValidIn net.systemDigraph :=
      ⟨fun S hS ↦ hval.1 S (List.mem_dedup.mp hS), fun Q hQ ↦ hval.2 Q (List.mem_dedup.mp hQ)⟩
    have hcov' : C'.CoversAllStates := fun v ↦ by
      obtain ⟨P, hP, hvP⟩ := hcov v
      rcases List.mem_append.mp hP with hS | hQ
      · exact ⟨P, List.mem_append_left _ (List.mem_dedup.mpr hS), hvP⟩
      · exact ⟨P, List.mem_append_right _ (List.mem_dedup.mpr hQ), hvP⟩
    rcases hall C' (List.nodup_dedup _) (List.nodup_dedup _) hval' hcov' with
      ⟨S, hS, Q, hQ, w, hwS, hwQ⟩
      | ⟨i, j, hij, w, hwi, hwj⟩
      | ⟨i, j, u₁, u₂, hune, hui, huj, w, hwi, hwj⟩
      | ⟨i, j, u, hij, hui, huj⟩
    · exact .inl ⟨S, List.mem_dedup.mp hS, Q, List.mem_dedup.mp hQ, w, hwS, hwQ⟩
    · obtain ⟨i', hi', hqi⟩ := List.getElem_of_mem (List.mem_dedup.mp (List.getElem_mem i.isLt))
      obtain ⟨j', hj', hqj⟩ := List.getElem_of_mem (List.mem_dedup.mp (List.getElem_mem j.isLt))
      have hij' : (⟨i', hi'⟩ : Fin C.cycles.length) ≠ ⟨j', hj'⟩ := fun h ↦ by
        have heq_val : i' = j' := congrArg Fin.val h
        have heq_c : C'.cycles[i] = C'.cycles[j] := hqi.symm.trans (by subst heq_val; exact hqj)
        exact hij (List.nodup_iff_injective_getElem.mp (List.nodup_dedup _) heq_c)
      exact .inr (.inl ⟨⟨i', hi'⟩, ⟨j', hj'⟩, hij', w, hqi ▸ hwi, hqj ▸ hwj⟩)
    · obtain ⟨i', hi', hsi⟩ := List.getElem_of_mem (List.mem_dedup.mp (List.getElem_mem i.isLt))
      obtain ⟨j', hj', hsj⟩ := List.getElem_of_mem (List.mem_dedup.mp (List.getElem_mem j.isLt))
      exact .inr (.inr (.inl ⟨⟨i', hi'⟩, ⟨j', hj'⟩, u₁, u₂, hune, hsi ▸ hui, hsj ▸ huj,
        w, hsi ▸ hwi, hsj ▸ hwj⟩))
    · obtain ⟨i', hi', hsi⟩ := List.getElem_of_mem (List.mem_dedup.mp (List.getElem_mem i.isLt))
      obtain ⟨j', hj', hsj⟩ := List.getElem_of_mem (List.mem_dedup.mp (List.getElem_mem j.isLt))
      have hij' : (⟨i', hi'⟩ : Fin C.stems.length) ≠ ⟨j', hj'⟩ := fun h ↦ by
        have heq_val : i' = j' := congrArg Fin.val h
        have heq_s : C'.stems[i] = C'.stems[j] := hsi.symm.trans (by subst heq_val; exact hsj)
        exact hij (List.nodup_iff_injective_getElem.mp (List.nodup_dedup _) heq_s)
      exact .inr (.inr (.inr ⟨⟨i', hi'⟩, ⟨j', hj'⟩, u, hij', hsi ▸ hui, hsj ▸ huj⟩))

/-- Every Y-network is structurally uncontrollable. -/
theorem FirstOrderNetwork.IsYNetwork.not_isStructurallyControllable
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hY : net.IsYNetwork) :
    ¬ net.IsStructurallyControllable := by
  rw [FirstOrderNetwork.isYNetwork_def] at hY
  rw [net.not_isStructurallyControllable_iff_forall_nodup_cover hY.1]
  intro C hndS hndC hval hcov
  exact .inr (.inr (.inr (hY.2 C hndS hndC hval hcov).1))

/-- Every Y-network has an acyclic state-interaction digraph (no elementary cycles). -/
theorem FirstOrderNetwork.IsYNetwork.isAcyclic
    {V U : Type*} [Finite V] [DecidableEq V]
    {net : FirstOrderNetwork V U} (hY : net.IsYNetwork) :
    ∀ Q : List (SystemNode V U), ¬ IsElemCycle net.systemDigraph Q := by
  cases nonempty_fintype V; classical
  rw [FirstOrderNetwork.isYNetwork_def] at hY
  intro Q hQ; choose S hS_stem hS_last using hY.1
  let stems : List (List (SystemNode V U)) := (Finset.univ.toList.map S).dedup
  let C : StemCycleCover V U := ⟨stems, [Q]⟩
  have hval : C.IsValidIn net.systemDigraph :=
    ⟨fun P hP ↦ by obtain ⟨v, _, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hP); exact hS_stem v,
      fun R hR ↦ by rw [List.mem_singleton] at hR; subst hR; exact hQ⟩
  have hcov : C.CoversAllStates := fun v ↦
    ⟨S v, List.mem_append_left _ (List.mem_dedup.mpr
      (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩)),
      List.mem_of_getLast? (hS_last v)⟩
  obtain ⟨xs, hxs_ne, _, hxs_eq⟩ := IsElemCycle.eq_map_inl hQ
  obtain ⟨q, hqQ⟩ : ∃ q : V, Sum.inl q ∈ Q := by
    cases xs with | nil => exact absurd rfl hxs_ne | cons q _ => exact ⟨q, by rw [hxs_eq]; simp⟩
  have hSq_mem : S q ∈ C.stems := List.mem_dedup.mpr
    (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), rfl⟩)
  exact (hY.2 C (List.nodup_dedup _) (List.nodup_singleton Q) hval hcov).2
    (.inl ⟨S q, hSq_mem, Q, List.mem_singleton.mpr rfl, .inl q,
      List.mem_of_getLast? (hS_last q), hqQ⟩)

/-- In a Y-network, any two stems originating from distinct input nodes are vertex-disjoint. -/
theorem FirstOrderNetwork.IsYNetwork.stems_disjoint_of_diff_input
    {V U : Type*} [Finite V] [DecidableEq V]
    {net : FirstOrderNetwork V U} (hY : net.IsYNetwork)
    {S₁ S₂ : List (SystemNode V U)} {u₁ u₂ : U}
    (hS₁ : IsStem net.systemDigraph S₁) (hS₂ : IsStem net.systemDigraph S₂)
    (hu₁ : S₁.head? = some (.inr u₁)) (hu₂ : S₂.head? = some (.inr u₂))
    (hne : u₁ ≠ u₂) :
    List.Disjoint S₁ S₂ := by
  cases nonempty_fintype V; classical
  rw [FirstOrderNetwork.isYNetwork_def] at hY
  intro w hw₁ hw₂; choose S hS_stem hS_last using hY.1
  let stems : List (List (SystemNode V U)) := (S₁ :: S₂ :: Finset.univ.toList.map S).dedup
  let C : StemCycleCover V U := ⟨stems, []⟩
  have hval : C.IsValidIn net.systemDigraph := by
    refine ⟨fun P hP ↦ ?_, fun _ hR ↦ by cases hR⟩
    rcases List.mem_cons.mp (List.mem_dedup.mp hP) with rfl | hP''
    · exact hS₁
    · rcases List.mem_cons.mp hP'' with rfl | hP'''
      · exact hS₂
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hP'''; exact hS_stem v
  have hcov : C.CoversAllStates := fun v ↦
    ⟨S v, List.mem_append_left _ (List.mem_dedup.mpr (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v),
        rfl⟩)))), List.mem_of_getLast? (hS_last v)⟩
  obtain ⟨i, hi, hsi⟩ := List.getElem_of_mem
    (List.mem_dedup.mpr (List.mem_cons_self ..) : S₁ ∈ C.stems)
  obtain ⟨j, hj, hsj⟩ := List.getElem_of_mem
    (List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)) : S₂ ∈ C.stems)
  exact (hY.2 C (List.nodup_dedup _) List.nodup_nil hval hcov).2
    (.inr (.inr ⟨⟨i, hi⟩, ⟨j, hj⟩, u₁, u₂, hne, hsi ▸ hu₁, hsj ▸ hu₂, w, hsi ▸ hw₁, hsj ▸ hw₂⟩))

end CorollaryAndYNetworks

end Papers.arxiv_2504_17417
