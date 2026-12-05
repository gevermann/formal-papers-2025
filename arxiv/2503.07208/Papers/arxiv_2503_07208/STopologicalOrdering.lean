module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Lawqueen Kanesh, Madhumita
   Kundu, Daniel Lokshtanov, Saket Saurabh, "A Quadratic Vertex Kernel and a Subexponential
   Algorithm for Subset-FAST", arXiv:2503.07208 (v1), https://arxiv.org/abs/2503.07208v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07208.Defs

/-!
# Section 3: Arc-Reversal Equivalence and $S$-Topological Orderings

This module formalizes Section 3 (*Characterization of Subset-FAST as Arcs Reversal Problem* and
*$S$-Topological Ordering*, `main.tex:468-560`) of Jana, Kanesh, Kundu, Lokshtanov, and Saurabh
(`arXiv:2503.07208v1`):

1. **$S$-cycles vs. $S$-triangles**:
   in any tournament `T`, a terminal `s ∈ S` belongs to an `$S$-cycle` if and only if `s` belongs
   to an `$S$-triangle`, and `T` is `$S$-acyclic` if and only if `T` contains no `$S$-triangle`.
2. **Minimal-solution equivalence**:
   for any loopless digraph `D` (in particular any tournament `T`), `S ⊆ V`, and finite arc set
   `F ⊆ D.arcSet`, `F` is an inclusion-wise minimal `Subset-FAST` solution if and only if `F` is an
   inclusion-wise minimal `Subset-FAST-Rev` solution; hence `IsSubsetFASTYes` and
   `IsSubsetFASTRevYes` coincide and have equal minimum solution size `sfas`.
3. **$S$-topological orderings**:
   `STopologicalOrdering T S`, existence if and only if `T` has no `$S$-triangle`, canonical
   uniqueness (`Subsingleton`), computable polynomial-time construction
   `computeSTopologicalOrdering`, and a concrete `Fin 4` witness separating `IsSAcyclic` from
   `Digraph.IsAcyclic`.

## Main declarations

- `Papers.arxiv_2503_07208.exists_isSCycle_mem_iff_exists_isSTriangle_mem` (`obs:striangle`),
  `Papers.arxiv_2503_07208.isSAcyclic_iff_not_exists_isSTriangle` (`lem:Scycle`)
- `Papers.arxiv_2503_07208.minimal_isSFeedbackArcSet_iff_minimal_rev`
  (`lem:minimal_equivalence`),
  `Papers.arxiv_2503_07208.IsTournament.minimal_isSFeedbackArcSet_iff`,
  `Papers.arxiv_2503_07208.isSubsetFASTYes_iff_isSubsetFASTRevYes`,
  `Papers.arxiv_2503_07208.sfas_eq_sInf_rev`
- `Papers.arxiv_2503_07208.STopologicalOrdering` (`def:ordered_part`),
  `Papers.arxiv_2503_07208.nonempty_sTopologicalOrdering_iff` (`obs:ordering`),
  `Papers.arxiv_2503_07208.STopologicalOrdering.subsingleton`,
  `Papers.arxiv_2503_07208.computeSTopologicalOrdering`,
  `Papers.arxiv_2503_07208.computeSTopologicalOrdering_spec`,
  `Papers.arxiv_2503_07208.exists_fin_four_sTopologicalOrdering_witness`

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 468–560):
  `\label{obs:striangle}`, `\label{obs:ordering}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_07208

open Finset Function Relation

section Section3
variable {V : Type*}

/-- **Terminal `$S$-Cycle to `$S$-Triangle` Shortening** (`\label{obs:striangle}`,
`main.tex:491-494`):
In a tournament `T`, for any vertex `s ∈ S`, there is an `$S$-cycle` containing `s` if and only if
there is an `$S$-triangle` containing `s`. -/
theorem exists_isSCycle_mem_iff_exists_isSTriangle_mem {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} {s : V} (hs : s ∈ S) :
    (∃ C : List V, IsSCycle T S C ∧ s ∈ C) ↔ (∃ Δ : Set V, IsSTriangle T S Δ ∧ s ∈ Δ) := by
  refine ⟨fun ⟨C₀, hC₀, hs₀⟩ ↦ ?_, fun ⟨Δ, hΔ, hsΔ⟩ ↦ ?_⟩
  · classical
    let P : ℕ → Prop := fun ℓ ↦ ∃ C : List V, T.IsDirectedCycle C ∧ s ∈ C ∧ C.length = ℓ
    have hP : ∃ ℓ, P ℓ := ⟨C₀.length, C₀, hC₀.1, hs₀, rfl⟩
    obtain ⟨C, hC, hsC, hlen⟩ := Nat.find_spec hP
    let R := C.rotate (C.idxOf s)
    have hR : T.IsDirectedCycle R := hC.rotate (C.idxOf s)
    have hRlen : R.length = Nat.find hP := by simp [R, hlen]
    have hRhead : R.head hR.ne_nil = s := head_rotate_idxOf hsC hR.ne_nil
    have h2 : 2 ≤ R.length := hR.two_le_length_of_isLoopless hT.isLoopless
    match hR_eq : R with
    | [] => exact absurd rfl hR.ne_nil
    | [_] => simp at h2
    | [c₁, c₂] =>
      have h12 : T.Adj c₁ c₂ := by simpa using hR.isChain
      have h21 : T.Adj c₂ c₁ := by simpa using hR.adj_getLast_head
      exact absurd h21 (hT.isOriented.not_adj_symm h12)
    | [c₁, c₂, c₃] =>
      have hc1 : c₁ = s := by simpa using hRhead
      have hnd : ([c₁, c₂, c₃] : List V).Nodup := hR.nodup
      have hch : ([c₁, c₂, c₃] : List V).IsChain T.Adj := hR.isChain
      have h31 : T.Adj c₃ c₁ := by simpa using hR.adj_getLast_head
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
        List.nodup_nil, and_true, List.isChain_cons_cons, List.isChain_singleton] at hnd hch
      refine ⟨{c₁, c₂, c₃},
        ⟨⟨c₁, c₂, c₃, hnd.1.1, hnd.2, hnd.1.2, rfl, hch.1, hch.2, h31⟩,
          ⟨s, by simp [hc1], hs⟩⟩, by simp [hc1]⟩
    | c₁ :: c₂ :: c₃ :: c₄ :: rest =>
      have hc1 : c₁ = s := by simpa using hRhead
      have hnd : (c₁ :: c₂ :: c₃ :: c₄ :: rest).Nodup := hR.nodup
      have hch : (c₁ :: c₂ :: c₃ :: c₄ :: rest).IsChain T.Adj := hR.isChain
      have hlast : T.Adj ((c₁ :: c₂ :: c₃ :: c₄ :: rest).getLast (by simp)) c₁ :=
        hR.adj_getLast_head
      have h12 : T.Adj c₁ c₂ := (List.isChain_cons_cons.mp hch).1
      have h23 : T.Adj c₂ c₃ := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
      have hrest_ch : (c₃ :: c₄ :: rest).IsChain T.Adj :=
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2
      have hnd_1 : c₁ ∉ c₂ :: c₃ :: c₄ :: rest := (List.nodup_cons.mp hnd).1
      have h13_ne : c₁ ≠ c₃ := fun h ↦ hnd_1 (h ▸ by simp)
      have h23_ne : c₂ ≠ c₃ := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
        (h ▸ List.mem_cons_self ..)
      have h12_ne : c₁ ≠ c₂ := fun h ↦ hnd_1 (h ▸ List.mem_cons_self ..)
      rcases hT.adj_or_adj h13_ne with h13 | h31
      · let C' := c₁ :: c₃ :: c₄ :: rest
        have hC'nd : C'.Nodup :=
          List.nodup_cons.mpr ⟨fun h ↦ hnd_1 (List.mem_cons_of_mem c₂ h),
            (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
        have hC'ch : C'.IsChain T.Adj := List.isChain_cons_cons.mpr ⟨h13, hrest_ch⟩
        have hC'last : T.Adj (C'.getLast (by simp)) c₁ := by
          simpa [C', List.getLast_cons] using hlast
        have hC'cyc : T.IsDirectedCycle C' := ⟨by simp, hC'nd, hC'ch, hC'last⟩
        have hlt : C'.length < Nat.find hP := by
          simp only [C', List.length_cons] at hRlen ⊢; omega
        exact (Nat.find_min hP hlt ⟨C', hC'cyc, hc1 ▸ List.mem_cons_self .., rfl⟩).elim
      · exact ⟨{c₁, c₂, c₃}, ⟨⟨c₁, c₂, c₃, h12_ne, h23_ne, h13_ne, rfl, h12, h23, h31⟩,
          ⟨s, by simp [hc1], hs⟩⟩, by simp [hc1]⟩
  · obtain ⟨C, hC, -, hmem⟩ := hΔ.exists_isSCycle
    exact ⟨C, hC, (hmem s).mpr hsΔ⟩

/-- **`$S$-Acyclicity` vs `$S$-Triangles` in Tournaments** (`\label{lem:Scycle}`,
`main.tex:484-487`, Bai–Xiao 2023 Lemma 2):
A tournament `T` is `$S$-acyclic` if and only if `T` does not contain an `$S$-triangle`. -/
theorem isSAcyclic_iff_not_exists_isSTriangle {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} : IsSAcyclic T S ↔ ¬ ∃ Δ : Set V, IsSTriangle T S Δ := by
  refine ⟨fun h ⟨Δ, hΔ⟩ ↦ ?_, fun h ⟨C, hC, s, hsS, hsC⟩ ↦ ?_⟩
  · obtain ⟨C, hC, -⟩ := hΔ.exists_isSCycle
    exact h ⟨C, hC⟩
  · obtain ⟨Δ, hΔ, -⟩ := (exists_isSCycle_mem_iff_exists_isSTriangle_mem hT hsS).mp
      ⟨C, ⟨hC, s, hsS, hsC⟩, hsC⟩
    exact h ⟨Δ, hΔ⟩

/-- Every finite set satisfying `P` contains an inclusion-wise minimal subset satisfying `P`. -/
theorem exists_minimal_subset_of_finite {α : Type*} {P : Set α → Prop} {F : Set α}
    (hF : F.Finite) (hPF : P F) :
    ∃ F' : Set α, F' ⊆ F ∧ Minimal P F' := by
  classical
  let Q : ℕ → Prop := fun m ↦ ∃ F' : Set α, F' ⊆ F ∧ P F' ∧ F'.ncard = m
  have hQ : ∃ m, Q m := ⟨F.ncard, F, Set.Subset.rfl, hPF, rfl⟩
  obtain ⟨F', hF'sub, hPF', hcard⟩ := Nat.find_spec hQ
  refine ⟨F', hF'sub, hPF', fun G hPG hGF' ↦ ?_⟩
  by_contra hnot
  have hssub : G ⊂ F' := ⟨hGF', hnot⟩
  have hlt : G.ncard < Nat.find hQ := hcard ▸ Set.ncard_lt_ncard hssub (hF.subset hF'sub)
  exact Nat.find_min hQ hlt ⟨G, hGF'.trans hF'sub, hPG, rfl⟩

private lemma mem_tail_of_mem_pathArcSet_cons {z : V} {ts : List V} {p : V × V}
    (hp : p ∈ pathArcSet (z :: ts)) : p.2 ∈ ts := by
  induction ts generalizing z with
  | nil => simp at hp
  | cons w ws ih =>
    rcases Set.mem_insert_iff.mp hp with rfl | hrest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem w (ih hrest)

/-- Walk-bypass lemma along a directed cycle `C`: if `(u, v) ∈ cycleArcSet C` and `C` is a directed
cycle in `D`, then `v` reaches `u` in `deleteArcs D {(u, v)}`. -/
theorem reflTransGen_deleteArcs_of_mem_cycleArcSet {D : Digraph V}
    {C : List V} (hC : D.IsDirectedCycle C) {u v : V} (he : (u, v) ∈ cycleArcSet C) :
    ReflTransGen (deleteArcs D {(u, v)}).Adj v u := by
  classical
  have hvC : v ∈ C := (mem_of_mem_cycleArcSet he).2
  let R := C.rotate (C.idxOf v)
  have hR : D.IsDirectedCycle R := hC.rotate (C.idxOf v)
  have hRhead : R.head hR.ne_nil = v := head_rotate_idxOf hvC hR.ne_nil
  have heR : (u, v) ∈ cycleArcSet R := (cycleArcSet_rotate C (C.idxOf v)).symm ▸ he
  have hnot_path : (u, v) ∉ pathArcSet R := by
    cases hR_eq : R with
    | nil => exact absurd hR_eq hR.ne_nil
    | cons a tail =>
      have ha : a = v := by simpa [hR_eq] using hRhead
      subst ha
      exact fun hp ↦ (List.nodup_cons.mp (hR_eq ▸ hR.nodup)).1 (mem_tail_of_mem_pathArcSet_cons hp)
  have hu_last : u = R.getLast hR.ne_nil := by
    rw [cycleArcSet_of_ne_nil hR.ne_nil] at heR
    exact (Prod.mk.inj (heR.resolve_right hnot_path)).1
  have hch_del : R.IsChain (deleteArcs D {(u, v)}).Adj := by
    rw [isChain_iff_pathArcSet_subset]
    intro p hp
    exact ⟨(isChain_iff_pathArcSet_subset.mp hR.isChain) hp,
      fun hp' ↦ hnot_path (hp' ▸ hp)⟩
  have hvR : v ∈ R := hRhead ▸ List.head_mem hR.ne_nil
  obtain ⟨_, h2⟩ := reflTransGen_of_isChain_mem hR.ne_nil hch_del hvR
  rwa [← hu_last] at h2

/-- Key forward step of `\label{lem:minimal_equivalence}` (`main.tex:522`): any inclusion-wise
minimal deletion `$S$-feedback arc set` `F` of a loopless digraph `D` is also a reversal
`$S$-feedback arc set`. -/
theorem isSFeedbackArcSetRev_of_minimal_isSFeedbackArcSet {D : Digraph V} (hD : D.IsLoopless)
    {S : Set V} {F : Set (V × V)} (hmin : Minimal (IsSFeedbackArcSet D S) F) :
    IsSFeedbackArcSetRev D S F := by
  refine ⟨hmin.prop.1, ?_⟩
  have hex_bypass : ∀ x y, (x, y) ∈ F → TransGen (deleteArcs D F).Adj y x := by
    intro x y hxy
    have hnot : ¬ IsSFeedbackArcSet D S (F \ {(x, y)}) := by
      intro hF'
      have hle := hmin.2 hF' Set.sdiff_subset
      exact (hle hxy).2 rfl
    rw [isSFeedbackArcSet_iff, not_and] at hnot
    have hnot_acyc := hnot (Set.sdiff_subset.trans hmin.prop.1)
    rw [isSAcyclic_iff, not_not] at hnot_acyc
    obtain ⟨C, hC, s, hsS, hsC⟩ := hnot_acyc
    have hxyC : (x, y) ∈ cycleArcSet C := by
      by_contra hnC
      have hC_delF : (deleteArcs D F).IsDirectedCycle C := by
        rw [isDirectedCycle_iff_cycleArcSet_subset] at hC ⊢
        refine ⟨hC.1, hC.2.1, fun p hp ↦ ?_⟩
        have hp' := hC.2.2 hp
        exact ⟨hp'.1, fun hpF ↦ hp'.2 ⟨hpF, fun hpeq ↦ hnC (hpeq ▸ hp)⟩⟩
      exact hmin.prop.2 ⟨C, hC_delF, s, hsS, hsC⟩
    have hdel_eq : deleteArcs (deleteArcs D (F \ {(x, y)})) {(x, y)} = deleteArcs D F := by
      ext a b
      simp only [deleteArcs_adj, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun hF ↦ h2 ⟨hF, h3⟩⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun ⟨hF, _⟩ ↦ h2 hF⟩, fun heq ↦ h2 (heq ▸ hxy)⟩⟩
    have hrefl := reflTransGen_deleteArcs_of_mem_cycleArcSet hC hxyC
    rw [hdel_eq] at hrefl
    have hyx_ne : x ≠ y := fun h ↦ hD x (h ▸ hmin.prop.1 hxy)
    exact (reflTransGen_iff_eq_or_transGen.mp hrefl).resolve_left hyx_ne
  rw [isSAcyclic_iff_forall_not_transGen]
  intro s₀ hs₀ htr
  have hpos_walk : ∀ {a b : V}, TransGen (reverseArcs D F).Adj a b →
      TransGen (deleteArcs D F).Adj a b := by
    intro a b hab
    induction hab with
    | single hxy =>
      simp only [reverseArcs_adj] at hxy
      exact hxy.1.elim (fun hxD ↦ .single ⟨hxD, hxy.2⟩) (fun hyxF ↦ hex_bypass _ _ hyxF)
    | tail _ hyz ih =>
      simp only [reverseArcs_adj] at hyz
      exact hyz.1.elim (fun hyD ↦ ih.tail ⟨hyD, hyz.2⟩) (fun hzyF ↦ ih.trans (hex_bypass _ _ hzyF))
  exact (isSAcyclic_iff_forall_not_transGen.mp hmin.prop.2) s₀ hs₀ (hpos_walk htr)

/-- **Minimal Deletion-vs-Reversal Equivalence** (`\label{lem:minimal_equivalence}`,
`main.tex:513-516`):
For any loopless digraph `D` (in particular any tournament `T`), vertex subset `S ⊆ V`, and finite
arc set `F ⊆ D.arcSet`, `F` is an inclusion-wise minimal solution for `Subset-FAST` if and only if
`F` is an inclusion-wise minimal solution for `Subset-FAST-Rev`. -/
theorem minimal_isSFeedbackArcSet_iff_minimal_rev {D : Digraph V} (hD : D.IsLoopless)
    {S : Set V} {F : Set (V × V)} (hF_fin : F.Finite) :
    Minimal (IsSFeedbackArcSet D S) F ↔ Minimal (IsSFeedbackArcSetRev D S) F := by
  refine ⟨fun hmin ↦ ⟨isSFeedbackArcSetRev_of_minimal_isSFeedbackArcSet hD hmin,
    fun F' hF' hsub ↦ hmin.2 hF'.to_isSFeedbackArcSet hsub⟩,
    fun hmin ↦ ⟨hmin.prop.to_isSFeedbackArcSet, fun F' hF' hsub ↦ ?_⟩⟩
  obtain ⟨F'', hF''sub, hF''min⟩ := exists_minimal_subset_of_finite (hF_fin.subset hsub) hF'
  have hF''rev := isSFeedbackArcSetRev_of_minimal_isSFeedbackArcSet hD hF''min
  exact (hmin.2 hF''rev (hF''sub.trans hsub)).trans hF''sub

/-- Specialization of `\label{lem:minimal_equivalence}` to tournaments on finite vertex types
without an explicit `F.Finite` binder. -/
theorem IsTournament.minimal_isSFeedbackArcSet_iff [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S : Set V} {F : Set (V × V)} :
    Minimal (IsSFeedbackArcSet T S) F ↔ Minimal (IsSFeedbackArcSetRev T S) F :=
  minimal_isSFeedbackArcSet_iff_minimal_rev hT.isLoopless (Set.toFinite F)

/-- Decision equivalence between `Subset-FAST` and `Subset-FAST-Rev` (`main.tex:529`). -/
theorem isSubsetFASTYes_iff_isSubsetFASTRevYes {D : Digraph V} (hD : D.IsLoopless)
    {S : Set V} {k : ℤ} : IsSubsetFASTYes D S k ↔ IsSubsetFASTRevYes D S k := by
  refine ⟨fun ⟨F, hFfin, hcard, hF⟩ ↦ ?_, fun ⟨F, hFfin, hcard, hF⟩ ↦
    ⟨F, hFfin, hcard, hF.to_isSFeedbackArcSet⟩⟩
  obtain ⟨F', hF'sub, hF'min⟩ := exists_minimal_subset_of_finite hFfin hF
  have hle : F'.ncard ≤ F.ncard := Set.ncard_le_ncard hF'sub hFfin
  exact ⟨F', hFfin.subset hF'sub, by omega,
    isSFeedbackArcSetRev_of_minimal_isSFeedbackArcSet hD hF'min⟩

/-- Minimum solution size equality between deletion and reversal on finite loopless digraphs. -/
theorem sfas_eq_sInf_rev [Finite V] {D : Digraph V} (hD : D.IsLoopless) (S : Set V) :
    sfas D S = sInf {m : ℕ | ∃ F : Set (V × V), F.ncard = m ∧ IsSFeedbackArcSetRev D S F} := by
  obtain ⟨F₀, hcard₀, hF₀⟩ := exists_isSFeedbackArcSet_ncard_eq_sfas D S
  obtain ⟨F₁, hF₁sub, hF₁min⟩ := exists_minimal_subset_of_finite (Set.toFinite F₀) hF₀
  have hF₁rev := isSFeedbackArcSetRev_of_minimal_isSFeedbackArcSet hD hF₁min
  have hne : {m : ℕ | ∃ F : Set (V × V), F.ncard = m ∧ IsSFeedbackArcSetRev D S F}.Nonempty :=
    ⟨F₁.ncard, F₁, rfl, hF₁rev⟩
  apply le_antisymm
  · obtain ⟨F₂, hcard₂, hF₂rev⟩ := Nat.sInf_mem hne
    exact hcard₂ ▸ sfas_le_of_isSFeedbackArcSet hF₂rev.to_isSFeedbackArcSet
  · exact le_trans (Nat.sInf_le ⟨F₁, rfl, hF₁rev⟩)
      (hcard₀ ▸ Set.ncard_le_ncard hF₁sub (Set.toFinite F₀))

theorem isSubsetFASTRevYes_iff_sfas_le [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {S : Set V} {k : ℤ} : IsSubsetFASTRevYes D S k ↔ (sfas D S : ℤ) ≤ k :=
  (isSubsetFASTYes_iff_isSubsetFASTRevYes hD).symm.trans isSubsetFASTYes_iff_sfas_le

/-- **`$S$-Topological Ordering`** (`\label{def:ordered_part}`, `main.tex:536-545`):
An `$S$-topological ordering` of a digraph `T` with respect to `S ⊆ V` is an ordered partition
`V₀ ⊎ V₁ ⊎ ⋯ ⊎ V_{ℓ-1}` of `V` such that:
- (i) for every `s ∈ S`, some part `V_i = {s}` is a singleton;
- (ii) every part `V_i` is a maximal strongly connected component of `T`;
- (iii) for all `i < j`, `u ∈ V_i`, and `v ∈ V_j`, `(u, v)` is a directed arc of `T`. -/
@[ext]
structure STopologicalOrdering (T : Digraph V) (S : Set V) where
  /-- Number of parts `ℓ` in the ordered partition. -/
  length : ℕ
  /-- Indexed parts `V_0, …, V_{length - 1}` of `V`. -/
  part : Fin length → Set V
  /-- Distinct parts are disjoint. -/
  pairwise_disjoint : Pairwise (fun i j ↦ Disjoint (part i) (part j))
  /-- The parts cover `V`. -/
  iUnion_part : (⋃ i, part i) = Set.univ
  /-- Condition (i): every terminal `s ∈ S` forms a singleton part. -/
  singleton_of_mem : ∀ s ∈ S, ∃ i : Fin length, part i = {s}
  /-- Condition (ii): every part is the vertex set of a strongly connected component of `T`. -/
  is_scc : ∀ i : Fin length, ∃ C : T.SCC, part i = C.carrier
  /-- Condition (iii): every arc between `V_i` and `V_j` (`i < j`) goes from `V_i` to `V_j`. -/
  adj_of_lt : ∀ ⦃i j : Fin length⦄, i < j → ∀ ⦃u v : V⦄, u ∈ part i → v ∈ part j → T.Adj u v

/-- Unique part index of `v : V` in `ord : STopologicalOrdering T S`. -/
noncomputable def STopologicalOrdering.idx {T : Digraph V} {S : Set V}
    (ord : STopologicalOrdering T S) (v : V) : Fin ord.length :=
  Classical.choose (Set.mem_iUnion.mp (ord.iUnion_part.symm ▸ Set.mem_univ v))

theorem STopologicalOrdering.mem_part_idx {T : Digraph V} {S : Set V}
    (ord : STopologicalOrdering T S) (v : V) : v ∈ ord.part (ord.idx v) :=
  Classical.choose_spec (Set.mem_iUnion.mp (ord.iUnion_part.symm ▸ Set.mem_univ v))

theorem STopologicalOrdering.idx_eq_iff {T : Digraph V} {S : Set V}
    (ord : STopologicalOrdering T S) {v : V} {i : Fin ord.length} :
    ord.idx v = i ↔ v ∈ ord.part i := by
  refine ⟨fun h ↦ h ▸ ord.mem_part_idx v, fun hv ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (ord.pairwise_disjoint hne) (ord.mem_part_idx v) hv

theorem STopologicalOrdering.part_idx_of_mem_S {T : Digraph V} {S : Set V}
    (ord : STopologicalOrdering T S) {s : V} (hs : s ∈ S) : ord.part (ord.idx s) = {s} := by
  obtain ⟨i, hi⟩ := ord.singleton_of_mem s hs
  have hidx : ord.idx s = i := ord.idx_eq_iff.mpr (hi ▸ Set.mem_singleton s)
  rw [hidx, hi]

theorem STopologicalOrdering.idx_le_of_adj {T : Digraph V} (hT : T.IsOriented) {S : Set V}
    (ord : STopologicalOrdering T S) {u v : V} (huv : T.Adj u v) : ord.idx u ≤ ord.idx v := by
  by_contra hlt
  have hgt : ord.idx v < ord.idx u := lt_of_not_ge hlt
  exact hT.not_adj_symm huv (ord.adj_of_lt hgt (ord.mem_part_idx v) (ord.mem_part_idx u))

theorem STopologicalOrdering.idx_lt_of_adj_of_mem_left {T : Digraph V} (hT : T.IsOriented)
    {S : Set V} (ord : STopologicalOrdering T S) {s v : V} (hs : s ∈ S) (hsv : T.Adj s v) :
    ord.idx s < ord.idx v := by
  refine lt_of_le_of_ne (ord.idx_le_of_adj hT hsv) fun heq ↦ ?_
  have hv : v ∈ ord.part (ord.idx s) := heq ▸ ord.mem_part_idx v
  rw [ord.part_idx_of_mem_S hs, Set.mem_singleton_iff] at hv
  exact hT.isLoopless s (hv ▸ hsv)

theorem STopologicalOrdering.idx_lt_of_adj_of_mem_right {T : Digraph V} (hT : T.IsOriented)
    {S : Set V} (ord : STopologicalOrdering T S) {u s : V} (hs : s ∈ S) (hus : T.Adj u s) :
    ord.idx u < ord.idx s := by
  refine lt_of_le_of_ne (ord.idx_le_of_adj hT hus) fun heq ↦ ?_
  have hu : u ∈ ord.part (ord.idx s) := heq.symm ▸ ord.mem_part_idx u
  rw [ord.part_idx_of_mem_S hs, Set.mem_singleton_iff] at hu
  exact hT.isLoopless s (hu ▸ hus)

/-- The condensation digraph `T.condensation` of a tournament `T` is an acyclic tournament. -/
theorem IsTournament.isTournament_condensation {T : Digraph V} (hT : T.IsTournament) :
    T.condensation.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨T.isAcyclic_condensation.isLoopless, fun C₁ C₂ hne ↦ ?_⟩
  refine ⟨T.isAcyclic_condensation.isOriented.not_adj_symm, fun hn21 ↦ ?_⟩
  obtain ⟨u, hu⟩ := Digraph.SCC.carrier_nonempty C₁
  obtain ⟨v, hv⟩ := Digraph.SCC.carrier_nonempty C₂
  have huv_ne : u ≠ v := fun h ↦ hne (hu.symm.trans (h ▸ hv))
  have hSCC_ne : T.toSCC u ≠ T.toSCC v := fun h ↦ hne (hu.symm.trans (h.trans hv))
  rcases hT.adj_or_adj huv_ne with huv | hvu
  · rw [← hu, ← hv]
    exact ⟨hSCC_ne, u, v, rfl, rfl, huv⟩
  · exfalso
    apply hn21
    rw [← hv, ← hu]
    exact ⟨hSCC_ne.symm, v, u, rfl, rfl, hvu⟩

/-- Between distinct SCCs `C₁ ≠ C₂` of a tournament `T`, if `T.condensation.Adj C₁ C₂`, then every
vertex of `C₁` has a directed arc to every vertex of `C₂` (`main.tex:557`). -/
theorem IsTournament.adj_of_condensation_adj {T : Digraph V} (hT : T.IsTournament)
    {C₁ C₂ : T.SCC} (h12 : T.condensation.Adj C₁ C₂) {u v : V}
    (hu : u ∈ C₁.carrier) (hv : v ∈ C₂.carrier) : T.Adj u v := by
  have hne : C₁ ≠ C₂ := h12.1
  have huv_ne : u ≠ v := fun h ↦ hne (hu.symm.trans (h ▸ hv))
  rcases hT.adj_or_adj huv_ne with huv | hvu
  · exact huv
  · exfalso
    have h21 : T.condensation.Adj C₂ C₁ := ⟨hne.symm, v, u, hv, hu, hvu⟩
    exact T.isAcyclic_condensation.isOriented.not_adj_symm h12 h21

/-- **Existence of `$S$-Topological Ordering`** (`\label{obs:ordering}`, `main.tex:550-552`):
A finite tournament `T` admits an `$S$-topological ordering` with respect to `S` if and only if `T`
does not contain any `$S$-triangle`. -/
theorem nonempty_sTopologicalOrdering_iff [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} : Nonempty (STopologicalOrdering T S) ↔ ¬ ∃ Δ : Set V, IsSTriangle T S Δ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype T.SCC := Quotient.fintype _
  constructor
  · rintro ⟨ord⟩ ⟨_, ⟨⟨a, b, c, _, _, _, rfl, h1, h2, h3⟩, s, hsΔ, hsS⟩⟩
    rcases hsΔ with rfl | rfl | rfl
    · have hlt1 : ord.idx s < ord.idx b := ord.idx_lt_of_adj_of_mem_left hT.isOriented hsS h1
      have hle2 : ord.idx b ≤ ord.idx c := ord.idx_le_of_adj hT.isOriented h2
      have hlt3 : ord.idx c < ord.idx s := ord.idx_lt_of_adj_of_mem_right hT.isOriented hsS h3
      exact lt_irrefl _ ((hlt1.trans_le hle2).trans hlt3)
    · have hlt1 : ord.idx s < ord.idx c := ord.idx_lt_of_adj_of_mem_left hT.isOriented hsS h2
      have hle2 : ord.idx c ≤ ord.idx a := ord.idx_le_of_adj hT.isOriented h3
      have hlt3 : ord.idx a < ord.idx s := ord.idx_lt_of_adj_of_mem_right hT.isOriented hsS h1
      exact lt_irrefl _ ((hlt1.trans_le hle2).trans hlt3)
    · have hlt1 : ord.idx s < ord.idx a := ord.idx_lt_of_adj_of_mem_left hT.isOriented hsS h3
      have hle2 : ord.idx a ≤ ord.idx b := ord.idx_le_of_adj hT.isOriented h1
      have hlt3 : ord.idx b < ord.idx s := ord.idx_lt_of_adj_of_mem_right hT.isOriented hsS h2
      exact lt_irrefl _ ((hlt1.trans_le hle2).trans hlt3)
  · intro hno
    have hacyc_S : IsSAcyclic T S := (isSAcyclic_iff_not_exists_isSTriangle hT).mpr hno
    obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp T.isAcyclic_condensation
    refine ⟨{
      length := Fintype.card T.SCC
      part := fun i ↦ Digraph.SCC.carrier (e.symm i)
      pairwise_disjoint := fun i j hij ↦
        Digraph.SCC.disjoint_carrier_of_ne (e.symm.injective.ne hij)
      iUnion_part := by
        ext v
        simp only [Set.mem_iUnion, Digraph.SCC.mem_carrier, Set.mem_univ, iff_true]
        exact ⟨e (T.toSCC v), by simp⟩
      singleton_of_mem := fun s hs ↦ by
        refine ⟨e (T.toSCC s), ?_⟩
        simp only [Equiv.symm_apply_apply]
        ext x
        simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
        refine ⟨fun hxs ↦ ?_, fun h ↦ h ▸ rfl⟩
        by_contra hne
        obtain ⟨hsx, hxs'⟩ := Digraph.toSCC_eq_iff.mp hxs.symm
        have hpos1 : TransGen T.Adj s x :=
          (reflTransGen_iff_eq_or_transGen.mp hsx).resolve_left hne
        have hpos2 : TransGen T.Adj x s :=
          (reflTransGen_iff_eq_or_transGen.mp hxs').resolve_left (Ne.symm hne)
        exact (isSAcyclic_iff_forall_not_transGen.mp hacyc_S) s hs (hpos1.trans hpos2)
      is_scc := fun i ↦ ⟨e.symm i, rfl⟩
      adj_of_lt := fun i j hij u v hu hv ↦ by
        have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hij.ne
        have hcond : T.condensation.Adj (e.symm i) (e.symm j) := by
          rcases (IsTournament.isTournament_condensation hT).adj_or_adj hne with h12 | h21
          · exact h12
          · exfalso
            have hlt' := he h21
            simp only [Equiv.apply_symm_apply] at hlt'
            exact lt_asymm hij hlt'
        exact IsTournament.adj_of_condensation_adj hT hcond hu hv
    }⟩

/-- Any strictly monotone bijection on `Fin n` is the identity. -/
private lemma fin_equiv_eq_id_of_strictMono {n : ℕ} (φ : Fin n ≃ Fin n) (hmono : StrictMono φ)
    (i : Fin n) : φ i = i := by
  have hge : ∀ {m : ℕ} (ψ : Fin m ≃ Fin m), StrictMono ψ → ∀ k (hk : k < m),
      k ≤ (ψ ⟨k, hk⟩).val := by
    intro m ψ hψ k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have hlt : (ψ ⟨k, hk'⟩).val < (ψ ⟨k + 1, hk⟩).val := hψ (Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hk') hlt)
  have hmono_symm : StrictMono φ.symm := fun a b hab ↦
    lt_of_not_ge fun hba ↦ not_le_of_gt hab (by simpa using hmono.monotone hba)
  apply Fin.ext
  apply le_antisymm
  · have h := hge φ.symm hmono_symm (φ i).val (φ i).isLt
    simpa using h
  · exact hge φ hmono i.val i.isLt

/-- Canonical uniqueness of `STopologicalOrdering` (`main.tex:559`): every tournament `T` has at
most one `$S$-topological ordering` with respect to `S`. -/
theorem STopologicalOrdering.subsingleton {T : Digraph V} (hT : T.IsTournament) {S : Set V} :
    Subsingleton (STopologicalOrdering T S) := by
  refine ⟨fun ord₁ ord₂ ↦ ?_⟩
  classical
  choose c₁ hc₁ using ord₁.is_scc
  choose c₂ hc₂ using ord₂.is_scc
  have hbij₁ : Function.Bijective c₁ := by
    refine ⟨fun i j hij ↦ ?_, fun C ↦ ?_⟩
    · by_contra hne
      obtain ⟨v, hv⟩ := Digraph.SCC.carrier_nonempty (c₁ i)
      exact Set.disjoint_left.mp (ord₁.pairwise_disjoint hne) (hc₁ i ▸ hv) (hc₁ j ▸ hij ▸ hv)
    · obtain ⟨v, hv⟩ := Digraph.SCC.carrier_nonempty C
      have hv1 : v ∈ (c₁ (ord₁.idx v)).carrier := hc₁ _ ▸ ord₁.mem_part_idx v
      exact ⟨ord₁.idx v, hv1.symm.trans hv⟩
  have hbij₂ : Function.Bijective c₂ := by
    refine ⟨fun i j hij ↦ ?_, fun C ↦ ?_⟩
    · by_contra hne
      obtain ⟨v, hv⟩ := Digraph.SCC.carrier_nonempty (c₂ i)
      exact Set.disjoint_left.mp (ord₂.pairwise_disjoint hne) (hc₂ i ▸ hv) (hc₂ j ▸ hij ▸ hv)
    · obtain ⟨v, hv⟩ := Digraph.SCC.carrier_nonempty C
      have hv2 : v ∈ (c₂ (ord₂.idx v)).carrier := hc₂ _ ▸ ord₂.mem_part_idx v
      exact ⟨ord₂.idx v, hv2.symm.trans hv⟩
  let φ : Fin ord₁.length ≃ Fin ord₂.length :=
    (Equiv.ofBijective c₁ hbij₁).trans (Equiv.ofBijective c₂ hbij₂).symm
  have hlen : ord₁.length = ord₂.length :=
    Fintype.card_fin ord₁.length ▸ Fintype.card_fin ord₂.length ▸ Fintype.card_congr φ
  have hmono : StrictMono φ := by
    intro i j hij
    obtain ⟨u, hu⟩ := Digraph.SCC.carrier_nonempty (c₁ i)
    obtain ⟨v, hv⟩ := Digraph.SCC.carrier_nonempty (c₁ j)
    have huv : T.Adj u v := ord₁.adj_of_lt hij (hc₁ i ▸ hu) (hc₁ j ▸ hv)
    have hc_eq₁ : c₂ (φ i) = c₁ i := Equiv.ofBijective_apply_symm_apply c₂ hbij₂ (c₁ i)
    have hc_eq₂ : c₂ (φ j) = c₁ j := Equiv.ofBijective_apply_symm_apply c₂ hbij₂ (c₁ j)
    have hu' : u ∈ ord₂.part (φ i) := hc₂ (φ i) ▸ hc_eq₁ ▸ hu
    have hv' : v ∈ ord₂.part (φ j) := hc₂ (φ j) ▸ hc_eq₂ ▸ hv
    have hle : φ i ≤ φ j := by
      have hidx_u : ord₂.idx u = φ i := ord₂.idx_eq_iff.mpr hu'
      have hidx_v : ord₂.idx v = φ j := ord₂.idx_eq_iff.mpr hv'
      rw [← hidx_u, ← hidx_v]
      exact ord₂.idx_le_of_adj hT.isOriented huv
    exact lt_of_le_of_ne hle (φ.injective.ne hij.ne)
  have hpart_eq : ∀ i : Fin ord₁.length, ord₂.part (φ i) = ord₁.part i := fun i ↦ by
    have hc_eq : c₂ (φ i) = c₁ i := Equiv.ofBijective_apply_symm_apply c₂ hbij₂ (c₁ i)
    exact (hc₂ (φ i)).trans ((congrArg Digraph.SCC.carrier hc_eq).trans (hc₁ i).symm)
  cases ord₁ with
  | mk l₁ p₁ _ _ _ _ _ =>
    cases ord₂ with
    | mk l₂ p₂ _ _ _ _ _ =>
      simp only at hlen
      subst hlen
      congr
      funext i
      have hi : φ i = i := fin_equiv_eq_id_of_strictMono φ hmono i
      exact (hi ▸ hpart_eq i).symm

/-- Computable reachability closure on `Finset V`. -/
def reachSet [Fintype V] [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj] (u : V) :
    Finset V :=
  (fun X : Finset V ↦ X ∪ Finset.univ.filter fun y ↦ ∃ x ∈ X, T.Adj x y)^[Fintype.card V] {u}

theorem mem_reachSet_iff [Fintype V] [DecidableEq V] {T : Digraph V} [DecidableRel T.Adj]
    {u v : V} : v ∈ reachSet T u ↔ ReflTransGen T.Adj u v := by
  let step : Finset V → Finset V := fun X ↦ X ∪ Finset.univ.filter fun y ↦ ∃ x ∈ X, T.Adj x y
  have hsub : ∀ X, X ⊆ step X := fun X ↦ Finset.subset_union_left
  have hsound : ∀ n w, w ∈ step^[n] {u} → ReflTransGen T.Adj u w := by
    intro n
    induction n with
    | zero =>
      intro w hw
      rw [Function.iterate_zero_apply, Finset.mem_singleton] at hw
      exact hw ▸ .refl
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply'] at hw
      rcases Finset.mem_union.mp hw with hw' | hw'
      · exact ih w hw'
      · obtain ⟨_, x, hx, hxw⟩ := Finset.mem_filter.mp hw'
        exact (ih x hx).tail hxw
  refine ⟨hsound (Fintype.card V) v, fun huv ↦ ?_⟩
  obtain ⟨P, hP, hhead, hlast⟩ := exists_isDirectedPathFromTo_of_reflTransGen huv
  have hlen : P.length ≤ Fintype.card V := hP.nodup.length_le_card
  have hmem_idx : ∀ (i : ℕ) (hi : i < P.length), P[i]'hi ∈ step^[i] {u} := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 : P[0]'hi = u := by
        cases P with
        | nil => simp at hi
        | cons x xs => simpa using hhead
      simp [h0]
    | succ i ih =>
      intro hi
      have hi' : i < P.length := Nat.lt_of_succ_lt hi
      have hadj : T.Adj (P[i]'hi') (P[i + 1]'hi) := List.IsChain.getElem hP.isChain i hi
      rw [Function.iterate_succ_apply']
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P[i]'hi', ih hi', hadj⟩)
  have hmono : ∀ a b, a ≤ b → step^[a] {u} ⊆ step^[b] {u} := by
    intro a b hab
    induction hab with
    | refl => exact Finset.Subset.rfl
    | @step m _ ihm =>
      exact ihm.trans (by rw [Function.iterate_succ_apply']; exact hsub _)
  have hpos : 0 < P.length := hP.length_pos
  have hv_last : P[P.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = v := by
    have := Option.some.inj ((List.getLast?_eq_some_getLast hP.ne_nil).symm.trans hlast)
    rwa [List.getLast_eq_getElem] at this
  exact hmono (P.length - 1) (Fintype.card V) (by omega)
    (hv_last ▸ hmem_idx (P.length - 1) (Nat.sub_lt hpos Nat.one_pos))

/-- Computable polynomial-time construction of the `$S$-topological ordering`
(`\label{obs:ordering}`, `main.tex:550-560`): chooses the minimum representative of each SCC under
`[LinearOrder V]` and sorts SCCs by strictly increasing condensation in-degree. -/
def computeSTopologicalOrdering [Fintype V] [LinearOrder V] (T : Digraph V)
    [DecidableRel T.Adj] : List (Finset V) :=
  let sccOf : V → Finset V := fun u ↦ Finset.univ.filter fun v ↦
    v ∈ reachSet T u ∧ u ∈ reachSet T v
  let isRep : V → Prop := fun u ↦ ∀ v ∈ sccOf u, u ≤ v
  let reps : Finset V := Finset.univ.filter isRep
  let rankRep : V → ℕ := fun r ↦
    (reps.filter fun r' ↦ r' ≠ r ∧ T.Adj r' r).card
  ((List.range reps.card).flatMap fun k ↦
    (reps.filter fun r ↦ rankRep r = k).sort (· ≤ ·)).map sccOf

/-- Correctness of the computable `computeSTopologicalOrdering` algorithm (`\label{obs:ordering}`,
`main.tex:550-560`). -/
theorem computeSTopologicalOrdering_spec [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V}
    (hno : ¬ ∃ Δ : Set V, IsSTriangle T S Δ) :
    let parts := computeSTopologicalOrdering T
    parts.Nodup ∧
      (∀ i j (hi : i < parts.length) (hj : j < parts.length), i < j →
        Disjoint (parts[i]'hi) (parts[j]'hj) ∧
        ∀ u ∈ parts[i]'hi, ∀ v ∈ parts[j]'hj, T.Adj u v) ∧
      (∀ v : V, ∃ C ∈ parts, v ∈ C) ∧
      (∀ s ∈ S, ∃ C ∈ parts, (C : Set V) = {s}) := by
  classical
  obtain ⟨ord⟩ := (nonempty_sTopologicalOrdering_iff hT (S := S)).mpr hno
  let sccOf : V → Finset V := fun u ↦ Finset.univ.filter fun v ↦
    v ∈ reachSet T u ∧ u ∈ reachSet T v
  let isRep : V → Prop := fun u ↦ ∀ v ∈ sccOf u, u ≤ v
  let reps : Finset V := Finset.univ.filter isRep
  let rankRep : V → ℕ := fun r ↦
    (reps.filter fun r' ↦ r' ≠ r ∧ T.Adj r' r).card
  have hsccOf_coe : ∀ u : V, (sccOf u : Set V) = (T.toSCC u).carrier := by
    intro u; ext v
    simp [sccOf, mem_reachSet_iff, Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, and_comm]
  choose cOrd hcOrd using ord.is_scc
  let partFin : Fin ord.length → Finset V := fun i ↦ (ord.part i).toFinset
  have hpartFin_coe : ∀ i, (partFin i : Set V) = ord.part i := fun i ↦ Set.coe_toFinset _
  have hpartFin_ne : ∀ i, (partFin i).Nonempty := fun i ↦ by
    obtain ⟨u, hu⟩ := Digraph.SCC.carrier_nonempty (cOrd i)
    exact ⟨u, Set.mem_toFinset.mpr (hcOrd i ▸ hu)⟩
  let repOf : Fin ord.length → V := fun i ↦ (partFin i).min' (hpartFin_ne i)
  have hrep_mem : ∀ i, repOf i ∈ partFin i := fun i ↦ Finset.min'_mem _ _
  have hscc_rep : ∀ i, sccOf (repOf i) = partFin i := fun i ↦ by
    apply Finset.coe_inj.mp
    rw [hsccOf_coe, hpartFin_coe, hcOrd]
    have hmem : repOf i ∈ (cOrd i).carrier := hcOrd i ▸ Set.mem_toFinset.mp (hrep_mem i)
    rw [← hmem]
  have hrep_inj : Function.Injective repOf := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (ord.pairwise_disjoint hne)
      (Set.mem_toFinset.mp (hrep_mem i)) (Set.mem_toFinset.mp (hij ▸ hrep_mem j))
  have hpartFin_inj : Function.Injective partFin := fun i j hij ↦
    hrep_inj (by simp only [repOf, hij])
  have hreps_eq : reps = Finset.univ.image repOf := by
    ext u
    simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hu
      refine ⟨ord.idx u, ?_⟩
      have hu_scc : sccOf u = partFin (ord.idx u) := by
        apply Finset.coe_inj.mp
        rw [hsccOf_coe, hpartFin_coe, hcOrd]
        have hm : u ∈ Digraph.SCC.carrier (cOrd (ord.idx u)) := hcOrd _ ▸ ord.mem_part_idx u
        rw [← Digraph.SCC.mem_carrier.mp hm]
      apply le_antisymm
      · exact Finset.min'_le (partFin (ord.idx u)) u (Set.mem_toFinset.mpr (ord.mem_part_idx u))
      · exact hu (repOf (ord.idx u)) (hu_scc ▸ hrep_mem (ord.idx u))
    · rintro ⟨i, rfl⟩ v hv
      rw [hscc_rep i] at hv
      exact Finset.min'_le _ v hv
  have hreps_card : reps.card = ord.length := by
    rw [hreps_eq, Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_fin]
  have hrank : ∀ i : Fin ord.length, rankRep (repOf i) = i.val := fun i ↦ by
    have hfilt : reps.filter (fun r' ↦ r' ≠ repOf i ∧ T.Adj r' (repOf i)) =
        (Finset.Iio i).image repOf := by
      ext r'
      simp only [hreps_eq, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_Iio]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨j, rfl⟩, hne, hadj⟩
        refine ⟨j, ?_, rfl⟩
        have hj_ne : j ≠ i := fun h ↦ hne (congrArg repOf h)
        have hidx_j : ord.idx (repOf j) = j :=
          ord.idx_eq_iff.mpr (Set.mem_toFinset.mp (hrep_mem j))
        have hidx_i : ord.idx (repOf i) = i :=
          ord.idx_eq_iff.mpr (Set.mem_toFinset.mp (hrep_mem i))
        exact lt_of_le_of_ne (hidx_j ▸ hidx_i ▸ ord.idx_le_of_adj hT.isOriented hadj) hj_ne
      · rintro ⟨j, hjlt, rfl⟩
        exact ⟨⟨j, rfl⟩, hrep_inj.ne hjlt.ne,
          ord.adj_of_lt hjlt (Set.mem_toFinset.mp (hrep_mem j))
            (Set.mem_toFinset.mp (hrep_mem i))⟩
    change (reps.filter _).card = i.val
    rw [hfilt, Finset.card_image_of_injective _ hrep_inj, Fin.card_Iio]
  have hbucket : ∀ i : Fin ord.length,
      (reps.filter fun r ↦ rankRep r = i.val).sort (· ≤ ·) = [repOf i] := fun i ↦ by
    have hsing : reps.filter (fun r ↦ rankRep r = i.val) = {repOf i} := by
      ext r
      simp only [hreps_eq, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      refine ⟨?_, fun h ↦ h ▸ ⟨⟨i, rfl⟩, hrank i⟩⟩
      rintro ⟨⟨j, rfl⟩, hj⟩
      rw [hrank j] at hj
      exact congrArg repOf (Fin.ext hj)
    rw [hsing, Finset.sort_singleton]
  have hflat_sing : ∀ L : List (Fin ord.length), L.flatMap (fun i ↦ [repOf i]) = L.map repOf := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hcomp_eq : computeSTopologicalOrdering T = List.ofFn partFin := by
    change (((List.range reps.card).flatMap fun k ↦
      (reps.filter fun r ↦ rankRep r = k).sort (· ≤ ·)).map sccOf) = List.ofFn partFin
    rw [hreps_card]
    have hrange : List.range ord.length =
        (List.finRange ord.length).map (fun i : Fin ord.length ↦ i.val) := by
      apply List.ext_getElem (by simp)
      intro k _ _; simp
    rw [hrange, List.flatMap_map]
    have hflat : ((List.finRange ord.length).flatMap fun i ↦
        (reps.filter fun r ↦ rankRep r = i.val).sort (· ≤ ·)) =
        (List.finRange ord.length).map repOf := by
      calc ((List.finRange ord.length).flatMap fun i ↦
            (reps.filter fun r ↦ rankRep r = i.val).sort (· ≤ ·))
          = (List.finRange ord.length).flatMap (fun i ↦ [repOf i]) :=
            List.flatMap_congr fun i _ ↦ hbucket i
        _ = (List.finRange ord.length).map repOf := hflat_sing _
    rw [hflat, List.map_map, List.ofFn_eq_map]
    exact List.map_congr_left fun i _ ↦ hscc_rep i
  dsimp only
  rw [hcomp_eq]
  refine ⟨List.nodup_ofFn.mpr hpartFin_inj, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    rw [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    refine ⟨Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      Set.disjoint_left.mp (ord.pairwise_disjoint (Fin.ne_of_lt hij))
        (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2),
      fun u hu v hv ↦ ord.adj_of_lt hij (Set.mem_toFinset.mp hu) (Set.mem_toFinset.mp hv)⟩
  · intro v
    exact ⟨partFin (ord.idx v), List.mem_ofFn.mpr ⟨ord.idx v, rfl⟩,
      Set.mem_toFinset.mpr (ord.mem_part_idx v)⟩
  · intro s hs
    obtain ⟨i, hi⟩ := ord.singleton_of_mem s hs
    exact ⟨partFin i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hpartFin_coe i).trans hi⟩

/-- Concrete non-vacuity witness on `Fin 4`: a 4-vertex tournament with a 3-cycle `{1, 2, 3}` on
non-terminals and terminal `0` beating `{1, 2, 3}` is `{0}`-acyclic (yet not globally acyclic) and
admits the unique 2-part `$S$-topological ordering` `[{0}, {1, 2, 3}]`. -/
theorem exists_fin_four_sTopologicalOrdering_witness :
    ∃ (T : Digraph (Fin 4)) (S : Set (Fin 4)),
      T.IsTournament ∧ S = {0} ∧ ¬ T.IsAcyclic ∧ IsSAcyclic T S ∧
      Nonempty (STopologicalOrdering T S) := by
  let T : Digraph (Fin 4) := {
    Adj u v := (u = 0 ∧ v ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  }
  have hT : T.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun u ↦ by fin_cases u <;> decide, fun u v ↦ by fin_cases u <;> fin_cases v <;> decide⟩
  have hnot_acyc : ¬ T.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro h
    have h12 : T.Adj 1 2 := by decide
    have h23 : T.Adj 2 3 := by decide
    have h31 : T.Adj 3 1 := by decide
    exact h 1 (((TransGen.single h12).tail h23).tail h31)
  have hSacyc : IsSAcyclic T {0} := by
    rw [isSAcyclic_iff_not_exists_isSTriangle hT]
    rintro ⟨Δ, ⟨u, v, w, _, _, _, rfl, h1, h2, h3⟩, x, hxΔ, hxS⟩
    rw [Set.mem_singleton_iff] at hxS; subst hxS
    have hno_in0 : ∀ z : Fin 4, ¬ T.Adj z 0 := fun z ↦ by fin_cases z <;> decide
    rcases hxΔ with h0 | h0 | h0
    · exact hno_in0 w (h0 ▸ h3)
    · exact hno_in0 u (h0 ▸ h1)
    · exact hno_in0 v (h0 ▸ h2)
  have hord : Nonempty (STopologicalOrdering T {0}) :=
    (nonempty_sTopologicalOrdering_iff hT).mpr
      ((isSAcyclic_iff_not_exists_isSTriangle hT).mp hSacyc)
  exact ⟨T, {0}, hT, rfl, hnot_acyc, hSacyc, hord⟩

end Section3

end Papers.arxiv_2503_07208
