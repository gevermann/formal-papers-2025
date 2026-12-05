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

public import PaperLib.Combinatorics.Digraph.FeedbackArcSet
public import Papers.arxiv_2503_07208.RelevantVertices

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part I): Terminal Reduction Rules, Safe Partitions, and Conflict $S$-Packings

This module formalizes Section 4.1 (*Quadratic Upper Bound on the Number of Terminals*,
`main.tex:604-688`) and the first part of Section 4.2 (*Linear Upper Bound on the Number of
Terminals*, `main.tex:690-829, 898-915`) of Jana, Kanesh, Kundu, Lokshtanov, and Saurabh
(`arXiv:2503.07208v1`) under standard Lean axioms:

1. **Terminal reduction rules RR1–RR4 and quadratic terminal bound**:
   `IsReducedSanity`, `sanity_check_sound`,
   `EveryTerminalInTriangle`, `triangle_free_vertex_sound`,
   `many_triangle_sound`, `no_instance_sound`, `IsReducedRR1To4`, and
   `ncard_terminals_le_of_isReducedRR1To4`.
2. **Ordered partitions, arc certificates, `$S$-safe` partitions, and RR5**:
   `forwardArcs`, `backwardArcs`, `IsSBackwardArc`, `OrderedPartition`, `externalArcs`,
   `internalArcs`, `externalBackwardArcs`, `externalForwardArcs`, `IsArcCertificate`,
   `IsCertifiedArcSet`, `IsSafePartition`, the additive `sfas` decomposition,
   and `safe_partition_sound`.
3. **Conflict `$S$-packings`, packing bounds, and vertex ordering construction**:
   `triangleArcs`, `packingVerts`, `packingArcs`, `IsArcDisjointSPacking`, `IsConflictSPacking`,
   `obs_cfno`, and the Conflict `$S$-packing` vertex ordering
   `conflictPackingOrderOfList` / `conflictPackingOrder` /
   `exists_linearOrder_sBackward_subset_packingArcs`.

## Main declarations

- `IsReducedSanity`, `sanity_check_sound`, `EveryTerminalInTriangle`, `triangle_free_vertex_sound`,
  `many_triangle_sound`, `no_instance_sound`, `IsReducedRR1To4`,
  `ncard_terminals_le_of_isReducedRR1To4`
- `IsSBackwardArc`, `OrderedPartition`, `externalArcs`, `internalArcs`, `externalBackwardArcs`,
  `externalForwardArcs`, `IsArcCertificate`, `IsCertifiedArcSet`, `IsSafePartition`
- `sfas_ofArcSet_externalArcs_eq_ncard`, `sfas_eq_internal_add_external_of_isSafePartition`,
  `exists_min_sfas_superset_externalBackwardArcs`, `safe_partition_sound`
- `IsConflictSPacking`, `packingVerts`, `packingArcs`, `obs_cfno`, `conflictPackingOrder`,
  `exists_linearOrder_sBackward_subset_packingArcs`

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 588–829, 898–915):
  `\label{redrule:sanity_check}`, `\label{lem:conpack}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_07208

open Finset Function Relation

/-! ### 1. Section 4.1: Reduction Rules RR1–RR4 and Quadratic Terminal Bound -/

section QuadraticTerminalBound
variable {V : Type*}

/-- Reducedness with respect to the Sanity Check rule (`\label{redrule:sanity_check}`,
`main.tex:608-611`): `1 ≤ k`, since budgets `k ≤ 0` are resolved directly by RR1. -/
def IsReducedSanity (k : ℤ) : Prop := 1 ≤ k
lemma isReducedSanity_def (k : ℤ) : IsReducedSanity k = (1 ≤ k) := rfl
@[simp, grind =] theorem isReducedSanity_iff {k : ℤ} : IsReducedSanity k ↔ 1 ≤ k := .rfl

/-- At budget `k = 0`, a tournament `(T, S, 0)` is a Yes-instance of `Subset-FAST-Rev` if and only
if `T` contains no `$S$-triangle` (`\label{redrule:sanity_check}`, `main.tex:608-611`). -/
theorem sanity_check_zero_sound {T : Digraph V} (hT : T.IsTournament) {S : Set V} :
    IsSubsetFASTRevYes T S 0 ↔ ¬ ∃ Δ : Set V, IsSTriangle T S Δ := by
  refine ⟨fun ⟨F, hFfin, hcard, _, hacyc⟩ ↦ ?_, fun hno ↦ ?_⟩
  · have hF0 : F = ∅ :=
      (Set.ncard_eq_zero (s := F) hFfin).mp (Nat.eq_zero_of_le_zero (by omega))
    subst hF0; rw [reverseArcs_empty] at hacyc
    exact (isSAcyclic_iff_not_exists_isSTriangle hT).mp hacyc
  · refine ⟨∅, Set.finite_empty, by simp, Set.empty_subset _, ?_⟩
    rw [reverseArcs_empty]; exact (isSAcyclic_iff_not_exists_isSTriangle hT).mpr hno

/-- Soundness of Reduction Rule 1 (`\label{redrule:sanity_check}`, `main.tex:608-611`): for `k ≤ 0`
on a tournament `T`, `(T, S, k)` is a Yes-instance if and only if `k = 0` and `T` has no
`$S$-triangle`. -/
theorem sanity_check_sound {T : Digraph V} (hT : T.IsTournament) {S : Set V} {k : ℤ} (hk : k ≤ 0) :
    IsSubsetFASTRevYes T S k ↔ k = 0 ∧ ¬ ∃ Δ : Set V, IsSTriangle T S Δ := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · exact ⟨fun hyes ↦ (not_isSubsetFASTRevYes_of_neg hlt hyes).elim, fun ⟨h0, _⟩ ↦ by omega⟩
  · simpa using sanity_check_zero_sound hT

/-- Reducedness with respect to Irrelevant Vertex Rule 1 (`\label{redrule:triangle_free_vertex}`,
`main.tex:615-617`): every terminal `s ∈ S` participates in at least one cyclic triangle of `T`. -/
def EveryTerminalInTriangle (T : Digraph V) (S : Set V) : Prop :=
  ∀ s ∈ S, ∃ Δ : Set V, T.IsCyclicTriangle Δ ∧ s ∈ Δ
lemma everyTerminalInTriangle_def (T : Digraph V) (S : Set V) :
    EveryTerminalInTriangle T S = ∀ s ∈ S, ∃ Δ : Set V, T.IsCyclicTriangle Δ ∧ s ∈ Δ := rfl
@[simp, grind =] theorem everyTerminalInTriangle_iff {T : Digraph V} {S : Set V} :
    EveryTerminalInTriangle T S ↔ ∀ s ∈ S, ∃ Δ : Set V, T.IsCyclicTriangle Δ ∧ s ∈ Δ := .rfl

/-- `EveryTerminalInTriangle T S` holds iff every `s ∈ S` lies in an `$S$-triangle` of `T`. -/
theorem everyTerminalInTriangle_iff_forall_exists_isSTriangle {T : Digraph V} {S : Set V} :
    EveryTerminalInTriangle T S ↔ ∀ s ∈ S, ∃ Δ : Set V, IsSTriangle T S Δ ∧ s ∈ Δ :=
  ⟨fun h s hs ↦ let ⟨Δ, hΔ, hsΔ⟩ := h s hs; ⟨Δ, ⟨hΔ, ⟨s, hsΔ, hs⟩⟩, hsΔ⟩,
   fun h s hs ↦ let ⟨Δ, ⟨hΔ, _⟩, hsΔ⟩ := h s hs; ⟨Δ, hΔ, hsΔ⟩⟩

private lemma isTournament_induce_set {T : Digraph V} (hT : T.IsTournament) (X : Set V) :
    (T.induce X).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun u hu ↦ hT.isLoopless u.1 (Digraph.induce_adj.mp hu), fun u v hne ↦ ?_⟩
  simp only [Digraph.induce_adj]; exact hT.adj_iff_not_adj (Subtype.val_injective.ne hne)

private lemma isChain_map_rel {α β : Type*} {R : α → α → Prop} {Q : β → β → Prop} (f : α → β)
    (hf : ∀ a b, R a b → Q (f a) (f b)) {L : List α} (hL : L.IsChain R) :
    (L.map f).IsChain Q := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [List.isChain_cons_cons] at hL; exact List.isChain_cons_cons.mpr ⟨hf a b hL.1, ih hL.2⟩

private lemma isChain_cons_head {D : Digraph V} {s : V} {P : List V} (hPne : P ≠ [])
    (hsp : D.Adj s (P.head hPne)) (hch : P.IsChain D.Adj) : (s :: P).IsChain D.Adj := by
  cases P with
  | nil => exact absurd rfl hPne
  | cons x xs => exact List.isChain_cons_cons.mpr ⟨hsp, hch⟩

private lemma reflTransGen_map_rel {α : Type*} {R Q : α → α → Prop}
    (hRQ : ∀ a b, R a b → Q a b) {x y : α} (h : ReflTransGen R x y) : ReflTransGen Q x y := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hRQ _ _ hbc)

/-- Soundness of Reduction Rule 2 (`\label{redrule:triangle_free_vertex}`, `main.tex:615-633`):
if `s ∈ S` participates in no cyclic triangle of a tournament `T`, deleting `s` preserves
`IsSubsetFASTRevYes` at the same budget `k`. -/
theorem triangle_free_vertex_sound {T : Digraph V} (hT : T.IsTournament) {S : Set V} {s : V}
    (hs : s ∈ S) (hno : ¬ ∃ Δ : Set V, T.IsCyclicTriangle Δ ∧ s ∈ Δ) (k : ℤ) :
    IsSubsetFASTRevYes T S k ↔
      IsSubsetFASTRevYes (T.induce {v : V | v ≠ s}) {v : {v : V // v ≠ s} | (v : V) ∈ S} k := by
  let X : Set V := {v : V | v ≠ s}
  let T' : Digraph X := T.induce X
  let S' : Set X := {v : X | (v : V) ∈ S}
  let ι : X × X → V × V := Prod.map Subtype.val Subtype.val
  have hι_inj : Function.Injective ι := fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦
    Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  have hT' : T'.IsTournament := isTournament_induce_set hT X
  constructor
  · rintro ⟨F, hFfin, hFk, hFsub, hacyc⟩
    let F' : Set (X × X) := ι ⁻¹' F
    have hF'fin : F'.Finite := hFfin.preimage hι_inj.injOn
    have hF'le : F'.ncard ≤ F.ncard := by
      rw [← Set.ncard_image_of_injective F' hι_inj]
      exact Set.ncard_le_ncard (Set.image_preimage_subset ι F) hFfin
    have hF'sub : F' ⊆ T'.arcSet := fun ⟨u, v⟩ huv ↦
      Digraph.mem_arcSet_iff.mpr (Digraph.induce_adj.mpr (hFsub huv))
    refine ⟨F', hF'fin, by omega, hF'sub, fun ⟨C', hC'cyc, ⟨s', hs'S, hs'C'⟩⟩ ↦ ?_⟩
    let C : List V := C'.map Subtype.val
    have hCne : C ≠ [] := fun h ↦ hC'cyc.ne_nil (List.map_eq_nil_iff.mp h)
    have hrel : ∀ a b : X, (reverseArcs T' F').Adj a b → (reverseArcs T F).Adj a.1 b.1 := by
      intro a b hab; rw [reverseArcs_adj] at hab ⊢
      exact ⟨hab.1.imp Digraph.induce_adj.mp id, hab.2⟩
    have hClast : (reverseArcs T F).Adj (C.getLast hCne) (C.head hCne) := by
      rw [List.getLast_map, List.head_map]; exact hrel _ _ hC'cyc.adj_getLast_head
    exact hacyc ⟨C, ⟨hCne, hC'cyc.nodup.map Subtype.val_injective,
      isChain_map_rel Subtype.val hrel hC'cyc.isChain, hClast⟩,
      s'.1, hs'S, List.mem_map_of_mem hs'C'⟩
  · rintro ⟨F₀, hF₀fin, hF₀k, hF₀rev⟩
    obtain ⟨F', hF'sub₀, hF'min_rev⟩ := exists_minimal_subset_of_finite hF₀fin hF₀rev
    have hF'fin : F'.Finite := hF₀fin.subset hF'sub₀
    have hF'le : F'.ncard ≤ F₀.ncard := Set.ncard_le_ncard hF'sub₀ hF₀fin
    have hF'min_del : Minimal (IsSFeedbackArcSet T' S') F' :=
      (minimal_isSFeedbackArcSet_iff_minimal_rev hT'.isLoopless hF'fin).mpr hF'min_rev
    let F : Set (V × V) := ι '' F'
    have hFfin : F.Finite := hF'fin.image ι
    have hFcard : F.ncard = F'.ncard := Set.ncard_image_of_injective F' hι_inj
    have hFsub : F ⊆ T.arcSet := by
      rintro _ ⟨⟨u, v⟩, huv, rfl⟩; exact Digraph.induce_adj.mp (hF'min_rev.prop.1 huv)
    have hF_no_s : ∀ e ∈ F, e.1 ≠ s ∧ e.2 ≠ s := by
      rintro _ ⟨⟨u, v⟩, -, rfl⟩; exact ⟨u.2, v.2⟩
    refine ⟨F, hFfin, by omega, hFsub, ?_⟩
    rw [isSAcyclic_iff_not_exists_isSTriangle (isTournament_reverseArcs hT hFsub)]
    rintro ⟨Δ, ⟨a, b, c, hab, hbc, hac, rfl, h1, h2, h3⟩, z, hzΔ, hzS⟩
    have hind_adj : ∀ u v : X, (reverseArcs T F).Adj u.1 v.1 → (reverseArcs T' F').Adj u v := by
      intro u v huv_rev
      obtain ⟨hadj_or, hnF⟩ := (reverseArcs_adj T F u.1 v.1).mp huv_rev
      refine (reverseArcs_adj T' F' u v).mpr ⟨hadj_or.imp Digraph.induce_adj.mpr (fun hvuF ↦ ?_),
        fun huvF' ↦ hnF ⟨(u, v), huvF', rfl⟩⟩
      obtain ⟨e, heF', heq⟩ := hvuF; have heq' : e = (v, u) := hι_inj heq; exact heq' ▸ heF'
    by_cases hsΔ : s ∈ ({a, b, c} : Set V)
    · have hex_spq : ∃ p q : V, p ≠ s ∧ q ≠ s ∧ p ≠ q ∧
          (reverseArcs T F).Adj s p ∧ (reverseArcs T F).Adj p q ∧ (reverseArcs T F).Adj q s := by
        rcases hsΔ with rfl | rfl | rfl
        exacts [⟨b, c, hab.symm, hac.symm, hbc, h1, h2, h3⟩,
          ⟨c, a, hbc.symm, hab, hac.symm, h2, h3, h1⟩, ⟨a, b, hac, hbc, hab, h3, h1, h2⟩]
      obtain ⟨p, q, hp_ne_s, hq_ne_s, hpq, hsp_rev, hpq_rev, hqs_rev⟩ := hex_spq
      have hsp : T.Adj s p :=
        ((reverseArcs_adj T F s p).mp hsp_rev).1.resolve_right fun h ↦ (hF_no_s (p, s) h).2 rfl
      have hqs : T.Adj q s :=
        ((reverseArcs_adj T F q s).mp hqs_rev).1.resolve_right fun h ↦ (hF_no_s (s, q) h).1 rfl
      rcases ((reverseArcs_adj T F p q).mp hpq_rev).1 with hpqT | hqpF
      · exact hno ⟨{s, p, q}, ⟨s, p, q, hp_ne_s.symm, hpq, hq_ne_s.symm, rfl, hsp, hpqT, hqs⟩,
          by simp⟩
      · obtain ⟨⟨q', p'⟩, hqpF', heq⟩ := hqpF
        have hq'_val : (q' : V) = q := (Prod.mk.inj heq).1
        have hp'_val : (p' : V) = p := (Prod.mk.inj heq).2
        have hnot_fas : ¬ IsSFeedbackArcSet T' S' (F' \ {(q', p')}) :=
          fun hfas ↦ (hF'min_del.2 hfas Set.sdiff_subset hqpF').2 rfl
        rw [isSFeedbackArcSet_iff, not_and] at hnot_fas
        have hnot_acyc := hnot_fas (Set.sdiff_subset.trans hF'min_del.prop.1)
        rw [isSAcyclic_iff, not_not] at hnot_acyc
        obtain ⟨C', hC', s₀, hs₀S', hs₀C'⟩ := hnot_acyc
        have hqp_mem : (q', p') ∈ cycleArcSet C' := by
          by_contra hnC
          have hC'_del : (deleteArcs T' F').IsDirectedCycle C' := by
            rw [isDirectedCycle_iff_cycleArcSet_subset] at hC' ⊢
            refine ⟨hC'.1, hC'.2.1, fun e he ↦ ?_⟩
            exact ⟨(hC'.2.2 he).1, fun heF' ↦ (hC'.2.2 he).2 ⟨heF', fun h ↦ hnC (h ▸ he)⟩⟩
          exact hF'min_del.prop.2 ⟨C', hC'_del, s₀, hs₀S', hs₀C'⟩
        have hrefl_T' : ReflTransGen T'.Adj p' q' :=
          reflTransGen_map_rel (fun _ _ h ↦ h.1.1)
            (reflTransGen_deleteArcs_of_mem_cycleArcSet hC' hqp_mem)
        obtain ⟨P', hP', hP'head, hP'last⟩ := exists_isDirectedPathFromTo_of_reflTransGen hrefl_T'
        let P : List V := P'.map Subtype.val
        have hPne : P ≠ [] := fun h ↦ hP'.ne_nil (List.map_eq_nil_iff.mp h)
        have hPnd : P.Nodup := hP'.nodup.map Subtype.val_injective
        have hPch : P.IsChain T.Adj :=
          isChain_map_rel Subtype.val (fun _ _ h ↦ Digraph.induce_adj.mp h) hP'.isChain
        have hs_not_P : s ∉ P := fun hm ↦ by
          obtain ⟨x, _, hxs⟩ := List.mem_map.mp hm; exact x.2 hxs
        have hP_head_eq : P.head hPne = p := by
          have hp' := Option.some.inj ((List.head?_eq_some_head hP'.ne_nil).symm.trans hP'head)
          rw [List.head_map, hp', hp'_val]
        have hP_last_eq : P.getLast hPne = q := by
          have hq' :=
            Option.some.inj ((List.getLast?_eq_some_getLast hP'.ne_nil).symm.trans hP'last)
          rw [List.getLast_map, hq', hq'_val]
        have hC₁cyc : T.IsDirectedCycle (s :: P) :=
          ⟨List.cons_ne_nil s P, List.nodup_cons.mpr ⟨hs_not_P, hPnd⟩,
            isChain_cons_head hPne (hP_head_eq.symm ▸ hsp) hPch,
            by simpa [List.getLast_cons hPne, hP_last_eq] using hqs⟩
        obtain ⟨Δ₁, ⟨hΔ₁, _⟩, hsΔ₁⟩ :=
          (exists_isSCycle_mem_iff_exists_isSTriangle_mem hT hs).mp
            ⟨s :: P, ⟨hC₁cyc, s, hs, List.mem_cons_self ..⟩, List.mem_cons_self ..⟩
        exact hno ⟨Δ₁, hΔ₁, hsΔ₁⟩
    · let a' : X := ⟨a, fun h ↦ hsΔ (by simp [h])⟩
      let b' : X := ⟨b, fun h ↦ hsΔ (by simp [h])⟩
      let c' : X := ⟨c, fun h ↦ hsΔ (by simp [h])⟩
      let z' : X := ⟨z, fun h ↦ hsΔ (h ▸ hzΔ)⟩
      have hT'F' := isTournament_reverseArcs hT' hF'min_rev.prop.1
      have hΔ' : IsSTriangle (reverseArcs T' F') S' {a', b', c'} := by
        refine ⟨⟨a', b', c', fun h ↦ hab (congrArg Subtype.val h),
          fun h ↦ hbc (congrArg Subtype.val h), fun h ↦ hac (congrArg Subtype.val h), rfl,
          hind_adj a' b' h1, hind_adj b' c' h2, hind_adj c' a' h3⟩, z', ?_, hzS⟩
        rcases hzΔ with rfl | rfl | rfl <;> simp [a', b', c', z']
      exact (isSAcyclic_iff_not_exists_isSTriangle hT'F').mp hF'min_rev.prop.2 ⟨{a', b', c'}, hΔ'⟩

/-- Soundness of Reduction Rule 3 (`\label{redrule:many_triangle}`, `main.tex:639-664`):
if an arc `(u, v)` of a tournament `T` participates in at least `k + 1` `$S$-triangles`, then
reversing `(u, v)` and decreasing `k` by `1` produces an equivalent `Subset-FAST-Rev` instance. -/
theorem many_triangle_sound {T : Digraph V} (hT : T.IsTournament) {S : Set V} {k : ℤ} {u v : V}
    (huv : T.Adj u v)
    (hcard : k + 1 ≤
      ({w : V | w ≠ u ∧ w ≠ v ∧ T.Adj v w ∧ T.Adj w u ∧ (u ∈ S ∨ v ∈ S ∨ w ∈ S)}.ncard : ℤ)) :
    IsSubsetFASTRevYes T S k ↔ IsSubsetFASTRevYes (T.reverseArc u v) S (k - 1) := by
  by_cases hk : k < 0
  · exact ⟨fun h ↦ (not_isSubsetFASTRevYes_of_neg hk h).elim,
      fun h ↦ (not_isSubsetFASTRevYes_of_neg (by omega) h).elim⟩
  push Not at hk
  let W : Set V := {w : V | w ≠ u ∧ w ≠ v ∧ T.Adj v w ∧ T.Adj w u ∧ (u ∈ S ∨ v ∈ S ∨ w ∈ S)}
  have hWcard : k + 1 ≤ (W.ncard : ℤ) := hcard
  have hWfin : W.Finite := Set.finite_of_ncard_pos (by omega)
  have huv_ne : u ≠ v := hT.isLoopless.ne_of_adj huv
  have hnvu : ¬ T.Adj v u := hT.isOriented.not_adj_symm huv
  have hrev_eq : T.reverseArc u v = reverseArcs T {(u, v)} :=
    (reverseArcs_singleton_eq_reverseArc hT.isOriented huv).symm
  constructor
  · rintro ⟨F, hFfin, hFk, hFsub, hacyc⟩
    have huvF : (u, v) ∈ F := by
      by_contra hnotF; classical
      have huv_rev : (reverseArcs T F).Adj u v := ⟨.inl huv, hnotF⟩
      have hno_tri := (isSAcyclic_iff_not_exists_isSTriangle
        (isTournament_reverseArcs hT hFsub)).mp hacyc
      have hex_hit : ∀ w ∈ W, (v, w) ∈ F ∨ (w, u) ∈ F := by
        intro w ⟨hwu, hwv, hvw, hwu_adj, hs⟩
        by_contra hnone; push Not at hnone
        refine hno_tri ⟨{u, v, w}, ⟨⟨u, v, w, huv_ne, hwv.symm, hwu.symm, rfl,
          huv_rev, ⟨.inl hvw, hnone.1⟩, ⟨.inl hwu_adj, hnone.2⟩⟩, ?_⟩⟩
        rcases hs with huS | hvS | hwS
        exacts [⟨u, by simp, huS⟩, ⟨v, by simp, hvS⟩, ⟨w, by simp, hwS⟩]
      let g : V → V × V := fun w ↦ if (v, w) ∈ F then (v, w) else (w, u)
      have hmaps : Set.MapsTo g W F := fun w hw ↦ by
        dsimp only [g]; split_ifs with hvwF; exacts [hvwF, (hex_hit w hw).resolve_left hvwF]
      have hinj : Set.InjOn g W := by
        intro w₁ hw₁ w₂ hw₂ heq; dsimp only [g] at heq
        split_ifs at heq with h1 h2 h2
        exacts [(Prod.mk.inj heq).2, (hw₂.2.1 (Prod.mk.inj heq).1.symm).elim,
          (hw₁.2.1 (Prod.mk.inj heq).1).elim, (Prod.mk.inj heq).1]
      have hle : W.ncard ≤ F.ncard := Set.ncard_le_ncard_of_injOn g hmaps hinj hFfin
      omega
    let F' : Set (V × V) := F \ {(u, v)}
    have hF'card : F'.ncard + 1 = F.ncard := Set.ncard_sdiff_singleton_add_one huvF hFfin
    have hF'sub : F' ⊆ (reverseArcs T {(u, v)}).arcSet := fun ⟨_, _⟩ ⟨hxyF, hne⟩ ↦
      ⟨.inl (hFsub hxyF), hne⟩
    have hdisj : Disjoint (revArcSet {(u, v)}) F' :=
      Set.disjoint_left.mpr fun ⟨_, _⟩ hrev ⟨hxyF, _⟩ ↦ by
        have h1 := Prod.mk.inj (by simpa using hrev : _ = (u, v))
        exact hnvu (h1.1 ▸ h1.2 ▸ hFsub hxyF)
    have hrev_F' : reverseArcs (reverseArcs T {(u, v)}) F' = reverseArcs T F := by
      rw [reverseArcs_reverseArcs_of_disjoint hT.isOriented
        (Set.singleton_subset_iff.mpr huv) hF'sub hdisj, Set.singleton_union,
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem huvF]
    rw [hrev_eq]
    exact ⟨F', hFfin.sdiff, by omega, hF'sub, hrev_F'.symm ▸ hacyc⟩
  · rw [hrev_eq]
    rintro ⟨F', hF'fin, hF'k, hF'sub, hacyc⟩
    have hnuvF' : (u, v) ∉ F' := fun h ↦ ((reverseArcs_adj T {(u, v)} u v).mp (hF'sub h)).2 rfl
    by_cases hvuF' : (v, u) ∈ F'
    · let F : Set (V × V) := F' \ {(v, u)}
      have hFcard : F.ncard ≤ F'.ncard := Set.ncard_le_ncard Set.sdiff_subset hF'fin
      have hFsub : F ⊆ T.arcSet := by
        intro ⟨x, y⟩ ⟨hxy, hne⟩
        rcases ((reverseArcs_adj T {(u, v)} x y).mp (hF'sub hxy)).1 with hTxy | hyx_eq
        · exact hTxy
        · have h1 := Prod.mk.inj (Set.mem_singleton_iff.mp hyx_eq)
          exact (hne (Prod.ext h1.2 h1.1)).elim
      have hrev_eq_F : reverseArcs T F = reverseArcs (reverseArcs T {(u, v)}) F' := by
        ext x y; simp only [reverseArcs_adj, Set.mem_singleton_iff, F, Set.mem_sdiff]
        constructor
        · rintro ⟨hadj | ⟨hyxF', hyx_ne⟩, hnot⟩
          · by_cases hxy : (x, y) = (u, v)
            · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; exact ⟨.inr hvuF', hnuvF'⟩
            · exact ⟨.inl ⟨.inl hadj, hxy⟩, fun hxyF' ↦ hnot
                ⟨hxyF', fun hvu ↦ hnvu ((Prod.mk.inj hvu).1 ▸ (Prod.mk.inj hvu).2 ▸ hadj)⟩⟩
          · exact ⟨.inr hyxF', fun hxyF' ↦ by
              have hxyT : T.Adj x y :=
                ((reverseArcs_adj T {(u, v)} x y).mp (hF'sub hxyF')).1.resolve_right fun hyx_uv ↦ by
                  have h1 := Prod.mk.inj (Set.mem_singleton_iff.mp hyx_uv)
                  exact hnuvF' (h1.2 ▸ h1.1 ▸ hyxF')
              exact hT.isOriented.not_adj_symm hxyT (hFsub ⟨hyxF', hyx_ne⟩)⟩
        · rintro ⟨⟨hadj | hyx_uv, hxy_ne⟩ | hyxF', hnotF'⟩
          · exact ⟨.inl hadj, fun ⟨hxyF', _⟩ ↦ hnotF' hxyF'⟩
          · rcases Prod.mk.inj hyx_uv with ⟨rfl, rfl⟩; exact (hnotF' hvuF').elim
          · by_cases hyx_eq : (y, x) = (v, u)
            · rcases Prod.mk.inj hyx_eq with ⟨rfl, rfl⟩
              exact ⟨.inl huv, fun ⟨huvF', _⟩ ↦ hnuvF' huvF'⟩
            · exact ⟨.inr ⟨hyxF', hyx_eq⟩, fun ⟨hxyF', _⟩ ↦ hnotF' hxyF'⟩
      exact ⟨F, hF'fin.sdiff, by omega, hFsub, hrev_eq_F.symm ▸ hacyc⟩
    · let F : Set (V × V) := {(u, v)} ∪ F'
      have hFcard : F.ncard ≤ 1 + F'.ncard := by simpa [F] using Set.ncard_union_le {(u, v)} F'
      have hFsub : F ⊆ T.arcSet := by
        rintro ⟨x, y⟩ (heq | hxyF')
        · have h1 := Prod.mk.inj (Set.mem_singleton_iff.mp heq); exact h1.1 ▸ h1.2 ▸ huv
        · rcases ((reverseArcs_adj T {(u, v)} x y).mp (hF'sub hxyF')).1 with hTxy | hyx_eq
          · exact hTxy
          · have h1 := Prod.mk.inj (Set.mem_singleton_iff.mp hyx_eq)
            exact (hvuF' (h1.1 ▸ h1.2 ▸ hxyF')).elim
      have hdisj : Disjoint (revArcSet {(u, v)}) F' :=
        Set.disjoint_left.mpr fun ⟨_, _⟩ hrev hxyF' ↦ by
          have h1 := Prod.mk.inj (Set.mem_singleton_iff.mp hrev)
          exact hvuF' (h1.1 ▸ h1.2 ▸ hxyF')
      have hrev_eq_F := reverseArcs_reverseArcs_of_disjoint hT.isOriented
        (Set.singleton_subset_iff.mpr huv) hF'sub hdisj
      exact ⟨F, (Set.finite_singleton _).union hF'fin, by omega, hFsub, hrev_eq_F ▸ hacyc⟩

/-- `reverseArcs` companion to `many_triangle_sound` (`T ⊛ {(u, v)}`). -/
theorem many_triangle_reverseArcs_sound {T : Digraph V} (hT : T.IsTournament) {S : Set V} {k : ℤ}
    {u v : V} (huv : T.Adj u v)
    (hcard : k + 1 ≤
      ({w : V | w ≠ u ∧ w ≠ v ∧ T.Adj v w ∧ T.Adj w u ∧ (u ∈ S ∨ v ∈ S ∨ w ∈ S)}.ncard : ℤ)) :
    IsSubsetFASTRevYes T S k ↔ IsSubsetFASTRevYes (reverseArcs T {(u, v)}) S (k - 1) := by
  rw [reverseArcs_singleton_eq_reverseArc hT.isOriented huv]
  exact many_triangle_sound hT huv hcard

/-- Soundness of Reduction Rule 4 (`\label{redrule:no_instance}`, `main.tex:666-678`):
if `(T, S, k)` on a finite tournament is reduced with respect to RR1–RR3 and is a Yes-instance,
then `(S.ncard : ℤ) ≤ (k + 1) ^ 2 - 1`. -/
theorem no_instance_sound [Finite V] {T : Digraph V} (hT : T.IsTournament) {S : Set V} {k : ℤ}
    (hk : 1 ≤ k) (htri : EveryTerminalInTriangle T S) (hno : NoManySTrianglesOnArcs T S k)
    (hyes : IsSubsetFASTRevYes T S k) :
    (S.ncard : ℤ) ≤ (k + 1) ^ 2 - 1 := by
  classical
  obtain ⟨F, hFfin, hFk, hFsub, hacyc⟩ := hyes
  have hno_tri := (isSAcyclic_iff_not_exists_isSTriangle
    (isTournament_reverseArcs hT hFsub)).mp hacyc
  let VF : Set V := Prod.fst '' F ∪ Prod.snd '' F
  have hVF_le : VF.ncard ≤ 2 * F.ncard := by
    have h1 : (Prod.fst '' F).ncard ≤ F.ncard := Set.ncard_image_le hFfin
    have h2 : (Prod.snd '' F).ncard ≤ F.ncard := Set.ncard_image_le hFfin
    have hu : VF.ncard ≤ (Prod.fst '' F).ncard + (Prod.snd '' F).ncard := Set.ncard_union_le _ _
    omega
  let WS : V × V → Set V := fun e ↦
    {w : V | w ≠ e.1 ∧ w ≠ e.2 ∧ T.Adj e.2 w ∧ T.Adj w e.1 ∧ (e.1 ∈ S ∨ e.2 ∈ S ∨ w ∈ S)}
  have hsub_sdiff : S \ VF ⊆ ⋃ e ∈ F, WS e := by
    intro s ⟨hsS, hsVF⟩
    obtain ⟨Δ, ⟨a, b, c, hab, hbc, hac, rfl, h1, h2, h3⟩, hsΔ⟩ := htri s hsS
    have hex_uv : ∃ u v : V, s ≠ u ∧ s ≠ v ∧ u ≠ v ∧ T.Adj u v ∧ T.Adj v s ∧ T.Adj s u := by
      rcases hsΔ with rfl | rfl | rfl
      exacts [⟨b, c, hab, hac, hbc, h2, h3, h1⟩, ⟨c, a, hbc, hab.symm, hac.symm, h3, h1, h2⟩,
        ⟨a, b, hac.symm, hbc.symm, hab, h1, h2, h3⟩]
    obtain ⟨u, v, hsu, hsv, huv_ne, huv, hvs, hsu_adj⟩ := hex_uv
    have hn_vs : (v, s) ∉ F := fun h ↦ hsVF (.inr ⟨(v, s), h, rfl⟩)
    have hn_su : (s, u) ∉ F := fun h ↦ hsVF (.inl ⟨(s, u), h, rfl⟩)
    have huvF : (u, v) ∈ F := by
      by_contra hnuv
      refine hno_tri ⟨{u, v, s}, ⟨⟨u, v, s, huv_ne, hsv.symm, hsu.symm, rfl,
        ⟨.inl huv, hnuv⟩, ⟨.inl hvs, hn_vs⟩, ⟨.inl hsu_adj, hn_su⟩⟩, ⟨s, by simp, hsS⟩⟩⟩
    exact Set.mem_biUnion huvF ⟨hsu, hsv, hvs, hsu_adj, .inr (.inr hsS)⟩
  have hSVF_fin : (S \ VF).Finite := Set.toFinite (S \ VF)
  have hWS_fin : ∀ e, (WS e).Finite := fun e ↦ Set.toFinite (WS e)
  let Ffin : Finset (V × V) := hFfin.toFinset
  have hFfin_card : #Ffin = F.ncard := (Set.ncard_eq_toFinset_card F hFfin).symm
  have hsdiff_sub : hSVF_fin.toFinset ⊆ Ffin.biUnion (fun e ↦ (hWS_fin e).toFinset) := by
    intro s hs
    obtain ⟨e, heF, hsW⟩ := Set.mem_iUnion₂.mp (hsub_sdiff (hSVF_fin.mem_toFinset.mp hs))
    exact Finset.mem_biUnion.mpr ⟨e, hFfin.mem_toFinset.mpr heF, (hWS_fin e).mem_toFinset.mpr hsW⟩
  have hWS_bound : ∀ e ∈ Ffin, #(hWS_fin e).toFinset ≤ k.toNat := by
    intro e he
    have hle : ((WS e).ncard : ℤ) ≤ k := hno (hFsub (hFfin.mem_toFinset.mp he))
    rw [Set.ncard_eq_toFinset_card _ (hWS_fin e)] at hle
    omega
  have hsdiff_le : (S \ VF).ncard ≤ F.ncard * k.toNat := by
    rw [Set.ncard_eq_toFinset_card _ hSVF_fin, ← hFfin_card]
    calc #hSVF_fin.toFinset
        ≤ #(Ffin.biUnion fun e ↦ (hWS_fin e).toFinset) := Finset.card_le_card hsdiff_sub
      _ ≤ ∑ e ∈ Ffin, #(hWS_fin e).toFinset := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ Ffin, k.toNat := Finset.sum_le_sum hWS_bound
      _ = #Ffin * k.toNat := by simp
  have hS_split : S.ncard ≤ (S ∩ VF).ncard + (S \ VF).ncard := by
    conv_lhs => rw [(Set.inter_union_sdiff S VF).symm]
    exact Set.ncard_union_le _ _
  have hSVF_le : (S ∩ VF).ncard ≤ VF.ncard := Set.ncard_le_ncard Set.inter_subset_right
  have hk_nat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hmul_le : F.ncard * k.toNat ≤ k.toNat * k.toNat := Nat.mul_le_mul_right _ (by omega)
  have hint : (S.ncard : ℤ) ≤ ↑(2 * k.toNat + k.toNat * k.toNat) := Int.ofNat_le.mpr (by omega)
  push_cast at hint; rw [hk_nat] at hint; nlinarith

/-- Contrapositive decision form of Reduction Rule 4. -/
theorem not_isSubsetFASTRevYes_of_sq_le [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} {k : ℤ} (hk : 1 ≤ k) (htri : EveryTerminalInTriangle T S)
    (hno : NoManySTrianglesOnArcs T S k) (hS : (k + 1) ^ 2 ≤ (S.ncard : ℤ)) :
    ¬ IsSubsetFASTRevYes T S k :=
  fun hyes ↦ by linarith [no_instance_sound hT hk htri hno hyes]

/-- Combined reducedness predicate for Reduction Rules 1–4 (`main.tex:680`). -/
def IsReducedRR1To4 (T : Digraph V) (S : Set V) (k : ℤ) : Prop :=
  1 ≤ k ∧ EveryTerminalInTriangle T S ∧ NoManySTrianglesOnArcs T S k ∧
    S.Finite ∧ (S.ncard : ℤ) < (k + 1) ^ 2
lemma isReducedRR1To4_def (T : Digraph V) (S : Set V) (k : ℤ) :
    IsReducedRR1To4 T S k =
      (1 ≤ k ∧ EveryTerminalInTriangle T S ∧ NoManySTrianglesOnArcs T S k ∧
        S.Finite ∧ (S.ncard : ℤ) < (k + 1) ^ 2) := rfl
@[simp, grind =] theorem isReducedRR1To4_iff {T : Digraph V} {S : Set V} {k : ℤ} :
    IsReducedRR1To4 T S k ↔
      1 ≤ k ∧ EveryTerminalInTriangle T S ∧ NoManySTrianglesOnArcs T S k ∧
        S.Finite ∧ (S.ncard : ℤ) < (k + 1) ^ 2 := .rfl

/-- Sharp strict terminal bound `< (k + 1) ^ 2` when RR1–RR4 are inapplicable (`main.tex:667`). -/
theorem ncard_terminals_lt_of_isReducedRR1To4 {T : Digraph V} {S : Set V} {k : ℤ}
    (hred : IsReducedRR1To4 T S k) : S.Finite ∧ (S.ncard : ℤ) < (k + 1) ^ 2 := hred.2.2.2

/-- Quadratic terminal upper bound (`\label{lem:ter}`, `main.tex:682-684`): when none of RR1–RR4
apply, `S` is finite and `(S.ncard : ℤ) ≤ (k + 1) ^ 2`. -/
theorem ncard_terminals_le_of_isReducedRR1To4 {T : Digraph V} {S : Set V} {k : ℤ}
    (hred : IsReducedRR1To4 T S k) : S.Finite ∧ (S.ncard : ℤ) ≤ (k + 1) ^ 2 :=
  ⟨hred.2.2.2.1, le_of_lt hred.2.2.2.2⟩

end QuadraticTerminalBound

/-! ### 2. Section 4.2 (Part I): Ordered Partitions, Certificates, Safe Partitions, and RR5 -/

section SafePartitions
variable {V : Type*}

/-- Forward arcs of `D` with respect to a linear order `σ` on `V` (`main.tex:695`). -/
def forwardArcs (D : Digraph V) (σ : LinearOrder V) : Set (V × V) :=
  @Digraph.forwardArcSet V D V σ.toLT id
lemma forwardArcs_def (D : Digraph V) (σ : LinearOrder V) :
    forwardArcs D σ = @Digraph.forwardArcSet V D V σ.toLT id := rfl
@[simp, grind =] theorem mem_forwardArcs_iff {D : Digraph V} {σ : LinearOrder V} {e : V × V} :
    e ∈ forwardArcs D σ ↔ D.Adj e.1 e.2 ∧ σ.lt e.1 e.2 := .rfl

/-- Backward arcs of `D` with respect to a linear order `σ` on `V` (`main.tex:695`). -/
def backwardArcs (D : Digraph V) (σ : LinearOrder V) : Set (V × V) :=
  @Digraph.backwardArcSet V D V σ.toLT id
lemma backwardArcs_def (D : Digraph V) (σ : LinearOrder V) :
    backwardArcs D σ = @Digraph.backwardArcSet V D V σ.toLT id := rfl
@[simp, grind =] theorem mem_backwardArcs_iff {D : Digraph V} {σ : LinearOrder V} {e : V × V} :
    e ∈ backwardArcs D σ ↔ D.Adj e.1 e.2 ∧ σ.lt e.2 e.1 := .rfl

theorem disjoint_backwardArcs_forwardArcs (D : Digraph V) (σ : LinearOrder V) :
    Disjoint (backwardArcs D σ) (forwardArcs D σ) :=
  (@Digraph.forwardArcSet_disjoint_backwardArcSet V D V σ.toPreorder id).symm

/-- An arc `e = (v, u)` of `D` is `$S$-backward` in `σ` (`main.tex:695`) if `D.Adj v u`,
`σ.lt u v`, and either `u ∈ S`, `v ∈ S`, or there exists `q ∈ S` with `σ.lt u q ∧ σ.lt q v`. -/
def IsSBackwardArc (D : Digraph V) (σ : LinearOrder V) (S : Set V) (e : V × V) : Prop :=
  D.Adj e.1 e.2 ∧ σ.lt e.2 e.1 ∧ (e.2 ∈ S ∨ e.1 ∈ S ∨ ∃ q ∈ S, σ.lt e.2 q ∧ σ.lt q e.1)
lemma isSBackwardArc_def (D : Digraph V) (σ : LinearOrder V) (S : Set V) (e : V × V) :
    IsSBackwardArc D σ S e =
      (D.Adj e.1 e.2 ∧ σ.lt e.2 e.1 ∧
        (e.2 ∈ S ∨ e.1 ∈ S ∨ ∃ q ∈ S, σ.lt e.2 q ∧ σ.lt q e.1)) := rfl
@[simp, grind =] theorem isSBackwardArc_iff {D : Digraph V} {σ : LinearOrder V} {S : Set V}
    {e : V × V} :
    IsSBackwardArc D σ S e ↔
      D.Adj e.1 e.2 ∧ σ.lt e.2 e.1 ∧
        (e.2 ∈ S ∨ e.1 ∈ S ∨ ∃ q ∈ S, σ.lt e.2 q ∧ σ.lt q e.1) := .rfl

theorem IsSBackwardArc.mono_set {D : Digraph V} {σ : LinearOrder V} {S₁ S₂ : Set V} {e : V × V}
    (hsub : S₁ ⊆ S₂) (h : IsSBackwardArc D σ S₁ e) : IsSBackwardArc D σ S₂ e := by
  obtain ⟨hadj, hlt, hs⟩ := h; refine ⟨hadj, hlt, ?_⟩
  rcases hs with h2 | h1 | ⟨q, hq, hq1, hq2⟩
  exacts [.inl (hsub h2), .inr (.inl (hsub h1)), .inr (.inr ⟨q, hsub hq, hq1, hq2⟩)]

/-- Set of `$S$-backward` arcs of `D` in `σ` (`main.tex:695`). -/
def sBackwardArcs (D : Digraph V) (σ : LinearOrder V) (S : Set V) : Set (V × V) :=
  {e : V × V | IsSBackwardArc D σ S e}
@[simp, grind =] theorem mem_sBackwardArcs_iff {D : Digraph V} {σ : LinearOrder V} {S : Set V}
    {e : V × V} : e ∈ sBackwardArcs D σ S ↔ IsSBackwardArc D σ S e := .rfl

/-- Ordered partition `P_σ = (V_0, …, V_{ℓ - 1})` of `(V, σ)` (`main.tex:697`). -/
@[ext]
structure OrderedPartition (V : Type*) (σ : LinearOrder V) where
  /-- Ordered list of parts `(V_0, …, V_{ℓ - 1})`. -/
  parts : List (Set V)
  /-- Every part in `parts` is nonempty. -/
  parts_nonempty : ∀ U ∈ parts, U.Nonempty
  /-- Every vertex of `V` belongs to some part in `parts`. -/
  mem_parts : ∀ v : V, ∃ U ∈ parts, v ∈ U
  /-- For `i < j`, every element of `parts[i]` strictly precedes every element of `parts[j]` in `σ`.
  -/
  lt_of_index_lt : ∀ ⦃i j : ℕ⦄ (hi : i < parts.length) (hj : j < parts.length),
    i < j → ∀ ⦃x y : V⦄, x ∈ parts[i]'hi → y ∈ parts[j]'hj → σ.lt x y

/-- Distinct indices in `P.parts` yield disjoint parts. -/
theorem OrderedPartition.disjoint_of_ne {σ : LinearOrder V} (P : OrderedPartition V σ)
    {i j : ℕ} (hi : i < P.parts.length) (hj : j < P.parts.length) (hne : i ≠ j) :
    Disjoint (P.parts[i]'hi) (P.parts[j]'hj) := by
  let _ : LinearOrder V := σ
  refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  exacts [lt_irrefl z (P.lt_of_index_lt hi hj hij hzi hzj), hne rfl,
    lt_irrefl z (P.lt_of_index_lt hj hi hji hzj hzi)]

/-- `P.parts` has no duplicate sets. -/
theorem OrderedPartition.nodup_parts {σ : LinearOrder V} (P : OrderedPartition V σ) :
    P.parts.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq; by_contra hne
  have heq' : P.parts[i]'hi = P.parts[j]'hj := heq
  obtain ⟨z, hz⟩ := P.parts_nonempty (P.parts[i]'hi) (List.getElem_mem hi)
  exact Set.disjoint_left.mp (P.disjoint_of_ne hi hj (fun h ↦ hne (Fin.ext h))) hz (heq' ▸ hz)

/-- Every part `U ∈ P.parts` is an interval (order-convex subset) of `(V, σ)`. -/
theorem OrderedPartition.isInterval_of_mem_parts {σ : LinearOrder V} (P : OrderedPartition V σ)
    {U : Set V} (hU : U ∈ P.parts) {x y z : V} (hx : x ∈ U) (hz : z ∈ U)
    (hxy : σ.le x y) (hyz : σ.le y z) : y ∈ U := by
  let _ : LinearOrder V := σ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hU
  obtain ⟨W, hW, hyW⟩ := P.mem_parts y
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hW
  rcases lt_trichotomy j i with hji | rfl | hij
  exacts [(not_lt_of_ge hxy (P.lt_of_index_lt hj hi hji hyW hx)).elim, hyW,
    (not_lt_of_ge hyz (P.lt_of_index_lt hi hj hij hz hyW)).elim]

/-- Every vertex `v : V` belongs to `P.parts[i]` for some `i : Fin P.parts.length`. -/
theorem OrderedPartition.exists_fin_mem {σ : LinearOrder V} (P : OrderedPartition V σ) (v : V) :
    ∃ i : Fin P.parts.length, v ∈ P.parts[i.val]'i.isLt := by
  obtain ⟨U, hU, hv⟩ := P.mem_parts v; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hU
  exact ⟨⟨i, hi⟩, hv⟩

/-- Unique part index of `v : V` in `P : OrderedPartition V σ`. -/
noncomputable def OrderedPartition.partIdx {σ : LinearOrder V} (P : OrderedPartition V σ) (v : V) :
    Fin P.parts.length := Classical.choose (P.exists_fin_mem v)

theorem OrderedPartition.mem_parts_partIdx {σ : LinearOrder V} (P : OrderedPartition V σ) (v : V) :
    v ∈ P.parts[(P.partIdx v).val]'(P.partIdx v).isLt := by
  unfold OrderedPartition.partIdx; exact Classical.choose_spec (P.exists_fin_mem v)

theorem OrderedPartition.partIdx_eq_iff {σ : LinearOrder V} (P : OrderedPartition V σ) {v : V}
    {i : Fin P.parts.length} : P.partIdx v = i ↔ v ∈ P.parts[i.val]'i.isLt := by
  refine ⟨fun h ↦ h ▸ P.mem_parts_partIdx v, fun hv ↦ ?_⟩; by_contra hne
  exact Set.disjoint_left.mp
    (P.disjoint_of_ne (P.partIdx v).isLt i.isLt (fun h ↦ hne (Fin.ext h)))
    (P.mem_parts_partIdx v) hv

theorem OrderedPartition.lt_of_partIdx_lt {σ : LinearOrder V} (P : OrderedPartition V σ) {u v : V}
    (h : P.partIdx u < P.partIdx v) : σ.lt u v :=
  P.lt_of_index_lt (P.partIdx u).isLt (P.partIdx v).isLt h
    (P.mem_parts_partIdx u) (P.mem_parts_partIdx v)

theorem OrderedPartition.partIdx_le_of_le {σ : LinearOrder V} (P : OrderedPartition V σ) {u v : V}
    (h : σ.le u v) : P.partIdx u ≤ P.partIdx v := by
  let _ : LinearOrder V := σ
  by_contra hnot; exact not_lt_of_ge h (P.lt_of_partIdx_lt (lt_of_not_ge hnot))

theorem OrderedPartition.partIdx_eq_iff_exists_mem {σ : LinearOrder V} (P : OrderedPartition V σ)
    {u v : V} : P.partIdx u = P.partIdx v ↔ ∃ U ∈ P.parts, u ∈ U ∧ v ∈ U := by
  refine ⟨fun heq ↦ ⟨P.parts[(P.partIdx u).val]'(P.partIdx u).isLt, List.getElem_mem _,
    P.mem_parts_partIdx u, heq ▸ P.mem_parts_partIdx v⟩, fun ⟨U, hU, hu, hv⟩ ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hU
  exact (P.partIdx_eq_iff (i := ⟨i, hi⟩).mpr hu).trans (P.partIdx_eq_iff (i := ⟨i, hi⟩).mpr hv).symm

/-- External arcs `A_B(T_σ, P_σ)` (`main.tex:698`): arcs of `D` between distinct parts of `P`. -/
def externalArcs (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ) : Set (V × V) :=
  {e ∈ D.arcSet | ∀ U ∈ P.parts, ¬ (e.1 ∈ U ∧ e.2 ∈ U)}
lemma externalArcs_def (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ) :
    externalArcs D P = {e ∈ D.arcSet | ∀ U ∈ P.parts, ¬ (e.1 ∈ U ∧ e.2 ∈ U)} := rfl
@[simp, grind =] theorem mem_externalArcs_iff {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {e : V × V} :
    e ∈ externalArcs D P ↔ D.Adj e.1 e.2 ∧ ∀ U ∈ P.parts, ¬ (e.1 ∈ U ∧ e.2 ∈ U) := .rfl

theorem mem_externalArcs_iff_partIdx_ne {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {e : V × V} :
    e ∈ externalArcs D P ↔ D.Adj e.1 e.2 ∧ P.partIdx e.1 ≠ P.partIdx e.2 := by
  rw [mem_externalArcs_iff, Ne, P.partIdx_eq_iff_exists_mem]; push Not; rfl

/-- Internal arcs `A_I(T_σ, P_σ) = A(D) \ A_B(T_σ, P_σ)` (`main.tex:698`). -/
def internalArcs (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ) : Set (V × V) :=
  D.arcSet \ externalArcs D P
lemma internalArcs_def (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ) :
    internalArcs D P = D.arcSet \ externalArcs D P := rfl

theorem mem_internalArcs_iff_partIdx_eq {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {e : V × V} :
    e ∈ internalArcs D P ↔ D.Adj e.1 e.2 ∧ P.partIdx e.1 = P.partIdx e.2 := by
  simp only [internalArcs, Set.mem_sdiff, Digraph.mem_arcSet_iff, mem_externalArcs_iff_partIdx_ne]
  tauto

@[simp, grind =] theorem mem_internalArcs_iff {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {e : V × V} :
    e ∈ internalArcs D P ↔ D.Adj e.1 e.2 ∧ ∃ U ∈ P.parts, e.1 ∈ U ∧ e.2 ∈ U := by
  rw [mem_internalArcs_iff_partIdx_eq, P.partIdx_eq_iff_exists_mem]

theorem disjoint_internalArcs_externalArcs (D : Digraph V) {σ : LinearOrder V}
    (P : OrderedPartition V σ) : Disjoint (internalArcs D P) (externalArcs D P) :=
  Set.disjoint_sdiff_left

theorem internalArcs_union_externalArcs (D : Digraph V) {σ : LinearOrder V}
    (P : OrderedPartition V σ) : internalArcs D P ∪ externalArcs D P = D.arcSet :=
  Set.sdiff_union_of_subset fun _ h ↦ h.1

/-- External backward arcs `B_E` in `A_B(T_σ, P_σ)` (`main.tex:724`). -/
def externalBackwardArcs (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ) :
    Set (V × V) := externalArcs D P ∩ backwardArcs D σ
lemma externalBackwardArcs_def (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ) :
    externalBackwardArcs D P = externalArcs D P ∩ backwardArcs D σ := rfl
@[simp, grind =] theorem mem_externalBackwardArcs_iff {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {e : V × V} :
    e ∈ externalBackwardArcs D P ↔ e ∈ externalArcs D P ∧ σ.lt e.2 e.1 := by
  simp only [externalBackwardArcs, Set.mem_inter_iff, mem_externalArcs_iff, mem_backwardArcs_iff]
  tauto

theorem mem_externalBackwardArcs_iff_partIdx_lt {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {e : V × V} :
    e ∈ externalBackwardArcs D P ↔ D.Adj e.1 e.2 ∧ P.partIdx e.2 < P.partIdx e.1 := by
  let _ : LinearOrder V := σ
  rw [mem_externalBackwardArcs_iff, mem_externalArcs_iff_partIdx_ne]
  exact ⟨fun ⟨⟨hadj, hne⟩, hlt⟩ ↦
      ⟨hadj, lt_of_le_of_ne (P.partIdx_le_of_le (le_of_lt hlt)) hne.symm⟩,
    fun ⟨hadj, hlt⟩ ↦ ⟨⟨hadj, (ne_of_lt hlt).symm⟩, P.lt_of_partIdx_lt hlt⟩⟩

/-- External forward arcs `F_E` in `A_B(T_σ, P_σ)` (`main.tex:711`). -/
def externalForwardArcs (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ) :
    Set (V × V) := externalArcs D P ∩ forwardArcs D σ
lemma externalForwardArcs_def (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ) :
    externalForwardArcs D P = externalArcs D P ∩ forwardArcs D σ := rfl
@[simp, grind =] theorem mem_externalForwardArcs_iff {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {e : V × V} :
    e ∈ externalForwardArcs D P ↔ e ∈ externalArcs D P ∧ σ.lt e.1 e.2 := by
  simp only [externalForwardArcs, Set.mem_inter_iff, mem_externalArcs_iff, mem_forwardArcs_iff]
  tauto

theorem mem_externalForwardArcs_iff_partIdx_lt {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {e : V × V} :
    e ∈ externalForwardArcs D P ↔ D.Adj e.1 e.2 ∧ P.partIdx e.1 < P.partIdx e.2 := by
  let _ : LinearOrder V := σ
  rw [mem_externalForwardArcs_iff, mem_externalArcs_iff_partIdx_ne]
  exact ⟨fun ⟨⟨hadj, hne⟩, hlt⟩ ↦ ⟨hadj, lt_of_le_of_ne (P.partIdx_le_of_le (le_of_lt hlt)) hne⟩,
    fun ⟨hadj, hlt⟩ ↦ ⟨⟨hadj, ne_of_lt hlt⟩, P.lt_of_partIdx_lt hlt⟩⟩

theorem externalArcs_eq_union (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ) :
    externalArcs D P = externalForwardArcs D P ∪ externalBackwardArcs D P := by
  ext e
  simp only [Set.mem_union, mem_externalArcs_iff_partIdx_ne, mem_externalForwardArcs_iff_partIdx_lt,
    mem_externalBackwardArcs_iff_partIdx_lt]
  exact ⟨fun ⟨hadj, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hadj, h⟩) (fun h ↦ ⟨hadj, h⟩),
    fun h ↦ h.elim (fun ⟨hadj, hlt⟩ ↦ ⟨hadj, ne_of_lt hlt⟩)
      (fun ⟨hadj, hlt⟩ ↦ ⟨hadj, (ne_of_lt hlt).symm⟩)⟩

/-- **Certificate of a backward arc** (`main.tex:709-712`). -/
def IsArcCertificate (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ) (S : Set V)
    (f : V × V) (c : List V) : Prop :=
  f ∈ backwardArcs D σ ∧ IsSPathFromTo (Digraph.ofArcSet (externalForwardArcs D P)) S c f.2 f.1
lemma isArcCertificate_def (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ)
    (S : Set V) (f : V × V) (c : List V) :
    IsArcCertificate D P S f c =
      (f ∈ backwardArcs D σ ∧
        IsSPathFromTo (Digraph.ofArcSet (externalForwardArcs D P)) S c f.2 f.1) := rfl
@[simp, grind =] theorem isArcCertificate_iff {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {S : Set V} {f : V × V} {c : List V} :
    IsArcCertificate D P S f c ↔
      f ∈ backwardArcs D σ ∧
        IsSPathFromTo (Digraph.ofArcSet (externalForwardArcs D P)) S c f.2 f.1 := .rfl

/-- In an oriented digraph `D`, every arc certificate `c` traverses at least `2` distinct arcs. -/
theorem IsArcCertificate.two_le_ncard_pathArcSet {D : Digraph V} (hD : D.IsOriented)
    {σ : LinearOrder V} {P : OrderedPartition V σ} {S : Set V} {f : V × V} {c : List V}
    (hc : IsArcCertificate D P S f c) : 2 ≤ (pathArcSet c).ncard := by
  obtain ⟨⟨hf_adj, hf_lt⟩, ⟨hpath, hhead, hlast⟩, -⟩ := hc
  let _ : LinearOrder V := σ
  have hne_uv : f.2 ≠ f.1 := ne_of_lt hf_lt
  match c with
  | [] => exact absurd rfl hpath.ne_nil
  | [a] =>
    have ha1 : a = f.2 := by simpa using hhead
    have ha2 : a = f.1 := by simpa using hlast
    exact (hne_uv (ha1.symm.trans ha2)).elim
  | [a, b] =>
    have ha : a = f.2 := by simpa using hhead
    have hb : b = f.1 := by simpa using hlast
    subst ha hb
    exact (hD.not_adj_symm hf_adj ((List.isChain_cons_cons.mp hpath.isChain).1).1.1).elim
  | a :: b :: d :: rest =>
    have hab_ne : (a, b) ≠ (b, d) := fun heq ↦
      (List.nodup_cons.mp hpath.nodup).1 ((Prod.mk.inj heq).1 ▸ List.mem_cons_self ..)
    have hsub : ({(a, b), (b, d)} : Set (V × V)) ⊆ pathArcSet (a :: b :: d :: rest) := by
      intro x hx; rcases hx with rfl | hx'
      · exact Set.mem_insert _ _
      · exact (Set.mem_singleton_iff.mp hx') ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    rw [← Set.ncard_pair hab_ne]
    exact Set.ncard_le_ncard hsub (finite_pathArcSet _)

/-- **Certification of a backward arc set** (`main.tex:714-717`). -/
def IsCertifiedArcSet (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ) (S : Set V)
    (F : Set (V × V)) : Prop :=
  F ⊆ backwardArcs D σ ∧
    ∃ cert : (V × V) → List V,
      (∀ f ∈ F, IsArcCertificate D P S f (cert f)) ∧
      F.PairwiseDisjoint (fun f ↦ pathArcSet (cert f))
lemma isCertifiedArcSet_def (D : Digraph V) {σ : LinearOrder V} (P : OrderedPartition V σ)
    (S : Set V) (F : Set (V × V)) :
    IsCertifiedArcSet D P S F =
      (F ⊆ backwardArcs D σ ∧
        ∃ cert : (V × V) → List V,
          (∀ f ∈ F, IsArcCertificate D P S f (cert f)) ∧
          F.PairwiseDisjoint (fun f ↦ pathArcSet (cert f))) := rfl
@[simp, grind =] theorem isCertifiedArcSet_iff {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {S : Set V} {F : Set (V × V)} :
    IsCertifiedArcSet D P S F ↔
      F ⊆ backwardArcs D σ ∧
        ∃ cert : (V × V) → List V,
          (∀ f ∈ F, IsArcCertificate D P S f (cert f)) ∧
          F.PairwiseDisjoint (fun f ↦ pathArcSet (cert f)) := .rfl

/-- **`$S$-safe` partition** (`main.tex:722-733`): `B_E = externalBackwardArcs D P` is certified. -/
def IsSafePartition (D : Digraph V) (σ : LinearOrder V) (P : OrderedPartition V σ)
    (S : Set V) : Prop :=
  IsCertifiedArcSet D P S (externalBackwardArcs D P)
lemma isSafePartition_def (D : Digraph V) (σ : LinearOrder V) (P : OrderedPartition V σ)
    (S : Set V) :
    IsSafePartition D σ P S = IsCertifiedArcSet D P S (externalBackwardArcs D P) := rfl
@[simp, grind =] theorem isSafePartition_iff {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {S : Set V} :
    IsSafePartition D σ P S ↔ IsCertifiedArcSet D P S (externalBackwardArcs D P) := .rfl

theorem IsSafePartition.mono_set {D : Digraph V} {σ : LinearOrder V} {P : OrderedPartition V σ}
    {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂) (h : IsSafePartition D σ P S₁) :
    IsSafePartition D σ P S₂ := by
  obtain ⟨hback, cert, hcert, hdisj⟩ := h
  refine ⟨hback, cert, fun f hf ↦ ?_, hdisj⟩
  obtain ⟨hf_b, hpath, s, hsS₁, hsC⟩ := hcert f hf
  exact ⟨hf_b, hpath, s, hsub hsS₁, hsC⟩

/-- Superadditivity of `sfas` across disjoint arc subsets `A₁, A₂ ⊆ D.arcSet` (`main.tex:748-750`).
-/
theorem sfas_ofArcSet_add_le [Finite V] {D : Digraph V} {A₁ A₂ : Set (V × V)} {S : Set V}
    (hA₁ : A₁ ⊆ D.arcSet) (hA₂ : A₂ ⊆ D.arcSet) (hdisj : Disjoint A₁ A₂) :
    sfas (Digraph.ofArcSet A₁) S + sfas (Digraph.ofArcSet A₂) S ≤ sfas D S := by
  obtain ⟨F, hFcard, _, hacyc⟩ := exists_isSFeedbackArcSet_ncard_eq_sfas D S
  let F₁ : Set (V × V) := F ∩ A₁
  let F₂ : Set (V × V) := F ∩ A₂
  have h1 : IsSFeedbackArcSet (Digraph.ofArcSet A₁) S F₁ :=
    ⟨Set.inter_subset_right, hacyc.anti_digraph fun u v huv ↦ by
      obtain ⟨ha₁, hn⟩ := (deleteArcs_adj (Digraph.ofArcSet A₁) F₁ u v).mp huv
      exact ⟨hA₁ ha₁, fun hf ↦ hn ⟨hf, ha₁⟩⟩⟩
  have h2 : IsSFeedbackArcSet (Digraph.ofArcSet A₂) S F₂ :=
    ⟨Set.inter_subset_right, hacyc.anti_digraph fun u v huv ↦ by
      obtain ⟨ha₂, hn⟩ := (deleteArcs_adj (Digraph.ofArcSet A₂) F₂ u v).mp huv
      exact ⟨hA₂ ha₂, fun hf ↦ hn ⟨hf, ha₂⟩⟩⟩
  have hle1 := sfas_le_of_isSFeedbackArcSet h1
  have hle2 := sfas_le_of_isSFeedbackArcSet h2
  have hdisjF : Disjoint F₁ F₂ :=
    Set.disjoint_left.mpr fun _ he₁ he₂ ↦ Set.disjoint_left.mp hdisj he₁.2 he₂.2
  have hu_card := Set.ncard_union_eq hdisjF (Set.toFinite F₁) (Set.toFinite F₂)
  have hu_le : (F₁ ∪ F₂).ncard ≤ F.ncard :=
    Set.ncard_le_ncard (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  omega

private lemma snd_mem_tail_of_mem_pathArcSet {z : V} {ts : List V} {p : V × V}
    (hp : p ∈ pathArcSet (z :: ts)) : p.2 ∈ ts := by
  induction ts generalizing z with
  | nil => simp at hp
  | cons w ws ih =>
    rcases Set.mem_insert_iff.mp hp with rfl | hrest
    exacts [List.mem_cons_self .., List.mem_cons_of_mem w (ih hrest)]

private lemma partIdx_le_of_adj_reverseArcs_externalBackward {D : Digraph V} {σ : LinearOrder V}
    (P : OrderedPartition V σ) {u v : V}
    (huv : (reverseArcs D (externalBackwardArcs D P)).Adj u v) :
    P.partIdx u ≤ P.partIdx v := by
  obtain ⟨hadj | hvu_back, hnB⟩ := (reverseArcs_adj D (externalBackwardArcs D P) u v).mp huv
  · by_contra hnot
    exact hnB (mem_externalBackwardArcs_iff_partIdx_lt.mpr ⟨hadj, lt_of_not_ge hnot⟩)
  · exact le_of_lt (mem_externalBackwardArcs_iff_partIdx_lt.mp hvu_back).2

private lemma cycleArcSet_subset_internalArcs_of_reverseArcs {D : Digraph V} {σ : LinearOrder V}
    (P : OrderedPartition V σ) {C : List V}
    (hC : (reverseArcs D (externalBackwardArcs D P)).IsDirectedCycle C) :
    cycleArcSet C ⊆ internalArcs D P := by
  let D' := reverseArcs D (externalBackwardArcs D P)
  have hle_chain : ∀ {L : List V} (hne : L ≠ []), L.IsChain D'.Adj →
      P.partIdx (L.head hne) ≤ P.partIdx (L.getLast hne) := by
    intro L; induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons a tail ih =>
      intro _ hch; cases tail with
      | nil => exact le_rfl
      | cons b rest =>
        rw [List.isChain_cons_cons] at hch
        exact le_trans (partIdx_le_of_adj_reverseArcs_externalBackward P hch.1)
          (ih (List.cons_ne_nil b rest) hch.2)
  intro e he; classical
  have hv_mem : e.2 ∈ C := (mem_of_mem_cycleArcSet he).2
  let R := C.rotate (C.idxOf e.2)
  have hR : D'.IsDirectedCycle R := hC.rotate (C.idxOf e.2)
  have hRhead : R.head hR.ne_nil = e.2 := head_rotate_idxOf hv_mem hR.ne_nil
  have heR : e ∈ cycleArcSet R := (cycleArcSet_rotate C (C.idxOf e.2)).symm ▸ he
  have hnot_path : e ∉ pathArcSet R := by
    cases hR_eq : R with
    | nil => exact absurd hR_eq hR.ne_nil
    | cons a tail =>
      have ha : a = e.2 := by simpa [hR_eq] using hRhead
      exact fun hp ↦ (List.nodup_cons.mp (hR_eq ▸ hR.nodup)).1
        (ha.symm ▸ snd_mem_tail_of_mem_pathArcSet hp)
  have he1_last : e.1 = R.getLast hR.ne_nil := by
    rw [cycleArcSet_of_ne_nil hR.ne_nil] at heR
    exact (Prod.mk.inj (heR.resolve_right hnot_path)).1
  have he_adj : D'.Adj e.1 e.2 := (isDirectedCycle_iff_cycleArcSet_subset.mp hC).2.2 he
  have hle12 := partIdx_le_of_adj_reverseArcs_externalBackward P he_adj
  have hle21 : P.partIdx e.2 ≤ P.partIdx e.1 := by
    rw [← hRhead, he1_last]; exact hle_chain hR.ne_nil hR.isChain
  have hpart_eq : P.partIdx e.1 = P.partIdx e.2 := le_antisymm hle12 hle21
  have hadjD : D.Adj e.1 e.2 :=
    ((reverseArcs_adj D (externalBackwardArcs D P) e.1 e.2).mp he_adj).1.resolve_right fun hvu ↦
      ne_of_lt (mem_externalBackwardArcs_iff_partIdx_lt.mp hvu).2 hpart_eq
  exact mem_internalArcs_iff_partIdx_eq.mpr ⟨hadjD, hpart_eq⟩

private lemma isSFeedbackArcSet_reverseArcs_of_internal {D : Digraph V} {σ : LinearOrder V}
    (P : OrderedPartition V σ) {S : Set V} {F_I : Set (V × V)}
    (hFI : IsSFeedbackArcSet (Digraph.ofArcSet (internalArcs D P)) S F_I) :
    IsSFeedbackArcSet (reverseArcs D (externalBackwardArcs D P)) S F_I := by
  have hsub_dig : Digraph.ofArcSet (internalArcs D P) ≤ reverseArcs D (externalBackwardArcs D P) :=
    fun _ _ huv ↦
      let ⟨hadj, heq⟩ := mem_internalArcs_iff_partIdx_eq.mp huv
      ⟨.inl hadj, fun hb ↦ ne_of_lt (mem_externalBackwardArcs_iff_partIdx_lt.mp hb).2 heq.symm⟩
  refine ⟨fun _ he ↦ hsub_dig (hFI.1 he), fun ⟨C, hC, hs⟩ ↦ ?_⟩
  have hcyc_sub := cycleArcSet_subset_internalArcs_of_reverseArcs P (hC.mono (deleteArcs_le _ F_I))
  have hC_I : (deleteArcs (Digraph.ofArcSet (internalArcs D P)) F_I).IsDirectedCycle C := by
    rw [isDirectedCycle_iff_cycleArcSet_subset] at hC ⊢
    exact ⟨hC.1, hC.2.1, fun e he ↦ ⟨hcyc_sub he, (hC.2.2 he).2⟩⟩
  exact hFI.2 ⟨C, hC_I, hs⟩

/-- Reversing all backward external arcs `B_E` eliminates all external cycles, leaving minimum
`$S$-feedback arc set` size equal to `sfas (Digraph.ofArcSet A_I) S` (`main.tex:758`). -/
theorem sfas_reverseArcs_externalBackwardArcs_eq [Finite V] (D : Digraph V) {σ : LinearOrder V}
    (P : OrderedPartition V σ) (S : Set V) :
    sfas (reverseArcs D (externalBackwardArcs D P)) S =
      sfas (Digraph.ofArcSet (internalArcs D P)) S := by
  have hsub_dig : Digraph.ofArcSet (internalArcs D P) ≤ reverseArcs D (externalBackwardArcs D P) :=
    fun _ _ huv ↦
      let ⟨hadj, heq⟩ := mem_internalArcs_iff_partIdx_eq.mp huv
      ⟨.inl hadj, fun hb ↦ ne_of_lt (mem_externalBackwardArcs_iff_partIdx_lt.mp hb).2 heq.symm⟩
  apply le_antisymm
  · obtain ⟨F_I, hcard, hFI⟩ :=
      exists_isSFeedbackArcSet_ncard_eq_sfas (Digraph.ofArcSet (internalArcs D P)) S
    exact hcard ▸ sfas_le_of_isSFeedbackArcSet (isSFeedbackArcSet_reverseArcs_of_internal P hFI)
  · obtain ⟨F', hcard, _, hacyc⟩ :=
      exists_isSFeedbackArcSet_ncard_eq_sfas (reverseArcs D (externalBackwardArcs D P)) S
    have hF_I_fas : IsSFeedbackArcSet (Digraph.ofArcSet (internalArcs D P)) S
        (F' ∩ internalArcs D P) :=
      ⟨Set.inter_subset_right, hacyc.anti_digraph fun u v huv ↦ by
        obtain ⟨huvI, hn⟩ := (deleteArcs_adj (Digraph.ofArcSet (internalArcs D P)) _ u v).mp huv
        exact ⟨hsub_dig huvI, fun hf' ↦ hn ⟨hf', huvI⟩⟩⟩
    exact le_trans (sfas_le_of_isSFeedbackArcSet hF_I_fas)
      (hcard ▸ Set.ncard_le_ncard Set.inter_subset_left)

/-- For an `$S$-safe` partition `P`, `sfas (Digraph.ofArcSet A_B) S` equals `B_E.ncard`
(`\label{lem:safe}`, `main.tex:738-761`). -/
theorem sfas_ofArcSet_externalArcs_eq_ncard [Finite V] {D : Digraph V} {σ : LinearOrder V}
    {P : OrderedPartition V σ} {S : Set V} (hsafe : IsSafePartition D σ P S) :
    sfas (Digraph.ofArcSet (externalArcs D P)) S = (externalBackwardArcs D P).ncard := by
  let A_B := externalArcs D P
  let B_E := externalBackwardArcs D P
  apply le_antisymm
  · have hBE_fas : IsSFeedbackArcSet (Digraph.ofArcSet A_B) S B_E := by
      refine ⟨Set.inter_subset_left, ?_⟩
      rw [isSAcyclic_iff_forall_not_transGen]; intro s _ htr
      let _ : LinearOrder V := σ
      have hlt_trans : ∀ {x y : V},
          TransGen (deleteArcs (Digraph.ofArcSet A_B) B_E).Adj x y → σ.lt x y := by
        intro x y hxy; induction hxy with
        | @single b hab =>
          obtain ⟨hab_ext, hnB⟩ := (deleteArcs_adj (Digraph.ofArcSet A_B) B_E x b).mp hab
          change (x, b) ∈ externalArcs D P at hab_ext; rw [externalArcs_eq_union D P] at hab_ext
          exact (hab_ext.resolve_right hnB).2.2
        | @tail b c _ hbc ih =>
          obtain ⟨hbc_ext, hnB⟩ := (deleteArcs_adj (Digraph.ofArcSet A_B) B_E b c).mp hbc
          change (b, c) ∈ externalArcs D P at hbc_ext; rw [externalArcs_eq_union D P] at hbc_ext
          exact lt_trans ih (hbc_ext.resolve_right hnB).2.2
      exact lt_irrefl s (hlt_trans htr)
    exact sfas_le_of_isSFeedbackArcSet hBE_fas
  · obtain ⟨F_B, hFB_card, _, hFB_acyc⟩ :=
      exists_isSFeedbackArcSet_ncard_eq_sfas (Digraph.ofArcSet A_B) S
    obtain ⟨_, cert, hcert, hdisj⟩ := hsafe
    let Ef : (V × V) → Set (V × V) := fun f ↦ insert f (pathArcSet (cert f))
    have hex_hit : ∀ f ∈ B_E, (Ef f ∩ F_B).Nonempty := by
      intro f hf; by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨_, ⟨hpath, hhead, hlast⟩, hs⟩ := hcert f hf
      have hf_not : f ∉ F_B := fun h ↦
        Set.eq_empty_iff_forall_notMem.mp hempty f ⟨Set.mem_insert _ _, h⟩
      have hch_del : (cert f).IsChain (deleteArcs (Digraph.ofArcSet A_B) F_B).Adj := by
        rw [isChain_iff_pathArcSet_subset]; intro e he
        exact ⟨((isChain_iff_pathArcSet_subset.mp hpath.isChain) he).1, fun heFB ↦
          Set.eq_empty_iff_forall_notMem.mp hempty e ⟨Set.mem_insert_of_mem _ he, heFB⟩⟩
      have hhead_eq : (cert f).head hpath.ne_nil = f.2 :=
        Option.some.inj ((List.head?_eq_some_head hpath.ne_nil).symm.trans hhead)
      have hlast_eq : (cert f).getLast hpath.ne_nil = f.1 :=
        Option.some.inj ((List.getLast?_eq_some_getLast hpath.ne_nil).symm.trans hlast)
      have hclose : (deleteArcs (Digraph.ofArcSet A_B) F_B).Adj
          ((cert f).getLast hpath.ne_nil) ((cert f).head hpath.ne_nil) := by
        rw [hlast_eq, hhead_eq]; exact ⟨hf.1, hf_not⟩
      exact hFB_acyc ⟨cert f, ⟨hpath.ne_nil, hpath.nodup, hch_del, hclose⟩, hs⟩
    have hEf_disj : B_E.PairwiseDisjoint Ef := by
      intro f₁ hf₁ f₂ hf₂ hne; refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      have hdisj_bf := disjoint_backwardArcs_forwardArcs D σ
      have hp₁_fwd : pathArcSet (cert f₁) ⊆ forwardArcs D σ :=
        (isChain_iff_pathArcSet_subset.mp (hcert f₁ hf₁).2.1.1.isChain).trans Set.inter_subset_right
      have hp₂_fwd : pathArcSet (cert f₂) ⊆ forwardArcs D σ :=
        (isChain_iff_pathArcSet_subset.mp (hcert f₂ hf₂).2.1.1.isChain).trans Set.inter_subset_right
      rcases Set.mem_insert_iff.mp he₁ with rfl | hp₁ <;>
        rcases Set.mem_insert_iff.mp he₂ with heq | hp₂
      exacts [hne heq, Set.disjoint_left.mp hdisj_bf hf₁.2 (hp₂_fwd hp₂),
        Set.disjoint_left.mp hdisj_bf (heq ▸ hf₂.2) (hp₁_fwd hp₁),
        Set.disjoint_left.mp (hdisj hf₁ hf₂ hne) hp₁ hp₂]
    classical
    let g : (V × V) → V × V := fun f ↦
      if hf : f ∈ B_E then Classical.choose (hex_hit f hf) else f
    have hmaps : Set.MapsTo g B_E F_B := fun f hf ↦ by
      simp only [g, hf, ↓reduceDIte]; exact (Classical.choose_spec (hex_hit f hf)).2
    have hinj : Set.InjOn g B_E := by
      intro f₁ hf₁ f₂ hf₂ heq; by_contra hne
      simp only [g, hf₁, hf₂, ↓reduceDIte] at heq
      exact Set.disjoint_left.mp (hEf_disj hf₁ hf₂ hne)
        (Classical.choose_spec (hex_hit f₁ hf₁)).1
        (heq ▸ (Classical.choose_spec (hex_hit f₂ hf₂)).1)
    exact hFB_card ▸ Set.ncard_le_ncard_of_injOn g hmaps hinj (Set.toFinite F_B)

/-- **Safe Partition Decomposition Lemma** (`\label{lem:safe}`, `main.tex:738-745`, Part 1):
for any `$S$-safe` partition `P` of a finite digraph `T`, `sfas T S` splits additively across
`internalArcs T P` and `externalArcs T P`. -/
theorem sfas_eq_internal_add_external_of_isSafePartition [Finite V] {T : Digraph V}
    {σ : LinearOrder V} {P : OrderedPartition V σ} {S : Set V} (hsafe : IsSafePartition T σ P S) :
    sfas T S =
      sfas (Digraph.ofArcSet (internalArcs T P)) S +
        sfas (Digraph.ofArcSet (externalArcs T P)) S := by
  let A_I := internalArcs T P
  let B_E := externalBackwardArcs T P
  apply le_antisymm
  · obtain ⟨F_I, hFI_card, hFI⟩ := exists_isSFeedbackArcSet_ncard_eq_sfas (Digraph.ofArcSet A_I) S
    have hFI_rev := isSFeedbackArcSet_reverseArcs_of_internal P hFI
    let F := F_I ∪ B_E
    have hF_fas : IsSFeedbackArcSet T S F := by
      refine ⟨Set.union_subset (hFI.1.trans Set.sdiff_subset)
        (Set.inter_subset_left.trans fun _ h ↦ h.1), hFI_rev.2.anti_digraph fun u v huv ↦ ?_⟩
      obtain ⟨hadj, hnF⟩ := (deleteArcs_adj T F u v).mp huv
      exact ⟨⟨.inl hadj, fun hb ↦ hnF (.inr hb)⟩, fun hI ↦ hnF (.inl hI)⟩
    have hle := sfas_le_of_isSFeedbackArcSet hF_fas
    have hcard_u : F.ncard ≤ F_I.ncard + B_E.ncard := Set.ncard_union_le F_I B_E
    rw [sfas_ofArcSet_externalArcs_eq_ncard hsafe]
    change sfas T S ≤ sfas (Digraph.ofArcSet A_I) S + B_E.ncard; omega
  · exact sfas_ofArcSet_add_le Set.sdiff_subset (fun _ h ↦ h.1)
      (disjoint_internalArcs_externalArcs T P)

/-- Reversing `B_E` on an `$S$-safe` partition decreases `sfas` by `B_E.ncard`.
-/
theorem sfas_reverseArcs_add_ncard_eq_of_isSafePartition [Finite V] {T : Digraph V}
    {σ : LinearOrder V} {P : OrderedPartition V σ} {S : Set V} (hsafe : IsSafePartition T σ P S) :
    sfas (reverseArcs T (externalBackwardArcs T P)) S + (externalBackwardArcs T P).ncard =
      sfas T S := by
  rw [sfas_reverseArcs_externalBackwardArcs_eq, ← sfas_ofArcSet_externalArcs_eq_ncard hsafe,
    sfas_eq_internal_add_external_of_isSafePartition hsafe]

/-- **Safe Partition Decomposition Lemma** (`\label{lem:safe}`, `main.tex:742-744`, Part 2):
there exists a minimum `$S$-feedback arc set` `F` (both deletion and reversal) containing `B_E`. -/
theorem exists_min_sfas_superset_externalBackwardArcs [Finite V] {T : Digraph V}
    (hT : T.IsOriented) {σ : LinearOrder V} {P : OrderedPartition V σ} {S : Set V}
    (hsafe : IsSafePartition T σ P S) :
    ∃ F : Set (V × V), externalBackwardArcs T P ⊆ F ∧ F.ncard = sfas T S ∧
      IsSFeedbackArcSet T S F ∧ IsSFeedbackArcSetRev T S F := by
  let A_I := internalArcs T P
  let B_E := externalBackwardArcs T P
  let T' := reverseArcs T B_E
  have hBE_sub : B_E ⊆ T.arcSet := Set.inter_subset_left.trans fun _ h ↦ h.1
  have hT'_loop : T'.IsLoopless := fun u hu ↦
    (((reverseArcs_adj T B_E u u).mp hu).1).elim (hT.isLoopless u)
      (fun hrev ↦ hT.isLoopless u (hBE_sub hrev))
  obtain ⟨F_I₀, hFI₀_card, hFI₀⟩ := exists_isSFeedbackArcSet_ncard_eq_sfas (Digraph.ofArcSet A_I) S
  obtain ⟨F_I, hFI_sub₀, hFI_min⟩ := exists_minimal_subset_of_finite (Set.toFinite F_I₀)
    (isSFeedbackArcSet_reverseArcs_of_internal P hFI₀)
  have hFI_rev := isSFeedbackArcSetRev_of_minimal_isSFeedbackArcSet hT'_loop hFI_min
  have hFI_le : F_I.ncard ≤ sfas T' S := by
    change F_I.ncard ≤ sfas (reverseArcs T (externalBackwardArcs T P)) S
    rw [sfas_reverseArcs_externalBackwardArcs_eq, ← hFI₀_card]; exact Set.ncard_le_ncard hFI_sub₀
  have hFI_eq : F_I.ncard = sfas T' S :=
    le_antisymm hFI_le (sfas_le_of_isSFeedbackArcSet hFI_min.prop)
  have hFI_AI : F_I ⊆ A_I := hFI_sub₀.trans hFI₀.1
  have hdisj_rev : Disjoint (revArcSet B_E) F_I :=
    Set.disjoint_left.mpr fun ⟨_, _⟩ hrev huvI ↦
      ne_of_lt (mem_externalBackwardArcs_iff_partIdx_lt.mp hrev).2
        (mem_internalArcs_iff_partIdx_eq.mp (hFI_AI huvI)).2
  have hdisj_BE : Disjoint B_E F_I :=
    Set.disjoint_left.mpr fun _ heB heI ↦
      Set.disjoint_left.mp (disjoint_internalArcs_externalArcs T P) (hFI_AI heI) heB.1
  let F := B_E ∪ F_I
  have hF_rev_eq := reverseArcs_reverseArcs_of_disjoint hT hBE_sub hFI_rev.1 hdisj_rev
  have hF_rev : IsSFeedbackArcSetRev T S F :=
    ⟨Set.union_subset hBE_sub (hFI_AI.trans Set.sdiff_subset), hF_rev_eq ▸ hFI_rev.2⟩
  have hF_card : F.ncard = sfas T S := by
    rw [Set.ncard_union_eq hdisj_BE (Set.toFinite B_E) (Set.toFinite F_I), hFI_eq, add_comm,
      sfas_reverseArcs_add_ncard_eq_of_isSafePartition hsafe]
  exact ⟨F, Set.subset_union_left, hF_card, hF_rev.to_isSFeedbackArcSet, hF_rev⟩

/-- Soundness of Reduction Rule 5 (`\label{redrule:safepartition}`, `main.tex:898-915`). -/
theorem safe_partition_sound [Finite V] {T : Digraph V} (hT : T.IsTournament) {σ : LinearOrder V}
    {P : OrderedPartition V σ} {S : Set V} (hsafe : IsSafePartition T σ P S) (k : ℤ) :
    IsSubsetFASTRevYes T S k ↔
      IsSubsetFASTRevYes (reverseArcs T (externalBackwardArcs T P)) S
        (k - ((externalBackwardArcs T P).ncard : ℤ)) := by
  have hBE_sub : externalBackwardArcs T P ⊆ T.arcSet := Set.inter_subset_left.trans fun _ h ↦ h.1
  have hT' := isTournament_reverseArcs hT hBE_sub
  rw [isSubsetFASTRevYes_iff_sfas_le hT.isLoopless, isSubsetFASTRevYes_iff_sfas_le hT'.isLoopless]
  have hsum := sfas_reverseArcs_add_ncard_eq_of_isSafePartition hsafe
  omega

end SafePartitions

/-! ### 3. Conflict $S$-Packings, Observation 17 (`obs:cfno`), and Lemma 18 (`lem:conpack`) -/

section ConflictSPacking
variable {V : Type*}

/-- Directed arcs of `D` induced on a vertex subset `Δ : Set V`. -/
def triangleArcs (D : Digraph V) (Δ : Set V) : Set (V × V) := {e ∈ D.arcSet | e.1 ∈ Δ ∧ e.2 ∈ Δ}
lemma triangleArcs_def (D : Digraph V) (Δ : Set V) :
    triangleArcs D Δ = {e ∈ D.arcSet | e.1 ∈ Δ ∧ e.2 ∈ Δ} := rfl
@[simp, grind =] theorem mem_triangleArcs_iff {D : Digraph V} {Δ : Set V} {e : V × V} :
    e ∈ triangleArcs D Δ ↔ D.Adj e.1 e.2 ∧ e.1 ∈ Δ ∧ e.2 ∈ Δ := .rfl

/-- In an oriented digraph `D`, a cyclic triangle `{u, v, w}` (`u → v → w → u`) has
`triangleArcs D {u, v, w} = {(u, v), (v, w), (w, u)}`. -/
theorem triangleArcs_eq_of_cyclic {D : Digraph V} (hD : D.IsOriented) {u v w : V}
    (huv : D.Adj u v) (hvw : D.Adj v w) (hwu : D.Adj w u) :
    triangleArcs D {u, v, w} = {(u, v), (v, w), (w, u)} := by
  ext ⟨x, y⟩
  simp only [mem_triangleArcs_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hadj, hx, hy⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [(hD.isLoopless _ hadj).elim, .inl ⟨rfl, rfl⟩, (hD.not_adj_symm hwu hadj).elim,
      (hD.not_adj_symm huv hadj).elim, (hD.isLoopless _ hadj).elim, .inr (.inl ⟨rfl, rfl⟩),
      .inr (.inr ⟨rfl, rfl⟩), (hD.not_adj_symm hvw hadj).elim, (hD.isLoopless _ hadj).elim]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨huv, by simp, by simp⟩, ⟨hvw, by simp, by simp⟩, ⟨hwu, by simp, by simp⟩]

/-- Set of vertices `V(𝒞) = ⋃₀ 𝒞` covered by a packing `𝒞` (`main.tex:771`). -/
def packingVerts (𝒞 : Set (Set V)) : Set V := ⋃₀ 𝒞
lemma packingVerts_def (𝒞 : Set (Set V)) : packingVerts 𝒞 = ⋃₀ 𝒞 := rfl
@[simp, grind =] theorem mem_packingVerts_iff {𝒞 : Set (Set V)} {v : V} :
    v ∈ packingVerts 𝒞 ↔ ∃ Δ ∈ 𝒞, v ∈ Δ := .rfl

/-- Set of directed arcs `A(𝒞)` contained in the triangles of `𝒞` (`main.tex:771`). -/
def packingArcs (D : Digraph V) (𝒞 : Set (Set V)) : Set (V × V) := ⋃ Δ ∈ 𝒞, triangleArcs D Δ
lemma packingArcs_def (D : Digraph V) (𝒞 : Set (Set V)) :
    packingArcs D 𝒞 = ⋃ Δ ∈ 𝒞, triangleArcs D Δ := rfl
@[simp, grind =] theorem mem_packingArcs_iff {D : Digraph V} {𝒞 : Set (Set V)} {e : V × V} :
    e ∈ packingArcs D 𝒞 ↔ ∃ Δ ∈ 𝒞, e ∈ triangleArcs D Δ := by
  simp only [packingArcs, Set.mem_iUnion, exists_prop]

theorem mem_packingVerts_of_mem_packingArcs {D : Digraph V} {𝒞 : Set (Set V)} {e : V × V}
    (he : e ∈ packingArcs D 𝒞) : e.1 ∈ packingVerts 𝒞 ∧ e.2 ∈ packingVerts 𝒞 := by
  obtain ⟨Δ, hΔ, _, h1, h2⟩ := mem_packingArcs_iff.mp he; exact ⟨⟨Δ, hΔ, h1⟩, ⟨Δ, hΔ, h2⟩⟩

/-- Pairwise arc-disjoint collection of `$S$-triangles` in `T` (`main.tex:768-770`). -/
def IsArcDisjointSPacking (T : Digraph V) (S : Set V) (𝒞 : Set (Set V)) : Prop :=
  (∀ Δ ∈ 𝒞, IsSTriangle T S Δ) ∧ 𝒞.PairwiseDisjoint (triangleArcs T)
lemma isArcDisjointSPacking_def (T : Digraph V) (S : Set V) (𝒞 : Set (Set V)) :
    IsArcDisjointSPacking T S 𝒞 =
      ((∀ Δ ∈ 𝒞, IsSTriangle T S Δ) ∧ 𝒞.PairwiseDisjoint (triangleArcs T)) := rfl
@[simp, grind =] theorem isArcDisjointSPacking_iff {T : Digraph V} {S : Set V} {𝒞 : Set (Set V)} :
    IsArcDisjointSPacking T S 𝒞 ↔
      (∀ Δ ∈ 𝒞, IsSTriangle T S Δ) ∧ 𝒞.PairwiseDisjoint (triangleArcs T) := .rfl

/-- **Conflict `$S$-packing`** (`main.tex:768-770`): an inclusion-wise maximal collection of
pairwise arc-disjoint `$S$-triangles` of `T`. -/
def IsConflictSPacking (T : Digraph V) (S : Set V) (𝒞 : Set (Set V)) : Prop :=
  Maximal (IsArcDisjointSPacking T S) 𝒞
lemma isConflictSPacking_def (T : Digraph V) (S : Set V) (𝒞 : Set (Set V)) :
    IsConflictSPacking T S 𝒞 = Maximal (IsArcDisjointSPacking T S) 𝒞 := rfl

/-- `𝒞` is a conflict `$S$-packing` iff it is an arc-disjoint `$S$-packing` and every
`$S$-triangle` shares an arc with `packingArcs T 𝒞`. -/
theorem isConflictSPacking_iff_forall_not_disjoint {T : Digraph V} {S : Set V} {𝒞 : Set (Set V)} :
    IsConflictSPacking T S 𝒞 ↔
      IsArcDisjointSPacking T S 𝒞 ∧
        ∀ Δ : Set V, IsSTriangle T S Δ → ¬ Disjoint (triangleArcs T Δ) (packingArcs T 𝒞) := by
  constructor
  · refine fun hmax ↦ ⟨hmax.prop, fun Δ hΔ hdisj ↦ ?_⟩
    have hΔ₀ := hΔ; obtain ⟨⟨u, v, w, _, _, _, rfl, h1, _, _⟩, _⟩ := hΔ₀
    have huv_mem : (u, v) ∈ triangleArcs T {u, v, w} := ⟨h1, by simp, by simp⟩
    have hn_mem : {u, v, w} ∉ 𝒞 := fun hmem ↦
      Set.disjoint_left.mp hdisj huv_mem (mem_packingArcs_iff.mpr ⟨{u, v, w}, hmem, huv_mem⟩)
    have hpack' : IsArcDisjointSPacking T S (insert {u, v, w} 𝒞) := by
      refine ⟨fun Δ' hΔ' ↦ (Set.mem_insert_iff.mp hΔ').elim (fun h ↦ h ▸ hΔ)
        (hmax.prop.1 Δ'), fun Δ₁ h₁ Δ₂ h₂ hne ↦ ?_⟩
      rcases Set.mem_insert_iff.mp h₁ with rfl | hm₁ <;>
        rcases Set.mem_insert_iff.mp h₂ with rfl | hm₂
      exacts [(hne rfl).elim, hdisj.mono_right fun _ he ↦ mem_packingArcs_iff.mpr ⟨Δ₂, hm₂, he⟩,
        (hdisj.mono_right fun _ he ↦ mem_packingArcs_iff.mpr ⟨Δ₁, hm₁, he⟩).symm,
        hmax.prop.2 hm₁ hm₂ hne]
    exact hn_mem (hmax.2 hpack' (Set.subset_insert _ _) (Set.mem_insert _ _))
  · refine fun ⟨hpack, hno⟩ ↦ ⟨hpack, fun 𝒞' hpack' hsub Δ hΔ' ↦ ?_⟩
    by_contra hn𝒞
    refine hno Δ (hpack'.1 Δ hΔ') (Set.disjoint_left.mpr fun _ heΔ heP ↦ ?_)
    obtain ⟨Δ₀, hΔ₀, heΔ₀⟩ := mem_packingArcs_iff.mp heP
    exact Set.disjoint_left.mp (hpack'.2 hΔ' (hsub hΔ₀) (fun h ↦ hn𝒞 (h ▸ hΔ₀))) heΔ heΔ₀

/-- Every arc-disjoint `$S$-packing` on a finite vertex type extends to a conflict `$S$-packing`.
-/
theorem exists_isConflictSPacking_superset [Finite V] {T : Digraph V} {S : Set V}
    {𝒞₀ : Set (Set V)} (h₀ : IsArcDisjointSPacking T S 𝒞₀) :
    ∃ 𝒞 : Set (Set V), 𝒞₀ ⊆ 𝒞 ∧ IsConflictSPacking T S 𝒞 := by
  classical
  let Q : ℕ → Prop := fun m ↦
    ∃ 𝒞 : Set (Set V), 𝒞₀ ⊆ 𝒞 ∧ IsArcDisjointSPacking T S 𝒞 ∧ (Set.univ \ 𝒞).ncard = m
  have hQ : ∃ m, Q m := ⟨(Set.univ \ 𝒞₀).ncard, 𝒞₀, Set.Subset.rfl, h₀, rfl⟩
  obtain ⟨𝒞, hsub, hpack, hcard⟩ := Nat.find_spec hQ
  refine ⟨𝒞, hsub, hpack, fun 𝒞' hpack' hsub' ↦ ?_⟩
  by_contra hnot
  have hssub : Set.univ \ 𝒞' ⊂ Set.univ \ 𝒞 :=
    ⟨Set.sdiff_subset_sdiff_right hsub', fun h ↦ hnot fun x hx' ↦ by
      by_contra hx; exact (h ⟨Set.mem_univ x, hx⟩).2 hx'⟩
  exact Nat.find_min hQ (hcard ▸ Set.ncard_lt_ncard hssub (Set.toFinite _))
    ⟨𝒞', hsub.trans hsub', hpack', rfl⟩

/-- Every digraph `T` on a finite vertex type admits at least one conflict `$S$-packing`. -/
theorem exists_isConflictSPacking [Finite V] (T : Digraph V) (S : Set V) :
    ∃ 𝒞 : Set (Set V), IsConflictSPacking T S 𝒞 :=
  let ⟨𝒞, _, h𝒞⟩ :=
    exists_isConflictSPacking_superset (T := T) (S := S) (𝒞₀ := ∅) ⟨by simp, by simp⟩
  ⟨𝒞, h𝒞⟩

/-- Cardinality upper bounds for any arc-disjoint `$S$-packing` `𝒞` on a Yes-instance
(`\label{obs:cfno}`, `main.tex:773-776`). -/
theorem obs_cfno_of_isArcDisjointSPacking {T : Digraph V} {S : Set V} {k : ℤ} {𝒞 : Set (Set V)}
    (h𝒞 : IsArcDisjointSPacking T S 𝒞) (hyes : IsSubsetFASTRevYes T S k) :
    𝒞.Finite ∧ (𝒞.ncard : ℤ) ≤ k ∧ ((packingVerts 𝒞).ncard : ℤ) ≤ 3 * k := by
  classical
  obtain ⟨F, hFfin, hFk, _, hacyc⟩ := hyes
  rcases 𝒞.eq_empty_or_nonempty with rfl | ⟨Δ₀, hΔ₀⟩
  · simp only [Set.finite_empty, Set.ncard_empty, Nat.cast_zero, packingVerts_def,
      Set.sUnion_empty, true_and]
    exact ⟨by omega, by omega⟩
  have hex_hit : ∀ Δ ∈ 𝒞, (triangleArcs T Δ ∩ F).Nonempty := by
    intro Δ hΔ; by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩, s, hsΔ, hsS⟩ := h𝒞.1 Δ hΔ
    have hn1 : (u, v) ∉ F := fun h ↦
      Set.eq_empty_iff_forall_notMem.mp hempty (u, v) ⟨⟨h1, by simp, by simp⟩, h⟩
    have hn2 : (v, w) ∉ F := fun h ↦
      Set.eq_empty_iff_forall_notMem.mp hempty (v, w) ⟨⟨h2, by simp, by simp⟩, h⟩
    have hn3 : (w, u) ∉ F := fun h ↦
      Set.eq_empty_iff_forall_notMem.mp hempty (w, u) ⟨⟨h3, by simp, by simp⟩, h⟩
    have hC : (reverseArcs T F).IsDirectedCycle [u, v, w] :=
      ⟨by simp, by simp [huv, huw, hvw], by simp [h1, h2, hn1, hn2], ⟨.inl h3, hn3⟩⟩
    exact hacyc ⟨[u, v, w], hC, s, hsS, by simpa using hsΔ⟩
  let e₀ : V × V := Classical.choose (hex_hit Δ₀ hΔ₀)
  let g : Set V → V × V := fun Δ ↦ if hΔ : Δ ∈ 𝒞 then Classical.choose (hex_hit Δ hΔ) else e₀
  have hmaps : Set.MapsTo g 𝒞 F := fun Δ hΔ ↦ by
    simp only [g, hΔ, ↓reduceDIte]; exact (Classical.choose_spec (hex_hit Δ hΔ)).2
  have hinj : Set.InjOn g 𝒞 := by
    intro Δ₁ h₁ Δ₂ h₂ heq; by_contra hne; simp only [g, h₁, h₂, ↓reduceDIte] at heq
    exact Set.disjoint_left.mp (h𝒞.2 h₁ h₂ hne) (Classical.choose_spec (hex_hit Δ₁ h₁)).1
      (heq ▸ (Classical.choose_spec (hex_hit Δ₂ h₂)).1)
  have h𝒞fin : 𝒞.Finite := hFfin.of_injOn hmaps hinj
  have h𝒞_le : 𝒞.ncard ≤ F.ncard := Set.ncard_le_ncard_of_injOn g hmaps hinj hFfin
  let Cfin : Finset (Set V) := h𝒞fin.toFinset
  have hΔfin : ∀ Δ ∈ Cfin, Δ.Finite := fun Δ hΔ ↦ (h𝒞.1 Δ (h𝒞fin.mem_toFinset.mp hΔ)).1.finite
  have hPV_eq : packingVerts 𝒞 = ⋃ Δ ∈ Cfin, Δ := by ext x; simp [packingVerts, Cfin]
  have hPV_fin : (packingVerts 𝒞).Finite :=
    hPV_eq ▸ Cfin.finite_toSet.biUnion fun Δ hΔ ↦ hΔfin Δ hΔ
  let PVfin : Finset V := Cfin.biUnion fun Δ ↦ if h : Δ ∈ Cfin then (hΔfin Δ h).toFinset else ∅
  have hPV_sub : hPV_fin.toFinset ⊆ PVfin := by
    intro x hx; obtain ⟨Δ, hΔ, hxΔ⟩ := Set.mem_sUnion.mp (hPV_fin.mem_toFinset.mp hx)
    have hΔC : Δ ∈ Cfin := h𝒞fin.mem_toFinset.mpr hΔ
    refine Finset.mem_biUnion.mpr ⟨Δ, hΔC, ?_⟩
    simp only [hΔC, ↓reduceDIte]; exact (hΔfin Δ hΔC).mem_toFinset.mpr hxΔ
  have hPV_card : (packingVerts 𝒞).ncard ≤ 3 * 𝒞.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hPV_fin, Set.ncard_eq_toFinset_card _ h𝒞fin]
    calc #hPV_fin.toFinset
        ≤ #PVfin := Finset.card_le_card hPV_sub
      _ ≤ ∑ Δ ∈ Cfin, #(if h : Δ ∈ Cfin then (hΔfin Δ h).toFinset else ∅) :=
          Finset.card_biUnion_le
      _ = ∑ Δ ∈ Cfin, 3 := Finset.sum_congr rfl fun Δ hΔ ↦ by
          simp only [hΔ, ↓reduceDIte, ← Set.ncard_eq_toFinset_card _ (hΔfin Δ hΔ)]
          exact (h𝒞.1 Δ (h𝒞fin.mem_toFinset.mp hΔ)).1.ncard_eq_three
      _ = 3 * #Cfin := by simp [Nat.mul_comm]
  exact ⟨h𝒞fin, by omega, by omega⟩

/-- **Conflict `$S$-Packing` Cardinality Bound** (`\label{obs:cfno}`, `main.tex:773-776`): if `𝒞`
is a conflict `$S$-packing` of `T` and `(T, S, k)` is a Yes-instance, then `(𝒞.ncard : ℤ) ≤ k` and
`((packingVerts 𝒞).ncard : ℤ) ≤ 3 * k`. -/
theorem obs_cfno {T : Digraph V} {S : Set V} {k : ℤ} {𝒞 : Set (Set V)}
    (h𝒞 : IsConflictSPacking T S 𝒞) (hyes : IsSubsetFASTRevYes T S k) :
    (𝒞.ncard : ℤ) ≤ k ∧ ((packingVerts 𝒞).ncard : ℤ) ≤ 3 * k :=
  let ⟨_, h1, h2⟩ := obs_cfno_of_isArcDisjointSPacking h𝒞.prop hyes; ⟨h1, h2⟩

/-- Computable vertex linear order for the Conflict `$S$-packing` Lemma (`\label{lem:conpack}`,
`main.tex:786-816`) from an explicit vertex list `verts` covering `V`: sorts vertices
lexicographically by `(2 * #{s ∈ S₁ | T.Adj s x} + (if x ∈ S₁ then 1 else 0), idx x)` where
`S₁ = S \ V(𝒞)`. -/
@[instance_reducible]
def conflictPackingOrderOfList [DecidableEq V] (T : Digraph V) [DecidableRel T.Adj]
    (S₁ : Finset V) (verts : List V) (hverts : ∀ x : V, x ∈ verts) : LinearOrder V :=
  let key : V → ℕ ×ₗ ℕ := fun x ↦
    toLex (2 * #(S₁.filter fun s ↦ T.Adj s x) + (if x ∈ S₁ then 1 else 0), verts.idxOf x)
  have hkey_inj : Function.Injective key := fun x y hxy ↦ by
    have hidx : verts.idxOf x = verts.idxOf y := (Prod.mk.inj (ofLex.injective hxy)).2
    have hget := congrArg (fun i ↦ verts[i]?) hidx
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (hverts x)),
      List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (hverts y)), Option.some.injEq] at hget
    simpa using hget
  LinearOrder.lift' key hkey_inj

/-- Soundness of `conflictPackingOrderOfList` (`\label{lem:conpack}`, `main.tex:786-816`). -/
theorem sBackward_subset_packingArcs_conflictPackingOrderOfList [DecidableEq V]
    {T : Digraph V} [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} {𝒞 : Set (Set V)}
    (h𝒞 : IsConflictSPacking T S 𝒞) {S₁ : Finset V}
    (hS₁ : (S₁ : Set V) = S \ packingVerts 𝒞) {verts : List V} (hverts : ∀ x : V, x ∈ verts) :
    let σ := conflictPackingOrderOfList T S₁ verts hverts
    ∀ e : V × V, IsSBackwardArc T σ (S₁ : Set V) e → e ∈ packingArcs T 𝒞 := by
  intro σ
  have hno_tri_s1 : ∀ v s₁ s₂ : V, s₁ ∈ S₁ → s₂ ∈ S₁ →
      ¬ (T.Adj v s₁ ∧ T.Adj s₁ s₂ ∧ T.Adj s₂ v) := by
    intro v s₁ s₂ hs₁ hs₂ ⟨h12, h23, h31⟩
    have hs₁' : s₁ ∈ S \ packingVerts 𝒞 := hS₁ ▸ hs₁
    have hs₂' : s₂ ∈ S \ packingVerts 𝒞 := hS₁ ▸ hs₂
    have htri : IsSTriangle T S {v, s₁, s₂} :=
      ⟨⟨v, s₁, s₂, hT.isLoopless.ne_of_adj h12, hT.isLoopless.ne_of_adj h23,
        (hT.isLoopless.ne_of_adj h31).symm, rfl, h12, h23, h31⟩, ⟨s₁, by simp, hs₁'.1⟩⟩
    refine (isConflictSPacking_iff_forall_not_disjoint.mp h𝒞).2 {v, s₁, s₂} htri ?_
    refine Set.disjoint_left.mpr fun ⟨x, y⟩ he hP ↦ ?_
    obtain ⟨hadj_xy, hx, hy⟩ := mem_triangleArcs_iff.mp he
    obtain ⟨hxV, hyV⟩ := mem_packingVerts_of_mem_packingArcs hP
    dsimp only at hadj_xy hx hy hxV hyV
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [hT.isLoopless _ hadj_xy, hs₁'.2 hyV, hs₂'.2 hyV, hs₁'.2 hxV, hT.isLoopless _ hadj_xy,
      hs₂'.2 hyV, hs₂'.2 hxV, hs₁'.2 hyV, hT.isLoopless _ hadj_xy]
  let inS1 : V → Finset V := fun x ↦ S₁.filter fun s ↦ T.Adj s x
  have hlt_of_adj_left : ∀ {s y : V}, s ∈ S₁ → T.Adj s y → σ.lt s y := by
    intro s y hs hsy
    have hssub : insert s (inS1 s) ⊆ inS1 y := by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_filter.mpr ⟨hs, hsy⟩
      · obtain ⟨htS₁, hts⟩ := Finset.mem_filter.mp ht'
        have hne : t ≠ y := fun h ↦ hT.isOriented.not_adj_symm hsy (h ▸ hts)
        exact Finset.mem_filter.mpr ⟨htS₁, (hT.adj_or_adj hne).resolve_right
          fun hyt ↦ hno_tri_s1 y t s htS₁ hs ⟨hyt, hts, hsy⟩⟩
    have hs_not : s ∉ inS1 s := fun h ↦ hT.isLoopless s (Finset.mem_filter.mp h).2
    have hcard : #(inS1 s) + 1 ≤ #(inS1 y) := by
      rw [← Finset.card_insert_of_notMem hs_not]; exact Finset.card_le_card hssub
    change toLex (2 * #(inS1 s) + (if s ∈ S₁ then 1 else 0), verts.idxOf s) <
      toLex (2 * #(inS1 y) + (if y ∈ S₁ then 1 else 0), verts.idxOf y)
    rw [Prod.Lex.lt_iff]; refine .inl ?_
    simp only [ofLex_toLex, hs, ↓reduceIte]; split_ifs <;> omega
  have hlt_of_adj_right : ∀ {x s : V}, s ∈ S₁ → T.Adj x s → σ.lt x s := by
    intro x s hs hxs; by_cases hxS₁ : x ∈ S₁
    · exact hlt_of_adj_left hxS₁ hxs
    · have hsub : inS1 x ⊆ inS1 s := by
        intro t ht; obtain ⟨htS₁, htx⟩ := Finset.mem_filter.mp ht
        have hne : t ≠ s := fun h ↦ hT.isOriented.not_adj_symm hxs (h ▸ htx)
        exact Finset.mem_filter.mpr ⟨htS₁, (hT.adj_or_adj hne).resolve_right
          fun hst ↦ hno_tri_s1 x s t hs htS₁ ⟨hxs, hst, htx⟩⟩
      have hcard : #(inS1 x) ≤ #(inS1 s) := Finset.card_le_card hsub
      change toLex (2 * #(inS1 x) + (if x ∈ S₁ then 1 else 0), verts.idxOf x) <
        toLex (2 * #(inS1 s) + (if s ∈ S₁ then 1 else 0), verts.idxOf s)
      rw [Prod.Lex.lt_iff]; refine .inl ?_
      simp only [ofLex_toLex, hxS₁, hs, ↓reduceIte]; omega
  rintro ⟨u, v⟩ ⟨huv, hlt_vu, hs⟩
  let _ : LinearOrder V := σ
  rcases hs with hvS₁ | huS₁ | ⟨w, hwS₁, hvw_lt, hwu_lt⟩
  · exact (lt_asymm hlt_vu (hlt_of_adj_right hvS₁ huv)).elim
  · exact (lt_asymm hlt_vu (hlt_of_adj_left huS₁ huv)).elim
  · have hvw_adj : T.Adj v w := (hT.adj_or_adj (ne_of_lt hvw_lt)).resolve_right
      fun hwv ↦ lt_asymm hvw_lt (hlt_of_adj_left hwS₁ hwv)
    have hwu_adj : T.Adj w u := (hT.adj_or_adj (ne_of_lt hwu_lt)).resolve_right
      fun huw ↦ lt_asymm hwu_lt (hlt_of_adj_right hwS₁ huw)
    have hw_sdiff : w ∈ S \ packingVerts 𝒞 := hS₁ ▸ hwS₁
    by_contra hnotP
    have htri : IsSTriangle T S {u, v, w} :=
      ⟨⟨u, v, w, (ne_of_lt hlt_vu).symm, ne_of_lt hvw_lt, (ne_of_lt hwu_lt).symm, rfl,
        huv, hvw_adj, hwu_adj⟩, ⟨w, by simp, hw_sdiff.1⟩⟩
    refine (isConflictSPacking_iff_forall_not_disjoint.mp h𝒞).2 {u, v, w} htri ?_
    rw [triangleArcs_eq_of_cyclic hT.isOriented huv hvw_adj hwu_adj]
    refine Set.disjoint_left.mpr fun e he hP ↦ ?_
    rcases he with rfl | rfl | he3
    exacts [hnotP hP, hw_sdiff.2 (mem_packingVerts_of_mem_packingArcs hP).2,
      hw_sdiff.2 (mem_packingVerts_of_mem_packingArcs (Set.mem_singleton_iff.mp he3 ▸ hP)).1]

/-- Computable Conflict `$S$-packing` vertex ordering on `[Fintype V] [LinearOrder V]`
(`\label{lem:conpack}`, `main.tex:786-816`). -/
@[instance_reducible]
def conflictPackingOrder [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S₁ : Finset V) : LinearOrder V :=
  conflictPackingOrderOfList T S₁ (Finset.univ.sort (· ≤ ·)) fun x ↦
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ x)

/-- Soundness of `conflictPackingOrder` (`\label{lem:conpack}`, `main.tex:786-816`). -/
theorem sBackward_subset_packingArcs_conflictPackingOrder [Fintype V] [LinearOrder V]
    {T : Digraph V} [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} {𝒞 : Set (Set V)}
    (h𝒞 : IsConflictSPacking T S 𝒞) {S₁ : Finset V} (hS₁ : (S₁ : Set V) = S \ packingVerts 𝒞) :
    let σ := conflictPackingOrder T S₁
    ∀ e : V × V, IsSBackwardArc T σ (S₁ : Set V) e → e ∈ packingArcs T 𝒞 :=
  sBackward_subset_packingArcs_conflictPackingOrderOfList hT h𝒞 hS₁ _

/-- **Conflict `$S$-packing` Lemma** (`\label{lem:conpack}`, `main.tex:786-816`):
for any conflict `$S$-packing` `𝒞` of a finite tournament `T` and `S₁ = S \ packingVerts 𝒞`,
there exists a linear order `σ` on `V` such that every `S₁`-backward arc `(u, v)` of `(T, σ)`
satisfies `(u, v) ∈ packingArcs T 𝒞`. -/
theorem exists_linearOrder_sBackward_subset_packingArcs [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S : Set V} {𝒞 : Set (Set V)} (h𝒞 : IsConflictSPacking T S 𝒞) :
    ∃ σ : LinearOrder V,
      ∀ e : V × V, IsSBackwardArc T σ (S \ packingVerts 𝒞) e → e ∈ packingArcs T 𝒞 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let eFin : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let baseOrd : LinearOrder V := LinearOrder.lift' eFin eFin.injective
  let S₁ : Finset V := (S \ packingVerts 𝒞).toFinset
  have hS₁ : (S₁ : Set V) = S \ packingVerts 𝒞 := Set.coe_toFinset _
  let verts : List V := (@Finset.univ V _).sort baseOrd.le
  have hverts : ∀ x : V, x ∈ verts := fun x ↦ by
    let _ : LinearOrder V := baseOrd; exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ x)
  refine ⟨conflictPackingOrderOfList T S₁ verts hverts, ?_⟩
  rw [← hS₁]; exact sBackward_subset_packingArcs_conflictPackingOrderOfList hT h𝒞 hS₁ hverts

/-- For any linear order `σ` satisfying `\label{lem:conpack}`, every arc of `T` incident to a
vertex of `S \ packingVerts 𝒞` is strictly forward in `σ` (`main.tex:816`). -/
theorem lt_of_adj_of_sBackward_subset_packingArcs {T : Digraph V} (hT : T.IsOriented)
    {σ : LinearOrder V} {S : Set V} {𝒞 : Set (Set V)}
    (hσ : ∀ e : V × V, IsSBackwardArc T σ (S \ packingVerts 𝒞) e → e ∈ packingArcs T 𝒞)
    {u v : V} (huv : T.Adj u v) (hmem : u ∈ S \ packingVerts 𝒞 ∨ v ∈ S \ packingVerts 𝒞) :
    σ.lt u v := by
  let _ : LinearOrder V := σ
  rcases lt_or_gt_of_ne (hT.isLoopless.ne_of_adj huv) with hlt | hgt
  · exact hlt
  · exfalso; rcases hmem with hu | hv
    · exact hu.2 (mem_packingVerts_of_mem_packingArcs (hσ (u, v) ⟨huv, hgt, .inr (.inl hu)⟩)).1
    · exact hv.2 (mem_packingVerts_of_mem_packingArcs (hσ (u, v) ⟨huv, hgt, .inl hv⟩)).2

end ConflictSPacking

end Papers.arxiv_2503_07208
