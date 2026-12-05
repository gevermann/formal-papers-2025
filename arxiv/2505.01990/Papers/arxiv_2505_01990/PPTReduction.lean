module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01990.PPTSampling
public import Papers.arxiv_2505_01990.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Low-Degree Basis Enumeration, Strict PPT Reduction Test, and Edge Counter

This module implements:
1. Deterministic polynomial-time enumeration of all degree-`≤ d` graph Fourier characters
   (`edgeList`, `sublistsOfLenExact`, `lowDegBasisSubsets`, `graphChiInt`, `lowDegTractableBasis`).
2. `pptReductionTest`: uniform strict PPT realization of `reductionTest` on `lowDegreeGraphs n d`,
   with exact integer evaluation of `approxHighDegreeVal` and TV distance at most
   $k_2 (n + n^2) / 2^w$ from the semantic `reductionTest`.
3. `edgeCountTest`: uniform strict PPT edge-counting distinguisher for the optimality remark
   following `cor:ldlr-value` (`intro.tex:96-98`).

## Main definitions

* `Papers.arxiv_2505_01990.lowDegBasisSubsets`: canonical enumeration of edge subsets of size
  at most $d$ (with `[]` at index `0`).
* `Papers.arxiv_2505_01990.lowDegTractableBasis`: `TractableBasis` for $\mathcal{F}_{\le d}$
  indexed by `lowDegBasisSubsets n d`.
* `Papers.arxiv_2505_01990.pptReductionTest`: uniform strict PPT reduction distinguisher.
* `Papers.arxiv_2505_01990.edgeCountTest`: uniform strict PPT edge-counting distinguisher.
-/

public section

namespace Papers.arxiv_2505_01990

open Finset BigOperators Filter Cslib Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal Cslib.Probability.PMF

/-! ### Low-Degree Orthonormal Basis Enumeration -/

section LowDegreeBasis

/-- Canonical ordered list of all undirected edges `(u, v)` with `0 ≤ u < v < n`. -/
@[expose] def edgeList (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u ↦
    ((List.range n).filter (fun v ↦ decide (u < v))).map fun v ↦ (u, v)

/-- `edgeList` is computable in polynomial time. -/
theorem edgeList_polyTime :
    ComputableInPolyTime edgeList encUnary (encList (encPair encUnary encUnary)) := by
  unfold edgeList
  refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.1).filter fun v ↦ decide (p.2 < v))
      (encPair encUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.unary_lt'
        ((ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.mapWithInput hfilt
    (((ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))

/-- Generate all length-`k` sublists of `l` (preserving order) in deterministic polynomial time
for fixed `k`. -/
@[expose] def sublistsOfLenExact {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | k + 1, l => l.zipIdx.flatMap fun p ↦ (sublistsOfLenExact k (l.drop (p.2 + 1))).map (p.1 :: ·)

/-- For any fixed `k : ℕ`, `sublistsOfLenExact k` is computable in polynomial time. -/
theorem sublistsOfLenExact_polyTime {α : Type} (enc : α ↪ List Bool) (k : ℕ) :
    ComputableInPolyTime (sublistsOfLenExact (α := α) k)
      (encList enc) (encList (encList enc)) := by
  induction k with
  | zero => exact ComputableInPolyTime.const [[]]
  | succ k ih =>
    change ComputableInPolyTime
      (fun l : List α ↦
        l.zipIdx.flatMap fun p ↦ (sublistsOfLenExact k (l.drop (p.2 + 1))).map (p.1 :: ·))
      (encList enc) (encList (encList enc))
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.zipIdx enc) ?_
    have hsub : ComputableInPolyTime
        (fun q : List α × (α × ℕ) ↦ sublistsOfLenExact k (q.1.drop (q.2.2 + 1)))
        (encPair (encList enc) (encPair enc encUnary)) (encList (encList enc)) :=
      ih.comp (ComputableInPolyTime.listDropWithInput
        (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.unary_succ.comp
          ((ComputableInPolyTime.snd enc encUnary).comp (ComputableInPolyTime.snd _ _))))
    exact ComputableInPolyTime.mapWithInput hsub
      ((ComputableInPolyTime.cons enc).comp
        (((ComputableInPolyTime.fst enc encUnary).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (ComputableInPolyTime.snd _ _)))

private theorem zipIdx_succ_eq {α : Type*} (l : List α) (m : ℕ) :
    l.zipIdx (m + 1) = (l.zipIdx m).map fun p ↦ (p.1, p.2 + 1) := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih => simp [List.zipIdx_cons, ih (m + 1)]

private theorem sublistsOfLenExact_succ_cons {α : Type*} (k : ℕ) (a : α) (l : List α) :
    sublistsOfLenExact (k + 1) (a :: l) =
      (sublistsOfLenExact k l).map (a :: ·) ++ sublistsOfLenExact (k + 1) l := by
  simp only [sublistsOfLenExact, List.zipIdx_cons, List.flatMap_cons, List.drop_succ_cons,
    List.drop_zero]
  congr 1
  rw [zipIdx_succ_eq l 0, List.flatMap_map]

private theorem sublistsOfLenExact_succ_nil {α : Type*} (k : ℕ) :
    sublistsOfLenExact (k + 1) ([] : List α) = [] := rfl

private theorem mem_sublistsOfLenExact_props {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (_hl : l.Nodup) (k : ℕ),
      (∀ s ∈ sublistsOfLenExact k l, s.Nodup ∧ s.length = k ∧ ∀ x ∈ s, x ∈ l) ∧
      (sublistsOfLenExact k l).Nodup ∧
      (∀ s₁ ∈ sublistsOfLenExact k l, ∀ s₂ ∈ sublistsOfLenExact k l,
        s₁.toFinset = s₂.toFinset → s₁ = s₂) ∧
      (∀ S : Finset α, S ⊆ l.toFinset → S.card = k →
        ∃ s ∈ sublistsOfLenExact k l, s.toFinset = S)
  | [], _, 0 => by
    refine ⟨fun s hs ↦ ?_, by simp [sublistsOfLenExact], fun s₁ h1 s₂ h2 _ ↦ ?_,
      fun S hS hcard ↦ ?_⟩
    · simp only [sublistsOfLenExact, List.mem_singleton] at hs; subst hs; simp
    · simp only [sublistsOfLenExact, List.mem_singleton] at h1 h2; rw [h1, h2]
    · exact ⟨[], by simp [sublistsOfLenExact], (Finset.card_eq_zero.mp hcard).symm⟩
  | [], _, k + 1 => by
    refine ⟨fun s hs ↦ by simp [sublistsOfLenExact_succ_nil] at hs,
      by simp [sublistsOfLenExact_succ_nil],
      fun s₁ h1 ↦ by simp [sublistsOfLenExact_succ_nil] at h1,
      fun S hS hcard ↦ ?_⟩
    have h0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst h0; simp at hcard
  | a :: l, hl, 0 => by
    refine ⟨fun s hs ↦ ?_, by simp [sublistsOfLenExact], fun s₁ h1 s₂ h2 _ ↦ ?_, fun S _ hcard ↦ ?_⟩
    · simp only [sublistsOfLenExact, List.mem_singleton] at hs; subst hs; simp
    · simp only [sublistsOfLenExact, List.mem_singleton] at h1 h2; rw [h1, h2]
    · exact ⟨[], by simp [sublistsOfLenExact], (Finset.card_eq_zero.mp hcard).symm⟩
  | a :: l, hl, k + 1 => by
    have ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    have ⟨hp1, hnd1, hinj1, hsurj1⟩ := mem_sublistsOfLenExact_props l hl' k
    have ⟨hp2, hnd2, hinj2, hsurj2⟩ := mem_sublistsOfLenExact_props l hl' (k + 1)
    rw [sublistsOfLenExact_succ_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hL | hR
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hL
        obtain ⟨htnd, htlen, htsub⟩ := hp1 t ht
        refine ⟨List.nodup_cons.mpr ⟨fun hmem ↦ ha (htsub a hmem), htnd⟩, by simp [htlen],
          fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (htsub x hxt)
      · obtain ⟨hsnd, hslen, hssub⟩ := hp2 s hR
        exact ⟨hsnd, hslen, fun x hx ↦ List.mem_cons_of_mem a (hssub x hx)⟩
    · rw [List.nodup_append]
      refine ⟨hnd1.map (fun _ _ h ↦ (List.cons.inj h).2), hnd2, fun s₁ h1 s₂ h2 heq ↦ ?_⟩
      subst heq
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp h1
      exact ha ((hp2 (a :: t) h2).2.2 a List.mem_cons_self)
    · intro s₁ h1 s₂ h2 hfeq
      rcases List.mem_append.mp h1 with h1L | h1R <;>
        rcases List.mem_append.mp h2 with h2L | h2R
      · obtain ⟨t₁, ht1, rfl⟩ := List.mem_map.mp h1L
        obtain ⟨t₂, ht2, rfl⟩ := List.mem_map.mp h2L
        have ha1 : a ∉ t₁.toFinset := fun h ↦ ha ((hp1 t₁ ht1).2.2 a (List.mem_toFinset.mp h))
        have ha2 : a ∉ t₂.toFinset := fun h ↦ ha ((hp1 t₂ ht2).2.2 a (List.mem_toFinset.mp h))
        have hteq : t₁.toFinset = t₂.toFinset := by
          ext x
          have hx := Finset.ext_iff.mp hfeq x
          simp only [List.toFinset_cons, mem_insert] at hx
          by_cases hxa : x = a
          · subst hxa; simp [ha1, ha2]
          · simpa [hxa] using hx
        rw [hinj1 t₁ ht1 t₂ ht2 hteq]
      · exfalso
        obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp h1L
        have hmem : a ∈ s₂.toFinset := by rw [← hfeq]; simp
        exact ha ((hp2 s₂ h2R).2.2 a (List.mem_toFinset.mp hmem))
      · exfalso
        obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp h2L
        have hmem : a ∈ s₁.toFinset := by rw [hfeq]; simp
        exact ha ((hp2 s₁ h1R).2.2 a (List.mem_toFinset.mp hmem))
      · exact hinj2 s₁ h1R s₂ h2R hfeq
    · intro S hS hcard
      by_cases haS : a ∈ S
      · have hsub : S.erase a ⊆ l.toFinset := by
          intro x hx
          have hmem := hS (mem_of_mem_erase hx)
          simp only [List.toFinset_cons, mem_insert] at hmem
          exact hmem.resolve_left (ne_of_mem_erase hx)
        have hcard' : (S.erase a).card = k := by rw [card_erase_of_mem haS, hcard]; omega
        obtain ⟨t, ht, hteq⟩ := hsurj1 (S.erase a) hsub hcard'
        refine ⟨a :: t, List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩), ?_⟩
        rw [List.toFinset_cons, hteq, insert_erase haS]
      · have hsub : S ⊆ l.toFinset := by
          intro x hx
          have hmem := hS hx
          simp only [List.toFinset_cons, mem_insert] at hmem
          exact hmem.resolve_left fun hxa ↦ haS (hxa ▸ hx)
        obtain ⟨t, ht, hteq⟩ := hsurj2 S hsub hcard
        exact ⟨t, List.mem_append_right _ ht, hteq⟩

/-- Canonical list of all edge subsets of size `≤ d` (with `[]` at index `0`). -/
@[expose] def lowDegBasisSubsets (n : ℕ) : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | d + 1 => lowDegBasisSubsets n d ++ sublistsOfLenExact (d + 1) (edgeList n)

/-- For any fixed `d : ℕ`, `lowDegBasisSubsets · d` is computable in polynomial time. -/
theorem lowDegBasisSubsets_polyTime (d : ℕ) :
    ComputableInPolyTime (fun n ↦ lowDegBasisSubsets n d)
      encUnary (encList (encList (encPair encUnary encUnary))) := by
  induction d with
  | zero => exact ComputableInPolyTime.const [[]]
  | succ d ih =>
    unfold lowDegBasisSubsets
    exact (ComputableInPolyTime.listAppend (encList (encPair encUnary encUnary))).comp
      (ih.prod ((sublistsOfLenExact_polyTime (encPair encUnary encUnary) (d + 1)).comp
        edgeList_polyTime))

/-- Exact integer evaluation of the Fourier character $\chi_s(G) \in \{-1, +1\}$ on a graph
bitstring `gBits`. -/
@[expose] def graphChiInt (n : ℕ) (s : List (ℕ × ℕ)) (gBits : List Bool) : ℤ :=
  (s.map fun e ↦ if gBits.getD (e.1 * n + e.2) false then (1 : ℤ) else -1).prod

/-- Product formula for `graphChiInt`. -/
theorem graphChiInt_eq_prod (n : ℕ) (s : List (ℕ × ℕ)) (gBits : List Bool) :
    graphChiInt n s gBits =
      (s.map fun e ↦ if gBits.getD (e.1 * n + e.2) false then (1 : ℤ) else -1).prod :=
  rfl

/-- `graphChiInt` is computable in polynomial time. -/
theorem graphChiInt_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) × List Bool ↦ graphChiInt p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList (encPair encUnary encUnary)) encBits)) encIntBin := by
  unfold graphChiInt
  refine ComputableInPolyTime.intBin_prod.comp ?_
  refine ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.fst _ encBits).comp (ComputableInPolyTime.snd encUnary _)) ?_
  let hE := encPair
    (encPair encUnary (encPair (encList (encPair encUnary encUnary)) encBits))
    (encPair encUnary encUnary)
  have hn : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ) × List Bool) × (ℕ × ℕ) ↦ q.1.1)
      hE encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.fst _ _)
  have hg : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ) × List Bool) × (ℕ × ℕ) ↦ q.1.2.2)
      hE encBits :=
    (ComputableInPolyTime.snd _ encBits).comp
      ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.fst _ _))
  have he1 : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ) × List Bool) × (ℕ × ℕ) ↦ q.2.1)
      hE encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
  have he2 : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ) × List Bool) × (ℕ × ℕ) ↦ q.2.2)
      hE encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
  have hidx := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' he1 hn) he2
  exact (ComputableInPolyTime.bitsGetDWithInput hg hidx false).ite'
    (ComputableInPolyTime.const (1 : ℤ)) (ComputableInPolyTime.const (-1 : ℤ))

/-- Convert a list of edge pairs `(u, v)` into `Finset (Edge n)`. -/
@[expose] def edgeSetOfList (n : ℕ) (s : List (ℕ × ℕ)) : Finset (Edge n) :=
  univ.filter fun e : Edge n ↦ (e.1.1.val, e.1.2.val) ∈ s

private theorem edgeList_nodup (n : ℕ) : (edgeList n).Nodup := by
  unfold edgeList
  rw [List.nodup_flatMap]
  refine ⟨fun u _ ↦ ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun v₁ v₂ h ↦ (Prod.mk.inj h).2
  · refine List.nodup_range.imp_of_mem fun {u₁ u₂} _ _ hne p hp₁ hp₂ ↦ ?_
    obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨v₂, _, heq⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj heq).1.symm

private theorem mem_edgeList_iff (n : ℕ) (p : ℕ × ℕ) :
    p ∈ edgeList n ↔ p.1 < p.2 ∧ p.2 < n := by
  simp only [edgeList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨u, _, v, ⟨hv, huv⟩, rfl⟩; exact ⟨huv, hv⟩
  · rintro ⟨h12, h2n⟩; exact ⟨p.1, h12.trans h2n, p.2, ⟨h2n, h12⟩, rfl⟩

private theorem edgeSetOfList_card_and_chi (n : ℕ) {s : List (ℕ × ℕ)} (hnd : s.Nodup)
    (hsub : ∀ p ∈ s, p ∈ edgeList n) (G : GraphBits n) :
    (edgeSetOfList n s).card = s.length ∧
      (graphChiInt n s (encodeGraphBits n G) : ℝ) = graphChi n (edgeSetOfList n s) G := by
  have hmem (e : Edge n) : e ∈ edgeSetOfList n s ↔ (e.1.1.val, e.1.2.val) ∈ s := by
    simp [edgeSetOfList]
  have htoEdge : ∀ p ∈ s, ∃ e : Edge n, (e.1.1.val, e.1.2.val) = p := fun p hp ↦ by
    obtain ⟨h12, h2n⟩ := (mem_edgeList_iff n p).mp (hsub p hp)
    exact ⟨⟨(⟨p.1, h12.trans h2n⟩, ⟨p.2, h2n⟩), h12⟩, rfl⟩
  have hbij : (edgeSetOfList n s).image (fun e : Edge n ↦ (e.1.1.val, e.1.2.val)) = s.toFinset := by
    ext p
    simp only [mem_image, hmem, List.mem_toFinset]
    constructor
    · rintro ⟨e, he, rfl⟩; exact he
    · intro hp; obtain ⟨e, rfl⟩ := htoEdge p hp; exact ⟨e, hp, rfl⟩
  have hinj : Function.Injective (fun e : Edge n ↦ (e.1.1.val, e.1.2.val)) := fun e₁ e₂ h ↦ by
    have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
    exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
  constructor
  · rw [← card_image_of_injective (edgeSetOfList n s) hinj, hbij, List.toFinset_card_of_nodup hnd]
  · rw [graphChi_eq_prod, graphChiInt, Int.cast_list_prod, List.map_map, ← List.prod_toFinset _ hnd,
      ← hbij, prod_image (fun _ _ _ _ h ↦ hinj h)]
    refine prod_congr rfl fun e _ ↦ ?_
    simp only [Function.comp_apply, encodeGraphBits_getD_fin G e.1.1 e.1.2, e.2, ↓reduceDIte]
    cases G e <;> simp [signOfBool_eq_ite]

/-- `lowDegBasisSubsets n d` is nonempty with head `[]`. -/
theorem lowDegBasisSubsets_cons (n : ℕ) :
    ∀ d : ℕ, ∃ rest : List (List (ℕ × ℕ)), lowDegBasisSubsets n d = [] :: rest
  | 0 => ⟨[], rfl⟩
  | d + 1 => by
    obtain ⟨rest, hrest⟩ := lowDegBasisSubsets_cons n d
    exact ⟨rest ++ sublistsOfLenExact (d + 1) (edgeList n), by simp [lowDegBasisSubsets, hrest]⟩

/-- Structural properties of `lowDegBasisSubsets n d`: every entry is nodup, valid, of length `≤ d`,
the list itself is nodup, and `edgeSetOfList n` bijects it onto `{S : Finset (Edge n) | |S| ≤
  d}`. -/
theorem lowDegBasisSubsets_props (n : ℕ) :
    ∀ k : ℕ,
      (∀ s ∈ lowDegBasisSubsets n k,
        s.Nodup ∧ s.length ≤ k ∧ ∀ p ∈ s, p ∈ edgeList n) ∧
      (lowDegBasisSubsets n k).Nodup ∧
      (∀ s₁ ∈ lowDegBasisSubsets n k, ∀ s₂ ∈ lowDegBasisSubsets n k,
        s₁.toFinset = s₂.toFinset → s₁ = s₂) ∧
      (∀ S : Finset (Edge n), S.card ≤ k →
        ∃ s ∈ lowDegBasisSubsets n k, edgeSetOfList n s = S)
  | 0 => by
    refine ⟨fun s hs ↦ ?_, by simp [lowDegBasisSubsets], fun s₁ h1 s₂ h2 _ ↦ ?_, fun S hS ↦ ?_⟩
    · simp only [lowDegBasisSubsets, List.mem_singleton] at hs; subst hs; simp
    · simp only [lowDegBasisSubsets, List.mem_singleton] at h1 h2; rw [h1, h2]
    · refine ⟨[], by simp [lowDegBasisSubsets], ?_⟩
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)]
      ext e; simp [edgeSetOfList]
  | k + 1 => by
    obtain ⟨hp1, hnd1, hinj1, hsurj1⟩ := lowDegBasisSubsets_props n k
    obtain ⟨hp2, hnd2, hinj2, hsurj2⟩ :=
      mem_sublistsOfLenExact_props (edgeList n) (edgeList_nodup n) (k + 1)
    simp only [lowDegBasisSubsets]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hL | hR
      · obtain ⟨hnd, hlen, hsub⟩ := hp1 s hL
        exact ⟨hnd, hlen.trans (Nat.le_succ k), hsub⟩
      · obtain ⟨hnd, hlen, hsub⟩ := hp2 s hR
        exact ⟨hnd, hlen.le, hsub⟩
    · rw [List.nodup_append]
      refine ⟨hnd1, hnd2, fun s₁ h1 s₂ h2 heq ↦ ?_⟩
      subst heq
      have := (hp1 s₁ h1).2.1
      have := (hp2 s₁ h2).2.1
      omega
    · intro s₁ h1 s₂ h2 hfeq
      rcases List.mem_append.mp h1 with h1L | h1R <;>
        rcases List.mem_append.mp h2 with h2L | h2R
      · exact hinj1 s₁ h1L s₂ h2L hfeq
      · exfalso
        have hc1 := List.toFinset_card_of_nodup (hp1 s₁ h1L).1
        have hc2 := List.toFinset_card_of_nodup (hp2 s₂ h2R).1
        have hle1 := (hp1 s₁ h1L).2.1
        have heq2 := (hp2 s₂ h2R).2.1
        rw [hfeq, hc2, heq2] at hc1; omega
      · exfalso
        have hc1 := List.toFinset_card_of_nodup (hp2 s₁ h1R).1
        have hc2 := List.toFinset_card_of_nodup (hp1 s₂ h2L).1
        have heq1 := (hp2 s₁ h1R).2.1
        have hle2 := (hp1 s₂ h2L).2.1
        rw [hfeq, hc2] at hc1; omega
      · exact hinj2 s₁ h1R s₂ h2R hfeq
    · intro S hS
      rcases Nat.eq_or_lt_of_le hS with heq | hlt
      · let S' : Finset (ℕ × ℕ) := S.image fun e ↦ (e.1.1.val, e.1.2.val)
        have hinjE : Function.Injective (fun e : Edge n ↦ (e.1.1.val, e.1.2.val)) :=
          fun e₁ e₂ h ↦ Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj h).1)
            (Fin.ext (Prod.mk.inj h).2))
        have hsub' : S' ⊆ (edgeList n).toFinset := by
          intro p hp
          obtain ⟨e, _, rfl⟩ := mem_image.mp hp
          rw [List.mem_toFinset, mem_edgeList_iff]
          exact ⟨e.2, e.1.2.isLt⟩
        have hcard' : S'.card = k + 1 := by rw [card_image_of_injective S hinjE, heq]
        obtain ⟨s, hs, hseq⟩ := hsurj2 S' hsub' hcard'
        refine ⟨s, List.mem_append_right _ hs, ?_⟩
        ext e
        simp only [edgeSetOfList, mem_filter, mem_univ, true_and, ← List.mem_toFinset, hseq,
          S', mem_image]
        exact ⟨fun ⟨e', he', heq'⟩ ↦ (hinjE heq') ▸ he', fun he ↦ ⟨e, he, rfl⟩⟩
      · obtain ⟨s, hs, hseq⟩ := hsurj1 S (Nat.lt_succ_iff.mp hlt)
        exact ⟨s, List.mem_append_left _ hs, hseq⟩

/-- Explicit `TractableBasis` for `lowDegreeGraphs n d` indexed directly by
`lowDegBasisSubsets n d` (with index `0` being `[] = ∅`). -/
noncomputable def lowDegTractableBasis (n d : ℕ) :
    TractableBasis (erdosRenyi n) (lowDegreeGraphs n d) (((n ^ 2 + 1 : ℕ) : ℝ) ^ d) := by
  classical
  have hpos : 0 < (lowDegBasisSubsets n d).length := by
    obtain ⟨rest, hrest⟩ := lowDegBasisSubsets_cons n d
    simp [hrest]
  obtain ⟨hp, hnd_all, hinj, hsurj⟩ := lowDegBasisSubsets_props n d
  let ℓ : ℕ := (lowDegBasisSubsets n d).length - 1
  have hlen : ℓ + 1 = (lowDegBasisSubsets n d).length := Nat.sub_add_cancel hpos
  let idxSet : Fin (ℓ + 1) → Finset (Edge n) :=
    fun j ↦ edgeSetOfList n ((lowDegBasisSubsets n d)[j.val]'(by omega))
  have hidx_inj : Function.Injective idxSet := by
    intro i j hij
    have hi_mem : (lowDegBasisSubsets n d)[i.val]'(by omega) ∈ lowDegBasisSubsets n d :=
      List.getElem_mem _
    have hj_mem : (lowDegBasisSubsets n d)[j.val]'(by omega) ∈ lowDegBasisSubsets n d :=
      List.getElem_mem _
    have htoFinset : ((lowDegBasisSubsets n d)[i.val]'(by omega)).toFinset =
        ((lowDegBasisSubsets n d)[j.val]'(by omega)).toFinset := by
      ext p
      simp only [List.mem_toFinset]
      constructor
      · intro hpi
        obtain ⟨h12, h2n⟩ := (mem_edgeList_iff n p).mp ((hp _ hi_mem).2.2 p hpi)
        let e : Edge n := ⟨(⟨p.1, h12.trans h2n⟩, ⟨p.2, h2n⟩), h12⟩
        have he : e ∈ idxSet i := by simp [idxSet, edgeSetOfList, e, hpi]
        rw [hij] at he
        simpa [idxSet, edgeSetOfList, e] using he
      · intro hpj
        obtain ⟨h12, h2n⟩ := (mem_edgeList_iff n p).mp ((hp _ hj_mem).2.2 p hpj)
        let e : Edge n := ⟨(⟨p.1, h12.trans h2n⟩, ⟨p.2, h2n⟩), h12⟩
        have he : e ∈ idxSet j := by simp [idxSet, edgeSetOfList, e, hpj]
        rw [← hij] at he
        simpa [idxSet, edgeSetOfList, e] using he
    have heq_list := hinj _ hi_mem _ hj_mem htoFinset
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_all).mp heq_list)
  have hℓ_le : ℓ + 1 ≤ (n ^ 2 + 1) ^ d := by
    have hsub : (univ.image idxSet) ⊆ univ.filter (fun S : Finset (Edge n) ↦ S.card ≤ d) := by
      intro S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      have hj_mem : (lowDegBasisSubsets n d)[j.val]'(by omega) ∈ lowDegBasisSubsets n d :=
        List.getElem_mem _
      have hcard := (edgeSetOfList_card_and_chi n (hp _ hj_mem).1 (hp _ hj_mem).2.2
        (fun _ ↦ false)).1
      exact mem_filter.mpr ⟨mem_univ _, hcard.le.trans (hp _ hj_mem).2.1⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ hidx_inj, card_univ, Fintype.card_fin] at hc
    exact hc.trans (card_edgeSubsets_le n d)
  let old := tractableBasis_lowDegreeGraphs n d
  refine
    { dim := ℓ
      dim_le := by exact_mod_cast (Nat.le_of_succ_le hℓ_le)
      basis := fun j ↦ graphChi n (idxSet j)
      basis_zero := by
        funext G
        obtain ⟨rest, hrest⟩ := lowDegBasisSubsets_cons n d
        have h0 : idxSet 0 = ∅ := by
          ext e; simp [idxSet, hrest, edgeSetOfList]
        simp [h0]
      orthonormal := ⟨fun i ↦ by rw [innerPMF_erdosRenyi_graphChi]; simp,
        fun i j hij ↦ by
          rw [innerPMF_erdosRenyi_graphChi]
          have : idxSet i ≠ idxSet j := fun h ↦ hij (hidx_inj h)
          simp [this]⟩
      span_eq := by
        rw [lowDegreeGraphs_eq_span]
        congr 1; ext f
        simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j, rfl⟩
          have hj_mem : (lowDegBasisSubsets n d)[j.val]'(by omega) ∈ lowDegBasisSubsets n d :=
            List.getElem_mem _
          have hcard := (edgeSetOfList_card_and_chi n (hp _ hj_mem).1 (hp _ hj_mem).2.2
            (fun _ ↦ false)).1
          exact ⟨idxSet j, hcard.le.trans (hp _ hj_mem).2.1, rfl⟩
        · rintro ⟨S, hS, rfl⟩
          obtain ⟨s, hs, hseq⟩ := hsurj S hS
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
          exact ⟨⟨i, by omega⟩, by simp [idxSet, hseq]⟩
      smooth := old.smooth }

/-- Length of `lowDegBasisSubsets n d` equals `(lowDegTractableBasis n d).dim + 1`. -/
theorem length_lowDegBasisSubsets (n d : ℕ) :
    (lowDegBasisSubsets n d).length = (lowDegTractableBasis n d).dim + 1 := by
  have hpos : 0 < (lowDegBasisSubsets n d).length := by
    obtain ⟨rest, hrest⟩ := lowDegBasisSubsets_cons n d
    simp [hrest]
  change (lowDegBasisSubsets n d).length = (lowDegBasisSubsets n d).length - 1 + 1
  omega

/-- Each entry of `lowDegBasisSubsets n d` evaluates via `graphChiInt` to the corresponding basis
function of `lowDegTractableBasis n d`. -/
theorem graphChiInt_lowDegBasisSubsets (n d : ℕ)
    (j : Fin ((lowDegTractableBasis n d).dim + 1)) (G : GraphBits n) :
    (graphChiInt n ((lowDegBasisSubsets n d)[j.val]'(by
        rw [length_lowDegBasisSubsets]; exact j.isLt)) (encodeGraphBits n G) : ℝ) =
      (lowDegTractableBasis n d).basis j G := by
  have hlt : j.val < (lowDegBasisSubsets n d).length := by
    rw [length_lowDegBasisSubsets]; exact j.isLt
  have hj_mem : (lowDegBasisSubsets n d)[j.val]'hlt ∈ lowDegBasisSubsets n d := List.getElem_mem _
  have hprops := (lowDegBasisSubsets_props n d).1 _ hj_mem
  exact (edgeSetOfList_card_and_chi n hprops.1 hprops.2.2 G).2

/-- Exact integer-to-real identity linking the list sum over `lowDegBasisSubsets n d` to
`approxHighDegreeVal (lowDegTractableBasis n d).basis z y` (where `z : Fin k₁` are `N`-samples
and `y : Fin k₂` are `M(x)`-samples). -/
theorem lowDeg_exact_int_numerator (n d k₁ k₂ : ℕ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (z : Fin k₁ → GraphBits n × Bool) (y : Fin k₂ → GraphBits n × Bool) :
    let zs := List.ofFn fun t : Fin k₁ ↦ (encodeGraphBits n (z t).1, (z t).2)
    let ys := List.ofFn fun r : Fin k₂ ↦ (encodeGraphBits n (y r).1, (y r).2)
    let signInt : Bool → ℤ := fun b ↦ if b then 1 else -1
    let num : ℤ := (k₁ : ℤ) * (ys.map fun p ↦ signInt p.2).sum -
      ((lowDegBasisSubsets n d).map fun s ↦
        (ys.map fun p ↦ graphChiInt n s p.1).sum *
          (zs.map fun p ↦ graphChiInt n s p.1 * signInt p.2).sum).sum
    approxHighDegreeVal (lowDegTractableBasis n d).basis z y =
      (num : ℝ) / ((k₁ : ℝ) * (k₂ : ℝ)) := by
  intro zs ys signInt num
  have hk₁R : (k₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk₁).ne'
  have hk₂R : (k₂ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk₂).ne'
  have hsign (b : Bool) : (signInt b : ℝ) = signOfBool b := by
    cases b <;> simp [signInt, signOfBool_eq_ite]
  have hS_A : ((ys.map fun p ↦ signInt p.2).sum : ℝ) = ∑ r : Fin k₂, signOfBool (y r).2 := by
    simp only [ys, List.map_ofFn, List.sum_ofFn, Int.cast_sum, Function.comp_apply]
    exact sum_congr rfl fun r _ ↦ hsign (y r).2
  have hbasis_sum :
      (((lowDegBasisSubsets n d).map fun s ↦
          (ys.map fun p ↦ graphChiInt n s p.1).sum *
            (zs.map fun p ↦ graphChiInt n s p.1 * signInt p.2).sum).sum : ℝ) =
        ∑ j : Fin ((lowDegTractableBasis n d).dim + 1),
          (∑ r : Fin k₂, (lowDegTractableBasis n d).basis j (y r).1) *
            (∑ t : Fin k₁, (lowDegTractableBasis n d).basis j (z t).1 * signOfBool (z t).2) := by
    have hlen := length_lowDegBasisSubsets n d
    have hlist_eq : lowDegBasisSubsets n d =
        List.ofFn fun j : Fin ((lowDegTractableBasis n d).dim + 1) ↦
          (lowDegBasisSubsets n d)[j.val]'(by omega) := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      rw [List.getElem_ofFn]
    conv_lhs => rw [hlist_eq]
    simp only [List.map_ofFn, List.sum_ofFn, Int.cast_sum, Int.cast_mul, Function.comp_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    congr 1
    · simp only [ys, List.map_ofFn, List.sum_ofFn, Int.cast_sum, Function.comp_apply]
      exact sum_congr rfl fun r _ ↦ graphChiInt_lowDegBasisSubsets n d j (y r).1
    · simp only [zs, List.map_ofFn, List.sum_ofFn, Int.cast_sum, Int.cast_mul, Function.comp_apply]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [graphChiInt_lowDegBasisSubsets n d j (z t).1, hsign]
  rw [approxHighDegreeVal_eq]
  simp only [num, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hS_A, hbasis_sum]
  rw [div_eq_div_iff hk₂R (mul_ne_zero hk₁R hk₂R)]
  have hswap :
      (∑ r : Fin k₂, ∑ j : Fin ((lowDegTractableBasis n d).dim + 1),
        (lowDegTractableBasis n d).basis j (y r).1 *
          ((∑ t : Fin k₁, (lowDegTractableBasis n d).basis j (z t).1 * signOfBool (z t).2) /
            (k₁ : ℝ))) * ((k₁ : ℝ) * (k₂ : ℝ)) =
      (∑ j : Fin ((lowDegTractableBasis n d).dim + 1),
        (∑ r : Fin k₂, (lowDegTractableBasis n d).basis j (y r).1) *
          (∑ t : Fin k₁, (lowDegTractableBasis n d).basis j (z t).1 * signOfBool (z t).2)) *
        (k₂ : ℝ) := by
    rw [sum_comm, sum_mul, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_mul]
    field_simp [hk₁R]
  rw [sum_sub_distrib, sub_mul, sub_mul, hswap]
  ring

end LowDegreeBasis

/-! ### Uniform Strict PPT Reduction Test -/

section PPTReductionTest

/-- Uniform strict PPT implementation of `reductionTest` on `lowDegreeGraphs n d`, using
`sampleErdosRenyiBits` (`k₁` samples `zs`), `pptPermutedVertexResample` (`k₂` samples `ys`),
exact integer evaluation of `approxHighDegreeVal`, and rational threshold `thrNum n / thrDen n`. -/
@[expose] noncomputable def pptReductionTest (d : ℕ) (A : Cslib.Crypto.Distinguisher)
    (num : ℕ → ℕ → ℕ) (wFn k₁ k₂ thrNum thrDen : ℕ → ℕ) : Cslib.Crypto.Distinguisher :=
  fun n gBits ↦ do
    let zs ← (List.range (k₁ n)).mapM fun _ ↦ do
      let h ← sampleErdosRenyiBits n
      let a ← A n h
      return (h, a)
    let ys ← (List.range (k₂ n)).mapM fun _ ↦ do
      let g' ← pptPermutedVertexResample num wFn n gBits
      let b ← A n g'
      return (g', b)
    let signInt : Bool → ℤ := fun b ↦ if b then 1 else -1
    let val : ℤ := (k₁ n : ℤ) * (ys.map fun p ↦ signInt p.2).sum -
      ((lowDegBasisSubsets n d).map fun s ↦
        (ys.map fun p ↦ graphChiInt n s p.1).sum *
          (zs.map fun p ↦ graphChiInt n s p.1 * signInt p.2).sum).sum
    return decide (thrNum n * (k₁ n * k₂ n) ≤ val.natAbs * thrDen n)

private def signIntBool (b : Bool) : ℤ := if b then 1 else -1

private theorem signIntBool_polyTime :
    ComputableInPolyTime signIntBool encBool encIntBin :=
  ComputableInPolyTime.id'.ite' (ComputableInPolyTime.const 1) (ComputableInPolyTime.const (-1))

private def chiSumBits (n : ℕ) (s : List (ℕ × ℕ)) (ys : List (List Bool × Bool)) : ℤ :=
  (ys.map fun p ↦ graphChiInt n s p.1).sum

private theorem chiSumBits_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) × List (List Bool × Bool) ↦ chiSumBits p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList (encPair encUnary encUnary))
        (encList (encPair encBits encBool)))) encIntBin := by
  let encS := encList (encPair encUnary encUnary)
  let encP := encPair encBits encBool
  let encL := encList encP
  let hIn := encPair encUnary (encPair encS encL)
  let hE := encPair hIn encP
  have hys : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) × List (List Bool × Bool) ↦ p.2.2) hIn encL :=
    ((ComputableInPolyTime.snd encS encL).comp
      (ComputableInPolyTime.snd encUnary (encPair encS encL))).of_enc_eq fun _ ↦ rfl
  have hn : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ) × List (List Bool × Bool)) ×
      (List Bool × Bool) ↦ q.1.1) hE encUnary :=
    ((ComputableInPolyTime.fst encUnary (encPair encS encL)).comp
      (ComputableInPolyTime.fst hIn encP)).of_enc_eq fun _ ↦ rfl
  have hs : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ) × List (List Bool × Bool)) ×
      (List Bool × Bool) ↦ q.1.2.1) hE encS :=
    ((ComputableInPolyTime.fst encS encL).comp
      ((ComputableInPolyTime.snd encUnary (encPair encS encL)).comp
        (ComputableInPolyTime.fst hIn encP))).of_enc_eq fun _ ↦ rfl
  have hg : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ) × List (List Bool × Bool)) ×
      (List Bool × Bool) ↦ q.2.1) hE encBits :=
    ((ComputableInPolyTime.fst encBits encBool).comp
      (ComputableInPolyTime.snd hIn encP)).of_enc_eq fun _ ↦ rfl
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ) × List (List Bool × Bool)) × (List Bool × Bool) ↦
        graphChiInt q.1.1 q.1.2.1 q.2.1) hE encIntBin :=
    (graphChiInt_polyTime.comp (hn.prod (hs.prod hg))).of_enc_eq fun _ ↦ rfl
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) × List (List Bool × Bool) ↦
        p.2.2.map fun q ↦ graphChiInt p.1 p.2.1 q.1) hIn (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput (f := fun p q ↦ graphChiInt p.1 p.2.1 q.1) hys hbody
  exact (ComputableInPolyTime.intBin_sum.comp hmap).of_enc_eq fun _ ↦ rfl

private def chiSignedSumBits (n : ℕ) (s : List (ℕ × ℕ)) (zs : List (List Bool × Bool)) : ℤ :=
  (zs.map fun p ↦ graphChiInt n s p.1 * signIntBool p.2).sum

private theorem chiSignedBody_polyTime :
    let encS := encList (encPair encUnary encUnary)
    let encP := encPair encBits encBool
    let encL := encList encP
    let hIn := encPair encUnary (encPair encS encL)
    ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ) × List (List Bool × Bool)) × (List Bool × Bool) ↦
        graphChiInt q.1.1 q.1.2.1 q.2.1 * signIntBool q.2.2) (encPair hIn encP) encIntBin := by
  intro encS encP encL hIn
  let hE := encPair hIn encP
  have hn : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ) × List (List Bool × Bool)) ×
      (List Bool × Bool) ↦ q.1.1) hE encUnary :=
    ((ComputableInPolyTime.fst encUnary (encPair encS encL)).comp
      (ComputableInPolyTime.fst hIn encP)).of_enc_eq fun _ ↦ rfl
  have hs : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ) × List (List Bool × Bool)) ×
      (List Bool × Bool) ↦ q.1.2.1) hE encS :=
    ((ComputableInPolyTime.fst encS encL).comp
      ((ComputableInPolyTime.snd encUnary (encPair encS encL)).comp
        (ComputableInPolyTime.fst hIn encP))).of_enc_eq fun _ ↦ rfl
  have hg : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ) × List (List Bool × Bool)) ×
      (List Bool × Bool) ↦ q.2.1) hE encBits :=
    ((ComputableInPolyTime.fst encBits encBool).comp
      (ComputableInPolyTime.snd hIn encP)).of_enc_eq fun _ ↦ rfl
  have hb : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ) × List (List Bool × Bool)) ×
      (List Bool × Bool) ↦ q.2.2) hE encBool :=
    ((ComputableInPolyTime.snd encBits encBool).comp
      (ComputableInPolyTime.snd hIn encP)).of_enc_eq fun _ ↦ rfl
  have hchi : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ) × List (List Bool × Bool)) × (List Bool × Bool) ↦
        graphChiInt q.1.1 q.1.2.1 q.2.1) hE encIntBin :=
    (graphChiInt_polyTime.comp (hn.prod (hs.prod hg))).of_enc_eq fun _ ↦ rfl
  have hsgn : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ) × List (List Bool × Bool)) × (List Bool × Bool) ↦
        signIntBool q.2.2) hE encIntBin :=
    (signIntBool_polyTime.comp hb).of_enc_eq fun _ ↦ rfl
  exact ComputableInPolyTime.intBin_mul' hchi hsgn

private theorem chiSignedSumBits_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) × List (List Bool × Bool) ↦ chiSignedSumBits p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList (encPair encUnary encUnary))
        (encList (encPair encBits encBool)))) encIntBin := by
  let encS := encList (encPair encUnary encUnary)
  let encP := encPair encBits encBool
  let encL := encList encP
  let hIn := encPair encUnary (encPair encS encL)
  have hzs : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) × List (List Bool × Bool) ↦ p.2.2) hIn encL :=
    ((ComputableInPolyTime.snd encS encL).comp
      (ComputableInPolyTime.snd encUnary (encPair encS encL))).of_enc_eq fun _ ↦ rfl
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun p q ↦ graphChiInt p.1 p.2.1 q.1 * signIntBool q.2) hzs chiSignedBody_polyTime
  exact ComputableInPolyTime.intBin_sum.comp hmap

private def pptReductionNum (d : ℕ) (k₁ : ℕ → ℕ)
    (n : ℕ) (zs ys : List (List Bool × Bool)) : ℤ :=
  (k₁ n : ℤ) * (ys.map fun p ↦ signIntBool p.2).sum -
    ((lowDegBasisSubsets n d).map fun s ↦
      chiSumBits n s ys * chiSignedSumBits n s zs).sum

private theorem pptReductionTermBody_polyTime :
    let encP := encPair encBits encBool
    let encL := encList encP
    let encS := encList (encPair encUnary encUnary)
    let hIn := encPair encUnary (encPair encL encL)
    ComputableInPolyTime
      (fun rs : (ℕ × List (List Bool × Bool) × List (List Bool × Bool)) × List (ℕ × ℕ) ↦
        chiSumBits rs.1.1 rs.2 rs.1.2.2 * chiSignedSumBits rs.1.1 rs.2 rs.1.2.1)
      (encPair hIn encS) encIntBin := by
  intro encP encL encS hIn
  let hRS := encPair hIn encS
  have hn : ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦ r.1) hIn encUnary :=
    ComputableInPolyTime.fst encUnary (encPair encL encL)
  have hzs : ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦ r.2.1) hIn encL :=
    ((ComputableInPolyTime.fst encL encL).comp
      (ComputableInPolyTime.snd encUnary (encPair encL encL))).of_enc_eq fun _ ↦ rfl
  have hys : ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦ r.2.2) hIn encL :=
    ((ComputableInPolyTime.snd encL encL).comp
      (ComputableInPolyTime.snd encUnary (encPair encL encL))).of_enc_eq fun _ ↦ rfl
  have hn' : ComputableInPolyTime
      (fun rs : (ℕ × List (List Bool × Bool) × List (List Bool × Bool)) × List (ℕ × ℕ) ↦ rs.1.1)
      hRS encUnary := (hn.comp (ComputableInPolyTime.fst hIn encS)).of_enc_eq fun _ ↦ rfl
  have hzs' : ComputableInPolyTime
      (fun rs : (ℕ × List (List Bool × Bool) × List (List Bool × Bool)) × List (ℕ × ℕ) ↦ rs.1.2.1)
      hRS encL := (hzs.comp (ComputableInPolyTime.fst hIn encS)).of_enc_eq fun _ ↦ rfl
  have hys' : ComputableInPolyTime
      (fun rs : (ℕ × List (List Bool × Bool) × List (List Bool × Bool)) × List (ℕ × ℕ) ↦ rs.1.2.2)
      hRS encL := (hys.comp (ComputableInPolyTime.fst hIn encS)).of_enc_eq fun _ ↦ rfl
  have hs' : ComputableInPolyTime
      (fun rs : (ℕ × List (List Bool × Bool) × List (List Bool × Bool)) × List (ℕ × ℕ) ↦ rs.2)
      hRS encS := ComputableInPolyTime.snd hIn encS
  have hchiY : ComputableInPolyTime
      (fun rs : (ℕ × List (List Bool × Bool) × List (List Bool × Bool)) × List (ℕ × ℕ) ↦
        chiSumBits rs.1.1 rs.2 rs.1.2.2) hRS encIntBin :=
    (chiSumBits_polyTime.comp (hn'.prod (hs'.prod hys'))).of_enc_eq fun _ ↦ rfl
  have hchiZ : ComputableInPolyTime
      (fun rs : (ℕ × List (List Bool × Bool) × List (List Bool × Bool)) × List (ℕ × ℕ) ↦
        chiSignedSumBits rs.1.1 rs.2 rs.1.2.1) hRS encIntBin :=
    (chiSignedSumBits_polyTime.comp (hn'.prod (hs'.prod hzs'))).of_enc_eq fun _ ↦ rfl
  exact ComputableInPolyTime.intBin_mul' hchiY hchiZ

private theorem pptReductionTerm1_polyTime {k₁ : ℕ → ℕ}
    (hk₁ : ComputableInPolyTime k₁ encUnary encUnary) :
    ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦
        (k₁ r.1 : ℤ) * (r.2.2.map fun p ↦ signIntBool p.2).sum)
      (encPair encUnary (encPair (encList (encPair encBits encBool))
        (encList (encPair encBits encBool)))) encIntBin := by
  let encP := encPair encBits encBool
  let encL := encList encP
  let hIn := encPair encUnary (encPair encL encL)
  have hn : ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦ r.1) hIn encUnary :=
    ComputableInPolyTime.fst encUnary (encPair encL encL)
  have hys : ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦ r.2.2) hIn encL :=
    ((ComputableInPolyTime.snd encL encL).comp
      (ComputableInPolyTime.snd encUnary (encPair encL encL))).of_enc_eq fun _ ↦ rfl
  have hSA_body : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool × Bool) × List (List Bool × Bool)) × (List Bool × Bool) ↦
        signIntBool q.2.2) (encPair hIn encP) encIntBin :=
    (signIntBool_polyTime.comp
      ((ComputableInPolyTime.snd encBits encBool).comp
        (ComputableInPolyTime.snd hIn encP))).of_enc_eq fun _ ↦ rfl
  have hSA : ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦
        (r.2.2.map fun p ↦ signIntBool p.2).sum) hIn encIntBin :=
    ComputableInPolyTime.intBin_sum.comp
      (ComputableInPolyTime.mapWithInput (f := fun _ p ↦ signIntBool p.2) hys hSA_body)
  have hk1_int : ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦ (k₁ r.1 : ℤ))
      hIn encIntBin :=
    (ComputableInPolyTime.intBin_natCast_unary.comp (hk₁.comp hn)).of_enc_eq fun _ ↦ rfl
  exact ComputableInPolyTime.intBin_mul' hk1_int hSA

private theorem intBin_map_sum {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {L : γ → List α} {f : γ → α → ℤ}
    (hL : ComputableInPolyTime L encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α ↦ f p.1 p.2) (encPair encIn encA) encIntBin) :
    ComputableInPolyTime (fun x ↦ ((L x).map (f x)).sum) encIn encIntBin :=
  ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput hL hf)

private theorem pptReductionTerm2_polyTime (d : ℕ) :
    ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦
        ((lowDegBasisSubsets r.1 d).map fun s ↦
          chiSumBits r.1 s r.2.2 * chiSignedSumBits r.1 s r.2.1).sum)
      (encPair encUnary (encPair (encList (encPair encBits encBool))
        (encList (encPair encBits encBool)))) encIntBin := by
  let encP := encPair encBits encBool
  let encL := encList encP
  let encS := encList (encPair encUnary encUnary)
  let hIn := encPair encUnary (encPair encL encL)
  have hn : ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦ r.1) hIn encUnary :=
    ComputableInPolyTime.fst encUnary (encPair encL encL)
  have hsubsets : ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦
        lowDegBasisSubsets r.1 d) hIn (encList encS) :=
    ((lowDegBasisSubsets_polyTime d).comp hn).of_enc_eq fun _ ↦ rfl
  exact intBin_map_sum
    (L := fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦
      lowDegBasisSubsets r.1 d)
    (f := fun r s ↦ chiSumBits r.1 s r.2.2 * chiSignedSumBits r.1 s r.2.1)
    hsubsets pptReductionTermBody_polyTime

private theorem pptReductionNum_polyTime (d : ℕ) {k₁ : ℕ → ℕ}
    (hk₁ : ComputableInPolyTime k₁ encUnary encUnary) :
    ComputableInPolyTime
      (fun r : ℕ × List (List Bool × Bool) × List (List Bool × Bool) ↦
        pptReductionNum d k₁ r.1 r.2.1 r.2.2)
      (encPair encUnary (encPair (encList (encPair encBits encBool))
        (encList (encPair encBits encBool)))) encIntBin :=
  ComputableInPolyTime.intBin_sub' (pptReductionTerm1_polyTime hk₁)
    (pptReductionTerm2_polyTime d)

/-- `pptReductionTest` is a uniform strict PPT distinguisher whenever `A` is PPT and the
parameter schedules `wFn`, `num`, `k₁`, `k₂`, `thrNum`, `thrDen` are polytime. -/
theorem isPPT_pptReductionTest (d : ℕ) {A : Cslib.Crypto.Distinguisher} (hA : IsPPT encBool A)
    {num : ℕ → ℕ → ℕ} {wFn k₁ k₂ thrNum thrDen : ℕ → ℕ}
    (hwFn : ComputableInPolyTime wFn encUnary encUnary)
    (hnum : ComputableInPolyTime (fun p : ℕ × ℕ ↦ num p.1 p.2)
      (encPair encUnary encUnary) encNat)
    (hk₁ : ComputableInPolyTime k₁ encUnary encUnary)
    (hk₂ : ComputableInPolyTime k₂ encUnary encUnary)
    (hthrNum : ComputableInPolyTime thrNum encUnary encNat)
    (hthrDen : ComputableInPolyTime thrDen encUnary encNat) :
    IsPPT encBool (pptReductionTest d A num wFn k₁ k₂ thrNum thrDen) := by
  have hA_on : IsPPTOn (encPair encUnary encBits) encBool (fun p : ℕ × List Bool ↦ A p.1 p.2) := hA
  have hM := isPPTOn_pptPermutedVertexResample hwFn hnum
  -- Step 1: Sampling `zs` (`k₁` samples from `erdosRenyi n`).
  have hZstep : IsPPTOn (encPair (encPair encUnary encBits) encUnary) (encPair encBits encBool)
      (fun q : (ℕ × List Bool) × ℕ ↦ do
        let h ← sampleErdosRenyiBits q.1.1
        let a ← A q.1.1 h
        return (h, a)) := by
    have hER : IsPPTOn (encPair (encPair encUnary encBits) encUnary) encBits
        (fun q : (ℕ × List Bool) × ℕ ↦ sampleErdosRenyiBits q.1.1) :=
      isPPTOn_sampleErdosRenyiBits.preprocess
        ((ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _))
    refine hER.bind_with ?_
    have hcall : IsPPTOn (encPair (encPair (encPair encUnary encBits) encUnary) encBits) encBool
        (fun r : ((ℕ × List Bool) × ℕ) × List Bool ↦ A r.1.1.1 r.2) :=
      hA_on.preprocess
        (((ComputableInPolyTime.fst encUnary encBits).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (ComputableInPolyTime.snd _ _))
    simpa only [bind_pure_comp] using hcall.map_with
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hZ : IsPPTOn (encPair encUnary encBits) (encList (encPair encBits encBool))
      (fun p : ℕ × List Bool ↦ (List.range (k₁ p.1)).mapM fun _ ↦ do
        let h ← sampleErdosRenyiBits p.1
        let a ← A p.1 h
        return (h, a)) :=
    IsPPTOn.mapMWith hZstep
      (ComputableInPolyTime.range.comp (hk₁.comp (ComputableInPolyTime.fst encUnary encBits)))
  -- Step 2: Sampling `ys` (`k₂` samples from `pptPermutedVertexResample`).
  let hMid := encPair (encPair encUnary encBits) (encList (encPair encBits encBool))
  have hYstep : IsPPTOn (encPair hMid encUnary) (encPair encBits encBool)
      (fun q : ((ℕ × List Bool) × List (List Bool × Bool)) × ℕ ↦ do
        let g' ← pptPermutedVertexResample num wFn q.1.1.1 q.1.1.2
        let b ← A q.1.1.1 g'
        return (g', b)) := by
    have hM' : IsPPTOn (encPair hMid encUnary) encBits
        (fun q : ((ℕ × List Bool) × List (List Bool × Bool)) × ℕ ↦
          pptPermutedVertexResample num wFn q.1.1.1 q.1.1.2) :=
      hM.preprocess
        ((ComputableInPolyTime.fst (encPair encUnary encBits) _).comp
          (ComputableInPolyTime.fst hMid encUnary))
    refine hM'.bind_with ?_
    have hcall : IsPPTOn (encPair (encPair hMid encUnary) encBits) encBool
        (fun r : (((ℕ × List Bool) × List (List Bool × Bool)) × ℕ) × List Bool ↦
          A r.1.1.1.1 r.2) :=
      hA_on.preprocess
        (((ComputableInPolyTime.fst encUnary encBits).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst hMid encUnary).comp
              (ComputableInPolyTime.fst _ _)))).prod
          (ComputableInPolyTime.snd _ _))
    simpa only [bind_pure_comp] using hcall.map_with
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hY : IsPPTOn hMid (encList (encPair encBits encBool))
      (fun q : (ℕ × List Bool) × List (List Bool × Bool) ↦
        (List.range (k₂ q.1.1)).mapM fun _ ↦ do
          let g' ← pptPermutedVertexResample num wFn q.1.1 q.1.2
          let b ← A q.1.1 g'
          return (g', b)) :=
    IsPPTOn.mapMWith hYstep
      (ComputableInPolyTime.range.comp
        (hk₂.comp ((ComputableInPolyTime.fst encUnary encBits).comp
          (ComputableInPolyTime.fst (encPair encUnary encBits) _))))
  -- Step 3: Deterministic exact-integer threshold decision.
  let hState := encPair hMid (encList (encPair encBits encBool))
  have hdecide : ComputableInPolyTime
      (fun r : ((ℕ × List Bool) × List (List Bool × Bool)) × List (List Bool × Bool) ↦
        let n := r.1.1.1
        let val := pptReductionNum d k₁ n r.1.2 r.2
        decide (thrNum n * (k₁ n * k₂ n) ≤ val.natAbs * thrDen n))
      hState encBool := by
    have hn : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List (List Bool × Bool)) × List (List Bool × Bool) ↦ r.1.1.1)
        hState encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst hMid _))
    have hzs : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List (List Bool × Bool)) × List (List Bool × Bool) ↦ r.1.2)
        hState (encList (encPair encBits encBool)) :=
      (ComputableInPolyTime.snd (encPair encUnary encBits) _).comp (ComputableInPolyTime.fst hMid _)
    have hys : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × List (List Bool × Bool)) × List (List Bool × Bool) ↦ r.2)
        hState (encList (encPair encBits encBool)) :=
      ComputableInPolyTime.snd hMid _
    have hval := (pptReductionNum_polyTime d hk₁).comp (hn.prod (hzs.prod hys))
    have hLHS := ComputableInPolyTime.binary_mul' (hthrNum.comp hn)
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul' (hk₁.comp hn) (hk₂.comp hn)))
    have hRHS := ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.intBin_natAbs.comp hval) (hthrDen.comp hn)
    exact ComputableInPolyTime.binary_le' hLHS hRHS
  change IsPPTOn (encPair encUnary encBits) encBool
    (fun p : ℕ × List Bool ↦ pptReductionTest d A num wFn k₁ k₂ thrNum thrDen p.1 p.2)
  unfold pptReductionTest
  exact hZ.bind_with (by simpa only [bind_pure_comp] using hY.map_with hdecide)

/-- TV distance bound between `pptReductionTest` and the semantic `reductionTest` on
`lowDegTractableBasis n d` at threshold `τ = thrNum n / thrDen n`. -/
theorem dist_runDistinguisher_pptReductionTest_le (d : ℕ) (A : Cslib.Crypto.Distinguisher)
    (num : ℕ → ℕ → ℕ) (wFn k₁ k₂ thrNum thrDen : ℕ → ℕ) (n : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (happrox : |((min (2 ^ wFn n) (num n (wFn n)) : ℕ) : ℝ) / ((2 ^ wFn n : ℕ) : ℝ) - p| ≤
      1 / ((2 ^ wFn n : ℕ) : ℝ))
    (hk₁ : 0 < k₁ n) (hk₂ : 0 < k₂ n) (hthrDen : 0 < thrDen n) (G : GraphBits n) :
    dist (runDistinguisher (pptReductionTest d A num wFn k₁ k₂ thrNum thrDen) n G)
      (reductionTest (permutedVertexResample n p hp0 hp1) (erdosRenyi n)
        (lowDegTractableBasis n d).basis (runDistinguisher A n) (k₁ n) (k₂ n)
        ((thrNum n : ℝ) / (thrDen n : ℝ)) G) ≤
      (k₂ n : ℝ) * (((n : ℝ) + (n : ℝ) ^ 2) / ((2 ^ wFn n : ℕ) : ℝ)) := by
  obtain ⟨μ, hμ_eval, hμ_dist⟩ :=
    eval_pptPermutedVertexResample_approx num wFn n hp0 hp1 happrox G
  let M := permutedVertexResample n p hp0 hp1
  let B := runDistinguisher A n
  let Q₁ : PMF (GraphBits n × Bool) := samplePair (erdosRenyi n) B
  let Q₂ : PMF (GraphBits n × Bool) := samplePair μ B
  let Q₂' : PMF (GraphBits n × Bool) := samplePair (M.step G) B
  let decideFn : (Fin (k₁ n) → GraphBits n × Bool) × (Fin (k₂ n) → GraphBits n × Bool) → Bool :=
    fun zy ↦ decide ((thrNum n : ℝ) / (thrDen n : ℝ) ≤
      |approxHighDegreeVal (lowDegTractableBasis n d).basis zy.1 zy.2|)
  have hdec_eq (z : Fin (k₁ n) → GraphBits n × Bool) (y : Fin (k₂ n) → GraphBits n × Bool) :
      let zs := List.ofFn fun t : Fin (k₁ n) ↦ (encodeGraphBits n (z t).1, (z t).2)
      let ys := List.ofFn fun r : Fin (k₂ n) ↦ (encodeGraphBits n (y r).1, (y r).2)
      let signInt : Bool → ℤ := fun b ↦ if b then 1 else -1
      let val : ℤ := (k₁ n : ℤ) * (ys.map fun p ↦ signInt p.2).sum -
        ((lowDegBasisSubsets n d).map fun s ↦
          (ys.map fun p ↦ graphChiInt n s p.1).sum *
            (zs.map fun p ↦ graphChiInt n s p.1 * signInt p.2).sum).sum
      decide (thrNum n * (k₁ n * k₂ n) ≤ val.natAbs * thrDen n) = decideFn (z, y) := by
    intro zs ys signInt val
    have hval := lowDeg_exact_int_numerator n d (k₁ n) (k₂ n) hk₁ hk₂ z y
    have hden_pos : (0 : ℝ) < (thrDen n : ℝ) := Nat.cast_pos.mpr hthrDen
    have hk_pos : (0 : ℝ) < (k₁ n : ℝ) * (k₂ n : ℝ) := by positivity
    have hiff : thrNum n * (k₁ n * k₂ n) ≤ val.natAbs * thrDen n ↔
        (thrNum n : ℝ) / (thrDen n : ℝ) ≤
          |approxHighDegreeVal (lowDegTractableBasis n d).basis z y| := by
      rw [hval, abs_div, abs_of_pos hk_pos, div_le_div_iff₀ hden_pos hk_pos]
      have habs : |(val : ℝ)| = (val.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs]
      exact_mod_cast Iff.rfl
    exact Bool.eq_iff_iff.mpr (by simpa only [decideFn, decide_eq_true_eq] using hiff)
  have hPPT_eq : runDistinguisher (pptReductionTest d A num wFn k₁ k₂ thrNum thrDen) n G =
      ((iidPMF (k₁ n) Q₁).bind fun z ↦ (iidPMF (k₂ n) Q₂).map fun y ↦ (z, y)).map decideFn := by
    have hZ_step : ProbComp.eval (do
          let h ← sampleErdosRenyiBits n
          let a ← A n h
          return (h, a)) = Q₁.map (fun p ↦ (encodeGraphBits n p.1, p.2)) := by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleErdosRenyiBits, PMF.bind_map,
        Q₁, samplePair_eq_bind, PMF.map_bind]
      congr 1; funext H
      simp only [Function.comp_apply, PMF.map_comp, B, runDistinguisher_eq_eval]
      rfl
    have hY_step : ProbComp.eval (do
          let g' ← pptPermutedVertexResample num wFn n (encodeGraphBits n G)
          let b ← A n g'
          return (g', b)) = Q₂.map (fun p ↦ (encodeGraphBits n p.1, p.2)) := by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, hμ_eval, PMF.bind_map, Q₂,
        samplePair_eq_bind,
        PMF.map_bind]
      congr 1; funext H
      simp only [Function.comp_apply, PMF.map_comp, B, runDistinguisher_eq_eval]
      rfl
    have hZ_law : ProbComp.eval ((List.range (k₁ n)).mapM fun _ ↦ do
          let h ← sampleErdosRenyiBits n
          let a ← A n h
          return (h, a)) =
        (iidPMF (k₁ n) Q₁).map (fun z ↦ List.ofFn fun t ↦ (encodeGraphBits n (z t).1,
          (z t).2)) := by
      rw [Cslib.ProbComp.eval_mapM_range]
      simp_rw [hZ_step, Cslib.Probability.PMF.piFin_const, Cslib.Probability.PMF.iid_map,
        ← iidPMF_eq_cslib_iid, PMF.map_comp]
      rfl
    have hY_law : ProbComp.eval ((List.range (k₂ n)).mapM fun _ ↦ do
          let g' ← pptPermutedVertexResample num wFn n (encodeGraphBits n G)
          let b ← A n g'
          return (g', b)) =
        (iidPMF (k₂ n) Q₂).map (fun y ↦ List.ofFn fun r ↦ (encodeGraphBits n (y r).1,
          (y r).2)) := by
      rw [Cslib.ProbComp.eval_mapM_range]
      simp_rw [hY_step, Cslib.Probability.PMF.piFin_const, Cslib.Probability.PMF.iid_map,
        ← iidPMF_eq_cslib_iid, PMF.map_comp]
      rfl
    simp only [runDistinguisher_eq_eval, pptReductionTest, ProbComp.eval_bind, ProbComp.eval_pure,
      hZ_law, hY_law, PMF.bind_map, PMF.map_bind]
    congr 1; funext z
    simp only [Function.comp_apply, PMF.map_comp]
    change ((iidPMF (k₂ n) Q₂).map fun y ↦ _) = ((iidPMF (k₂ n) Q₂).map fun y ↦ decideFn (z, y))
    congr 1; funext y
    exact hdec_eq z y
  have hSem_eq : reductionTest M (erdosRenyi n) (lowDegTractableBasis n d).basis B (k₁ n) (k₂ n)
        ((thrNum n : ℝ) / (thrDen n : ℝ)) G =
      ((iidPMF (k₁ n) Q₁).bind fun z ↦ (iidPMF (k₂ n) Q₂').map fun y ↦ (z, y)).map decideFn :=
    rfl
  rw [hPPT_eq, hSem_eq]
  refine (Cslib.Probability.PMF.dist_map_le _ _ _).trans ?_
  refine dist_bind_right_le (iidPMF (k₁ n) Q₁) _ _ fun z ↦ ?_
  refine (Cslib.Probability.PMF.dist_map_le _ _ _).trans ?_
  refine (dist_iidPMF_le (k₂ n) Q₂ Q₂').trans ?_
  have hQ : dist Q₂ Q₂' ≤ dist μ (M.step G) :=
    Cslib.Probability.PMF.dist_bind_le μ (M.step G) (fun H ↦ (B H).map fun b ↦ (H, b))
  exact mul_le_mul_of_nonneg_left (hQ.trans hμ_dist) (Nat.cast_nonneg _)

end PPTReductionTest

/-! ### Strict PPT Edge-Counting Distinguisher (`cor:ldlr-value` Optimality Remark) -/

section EdgeCountTest

/-- Count the number of undirected edges (`u < v`) present in a graph bitstring `gBits`. -/
@[expose] def countEdgesBits (n : ℕ) (gBits : List Bool) : ℕ :=
  (edgeList n).countP fun e ↦ gBits.getD (e.1 * n + e.2) false

/-- `countEdgesBits` is computable in polynomial time. -/
theorem countEdgesBits_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ countEdgesBits p.1 p.2)
      (encPair encUnary encBits) encUnary := by
  unfold countEdgesBits
  refine ComputableInPolyTime.countPWithInput
    (edgeList_polyTime.comp (ComputableInPolyTime.fst encUnary encBits)) ?_
  let hE := encPair (encPair encUnary encBits) (encPair encUnary encUnary)
  have hn : ComputableInPolyTime (fun q : (ℕ × List Bool) × (ℕ × ℕ) ↦ q.1.1) hE encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
  have hg : ComputableInPolyTime (fun q : (ℕ × List Bool) × (ℕ × ℕ) ↦ q.1.2) hE encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _)
  have he1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × (ℕ × ℕ) ↦ q.2.1) hE encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
  have he2 : ComputableInPolyTime (fun q : (ℕ × List Bool) × (ℕ × ℕ) ↦ q.2.2) hE encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.bitsGetDWithInput hg
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' he1 hn) he2) false

/-- On `encodeGraphBits n G`, `countEdgesBits n` equals the exact edge count of `G`. -/
theorem countEdgesBits_encodeGraphBits (n : ℕ) (G : GraphBits n) :
    countEdgesBits n (encodeGraphBits n G) = (univ.filter fun e : Edge n ↦ G e = true).card := by
  unfold countEdgesBits
  rw [List.countP_eq_length_filter]
  have hnd : ((edgeList n).filter fun e ↦ (encodeGraphBits n G).getD (e.1 * n + e.2) false).Nodup :=
    (edgeList_nodup n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hinj : Function.Injective (fun e : Edge n ↦ (e.1.1.val, e.1.2.val)) := fun e₁ e₂ h ↦
    Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2))
  rw [← card_image_of_injective _ hinj]
  congr 1; ext p
  simp only [List.mem_toFinset, List.mem_filter, mem_edgeList_iff, mem_image, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨h12, h2n⟩, hbit⟩
    let e : Edge n := ⟨(⟨p.1, h12.trans h2n⟩, ⟨p.2, h2n⟩), h12⟩
    refine ⟨e, ?_, rfl⟩
    have hget := encodeGraphBits_getD_fin G e.1.1 e.1.2
    have hlt : e.1.1 < e.1.2 := h12
    simp only [hlt, ↓reduceDIte] at hget
    exact hget.symm.trans hbit
  · rintro ⟨e, hGe, rfl⟩
    refine ⟨⟨e.2, e.1.2.isLt⟩, ?_⟩
    have hget := encodeGraphBits_getD_fin G e.1.1 e.1.2
    simp only [e.2, ↓reduceDIte] at hget
    exact hget.trans hGe

/-- Uniform strict PPT edge-counting distinguisher (`intro.tex:96-98`): outputs `true` iff the
input graph has strictly more than $\binom{n}{2} / 2$ edges (i.e.,
  $2 \cdot |E(G)| > \binom{n}{2}$). -/
@[expose] noncomputable def edgeCountTest : Cslib.Crypto.Distinguisher :=
  fun n gBits ↦ pure (decide (n * (n - 1) / 2 < 2 * countEdgesBits n gBits))

/-- `edgeCountTest` is uniformly strict PPT. -/
theorem isPPT_edgeCountTest : IsPPT encBool edgeCountTest := by
  change IsPPTOn (encPair encUnary encBits) encBool
    (fun p : ℕ × List Bool ↦ pure (decide (p.1 * (p.1 - 1) / 2 < 2 * countEdgesBits p.1 p.2)))
  have hcomp : ComputableInPolyTime
      (fun p : ℕ × List Bool ↦ decide (p.1 * (p.1 - 1) / 2 < 2 * countEdgesBits p.1 p.2))
      (encPair encUnary encBits) encBool := by
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1)
        (encPair encUnary encBits) encUnary := ComputableInPolyTime.fst encUnary encBits
    have hprod_bin : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1 * (p.1 - 1))
        (encPair encUnary encBits) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul' hn
          (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)))
    have hLHS : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1 * (p.1 - 1) / 2)
        (encPair encUnary encBits) encNat :=
      ComputableInPolyTime.binary_div' hprod_bin (ComputableInPolyTime.const 2)
    have hRHS : ComputableInPolyTime (fun p : ℕ × List Bool ↦ 2 * countEdgesBits p.1 p.2)
        (encPair encUnary encBits) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) countEdgesBits_polyTime)
    exact ComputableInPolyTime.binary_lt' hLHS hRHS
  have hseed := IsPPTOn.of_seeded (count := fun _ : ℕ × List Bool ↦ 0)
    (ComputableInPolyTime.const 0)
    (hcomp.comp (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))
  exact hseed.congr fun p ↦ by simp [Cslib.BitString.sampleList]

/-- Semantic evaluation of `edgeCountTest` on a graph `G : GraphBits n`. -/
theorem runDistinguisher_edgeCountTest_eq (n : ℕ) (G : GraphBits n) :
    runDistinguisher edgeCountTest n G =
      PMF.pure (decide (n.choose 2 < 2 * (univ.filter fun e : Edge n ↦ G e = true).card)) := by
  simp only [runDistinguisher_eq_eval, edgeCountTest, ProbComp.eval_pure,
    countEdgesBits_encodeGraphBits,
    Nat.choose_two_right]

end EdgeCountTest

end Papers.arxiv_2505_01990
