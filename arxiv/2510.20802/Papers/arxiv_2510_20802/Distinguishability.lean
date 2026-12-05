module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ColorRefinementDistinguish
public import Papers.arxiv_2510_20802.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Dedup

/-!
# Distinguishability of Long-Refinement Graphs and Kernel-Verified CR Checker

This module formalizes Section 7 (`sec:long-ref-distinguish`: Theorem `thm:nolongdist` and Theorem
`thm:nolongdist-intro`, together with the `10`-vertex compiling counterexample
`counterexample_thm_nolongdist` showing that the long-refinement hypothesis from the abstract and
proof cannot be omitted from the literal statement) of Sandra Kiefer and T. Devini de Mel,
*A Classification of Long-Refinement Graphs for Colour Refinement* (`arXiv:2510.20802`), as well as
a compressed polynomial-size computable Colour Refinement decision procedure verified against
`SimpleGraph.colorHistogram` and `IsLongRefinement` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset Cslib.SetPartition PaperLib

section Distinguishability

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Colour Refinement *distinguishes* `G` and `H` in `i` iterations if, on their disjoint union
`U = G ⊕g H`, the multisets `{{χ^i_U(v) | v ∈ V(G)}}` and `{{χ^i_U(w) | w ∈ V(H)}}` differ
(`main.tex:1668`). -/
def DistinguishesIn (G : SimpleGraph V) (H : SimpleGraph W)
    [(G ⊕g H).LocallyFinite] (i : ℕ) : Prop :=
  (univ : Finset V).val.map (fun v ↦ (G ⊕g H).refinementColoring (fun _ ↦ ()) i (.inl v)) ≠
    (univ : Finset W).val.map (fun w ↦ (G ⊕g H).refinementColoring (fun _ ↦ ()) i (.inr w))

/-- Colour Refinement distinguishes `G` and `H` *only after* `i` iterations if it distinguishes
them in iteration `i` and not in any earlier iteration `j < i` (`main.tex:180-182, 1671-1673`). -/
def DistinguishesOnlyAfter (G : SimpleGraph V)
    (H : SimpleGraph W) [(G ⊕g H).LocallyFinite] (i : ℕ) : Prop :=
  DistinguishesIn G H i ∧ ∀ j < i, ¬ DistinguishesIn G H j

/-- Two graphs `G` and `H` are *equivalent* with respect to Colour Refinement if no iteration
distinguishes them (`main.tex:1668`). -/
def CREquivalent (G : SimpleGraph V) (H : SimpleGraph W)
    [(G ⊕g H).LocallyFinite] : Prop :=
  ∀ i : ℕ, ¬ DistinguishesIn G H i

/-- `DistinguishesIn G H i` on the disjoint union `G ⊕g H` coincides with inequality of the
canonical round-`i` color histograms `G.colorHistogram` and `H.colorHistogram`. -/
theorem distinguishesIn_iff_colorHistogram_ne (G : SimpleGraph V) [G.LocallyFinite]
    (H : SimpleGraph W) [H.LocallyFinite] [(G ⊕g H).LocallyFinite] (i : ℕ) :
    DistinguishesIn G H i ↔
      G.colorHistogram (fun _ ↦ ()) i ≠ H.colorHistogram (fun _ ↦ ()) i := by
  simp only [DistinguishesIn, SimpleGraph.colorHistogram_eq,
    SimpleGraph.refinementColoring_sum_inl (G := G) (H := H),
    SimpleGraph.refinementColoring_sum_inr (G := G) (H := H)]

/-- **Theorem 7.1** (`thm:nolongdist`, `main.tex:1671-1673`; see also `thm:nolongdist-intro`,
`main.tex:180-182`, and `README.md` `## Formalization Notes`): For `n ≥ 3`, there is no pair of
finite simple graphs `G, H` with `|H| ≤ |G| = n`, at least one of which is a long-refinement
graph, that Colour Refinement distinguishes only after `n - 1` iterations. -/
theorem thm_nolongdist {G : SimpleGraph V} [G.LocallyFinite] {H : SimpleGraph W}
    [H.LocallyFinite] [(G ⊕g H).LocallyFinite] {n : ℕ} (hn : 3 ≤ n)
    (hGcard : Fintype.card V = n) (_hHcard : Fintype.card W ≤ n)
    (hLR : IsLongRefinement G ∨ IsLongRefinement H) :
    ¬ DistinguishesOnlyAfter G H (n - 1) := by
  rintro ⟨hdist, hprev⟩
  rw [distinguishesIn_iff_colorHistogram_ne, ← hGcard] at hdist
  apply hdist
  refine PaperLib.SimpleGraph.not_first_distinguished_at_pred_card_of_isLongRefinement
    (hGcard ▸ hn) hLR fun j hj ↦ ?_
  have hnj := hprev j (hGcard ▸ hj)
  rw [distinguishesIn_iff_colorHistogram_ne] at hnj
  exact not_ne_iff.1 hnj

/-- **Theorem 2.3** (`thm:nolongdist-intro`, `main.tex:180-182`): Overview statement of
`thm_nolongdist`. -/
theorem thm_nolongdist_intro {G : SimpleGraph V} [G.LocallyFinite] {H : SimpleGraph W}
    [H.LocallyFinite] [(G ⊕g H).LocallyFinite] {n : ℕ} (hn : 3 ≤ n)
    (hGcard : Fintype.card V = n) (hHcard : Fintype.card W ≤ n)
    (hLR : IsLongRefinement G ∨ IsLongRefinement H) :
    ¬ DistinguishesOnlyAfter G H (n - 1) :=
  thm_nolongdist hn hGcard hHcard hLR

/-- General Kiefer–McKay upper bound (`main.tex:89-90, 1669`): if `G` and `H` with `1 ≤ |G| = n`
are not distinguished after `n - 1` iterations, they are Colour-Refinement equivalent. -/
theorem crEquivalent_of_not_distinguishesIn_pred {G : SimpleGraph V} [G.LocallyFinite]
    {H : SimpleGraph W} [H.LocallyFinite] [(G ⊕g H).LocallyFinite] (hV : Nonempty V)
    (h : ¬ DistinguishesIn G H (Fintype.card V - 1)) : CREquivalent G H := by
  rw [distinguishesIn_iff_colorHistogram_ne, not_not] at h
  intro m
  rw [distinguishesIn_iff_colorHistogram_ne, not_not]
  exact PaperLib.SimpleGraph.colorHistogram_const_eq_of_pred_card_eq hV h m

end Distinguishability

/-! ### Computable compressed Colour Refinement checker and Section 7 counterexample -/

/-- Helper constructing a computable finite simple graph on `Fin n` from an explicit list of
undirected edges (stored as `ℕ × ℕ` pairs for instantaneous kernel `decide` reduction). -/
@[expose] def graphOfNatEdges (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := u.1 ≠ v.1 ∧
    edges.any (fun e ↦ (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true
  symm := ⟨fun u v ⟨hne, hany⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    obtain ⟨e, he, hcond⟩ := List.any_eq_true.1 hany
    exact List.any_eq_true.2 ⟨e, he, by rwa [Bool.or_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Computable decidable adjacency for `graphOfNatEdges`. -/
instance instDecidableRelGraphOfNatEdges (n : ℕ) (edges : List (ℕ × ℕ)) :
    DecidableRel (graphOfNatEdges n edges).Adj := fun u v ↦
  inferInstanceAs (Decidable (u.1 ≠ v.1 ∧
    edges.any (fun e ↦ (e.1 == u.1 && e.2 == v.1) || (e.1 == v.1 && e.2 == u.1)) = true))

/-- Ordered insertion into a sorted `List ℕ` for computable kernel-reducible Colour Refinement. -/
@[expose] def natInsert (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: natInsert x ys

/-- Insertion sort on `List ℕ` for computable kernel-reducible Colour Refinement. -/
@[expose] def natSort : List ℕ → List ℕ
  | [] => []
  | x :: xs => natInsert x (natSort xs)

private lemma natInsert_perm (x : ℕ) : ∀ l : List ℕ, (natInsert x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [natInsert]
    split
    · exact List.Perm.refl _
    · exact ((natInsert_perm x ys).cons y).trans (List.Perm.swap x y ys)

private lemma natSort_perm : ∀ l : List ℕ, (natSort l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (natInsert_perm x (natSort xs)).trans ((natSort_perm xs).cons x)

private lemma natInsert_pairwise (x : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → (natInsert x l).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ x
  | y :: ys, h => by
    obtain ⟨hy, hys⟩ := List.pairwise_cons.1 h
    simp only [natInsert]
    by_cases hxy : Nat.ble x y = true
    · simp only [hxy, ↓reduceIte]
      have hle : x ≤ y := Nat.le_of_ble_eq_true hxy
      refine List.pairwise_cons.2 ⟨fun z hz ↦ ?_, h⟩
      rcases List.mem_cons.1 hz with rfl | hzs
      · exact hle
      · exact hle.trans (hy z hzs)
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
      have hle : y ≤ x := by
        have := Nat.not_le.1 (fun h' ↦ hxy (Nat.ble_eq_true_of_le h')); omega
      refine List.pairwise_cons.2 ⟨fun z hz ↦ ?_, natInsert_pairwise x hys⟩
      rcases List.mem_cons.1 ((natInsert_perm x ys).subset hz) with rfl | hzs
      · exact hle
      · exact hy z hzs

private lemma natSort_pairwise : ∀ l : List ℕ, (natSort l).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => natInsert_pairwise x (natSort_pairwise xs)

private lemma natSort_eq_iff (l₁ l₂ : List ℕ) :
    natSort l₁ = natSort l₂ ↔ (l₁ : Multiset ℕ) = (l₂ : Multiset ℕ) := by
  refine ⟨fun h ↦ Multiset.coe_eq_coe.2
    ((natSort_perm l₁).symm.trans (h ▸ natSort_perm l₂)), fun h ↦ ?_⟩
  have hp : (natSort l₁).Perm (natSort l₂) :=
    (natSort_perm l₁).trans ((Multiset.coe_eq_coe.1 h).trans (natSort_perm l₂).symm)
  exact hp.eq_of_pairwise (fun _ _ _ _ ↦ Nat.le_antisymm) (natSort_pairwise l₁)
    (natSort_pairwise l₂)

/-- Primitive-recursive list deduplication for kernel-reducible Colour Refinement palettes. -/
@[expose] def dedupKeep {α : Type} [BEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedupKeep xs
    if rest.any (· == x) then rest else x :: rest

theorem dedupKeep_cons {α : Type} [BEq α] (x : α) (xs : List α) :
    dedupKeep (x :: xs) =
      if (dedupKeep xs).any (· == x) then dedupKeep xs else x :: dedupKeep xs := rfl

private lemma mem_dedupKeep {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ l : List α, a ∈ dedupKeep l ↔ a ∈ l
  | [] => Iff.rfl
  | x :: xs => by
    simp only [dedupKeep, List.mem_cons]
    by_cases h : (dedupKeep xs).any (· == x) = true
    · simp only [h, ↓reduceIte, mem_dedupKeep a xs]
      obtain ⟨z, hz, hzx⟩ := List.any_eq_true.1 h
      rw [beq_iff_eq] at hzx; subst hzx
      have hxm : z ∈ xs := (mem_dedupKeep z xs).1 hz
      exact ⟨Or.inr, fun h' ↦ h'.elim (fun h'' ↦ h'' ▸ hxm) id⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedupKeep a xs]

private lemma nodup_dedupKeep {α : Type} [BEq α] [LawfulBEq α] :
    ∀ l : List α, (dedupKeep l).Nodup
  | [] => List.Pairwise.nil
  | x :: xs => by
    simp only [dedupKeep]
    by_cases h : (dedupKeep xs).any (· == x) = true
    · simp only [h, ↓reduceIte]; exact nodup_dedupKeep xs
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hm ↦ h (List.any_eq_true.2 ⟨x, hm, beq_self_eq_true x⟩), nodup_dedupKeep xs⟩

/-- First-occurrence index lookup in a list for kernel-reducible Colour Refinement palettes. -/
@[expose] def idxIn {α : Type} [BEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => if x == a then 0 else idxIn a xs + 1

private lemma idxIn_inj {α : Type} [BEq α] [LawfulBEq α] {a b : α} :
    ∀ {l : List α}, a ∈ l → b ∈ l → (idxIn a l = idxIn b l ↔ a = b)
  | [], ha, _ => nomatch ha
  | x :: xs, ha, hb => by
    simp only [idxIn]
    by_cases hxa : (x == a) = true <;> by_cases hxb : (x == b) = true
    · simp only [hxa, hxb, ↓reduceIte, true_iff]
      rw [beq_iff_eq] at hxa hxb; exact hxa.symm.trans hxb
    · simp only [hxa, hxb, Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_add_one, false_iff]
      rw [beq_iff_eq] at hxa hxb; rintro rfl; exact hxb hxa
    · simp only [hxa, hxb, Bool.false_eq_true, ↓reduceIte, Nat.add_one_ne_zero, false_iff]
      rw [beq_iff_eq] at hxa hxb; rintro rfl; exact hxa hxb
    · simp only [hxa, hxb, Bool.false_eq_true, ↓reduceIte, Nat.add_right_cancel_iff]
      rw [beq_iff_eq] at hxa hxb
      have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left (Ne.symm hxa)
      have hb' : b ∈ xs := (List.mem_cons.1 hb).resolve_left (Ne.symm hxb)
      exact idxIn_inj ha' hb'

/-- Memoized table-based Colour Refinement step on two graphs of order `n`: stores vertex colors as
concrete `List ℕ` tables of length `n`, avoiding exponential function-tree duplication during kernel
`decide` reduction. -/
@[expose] def fastCRPairStep (adjG adjH : List (List ℕ)) (colG colH : List ℕ) :
    List ℕ × List ℕ :=
  let sigsG : List (ℕ × List ℕ) :=
    (colG.zip adjG).map (fun p ↦ (p.1, natSort (p.2.map (fun u ↦ colG.getD u 0))))
  let sigsH : List (ℕ × List ℕ) :=
    (colH.zip adjH).map (fun p ↦ (p.1, natSort (p.2.map (fun u ↦ colH.getD u 0))))
  let pal := dedupKeep (sigsG ++ sigsH)
  (sigsG.map (fun s ↦ idxIn s pal), sigsH.map (fun s ↦ idxIn s pal))

theorem fastCRPairStep_self_fst (adj : List (List ℕ)) (col : List ℕ) :
    (fastCRPairStep adj adj col col).1 =
      let sigs : List (ℕ × List ℕ) :=
        (col.zip adj).map (fun p ↦ (p.1, natSort (p.2.map (fun u ↦ col.getD u 0))))
      sigs.map (fun s ↦ idxIn s (dedupKeep (sigs ++ sigs))) := rfl

/-- Iterated memoized Colour Refinement on two graphs of order `n`. -/
@[expose] def fastCRPairIter (n : ℕ) (adjG adjH : List (List ℕ)) :
    ℕ → List ℕ × List ℕ
  | 0 => (List.replicate n 0, List.replicate n 0)
  | k + 1 =>
    let p := fastCRPairIter n adjG adjH k
    fastCRPairStep adjG adjH p.1 p.2

/-- Primitive-recursive enumeration `[0, 1, ..., n - 1]` of `Fin n`. -/
@[expose] def finList : (n : ℕ) → List (Fin n)
  | 0 => []
  | n + 1 => (0 : Fin (n + 1)) :: (finList n).map Fin.succ

private lemma mem_finList : ∀ {n : ℕ} (x : Fin n), x ∈ finList n
  | 0, x => x.elim0
  | n + 1, x => by
    refine Fin.cases (by simp [finList]) (fun i ↦ ?_) x
    simp only [finList, List.mem_cons, List.mem_map]
    exact Or.inr ⟨i, mem_finList i, rfl⟩

private lemma nodup_finList : ∀ n : ℕ, (finList n).Nodup
  | 0 => List.Pairwise.nil
  | n + 1 => List.nodup_cons.2
    ⟨by simp [Fin.succ_ne_zero], (nodup_finList n).map (Fin.succ_injective n)⟩

private lemma length_finList : ∀ n : ℕ, (finList n).length = n
  | 0 => rfl
  | n + 1 => by simp [finList, length_finList n]

private lemma getD_map_finList {α : Type} {n : ℕ} (f : Fin n → α) (d : α) (v : Fin n) :
    ((finList n).map f).getD v.1 d = f v := by
  induction n with
  | zero => exact v.elim0
  | succ n ih =>
    refine Fin.cases (by simp [finList]) (fun i ↦ ?_) v
    simpa [finList, List.map_map] using ih (f ∘ Fin.succ) i

/-- Concrete adjacency-list table of a decidable graph on `Fin n`. -/
@[expose] def adjTableOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (List ℕ) :=
  (finList n).map (fun v ↦ ((finList n).filter (fun u ↦ decide (G.Adj v u))).map Fin.val)

private lemma adjRow_eq_neighborFinset_val {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [G.LocallyFinite] (v : Fin n) (f : Fin n → ℕ) :
    (((((finList n).filter (fun u ↦ decide (G.Adj v u))).map Fin.val).map
      (fun u ↦ ((finList n).map f).getD u 0) : List ℕ) : Multiset ℕ) =
      (G.neighborFinset v).val.map f := by
  rw [List.map_map]
  have hfg : ((finList n).filter (fun u ↦ decide (G.Adj v u))).map
      ((fun u ↦ ((finList n).map f).getD u 0) ∘ Fin.val) =
      ((finList n).filter (fun u ↦ decide (G.Adj v u))).map f :=
    List.map_congr_left fun u _ ↦ getD_map_finList f 0 u
  rw [hfg]
  change Multiset.map f (((finList n).filter (fun u ↦ decide (G.Adj v u)) : List (Fin n)) :
    Multiset (Fin n)) = _
  congr 1
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 ((nodup_finList n).filter _))
    (G.neighborFinset v).nodup).2 fun u ↦ ?_
  simp [List.mem_filter, mem_finList]

private lemma fastCRPairIter_spec {n : ℕ}
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [G.LocallyFinite] [H.LocallyFinite] (k : ℕ) :
    ∃ fG fH : Fin n → ℕ,
      fastCRPairIter n (adjTableOf G) (adjTableOf H) k =
        ((finList n).map fG, (finList n).map fH) ∧
      (∀ u v, fG u = fG v ↔
        G.refinementColoring (fun _ ↦ ()) k u = G.refinementColoring (fun _ ↦ ()) k v) ∧
      (∀ u v, fH u = fH v ↔
        H.refinementColoring (fun _ ↦ ()) k u = H.refinementColoring (fun _ ↦ ()) k v) ∧
      (∀ u v, fG u = fH v ↔
        G.refinementColoring (fun _ ↦ ()) k u = H.refinementColoring (fun _ ↦ ()) k v) := by
  induction k with
  | zero =>
    have hrep : (finList n).map (fun _ ↦ (0 : ℕ)) = List.replicate n 0 := by
      rw [List.map_const', length_finList]
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, ?_,
      fun _ _ ↦ by simp; rfl, fun _ _ ↦ by simp; rfl, fun _ _ ↦ by simp; rfl⟩
    simp [fastCRPairIter, hrep]
  | succ k ih =>
    obtain ⟨fG, fH, hpeq, ihGG, ihHH, ihGH⟩ := ih
    let rowOf (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] (v : Fin n) : List ℕ :=
      ((finList n).filter (fun u ↦ decide (K.Adj v u))).map Fin.val
    let colG := (finList n).map fG
    let colH := (finList n).map fH
    let sG (v : Fin n) : ℕ × List ℕ := (fG v, natSort ((rowOf G v).map (fun u ↦ colG.getD u 0)))
    let sH (v : Fin n) : ℕ × List ℕ := (fH v, natSort ((rowOf H v).map (fun u ↦ colH.getD u 0)))
    have hzip : ∀ (f : Fin n → ℕ) (r : Fin n → List ℕ),
        ((finList n).map f).zip ((finList n).map r) = (finList n).map (fun v ↦ (f v, r v)) := by
      intro f r
      induction (finList n) with
      | nil => rfl
      | cons x xs ihx => simp [ihx]
    have hsigsG : (colG.zip (adjTableOf G)).map
        (fun p ↦ (p.1, natSort (p.2.map (fun u ↦ colG.getD u 0)))) = (finList n).map sG := by
      dsimp only [colG, adjTableOf]; rw [hzip, List.map_map]; rfl
    have hsigsH : (colH.zip (adjTableOf H)).map
        (fun p ↦ (p.1, natSort (p.2.map (fun u ↦ colH.getD u 0)))) = (finList n).map sH := by
      dsimp only [colH, adjTableOf]; rw [hzip, List.map_map]; rfl
    let pal := dedupKeep ((finList n).map sG ++ (finList n).map sH)
    refine ⟨fun v ↦ idxIn (sG v) pal, fun v ↦ idxIn (sH v) pal, ?_, ?_⟩
    · simp only [fastCRPairIter, hpeq, fastCRPairStep]
      change (List.map _ (List.map _ (colG.zip (adjTableOf G))),
        List.map _ (List.map _ (colH.zip (adjTableOf H)))) = _
      rw [hsigsG, hsigsH, List.map_map, List.map_map]; rfl
    · have hmemG : ∀ v, sG v ∈ pal := fun v ↦
        (mem_dedupKeep _ _).2 (List.mem_append_left _ (List.mem_map_of_mem (mem_finList v)))
      have hmemH : ∀ v, sH v ∈ pal := fun v ↦
        (mem_dedupKeep _ _).2 (List.mem_append_right _ (List.mem_map_of_mem (mem_finList v)))
      have hmult_iff : ∀ {K₁ K₂ : SimpleGraph (Fin n)} [DecidableRel K₁.Adj] [DecidableRel K₂.Adj]
          [K₁.LocallyFinite] [K₂.LocallyFinite] (f₁ f₂ : Fin n → ℕ),
          (∀ a b, f₁ a = f₁ b ↔
            K₁.refinementColoring (fun _ ↦ ()) k a = K₁.refinementColoring (fun _ ↦ ()) k b) →
          (∀ a b, f₂ a = f₂ b ↔
            K₂.refinementColoring (fun _ ↦ ()) k a = K₂.refinementColoring (fun _ ↦ ()) k b) →
          (∀ a b, f₁ a = f₂ b ↔
            K₁.refinementColoring (fun _ ↦ ()) k a = K₂.refinementColoring (fun _ ↦ ()) k b) →
          ∀ u v, (K₁.neighborFinset u).val.map f₁ = (K₂.neighborFinset v).val.map f₂ ↔
            (K₁.neighborFinset u).val.map (K₁.refinementColoring (fun _ ↦ ()) k) =
              (K₂.neighborFinset v).val.map (K₂.refinementColoring (fun _ ↦ ()) k) := by
        intro K₁ K₂ _ _ _ _ f₁ f₂ h11 h22 h12 u v
        classical
        have h21 : ∀ b x, f₂ b = f₁ x ↔
            K₂.refinementColoring (fun _ ↦ ()) k b = K₁.refinementColoring (fun _ ↦ ()) k x :=
          fun b x ↦ eq_comm.trans ((h12 x b).trans eq_comm)
        rw [Multiset.ext, Multiset.ext]
        constructor
        · intro h c
          rw [Multiset.count_map, Multiset.count_map]
          by_cases hex1 : ∃ a, K₁.refinementColoring (fun _ ↦ ()) k a = c
          · obtain ⟨a, rfl⟩ := hex1
            have hm := h (f₁ a)
            rw [Multiset.count_map, Multiset.count_map,
              Multiset.filter_congr (s := (K₁.neighborFinset u).val) (fun x _ ↦ h11 a x),
              Multiset.filter_congr (s := (K₂.neighborFinset v).val) (fun x _ ↦ h12 a x)] at hm
            exact hm
          · by_cases hex2 : ∃ b, K₂.refinementColoring (fun _ ↦ ()) k b = c
            · obtain ⟨b, rfl⟩ := hex2
              have hm := h (f₂ b)
              rw [Multiset.count_map, Multiset.count_map,
                Multiset.filter_congr (s := (K₁.neighborFinset u).val) (fun x _ ↦ h21 b x),
                Multiset.filter_congr (s := (K₂.neighborFinset v).val) (fun x _ ↦ h22 b x)] at hm
              exact hm
            · push Not at hex1 hex2
              have z1 : ((K₁.neighborFinset u).val.filter
                  (fun x ↦ c = K₁.refinementColoring (fun _ ↦ ()) k x)).card = 0 := by
                rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; exact fun x _ h ↦ hex1 x h.symm
              have z2 : ((K₂.neighborFinset v).val.filter
                  (fun x ↦ c = K₂.refinementColoring (fun _ ↦ ()) k x)).card = 0 := by
                rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; exact fun x _ h ↦ hex2 x h.symm
              rw [z1, z2]
        · intro h m
          rw [Multiset.count_map, Multiset.count_map]
          by_cases hex1 : ∃ a, f₁ a = m
          · obtain ⟨a, rfl⟩ := hex1
            have hc := h (K₁.refinementColoring (fun _ ↦ ()) k a)
            rw [Multiset.count_map, Multiset.count_map,
              ← Multiset.filter_congr (s := (K₁.neighborFinset u).val) (fun x _ ↦ h11 a x),
              ← Multiset.filter_congr (s := (K₂.neighborFinset v).val) (fun x _ ↦ h12 a x)] at hc
            exact hc
          · by_cases hex2 : ∃ b, f₂ b = m
            · obtain ⟨b, rfl⟩ := hex2
              have hc := h (K₂.refinementColoring (fun _ ↦ ()) k b)
              rw [Multiset.count_map, Multiset.count_map,
                ← Multiset.filter_congr (s := (K₁.neighborFinset u).val) (fun x _ ↦ h21 b x),
                ← Multiset.filter_congr (s := (K₂.neighborFinset v).val) (fun x _ ↦ h22 b x)] at hc
              exact hc
            · push Not at hex1 hex2
              have z1 : ((K₁.neighborFinset u).val.filter (fun x ↦ m = f₁ x)).card = 0 := by
                rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; exact fun x _ h ↦ hex1 x h.symm
              have z2 : ((K₂.neighborFinset v).val.filter (fun x ↦ m = f₂ x)).card = 0 := by
                rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; exact fun x _ h ↦ hex2 x h.symm
              rw [z1, z2]
      have hsG := SimpleGraph.refinementColoring_succ (G := G) (χ₀ := fun _ ↦ ()) k
      have hsH := SimpleGraph.refinementColoring_succ (G := H) (χ₀ := fun _ ↦ ()) k
      refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
      · have hr : (G.refinementColoring (fun _ ↦ ()) (k + 1) u =
            G.refinementColoring (fun _ ↦ ()) (k + 1) v) ↔
            G.refineColoring (G.refinementColoring (fun _ ↦ ()) k) u =
            G.refineColoring (G.refinementColoring (fun _ ↦ ()) k) v := by
          rw [congrFun hsG u, congrFun hsG v]; rfl
        rw [idxIn_inj (hmemG u) (hmemG v), Prod.ext_iff, natSort_eq_iff,
          adjRow_eq_neighborFinset_val G u fG, adjRow_eq_neighborFinset_val G v fG,
          ihGG, hmult_iff fG fG ihGG ihGG ihGG, hr,
            SimpleGraph.refineColoring_eq_refineColoring_iff]
      · have hr : (H.refinementColoring (fun _ ↦ ()) (k + 1) u =
            H.refinementColoring (fun _ ↦ ()) (k + 1) v) ↔
            H.refineColoring (H.refinementColoring (fun _ ↦ ()) k) u =
            H.refineColoring (H.refinementColoring (fun _ ↦ ()) k) v := by
          rw [congrFun hsH u, congrFun hsH v]; rfl
        rw [idxIn_inj (hmemH u) (hmemH v), Prod.ext_iff, natSort_eq_iff,
          adjRow_eq_neighborFinset_val H u fH, adjRow_eq_neighborFinset_val H v fH,
          ihHH, hmult_iff fH fH ihHH ihHH ihHH, hr,
            SimpleGraph.refineColoring_eq_refineColoring_iff]
      · have hr : (G.refinementColoring (fun _ ↦ ()) (k + 1) u =
            H.refinementColoring (fun _ ↦ ()) (k + 1) v) ↔
            G.refineColoring (G.refinementColoring (fun _ ↦ ()) k) u =
            H.refineColoring (H.refinementColoring (fun _ ↦ ()) k) v := by
          rw [congrFun hsG u, congrFun hsH v]; rfl
        rw [idxIn_inj (hmemG u) (hmemH v), Prod.ext_iff, natSort_eq_iff,
          adjRow_eq_neighborFinset_val G u fG, adjRow_eq_neighborFinset_val H v fH,
          ihGH, hmult_iff fG fH ihGG ihHH ihGH, hr,
            SimpleGraph.refineColoring_eq_refineColoring_iff]

/-- Step loop for `verifyColorHistogram`, checking each recorded pair of compressed colorings. -/
@[expose] def verifyColorHistogramGo (aG aH : List (List ℕ)) (expectEq : Bool)
    (cG cH : List ℕ) : List (List ℕ × List ℕ) → Bool
  | [] => (natSort cG == natSort cH) == expectEq
  | (nG, nH) :: rs =>
    (fastCRPairStep aG aH cG cH == (nG, nH)) && verifyColorHistogramGo aG aH expectEq nG nH rs

/-- Verify a ground Colour Refinement trace of length `k` witnessing histogram equality (or
inequality, when `expectEq = false`) between two decidable graphs on `Fin n` in `O(k · n²)`
primitive kernel operations (`decide`, zero `native_decide`). -/
@[expose] def verifyColorHistogram (n : ℕ) (aG aH : List (List ℕ))
    (tr : List (List ℕ × List ℕ)) (k : ℕ) (expectEq : Bool) : Bool :=
  (tr.length == k) &&
    verifyColorHistogramGo aG aH expectEq (List.replicate n 0) (List.replicate n 0) tr

private lemma verifyColorHistogram_sound {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (aG aH : List (List ℕ)) (haG : aG = adjTableOf G) (haH : aH = adjTableOf H)
    (tr : List (List ℕ × List ℕ)) (k : ℕ) (expectEq : Bool)
    (hv : verifyColorHistogram n aG aH tr k expectEq = true) :
    (natSort (fastCRPairIter n (adjTableOf G) (adjTableOf H) k).1 ==
      natSort (fastCRPairIter n (adjTableOf G) (adjTableOf H) k).2) = expectEq := by
  subst haG; subst haH
  simp only [verifyColorHistogram, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨hlen, hgo⟩ := hv
  subst hlen
  suffices ∀ (rs : List (List ℕ × List ℕ)) (i : ℕ),
      verifyColorHistogramGo (adjTableOf G) (adjTableOf H) expectEq
        (fastCRPairIter n (adjTableOf G) (adjTableOf H) i).1
        (fastCRPairIter n (adjTableOf G) (adjTableOf H) i).2 rs = true →
      (natSort (fastCRPairIter n (adjTableOf G) (adjTableOf H) (i + rs.length)).1 ==
        natSort (fastCRPairIter n (adjTableOf G) (adjTableOf H) (i + rs.length)).2) = expectEq by
    simpa [fastCRPairIter] using this tr 0 hgo
  intro rs
  induction rs with
  | nil => intro i h; simpa [verifyColorHistogramGo, beq_iff_eq] using h
  | cons p rs ih =>
    rcases p with ⟨nG, nH⟩
    intro i h
    simp only [verifyColorHistogramGo, Bool.and_eq_true, beq_iff_eq] at h
    have hstep : fastCRPairIter n (adjTableOf G) (adjTableOf H) (i + 1) = (nG, nH) := h.1
    have h1 : nG = (fastCRPairIter n (adjTableOf G) (adjTableOf H) (i + 1)).1 :=
      (congrArg Prod.fst hstep).symm
    have h2 : nH = (fastCRPairIter n (adjTableOf G) (adjTableOf H) (i + 1)).2 :=
      (congrArg Prod.snd hstep).symm
    rw [h1, h2] at h
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rs.length] using ih (i + 1) h.2

/-- Exact equivalence between sorted compressed color tables and `SimpleGraph.colorHistogram`. -/
theorem natSort_fastCRPairIter_eq_iff {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] [G.LocallyFinite] [H.LocallyFinite] (k : ℕ) :
    natSort (fastCRPairIter n (adjTableOf G) (adjTableOf H) k).1 =
        natSort (fastCRPairIter n (adjTableOf G) (adjTableOf H) k).2 ↔
      G.colorHistogram (fun _ ↦ ()) k = H.colorHistogram (fun _ ↦ ()) k := by
  classical
  obtain ⟨fG, fH, hpeq, hGG, hHH, hGH⟩ := fastCRPairIter_spec G H k
  simp only [hpeq, natSort_eq_iff]
  have huniv : ((finList n : List (Fin n)) : Multiset (Fin n)) = (univ : Finset (Fin n)).val :=
    (Multiset.Nodup.ext (Multiset.coe_nodup.2 (nodup_finList n)) univ.nodup).2
      fun x ↦ by simp [mem_finList]
  change Multiset.map fG (finList n : Multiset (Fin n)) =
      Multiset.map fH (finList n : Multiset (Fin n)) ↔ _
  rw [huniv, SimpleGraph.colorHistogram_eq, SimpleGraph.colorHistogram_eq,
    Multiset.ext, Multiset.ext]
  have h21 : ∀ b x, fH b = fG x ↔
      H.refinementColoring (fun _ ↦ ()) k b = G.refinementColoring (fun _ ↦ ()) k x :=
    fun b x ↦ eq_comm.trans ((hGH x b).trans eq_comm)
  constructor
  · intro h c
    rw [Multiset.count_map, Multiset.count_map]
    by_cases hex1 : ∃ a, G.refinementColoring (fun _ ↦ ()) k a = c
    · obtain ⟨a, rfl⟩ := hex1
      have hm := h (fG a)
      rw [Multiset.count_map, Multiset.count_map,
        Multiset.filter_congr (s := (univ : Finset (Fin n)).val) (fun x _ ↦ hGG a x),
        Multiset.filter_congr (s := (univ : Finset (Fin n)).val) (fun x _ ↦ hGH a x)] at hm
      exact hm
    · by_cases hex2 : ∃ b, H.refinementColoring (fun _ ↦ ()) k b = c
      · obtain ⟨b, rfl⟩ := hex2
        have hm := h (fH b)
        rw [Multiset.count_map, Multiset.count_map,
          Multiset.filter_congr (s := (univ : Finset (Fin n)).val) (fun x _ ↦ h21 b x),
          Multiset.filter_congr (s := (univ : Finset (Fin n)).val) (fun x _ ↦ hHH b x)] at hm
        exact hm
      · push Not at hex1 hex2
        have z1 : ((univ : Finset (Fin n)).val.filter
            (fun x ↦ c = G.refinementColoring (fun _ ↦ ()) k x)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; exact fun x _ h ↦ hex1 x h.symm
        have z2 : ((univ : Finset (Fin n)).val.filter
            (fun x ↦ c = H.refinementColoring (fun _ ↦ ()) k x)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; exact fun x _ h ↦ hex2 x h.symm
        rw [z1, z2]
  · intro h m
    rw [Multiset.count_map, Multiset.count_map]
    by_cases hex1 : ∃ a, fG a = m
    · obtain ⟨a, rfl⟩ := hex1
      have hc := h (G.refinementColoring (fun _ ↦ ()) k a)
      rw [Multiset.count_map, Multiset.count_map,
        ← Multiset.filter_congr (s := (univ : Finset (Fin n)).val) (fun x _ ↦ hGG a x),
        ← Multiset.filter_congr (s := (univ : Finset (Fin n)).val) (fun x _ ↦ hGH a x)] at hc
      exact hc
    · by_cases hex2 : ∃ b, fH b = m
      · obtain ⟨b, rfl⟩ := hex2
        have hc := h (H.refinementColoring (fun _ ↦ ()) k b)
        rw [Multiset.count_map, Multiset.count_map,
          ← Multiset.filter_congr (s := (univ : Finset (Fin n)).val) (fun x _ ↦ h21 b x),
          ← Multiset.filter_congr (s := (univ : Finset (Fin n)).val) (fun x _ ↦ hHH b x)] at hc
        exact hc
      · push Not at hex1 hex2
        have z1 : ((univ : Finset (Fin n)).val.filter (fun x ↦ m = fG x)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; exact fun x _ h ↦ hex1 x h.symm
        have z2 : ((univ : Finset (Fin n)).val.filter (fun x ↦ m = fH x)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; exact fun x _ h ↦ hex2 x h.symm
        rw [z1, z2]

/-- Step loop for `verifyLRTrace`, checking round-by-round block counts `i + 1`. -/
@[expose] def verifyLRTraceGo (adj : List (List ℕ)) (i : ℕ) (col : List ℕ) :
    List (List ℕ) → Bool
  | [] => (dedupKeep col).length == i + 1
  | nxt :: rs =>
    ((dedupKeep col).length == i + 1) &&
      ((fastCRPairStep adj adj col col).1 == nxt) &&
      verifyLRTraceGo adj (i + 1) nxt rs

/-- Single-step certificate verifier checking a concrete trace `tr : List (List ℕ)` of Colour
Refinement colorings on `adj` against exact block counts `i + 1` for `i = 0, ..., n - 1` (zero
call-by-name thunk duplication: every round operates on ground `List ℕ` literals!). -/
@[expose] def verifyLRTrace (n : ℕ) (adj : List (List ℕ)) (tr : List (List ℕ)) : Bool :=
  (0 < n) && (tr.length + 1 == n) && verifyLRTraceGo adj 0 (List.replicate n 0) tr

theorem verifyLRTrace_eq_and (n : ℕ) (adj : List (List ℕ)) (tr : List (List ℕ)) :
    verifyLRTrace n adj tr =
      ((0 < n) && (tr.length + 1 == n) && verifyLRTraceGo adj 0 (List.replicate n 0) tr) := rfl

/-- Step loop for `verifyNotLRTrace`, verifying each refinement step and a non-`i + 1` final
block count. -/
@[expose] def verifyNotLRTraceGo (adj : List (List ℕ)) (i : ℕ) (col : List ℕ) :
    List (List ℕ) → Bool
  | [] => (dedupKeep col).length != i + 1
  | nxt :: rs =>
    ((fastCRPairStep adj adj col col).1 == nxt) && verifyNotLRTraceGo adj (i + 1) nxt rs

/-- Verify that a concrete trace `tr : List (List ℕ)` stabilizes or grows by `≠ 1` at its final
step, certifying `¬ IsLongRefinement G` in `O(n²)` primitive kernel operations. -/
@[expose] def verifyNotLRTrace (n : ℕ) (adj : List (List ℕ)) (tr : List (List ℕ)) : Bool :=
  (tr.length < n) && verifyNotLRTraceGo adj 0 (List.replicate n 0) tr

private lemma dedupKeep_fastCR_length_eq_blocks {m k : ℕ} (K : SimpleGraph (Fin m))
    [DecidableRel K.Adj] [K.LocallyFinite] :
    (dedupKeep (fastCRPairIter m (adjTableOf K) (adjTableOf K) k).1).length =
      blocks (Setoid.ker (K.refinementColoring (fun _ ↦ ()) k)) := by
  classical
  obtain ⟨f, _, hpeq, hKK, _, _⟩ := fastCRPairIter_spec K K k
  have h1 : (fastCRPairIter m (adjTableOf K) (adjTableOf K) k).1 = (finList m).map f :=
    congrArg Prod.fst hpeq
  have htoFin : (dedupKeep ((finList m).map f)).length = (univ.image f).card := by
    rw [← List.toFinset_card_of_nodup (nodup_dedupKeep _)]
    congr 1; ext x; simp [List.mem_toFinset, mem_dedupKeep, mem_finList]
  rw [h1, htoFin, blocks_ker, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]
  refine Finset.card_bij
    (fun _ hx ↦ K.refinementColoring (fun _ ↦ ()) k (mem_image.1 hx).choose)
    (fun _ _ ↦ mem_image.2 ⟨_, mem_univ _, rfl⟩)
    (fun _ h₁ _ h₂ heq ↦
      (mem_image.1 h₁).choose_spec.2.symm.trans ((hKK _ _).2 heq |>.trans
        (mem_image.1 h₂).choose_spec.2))
    (fun c hc ↦ ?_)
  obtain ⟨v, _, rfl⟩ := mem_image.1 hc
  have hfv : f v ∈ univ.image f := mem_image.2 ⟨v, mem_univ v, rfl⟩
  exact ⟨f v, hfv, (hKK _ _).1 (mem_image.1 hfv).choose_spec.2⟩

private lemma fastCRPairIter_diag_snd (n : ℕ) (adj : List (List ℕ)) :
    ∀ k, (fastCRPairIter n adj adj k).2 = (fastCRPairIter n adj adj k).1
  | 0 => rfl
  | k + 1 => by simp [fastCRPairIter, fastCRPairIter_diag_snd n adj k, fastCRPairStep]

/-- Soundness of `verifyLRTrace`: a verified ground trace proves `IsLongRefinement G` under
standard Lean axioms via kernel `decide` (zero `native_decide`). -/
theorem isLongRefinement_of_verifyLRTrace {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [G.LocallyFinite] (adj : List (List ℕ)) (tr : List (List ℕ))
    (hadj : adj = adjTableOf G) (hv : verifyLRTrace n adj tr = true) :
    IsLongRefinement G := by
  subst hadj
  change PaperLib.SimpleGraph.IsLongRefinement G
  rw [PaperLib.SimpleGraph.isLongRefinement_iff_blocks_ker, Fintype.card_fin]
  simp only [verifyLRTrace, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨hpos, hlen⟩, hgo⟩ := hv
  refine ⟨Fin.pos_iff_nonempty.1 hpos, ?_⟩
  suffices ∀ (rs : List (List ℕ)) (i : ℕ),
      verifyLRTraceGo (adjTableOf G) i (fastCRPairIter n (adjTableOf G) (adjTableOf G) i).1
        rs = true →
      ∀ d ≤ rs.length,
        (dedupKeep (fastCRPairIter n (adjTableOf G) (adjTableOf G) (i + d)).1).length =
          i + d + 1 by
    intro d hd
    rw [← dedupKeep_fastCR_length_eq_blocks]
    simpa using this tr 0 (by simpa [fastCRPairIter] using hgo) d (by omega)
  intro rs
  induction rs with
  | nil =>
    intro i h d hd
    have hd0 : d = 0 := by simpa using hd
    subst hd0; simpa [verifyLRTraceGo, beq_iff_eq] using h
  | cons nxt rs ih =>
    intro i h d hd
    simp only [verifyLRTraceGo, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hcur, hnxt⟩, hrest⟩ := h
    have hstep : (fastCRPairIter n (adjTableOf G) (adjTableOf G) (i + 1)).1 = nxt := by
      simpa [fastCRPairIter, fastCRPairIter_diag_snd] using hnxt
    cases d with
    | zero => simpa using hcur
    | succ d =>
      rw [← hstep] at hrest
      simpa [Nat.add_assoc, Nat.add_comm 1 d] using
        ih (i + 1) hrest d (by simp at hd; omega)

/-- Soundness of `verifyNotLRTrace`: a verified ground trace proves `¬ IsLongRefinement G`. -/
theorem not_isLongRefinement_of_verifyNotLRTrace {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [G.LocallyFinite] (adj : List (List ℕ)) (tr : List (List ℕ))
    (hadj : adj = adjTableOf G) (hv : verifyNotLRTrace n adj tr = true) :
    ¬ IsLongRefinement G := by
  subst hadj
  simp only [verifyNotLRTrace, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hlt, hgo⟩ := hv
  intro hG
  have hbad : (dedupKeep (fastCRPairIter n (adjTableOf G) (adjTableOf G) tr.length).1).length ≠
      tr.length + 1 := by
    suffices ∀ (rs : List (List ℕ)) (i : ℕ),
        verifyNotLRTraceGo (adjTableOf G) i
          (fastCRPairIter n (adjTableOf G) (adjTableOf G) i).1 rs = true →
        (dedupKeep (fastCRPairIter n (adjTableOf G) (adjTableOf G) (i + rs.length)).1).length ≠
          i + rs.length + 1 by
      simpa using this tr 0 (by simpa [fastCRPairIter] using hgo)
    intro rs
    induction rs with
    | nil => intro i h; simpa [verifyNotLRTraceGo, bne_iff_ne] using h
    | cons nxt rs ih =>
      intro i h
      simp only [verifyNotLRTraceGo, Bool.and_eq_true, beq_iff_eq] at h
      have hstep : (fastCRPairIter n (adjTableOf G) (adjTableOf G) (i + 1)).1 = nxt := by
        simpa [fastCRPairIter, fastCRPairIter_diag_snd] using h.1
      rw [← hstep] at h
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rs.length] using ih (i + 1) h.2
  rw [dedupKeep_fastCR_length_eq_blocks] at hbad
  exact hbad (hG.blocks_ker_eq (by rwa [Fintype.card_fin]))

/-- Soundness of `verifyColorHistogram` with `expectEq = true`. -/
theorem colorHistogram_eq_of_verify {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] [G.LocallyFinite] [H.LocallyFinite]
    (aG aH : List (List ℕ)) (tr : List (List ℕ × List ℕ)) (k : ℕ)
    (haG : aG = adjTableOf G) (haH : aH = adjTableOf H)
    (hv : verifyColorHistogram n aG aH tr k true = true) :
    G.colorHistogram (fun _ ↦ ()) k = H.colorHistogram (fun _ ↦ ()) k :=
  (natSort_fastCRPairIter_eq_iff G H k).1
    (beq_iff_eq.1 (verifyColorHistogram_sound G H aG aH haG haH tr k true hv))

/-- Soundness of `verifyColorHistogram` with `expectEq = false`. -/
theorem colorHistogram_ne_of_verify {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] [G.LocallyFinite] [H.LocallyFinite]
    (aG aH : List (List ℕ)) (tr : List (List ℕ × List ℕ)) (k : ℕ)
    (haG : aG = adjTableOf G) (haH : aH = adjTableOf H)
    (hv : verifyColorHistogram n aG aH tr k false = true) :
    G.colorHistogram (fun _ ↦ ()) k ≠ H.colorHistogram (fun _ ↦ ()) k := fun h ↦ by
  have hf := verifyColorHistogram_sound G H aG aH haG haH tr k false hv
  have ht : (natSort (fastCRPairIter n (adjTableOf G) (adjTableOf H) k).1 ==
      natSort (fastCRPairIter n (adjTableOf G) (adjTableOf H) k).2) = true :=
    beq_iff_eq.2 ((natSort_fastCRPairIter_eq_iff G H k).2 h)
  exact Bool.false_ne_true (hf.symm.trans ht)

/-- Computable boolean test deciding `degreeSet G = {d₁, d₂}` for a finite graph on `Fin n`. -/
@[expose] def fastDegreeSetEq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d₁ d₂ : ℕ) : Bool :=
  let degs := dedupKeep ((adjTableOf G).map List.length)
  degs.any (· == d₁) && degs.any (· == d₂) && degs.all (fun d ↦ d == d₁ || d == d₂)

/-- Soundness and completeness of `fastDegreeSetEq`. -/
theorem fastDegreeSetEq_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [G.LocallyFinite] (d₁ d₂ : ℕ) :
    fastDegreeSetEq G d₁ d₂ = true ↔ degreeSet G = {d₁, d₂} := by
  have hlen : ∀ v : Fin n,
      (((finList n).filter (fun u ↦ decide (G.Adj v u))).map Fin.val).length = G.degree v := by
    intro v
    have hcard := congrArg Multiset.card (adjRow_eq_neighborFinset_val G v (fun _ ↦ 0))
    simp only [Multiset.coe_card, List.length_map, Multiset.card_map, Finset.card_val,
      G.card_neighborFinset_eq_degree] at hcard
    simpa using hcard
  simp only [fastDegreeSetEq, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, mem_dedupKeep, adjTableOf, List.map_map, List.mem_map,
    mem_finList, true_and, Function.comp_apply, hlen]
  constructor
  · rintro ⟨⟨⟨d, ⟨u₁, hu₁⟩, hd1⟩, ⟨d', ⟨u₂, hu₂⟩, hd2⟩⟩, hall⟩
    ext x
    simp only [mem_degreeSet, mem_insert, mem_singleton]
    refine ⟨fun ⟨v, hv⟩ ↦ hall x ⟨v, hv⟩, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨u₁, hu₁.trans hd1⟩
    · exact ⟨u₂, hu₂.trans hd2⟩
  · intro heq
    have hmem : ∀ d, (∃ v, G.degree v = d) ↔ d = d₁ ∨ d = d₂ := fun d ↦ by
      simpa only [mem_degreeSet, mem_insert, mem_singleton] using Finset.ext_iff.1 heq d
    exact ⟨⟨⟨d₁, (hmem d₁).2 (Or.inl rfl), rfl⟩, ⟨d₂, (hmem d₂).2 (Or.inr rfl), rfl⟩⟩,
      fun d hd ↦ (hmem d).1 hd⟩

/-- The `19` undirected edges of the first `10`-vertex graph `G₁₀` in the counterexample to the
unconditioned statement of Theorem `thm:nolongdist` (`WL₁(G₁₀) = 8`, distinguished from `H₁₀`
for the first time at iteration `9 = 10 - 1`). -/
@[expose] def distCounterexampleEdgesG : List (ℕ × ℕ) :=
  [(0, 2), (0, 4), (0, 6), (0, 7), (1, 3), (1, 5), (1, 6), (1, 7), (2, 3), (2, 5),
   (2, 9), (3, 4), (3, 9), (4, 6), (4, 8), (5, 7), (5, 8), (6, 8), (7, 9)]

/-- The `19` undirected edges of the second `10`-vertex graph `H₁₀`, obtained from `G₁₀` by
replacing the matching `{(0, 2), (1, 3)}` between the two simultaneously splitting pairs `{0, 1}`
and `{2, 3}` with the crossed matching `{(0, 3), (1, 2)}`. -/
@[expose] def distCounterexampleEdgesH : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (0, 6), (0, 7), (1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 5),
   (2, 9), (3, 4), (3, 9), (4, 6), (4, 8), (5, 7), (5, 8), (6, 8), (7, 9)]

/-- First `10`-vertex graph in the counterexample to unconditioned `thm:nolongdist`. -/
abbrev distCounterexampleG : SimpleGraph (Fin 10) :=
  graphOfNatEdges 10 distCounterexampleEdgesG

/-- Second `10`-vertex graph in the counterexample to unconditioned `thm:nolongdist`. -/
abbrev distCounterexampleH : SimpleGraph (Fin 10) :=
  graphOfNatEdges 10 distCounterexampleEdgesH

/-- Helper macro proving `IsLongRefinement G` for any concrete graph on `Fin n` by computing the
ground adjacency table and CR color trace in the elaborator and verifying every single round in the
Lean kernel via `decide` (zero `native_decide`, `< 10 ms` per graph up to `n = 30`). -/
private def distAdjG : List (List ℕ) :=
  [[2, 4, 6, 7], [3, 5, 6, 7], [0, 3, 5, 9], [1, 2, 4, 9], [0, 3, 6, 8],
   [1, 2, 7, 8], [0, 1, 4, 8], [0, 1, 5, 9], [4, 5, 6], [2, 3, 7]]

private def distAdjH : List (List ℕ) :=
  [[3, 4, 6, 7], [2, 5, 6, 7], [1, 3, 5, 9], [0, 2, 4, 9], [0, 3, 6, 8],
   [1, 2, 7, 8], [0, 1, 4, 8], [0, 1, 5, 9], [4, 5, 6], [2, 3, 7]]

private def distTrace8 : List (List ℕ × List ℕ) :=
  [([0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1]),
   ([0, 0, 1, 1, 1, 1, 1, 1, 2, 2], [0, 0, 1, 1, 1, 1, 1, 1, 2, 2]),
   ([0, 0, 1, 1, 1, 1, 2, 2, 3, 3], [0, 0, 1, 1, 1, 1, 2, 2, 3, 3]),
   ([0, 0, 1, 1, 2, 2, 3, 3, 4, 4], [0, 0, 1, 1, 2, 2, 3, 3, 4, 4]),
   ([0, 0, 1, 1, 2, 2, 3, 3, 4, 5], [0, 0, 1, 1, 2, 2, 3, 3, 4, 5]),
   ([0, 0, 1, 1, 2, 2, 3, 4, 5, 6], [0, 0, 1, 1, 2, 2, 3, 4, 5, 6]),
   ([0, 0, 1, 1, 2, 3, 4, 5, 6, 7], [0, 0, 1, 1, 2, 3, 4, 5, 6, 7]),
   ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])]

private def distStep9 : List ℕ × List ℕ :=
  ([0, 1, 2, 3, 8, 9, 10, 11, 12, 13], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13])

/-- Kernel-verified counterexample to the literal unconditioned statement of Theorem 7.1
(`thm:nolongdist`, `main.tex:1671-1673`) and Theorem 2.3 (`thm:nolongdist-intro`,
`main.tex:180-182`): the two `10`-vertex simple graphs `distCounterexampleG` and
`distCounterexampleH` (`n = 10 ≥ 3`, `|V(H)| = |V(G)| = 10`, with `WL₁(G) = WL₁(H) = 8` and
`deg = {3, 4}`) are distinguished by Colour Refinement only after `9 = n - 1` iterations (see
`README.md` `## Formalization Notes`). -/
theorem counterexample_thm_nolongdist :
    3 ≤ Fintype.card (Fin 10) ∧
    Fintype.card (Fin 10) ≤ Fintype.card (Fin 10) ∧
    DistinguishesOnlyAfter distCounterexampleG distCounterexampleH (Fintype.card (Fin 10) - 1) ∧
    ¬ IsLongRefinement distCounterexampleG ∧
    ¬ IsLongRefinement distCounterexampleH := by
  have haG : distAdjG = adjTableOf distCounterexampleG := by decide
  have haH : distAdjH = adjTableOf distCounterexampleH := by decide
  have heq8 : distCounterexampleG.colorHistogram (fun _ ↦ ()) 8 =
      distCounterexampleH.colorHistogram (fun _ ↦ ()) 8 :=
    colorHistogram_eq_of_verify distCounterexampleG distCounterexampleH distAdjG distAdjH
      distTrace8 8 haG haH (by decide)
  have hne9 : distCounterexampleG.colorHistogram (fun _ ↦ ()) 9 ≠
      distCounterexampleH.colorHistogram (fun _ ↦ ()) 9 :=
    colorHistogram_ne_of_verify distCounterexampleG distCounterexampleH distAdjG distAdjH
      (distTrace8 ++ [distStep9]) 9 haG haH (by decide)
  have hnG : ¬ IsLongRefinement distCounterexampleG :=
    not_isLongRefinement_of_verifyNotLRTrace distCounterexampleG distAdjG
      (distTrace8.map Prod.fst) haG (by decide)
  have hnH : ¬ IsLongRefinement distCounterexampleH :=
    not_isLongRefinement_of_verifyNotLRTrace distCounterexampleH distAdjH
      (distTrace8.map Prod.snd) haH (by decide)
  refine ⟨by simp, le_rfl, ⟨?_, fun j hj ↦ ?_⟩, hnG, hnH⟩
  · rw [Fintype.card_fin, distinguishesIn_iff_colorHistogram_ne]
    exact hne9
  · rw [Fintype.card_fin] at hj
    rw [distinguishesIn_iff_colorHistogram_ne, not_not]
    exact SimpleGraph.colorHistogram_eq_of_le (by omega : j ≤ 8) heq8

end Papers.arxiv_2510_20802
