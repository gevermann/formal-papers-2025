/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithra P, Shushma Rani, R. Venkatesh,
   "Marked multi-colorings and marked chromatic polynomials of hypergraphs and subspace
   arrangements", arXiv:2507.20847 (v2), https://arxiv.org/abs/2507.20847. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
public import Papers.arxiv_2507_20847.BinomialSeries
public import Papers.arxiv_2507_20847.DefsHypergraph
public import Papers.arxiv_2507_20847.DefsSeries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm

/-!
# Blowup Chromatic Reduction, 4-Vertex Example, and Chordal PEO Formulas for `arXiv:2507.20847v2`

Formalization of Section 4 (chordal PEO example) and Section 5 (blowup chromatic reduction,
4-vertex example, and marked chromatic polynomial of chordal graphs) of `arXiv:2507.20847v2` on
standard Lean axioms:

1. **Ordinary chromatic polynomial of a finite hypergraph**:
   `hypergraphChromaticPoly` and `eval_hypergraphChromaticPoly`.
2. **Marked-to-ordinary chromatic blowup reduction (§5, Proposition `ordinarychormatic`)**:
   `markedChromaticCount_eq_sum_blowup` and `markedChromaticPoly_eq_sum_blowup`.
3. **4-vertex hypergraph example (§5, Example)**:
   `ex4Hypergraph`, `isSimpleHypergraph_ex4Hypergraph`, `card_markedPartitionSet_ex4`,
   `markedChromaticCount_ex4Hypergraph`, and `markedChromaticPoly_ex4Hypergraph`.
4. **Backward PEO and chordal blowup formulas (§4 Example, §5 Theorem `peomarked`)**:
   `IsBackwardPEO`, `isBackwardPEO_iff_isPerfectElimination_rev`, `isChordal_of_isBackwardPEO`,
   `blowup_chromaticCount_of_isBackwardPEO`, `markedChromaticPoly_chordal_peo`,
   `markedChromaticPoly_chordal_peo_unmarked`, `path3Graph`, `isBackwardPEO_path3Graph`, and
   `nonvacuity_chordal_peo_path3Graph`.

## Source correspondence

- `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`):
  Section 4 (lines 1014–1029), Section 5 (Proposition `ordinarychormatic`, lines 1065–1097;
  4-vertex Example, lines 1168–1240; Theorem `peomarked`, lines 1253–1260).

## Formalization notes

None in this module (`v2` corrected the `v1` chordal PEO neighbor index to `i_s ∈ N_G(i_r)` and
`b_j^λ = ∑_{i < j, i ∈ N_G(j)} ℓ(λ_i)`, matching `markedChromaticPoly_chordal_peo_unmarked` and
`markedChromaticPoly_chordal_peo`).
-/

public section

namespace Papers.arxiv_2507_20847

open scoped Hypergraph Finset Polynomial

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-! ### 1. Ordinary Chromatic Polynomial of a Finite Hypergraph -/

section OrdinaryChromaticPoly

/-- Ordinary chromatic polynomial `Π_H(q)` of a finite hypergraph `H` in `ℤ[X]`, defined via
inclusion-exclusion over all spanning subhypergraphs. -/
noncomputable def hypergraphChromaticPoly {V : Type*} [Fintype V] (H : Hypergraph V) :
    Polynomial ℤ :=
  ∑ S ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).powerset.toFinset,
    ((-1 : ℤ) ^ S.ncard) • Polynomial.X ^ (H.spanningSub S).componentCount

lemma hypergraphChromaticPoly_def {V : Type*} [Fintype V] (H : Hypergraph V) :
    hypergraphChromaticPoly H =
      ∑ S ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).powerset.toFinset,
        ((-1 : ℤ) ^ S.ncard) • Polynomial.X ^ (H.spanningSub S).componentCount := by
  rfl

/-- Evaluating `hypergraphChromaticPoly H` at `q : ℕ` yields `H.chromaticCount q`. -/
@[simp] theorem eval_hypergraphChromaticPoly {V : Type*} [Fintype V] (H : Hypergraph V) (q : ℕ) :
    (hypergraphChromaticPoly H).eval (q : ℤ) = (H.chromaticCount q : ℤ) := by
  rw [hypergraphChromaticPoly_def,
    Hypergraph.chromaticCount_eq_sum_powerset (Set.toFinite V(H)) q, eval_finset_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp

end OrdinaryChromaticPoly

/-! ### 2. Marked-to-Ordinary Blowup Chromatic Reduction -/

section BlowupReduction

private def partFun {n : ℕ} {m : Fin n → ℕ} (lam : ∀ i : Fin n, Nat.Partition (m i))
    (i : Fin n) (r : Fin (lam i).parts.card) : ℕ :=
  ((lam i).parts.sort (· ≤ ·)).get (r.cast (Multiset.length_sort (· ≤ ·)).symm)

private lemma map_partFun_univ {n : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) (i : Fin n) :
    Finset.univ.val.map (partFun lam i) = (lam i).parts := by
  let l : List ℕ := (lam i).parts.sort (· ≤ ·)
  have hlen : l.length = (lam i).parts.card := Multiset.length_sort (· ≤ ·)
  have hlist : List.ofFn (partFun lam i) = l :=
    List.ext_get (by simp [hlen]) fun j _ _ ↦ by simp [partFun, l]
  have hmult : ((List.ofFn (partFun lam i) : List ℕ) : Multiset ℕ) = (lam i).parts := by
    rw [hlist]; exact Multiset.sort_eq (lam i).parts (· ≤ ·)
  have hfin : Finset.univ.val.map (partFun lam i) = (List.ofFn (partFun lam i) : Multiset ℕ) := by
    change Multiset.map (partFun lam i) (List.finRange (lam i).parts.card : Multiset _) = _
    rw [Multiset.map_coe, List.ofFn_eq_map]
  exact hfin.trans hmult

private lemma partFun_pos {n : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) (i : Fin n) (r : Fin (lam i).parts.card) :
    0 < partFun lam i r :=
  (lam i).parts_pos (map_partFun_univ lam i ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ r))

private lemma partFun_le {n : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) (i : Fin n) (r : Fin (lam i).parts.card) :
    partFun lam i r ≤ m i :=
  (lam i).parts_sum ▸ Multiset.le_sum_of_mem
    (map_partFun_univ lam i ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ r))

private lemma card_partFun_eq {n : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) (i : Fin n) (k : ℕ) :
    Fintype.card {r : Fin (lam i).parts.card // partFun lam i r = k} =
      (lam i).parts.count k := by
  classical
  rw [Fintype.card_subtype]
  conv_rhs => rw [← map_partFun_univ lam i]
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  change (Finset.univ.filter fun r : Fin (lam i).parts.card ↦ partFun lam i r = k).val.card = _
  congr 1; rw [← Finset.filter_val]; congr 1; ext r; simp [eq_comm]

private def toMarkedColoring {n q : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i))
    (col : (Σ i : Fin n, Fin (lam i).parts.card) → Fin q) : Fin n → Multiset (Fin q) :=
  fun i ↦ ∑ r : Fin (lam i).parts.card, Multiset.replicate (partFun lam i r) (col ⟨i, r⟩)

private lemma injective_on_fiber_of_isProperColoring {n q : ℕ} {H : Hypergraph (Fin n)}
    {m : Fin n → ℕ} {lam : ∀ i : Fin n, Nat.Partition (m i)}
    {col : (Σ i : Fin n, Fin (lam i).parts.card) → Fin q}
    (hcol : (blowupHypergraph H m lam).IsProperColoring col) (i : Fin n) :
    Function.Injective fun r : Fin (lam i).parts.card ↦ col ⟨i, r⟩ := by
  intro r s hrs
  by_contra hne
  have hedge : ({(⟨i, r⟩ : Σ j, Fin (lam j).parts.card), ⟨i, s⟩} :
      Set (Σ j, Fin (lam j).parts.card)) ∈ E(blowupHypergraph H m lam) :=
    mem_edgeSet_blowupHypergraph_iff.mpr (Or.inl ⟨i, r, s, hne, rfl⟩)
  obtain ⟨u, hu, v, hv, huv⟩ := hcol _ hedge
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact huv rfl
  · exact huv hrs
  · exact huv hrs.symm
  · exact huv rfl

private lemma count_toMarkedColoring_of_inj {n q : ℕ} {m : Fin n → ℕ}
    {lam : ∀ i : Fin n, Nat.Partition (m i)}
    {col : (Σ i : Fin n, Fin (lam i).parts.card) → Fin q} {i : Fin n}
    (hinj : Function.Injective fun r : Fin (lam i).parts.card ↦ col ⟨i, r⟩)
    (r : Fin (lam i).parts.card) :
    (toMarkedColoring lam col i).count (col ⟨i, r⟩) = partFun lam i r := by
  rw [toMarkedColoring, Multiset.count_sum', Finset.sum_eq_single r]
  · simp
  · intro s _ hsr
    have hne : col ⟨i, s⟩ ≠ col ⟨i, r⟩ := fun h ↦ hsr (hinj h)
    simp [Multiset.count_replicate, hne]
  · intro hn; exact (hn (Finset.mem_univ r)).elim

private lemma mem_toMarkedColoring_iff {n q : ℕ} {m : Fin n → ℕ}
    {lam : ∀ i : Fin n, Nat.Partition (m i)}
    {col : (Σ i : Fin n, Fin (lam i).parts.card) → Fin q} {i : Fin n} {c : Fin q} :
    c ∈ toMarkedColoring lam col i ↔ ∃ r : Fin (lam i).parts.card, col ⟨i, r⟩ = c := by
  simp only [toMarkedColoring, Multiset.mem_sum, Finset.mem_univ, true_and,
    Multiset.mem_replicate, (partFun_pos lam i _).ne', ne_eq, not_false_eq_true, eq_comm]

private def multisetCounts {q : ℕ} (M : Multiset (Fin q)) : Multiset ℕ :=
  M.toFinset.val.map fun c ↦ M.count c

private def partitionOfColoring {n q : ℕ} {m : Fin n → ℕ}
    (f : Fin n → Multiset (Fin q)) (hcard : ∀ i : Fin n, (f i).card = m i) :
    ∀ i : Fin n, Nat.Partition (m i) := fun i ↦
  { parts := multisetCounts (f i)
    parts_pos := fun h ↦ by
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp h
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hc)
    parts_sum := by
      change ∑ c ∈ (f i).toFinset, (f i).count c = m i
      rw [Multiset.toFinset_sum_count_eq, hcard i] }

private lemma partitionOfColoring_mem_markedPartitionSet {n q : ℕ} {S : Finset (Fin n)}
    {H : Hypergraph (Fin n)} {m : Fin n → ℕ} {f : Fin n → Multiset (Fin q)}
    (hf : IsMarkedColoring S H m q f) :
    partitionOfColoring f (isMarkedColoring_iff.mp hf).2.1 ∈ markedPartitionSet S m := by
  have hf' := isMarkedColoring_iff.mp hf
  rw [mem_markedPartitionSet_iff]
  intro i hiS
  have hnodup := hf'.1 i hiS
  have hcard : (f i).toFinset.val.card = m i := by
    change (f i).toFinset.card = m i
    rw [Multiset.toFinset_card_of_nodup hnodup, hf'.2.1 i]
  change (f i).toFinset.val.map (fun c ↦ (f i).count c) = Multiset.replicate (m i) 1
  rw [← hcard, ← Multiset.map_const' (s := (f i).toFinset.val) 1]
  refine Multiset.map_congr rfl fun c hc ↦ ?_
  have hle : (f i).count c ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup c
  have hpos : 0 < (f i).count c := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hc)
  omega

private lemma multisetCounts_toMarkedColoring {n q : ℕ} {H : Hypergraph (Fin n)}
    {m : Fin n → ℕ} {lam : ∀ i : Fin n, Nat.Partition (m i)}
    {col : (Σ i : Fin n, Fin (lam i).parts.card) → Fin q}
    (hcol : (blowupHypergraph H m lam).IsProperColoring col) (i : Fin n) :
    multisetCounts (toMarkedColoring lam col i) = (lam i).parts := by
  have hinj := injective_on_fiber_of_isProperColoring hcol i
  have hfinset : (toMarkedColoring lam col i).toFinset =
      Finset.univ.image (fun r : Fin (lam i).parts.card ↦ col ⟨i, r⟩) := by
    ext c; simp [mem_toMarkedColoring_iff]
  rw [multisetCounts, hfinset, Finset.image_val_of_injOn hinj.injOn, Multiset.map_map]
  exact (Multiset.map_congr rfl fun r _ ↦
    count_toMarkedColoring_of_inj hinj r).trans (map_partFun_univ lam i)

private lemma isMarkedColoring_toMarkedColoring {n q : ℕ} {S : Finset (Fin n)}
    {H : Hypergraph (Fin n)} {m : Fin n → ℕ} {lam : ∀ i : Fin n, Nat.Partition (m i)}
    (hlam : lam ∈ markedPartitionSet S m)
    {col : (Σ i : Fin n, Fin (lam i).parts.card) → Fin q}
    (hcol : (blowupHypergraph H m lam).IsProperColoring col) :
    IsMarkedColoring S H m q (toMarkedColoring lam col) := by
  rw [isMarkedColoring_iff]
  refine ⟨fun i hiS ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [Multiset.nodup_iff_count_le_one]
    intro c
    by_cases hc : c ∈ toMarkedColoring lam col i
    · obtain ⟨r, rfl⟩ := mem_toMarkedColoring_iff.mp hc
      rw [count_toMarkedColoring_of_inj (injective_on_fiber_of_isProperColoring hcol i) r]
      have hmem : partFun lam i r ∈ (lam i).parts :=
        map_partFun_univ lam i ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ r)
      rw [mem_markedPartitionSet_iff.mp hlam i hiS] at hmem
      exact le_of_eq (Multiset.eq_of_mem_replicate hmem)
    · rw [Multiset.count_eq_zero.mpr hc]; exact Nat.zero_le 1
  · rw [toMarkedColoring, Multiset.card_sum]
    simp_rw [Multiset.card_replicate]
    change (Finset.univ.val.map (partFun lam i)).sum = m i
    rw [map_partFun_univ, (lam i).parts_sum]
  · rintro e he ⟨c, hc⟩
    have hchoice : ∀ i : Fin n, i ∈ e → ∃ r : Fin (lam i).parts.card, col ⟨i, r⟩ = c :=
      fun i hi ↦ mem_toMarkedColoring_iff.mp (hc i hi)
    choose φ hφ using hchoice
    have hfmem : ({p | ∃ h : p.1 ∈ e, p.2 = φ p.1 h} : Set _) ∈ E(blowupHypergraph H m lam) :=
      mem_edgeSet_blowupHypergraph_iff.mpr (Or.inr ⟨e, he, φ, rfl⟩)
    obtain ⟨⟨ui, ur⟩, ⟨hu, hur⟩, ⟨vi, vr⟩, ⟨hv, hvr⟩, huv⟩ := hcol _ hfmem
    dsimp only at hu hur hv hvr; subst hur; subst hvr
    exact huv ((hφ ui hu).trans (hφ vi hv).symm)

private lemma isProperColoring_of_toMarkedColoring {n q : ℕ} {S : Finset (Fin n)}
    {H : Hypergraph (Fin n)} (hH : H.HasNonemptyEdges) {m : Fin n → ℕ}
    {lam : ∀ i : Fin n, Nat.Partition (m i)}
    {col : (Σ i : Fin n, Fin (lam i).parts.card) → Fin q}
    (hinj : ∀ i : Fin n, Function.Injective fun r : Fin (lam i).parts.card ↦ col ⟨i, r⟩)
    (hf : IsMarkedColoring S H m q (toMarkedColoring lam col)) :
    (blowupHypergraph H m lam).IsProperColoring col := by
  intro f hf_edge
  rcases mem_edgeSet_blowupHypergraph_iff.mp hf_edge with
    ⟨i, r, s, hrs, rfl⟩ | ⟨e, he, φ, rfl⟩
  · exact ⟨⟨i, r⟩, by simp, ⟨i, s⟩, by simp, fun h ↦ hrs (hinj i h)⟩
  · obtain ⟨i₀, hi₀⟩ := (Hypergraph.hasNonemptyEdges_def H).mp hH e he
    by_contra hmono; push Not at hmono
    apply (isMarkedColoring_iff.mp hf).2.2 e he
    refine ⟨col ⟨i₀, φ i₀ hi₀⟩, fun i hi ↦ mem_toMarkedColoring_iff.mpr ⟨φ i hi, ?_⟩⟩
    exact hmono ⟨i, φ i hi⟩ ⟨hi, rfl⟩ ⟨i₀, φ i₀ hi₀⟩ ⟨hi₀, rfl⟩

private lemma count_multisetCounts_eq_card_subtype {q : ℕ} (M : Multiset (Fin q))
    {k : ℕ} (hk : 0 < k) :
    Fintype.card {c : Fin q // M.count c = k} = (multisetCounts M).count k := by
  classical
  rw [Fintype.card_subtype, multisetCounts, Multiset.count_eq_card_filter_eq,
    Multiset.filter_map, Multiset.card_map]
  change (Finset.univ.filter fun c : Fin q ↦ M.count c = k).val.card = _
  congr 1; rw [← Finset.filter_val]; congr 1; ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
    Function.comp_apply, eq_comm, iff_and_self]
  intro hck; exact Multiset.count_pos.mp (hck ▸ hk)

private lemma equiv_subtype_cast {α β : Type*} {p : α → ℕ} {q : β → ℕ} {s : Finset ℕ}
    (e : ∀ k : s, {a : α // p a = k.1} ≃ {b : β // q b = k.1})
    (k₁ k₂ : s) (hk : k₁.1 = k₂.1) {a : α} (ha₁ : p a = k₁.1) (ha₂ : p a = k₂.1) :
    (e k₁ ⟨a, ha₁⟩).1 = (e k₂ ⟨a, ha₂⟩).1 := by
  obtain rfl : k₁ = k₂ := Subtype.ext hk
  rfl

private lemma fib_heq {n q : ℕ} {m : Fin n → ℕ} {lam : ∀ i : Fin n, Nat.Partition (m i)}
    {f₁ f₂ : Fin n → Multiset (Fin q)} (hf : f₁ = f₂)
    (e₁ : ∀ (i : Fin n) (k : Finset.Icc 1 (m i)),
      {r : Fin (lam i).parts.card // partFun lam i r = k.1} ≃
        {c : Fin q // (f₁ i).count c = k.1})
    (e₂ : ∀ (i : Fin n) (k : Finset.Icc 1 (m i)),
      {r : Fin (lam i).parts.card // partFun lam i r = k.1} ≃
        {c : Fin q // (f₂ i).count c = k.1})
    (hval : ∀ (i : Fin n) (k : Finset.Icc 1 (m i))
      (r : {r : Fin (lam i).parts.card // partFun lam i r = k.1}),
      (e₁ i k r).1 = (e₂ i k r).1) :
    HEq e₁ e₂ := by
  subst hf
  exact heq_of_eq (funext fun i ↦ funext fun k ↦ Equiv.ext fun r ↦ Subtype.ext (hval i k r))

private def blowupInvCol {n q : ℕ} {m : Fin n → ℕ} (lam : ∀ i : Fin n, Nat.Partition (m i))
    {f : Fin n → Multiset (Fin q)}
    (e : ∀ (i : Fin n) (k : Finset.Icc 1 (m i)),
      {r : Fin (lam i).parts.card // partFun lam i r = k.1} ≃
        {c : Fin q // (f i).count c = k.1}) :
    (Σ i : Fin n, Fin (lam i).parts.card) → Fin q :=
  fun ⟨i, r⟩ ↦
    (e i ⟨partFun lam i r, Finset.mem_Icc.mpr ⟨partFun_pos lam i r, partFun_le lam i r⟩⟩
      ⟨r, rfl⟩).1

private lemma blowupInvCol_count {n q : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) {f : Fin n → Multiset (Fin q)}
    (e : ∀ (i : Fin n) (k : Finset.Icc 1 (m i)),
      {r : Fin (lam i).parts.card // partFun lam i r = k.1} ≃
        {c : Fin q // (f i).count c = k.1})
    (i : Fin n) (r : Fin (lam i).parts.card) :
    (f i).count (blowupInvCol lam e ⟨i, r⟩) = partFun lam i r :=
  (e i ⟨partFun lam i r, Finset.mem_Icc.mpr ⟨partFun_pos lam i r, partFun_le lam i r⟩⟩
    ⟨r, rfl⟩).2

private lemma blowupInvCol_inj {n q : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) {f : Fin n → Multiset (Fin q)}
    (e : ∀ (i : Fin n) (k : Finset.Icc 1 (m i)),
      {r : Fin (lam i).parts.card // partFun lam i r = k.1} ≃
        {c : Fin q // (f i).count c = k.1})
    (i : Fin n) :
    Function.Injective fun r : Fin (lam i).parts.card ↦ blowupInvCol lam e ⟨i, r⟩ := by
  intro r₁ r₂ h
  have hk : partFun lam i r₁ = partFun lam i r₂ := by
    rw [← blowupInvCol_count lam e i r₁, ← blowupInvCol_count lam e i r₂]
    exact congrArg (fun c ↦ (f i).count c) h
  let k₁ : Finset.Icc 1 (m i) :=
    ⟨partFun lam i r₁, Finset.mem_Icc.mpr ⟨partFun_pos lam i r₁, partFun_le lam i r₁⟩⟩
  let k₂ : Finset.Icc 1 (m i) :=
    ⟨partFun lam i r₂, Finset.mem_Icc.mpr ⟨partFun_pos lam i r₂, partFun_le lam i r₂⟩⟩
  have heq_e : e i k₁ ⟨r₁, rfl⟩ = e i k₁ ⟨r₂, hk.symm⟩ := by
    apply Subtype.ext
    rw [equiv_subtype_cast (e i) k₁ k₂ hk (a := r₂) hk.symm rfl]
    exact h
  exact congrArg Subtype.val ((e i k₁).injective heq_e)

private lemma toMarkedColoring_blowupInvCol {n q : ℕ} {m : Fin n → ℕ}
    (lam : ∀ i : Fin n, Nat.Partition (m i)) {f : Fin n → Multiset (Fin q)}
    (hcard : ∀ i : Fin n, (f i).card = m i)
    (e : ∀ (i : Fin n) (k : Finset.Icc 1 (m i)),
      {r : Fin (lam i).parts.card // partFun lam i r = k.1} ≃
        {c : Fin q // (f i).count c = k.1}) :
    toMarkedColoring lam (blowupInvCol lam e) = f := by
  funext i; ext c
  by_cases hc : c ∈ f i
  · have hpos : 0 < (f i).count c := Multiset.count_pos.mpr hc
    have hle : (f i).count c ≤ m i := hcard i ▸ Multiset.count_le_card c (f i)
    let k : Finset.Icc 1 (m i) := ⟨(f i).count c, Finset.mem_Icc.mpr ⟨hpos, hle⟩⟩
    obtain ⟨⟨r, hrk⟩, hr_eq⟩ := (e i k).surjective ⟨c, rfl⟩
    let kr : Finset.Icc 1 (m i) :=
      ⟨partFun lam i r, Finset.mem_Icc.mpr ⟨partFun_pos lam i r, partFun_le lam i r⟩⟩
    have hcolr : blowupInvCol lam e ⟨i, r⟩ = c :=
      (equiv_subtype_cast (e i) kr k hrk (a := r) rfl hrk).trans (congrArg Subtype.val hr_eq)
    rw [← hcolr, count_toMarkedColoring_of_inj (blowupInvCol_inj lam e i) r, hcolr, hrk]
  · have hzero : (f i).count c = 0 := Multiset.count_eq_zero.mpr hc
    rw [hzero, Multiset.count_eq_zero]
    intro hmem
    obtain ⟨r, rfl⟩ := mem_toMarkedColoring_iff.mp hmem
    have hpos := partFun_pos lam i r
    rw [← blowupInvCol_count lam e i r, hzero] at hpos; omega

private lemma chromaticCount_blowup_eq_mul_partMultDenom {n q : ℕ} (S : Finset (Fin n))
    {H : Hypergraph (Fin n)} (hH : H.HasNonemptyEdges) (m : Fin n → ℕ)
    {lam : ∀ i : Fin n, Nat.Partition (m i)} (hlam : lam ∈ markedPartitionSet S m) :
    (blowupHypergraph H m lam).chromaticCount q =
      Nat.card {f : Fin n → Multiset (Fin q) //
        IsMarkedColoring S H m q f ∧ ∀ i : Fin n, multisetCounts (f i) = (lam i).parts} *
        partMultDenom lam := by
  classical
  rw [Hypergraph.chromaticCount_eq_card_isProperColoring (blowupHypergraph_vertexSet H m lam) q]
  have _ : Finite {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f} :=
    finite_isMarkedColoring S H m q
  let Base := {f : Fin n → Multiset (Fin q) //
    IsMarkedColoring S H m q f ∧ ∀ i : Fin n, multisetCounts (f i) = (lam i).parts}
  have hfin_base : Finite Base :=
    Finite.of_injective (fun x : Base ↦ (⟨x.1, x.2.1⟩ :
      {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun y ↦ y.1) h)
  let _ : Fintype Base := Fintype.ofFinite Base
  let Fib (f : Base) :=
    ∀ (i : Fin n) (k : Finset.Icc 1 (m i)),
      {r : Fin (lam i).parts.card // partFun lam i r = k.1} ≃
        {c : Fin q // (f.1 i).count c = k.1}
  have heq : {col : (Σ i : Fin n, Fin (lam i).parts.card) → Fin q //
      (blowupHypergraph H m lam).IsProperColoring col} ≃ Σ f : Base, Fib f :=
    { toFun := fun ⟨col, hcol⟩ ↦
        ⟨⟨toMarkedColoring lam col, isMarkedColoring_toMarkedColoring hlam hcol,
            multisetCounts_toMarkedColoring hcol⟩,
          fun i k ↦
            Equiv.ofBijective
              (fun r ↦ ⟨col ⟨i, r.1⟩, by
                rw [count_toMarkedColoring_of_inj
                  (injective_on_fiber_of_isProperColoring hcol i) r.1, r.2]⟩)
              ⟨fun r₁ r₂ h ↦ Subtype.ext (injective_on_fiber_of_isProperColoring hcol i
                  (congrArg Subtype.val h)),
                fun ⟨c, hc⟩ ↦ by
                  have hmem : c ∈ toMarkedColoring lam col i :=
                    Multiset.count_pos.mp (hc ▸ (Finset.mem_Icc.mp k.2).1)
                  obtain ⟨r, rfl⟩ := mem_toMarkedColoring_iff.mp hmem
                  have hrk : partFun lam i r = k.1 := by
                    rw [← count_toMarkedColoring_of_inj
                      (injective_on_fiber_of_isProperColoring hcol i) r, hc]
                  exact ⟨⟨r, hrk⟩, Subtype.ext rfl⟩⟩⟩
      invFun := fun ⟨f, e⟩ ↦
        ⟨blowupInvCol lam e,
          isProperColoring_of_toMarkedColoring hH (blowupInvCol_inj lam e)
            ((toMarkedColoring_blowupInvCol lam (isMarkedColoring_iff.mp f.2.1).2.1 e).symm ▸
              f.2.1)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
      right_inv := fun ⟨f, e⟩ ↦ by
        have hcol_to : toMarkedColoring lam (blowupInvCol lam e) = f.1 :=
          toMarkedColoring_blowupInvCol lam (isMarkedColoring_iff.mp f.2.1).2.1 e
        refine Sigma.ext (Subtype.ext hcol_to) ?_
        refine fib_heq hcol_to _ e fun i k ⟨r, hrk⟩ ↦ ?_
        let kr : Finset.Icc 1 (m i) :=
          ⟨partFun lam i r, Finset.mem_Icc.mpr ⟨partFun_pos lam i r, partFun_le lam i r⟩⟩
        exact equiv_subtype_cast (e i) kr k hrk (a := r) rfl hrk }
  have hfib_card : ∀ f : Base, Fintype.card (Fib f) = partMultDenom lam := fun f ↦ by
    dsimp only [Fib]; rw [Fintype.card_pi]
    have hprod_i : ∀ i : Fin n,
        Fintype.card (∀ k : Finset.Icc 1 (m i),
          {r : Fin (lam i).parts.card // partFun lam i r = k.1} ≃
            {c : Fin q // (f.1 i).count c = k.1}) =
          ∏ k ∈ Finset.Icc 1 (m i), ((lam i).parts.count k).factorial := fun i ↦ by
      rw [Fintype.card_pi, ← Finset.prod_coe_sort (Finset.Icc 1 (m i))]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hcard_eq :
          Fintype.card {r : Fin (lam i).parts.card // partFun lam i r = k.1} =
            Fintype.card {c : Fin q // (f.1 i).count c = k.1} := by
        rw [card_partFun_eq lam i k.1,
          count_multisetCounts_eq_card_subtype (f.1 i) (Finset.mem_Icc.mp k.2).1, f.2.2 i]
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _)
          (Fintype.equivOfCardEq hcard_eq).symm),
        Fintype.card_perm, card_partFun_eq lam i k.1]
    simp_rw [hprod_i]; rw [partMultDenom_def]
    symm; refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hmi : m i = 0 := by simpa [mem_supp_iff] using hi
    simp [hmi]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card]

/-- Counting form of the marked-to-ordinary chromatic blowup reduction for all `q : ℕ`. -/
theorem markedChromaticCount_eq_sum_blowup {n : ℕ} (S : Finset (Fin n))
    {H : Hypergraph (Fin n)} (hH : H.HasNonemptyEdges) (m : Fin n → ℕ) (q : ℕ) :
    (markedChromaticCount S H m q : ℚ) =
      ∑ lam ∈ markedPartitionSet S m,
        ((blowupHypergraph H m lam).chromaticCount q : ℚ) / (partMultDenom lam : ℚ) := by
  classical
  have hterm : ∀ lam ∈ markedPartitionSet S m,
      ((blowupHypergraph H m lam).chromaticCount q : ℚ) / (partMultDenom lam : ℚ) =
        (Nat.card {f : Fin n → Multiset (Fin q) //
          IsMarkedColoring S H m q f ∧
            ∀ i : Fin n, multisetCounts (f i) = (lam i).parts} : ℚ) := fun lam hlam ↦ by
    rw [chromaticCount_blowup_eq_mul_partMultDenom S hH m hlam, Nat.cast_mul,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (partMultDenom_pos lam).ne')]
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, markedChromaticCount_def]
  congr 1
  have _ : Finite {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f} :=
    finite_isMarkedColoring S H m q
  let _ : Fintype {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f} :=
    Fintype.ofFinite _
  have hfin_fib : ∀ lam : markedPartitionSet S m,
      Finite {f : Fin n → Multiset (Fin q) //
        IsMarkedColoring S H m q f ∧
          ∀ i : Fin n, multisetCounts (f i) = (lam.1 i).parts} := fun lam ↦
    Finite.of_injective (fun x ↦ (⟨x.1, x.2.1⟩ :
      {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun y ↦ y.1) h)
  let _ : ∀ lam : markedPartitionSet S m,
      Fintype {f : Fin n → Multiset (Fin q) //
        IsMarkedColoring S H m q f ∧
          ∀ i : Fin n, multisetCounts (f i) = (lam.1 i).parts} := fun lam ↦
    @Fintype.ofFinite _ (hfin_fib lam)
  have heq : {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f} ≃
      Σ lam : markedPartitionSet S m,
        {f : Fin n → Multiset (Fin q) //
          IsMarkedColoring S H m q f ∧
            ∀ i : Fin n, multisetCounts (f i) = (lam.1 i).parts} :=
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨⟨partitionOfColoring f (isMarkedColoring_iff.mp hf).2.1,
            partitionOfColoring_mem_markedPartitionSet hf⟩,
          ⟨f, hf, fun _ ↦ rfl⟩⟩
      invFun := fun ⟨_, ⟨f, hf, _⟩⟩ ↦ ⟨f, hf⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨lam, hlam⟩, ⟨f, hf, hpar⟩⟩ ↦ by
        have hlam_eq : partitionOfColoring f (isMarkedColoring_iff.mp hf).2.1 = lam := by
          funext i; exact Nat.Partition.ext (hpar i)
        refine Sigma.ext (Subtype.ext hlam_eq) ?_
        subst hlam_eq; rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr heq, Fintype.card_sigma,
    ← Finset.sum_coe_sort (markedPartitionSet S m)]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Nat.card_eq_fintype_card]

/-- Polynomial form of the marked-to-ordinary chromatic blowup reduction in `ℚ[X]`. -/
theorem markedChromaticPoly_eq_sum_blowup {n : ℕ} (S : Finset (Fin n))
    {H : Hypergraph (Fin n)} (hH : H.HasNonemptyEdges) (m : Fin n → ℕ) :
    markedChromaticPoly S H m =
      ∑ lam ∈ markedPartitionSet S m,
        ((partMultDenom lam : ℚ)⁻¹) •
          (hypergraphChromaticPoly (blowupHypergraph H m lam)).map (Int.castRingHom ℚ) := by
  let s : Set ℚ := Set.range (fun q : ℕ ↦ (q : ℚ))
  have hs_inf : s.Infinite := Set.infinite_range_of_injective Nat.cast_injective
  refine polynomial_rat_eq_of_infinite_eval_eq hs_inf ?_
  rintro x ⟨q, rfl⟩
  rw [← markedChromaticCount_eq_eval_markedChromaticPoly S hH m q,
    markedChromaticCount_eq_sum_blowup S hH m q, eval_finset_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have heval_map :
      ((hypergraphChromaticPoly (blowupHypergraph H m lam)).map (Int.castRingHom ℚ)).eval (q : ℚ) =
        (((hypergraphChromaticPoly (blowupHypergraph H m lam)).eval (q : ℤ) : ℤ) : ℚ) := by
    rw [← Int.cast_natCast (R := ℚ) q, Polynomial.eval_intCast_map]; rfl
  rw [Polynomial.eval_smul, smul_eq_mul, heval_map, eval_hypergraphChromaticPoly,
    Int.cast_natCast, div_eq_inv_mul]

end BlowupReduction

/-! ### 3. Four-Vertex Hypergraph Example -/

section Ex4Hypergraph

/-- Four-vertex simple hypergraph with vertex set `Fin 4` and edges `{0, 1, 2}` and `{2, 3}`. -/
def ex4Hypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {({0, 1, 2} : Set (Fin 4)), {2, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma ex4Hypergraph_def :
    ex4Hypergraph =
      { vertexSet := Set.univ
        edgeSet := {({0, 1, 2} : Set (Fin 4)), {2, 3}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp] theorem ex4Hypergraph_vertexSet : V(ex4Hypergraph) = Set.univ := by rfl

@[simp] theorem mem_edgeSet_ex4Hypergraph_iff {e : Set (Fin 4)} :
    e ∈ E(ex4Hypergraph) ↔ e = {0, 1, 2} ∨ e = {2, 3} := by rfl

/-- `ex4Hypergraph` is a simple hypergraph. -/
theorem isSimpleHypergraph_ex4Hypergraph : IsSimpleHypergraph ex4Hypergraph := by
  rw [isSimpleHypergraph_iff]
  refine ⟨ex4Hypergraph_vertexSet, ?_, ?_⟩
  · intro e he
    rcases mem_edgeSet_ex4Hypergraph_iff.mp he with rfl | rfl
    · rw [show ({0, 1, 2} : Set (Fin 4)) = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) by simp,
        Set.ncard_coe_finset]; decide
    · rw [show ({2, 3} : Set (Fin 4)) = (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) by simp,
        Set.ncard_coe_finset]; decide
  · intro e he f hf hsub
    rcases mem_edgeSet_ex4Hypergraph_iff.mp he with rfl | rfl <;>
      rcases mem_edgeSet_ex4Hypergraph_iff.mp hf with rfl | rfl
    · rfl
    · exfalso; have : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := hsub (by simp); simp at this
    · exfalso; have : (3 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4)) := hsub (by simp); simp at this
    · rfl

private def allOnesPartition (k : ℕ) : Nat.Partition k where
  parts := Multiset.replicate k 1
  parts_pos := fun h ↦ by simp [Multiset.mem_replicate.mp h]
  parts_sum := by simp

private def singletonTwoPartition : Nat.Partition 2 where
  parts := {2}
  parts_pos := fun h ↦ by simp at h; omega
  parts_sum := by simp

private lemma partition_two_eq (p : Nat.Partition 2) :
    p = singletonTwoPartition ∨ p = allOnesPartition 2 := by
  by_cases h2 : 2 ∈ p.parts
  · left; apply Nat.Partition.ext
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h2
    have hsum := p.parts_sum; rw [hs, Multiset.sum_cons] at hsum
    have hs0 : s = 0 := by
      by_contra hne; obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      have := p.parts_pos (hs ▸ Multiset.mem_cons_of_mem ha)
      have := Multiset.le_sum_of_mem ha; omega
    rw [hs, hs0]; rfl
  · right; apply Nat.Partition.ext
    have hall1 : ∀ a ∈ p.parts, a = 1 := fun a ha ↦ by
      have := p.parts_pos ha; have := p.parts_sum ▸ Multiset.le_sum_of_mem ha
      have : a ≠ 2 := fun h ↦ h2 (h ▸ ha); omega
    have hcard : p.parts.card = 2 := by
      have hsum := p.parts_sum
      have hrep : p.parts = Multiset.replicate p.parts.card 1 :=
        Multiset.eq_replicate.mpr ⟨rfl, hall1⟩
      rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum; exact hsum
    exact Multiset.eq_replicate.mpr ⟨hcard, hall1⟩

private def ex4Lam1 : ∀ i : Fin 4, Nat.Partition (![2, 1, 1, 2] i)
  | 0 => singletonTwoPartition
  | 1 => allOnesPartition 1
  | 2 => allOnesPartition 1
  | 3 => allOnesPartition 2

private def ex4Lam2 : ∀ i : Fin 4, Nat.Partition (![2, 1, 1, 2] i)
  | 0 => allOnesPartition 2
  | 1 => allOnesPartition 1
  | 2 => allOnesPartition 1
  | 3 => allOnesPartition 2

private lemma markedPartitionSet_ex4_eq :
    markedPartitionSet ({0} : Finset (Fin 4)) ![2, 1, 1, 2] = {ex4Lam1, ex4Lam2} := by
  ext lam
  rw [mem_markedPartitionSet_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases partition_two_eq (lam 0) with h0 | h0
    · left; funext i; fin_cases i
      · exact h0
      · exact Nat.Partition.ext (h 1 (by decide))
      · exact Nat.Partition.ext (h 2 (by decide))
      · exact Nat.Partition.ext (h 3 (by decide))
    · right; funext i; fin_cases i
      · exact h0
      · exact Nat.Partition.ext (h 1 (by decide))
      · exact Nat.Partition.ext (h 2 (by decide))
      · exact Nat.Partition.ext (h 3 (by decide))
  · rintro (rfl | rfl) i hi <;> fin_cases i <;>
      first | exact (hi (by decide)).elim | rfl

/-- The partition tuple set `S((2, 1, 1, 2))` for `S = {0}` has cardinality `2`, matching
Cases 1 and 2 of the four-vertex example. -/
theorem card_markedPartitionSet_ex4 :
    (markedPartitionSet ({0} : Finset (Fin 4)) ![2, 1, 1, 2]).card = 2 := by
  rw [markedPartitionSet_ex4_eq, Finset.card_pair]
  intro h
  have h0 := congrArg (fun p ↦ p.parts.card) (congrFun h 0)
  have h1 : (ex4Lam1 0).parts.card = 1 := by decide
  have h2 : (ex4Lam2 0).parts.card = 2 := by decide
  omega

private lemma partMultDenom_ex4Lam1 : partMultDenom ex4Lam1 = 2 := by
  rw [partMultDenom_def]
  have hsupp : supp (![2, 1, 1, 2] : Fin 4 → ℕ) = Finset.univ := by ext i; fin_cases i <;> simp
  rw [hsupp, Fin.prod_univ_four]
  have h0 : ∏ k ∈ Finset.Icc 1 2, ((ex4Lam1 0).parts.count k).factorial = 1 := by decide
  have h1 : ∏ k ∈ Finset.Icc 1 1, ((ex4Lam1 1).parts.count k).factorial = 1 := by decide
  have h2 : ∏ k ∈ Finset.Icc 1 1, ((ex4Lam1 2).parts.count k).factorial = 1 := by decide
  have h3 : ∏ k ∈ Finset.Icc 1 2, ((ex4Lam1 3).parts.count k).factorial = 2 := by decide
  change (∏ k ∈ Finset.Icc 1 2, ((ex4Lam1 0).parts.count k).factorial) *
      (∏ k ∈ Finset.Icc 1 1, ((ex4Lam1 1).parts.count k).factorial) *
      (∏ k ∈ Finset.Icc 1 1, ((ex4Lam1 2).parts.count k).factorial) *
      (∏ k ∈ Finset.Icc 1 2, ((ex4Lam1 3).parts.count k).factorial) = 2
  rw [h0, h1, h2, h3]

private lemma partMultDenom_ex4Lam2 : partMultDenom ex4Lam2 = 4 := by
  rw [partMultDenom_def]
  have hsupp : supp (![2, 1, 1, 2] : Fin 4 → ℕ) = Finset.univ := by ext i; fin_cases i <;> simp
  rw [hsupp, Fin.prod_univ_four]
  have h0 : ∏ k ∈ Finset.Icc 1 2, ((ex4Lam2 0).parts.count k).factorial = 2 := by decide
  have h1 : ∏ k ∈ Finset.Icc 1 1, ((ex4Lam2 1).parts.count k).factorial = 1 := by decide
  have h2 : ∏ k ∈ Finset.Icc 1 1, ((ex4Lam2 2).parts.count k).factorial = 1 := by decide
  have h3 : ∏ k ∈ Finset.Icc 1 2, ((ex4Lam2 3).parts.count k).factorial = 2 := by decide
  change (∏ k ∈ Finset.Icc 1 2, ((ex4Lam2 0).parts.count k).factorial) *
      (∏ k ∈ Finset.Icc 1 1, ((ex4Lam2 1).parts.count k).factorial) *
      (∏ k ∈ Finset.Icc 1 1, ((ex4Lam2 2).parts.count k).factorial) *
      (∏ k ∈ Finset.Icc 1 2, ((ex4Lam2 3).parts.count k).factorial) = 4
  rw [h0, h1, h2, h3]

private lemma card_ne_fin (q : ℕ) (c : Fin q) : Fintype.card {x : Fin q // x ≠ c} = q - 1 := by
  classical
  rw [Fintype.card_subtype,
    show Finset.univ.filter (fun x : Fin q ↦ x ≠ c) = Finset.univ.erase c from by
      ext x; simp [Finset.mem_erase],
    Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]

private lemma card_ne_two_fin (q : ℕ) {c d : Fin q} (hdc : d ≠ c) :
    Fintype.card {x : Fin q // x ≠ c ∧ x ≠ d} = q - 2 := by
  classical
  rw [Fintype.card_subtype,
    show Finset.univ.filter (fun x : Fin q ↦ x ≠ c ∧ x ≠ d) =
        (Finset.univ.erase c).erase d from by ext x; simp [Finset.mem_erase, and_comm],
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hdc, Finset.mem_univ d⟩),
    Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

private lemma blowup_ex4_isProper_iff {q : ℕ}
    {lam : ∀ i : Fin 4, Nat.Partition (![2, 1, 1, 2] i)}
    {col : (Σ i : Fin 4, Fin (lam i).parts.card) → Fin q} :
    (blowupHypergraph ex4Hypergraph ![2, 1, 1, 2] lam).IsProperColoring col ↔
      (∀ i : Fin 4, Function.Injective fun r ↦ col ⟨i, r⟩) ∧
      (∀ (r0 : Fin (lam 0).parts.card) (r1 : Fin (lam 1).parts.card) (r2 : Fin (lam 2).parts.card),
        ¬ (col ⟨0, r0⟩ = col ⟨2, r2⟩ ∧ col ⟨1, r1⟩ = col ⟨2, r2⟩)) ∧
      (∀ (r2 : Fin (lam 2).parts.card) (r3 : Fin (lam 3).parts.card),
        col ⟨3, r3⟩ ≠ col ⟨2, r2⟩) := by
  constructor
  · intro hcol
    refine ⟨injective_on_fiber_of_isProperColoring hcol, ?_, ?_⟩
    · intro r0 r1 r2 ⟨h02, h12⟩
      let φ : (i : Fin 4) → i ∈ ({0, 1, 2} : Set (Fin 4)) → Fin (lam i).parts.card := fun i hi ↦
        if h0 : i = 0 then h0 ▸ r0
        else if h1 : i = 1 then h1 ▸ r1
        else (hi.resolve_left h0).resolve_left h1 ▸ r2
      have hedge : ({p | ∃ h : p.1 ∈ ({0, 1, 2} : Set (Fin 4)), p.2 = φ p.1 h} : Set _) ∈
          E(blowupHypergraph ex4Hypergraph ![2, 1, 1, 2] lam) :=
        mem_edgeSet_blowupHypergraph_iff.mpr (Or.inr ⟨{0, 1, 2}, Or.inl rfl, φ, rfl⟩)
      obtain ⟨⟨ui, ur⟩, ⟨hu, hur⟩, ⟨vi, vr⟩, ⟨hv, hvr⟩, huv⟩ := hcol _ hedge
      dsimp only at hu hur hv hvr; subst hur; subst hvr
      have hval : ∀ (i : Fin 4) (hi : i ∈ ({0, 1, 2} : Set (Fin 4))),
          col ⟨i, φ i hi⟩ = col ⟨2, r2⟩ := fun i hi ↦ by
        rcases hi with rfl | rfl | rfl
        · simpa [φ] using h02
        · simpa [φ] using h12
        · simp [φ]
      exact huv ((hval ui hu).trans (hval vi hv).symm)
    · intro r2 r3 h32
      let φ : (i : Fin 4) → i ∈ ({2, 3} : Set (Fin 4)) → Fin (lam i).parts.card := fun i hi ↦
        if h2 : i = 2 then h2 ▸ r2 else (hi.resolve_left h2) ▸ r3
      have hedge : ({p | ∃ h : p.1 ∈ ({2, 3} : Set (Fin 4)), p.2 = φ p.1 h} : Set _) ∈
          E(blowupHypergraph ex4Hypergraph ![2, 1, 1, 2] lam) :=
        mem_edgeSet_blowupHypergraph_iff.mpr (Or.inr ⟨{2, 3}, Or.inr rfl, φ, rfl⟩)
      obtain ⟨⟨ui, ur⟩, ⟨hu, hur⟩, ⟨vi, vr⟩, ⟨hv, hvr⟩, huv⟩ := hcol _ hedge
      dsimp only at hu hur hv hvr; subst hur; subst hvr
      have hval : ∀ (i : Fin 4) (hi : i ∈ ({2, 3} : Set (Fin 4))),
          col ⟨i, φ i hi⟩ = col ⟨2, r2⟩ := fun i hi ↦ by
        rcases hi with rfl | rfl
        · simp [φ]
        · simpa [φ] using h32
      exact huv ((hval ui hu).trans (hval vi hv).symm)
  · rintro ⟨hinj, h012, h23⟩ f hf
    rcases mem_edgeSet_blowupHypergraph_iff.mp hf with
      ⟨i, r, s, hrs, rfl⟩ | ⟨edge, hedge, φ, rfl⟩
    · exact ⟨⟨i, r⟩, by simp, ⟨i, s⟩, by simp, fun h ↦ hrs (hinj i h)⟩
    · rcases mem_edgeSet_ex4Hypergraph_iff.mp hedge with rfl | rfl
      · by_cases h02 : col ⟨0, φ 0 (by simp)⟩ = col ⟨2, φ 2 (by simp)⟩
        · exact ⟨⟨1, φ 1 (by simp)⟩, ⟨by simp, rfl⟩, ⟨2, φ 2 (by simp)⟩, ⟨by simp, rfl⟩,
            fun h ↦ h012 _ _ _ ⟨h02, h⟩⟩
        · exact ⟨⟨0, φ 0 (by simp)⟩, ⟨by simp, rfl⟩, ⟨2, φ 2 (by simp)⟩, ⟨by simp, rfl⟩, h02⟩
      · exact ⟨⟨3, φ 3 (by simp)⟩, ⟨by simp, rfl⟩, ⟨2, φ 2 (by simp)⟩, ⟨by simp, rfl⟩, h23 _ _⟩

private lemma fin_eq_of_card_one {k : ℕ} (hk : k = 1) (a b : Fin k) : a = b :=
  Fin.ext (by omega)

private lemma fin_eq_of_val_ne_zero {k : ℕ} (hk : k = 2) {a b : Fin k}
    (ha : a.1 ≠ 0) (hb : b.1 ≠ 0) : a = b :=
  Fin.ext (by omega)

private lemma chromaticCount_ex4Lam1 (q : ℕ) :
    ((blowupHypergraph ex4Hypergraph ![2, 1, 1, 2] ex4Lam1).chromaticCount q : ℚ) =
      (q : ℚ) * ((q : ℚ) - 1) * ((q : ℚ) - 2) * ((q : ℚ) ^ 2 - 1) := by
  classical
  rw [Hypergraph.chromaticCount_eq_card_isProperColoring (blowupHypergraph_vertexSet _ _ _) q]
  have hc0 : (ex4Lam1 0).parts.card = 1 := by decide
  have hc1 : (ex4Lam1 1).parts.card = 1 := by decide
  have hc2 : (ex4Lam1 2).parts.card = 1 := by decide
  have hc3 : (ex4Lam1 3).parts.card = 2 := by decide
  let r0 : Fin (ex4Lam1 0).parts.card := ⟨0, by omega⟩
  let r1 : Fin (ex4Lam1 1).parts.card := ⟨0, by omega⟩
  let r2 : Fin (ex4Lam1 2).parts.card := ⟨0, by omega⟩
  let r30 : Fin (ex4Lam1 3).parts.card := ⟨0, by omega⟩
  let r31 : Fin (ex4Lam1 3).parts.card := ⟨1, by omega⟩
  let P (c : Fin q) (d : {x : Fin q // x ≠ c}) (_ : {x : Fin q // x ≠ c ∧ x ≠ d.1}) :=
    {ab : Fin q × Fin q // ab ≠ (c, c)}
  have heq : {col : (Σ i : Fin 4, Fin (ex4Lam1 i).parts.card) → Fin q //
      (blowupHypergraph ex4Hypergraph ![2, 1, 1, 2] ex4Lam1).IsProperColoring col} ≃
      Σ (c : Fin q) (d : {x : Fin q // x ≠ c}) (e : {x : Fin q // x ≠ c ∧ x ≠ d.1}), P c d e :=
    { toFun := fun ⟨col, hcol⟩ ↦
        have ⟨hinj, h012, h23⟩ := blowup_ex4_isProper_iff.mp hcol
        ⟨col ⟨2, r2⟩, ⟨col ⟨3, r30⟩, h23 r2 r30⟩,
          ⟨col ⟨3, r31⟩, h23 r2 r31, fun h ↦ by
            have := congrArg Fin.val (hinj 3 h); simp [r30, r31] at this⟩,
          ⟨(col ⟨0, r0⟩, col ⟨1, r1⟩), fun h ↦
            h012 r0 r1 r2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩⟩
      invFun := fun ⟨c, ⟨d, hdc⟩, ⟨e, hec, hed⟩, ⟨⟨a, b⟩, hab⟩⟩ ↦
        let col : (Σ i : Fin 4, Fin (ex4Lam1 i).parts.card) → Fin q := fun ⟨i, r⟩ ↦
          match i with | 0 => a | 1 => b | 2 => c | 3 => if r.1 = 0 then d else e
        ⟨col, blowup_ex4_isProper_iff.mpr ⟨fun i s t h ↦ by
            fin_cases i
            · exact fin_eq_of_card_one hc0 s t
            · exact fin_eq_of_card_one hc1 s t
            · exact fin_eq_of_card_one hc2 s t
            · by_cases hs : s.1 = 0 <;> by_cases ht : t.1 = 0
              · exact Fin.ext (by omega)
              · simp only [col, hs, ht, ↓reduceIte] at h; exact (hed h.symm).elim
              · simp only [col, hs, ht, ↓reduceIte] at h; exact (hed h).elim
              · exact fin_eq_of_val_ne_zero hc3 hs ht,
          fun _ _ _ ⟨ha, hb⟩ ↦ hab (Prod.ext ha hb),
          fun _ s ↦ by dsimp only [col]; split_ifs <;> first | exact hdc | exact hec⟩⟩
      left_inv := fun ⟨col, _⟩ ↦ by
        apply Subtype.ext; funext ⟨i, r⟩
        fin_cases i
        · exact congrArg col (Sigma.ext rfl (heq_of_eq (fin_eq_of_card_one hc0 r0 r)))
        · exact congrArg col (Sigma.ext rfl (heq_of_eq (fin_eq_of_card_one hc1 r1 r)))
        · exact congrArg col (Sigma.ext rfl (heq_of_eq (fin_eq_of_card_one hc2 r2 r)))
        · by_cases hr : r.1 = 0
          · simp only [hr, ↓reduceIte]
            exact congrArg col (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [r30]; omega))))
          · simp only [hr, ↓reduceIte]
            exact congrArg col (Sigma.ext rfl
              (heq_of_eq (fin_eq_of_val_ne_zero hc3 Nat.one_ne_zero hr)))
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ by simp [r30, r31] }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  have hcardP : ∀ (c : Fin q) (d : {x : Fin q // x ≠ c})
      (e : {x : Fin q // x ≠ c ∧ x ≠ d.1}), Fintype.card (P c d e) = q ^ 2 - 1 := fun c _ _ ↦ by
    dsimp only [P]
    rw [Fintype.card_subtype,
      show Finset.univ.filter (fun ab : Fin q × Fin q ↦ ab ≠ (c, c)) =
          Finset.univ.erase (c, c) from by ext ab; simp [Finset.mem_erase],
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  simp only [Fintype.card_sigma, hcardP, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simp_rw [fun (c : Fin q) (d : {x : Fin q // x ≠ c}) ↦ card_ne_two_fin q d.2]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_ne_fin, Fintype.card_fin]
  by_cases hq : 2 ≤ q
  · have hq1 : 1 ≤ q := by omega
    have hq2 : 1 ≤ q ^ 2 := by nlinarith
    push_cast [Nat.cast_sub hq, Nat.cast_sub hq1, Nat.cast_sub hq2]; ring
  · interval_cases q <;> norm_num

private lemma chromaticCount_ex4Lam2 (q : ℕ) :
    ((blowupHypergraph ex4Hypergraph ![2, 1, 1, 2] ex4Lam2).chromaticCount q : ℚ) =
      (q : ℚ) * ((q : ℚ) - 1) ^ 2 * ((q : ℚ) - 2) * ((q : ℚ) ^ 2 - 2) := by
  classical
  rw [Hypergraph.chromaticCount_eq_card_isProperColoring (blowupHypergraph_vertexSet _ _ _) q]
  have hc0 : (ex4Lam2 0).parts.card = 2 := by decide
  have hc1 : (ex4Lam2 1).parts.card = 1 := by decide
  have hc2 : (ex4Lam2 2).parts.card = 1 := by decide
  have hc3 : (ex4Lam2 3).parts.card = 2 := by decide
  let r00 : Fin (ex4Lam2 0).parts.card := ⟨0, by omega⟩
  let r01 : Fin (ex4Lam2 0).parts.card := ⟨1, by omega⟩
  let r1 : Fin (ex4Lam2 1).parts.card := ⟨0, by omega⟩
  let r2 : Fin (ex4Lam2 2).parts.card := ⟨0, by omega⟩
  let r30 : Fin (ex4Lam2 3).parts.card := ⟨0, by omega⟩
  let r31 : Fin (ex4Lam2 3).parts.card := ⟨1, by omega⟩
  let Q (c : Fin q) :=
    (Σ (a : {x : Fin q // x ≠ c}), {f : Fin q // f ≠ c ∧ f ≠ a.1}) ⊕
      ({b : Fin q // b ≠ c} × Σ (a : Fin q), {f : Fin q // f ≠ a})
  have heq : {col : (Σ i : Fin 4, Fin (ex4Lam2 i).parts.card) → Fin q //
      (blowupHypergraph ex4Hypergraph ![2, 1, 1, 2] ex4Lam2).IsProperColoring col} ≃
      Σ (c : Fin q) (d : {x : Fin q // x ≠ c}) (_ : {x : Fin q // x ≠ c ∧ x ≠ d.1}), Q c :=
    { toFun := fun ⟨col, hcol⟩ ↦
        have ⟨hinj, h012, h23⟩ := blowup_ex4_isProper_iff.mp hcol
        have hed : col ⟨3, r31⟩ ≠ col ⟨3, r30⟩ := fun h ↦ by
          have := congrArg Fin.val (hinj 3 h); simp [r30, r31] at this
        have hfa : col ⟨0, r01⟩ ≠ col ⟨0, r00⟩ := fun h ↦ by
          have := congrArg Fin.val (hinj 0 h); simp [r00, r01] at this
        ⟨col ⟨2, r2⟩, ⟨col ⟨3, r30⟩, h23 r2 r30⟩, ⟨col ⟨3, r31⟩, h23 r2 r31, hed⟩,
          if hbc : col ⟨1, r1⟩ = col ⟨2, r2⟩ then
            Sum.inl ⟨⟨col ⟨0, r00⟩, fun h ↦ h012 r00 r1 r2 ⟨h, hbc⟩⟩,
              ⟨col ⟨0, r01⟩, fun h ↦ h012 r01 r1 r2 ⟨h, hbc⟩, hfa⟩⟩
          else
            Sum.inr (⟨col ⟨1, r1⟩, hbc⟩, ⟨col ⟨0, r00⟩, ⟨col ⟨0, r01⟩, hfa⟩⟩)⟩
      invFun := fun ⟨c, ⟨d, hdc⟩, ⟨e, hec, hed⟩, rest⟩ ↦
        let a := match rest with | Sum.inl ⟨⟨a, _⟩, _⟩ => a | Sum.inr (_, ⟨a, _⟩) => a
        let f0 := match rest with | Sum.inl ⟨_, ⟨f0, _⟩⟩ => f0 | Sum.inr (_, ⟨_, ⟨f0, _⟩⟩) => f0
        let b := match rest with | Sum.inl _ => c | Sum.inr (⟨b, _⟩, _) => b
        let col : (Σ i : Fin 4, Fin (ex4Lam2 i).parts.card) → Fin q := fun ⟨i, r⟩ ↦
          match i with
          | 0 => if r.1 = 0 then a else f0
          | 1 => b | 2 => c | 3 => if r.1 = 0 then d else e
        ⟨col, blowup_ex4_isProper_iff.mpr ⟨fun i s t h ↦ by
            have hfa : f0 ≠ a := by
              rcases rest with ⟨⟨_, _⟩, ⟨_, _, hfa⟩⟩ | ⟨⟨_, _⟩, ⟨_, ⟨_, hfa⟩⟩⟩ <;> exact hfa
            fin_cases i
            · by_cases hs : s.1 = 0 <;> by_cases ht : t.1 = 0
              · exact Fin.ext (by omega)
              · simp only [col, hs, ht, ↓reduceIte] at h; exact (hfa h.symm).elim
              · simp only [col, hs, ht, ↓reduceIte] at h; exact (hfa h).elim
              · exact fin_eq_of_val_ne_zero hc0 hs ht
            · exact fin_eq_of_card_one hc1 s t
            · exact fin_eq_of_card_one hc2 s t
            · by_cases hs : s.1 = 0 <;> by_cases ht : t.1 = 0
              · exact Fin.ext (by omega)
              · simp only [col, hs, ht, ↓reduceIte] at h; exact (hed h.symm).elim
              · simp only [col, hs, ht, ↓reduceIte] at h; exact (hed h).elim
              · exact fin_eq_of_val_ne_zero hc3 hs ht,
          fun s _ _ ⟨hs, hb⟩ ↦ by
            rcases rest with ⟨⟨a, hac⟩, ⟨f0, hfc, _⟩⟩ | ⟨⟨b, hbc⟩, ⟨_, ⟨_, _⟩⟩⟩
            · dsimp only [col] at hs; split_ifs at hs <;> first | exact hac hs | exact hfc hs
            · exact hbc hb,
          fun _ s ↦ by dsimp only [col]; split_ifs <;> first | exact hdc | exact hec⟩⟩
      left_inv := fun ⟨col, _⟩ ↦ by
        apply Subtype.ext; funext ⟨i, r⟩
        by_cases hbc : col ⟨1, r1⟩ = col ⟨2, r2⟩
        · simp only [hbc, ↓reduceDIte]
          fin_cases i
          · by_cases hr : r.1 = 0
            · simp only [hr, ↓reduceIte]
              exact congrArg col (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [r00]; omega))))
            · simp only [hr, ↓reduceIte]
              exact congrArg col (Sigma.ext rfl
                (heq_of_eq (fin_eq_of_val_ne_zero hc0 Nat.one_ne_zero hr)))
          · exact hbc.symm.trans (congrArg col (Sigma.ext rfl
              (heq_of_eq (fin_eq_of_card_one hc1 r1 r))))
          · exact congrArg col (Sigma.ext rfl (heq_of_eq (fin_eq_of_card_one hc2 r2 r)))
          · by_cases hr : r.1 = 0
            · simp only [hr, ↓reduceIte]
              exact congrArg col (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [r30]; omega))))
            · simp only [hr, ↓reduceIte]
              exact congrArg col (Sigma.ext rfl
                (heq_of_eq (fin_eq_of_val_ne_zero hc3 Nat.one_ne_zero hr)))
        · simp only [hbc, ↓reduceDIte]
          fin_cases i
          · by_cases hr : r.1 = 0
            · simp only [hr, ↓reduceIte]
              exact congrArg col (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [r00]; omega))))
            · simp only [hr, ↓reduceIte]
              exact congrArg col (Sigma.ext rfl
                (heq_of_eq (fin_eq_of_val_ne_zero hc0 Nat.one_ne_zero hr)))
          · exact congrArg col (Sigma.ext rfl (heq_of_eq (fin_eq_of_card_one hc1 r1 r)))
          · exact congrArg col (Sigma.ext rfl (heq_of_eq (fin_eq_of_card_one hc2 r2 r)))
          · by_cases hr : r.1 = 0
            · simp only [hr, ↓reduceIte]
              exact congrArg col (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [r30]; omega))))
            · simp only [hr, ↓reduceIte]
              exact congrArg col (Sigma.ext rfl
                (heq_of_eq (fin_eq_of_val_ne_zero hc3 Nat.one_ne_zero hr)))
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _, _⟩, rest⟩ ↦ by
        rcases rest with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ | ⟨⟨_, hbc⟩, ⟨_, ⟨_, _⟩⟩⟩
        · simp [r00, r01, r30, r31]
        · simp [r00, r01, r30, r31, hbc] }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  have hcardQ : ∀ c : Fin q,
      Fintype.card (Q c) = (q - 1) * (q - 2) + (q - 1) * (q * (q - 1)) := fun c ↦ by
    dsimp only [Q]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma]
    simp_rw [fun a : {x : Fin q // x ≠ c} ↦ card_ne_two_fin q a.2]
    simp only [card_ne_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
  simp only [Fintype.card_sigma, hcardQ, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simp_rw [fun (c : Fin q) (d : {x : Fin q // x ≠ c}) ↦ card_ne_two_fin q d.2]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_ne_fin, Fintype.card_fin]
  by_cases hq : 2 ≤ q
  · have hq1 : 1 ≤ q := by omega
    push_cast [Nat.cast_sub hq, Nat.cast_sub hq1]; ring
  · interval_cases q <;> norm_num

/-- Marked multi-coloring count for the four-vertex hypergraph example for all `q : ℕ`. -/
theorem markedChromaticCount_ex4Hypergraph (q : ℕ) :
    (markedChromaticCount ({0} : Finset (Fin 4)) ex4Hypergraph ![2, 1, 1, 2] q : ℚ) =
      (q : ℚ) ^ 2 * ((q : ℚ) - 1) ^ 2 * ((q : ℚ) ^ 2 - 4) / 4 := by
  rw [markedChromaticCount_eq_sum_blowup {0} isSimpleHypergraph_ex4Hypergraph.hasNonemptyEdges,
    markedPartitionSet_ex4_eq, Finset.sum_pair]
  · rw [chromaticCount_ex4Lam1, chromaticCount_ex4Lam2,
      partMultDenom_ex4Lam1, partMultDenom_ex4Lam2]
    push_cast; ring
  · intro h
    have h0 := congrArg (fun p ↦ p.parts.card) (congrFun h 0)
    have h1 : (ex4Lam1 0).parts.card = 1 := by decide
    have h2 : (ex4Lam2 0).parts.card = 2 := by decide
    omega

/-- Exact marked chromatic polynomial for the four-vertex hypergraph example. -/
theorem markedChromaticPoly_ex4Hypergraph :
    markedChromaticPoly ({0} : Finset (Fin 4)) ex4Hypergraph ![2, 1, 1, 2] =
      (1 / 4 : ℚ) • (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2 * (Polynomial.X ^ 2 - 4)) := by
  let s : Set ℚ := Set.range (fun q : ℕ ↦ (q : ℚ))
  have hs_inf : s.Infinite := Set.infinite_range_of_injective Nat.cast_injective
  refine polynomial_rat_eq_of_infinite_eval_eq hs_inf ?_
  rintro x ⟨q, rfl⟩
  rw [← markedChromaticCount_eq_eval_markedChromaticPoly {0}
      isSimpleHypergraph_ex4Hypergraph.hasNonemptyEdges,
    markedChromaticCount_ex4Hypergraph]
  simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  ring

end Ex4Hypergraph

/-! ### 4. Chordal Backward PEO and Marked PEO Formula -/

section ChordalPEO

/-- Backward perfect elimination ordering on `Fin n`: for every `k`, the earlier neighbors
`{i < k | G.Adj i k}` form a clique in `G`. -/
def IsBackwardPEO {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < k → j < k → i ≠ j → G.Adj i k → G.Adj j k → G.Adj i j

lemma isBackwardPEO_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsBackwardPEO G ↔
      ∀ ⦃i j k : Fin n⦄, i < k → j < k → i ≠ j → G.Adj i k → G.Adj j k → G.Adj i j := by
  rfl

@[simp, grind =] theorem isBackwardPEO_iff {n : ℕ} {G : SimpleGraph (Fin n)} :
    IsBackwardPEO G ↔
      ∀ ⦃i j k : Fin n⦄, i < k → j < k → i ≠ j → G.Adj i k → G.Adj j k → G.Adj i j := by
  rfl

/-- `IsBackwardPEO G` is equivalent to `Fin.revOrderIso.toEquiv` being a forward perfect
elimination ordering in the sense of `SimpleGraph.IsPerfectElimination`. -/
theorem isBackwardPEO_iff_isPerfectElimination_rev {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsBackwardPEO G ↔ G.IsPerfectElimination Fin.revOrderIso.toEquiv := by
  rw [isBackwardPEO_iff]
  have hpeo : G.IsPerfectElimination (Fin.revOrderIso.toEquiv : Fin n ≃ Fin n) ↔
      ∀ ⦃i j k : Fin n⦄, i < j → i < k → j ≠ k →
        G.Adj (Fin.rev i) (Fin.rev j) → G.Adj (Fin.rev i) (Fin.rev k) →
          G.Adj (Fin.rev j) (Fin.rev k) :=
    SimpleGraph.isPerfectElimination_iff
  rw [hpeo]
  constructor
  · intro h i j k hij hik hjk hadj1 hadj2
    exact h (Fin.rev_lt_rev.mpr hij) (Fin.rev_lt_rev.mpr hik)
      (fun hEq ↦ hjk (Fin.rev_injective hEq)) hadj1.symm hadj2.symm
  · intro h i j k hik hjk hij hadj1 hadj2
    have h1 : G.Adj (Fin.rev (Fin.rev k)) (Fin.rev (Fin.rev i)) := by simpa using hadj1.symm
    have h2 : G.Adj (Fin.rev (Fin.rev k)) (Fin.rev (Fin.rev j)) := by simpa using hadj2.symm
    simpa using h (Fin.rev_lt_rev.mpr hik) (Fin.rev_lt_rev.mpr hjk)
      (fun hEq ↦ hij (Fin.rev_injective hEq)) h1 h2

/-- Any graph on `Fin n` admitting a backward PEO is chordal. -/
theorem isChordal_of_isBackwardPEO {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsBackwardPEO G) :
    G.IsChordal := by
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  refine ⟨(finCongr (Fintype.card_fin n)).trans Fin.revPerm, ?_⟩
  rw [SimpleGraph.isPerfectElimination_iff]
  have hpeo := SimpleGraph.isPerfectElimination_iff.mp
    ((isBackwardPEO_iff_isPerfectElimination_rev G).mp hG :
      G.IsPerfectElimination (Fin.revOrderIso.toEquiv : Fin n ≃ Fin n))
  intro i j k hij hik hjk hadj1 hadj2
  exact hpeo (by simpa using hij) (by simpa using hik)
    (fun h ↦ hjk (Fin.ext (by simpa using h))) hadj1 hadj2

private def IsBlowupGraphColoring {n q : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → ℕ)
    (col : (Σ i : Fin n, Fin (s i)) → Fin q) : Prop :=
  (∀ i : Fin n, Function.Injective fun r : Fin (s i) ↦ col ⟨i, r⟩) ∧
    ∀ ⦃u v : Fin n⦄, G.Adj u v → ∀ (r : Fin (s u)) (r' : Fin (s v)), col ⟨u, r⟩ ≠ col ⟨v, r'⟩

private lemma isProperColoring_blowup_graph_iff {n q : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (m : Fin n → ℕ) (lam : ∀ i : Fin n, Nat.Partition (m i))
    (col : (Σ i : Fin n, Fin (lam i).parts.card) → Fin q) :
    (blowupHypergraph (hypergraphOfGraph G) m lam).IsProperColoring col ↔
      IsBlowupGraphColoring G (fun i ↦ (lam i).parts.card) col := by
  constructor
  · intro hcol
    refine ⟨injective_on_fiber_of_isProperColoring hcol, fun u v huv r r' hEq ↦ ?_⟩
    have hne : u ≠ v := G.ne_of_adj huv
    let φ : (i : Fin n) → i ∈ ({u, v} : Set (Fin n)) → Fin (lam i).parts.card := fun i hi ↦
      if hiu : i = u then hiu ▸ r else (hi.resolve_left hiu) ▸ r'
    have hedge : ({p | ∃ h : p.1 ∈ ({u, v} : Set (Fin n)), p.2 = φ p.1 h} : Set _) ∈
        E(blowupHypergraph (hypergraphOfGraph G) m lam) :=
      mem_edgeSet_blowupHypergraph_iff.mpr
        (Or.inr ⟨{u, v}, mem_edgeSet_hypergraphOfGraph_iff.mpr ⟨u, v, huv, rfl⟩, φ, rfl⟩)
    obtain ⟨⟨ai, ar⟩, ⟨ha, har⟩, ⟨bi, br⟩, ⟨hb, hbr⟩, hab⟩ := hcol _ hedge
    dsimp only at ha har hb hbr; subst har; subst hbr
    have hval : ∀ (i : Fin n) (hi : i ∈ ({u, v} : Set (Fin n))),
        col ⟨i, φ i hi⟩ = col ⟨u, r⟩ := fun i hi ↦ by
      rcases hi with rfl | rfl
      · simp [φ]
      · simp [φ, hne.symm, hEq]
    exact hab ((hval ai ha).trans (hval bi hb).symm)
  · rintro ⟨hinj, hadj⟩ f hf
    rcases mem_edgeSet_blowupHypergraph_iff.mp hf with
      ⟨i, r, s, hrs, rfl⟩ | ⟨e, he, φ, rfl⟩
    · exact ⟨⟨i, r⟩, by simp, ⟨i, s⟩, by simp, fun h ↦ hrs (hinj i h)⟩
    · obtain ⟨u, v, huv, rfl⟩ := mem_edgeSet_hypergraphOfGraph_iff.mp he
      exact ⟨⟨u, φ u (by simp)⟩, ⟨by simp, rfl⟩, ⟨v, φ v (by simp)⟩, ⟨by simp, rfl⟩,
        hadj huv _ _⟩

private lemma card_isBlowupGraphColoring_of_isBackwardPEO :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsBackwardPEO G → ∀ (s : Fin n → ℕ) (q : ℕ),
        Nat.card {col : (Σ i : Fin n, Fin (s i)) → Fin q // IsBlowupGraphColoring G s col} =
          ∏ j : Fin n,
            (q - ∑ i ∈ Finset.univ.filter (fun i ↦ i < j ∧ G.Adj i j), s i).descFactorial (s j)
  | 0, G, _, _, s, q => by
    have : Unique {col : (Σ i : Fin 0, Fin (s i)) → Fin q // IsBlowupGraphColoring G s col} :=
      { default := ⟨fun p ↦ Fin.elim0 p.1, fun i ↦ Fin.elim0 i, fun u ↦ Fin.elim0 u⟩
        uniq := fun ⟨col, _⟩ ↦ Subtype.ext (funext fun p ↦ Fin.elim0 p.1) }
    simp
  | n + 1, G, _, hG, s, q => by
    classical
    let G' : SimpleGraph (Fin n) := G.comap Fin.castSucc
    let s' : Fin n → ℕ := fun i ↦ s i.castSucc
    have hG' : IsBackwardPEO G' := fun i j k hik hjk hij h1 h2 ↦
      hG (Fin.castSucc_lt_castSucc_iff.mpr hik) (Fin.castSucc_lt_castSucc_iff.mpr hjk)
        (fun h ↦ hij (Fin.castSucc_injective n h)) h1 h2
    let N : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ G.Adj i.castSucc (Fin.last n)
    let Base := {col' : (Σ i : Fin n, Fin (s' i)) → Fin q // IsBlowupGraphColoring G' s' col'}
    let forb (col' : Base) : Finset (Fin q) :=
      (N.sigma fun i ↦ (Finset.univ : Finset (Fin (s' i)))).image fun p ↦ col'.1 ⟨p.1, p.2⟩
    have hforb_card : ∀ col' : Base, (forb col').card = ∑ i ∈ N, s' i := fun col' ↦ by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_sigma]; simp [Finset.card_univ, Fintype.card_fin]
      · intro p hp r hr hEq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
          true_and, N] at hp hr
        by_cases hij : p.1 = r.1
        · rcases p with ⟨pi, pr⟩; rcases r with ⟨ri, rr⟩
          dsimp only at hij hEq; subst hij
          exact Sigma.ext rfl (heq_of_eq (col'.2.1 pi hEq))
        · exfalso
          have hadj : G'.Adj p.1 r.1 :=
            hG (Fin.castSucc_lt_last p.1) (Fin.castSucc_lt_last r.1)
              (fun h ↦ hij (Fin.castSucc_injective n h)) hp.1 hr.1
          exact col'.2.2 hadj p.2 r.2 hEq
    have heq : {col : (Σ i : Fin (n + 1), Fin (s i)) → Fin q // IsBlowupGraphColoring G s col} ≃
        Σ col' : Base, Fin (s (Fin.last n)) ↪ {c : Fin q // c ∉ forb col'} :=
      { toFun := fun ⟨col, hcol⟩ ↦
          let col' : Base :=
            ⟨fun ⟨i, r⟩ ↦ col ⟨i.castSucc, r⟩,
              fun i ↦ hcol.1 i.castSucc, fun _ _ huv r r' ↦ hcol.2 huv r r'⟩
          ⟨col',
            ⟨fun r ↦ ⟨col ⟨Fin.last n, r⟩, fun hmem ↦ by
                simp only [forb, Finset.mem_image, Finset.mem_sigma, Finset.mem_filter,
                  Finset.mem_univ, true_and, N] at hmem
                obtain ⟨⟨i, r'⟩, ⟨hadj, _⟩, hEq⟩ := hmem
                exact hcol.2 hadj r' r hEq⟩,
              fun r₁ r₂ h ↦ hcol.1 (Fin.last n) (congrArg Subtype.val h)⟩⟩
        invFun := fun ⟨col', emb⟩ ↦
          let col : (Σ i : Fin (n + 1), Fin (s i)) → Fin q := fun ⟨i, r⟩ ↦
            Fin.lastCases (fun r ↦ (emb r).1) (fun j r ↦ col'.1 ⟨j, r⟩) i r
          ⟨col,
            ⟨fun i ↦ Fin.lastCases
                (fun r₁ r₂ h ↦ by
                  simp only [col, Fin.lastCases_last] at h
                  exact emb.injective (Subtype.ext h))
                (fun j r₁ r₂ h ↦ by
                  simp only [col, Fin.lastCases_castSucc] at h
                  exact col'.2.1 j h) i,
              fun u v ↦ by
                refine Fin.lastCases ?_ (fun u' ↦ ?_) u
                · refine Fin.lastCases (fun huv _ _ ↦ (huv.ne rfl).elim) (fun v' huv r r' ↦ ?_) v
                  simp only [col, Fin.lastCases_last, Fin.lastCases_castSucc]
                  intro hEq
                  have hmem : (emb r).1 ∈ forb col' := by
                    simp only [forb, Finset.mem_image, Finset.mem_sigma, Finset.mem_filter,
                      Finset.mem_univ, true_and, N]
                    exact ⟨⟨v', r'⟩, ⟨huv.symm, trivial⟩, hEq.symm⟩
                  exact (emb r).2 hmem
                · refine Fin.lastCases (fun huv r r' ↦ ?_) (fun v' huv r r' ↦ ?_) v
                  · simp only [col, Fin.lastCases_last, Fin.lastCases_castSucc]
                    intro hEq
                    have hmem : (emb r').1 ∈ forb col' := by
                      simp only [forb, Finset.mem_image, Finset.mem_sigma, Finset.mem_filter,
                        Finset.mem_univ, true_and, N]
                      exact ⟨⟨u', r⟩, ⟨huv, trivial⟩, hEq⟩
                    exact (emb r').2 hmem
                  · simp only [col, Fin.lastCases_castSucc]
                    exact col'.2.2 huv r r'⟩⟩
        left_inv := fun ⟨col, _⟩ ↦ by
          apply Subtype.ext; funext ⟨i, r⟩
          refine Fin.lastCases (fun _ ↦ by simp; rfl) (fun _ _ ↦ by simp) i r
        right_inv := fun ⟨⟨col', hcol'⟩, emb⟩ ↦ by
          have hheq : ∀ {a b : Base} (hab : a = b)
              (e₁ : Fin (s (Fin.last n)) ↪ {c : Fin q // c ∉ forb a})
              (e₂ : Fin (s (Fin.last n)) ↪ {c : Fin q // c ∉ forb b}),
              (∀ r, (e₁ r).1 = (e₂ r).1) → HEq e₁ e₂ := by
            rintro a _ rfl e₁ e₂ h
            exact heq_of_eq (Function.Embedding.ext fun r ↦ Subtype.ext (h r))
          refine Sigma.ext (Subtype.ext (funext fun ⟨_, _⟩ ↦ by simp))
            (hheq (Subtype.ext (funext fun ⟨_, _⟩ ↦ by simp)) _ _ fun r ↦ by simp) }
    have hfib_card : ∀ col' : Base,
        Fintype.card (Fin (s (Fin.last n)) ↪ {c : Fin q // c ∉ forb col'}) =
          (q - ∑ i ∈ N, s' i).descFactorial (s (Fin.last n)) := fun col' ↦ by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype,
        show Finset.univ.filter (fun c : Fin q ↦ c ∉ forb col') =
            Finset.univ \ forb col' from by ext c; simp,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hforb_card col']
    have hsum_last :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i < Fin.last n ∧ G.Adj i (Fin.last n)),
            s i = ∑ i ∈ N, s' i := by
      have hfilt : Finset.univ.filter
            (fun i : Fin (n + 1) ↦ i < Fin.last n ∧ G.Adj i (Fin.last n)) =
          N.image Fin.castSucc := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, N]
        exact ⟨fun ⟨hlt, hadj⟩ ↦
            let ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hlt)
            ⟨j, hj ▸ hadj, hj⟩,
          fun ⟨j, hadj, hj⟩ ↦ ⟨hj ▸ Fin.castSucc_lt_last j, hj ▸ hadj⟩⟩
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)]
    have hsum_cast : ∀ j : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i < j.castSucc ∧ G.Adj i j.castSucc),
            s i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < j ∧ G'.Adj i j), s' i := fun j ↦ by
      have hfilt : Finset.univ.filter
            (fun i : Fin (n + 1) ↦ i < j.castSucc ∧ G.Adj i j.castSucc) =
          (Finset.univ.filter (fun i : Fin n ↦ i < j ∧ G'.Adj i j)).image Fin.castSucc := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, G',
          SimpleGraph.comap_adj]
        constructor
        · rintro ⟨hlt, hadj⟩
          obtain ⟨k, rfl⟩ :=
            Fin.exists_castSucc_eq.mpr (ne_of_lt (hlt.trans (Fin.castSucc_lt_last j)))
          exact ⟨k, ⟨Fin.castSucc_lt_castSucc_iff.mp hlt, hadj⟩, rfl⟩
        · rintro ⟨k, ⟨hlt, hadj⟩, rfl⟩
          exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hlt, hadj⟩
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)]
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
    rw [card_isBlowupGraphColoring_of_isBackwardPEO G' hG' s' q, Fin.prod_univ_castSucc, hsum_last]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [hsum_cast j]

/-- Chromatic count of the blowup of a chordal graph equipped with a backward PEO. -/
theorem blowup_chromaticCount_of_isBackwardPEO {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : IsBackwardPEO G) (m : Fin n → ℕ)
    (lam : ∀ i : Fin n, Nat.Partition (m i)) (q : ℕ) :
    (blowupHypergraph (hypergraphOfGraph G) m lam).chromaticCount q =
      ∏ j : Fin n,
        (q - ∑ i ∈ Finset.univ.filter (fun i ↦ i < j ∧ G.Adj i j),
          (lam i).parts.card).descFactorial (lam j).parts.card := by
  rw [Hypergraph.chromaticCount_eq_card_isProperColoring (blowupHypergraph_vertexSet _ _ _) q]
  have heq :
      {col : (Σ i : Fin n, Fin (lam i).parts.card) → Fin q //
        (blowupHypergraph (hypergraphOfGraph G) m lam).IsProperColoring col} ≃
      {col : (Σ i : Fin n, Fin (lam i).parts.card) → Fin q //
        IsBlowupGraphColoring G (fun i ↦ (lam i).parts.card) col} :=
    Equiv.subtypeEquivRight fun col ↦ isProperColoring_blowup_graph_iff G m lam col
  rw [Nat.card_congr heq]
  exact card_isBlowupGraphColoring_of_isBackwardPEO G hG (fun i ↦ (lam i).parts.card) q

private lemma multiset_card_le_sum {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    omega

private lemma partition_parts_card_le {k : ℕ} (p : Nat.Partition k) : p.parts.card ≤ k :=
  (multiset_card_le_sum fun _ ha ↦ p.parts_pos ha).trans_eq p.parts_sum

/-- Marked chromatic polynomial of a chordal graph equipped with a backward PEO. -/
theorem markedChromaticPoly_chordal_peo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : IsBackwardPEO G) (S : Finset (Fin n)) (m : Fin n → ℕ) :
    markedChromaticPoly S (hypergraphOfGraph G) m =
      ∑ lam ∈ markedPartitionSet S m,
        ∏ j ∈ supp m,
          (((lam j).parts.card.factorial : ℚ) /
            (∏ k ∈ Finset.Icc 1 (m j), ((lam j).parts.count k).factorial : ℚ)) •
          binomPoly (∑ i ∈ Finset.univ.filter (fun i ↦ i < j ∧ G.Adj i j),
            (lam i).parts.card : ℕ) (lam j).parts.card := by
  let s : Set ℚ := Set.range (fun t : ℕ ↦ ((weight m + t : ℕ) : ℚ))
  have hs_inf : s.Infinite := Set.infinite_range_of_injective fun a b h ↦ by
    have h' := Nat.cast_injective (R := ℚ) h; omega
  refine polynomial_rat_eq_of_infinite_eval_eq hs_inf ?_
  rintro x ⟨t, rfl⟩
  let q : ℕ := weight m + t
  have hH : (hypergraphOfGraph G).HasNonemptyEdges :=
    (isSimpleHypergraph_hypergraphOfGraph G).hasNonemptyEdges
  rw [← markedChromaticCount_eq_eval_markedChromaticPoly S hH m q,
    markedChromaticCount_eq_sum_blowup S hH m q, eval_finset_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [blowup_chromaticCount_of_isBackwardPEO G hG m lam q, partMultDenom_def,
    Polynomial.eval_prod]
  have hprod_supp :
      (∏ j : Fin n, (q - ∑ i ∈ Finset.univ.filter (fun i ↦ i < j ∧ G.Adj i j),
          (lam i).parts.card).descFactorial (lam j).parts.card) =
        ∏ j ∈ supp m, (q - ∑ i ∈ Finset.univ.filter (fun i ↦ i < j ∧ G.Adj i j),
          (lam i).parts.card).descFactorial (lam j).parts.card := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hmj : m j = 0 := by simpa [mem_supp_iff] using hj
    have hcard0 : (lam j).parts.card = 0 := Nat.le_zero.mp (hmj ▸ partition_parts_card_le (lam j))
    rw [hcard0, Nat.descFactorial_zero]
  rw [hprod_supp, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hb_le :
      (∑ i ∈ Finset.univ.filter (fun i ↦ i < j ∧ G.Adj i j), (lam i).parts.card) ≤ q := by
    calc
      ∑ i ∈ Finset.univ.filter (fun i ↦ i < j ∧ G.Adj i j), (lam i).parts.card
          ≤ ∑ i : Fin n, (lam i).parts.card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ ≤ ∑ i : Fin n, m i := Finset.sum_le_sum fun i _ ↦ partition_parts_card_le (lam i)
      _ = weight m := (weight_def m).symm
      _ ≤ q := Nat.le_add_right _ _
  rw [Polynomial.eval_smul, smul_eq_mul, eval_binomPoly_natCast_sub hb_le,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_prod]
  ring

/-- Unmarked chordal PEO formula (`arXiv:2507.20847v2`, Section 4, lines 1020–1028):
specialization of `markedChromaticPoly_chordal_peo` to `S = ∅`. -/
theorem markedChromaticPoly_chordal_peo_unmarked {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : IsBackwardPEO G) (m : Fin n → ℕ) :
    markedChromaticPoly ∅ (hypergraphOfGraph G) m =
      ∏ r ∈ supp m,
        binomPoly (∑ i ∈ Finset.univ.filter (fun i ↦ i < r ∧ G.Adj i r), m i : ℕ) (m r) := by
  rw [markedChromaticPoly_chordal_peo G hG ∅ m]
  let lam0 : ∀ i : Fin n, Nat.Partition (m i) := fun i ↦ allOnesPartition (m i)
  have hsing : markedPartitionSet (∅ : Finset (Fin n)) m = {lam0} := by
    ext lam; rw [mem_markedPartitionSet_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun i ↦ Nat.Partition.ext (h i (Finset.notMem_empty i)),
      fun h i _ ↦ by rw [h]; rfl⟩
  rw [hsing, Finset.sum_singleton]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hmr : 1 ≤ m r := Nat.pos_of_ne_zero (mem_supp_iff.mp hr)
  have hcard : ∀ i : Fin n, (lam0 i).parts.card = m i := fun i ↦ by
    change (Multiset.replicate (m i) 1).card = m i; simp
  have hdenom :
      (∏ k ∈ Finset.Icc 1 (m r), ((lam0 r).parts.count k).factorial : ℚ) =
        ((m r).factorial : ℚ) := by
    rw [Finset.prod_eq_single 1]
    · change (((Multiset.replicate (m r) 1).count 1).factorial : ℚ) = _; simp
    · intro k _ hk1
      change (((Multiset.replicate (m r) 1).count k).factorial : ℚ) = (1 : ℚ)
      rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ (hk1 h.symm).elim]; simp
    · intro h1; exact (h1 (Finset.mem_Icc.mpr ⟨le_rfl, hmr⟩)).elim
  simp_rw [hcard]
  rw [hdenom, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos (m r)).ne'), one_smul]

/-- Three-vertex path graph `0 - 1 - 2` on `Fin 3`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

lemma path3Graph_def :
    path3Graph =
      { Adj := fun i j ↦ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } := by rfl

@[simp, grind =] theorem path3Graph_adj (i j : Fin 3) :
    path3Graph.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by rfl

/-- Decidable adjacency relation for `path3Graph`. -/
scoped instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))

/-- `path3Graph` admits the canonical backward perfect elimination ordering `0 < 1 < 2`. -/
theorem isBackwardPEO_path3Graph : IsBackwardPEO path3Graph := by
  rw [isBackwardPEO_iff]
  intro i j k hik hjk hij h1 h2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [path3Graph_adj]

private def path3Lam1 : ∀ i : Fin 3, Nat.Partition (![2, 1, 1] i)
  | 0 => singletonTwoPartition | 1 => allOnesPartition 1 | 2 => allOnesPartition 1

private def path3Lam2 : ∀ i : Fin 3, Nat.Partition (![2, 1, 1] i)
  | 0 => allOnesPartition 2 | 1 => allOnesPartition 1 | 2 => allOnesPartition 1

private lemma markedPartitionSet_path3_eq :
    markedPartitionSet ({0} : Finset (Fin 3)) ![2, 1, 1] = {path3Lam1, path3Lam2} := by
  ext lam
  rw [mem_markedPartitionSet_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases partition_two_eq (lam 0) with h0 | h0
    · left; funext i; fin_cases i
      exacts [h0, Nat.Partition.ext (h 1 (by decide)), Nat.Partition.ext (h 2 (by decide))]
    · right; funext i; fin_cases i
      exacts [h0, Nat.Partition.ext (h 1 (by decide)), Nat.Partition.ext (h 2 (by decide))]
  · rintro (rfl | rfl) i hi <;> fin_cases i <;> first | exact (hi (by decide)).elim | rfl

/-- Unconditional non-degenerate witness for `IsBackwardPEO`, `markedChromaticPoly_chordal_peo`,
and `markedChromaticPoly_chordal_peo_unmarked` on `path3Graph` with `S = {0}` and
`m = ![2, 1, 1]`. -/
theorem nonvacuity_chordal_peo_path3Graph :
    IsBackwardPEO path3Graph ∧ path3Graph ≠ ⊥ ∧ path3Graph ≠ ⊤ ∧
      ({0} : Finset (Fin 3)).Nonempty ∧ (![2, 1, 1] : Fin 3 → ℕ) ≠ 0 ∧
      (markedChromaticPoly {0} (hypergraphOfGraph path3Graph) ![2, 1, 1]).eval 3 = 18 ∧
      (markedChromaticPoly ∅ (hypergraphOfGraph path3Graph) ![2, 1, 1]).eval 3 = 6 := by
  have hsupp : supp (![2, 1, 1] : Fin 3 → ℕ) = Finset.univ := by ext i; fin_cases i <;> simp
  have hf0 : Finset.univ.filter (fun i : Fin 3 ↦ i < 0 ∧ path3Graph.Adj i 0) = ∅ := by decide
  have hf1 : Finset.univ.filter (fun i : Fin 3 ↦ i < 1 ∧ path3Graph.Adj i 1) = {0} := by decide
  have hf2 : Finset.univ.filter (fun i : Fin 3 ↦ i < 2 ∧ path3Graph.Adj i 2) = {1} := by decide
  have hm : (![2, 1, 1] : Fin 3 → ℕ) 0 = 2 ∧ (![2, 1, 1] : Fin 3 → ℕ) 1 = 1 ∧
      (![2, 1, 1] : Fin 3 → ℕ) 2 = 1 := ⟨rfl, rfl, rfl⟩
  have hlam_ne : path3Lam1 ≠ path3Lam2 := fun h ↦
    absurd (congrArg (fun p ↦ p.parts.card) (congrFun h 0)) (by decide)
  refine ⟨isBackwardPEO_path3Graph, fun h ↦ ?_, fun h ↦ ?_, Finset.singleton_nonempty 0,
      fun h ↦ by simpa using congrFun h 0, ?_, ?_⟩
  · exact absurd (h ▸ (by decide : path3Graph.Adj 0 1)) (by decide)
  · exact absurd (h ▸ (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)) (by decide)
  · rw [markedChromaticPoly_chordal_peo path3Graph isBackwardPEO_path3Graph {0} ![2, 1, 1],
      markedPartitionSet_path3_eq, Finset.sum_pair hlam_ne, Polynomial.eval_add, hsupp,
      Polynomial.eval_prod, Polynomial.eval_prod, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [hf0, hf1, hf2, Finset.sum_empty, Finset.sum_singleton, Polynomial.eval_smul,
      smul_eq_mul, hm.1, hm.2.1, hm.2.2, path3Lam1, path3Lam2]
    have hc : singletonTwoPartition.parts.card = 1 ∧ (allOnesPartition 1).parts.card = 1 ∧
        (allOnesPartition 2).parts.card = 2 := by decide
    have hd : (∏ k ∈ Finset.Icc 1 2, (singletonTwoPartition.parts.count k).factorial : ℚ) = 1 ∧
        (∏ k ∈ Finset.Icc 1 1, ((allOnesPartition 1).parts.count k).factorial : ℚ) = 1 ∧
        (∏ k ∈ Finset.Icc 1 2, ((allOnesPartition 2).parts.count k).factorial : ℚ) = 2 := by
      norm_cast
    rw [hc.1, hc.2.1, hc.2.2, hd.1, hd.2.1, hd.2.2]
    norm_num [binomPoly_def, descPochhammer_succ_right, descPochhammer_zero]
  · rw [markedChromaticPoly_chordal_peo_unmarked path3Graph isBackwardPEO_path3Graph ![2, 1, 1],
      hsupp, Polynomial.eval_prod, Fin.prod_univ_three]
    simp only [hf0, hf1, hf2, Finset.sum_empty, Finset.sum_singleton, hm.1, hm.2.1, hm.2.2]
    norm_num [binomPoly_def, descPochhammer_succ_right, descPochhammer_zero]

end ChordalPEO

end Papers.arxiv_2507_20847
