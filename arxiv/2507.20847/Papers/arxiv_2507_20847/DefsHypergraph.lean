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

public import PaperLib.Combinatorics.Hypergraph.BrokenCycle
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2507_20847.DefsSeries

import Mathlib.Algebra.BigOperators.Fin

/-!
# Hypergraphs, Marked Multi-Colorings, Blowups, and Independence Systems (`arXiv:2507.20847v2`)

Foundational definitions and `@[simp]`/`_def` APIs for Sections 3–5bis and 7 of
`arXiv:2507.20847v2`:

1. **Simple hypergraphs, independent sets, and marked-independent series (§3)**:
   `IsSimpleHypergraph`, `IsIndepSet`, `indepFinset`, `indepPoly`, `IsMarkedIndep`, and
   `markedIndepSeries`.
2. **Marked multi-colorings and marked chromatic polynomials (§4)**:
   `IsMarkedColoring`, `markedChromaticCount`, `markedIndepPartitions`, and `markedChromaticPoly`.
3. **Partition tuples and blowup hypergraphs (§5)**:
   `hypergraphOfGraph`, `markedPartitionSet`, `partMultDenom`, and `blowupHypergraph`.
4. **Independence systems, simplicial complexes, and even hypergraphs (§5bis, §7)**:
   `IsIndepSystem`, `indepSystemOfComplex`, `complexOfIndepSystem`, `complexHypergraph`, and
   `IsEvenHypergraph`.

## Source correspondence

- `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`): Section 3
  (lines 407–480), Section 4 (lines 869–912), Section 5 (lines 1049–1060), Section 5bis
  (lines 1274–1287), Section 7 (lines 1721–1859).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20847

open scoped Hypergraph Finset Polynomial
open MvPowerSeries

/-! ### 1. Hypergraphs, Independent Sets, and Marked-Independent Multisets -/

section HypergraphsAndMarkedIndep

/-- A hypergraph `H` on `Fin n` is simple if `V(H) = Set.univ`, every edge has cardinality
`≥ 2`, and no edge is properly contained in another (`e ⊆ f → e = f`). -/
def IsSimpleHypergraph {n : ℕ} (H : Hypergraph (Fin n)) : Prop :=
  V(H) = Set.univ ∧ (∀ e ∈ E(H), 2 ≤ e.ncard) ∧ ∀ e ∈ E(H), ∀ f ∈ E(H), e ⊆ f → e = f

lemma isSimpleHypergraph_def {n : ℕ} (H : Hypergraph (Fin n)) :
    IsSimpleHypergraph H ↔
      V(H) = Set.univ ∧ (∀ e ∈ E(H), 2 ≤ e.ncard) ∧
        ∀ e ∈ E(H), ∀ f ∈ E(H), e ⊆ f → e = f := by rfl

@[simp, grind =] theorem isSimpleHypergraph_iff {n : ℕ} {H : Hypergraph (Fin n)} :
    IsSimpleHypergraph H ↔
      V(H) = Set.univ ∧ (∀ e ∈ E(H), 2 ≤ e.ncard) ∧
        ∀ e ∈ E(H), ∀ f ∈ E(H), e ⊆ f → e = f := by rfl

theorem IsSimpleHypergraph.hasNonemptyEdges {n : ℕ} {H : Hypergraph (Fin n)}
    (hH : IsSimpleHypergraph H) : H.HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def]
  intro e he
  have h2 := hH.2.1 e he
  exact Set.nonempty_of_ncard_ne_zero (by omega)

/-- Independent subset `I : Finset (Fin n)` of a hypergraph `H`: no edge `e ∈ E(H)` lies in `I`. -/
def IsIndepSet {n : ℕ} (H : Hypergraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ e ∈ E(H), ¬ e ⊆ (I : Set (Fin n))

lemma isIndepSet_def {n : ℕ} (H : Hypergraph (Fin n)) (I : Finset (Fin n)) :
    IsIndepSet H I ↔ ∀ e ∈ E(H), ¬ e ⊆ (I : Set (Fin n)) := by rfl

@[simp, grind =] theorem isIndepSet_iff {n : ℕ} {H : Hypergraph (Fin n)} {I : Finset (Fin n)} :
    IsIndepSet H I ↔ ∀ e ∈ E(H), ¬ e ⊆ (I : Set (Fin n)) := by rfl

theorem isIndepSet_empty {n : ℕ} {H : Hypergraph (Fin n)} (hH : H.HasNonemptyEdges) :
    IsIndepSet H ∅ := by
  intro e he hsub
  obtain ⟨v, hv⟩ := (Hypergraph.hasNonemptyEdges_def H).mp hH e he
  simpa using hsub hv

theorem IsIndepSet.subset {n : ℕ} {H : Hypergraph (Fin n)} {I J : Finset (Fin n)}
    (hJ : IsIndepSet H J) (hIJ : I ⊆ J) : IsIndepSet H I := fun e he hsub ↦
  hJ e he (hsub.trans (Finset.coe_subset.mpr hIJ))

theorem IsIndepSet.singleton_of_isSimple {n : ℕ} {H : Hypergraph (Fin n)}
    (hH : IsSimpleHypergraph H) (v : Fin n) : IsIndepSet H {v} := by
  intro e he hsub
  have hcard := Set.ncard_le_ncard hsub
  have h2 := hH.2.1 e he
  simp only [Finset.coe_singleton, Set.ncard_singleton] at hcard
  omega

/-- Finite set `I(H)` of all independent subsets of `Fin n`. -/
noncomputable def indepFinset {n : ℕ} (H : Hypergraph (Fin n)) : Finset (Finset (Fin n)) := by
  classical exact Finset.univ.filter fun I ↦ IsIndepSet H I

lemma indepFinset_def {n : ℕ} (H : Hypergraph (Fin n)) [DecidablePred (IsIndepSet H)] :
    indepFinset H = Finset.univ.filter fun I ↦ IsIndepSet H I := by
  classical ext I; simp [indepFinset]

@[simp, grind =] theorem mem_indepFinset_iff {n : ℕ} {H : Hypergraph (Fin n)}
    {I : Finset (Fin n)} : I ∈ indepFinset H ↔ IsIndepSet H I := by
  classical simp [indepFinset]

/-- Multivariate independence polynomial `I(H, x) = ∑ I ∈ I(H), ∏ v ∈ I, x_v`. -/
noncomputable def indepPoly {n : ℕ} (H : Hypergraph (Fin n)) : MvPolynomial (Fin n) ℚ :=
  ∑ I ∈ indepFinset H, ∏ v ∈ I, MvPolynomial.X v

lemma indepPoly_def {n : ℕ} (H : Hypergraph (Fin n)) :
    indepPoly H = ∑ I ∈ indepFinset H, ∏ v ∈ I, MvPolynomial.X v := by rfl

/-- `U : Multiset (Fin n)` is `S`-marked independent in `H` if its underlying set is independent
and non-special vertices `v ∉ S` occur with multiplicity at most `1`. -/
def IsMarkedIndep {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (U : Multiset (Fin n)) : Prop :=
  IsIndepSet H U.toFinset ∧ ∀ v : Fin n, v ∉ S → U.count v ≤ 1

lemma isMarkedIndep_def {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (U : Multiset (Fin n)) :
    IsMarkedIndep S H U ↔
      IsIndepSet H U.toFinset ∧ ∀ v : Fin n, v ∉ S → U.count v ≤ 1 := by rfl

@[simp, grind =] theorem isMarkedIndep_iff {n : ℕ} {S : Finset (Fin n)} {H : Hypergraph (Fin n)}
    {U : Multiset (Fin n)} :
    IsMarkedIndep S H U ↔
      IsIndepSet H U.toFinset ∧ ∀ v : Fin n, v ∉ S → U.count v ≤ 1 := by rfl

theorem isMarkedIndep_zero {n : ℕ} (S : Finset (Fin n)) {H : Hypergraph (Fin n)}
    (hH : H.HasNonemptyEdges) : IsMarkedIndep S H 0 :=
  ⟨by simpa using isIndepSet_empty hH, fun _ _ ↦ by simp⟩

theorem isMarkedIndep_empty_spec_iff {n : ℕ} {H : Hypergraph (Fin n)} {U : Multiset (Fin n)} :
    IsMarkedIndep ∅ H U ↔ IsIndepSet H U.toFinset ∧ U.Nodup := by
  simp [Multiset.nodup_iff_count_le_one]

/-- Marked multivariate independence series `I^{mark}(H, x) = ∑_{U ∈ I^{mark}(H)} x(U)`. -/
noncomputable def markedIndepSeries {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n)) :
    MvPowerSeries (Fin n) ℚ :=
  fun d ↦ by
    classical
    exact ∑ᶠ U : {U : Multiset (Fin n) // IsMarkedIndep S H U},
      MvPowerSeries.coeff d (MvPowerSeries.monomial (monomDeg (tupleOfMultiset U.1)) (1 : ℚ))

lemma markedIndepSeries_def {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n)) :
    markedIndepSeries S H = fun d ↦
      ∑ᶠ U : {U : Multiset (Fin n) // IsMarkedIndep S H U},
        MvPowerSeries.coeff d
          (MvPowerSeries.monomial (monomDeg (tupleOfMultiset U.1)) (1 : ℚ)) := by
  rfl

@[simp] theorem coeff_markedIndepSeries {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (d : Fin n →₀ ℕ) [Decidable (IsMarkedIndep S H (multisetOfTuple fun i ↦ d i))] :
    MvPowerSeries.coeff d (markedIndepSeries S H) =
      if IsMarkedIndep S H (multisetOfTuple fun i ↦ d i) then 1 else 0 := by
  let U₀ : Multiset (Fin n) := multisetOfTuple fun i ↦ d i
  change (∑ᶠ U : {U : Multiset (Fin n) // IsMarkedIndep S H U},
    MvPowerSeries.coeff d
      (MvPowerSeries.monomial (monomDeg (tupleOfMultiset U.1)) (1 : ℚ))) = _
  by_cases hU : IsMarkedIndep S H U₀
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hU).elim), finsum_eq_single _ ⟨U₀, hU⟩]
    · simp [U₀]
    · rintro ⟨U, hU'⟩ hne
      have hne_deg : d ≠ monomDeg (tupleOfMultiset U) := fun h ↦ by
        apply hne
        apply Subtype.ext
        dsimp only
        ext i
        have hi := DFunLike.congr_fun h i
        simpa [U₀] using hi.symm
      classical simp [MvPowerSeries.coeff_monomial, hne_deg]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hU h).elim)]
    refine finsum_eq_zero_of_forall_eq_zero fun ⟨U, hU'⟩ ↦ ?_
    have hne_deg : d ≠ monomDeg (tupleOfMultiset U) := fun h ↦ by
      apply hU
      have hEq : U₀ = U := by
        ext i
        have hi := DFunLike.congr_fun h i
        simpa [U₀] using hi
      exact hEq ▸ hU'
    classical simp [MvPowerSeries.coeff_monomial, hne_deg]

theorem markedIndepSeries_eq_subsetSeries {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n)) :
    markedIndepSeries S H = subsetSeries S (indepFinset H) := by
  classical
  ext d
  rw [coeff_markedIndepSeries, coeff_subsetSeries]
  refine if_congr ?_ rfl rfl
  rw [isMarkedIndep_iff]
  simp

theorem constantCoeff_markedIndepSeries {n : ℕ} (S : Finset (Fin n)) {H : Hypergraph (Fin n)}
    (hH : H.HasNonemptyEdges) : MvPowerSeries.constantCoeff (markedIndepSeries S H) = 1 := by
  rw [markedIndepSeries_eq_subsetSeries]
  exact constantCoeff_subsetSeries S (mem_indepFinset_iff.mpr (isIndepSet_empty hH))

theorem markedIndepSeries_empty_eq_indepPoly {n : ℕ} (H : Hypergraph (Fin n)) :
    markedIndepSeries ∅ H = (indepPoly H : MvPowerSeries (Fin n) ℚ) := by
  rw [markedIndepSeries_eq_subsetSeries, subsetSeries_def, indepPoly_def]
  change _ = MvPolynomial.coeToMvPowerSeries.ringHom
    (∑ I ∈ indepFinset H, ∏ v ∈ I, MvPolynomial.X v)
  simp only [map_sum, map_prod, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp [subsetTerm_def]

end HypergraphsAndMarkedIndep

/-! ### 2. Marked Multi-Colorings and Marked Chromatic Polynomials -/

section MarkedColorings

/-- `S`-marked `q`-multi-coloring of `H` associated to `m`:
(i) `f v` has no duplicates when `v ∉ S`;
(ii) `(f v).card = m v` for all `v`;
(iii) no color appears in `f v` for all `v ∈ e`, for every edge `e ∈ E(H)`. -/
def IsMarkedColoring {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (m : Fin n → ℕ) (q : ℕ) (f : Fin n → Multiset (Fin q)) : Prop :=
  (∀ v ∉ S, (f v).Nodup) ∧ (∀ v, (f v).card = m v) ∧
    ∀ e ∈ E(H), ¬ ∃ c : Fin q, ∀ v ∈ e, c ∈ f v

lemma isMarkedColoring_def {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (m : Fin n → ℕ) (q : ℕ) (f : Fin n → Multiset (Fin q)) :
    IsMarkedColoring S H m q f ↔
      (∀ v ∉ S, (f v).Nodup) ∧ (∀ v, (f v).card = m v) ∧
        ∀ e ∈ E(H), ¬ ∃ c : Fin q, ∀ v ∈ e, c ∈ f v := by rfl

@[simp, grind =] theorem isMarkedColoring_iff {n : ℕ} {S : Finset (Fin n)}
    {H : Hypergraph (Fin n)} {m : Fin n → ℕ} {q : ℕ} {f : Fin n → Multiset (Fin q)} :
    IsMarkedColoring S H m q f ↔
      (∀ v ∉ S, (f v).Nodup) ∧ (∀ v, (f v).card = m v) ∧
        ∀ e ∈ E(H), ¬ ∃ c : Fin q, ∀ v ∈ e, c ∈ f v := by rfl

theorem finite_isMarkedColoring {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (m : Fin n → ℕ) (q : ℕ) :
    Finite {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f} := by
  refine Finite.of_injective
    (fun f : {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f} ↦
      fun v : Fin n ↦ fun c : Fin q ↦
        (⟨(f.1 v).count c, Nat.lt_succ_of_le
          (by rw [← f.2.2.1 v]; exact Multiset.count_le_card c (f.1 v))⟩ : Fin (m v + 1))) ?_
  intro f₁ f₂ h
  ext v c
  have hvc := congrArg Fin.val (congrFun (congrFun h v) c)
  exact hvc

/-- Number of `S`-marked `q`-multi-colorings of `H` associated to `m`. -/
noncomputable def markedChromaticCount {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (m : Fin n → ℕ) (q : ℕ) : ℕ :=
  Nat.card {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f}

lemma markedChromaticCount_def {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (m : Fin n → ℕ) (q : ℕ) :
    markedChromaticCount S H m q =
      Nat.card {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f} := by rfl

/-- Ordered `k`-tuples `P_k^{mult}(H, m)` of nonempty `S`-marked independent multisets
summing to `multisetOfTuple m`. -/
noncomputable def markedIndepPartitions {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (m : Fin n → ℕ) (k : ℕ) : Finset (Fin k → Multiset (Fin n)) :=
  orderedMultisetPartitions S (indepFinset H) m k

lemma markedIndepPartitions_def {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (m : Fin n → ℕ) (k : ℕ) :
    markedIndepPartitions S H m k = orderedMultisetPartitions S (indepFinset H) m k := by rfl

@[simp, grind =] theorem mem_markedIndepPartitions_iff {n : ℕ} {S : Finset (Fin n)}
    {H : Hypergraph (Fin n)} {m : Fin n → ℕ} {k : ℕ} {P : Fin k → Multiset (Fin n)} :
    P ∈ markedIndepPartitions S H m k ↔
      (∀ r : Fin k, P r ≠ 0 ∧ IsMarkedIndep S H (P r)) ∧
        (∑ r : Fin k, P r = multisetOfTuple m) := by
  rw [markedIndepPartitions_def, mem_orderedMultisetPartitions_iff]
  simp only [mem_indepFinset_iff, isMarkedIndep_iff]
  constructor
  · rintro ⟨h0, hind, hnodup, hsum⟩
    exact ⟨fun r ↦ ⟨h0 r, hind r, hnodup r⟩, hsum⟩
  · rintro ⟨h, hsum⟩
    exact ⟨fun r ↦ (h r).1, fun r ↦ (h r).2.1, fun r ↦ (h r).2.2, hsum⟩

theorem markedIndepPartitions_zero_of_ne_zero {n : ℕ} (S : Finset (Fin n))
    (H : Hypergraph (Fin n)) {m : Fin n → ℕ} (hm : (supp m).Nonempty) :
    markedIndepPartitions S H m 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  have hsum := (mem_markedIndepPartitions_iff.mp hP).2
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  obtain ⟨i, hi⟩ := hm
  have hcnt := congrArg (Multiset.count i) hsum
  simp only [Multiset.count_zero, count_multisetOfTuple] at hcnt
  exact (mem_supp_iff.mp hi) hcnt.symm

/-- Marked chromatic polynomial `{}_{m}Π^{mark}_H(q)` in `ℚ[X]`. -/
noncomputable def markedChromaticPoly {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (m : Fin n → ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (weight m + 1),
    ((markedIndepPartitions S H m k).card : ℚ) • binomPoly 0 k

lemma markedChromaticPoly_def {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (m : Fin n → ℕ) :
    markedChromaticPoly S H m =
      ∑ k ∈ Finset.range (weight m + 1),
        ((markedIndepPartitions S H m k).card : ℚ) • binomPoly 0 k := by rfl

theorem markedChromaticPoly_eq_sum_Icc {n : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    {m : Fin n → ℕ} (hm : (supp m).Nonempty) :
    markedChromaticPoly S H m =
      ∑ k ∈ Finset.Icc 1 (weight m),
        ((markedIndepPartitions S H m k).card : ℚ) • binomPoly 0 k := by
  rw [markedChromaticPoly_def]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  · simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [markedIndepPartitions_zero_of_ne_zero S H hm]

end MarkedColorings

/-! ### 3. Partition Tuples and Blowup Hypergraphs -/

section BlowupHypergraphs

/-- Canonical `Hypergraph (Fin n)` associated to a `SimpleGraph (Fin n)` via `TauCeti`. -/
def hypergraphOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Hypergraph (Fin n) :=
  G.toUniformHypergraph.toHypergraph

lemma hypergraphOfGraph_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    hypergraphOfGraph G = G.toUniformHypergraph.toHypergraph := by rfl

@[simp] theorem hypergraphOfGraph_vertexSet {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    V(hypergraphOfGraph G) = Set.univ := by
  rw [hypergraphOfGraph_def, TauCeti.UniformHypergraph.toHypergraph_vertexSet]

@[simp] theorem mem_edgeSet_hypergraphOfGraph_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {e : Set (Fin n)} :
    e ∈ E(hypergraphOfGraph G) ↔ ∃ u v : Fin n, G.Adj u v ∧ e = {u, v} := by
  rw [hypergraphOfGraph_def, TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
      Finset.card_eq_two] at hf
    rcases hf with ⟨hset, u, v, huv, rfl⟩
    have hadj : G.Adj u v := hset (by simp) (by simp) huv
    exact ⟨u, v, hadj, by simp⟩
  · rintro ⟨u, v, hadj, rfl⟩
    refine ⟨{u, v}, ?_, by simp⟩
    rwa [SimpleGraph.insert_mem_toUniformHypergraph_edges]

theorem isSimpleHypergraph_hypergraphOfGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsSimpleHypergraph (hypergraphOfGraph G) := by
  refine ⟨hypergraphOfGraph_vertexSet G, fun e he ↦ ?_, fun e he f hf hsub ↦ ?_⟩
  · rw [hypergraphOfGraph_def] at he
    exact (TauCeti.UniformHypergraph.isUniform_toHypergraph G.toUniformHypergraph).ncard_eq he
      ▸ le_rfl
  · have hu := TauCeti.UniformHypergraph.isUniform_toHypergraph G.toUniformHypergraph
    have hff := hu.finite_of_mem hf
    have hce := hu.ncard_eq he
    have hcf := hu.ncard_eq hf
    exact Set.eq_of_subset_of_ncard_le hsub (by omega) hff

/-- Set `S(m)` of partition tuples `lam : ∀ i, Nat.Partition (m i)` where non-special nodes
`i ∉ S` carry the all-ones partition `(1^{m i})`. -/
noncomputable def markedPartitionSet {n : ℕ} (S : Finset (Fin n)) (m : Fin n → ℕ) :
    Finset (∀ i : Fin n, Nat.Partition (m i)) := by
  classical
  exact Finset.univ.filter fun lam ↦ ∀ i : Fin n, i ∉ S → (lam i).parts = Multiset.replicate (m i) 1

lemma markedPartitionSet_def {n : ℕ} (S : Finset (Fin n)) (m : Fin n → ℕ)
    [DecidablePred fun lam : ∀ i : Fin n, Nat.Partition (m i) ↦
      ∀ i : Fin n, i ∉ S → (lam i).parts = Multiset.replicate (m i) 1] :
    markedPartitionSet S m = Finset.univ.filter fun lam ↦
      ∀ i : Fin n, i ∉ S → (lam i).parts = Multiset.replicate (m i) 1 := by
  classical ext lam; simp [markedPartitionSet]

@[simp, grind =] theorem mem_markedPartitionSet_iff {n : ℕ} {S : Finset (Fin n)} {m : Fin n → ℕ}
    {lam : ∀ i : Fin n, Nat.Partition (m i)} :
    lam ∈ markedPartitionSet S m ↔
      ∀ i : Fin n, i ∉ S → (lam i).parts = Multiset.replicate (m i) 1 := by
  classical simp [markedPartitionSet]

/-- Denominator `∏ i ∈ supp m, ∏ k ∈ Icc 1 (m i), (d^{lam_i}_k)!` for partition multiplicities. -/
def partMultDenom {n : ℕ} {m : Fin n → ℕ} (lam : ∀ i : Fin n, Nat.Partition (m i)) : ℕ :=
  ∏ i ∈ supp m, ∏ k ∈ Finset.Icc 1 (m i), Nat.factorial ((lam i).parts.count k)

lemma partMultDenom_def {n : ℕ} {m : Fin n → ℕ} (lam : ∀ i : Fin n, Nat.Partition (m i)) :
    partMultDenom lam =
      ∏ i ∈ supp m, ∏ k ∈ Finset.Icc 1 (m i), Nat.factorial ((lam i).parts.count k) := by
  rfl

theorem partMultDenom_pos {n : ℕ} {m : Fin n → ℕ} (lam : ∀ i : Fin n, Nat.Partition (m i)) :
    0 < partMultDenom lam := by
  rw [partMultDenom_def]
  exact Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Blowup hypergraph `H(s(lam), m)` on `Σ i : Fin n, Fin (lam i).parts.card`:
clique edges `{⟨i, r⟩, ⟨i, s⟩}` (`r ≠ s`) inside each vertex fiber, plus all transversal lifts
`{⟨i, φ i⟩ | i ∈ e}` of hyperedges `e ∈ E(H)`. -/
def blowupHypergraph {n : ℕ} (H : Hypergraph (Fin n)) (m : Fin n → ℕ)
    (lam : ∀ i : Fin n, Nat.Partition (m i)) :
    Hypergraph (Σ i : Fin n, Fin (lam i).parts.card) where
  vertexSet := Set.univ
  edgeSet :=
    {f | ∃ (i : Fin n) (r s : Fin (lam i).parts.card), r ≠ s ∧ f = {(⟨i, r⟩ : _), ⟨i, s⟩}} ∪
      {f | ∃ e ∈ E(H), ∃ (φ : (i : Fin n) → i ∈ e → Fin (lam i).parts.card),
        f = {p | ∃ h : p.1 ∈ e, p.2 = φ p.1 h}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma blowupHypergraph_def {n : ℕ} (H : Hypergraph (Fin n)) (m : Fin n → ℕ)
    (lam : ∀ i : Fin n, Nat.Partition (m i)) :
    blowupHypergraph H m lam =
      { vertexSet := Set.univ
        edgeSet :=
          {f | ∃ (i : Fin n) (r s : Fin (lam i).parts.card),
            r ≠ s ∧ f = {(⟨i, r⟩ : _), ⟨i, s⟩}} ∪
            {f | ∃ e ∈ E(H), ∃ (φ : (i : Fin n) → i ∈ e → Fin (lam i).parts.card),
              f = {p | ∃ h : p.1 ∈ e, p.2 = φ p.1 h}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp] theorem blowupHypergraph_vertexSet {n : ℕ} (H : Hypergraph (Fin n)) (m : Fin n → ℕ)
    (lam : ∀ i : Fin n, Nat.Partition (m i)) :
    V(blowupHypergraph H m lam) = Set.univ := by rfl

@[simp] theorem mem_edgeSet_blowupHypergraph_iff {n : ℕ} {H : Hypergraph (Fin n)}
    {m : Fin n → ℕ} {lam : ∀ i : Fin n, Nat.Partition (m i)}
    {f : Set (Σ i : Fin n, Fin (lam i).parts.card)} :
    f ∈ E(blowupHypergraph H m lam) ↔
      (∃ (i : Fin n) (r s : Fin (lam i).parts.card), r ≠ s ∧ f = {(⟨i, r⟩ : _), ⟨i, s⟩}) ∨
        ∃ e ∈ E(H), ∃ (φ : (i : Fin n) → i ∈ e → Fin (lam i).parts.card),
          f = {p | ∃ h : p.1 ∈ e, p.2 = φ p.1 h} := by
  rfl

theorem blowupHypergraph_hasNonemptyEdges {n : ℕ} {H : Hypergraph (Fin n)}
    (hH : H.HasNonemptyEdges) (m : Fin n → ℕ) (lam : ∀ i : Fin n, Nat.Partition (m i)) :
    (blowupHypergraph H m lam).HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def]
  rintro f (⟨i, r, s, _, rfl⟩ | ⟨e, he, φ, rfl⟩)
  · exact ⟨⟨i, r⟩, by simp⟩
  · obtain ⟨i, hi⟩ := (Hypergraph.hasNonemptyEdges_def H).mp hH e he
    exact ⟨⟨i, φ i hi⟩, hi, rfl⟩

end BlowupHypergraphs

/-! ### 4. Independence Systems, Simplicial Complexes, and Even Hypergraphs -/

section IndepSystemsAndEven

/-- An independence system on `Fin n` is a collection `𝒜` containing `∅` and downward closed. -/
def IsIndepSystem {n : ℕ} (𝒜 : Finset (Finset (Fin n))) : Prop :=
  ∅ ∈ 𝒜 ∧ ∀ B ∈ 𝒜, ∀ C : Finset (Fin n), C ⊆ B → C ∈ 𝒜

lemma isIndepSystem_def {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    IsIndepSystem 𝒜 ↔ ∅ ∈ 𝒜 ∧ ∀ B ∈ 𝒜, ∀ C : Finset (Fin n), C ⊆ B → C ∈ 𝒜 := by rfl

@[simp, grind =] theorem isIndepSystem_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))} :
    IsIndepSystem 𝒜 ↔ ∅ ∈ 𝒜 ∧ ∀ B ∈ 𝒜, ∀ C : Finset (Fin n), C ⊆ B → C ∈ 𝒜 := by rfl

/-- Extract the downward-closed `Finset (Finset (Fin n))` (including `∅`) from a
`PreAbstractSimplicialComplex (Fin n)`. -/
noncomputable def indepSystemOfComplex {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical exact insert ∅ (Set.toFinite K.faces).toFinset

lemma indepSystemOfComplex_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    [DecidableEq (Finset (Fin n))] :
    indepSystemOfComplex K = insert ∅ (Set.toFinite K.faces).toFinset := by
  classical ext A; simp [indepSystemOfComplex]

@[simp] theorem mem_indepSystemOfComplex_iff {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)} :
    A ∈ indepSystemOfComplex K ↔ A = ∅ ∨ A ∈ K := by
  classical
  simp only [indepSystemOfComplex, Finset.mem_insert, Set.Finite.mem_toFinset]
  rfl

theorem isIndepSystem_indepSystemOfComplex {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n)) :
    IsIndepSystem (indepSystemOfComplex K) := by
  refine ⟨mem_indepSystemOfComplex_iff.mpr (Or.inl rfl), fun B hB C hCB ↦ ?_⟩
  rcases mem_indepSystemOfComplex_iff.mp hB with rfl | hBK
  · exact mem_indepSystemOfComplex_iff.mpr (Or.inl (Finset.subset_empty.mp hCB))
  · by_cases hC : C.Nonempty
    · exact mem_indepSystemOfComplex_iff.mpr (Or.inr ((K.isRelLowerSet_faces hBK).2 hCB hC))
    · rw [Finset.not_nonempty_iff_eq_empty] at hC
      exact mem_indepSystemOfComplex_iff.mpr (Or.inl hC)

/-- Build a `PreAbstractSimplicialComplex (Fin n)` from an independence system `𝒜`. -/
def complexOfIndepSystem {n : ℕ} (𝒜 : Finset (Finset (Fin n))) (h𝒜 : IsIndepSystem 𝒜) :
    PreAbstractSimplicialComplex (Fin n) where
  faces := {A : Finset (Fin n) | A ∈ 𝒜 ∧ A.Nonempty}
  isRelLowerSet_faces {A} hA :=
    ⟨hA.2, fun C hCA hC ↦ ⟨h𝒜.2 A hA.1 C hCA, hC⟩⟩

@[simp] theorem mem_complexOfIndepSystem_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    {h𝒜 : IsIndepSystem 𝒜} {A : Finset (Fin n)} :
    A ∈ complexOfIndepSystem 𝒜 h𝒜 ↔ A ∈ 𝒜 ∧ A.Nonempty := by
  rfl

/-- Associated hypergraph `𝒢_𝒜` whose edges are minimal non-elements of `𝒜`. -/
def complexHypergraph {n : ℕ} (𝒜 : Finset (Finset (Fin n))) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ A : Finset (Fin n), A ∉ 𝒜 ∧ (∀ B : Finset (Fin n), B ⊂ A → B ∈ 𝒜) ∧
    (A : Set (Fin n)) = e}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma complexHypergraph_def {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    complexHypergraph 𝒜 =
      { vertexSet := Set.univ
        edgeSet := {e | ∃ A : Finset (Fin n), A ∉ 𝒜 ∧ (∀ B : Finset (Fin n), B ⊂ A → B ∈ 𝒜) ∧
          (A : Set (Fin n)) = e}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp] theorem complexHypergraph_vertexSet {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    V(complexHypergraph 𝒜) = Set.univ := by rfl

@[simp] theorem mem_edgeSet_complexHypergraph_iff {n : ℕ} {𝒜 : Finset (Finset (Fin n))}
    {e : Set (Fin n)} :
    e ∈ E(complexHypergraph 𝒜) ↔
      ∃ A : Finset (Fin n), A ∉ 𝒜 ∧ (∀ B : Finset (Fin n), B ⊂ A → B ∈ 𝒜) ∧
        (A : Set (Fin n)) = e := by
  rfl

/-- A hypergraph is even if every edge has even cardinality. -/
def IsEvenHypergraph {n : ℕ} (H : Hypergraph (Fin n)) : Prop :=
  ∀ e ∈ E(H), Even e.ncard

lemma isEvenHypergraph_def {n : ℕ} (H : Hypergraph (Fin n)) :
    IsEvenHypergraph H ↔ ∀ e ∈ E(H), Even e.ncard := by rfl

@[simp, grind =] theorem isEvenHypergraph_iff {n : ℕ} {H : Hypergraph (Fin n)} :
    IsEvenHypergraph H ↔ ∀ e ∈ E(H), Even e.ncard := by rfl

end IndepSystemsAndEven

end Papers.arxiv_2507_20847
