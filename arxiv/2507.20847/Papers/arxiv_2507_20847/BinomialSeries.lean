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

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2507_20847.DefsHypergraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort

/-!
# Binomial Series Expansions and Marked Chromatic Polynomials (`arXiv:2507.20847v2`)

Formalization of Sections 1–4 of `arXiv:2507.20847v2` on standard Lean axioms:

1. **Subset power series binomial expansion (§2, Proposition `keyprop`)**:
   `coeff_subsetSeries_sub_one_pow`, `coeff_subsetSeriesPow_eq_sum`, `subsetSeriesCoeffPoly`, and
   `subsetSeriesPow_coeff_is_poly`.
2. **Polynomial identity from infinitely many evaluations (§2, Observation)**:
   `polynomial_domain_eq_of_infinite_eval_eq`, `polynomial_eq_of_infinite_eval_eq`,
   `polynomial_eval_eq_of_infinite_eval_eq`, and `polynomial_rat_eq_of_infinite_eval_eq`.
3. **Hypergraph example (`fig:hypergraph1`, §3)**:
   `fig1Hypergraph`, `fig1Special`, `isSimpleHypergraph_fig1Hypergraph`, and
   `markedIndepSeries_fig1Hypergraph`.
4. **Marked multi-coloring count (`props6`, §4)**:
   `markedChromaticCount_eq_sum_card_markedIndepPartitions`,
   `markedChromaticCount_eq_sum_Icc_card_markedIndepPartitions`, and
   `markedChromaticCount_eq_eval_markedChromaticPoly`.
5. **Exponential/binomial identity for marked chromatic polynomials (Theorem 1, `expmarkedindp`)**:
   `coeff_markedIndepSeries_pow_eq_eval_markedChromaticPoly` and
   `coeff_evalNegX_markedIndepSeries_pow`.
6. **Single-edge hypergraph example (`impexample`, §4)**:
   `singleEdgeHypergraph`, `indepPoly_singleEdgeHypergraph`,
   `markedChromaticPoly_singleEdgeHypergraph`, `eval_markedChromaticPoly_singleEdgeHypergraph`, and
   `eval_neg_one_markedChromaticPoly_singleEdgeHypergraph_two`.

## Source correspondence

- `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`): Theorem 1
  (lines 268–273), Section 2 (lines 349–396), Section 3 (lines 433–457, 482–494), Section 4
  (lines 913–991).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20847

open scoped Finset Polynomial Hypergraph
open MvPowerSeries

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-! ### 1. Binomial Expansion of Subset Power Series (§2, Proposition `keyprop`) -/

section KeyProp

private lemma coeff_subsetSeries_sub_one {n : ℕ} (S : Finset (Fin n))
    {𝒜 : Finset (Finset (Fin n))} (h0 : ∅ ∈ 𝒜) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (subsetSeries S 𝒜 - 1) =
      if d ≠ 0 ∧ (supp fun i ↦ d i) ∈ 𝒜 ∧ ∀ i : Fin n, i ∉ S → d i ≤ 1 then 1 else 0 := by
  classical
  rw [map_sub, coeff_subsetSeries, MvPowerSeries.coeff_one]
  by_cases hd : d = 0
  · subst hd; simp [h0]
  · simp [hd]

/-- Coefficient of `x^m` in `(I_S(𝒜, x) - 1)^k` equals `|P_k^S(𝒜, m)|` when `∅ ∈ 𝒜`. -/
theorem coeff_subsetSeries_sub_one_pow {n : ℕ} (S : Finset (Fin n))
    {𝒜 : Finset (Finset (Fin n))} (h0 : ∅ ∈ 𝒜) (k : ℕ) (m : Fin n → ℕ) :
    MvPowerSeries.coeff (monomDeg m) ((subsetSeries S 𝒜 - 1) ^ k) =
      ((orderedMultisetPartitions S 𝒜 m k).card : ℚ) := by
  classical
  induction k generalizing m with
  | zero =>
    rw [pow_zero, MvPowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm
      have hcard : (orderedMultisetPartitions S 𝒜 0 0).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨Fin.elim0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun A _ ↦ ?_⟩⟩
        · rw [mem_orderedMultisetPartitions_iff]
          exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, by simp⟩
        · funext j; exact Fin.elim0 j
      simp [hcard]
    · have hne : monomDeg m ≠ 0 := fun h ↦ hm (monomDeg_injective (by simpa using h))
      have hempty : orderedMultisetPartitions S 𝒜 m 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        have hsum := (mem_orderedMultisetPartitions_iff.mp hA).2.2.2
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
        have hcnt := congrArg (Multiset.count i) hsum
        simp only [Multiset.count_zero, count_multisetOfTuple] at hcnt
        exact hi hcnt.symm
      simp [hne, hempty]
  | succ k ih =>
    rw [pow_succ', MvPowerSeries.coeff_mul]
    let valid : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → Prop := fun p ↦
      p.1 ≠ 0 ∧ (supp fun i ↦ p.1 i) ∈ 𝒜 ∧ ∀ i : Fin n, i ∉ S → p.1 i ≤ 1
    let filt := (Finset.antidiagonal (monomDeg m)).filter valid
    have hsum :
        ∑ p ∈ Finset.antidiagonal (monomDeg m),
          MvPowerSeries.coeff p.1 (subsetSeries S 𝒜 - 1) *
            MvPowerSeries.coeff p.2 ((subsetSeries S 𝒜 - 1) ^ k) =
        ((filt.sigma fun p ↦ orderedMultisetPartitions S 𝒜 (fun i ↦ p.2 i) k).card : ℚ) := by
      rw [Finset.card_sigma, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hp2 : p.2 = monomDeg (fun i ↦ p.2 i) := (monomDeg_fun_apply p.2).symm
      rw [coeff_subsetSeries_sub_one S h0 p.1]
      conv_lhs => rhs; rw [hp2, ih]
      by_cases hv : p.1 ≠ 0 ∧ (supp fun i ↦ p.1 i) ∈ 𝒜 ∧ ∀ i : Fin n, i ∉ S → p.1 i ≤ 1
      · have hv' : valid p := hv
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hv).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hv').elim), one_mul]
      · have hv' : ¬ valid p := hv
        rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hv' h).elim), zero_mul]
    rw [hsum]
    congr 1
    refine Finset.card_bij
      (fun p _ ↦ Fin.cons (multisetOfTuple fun i ↦ p.1.1 i) p.2) ?_ ?_ ?_
    · rintro ⟨⟨d₁, d₂⟩, A⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal, filt, valid] at hmem
      rcases hmem with ⟨⟨hsum_d, hd1, h𝒜, hS⟩, hA⟩
      rw [mem_orderedMultisetPartitions_iff] at hA ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j; refine Fin.cases (fun hz ↦ hd1 (by
          ext i; simpa using congrArg (Multiset.count i) hz)) (fun r ↦ hA.1 r) j
      · intro j; exact Fin.cases (by simpa using h𝒜) (fun r ↦ hA.2.1 r) j
      · intro j; exact Fin.cases (fun i hiS ↦ by simpa using hS i hiS) (fun r ↦ hA.2.2.1 r) j
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp_rw [Fin.cons_succ]
        rw [hA.2.2.2, ← multisetOfTuple_add]
        congr 1; ext i; simpa using DFunLike.congr_fun hsum_d i
    · rintro ⟨⟨d₁, d₂⟩, A⟩ h1 ⟨⟨e₁, e₂⟩, B⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal, filt, valid] at h1 h2
      have h0eq := congrArg (fun f ↦ f 0) heq
      simp only [Fin.cons_zero] at h0eq
      have hd1_eq : d₁ = e₁ := by
        ext i; simpa using congrArg (Multiset.count i) h0eq
      have hd2_eq : d₂ = e₂ := by
        ext i
        have hi1 := DFunLike.congr_fun h1.1.1 i
        have hi2 := DFunLike.congr_fun h2.1.1 i
        have hd1i := DFunLike.congr_fun hd1_eq i
        simp only [Finsupp.coe_add, Pi.add_apply, monomDeg_apply] at hi1 hi2
        omega
      have hAB : A = B := by funext r; simpa using congrArg (fun f ↦ f r.succ) heq
      rcases hd1_eq, hd2_eq, hAB with ⟨rfl, rfl, rfl⟩
      rfl
    · intro A hA
      rw [mem_orderedMultisetPartitions_iff] at hA
      let d₁ : Fin n →₀ ℕ := monomDeg (tupleOfMultiset (A 0))
      let d₂ : Fin n →₀ ℕ := monomDeg (tupleOfMultiset (∑ r : Fin k, A r.succ))
      refine ⟨⟨(d₁, d₂), fun r ↦ A r.succ⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal, filt, valid]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · ext i
          have hsum_cnt := congrArg (Multiset.count i) hA.2.2.2
          rw [Fin.sum_univ_succ, Multiset.count_add, Multiset.count_sum'] at hsum_cnt
          simpa [d₁, d₂, Multiset.count_sum'] using hsum_cnt
        · intro hz; apply (hA.1 0); ext i; simpa [d₁] using DFunLike.congr_fun hz i
        · rw [show (supp fun i ↦ d₁ i) = (A 0).toFinset from by ext i; simp [d₁]]
          exact hA.2.1 0
        · intro i hiS; simpa [d₁] using hA.2.2.1 0 i hiS
        · rw [mem_orderedMultisetPartitions_iff]
          exact ⟨fun r ↦ hA.1 r.succ, fun r ↦ hA.2.1 r.succ, fun r ↦ hA.2.2.1 r.succ,
            by ext i; simp [d₂]⟩
      · funext j
        refine Fin.cases ?_ (fun _ ↦ rfl) j
        ext i; simp [d₁]

/-- Proposition `keyprop`: for `∅ ∈ 𝒜` and `q : ℤ`, the `x^m` coefficient of `I_S(𝒜, x)^q`
is `∑ k ≤ |m|, choose q k * |P_k^S(𝒜, m)|`. -/
theorem coeff_subsetSeriesPow_eq_sum {n : ℕ} (S : Finset (Fin n))
    {𝒜 : Finset (Finset (Fin n))} (h0 : ∅ ∈ 𝒜) (q : ℤ) (m : Fin n → ℕ) :
    MvPowerSeries.coeff (monomDeg m) (subsetSeriesPow S 𝒜 q) =
      ∑ k ∈ Finset.range (weight m + 1),
        Ring.choose (q : ℚ) k * ((orderedMultisetPartitions S 𝒜 m k).card : ℚ) := by
  have hc : MvPowerSeries.constantCoeff (subsetSeries S 𝒜 - 1) = 0 := by
    simp [constantCoeff_subsetSeries S h0]
  rw [subsetSeriesPow_def, MvPowerSeries.coeff_binomialPow_eq_sum_range hc, degree_monomDeg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, coeff_subsetSeries_sub_one_pow S h0 k m]

/-- Explicit polynomial in `ℚ[X]` representing the `x^m` coefficient of `I_S(𝒜, x)^q`. -/
noncomputable def subsetSeriesCoeffPoly {n : ℕ} (S : Finset (Fin n))
    (𝒜 : Finset (Finset (Fin n))) (m : Fin n → ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (weight m + 1),
    ((orderedMultisetPartitions S 𝒜 m k).card : ℚ) • binomPoly 0 k

lemma subsetSeriesCoeffPoly_def {n : ℕ} (S : Finset (Fin n))
    (𝒜 : Finset (Finset (Fin n))) (m : Fin n → ℕ) :
    subsetSeriesCoeffPoly S 𝒜 m =
      ∑ k ∈ Finset.range (weight m + 1),
        ((orderedMultisetPartitions S 𝒜 m k).card : ℚ) • binomPoly 0 k := by
  rfl

/-- Evaluation of `subsetSeriesCoeffPoly S 𝒜 m` at `q : ℤ` agrees with `coeff (monomDeg m)` of
`subsetSeriesPow S 𝒜 q` whenever `∅ ∈ 𝒜`. -/
theorem subsetSeriesPow_coeff_is_poly {n : ℕ} (S : Finset (Fin n))
    {𝒜 : Finset (Finset (Fin n))} (h0 : ∅ ∈ 𝒜) (m : Fin n → ℕ) (q : ℤ) :
    (subsetSeriesCoeffPoly S 𝒜 m).eval (q : ℚ) =
      MvPowerSeries.coeff (monomDeg m) (subsetSeriesPow S 𝒜 q) := by
  rw [subsetSeriesCoeffPoly_def, eval_finset_sum, coeff_subsetSeriesPow_eq_sum S h0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, eval_binomPoly, sub_zero, mul_comm]

end KeyProp

/-! ### 2. Polynomial Identity from Infinitely Many Evaluations (§2, Observation) -/

section Observation

/-- Two polynomials over an integral domain agreeing on an infinite set are equal. -/
theorem polynomial_domain_eq_of_infinite_eval_eq {R : Type*} [CommRing R] [IsDomain R]
    {f g : Polynomial R} {s : Set R} (hs : s.Infinite) (h : ∀ q ∈ s, f.eval q = g.eval q) :
    f = g := by
  classical
  by_contra hne
  have hsub : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hsubset : s ⊆ (f - g).roots.toFinset := fun q hq ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot,
      Polynomial.eval_sub, h q hq, sub_self]
  exact hs (((f - g).roots.toFinset.finite_toSet).subset hsubset)

/-- Section 2 Observation: two complex polynomials agreeing on an infinite subset of `ℂ` are
equal as polynomials. -/
theorem polynomial_eq_of_infinite_eval_eq {f g : Polynomial ℂ} {s : Set ℂ} (hs : s.Infinite)
    (h : ∀ q ∈ s, f.eval q = g.eval q) : f = g :=
  polynomial_domain_eq_of_infinite_eval_eq hs h

/-- Corollary of `polynomial_eq_of_infinite_eval_eq`: evaluation agrees for all `q : ℂ`. -/
theorem polynomial_eval_eq_of_infinite_eval_eq {f g : Polynomial ℂ} {s : Set ℂ} (hs : s.Infinite)
    (h : ∀ q ∈ s, f.eval q = g.eval q) (q : ℂ) : f.eval q = g.eval q := by
  rw [polynomial_eq_of_infinite_eval_eq hs h]

/-- Rational specialization of the Section 2 Observation: two polynomials in `ℚ[X]` agreeing on
an infinite subset of `ℚ` are equal. -/
theorem polynomial_rat_eq_of_infinite_eval_eq {f g : Polynomial ℚ} {s : Set ℚ} (hs : s.Infinite)
    (h : ∀ q ∈ s, f.eval q = g.eval q) : f = g :=
  polynomial_domain_eq_of_infinite_eval_eq hs h

end Observation

/-! ### 3. Hypergraph Example and Figure 1 (§3, `fig:hypergraph1`) -/

section Fig1Example

/-- Five-vertex hypergraph from Figure 1 (`fig:hypergraph1`), with edges
`{0, 1, 2}`, `{1, 3, 4}`, and `{0, 3}` (0-indexed from `{1, 2, 3, 4, 5}`). -/
def fig1Hypergraph : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {({0, 1, 2} : Set (Fin 5)), {1, 3, 4}, {0, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma fig1Hypergraph_def :
    fig1Hypergraph =
      { vertexSet := Set.univ
        edgeSet := {({0, 1, 2} : Set (Fin 5)), {1, 3, 4}, {0, 3}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp] theorem fig1Hypergraph_vertexSet : V(fig1Hypergraph) = Set.univ := by rfl

@[simp] theorem mem_edgeSet_fig1Hypergraph_iff {e : Set (Fin 5)} :
    e ∈ E(fig1Hypergraph) ↔ e = {0, 1, 2} ∨ e = {1, 3, 4} ∨ e = {0, 3} := by rfl

/-- Special vertex subset `{1, 2}` (vertices `2, 3` in Figure 1). -/
def fig1Special : Finset (Fin 5) := {1, 2}

lemma fig1Special_def : fig1Special = ({1, 2} : Finset (Fin 5)) := by rfl

/-- `fig1Hypergraph` is a simple hypergraph. -/
theorem isSimpleHypergraph_fig1Hypergraph : IsSimpleHypergraph fig1Hypergraph := by
  rw [isSimpleHypergraph_iff]
  refine ⟨fig1Hypergraph_vertexSet, ?_, ?_⟩
  · intro e he
    rcases mem_edgeSet_fig1Hypergraph_iff.mp he with rfl | rfl | rfl
    · rw [show ({0, 1, 2} : Set (Fin 5)) = (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) by simp,
        Set.ncard_coe_finset]; decide
    · rw [show ({1, 3, 4} : Set (Fin 5)) = (({1, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) by simp,
        Set.ncard_coe_finset]; decide
    · rw [show ({0, 3} : Set (Fin 5)) = (({0, 3} : Finset (Fin 5)) : Set (Fin 5)) by simp,
        Set.ncard_coe_finset]; decide
  · intro e he f hf hsub
    rcases mem_edgeSet_fig1Hypergraph_iff.mp he with rfl | rfl | rfl <;>
      rcases mem_edgeSet_fig1Hypergraph_iff.mp hf with rfl | rfl | rfl
    · rfl
    · exfalso; have : (0 : Fin 5) ∈ ({1, 3, 4} : Set (Fin 5)) := hsub (by simp); simp at this
    · exfalso; have : (1 : Fin 5) ∈ ({0, 3} : Set (Fin 5)) := hsub (by simp); simp at this
    · exfalso; have : (3 : Fin 5) ∈ ({0, 1, 2} : Set (Fin 5)) := hsub (by simp); simp at this
    · rfl
    · exfalso; have : (1 : Fin 5) ∈ ({0, 3} : Set (Fin 5)) := hsub (by simp); simp at this
    · exfalso; have : (3 : Fin 5) ∈ ({0, 1, 2} : Set (Fin 5)) := hsub (by simp); simp at this
    · exfalso; have : (0 : Fin 5) ∈ ({1, 3, 4} : Set (Fin 5)) := hsub (by simp); simp at this
    · rfl

private def fig1IndepList : Finset (Finset (Fin 5)) :=
  {∅, {0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4},
    {3, 4}, {0, 1, 4}, {1, 2, 4}, {0, 2, 4}, {1, 2, 3}, {2, 3, 4}}

private lemma indepFinset_fig1Hypergraph : indepFinset fig1Hypergraph = fig1IndepList := by
  have hfilt :
      indepFinset fig1Hypergraph =
        Finset.univ.filter fun I : Finset (Fin 5) ↦
          ¬ ({0, 1, 2} : Finset (Fin 5)) ⊆ I ∧
            ¬ ({1, 3, 4} : Finset (Fin 5)) ⊆ I ∧ ¬ ({0, 3} : Finset (Fin 5)) ⊆ I := by
    ext I
    rw [mem_indepFinset_iff, isIndepSet_iff, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨Finset.mem_univ I, ?_, ?_, ?_⟩
      · intro hs; exact h {0, 1, 2} (Or.inl rfl) (by simpa using Finset.coe_subset.mpr hs)
      · intro hs; exact h {1, 3, 4} (Or.inr (Or.inl rfl)) (by simpa using Finset.coe_subset.mpr hs)
      · intro hs; exact h {0, 3} (Or.inr (Or.inr rfl)) (by simpa using Finset.coe_subset.mpr hs)
    · rintro ⟨_, h1, h2, h3⟩ e he hsub
      rcases mem_edgeSet_fig1Hypergraph_iff.mp he with rfl | rfl | rfl
      · exact h1 (Finset.coe_subset.mp (by simpa using hsub))
      · exact h2 (Finset.coe_subset.mp (by simpa using hsub))
      · exact h3 (Finset.coe_subset.mp (by simpa using hsub))
  rw [hfilt]; decide

private lemma subsetTerm_eq_prod_ite {n : ℕ} (S A : Finset (Fin n)) :
    subsetTerm S A =
      ∏ i ∈ A, if i ∈ S then
        (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) *
          MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X i)
      else MvPowerSeries.X i := by
  classical
  rw [subsetTerm_def]
  let f : Fin n → MvPowerSeries (Fin n) ℚ := fun i ↦
    if i ∈ S then
      (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) *
        MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X i)
    else MvPowerSeries.X i
  have h1 : (∏ i ∈ A \ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) = ∏ i ∈ A \ S, f i :=
    Finset.prod_congr rfl fun i hi ↦ by simp [f, (Finset.mem_sdiff.mp hi).2]
  have h2 : (∏ i ∈ A ∩ S, ((MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) *
        MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X i))) = ∏ i ∈ A ∩ S, f i :=
    Finset.prod_congr rfl fun i hi ↦ by simp [f, (Finset.mem_inter.mp hi).2]
  rw [h1, h2, show A \ S = A \ (A ∩ S) from by ext i; simp [and_comm],
    Finset.prod_sdiff Finset.inter_subset_left]

/-- Exact 20-term expansion of `I^{mark}(G, x)` for the hypergraph in Figure 1. -/
theorem markedIndepSeries_fig1Hypergraph :
    markedIndepSeries fig1Special fig1Hypergraph =
      1 + MvPowerSeries.X 0 +
        MvPowerSeries.X 1 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 1) +
        MvPowerSeries.X 2 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 2) +
        MvPowerSeries.X 3 + MvPowerSeries.X 4 +
        MvPowerSeries.X 0 *
          (MvPowerSeries.X 1 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 1)) +
        MvPowerSeries.X 0 *
          (MvPowerSeries.X 2 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 2)) +
        MvPowerSeries.X 0 * MvPowerSeries.X 4 +
        (MvPowerSeries.X 1 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 1)) *
          (MvPowerSeries.X 2 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 2)) +
        (MvPowerSeries.X 1 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 1)) *
          MvPowerSeries.X 3 +
        (MvPowerSeries.X 1 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 1)) *
          MvPowerSeries.X 4 +
        (MvPowerSeries.X 2 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 2)) *
          MvPowerSeries.X 3 +
        (MvPowerSeries.X 2 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 2)) *
          MvPowerSeries.X 4 +
        MvPowerSeries.X 3 * MvPowerSeries.X 4 +
        MvPowerSeries.X 0 *
          (MvPowerSeries.X 1 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 1)) *
          MvPowerSeries.X 4 +
        (MvPowerSeries.X 1 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 1)) *
          (MvPowerSeries.X 2 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 2)) *
          MvPowerSeries.X 4 +
        MvPowerSeries.X 0 *
          (MvPowerSeries.X 2 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 2)) *
          MvPowerSeries.X 4 +
        (MvPowerSeries.X 1 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 1)) *
          (MvPowerSeries.X 2 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 2)) *
          MvPowerSeries.X 3 +
        (MvPowerSeries.X 2 * MvPowerSeries.binomialPow (-1 : ℤ) (-MvPowerSeries.X 2)) *
          MvPowerSeries.X 3 * MvPowerSeries.X 4 := by
  rw [markedIndepSeries_eq_subsetSeries, subsetSeries_def, indepFinset_fig1Hypergraph,
    fig1IndepList]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp_rw [subsetTerm_eq_prod_ite, fig1Special_def]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton, Finset.prod_empty, Finset.mem_insert, Finset.mem_singleton]
  norm_num; ring

end Fig1Example

/-! ### 4. Marked Multi-Coloring Count (§4, Proposition `props6`) -/

section Props6

private def usedColors {n q : ℕ} (f : Fin n → Multiset (Fin q)) : Finset (Fin q) :=
  Finset.univ.biUnion fun v ↦ (f v).toFinset

private lemma mem_usedColors_iff {n q : ℕ} {f : Fin n → Multiset (Fin q)} {c : Fin q} :
    c ∈ usedColors f ↔ ∃ v : Fin n, c ∈ f v := by
  simp [usedColors]

private lemma card_usedColors_le_weight {n q : ℕ} {S : Finset (Fin n)} {H : Hypergraph (Fin n)}
    {m : Fin n → ℕ} {f : Fin n → Multiset (Fin q)} (hf : IsMarkedColoring S H m q f) :
    (usedColors f).card ≤ weight m := by
  calc
    (usedColors f).card = ∑ _c ∈ usedColors f, 1 := by simp
    _ ≤ ∑ c ∈ usedColors f, ∑ v : Fin n, (f v).count c := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        obtain ⟨v, hv⟩ := mem_usedColors_iff.mp hc
        exact le_trans (Multiset.count_pos.mpr hv) (Finset.single_le_sum
          (f := fun w ↦ (f w).count c) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))
    _ = ∑ v : Fin n, ∑ c ∈ usedColors f, (f v).count c := Finset.sum_comm
    _ = ∑ v : Fin n, (f v).card := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Multiset.toFinset_sum_count_eq (f v)]
        symm
        refine Finset.sum_subset (fun c hc ↦ ?_) (fun c _ hc ↦ ?_)
        · exact mem_usedColors_iff.mpr ⟨v, Multiset.mem_toFinset.mp hc⟩
        · exact Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hc)
    _ = weight m := by
        rw [weight_def]
        exact Finset.sum_congr rfl fun v _ ↦ (isMarkedColoring_iff.mp hf).2.1 v

private lemma one_le_card_usedColors {n q : ℕ} {S : Finset (Fin n)} {H : Hypergraph (Fin n)}
    {m : Fin n → ℕ} (hm : (supp m).Nonempty) {f : Fin n → Multiset (Fin q)}
    (hf : IsMarkedColoring S H m q f) : 1 ≤ (usedColors f).card := by
  obtain ⟨v, hv⟩ := hm
  have hcard : 0 < (f v).card := by
    rw [(isMarkedColoring_iff.mp hf).2.1 v]; exact Nat.pos_of_ne_zero (mem_supp_iff.mp hv)
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  exact Finset.card_pos.mpr ⟨c, mem_usedColors_iff.mpr ⟨v, hc⟩⟩

private lemma count_sum_replicate_self {n : ℕ} (g : Fin n → ℕ) (v : Fin n) :
    (∑ w : Fin n, Multiset.replicate (g w) w).count v = g v := by
  rw [Multiset.count_sum', Finset.sum_eq_single v]
  · rw [Multiset.count_replicate, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  · intro w _ hwv; rw [Multiset.count_replicate, ite_eq_right_iff.mpr (fun h ↦ (hwv h).elim)]
  · intro hn; exact (hn (Finset.mem_univ v)).elim

private lemma count_sum_replicate_equiv {k q : ℕ} {C : Finset (Fin q)}
    (c : Fin k ≃o C) (g : Fin k → ℕ) (r : Fin k) :
    (∑ s : Fin k, Multiset.replicate (g s) (c s).1).count (c r).1 = g r := by
  rw [Multiset.count_sum', Finset.sum_eq_single r]
  · rw [Multiset.count_replicate, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  · intro s _ hsr
    have hne : (c s).1 ≠ (c r).1 := fun h ↦ hsr (c.injective (Subtype.ext h))
    rw [Multiset.count_replicate, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  · intro hn; exact (hn (Finset.mem_univ r)).elim

private noncomputable def coloringExactEquivPartitions {n q k : ℕ}
    (S : Finset (Fin n)) (H : Hypergraph (Fin n)) (m : Fin n → ℕ)
    (hk : 0 < k ∨ H.HasNonemptyEdges) {C : Finset (Fin q)} (hC : C.card = k) :
    {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f ∧ usedColors f = C} ≃
      {P : Fin k → Multiset (Fin n) // P ∈ markedIndepPartitions S H m k} :=
  let c : Fin k ≃o C := C.orderIsoOfFin hC
  { toFun := fun ⟨f, hf, hCf⟩ ↦
      ⟨fun r ↦ ∑ v : Fin n, Multiset.replicate ((f v).count (c r).1) v, by
        rw [mem_markedIndepPartitions_iff]
        have hf' := isMarkedColoring_iff.mp hf
        refine ⟨fun r ↦ ⟨?_, ?_⟩, ?_⟩
        · have hcr : (c r).1 ∈ usedColors f := by rw [hCf]; exact (c r).2
          obtain ⟨v, hv⟩ := mem_usedColors_iff.mp hcr
          intro hz
          have hcnt := congrArg (Multiset.count v) hz
          rw [Multiset.count_zero, count_sum_replicate_self] at hcnt
          exact (Multiset.count_pos.mpr hv).ne' hcnt
        · rw [isMarkedIndep_iff, isIndepSet_iff]
          refine ⟨fun e he hsub ↦ hf'.2.2 e he ⟨(c r).1, fun v hv ↦ ?_⟩, fun v hvS ↦ ?_⟩
          · have hv' : v ∈ (∑ w : Fin n,
                Multiset.replicate ((f w).count (c r).1) w).toFinset := hsub hv
            rw [Multiset.mem_toFinset, ← Multiset.count_pos, count_sum_replicate_self] at hv'
            exact Multiset.count_pos.mp hv'
          · rw [count_sum_replicate_self]
            exact (Multiset.nodup_iff_count_le_one.mp (hf'.1 v hvS)) (c r).1
        · ext v
          rw [count_multisetOfTuple, Multiset.count_sum']
          simp_rw [count_sum_replicate_self]
          have hc_bij : ∑ r : Fin k, (f v).count (c r).1 = ∑ x ∈ C, (f v).count x := by
            rw [← Finset.sum_coe_sort C]; exact Fintype.sum_equiv c.toEquiv _ _ (fun _ ↦ rfl)
          rw [hc_bij, ← hf'.2.1 v, ← Multiset.toFinset_sum_count_eq (f v)]
          symm
          refine Finset.sum_subset (fun x hx ↦ hCf ▸ mem_usedColors_iff.mpr
            ⟨v, Multiset.mem_toFinset.mp hx⟩)
            (fun x _ hx ↦ Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hx))⟩
    invFun := fun ⟨P, hP⟩ ↦
      ⟨fun v ↦ ∑ r : Fin k, Multiset.replicate ((P r).count v) (c r).1, by
        rw [mem_markedIndepPartitions_iff] at hP
        refine ⟨?_, ?_⟩
        · rw [isMarkedColoring_iff]
          refine ⟨fun v hvS ↦ ?_, fun v ↦ ?_, ?_⟩
          · rw [Multiset.nodup_iff_count_le_one]
            intro x
            by_cases hx : x ∈ C
            · obtain ⟨r₀, hr₀⟩ := c.surjective ⟨x, hx⟩
              have hr₀' : (c r₀).1 = x := congrArg Subtype.val hr₀
              rw [← hr₀', count_sum_replicate_equiv c]
              exact (isMarkedIndep_iff.mp (hP.1 r₀).2).2 v hvS
            · rw [Multiset.count_sum', Finset.sum_eq_zero]
              · exact Nat.zero_le 1
              · intro r _
                have hne : (c r).1 ≠ x := fun h ↦ hx (h ▸ (c r).2)
                rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
          · rw [Multiset.card_sum]; simp_rw [Multiset.card_replicate]
            simpa [Multiset.count_sum'] using congrArg (Multiset.count v) hP.2
          · rintro e he ⟨x, hx⟩
            have he_ne : e.Nonempty := by
              rcases hk with hkpos | hH
              · obtain ⟨r0⟩ := Fin.pos_iff_nonempty.mp hkpos
                by_contra hemp
                rw [Set.not_nonempty_iff_eq_empty] at hemp
                subst hemp
                exact (isIndepSet_iff.mp (isMarkedIndep_iff.mp (hP.1 r0).2).1) ∅ he
                  (Set.empty_subset _)
              · exact (Hypergraph.hasNonemptyEdges_def H).mp hH e he
            obtain ⟨v₀, hv₀⟩ := he_ne
            obtain ⟨r, _, hr⟩ := Multiset.mem_sum.mp (hx v₀ hv₀)
            obtain rfl : x = (c r).1 := Multiset.eq_of_mem_replicate hr
            apply isIndepSet_iff.mp (isMarkedIndep_iff.mp (hP.1 r).2).1 e he
            intro v hv
            have hpos := Multiset.count_pos.mpr (hx v hv)
            rw [count_sum_replicate_equiv c] at hpos
            exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hpos)
        · ext x
          rw [mem_usedColors_iff]
          constructor
          · rintro ⟨v, hv⟩
            obtain ⟨r, _, hr⟩ := Multiset.mem_sum.mp hv
            exact Multiset.eq_of_mem_replicate hr ▸ (c r).2
          · intro hx
            obtain ⟨r, hr⟩ := c.surjective ⟨x, hx⟩
            obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero (hP.1 r).1
            refine ⟨v, Multiset.mem_sum.mpr ⟨r, Finset.mem_univ r, ?_⟩⟩
            have hr' : (c r).1 = x := congrArg Subtype.val hr
            rw [hr']
            exact Multiset.mem_replicate.mpr ⟨Nat.ne_of_gt (Multiset.count_pos.mpr hv), rfl⟩⟩
    left_inv := fun ⟨f, hf, hCf⟩ ↦ by
      ext v x
      dsimp only
      by_cases hx : x ∈ C
      · obtain ⟨r₀, hr₀⟩ := c.surjective ⟨x, hx⟩
        have hr₀' : (c r₀).1 = x := congrArg Subtype.val hr₀
        rw [← hr₀', count_sum_replicate_equiv c, count_sum_replicate_self]
      · rw [Multiset.count_sum', Finset.sum_eq_zero,
          Multiset.count_eq_zero.mpr (fun hmem ↦ hx (hCf ▸ mem_usedColors_iff.mpr ⟨v, hmem⟩))]
        intro r _
        have hne : (c r).1 ≠ x := fun h ↦ hx (h ▸ (c r).2)
        rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    right_inv := fun ⟨P, hP⟩ ↦ by
      ext r v
      rw [count_sum_replicate_self, count_sum_replicate_equiv c] }

private lemma card_coloring_of_range {n q : ℕ} (S : Finset (Fin n)) (H : Hypergraph (Fin n))
    (m : Fin n → ℕ) (s : Finset ℕ)
    (hs : ∀ f : Fin n → Multiset (Fin q), IsMarkedColoring S H m q f → (usedColors f).card ∈ s)
    (hH : ∀ k ∈ s, 0 < k ∨ H.HasNonemptyEdges) :
    Nat.card {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f} =
      ∑ k ∈ s, (markedIndepPartitions S H m k).card * q.choose k := by
  classical
  have hfin_col : Finite {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f} :=
    finite_isMarkedColoring S H m q
  let _ : Fintype {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f} :=
    Fintype.ofFinite _
  have hfin_fib : ∀ (k : s) (C : (Finset.univ : Finset (Fin q)).powersetCard k.1),
      Finite {f : Fin n → Multiset (Fin q) //
        IsMarkedColoring S H m q f ∧ usedColors f = C.1} := fun _ C ↦
    Finite.of_injective
      (fun x : {f : Fin n → Multiset (Fin q) //
          IsMarkedColoring S H m q f ∧ usedColors f = C.1} ↦
        (⟨x.1, x.2.1⟩ : {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun y ↦ y.1) h)
  let _ : ∀ (k : s) (C : (Finset.univ : Finset (Fin q)).powersetCard k.1),
      Fintype {f : Fin n → Multiset (Fin q) //
        IsMarkedColoring S H m q f ∧ usedColors f = C.1} := fun k C ↦
    @Fintype.ofFinite _ (hfin_fib k C)
  have heq : {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f} ≃
      Σ (k : s), Σ (C : (Finset.univ : Finset (Fin q)).powersetCard k.1),
        {f : Fin n → Multiset (Fin q) // IsMarkedColoring S H m q f ∧ usedColors f = C.1} :=
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨⟨(usedColors f).card, hs f hf⟩,
          ⟨usedColors f, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩,
          ⟨f, hf, rfl⟩⟩
      invFun := fun ⟨_, _, ⟨f, hf, _⟩⟩ ↦ ⟨f, hf⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨k, hk⟩, ⟨C, hC⟩, ⟨f, hf, hCf⟩⟩ ↦ by
        dsimp only at hC hCf ⊢
        have hk_eq : (usedColors f).card = k := by
          rw [hCf]; exact (Finset.mem_powersetCard.mp hC).2
        refine Sigma.ext (Subtype.ext hk_eq) ?_
        have hk_eq' : k = (usedColors f).card := hk_eq.symm
        subst hk_eq'
        rw [heq_iff_eq]
        refine Sigma.ext (Subtype.ext hCf) ?_
        exact (Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hCf]).mpr rfl }
  have hcard_fib : ∀ (k : s) (C : (Finset.univ : Finset (Fin q)).powersetCard k.1),
      Nat.card {f : Fin n → Multiset (Fin q) //
        IsMarkedColoring S H m q f ∧ usedColors f = C.1} =
        (markedIndepPartitions S H m k.1).card := fun k C ↦ by
    have hC := (Finset.mem_powersetCard.mp C.2).2
    rw [Nat.card_congr (coloringExactEquivPartitions S H m (hH k.1 k.2) hC),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_eq_fintype_card, Fintype.card_congr heq, Fintype.card_sigma,
    ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.card_sigma]
  have hconst : ∀ C : (Finset.univ : Finset (Fin q)).powersetCard k.1,
      Fintype.card {f : Fin n → Multiset (Fin q) //
        IsMarkedColoring S H m q f ∧ usedColors f = C.1} =
        (markedIndepPartitions S H m k.1).card := fun C ↦ by
    rw [← Nat.card_eq_fintype_card, hcard_fib k C]
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_powersetCard, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Proposition `props6` (nonempty-support `Icc 1 |m|` form): for any `q : ℕ` and
`(supp m).Nonempty`, the number of marked `q`-multi-colorings equals
`∑ k ∈ Icc 1 |m|, |P_k^{mult}(H, m)| * choose q k`. -/
theorem markedChromaticCount_eq_sum_Icc_card_markedIndepPartitions {n : ℕ} (S : Finset (Fin n))
    (H : Hypergraph (Fin n)) {m : Fin n → ℕ} (hm : (supp m).Nonempty) (q : ℕ) :
    markedChromaticCount S H m q =
      ∑ k ∈ Finset.Icc 1 (weight m), (markedIndepPartitions S H m k).card * q.choose k := by
  rw [markedChromaticCount_def]
  refine card_coloring_of_range S H m (Finset.Icc 1 (weight m)) (fun f hf ↦ ?_) (fun k hk ↦ ?_)
  · exact Finset.mem_Icc.mpr ⟨one_le_card_usedColors hm hf, card_usedColors_le_weight hf⟩
  · exact Or.inl (Finset.mem_Icc.mp hk).1

/-- Proposition `props6` (general `m`, requiring `H.HasNonemptyEdges`): for `q : ℕ`,
`markedChromaticCount S H m q = ∑ k ∈ range (|m| + 1), |P_k^{mult}(H, m)| * choose q k`. -/
theorem markedChromaticCount_eq_sum_card_markedIndepPartitions {n : ℕ} (S : Finset (Fin n))
    {H : Hypergraph (Fin n)} (hH : H.HasNonemptyEdges) (m : Fin n → ℕ) (q : ℕ) :
    markedChromaticCount S H m q =
      ∑ k ∈ Finset.range (weight m + 1), (markedIndepPartitions S H m k).card * q.choose k := by
  rw [markedChromaticCount_def]
  refine card_coloring_of_range S H m (Finset.range (weight m + 1)) (fun _ hf ↦ ?_)
    (fun _ _ ↦ Or.inr hH)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (card_usedColors_le_weight hf))

/-- Polynomial evaluation form of `props6` when `(supp m).Nonempty`. -/
theorem markedChromaticCount_eq_eval_markedChromaticPoly_of_nonempty {n : ℕ} (S : Finset (Fin n))
    (H : Hypergraph (Fin n)) {m : Fin n → ℕ} (hm : (supp m).Nonempty) (q : ℕ) :
    (markedChromaticCount S H m q : ℚ) = (markedChromaticPoly S H m).eval (q : ℚ) := by
  rw [markedChromaticCount_eq_sum_Icc_card_markedIndepPartitions S H hm q,
    markedChromaticPoly_eq_sum_Icc S H hm, eval_finset_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, eval_binomPoly_natCast]

/-- Polynomial evaluation form of `props6` for general `m` (with `H.HasNonemptyEdges`). -/
theorem markedChromaticCount_eq_eval_markedChromaticPoly {n : ℕ} (S : Finset (Fin n))
    {H : Hypergraph (Fin n)} (hH : H.HasNonemptyEdges) (m : Fin n → ℕ) (q : ℕ) :
    (markedChromaticCount S H m q : ℚ) = (markedChromaticPoly S H m).eval (q : ℚ) := by
  rw [markedChromaticCount_eq_sum_card_markedIndepPartitions S hH m q, markedChromaticPoly_def,
    eval_finset_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, eval_binomPoly_natCast]

end Props6

/-! ### 5. Exponential/Binomial Formula for `I^{mark}(G, x)^q` (§1 Thm. 1, §4 `expmarkedindp`) -/

section ExpMarkedIndep

/-- Theorem `expmarkedindp` / Section 1 Theorem 1: for `H.HasNonemptyEdges` and `q : ℤ`, the `x^m`
coefficient of `I^{mark}(H, x)^q` equals `(markedChromaticPoly S H m).eval (q : ℚ)`. -/
theorem coeff_markedIndepSeries_pow_eq_eval_markedChromaticPoly {n : ℕ} (S : Finset (Fin n))
    {H : Hypergraph (Fin n)} (hH : H.HasNonemptyEdges) (q : ℤ) (m : Fin n → ℕ) :
    MvPowerSeries.coeff (monomDeg m)
        (MvPowerSeries.binomialPow (q : ℚ) (markedIndepSeries S H - 1)) =
      (markedChromaticPoly S H m).eval (q : ℚ) := by
  have h0 : ∅ ∈ indepFinset H := mem_indepFinset_iff.mpr (isIndepSet_empty hH)
  rw [markedIndepSeries_eq_subsetSeries, ← subsetSeriesPow_def,
    coeff_subsetSeriesPow_eq_sum S h0 q m, markedChromaticPoly_def, eval_finset_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, eval_binomPoly, sub_zero, markedIndepPartitions_def,
    mul_comm]

/-- Natural-exponent specialization: for `q : ℕ`, the `x^m` coefficient of `(I^{mark}(H, x))^q`
equals `markedChromaticCount S H m q`. -/
theorem coeff_markedIndepSeries_natPow_eq_markedChromaticCount {n : ℕ} (S : Finset (Fin n))
    {H : Hypergraph (Fin n)} (hH : H.HasNonemptyEdges) (q : ℕ) (m : Fin n → ℕ) :
    MvPowerSeries.coeff (monomDeg m) ((markedIndepSeries S H) ^ q) =
      (markedChromaticCount S H m q : ℚ) := by
  have hc : MvPowerSeries.constantCoeff (markedIndepSeries S H - 1) = 0 := by
    simp [constantCoeff_markedIndepSeries S hH]
  have hpow := MvPowerSeries.binomialPow_natCast (R := ℚ) q hc
  rw [add_sub_cancel] at hpow
  rw [← hpow]
  simpa [markedChromaticCount_eq_eval_markedChromaticPoly S hH m q] using
    coeff_markedIndepSeries_pow_eq_eval_markedChromaticPoly S hH (q : ℤ) m

/-- Negated-variable corollary for `evalNegX (I^{mark}(H, x)^q)`: coefficient of `x^m` is
`(-1)^|m| * (markedChromaticPoly S H m).eval (q : ℚ)`. -/
theorem coeff_evalNegX_markedIndepSeries_pow {n : ℕ} (S : Finset (Fin n))
    {H : Hypergraph (Fin n)} (hH : H.HasNonemptyEdges) (q : ℤ) (m : Fin n → ℕ) :
    MvPowerSeries.coeff (monomDeg m)
        (evalNegX (MvPowerSeries.binomialPow (q : ℚ) (markedIndepSeries S H - 1))) =
      (-1 : ℚ) ^ weight m * (markedChromaticPoly S H m).eval (q : ℚ) := by
  rw [coeff_evalNegX, degree_monomDeg,
    coeff_markedIndepSeries_pow_eq_eval_markedChromaticPoly S hH q m]

end ExpMarkedIndep

/-! ### 6. Single-Edge Hypergraph Example (§4, `impexample`) -/

section ImpExample

/-- Hypergraph on `Fin n` with a single edge `Set.univ`. -/
def singleEdgeHypergraph (n : ℕ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma singleEdgeHypergraph_def (n : ℕ) :
    singleEdgeHypergraph n =
      { vertexSet := Set.univ
        edgeSet := {Set.univ}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp] theorem singleEdgeHypergraph_vertexSet (n : ℕ) :
    V(singleEdgeHypergraph n) = Set.univ := by rfl

@[simp] theorem mem_edgeSet_singleEdgeHypergraph_iff {n : ℕ} {e : Set (Fin n)} :
    e ∈ E(singleEdgeHypergraph n) ↔ e = Set.univ := by rfl

theorem hasNonemptyEdges_singleEdgeHypergraph {n : ℕ} (hn : 1 ≤ n) :
    (singleEdgeHypergraph n).HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def]
  intro e he
  rw [mem_edgeSet_singleEdgeHypergraph_iff.mp he]
  exact ⟨⟨0, hn⟩, Set.mem_univ _⟩

theorem isSimpleHypergraph_singleEdgeHypergraph {n : ℕ} (hn : 2 ≤ n) :
    IsSimpleHypergraph (singleEdgeHypergraph n) := by
  rw [isSimpleHypergraph_iff]
  refine ⟨singleEdgeHypergraph_vertexSet n, fun e he ↦ ?_, fun e he f hf _ ↦ ?_⟩
  · rw [mem_edgeSet_singleEdgeHypergraph_iff.mp he]; simpa using hn
  · rw [mem_edgeSet_singleEdgeHypergraph_iff.mp he, mem_edgeSet_singleEdgeHypergraph_iff.mp hf]

/-- Multivariate independence polynomial of the single-edge hypergraph on `Fin n`:
`∏ i, (1 + x_i) - ∏ i, x_i`. -/
theorem indepPoly_singleEdgeHypergraph {n : ℕ} :
    indepPoly (singleEdgeHypergraph n) =
      (∏ i : Fin n, (1 + MvPolynomial.X i)) - ∏ i : Fin n, MvPolynomial.X i := by
  classical
  have hfin : indepFinset (singleEdgeHypergraph n) = Finset.univ.erase Finset.univ := by
    ext I; simp [Finset.coe_eq_univ]
  rw [indepPoly_def, hfin, Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.prod_one_add,
    Finset.powerset_univ]

private lemma coeff_prod_one_add_X_pow {n : ℕ} (s : Finset (Fin n)) (a : ℕ) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (∏ i ∈ s, (1 + (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) ^ a) =
      if ∀ i : Fin n, i ∉ s → d i = 0 then ∏ i ∈ s, (a.choose (d i) : ℚ) else 0 := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true]
    rw [MvPowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd; simp
    · simp [hd, show ¬ ∀ i : Fin n, d i = 0 from fun h ↦ hd (Finsupp.ext h)]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, add_comm 1 (MvPowerSeries.X j), add_pow]
    simp_rw [one_pow, mul_one, Finset.sum_mul]
    rw [map_sum]
    have hterm : ∀ c ∈ Finset.range (a + 1),
        MvPowerSeries.coeff d
          ((MvPowerSeries.X j : MvPowerSeries (Fin n) ℚ) ^ c *
            ((a.choose c : ℕ) : MvPowerSeries (Fin n) ℚ) *
            ∏ i ∈ s, (1 + (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) ^ a) =
        if Finsupp.single j c ≤ d then
          (a.choose c : ℚ) *
            MvPowerSeries.coeff (d - Finsupp.single j c)
              (∏ i ∈ s, (1 + (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) ^ a)
        else 0 := fun c _ ↦ by
      have hmon : (MvPowerSeries.X j : MvPowerSeries (Fin n) ℚ) ^ c *
            ((a.choose c : ℕ) : MvPowerSeries (Fin n) ℚ) =
          MvPowerSeries.monomial (Finsupp.single j c) (a.choose c : ℚ) := by
        rw [show ((a.choose c : ℕ) : MvPowerSeries (Fin n) ℚ) = MvPowerSeries.C (a.choose c : ℚ)
          from by simp, mul_comm, MvPowerSeries.X_def, MvPowerSeries.monomial_pow, one_pow,
          Finsupp.smul_single, smul_eq_mul, mul_one]
        ext e
        rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
        split_ifs <;> simp
      rw [hmon, MvPowerSeries.coeff_monomial_mul]
    rw [Finset.sum_congr rfl hterm]
    have hvanish : ∀ c ∈ Finset.range (a + 1),
        ((¬ ∀ i : Fin n, i ∉ insert j s → d i = 0) ∨ c ≠ d j) →
        (if Finsupp.single j c ≤ d then
          (a.choose c : ℚ) * MvPowerSeries.coeff (d - Finsupp.single j c)
            (∏ i ∈ s, (1 + (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)) ^ a)
        else 0) = 0 := fun c _ hbad ↦ by
      split_ifs with hsle
      · rw [ih]
        have hnot : ¬ ∀ i : Fin n, i ∉ s → (d - Finsupp.single j c) i = 0 := by
          intro h
          rcases hbad with hbad | hne
          · apply hbad; intro i hi
            have hij : i ≠ j := fun hji ↦ hi (hji ▸ Finset.mem_insert_self j s)
            simpa [hij] using h i (fun hms ↦ hi (Finset.mem_insert_of_mem hms))
          · have hle_j : c ≤ d j := by simpa using hsle j
            have hj0 := h j hj
            rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at hj0
            omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), mul_zero]
      · rfl
    by_cases hcond : ∀ i : Fin n, i ∉ insert j s → d i = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), Finset.prod_insert hj]
      by_cases hle : d j ≤ a
      · rw [Finset.sum_eq_single (d j)]
        · have hsle : Finsupp.single j (d j) ≤ d := fun i ↦ by
            by_cases hi : i = j <;> simp [hi]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hsle).elim), ih]
          have hsub : ∀ i : Fin n, i ∉ s → (d - Finsupp.single j (d j)) i = 0 := fun i hi ↦ by
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, hcond i (by simp [Finset.mem_insert, hij, hi])]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hsub).elim)]
          congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp [hij]
        · exact fun c hc hne ↦ hvanish c hc (Or.inr hne)
        · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
      · rw [Finset.sum_eq_zero fun c hc ↦ hvanish c hc (Or.inr
            (by have := Finset.mem_range.mp hc; omega)),
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
      exact Finset.sum_eq_zero fun c hc ↦ hvanish c hc (Or.inl hcond)

/-- Exact formula for `markedChromaticPoly ∅ (singleEdgeHypergraph n) m` (`1 ≤ n`). -/
theorem markedChromaticPoly_singleEdgeHypergraph {n : ℕ} (hn : 1 ≤ n) (m : Fin n → ℕ) :
    let minM := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) m
    markedChromaticPoly ∅ (singleEdgeHypergraph n) m =
      ∑ k ∈ Finset.range (minM + 1),
        (-1 : ℚ) ^ k • (binomPoly 0 k * ∏ i : Fin n, binomPoly (k : ℚ) (m i - k)) := by
  intro minM
  let s : Set ℚ := Set.range (fun t : ℕ ↦ ((minM + t : ℕ) : ℚ))
  have hs_inf : s.Infinite := Set.infinite_range_of_injective fun a b hab ↦ by
    have hab' := Nat.cast_injective (R := ℚ) hab; omega
  refine polynomial_rat_eq_of_infinite_eval_eq hs_inf ?_
  rintro x ⟨t, rfl⟩
  let q : ℕ := minM + t
  have hq_min : minM ≤ q := Nat.le_add_right minM t
  have hH : (singleEdgeHypergraph n).HasNonemptyEdges := hasNonemptyEdges_singleEdgeHypergraph hn
  have h1 :
      MvPowerSeries.coeff (monomDeg m) (MvPowerSeries.binomialPow (q : ℚ)
          (markedIndepSeries ∅ (singleEdgeHypergraph n) - 1)) =
        (markedChromaticPoly ∅ (singleEdgeHypergraph n) m).eval (q : ℚ) := by
    simpa using coeff_markedIndepSeries_pow_eq_eval_markedChromaticPoly ∅ hH (q : ℤ) m
  have hc : MvPowerSeries.constantCoeff (markedIndepSeries ∅ (singleEdgeHypergraph n) - 1) = 0 := by
    simp [constantCoeff_markedIndepSeries ∅ hH]
  have hpow := MvPowerSeries.binomialPow_natCast (R := ℚ) q hc
  rw [add_sub_cancel] at hpow
  have hser : markedIndepSeries ∅ (singleEdgeHypergraph n) =
      (∏ i : Fin n, (1 + (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ))) -
        ∏ i : Fin n, (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ) := by
    rw [markedIndepSeries_empty_eq_indepPoly, indepPoly_singleEdgeHypergraph]
    change MvPolynomial.coeToMvPowerSeries.ringHom
      ((∏ i : Fin n, (1 + MvPolynomial.X i)) - ∏ i : Fin n, MvPolynomial.X i :
        MvPolynomial (Fin n) ℚ) = _
    simp only [map_sub, map_prod, map_add, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_X]
  let ζ : MvPowerSeries (Fin n) ℚ :=
    ∏ i : Fin n, (1 + (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ))
  let p : MvPowerSeries (Fin n) ℚ := ∏ i : Fin n, (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ)
  have hp_pow (k : ℕ) : p ^ k = MvPowerSeries.monomial (monomDeg fun _ ↦ k) (1 : ℚ) := by
    have hp1 : p = MvPowerSeries.monomial (monomDeg fun _ ↦ 1) (1 : ℚ) := by
      have hsupp : (monomDeg fun _ : Fin n ↦ 1).support = Finset.univ := by ext i; simp
      rw [MvPowerSeries.monomial_one_eq, Finsupp.prod, hsupp]; simp [p]
    rw [hp1, MvPowerSeries.monomial_pow, one_pow,
      show k • monomDeg (fun _ : Fin n ↦ 1) = monomDeg (fun _ : Fin n ↦ k) from by
        ext i; simp [Finsupp.smul_apply]]
  have hcoeff_prod (k : ℕ) :
      MvPowerSeries.coeff (monomDeg m) (ζ ^ (q - k) * p ^ k) =
        if k ≤ minM then ∏ i : Fin n, ((q - k).choose (m i - k) : ℚ) else 0 := by
    rw [mul_comm, hp_pow k, MvPowerSeries.coeff_monomial_mul]
    have hle_iff : monomDeg (fun _ ↦ k) ≤ monomDeg m ↔ k ≤ minM := by
      simp only [Finsupp.le_def, monomDeg_apply, minM, Finset.le_inf'_iff, Finset.mem_univ,
        true_implies]
    by_cases hle : k ≤ minM
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hle_iff.mpr hle)).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), one_mul, ← Finset.prod_pow,
        coeff_prod_one_add_X_pow Finset.univ (q - k) (monomDeg m - monomDeg fun _ ↦ k)]
      have hvac : ∀ i : Fin n, i ∉ (Finset.univ : Finset (Fin n)) →
          (monomDeg m - monomDeg fun _ : Fin n ↦ k) i = 0 :=
        fun i hi ↦ (hi (Finset.mem_univ i)).elim
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hvac).elim)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hle (hle_iff.mp h)).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hle h).elim)]
  have heval_lhs : (markedChromaticPoly ∅ (singleEdgeHypergraph n) m).eval (q : ℚ) =
      ∑ k ∈ Finset.range (minM + 1),
        (-1 : ℚ) ^ k * (q.choose k : ℚ) * ∏ i : Fin n, ((q - k).choose (m i - k) : ℚ) := by
    rw [← h1, hpow, hser]
    change MvPowerSeries.coeff (monomDeg m) ((ζ - p) ^ q) = _
    rw [sub_eq_neg_add, add_pow, map_sum]
    have hsum_q :
        ∑ k ∈ Finset.range (q + 1), MvPowerSeries.coeff (monomDeg m) ((-p) ^ k * ζ ^ (q - k) *
            ((q.choose k : ℕ) : MvPowerSeries (Fin n) ℚ)) =
        ∑ k ∈ Finset.range (q + 1), if k ≤ minM then
          (-1 : ℚ) ^ k * (q.choose k : ℚ) * ∏ i : Fin n, ((q - k).choose (m i - k) : ℚ)
        else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_pow, show ((-1 : MvPowerSeries (Fin n) ℚ) ^ k * p ^ k) * ζ ^ (q - k) *
            ((q.choose k : ℕ) : MvPowerSeries (Fin n) ℚ) =
          MvPowerSeries.C ((-1 : ℚ) ^ k * (q.choose k : ℚ)) * (ζ ^ (q - k) * p ^ k) from by
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring,
        MvPowerSeries.coeff_C_mul, hcoeff_prod k]
      split_ifs <;> ring
    rw [hsum_q, ← Finset.sum_filter, show (Finset.range (q + 1)).filter (fun k ↦ k ≤ minM) =
        Finset.range (minM + 1) from by ext k; simp; omega]
  rw [heval_lhs, eval_finset_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_q : k ≤ q := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hq_min
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_prod,
    eval_binomPoly_natCast]
  have hprod : ∏ i : Fin n, (binomPoly (k : ℚ) (m i - k)).eval (q : ℚ) =
      ∏ i : Fin n, ((q - k).choose (m i - k) : ℚ) :=
    Finset.prod_congr rfl fun i _ ↦ eval_binomPoly_natCast_sub hk_q
  rw [hprod]; ring

/-- Evaluation of `markedChromaticPoly ∅ (singleEdgeHypergraph n) m` at any `q : ℤ`. -/
theorem eval_markedChromaticPoly_singleEdgeHypergraph {n : ℕ} (hn : 1 ≤ n) (m : Fin n → ℕ)
    (q : ℤ) :
    let minM := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) m
    (markedChromaticPoly ∅ (singleEdgeHypergraph n) m).eval (q : ℚ) =
      ∑ k ∈ Finset.range (minM + 1),
        (-1 : ℚ) ^ k * Ring.choose (q : ℚ) k *
          ∏ i : Fin n, Ring.choose ((q : ℚ) - (k : ℚ)) (m i - k) := by
  intro minM
  rw [markedChromaticPoly_singleEdgeHypergraph hn m, eval_finset_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_prod,
    eval_binomPoly, sub_zero]
  simp_rw [eval_binomPoly]; ring

/-- Section 7 / Example `impexample` specialization: for `m = fun _ ↦ 2` and `q = -1`,
`(markedChromaticPoly ∅ (singleEdgeHypergraph n) (fun _ ↦ 2)).eval (-1) = 2 + (-2 : ℚ) ^ n`. -/
theorem eval_neg_one_markedChromaticPoly_singleEdgeHypergraph_two {n : ℕ} (hn : 1 ≤ n) :
    (markedChromaticPoly ∅ (singleEdgeHypergraph n) (fun _ ↦ 2)).eval (-1 : ℚ) =
      2 + (-2 : ℚ) ^ n := by
  have h := eval_markedChromaticPoly_singleEdgeHypergraph hn (fun _ : Fin n ↦ 2) (-1 : ℤ)
  dsimp only at h
  have hmin : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun _ : Fin n ↦ 2) = 2 :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ ⟨0, hn⟩)) (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  rw [hmin] at h
  simp only [Int.cast_neg, Int.cast_one] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : Ring.choose (-1 : ℚ) 0 = 1 := by simp
  have hc1 : Ring.choose (-1 : ℚ) 1 = -1 := by rw [Ring.choose_one_right]
  have hc2 : Ring.choose (-1 : ℚ) 2 = 1 := by
    rw [Ring.choose_neg (r := (1 : ℚ)) 2, show (1 : ℚ) + ↑(2 : ℕ) - 1 = ((2 : ℕ) : ℚ) by norm_num,
      Ring.choose_natCast]
    norm_num [Units.smul_def, Int.negOnePow_even]
  have hch_neg2_1 : Ring.choose ((-1 : ℚ) - (1 : ℕ)) (2 - 1) = -2 := by
    rw [Nat.cast_one, Ring.choose_one_right]; norm_num
  have hch_neg3_0 : Ring.choose ((-1 : ℚ) - (2 : ℕ)) (2 - 2) = 1 := by simp
  simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, Nat.sub_zero, hc0, hc1, hc2,
    pow_one, neg_mul, neg_neg, hch_neg2_1, hch_neg3_0, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_pow, mul_one]
  ring

end ImpExample

end Papers.arxiv_2507_20847
