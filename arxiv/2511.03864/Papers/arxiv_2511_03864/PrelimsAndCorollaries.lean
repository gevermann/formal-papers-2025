module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Martin Milanič, Paweł Rzążewski,
   "Induced matching treewidth and tree-independence number, revisited", arXiv:2511.03864 (v1),
   https://arxiv.org/abs/2511.03864v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.GraphMinor.TreeIndependence
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2511_03864.LowerBoundAndQuestions

/-!
# Preliminaries Recalls, Induced Biclique Bound, and Bivariate Lower Bounds

This module collects direct paper-namespace recalls of the introductory, preliminary, and
open-question properties of induced matching treewidth and tree-independence number from
Alon, Milanič, and Rzążewski (`arXiv:2511.03864v1`), proves the induced biclique number lower
bound on tree-independence number, and strengthens the non-polynomiality and diagonal extraction
lower bounds to genuine bivariate real polynomials `MvPolynomial (Fin 2) ℝ`. All results are
verified under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.03864v1`):

* Abstract and Section 1 (lines 22, 44–45) — `inducedMatchingTreewidth_le_treeIndepNum_recall`,
  `completeBipartiteGraph_width_separation`.
* Section 1 chordal graph characterization (line 39) — `treeIndepNum_le_one_iff_isChordal_recall`,
  `treeIndepNum_eq_one_of_isChordal_nonempty`.
* Section 2 balanced separator bag property (line 97) — `exists_bag_isHalfBalancedSeparator_recall`.
* Section 5 non-polynomiality in `(μ, t)` and sharpness for `M(s, t)` and `N(s, s, 2)`
  (lines 265, 298) — `not_exists_bivariate_poly_treeIndepNum_bound`,
  `not_exists_bivariate_poly_matching_extraction_bound`, `rpow_div_six_lt_extract_indep_diag`,
  `not_exists_poly_extract_indep_diag_bound`.
* Section 5 induced biclique number lower bound and equivalence of open questions
  (`\label{question2}`, lines 302–312) — `inducedBicliqueNum_le_treeIndepNum`,
  `question2_iff_bicliqueNum_question`.
-/

public section

namespace Papers.arxiv_2511_03864

open Finset SimpleGraph

/-! ### 1. Preliminary Recalls and Induced Biclique Lower Bound -/

/-- The induced matching treewidth of every finite graph is bounded above by its
tree-independence number. -/
theorem inducedMatchingTreewidth_le_treeIndepNum_recall {V : Type*} [Finite V]
    (G : SimpleGraph V) : G.inducedMatchingTreewidth ≤ G.treeIndepNum :=
  SimpleGraph.inducedMatchingTreewidth_le_treeIndepNum G

/-- A finite graph has tree-independence number at most `1` if and only if it is chordal. -/
theorem treeIndepNum_le_one_iff_isChordal_recall {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.treeIndepNum ≤ 1 ↔ G.IsChordal :=
  SimpleGraph.treeIndepNum_le_one_iff_isChordal

/-- Every nonempty finite chordal graph has tree-independence number equal to `1`. -/
theorem treeIndepNum_eq_one_of_isChordal_nonempty {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsChordal) : G.treeIndepNum = 1 :=
  Nat.le_antisymm hG.treeIndepNum_le_one G.treeIndepNum_pos

/-- For every positive integer `t`, the balanced complete bipartite graph `K_{t, t}` has
induced matching treewidth `1` and tree-independence number `t`. -/
theorem completeBipartiteGraph_width_separation {t : ℕ} (ht : 1 ≤ t) :
    (completeBipartiteGraph (Fin t) (Fin t)).inducedMatchingTreewidth = 1 ∧
      (completeBipartiteGraph (Fin t) (Fin t)).treeIndepNum = t := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  exact ⟨SimpleGraph.inducedMatchingTreewidth_completeBipartiteGraph,
    SimpleGraph.treeIndepNum_completeBipartiteGraph t⟩

/-- Every finite tree decomposition of a finite graph admits a bag that is a half-balanced
separator. -/
theorem exists_bag_isHalfBalancedSeparator_recall {V I : Type*} [Finite V] [Finite I]
    {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) :
    ∃ t : I, G.IsHalfBalancedSeparator (X t) :=
  hTD.exists_bag_isHalfBalancedSeparator

/-- The induced biclique number of a finite graph is a lower bound on its tree-independence
number. -/
theorem inducedBicliqueNum_le_treeIndepNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.inducedBicliqueNum ≤ G.treeIndepNum := by
  by_cases h0 : G.inducedBicliqueNum = 0
  · simp [h0]
  · have hpos : 1 ≤ G.inducedBicliqueNum := Nat.one_le_iff_ne_zero.mpr h0
    have hnotfree :
        ¬ G.IsInducedSubgraphFree
          (completeBipartiteGraph (Fin G.inducedBicliqueNum) (Fin G.inducedBicliqueNum)) :=
      fun h ↦ (lt_irrefl _)
        ((SimpleGraph.inducedBicliqueNum_lt_iff_isInducedSubgraphFree hpos).mpr h)
    rw [SimpleGraph.isInducedSubgraphFree_def, not_not] at hnotfree
    obtain ⟨f⟩ := hnotfree
    simpa [SimpleGraph.treeIndepNum_completeBipartiteGraph] using f.treeIndepNum_le

/-- Equivalence between the polynomial upper-bound conjecture parameterized by excluded biclique
size `t` and the corresponding conjecture parameterized by the induced biclique number. -/
theorem question2_iff_bicliqueNum_question.{u} :
    SimpleGraph.InducedMatchingTreewidthPolyBicliqueConjecture.{u} ↔
      SimpleGraph.InducedMatchingTreewidthBicliqueNumPolyConjecture.{u} :=
  SimpleGraph.inducedMatchingTreewidthPolyBicliqueConjecture_iff_bicliqueNumPoly.{u}

/-! ### 2. Bivariate Polynomial and Diagonal Extraction Lower Bounds -/

private lemma exists_univariate_majorant_of_mvPolynomial (p : MvPolynomial (Fin 2) ℝ) :
    ∃ q : Polynomial ℝ, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      MvPolynomial.eval ![x, y] p ≤ q.eval (x + y) := by
  refine ⟨∑ m ∈ p.support, Polynomial.C |p.coeff m| * Polynomial.X ^ (m 0 + m 1),
    fun x y hx hy ↦ ?_⟩
  rw [MvPolynomial.eval_eq', show Polynomial.eval (x + y)
      (∑ m ∈ p.support, Polynomial.C |p.coeff m| * Polynomial.X ^ (m 0 + m 1)) =
      ∑ m ∈ p.support, Polynomial.eval (x + y)
        (Polynomial.C |p.coeff m| * Polynomial.X ^ (m 0 + m 1)) from
    map_sum (Polynomial.evalRingHom (x + y)) _ p.support]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Fin.prod_univ_two, pow_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hxy : 0 ≤ x ^ m 0 * y ^ m 1 := mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)
  have hpow : x ^ m 0 * y ^ m 1 ≤ (x + y) ^ m 0 * (x + y) ^ m 1 :=
    mul_le_mul (pow_le_pow_left₀ hx (by linarith) _) (pow_le_pow_left₀ hy (by linarith) _)
      (pow_nonneg hy _) (pow_nonneg (by linarith) _)
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) hxy).trans
    (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))

/-- Tree-independence number on `K_{t, t}`-free graphs cannot be bounded above by any bivariate
real polynomial in the induced matching treewidth `μ` and `t`. -/
theorem not_exists_bivariate_poly_treeIndepNum_bound :
    ¬ ∃ p : MvPolynomial (Fin 2) ℝ, ∀ (t μ : ℕ), 1 ≤ t → 1 ≤ μ →
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)),
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
        G.inducedMatchingTreewidth ≤ μ →
        (G.treeIndepNum : ℝ) ≤ MvPolynomial.eval ![(μ : ℝ), (t : ℝ)] p := by
  rintro ⟨p, hp⟩
  obtain ⟨q, hq⟩ := exists_univariate_majorant_of_mvPolynomial p
  refine not_exists_two_var_poly_treeIndepNum_bound ⟨q, fun t μ ht hμ N G hfree htw ↦ ?_⟩
  rw [Nat.cast_add]
  exact (hp t μ ht hμ N G hfree htw).trans
    (hq (μ : ℝ) (t : ℝ) (Nat.cast_nonneg μ) (Nat.cast_nonneg t))

/-- The bipartite induced-matching extraction threshold cannot be bounded above by any bivariate
real polynomial in `s` and `t`. -/
theorem not_exists_bivariate_poly_matching_extraction_bound :
    ¬ ∃ p : MvPolynomial (Fin 2) ℝ, ∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
      ∀ (N : ℕ) (G : SimpleGraph (Fin N)) (M : Finset (Sym2 (Fin N))),
        G.IsBipartite →
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
        G.IsMatchingSet (M : Set (Sym2 (Fin N))) →
        MvPolynomial.eval ![(s : ℝ), (t : ℝ)] p ≤ (#M : ℝ) →
        ∃ M' : Finset (Sym2 (Fin N)),
          #M' = s + 1 ∧ G.IsInducedMatching (M' : Set (Sym2 (Fin N))) := by
  rintro ⟨p, hp⟩
  obtain ⟨q, hq⟩ := exists_univariate_majorant_of_mvPolynomial p
  refine not_exists_two_var_poly_matching_extraction_bound
    ⟨q, fun s t hs ht N G M hbip hfree hM hcard ↦ ?_⟩
  rw [Nat.cast_add] at hcard
  exact hp s t hs ht N G M hbip hfree hM
    ((hq (s : ℝ) (t : ℝ) (Nat.cast_nonneg s) (Nat.cast_nonneg t)).trans hcard)

private lemma exists_pair_indepSets_no_common_of_iso {V W : Type*}
    {G : SimpleGraph V} {G₀ : SimpleGraph W} (e : G ≃g G₀)
    {s : ℕ} {I₁ I₂ : Set W}
    (hbic₀ : G₀.IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin s)))
    (hI₁ : G₀.IsIndepSet I₁) (hI₂ : G₀.IsIndepSet I₂)
    (hno : ¬ ∃ J : Set W, G₀.IsIndepSet J ∧ s ≤ (J ∩ I₁).ncard ∧ s ≤ (J ∩ I₂).ncard) :
    ∃ I : Fin 2 → Set V,
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin s)) ∧
      (∀ i, G.IsIndepSet (I i)) ∧
      (I 0).ncard = I₁.ncard ∧ (I 1).ncard = I₂.ncard ∧
      ¬ ∃ J : Set V, G.IsIndepSet J ∧ ∀ i : Fin 2, s ≤ (J ∩ I i).ncard := by
  refine ⟨![e ⁻¹' I₁, e ⁻¹' I₂], ?_, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.isInducedSubgraphFree_def] at hbic₀ ⊢
    rintro ⟨f⟩
    exact hbic₀ ⟨e.toEmbedding.comp f⟩
  · intro i
    fin_cases i
    · intro u hu v hv hne hadj
      exact hI₁ hu hv (fun h ↦ hne (e.injective h)) (e.map_adj_iff.mpr hadj)
    · intro u hu v hv hne hadj
      exact hI₂ hu hv (fun h ↦ hne (e.injective h)) (e.map_adj_iff.mpr hadj)
  · change (e.toEquiv ⁻¹' I₁).ncard = I₁.ncard
    rw [← e.toEquiv.image_symm_eq_preimage]
    exact Set.ncard_image_of_injective _ e.symm.injective
  · change (e.toEquiv ⁻¹' I₂).ncard = I₂.ncard
    rw [← e.toEquiv.image_symm_eq_preimage]
    exact Set.ncard_image_of_injective _ e.symm.injective
  · rintro ⟨J, hJ_ind, hJ_cap⟩
    refine hno ⟨e '' J, ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
      exact hJ_ind hu hv (fun h ↦ hne (congrArg e h)) (e.map_adj_iff.mp hadj)
    · have h0 := hJ_cap 0
      rw [Matrix.cons_val_zero, ← Set.ncard_image_of_injective (J ∩ e ⁻¹' I₁) e.injective,
        Set.image_inter_preimage] at h0
      exact h0
    · have h1 := hJ_cap 1
      rw [Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ← Set.ncard_image_of_injective (J ∩ e ⁻¹' I₂) e.injective,
        Set.image_inter_preimage] at h1
      exact h1

/-- Any valid threshold function `N(s, t, m)` for simultaneous extraction from two independent
sets in `K_{t, t}`-free graphs satisfies the exponential diagonal lower bound
`2 ^ (s / 6) < N(s, s, 2)` for all `s ≥ 21`. -/
theorem rpow_div_six_lt_extract_indep_diag.{u}
    {N : ℕ → ℕ → ℕ → ℕ}
    (hN : ∀ {s t : ℕ}, 1 ≤ t → ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
      ∀ (I : Fin 2 → Set V), (∀ i, G.IsIndepSet (I i)) →
        (∀ i, N s t 2 ≤ (I i).ncard) →
        ∃ J : Set V, G.IsIndepSet J ∧ ∀ i : Fin 2, s ≤ (J ∩ I i).ncard)
    {s : ℕ} (hs : 21 ≤ s) :
    (2 : ℝ) ^ ((s : ℝ) / 6) < (N s s 2 : ℝ) := by
  by_contra hle
  push Not at hle
  obtain ⟨n, G₀, I₁, I₂, hbic₀, hI₁, hI₂, hcard₁, hcard₂, hno⟩ :=
    exists_bicliqueFree_pair_indepSets_no_common_indepSet hs
  let G : SimpleGraph (ULift.{u} (Fin n ⊕ Fin n)) := G₀.comap Equiv.ulift
  let e : G ≃g G₀ := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  obtain ⟨I, hbic, hI_ind, hI0, hI1, hno'⟩ :=
    exists_pair_indepSets_no_common_of_iso e hbic₀ hI₁ hI₂ hno
  refine hno' (hN (by omega : 1 ≤ s) hbic I hI_ind fun i ↦ ?_)
  fin_cases i
  · exact Nat.cast_le.mp (hle.trans (hI0 ▸ hcard₁))
  · exact Nat.cast_le.mp (hle.trans (hI1 ▸ hcard₂))

/-- No polynomial in `s` bounds the diagonal threshold for extracting a joint independent set
intersecting each of two independent sets in at least `s` vertices inside a `K_{s, s}`-free
graph. -/
theorem not_exists_poly_extract_indep_diag_bound :
    ¬ ∃ p : Polynomial ℝ, ∀ (s : ℕ), 1 ≤ s →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (I : Fin 2 → Set (Fin n)),
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin s) (Fin s)) →
        (∀ i, G.IsIndepSet (I i)) →
        (∀ i, p.eval (s : ℝ) ≤ ((I i).ncard : ℝ)) →
        ∃ J : Set (Fin n), G.IsIndepSet J ∧ ∀ i : Fin 2, s ≤ (J ∩ I i).ncard := by
  rintro ⟨p, hp⟩
  let d := p.natDegree
  let S : ℝ := ∑ i ∈ Finset.range (d + 1), |p.coeff i|
  let C : ℝ := S * (6 : ℝ) ^ d + 1
  have hC_pos : 0 < C := by
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have htend := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have hev := (tendsto_order.mp htend).2 C⁻¹ (inv_pos.mpr hC_pos)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let m := max M 4
  have hm4 : 4 ≤ m := le_max_right M 4
  have hm_lt : (m : ℝ) ^ d / (2 : ℝ) ^ m < C⁻¹ := hM m (le_max_left M 4)
  let s := 6 * m
  have hs21 : 21 ≤ s := by omega
  obtain ⟨n, G₀, I₁, I₂, hbic₀, hI₁, hI₂, hcard₁, hcard₂, hno⟩ :=
    exists_bicliqueFree_pair_indepSets_no_common_indepSet hs21
  let eqv : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    (finSumFinEquiv.trans (finCongr (two_mul n).symm)).symm
  let G : SimpleGraph (Fin (2 * n)) := G₀.comap eqv
  let e : G ≃g G₀ := { toEquiv := eqv, map_rel_iff' := Iff.rfl }
  obtain ⟨I, hbic, hI_ind, hI0, hI1, hno'⟩ :=
    exists_pair_indepSets_no_common_of_iso e hbic₀ hI₁ hI₂ hno
  have hpeval : p.eval (s : ℝ) ≤ (2 : ℝ) ^ ((s : ℝ) / 6) := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    have hsum : p.eval (s : ℝ) ≤ S * (s : ℝ) ^ d := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) i)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 hi_le) (abs_nonneg _))
    have hm_bound : C * (m : ℝ) ^ d < (2 : ℝ) ^ m := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have h1 : (m : ℝ) ^ d < C⁻¹ * (2 : ℝ) ^ m := (div_lt_iff₀ h2pos).mp hm_lt
      calc
        C * (m : ℝ) ^ d < C * (C⁻¹ * (2 : ℝ) ^ m) := mul_lt_mul_of_pos_left h1 hC_pos
        _ = (2 : ℝ) ^ m := by field_simp
    have hcast_s : (s : ℝ) = 6 * (m : ℝ) := by exact_mod_cast (rfl : s = 6 * m)
    have hexp : (2 : ℝ) ^ ((s : ℝ) / 6) = (2 : ℝ) ^ m := by
      rw [hcast_s, show 6 * (m : ℝ) / 6 = (m : ℝ) by ring, Real.rpow_natCast]
    rw [hexp]
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ d := by positivity
    calc
      p.eval (s : ℝ) ≤ S * (6 * (m : ℝ)) ^ d := by rwa [← hcast_s]
      _ = (S * (6 : ℝ) ^ d) * (m : ℝ) ^ d := by rw [mul_pow]; ring
      _ ≤ C * (m : ℝ) ^ d := mul_le_mul_of_nonneg_right (by linarith) hm_nonneg
      _ ≤ (2 : ℝ) ^ m := hm_bound.le
  refine hno' (hp s (by omega) (2 * n) G I hbic hI_ind fun i ↦ ?_)
  fin_cases i
  · exact hpeval.trans (hI0 ▸ hcard₁)
  · exact hpeval.trans (hI1 ▸ hcard₂)

end Papers.arxiv_2511_03864
