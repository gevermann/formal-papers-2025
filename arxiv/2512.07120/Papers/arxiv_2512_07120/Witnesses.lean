module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Allagan, G. Morgan, S. Langley, R.
   Lopez-Bonilla, V. Deriglazov, "Chromatic Feature Vectors for 2-Trees: Exact Formulas for
   Partition Enumeration with Network Applications", arXiv:2512.07120,
   https://arxiv.org/abs/2512.07120. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07120.Classical
public import Papers.arxiv_2512_07120.Defs
public import Papers.arxiv_2512_07120.EarAttachment
public import Papers.arxiv_2512_07120.Fan
public import Papers.arxiv_2512_07120.FanClosedForms
public import Papers.arxiv_2512_07120.PathIndep
public import Papers.arxiv_2512_07120.Theta
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Section 1 Examples, Non-Isomorphic 2-Tree Counterexamples, and Witnesses (`arXiv:2512.07120`)

This module formalizes the concrete graph examples and non-completeness counterexamples from
Section 1 of `arXiv:2512.07120` (`main.tex:59–61`), together with joint-hypothesis non-vacuity
witnesses for the main theorems of the paper.

## Main definitions

* `modifiedFan6`, `modifiedFan7A`, `modifiedFan7B`: concrete `2`-trees on `6` and `7` vertices
  realizing the degree sequences `(4,4,3,3,2,2)`, `(5,4,3,3,3,2,2)`, and `(4,4,4,3,3,2,2)`.

## Main results

* `thetaGraph_five_fanGraph_five_distinguished`: $\mathcal{F}(\Theta_5) = [0, 9, 3, 1, 0]$ vs.
  $\mathcal{F}(\Phi_5) = [0, 8, 4, 0, 0]$ (`main.tex:61`), while both share the same classical
  chromatic polynomial and classical partition vector.
* `counterexample_non_complete_n6` & `counterexample_non_complete_n7`: explicit pairs of
  non-isomorphic `2`-trees on `6` and `7` vertices with distinct degree sequences sharing
  identical chromatic feature vectors `[0, 13, 11, 1, 0, 0]` and `[0, 21, 27, 5, 0, 0, 0]`
  (`main.tex:59`).
* `headline_nonvacuity_witness`: joint-hypothesis non-vacuity witness for the headline theorems.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_07120

/-! ### 1. Computable Evaluation Helpers for Concrete Graphs -/

section ConcreteHelpers

private lemma list_ofFn_chromaticFeatureVector_eq {V : Type*} [Finite V]
    (G : SimpleGraph V) (L : List ℕ) (hcard : Nat.card V = L.length)
    (h : ∀ k : ℕ, ∀ hk : k < L.length, bichromaticPartitionCount G (k + 1) = L[k]) :
    List.ofFn (chromaticFeatureVector G) = L := by
  refine List.ext_getElem (by rw [List.length_ofFn, hcard]) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn, chromaticFeatureVector_entry]
  exact h i hi2

private def isPathIndepBool (m : ℕ) (S : Finset (Fin m)) : Bool :=
  decide (∀ i : Fin m, i ∈ S → ∀ h : i.1 + 1 < m, (⟨i.1 + 1, h⟩ : Fin m) ∉ S)

private def complBlockCountComp (m : ℕ) (S : Finset (Fin m)) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦
    i ∉ S ∧ (i.1 = 0 ∨ ∃ h : 0 < i.1, (⟨i.1 - 1, by omega⟩ : Fin m) ∈ S)).card

private lemma isPathIndepSet_iff_bool {m : ℕ} {S : Finset (Fin m)} :
    IsPathIndepSet m S ↔ isPathIndepBool m S = true := by
  rw [isPathIndepSet_iff, isPathIndepBool, decide_eq_true_eq]

private lemma complBlockCount_eq_comp {m : ℕ} {S : Finset (Fin m)} :
    complBlockCount m S = complBlockCountComp m S := by
  rw [complBlockCount_eq_card_starts, complBlockCountComp]
  congr 1
  ext i
  rw [mem_complBlockStarts_iff, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

private lemma card_fan_filter_friends_comp {n k : ℕ} (hk : 2 ≤ k)
    (ψ : Finset (Fin (n - 1)) → Prop) [DecidablePred ψ]
    [DecidablePred fun P : Finpartition (Finset.univ : Finset (Option (Fin (n - 1)))) ↦
      IsBichromaticTrianglePartition (fanGraph n) P ∧ P.parts.card = k ∧ ψ (apexFriends n P)] :
    #{P : Finpartition (Finset.univ : Finset (Option (Fin (n - 1)))) |
        IsBichromaticTrianglePartition (fanGraph n) P ∧ P.parts.card = k ∧ ψ (apexFriends n P)} =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (n - 1)))).filter
          (fun S ↦ isPathIndepBool (n - 1) S = true ∧ ψ S),
        (complBlockCountComp (n - 1) S).stirlingSecond (k - 1) := by
  rw [card_bichromaticPartitions_fanGraph_filter_friends hk ψ]
  have hfilt : (Finset.univ : Finset (Finset (Fin (n - 1)))).filter
      (fun S ↦ IsPathIndepSet (n - 1) S ∧ ψ S) =
      (Finset.univ : Finset (Finset (Fin (n - 1)))).filter
        (fun S ↦ isPathIndepBool (n - 1) S = true ∧ ψ S) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPathIndepSet_iff_bool]
  rw [hfilt]
  refine Finset.sum_congr rfl fun S _ ↦ by rw [complBlockCount_eq_comp]

private lemma card_fan_filter_part_eq_zero {n : ℕ} (hn : 3 ≤ n)
    (Ppred : Finpartition (Finset.univ : Finset (Option (Fin (n - 1)))) → Prop)
    [DecidablePred Ppred] [DecidablePred (IsBichromaticTrianglePartition (fanGraph n))]
    {k : ℕ} (hk : k ≤ 1) :
    #{P : Finpartition (Finset.univ : Finset (Option (Fin (n - 1)))) |
        IsBichromaticTrianglePartition (fanGraph n) P ∧ P.parts.card = k ∧ Ppred P} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P _ ⟨hBP, hcard, _⟩
  have hle : #{P : Finpartition (Finset.univ : Finset (Option (Fin (n - 1)))) |
      IsBichromaticTrianglePartition (fanGraph n) P ∧ P.parts.card = k} ≠ 0 :=
    (Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBP, hcard⟩⟩).ne'
  rw [← bichromaticPartitionCount_eq_filter_card] at hle
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · rw [bichromaticPartitionCount_fanGraph hn 0] at hle; exact hle rfl
  · exact hle (bichromaticPartitionCount_fanGraph_one hn)

private lemma fibPolyEval_eval_succ (n : ℕ) (r : ℤ) :
    fibPolyEval (n + 2) r = fibPolyEval (n + 1) r + r * fibPolyEval n r :=
  fibPolyEval_add_two n r

private lemma fanPolyA_val_eq (m : ℕ) (r : ℤ) :
    fanPolyA m r = fibPolyEval m r + 2 * fibPolyEval (m - 1) r + fibPolyEval (m - 2) r :=
  fanPolyA_eq_fibPolyEval m r

end ConcreteHelpers

/-! ### 3. Section 1 Separation Example: $\Theta_5$ vs. $\Phi_5$ (`main.tex:61`) -/

section SeparationExample

/-- **Section 1 Example** (`main.tex:61`): $\mathcal{F}(\Theta_5) = [0, 9, 3, 1, 0]$. -/
theorem chromaticFeatureVector_thetaGraph_five :
    List.ofFn (chromaticFeatureVector (thetaGraph 5)) = [0, 9, 3, 1, 0] := by
  refine list_ofFn_chromaticFeatureVector_eq (thetaGraph 5) [0, 9, 3, 1, 0] ?_ ?_
  · rw [Nat.card_eq_fintype_card, card_thetaGraph_verts (by omega)]; rfl
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    · exact bichromaticPartitionCount_thetaGraph_one (by omega)
    · rw [bichromaticPartitionCount_thetaGraph_two (by omega)]; decide
    · rw [bichromaticPartitionCount_thetaGraph_ge_three (by omega)]; decide
    · rw [bichromaticPartitionCount_thetaGraph_ge_three (by omega)]; decide
    · exact bichromaticPartitionCount_thetaGraph_of_ge (by omega) le_rfl

/-- **Section 1 Example** (`main.tex:61`): $\mathcal{F}(\Phi_5) = [0, 8, 4, 0, 0]$. -/
theorem chromaticFeatureVector_fanGraph_five :
    List.ofFn (chromaticFeatureVector (fanGraph 5)) = [0, 8, 4, 0, 0] := by
  refine list_ofFn_chromaticFeatureVector_eq (fanGraph 5) [0, 8, 4, 0, 0] ?_ ?_
  · rw [Nat.card_eq_fintype_card, card_fanGraph_verts (by omega)]; rfl
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    · exact bichromaticPartitionCount_fanGraph_one (by omega)
    · rw [bichromaticPartitionCount_fanGraph_two (by omega)]; decide
    · rw [cor_fan_k3 (by omega)]; decide
    · have h4 := two_mul_bichromaticPartitionCount_fanGraph_four_int (n := 5) (by omega)
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one] at h4
      norm_num at h4
      change bichromaticPartitionCount (fanGraph 5) 4 = 0
      omega
    · exact bichromaticPartitionCount_fanGraph_of_ge (by omega) le_rfl

/-- **Section 1 Separation Theorem** (`main.tex:61`): $\Theta_5$ and $\Phi_5$ are both `2`-trees
on `5` vertices sharing the same classical chromatic polynomial $X(X - 1)(X - 2)^3$ and classical
partition vector, yet their bichromatic chromatic feature vectors differ (`[0, 9, 3, 1, 0]` vs.
`[0, 8, 4, 0, 0]`). -/
theorem thetaGraph_five_fanGraph_five_distinguished :
    (thetaGraph 5).IsTwoTree ∧ (fanGraph 5).IsTwoTree ∧
      classicalChromaticPolynomial (thetaGraph 5) = classicalChromaticPolynomial (fanGraph 5) ∧
      (∀ k, (thetaGraph 5).colorPartitionCount k = (fanGraph 5).colorPartitionCount k) ∧
      List.ofFn (chromaticFeatureVector (thetaGraph 5)) ≠
        List.ofFn (chromaticFeatureVector (fanGraph 5)) := by
  have hT : (thetaGraph 5).IsTwoTree := isTwoTree_thetaGraph (by omega)
  have hF : (fanGraph 5).IsTwoTree := isTwoTree_fanGraph (by omega)
  have hcard : Nat.card (Bool ⊕ Fin (5 - 2)) = Nat.card (Option (Fin (5 - 1))) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      card_thetaGraph_verts (by omega), card_fanGraph_verts (by omega)]
  have ⟨hpoly, hclass⟩ := classical_uniformity_of_isTwoTree hT hF hcard
  refine ⟨hT, hF, hpoly, hclass, ?_⟩
  rw [chromaticFeatureVector_thetaGraph_five, chromaticFeatureVector_fanGraph_five]
  decide

end SeparationExample

/-! ### 4. Section 1 Non-Isomorphic 2-Tree Counterexamples (`main.tex:59`) -/

section NonCompleteCounterexamples

/-- The modified fan graph on `6` vertices (`main.tex:59`) with degree sequence `(4,4,3,3,2,2)`,
constructed by attaching a degree-2 vertex to the edge `{v_1, v_2}` of $\Phi_5$. -/
def modifiedFan6 : SimpleGraph (Option (Option (Fin (5 - 1)))) :=
  attachEar (fanGraph 5) (some ⟨0, by decide⟩) (some ⟨1, by decide⟩)

/-- Adjacency characterization for `modifiedFan6`. -/
@[simp]
theorem modifiedFan6_adj {x y : Option (Option (Fin (5 - 1)))} :
    modifiedFan6.Adj x y ↔
      (attachEar (fanGraph 5) (some ⟨0, by decide⟩) (some ⟨1, by decide⟩)).Adj x y := by rfl

/-- Computable decidable adjacency for `modifiedFan6`. -/
instance instDecidableRelModifiedFan6Adj : DecidableRel modifiedFan6.Adj :=
  fun _ _ ↦ decidable_of_iff' _ modifiedFan6_adj

/-- The first `7`-vertex `2`-tree (`main.tex:59`) with degree sequence `(5,4,3,3,3,2,2)`,
constructed by attaching a degree-2 vertex to the edge `{v_1, v_2}` of $\Phi_6$. -/
def modifiedFan7A : SimpleGraph (Option (Option (Fin (6 - 1)))) :=
  attachEar (fanGraph 6) (some ⟨0, by decide⟩) (some ⟨1, by decide⟩)

/-- Adjacency characterization for `modifiedFan7A`. -/
@[simp]
theorem modifiedFan7A_adj {x y : Option (Option (Fin (6 - 1)))} :
    modifiedFan7A.Adj x y ↔
      (attachEar (fanGraph 6) (some ⟨0, by decide⟩) (some ⟨1, by decide⟩)).Adj x y := by rfl

/-- Computable decidable adjacency for `modifiedFan7A`. -/
instance instDecidableRelModifiedFan7AAdj : DecidableRel modifiedFan7A.Adj :=
  fun _ _ ↦ decidable_of_iff' _ modifiedFan7A_adj

/-- The second `7`-vertex `2`-tree (`main.tex:59`) with degree sequence `(4,4,4,3,3,2,2)`,
constructed by attaching a degree-2 vertex to the edge `{v_3, v_4}` of `modifiedFan6`. -/
def modifiedFan7B : SimpleGraph (Option (Option (Option (Fin (5 - 1))))) :=
  attachEar modifiedFan6 (some (some ⟨2, by decide⟩)) (some (some ⟨3, by decide⟩))

/-- Adjacency characterization for `modifiedFan7B`. -/
@[simp]
theorem modifiedFan7B_adj {x y : Option (Option (Option (Fin (5 - 1))))} :
    modifiedFan7B.Adj x y ↔
      (attachEar modifiedFan6 (some (some ⟨2, by decide⟩))
        (some (some ⟨3, by decide⟩))).Adj x y := by rfl

/-- Computable decidable adjacency for `modifiedFan7B`. -/
instance instDecidableRelModifiedFan7BAdj : DecidableRel modifiedFan7B.Adj :=
  fun _ _ ↦ decidable_of_iff' _ modifiedFan7B_adj

/-- `modifiedFan6` is a `2`-tree. -/
theorem isTwoTree_modifiedFan6 : modifiedFan6.IsTwoTree :=
  isTwoTree_attachEar (isTwoTree_fanGraph (by omega)) (by simp [pathGraph_adj])

/-- `modifiedFan7A` is a `2`-tree. -/
theorem isTwoTree_modifiedFan7A : modifiedFan7A.IsTwoTree :=
  isTwoTree_attachEar (isTwoTree_fanGraph (by omega)) (by simp [pathGraph_adj])

/-- `modifiedFan7B` is a `2`-tree. -/
theorem isTwoTree_modifiedFan7B : modifiedFan7B.IsTwoTree :=
  isTwoTree_attachEar isTwoTree_modifiedFan6 (by simp [pathGraph_adj])

private lemma fanGraph_six_degree_apex : (fanGraph 6).degree none = 5 := by
  have h : (fanGraph 6).neighborFinset none = Finset.univ.erase none := by
    ext x
    cases x <;> simp [SimpleGraph.mem_neighborFinset]
  rw [SimpleGraph.degree, h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    card_fanGraph_verts (by omega)]

private lemma modifiedFan6_degree_le_four (y : Option (Option (Fin (5 - 1)))) :
    modifiedFan6.degree y ≤ 4 := by
  have hdeg (z : Option (Option (Fin (5 - 1)))) :
      modifiedFan6.degree z = (Finset.univ.filter fun w ↦ modifiedFan6.Adj z w).card := by
    rw [SimpleGraph.degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg]
  cases y with
  | none =>
    have h : (Finset.univ.filter fun w ↦ modifiedFan6.Adj none w) =
        {some (some ⟨0, by decide⟩), some (some ⟨1, by decide⟩)} := by
      ext w
      cases w with
      | none => simp
      | some a =>
        cases a with
        | none => simp
        | some i => fin_cases i <;> simp
    rw [h]; decide
  | some a =>
    cases a with
    | none =>
      have h : (Finset.univ.filter fun w ↦ modifiedFan6.Adj (some none) w) =
          {some (some ⟨0, by decide⟩), some (some ⟨1, by decide⟩),
           some (some ⟨2, by decide⟩), some (some ⟨3, by decide⟩)} := by
        ext w
        cases w with
        | none => simp
        | some b =>
          cases b with
          | none => simp
          | some j => fin_cases j <;> simp
      rw [h]; decide
    | some i =>
      fin_cases i
      · have h : (Finset.univ.filter fun w ↦ modifiedFan6.Adj (some (some ⟨0, by decide⟩)) w) =
            {none, some none, some (some ⟨1, by decide⟩)} := by
          ext w
          cases w with
          | none => simp
          | some b =>
            cases b with
            | none => simp
            | some j => fin_cases j <;> simp [pathGraph_adj]
        rw [h]; decide
      · have h : (Finset.univ.filter fun w ↦ modifiedFan6.Adj (some (some ⟨1, by decide⟩)) w) =
            {none, some none, some (some ⟨0, by decide⟩), some (some ⟨2, by decide⟩)} := by
          ext w
          cases w with
          | none => simp
          | some b =>
            cases b with
            | none => simp
            | some j => fin_cases j <;> simp [pathGraph_adj]
        rw [h]; decide
      · have h : (Finset.univ.filter fun w ↦ modifiedFan6.Adj (some (some ⟨2, by decide⟩)) w) =
            {some none, some (some ⟨1, by decide⟩), some (some ⟨3, by decide⟩)} := by
          ext w
          cases w with
          | none => simp
          | some b =>
            cases b with
            | none => simp
            | some j => fin_cases j <;> simp [pathGraph_adj]
        rw [h]; decide
      · have h : (Finset.univ.filter fun w ↦ modifiedFan6.Adj (some (some ⟨3, by decide⟩)) w) =
            {some none, some (some ⟨2, by decide⟩)} := by
          ext w
          cases w with
          | none => simp
          | some b =>
            cases b with
            | none => simp
            | some j => fin_cases j <;> simp [pathGraph_adj]
        rw [h]; decide

/-- `fanGraph 6` and `modifiedFan6` are non-isomorphic (`fanGraph 6` has a vertex of degree `5`,
whereas `modifiedFan6` has maximum degree `4`). -/
theorem not_iso_fanGraph6_modifiedFan6 : IsEmpty (fanGraph 6 ≃g modifiedFan6) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : modifiedFan6.degree (e none) = 5 := by
    rw [e.degree_eq, fanGraph_six_degree_apex]
  have h2 := modifiedFan6_degree_le_four (e none)
  omega

private lemma modifiedFan7A_degree_apex : modifiedFan7A.degree (some none) = 5 := by
  have h : modifiedFan7A.neighborFinset (some none) =
      {some (some ⟨0, by decide⟩), some (some ⟨1, by decide⟩), some (some ⟨2, by decide⟩),
       some (some ⟨3, by decide⟩), some (some ⟨4, by decide⟩)} := by
    ext w
    cases w with
    | none => simp [SimpleGraph.mem_neighborFinset]
    | some a =>
      cases a with
      | none => simp [SimpleGraph.mem_neighborFinset]
      | some j => fin_cases j <;> simp [SimpleGraph.mem_neighborFinset]
  rw [SimpleGraph.degree, h]
  decide

private lemma modifiedFan7B_degree_le_four (y : Option (Option (Option (Fin (5 - 1))))) :
    modifiedFan7B.degree y ≤ 4 := by
  have hdeg (z : Option (Option (Option (Fin (5 - 1))))) :
      modifiedFan7B.degree z = (Finset.univ.filter fun w ↦ modifiedFan7B.Adj z w).card := by
    rw [SimpleGraph.degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg]
  cases y with
  | none =>
    have h : (Finset.univ.filter fun w ↦ modifiedFan7B.Adj none w) =
        {some (some (some ⟨2, by decide⟩)), some (some (some ⟨3, by decide⟩))} := by
      ext w
      cases w with
      | none => simp
      | some a =>
        cases a with
        | none => simp
        | some b =>
          cases b with
          | none => simp
          | some i => fin_cases i <;> simp
    rw [h]; decide
  | some a =>
    cases a with
    | none =>
      have h : (Finset.univ.filter fun w ↦ modifiedFan7B.Adj (some none) w) =
          {some (some (some ⟨0, by decide⟩)), some (some (some ⟨1, by decide⟩))} := by
        ext w
        cases w with
        | none => simp
        | some b =>
          cases b with
          | none => simp
          | some c =>
            cases c with
            | none => simp
            | some j => fin_cases j <;> simp
      rw [h]; decide
    | some b =>
      cases b with
      | none =>
        have h : (Finset.univ.filter fun w ↦ modifiedFan7B.Adj (some (some none)) w) =
            {some (some (some ⟨0, by decide⟩)), some (some (some ⟨1, by decide⟩)),
             some (some (some ⟨2, by decide⟩)), some (some (some ⟨3, by decide⟩))} := by
          ext w
          cases w with
          | none => simp
          | some c =>
            cases c with
            | none => simp
            | some d =>
              cases d with
              | none => simp
              | some j => fin_cases j <;> simp
        rw [h]; decide
      | some i =>
        fin_cases i
        · have h : (Finset.univ.filter fun w ↦
              modifiedFan7B.Adj (some (some (some ⟨0, by decide⟩))) w) =
              {some none, some (some none), some (some (some ⟨1, by decide⟩))} := by
            ext w
            cases w with
            | none => simp
            | some c =>
              cases c with
              | none => simp
              | some d =>
                cases d with
                | none => simp
                | some j => fin_cases j <;> simp [pathGraph_adj]
          rw [h]; decide
        · have h : (Finset.univ.filter fun w ↦
              modifiedFan7B.Adj (some (some (some ⟨1, by decide⟩))) w) =
              {some none, some (some none), some (some (some ⟨0, by decide⟩)),
               some (some (some ⟨2, by decide⟩))} := by
            ext w
            cases w with
            | none => simp
            | some c =>
              cases c with
              | none => simp
              | some d =>
                cases d with
                | none => simp
                | some j => fin_cases j <;> simp [pathGraph_adj]
          rw [h]; decide
        · have h : (Finset.univ.filter fun w ↦
              modifiedFan7B.Adj (some (some (some ⟨2, by decide⟩))) w) =
              {none, some (some none), some (some (some ⟨1, by decide⟩)),
               some (some (some ⟨3, by decide⟩))} := by
            ext w
            cases w with
            | none => simp
            | some c =>
              cases c with
              | none => simp
              | some d =>
                cases d with
                | none => simp
                | some j => fin_cases j <;> simp [pathGraph_adj]
          rw [h]; decide
        · have h : (Finset.univ.filter fun w ↦
              modifiedFan7B.Adj (some (some (some ⟨3, by decide⟩))) w) =
              {none, some (some none), some (some (some ⟨2, by decide⟩))} := by
            ext w
            cases w with
            | none => simp
            | some c =>
              cases c with
              | none => simp
              | some d =>
                cases d with
                | none => simp
                | some j => fin_cases j <;> simp [pathGraph_adj]
          rw [h]; decide

/-- `modifiedFan7A` and `modifiedFan7B` are non-isomorphic (`modifiedFan7A` has a vertex of
degree `5`, whereas `modifiedFan7B` has maximum degree `4`). -/
theorem not_iso_modifiedFan7A_modifiedFan7B : IsEmpty (modifiedFan7A ≃g modifiedFan7B) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : modifiedFan7B.degree (e (some none)) = 5 := by
    rw [e.degree_eq, modifiedFan7A_degree_apex]
  have h2 := modifiedFan7B_degree_le_four (e (some none))
  omega

/-- Chromatic feature vector of $\Phi_6$: $\mathcal{F}(\Phi_6) = [0, 13, 11, 1, 0, 0]$. -/
theorem chromaticFeatureVector_fanGraph_six :
    List.ofFn (chromaticFeatureVector (fanGraph 6)) = [0, 13, 11, 1, 0, 0] := by
  refine list_ofFn_chromaticFeatureVector_eq (fanGraph 6) [0, 13, 11, 1, 0, 0] ?_ ?_
  · rw [Nat.card_eq_fintype_card, card_fanGraph_verts (by omega)]; rfl
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    · exact bichromaticPartitionCount_fanGraph_one (by omega)
    · rw [bichromaticPartitionCount_fanGraph_two (by omega)]; decide
    · rw [cor_fan_k3 (by omega)]; decide
    · have h4 := two_mul_bichromaticPartitionCount_fanGraph_four_int (n := 6) (by omega)
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one] at h4
      norm_num at h4
      change bichromaticPartitionCount (fanGraph 6) 4 = 1
      omega
    · have h5 := six_mul_bichromaticPartitionCount_fanGraph_five_int (n := 6) (by omega)
      simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one] at h5
      norm_num at h5
      change bichromaticPartitionCount (fanGraph 6) 5 = 0
      omega
    · exact bichromaticPartitionCount_fanGraph_of_ge (by omega) le_rfl

private lemma fan5_filter_edge01_eq (k : ℕ) (hk : 2 ≤ k)
    [DecidablePred (IsBichromaticTrianglePartition (fanGraph 5))] :
    #{Q : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
        IsBichromaticTrianglePartition (fanGraph 5) Q ∧ Q.parts.card = k ∧
          Q.part (some ⟨0, by omega⟩) = Q.part (some ⟨1, by omega⟩)} =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (5 - 1)))).filter
          (fun S ↦ isPathIndepBool (5 - 1) S = true ∧
            ((⟨0, by omega⟩ : Fin 4) ∉ S ∧ (⟨1, by omega⟩ : Fin 4) ∉ S)),
        (complBlockCountComp (5 - 1) S).stirlingSecond (k - 1) := by
  have hfilt :
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))))).filter
          (fun Q ↦ IsBichromaticTrianglePartition (fanGraph 5) Q ∧ Q.parts.card = k ∧
            Q.part (some ⟨0, by omega⟩) = Q.part (some ⟨1, by omega⟩)) =
        (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))))).filter
          (fun Q ↦ IsBichromaticTrianglePartition (fanGraph 5) Q ∧ Q.parts.card = k ∧
            ((⟨0, by omega⟩ : Fin 4) ∉ apexFriends 5 Q ∧
              (⟨1, by omega⟩ : Fin 4) ∉ apexFriends 5 Q)) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hB, hc, h⟩ <;> refine ⟨hB, hc, ?_⟩
    · exact (fanGraph_part_adj_eq_iff hB ⟨0, by decide⟩ (by decide)).mp h
    · exact (fanGraph_part_adj_eq_iff hB ⟨0, by decide⟩ (by decide)).mpr h
  rw [hfilt]
  exact card_fan_filter_friends_comp (n := 5) (k := k) hk
    (fun S ↦ (⟨0, by omega⟩ : Fin 4) ∉ S ∧ (⟨1, by omega⟩ : Fin 4) ∉ S)

private lemma fan5_filter_edge01_ne (k : ℕ) (hk : 2 ≤ k)
    [DecidablePred (IsBichromaticTrianglePartition (fanGraph 5))] :
    #{Q : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
        IsBichromaticTrianglePartition (fanGraph 5) Q ∧ Q.parts.card = k ∧
          Q.part (some ⟨0, by omega⟩) ≠ Q.part (some ⟨1, by omega⟩)} =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (5 - 1)))).filter
          (fun S ↦ isPathIndepBool (5 - 1) S = true ∧
            ¬ ((⟨0, by omega⟩ : Fin 4) ∉ S ∧ (⟨1, by omega⟩ : Fin 4) ∉ S)),
        (complBlockCountComp (5 - 1) S).stirlingSecond (k - 1) := by
  have hfilt :
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))))).filter
          (fun Q ↦ IsBichromaticTrianglePartition (fanGraph 5) Q ∧ Q.parts.card = k ∧
            Q.part (some ⟨0, by omega⟩) ≠ Q.part (some ⟨1, by omega⟩)) =
        (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))))).filter
          (fun Q ↦ IsBichromaticTrianglePartition (fanGraph 5) Q ∧ Q.parts.card = k ∧
            ¬ ((⟨0, by omega⟩ : Fin 4) ∉ apexFriends 5 Q ∧
              (⟨1, by omega⟩ : Fin 4) ∉ apexFriends 5 Q)) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hB, hc, h⟩ <;> refine ⟨hB, hc, ?_⟩
    · exact fun h' ↦ h ((fanGraph_part_adj_eq_iff hB ⟨0, by decide⟩ (by decide)).mpr h')
    · exact fun h' ↦ h ((fanGraph_part_adj_eq_iff hB ⟨0, by decide⟩ (by decide)).mp h')
  rw [hfilt]
  exact card_fan_filter_friends_comp (n := 5) (k := k) hk
    (fun S ↦ ¬ ((⟨0, by omega⟩ : Fin 4) ∉ S ∧ (⟨1, by omega⟩ : Fin 4) ∉ S))

/-- Chromatic feature vector of `modifiedFan6`: `[0, 13, 11, 1, 0, 0]`. -/
theorem chromaticFeatureVector_modifiedFan6 :
    List.ofFn (chromaticFeatureVector modifiedFan6) = [0, 13, 11, 1, 0, 0] := by
  let _ : DecidablePred (IsBichromaticTrianglePartition (fanGraph 5)) := Classical.decPred _
  refine list_ofFn_chromaticFeatureVector_eq modifiedFan6 [0, 13, 11, 1, 0, 0] ?_ ?_
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, card_fanGraph_verts (by omega)]; rfl
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    · exact bichromaticPartitionCount_one_eq_zero_of_triangle
        (u := none) (v := some (some ⟨0, by omega⟩)) (w := some (some ⟨1, by omega⟩))
        (by simp) (by simp) (by simp [pathGraph_adj])
    · rw [modifiedFan6, bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        fan5_filter_edge01_ne 2 le_rfl, fan5_filter_edge01_eq 2 le_rfl,
        card_fan_filter_part_eq_zero (by omega) _ (by omega)]
      decide
    · rw [modifiedFan6, bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        fan5_filter_edge01_ne 3 (by omega), fan5_filter_edge01_eq 3 (by omega),
        fan5_filter_edge01_eq 2 (by omega)]
      decide
    · rw [modifiedFan6, bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        fan5_filter_edge01_ne 4 (by omega), fan5_filter_edge01_eq 4 (by omega),
        fan5_filter_edge01_eq 3 (by omega)]
      decide
    · rw [modifiedFan6, bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        fan5_filter_edge01_ne 5 (by omega), fan5_filter_edge01_eq 5 (by omega),
        fan5_filter_edge01_eq 4 (by omega)]
      decide
    · exact bichromaticPartitionCount_eq_zero_of_ge_card_of_triangle
        (u := none) (v := some (some ⟨0, by omega⟩)) (w := some (some ⟨1, by omega⟩))
        (by simp) (by simp) (by simp [pathGraph_adj])
        (by rw [Nat.card_eq_fintype_card, Fintype.card_option, card_fanGraph_verts (by omega)])

/-- **Section 1 Counterexample ($n = 6$)** (`main.tex:59`): `fanGraph 6` and `modifiedFan6` are
non-isomorphic `2`-trees on `6` vertices sharing the identical chromatic feature vector
`[0, 13, 11, 1, 0, 0]`. -/
theorem counterexample_non_complete_n6 :
    (fanGraph 6).IsTwoTree ∧ modifiedFan6.IsTwoTree ∧
      IsEmpty (fanGraph 6 ≃g modifiedFan6) ∧
      List.ofFn (chromaticFeatureVector (fanGraph 6)) = [0, 13, 11, 1, 0, 0] ∧
      List.ofFn (chromaticFeatureVector modifiedFan6) = [0, 13, 11, 1, 0, 0] :=
  ⟨isTwoTree_fanGraph (by omega), isTwoTree_modifiedFan6, not_iso_fanGraph6_modifiedFan6,
    chromaticFeatureVector_fanGraph_six, chromaticFeatureVector_modifiedFan6⟩

private lemma fan6_filter_edge01_eq (k : ℕ) (hk : 2 ≤ k)
    [DecidablePred (IsBichromaticTrianglePartition (fanGraph 6))] :
    #{Q : Finpartition (Finset.univ : Finset (Option (Fin (6 - 1)))) |
        IsBichromaticTrianglePartition (fanGraph 6) Q ∧ Q.parts.card = k ∧
          Q.part (some ⟨0, by omega⟩) = Q.part (some ⟨1, by omega⟩)} =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (6 - 1)))).filter
          (fun S ↦ isPathIndepBool (6 - 1) S = true ∧
            ((⟨0, by omega⟩ : Fin 5) ∉ S ∧ (⟨1, by omega⟩ : Fin 5) ∉ S)),
        (complBlockCountComp (6 - 1) S).stirlingSecond (k - 1) := by
  have hfilt :
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option (Fin (6 - 1)))))).filter
          (fun Q ↦ IsBichromaticTrianglePartition (fanGraph 6) Q ∧ Q.parts.card = k ∧
            Q.part (some ⟨0, by omega⟩) = Q.part (some ⟨1, by omega⟩)) =
        (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option (Fin (6 - 1)))))).filter
          (fun Q ↦ IsBichromaticTrianglePartition (fanGraph 6) Q ∧ Q.parts.card = k ∧
            ((⟨0, by omega⟩ : Fin 5) ∉ apexFriends 6 Q ∧
              (⟨1, by omega⟩ : Fin 5) ∉ apexFriends 6 Q)) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hB, hc, h⟩ <;> refine ⟨hB, hc, ?_⟩
    · exact (fanGraph_part_adj_eq_iff hB ⟨0, by decide⟩ (by decide)).mp h
    · exact (fanGraph_part_adj_eq_iff hB ⟨0, by decide⟩ (by decide)).mpr h
  rw [hfilt]
  exact card_fan_filter_friends_comp (n := 6) (k := k) hk
    (fun S ↦ (⟨0, by omega⟩ : Fin 5) ∉ S ∧ (⟨1, by omega⟩ : Fin 5) ∉ S)

private lemma fan6_filter_edge01_ne (k : ℕ) (hk : 2 ≤ k)
    [DecidablePred (IsBichromaticTrianglePartition (fanGraph 6))] :
    #{Q : Finpartition (Finset.univ : Finset (Option (Fin (6 - 1)))) |
        IsBichromaticTrianglePartition (fanGraph 6) Q ∧ Q.parts.card = k ∧
          Q.part (some ⟨0, by omega⟩) ≠ Q.part (some ⟨1, by omega⟩)} =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (6 - 1)))).filter
          (fun S ↦ isPathIndepBool (6 - 1) S = true ∧
            ¬ ((⟨0, by omega⟩ : Fin 5) ∉ S ∧ (⟨1, by omega⟩ : Fin 5) ∉ S)),
        (complBlockCountComp (6 - 1) S).stirlingSecond (k - 1) := by
  have hfilt :
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option (Fin (6 - 1)))))).filter
          (fun Q ↦ IsBichromaticTrianglePartition (fanGraph 6) Q ∧ Q.parts.card = k ∧
            Q.part (some ⟨0, by omega⟩) ≠ Q.part (some ⟨1, by omega⟩)) =
        (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option (Fin (6 - 1)))))).filter
          (fun Q ↦ IsBichromaticTrianglePartition (fanGraph 6) Q ∧ Q.parts.card = k ∧
            ¬ ((⟨0, by omega⟩ : Fin 5) ∉ apexFriends 6 Q ∧
              (⟨1, by omega⟩ : Fin 5) ∉ apexFriends 6 Q)) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hB, hc, h⟩ <;> refine ⟨hB, hc, ?_⟩
    · exact fun h' ↦ h ((fanGraph_part_adj_eq_iff hB ⟨0, by decide⟩ (by decide)).mpr h')
    · exact fun h' ↦ h ((fanGraph_part_adj_eq_iff hB ⟨0, by decide⟩ (by decide)).mp h')
  rw [hfilt]
  exact card_fan_filter_friends_comp (n := 6) (k := k) hk
    (fun S ↦ ¬ ((⟨0, by omega⟩ : Fin 5) ∉ S ∧ (⟨1, by omega⟩ : Fin 5) ∉ S))

/-- Chromatic feature vector of `modifiedFan7A`: `[0, 21, 27, 5, 0, 0, 0]`. -/
theorem chromaticFeatureVector_modifiedFan7A :
    List.ofFn (chromaticFeatureVector modifiedFan7A) = [0, 21, 27, 5, 0, 0, 0] := by
  let _ : DecidablePred (IsBichromaticTrianglePartition (fanGraph 6)) := Classical.decPred _
  refine list_ofFn_chromaticFeatureVector_eq modifiedFan7A [0, 21, 27, 5, 0, 0, 0] ?_ ?_
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, card_fanGraph_verts (by omega)]; rfl
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    · exact bichromaticPartitionCount_one_eq_zero_of_triangle
        (u := none) (v := some (some ⟨0, by omega⟩)) (w := some (some ⟨1, by omega⟩))
        (by simp) (by simp) (by simp [pathGraph_adj])
    · rw [modifiedFan7A, bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        fan6_filter_edge01_ne 2 le_rfl, fan6_filter_edge01_eq 2 le_rfl,
        card_fan_filter_part_eq_zero (by omega) _ (by omega)]
      decide
    · rw [modifiedFan7A, bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        fan6_filter_edge01_ne 3 (by omega), fan6_filter_edge01_eq 3 (by omega),
        fan6_filter_edge01_eq 2 (by omega)]
      decide
    · rw [modifiedFan7A, bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        fan6_filter_edge01_ne 4 (by omega), fan6_filter_edge01_eq 4 (by omega),
        fan6_filter_edge01_eq 3 (by omega)]
      decide
    · rw [modifiedFan7A, bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        fan6_filter_edge01_ne 5 (by omega), fan6_filter_edge01_eq 5 (by omega),
        fan6_filter_edge01_eq 4 (by omega)]
      decide
    · rw [modifiedFan7A, bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        fan6_filter_edge01_ne 6 (by omega), fan6_filter_edge01_eq 6 (by omega),
        fan6_filter_edge01_eq 5 (by omega)]
      decide
    · exact bichromaticPartitionCount_eq_zero_of_ge_card_of_triangle
        (u := none) (v := some (some ⟨0, by omega⟩)) (w := some (some ⟨1, by omega⟩))
        (by simp) (by simp) (by simp [pathGraph_adj])
        (by rw [Nat.card_eq_fintype_card, Fintype.card_option, card_fanGraph_verts (by omega)])

private lemma fan5_filter_both (k : ℕ) (hk : 2 ≤ k) (b23 b01 : Bool)
    [DecidablePred (IsBichromaticTrianglePartition (fanGraph 5))] :
    #{Q : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
        IsBichromaticTrianglePartition (fanGraph 5) Q ∧ Q.parts.card = k ∧
          (decide (Q.part (some ⟨2, by omega⟩) = Q.part (some ⟨3, by omega⟩)) = b23 ∧
           decide (Q.part (some ⟨0, by omega⟩) = Q.part (some ⟨1, by omega⟩)) = b01)} =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (5 - 1)))).filter
          (fun S ↦ isPathIndepBool (5 - 1) S = true ∧
            (decide ((⟨2, by omega⟩ : Fin 4) ∉ S ∧ (⟨3, by omega⟩ : Fin 4) ∉ S) = b23 ∧
             decide ((⟨0, by omega⟩ : Fin 4) ∉ S ∧ (⟨1, by omega⟩ : Fin 4) ∉ S) = b01)),
        (complBlockCountComp (5 - 1) S).stirlingSecond (k - 1) := by
  have hfilt :
      (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))))).filter
          (fun Q ↦ IsBichromaticTrianglePartition (fanGraph 5) Q ∧ Q.parts.card = k ∧
            (decide (Q.part (some ⟨2, by omega⟩) = Q.part (some ⟨3, by omega⟩)) = b23 ∧
             decide (Q.part (some ⟨0, by omega⟩) = Q.part (some ⟨1, by omega⟩)) = b01)) =
        (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))))).filter
          (fun Q ↦ IsBichromaticTrianglePartition (fanGraph 5) Q ∧ Q.parts.card = k ∧
            (decide ((⟨2, by omega⟩ : Fin 4) ∉ apexFriends 5 Q ∧
                (⟨3, by omega⟩ : Fin 4) ∉ apexFriends 5 Q) = b23 ∧
             decide ((⟨0, by omega⟩ : Fin 4) ∉ apexFriends 5 Q ∧
                (⟨1, by omega⟩ : Fin 4) ∉ apexFriends 5 Q) = b01)) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hB, hc, h1, h2⟩ <;> refine ⟨hB, hc, ?_, ?_⟩
    · rwa [← decide_eq_decide.mpr (fanGraph_part_adj_eq_iff hB ⟨2, by decide⟩ (by decide))]
    · rwa [← decide_eq_decide.mpr (fanGraph_part_adj_eq_iff hB ⟨0, by decide⟩ (by decide))]
    · rwa [decide_eq_decide.mpr (fanGraph_part_adj_eq_iff hB ⟨2, by decide⟩ (by decide))]
    · rwa [decide_eq_decide.mpr (fanGraph_part_adj_eq_iff hB ⟨0, by decide⟩ (by decide))]
  rw [hfilt]
  exact card_fan_filter_friends_comp (n := 5) (k := k) hk
    (fun S ↦ decide ((⟨2, by omega⟩ : Fin 4) ∉ S ∧ (⟨3, by omega⟩ : Fin 4) ∉ S) = b23 ∧
      decide ((⟨0, by omega⟩ : Fin 4) ∉ S ∧ (⟨1, by omega⟩ : Fin 4) ∉ S) = b01)

private lemma modFan6_filter_edge23 (k : ℕ) (hk : 1 ≤ k) (b23 : Bool)
    [DecidablePred (IsBichromaticTrianglePartition modifiedFan6)]
    [DecidablePred (IsBichromaticTrianglePartition (fanGraph 5))] :
    #{Q : Finpartition (Finset.univ : Finset (Option (Option (Fin (5 - 1))))) |
        IsBichromaticTrianglePartition modifiedFan6 Q ∧ Q.parts.card = k ∧
          decide (Q.part (some (some ⟨2, by omega⟩)) = Q.part (some (some ⟨3, by omega⟩))) = b23} =
      2 * #{R : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
            IsBichromaticTrianglePartition (fanGraph 5) R ∧ R.parts.card = k ∧
              (decide (R.part (some ⟨2, by omega⟩) = R.part (some ⟨3, by omega⟩)) = b23 ∧
               decide (R.part (some ⟨0, by omega⟩) = R.part (some ⟨1, by omega⟩)) = false)} +
      (k - 1) * #{R : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
            IsBichromaticTrianglePartition (fanGraph 5) R ∧ R.parts.card = k ∧
              (decide (R.part (some ⟨2, by omega⟩) = R.part (some ⟨3, by omega⟩)) = b23 ∧
               decide (R.part (some ⟨0, by omega⟩) = R.part (some ⟨1, by omega⟩)) = true)} +
      #{R : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
            IsBichromaticTrianglePartition (fanGraph 5) R ∧ R.parts.card = k - 1 ∧
              (decide (R.part (some ⟨2, by omega⟩) = R.part (some ⟨3, by omega⟩)) = b23 ∧
               decide (R.part (some ⟨0, by omega⟩) = R.part (some ⟨1, by omega⟩)) = true)} := by
  let _ : DecidablePred (IsBichromaticTrianglePartition
      (attachEar (fanGraph 5) (some (0 : Fin 4)) (some (1 : Fin 4)))) := Classical.decPred _
  let Ppred : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) → Prop :=
    fun R ↦ decide (R.part (some (2 : Fin 4)) = R.part (some (3 : Fin 4))) = b23
  have h1 := card_bichromaticPartitions_attachEar_filter (fanGraph 5)
    (u := some (0 : Fin 4)) (v := some (1 : Fin 4)) (by simp [pathGraph_adj]) Ppred hk
  have hlhs :
      (Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset (Option (Option (Fin 4)))) ↦
          IsBichromaticTrianglePartition modifiedFan6 Q ∧ Q.parts.card = k ∧
            decide (Q.part (some (some (2 : Fin 4))) =
              Q.part (some (some (3 : Fin 4)))) = b23) =
        Finset.univ.filter fun Q ↦
          IsBichromaticTrianglePartition
              (attachEar (fanGraph 5) (some (0 : Fin 4)) (some (1 : Fin 4))) Q ∧
            Q.parts.card = k ∧ Ppred (restrictEar Q) := by
    refine Finset.filter_congr fun Q _ ↦ ?_
    simp only [Ppred, modifiedFan6]
    rw [decide_eq_decide.mpr (restrictEar_part_eq_iff Q _ _)]
    exact Iff.rfl
  have hf1 :
      #{R : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
          IsBichromaticTrianglePartition (fanGraph 5) R ∧ R.parts.card = k ∧
            Ppred R ∧ R.part (some (0 : Fin 4)) ≠ R.part (some (1 : Fin 4))} =
        #{R : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
          IsBichromaticTrianglePartition (fanGraph 5) R ∧ R.parts.card = k ∧
            (Ppred R ∧
              decide (R.part (some (0 : Fin 4)) = R.part (some (1 : Fin 4))) = false)} :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by simp [decide_eq_false_iff_not])
  have hf2 :
      #{R : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
          IsBichromaticTrianglePartition (fanGraph 5) R ∧ R.parts.card = k ∧
            Ppred R ∧ R.part (some (0 : Fin 4)) = R.part (some (1 : Fin 4))} =
        #{R : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
          IsBichromaticTrianglePartition (fanGraph 5) R ∧ R.parts.card = k ∧
            (Ppred R ∧
              decide (R.part (some (0 : Fin 4)) = R.part (some (1 : Fin 4))) = true)} :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by simp [decide_eq_true_eq])
  have hf3 :
      #{R : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
          IsBichromaticTrianglePartition (fanGraph 5) R ∧ R.parts.card = k - 1 ∧
            Ppred R ∧ R.part (some (0 : Fin 4)) = R.part (some (1 : Fin 4))} =
        #{R : Finpartition (Finset.univ : Finset (Option (Fin (5 - 1)))) |
          IsBichromaticTrianglePartition (fanGraph 5) R ∧ R.parts.card = k - 1 ∧
            (Ppred R ∧
              decide (R.part (some (0 : Fin 4)) = R.part (some (1 : Fin 4))) = true)} :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by simp [decide_eq_true_eq])
  exact (congrArg Finset.card hlhs).trans (h1.trans (by rw [hf1, hf2, hf3]; rfl))

private lemma modFan6_filter_edge23_zero_of_one (b23 : Bool)
    [DecidablePred (IsBichromaticTrianglePartition modifiedFan6)] :
    #{Q : Finpartition (Finset.univ : Finset (Option (Option (Fin (5 - 1))))) |
        IsBichromaticTrianglePartition modifiedFan6 Q ∧ Q.parts.card = 1 ∧
          decide (Q.part (some (some ⟨2, by omega⟩)) =
            Q.part (some (some ⟨3, by omega⟩))) = b23} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro Q _ ⟨hB, hc, _⟩
  have hle : #{Q : Finpartition (Finset.univ : Finset (Option (Option (Fin (5 - 1))))) |
      IsBichromaticTrianglePartition modifiedFan6 Q ∧ Q.parts.card = 1} ≠ 0 :=
    (Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hc⟩⟩).ne'
  rw [← bichromaticPartitionCount_eq_filter_card] at hle
  exact hle (bichromaticPartitionCount_one_eq_zero_of_triangle
    (u := none) (v := some (some ⟨0, by omega⟩)) (w := some (some ⟨1, by omega⟩))
    (by simp) (by simp) (by simp [pathGraph_adj]))

private lemma modFan6_filter_edge23_val (k : ℕ) (hk : 2 ≤ k) (b23 : Bool)
    [DecidablePred (IsBichromaticTrianglePartition modifiedFan6)] :
    #{Q : Finpartition (Finset.univ : Finset (Option (Option (Fin (5 - 1))))) |
        IsBichromaticTrianglePartition modifiedFan6 Q ∧ Q.parts.card = k ∧
          decide (Q.part (some (some ⟨2, by omega⟩)) = Q.part (some (some ⟨3, by omega⟩))) = b23} =
      2 * (∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter
            (fun S ↦ isPathIndepBool 4 S = true ∧
              (decide ((⟨2, by omega⟩ : Fin 4) ∉ S ∧ (⟨3, by omega⟩ : Fin 4) ∉ S) = b23 ∧
               decide ((⟨0, by omega⟩ : Fin 4) ∉ S ∧ (⟨1, by omega⟩ : Fin 4) ∉ S) = false)),
            (complBlockCountComp 4 S).stirlingSecond (k - 1)) +
      (k - 1) * (∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter
            (fun S ↦ isPathIndepBool 4 S = true ∧
              (decide ((⟨2, by omega⟩ : Fin 4) ∉ S ∧ (⟨3, by omega⟩ : Fin 4) ∉ S) = b23 ∧
               decide ((⟨0, by omega⟩ : Fin 4) ∉ S ∧ (⟨1, by omega⟩ : Fin 4) ∉ S) = true)),
            (complBlockCountComp 4 S).stirlingSecond (k - 1)) +
      (if k = 2 then 0 else
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter
            (fun S ↦ isPathIndepBool 4 S = true ∧
              (decide ((⟨2, by omega⟩ : Fin 4) ∉ S ∧ (⟨3, by omega⟩ : Fin 4) ∉ S) = b23 ∧
               decide ((⟨0, by omega⟩ : Fin 4) ∉ S ∧ (⟨1, by omega⟩ : Fin 4) ∉ S) = true)),
          (complBlockCountComp 4 S).stirlingSecond (k - 2)) := by
  let _ : DecidablePred (IsBichromaticTrianglePartition (fanGraph 5)) := Classical.decPred _
  rw [modFan6_filter_edge23 k (by omega) b23, fan5_filter_both k hk b23 false,
    fan5_filter_both k hk b23 true]
  split_ifs with hk2
  · subst hk2
    rw [card_fan_filter_part_eq_zero (by omega) _ (by omega)]
  · rw [fan5_filter_both (k - 1) (by omega) b23 true, show k - 1 - 1 = k - 2 by omega]

/-- Chromatic feature vector of `modifiedFan7B`: `[0, 21, 27, 5, 0, 0, 0]`. -/
theorem chromaticFeatureVector_modifiedFan7B :
    List.ofFn (chromaticFeatureVector modifiedFan7B) = [0, 21, 27, 5, 0, 0, 0] := by
  let _ : DecidablePred (IsBichromaticTrianglePartition modifiedFan6) := Classical.decPred _
  have hconv_eq (k : ℕ) :
      #{Q : Finpartition (Finset.univ : Finset (Option (Option (Fin 4)))) |
          IsBichromaticTrianglePartition modifiedFan6 Q ∧ Q.parts.card = k ∧
            Q.part (some (some ⟨2, by omega⟩)) = Q.part (some (some ⟨3, by omega⟩))} =
        #{Q : Finpartition (Finset.univ : Finset (Option (Option (Fin 4)))) |
          IsBichromaticTrianglePartition modifiedFan6 Q ∧ Q.parts.card = k ∧
            decide (Q.part (some (some ⟨2, by omega⟩)) =
              Q.part (some (some ⟨3, by omega⟩))) = true} :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by simp [decide_eq_true_eq])
  have hconv_ne (k : ℕ) :
      #{Q : Finpartition (Finset.univ : Finset (Option (Option (Fin 4)))) |
          IsBichromaticTrianglePartition modifiedFan6 Q ∧ Q.parts.card = k ∧
            Q.part (some (some ⟨2, by omega⟩)) ≠ Q.part (some (some ⟨3, by omega⟩))} =
        #{Q : Finpartition (Finset.univ : Finset (Option (Option (Fin 4)))) |
          IsBichromaticTrianglePartition modifiedFan6 Q ∧ Q.parts.card = k ∧
            decide (Q.part (some (some ⟨2, by omega⟩)) =
              Q.part (some (some ⟨3, by omega⟩))) = false} :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by simp [decide_eq_false_iff_not])
  refine list_ofFn_chromaticFeatureVector_eq modifiedFan7B [0, 21, 27, 5, 0, 0, 0] ?_ ?_
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_option,
      card_fanGraph_verts (by omega)]; rfl
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    · exact bichromaticPartitionCount_one_eq_zero_of_triangle
        (u := none) (v := some (some (some ⟨2, by omega⟩)))
        (w := some (some (some ⟨3, by omega⟩)))
        (by simp) (by simp) (by simp [pathGraph_adj])
    · rw [modifiedFan7B,
        bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        hconv_ne 2, hconv_eq 2, hconv_eq 1,
        modFan6_filter_edge23_val 2 le_rfl false, modFan6_filter_edge23_val 2 le_rfl true,
        modFan6_filter_edge23_zero_of_one true]
      decide
    · rw [modifiedFan7B,
        bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        hconv_ne 3, hconv_eq 3, hconv_eq 2,
        modFan6_filter_edge23_val 3 (by omega) false, modFan6_filter_edge23_val 3 (by omega) true,
        modFan6_filter_edge23_val 2 le_rfl true]
      decide
    · rw [modifiedFan7B,
        bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        hconv_ne 4, hconv_eq 4, hconv_eq 3,
        modFan6_filter_edge23_val 4 (by omega) false, modFan6_filter_edge23_val 4 (by omega) true,
        modFan6_filter_edge23_val 3 (by omega) true]
      decide
    · rw [modifiedFan7B,
        bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        hconv_ne 5, hconv_eq 5, hconv_eq 4,
        modFan6_filter_edge23_val 5 (by omega) false, modFan6_filter_edge23_val 5 (by omega) true,
        modFan6_filter_edge23_val 4 (by omega) true]
      decide
    · rw [modifiedFan7B,
        bichromaticPartitionCount_attachEar _ (by simp [pathGraph_adj]) (by omega),
        hconv_ne 6, hconv_eq 6, hconv_eq 5,
        modFan6_filter_edge23_val 6 (by omega) false, modFan6_filter_edge23_val 6 (by omega) true,
        modFan6_filter_edge23_val 5 (by omega) true]
      decide
    · exact bichromaticPartitionCount_eq_zero_of_ge_card_of_triangle
        (u := none) (v := some (some (some ⟨2, by omega⟩)))
        (w := some (some (some ⟨3, by omega⟩)))
        (by simp) (by simp) (by simp [pathGraph_adj])
        (by rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_option,
          card_fanGraph_verts (by omega)])

/-- **Section 1 Counterexample ($n = 7$)** (`main.tex:59`): `modifiedFan7A` and `modifiedFan7B` are
non-isomorphic `2`-trees on `7` vertices sharing the identical chromatic feature vector
`[0, 21, 27, 5, 0, 0, 0]`. -/
theorem counterexample_non_complete_n7 :
    modifiedFan7A.IsTwoTree ∧ modifiedFan7B.IsTwoTree ∧
      IsEmpty (modifiedFan7A ≃g modifiedFan7B) ∧
      List.ofFn (chromaticFeatureVector modifiedFan7A) = [0, 21, 27, 5, 0, 0, 0] ∧
      List.ofFn (chromaticFeatureVector modifiedFan7B) = [0, 21, 27, 5, 0, 0, 0] :=
  ⟨isTwoTree_modifiedFan7A, isTwoTree_modifiedFan7B, not_iso_modifiedFan7A_modifiedFan7B,
    chromaticFeatureVector_modifiedFan7A, chromaticFeatureVector_modifiedFan7B⟩

end NonCompleteCounterexamples

/-! ### 5. Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint-hypothesis non-vacuity witness demonstrating non-degenerate `2`-trees (`n = 5, 6, 8`)
with positive bichromatic partition counts across `k = 2, 3, 4, 5` and non-trivial evaluation of
the bichromatic coloring polynomial. -/
theorem headline_nonvacuity_witness :
    (thetaGraph 5).IsTwoTree ∧
      (fanGraph 6).IsTwoTree ∧
      (fanGraph 8).IsTwoTree ∧
      0 < bichromaticPartitionCount (thetaGraph 5) 4 ∧
      0 < bichromaticPartitionCount (fanGraph 6) 4 ∧
      0 < bichromaticPartitionCount (fanGraph 8) 5 ∧
      0 < bichromaticColoringCount (fanGraph 5) 3 := by
  have hT5 : 0 < bichromaticPartitionCount (thetaGraph 5) 4 := by
    rw [bichromaticPartitionCount_thetaGraph_ge_three (by omega)]; decide
  have hF6 : 0 < bichromaticPartitionCount (fanGraph 6) 4 := by
    have h := two_mul_bichromaticPartitionCount_fanGraph_four_int (n := 6) (by omega)
    simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one] at h
    norm_num at h
    omega
  have hF8 : 0 < bichromaticPartitionCount (fanGraph 8) 5 := by
    have h := six_mul_bichromaticPartitionCount_fanGraph_five_int (n := 8) (by omega)
    simp only [fanPolyA_val_eq, fibPolyEval_eval_succ, fibPolyEval_zero, fibPolyEval_one] at h
    norm_num at h
    omega
  have hC5 : 0 < bichromaticColoringCount (fanGraph 5) 3 := by
    rw [bichromaticColoringCount_eq_sum_descFactorial, Nat.card_eq_fintype_card,
      card_fanGraph_verts (by omega)]
    have h2 : 2 ∈ Finset.Icc 1 5 := by decide
    have hle : bichromaticPartitionCount (fanGraph 5) 2 * (3).descFactorial 2 ≤
        ∑ j ∈ Finset.Icc 1 5, bichromaticPartitionCount (fanGraph 5) j * (3).descFactorial j :=
      Finset.single_le_sum (f := fun j ↦ bichromaticPartitionCount (fanGraph 5) j *
        (3).descFactorial j) (fun _ _ ↦ Nat.zero_le _) h2
    rw [bichromaticPartitionCount_fanGraph_two (by omega)] at hle
    have hpos : 0 < Nat.fib (5 + 1) * (3).descFactorial 2 := by decide
    omega
  exact ⟨isTwoTree_thetaGraph (by omega), isTwoTree_fanGraph (by omega),
    isTwoTree_fanGraph (by omega), hT5, hF6, hF8, hC5⟩

end NonVacuity

end Papers.arxiv_2512_07120
