module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev, Dima Grigoriev, and Edward
   A. Hirsch, "Tropical Proof Systems: Between R(CP) and Resolution", lipics-stacs-2025-8, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.8. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2025_8.PHPGadgets
public import CslibFrontier.Logics.Propositional.Pigeonhole
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Size MP-NSR Refutations of the Pigeonhole Principle

This module formalizes **Theorem 22** from Section 6.1 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):

* **Theorem 22 (treelike intermediate)** (`theorem22_php_treeMPPC`): for `1 ≤ n < m`, constructs
  a treelike `MP-PCR` derivation of `m ≤ n` (`C (ofRat m) ≤ C (ofRat n)`) from
  `cnfToI (CNF.pigeonhole m n) ∪ bool01Axioms`.
* **Theorem 22 (`MP-NSR` refutation)** (`theorem22_php_mpnsr_refutation`): for `n < m`,
  `CNF.pigeonhole m n` (under encoding `(I)`) admits an `MP-NSR` refutation of polynomial size
  in `m + n`, degree `O(m * n + m)`, and polynomial coefficient bit-sizes.
* **Source parameter typo check** (`theorem22_swapped_param_unsound`): when `m ≤ n` (the paper's
  swapped parameter condition `n > m`), `cnfToI (CNF.pigeonhole m n) ∪ bool01Axioms` admits a
  root over `ℚ_∞`.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section Theorem22

private theorem finset_univ_prod_eq_finRange {M : Type*} [CommMonoid M] (n : ℕ) (f : Fin n → M) :
    ∏ i : Fin n, f i = ((List.finRange n).map f).prod := by
  have h1 : (List.finRange n).toFinset = Finset.univ := by ext x; simp
  rw [Finset.prod_eq_multiset_prod, ← h1, List.toFinset_val,
    List.dedup_eq_self.2 (List.nodup_finRange n)]
  rfl

private theorem finset_prod_X_eq_monomial {V ι : Type*} (s : Finset ι) (f : ι → V) :
    (∏ i ∈ s, (X (f i) : TropPoly V)) = monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.C_1]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem finset_univ_sum_single_degTr {V ι : Type*} [Fintype ι] (f : ι → V) :
    (⟨0, ∑ i : ι, Finsupp.single (f i) 1⟩ : TropTerm V).degTr = Fintype.card ι := by
  classical
  simp only [TropTerm.degTr_def]
  have hgen : ∀ s : Finset ι,
      (∑ i ∈ s, Finsupp.single (f i) (1 : ℕ)).sum (fun _ e => e) = s.card := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem ha, add_comm]
  simpa using hgen Finset.univ

/-- Helper: treelike `MP-PCR` derivation of `(C (ofRat m), C (ofRat n))` for `PHP^m_n` with
`1 ≤ n < m` and explicit node/term/degree/coefficient bounds. -/
noncomputable def theorem22_php_treeMPPC {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    Σ' τ : TreeMPPC false
        (cnfToI (CNF.pigeonhole m n) ∪ bool01Axioms (Fin m × Fin n))
        (C (ofRat (m : ℚ)), C (ofRat (n : ℚ))),
      τ.numNodes ≤ 40 * n * (m + 1) ^ 4 + 20 * (m + n) + 20 ∧
      τ.totalTerms ≤ 120 * n * (m + 1) ^ 4 + 60 * (m + n) + 40 ∧
      τ.maxDeg ≤ m * n + m + 12 ∧
      τ.IntCoeffsLe (max m n) := by
  let S : Set (TropIneq (Literal (Fin m × Fin n))) :=
    cnfToI (CNF.pigeonhole m n) ∪ bool01Axioms (Fin m × Fin n)
  have hbool : bool01Axioms (Fin m × Fin n) ⊆ S := Set.subset_union_right
  have hm2 : 2 ≤ m := by omega
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let fin_tail : List (Fin m) := (List.finRange m).drop 2
  have hfin_eq : List.finRange m = i₀ :: i₁ :: fin_tail := by
    have h0 : (List.finRange m)[0]? = some i₀ := by
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp [i₀, List.getElem_finRange]
    have h1 : (List.finRange m)[1]? = some i₁ := by
      rw [List.getElem?_eq_getElem (by simp; omega)]
      simp [i₁, List.getElem_finRange]
    match hl : List.finRange m with
    | [] => have := congrArg List.length hl; simp at this; omega
    | [x] => have := congrArg List.length hl; simp at this; omega
    | x :: y :: zs =>
      have hx : x = i₀ := by rw [hl] at h0; simpa using h0
      have hy : y = i₁ := by rw [hl] at h1; simpa using h1
      subst hx; subst hy
      have hzs : zs = fin_tail := by simp [fin_tail, hl]
      subst hzs; rfl
  have hfin_len : fin_tail.length = m - 2 := by
    simp [fin_tail, List.length_drop, List.length_finRange]
  have hpair_fin : (List.finRange m).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simpa [List.getElem_finRange] using hab
  let holeDeriv (j : Fin n) :
      TreeMPPC false S (∏ i : Fin m, X ((i, j), true), C (ofRat 1)) := by
    let vs : List (Literal (Fin m × Fin n)) :=
      (List.finRange m).map fun i => ((i, j), true)
    have hpair_vs : vs.Pairwise (shortPairRel S) := by
      have hmap : vs.Pairwise (shortPairRel S) ↔
          (List.finRange m).Pairwise
            (fun i i' => shortPairRel S ((i, j), true) ((i', j), true)) :=
        List.pairwise_map
      rw [hmap]
      refine hpair_fin.imp fun {i i'} hii' => Set.mem_union_left _ ?_
      refine ⟨CNF.holeClause i i' j, CNF.mem_pigeonhole.2 (Or.inr ⟨i, i', j, hii', rfl⟩), ?_⟩
      simp [clauseToI_def, CNF.holeClause]; rfl
    have hvs_eq : vs = (((i₀, j), true) :: ((i₁, j), true) ::
        (fin_tail.map fun i => ((i, j), true))) := by
      simp [vs, hfin_eq]
    rw [hvs_eq] at hpair_vs
    let core := shortToLongCore (useRes := false) hbool ((i₀, j), true) ((i₁, j), true)
      (fin_tail.map fun i => ((i, j), true)) hpair_vs
    have hEq :
        ((((i₀, j), true) :: ((i₁, j), true) ::
          (fin_tail.map fun i => ((i, j), true))).map fun u =>
            (X u : TropPoly (Literal (Fin m × Fin n)))).prod =
        ∏ i : Fin m, X ((i, j), true) := by
      rw [finset_univ_prod_eq_finRange m (fun i => X ((i, j), true)), hfin_eq]
      simp only [List.map_cons, List.map_map]; rfl
    have hEqPair :
        (((((i₀, j), true) :: ((i₁, j), true) ::
          (fin_tail.map fun i => ((i, j), true))).map fun u => X u).prod,
         (C (ofRat 1) : TropPoly (Literal (Fin m × Fin n)))) =
        (∏ i : Fin m, X ((i, j), true), C (ofRat 1)) :=
      Prod.ext hEq rfl
    exact TreeMPPC.cast hEqPair core
  let holeItems : List (DerivedTermIneq false S) :=
    (List.finRange n).map fun j =>
      ⟨⟨0, ∑ i : Fin m, Finsupp.single ((i, j), true) 1⟩, TropTerm.const (1 : ℚ),
        (holeDeriv j).cast (by
          refine Prod.ext ?_ rfl
          have hto : (⟨0, ∑ i : Fin m, Finsupp.single ((i, j), true) 1⟩ :
              TropTerm (Literal (Fin m × Fin n))).toPoly =
              ∏ i : Fin m, X ((i, j), true) := by
            rw [finset_prod_X_eq_monomial (Finset.univ : Finset (Fin m)) (fun i => ((i, j), true)),
              TropTerm.toPoly_def, MinTropical.trop_zero]
          exact hto.symm)⟩
  let holeAll_raw := lemma18_derivedListProd holeItems
  have hhole_lhs : (prodTerm (holeItems.map DerivedTermIneq.lhs)).toPoly =
      ∏ j : Fin n, ∏ i : Fin m, (X ((i, j), true) : TropPoly (Literal (Fin m × Fin n))) := by
    have h1 : ∀ js : List (Fin n),
        (prodTerm (js.map fun j =>
          (⟨0, ∑ i : Fin m, Finsupp.single ((i, j), true) 1⟩ :
            TropTerm (Literal (Fin m × Fin n))))).toPoly =
        (js.map fun j => ∏ i : Fin m, (X ((i, j),
          true) : TropPoly (Literal (Fin m × Fin n)))).prod := by
      intro js
      induction js with
      | nil => simp [prodTerm_nil]
      | cons j rest ihj =>
        simp only [List.map_cons, prodTerm_cons, TropTerm.toPoly_mul, List.prod_cons, ihj]
        congr 1
        rw [finset_prod_X_eq_monomial (Finset.univ : Finset (Fin m)) (fun i => ((i, j), true)),
          TropTerm.toPoly_def, MinTropical.trop_zero]
    have hmap : holeItems.map DerivedTermIneq.lhs =
        (List.finRange n).map fun j => ⟨0, ∑ i : Fin m, Finsupp.single ((i, j), true) 1⟩ := by
      simp [holeItems]
    rw [hmap, h1, ← finset_univ_prod_eq_finRange]
  have hhole_rhs : (prodTerm (holeItems.map DerivedTermIneq.rhs)).toPoly =
      (C (ofRat (n : ℚ)) : TropPoly (Literal (Fin m × Fin n))) := by
    have hconst : ∀ js : List (Fin n),
        (prodTerm (js.map fun (_ : Fin n) =>
          (TropTerm.const (1 : ℚ) : TropTerm (Literal (Fin m × Fin n))))).toPoly =
        C (ofRat (js.length : ℚ)) := by
      intro js
      induction js with
      | nil => simp [prodTerm_nil, ofRat_zero]
      | cons _ rest ihj =>
        simp only [List.map_cons, prodTerm_cons, TropTerm.toPoly_mul, ihj, TropTerm.toPoly_const,
          ← MvPolynomial.C_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
        change C (ofRat 1 * ofRat (rest.length : ℚ)) = C (ofRat ((rest.length : ℚ) + 1))
        rw [← ofRat_add, add_comm]
    have hmap : holeItems.map DerivedTermIneq.rhs =
        (List.finRange n).map fun (_ : Fin n) =>
          (TropTerm.const (1 : ℚ) : TropTerm (Literal (Fin m × Fin n))) := by
      simp only [holeItems, List.map_map]; rfl
    rw [hmap]
    have heq := hconst (List.finRange n)
    rw [List.length_finRange] at heq
    exact heq
  let holeAll : TreeMPPC false S
      (∏ j : Fin n, ∏ i : Fin m, X ((i, j), true), C (ofRat (n : ℚ))) :=
    holeAll_raw.cast (Prod.ext hhole_lhs hhole_rhs)
  let pigeonItems : List (DerivedTermIneq false S) :=
    (List.finRange m).map fun i =>
      ⟨TropTerm.const (1 : ℚ), ⟨0, ∑ j : Fin n, Finsupp.single ((i, j), true) 1⟩,
        (TreeMPPC.ax (Set.mem_union_left _ ⟨CNF.pigeonClause n i,
          CNF.mem_pigeonhole.2 (Or.inl ⟨i, rfl⟩), rfl⟩) :
            TreeMPPC false S (clauseToI (CNF.pigeonClause n i))).cast (by
          refine Prod.ext rfl ?_
          simp only [clauseToI_def, CNF.pigeonClause, List.map_map]
          change ((List.finRange n).map fun j => (X ((i, j), true) :
            TropPoly (Literal (Fin m × Fin n)))).prod = _
          rw [← finset_univ_prod_eq_finRange n (fun j => X ((i, j), true)),
            finset_prod_X_eq_monomial (Finset.univ : Finset (Fin n)) (fun j => ((i, j), true)),
            TropTerm.toPoly_def, MinTropical.trop_zero])⟩
  let pigeonAll_raw := lemma18_derivedListProd pigeonItems
  have hpig_lhs : (prodTerm (pigeonItems.map DerivedTermIneq.lhs)).toPoly =
      (C (ofRat (m : ℚ)) : TropPoly (Literal (Fin m × Fin n))) := by
    have hconst : ∀ is : List (Fin m),
        (prodTerm (is.map fun (_ : Fin m) =>
          (TropTerm.const (1 : ℚ) : TropTerm (Literal (Fin m × Fin n))))).toPoly =
        C (ofRat (is.length : ℚ)) := by
      intro is
      induction is with
      | nil => simp [prodTerm_nil, ofRat_zero]
      | cons _ rest ihi =>
        simp only [List.map_cons, prodTerm_cons, TropTerm.toPoly_mul, ihi, TropTerm.toPoly_const,
          ← MvPolynomial.C_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
        change C (ofRat 1 * ofRat (rest.length : ℚ)) = C (ofRat ((rest.length : ℚ) + 1))
        rw [← ofRat_add, add_comm]
    have hmap : pigeonItems.map DerivedTermIneq.lhs =
        (List.finRange m).map fun (_ : Fin m) =>
          (TropTerm.const (1 : ℚ) : TropTerm (Literal (Fin m × Fin n))) := by
      simp only [pigeonItems, List.map_map]; rfl
    rw [hmap]
    have heq := hconst (List.finRange m)
    rw [List.length_finRange] at heq
    exact heq
  have hpig_rhs : (prodTerm (pigeonItems.map DerivedTermIneq.rhs)).toPoly =
      ∏ j : Fin n, ∏ i : Fin m, (X ((i, j), true) : TropPoly (Literal (Fin m × Fin n))) := by
    have h1 : ∀ is : List (Fin m),
        (prodTerm (is.map fun i =>
          (⟨0, ∑ j : Fin n, Finsupp.single ((i, j), true) 1⟩ :
            TropTerm (Literal (Fin m × Fin n))))).toPoly =
        (is.map fun i => ∏ j : Fin n, (X ((i, j),
          true) : TropPoly (Literal (Fin m × Fin n)))).prod := by
      intro is
      induction is with
      | nil => simp [prodTerm_nil]
      | cons i rest ihi =>
        simp only [List.map_cons, prodTerm_cons, TropTerm.toPoly_mul, List.prod_cons, ihi]
        congr 1
        rw [finset_prod_X_eq_monomial (Finset.univ : Finset (Fin n)) (fun j => ((i, j), true)),
          TropTerm.toPoly_def, MinTropical.trop_zero]
    have hmap : pigeonItems.map DerivedTermIneq.rhs =
        (List.finRange m).map fun i => ⟨0, ∑ j : Fin n, Finsupp.single ((i, j), true) 1⟩ := by
      simp [pigeonItems]
    rw [hmap, h1, ← finset_univ_prod_eq_finRange]
    exact Finset.prod_comm
  let pigeonAll : TreeMPPC false S
      (C (ofRat (m : ℚ)), ∏ j : Fin n, ∏ i : Fin m, X ((i, j), true)) :=
    pigeonAll_raw.cast (Prod.ext hpig_lhs hpig_rhs)
  let τ := TreeMPPC.trans pigeonAll holeAll
  have hhole_items : ∀ x ∈ holeItems,
      x.proof.numNodes ≤ 40 * m ^ 4 + 20 ∧ x.proof.totalTerms ≤ 120 * m ^ 4 + 40 ∧
      x.proof.maxDeg ≤ m + 8 ∧ x.proof.IntCoeffsLe 1 ∧
      (x.lhs.degTr ≤ m ∧ x.rhs.degTr ≤ m) ∧
      (∃ z : ℤ, x.lhs.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ 0) ∧
      (∃ z : ℤ, x.rhs.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ 1) := by
    intro x hx
    simp only [holeItems, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    have hmap : ((List.finRange m).map fun i => (((i, j), true) : Literal (Fin m × Fin n))).Pairwise
        (shortPairRel S) ↔
        (List.finRange m).Pairwise
          (fun i i' => shortPairRel S ((i, j), true) ((i', j), true)) :=
      List.pairwise_map
    have hp : (List.finRange m).Pairwise
        (fun i i' => shortPairRel S ((i, j), true) ((i', j), true)) :=
      hpair_fin.imp fun {i i'} hii' => by
        rw [shortPairRel_iff]
        refine Set.mem_union_left _ ⟨CNF.holeClause i i' j,
          CNF.mem_pigeonhole.2 (Or.inr ⟨i, i', j, hii', rfl⟩), ?_⟩
        simp [clauseToI_def, CNF.holeClause]; rfl
    have hstl := shortToLongCore_bounds (useRes := false) hbool ((i₀, j), true) ((i₁, j), true)
      (fin_tail.map fun i => ((i, j), true)) (by simpa [hfin_eq] using hmap.2 hp)
    have hlen_tail : (fin_tail.map fun i => (((i, j), true) : Literal (Fin m × Fin n))).length + 2 =
        m := by
      simp [hfin_len]; omega
    have hdeg_lhs : (⟨0, ∑ i : Fin m, Finsupp.single ((i, j), true) 1⟩ :
        TropTerm (Literal (Fin m × Fin n))).degTr ≤ m := by
      rw [finset_univ_sum_single_degTr]
      simp
    refine ⟨?_, ?_, ?_, ?_, ⟨hdeg_lhs, by simp [TropTerm.degTr_def, TropTerm.const_def]⟩,
      ⟨0, rfl, by simp⟩, ⟨1, rfl, by decide⟩⟩
    all_goals
      simp only [holeDeriv, TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
        TreeMPPC.intCoeffsLe_cast]
    · exact hstl.1.trans (by rw [hlen_tail])
    · exact hstl.2.1.trans (by rw [hlen_tail])
    · have hmax := hstl.2.2.1
      rw [List.length_map, hfin_len] at hmax
      omega
    · exact hstl.2.2.2
  have hhole_b := lemma18_derivedListProd_bounds holeItems
    (fun x hx => (hhole_items x hx).1)
    (fun x hx => (hhole_items x hx).2.1)
    (fun x hx => (hhole_items x hx).2.2.1)
    (fun x hx => (hhole_items x hx).2.2.2.1)
    (fun x hx => (hhole_items x hx).2.2.2.2.1)
    (fun x hx => (hhole_items x hx).2.2.2.2.2.1)
    (fun x hx => (hhole_items x hx).2.2.2.2.2.2)
  have hhole_len : holeItems.length = n := by simp [holeItems]
  rw [hhole_len] at hhole_b
  have hpig_items : ∀ x ∈ pigeonItems,
      x.proof.numNodes ≤ 1 ∧ x.proof.totalTerms ≤ 2 ∧
      x.proof.maxDeg ≤ n ∧ x.proof.IntCoeffsLe 1 ∧
      (x.lhs.degTr ≤ n ∧ x.rhs.degTr ≤ n) ∧
      (∃ z : ℤ, x.lhs.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ 1) ∧
      (∃ z : ℤ, x.rhs.coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ 0) := by
    intro x hx
    simp only [pigeonItems, List.mem_map, List.mem_finRange, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    have hdeg_rhs : (⟨0, ∑ j : Fin n, Finsupp.single ((i, j), true) 1⟩ :
        TropTerm (Literal (Fin m × Fin n))).degTr ≤ n := by
      rw [finset_univ_sum_single_degTr]; simp
    refine ⟨by simp, ?_, ?_, ?_,
      ⟨by simp [TropTerm.degTr_def, TropTerm.const_def], hdeg_rhs⟩, ⟨1, rfl, by decide⟩, ⟨0, rfl,
        by simp⟩⟩
    · simp only [TreeMPPC.totalTerms_cast, TreeMPPC.totalTerms_ax]
      have hn1 : numTerms (C (ofRat 1) : TropPoly (Literal (Fin m × Fin n))) ≤ 1 := by
        rw [numTerms_def, MvPolynomial.C_apply]; exact card_support_monomial_le_one _ _
      have hn2 : numTerms ((CNF.pigeonClause n i).map fun u =>
          (X u : TropPoly (Literal (Fin m × Fin n)))).prod ≤ 1 :=
        poly_prod_numTerms_le_one _ fun p hp => by
          rw [List.mem_map] at hp; obtain ⟨u, _, rfl⟩ := hp; exact ⟨u, rfl⟩
      simp only [clauseToI_def]
      omega
    · rw [TreeMPPC.maxDeg_cast, TreeMPPC.maxDeg_ax]
      simp only [clauseToI_def]
      have hd1 : degTr (C (ofRat 1) : TropPoly (Literal (Fin m × Fin n))) = 0 := by
        simp [degTr_def]
      have hd2 : degTr ((CNF.pigeonClause n i).map fun u =>
          (X u : TropPoly (Literal (Fin m × Fin n)))).prod ≤ n := by
        have := poly_prod_degTr_le ((CNF.pigeonClause n i).map fun u => X u) fun p hp => by
          rw [List.mem_map] at hp; obtain ⟨u, _, rfl⟩ := hp; exact ⟨u, rfl⟩
        simpa [CNF.length_pigeonClause] using this
      omega
    · rw [TreeMPPC.intCoeffsLe_cast]
      refine ⟨polyIntCoeffsLe_C_int 1 (by decide), ?_⟩
      simpa [clauseToI_def] using polyIntCoeffsLe_listProd_X 1 (CNF.pigeonClause n i)
  have hpig_b := lemma18_derivedListProd_bounds pigeonItems
    (fun x hx => (hpig_items x hx).1)
    (fun x hx => (hpig_items x hx).2.1)
    (fun x hx => (hpig_items x hx).2.2.1)
    (fun x hx => (hpig_items x hx).2.2.2.1)
    (fun x hx => (hpig_items x hx).2.2.2.2.1)
    (fun x hx => (hpig_items x hx).2.2.2.2.2.1)
    (fun x hx => (hpig_items x hx).2.2.2.2.2.2)
  have hpig_len : pigeonItems.length = m := by simp [pigeonItems]
  rw [hpig_len] at hpig_b
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · simp only [τ, TreeMPPC.numNodes_trans, holeAll, pigeonAll, TreeMPPC.numNodes_cast]
    have h1 := hpig_b.1; have h2 := hhole_b.1
    have hmul : m ^ 4 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ m) 4
    nlinarith
  · simp only [τ, TreeMPPC.totalTerms_trans, holeAll, pigeonAll, TreeMPPC.totalTerms_cast]
    have h1 := hpig_b.2.1; have h2 := hhole_b.2.1
    have hn_m : numTerms (C (ofRat (m : ℚ)) : TropPoly (Literal (Fin m × Fin n))) ≤ 1 := by
      rw [numTerms_def, MvPolynomial.C_apply]; exact card_support_monomial_le_one _ _
    have hn_n : numTerms (C (ofRat (n : ℚ)) : TropPoly (Literal (Fin m × Fin n))) ≤ 1 := by
      rw [numTerms_def, MvPolynomial.C_apply]; exact card_support_monomial_le_one _ _
    have hmul : m ^ 4 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ m) 4
    nlinarith
  · simp only [τ, TreeMPPC.maxDeg_trans, holeAll, pigeonAll, TreeMPPC.maxDeg_cast]
    have h1 := hpig_b.2.2.1; have h2 := hhole_b.2.2.1
    dsimp only [holeAll_raw, pigeonAll_raw]
    have hd_m : degTr (C (ofRat (m : ℚ)) : TropPoly (Literal (Fin m × Fin n))) = 0 := by
      simp [degTr_def]
    have hd_n : degTr (C (ofRat (n : ℚ)) : TropPoly (Literal (Fin m × Fin n))) = 0 := by
      simp [degTr_def]
    have hmn_comm : n * m = m * n := Nat.mul_comm n m
    omega
  · refine ⟨polyIntCoeffsLe_C_int m (le_max_left m n), polyIntCoeffsLe_C_int n (le_max_right m n),
      ?_, ?_⟩
    · rw [TreeMPPC.intCoeffsLe_cast]
      exact TreeMPPC.intCoeffsLe_mono
        (max_le (le_trans (by omega : 1 ≤ m) (le_max_left m n))
          (by simp only [Nat.add_zero, Nat.mul_one]; exact le_max_left m n))
        hpig_b.2.2.2
    · rw [TreeMPPC.intCoeffsLe_cast]
      exact TreeMPPC.intCoeffsLe_mono
        (max_le (le_trans (by omega : 1 ≤ m) (le_max_left m n))
          (by simp only [Nat.zero_add, Nat.mul_one]; exact le_max_right m n))
        hhole_b.2.2.2

/-- **Theorem 22 (`MP-NSR` refutations of `PHP^m_n`)**: for any `n < m`, `CNF.pigeonhole m n`
under the `{0, 1}` dual-variable encoding `(I)` admits an `MP-NSR` refutation of polynomial size
(in `m + n`), degree `≤ (40 * n * (m + 1) ^ 4 + 20 * (m + n) + 20) * (m * n + m + 12)`,
and polynomial rational coefficient bit-sizes. -/
theorem theorem22_php_mpnsr_refutation {m n : ℕ} (hnm : n < m) :
    ∃ comb : AlgCombination (Literal (Fin m × Fin n)),
      IsMPNSRefutation (cnfToI (CNF.pigeonhole m n) ∪ bool01Axioms (Fin m × Fin n)) comb ∧
      comb.size ≤ 160 * n * (m + 1) ^ 4 + 80 * (m + n) + 60 ∧
      (∀ s ∈ comb.steps,
        s.term.degTr ≤ (40 * n * (m + 1) ^ 4 + 20 * (m + n) + 20) * (m * n + m + 12) ∧
        degTr s.ineq.1 ≤ m * n + m + 12 ∧ degTr s.ineq.2 ≤ m * n + m + 12) ∧
      (∀ s ∈ comb.steps, ∀ c : ℚ, s.term.coeff = (c : WithTop ℚ) →
        ratBitSize c ≤
          (40 * n * (m + 1) ^ 4 + 20 * (m + n) + 20) * (4 * ((max m n).size + 1) + 8) +
          4 * ((max m n).size + 1) + 7) := by
  let S : Set (TropIneq (Literal (Fin m × Fin n))) :=
    cnfToI (CNF.pigeonhole m n) ∪ bool01Axioms (Fin m × Fin n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let i₀ : Fin m := ⟨0, hnm⟩
    have hax : ((C (ofRat (1 : ℚ)), (1 : TropPoly (Literal (Fin m × Fin 0)))) :
        TropIneq (Literal (Fin m × Fin 0))) ∈ S :=
      Set.mem_union_left _ ⟨CNF.pigeonClause 0 i₀,
        CNF.mem_pigeonhole.2 (Or.inl ⟨i₀, rfl⟩), by simp [clauseToI_def, CNF.pigeonClause]⟩
    let comb : AlgCombination (Literal (Fin m × Fin 0)) :=
      ⟨[⟨TropTerm.const 0, (C (ofRat 1), 1)⟩], by simp⟩
    refine ⟨comb, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro s hs
      simp only [comb, List.mem_singleton] at hs
      subst hs
      exact Or.inl (Or.inl hax)
    · rw [strictSucc_iff]
      intro mon hmon
      have hm0 : mon = 0 := Finset.mem_singleton.1 (by
        have h' : mon ∈ (C (ofRat (1 : ℚ)) : TropPoly (Literal (Fin m × Fin 0))).support := by
          simpa [comb, AlgCombination.lhs_def] using MvPolynomial.mem_support_iff.2 hmon
        rw [MvPolynomial.C_apply] at h'
        exact MvPolynomial.support_monomial_subset h')
      subst hm0
      simp only [comb, AlgCombination.lhs_def, AlgCombination.rhs_def, List.map_singleton,
        List.sum_singleton, TropTerm.toPoly_const_zero, one_mul, MvPolynomial.coeff_C,
        ↓reduceIte, MvPolynomial.coeff_one]
      rw [← ofRat_zero, ofRat_lt_ofRat]
      norm_num
    · simp only [comb, AlgCombination.rhs_def, List.map_singleton, List.sum_singleton,
        TropTerm.toPoly_const_zero, one_mul, MvPolynomial.support_one, Finset.mem_singleton]
    · simp only [comb, AlgCombination.size_def, List.length_singleton]
      omega
    · intro s hs
      simp only [comb, List.mem_singleton] at hs
      subst hs
      simp [TropTerm.degTr_def, TropTerm.const_def, degTr_def]
    · intro s hs c hc
      simp only [comb, List.mem_singleton] at hs
      subst hs
      have hc0 : c = 0 := WithTop.coe_inj.1 hc.symm
      subst hc0
      have h0_sz : ratBitSize (0 : ℚ) = 1 := by decide
      rw [h0_sz]
      omega
  · obtain ⟨τ, hN, hT, hD, hInt⟩ := theorem22_php_treeMPPC hn hnm
    have hbit := TreeMPPC.bitSizeLe_of_intCoeffsLe hInt
    have hsucc : strictSucc (C (ofRat (m : ℚ)) : TropPoly (Literal (Fin m × Fin n)))
        (C (ofRat (n : ℚ))) := by
      rw [strictSucc_iff]
      intro mon hmon
      have hm0 : mon = 0 := Finset.mem_singleton.1 (by
        have hsup := MvPolynomial.mem_support_iff.2 hmon
        rw [MvPolynomial.C_apply] at hsup
        exact MvPolynomial.support_monomial_subset hsup)
      subst hm0
      simp only [MvPolynomial.coeff_C, ↓reduceIte, ofRat_lt_ofRat]
      exact_mod_cast hnm
    have h0_mem : (0 : Literal (Fin m × Fin n) →₀ ℕ) ∈
        (C (ofRat (n : ℚ)) : TropPoly (Literal (Fin m × Fin n))).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C]
      simp [ofRat_ne_zero]
    obtain ⟨comb, href, hlen, hdeg, hcoeff⟩ :=
      theorem20_mpns_simulates_treeMPPC τ hbit hsucc h0_mem
    refine ⟨comb, href, by linarith, ?_, ?_⟩
    · intro s hs
      obtain ⟨h1, h2, h3⟩ := hdeg s hs
      have hmul : τ.numNodes * τ.maxDeg ≤
          (40 * n * (m + 1) ^ 4 + 20 * (m + n) + 20) * (m * n + m + 12) :=
        Nat.mul_le_mul hN hD
      exact ⟨h1.trans hmul, h2.trans hD, h3.trans hD⟩
    · intro s hs c hc
      have ht := hcoeff s hs c hc
      set B : ℕ := (max m n).size + 1
      have hsz1 : τ.numNodes.size ≤ τ.numNodes := Nat.size_le.2 Nat.lt_two_pow_self
      have hsz2 : (2 * τ.numNodes * 2 ^ (2 * B)).size ≤ 2 * τ.numNodes + 2 * B + 2 := by
        have hlt : 2 * τ.numNodes * 2 ^ (2 * B) < 2 ^ (2 * τ.numNodes + 2 * B + 2) := by
          have h1 : 2 * τ.numNodes < 2 ^ (2 * τ.numNodes + 2) :=
            Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
          calc 2 * τ.numNodes * 2 ^ (2 * B)
              < 2 ^ (2 * τ.numNodes + 2) * 2 ^ (2 * B) :=
                Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by decide) _)
            _ = 2 ^ (2 * τ.numNodes + 2 * B + 2) := by rw [← pow_add]; ring_nf
        exact Nat.size_le.2 hlt
      have hle_b : 2 * (τ.numNodes + 2 * τ.numNodes * B + 1 +
          τ.numNodes.size + (2 * τ.numNodes * 2 ^ (2 * B)).size) + 1 ≤
          (40 * n * (m + 1) ^ 4 + 20 * (m + n) + 20) * (4 * B + 8) + 4 * B + 7 := by
        have hN' : τ.numNodes ≤ 40 * n * (m + 1) ^ 4 + 20 * (m + n) + 20 := hN
        nlinarith
      exact ht.trans hle_b

/-- **Source parameter typo check for Theorem 22**: when `m ≤ n` (the paper writes `n > m`,
swapping `m` and `n`), `CNF.pigeonhole m n` is satisfiable, so `cnfToI (CNF.pigeonhole m n) ∪
bool01Axioms (Fin m × Fin n)` admits a root over `ℚ_∞`. -/
theorem theorem22_swapped_param_unsound (m n : ℕ) (hmn : m ≤ n) :
    ∃ x : Literal (Fin m × Fin n) → TropVal,
      ∀ I ∈ cnfToI (CNF.pigeonhole m n) ∪ bool01Axioms (Fin m × Fin n), IsRoot x I := by
  obtain ⟨σ, hσ⟩ := CNF.satisfiable_pigeonhole_iff.2 hmn
  refine ⟨bool01Eval σ, fun I hI => ?_⟩
  rcases hI with hI | hI
  · exact (isRoot_cnfToI_iff σ (CNF.pigeonhole m n)).2 hσ I hI
  · exact (isRoot_bool01Axioms_iff (bool01Eval σ)).2 ⟨σ, rfl⟩ I hI

end Theorem22

end Papers.lipics_stacs_2025_8
