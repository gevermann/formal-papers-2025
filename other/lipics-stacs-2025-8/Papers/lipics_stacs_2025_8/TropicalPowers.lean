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

public import Papers.lipics_stacs_2025_8.TropicalBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tropical Powers (Lemma 19) and Equivalence of Clause Encodings

This module formalizes **Lemma 19** from Section 5 and the encoding equivalence from Section 4.4 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):

* **Lemma 19** (`lemma19_eq2`, `lemma19_eq3`, `lemma19_eq4`, `lemma19_eq4_symm`): treelike
  `MP-PCR` derivations of `x^b ⊙ \bar{x}^b ≤ b`, `b ≤ x^b ⊙ \bar{x}^b` (`O(b)` terms, coefficients
  in `[0, b]`), and `x^b ⊕ \bar{x}^i ≤ 0` for `1 ≤ i ≤ b` (`O(b^3)` terms, zero finite
  coefficients).
* **Section 4.4 Equivalence of encodings**: polynomial-size treelike `MP-PCR` translations
  `clauseDToI` (`(D) → (I)`) and `clauseIToD` (`(I) → (D)` for nonempty clauses).
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section Lemma19

theorem bool01_add_coeffsIn {V : Type*} (l : Literal V) :
    ∀ m ∈ (X l + X l.negate : TropPoly (Literal V)).support,
      ∃ q : ℚ, (X l + X l.negate : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 := by
  have hx : ∀ u : Literal V, ∀ m ∈ (X u : TropPoly (Literal V)).support,
      ∃ q : ℚ, (X u : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 := by
    intro u m hm
    rw [← TropTerm.toPoly_var] at hm ⊢
    exact term_toPoly_coeffsIn (TropTerm.var u) (fun q hq => by
      have : q = 0 := WithTop.coe_inj.1 hq.symm
      subst this; exact ⟨le_rfl, le_rfl⟩) m hm
  exact add_coeff_bounds (hx l) (hx l.negate)

theorem bool01_pow_coeffsIn {V : Type*} (l : Literal V) (k : ℕ) :
    ∀ m ∈ (X l ^ k : TropPoly (Literal V)).support,
      ∃ q : ℚ, (X l ^ k : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 := by
  induction k with
  | zero =>
    intro m hm
    exact ⟨0, by simpa using coeff_one_eq_ofRat m hm, le_rfl, le_rfl⟩
  | succ k ih =>
    rw [pow_succ', ← TropTerm.toPoly_var]
    exact poly_mul_term_coeffsIn (TropTerm.var l) (X l ^ k) rfl ih (by norm_num) (by norm_num)

theorem bool01_pow_degTr {V : Type*} (l : Literal V) (k : ℕ) :
    degTr (X l ^ k : TropPoly (Literal V)) ≤ k := by
  induction k with
  | zero => simp [degTr_def]
  | succ k ih =>
    rw [pow_succ', degTr_def]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hv : (X l : TropPoly (Literal V)).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ (1 : TropVal)).trans_eq (by simp)
    have ih' : (X l ^ k : TropPoly (Literal V)).totalDegree ≤ k := ih
    omega

theorem bool01_pow_numTerms {V : Type*} (l : Literal V) (k : ℕ) :
    numTerms (X l ^ k : TropPoly (Literal V)) ≤ 1 := by
  induction k with
  | zero =>
    rw [pow_zero, numTerms_def, ← MvPolynomial.C_1, MvPolynomial.C_apply]
    exact card_support_monomial_le_one _ _
  | succ k ih =>
    rw [pow_succ', ← TropTerm.toPoly_var]
    exact (poly_mul_term_numTerms_le _ _).trans ih

/-- **Lemma 19, inequality (2)**: `x^b ⊙ \bar{x}^b ≤ b` in treelike `MP-PCR` with `O(b)` nodes
and terms, tropical degree `2b`, and coefficients in `[0, b]`. -/
@[expose] noncomputable def lemma19_eq2 {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b : ℕ) :
    TreeMPPC useRes S (X l ^ b * X l.negate ^ b, C (ofRat b)) := by
  let t₁ : TropTerm (Literal V) := (TropTerm.var l).mul (TropTerm.var l.negate)
  let t₂ : TropTerm (Literal V) := TropTerm.const (1 : ℚ)
  let ps := List.replicate b (t₁, t₂)
  have hmem : ∀ ab ∈ ps, (ab.1.toPoly, ab.2.toPoly) ∈ S := by
    intro ab hab
    obtain rfl := List.eq_of_mem_replicate hab
    have heq : (t₁.toPoly, t₂.toPoly) = (X l * X l.negate, C (ofRat 1)) := by
      simp [t₁, t₂, TropTerm.toPoly_mul, TropTerm.toPoly_var, TropTerm.toPoly_const, ofRat_def]
    rw [heq]
    exact hbool (mem_bool01Axioms_mul_le l)
  have hcast : ((ps.map fun p => p.1.toPoly).prod, (ps.map fun p => p.2.toPoly).prod) =
      (X l ^ b * X l.negate ^ b, C (ofRat b)) := by
    simp only [ps, List.map_replicate, List.prod_replicate, t₁, t₂, TropTerm.toPoly_mul,
      TropTerm.toPoly_var, TropTerm.toPoly_const, mul_pow]
    congr 1
    clear hmem ps
    induction b with
    | zero => simp [ofRat_zero]
    | succ k ih =>
      rw [pow_succ, ih, ← C_mul]
      change C (ofRat k * ofRat 1) = C (ofRat ↑(k + 1))
      rw [← ofRat_add, Nat.cast_add, Nat.cast_one]
  exact (lemma18_treeProd ps hmem).cast hcast

theorem lemma19_eq2_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq (Literal V))}
    (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b : ℕ) :
    (lemma19_eq2 (useRes := useRes) hbool l b).numNodes ≤ 4 * b + 1 ∧
    (lemma19_eq2 (useRes := useRes) hbool l b).totalTerms ≤ 8 * b + 2 ∧
    (lemma19_eq2 (useRes := useRes) hbool l b).maxDeg ≤ 2 * b ∧
    (lemma19_eq2 (useRes := useRes) hbool l b).CoeffsIn 0 b := by
  unfold lemma19_eq2
  simp only [TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
    TreeMPPC.coeffsIn_cast]
  have hb := lemma18_treeProd_bounds (useRes := useRes) (S := S)
    (List.replicate b ((TropTerm.var l).mul (TropTerm.var l.negate), TropTerm.const (1 : ℚ)))
    (fun ab hab => by
      obtain rfl := List.eq_of_mem_replicate hab
      have heq : (((TropTerm.var l).mul (TropTerm.var l.negate)).toPoly,
          (TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly) =
          (X l * X l.negate, C (ofRat 1)) := by
        simp [TropTerm.toPoly_mul, TropTerm.toPoly_var, TropTerm.toPoly_const, ofRat_def]
      rw [heq]
      exact hbool (mem_bool01Axioms_mul_le l))
    (d := 2) (lo := 0) (hi := 1) le_rfl (by norm_num)
    (fun ab hab => by
      obtain rfl := List.eq_of_mem_replicate hab
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [tropTerm_mul_degTr]
        have h1 : (TropTerm.var l : TropTerm (Literal V)).degTr ≤ 1 := by
          simp [TropTerm.degTr_def, TropTerm.var_def]
        have h2 : (TropTerm.var l.negate : TropTerm (Literal V)).degTr ≤ 1 := by
          simp [TropTerm.degTr_def, TropTerm.var_def]
        omega
      · simp [TropTerm.degTr_def, TropTerm.const_def])
    (fun ab hab => by
      obtain rfl := List.eq_of_mem_replicate hab
      refine ⟨⟨0, by simp [TropTerm.mul_def, TropTerm.var_def], le_rfl, by norm_num⟩,
        ⟨1, by simp [TropTerm.const_def], by norm_num, le_rfl⟩⟩)
  simpa [mul_comm] using hb

/-- **Lemma 19, inequality (3)**: `b ≤ x^b ⊙ \bar{x}^b` in treelike `MP-PCR` with `O(b)` nodes
and terms, tropical degree `2b`, and coefficients in `[0, b]`. -/
@[expose] noncomputable def lemma19_eq3 {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b : ℕ) :
    TreeMPPC useRes S (C (ofRat b), X l ^ b * X l.negate ^ b) := by
  let t₁ : TropTerm (Literal V) := TropTerm.const (1 : ℚ)
  let t₂ : TropTerm (Literal V) := (TropTerm.var l).mul (TropTerm.var l.negate)
  let ps := List.replicate b (t₁, t₂)
  have hmem : ∀ ab ∈ ps, (ab.1.toPoly, ab.2.toPoly) ∈ S := by
    intro ab hab
    obtain rfl := List.eq_of_mem_replicate hab
    have heq : (t₁.toPoly, t₂.toPoly) = (C (ofRat 1), X l * X l.negate) := by
      simp [t₁, t₂, TropTerm.toPoly_mul, TropTerm.toPoly_var, TropTerm.toPoly_const, ofRat_def]
    rw [heq]
    exact hbool (mem_bool01Axioms_le_mul l)
  have hcast : ((ps.map fun p => p.1.toPoly).prod, (ps.map fun p => p.2.toPoly).prod) =
      (C (ofRat b), X l ^ b * X l.negate ^ b) := by
    simp only [ps, List.map_replicate, List.prod_replicate, t₁, t₂, TropTerm.toPoly_mul,
      TropTerm.toPoly_var, TropTerm.toPoly_const, mul_pow]
    congr 1
    clear hmem ps
    induction b with
    | zero => simp [ofRat_zero]
    | succ k ih =>
      rw [pow_succ, ih, ← C_mul]
      change C (ofRat k * ofRat 1) = C (ofRat ↑(k + 1))
      rw [← ofRat_add, Nat.cast_add, Nat.cast_one]
  exact (lemma18_treeProd ps hmem).cast hcast

theorem lemma19_eq3_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq (Literal V))}
    (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b : ℕ) :
    (lemma19_eq3 (useRes := useRes) hbool l b).numNodes ≤ 4 * b + 1 ∧
    (lemma19_eq3 (useRes := useRes) hbool l b).totalTerms ≤ 8 * b + 2 ∧
    (lemma19_eq3 (useRes := useRes) hbool l b).maxDeg ≤ 2 * b ∧
    (lemma19_eq3 (useRes := useRes) hbool l b).CoeffsIn 0 b := by
  unfold lemma19_eq3
  simp only [TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
    TreeMPPC.coeffsIn_cast]
  have hb := lemma18_treeProd_bounds (useRes := useRes) (S := S)
    (List.replicate b (TropTerm.const (1 : ℚ), (TropTerm.var l).mul (TropTerm.var l.negate)))
    (fun ab hab => by
      obtain rfl := List.eq_of_mem_replicate hab
      have heq : ((TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly,
          ((TropTerm.var l).mul (TropTerm.var l.negate)).toPoly) =
          (C (ofRat 1), X l * X l.negate) := by
        simp [TropTerm.toPoly_mul, TropTerm.toPoly_var, TropTerm.toPoly_const, ofRat_def]
      rw [heq]
      exact hbool (mem_bool01Axioms_le_mul l))
    (d := 2) (lo := 0) (hi := 1) le_rfl (by norm_num)
    (fun ab hab => by
      obtain rfl := List.eq_of_mem_replicate hab
      refine ⟨by simp [TropTerm.degTr_def, TropTerm.const_def], ?_⟩
      dsimp only
      rw [tropTerm_mul_degTr]
      have h1 : (TropTerm.var l : TropTerm (Literal V)).degTr ≤ 1 := by
        simp [TropTerm.degTr_def, TropTerm.var_def]
      have h2 : (TropTerm.var l.negate : TropTerm (Literal V)).degTr ≤ 1 := by
        simp [TropTerm.degTr_def, TropTerm.var_def]
      omega)
    (fun ab hab => by
      obtain rfl := List.eq_of_mem_replicate hab
      refine ⟨⟨1, by simp [TropTerm.const_def], by norm_num, le_rfl⟩,
        ⟨0, by simp [TropTerm.mul_def, TropTerm.var_def], le_rfl, by norm_num⟩⟩)
  simpa [mul_comm] using hb

/-- Helper: `0 ≤ x^b` (`1 ≤ X l ^ b`) in treelike `MP-PCR` using `O(b)` nodes and zero
finite coefficients. -/
@[expose] noncomputable def treeZeroLePow {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) :
    (b : ℕ) → TreeMPPC useRes S (1, X l ^ b)
  | 0 => (TreeMPPC.zero_le_zero).cast (by simp)
  | b + 1 =>
    have τ₁ : TreeMPPC useRes S (1, X l ^ b) := treeZeroLePow hbool l b
    have τ₂ : TreeMPPC useRes S (X l ^ b, X l ^ (b + 1)) := by
      let tb : TropTerm (Literal V) := ⟨0, Finsupp.single l b⟩
      have hcast : (tb.toPoly * 1, tb.toPoly * X l) = (X l ^ b, X l ^ (b + 1)) := by
        rw [monomPow_toPoly l b, mul_one, pow_succ]
      exact (TreeMPPC.mulTerm tb (treeZeroLeVar hbool l)).cast hcast
    TreeMPPC.trans τ₁ τ₂

theorem treeZeroLePow_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq (Literal V))}
    (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b : ℕ) :
    (treeZeroLePow (useRes := useRes) hbool l b).numNodes ≤ 10 * b + 1 ∧
    (treeZeroLePow (useRes := useRes) hbool l b).totalTerms ≤ 24 * b + 2 ∧
    (treeZeroLePow (useRes := useRes) hbool l b).maxDeg ≤ b + 1 ∧
    (treeZeroLePow (useRes := useRes) hbool l b).CoeffsIn 0 0 := by
  induction b with
  | zero =>
    rw [treeZeroLePow]
    simp
  | succ b ih =>
    rw [treeZeroLePow]
    obtain ⟨hzN, hzT, hzD, hzC⟩ := treeZeroLeVar_bounds (useRes := useRes) hbool l
    obtain ⟨ihN, ihT, ihD, ihC⟩ := ih
    let tb : TropTerm (Literal V) := ⟨0, Finsupp.single l b⟩
    have htb_deg : tb.degTr = b := by simp [tb, TropTerm.degTr_def]
    have h1C : ∀ m ∈ (1 : TropPoly (Literal V)).support,
        ∃ q : ℚ, (1 : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 :=
      fun m hm => ⟨0, coeff_one_eq_ofRat m hm, le_rfl, le_rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [TreeMPPC.numNodes_trans, TreeMPPC.numNodes_mulTerm, TreeMPPC.numNodes_cast]; omega
    · simp only [TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_cast,
      monomPow_toPoly, mul_one,
        ← pow_succ]
      have hn1 : numTerms (1 : TropPoly (Literal V)) ≤ 1 := by
        rw [numTerms_def, ← MvPolynomial.C_1, MvPolynomial.C_apply]
        exact card_support_monomial_le_one _ _
      have hn2 := bool01_pow_numTerms l b
      have hn3 := bool01_pow_numTerms l (b + 1)
      omega
    · simp only [TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_cast,
      monomPow_toPoly, mul_one, ← pow_succ]
      have hd_tb : ({ coeff := 0, monom := Finsupp.single l b } : TropTerm (Literal V)).degTr =
          b := by simp [TropTerm.degTr_def]
      have hd1 : degTr (1 : TropPoly (Literal V)) = 0 := by simp [degTr_def]
      have hd2 := bool01_pow_degTr l b
      have hd3 := bool01_pow_degTr l (b + 1)
      omega
    · simp only [TreeMPPC.coeffsIn_trans, TreeMPPC.coeffsIn_mulTerm, TreeMPPC.coeffsIn_cast]
      refine ⟨h1C, bool01_pow_coeffsIn l (b + 1), ihC,
        ⟨fun q hq => by
          have : q = 0 := WithTop.coe_inj.1 hq.symm
          subst this; exact ⟨le_rfl, le_rfl⟩,
         ?_, ?_, hzC⟩⟩
      · simpa [tb, monomPow_toPoly] using bool01_pow_coeffsIn l b
      · rw [monomPow_toPoly, ← pow_succ]; exact bool01_pow_coeffsIn l (b + 1)

/-- Auxiliary treelike `MP-PC` step deriving `X l^(b+2) + X l^(b+1) * X l.negate ≤ X l^(b+1)`. -/
@[expose] noncomputable def lemma19_eq4_base_τ1 {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b : ℕ) :
    TreeMPPC useRes S (X l ^ (b + 2) + X l ^ (b + 1) * X l.negate, X l ^ (b + 1)) :=
  let t₁ : TropTerm (Literal V) := ⟨0, Finsupp.single l (b + 1)⟩
  have h : (t₁.toPoly * (X l + X l.negate), t₁.toPoly * 1) =
      (X l ^ (b + 2) + X l ^ (b + 1) * X l.negate, X l ^ (b + 1)) := by
    rw [monomPow_toPoly l (b + 1), mul_add, mul_one, ← pow_succ]
  (TreeMPPC.mulTerm t₁ (TreeMPPC.ax (hbool (mem_bool01Axioms_add_le l)))).cast h

/-- Auxiliary treelike `MP-PC` step deriving `X l.negate ≤ X l^(b+1) * X l.negate`. -/
@[expose] noncomputable def lemma19_eq4_base_τ2 {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b : ℕ) :
    TreeMPPC useRes S (X l.negate, X l ^ (b + 1) * X l.negate) :=
  have h : ((TropTerm.var l.negate).toPoly * 1,
      (TropTerm.var l.negate).toPoly * X l ^ (b + 1)) =
      (X l.negate, X l ^ (b + 1) * X l.negate) := by
    simp [TropTerm.toPoly_var, mul_comm]
  (TreeMPPC.mulTerm (TropTerm.var l.negate) (treeZeroLePow hbool l (b + 1))).cast h

/-- Helper: `(X l ^ (b + 1) + X l.negate, 1)` for `b : ℕ` (i.e. `x^k ⊕ \bar{x} ≤ 0` for
`k = b + 1 ≥ 1`) in treelike `MP-PCR`. -/
@[expose] noncomputable def lemma19_eq4_base {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) :
    (b : ℕ) → TreeMPPC useRes S (X l ^ (b + 1) + X l.negate, 1)
  | 0 => (TreeMPPC.ax (hbool (mem_bool01Axioms_add_le l))).cast (by simp)
  | b + 1 =>
    have ih : TreeMPPC useRes S (X l ^ (b + 1) + X l.negate, 1) :=
      lemma19_eq4_base hbool l b
    have τ₃ : TreeMPPC useRes S (X l ^ (b + 2) + X l.negate, X l ^ (b + 1)) :=
      treeSubstLeft (lemma19_eq4_base_τ1 hbool l b) (lemma19_eq4_base_τ2 hbool l b)
    have τ₄ : TreeMPPC useRes S
        (X l ^ (b + 2) + X l.negate + X l.negate, X l ^ (b + 1) + X l.negate) :=
      TreeMPPC.add τ₃ (treePolyLeSelf (X l.negate))
    have h₅ : ((X l ^ (b + 2) + X l.negate + X l.negate,
        X l ^ (b + 1) + X l.negate) : TropIneq (Literal V)) =
        (X l ^ (b + 2) + X l.negate, X l ^ (b + 1) + X l.negate) :=
      Prod.ext (by rw [add_assoc, trop_add_self]) rfl
    have τ₅ := τ₄.cast h₅
    TreeMPPC.trans τ₅ ih

theorem lemma19_eq4_base_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq (Literal V))}
    (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b : ℕ) :
    (lemma19_eq4_base (useRes := useRes) hbool l b).numNodes ≤ 10 * (b + 1) ^ 2 + 12 * (b + 1) ∧
    (lemma19_eq4_base (useRes := useRes) hbool l b).totalTerms ≤ 30 * (b + 1) ^ 2 + 30 * (b + 1) ∧
    (lemma19_eq4_base (useRes := useRes) hbool l b).maxDeg ≤ b + 2 ∧
    (lemma19_eq4_base (useRes := useRes) hbool l b).CoeffsIn 0 0 := by
  have hxC : ∀ u : Literal V, ∀ m ∈ (X u : TropPoly (Literal V)).support,
      ∃ q : ℚ, (X u : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 := by
    intro u m hm
    rw [← TropTerm.toPoly_var] at hm ⊢
    exact term_toPoly_coeffsIn (TropTerm.var u) (fun q hq => by
      have : q = 0 := WithTop.coe_inj.1 hq.symm
      subst this; exact ⟨le_rfl, le_rfl⟩) m hm
  have h1C : ∀ m ∈ (1 : TropPoly (Literal V)).support,
      ∃ q : ℚ, (1 : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 :=
    fun m hm => ⟨0, coeff_one_eq_ofRat m hm, le_rfl, le_rfl⟩
  have hmulC : ∀ k : ℕ, ∀ m ∈ (X l ^ k * X l.negate : TropPoly (Literal V)).support,
      ∃ q : ℚ, (X l ^ k * X l.negate : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 := by
    intro k
    rw [mul_comm, ← TropTerm.toPoly_var]
    exact poly_mul_term_coeffsIn (TropTerm.var l.negate) (X l ^ k) rfl
      (bool01_pow_coeffsIn l k) (by norm_num) (by norm_num)
  induction b with
  | zero =>
    rw [lemma19_eq4_base]
    simp only [TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
      TreeMPPC.coeffsIn_cast, TreeMPPC.numNodes_ax, TreeMPPC.totalTerms_ax, TreeMPPC.maxDeg_ax,
      TreeMPPC.coeffsIn_ax]
    have hn : numTerms (X l + X l.negate : TropPoly (Literal V)) ≤ 2 := by
      classical
      rw [numTerms_def]
      refine (Finset.card_le_card MvPolynomial.support_add).trans
        ((Finset.card_union_le _ _).trans ?_)
      have h1 := bool01_pow_numTerms l 1
      have h2 := bool01_pow_numTerms l.negate 1
      simp only [pow_one, numTerms_def] at h1 h2; omega
    have hd : degTr (X l + X l.negate : TropPoly (Literal V)) ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le
        (by have h := bool01_pow_degTr l 1; rw [pow_one] at h; exact h)
        (by have h := bool01_pow_degTr l.negate 1; rw [pow_one] at h; exact h))
    refine ⟨by omega, ?_, ?_, ⟨bool01_add_coeffsIn l, h1C⟩⟩
    · have h1 : numTerms (1 : TropPoly (Literal V)) ≤ 1 := by
        rw [numTerms_def, ← MvPolynomial.C_1, MvPolynomial.C_apply]
        exact card_support_monomial_le_one _ _
      omega
    · have : degTr (1 : TropPoly (Literal V)) = 0 := by simp [degTr_def]
      omega
  | succ b ih =>
    rw [lemma19_eq4_base]
    let t₁ : TropTerm (Literal V) := ⟨0, Finsupp.single l (b + 1)⟩
    have hpow := treeZeroLePow_bounds (useRes := useRes) hbool l (b + 1)
    have hpoly := treePolyLeSelf_bounds (useRes := useRes) (S := S) (X l.negate)
      le_rfl le_rfl (hxC l.negate)
    have h1n : numTerms (1 : TropPoly (Literal V)) ≤ 1 := by
      rw [numTerms_def, ← MvPolynomial.C_1, MvPolynomial.C_apply]
      exact card_support_monomial_le_one _ _
    have hxn : ∀ u : Literal V, numTerms (X u : TropPoly (Literal V)) ≤ 1 := fun u => by
      simpa using bool01_pow_numTerms u 1
    have hmul_num : ∀ k : ℕ, numTerms (X l ^ k * X l.negate : TropPoly (Literal V)) ≤ 1 := by
      intro k; rw [mul_comm, ← TropTerm.toPoly_var]
      exact (poly_mul_term_numTerms_le _ _).trans (bool01_pow_numTerms l k)
    have hadd_num : ∀ a b_p : TropPoly (Literal V),
        numTerms a ≤ 1 → numTerms b_p ≤ 1 → numTerms (a + b_p) ≤ 2 := by
      intro a b_p ha hb_p
      classical
      rw [numTerms_def] at ha hb_p ⊢
      exact (Finset.card_le_card MvPolynomial.support_add).trans
        ((Finset.card_union_le _ _).trans (by omega))
    have hτ1_c : (lemma19_eq4_base_τ1 (useRes := useRes) hbool l b).CoeffsIn 0 0 := by
      rw [lemma19_eq4_base_τ1, TreeMPPC.coeffsIn_cast]
      refine ⟨fun q hq => by
        have : q = 0 := WithTop.coe_inj.1 hq.symm; subst this; exact ⟨le_rfl, le_rfl⟩,
        ?_, ?_, ⟨bool01_add_coeffsIn l, h1C⟩⟩
      · rw [monomPow_toPoly l (b + 1), mul_add, ← pow_succ]
        exact add_coeff_bounds (bool01_pow_coeffsIn l (b + 2)) (hmulC (b + 1))
      · rw [monomPow_toPoly l (b + 1), mul_one]
        exact bool01_pow_coeffsIn l (b + 1)
    have hτ2_c : (lemma19_eq4_base_τ2 (useRes := useRes) hbool l b).CoeffsIn 0 0 := by
      rw [lemma19_eq4_base_τ2, TreeMPPC.coeffsIn_cast]
      refine ⟨fun q hq => by
        have : q = 0 := WithTop.coe_inj.1 hq.symm; subst this; exact ⟨le_rfl, le_rfl⟩,
        ?_, ?_, hpow.2.2.2⟩
      · simpa [TropTerm.toPoly_var] using hxC l.negate
      · simpa [TropTerm.toPoly_var, mul_comm] using hmulC (b + 1)
    have hτ3 := treeSubstLeft_bounds
      (lemma19_eq4_base_τ1 (useRes := useRes) hbool l b)
      (lemma19_eq4_base_τ2 (useRes := useRes) hbool l b)
      le_rfl le_rfl hτ1_c hτ2_c (bool01_pow_coeffsIn l (b + 2))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [TreeMPPC.numNodes_trans, TreeMPPC.numNodes_add, TreeMPPC.numNodes_cast]
      have hN1 : (lemma19_eq4_base_τ1 (useRes := useRes) hbool l b).numNodes = 2 := by
        simp [lemma19_eq4_base_τ1]
      have hN2 : (lemma19_eq4_base_τ2 (useRes := useRes) hbool l b).numNodes ≤
          10 * (b + 1) + 2 := by
        simp only [lemma19_eq4_base_τ2, TreeMPPC.numNodes_mulTerm, TreeMPPC.numNodes_cast]; omega
      have hN3 := hτ3.1
      have hNx := hpoly.1
      have hnb := bool01_pow_numTerms l (b + 2)
      have hxn_l := hxn l.negate
      have hN_exp : 10 * (b + 1 + 1) ^ 2 + 12 * (b + 1 + 1) =
          (10 * (b + 1) ^ 2 + 12 * (b + 1)) + 20 * (b + 1) + 22 := by ring
      have hN_ih := ih.1
      omega
    · simp only [TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_add, TreeMPPC.totalTerms_cast]
      have hT1 : (lemma19_eq4_base_τ1 (useRes := useRes) hbool l b).totalTerms ≤ 6 := by
        simp only [lemma19_eq4_base_τ1, TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_ax,
          TreeMPPC.totalTerms_cast]
        have h1 : numTerms (({ coeff := 0, monom := Finsupp.single l (b + 1) } :
            TropTerm (Literal V)).toPoly * (X l + X l.negate)) ≤ 2 := by
          rw [monomPow_toPoly l (b + 1), mul_add, ← pow_succ]
          exact hadd_num _ _ (bool01_pow_numTerms l (b + 2)) (hmul_num (b + 1))
        have h2 : numTerms (({ coeff := 0, monom := Finsupp.single l (b + 1) } :
            TropTerm (Literal V)).toPoly * 1) ≤ 1 := by
          rw [monomPow_toPoly l (b + 1), mul_one]
          exact bool01_pow_numTerms l (b + 1)
        have h3 := hadd_num (X l) (X l.negate) (hxn l) (hxn l.negate)
        omega
      have hT2 : (lemma19_eq4_base_τ2 (useRes := useRes) hbool l b).totalTerms ≤
          24 * (b + 1) + 4 := by
        simp only [lemma19_eq4_base_τ2, TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_cast,
          TropTerm.toPoly_var, mul_one, mul_comm (X l.negate) (X l ^ (b + 1))]
        have := hxn l.negate; have := hmul_num (b + 1); omega
      have hT3 := hτ3.2.1
      have hTx := hpoly.2.1
      have hnb2 := bool01_pow_numTerms l (b + 2)
      have hnb1 := bool01_pow_numTerms l (b + 1)
      have hxn_l := hxn l.negate
      have ha1 := hadd_num (X l ^ (b + 2)) (X l.negate) hnb2 hxn_l
      have ha1' : numTerms (X l ^ (b + 1 + 1) + X l.negate : TropPoly (Literal V)) ≤ 2 := ha1
      have ha_mul := hadd_num (X l ^ (b + 2)) (X l ^ (b + 1) * X l.negate) hnb2 (hmul_num (b + 1))
      have ha2 := hadd_num (X l ^ (b + 1)) (X l.negate) hnb1 hxn_l
      have ha3 : numTerms (X l ^ (b + 2) + X l.negate + X l.negate : TropPoly (Literal V)) ≤ 3 := by
        classical
        rw [numTerms_def] at ha1 hxn_l ⊢
        exact (Finset.card_le_card MvPolynomial.support_add).trans
          ((Finset.card_union_le _ _).trans (by omega))
      have hnb2_sq : 2 * numTerms (X l ^ (b + 2) : TropPoly (Literal V)) *
          numTerms (X l ^ (b + 2) : TropPoly (Literal V)) ≤ 2 := by
        nlinarith only [hnb2]
      have hxn_sq : 2 * numTerms (X l.negate : TropPoly (Literal V)) *
          numTerms (X l.negate : TropPoly (Literal V)) ≤ 2 := by
        nlinarith only [hxn_l]
      have hT3_le : (treeSubstLeft (lemma19_eq4_base_τ1 (useRes := useRes) hbool l b)
          (lemma19_eq4_base_τ2 (useRes := useRes) hbool l b)).totalTerms ≤
          24 * (b + 1) + 25 := by omega
      have hT_exp : 30 * (b + 1 + 1) ^ 2 + 30 * (b + 1 + 1) =
          (30 * (b + 1) ^ 2 + 30 * (b + 1)) + 60 * (b + 1) + 60 := by ring
      have hT_ih := ih.2.1
      omega
    · simp only [TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_add, TreeMPPC.maxDeg_cast]
      have hD1 : (lemma19_eq4_base_τ1 (useRes := useRes) hbool l b).maxDeg ≤ b + 2 := by
        simp only [lemma19_eq4_base_τ1, TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_ax,
          TreeMPPC.maxDeg_cast]
        have hd1 : degTr (({ coeff := 0, monom := Finsupp.single l (b + 1) } :
            TropTerm (Literal V)).toPoly * (X l + X l.negate)) ≤ b + 2 := by
          rw [monomPow_toPoly l (b + 1), mul_add, ← pow_succ]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le
            (bool01_pow_degTr l (b + 2))
            ((MvPolynomial.totalDegree_mul _ _).trans ?_))
          have h1 := bool01_pow_degTr l (b + 1)
          have h2 := bool01_pow_degTr l.negate 1
          dsimp only [degTr_def] at h1 h2
          simp only [pow_one] at h2
          omega
        have hd2 : degTr (({ coeff := 0, monom := Finsupp.single l (b + 1) } :
            TropTerm (Literal V)).toPoly * 1) ≤ b + 1 := by
          rw [monomPow_toPoly l (b + 1), mul_one]
          exact bool01_pow_degTr l (b + 1)
        have hd3 : degTr (X l + X l.negate : TropPoly (Literal V)) ≤ 1 :=
          (MvPolynomial.totalDegree_add _ _).trans (max_le
            (by simp) (by simp))
        have hd4 : degTr (1 : TropPoly (Literal V)) = 0 := by simp [degTr_def]
        have ht1d : ({ coeff := 0, monom := Finsupp.single l (b + 1) } :
            TropTerm (Literal V)).degTr = b + 1 := by
          dsimp [TropTerm.degTr_def]; rw [Finsupp.sum_single_index rfl]
        omega
      have hD2 : (lemma19_eq4_base_τ2 (useRes := useRes) hbool l b).maxDeg ≤ b + 2 := by
        simp only [lemma19_eq4_base_τ2, TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_cast,
          TropTerm.toPoly_var, mul_one, mul_comm (X l.negate) (X l ^ (b + 1))]
        have hd1 : degTr (X l.negate : TropPoly (Literal V)) ≤ 1 := by simp [degTr_def]
        have hd2 : degTr (X l ^ (b + 1) * X l.negate : TropPoly (Literal V)) ≤ b + 2 := by
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 := bool01_pow_degTr l (b + 1)
          have h2 := bool01_pow_degTr l.negate 1
          dsimp only [degTr_def] at h1 h2
          simp only [pow_one] at h2
          omega
        have hv : (TropTerm.var l.negate : TropTerm (Literal V)).degTr = 1 := by
          simp [TropTerm.degTr_def, TropTerm.var_def]
        omega
      have hD3 := hτ3.2.2.1
      have hDx := hpoly.2.2.1
      have hdl : degTr (X l.negate : TropPoly (Literal V)) ≤ 1 := by simp [degTr_def]
      have hd_add1 : degTr (X l ^ (b + 2) + X l.negate : TropPoly (Literal V)) ≤ b + 2 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le (bool01_pow_degTr l (b + 2))
          (hdl.trans (by omega)))
      have hd_add1' : degTr (X l ^ (b + 1 + 1) + X l.negate : TropPoly (Literal V)) ≤ b + 2 :=
        hd_add1
      have hd_add2 : degTr (X l ^ (b + 1) + X l.negate : TropPoly (Literal V)) ≤ b + 1 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le (bool01_pow_degTr l (b + 1))
          (hdl.trans (by omega)))
      have hd_add3 : degTr (X l ^ (b + 2) + X l.negate + X l.negate : TropPoly (Literal V)) ≤
          b + 2 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le hd_add1 (hdl.trans (by omega)))
      have hd1 : degTr (1 : TropPoly (Literal V)) = 0 := by simp [degTr_def]
      omega
    · simp only [TreeMPPC.coeffsIn_trans, TreeMPPC.coeffsIn_cast]
      refine ⟨add_coeff_bounds (bool01_pow_coeffsIn l (b + 2)) (hxC l.negate), h1C, ?_, ih.2.2.2⟩
      exact ⟨add_coeff_bounds (add_coeff_bounds (bool01_pow_coeffsIn l (b + 2)) (hxC l.negate))
          (hxC l.negate),
        add_coeff_bounds (bool01_pow_coeffsIn l (b + 1)) (hxC l.negate),
        hτ3.2.2.2, hpoly.2.2.2⟩

/-- Inductive treelike `MP-PC` step multiplying the Lemma 19 base by `X l.negate^(i+1)`. -/
@[expose] noncomputable def lemma19_eq4_τ1 {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b i : ℕ) :
    TreeMPPC useRes S
      (X l ^ (b + 1) * X l.negate ^ (i + 1) + X l.negate ^ (i + 2),
       X l.negate ^ (i + 1)) :=
  let tᵢ : TropTerm (Literal V) := ⟨0, Finsupp.single l.negate (i + 1)⟩
  have h : (tᵢ.toPoly * (X l ^ (b + 1) + X l.negate), tᵢ.toPoly * 1) =
      (X l ^ (b + 1) * X l.negate ^ (i + 1) + X l.negate ^ (i + 2),
       X l.negate ^ (i + 1)) := by
    rw [monomPow_toPoly l.negate (i + 1), mul_add, mul_one,
      mul_comm (X l.negate ^ (i + 1)) (X l ^ (b + 1)), ← pow_succ]
  (TreeMPPC.mulTerm tᵢ (lemma19_eq4_base hbool l b)).cast h

/-- Inductive treelike `MP-PC` step deriving `X l^(b+1) ≤ X l^(b+1) * X l.negate^(i+1)`. -/
@[expose] noncomputable def lemma19_eq4_τ2 {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b i : ℕ) :
    TreeMPPC useRes S (X l ^ (b + 1), X l ^ (b + 1) * X l.negate ^ (i + 1)) :=
  let tb : TropTerm (Literal V) := ⟨0, Finsupp.single l (b + 1)⟩
  have h : (tb.toPoly * 1, tb.toPoly * X l.negate ^ (i + 1)) =
      (X l ^ (b + 1), X l ^ (b + 1) * X l.negate ^ (i + 1)) := by
    rw [monomPow_toPoly l (b + 1), mul_one]
  (TreeMPPC.mulTerm tb (treeZeroLePow hbool l.negate (i + 1))).cast h

/-- **Lemma 19, inequality (4)**: `x^b ⊕ \bar{x}^i ≤ 0` (`(X l ^ b + X l.negate ^ i, 1)`) for
`1 ≤ i ≤ b` (`b = b₀ + 1`, `i = i₀ + 1`, `i₀ ≤ b₀`) in treelike `MP-PCR`. -/
@[expose] noncomputable def lemma19_eq4 {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b : ℕ) :
    (i : ℕ) → TreeMPPC useRes S (X l ^ (b + 1) + X l.negate ^ (i + 1), 1)
  | 0 => (lemma19_eq4_base hbool l b).cast (by simp)
  | i + 1 =>
    have ih : TreeMPPC useRes S (X l ^ (b + 1) + X l.negate ^ (i + 1), 1) :=
      lemma19_eq4 hbool l b i
    have τ₃ : TreeMPPC useRes S (X l ^ (b + 1) + X l.negate ^ (i + 2), X l.negate ^ (i + 1)) :=
      treeSubstLeftFirst (lemma19_eq4_τ1 hbool l b i) (lemma19_eq4_τ2 hbool l b i)
    have τ₄ : TreeMPPC useRes S
        (X l ^ (b + 1) + (X l ^ (b + 1) + X l.negate ^ (i + 2)),
         X l ^ (b + 1) + X l.negate ^ (i + 1)) :=
      TreeMPPC.add (treePolyLeSelf (X l ^ (b + 1))) τ₃
    have h₅ : ((X l ^ (b + 1) + (X l ^ (b + 1) + X l.negate ^ (i + 2)),
        X l ^ (b + 1) + X l.negate ^ (i + 1)) : TropIneq (Literal V)) =
        (X l ^ (b + 1) + X l.negate ^ (i + 2),
         X l ^ (b + 1) + X l.negate ^ (i + 1)) :=
      Prod.ext (by rw [← add_assoc, trop_add_self]) rfl
    have τ₅ := τ₄.cast h₅
    TreeMPPC.trans τ₅ ih

/-- **Lemma 19, inequality (4) bounds**: `O((b + i)^3)` nodes/terms (hence `O(b^3)` for
`i ≤ b`), degree `O(b + i)`, and all finite coefficients equal to `0`. -/
theorem lemma19_eq4_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq (Literal V))}
    (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b : ℕ) :
    ∀ i : ℕ,
      (lemma19_eq4 (useRes := useRes) hbool l b i).numNodes ≤
        (i + 1) * (10 * (b + 1) ^ 2 + 12 * (b + 1)) + 10 * (i + 1) ^ 2 + 20 * (i + 1) ∧
      (lemma19_eq4 (useRes := useRes) hbool l b i).totalTerms ≤
        (i + 1) * (30 * (b + 1) ^ 2 + 30 * (b + 1)) + 26 * (i + 1) ^ 2 + 50 * (i + 1) ∧
      (lemma19_eq4 (useRes := useRes) hbool l b i).maxDeg ≤ b + i + 3 ∧
      (lemma19_eq4 (useRes := useRes) hbool l b i).CoeffsIn 0 0
  | 0 => by
    rw [lemma19_eq4]
    simp only [TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
      TreeMPPC.coeffsIn_cast]
    have hb := lemma19_eq4_base_bounds (useRes := useRes) hbool l b
    refine ⟨?_, ?_, by omega, hb.2.2.2⟩
    · have h1 := hb.1
      change (lemma19_eq4_base (useRes := useRes) hbool l b).numNodes ≤
        1 * (10 * (b + 1) ^ 2 + 12 * (b + 1)) + 10 * 1 ^ 2 + 20 * 1
      omega
    · have h2 := hb.2.1
      change (lemma19_eq4_base (useRes := useRes) hbool l b).totalTerms ≤
        1 * (30 * (b + 1) ^ 2 + 30 * (b + 1)) + 26 * 1 ^ 2 + 50 * 1
      omega
  | i + 1 => by
    rw [lemma19_eq4]
    have ih := lemma19_eq4_bounds (useRes := useRes) hbool l b i
    have hbase := lemma19_eq4_base_bounds (useRes := useRes) hbool l b
    have hpow := treeZeroLePow_bounds (useRes := useRes) hbool l.negate (i + 1)
    have hpoly := treePolyLeSelf_bounds (useRes := useRes) (S := S) (X l ^ (b + 1))
      le_rfl le_rfl (bool01_pow_coeffsIn l (b + 1))
    let tᵢ : TropTerm (Literal V) := ⟨0, Finsupp.single l.negate (i + 1)⟩
    let tb : TropTerm (Literal V) := ⟨0, Finsupp.single l (b + 1)⟩
    have h1C : ∀ m ∈ (1 : TropPoly (Literal V)).support,
        ∃ q : ℚ, (1 : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 :=
      fun m hm => ⟨0, coeff_one_eq_ofRat m hm, le_rfl, le_rfl⟩
    have hmulC : ∀ m ∈ (X l ^ (b + 1) * X l.negate ^ (i + 1) : TropPoly (Literal V)).support,
        ∃ q : ℚ, (X l ^ (b + 1) * X l.negate ^ (i + 1) : TropPoly (Literal V)).coeff m =
          ofRat q ∧ 0 ≤ q ∧ q ≤ 0 := by
      rw [← monomPow_toPoly l (b + 1)]
      exact poly_mul_term_coeffsIn tb (X l.negate ^ (i + 1)) rfl
        (bool01_pow_coeffsIn l.negate (i + 1)) (by norm_num) (by norm_num)
    have hmul_num : numTerms (X l ^ (b + 1) * X l.negate ^ (i + 1) : TropPoly (Literal V)) ≤ 1 := by
      rw [← monomPow_toPoly l (b + 1)]
      exact (poly_mul_term_numTerms_le tb _).trans (bool01_pow_numTerms l.negate (i + 1))
    have hadd_num : ∀ a b_p : TropPoly (Literal V),
        numTerms a ≤ 1 → numTerms b_p ≤ 1 → numTerms (a + b_p) ≤ 2 := by
      intro a b_p ha hb_p
      classical
      rw [numTerms_def] at ha hb_p ⊢
      exact (Finset.card_le_card MvPolynomial.support_add).trans
        ((Finset.card_union_le _ _).trans (by omega))
    have hτ1_c : (lemma19_eq4_τ1 (useRes := useRes) hbool l b i).CoeffsIn 0 0 := by
      rw [lemma19_eq4_τ1, TreeMPPC.coeffsIn_cast]
      refine ⟨fun q hq => by
        have : q = 0 := WithTop.coe_inj.1 hq.symm; subst this; exact ⟨le_rfl, le_rfl⟩,
        ?_, ?_, hbase.2.2.2⟩
      · rw [monomPow_toPoly l.negate (i + 1), mul_add,
          mul_comm (X l.negate ^ (i + 1)) (X l ^ (b + 1)), ← pow_succ]
        exact add_coeff_bounds hmulC (bool01_pow_coeffsIn l.negate (i + 2))
      · rw [monomPow_toPoly l.negate (i + 1), mul_one]
        exact bool01_pow_coeffsIn l.negate (i + 1)
    have hτ2_c : (lemma19_eq4_τ2 (useRes := useRes) hbool l b i).CoeffsIn 0 0 := by
      rw [lemma19_eq4_τ2, TreeMPPC.coeffsIn_cast]
      refine ⟨fun q hq => by
        have : q = 0 := WithTop.coe_inj.1 hq.symm; subst this; exact ⟨le_rfl, le_rfl⟩,
        ?_, ?_, hpow.2.2.2⟩
      · rw [monomPow_toPoly l (b + 1), mul_one]; exact bool01_pow_coeffsIn l (b + 1)
      · rw [monomPow_toPoly l (b + 1)]; exact hmulC
    have hτ3 := treeSubstLeftFirst_bounds
      (lemma19_eq4_τ1 (useRes := useRes) hbool l b i)
      (lemma19_eq4_τ2 (useRes := useRes) hbool l b i)
      le_rfl le_rfl hτ1_c hτ2_c (bool01_pow_coeffsIn l.negate (i + 2))
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [TreeMPPC.numNodes_trans, TreeMPPC.numNodes_add, TreeMPPC.numNodes_cast]
      have hN1 : (lemma19_eq4_τ1 (useRes := useRes) hbool l b i).numNodes ≤
          10 * (b + 1) ^ 2 + 12 * (b + 1) + 1 := by
        simp only [lemma19_eq4_τ1, TreeMPPC.numNodes_mulTerm, TreeMPPC.numNodes_cast]; omega
      have hN2 : (lemma19_eq4_τ2 (useRes := useRes) hbool l b i).numNodes ≤
          10 * (i + 1) + 2 := by
        simp only [lemma19_eq4_τ2, TreeMPPC.numNodes_mulTerm, TreeMPPC.numNodes_cast]; omega
      have hN3 := hτ3.1
      have hNp := hpoly.1
      have hnb := bool01_pow_numTerms l (b + 1)
      have hni := bool01_pow_numTerms l.negate (i + 2)
      have hN_exp : (i + 1 + 1) * (10 * (b + 1) ^ 2 + 12 * (b + 1)) +
          10 * (i + 1 + 1) ^ 2 + 20 * (i + 1 + 1) =
          ((i + 1) * (10 * (b + 1) ^ 2 + 12 * (b + 1)) + 10 * (i + 1) ^ 2 + 20 * (i + 1)) +
            (10 * (b + 1) ^ 2 + 12 * (b + 1)) + 20 * (i + 1) + 30 := by ring
      have hN_ih := ih.1
      omega
    · simp only [TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_add, TreeMPPC.totalTerms_cast]
      have hT1 : (lemma19_eq4_τ1 (useRes := useRes) hbool l b i).totalTerms ≤
          30 * (b + 1) ^ 2 + 30 * (b + 1) + 3 := by
        simp only [lemma19_eq4_τ1, TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_cast]
        have hti1 : numTerms (({ coeff := 0, monom := Finsupp.single l.negate (i + 1) } :
            TropTerm (Literal V)).toPoly * (X l ^ (b + 1) + X l.negate)) ≤ 2 := by
          rw [monomPow_toPoly l.negate (i + 1), mul_add,
            mul_comm (X l.negate ^ (i + 1)) (X l ^ (b + 1)), ← pow_succ]
          exact hadd_num _ _ hmul_num (bool01_pow_numTerms l.negate (i + 2))
        have hti2 : numTerms (({ coeff := 0, monom := Finsupp.single l.negate (i + 1) } :
            TropTerm (Literal V)).toPoly * 1) ≤ 1 := by
          rw [monomPow_toPoly l.negate (i + 1), mul_one]
          exact bool01_pow_numTerms l.negate (i + 1)
        omega
      have hT2 : (lemma19_eq4_τ2 (useRes := useRes) hbool l b i).totalTerms ≤
          24 * (i + 1) + 4 := by
        simp only [lemma19_eq4_τ2, TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_cast]
        have htb1 : numTerms (({ coeff := 0, monom := Finsupp.single l (b + 1) } :
            TropTerm (Literal V)).toPoly * 1) ≤ 1 := by
          rw [monomPow_toPoly l (b + 1), mul_one]
          exact bool01_pow_numTerms l (b + 1)
        have htb2 : numTerms (({ coeff := 0, monom := Finsupp.single l (b + 1) } :
            TropTerm (Literal V)).toPoly * X l.negate ^ (i + 1)) ≤ 1 := by
          rw [monomPow_toPoly l (b + 1)]
          exact hmul_num
        omega
      have hT3 := hτ3.2.1
      have hTp := hpoly.2.1
      have h1_num : numTerms (1 : TropPoly (Literal V)) ≤ 1 := by
        rw [numTerms_def, ← MvPolynomial.C_1, MvPolynomial.C_apply]
        exact card_support_monomial_le_one _ _
      have hnb := bool01_pow_numTerms l (b + 1)
      have hni1 := bool01_pow_numTerms l.negate (i + 1)
      have hni2 := bool01_pow_numTerms l.negate (i + 2)
      have ha1 := hadd_num (X l ^ (b + 1)) (X l.negate ^ (i + 2)) hnb hni2
      have ha1' : numTerms (X l ^ (b + 1) + X l.negate ^ (i + 1 + 1) : TropPoly (Literal V)) ≤ 2 :=
        ha1
      have ha_prod := hadd_num (X l ^ (b + 1) * X l.negate ^ (i + 1)) (X l.negate ^ (i + 2))
        hmul_num hni2
      have ha2 := hadd_num (X l ^ (b + 1)) (X l.negate ^ (i + 1)) hnb hni1
      have ha3 : numTerms (X l ^ (b + 1) + (X l ^ (b + 1) + X l.negate ^ (i + 2)) :
          TropPoly (Literal V)) ≤ 3 := by
        classical
        rw [numTerms_def] at ha1 ⊢
        refine (Finset.card_le_card MvPolynomial.support_add).trans
          ((Finset.card_union_le _ _).trans ?_)
        have hbp := bool01_pow_numTerms l (b + 1)
        rw [numTerms_def] at hbp
        omega
      have hni2_sq : 2 * numTerms (X l.negate ^ (i + 2) : TropPoly (Literal V)) *
          numTerms (X l.negate ^ (i + 2) : TropPoly (Literal V)) ≤ 2 := by
        nlinarith only [hni2]
      have hnb_sq : 2 * numTerms (X l ^ (b + 1) : TropPoly (Literal V)) *
          numTerms (X l ^ (b + 1) : TropPoly (Literal V)) ≤ 2 := by
        nlinarith only [hnb]
      have hT3_le : (treeSubstLeftFirst (lemma19_eq4_τ1 (useRes := useRes) hbool l b i)
          (lemma19_eq4_τ2 (useRes := useRes) hbool l b i)).totalTerms ≤
          30 * (b + 1) ^ 2 + 30 * (b + 1) + 24 * (i + 1) + 20 := by omega
      have hTp_le : (treePolyLeSelf (useRes := useRes) (S := S) (X l ^ (b + 1))).totalTerms ≤ 6 :=
        by omega
      have hT_exp : (i + 1 + 1) * (30 * (b + 1) ^ 2 + 30 * (b + 1)) +
          26 * (i + 1 + 1) ^ 2 + 50 * (i + 1 + 1) =
          ((i + 1) * (30 * (b + 1) ^ 2 + 30 * (b + 1)) + 26 * (i + 1) ^ 2 + 50 * (i + 1)) +
            (30 * (b + 1) ^ 2 + 30 * (b + 1)) + 52 * (i + 1) + 76 := by ring
      have hT_ih := ih.2.1
      have hT_goal : (lemma19_eq4 (useRes := useRes) hbool l b i).totalTerms +
          (1 + (2 + 2 + 3 + (30 * (b + 1) ^ 2 + 30 * (b + 1) + 24 * (i + 1) + 20) + 6 + 1)) ≤
          (i + 1 + 1) * (30 * (b + 1) ^ 2 + 30 * (b + 1)) +
            26 * (i + 1 + 1) ^ 2 + 50 * (i + 1 + 1) := by
        linarith only [hT_ih, hT_exp]
      omega
    · simp only [TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_add, TreeMPPC.maxDeg_cast]
      have hD1 : (lemma19_eq4_τ1 (useRes := useRes) hbool l b i).maxDeg ≤ b + i + 4 := by
        simp only [lemma19_eq4_τ1, TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_cast]
        have hd1 : degTr (({ coeff := 0, monom := Finsupp.single l.negate (i + 1) } :
            TropTerm (Literal V)).toPoly * (X l ^ (b + 1) + X l.negate)) ≤ b + i + 3 := by
          rw [monomPow_toPoly l.negate (i + 1), mul_add,
            mul_comm (X l.negate ^ (i + 1)) (X l ^ (b + 1)), ← pow_succ]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_mul _ _).trans ?_)
            ((bool01_pow_degTr l.negate (i + 2)).trans (by omega)))
          have h1 := bool01_pow_degTr l (b + 1)
          have h2 := bool01_pow_degTr l.negate (i + 1)
          dsimp only [degTr_def] at h1 h2
          omega
        have hd2 : degTr (({ coeff := 0, monom := Finsupp.single l.negate (i + 1) } :
            TropTerm (Literal V)).toPoly * 1) ≤ i + 1 := by
          rw [monomPow_toPoly l.negate (i + 1), mul_one]
          exact bool01_pow_degTr l.negate (i + 1)
        have hti : ({ coeff := 0, monom := Finsupp.single l.negate (i + 1) } :
            TropTerm (Literal V)).degTr = i + 1 := by
          dsimp [TropTerm.degTr_def]; rw [Finsupp.sum_single_index rfl]
        omega
      have hD2 : (lemma19_eq4_τ2 (useRes := useRes) hbool l b i).maxDeg ≤ b + i + 3 := by
        simp only [lemma19_eq4_τ2, TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_cast]
        have hd1 : degTr (({ coeff := 0, monom := Finsupp.single l (b + 1) } :
            TropTerm (Literal V)).toPoly * 1) ≤ b + 1 := by
          rw [monomPow_toPoly l (b + 1), mul_one]
          exact bool01_pow_degTr l (b + 1)
        have hd2 : degTr (({ coeff := 0, monom := Finsupp.single l (b + 1) } :
            TropTerm (Literal V)).toPoly * X l.negate ^ (i + 1)) ≤ b + i + 2 := by
          rw [monomPow_toPoly l (b + 1)]
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 := bool01_pow_degTr l (b + 1)
          have h2 := bool01_pow_degTr l.negate (i + 1)
          dsimp only [degTr_def] at h1 h2
          omega
        have htb_d : ({ coeff := 0, monom := Finsupp.single l (b + 1) } :
            TropTerm (Literal V)).degTr = b + 1 := by
          dsimp [TropTerm.degTr_def]; rw [Finsupp.sum_single_index rfl]
        omega
      have hD3 := hτ3.2.2.1
      have hDp := hpoly.2.2.1
      have hdb := bool01_pow_degTr l (b + 1)
      have hd_one : degTr (1 : TropPoly (Literal V)) = 0 := by simp [degTr_def]
      have hda1 : degTr (X l ^ (b + 1) + X l.negate ^ (i + 2) : TropPoly (Literal V)) ≤
          b + i + 4 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((bool01_pow_degTr l (b + 1)).trans (by omega))
          ((bool01_pow_degTr l.negate (i + 2)).trans (by omega)))
      have hda1' : degTr (X l ^ (b + 1) + X l.negate ^ (i + 1 + 1) : TropPoly (Literal V)) ≤
          b + i + 4 := hda1
      have hda2 : degTr (X l ^ (b + 1) + X l.negate ^ (i + 1) : TropPoly (Literal V)) ≤
          b + i + 3 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((bool01_pow_degTr l (b + 1)).trans (by omega))
          ((bool01_pow_degTr l.negate (i + 1)).trans (by omega)))
      have hda3 : degTr (X l ^ (b + 1) + (X l ^ (b + 1) + X l.negate ^ (i + 2)) :
          TropPoly (Literal V)) ≤ b + i + 4 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((bool01_pow_degTr l (b + 1)).trans (by omega)) hda1)
      omega
    · simp only [TreeMPPC.coeffsIn_trans, TreeMPPC.coeffsIn_cast]
      refine ⟨add_coeff_bounds (bool01_pow_coeffsIn l (b + 1))
          (bool01_pow_coeffsIn l.negate (i + 2)), h1C, ?_, ih.2.2.2⟩
      exact ⟨add_coeff_bounds (bool01_pow_coeffsIn l (b + 1))
          (add_coeff_bounds (bool01_pow_coeffsIn l (b + 1))
            (bool01_pow_coeffsIn l.negate (i + 2))),
        add_coeff_bounds (bool01_pow_coeffsIn l (b + 1)) (bool01_pow_coeffsIn l.negate (i + 1)),
        hpoly.2.2.2, hτ3.2.2.2⟩

/-- **Lemma 19, symmetrical inequality (4)**: `x^i ⊕ \bar{x}^b ≤ 0` (`(X l ^ i + X l.negate ^ b,
1)`) for `1 ≤ i ≤ b` in treelike `MP-PCR`. -/
@[expose] noncomputable def lemma19_eq4_symm {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b i : ℕ) :
    TreeMPPC useRes S (X l ^ (i + 1) + X l.negate ^ (b + 1), 1) :=
  (lemma19_eq4 hbool l.negate b i).cast (by simp [add_comm])

end Lemma19

section EncodingEquiv

/-- Tropical monomial term representing the product of literals in a clause. -/
@[expose] noncomputable def clauseTerm {V : Type*} : List (Literal V) → TropTerm (Literal V)
  | [] => TropTerm.const 0
  | l :: t => (TropTerm.var l).mul (clauseTerm t)

theorem clauseTerm_toPoly {V : Type*} (c : Clause V) :
    (clauseTerm c).toPoly = (c.map fun l => X l).prod := by
  induction c with
  | nil => simp [clauseTerm]
  | cons l t ih => simp [clauseTerm, TropTerm.toPoly_mul, TropTerm.toPoly_var, ih]

theorem clauseTerm_degTr {V : Type*} (c : Clause V) :
    (clauseTerm c).degTr ≤ c.length := by
  induction c with
  | nil => simp [clauseTerm, TropTerm.degTr_def, TropTerm.const_def]
  | cons l t ih =>
    have hm := tropTerm_mul_degTr (TropTerm.var l) (clauseTerm t)
    have hv : (TropTerm.var l : TropTerm (Literal V)).degTr = 1 := by
      simp [TropTerm.degTr_def, TropTerm.var_def]
    change ((TropTerm.var l).mul (clauseTerm t)).degTr ≤ t.length + 1
    rw [hm, hv]
    exact (Nat.add_le_add_left ih 1).trans_eq (Nat.add_comm 1 t.length)

theorem clauseTerm_coeff_zero {V : Type*} (c : Clause V) :
    (clauseTerm c).coeff = (0 : WithTop ℚ) := by
  induction c with
  | nil => rfl
  | cons _ t ih => simp [clauseTerm, TropTerm.mul_def, TropTerm.var_def, ih]

/-- Helper: `0 ≤ ∏_{l ∈ c} l` (`1 ≤ (c.map X).prod`) in treelike `MP-PCR`. -/
@[expose] noncomputable def clauseOneLeProd {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) :
    (c : Clause V) → TreeMPPC useRes S (1, (c.map fun l => X l).prod)
  | [] => (TreeMPPC.zero_le_zero).cast (by simp)
  | l :: t =>
    have τ₁ : TreeMPPC useRes S (1, (t.map fun u => X u).prod) := clauseOneLeProd hbool t
    have hmul : ((clauseTerm t).toPoly * 1, (clauseTerm t).toPoly * X l) =
        ((t.map fun u => X u).prod, ((l :: t).map fun u => X u).prod) := by
      simp [clauseTerm_toPoly, mul_comm]
    have τ₂ : TreeMPPC useRes S ((t.map fun u => X u).prod, ((l :: t).map fun u => X u).prod) :=
      (TreeMPPC.mulTerm (clauseTerm t) (treeZeroLeVar hbool l)).cast hmul
    TreeMPPC.trans τ₁ τ₂

theorem clauseOneLeProd_bounds {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (c : Clause V) :
    (clauseOneLeProd (useRes := useRes) hbool c).numNodes ≤ 10 * c.length + 1 ∧
    (clauseOneLeProd (useRes := useRes) hbool c).totalTerms ≤ 30 * c.length + 2 ∧
    (clauseOneLeProd (useRes := useRes) hbool c).maxDeg ≤ c.length + 1 ∧
    (clauseOneLeProd (useRes := useRes) hbool c).CoeffsIn 0 0 := by
  have h1C : ∀ m ∈ (1 : TropPoly (Literal V)).support,
      ∃ q : ℚ, (1 : TropPoly (Literal V)).coeff m = ofRat q ∧ 0 ≤ q ∧ q ≤ 0 :=
    fun m hm => ⟨0, coeff_one_eq_ofRat m hm, le_rfl, le_rfl⟩
  have hprodC : ∀ cs : Clause V,
    ∀ m ∈ ((cs.map fun l => (X l : TropPoly (Literal V))).prod).support,
      ∃ q : ℚ, (cs.map fun l => (X l : TropPoly (Literal V))).prod.coeff m = ofRat q ∧
        0 ≤ q ∧ q ≤ 0 := by
    intro cs
    exact poly_prod_coeffsIn_zero (cs.map fun l => X l) fun p hp => by
      rw [List.mem_map] at hp; obtain ⟨l, _, rfl⟩ := hp; exact ⟨l, rfl⟩
  have hprodN : ∀ cs : Clause V, numTerms (cs.map fun l => (X l : TropPoly (Literal V))).prod ≤ 1 :=
    fun cs => poly_prod_numTerms_le_one (cs.map fun l => X l) fun p hp => by
      rw [List.mem_map] at hp; obtain ⟨l, _, rfl⟩ := hp; exact ⟨l, rfl⟩
  have hprodD : ∀ cs : Clause V,
      degTr (cs.map fun l => (X l : TropPoly (Literal V))).prod ≤ cs.length := by
    intro cs
    have := poly_prod_degTr_le (cs.map fun l => X l) fun p hp => by
      rw [List.mem_map] at hp; obtain ⟨l, _, rfl⟩ := hp; exact ⟨l, rfl⟩
    simpa using this
  induction c with
  | nil =>
    rw [clauseOneLeProd]
    simp only [TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
      TreeMPPC.coeffsIn_cast, List.length_nil]
    simp
  | cons l t ih =>
    rw [clauseOneLeProd]
    obtain ⟨hzN, hzT, hzD, hzC⟩ := treeZeroLeVar_bounds (useRes := useRes) hbool l
    obtain ⟨ihN, ihT, ihD, ihC⟩ := ih
    have h1n : numTerms (1 : TropPoly (Literal V)) ≤ 1 := by
      rw [numTerms_def, ← MvPolynomial.C_1, MvPolynomial.C_apply]
      exact card_support_monomial_le_one _ _
    have h1d : degTr (1 : TropPoly (Literal V)) = 0 := by simp [degTr_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [TreeMPPC.numNodes_trans, TreeMPPC.numNodes_mulTerm, TreeMPPC.numNodes_cast,
      List.length_cons]; omega
    · simp only [TreeMPPC.totalTerms_trans, TreeMPPC.totalTerms_mulTerm, TreeMPPC.totalTerms_cast,
      List.length_cons,
        clauseTerm_toPoly, mul_one]
      have hn2 := hprodN t; have hn3 := hprodN (l :: t)
      have hn4 : numTerms ((t.map fun u => (X u : TropPoly (Literal V))).prod * X l) ≤ 1 := by
        simpa [mul_comm] using hn3
      omega
    · simp only [TreeMPPC.maxDeg_trans, TreeMPPC.maxDeg_mulTerm, TreeMPPC.maxDeg_cast,
      List.length_cons,
        clauseTerm_toPoly, mul_one]
      have hd2 := hprodD t
      have hd3 : degTr ((l :: t).map fun u => (X u : TropPoly (Literal V))).prod ≤
          t.length + 1 := by
        simpa [List.length_cons] using hprodD (l :: t)
      have hd4 : degTr ((t.map fun u => (X u : TropPoly (Literal V))).prod * X l) ≤
          t.length + 1 := by
        simpa [mul_comm] using hd3
      have htd := clauseTerm_degTr t
      omega
    · simp only [TreeMPPC.coeffsIn_trans, TreeMPPC.coeffsIn_mulTerm, TreeMPPC.coeffsIn_cast]
      refine ⟨h1C, hprodC (l :: t), ihC, ⟨fun q hq => by
        rw [clauseTerm_coeff_zero] at hq
        have : q = 0 := WithTop.coe_inj.1 hq.symm
        subst this; exact ⟨le_rfl, le_rfl⟩,
        ?_, ?_, hzC⟩⟩
      · rw [clauseTerm_toPoly, mul_one]; exact hprodC t
      · rw [clauseTerm_toPoly, mul_comm]; simpa [List.map_cons,
        List.prod_cons] using hprodC (l :: t)

/-- Treelike `MP-PC` derivation of `1 ≤ X l.negate * ∏_{u ∈ c} X u` for `l ∈ c`. -/
@[expose] noncomputable def clauseLitOneLeProd {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (c : Clause V)
    (l : Literal V) (hl : l ∈ c) :
    TreeMPPC useRes S (C (ofRat 1), X l.negate * (c.map fun u => X u).prod) := by
  classical
  have hc : ∃ pre suff : List (Literal V), c = pre ++ l :: suff := List.mem_iff_append.1 hl
  let pre := hc.choose
  let suff := hc.choose_spec.choose
  have hceq : c = pre ++ l :: suff := hc.choose_spec.choose_spec
  let rest := pre ++ suff
  have hprod_eq : (c.map fun u => (X u : TropPoly (Literal V))).prod =
      X l * (rest.map fun u => X u).prod := by
    rw [hceq]
    simp [rest, List.map_append, List.prod_append, List.map_cons, List.prod_cons, mul_left_comm]
  have τ₁ : TreeMPPC useRes S (C (ofRat 1), C (ofRat 1) * (rest.map fun u => X u).prod) := by
    have h : ((TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly * 1,
        (TropTerm.const (1 : ℚ) : TropTerm (Literal V)).toPoly * (rest.map fun u => X u).prod) =
        (C (ofRat 1), C (ofRat 1) * (rest.map fun u => X u).prod) := by
      simp [TropTerm.toPoly_const, ofRat_def]
    exact (TreeMPPC.mulTerm (TropTerm.const (1 : ℚ)) (clauseOneLeProd hbool rest)).cast h
  have τ₂ : TreeMPPC useRes S
      (C (ofRat 1) * (rest.map fun u => X u).prod, X l.negate * (c.map fun u => X u).prod) := by
    have h : ((clauseTerm rest).toPoly * C (ofRat 1),
        (clauseTerm rest).toPoly * (X l * X l.negate)) =
        (C (ofRat 1) * (rest.map fun u => X u).prod, X l.negate * (c.map fun u => X u).prod) := by
      rw [clauseTerm_toPoly, hprod_eq]
      exact Prod.ext (mul_comm _ _) (by ring)
    exact (TreeMPPC.mulTerm (clauseTerm rest)
      (TreeMPPC.ax (hbool (mem_bool01Axioms_le_mul l)))).cast h
  exact TreeMPPC.trans τ₁ τ₂

/-- Treelike `MP-PC` derivation of `1 ≤ (∑_{l ∈ ls} X l.negate) * ∏_{u ∈ c} X u`. -/
@[expose] noncomputable def clauseListOneLeSumMul {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (c : Clause V) :
    (ls : List (Literal V)) → ls ≠ [] → (∀ l ∈ ls, l ∈ c) →
    TreeMPPC useRes S (C (ofRat 1), (ls.map fun l => X l.negate).sum * (c.map fun u => X u).prod)
  | [], hne, _ => absurd rfl hne
  | [l], _, hl =>
    (clauseLitOneLeProd hbool c l (hl l List.mem_cons_self)).cast (by simp)
  | l₁ :: l₂ :: t, _, hl =>
    have τ₁ : TreeMPPC useRes S (C (ofRat 1), X l₁.negate * (c.map fun u => X u).prod) :=
      clauseLitOneLeProd hbool c l₁ (hl l₁ List.mem_cons_self)
    have τ₂ : TreeMPPC useRes S
        (C (ofRat 1), ((l₂ :: t).map fun l => X l.negate).sum * (c.map fun u => X u).prod) :=
      clauseListOneLeSumMul hbool c (l₂ :: t) (by simp) fun u hu => hl u (List.mem_cons_of_mem _ hu)
    have hcast : (C (ofRat 1) + C (ofRat 1),
        X l₁.negate * (c.map fun u => X u).prod +
          ((l₂ :: t).map fun l => X l.negate).sum * (c.map fun u => X u).prod) =
        (C (ofRat 1), ((l₁ :: l₂ :: t).map fun l => X l.negate).sum *
          (c.map fun u => X u).prod) := by
      simp [trop_add_self, add_mul]
    (TreeMPPC.add τ₁ τ₂).cast hcast

/-- **Encoding `(D)` implies encoding `(I)`** in treelike `MP-PCR`, with `O(|c|^2)` nodes
and terms, tropical degree `O(|c|)`, and coefficients in `[0, 1]`. -/
@[expose] noncomputable def clauseDToI {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (c : Clause V)
    (hD : clauseToD c ∈ S) : TreeMPPC useRes S (clauseToI c) :=
  match c with
  | [] =>
    have τ₁ : TreeMPPC useRes S (C (ofRat 1), 0) := TreeMPPC.weak (C (ofRat 1))
    have τ₂ : TreeMPPC useRes S (0, 1) := TreeMPPC.ax hD
    (TreeMPPC.trans τ₁ τ₂).cast (by simp [clauseToI_def])
  | l :: t =>
    have τ₁ := clauseListOneLeSumMul hbool (l :: t) (l :: t) (by simp) fun _ hu => hu
    have hcast : ((clauseTerm (l :: t)).toPoly * (((l :: t).map fun u => X u.negate).sum),
        (clauseTerm (l :: t)).toPoly * 1) =
        (((l :: t).map fun u => X u.negate).sum * ((l :: t).map fun u => X u).prod,
         ((l :: t).map fun u => X u).prod) := by
      simp [clauseTerm_toPoly, mul_comm]
    have τ₂ : TreeMPPC useRes S
        (((l :: t).map fun u => X u.negate).sum * ((l :: t).map fun u => X u).prod,
         ((l :: t).map fun u => X u).prod) :=
      (TreeMPPC.mulTerm (clauseTerm (l :: t)) (TreeMPPC.ax hD)).cast hcast
    TreeMPPC.trans τ₁ τ₂

/-- Helper: `(c.map X).prod + (c.map (fun l => X l.negate)).sum ≤ 0` (`1`) in treelike
`MP-PCR` using only zero finite coefficients. -/
@[expose] noncomputable def clauseProdAddSumLeOne {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) :
    (c : Clause V) →
    TreeMPPC useRes S ((c.map fun l => X l).prod + (c.map fun l => X l.negate).sum, 1)
  | [] => (TreeMPPC.zero_le_zero).cast (by simp)
  | l :: t =>
    have ih := clauseProdAddSumLeOne hbool t
    have τ₁ : TreeMPPC useRes S
        (X l * (t.map fun u => X u).prod + X l.negate * (t.map fun u => X u).prod,
         (t.map fun u => X u).prod) := by
      have h : ((clauseTerm t).toPoly * (X l + X l.negate), (clauseTerm t).toPoly * 1) =
          (X l * (t.map fun u => X u).prod + X l.negate * (t.map fun u => X u).prod,
           (t.map fun u => X u).prod) := by
        rw [clauseTerm_toPoly, mul_add, mul_one]
        congr 1
        simp [mul_comm]
      exact (TreeMPPC.mulTerm (clauseTerm t)
        (TreeMPPC.ax (hbool (mem_bool01Axioms_add_le l)))).cast h
    have τ₂ : TreeMPPC useRes S (X l.negate, X l.negate * (t.map fun u => X u).prod) := by
      have h : ((TropTerm.var l.negate).toPoly * 1,
          (TropTerm.var l.negate).toPoly * (t.map fun u => X u).prod) =
          (X l.negate, X l.negate * (t.map fun u => X u).prod) := by
        simp [TropTerm.toPoly_var]
      exact (TreeMPPC.mulTerm (TropTerm.var l.negate) (clauseOneLeProd hbool t)).cast h
    have τ₃ : TreeMPPC useRes S
        (X l * (t.map fun u => X u).prod + X l.negate, (t.map fun u => X u).prod) :=
      treeSubstLeft τ₁ τ₂
    have τ₄ : TreeMPPC useRes S
        (X l * (t.map fun u => X u).prod + X l.negate + (t.map fun u => X u.negate).sum,
         (t.map fun u => X u).prod + (t.map fun u => X u.negate).sum) :=
      TreeMPPC.add τ₃ (treePolyLeSelf _)
    have τ₅ : TreeMPPC useRes S
        (((l :: t).map fun u => X u).prod + ((l :: t).map fun u => X u.negate).sum,
         (t.map fun u => X u).prod + (t.map fun u => X u.negate).sum) :=
      τ₄.cast (by simp [List.map_cons, List.prod_cons, List.sum_cons, add_assoc])
    TreeMPPC.trans τ₅ ih

/-- **Encoding `(I)` implies encoding `(D)`** in treelike `MP-PCR` for any nonempty clause
`l :: t`, using coefficients in `[-1, 1]`. -/
@[expose] noncomputable def clauseIToD {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S)
    (l : Literal V) (t : Clause V) (hI : clauseToI (l :: t) ∈ S) :
    TreeMPPC useRes S (clauseToD (l :: t)) := by
  have τ₁ : TreeMPPC useRes S
      (C (ofRat 1) * X l.negate, (X l * X l.negate) * (t.map fun u => X u).prod) := by
    have h : ((TropTerm.var l.negate).toPoly * C (ofRat 1),
        (TropTerm.var l.negate).toPoly * ((l :: t).map fun u => X u).prod) =
        (C (ofRat 1) * X l.negate, (X l * X l.negate) * (t.map fun u => X u).prod) := by
      simp only [TropTerm.toPoly_var, List.map_cons, List.prod_cons]
      exact Prod.ext (by ring) (by ring)
    exact (TreeMPPC.mulTerm (TropTerm.var l.negate) (TreeMPPC.ax hI)).cast h
  have τ₂ : TreeMPPC useRes S
      ((X l * X l.negate) * (t.map fun u => X u).prod,
        C (ofRat 1) * (t.map fun u => X u).prod) := by
    have h : ((clauseTerm t).toPoly * (X l * X l.negate),
        (clauseTerm t).toPoly * C (ofRat 1)) =
        ((X l * X l.negate) * (t.map fun u => X u).prod,
         C (ofRat 1) * (t.map fun u => X u).prod) := by
      simp only [clauseTerm_toPoly]
      exact Prod.ext (by ring) (by ring)
    exact (TreeMPPC.mulTerm (clauseTerm t)
      (TreeMPPC.ax (hbool (mem_bool01Axioms_mul_le l)))).cast h
  have τ₃ : TreeMPPC useRes S
      (C (ofRat 1) * X l.negate, C (ofRat 1) * (t.map fun u => X u).prod) :=
    TreeMPPC.trans τ₁ τ₂
  have τ₄ : TreeMPPC useRes S (X l.negate, (t.map fun u => X u).prod) := by
    have h : ((TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).toPoly * (C (ofRat 1) * X l.negate),
        (TropTerm.const (-1 : ℚ) : TropTerm (Literal V)).toPoly *
          (C (ofRat 1) * (t.map fun u => X u).prod)) =
        (X l.negate, (t.map fun u => X u).prod) := by
      simp only [TropTerm.toPoly_const, ← mul_assoc, ← C_mul]
      have hneg1 : (MinTropical.trop ((-1 : ℚ) : WithTop ℚ)) * ofRat 1 = 1 := by
        change ofRat (-1) * ofRat 1 = ofRat 0
        rw [← ofRat_add]
        simp
      rw [hneg1, C_1, one_mul, one_mul]
    exact (TreeMPPC.mulTerm (TropTerm.const (-1 : ℚ)) τ₃).cast h
  have τ₅ := treeSubstLeftFirst (clauseProdAddSumLeOne hbool t) τ₄
  exact τ₅.cast (by simp [clauseToD_def])

theorem lemma19_eq4_symm_def {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) (b i : ℕ) :
    lemma19_eq4_symm (useRes := useRes) hbool l b i =
      (lemma19_eq4 hbool l.negate b i).cast (by simp [add_comm]) := rfl

end EncodingEquiv

end Papers.lipics_stacs_2025_8
