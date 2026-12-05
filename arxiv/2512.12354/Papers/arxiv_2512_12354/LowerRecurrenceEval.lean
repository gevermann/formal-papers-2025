module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Aram Tangboonduangjit,
   "Arndt and Carlitz Compositions", arXiv:2512.12354, https://arxiv.org/abs/2512.12354v1, DOI:
   https://doi.org/10.1016/j.tcs.2026.116156. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12354.LowerRecurrenceMaps
public import Papers.arxiv_2512_12354.CompositionTables

/-!
# Branch Evaluators, Odd-Length Equivalence, and Section 2 Tribonacci Recurrence

Formalizes the subtype-bundled branch evaluators for lower-bounded recurrence list maps, the
shared odd-length bijection `Papers.arxiv_2512_12354.oddPairwiseEquiv`, and the Section 2
parity bijections, tribonacci recurrence, and `n = 6` table verification for `CA(n)` from
Brian Hopkins and Aram Tangboonduangjit, *"Arndt and Carlitz Compositions"*
(`ArndtCarlitz.tex`, `arXiv:2512.12354`, Section 2):

- **Branch validity and dependent dispatch evaluators**:
  `Papers.arxiv_2512_12354.lowerEvenEval`,
  `Papers.arxiv_2512_12354.lowerPrevEval`,
  `Papers.arxiv_2512_12354.lowerFromInlEval`, and
  `Papers.arxiv_2512_12354.lowerFromInlOne` with their branch validity and `@[simp]` evaluation
  lemmas.
- **Shared odd-length bijection**: `Papers.arxiv_2512_12354.oddPairwiseEquiv` for arbitrary
  even-pair predicates `Papers.arxiv_2512_12354.PairwiseEvenRel R`.
- **Section 2 parity bijections and tribonacci recurrence**:
  `Papers.arxiv_2512_12354.carlitzArndtOddEquiv`,
  `Papers.arxiv_2512_12354.caOddCount_succ_eq`,
  `Papers.arxiv_2512_12354.carlitzArndtEvenEquiv`,
  `Papers.arxiv_2512_12354.caEvenCount_add_three`,
  `Papers.arxiv_2512_12354.carlitzArndtEquivPredSum`,
  `Papers.arxiv_2512_12354.caCount_add_three`,
  `Papers.arxiv_2512_12354.caCount_rec` (`1, 1, 3`), and
  `Papers.arxiv_2512_12354.carlitzArndtBij_table_n6` (`9 + 8` pairs).

## Main declarations

- `Papers.arxiv_2512_12354.lowerEvenEval`, `Papers.arxiv_2512_12354.lowerPrevEval`,
  `Papers.arxiv_2512_12354.lowerFromInlEval`, `Papers.arxiv_2512_12354.lowerFromInlOne`.
- `Papers.arxiv_2512_12354.oddPairwiseEquiv`.
- `Papers.arxiv_2512_12354.carlitzArndtOddEquiv`,
  `Papers.arxiv_2512_12354.caOddCount_succ_eq`,
  `Papers.arxiv_2512_12354.carlitzArndtEvenEquiv`,
  `Papers.arxiv_2512_12354.caEvenCount_add_three`,
  `Papers.arxiv_2512_12354.carlitzArndtEquivPredSum`,
  `Papers.arxiv_2512_12354.caCount_add_three`, `Papers.arxiv_2512_12354.caCount_zero`,
  `Papers.arxiv_2512_12354.caCount_one`, `Papers.arxiv_2512_12354.caCount_two`,
  `Papers.arxiv_2512_12354.caCount_three`, `Papers.arxiv_2512_12354.caCount_rec`,
  `Papers.arxiv_2512_12354.carlitzArndtBij_table_n6`.

## Source correspondence

Source file: `ArndtCarlitz.tex` (`arXiv:2512.12354`):

- Section 2 (`\label{k=1}`, `\eqref{k=1odd}`, `\eqref{k=1even}`, Table `\label{tabcabij}`):
  `Papers.arxiv_2512_12354.carlitzArndtOddEquiv`,
  `Papers.arxiv_2512_12354.caOddCount_succ_eq`,
  `Papers.arxiv_2512_12354.carlitzArndtEvenEquiv`,
  `Papers.arxiv_2512_12354.caEvenCount_add_three`,
  `Papers.arxiv_2512_12354.carlitzArndtEquivPredSum`,
  `Papers.arxiv_2512_12354.caCount_add_three`, `Papers.arxiv_2512_12354.caCount_zero`,
  `Papers.arxiv_2512_12354.caCount_one`, `Papers.arxiv_2512_12354.caCount_two`,
  `Papers.arxiv_2512_12354.caCount_three`, `Papers.arxiv_2512_12354.caCount_rec`,
  `Papers.arxiv_2512_12354.carlitzArndtBij_table_n6`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12354

open Combinatorics
open scoped Finset

/-! ### Branch validity lemmas and dependent dispatch evaluators -/

/-- Branch validity for `lowerEvenToSumList` returning `Sum.inl`. -/
theorem lowerEven_inl_valid {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hlen : l.length % 2 = 0) (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerEvenToSumList k l = Sum.inl r) :
    (∀ x ∈ r, 1 ≤ x) ∧ r.sum + 2 = l.sum ∧ PairwiseEvenRel (diffGe k) r := by
  have hv := lowerEvenToSumList_valid hk hne hlen hpos hrel; rwa [hres] at hv

/-- `lowerEvenToSumList` never returns `Sum.inr (Sum.inl _)`. -/
theorem lowerEven_not_inr_inl {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hlen : l.length % 2 = 0) (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerEvenToSumList k l = Sum.inr (Sum.inl r)) : False := by
  have hv := lowerEvenToSumList_valid hk hne hlen hpos hrel; rwa [hres] at hv

/-- Branch validity for `lowerEvenToSumList` returning `Sum.inr (Sum.inr _)`. -/
theorem lowerEven_inr_inr_valid {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hlen : l.length % 2 = 0) (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerEvenToSumList k l = Sum.inr (Sum.inr r)) :
    (∀ x ∈ r, 1 ≤ x) ∧ r.sum + k + 2 = l.sum ∧ PairwiseEvenRel (diffGe k) r := by
  have hv := lowerEvenToSumList_valid hk hne hlen hpos hrel; rwa [hres] at hv

/-- Branch validity for `lowerPrevToSumList` returning `Sum.inl`. -/
theorem lowerPrev_inl_valid {k : ℕ} (hk : 2 ≤ k) {l r : List ℕ}
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerPrevToSumList k l = Sum.inl r) :
    (∀ x ∈ r, 1 ≤ x) ∧ r.sum = l.sum + 1 ∧ PairwiseEvenRel (diffGe k) r := by
  have hv := lowerPrevToSumList_valid hk hpos hrel; rwa [hres] at hv

/-- Branch validity for `lowerPrevToSumList` returning `Sum.inr (Sum.inl _)`. -/
theorem lowerPrev_inr_inl_valid {k : ℕ} (hk : 2 ≤ k) {l r : List ℕ}
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerPrevToSumList k l = Sum.inr (Sum.inl r)) :
    (∀ x ∈ r, 1 ≤ x) ∧ r.sum + (k - 1) = l.sum ∧ PairwiseEvenRel (diffGe k) r := by
  have hv := lowerPrevToSumList_valid hk hpos hrel; rwa [hres] at hv

/-- `lowerPrevToSumList` never returns `Sum.inr (Sum.inr _)`. -/
theorem lowerPrev_not_inr_inr {k : ℕ} (hk : 2 ≤ k) {l r : List ℕ}
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerPrevToSumList k l = Sum.inr (Sum.inr r)) : False := by
  have hv := lowerPrevToSumList_valid hk hpos hrel; rwa [hres] at hv

/-- Branch validity for `lowerFromInlList` returning `Sum.inl`. -/
theorem lowerFromInl_inl_valid {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerFromInlList k l = Sum.inl r) :
    (∀ x ∈ r, 1 ≤ x) ∧ r.sum = l.sum + 2 ∧ r.length % 2 = 0 ∧
      PairwiseEvenRel (diffGe k) r := by
  have hv := lowerFromInlList_valid hk hne hpos hrel; rwa [hres] at hv

/-- Branch validity for `lowerFromInlList` returning `Sum.inr`. -/
theorem lowerFromInl_inr_valid {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerFromInlList k l = Sum.inr r) :
    (∀ x ∈ r, 1 ≤ x) ∧ r.sum + 1 = l.sum ∧ PairwiseEvenRel (diffGe k) r := by
  have hv := lowerFromInlList_valid hk hne hpos hrel; rwa [hres] at hv

/-- Dependent dispatch helper for `lowerEvenEval`. -/
def lowerEvenEvalAux {k : ℕ} (hk : 1 ≤ k) (l : List ℕ) (hne : l ≠ [])
    (hlen : l.length % 2 = 0) (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l) :
    (x : List ℕ ⊕ (List ℕ ⊕ List ℕ)) → lowerEvenToSumList k l = x →
      { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum + 2 = l.sum ∧ PairwiseEvenRel (diffGe k) r } ⊕
        { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum + k + 2 = l.sum ∧ PairwiseEvenRel (diffGe k) r }
  | Sum.inl r, h => Sum.inl ⟨r, lowerEven_inl_valid hk hne hlen hpos hrel h⟩
  | Sum.inr (Sum.inl _r), h => False.elim (lowerEven_not_inr_inl hk hne hlen hpos hrel h)
  | Sum.inr (Sum.inr r), h => Sum.inr ⟨r, lowerEven_inr_inr_valid hk hne hlen hpos hrel h⟩

lemma lowerEvenEvalAux_eq_inl {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hlen : l.length % 2 = 0) (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    {x : List ℕ ⊕ (List ℕ ⊕ List ℕ)} (hx : lowerEvenToSumList k l = x) (heq : x = Sum.inl r) :
    lowerEvenEvalAux hk l hne hlen hpos hrel x hx =
      Sum.inl ⟨r, lowerEven_inl_valid hk hne hlen hpos hrel (hx.trans heq)⟩ := by subst heq; rfl

lemma lowerEvenEvalAux_eq_inr {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hlen : l.length % 2 = 0) (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    {x : List ℕ ⊕ (List ℕ ⊕ List ℕ)} (hx : lowerEvenToSumList k l = x)
    (heq : x = Sum.inr (Sum.inr r)) :
    lowerEvenEvalAux hk l hne hlen hpos hrel x hx =
      Sum.inr ⟨r, lowerEven_inr_inr_valid hk hne hlen hpos hrel (hx.trans heq)⟩ := by subst heq; rfl

/-- Evaluates `lowerEvenToSumList` bundled with validity proofs. -/
def lowerEvenEval {k : ℕ} (hk : 1 ≤ k) (l : List ℕ) (hne : l ≠ []) (hlen : l.length % 2 = 0)
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l) :
    { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum + 2 = l.sum ∧ PairwiseEvenRel (diffGe k) r } ⊕
      { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum + k + 2 = l.sum ∧ PairwiseEvenRel (diffGe k) r } :=
  lowerEvenEvalAux hk l hne hlen hpos hrel (lowerEvenToSumList k l) rfl

theorem lowerEvenEval_def {k : ℕ} (hk : 1 ≤ k) (l : List ℕ) (hne : l ≠ [])
    (hlen : l.length % 2 = 0) (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l) :
    lowerEvenEval hk l hne hlen hpos hrel =
      lowerEvenEvalAux hk l hne hlen hpos hrel (lowerEvenToSumList k l) rfl := by rfl

@[simp] theorem lowerEvenEval_eq_inl {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hlen : l.length % 2 = 0) (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerEvenToSumList k l = Sum.inl r) :
    lowerEvenEval hk l hne hlen hpos hrel =
      Sum.inl ⟨r, lowerEven_inl_valid hk hne hlen hpos hrel hres⟩ :=
  lowerEvenEvalAux_eq_inl hk hne hlen hpos hrel rfl hres

@[simp] theorem lowerEvenEval_eq_inr {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hlen : l.length % 2 = 0) (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerEvenToSumList k l = Sum.inr (Sum.inr r)) :
    lowerEvenEval hk l hne hlen hpos hrel =
      Sum.inr ⟨r, lowerEven_inr_inr_valid hk hne hlen hpos hrel hres⟩ :=
  lowerEvenEvalAux_eq_inr hk hne hlen hpos hrel rfl hres

/-- Dependent dispatch helper for `lowerPrevEval`. -/
def lowerPrevEvalAux {k : ℕ} (hk : 2 ≤ k) (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hrel : PairwiseEvenRel (diffGe k) l) :
    (x : List ℕ ⊕ (List ℕ ⊕ List ℕ)) → lowerPrevToSumList k l = x →
      { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum = l.sum + 1 ∧ PairwiseEvenRel (diffGe k) r } ⊕
        { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum + (k - 1) = l.sum ∧ PairwiseEvenRel (diffGe k) r }
  | Sum.inl r, h => Sum.inl ⟨r, lowerPrev_inl_valid hk hpos hrel h⟩
  | Sum.inr (Sum.inl r), h => Sum.inr ⟨r, lowerPrev_inr_inl_valid hk hpos hrel h⟩
  | Sum.inr (Sum.inr _r), h => False.elim (lowerPrev_not_inr_inr hk hpos hrel h)

lemma lowerPrevEvalAux_eq_inl {k : ℕ} (hk : 2 ≤ k) {l r : List ℕ}
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    {x : List ℕ ⊕ (List ℕ ⊕ List ℕ)} (hx : lowerPrevToSumList k l = x) (heq : x = Sum.inl r) :
    lowerPrevEvalAux hk l hpos hrel x hx =
      Sum.inl ⟨r, lowerPrev_inl_valid hk hpos hrel (hx.trans heq)⟩ := by subst heq; rfl

lemma lowerPrevEvalAux_eq_inr {k : ℕ} (hk : 2 ≤ k) {l r : List ℕ}
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    {x : List ℕ ⊕ (List ℕ ⊕ List ℕ)} (hx : lowerPrevToSumList k l = x)
    (heq : x = Sum.inr (Sum.inl r)) :
    lowerPrevEvalAux hk l hpos hrel x hx =
      Sum.inr ⟨r, lowerPrev_inr_inl_valid hk hpos hrel (hx.trans heq)⟩ := by subst heq; rfl

/-- Evaluates `lowerPrevToSumList` bundled with validity proofs. -/
def lowerPrevEval {k : ℕ} (hk : 2 ≤ k) (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hrel : PairwiseEvenRel (diffGe k) l) :
    { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum = l.sum + 1 ∧ PairwiseEvenRel (diffGe k) r } ⊕
      { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum + (k - 1) = l.sum ∧ PairwiseEvenRel (diffGe k) r } :=
  lowerPrevEvalAux hk l hpos hrel (lowerPrevToSumList k l) rfl

theorem lowerPrevEval_def {k : ℕ} (hk : 2 ≤ k) (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hrel : PairwiseEvenRel (diffGe k) l) :
    lowerPrevEval hk l hpos hrel =
      lowerPrevEvalAux hk l hpos hrel (lowerPrevToSumList k l) rfl := by rfl

@[simp] theorem lowerPrevEval_eq_inl {k : ℕ} (hk : 2 ≤ k) {l r : List ℕ}
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerPrevToSumList k l = Sum.inl r) :
    lowerPrevEval hk l hpos hrel = Sum.inl ⟨r, lowerPrev_inl_valid hk hpos hrel hres⟩ :=
  lowerPrevEvalAux_eq_inl hk hpos hrel rfl hres

@[simp] theorem lowerPrevEval_eq_inr {k : ℕ} (hk : 2 ≤ k) {l r : List ℕ}
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerPrevToSumList k l = Sum.inr (Sum.inl r)) :
    lowerPrevEval hk l hpos hrel =
      Sum.inr ⟨r, lowerPrev_inr_inl_valid hk hpos hrel hres⟩ :=
  lowerPrevEvalAux_eq_inr hk hpos hrel rfl hres

/-- Dependent dispatch helper for `lowerFromInlEval`. -/
def lowerFromInlEvalAux {k : ℕ} (hk : 1 ≤ k) (l : List ℕ) (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l) :
    (x : List ℕ ⊕ List ℕ) → lowerFromInlList k l = x →
      { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum = l.sum + 2 ∧ r.length % 2 = 0 ∧
          PairwiseEvenRel (diffGe k) r } ⊕
        { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum + 1 = l.sum ∧ PairwiseEvenRel (diffGe k) r }
  | Sum.inl r, h => Sum.inl ⟨r, lowerFromInl_inl_valid hk hne hpos hrel h⟩
  | Sum.inr r, h => Sum.inr ⟨r, lowerFromInl_inr_valid hk hne hpos hrel h⟩

lemma lowerFromInlEvalAux_eq_inl {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    {x : List ℕ ⊕ List ℕ} (hx : lowerFromInlList k l = x) (heq : x = Sum.inl r) :
    lowerFromInlEvalAux hk l hne hpos hrel x hx =
      Sum.inl ⟨r, lowerFromInl_inl_valid hk hne hpos hrel (hx.trans heq)⟩ := by subst heq; rfl

lemma lowerFromInlEvalAux_eq_inr {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    {x : List ℕ ⊕ List ℕ} (hx : lowerFromInlList k l = x) (heq : x = Sum.inr r) :
    lowerFromInlEvalAux hk l hne hpos hrel x hx =
      Sum.inr ⟨r, lowerFromInl_inr_valid hk hne hpos hrel (hx.trans heq)⟩ := by subst heq; rfl

/-- Evaluates `lowerFromInlList` bundled with validity proofs. -/
def lowerFromInlEval {k : ℕ} (hk : 1 ≤ k) (l : List ℕ) (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l) :
    { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum = l.sum + 2 ∧ r.length % 2 = 0 ∧
        PairwiseEvenRel (diffGe k) r } ⊕
      { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum + 1 = l.sum ∧ PairwiseEvenRel (diffGe k) r } :=
  lowerFromInlEvalAux hk l hne hpos hrel (lowerFromInlList k l) rfl

theorem lowerFromInlEval_def {k : ℕ} (hk : 1 ≤ k) (l : List ℕ) (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l) :
    lowerFromInlEval hk l hne hpos hrel =
      lowerFromInlEvalAux hk l hne hpos hrel (lowerFromInlList k l) rfl := by rfl

@[simp] theorem lowerFromInlEval_eq_inl {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerFromInlList k l = Sum.inl r) :
    lowerFromInlEval hk l hne hpos hrel =
      Sum.inl ⟨r, lowerFromInl_inl_valid hk hne hpos hrel hres⟩ :=
  lowerFromInlEvalAux_eq_inl hk hne hpos hrel rfl hres

@[simp] theorem lowerFromInlEval_eq_inr {k : ℕ} (hk : 1 ≤ k) {l r : List ℕ} (hne : l ≠ [])
    (hpos : ∀ x ∈ l, 1 ≤ x) (hrel : PairwiseEvenRel (diffGe k) l)
    (hres : lowerFromInlList k l = Sum.inr r) :
    lowerFromInlEval hk l hne hpos hrel =
      Sum.inr ⟨r, lowerFromInl_inr_valid hk hne hpos hrel hres⟩ :=
  lowerFromInlEvalAux_eq_inr hk hne hpos hrel rfl hres

/-- Dependent dispatch helper for `lowerFromInlOne`. -/
def lowerFromInlOneAux (l : List ℕ) (hne : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hrel : PairwiseEvenRel (diffGe 1) l) :
    (x : List ℕ ⊕ List ℕ) → lowerFromInlList 1 l = x →
      { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum = l.sum + 2 ∧ r.length % 2 = 0 ∧
        PairwiseEvenRel (diffGe 1) r }
  | Sum.inl r, h => ⟨r, lowerFromInl_inl_valid (by decide : 1 ≤ 1) hne hpos hrel h⟩
  | Sum.inr _, h => False.elim <| by
    obtain ⟨_, hr⟩ := lowerFromInlList_one_eq_inl hne hpos
    rw [hr] at h; cases h

lemma lowerFromInlOneAux_eq {l r : List ℕ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hrel : PairwiseEvenRel (diffGe 1) l) {x : List ℕ ⊕ List ℕ}
    (hx : lowerFromInlList 1 l = x) (heq : x = Sum.inl r) :
    lowerFromInlOneAux l hne hpos hrel x hx =
      ⟨r, lowerFromInl_inl_valid (by decide : 1 ≤ 1) hne hpos hrel (hx.trans heq)⟩ := by
  subst heq; rfl

/-- Evaluates `lowerFromInlList 1` directly into its left-branch subtype. -/
def lowerFromInlOne (l : List ℕ) (hne : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hrel : PairwiseEvenRel (diffGe 1) l) :
    { r // (∀ x ∈ r, 1 ≤ x) ∧ r.sum = l.sum + 2 ∧ r.length % 2 = 0 ∧
      PairwiseEvenRel (diffGe 1) r } :=
  lowerFromInlOneAux l hne hpos hrel (lowerFromInlList 1 l) rfl

theorem lowerFromInlOne_def (l : List ℕ) (hne : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hrel : PairwiseEvenRel (diffGe 1) l) :
    lowerFromInlOne l hne hpos hrel =
      lowerFromInlOneAux l hne hpos hrel (lowerFromInlList 1 l) rfl := by rfl

@[simp] theorem lowerFromInlOne_eq {l r : List ℕ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hrel : PairwiseEvenRel (diffGe 1) l) (hres : lowerFromInlList 1 l = Sum.inl r) :
    lowerFromInlOne l hne hpos hrel =
      ⟨r, lowerFromInl_inl_valid (by decide : 1 ≤ 1) hne hpos hrel hres⟩ :=
  lowerFromInlOneAux_eq hne hpos hrel rfl hres

/-- Converts `IsCarlitzArndt c` to `PairwiseEvenRel (diffGe 1) c.blocks`. -/
theorem diffGe1_of_isCA {n : ℕ} {c : Composition n} (h : IsCarlitzArndt c) :
    PairwiseEvenRel (diffGe 1) c.blocks := by
  simpa only [← diffGe_one_iff] using (isCarlitzArndt_iff).mp h

/-- Converts `PairwiseEvenRel (diffGe 1) c.blocks` to `IsCarlitzArndt c`. -/
theorem isCA_of_diffGe1 {n : ℕ} {c : Composition n}
    (h : PairwiseEvenRel (diffGe 1) c.blocks) : IsCarlitzArndt c :=
  (isCarlitzArndt_iff).mpr (by simpa only [← diffGe_one_iff] using h)

private def mkCA (n : ℕ) (r : List ℕ) (hpos : ∀ x ∈ r, 1 ≤ x) (hsum : r.sum = n)
    (hrel : PairwiseEvenRel (· ≠ ·) r) : CarlitzArndt n :=
  ⟨⟨r, fun hx ↦ hpos _ hx, hsum⟩, (isCarlitzArndt_iff).mpr hrel⟩

/-! ### Section 2: Parity bijections, tribonacci recurrence, and Table `n = 6` for `CA(n)` -/

/-- General odd-length bijection removing `1` from the last part for any `PairwiseEvenRel R`. -/
def oddPairwiseEquiv (R : ℕ → ℕ → Prop) (n : ℕ) :
    { c : { c : Composition (n + 1) // PairwiseEvenRel R c.blocks } // c.1.length % 2 = 1 } ≃
      { c : Composition n // PairwiseEvenRel R c.blocks } where
  toFun c :=
    ⟨⟨oddDecLastList c.1.1.blocks,
        fun hx ↦ oddDecLastList_pos (fun _ h ↦ c.1.1.one_le_blocks h) _ hx,
        by have h := oddDecLastList_sum c.2 (fun _ h ↦ c.1.1.one_le_blocks h)
           rw [c.1.1.blocks_sum] at h; omega⟩,
      pairwiseEvenRel_oddDecLastList c.1.2⟩
  invFun c :=
    ⟨⟨⟨oddIncLastList c.1.blocks,
        fun hx ↦ oddIncLastList_pos (fun _ h ↦ c.1.one_le_blocks h) _ hx,
        by rw [oddIncLastList_sum, c.1.blocks_sum]⟩,
      pairwiseEvenRel_oddIncLastList c.2⟩,
      oddIncLastList_length_mod_two c.1.blocks⟩
  left_inv c := Subtype.ext (Subtype.ext (Composition.ext
    (oddIncLastList_oddDecLastList c.2 (fun _ h ↦ c.1.1.one_le_blocks h))))
  right_inv c := Subtype.ext (Composition.ext
    (oddDecLastList_oddIncLastList (fun _ h ↦ c.1.one_le_blocks h)))

@[simp] theorem oddPairwiseEquiv_apply_blocks (R : ℕ → ℕ → Prop) (n : ℕ)
    (c : { c : { c : Composition (n + 1) // PairwiseEvenRel R c.blocks } //
      c.1.length % 2 = 1 }) :
    (oddPairwiseEquiv R n c).1.blocks = oddDecLastList c.1.1.blocks := by rfl

@[simp] theorem oddPairwiseEquiv_symm_apply_blocks (R : ℕ → ℕ → Prop) (n : ℕ)
    (c : { c : Composition n // PairwiseEvenRel R c.blocks }) :
    ((oddPairwiseEquiv R n).symm c).1.1.blocks = oddIncLastList c.1.blocks := by rfl

/-- Bijection `CA^o(n + 1) ≃ CA(n)` modifying the final part by `c_{2s-1} ↦ c_{2s-1} - 1`. -/
def carlitzArndtOddEquiv (n : ℕ) : CarlitzArndtOdd (n + 1) ≃ CarlitzArndt n where
  toFun c :=
    let res := oddPairwiseEquiv (· ≠ ·) n ⟨⟨c.1.1, (isCarlitzArndt_iff).mp c.1.2⟩, c.2⟩
    ⟨res.1, (isCarlitzArndt_iff).mpr res.2⟩
  invFun c :=
    let res := (oddPairwiseEquiv (· ≠ ·) n).symm ⟨c.1, (isCarlitzArndt_iff).mp c.2⟩
    ⟨⟨res.1.1, (isCarlitzArndt_iff).mpr res.1.2⟩, res.2⟩
  left_inv c := Subtype.ext (Subtype.ext (Composition.ext
    (oddIncLastList_oddDecLastList c.2 (fun _ h ↦ c.1.1.one_le_blocks h))))
  right_inv c := Subtype.ext (Composition.ext
    (oddDecLastList_oddIncLastList (fun _ h ↦ c.1.one_le_blocks h)))

@[simp] theorem carlitzArndtOddEquiv_apply_blocks (n : ℕ) (c : CarlitzArndtOdd (n + 1)) :
    (carlitzArndtOddEquiv n c).1.blocks = oddDecLastList c.1.1.blocks := by rfl

@[simp] theorem carlitzArndtOddEquiv_symm_apply_blocks (n : ℕ) (c : CarlitzArndt n) :
    ((carlitzArndtOddEquiv n).symm c).1.1.blocks = oddIncLastList c.1.blocks := by rfl

/-- Cardinality identity `ca^o(n + 1) = ca(n)`. -/
theorem caOddCount_succ_eq (n : ℕ) : caOddCount (n + 1) = caCount n := by
  rw [caOddCount_def, caCount_def, Fintype.card_congr (carlitzArndtOddEquiv n)]

/-- Bijection `CA^e(n + 3) ≃ CA(n + 1) ⊕ CA(n)`. -/
def carlitzArndtEvenEquiv (n : ℕ) :
    CarlitzArndtEven (n + 3) ≃ CarlitzArndt (n + 1) ⊕ CarlitzArndt n where
  toFun c :=
    match lowerEvenEval (by decide : 1 ≤ 1) c.1.1.blocks (ne_nil_of_sum_pos (by omega) c.1.1)
        c.2 (fun _ h ↦ c.1.1.one_le_blocks h) (diffGe1_of_isCA c.1.2) with
    | Sum.inl ⟨r, hv⟩ => Sum.inl ⟨⟨r, fun hx ↦ hv.1 _ hx,
        by have hs := hv.2.1; rw [c.1.1.blocks_sum] at hs; omega⟩, isCA_of_diffGe1 hv.2.2⟩
    | Sum.inr ⟨r, hv⟩ => Sum.inr ⟨⟨r, fun hx ↦ hv.1 _ hx,
        by have hs := hv.2.1; rw [c.1.1.blocks_sum] at hs; omega⟩, isCA_of_diffGe1 hv.2.2⟩
  invFun x := match x with
    | Sum.inl c =>
      let res := lowerFromInlOne c.1.blocks (ne_nil_of_sum_pos (by omega) c.1)
        (fun _ h ↦ c.1.one_le_blocks h) (diffGe1_of_isCA c.2)
      ⟨⟨⟨res.1, fun hx ↦ res.2.1 _ hx,
          by have hs := res.2.2.1; have hcs := c.1.blocks_sum; omega⟩,
          isCA_of_diffGe1 res.2.2.2.2⟩, res.2.2.2.1⟩
    | Sum.inr c =>
      let hval := lowerFromCopy2List_valid (k := 1) (fun _ h ↦ c.1.one_le_blocks h)
        (diffGe1_of_isCA c.2)
      ⟨⟨⟨lowerFromCopy2List 1 c.1.blocks, fun hx ↦ hval.1 _ hx,
          by rw [hval.2.1, c.1.blocks_sum]⟩, isCA_of_diffGe1 hval.2.2.2⟩, hval.2.2.1⟩
  left_inv c := by
    have hinv := lowerEvenToSumList_left_inv (by decide : 1 ≤ 1)
      (ne_nil_of_sum_pos (by omega) c.1.1) c.2 (fun _ h ↦ c.1.1.one_le_blocks h)
      (diffGe1_of_isCA c.1.2)
    dsimp only
    cases hres : lowerEvenToSumList 1 c.1.1.blocks with
    | inl r =>
      rw [hres] at hinv; rw [lowerEvenEval_eq_inl _ _ _ _ _ hres]
      exact Subtype.ext (Subtype.ext (Composition.ext (by
        dsimp only; rw [lowerFromInlOne_eq _ _ _ hinv])))
    | inr s =>
      rcases s with r | r
      · exfalso; exact lowerEven_not_inr_inl (by decide : 1 ≤ 1)
          (ne_nil_of_sum_pos (by omega) c.1.1) c.2 (fun _ h ↦ c.1.1.one_le_blocks h)
          (diffGe1_of_isCA c.1.2) hres
      · rw [hres] at hinv; rw [lowerEvenEval_eq_inr _ _ _ _ _ hres]
        exact Subtype.ext (Subtype.ext (Composition.ext hinv))
  right_inv x := by
    rcases x with c | c
    · have hne := ne_nil_of_sum_pos (by omega) c.1
      have hinv := lowerFromInlList_right_inv (by decide : 1 ≤ 1) hne
        (fun _ h ↦ c.1.one_le_blocks h) (diffGe1_of_isCA c.2)
      obtain ⟨r, hr⟩ := lowerFromInlList_one_eq_inl hne (fun _ h ↦ c.1.one_le_blocks h)
      rw [hr] at hinv
      have hblocks : (lowerFromInlOne c.1.blocks hne (fun _ h ↦ c.1.one_le_blocks h)
          (diffGe1_of_isCA c.2)).1 = r := by rw [lowerFromInlOne_eq _ _ _ hr]
      have hinv' : lowerEvenToSumList 1 (lowerFromInlOne c.1.blocks hne
          (fun _ h ↦ c.1.one_le_blocks h) (diffGe1_of_isCA c.2)).1 = Sum.inl c.1.blocks := by
        rw [hblocks, hinv]
      dsimp only; rw [lowerEvenEval_eq_inl _ _ _ _ _ hinv']
    · have hinv := lowerFromCopy2List_right_inv (k := 1) (fun _ h ↦ c.1.one_le_blocks h)
      dsimp only; rw [lowerEvenEval_eq_inr _ _ _ _ _ hinv]

@[simp] theorem carlitzArndtEvenEquiv_apply_map_blocks (n : ℕ) (c : CarlitzArndtEven (n + 3)) :
    (carlitzArndtEvenEquiv n c).map (fun x ↦ x.1.blocks) (fun x ↦ x.1.blocks) =
      match lowerEvenToSumList 1 c.1.1.blocks with
      | Sum.inl r => Sum.inl r | Sum.inr (Sum.inl _) => Sum.inl []
      | Sum.inr (Sum.inr r) => Sum.inr r := by
  dsimp only [carlitzArndtEvenEquiv]; rw [Equiv.coe_fn_mk]
  cases hres : lowerEvenToSumList 1 c.1.1.blocks with
  | inl _ => rw [lowerEvenEval_eq_inl _ _ _ _ _ hres]; rfl
  | inr s =>
    rcases s with _ | _
    · exact False.elim (lowerEven_not_inr_inl (by decide : 1 ≤ 1)
        (ne_nil_of_sum_pos (by omega) c.1.1) c.2 (fun _ h ↦ c.1.1.one_le_blocks h)
        (diffGe1_of_isCA c.1.2) hres)
    · rw [lowerEvenEval_eq_inr _ _ _ _ _ hres]; rfl

@[simp] theorem carlitzArndtEvenEquiv_symm_inr_blocks (n : ℕ) (c : CarlitzArndt n) :
    ((carlitzArndtEvenEquiv n).symm (Sum.inr c)).1.1.blocks =
      lowerFromCopy2List 1 c.1.blocks := by rfl

/-- Cardinality identity `ca^e(n + 3) = ca(n + 1) + ca(n)`. -/
theorem caEvenCount_add_three (n : ℕ) : caEvenCount (n + 3) = caCount (n + 1) + caCount n := by
  rw [caEvenCount_def, caCount_def, caCount_def,
    Fintype.card_congr (carlitzArndtEvenEquiv n), Fintype.card_sum]

/-- Bijective tribonacci decomposition `CA(n + 3) ≃ CA(n + 2) ⊕ (CA(n + 1) ⊕ CA(n))`. -/
def carlitzArndtEquivPredSum (n : ℕ) :
    CarlitzArndt (n + 3) ≃ CarlitzArndt (n + 2) ⊕ (CarlitzArndt (n + 1) ⊕ CarlitzArndt n) :=
  (carlitzArndtEquivOddSumEven (n + 3)).trans
    ((carlitzArndtOddEquiv (n + 2)).sumCongr (carlitzArndtEvenEquiv n))

@[simp] theorem carlitzArndtEquivPredSum_apply (n : ℕ) (c : CarlitzArndt (n + 3)) :
    carlitzArndtEquivPredSum n c =
      ((carlitzArndtOddEquiv (n + 2)).sumCongr (carlitzArndtEvenEquiv n))
        (carlitzArndtEquivOddSumEven (n + 3) c) := by rfl

@[simp] theorem carlitzArndtEquivPredSum_symm_inl (n : ℕ) (c : CarlitzArndt (n + 2)) :
    (carlitzArndtEquivPredSum n).symm (Sum.inl c) =
      ((carlitzArndtOddEquiv (n + 2)).symm c).1 := by rfl

@[simp] theorem carlitzArndtEquivPredSum_symm_inr (n : ℕ)
    (x : CarlitzArndt (n + 1) ⊕ CarlitzArndt n) :
    (carlitzArndtEquivPredSum n).symm (Sum.inr x) = ((carlitzArndtEvenEquiv n).symm x).1 := by rfl

/-- Tribonacci recurrence `ca(n + 3) = ca(n + 2) + ca(n + 1) + ca(n)`. -/
theorem caCount_add_three (n : ℕ) :
    caCount (n + 3) = caCount (n + 2) + caCount (n + 1) + caCount n := by
  rw [caCount_eq_odd_add_even (n + 3), caOddCount_succ_eq (n + 2), caEvenCount_add_three n,
    add_assoc]

/-- Base value `ca(0) = 1`. -/
theorem caCount_zero : caCount 0 = 1 := by rw [← caLowerCount_one_eq, caLowerCount_zero]
/-- Initial value `ca(1) = 1`. -/
theorem caCount_one : caCount 1 = 1 := caCount_table.1
/-- Initial value `ca(2) = 1`. -/
theorem caCount_two : caCount 2 = 1 := caCount_table.2.1
/-- Initial value `ca(3) = 3`. -/
theorem caCount_three : caCount 3 = 3 := caCount_table.2.2.1

/-- Tribonacci recurrence `ca(n) = ca(n - 1) + ca(n - 2) + ca(n - 3)` for `3 ≤ n`. -/
theorem caCount_rec {n : ℕ} (hn : 3 ≤ n) :
    caCount n = caCount (n - 1) + caCount (n - 2) + caCount (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using caCount_add_three m

private def boolPairEven6 : List ℕ × (List ℕ ⊕ List ℕ) → Bool
  | (a, Sum.inl r) => decide ((∀ x ∈ a, 1 ≤ x) ∧ a.sum = 6 ∧ PairwiseEvenRel (· ≠ ·) a ∧
      a.length % 2 = 0 ∧ lowerEvenToSumList 1 a = Sum.inl r ∧
      (∀ x ∈ r, 1 ≤ x) ∧ r.sum = 4 ∧ PairwiseEvenRel (· ≠ ·) r)
  | (a, Sum.inr r) => decide ((∀ x ∈ a, 1 ≤ x) ∧ a.sum = 6 ∧ PairwiseEvenRel (· ≠ ·) a ∧
      a.length % 2 = 0 ∧ lowerEvenToSumList 1 a = Sum.inr (Sum.inr r) ∧
      (∀ x ∈ r, 1 ≤ x) ∧ r.sum = 3 ∧ PairwiseEvenRel (· ≠ ·) r)

private theorem check_caEvenPair_n6 (p : List ℕ × (List ℕ ⊕ List ℕ))
    (hp : boolPairEven6 p = true) :
    ∃ (c : CarlitzArndtEven 6) (d : CarlitzArndt 4 ⊕ CarlitzArndt 3),
      c.1.1.blocks = p.1 ∧ d.map (fun x ↦ x.1.blocks) (fun x ↦ x.1.blocks) = p.2 ∧
      carlitzArndtEvenEquiv 3 c = d ∧ (carlitzArndtEvenEquiv 3).symm d = c := by
  rcases p with ⟨a, r | r⟩ <;> simp only [boolPairEven6, decide_eq_true_eq] at hp
  · let c : CarlitzArndtEven 6 := ⟨mkCA 6 a hp.1 hp.2.1 hp.2.2.1, hp.2.2.2.1⟩
    let d : CarlitzArndt 4 ⊕ CarlitzArndt 3 :=
      Sum.inl (mkCA 4 r hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2)
    have hc : carlitzArndtEvenEquiv 3 c = d := by
      have hm := carlitzArndtEvenEquiv_apply_map_blocks 3 c
      rw [show lowerEvenToSumList 1 c.1.1.blocks = Sum.inl r from hp.2.2.2.2.1] at hm
      cases he : carlitzArndtEvenEquiv 3 c <;> rw [he] at hm
      · exact congrArg Sum.inl (Subtype.ext (Composition.ext (by simpa [mkCA] using hm)))
      · cases hm
    exact ⟨c, d, rfl, rfl, hc, by rw [← hc, Equiv.symm_apply_apply]⟩
  · let c : CarlitzArndtEven 6 := ⟨mkCA 6 a hp.1 hp.2.1 hp.2.2.1, hp.2.2.2.1⟩
    let d : CarlitzArndt 4 ⊕ CarlitzArndt 3 :=
      Sum.inr (mkCA 3 r hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2)
    have hc : carlitzArndtEvenEquiv 3 c = d := by
      have hm := carlitzArndtEvenEquiv_apply_map_blocks 3 c
      rw [show lowerEvenToSumList 1 c.1.1.blocks = Sum.inr (Sum.inr r) from hp.2.2.2.2.1] at hm
      cases he : carlitzArndtEvenEquiv 3 c <;> rw [he] at hm
      · cases hm
      · exact congrArg Sum.inr (Subtype.ext (Composition.ext (by simpa [mkCA] using hm)))
    exact ⟨c, d, rfl, rfl, hc, by rw [← hc, Equiv.symm_apply_apply]⟩

/-- Verification of all `9` pairs of `CA^o(6) ≃ CA(5)` and all `8` pairs of
`CA^e(6) ≃ CA(4) ⊕ CA(3)` under `carlitzArndtOddEquiv` and `carlitzArndtEvenEquiv`. -/
theorem carlitzArndtBij_table_n6 :
    let oddPairs : List (List ℕ × List ℕ) :=
      [([6], [5]), ([4, 1, 1], [4, 1]), ([3, 2, 1], [3, 2]), ([3, 1, 2], [3, 1, 1]),
       ([2, 3, 1], [2, 3]), ([2, 1, 3], [2, 1, 2]), ([1, 4, 1], [1, 4]), ([1, 3, 2], [1, 3, 1]),
       ([1, 2, 3], [1, 2, 2])]
    let evenPairs : List (List ℕ × (List ℕ ⊕ List ℕ)) :=
      [([5, 1], Sum.inl [4]), ([4, 2], Sum.inl [3, 1]), ([2, 4], Sum.inl [1, 3]),
       ([2, 1, 2, 1], Sum.inl [2, 1, 1]), ([2, 1, 1, 2], Sum.inr [2, 1]),
       ([1, 5], Sum.inr [3]), ([1, 2, 2, 1], Sum.inl [1, 2, 1]),
       ([1, 2, 1, 2], Sum.inr [1, 2])]
    caOddCount 6 = 9 ∧ caEvenCount 6 = 8 ∧
      (oddPairs.map Prod.fst).Nodup ∧ (evenPairs.map Prod.fst).Nodup ∧
      (∀ p ∈ oddPairs, ∃ (c : CarlitzArndtOdd 6) (d : CarlitzArndt 5),
        c.1.1.blocks = p.1 ∧ d.1.blocks = p.2 ∧
        carlitzArndtOddEquiv 5 c = d ∧ (carlitzArndtOddEquiv 5).symm d = c) ∧
      (∀ p ∈ evenPairs, ∃ (c : CarlitzArndtEven 6) (d : CarlitzArndt 4 ⊕ CarlitzArndt 3),
        c.1.1.blocks = p.1 ∧ d.map (fun x ↦ x.1.blocks) (fun x ↦ x.1.blocks) = p.2 ∧
        carlitzArndtEvenEquiv 3 c = d ∧ (carlitzArndtEvenEquiv 3).symm d = c) := by
  intro oddPairs evenPairs
  have hodd_cnt : caOddCount 6 = 9 := by rw [caOddCount_succ_eq]; exact caCount_table.2.2.2.2.1
  have heven_cnt : caEvenCount 6 = 8 := by
    rw [caEvenCount_add_three, caCount_table.2.2.2.1, caCount_table.2.2.1]
  have hodd_all : ∀ p ∈ oddPairs, (∀ x ∈ p.1, 1 ≤ x) ∧ p.1.sum = 6 ∧
      PairwiseEvenRel (· ≠ ·) p.1 ∧ p.1.length % 2 = 1 ∧ (∀ x ∈ p.2, 1 ≤ x) ∧ p.2.sum = 5 ∧
      PairwiseEvenRel (· ≠ ·) p.2 ∧ oddDecLastList p.1 = p.2 ∧ oddIncLastList p.2 = p.1 := by
    decide
  have heven_all : ∀ p ∈ evenPairs, boolPairEven6 p = true := by decide
  refine ⟨hodd_cnt, heven_cnt, by decide, by decide, fun p hp ↦ ?_,
    fun p hp ↦ check_caEvenPair_n6 p (heven_all p hp)⟩
  have h := hodd_all p hp
  exact ⟨⟨mkCA 6 p.1 h.1 h.2.1 h.2.2.1, h.2.2.2.1⟩,
    mkCA 5 p.2 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1, rfl, rfl,
    Subtype.ext (Composition.ext h.2.2.2.2.2.2.2.1),
    Subtype.ext (Subtype.ext (Composition.ext h.2.2.2.2.2.2.2.2))⟩

end Papers.arxiv_2512_12354
