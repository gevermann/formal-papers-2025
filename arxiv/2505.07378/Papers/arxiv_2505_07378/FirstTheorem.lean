module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, "Undecidability of Polynomial
   Inequalities in Subset Densities and Additive Energies", arXiv:2505.07378 (v1),
   https://arxiv.org/abs/2505.07378, DOI: https://doi.org/10.1016/j.tcs.2026.115911. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.EffectiveAlgebra.MvPolynomial
public import Papers.arxiv_2505_07378.GraphGadget
public import Papers.arxiv_2505_07378.RegionUndecidability

/-!
# Undecidability of General Quantum Linear-Form Density Inequalities (Theorem 1)

Formalization of Theorem 1 (`\label{thm:general-undecidable}`, Section 1 and Section 2.2) and its
fixed-arity remark (`main.tex` line 223) of Yaqiao Li, *Undecidability of Polynomial Inequalities
in Subset Densities and Additive Energies* (`arXiv:2505.07378`). All declarations in this module
are proved unconditionally under standard Lean axioms.

## Overview

1. **Normalized sorted-list `Primcodable` encodings**: Construct a canonical sorted-list encoding
   `normalizeFinsetList` and `finsetToSortedList` on `Finset α` (ordered by strictly increasing
   `Encodable.encode`, giving a scoped `Primcodable (Finset α)` instance), together with a uniform
   arity-indexed `Primcodable` encoding of positive-arity quantum linear-form inequalities
   `Σ mk : {m : ℕ // 1 ≤ m} × {k : ℕ // 1 ≤ k}, Fin mk.1.1 → ℤ × QuantumLinearForm mk.2.1`
   via variable-length `List ℤ` coefficient vectors (`listToLinearForm`).
2. **Variable padding and computable bounded-degree compilation**: Prove `LinearFormSystem.density`
   invariance under variable-embedding extensions `Fin.castLE hk` (`density_reindex_castLE`), prove
   computability of `SignedLinearFormSystem.compileTermList` at fixed arity via finite table lookup
   on bounded-degree coordinate exponents, and assemble the computable bounded compiler
   `compileBoundedNonempty`.
3. **Theorem 1 across fixed and varying arities in `Type u`**: Lift counterexamples from `Type` to
   `Type u` (`forall_quantumLinearForm_sum_nonneg_iff_univ`), reduce the bounded-degree
   Hatami–Norine Bollobás family (`exists_bounded_bollobasReduction_not_computablePred`) through
   `compileBoundedNonempty` using forward soundness (`sum_map_compileMvPoly_density_nonneg`) and
   backward Turán-subgroup realization (`exists_sum_map_compileMvPoly_density_lt_zero`), and deduce
   undecidability both at fixed arity `K ≥ 1`
   (`exists_arity_not_computablePred_forall_quantumLinearForm_sum_nonneg`) and uniformly over all
   positive `(m, k)` (`not_computablePred_forall_quantumLinearForm_sum_nonneg`).

## Source correspondence

Corresponds to Sections 1 and 2.2 of `main.tex` (`arXiv:2505.07378`),
in `namespace Papers.arxiv_2505_07378`:

* `thm:general-undecidable` (uniform `(m, k)` statement):
  `not_computablePred_forall_quantumLinearForm_sum_nonneg`
* `thm:general-undecidable` (fixed-arity remark, `main.tex` line 223):
  `exists_arity_not_computablePred_forall_quantumLinearForm_list_nonneg`,
  `exists_arity_not_computablePred_forall_quantumLinearForm_sum_nonneg`
* Section 2.2 reduction & universe invariance:
  `LinearFormSystem.density_reindex_castLE`, `compileBoundedAt`, `compileBoundedNonempty`,
  `sum_map_compileBoundedNonempty_density_eq`, `forall_quantumLinearForm_sum_nonneg_iff_univ`

## Formalization notes

None. Theorem 1 holds unconditionally in full generality via the symmetrized `SimpleGraph` gadget
(`SignedLinearFormSystem.symEdgeSystem`, `SignedLinearFormSystem.symTriangleSystem`) established in
`Papers/arxiv_2505_07378/GraphGadget.lean`.
-/

public section

namespace Papers.arxiv_2505_07378

open scoped BigOperators Finset
open Encodable

/-! ### 1. Scoped Sorted-List `Primcodable` Instance on `Finset α` -/

section FinsetEncoding

/-- Normalizes `L : List α` into strictly increasing `Encodable.encode` order without requiring
`[LinearOrder α]`. -/
def normalizeFinsetList {α : Type*} [Primcodable α] : List α → List α
  | [] => []
  | a :: L =>
    (normalizeFinsetList L).filter (fun b ↦ decide (encode b < encode a)) ++ [a] ++
      (normalizeFinsetList L).filter (fun b ↦ decide (encode a < encode b))

@[simp, grind =]
theorem normalizeFinsetList_nil {α : Type*} [Primcodable α] :
    normalizeFinsetList ([] : List α) = [] := by rfl

@[simp, grind =]
theorem normalizeFinsetList_cons {α : Type*} [Primcodable α] (a : α) (L : List α) :
    normalizeFinsetList (a :: L) =
      (normalizeFinsetList L).filter (fun b ↦ decide (encode b < encode a)) ++ [a] ++
        (normalizeFinsetList L).filter (fun b ↦ decide (encode a < encode b)) := by rfl

/-- Predicate asserting that `L : List α` is in canonical `encode`-sorted duplicate-free order. -/
def IsNormalizedFinsetList {α : Type*} [Primcodable α] (L : List α) : Prop :=
  normalizeFinsetList L = L

/-- Definitional unfolding of `IsNormalizedFinsetList`. -/
theorem isNormalizedFinsetList_def {α : Type*} [Primcodable α] (L : List α) :
    IsNormalizedFinsetList L = (normalizeFinsetList L = L) := by rfl

private lemma mem_normalizeFinsetList_iff {α : Type*} [Primcodable α] {L : List α} {x : α} :
    x ∈ normalizeFinsetList L ↔ x ∈ L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [normalizeFinsetList_cons, List.mem_append, List.mem_append, List.mem_filter,
      List.mem_filter, List.mem_singleton, List.mem_cons]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (⟨hx, _⟩ | rfl) | ⟨hx, _⟩
      · exact Or.inr (ih.mp hx)
      · exact Or.inl rfl
      · exact Or.inr (ih.mp hx)
    · rcases h with rfl | hx
      · exact Or.inl (Or.inr rfl)
      · rcases lt_trichotomy (encode x) (encode a) with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨ih.mpr hx, decide_eq_true hlt⟩)
        · exact Or.inl (Or.inr (encode_injective heq))
        · exact Or.inr ⟨ih.mpr hx, decide_eq_true hgt⟩

private lemma pairwise_encode_lt_normalizeFinsetList {α : Type*} [Primcodable α] (L : List α) :
    (normalizeFinsetList L).Pairwise (fun x y ↦ encode x < encode y) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [normalizeFinsetList_cons, List.append_assoc, List.pairwise_append]
    refine ⟨ih.filter _, List.pairwise_append.mpr ⟨by simp, ih.filter _, fun x hx y hy ↦ ?_⟩,
      fun x hx y hy ↦ ?_⟩
    · simp only [List.mem_singleton] at hx
      exact hx ▸ of_decide_eq_true (List.mem_filter.mp hy).2
    · have hx' : encode x < encode a := of_decide_eq_true (List.mem_filter.mp hx).2
      rw [List.mem_append] at hy
      rcases hy with hy | hy
      · simp only [List.mem_singleton] at hy
        exact hy ▸ hx'
      · exact hx'.trans (of_decide_eq_true (List.mem_filter.mp hy).2)

private lemma eq_of_pairwise_encode_lt_of_mem_iff {α : Type*} [Primcodable α] {A B : List α}
    (hpA : A.Pairwise (fun x y ↦ encode x < encode y))
    (hpB : B.Pairwise (fun x y ↦ encode x < encode y)) (hmem : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons q _ => exact absurd ((hmem q).mpr List.mem_cons_self) (by simp)
  | cons p s ih =>
    cases B with
    | nil => exact absurd ((hmem p).mp List.mem_cons_self) (by simp)
    | cons q t =>
      rw [List.pairwise_cons] at hpA hpB
      have hpq : p = q := by
        rcases List.mem_cons.mp ((hmem p).mp List.mem_cons_self) with rfl | hpt
        · rfl
        rcases List.mem_cons.mp ((hmem q).mpr List.mem_cons_self) with rfl | hqs
        · rfl
        exact absurd ((hpB.1 p hpt).trans (hpA.1 q hqs)) (lt_irrefl _)
      subst hpq; congr 1
      refine ih hpA.2 hpB.2 fun r ↦ ⟨fun hrs ↦ ?_, fun hrt ↦ ?_⟩
      · rcases List.mem_cons.mp ((hmem r).mp (List.mem_cons_of_mem p hrs)) with rfl | hrt
        · exact absurd (hpA.1 r hrs) (lt_irrefl _)
        · exact hrt
      · rcases List.mem_cons.mp ((hmem r).mpr (List.mem_cons_of_mem p hrt)) with rfl | hrs
        · exact absurd (hpB.1 r hrt) (lt_irrefl _)
        · exact hrs

private lemma normalizeFinsetList_eq_of_mem_iff {α : Type*} [Primcodable α] {L₁ L₂ : List α}
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : normalizeFinsetList L₁ = normalizeFinsetList L₂ :=
  eq_of_pairwise_encode_lt_of_mem_iff (pairwise_encode_lt_normalizeFinsetList L₁)
    (pairwise_encode_lt_normalizeFinsetList L₂) fun x ↦ by
      rw [mem_normalizeFinsetList_iff, mem_normalizeFinsetList_iff, hmem x]

private lemma normalizeFinsetList_idem {α : Type*} [Primcodable α] (L : List α) :
    normalizeFinsetList (normalizeFinsetList L) = normalizeFinsetList L :=
  normalizeFinsetList_eq_of_mem_iff fun _ ↦ mem_normalizeFinsetList_iff

private lemma primrec_normalizeFinsetList {α : Type*} [Primcodable α] :
    Primrec (normalizeFinsetList : List α → List α) := by
  have hlt : PrimrecRel fun q p : α ↦ encode q < encode p := Primrec.nat_lt.comp
    (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)
  have hgt : PrimrecRel fun q p : α ↦ encode p < encode q := Primrec.nat_lt.comp
    (Primrec.encode.comp Primrec.snd) (Primrec.encode.comp Primrec.fst)
  let stepFn : α → List α → List α := fun a s ↦
    s.filter (fun b ↦ decide (encode b < encode a)) ++ [a] ++
      s.filter (fun b ↦ decide (encode a < encode b))
  have hmid : Primrec fun a : α ↦ [a] := Primrec.list_cons.comp Primrec.id (Primrec.const [])
  have hstep : Primrec fun q : List α × (α × List α) ↦ stepFn q.2.1 q.2.2 :=
    Primrec.list_append.comp (Primrec.list_append.comp
      (hlt.listFilter.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (hmid.comp (Primrec.fst.comp Primrec.snd)))
      (hgt.listFilter.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  refine (Primrec.list_foldr Primrec.id (Primrec.const []) hstep.to₂).of_eq fun L ↦ ?_
  change List.foldr stepFn [] L = normalizeFinsetList L
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.foldr_cons, ih, normalizeFinsetList_cons]

/-- `IsNormalizedFinsetList` is primitive recursive on `List α`. -/
theorem primrecPred_isNormalizedFinsetList {α : Type*} [Primcodable α] :
    PrimrecPred (IsNormalizedFinsetList (α := α)) :=
  (Primrec.eq.comp primrec_normalizeFinsetList Primrec.id).of_eq fun _ ↦ Iff.rfl

/-- Non-degenerate non-vacuity witness for `IsNormalizedFinsetList` on `[0, 1]`. -/
theorem exists_isNormalizedFinsetList_nonempty :
    ∃ L : List ℕ, 2 ≤ L.length ∧ IsNormalizedFinsetList L := by
  refine ⟨[0, 1], by decide, ?_⟩
  simp [IsNormalizedFinsetList]

/-- Scoped classical decidability for `IsNormalizedFinsetList`. -/
noncomputable scoped instance instDecidablePredIsNormalizedFinsetList {α : Type*}
    [Primcodable α] : DecidablePred (IsNormalizedFinsetList (α := α)) := Classical.decPred _

/-- Canonical `encode`-sorted list representation of a finite set `s : Finset α`. -/
noncomputable def finsetToSortedList {α : Type*} [Primcodable α] (s : Finset α) : List α :=
  Quot.liftOn s.1 normalizeFinsetList fun _ _ hperm ↦
    normalizeFinsetList_eq_of_mem_iff fun _ ↦ hperm.mem_iff

@[simp, grind =]
theorem mem_finsetToSortedList {α : Type*} [Primcodable α] {s : Finset α} {x : α} :
    x ∈ finsetToSortedList s ↔ x ∈ s := by
  change x ∈ Quot.liftOn s.1 normalizeFinsetList _ ↔ x ∈ s.1
  rcases s with ⟨⟨L⟩, _⟩
  exact mem_normalizeFinsetList_iff

private lemma pairwise_encode_lt_finsetToSortedList {α : Type*} [Primcodable α] (s : Finset α) :
    (finsetToSortedList s).Pairwise (fun x y ↦ encode x < encode y) := by
  rcases s with ⟨⟨L⟩, _⟩
  exact pairwise_encode_lt_normalizeFinsetList L

private lemma normalizeFinsetList_finsetToSortedList {α : Type*} [Primcodable α] (s : Finset α) :
    normalizeFinsetList (finsetToSortedList s) = finsetToSortedList s := by
  rcases s with ⟨⟨L⟩, _⟩
  exact normalizeFinsetList_idem L

private lemma toFinset_finsetToSortedList {α : Type*} [Primcodable α] [DecidableEq α]
    (s : Finset α) : (finsetToSortedList s).toFinset = s := by
  ext x; simp [List.mem_toFinset]

private lemma finsetToSortedList_toFinset {α : Type*} [Primcodable α] [DecidableEq α]
    (L : List α) : finsetToSortedList L.toFinset = normalizeFinsetList L :=
  eq_of_pairwise_encode_lt_of_mem_iff (pairwise_encode_lt_finsetToSortedList L.toFinset)
    (pairwise_encode_lt_normalizeFinsetList L) fun x ↦ by
      rw [mem_finsetToSortedList, List.mem_toFinset, mem_normalizeFinsetList_iff]

/-- Canonical bijection between `Finset α` and `{L : List α // IsNormalizedFinsetList L}`. -/
noncomputable def equivNormalizedFinsetList {α : Type*} [Primcodable α] [DecidableEq α] :
    Finset α ≃ {L : List α // IsNormalizedFinsetList L} :=
  ⟨fun s ↦ ⟨finsetToSortedList s, normalizeFinsetList_finsetToSortedList s⟩,
   fun L ↦ L.1.toFinset, toFinset_finsetToSortedList,
   fun L ↦ Subtype.ext ((finsetToSortedList_toFinset L.1).trans L.2)⟩

/-- Scoped `Primcodable` instance on normalized sorted lists
`{L : List α // IsNormalizedFinsetList L}`. -/
noncomputable scoped instance instPrimcodableNormalizedFinsetList {α : Type*} [Primcodable α] :
    Primcodable {L : List α // IsNormalizedFinsetList L} :=
  Primcodable.subtype primrecPred_isNormalizedFinsetList

/-- Scoped `Primcodable` instance on `Finset α` via sorted duplicate-free lists. -/
noncomputable scoped instance instPrimcodableFinset {α : Type*} [Primcodable α]
    [DecidableEq α] : Primcodable (Finset α) :=
  Primcodable.ofEquiv _ (equivNormalizedFinsetList (α := α))

private lemma primrec_finsetToSortedList {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec (finsetToSortedList : Finset α → List α) :=
  (Primrec.subtype_val.comp
    (Primrec.of_equiv (e := equivNormalizedFinsetList (α := α)))).of_eq fun _ ↦ rfl

private lemma primrec_list_toFinset {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec (List.toFinset : List α → Finset α) :=
  ((Primrec.of_equiv_symm (e := equivNormalizedFinsetList (α := α))).comp
    (Primrec.subtype_mk (hp := primrecPred_isNormalizedFinsetList)
      (h := fun L ↦ normalizeFinsetList_idem L) primrec_normalizeFinsetList)).of_eq
    fun L ↦ by
      dsimp only [equivNormalizedFinsetList, Equiv.coe_fn_symm_mk]
      ext x; simp [List.mem_toFinset, mem_normalizeFinsetList_iff]

end FinsetEncoding

/-! ### 2. Computability Combinators and Variable-Arity `QuantumLinearForm` Encoding -/

section Combinators

private lemma primrec₂_finCons {σ : Type*} [Primcodable σ] {n : ℕ} :
    Primrec₂ (fun (x : σ) (g : Fin n → σ) ↦ (Fin.cons x g : Fin (n + 1) → σ)) := by
  change Primrec fun p : σ × (Fin n → σ) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → σ)
  refine Primrec.fin_curry.mpr ?_
  have h : ∀ i : Fin (n + 1),
      Primrec fun p : σ × (Fin n → σ) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → σ) i := by
    intro i
    induction i using Fin.cases with
    | zero => exact Primrec.fst.of_eq fun _ ↦ rfl
    | succ j => exact (Primrec.fin_app.comp Primrec.snd (Primrec.const j)).of_eq fun _ ↦ rfl
  exact (Primrec.fin_curry₁.mpr h).comp Primrec.snd Primrec.fst

private lemma computable_finPi {α σ : Type*} [Primcodable α] [Primcodable σ] :
    ∀ {n : ℕ} {f : Fin n → α → σ}, (∀ i, Computable (f i)) → Computable fun a i ↦ f i a
  | 0, _, _ => (Computable.const finZeroElim).of_eq fun _ ↦ funext fun i ↦ i.elim0
  | _ + 1, f, hf =>
    (primrec₂_finCons.to_comp.comp (hf 0)
      (computable_finPi fun i ↦ hf i.succ)).of_eq fun a ↦ funext fun i ↦ by
        induction i using Fin.cases <;> rfl

private lemma foldr_finRange_eq_at {β : Type*} {N : ℕ} (g : Fin N → β) (dflt : β) :
    ∀ (l : List (Fin N)) (n : ℕ) (hn : n < N), (∃ a ∈ l, a.1 = n) →
      l.foldr (fun i acc ↦ if i.1 = n then g i else acc) dflt = g ⟨n, hn⟩
  | [], _, _, ⟨_, hmem, _⟩ => by simp at hmem
  | i :: l, n, hn, ⟨a, ha_mem, ha_eq⟩ => by
    rw [List.foldr_cons]
    by_cases hin : i.1 = n
    · simp only [hin, ↓reduceIte]
      exact congrArg g (Fin.ext hin)
    · simp only [hin, ↓reduceIte]
      rcases List.mem_cons.mp ha_mem with rfl | hl
      · exact absurd ha_eq hin
      · exact foldr_finRange_eq_at g dflt l n hn ⟨a, hl, ha_eq⟩

private lemma computable_foldr_finRange {α β : Type*} [Primcodable α] [Primcodable β] {N : ℕ}
    (table : Fin N → α → β) (htable : ∀ i, Computable (table i)) {idx : α → ℕ}
    (hidx : Computable idx) (dflt : β) :
    ∀ l : List (Fin N), Computable fun a ↦
      l.foldr (fun i acc ↦ if i.1 = idx a then table i a else acc) dflt
  | [] => Computable.const dflt
  | i :: l => by
    have hbeq : Computable fun a ↦ (i.1 == idx a) :=
      Primrec.beq.to_comp.comp (Computable.const i.1) hidx
    exact (Computable.cond hbeq (htable i)
      (computable_foldr_finRange table htable hidx dflt l)).of_eq fun a ↦ by
        rw [List.foldr_cons]
        cases h : (i.1 == idx a)
        · have hne : i.1 ≠ idx a := beq_eq_false_iff_ne.mp h
          simp only [Bool.cond_false, hne, ↓reduceIte]
        · have heq : i.1 = idx a := beq_iff_eq.mp h
          simp only [Bool.cond_true, heq, ↓reduceIte]

end Combinators

section VariableArityEncoding

/-- Converts a `List ℤ` vector to a `LinearForm k` by reading indices `< k` with default `0`. -/
def listToLinearForm (k : ℕ) (v : List ℤ) : LinearForm k := fun i ↦ v.getD i.1 0

@[simp, grind =]
theorem listToLinearForm_ofFn {k : ℕ} (f : LinearForm k) :
    listToLinearForm k (List.ofFn f) = f := by
  ext i
  simp [listToLinearForm, List.getD_eq_getElem?_getD, i.2]

@[simp, grind =]
theorem ofFn_listToLinearForm {k : ℕ} {v : List ℤ} (hv : v.length = k) :
    List.ofFn (listToLinearForm k v) = v := by
  refine List.ext_getElem (by simp [hv]) fun i hi _ ↦ ?_
  have hik : i < k := by simpa [hv] using hi
  simp [listToLinearForm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hv ▸ hik)]

/-- Canonical predicate characterizing valid variable-arity quantum linear-form inequality tuples
encoded in `ℕ × List (ℤ × List (Finset (List ℤ)))`. -/
def IsValidQuantumInstance (p : ℕ × List (ℤ × List (Finset (List ℤ)))) : Prop :=
  1 ≤ p.1 ∧ 1 ≤ p.2.length ∧ ∀ term ∈ p.2, ∀ sys ∈ term.2, ∀ f ∈ sys, f.length = p.1

/-- Non-degenerate non-vacuity witness for `IsValidQuantumInstance` on a 2-variable system. -/
theorem exists_isValidQuantumInstance :
    ∃ p : ℕ × List (ℤ × List (Finset (List ℤ))), 2 ≤ p.1 ∧ IsValidQuantumInstance p := by
  refine ⟨(2, [(1, [{[1, 0], [0, 1], [1, 1]}])]), by decide, ?_⟩
  simp [IsValidQuantumInstance]

/-- Scoped classical decidability for `IsValidQuantumInstance`. -/
noncomputable scoped instance instDecidablePredIsValidQuantumInstance :
    DecidablePred IsValidQuantumInstance := Classical.decPred _

private lemma primrecPred_forall_mem_list {γ α : Type*} [Primcodable γ] [Primcodable α]
    {L : γ → List α} {R : γ → α → Prop} (hL : Primrec L)
    (hR : PrimrecPred fun q : γ × α ↦ R q.1 q.2) :
    PrimrecPred fun c ↦ ∀ a ∈ L c, R c a := by
  have hrel : PrimrecRel fun (a : α) (c : γ) ↦ R c a :=
    hR.comp (Primrec.pair Primrec.snd Primrec.fst)
  exact PrimrecRel.comp (PrimrecRel.forall_mem_list hrel) hL Primrec.id

/-- `IsValidQuantumInstance` is primitive recursive on encoded tuples. -/
theorem primrecPred_isValidQuantumInstance : PrimrecPred IsValidQuantumInstance := by
  have hk : PrimrecPred fun p : ℕ × List (ℤ × List (Finset (List ℤ))) ↦ 1 ≤ p.1 :=
    PrimrecRel.comp Primrec.nat_le (Primrec.const 1) Primrec.fst
  have hm : PrimrecPred fun p : ℕ × List (ℤ × List (Finset (List ℤ))) ↦ 1 ≤ p.2.length :=
    PrimrecRel.comp Primrec.nat_le (Primrec.const 1) (Primrec.list_length.comp Primrec.snd)
  have hf : PrimrecPred fun q : ℕ × List ℤ ↦ q.2.length = q.1 :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst
  have hsys : PrimrecPred fun q : ℕ × Finset (List ℤ) ↦
      ∀ f ∈ finsetToSortedList q.2, f.length = q.1 :=
    primrecPred_forall_mem_list (primrec_finsetToSortedList.comp Primrec.snd)
      (hf.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have hterm : PrimrecPred fun q : ℕ × ℤ × List (Finset (List ℤ)) ↦
      ∀ sys ∈ q.2.2, ∀ f ∈ finsetToSortedList sys, f.length = q.1 :=
    primrecPred_forall_mem_list (Primrec.snd.comp Primrec.snd)
      (hsys.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have hall : PrimrecPred fun p : ℕ × List (ℤ × List (Finset (List ℤ))) ↦
      ∀ term ∈ p.2, ∀ sys ∈ term.2, ∀ f ∈ finsetToSortedList sys, f.length = p.1 :=
    primrecPred_forall_mem_list Primrec.snd
      (hterm.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  refine (hk.and (hm.and hall)).of_eq fun p ↦ ?_
  simp [IsValidQuantumInstance]

private lemma subtype_sigma_fin_eq {α : Type*} {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    (hmn : m = n) {f : Fin m → α} {g : Fin n → α}
    (hfg : ∀ i : Fin n, f (Fin.cast hmn.symm i) = g i) :
    (⟨⟨m, hm⟩, f⟩ : Σ x : {m : ℕ // 1 ≤ m}, Fin x.1 → α) = ⟨⟨n, hn⟩, g⟩ := by
  subst hmn
  exact congrArg (@Sigma.mk _ (fun x : {m : ℕ // 1 ≤ m} ↦ Fin x.1 → α) ⟨m, hn⟩)
    (funext hfg)

private lemma prod_sigma_fin_eq {F : ℕ → Type*} {m₁ m₂ k : ℕ} {hm₁ : 1 ≤ m₁} {hm₂ : 1 ≤ m₂}
    {hk : 1 ≤ k} (hmn : m₁ = m₂) {f : Fin m₁ → F k} {g : Fin m₂ → F k}
    (hfg : ∀ i : Fin m₂, f (Fin.cast hmn.symm i) = g i) :
    (⟨(⟨m₁, hm₁⟩, ⟨k, hk⟩), f⟩ :
      Σ mk : {m : ℕ // 1 ≤ m} × {k : ℕ // 1 ≤ k}, Fin mk.1.1 → F mk.2.1) =
      ⟨(⟨m₂, hm₂⟩, ⟨k, hk⟩), g⟩ := by
  subst hmn
  exact congrArg
    (@Sigma.mk _ (fun mk : {m : ℕ // 1 ≤ m} × {k : ℕ // 1 ≤ k} ↦ Fin mk.1.1 → F mk.2.1)
      (⟨m₁, hm₂⟩, ⟨k, hk⟩))
    (funext hfg)

/-- Canonical equivalence embedding positive-arity quantum linear-form inequality instances into
`{p : ℕ × List (ℤ × List (Finset (List ℤ))) // IsValidQuantumInstance p}`. -/
noncomputable def equivValidQuantumInstance :
    (Σ mk : {m : ℕ // 1 ≤ m} × {k : ℕ // 1 ≤ k}, Fin mk.1.1 → ℤ × QuantumLinearForm mk.2.1) ≃
      {p : ℕ × List (ℤ × List (Finset (List ℤ))) // IsValidQuantumInstance p} where
  toFun s :=
    ⟨(s.1.2.1, List.ofFn fun i : Fin s.1.1.1 ↦
      ((s.2 i).1, (s.2 i).2.map fun S ↦ S.image List.ofFn)),
      ⟨s.1.2.2, by simpa using s.1.1.2, fun term hterm sys hsys f hf ↦ by
        rcases List.mem_ofFn.mp hterm with ⟨i, rfl⟩
        rcases List.mem_map.mp hsys with ⟨S, _, rfl⟩
        rcases Finset.mem_image.mp hf with ⟨g, _, rfl⟩
        simp⟩⟩
  invFun p :=
    ⟨(⟨p.1.2.length, p.2.2.1⟩, ⟨p.1.1, p.2.1⟩),
      fun i ↦ ((p.1.2[i.1]).1, (p.1.2[i.1]).2.map fun sys ↦ sys.image (listToLinearForm p.1.1))⟩
  left_inv s := by
    rcases s with ⟨⟨⟨m, hm⟩, ⟨k, hk⟩⟩, t⟩
    dsimp only
    refine prod_sigma_fin_eq (F := fun k ↦ ℤ × QuantumLinearForm k) List.length_ofFn fun i ↦ ?_
    simp only [List.getElem_ofFn, List.map_map]
    have hfix : ∀ x : ℤ × QuantumLinearForm k,
        (x.1, List.map ((fun sys ↦ Finset.image (listToLinearForm k) sys) ∘
          fun S ↦ Finset.image List.ofFn S) x.2) = x := by
      rintro ⟨a, L⟩
      refine Prod.ext rfl ((List.map_congr_left (g := id) fun S _ ↦ ?_).trans (List.map_id _))
      ext f; simp
    rw [hfix]
    exact congrArg t (Fin.ext rfl)
  right_inv p := by
    rcases p with ⟨⟨k, terms⟩, hk, hm, hlen⟩
    refine Subtype.ext (Prod.ext rfl ?_)
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < terms.length := by simpa using hi
    have hterm : terms[i] ∈ terms := List.getElem_mem hi'
    simp only [List.getElem_ofFn, List.map_map]
    refine Prod.ext rfl ((List.map_congr_left (g := id) fun sys hsys ↦ ?_).trans (List.map_id _))
    dsimp only [Function.comp_apply, id_eq]
    rw [Finset.image_image]
    exact (Finset.image_congr (g := id) fun f hf ↦
      ofFn_listToLinearForm (hlen _ hterm sys hsys f hf)).trans Finset.image_id

/-- Scoped `Primcodable` instance on valid encoded quantum instances
`{p : ℕ × List (ℤ × List (Finset (List ℤ))) // IsValidQuantumInstance p}`. -/
noncomputable scoped instance instPrimcodableValidQuantumInstance :
    Primcodable {p : ℕ × List (ℤ × List (Finset (List ℤ))) // IsValidQuantumInstance p} :=
  Primcodable.subtype primrecPred_isValidQuantumInstance

/-- Scoped `Primcodable` instance on uniform positive-arity quantum linear-form inequality
instances `Σ mk : {m : ℕ // 1 ≤ m} × {k : ℕ // 1 ≤ k}, Fin mk.1.1 → ℤ × QuantumLinearForm mk.2.1`.
-/
noncomputable scoped instance instPrimcodableGeneralQuantumInstance :
    Primcodable
      (Σ mk : {m : ℕ // 1 ≤ m} × {k : ℕ // 1 ≤ k}, Fin mk.1.1 → ℤ × QuantumLinearForm mk.2.1) :=
  Primcodable.ofEquiv _ equivValidQuantumInstance

/-- Canonical equivalence between fixed-arity `Fin m`-indexed quantum linear-form inequalities
(`1 ≤ m`) and nonempty lists `{L : List (ℤ × QuantumLinearForm K) // 1 ≤ L.length}`. -/
noncomputable def equivQuantumList {K : ℕ} :
    (Σ m : {m : ℕ // 1 ≤ m}, Fin m.1 → ℤ × QuantumLinearForm K) ≃
      {L : List (ℤ × QuantumLinearForm K) // 1 ≤ L.length} where
  toFun s := ⟨List.ofFn s.2, by simpa using s.1.2⟩
  invFun L := ⟨⟨L.1.length, L.2⟩, fun i ↦ L.1[i.1]⟩
  left_inv s := by
    rcases s with ⟨⟨m, hm⟩, t⟩
    dsimp only
    refine subtype_sigma_fin_eq List.length_ofFn fun i ↦ ?_
    simp only [List.getElem_ofFn]
    exact congrArg t (Fin.ext rfl)
  right_inv L := by
    rcases L with ⟨L, hL⟩
    exact Subtype.ext (List.ext_getElem (by simp) fun i _ _ ↦ by simp)

/-- Scoped `Primcodable` instance on nonempty lists
`{L : List (ℤ × QuantumLinearForm K) // 1 ≤ L.length}`. -/
noncomputable scoped instance instPrimcodableNonemptyQuantumList {K : ℕ} :
    Primcodable {L : List (ℤ × QuantumLinearForm K) // 1 ≤ L.length} :=
  Primcodable.subtype (PrimrecRel.comp Primrec.nat_le (Primrec.const 1) Primrec.list_length)

/-- Scoped `Primcodable` instance on fixed-arity `Fin m`-indexed quantum linear-form inequalities
`Σ m : {m : ℕ // 1 ≤ m}, Fin m.1 → ℤ × QuantumLinearForm K`. -/
noncomputable scoped instance instPrimcodableSigmaQuantumList {K : ℕ} :
    Primcodable (Σ m : {m : ℕ // 1 ≤ m}, Fin m.1 → ℤ × QuantumLinearForm K) :=
  Primcodable.ofEquiv _ equivQuantumList

private lemma computable_listToGeneralInstance {K : ℕ} (hK : 1 ≤ K) :
    Computable fun L : {L : List (ℤ × QuantumLinearForm K) // 1 ≤ L.length} ↦
      (⟨(⟨L.1.length, L.2⟩, ⟨K, hK⟩), fun i ↦ L.1[i.1]⟩ :
        Σ mk : {m : ℕ // 1 ≤ m} × {k : ℕ // 1 ≤ k}, Fin mk.1.1 → ℤ × QuantumLinearForm mk.2.1) := by
  let encTerm : (ℤ × QuantumLinearForm K) → (ℤ × List (Finset (List ℤ))) := fun p ↦
    (p.1, p.2.map fun S ↦ ((finsetToSortedList S).map List.ofFn).toFinset)
  have hencS : Primrec fun S : LinearFormSystem K ↦
      ((finsetToSortedList S).map List.ofFn).toFinset :=
    primrec_list_toFinset.comp (Primrec.list_map primrec_finsetToSortedList
      ((Primrec.list_ofFn fun i : Fin K ↦ Primrec.fin_app.comp Primrec.id
        (Primrec.const i)).comp Primrec.snd).to₂)
  have hencTerm : Primrec encTerm :=
    Primrec.pair Primrec.fst (Primrec.list_map Primrec.snd (hencS.comp Primrec.snd).to₂)
  have hmap : Primrec fun L : {L : List (ℤ × QuantumLinearForm K) // 1 ≤ L.length} ↦
      (K, L.1.map encTerm) :=
    Primrec.pair (Primrec.const K)
      (Primrec.list_map Primrec.subtype_val (hencTerm.comp Primrec.snd).to₂)
  have heq_img : ∀ L : {L : List (ℤ × QuantumLinearForm K) // 1 ≤ L.length},
      (equivValidQuantumInstance
        ⟨(⟨L.1.length, L.2⟩, ⟨K, hK⟩), fun i ↦ L.1[i.1]⟩).1 = (K, L.1.map encTerm) := by
    rintro ⟨L, hL⟩
    dsimp only [equivValidQuantumInstance, Equiv.coe_fn_mk]
    refine Prod.ext rfl (List.ext_getElem (by simp) fun i hi _ ↦ ?_)
    simp only [List.getElem_ofFn, List.getElem_map, encTerm]
    refine Prod.ext rfl (List.ext_getElem (by simp) fun j hj _ ↦ ?_)
    simp only [List.getElem_map]
    ext v; simp [Finset.mem_image, List.mem_toFinset, mem_finsetToSortedList]
  refine ((Primrec.of_equiv_symm (e := equivValidQuantumInstance)).comp
    (Primrec.subtype_mk (hp := primrecPred_isValidQuantumInstance)
      (h := fun L ↦ by
        rw [← heq_img L]
        exact (equivValidQuantumInstance _).2) hmap)).to_comp.of_eq fun L ↦ by
      have hsub :
          (⟨(K, L.1.map encTerm), (by
              rw [← heq_img L]
              exact (equivValidQuantumInstance _).2)⟩ :
            {p : ℕ × List (ℤ × List (Finset (List ℤ))) // IsValidQuantumInstance p}) =
            equivValidQuantumInstance ⟨(⟨L.1.length, L.2⟩, ⟨K, hK⟩), fun i ↦ L.1[i.1]⟩ :=
        Subtype.ext (heq_img L).symm
      rw [hsub, Equiv.symm_apply_apply]

end VariableArityEncoding

/-! ### 3. Density Invariance under Variable Padding and Universe Lifting -/

section PaddingAndUniverse

/-- Reindexing an unsigned linear-form system along `Fin.castLE hk` (`k ≤ m`) preserves
`LinearFormSystem.density` for every finite abelian group `G` and subset `A : Finset G`. -/
theorem LinearFormSystem.density_reindex_castLE {k m : ℕ} (hk : k ≤ m) (L : LinearFormSystem k)
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    LinearFormSystem.density (L.image (LinearForm.reindex (Fin.castLE hk))) A = L.density A := by
  classical
  rw [LinearFormSystem.density_eq_card_filter_div, LinearFormSystem.density_eq_card_filter_div]
  have hholds : ∀ h : Fin m → G,
      LinearFormSystem.HoldsIn (L.image (LinearForm.reindex (Fin.castLE hk))) A h ↔
        L.HoldsIn A (h ∘ Fin.castLE hk) := fun h ↦ by
    simp [LinearFormSystem.holdsIn_def, LinearForm.eval_reindex]
  let split : (Fin m → G) → (Fin k → G) × (Fin (m - k) → G) := fun h ↦
    (h ∘ Fin.castLE hk, fun j ↦ h ⟨k + j.1, by omega⟩)
  let join : (Fin k → G) × (Fin (m - k) → G) → (Fin m → G) := fun p x ↦
    if hx : x.1 < k then p.1 ⟨x.1, hx⟩ else p.2 ⟨x.1 - k, by omega⟩
  have hcard : #(Finset.univ.filter fun h : Fin m → G ↦
        LinearFormSystem.HoldsIn (L.image (LinearForm.reindex (Fin.castLE hk))) A h) =
      #(Finset.univ.filter fun g : Fin k → G ↦ L.HoldsIn A g) * (Fintype.card G) ^ (m - k) := by
    have hprod : #(Finset.univ.filter fun g : Fin k → G ↦ L.HoldsIn A g) *
        (Fintype.card G) ^ (m - k) =
        #((Finset.univ.filter fun g : Fin k → G ↦ L.HoldsIn A g) ×ˢ
          (Finset.univ : Finset (Fin (m - k) → G))) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    refine Finset.card_nbij' split join ?_ ?_ (fun h _ ↦ ?_) (fun ⟨g, t⟩ _ ↦ ?_)
    · intro h hh
      have hh' := (hholds h).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh'⟩, Finset.mem_univ _⟩)
    · rintro ⟨g, t⟩ hp
      have hg := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp)).1).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hholds _).mpr ?_⟩)
      have hcomp : (join (g, t)) ∘ Fin.castLE hk = g := funext fun i ↦ by
        simp [join, i.2]
      rwa [hcomp]
    · ext x
      by_cases hx : x.1 < k
      · simp [join, split, hx]
      · simp only [join, split, hx, ↓reduceDIte]
        exact congrArg h (Fin.ext (show k + (x.1 - k) = x.1 by omega))
    · ext i
      · simp [split, join, i.2]
      · simp only [split, join]
        have hnot : ¬ k + i.1 < k := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg t (Fin.ext (show k + i.1 - k = i.1 by omega))
  have hpow : (Fintype.card G : ℝ) ^ m =
      (Fintype.card G : ℝ) ^ k * (Fintype.card G : ℝ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [hcard, Nat.cast_mul, Nat.cast_pow, hpow, mul_div_mul_right]
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  exact pow_ne_zero _ hpos.ne'

private abbrev transportAddCommGroupAux {A B : Type*} [AddCommGroup A]
    [Zero B] [Add B] [Neg B] [Sub B] [SMul ℕ B] [SMul ℤ B] (e : A ≃ B)
    (h0 : e.symm 0 = 0) (hadd : ∀ x y : B, e.symm (x + y) = e.symm x + e.symm y)
    (hneg : ∀ x : B, e.symm (-x) = -e.symm x)
    (hsub : ∀ x y : B, e.symm (x - y) = e.symm x - e.symm y)
    (hnsmul : ∀ (x : B) (n : ℕ), e.symm (n • x) = n • e.symm x)
    (hzsmul : ∀ (x : B) (n : ℤ), e.symm (n • x) = n • e.symm x) : AddCommGroup B :=
  e.symm.injective.addCommGroup e.symm h0 hadd hneg hsub hnsmul hzsmul

private abbrev transportAddCommGroup {A B : Type*} [AddCommGroup A] (e : A ≃ B) :
    AddCommGroup B :=
  @transportAddCommGroupAux A B _ ⟨e 0⟩ ⟨fun x y ↦ e (e.symm x + e.symm y)⟩
    ⟨fun x ↦ e (-e.symm x)⟩ ⟨fun x y ↦ e (e.symm x - e.symm y)⟩
    ⟨fun n x ↦ e (n • e.symm x)⟩ ⟨fun n x ↦ e (n • e.symm x)⟩ e
    (e.symm_apply_apply 0) (fun _ _ ↦ e.symm_apply_apply _) (fun _ ↦ e.symm_apply_apply _)
    (fun _ _ ↦ e.symm_apply_apply _) (fun _ _ ↦ e.symm_apply_apply _)
    (fun _ _ ↦ e.symm_apply_apply _)

private def transportAddEquiv {A B : Type*} [AddCommGroup A] (e : A ≃ B) :
    @AddEquiv A B _ (transportAddCommGroup e).toAdd :=
  @AddEquiv.mk A B _ (transportAddCommGroup e).toAdd e fun _ _ ↦ congrArg e (by simp)

/-- Universe invariance of finite-abelian-group quantum linear-form inequality validity across
every universe `Type u`. -/
theorem forall_quantumLinearForm_sum_nonneg_iff_univ.{u} {k : ℕ}
    (L : List (ℤ × QuantumLinearForm k)) :
    (∀ (G : Type u) [AddCommGroup G] [Fintype G] (A : Finset G),
      0 ≤ (L.map fun p ↦ (p.1 : ℝ) * QuantumLinearForm.density p.2 A).sum) ↔
    (∀ (G : Type) [AddCommGroup G] [Fintype G] (A : Finset G),
      0 ≤ (L.map fun p ↦ (p.1 : ℝ) * QuantumLinearForm.density p.2 A).sum) := by
  refine ⟨fun hu G _ _ A ↦ ?_, fun h0 G _ _ A ↦ ?_⟩
  · let G' : Type u := ULift.{u} G
    let e : G ≃ G' := Equiv.ulift.symm
    let instACG : AddCommGroup G' := transportAddCommGroup e
    let instFin : Fintype G' := Fintype.ofEquiv G e
    let ae : @AddEquiv G G' _ instACG.toAdd := transportAddEquiv e
    let A' : Finset G' := A.map ae.toEmbedding
    have hval := @hu G' instACG instFin A'
    have hsum : (L.map fun p ↦ (p.1 : ℝ) * @QuantumLinearForm.density k G' instACG instFin p.2 A') =
        L.map fun p ↦ (p.1 : ℝ) * QuantumLinearForm.density p.2 A :=
      List.map_congr_left fun p _ ↦ by
        rw [@QuantumLinearForm.density_map_addEquiv k G G' _ instACG _ instFin ae p.2 A]
    rwa [hsum] at hval
  · let G₀ : Type := Fin (Fintype.card G)
    let e : G ≃ G₀ := Fintype.equivFin G
    let instACG : AddCommGroup G₀ := transportAddCommGroup e
    let instFin : Fintype G₀ := Fintype.ofEquiv G e
    let ae : @AddEquiv G G₀ _ instACG.toAdd := transportAddEquiv e
    let A₀ : Finset G₀ := A.map ae.toEmbedding
    have hval := @h0 G₀ instACG instFin A₀
    have hsum : (L.map fun p ↦ (p.1 : ℝ) * @QuantumLinearForm.density k G₀ instACG instFin p.2 A₀) =
        L.map fun p ↦ (p.1 : ℝ) * QuantumLinearForm.density p.2 A :=
      List.map_congr_left fun p _ ↦ by
        rw [@QuantumLinearForm.density_map_addEquiv k G G₀ _ instACG _ instFin ae p.2 A]
    rwa [hsum] at hval

end PaddingAndUniverse

/-! ### 4. Computable Bounded-Degree Compiler and Theorem 1 -/

section ComputableCompiler

private lemma computable_linearForm_reindex {k m : ℕ} (σ : Fin k → Fin m) :
    Computable (LinearForm.reindex σ) := by
  refine computable_finPi fun j ↦ ?_
  have hsum_list : ∀ l : List (Fin k), Computable fun f : LinearForm k ↦
      (l.map fun i ↦ if j = σ i then f i else 0).sum := by
    intro l; induction l with
    | nil => simp only [List.map_nil, List.sum_nil]; exact Computable.const 0
    | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons]
      set restSum : LinearForm k → ℤ := fun f ↦ (rest.map fun i ↦ if j = σ i then f i else 0).sum
      change Computable fun f : LinearForm k ↦ (if j = σ i then f i else 0) + restSum f
      by_cases h : j = σ i
      · simp only [h, ↓reduceIte]
        exact Computability.primrec_int_add.to_comp.comp
          (Primrec.fin_app.to_comp.comp Computable.id (Computable.const i)) ih
      · simp only [h, ↓reduceIte, zero_add]
        exact ih
  refine (hsum_list (List.finRange k)).of_eq fun f ↦ ?_
  rw [LinearForm.reindex_def, LinearForm.compForms_def, Finset.sum_apply]
  rw [Fin.sum_univ_def]
  congr 1; refine List.map_congr_left fun i _ ↦ ?_
  simp [Pi.single_apply]

private lemma computable_reindexPair {k m : ℕ} (σ : Fin k → Fin m) :
    Computable (SignedLinearFormSystem.reindexPair σ) :=
  Computable.pair
    (Computable.list_map Computable.fst ((computable_linearForm_reindex σ).comp Computable.snd).to₂)
    (Computable.list_map Computable.snd ((computable_linearForm_reindex σ).comp Computable.snd).to₂)

private lemma computable₂_unionPair {k : ℕ} :
    Computable₂ (@SignedLinearFormSystem.unionPair k) :=
  Computable₂.mk <| Computable.pair
    (Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd))
    (Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.fst)
      (Computable.snd.comp Computable.snd))

private lemma computable₂_glueAnchorList {k r₁ r₂ : ℕ} :
    Computable₂ (@SignedLinearFormSystem.glueAnchorList k r₁ r₂) :=
  Computable₂.mk <| computable₂_unionPair.comp
    ((computable_reindexPair _).comp Computable.fst)
    ((computable_reindexPair _).comp Computable.snd)

private lemma computable_coordSignedList (k d : ℕ) (j : Fin k) :
    Computable₂ (SignedLinearFormSystem.coordSignedList k d j) := by
  let table : Fin (d + 1) → Fin (d + 1) →
      List (LinearForm (k + 3 * d)) × List (LinearForm (k + 3 * d)) :=
    fun a b ↦ SignedLinearFormSystem.coordSignedList k d j a.1 b.1
  let ejFn : ℕ × ℕ → ℕ := fun p ↦ if p.1 + p.2 ≤ d then p.1 else 0
  let tjFn : ℕ × ℕ → ℕ := fun p ↦ if p.1 + p.2 ≤ d then p.2 else 0
  have hle_cond : PrimrecPred fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ d :=
    PrimrecRel.comp Primrec.nat_le (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const d)
  have hej : Computable ejFn :=
    (Primrec.ite hle_cond Primrec.fst (Primrec.const 0)).to_comp.of_eq fun _ ↦ rfl
  have htj : Computable tjFn :=
    (Primrec.ite hle_cond Primrec.snd (Primrec.const 0)).to_comp.of_eq fun _ ↦ rfl
  have hrow : ∀ a : Fin (d + 1), Computable fun p : ℕ × ℕ ↦
      (List.finRange (d + 1)).foldr
        (fun b acc ↦ if b.1 = tjFn p then table a b else acc) ([], []) := fun a ↦
    computable_foldr_finRange (fun b (_ : ℕ × ℕ) ↦ table a b)
      (fun b ↦ Computable.const (table a b)) htj ([], []) (List.finRange (d + 1))
  have hfull : Computable fun p : ℕ × ℕ ↦
      (List.finRange (d + 1)).foldr (fun a acc ↦
        if a.1 = ejFn p then (List.finRange (d + 1)).foldr
          (fun b acc2 ↦ if b.1 = tjFn p then table a b else acc2) ([], [])
        else acc) ([], []) :=
    computable_foldr_finRange (fun a p ↦ (List.finRange (d + 1)).foldr
      (fun b acc2 ↦ if b.1 = tjFn p then table a b else acc2) ([], []))
      hrow hej ([], []) (List.finRange (d + 1))
  refine Computable₂.mk <| hfull.of_eq fun p ↦ ?_
  have he_lt : ejFn p < d + 1 := by dsimp only [ejFn]; split_ifs <;> omega
  have ht_lt : tjFn p < d + 1 := by dsimp only [tjFn]; split_ifs <;> omega
  have ha_ex : ∃ a ∈ List.finRange (d + 1), a.1 = ejFn p :=
    ⟨⟨ejFn p, he_lt⟩, List.mem_finRange _, rfl⟩
  have hb_ex : ∃ b ∈ List.finRange (d + 1), b.1 = tjFn p :=
    ⟨⟨tjFn p, ht_lt⟩, List.mem_finRange _, rfl⟩
  rw [foldr_finRange_eq_at _ _ _ _ he_lt ha_ex, foldr_finRange_eq_at _ _ _ _ ht_lt hb_ex]
  dsimp only [table, ejFn, tjFn]
  by_cases hsum : p.1 + p.2 ≤ d
  · simp only [hsum, ↓reduceIte]
  · simp only [hsum, ↓reduceIte]
    have hcongr : ∀ (x₁ y₁ x₂ y₂ : ℕ) {h₁ : _ = 3 * d} {h₂ : _ = 3 * d},
        x₁ = x₂ → y₁ = y₂ →
        SignedLinearFormSystem.castAuxList h₁
          (SignedLinearFormSystem.glueAnchorList
            (SignedLinearFormSystem.glueAnchorList
              (SignedLinearFormSystem.gluePowList (3 * d - 2 * x₁ - 3 * y₁)
                (SignedLinearFormSystem.symVertexList k j))
              (SignedLinearFormSystem.gluePowList x₁ (SignedLinearFormSystem.symEdgeList k j)))
            (SignedLinearFormSystem.gluePowList y₁
              (SignedLinearFormSystem.symTriangleList k j))) =
        SignedLinearFormSystem.castAuxList h₂
          (SignedLinearFormSystem.glueAnchorList
            (SignedLinearFormSystem.glueAnchorList
              (SignedLinearFormSystem.gluePowList (3 * d - 2 * x₂ - 3 * y₂)
                (SignedLinearFormSystem.symVertexList k j))
              (SignedLinearFormSystem.gluePowList x₂ (SignedLinearFormSystem.symEdgeList k j)))
            (SignedLinearFormSystem.gluePowList y₂
              (SignedLinearFormSystem.symTriangleList k j))) := by
      rintro _ _ _ _ _ _ rfl rfl; rfl
    exact @hcongr _ _ _ _ (by simp) (by simp [hsum]) (by simp [hsum]) (by simp [hsum])

private lemma computable_glueCoordsListAux (k d : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k),
      Computable fun et : (Fin k → ℕ) × (Fin k → ℕ) ↦
        SignedLinearFormSystem.glueCoordsListAux k d et.1 et.2 m hm
  | 0, _ => Computable.const ([], [])
  | m + 1, hm => by
    have hprev := computable_glueCoordsListAux k d m (by omega)
    have h1 : Computable fun et : (Fin k → ℕ) × (Fin k → ℕ) ↦ et.1 ⟨m, hm⟩ :=
      Primrec.fin_app.to_comp.comp Computable.fst (Computable.const (⟨m, hm⟩ : Fin k))
    have h2 : Computable fun et : (Fin k → ℕ) × (Fin k → ℕ) ↦ et.2 ⟨m, hm⟩ :=
      Primrec.fin_app.to_comp.comp Computable.snd (Computable.const (⟨m, hm⟩ : Fin k))
    exact computable₂_glueAnchorList.comp hprev
      ((computable_coordSignedList k d ⟨m, hm⟩).comp h1 h2)

private lemma computable_monomialSignedList (k d : ℕ) :
    Computable fun et : (Fin k → ℕ) × (Fin k → ℕ) ↦
      SignedLinearFormSystem.monomialSignedList k d et.1 et.2 :=
  computable₂_unionPair.comp
    (Computable.const (SignedLinearFormSystem.reindexPair (Fin.castAdd (3 * k * d))
      (SignedLinearFormSystem.pinpointListM k)))
    ((computable_reindexPair _).comp (computable_glueCoordsListAux k d k le_rfl))

private lemma list_flatten_map_eq_flatMap {α β : Type*} (l : List α) (f : α → List β) :
    (l.map f).flatten = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]

private lemma computable_list_flatMap {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} (hf : Computable f) :
    Computable fun l : List α ↦ l.flatMap f := by
  have hmap : Computable₂ fun (_ : List α) (a : α) ↦ f a :=
    Computable₂.mk <| (hf.comp Computable.snd).of_eq fun _ ↦ rfl
  refine (Primrec.list_flatten.to_comp.comp
    (Computable.list_map Computable.id hmap)).of_eq fun l ↦ ?_
  exact list_flatten_map_eq_flatMap l f

private lemma computable_pair_comp {α β γ σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] [Primcodable σ] {f : β → γ → σ} {g : α → β × γ}
    (hf : Computable₂ f) (hg : Computable g) :
    Computable fun a ↦ f (g a).1 (g a).2 :=
  Computable.comp (f := fun p : β × γ ↦ f p.1 p.2) hf hg

private lemma computable_scaleSignedList {α : Type*} {n : ℕ} [Primcodable α]
    {c : α → ℤ} (hc : Computable c)
    {L : α → List (ℤ × List (LinearForm n))} (hL : Computable L) :
    Computable fun a ↦ (L a).map fun p ↦ (c a * p.1, p.2) := by
  have hmul : Computable₂ fun (a : α) (p : ℤ × List (LinearForm n)) ↦
      (c a * p.1, p.2) :=
    Computable₂.mk <| Computable.pair
      (Computability.primrec_int_mul.to_comp.comp
        (hc.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  exact Computable.list_map hL hmul

private lemma computable_comp_triple_fst {α β γ σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] [Primcodable σ] {f : α → β → σ}
    (hf : Computable fun p : α × β ↦ f p.1 p.2) :
    Computable fun x : α × β × γ ↦ f x.1 x.2.1 :=
  (hf.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd))).of_eq fun _ ↦ rfl

private lemma computable_monomialSignedListTriple (k d : ℕ) :
    Computable fun etc : (Fin k → ℕ) × (Fin k → ℕ) × ℤ ↦
      SignedLinearFormSystem.monomialSignedList k d etc.1 etc.2.1 :=
  computable_comp_triple_fst (computable_monomialSignedList k d)

private lemma computable_expandMonomial (k d : ℕ) :
    Computable fun etc : (Fin k → ℕ) × (Fin k → ℕ) × ℤ ↦
      SignedLinearFormSystem.expandSignedList
        (SignedLinearFormSystem.monomialSignedList k d etc.1 etc.2.1).1
        (SignedLinearFormSystem.monomialSignedList k d etc.1 etc.2.1).2 :=
  computable_pair_comp
    (SignedLinearFormSystem.primrec₂_expandSignedList (k + 3 * k * d)).to_comp
    (computable_monomialSignedListTriple k d)

private lemma computable_compileOneTerm (k d : ℕ) :
    Computable fun etc : (Fin k → ℕ) × (Fin k → ℕ) × ℤ ↦
      (SignedLinearFormSystem.expandSignedList
        (SignedLinearFormSystem.monomialSignedList k d etc.1 etc.2.1).1
        (SignedLinearFormSystem.monomialSignedList k d etc.1 etc.2.1).2).map
        fun p ↦ (etc.2.2 * p.1, p.2) :=
  computable_scaleSignedList (c := fun etc ↦ etc.2.2) (Computable.snd.comp Computable.snd)
    (computable_expandMonomial k d)

private lemma computable_compileTermList (k d : ℕ) :
    Computable (SignedLinearFormSystem.compileTermList k d) := by
  refine (computable_list_flatMap (computable_compileOneTerm k d)).of_eq fun terms ↦ ?_
  rw [SignedLinearFormSystem.compileTermList_def]

/-- Compiles `q : MvPolynomial (Fin k ⊕ Fin k) ℤ` at fixed degree parameter `d ≤ d₁` into a
weighted list of quantum linear-form systems on the common padded arity `k + 3 * k * d₁`. -/
noncomputable def compileBoundedAt (k d d₁ : ℕ) (hd : d ≤ d₁)
    (q : MvPolynomial (Fin k ⊕ Fin k) ℤ) : List (ℤ × QuantumLinearForm (k + 3 * k * d₁)) :=
  let hle : k + 3 * k * d ≤ k + 3 * k * d₁ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) k
  let terms := (Finsupp.toNormalizedList q.coeff).map fun mc ↦
    (fun j ↦ mc.1 (Sum.inl j), fun j ↦ mc.1 (Sum.inr j), mc.2)
  (SignedLinearFormSystem.compileTermList k d terms).map fun p ↦
    (p.1, [(p.2.map (LinearForm.reindex (Fin.castLE hle))).toFinset])

/-- Definitional unfolding of `compileBoundedAt`. -/
theorem compileBoundedAt_def (k d d₁ : ℕ) (hd : d ≤ d₁) (q : MvPolynomial (Fin k ⊕ Fin k) ℤ) :
    compileBoundedAt k d d₁ hd q =
      let hle : k + 3 * k * d ≤ k + 3 * k * d₁ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) k
      let terms := (Finsupp.toNormalizedList q.coeff).map fun mc ↦
        (fun j ↦ mc.1 (Sum.inl j), fun j ↦ mc.1 (Sum.inr j), mc.2)
      (SignedLinearFormSystem.compileTermList k d terms).map fun p ↦
        (p.1, [(p.2.map (LinearForm.reindex (Fin.castLE hle))).toFinset]) := by rfl

private lemma computable_compileBoundedAt (k d d₁ : ℕ) (hd : d ≤ d₁) :
    Computable (compileBoundedAt k d d₁ hd) := by
  have hcoeff : Computable fun q : MvPolynomial (Fin k ⊕ Fin k) ℤ ↦
      Finsupp.toNormalizedList q.coeff :=
    (Finsupp.primrec_toNormalizedList.comp
      ((Primrec.of_equiv (e := MvPolynomial.equivFinsupp (Fin k ⊕ Fin k) ℤ)).of_eq
        MvPolynomial.equivFinsupp_apply)).to_comp
  have hinl : Computable fun mc : (Fin k ⊕ Fin k →₀ ℕ) × ℤ ↦ fun j : Fin k ↦ mc.1 (Sum.inl j) :=
    computable_finPi fun j ↦ Finsupp.primrec₂_apply.to_comp.comp Computable.fst
      (Computable.const (Sum.inl j))
  have hinr : Computable fun mc : (Fin k ⊕ Fin k →₀ ℕ) × ℤ ↦ fun j : Fin k ↦ mc.1 (Sum.inr j) :=
    computable_finPi fun j ↦ Finsupp.primrec₂_apply.to_comp.comp Computable.fst
      (Computable.const (Sum.inr j))
  have hterm : Computable fun mc : (Fin k ⊕ Fin k →₀ ℕ) × ℤ ↦
      (fun j ↦ mc.1 (Sum.inl j), fun j ↦ mc.1 (Sum.inr j), mc.2) :=
    Computable.pair hinl (Computable.pair hinr Computable.snd)
  have hterms : Computable fun q : MvPolynomial (Fin k ⊕ Fin k) ℤ ↦
      (Finsupp.toNormalizedList q.coeff).map fun mc ↦
        (fun j ↦ mc.1 (Sum.inl j), fun j ↦ mc.1 (Sum.inr j), mc.2) :=
    Computable.list_map hcoeff (hterm.comp Computable.snd).to₂
  have hcomp := (computable_compileTermList k d).comp hterms
  let hle : k + 3 * k * d ≤ k + 3 * k * d₁ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) k
  have hreidx : Computable fun p : ℤ × List (LinearForm (k + 3 * k * d)) ↦
      (p.1, [(p.2.map (LinearForm.reindex (Fin.castLE hle))).toFinset]) :=
    Computable.pair Computable.fst
      (Primrec.list_cons.to_comp.comp
        (primrec_list_toFinset.to_comp.comp
          (Computable.list_map Computable.snd
            ((computable_linearForm_reindex (Fin.castLE hle)).comp Computable.snd).to₂))
        (Computable.const []))
  exact (Computable.list_map hcomp (hreidx.comp Computable.snd).to₂).of_eq fun _ ↦ by rfl

private lemma sum_map_compileBoundedAt_density_eq {k d₁ : ℕ} (q : MvPolynomial (Fin k ⊕ Fin k) ℤ)
    (hd : max q.totalDegree 1 ≤ d₁) {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    ((compileBoundedAt k (max q.totalDegree 1) d₁ hd q).map
      fun p ↦ (p.1 : ℝ) * QuantumLinearForm.density p.2 A).sum =
      ((SignedLinearFormSystem.compileMvPoly k q).map fun p ↦ (p.1 : ℝ) * p.2.density A).sum := by
  classical
  let d := max q.totalDegree 1
  let hle : k + 3 * k * d ≤ k + 3 * k * d₁ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) k
  rw [compileBoundedAt_def, List.map_map]
  have hdens : ((SignedLinearFormSystem.compileTermList k d
        ((Finsupp.toNormalizedList q.coeff).map fun mc ↦
          (fun j ↦ mc.1 (Sum.inl j), fun j ↦ mc.1 (Sum.inr j), mc.2))).map
      fun p ↦ (p.1 : ℝ) *
        QuantumLinearForm.density
          ([(p.2.map (LinearForm.reindex (Fin.castLE hle))).toFinset] :
            QuantumLinearForm (k + 3 * k * d₁)) A).sum =
      ((SignedLinearFormSystem.compileTermList k d
        ((Finsupp.toNormalizedList q.coeff).map fun mc ↦
          (fun j ↦ mc.1 (Sum.inl j), fun j ↦ mc.1 (Sum.inr j), mc.2))).map
      fun p ↦ (p.1 : ℝ) * LinearFormSystem.density p.2.toFinset A).sum := by
    congr 1; refine List.map_congr_left fun p _ ↦ ?_
    have himg : (p.2.map (LinearForm.reindex (Fin.castLE hle))).toFinset =
        p.2.toFinset.image (LinearForm.reindex (Fin.castLE hle)) := by
      ext f; simp [List.mem_toFinset]
    rw [QuantumLinearForm.density_singleton, himg, LinearFormSystem.density_reindex_castLE]
  rw [show (fun x ↦ (x.1 : ℝ) * QuantumLinearForm.density x.2 A) ∘
        (fun p : ℤ × List (LinearForm (k + 3 * k * d)) ↦
          (p.1, [(p.2.map (LinearForm.reindex (Fin.castLE hle))).toFinset])) =
      fun p ↦ (p.1 : ℝ) *
        QuantumLinearForm.density
          ([(p.2.map (LinearForm.reindex (Fin.castLE hle))).toFinset] :
            QuantumLinearForm (k + 3 * k * d₁)) A from rfl]
  rw [hdens, SignedLinearFormSystem.sum_map_compileTermList_density, List.map_map]
  rw [SignedLinearFormSystem.compileMvPoly_def, List.map_map]
  change _ = ((SignedLinearFormSystem.compileTermList k d _).map fun p ↦
    (p.1 : ℝ) * LinearFormSystem.density p.2.toFinset A).sum
  rw [SignedLinearFormSystem.sum_map_compileTermList_density, List.map_map, Finset.sum_map_toList]
  have hnorm := Finsupp.sum_eq_list_sum_toNormalizedList (N := ℝ) q.coeff fun m c ↦
    (c : ℝ) * (SignedLinearFormSystem.toSystem
      (SignedLinearFormSystem.monomialSignedList k d (fun j ↦ m (Sum.inl j))
        (fun j ↦ m (Sum.inr j)))).density A
  exact hnorm.symm

/-- Nonempty bounded-degree compiler `(0, [{0}]) :: compileBoundedAt ...` selecting `d = min
(max q.totalDegree 1) d₁` into the fixed arity `k + 3 * k * d₁` (`1 ≤ length`). -/
noncomputable def compileBoundedNonempty (k d₁ : ℕ) (q : MvPolynomial (Fin k ⊕ Fin k) ℤ) :
    {L : List (ℤ × QuantumLinearForm (k + 3 * k * d₁)) // 1 ≤ L.length} :=
  let d : ℕ := min (max q.totalDegree 1) d₁
  let hd : d ≤ d₁ := min_le_right _ _
  ⟨(0, [({0} : LinearFormSystem (k + 3 * k * d₁))]) :: compileBoundedAt k d d₁ hd q, by simp⟩

/-- Exact weighted-density equivalence between `compileBoundedNonempty k d₁ q` and
`SignedLinearFormSystem.compileMvPoly k q` whenever `1 ≤ d₁` and `q.totalDegree ≤ d₁`. -/
theorem sum_map_compileBoundedNonempty_density_eq {k d₁ : ℕ} (hd₁ : 1 ≤ d₁)
    {q : MvPolynomial (Fin k ⊕ Fin k) ℤ} (hqdeg : q.totalDegree ≤ d₁)
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    ((compileBoundedNonempty k d₁ q).1.map
      fun p ↦ (p.1 : ℝ) * QuantumLinearForm.density p.2 A).sum =
      ((SignedLinearFormSystem.compileMvPoly k q).map fun p ↦ (p.1 : ℝ) * p.2.density A).sum := by
  have hd_le : max q.totalDegree 1 ≤ d₁ := max_le hqdeg hd₁
  have hd_eq : min (max q.totalDegree 1) d₁ = max q.totalDegree 1 := min_eq_left hd_le
  dsimp only [compileBoundedNonempty]
  rw [List.map_cons, List.sum_cons, Int.cast_zero, zero_mul, zero_add]
  have hcast : ∀ d₁' (hd₁' : d₁' ≤ d₁), d₁' = max q.totalDegree 1 →
      compileBoundedAt k d₁' d₁ hd₁' q =
        compileBoundedAt k (max q.totalDegree 1) d₁ hd_le q := by
    rintro d₁' hd₁' rfl; rfl
  rw [hcast _ _ hd_eq]
  exact sum_map_compileBoundedAt_density_eq q hd_le A

private lemma computable_compileBoundedNonempty (k d₁ : ℕ) :
    Computable (compileBoundedNonempty k d₁) := by
  let idx : MvPolynomial (Fin k ⊕ Fin k) ℤ → ℕ := fun q ↦ min (max q.totalDegree 1) d₁
  have hidx : Computable idx :=
    (Primrec.nat_min.to_comp.comp
      (Primrec.nat_max.to_comp.comp MvPolynomial.primrec_totalDegree.to_comp (Computable.const 1))
      (Computable.const d₁)).of_eq fun _ ↦ rfl
  let table : Fin (d₁ + 1) → MvPolynomial (Fin k ⊕ Fin k) ℤ →
      List (ℤ × QuantumLinearForm (k + 3 * k * d₁)) :=
    fun i q ↦ compileBoundedAt k i.1 d₁ (Nat.le_of_lt_succ i.2) q
  have htable : ∀ i : Fin (d₁ + 1), Computable (table i) :=
    fun i ↦ computable_compileBoundedAt k i.1 d₁ (Nat.le_of_lt_succ i.2)
  have hlookup := computable_foldr_finRange table htable hidx [] (List.finRange (d₁ + 1))
  have hcons : Computable fun q : MvPolynomial (Fin k ⊕ Fin k) ℤ ↦
      ((0, [({0} : LinearFormSystem (k + 3 * k * d₁))]) :
        ℤ × QuantumLinearForm (k + 3 * k * d₁)) ::
        (List.finRange (d₁ + 1)).foldr
          (fun i acc ↦ if i.1 = idx q then table i q else acc) [] :=
    Primrec.list_cons.to_comp.comp (Computable.const _) hlookup
  have hp_len : PrimrecPred fun L : List (ℤ × QuantumLinearForm (k + 3 * k * d₁)) ↦
      1 ≤ L.length := PrimrecRel.comp Primrec.nat_le (Primrec.const 1) Primrec.list_length
  refine (Computable.subtype_mk hp_len hcons (h := fun q ↦ by simp)).of_eq fun q ↦ ?_
  apply Subtype.ext
  dsimp only [compileBoundedNonempty]
  congr 1
  have hlt : idx q < d₁ + 1 := Nat.lt_succ_of_le (min_le_right _ _)
  exact foldr_finRange_eq_at (fun i ↦ table i q) [] (List.finRange (d₁ + 1)) (idx q) hlt
    ⟨⟨idx q, hlt⟩, List.mem_finRange _, rfl⟩

private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i.1] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

/-- Fixed-arity list-instance version of Theorem 1 (`\label{thm:general-undecidable}`,
`main.tex` line 223): there exists `K ≥ 1` such that deciding non-negativity of nonempty
`ℤ`-weighted linear combinations of `QuantumLinearForm K` densities across all finite abelian
groups in `Type u` is not a computable predicate. -/
theorem exists_arity_not_computablePred_forall_quantumLinearForm_list_nonneg.{u} :
    ∃ K : ℕ, 1 ≤ K ∧
      ¬ ComputablePred
        fun L : {L : List (ℤ × QuantumLinearForm K) // 1 ≤ L.length} ↦
          ∀ (G : Type u) [AddCommGroup G] [Fintype G] (A : Finset G),
            0 ≤ (L.1.map fun p ↦ (p.1 : ℝ) * QuantumLinearForm.density p.2 A).sum := by
  obtain ⟨k₀, d₁, hk₀, hd₁, F, hF_comp, hF_deg, hF_turan, hF_undec⟩ :=
    exists_bounded_bollobasReduction_not_computablePred
  let K : ℕ := k₀ + 3 * k₀ * d₁
  have hK : 1 ≤ K := by omega
  refine ⟨K, hK, fun hcomp ↦ hF_undec ?_⟩
  let red : ℕ → {L : List (ℤ × QuantumLinearForm K) // 1 ≤ L.length} :=
    fun e ↦ compileBoundedNonempty k₀ d₁ (F e)
  have hred : Computable red := (computable_compileBoundedNonempty k₀ d₁).comp hF_comp
  refine ComputablePred.computable_of_manyOneReducible ⟨red, hred, fun e ↦ ?_⟩ hcomp
  rw [forall_quantumLinearForm_sum_nonneg_iff_univ.{u}]
  refine ⟨fun hq G _ _ A ↦ ?_, fun hG ↦ ?_⟩
  · dsimp only [red]
    rw [sum_map_compileBoundedNonempty_density_eq hd₁ (hF_deg e) A]
    exact SignedLinearFormSystem.sum_map_compileMvPoly_density_nonneg (F e) hq A
  · by_contra hnot
    obtain ⟨n, hn, hlt⟩ := hF_turan e hnot
    obtain ⟨G, instACG, instFin, A, hneg⟩ :=
      SignedLinearFormSystem.exists_sum_map_compileMvPoly_density_lt_zero (by omega : 2 ≤ k₀)
        hn (F e) hlt
    have hpos := hG G A
    dsimp only [red] at hpos
    rw [sum_map_compileBoundedNonempty_density_eq hd₁ (hF_deg e) A] at hpos
    exact hneg.not_ge hpos

/-- Fixed-arity `Fin m`-indexed version of Theorem 1 (`\label{thm:general-undecidable}`,
`main.tex` line 223): there exists `K ≥ 1` such that deciding `0 ≤ ∑ i : Fin m, a_i t(L_i, A)`
across all finite abelian groups `G : Type u` and subsets `A : Finset G` is undecidable. -/
theorem exists_arity_not_computablePred_forall_quantumLinearForm_sum_nonneg.{u} :
    ∃ K : ℕ, 1 ≤ K ∧
      ¬ ComputablePred
        fun s : (Σ m : {m : ℕ // 1 ≤ m}, Fin m.1 → ℤ × QuantumLinearForm K) ↦
          ∀ (G : Type u) [AddCommGroup G] [Fintype G] (A : Finset G),
            0 ≤ ∑ i : Fin s.1.1, ((s.2 i).1 : ℝ) * QuantumLinearForm.density (s.2 i).2 A := by
  obtain ⟨K, hK, hundec⟩ :=
    exists_arity_not_computablePred_forall_quantumLinearForm_list_nonneg.{u}
  refine ⟨K, hK, fun hcomp ↦ hundec ?_⟩
  let red : {L : List (ℤ × QuantumLinearForm K) // 1 ≤ L.length} →
      (Σ m : {m : ℕ // 1 ≤ m}, Fin m.1 → ℤ × QuantumLinearForm K) :=
    equivQuantumList.symm
  have hred : Computable red := (Primrec.of_equiv_symm (e := equivQuantumList)).to_comp
  refine ComputablePred.computable_of_manyOneReducible ⟨red, hred, fun ⟨L, hL⟩ ↦ ?_⟩ hcomp
  simp only [red, equivQuantumList, Equiv.coe_fn_symm_mk]
  refine forall_congr' fun G ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun A ↦ ?_
  rw [list_map_sum_eq_fin_sum L fun p ↦ (p.1 : ℝ) * QuantumLinearForm.density p.2 A]
  exact Iff.rfl

/-- **Theorem 1**: Given `1 ≤ m`, `1 ≤ k`, quantum systems of
linear forms `L_1, ..., L_m` on `k` variables, and integers `a_1, ..., a_m`, deciding whether
`0 ≤ a_1 t(L_1, A) + ... + a_m t(L_m, A)` holds for every finite abelian group `G : Type u` and
every subset `A : Finset G` is undecidable. -/
theorem not_computablePred_forall_quantumLinearForm_sum_nonneg.{u} :
    ¬ ComputablePred
      fun s : (Σ mk : {m : ℕ // 1 ≤ m} × {k : ℕ // 1 ≤ k},
        Fin mk.1.1 → ℤ × QuantumLinearForm mk.2.1) ↦
        ∀ (G : Type u) [AddCommGroup G] [Fintype G] (A : Finset G),
          0 ≤ ∑ i : Fin s.1.1.1, ((s.2 i).1 : ℝ) * QuantumLinearForm.density (s.2 i).2 A := by
  intro hcomp
  obtain ⟨K, hK, hundec⟩ :=
    exists_arity_not_computablePred_forall_quantumLinearForm_list_nonneg.{u}
  refine hundec ?_
  let red : {L : List (ℤ × QuantumLinearForm K) // 1 ≤ L.length} →
      (Σ mk : {m : ℕ // 1 ≤ m} × {k : ℕ // 1 ≤ k}, Fin mk.1.1 → ℤ × QuantumLinearForm mk.2.1) :=
    fun L ↦ ⟨(⟨L.1.length, L.2⟩, ⟨K, hK⟩), fun i ↦ L.1[i.1]⟩
  refine ComputablePred.computable_of_manyOneReducible
    ⟨red, computable_listToGeneralInstance hK, fun ⟨L, hL⟩ ↦ ?_⟩ hcomp
  refine forall_congr' fun G ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun A ↦ ?_
  rw [list_map_sum_eq_fin_sum L fun p ↦ (p.1 : ℝ) * QuantumLinearForm.density p.2 A]

end ComputableCompiler

end Papers.arxiv_2505_07378

end
