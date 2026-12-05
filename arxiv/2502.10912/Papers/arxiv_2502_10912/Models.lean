/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ListPartition
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2502_10912.PartialPerm

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Combinatorial Models for $S_i$-Orbits: List Partitions, Partial Permutations, and EGFs

Combinatorial models, $i = n$ boundary analysis, numerical tables, strict partial permutations,
and formal exponential generating function derivations for Section 4 of
Colarusso--Evens (`arXiv:2502.10912`).

## Main declarations

* `Papers.arxiv_2502_10912.ResidualListPartition`, `ResidualListPartition.equivZero`,
  `ResidualListPartition.equivMemListPartition`, `ResidualListPartition.card_residualListPartition`,
  `ResidualListPartition.card_residualListPartition_fin`: residual (pointed) list partitions
  modeling $PIL_{\mathrm{res}}(n, r)$.
* `Papers.arxiv_2502_10912.listPartitionWithListOfLength`, `isEmpty_withListOfLength_zero`,
  `withListOfLengthEquivResidual`, `card_literalPILWithList_zero_ne_card_listPartition`,
  `card_literalPILWithList_eq_residual`: literal `(σ, L)` pair carrier of `\label{eq:PILwithlist}`,
  compiling $r = 0$ empty disproof vs `PIL(n)`, and canonical equivalence for $r \ge 1$.
* `Papers.arxiv_2502_10912.StrictPartialPerm`, `StrictPartialPerm.card_strictPartialPerm`,
  `StrictPartialPerm.restrictPerm`, `card_sum_residualListPartition_eq_card_strictPartialPerm`:
  strict partial permutations (`\mathcal{I}_n`).
* `Papers.arxiv_2502_10912.pil31Elem`, `pil31EquivFinNine`, `card_pil31_eq_nine`,
  `residualPILCount`, `residualPILCount_eq_choose_mul_factorial`,
  `residualPILCount_eq_factorial_div_mul`, `residualPILCount_succ_eq_mul`,
  `residualPILCount_triangle_rows`, `residualPILCount_row_sums`, `residualPILCount_row_sums_small`:
  Example `\label{ex:PIL31}`, Equation `\label{eq:countformula}`, recursion
  `\label{eq:nextone}`, and the numerical tables `\label{ex:formulatable}` and
  `\label{ex:firstsix}` (OEIS A070779).
* `Papers.arxiv_2502_10912.coeff_exp_X_div_one_sub_X`,
  `Papers.arxiv_2502_10912.coeff_X_pow_mul_exp_X_div_one_sub_X_complex`,
  `Papers.arxiv_2502_10912.coeff_bigegf_complex`: formal power series exponential generating
  function derivations in $\mathbb{C}\llbracket X \rrbracket$.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`):
* `\label{dfn:lists}`: `Combinatorics.OrderedList`, `Combinatorics.ListPartition` (from
  `PaperLib.Combinatorics.Enumerative.ListPartition`).
* `\label{eq:PILwithlist}`: `listPartitionWithListOfLength`, `isEmpty_withListOfLength_zero`,
  `card_literalPILWithList_zero_ne_card_listPartition`, `withListOfLengthEquivResidual`,
  `card_literalPILWithList_eq_residual`.
* `\label{ex:PIL31}`: `pil31Elem`, `pil31EquivFinNine`, `card_pil31_eq_nine`.
* `\label{eq:countformula}`, `\label{eq:nextone}`:
  `residualPILCount_eq_choose_mul_factorial`, `residualPILCount_eq_factorial_div_mul`,
  `residualPILCount_succ_eq_mul`.
* `\label{p:egfforSi}`, `\label{thm:bigegf}` (formal power series level):
  `coeff_X_pow_mul_exp_X_div_one_sub_X`, `coeff_X_pow_mul_exp_X_div_one_sub_X_complex`,
  `coeff_exp_X_div_one_sub_X_sub_X_div_one_sub_X`, `coeff_bigegf_complex`.
* `\label{ex:formulatable}`: `residualPILCount_triangle_rows`.
* `\label{ex:firstsix}`: `residualPILCount_row_sums`, `residualPILCount_row_sums_small`.

## Formalization notes

At $i = n$ ($n - i = 0$), literal `\label{eq:PILwithlist}` defines
$PIL(n, 0) = \{(\sigma, \Sigma) \in Li(n, 0) \times PIL(n) : \sigma \in \Sigma\}$, which is empty
because blocks of `ListPartition` are nonempty
(`card_literalPILWithList_zero_ne_card_listPartition`). `ResidualListPartition` preserves all parts
and gives the intended bijection with $S_n \backslash \mathcal{B}_n$ at $k = 0$ and with
`listPartitionWithListOfLength` for all $k \ge 1$. See `## Formalization Notes` in
`Papers/arxiv_2502_10912/README.md`.
-/

@[expose] public section

open scoped Finset Papers.arxiv_2502_10912

namespace Papers.arxiv_2502_10912

open Combinatorics

/-! ### Residual / pointed list partitions (`ResidualListPartition`) -/

/-- A pointed/residual list partition of `s` with a distinguished ordered list of length `r` and
a list partition of `s \ distinguished.support`, modeling $PIL_{\mathrm{res}}(n, r)$. -/
@[ext]
structure ResidualListPartition {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) where
  /-- The distinguished ordered list of length `r`. -/
  distinguished : OrderedList α
  /-- Support of the distinguished list lies inside `s`. -/
  distinguished_subset : distinguished.support ⊆ s
  /-- Length of the distinguished list equals `r`. -/
  distinguished_length : distinguished.length = r
  /-- List partition on the complement `s \ distinguished.support`. -/
  rest : ListPartition (s \ distinguished.support)

namespace ResidualListPartition
variable {α : Type*} [DecidableEq α]

/-- Extensionality characterization of `ResidualListPartition` via `distinguished` and
`rest.parts`. -/
theorem ext_iff' {s : Finset α} {r : ℕ} {p₁ p₂ : ResidualListPartition s r} :
    p₁ = p₂ ↔ p₁.distinguished = p₂.distinguished ∧ p₁.rest.parts = p₂.rest.parts :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, by
    rintro ⟨hd, hr⟩; rcases p₁ with ⟨d₁, _, _, r₁⟩; rcases p₂ with ⟨d₂, _, _, r₂⟩
    dsimp only at hd hr; subst hd; have : r₁ = r₂ := ListPartition.ext hr; subst this; rfl⟩

/-- Decidable equality on residual list partitions via `distinguished` and `rest.parts`. -/
instance {s : Finset α} {r : ℕ} : DecidableEq (ResidualListPartition s r) :=
  fun p₁ p₂ ↦ decidable_of_iff
    (p₁.distinguished = p₂.distinguished ∧ p₁.rest.parts = p₂.rest.parts) ext_iff'.symm

/-- At `r = 0`, `ResidualListPartition s 0` is canonically equivalent to `ListPartition s`. -/
def equivZero (s : Finset α) : ResidualListPartition s 0 ≃ ListPartition s where
  toFun p :=
    have h0 : p.distinguished.support = ∅ := by
      rw [← Finset.card_eq_zero, OrderedList.card_support, p.distinguished_length]
    ⟨p.rest.parts, p.rest.disjoint, by rw [p.rest.biUnion_support, h0, Finset.sdiff_empty],
      p.rest.nil_notMem⟩
  invFun L := ⟨OrderedList.nil, by simp, rfl, ⟨L.parts, L.disjoint,
    by rw [L.biUnion_support, OrderedList.support_nil, Finset.sdiff_empty], L.nil_notMem⟩⟩
  left_inv p := by
    have hnil := OrderedList.eq_nil_iff_length_eq_zero.mpr p.distinguished_length
    rcases p with ⟨σ, _, _, _⟩; dsimp only at hnil; subst hnil; rfl
  right_inv L := by ext1; rfl

@[simp] theorem equivZero_parts (s : Finset α) (p : ResidualListPartition s 0) :
    (equivZero s p).parts = p.rest.parts := rfl
@[simp] theorem equivZero_symm_distinguished (s : Finset α) (L : ListPartition s) :
    ((equivZero s).symm L).distinguished = OrderedList.nil := rfl
@[simp] theorem equivZero_symm_rest_parts (s : Finset α) (L : ListPartition s) :
    ((equivZero s).symm L).rest.parts = L.parts := rfl

/-- For `1 ≤ r`, `ResidualListPartition s r` is equivalent to pairs `(σ, L)` with
`σ ∈ L.parts` and `σ.length = r` (matching `PIL(n, r)`). -/
def equivMemListPartition {s : Finset α} {r : ℕ} (hr : 1 ≤ r) :
    ResidualListPartition s r ≃
      {p : OrderedList α × ListPartition s // p.1 ∈ p.2.parts ∧ p.1.length = r} where
  toFun p :=
    have hne : p.distinguished ≠ OrderedList.nil := fun h ↦ by
      have := p.distinguished_length; rw [h, OrderedList.length_nil] at this; omega
    ⟨(p.distinguished, ⟨insert p.distinguished p.rest.parts, fun σ₁ h₁ σ₂ h₂ hne' ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert] at h₁ h₂
        rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
        · exact absurd rfl hne'
        · rw [Function.onFun, Finset.disjoint_left]
          exact fun a ha₁ ha₂ ↦ (Finset.mem_sdiff.mp (p.rest.support_subset h₂ ha₂)).2 ha₁
        · rw [Function.onFun, Finset.disjoint_right]
          exact fun a ha₂ ha₁ ↦ (Finset.mem_sdiff.mp (p.rest.support_subset h₁ ha₁)).2 ha₂
        · exact p.rest.disjoint h₁ h₂ hne',
      by rw [Finset.biUnion_insert, p.rest.biUnion_support,
        Finset.union_sdiff_of_subset p.distinguished_subset],
      by simp [hne.symm, p.rest.nil_notMem]⟩), Finset.mem_insert_self _ _, p.distinguished_length⟩
  invFun q := ⟨q.1.1, q.1.2.support_subset q.2.1, q.2.2,
    ⟨q.1.2.parts.erase q.1.1, q.1.2.disjoint.subset (Finset.erase_subset _ _), by
      ext a; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff]; constructor
      · rintro ⟨τ, ⟨hne, hτ⟩, haτ⟩
        exact ⟨q.1.2.support_subset hτ haτ, fun haσ ↦ hne (q.1.2.eq_of_mem_parts hτ q.2.1
          (OrderedList.mem_support_iff.mp haτ) (OrderedList.mem_support_iff.mp haσ))⟩
      · rintro ⟨has, haσ⟩; obtain ⟨τ, ⟨hτ, haτ⟩, _⟩ := q.1.2.existsUnique_mem has
        exact ⟨τ, ⟨fun heq ↦ haσ (heq ▸ OrderedList.mem_support_iff.mpr haτ), hτ⟩,
          OrderedList.mem_support_iff.mpr haτ⟩,
      fun h ↦ q.1.2.nil_notMem (Finset.mem_of_mem_erase h)⟩⟩
  left_inv p := by
    have hnot : p.distinguished ∉ p.rest.parts := fun hmem ↦ by
      obtain ⟨a, ha⟩ := (Finset.card_pos (α := α)).mp (by
        rw [OrderedList.card_support, p.distinguished_length]; exact hr)
      exact (Finset.mem_sdiff.mp (p.rest.support_subset hmem ha)).2 ha
    rw [ext_iff']; exact ⟨rfl, Finset.erase_insert hnot⟩
  right_inv q := Subtype.ext (Prod.ext rfl (ListPartition.ext (Finset.insert_erase q.2.1)))

/-- Decomposition of `ResidualListPartition s r` over length-`r` ordered lists in `s`. -/
def equivSigmaListPartition (s : Finset α) (r : ℕ) :
    ResidualListPartition s r ≃
      Σ σ : orderedListsOfLength s r, ListPartition (s \ σ.1.support) where
  toFun p := ⟨⟨p.distinguished, mem_orderedListsOfLength_iff.mpr
    ⟨p.distinguished_subset, p.distinguished_length⟩⟩, p.rest⟩
  invFun x :=
    { distinguished := x.1.1, distinguished_subset := (mem_orderedListsOfLength_iff.mp x.1.2).1
      distinguished_length := (mem_orderedListsOfLength_iff.mp x.1.2).2, rest := x.2 }
  left_inv _ := rfl; right_inv _ := rfl

/-- Finite-type instance on `ResidualListPartition s r` for any `[DecidableEq α]`. -/
instance (s : Finset α) (r : ℕ) : Fintype (ResidualListPartition s r) :=
  Fintype.ofEquiv _ (equivSigmaListPartition s r).symm

/-- Exact cardinality of `ResidualListPartition s r` via Lah numbers. -/
theorem card_residualListPartition (s : Finset α) (r : ℕ) :
    Fintype.card (ResidualListPartition s r) =
      (#s).choose r * r.factorial * ∑ k ∈ Finset.range (#s - r + 1), (#s - r).lahNumber k := by
  rw [Fintype.card_congr (equivSigmaListPartition s r), Fintype.card_sigma]
  have hconst : ∀ σ : orderedListsOfLength s r, Fintype.card (ListPartition (s \ σ.1.support)) =
      ∑ k ∈ Finset.range (#s - r + 1), (#s - r).lahNumber k := fun σ ↦ by
    rw [card_listPartition, Finset.card_sdiff_of_subset (mem_orderedListsOfLength_iff.mp σ.2).1,
      OrderedList.card_support, (mem_orderedListsOfLength_iff.mp σ.2).2]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    card_orderedListsOfLength, smul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose,
    mul_comm r.factorial]

/-- Residual list partition count on `Fin n` with distinguished list length `r`. -/
theorem card_residualListPartition_fin (n r : ℕ) :
    Fintype.card (ResidualListPartition (Finset.univ : Finset (Fin n)) r) =
      n.choose r * r.factorial *
        Fintype.card (ListPartition (Finset.univ : Finset (Fin (n - r)))) := by
  rw [card_residualListPartition, Finset.card_univ, Fintype.card_fin, card_listPartition_fin]
end ResidualListPartition

/-! ### Literal `(σ, L)` pairs (`listPartitionWithListOfLength`) -/

section WithListOfLength
variable {α : Type*} [DecidableEq α]

/-- Literal pair subtype of Equation `\label{eq:PILwithlist}`: pairs `(σ, L)` with `σ ∈ L.parts`
and `σ.length = r`. Empty at `r = 0` because every part of a `ListPartition` is nonempty. -/
abbrev listPartitionWithListOfLength (s : Finset α) (r : ℕ) : Type _ :=
  {p : OrderedList α × ListPartition s // p.1 ∈ p.2.parts ∧ p.1.length = r}

/-- Unfolding identity for `listPartitionWithListOfLength`. -/
theorem listPartitionWithListOfLength_def (s : Finset α) (r : ℕ) :
    listPartitionWithListOfLength s r =
      {p : OrderedList α × ListPartition s // p.1 ∈ p.2.parts ∧ p.1.length = r} := rfl

/-- Scoped finite-type instance on `listPartitionWithListOfLength s r`. -/
noncomputable scoped instance (s : Finset α) (r : ℕ) :
    Fintype (listPartitionWithListOfLength s r) :=
  Fintype.ofEquiv _
    ({ toFun := fun p ↦ ⟨p.1.2, ⟨⟨p.1.1, p.2.1⟩, p.2.2⟩⟩
       invFun := fun x ↦ ⟨(x.2.1.1, x.1), x.2.1.2, x.2.2⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl } :
      listPartitionWithListOfLength s r ≃
        Σ L : ListPartition s, {σ : L.parts // σ.1.length = r}).symm

/-- At `r = 0`, `listPartitionWithListOfLength s 0` is empty. -/
theorem isEmpty_withListOfLength_zero (s : Finset α) :
    IsEmpty (listPartitionWithListOfLength s 0) :=
  ⟨fun ⟨⟨_, L⟩, hmem, hlen⟩ ↦
    L.nil_notMem (OrderedList.eq_nil_iff_length_eq_zero.mpr hlen ▸ hmem)⟩

/-- At `r = 0`, `Fintype.card (listPartitionWithListOfLength s 0) = 0`. -/
theorem card_withListOfLength_zero (s : Finset α) :
    Fintype.card (listPartitionWithListOfLength s 0) = 0 :=
  Fintype.card_eq_zero_iff.mpr (isEmpty_withListOfLength_zero s)

/-- For `1 ≤ r`, `listPartitionWithListOfLength s r ≃ ResidualListPartition s r`. -/
def withListOfLengthEquivResidual {s : Finset α} {r : ℕ} (hr : 1 ≤ r) :
    listPartitionWithListOfLength s r ≃ ResidualListPartition s r :=
  (ResidualListPartition.equivMemListPartition hr).symm

/-- For `1 ≤ r`, `Fintype.card (listPartitionWithListOfLength s r)` equals
`Fintype.card (ResidualListPartition s r)`. -/
theorem card_withListOfLength_of_one_le {s : Finset α} {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (listPartitionWithListOfLength s r) =
      Fintype.card (ResidualListPartition s r) :=
  Fintype.card_congr (withListOfLengthEquivResidual hr)
end WithListOfLength

/-! ### Boundary disproof for literal `PIL(n, 0)` and agreement for `k ≥ 1` -/

/-- Small-`n` evaluations of `Fintype.card (ListPartition (Finset.univ : Finset (Fin n)))` for
`0 ≤ n ≤ 6` (`1, 1, 3, 13, 73, 501, 4051`). -/
theorem card_listPartition_fin_small :
    Fintype.card (ListPartition (Finset.univ : Finset (Fin 0))) = 1 ∧
      Fintype.card (ListPartition (Finset.univ : Finset (Fin 1))) = 1 ∧
      Fintype.card (ListPartition (Finset.univ : Finset (Fin 2))) = 3 ∧
      Fintype.card (ListPartition (Finset.univ : Finset (Fin 3))) = 13 ∧
      Fintype.card (ListPartition (Finset.univ : Finset (Fin 4))) = 73 ∧
      Fintype.card (ListPartition (Finset.univ : Finset (Fin 5))) = 501 ∧
      Fintype.card (ListPartition (Finset.univ : Finset (Fin 6))) = 4051 := by
  simp only [card_listPartition_fin, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.lahNumber_zero_zero, Nat.lahNumber_zero_succ, Nat.lahNumber_succ_zero,
    Nat.lahNumber_succ_succ]; norm_num

/-- Compiling disproof of literal `\label{eq:PILwithlist}` at $i = n$ ($k = 0$):
`Fintype.card (listPartitionWithListOfLength (Finset.univ : Finset (Fin n)) 0) = 0 ≠ |PIL(n)|`. -/
theorem card_literalPILWithList_zero_ne_card_listPartition (n : ℕ) :
    Fintype.card (listPartitionWithListOfLength (Finset.univ : Finset (Fin n)) 0) ≠
      Fintype.card (ListPartition (Finset.univ : Finset (Fin n))) := by
  rw [card_withListOfLength_zero]; exact ne_of_lt Fintype.card_pos

/-- Concrete disproof witness at $n = 1$: literal $|PIL(1, 0)| = 0 \ne 1 = |PIL(1)|$. -/
theorem card_literalPILWithList_zero_ne_card_listPartition_one :
    Fintype.card (listPartitionWithListOfLength (Finset.univ : Finset (Fin 1)) 0) = 0 ∧
      Fintype.card (ListPartition (Finset.univ : Finset (Fin 1))) = 1 :=
  ⟨card_withListOfLength_zero _, card_listPartition_fin_small.2.1⟩

/-- Concrete disproof witness at $n = 3$: literal $|PIL(3, 0)| = 0 \ne 13 = |PIL(3)|$. -/
theorem card_literalPILWithList_zero_ne_card_listPartition_three :
    Fintype.card (listPartitionWithListOfLength (Finset.univ : Finset (Fin 3)) 0) = 0 ∧
      Fintype.card (ListPartition (Finset.univ : Finset (Fin 3))) = 13 :=
  ⟨card_withListOfLength_zero _, card_listPartition_fin_small.2.2.2.1⟩

/-- For every positive distinguished list length $k \ge 1$, `listPartitionWithListOfLength` has the
same cardinality as `ResidualListPartition`. -/
theorem card_literalPILWithList_eq_residual (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (listPartitionWithListOfLength (Finset.univ : Finset (Fin n)) k) =
      Fintype.card (ResidualListPartition (Finset.univ : Finset (Fin n)) k) :=
  card_withListOfLength_of_one_le hk

/-! ### Explicit enumeration of Example `\label{ex:PIL31}` -/

/-- The $9$ explicit elements of `PIL(3, 1)` from Example `\label{ex:PIL31}` in zero-based
`Fin 3` coordinates (`0, 1, 2` corresponding to `1, 2, 3`). -/
def pil31Elem : Fin 9 → listPartitionWithListOfLength (Finset.univ : Finset (Fin 3)) 1
  | ⟨0, _⟩ => ⟨(OrderedList.singleton 0, ListPartition.discrete _),
      by simp [ListPartition.discrete_parts], rfl⟩
  | ⟨1, _⟩ => ⟨(OrderedList.singleton 1, ListPartition.discrete _),
      by simp [ListPartition.discrete_parts], rfl⟩
  | ⟨2, _⟩ => ⟨(OrderedList.singleton 2, ListPartition.discrete _),
      by simp [ListPartition.discrete_parts], rfl⟩
  | ⟨3, _⟩ => ⟨(OrderedList.singleton 0, ⟨{OrderedList.singleton 0, ⟨[1, 2], by decide⟩}, by
      intro x hx y hy hne; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · simp [Function.onFun, OrderedList.singleton]
      · simp [Function.onFun, OrderedList.singleton]
      · exact (hne rfl).elim,
      by ext x; fin_cases x <;> simp [OrderedList.singleton],
      by simp [OrderedList.singleton, OrderedList.ext_iff]⟩), Finset.mem_insert_self _ _, rfl⟩
  | ⟨4, _⟩ => ⟨(OrderedList.singleton 0, ⟨{OrderedList.singleton 0, ⟨[2, 1], by decide⟩}, by
      intro x hx y hy hne; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · simp [Function.onFun, OrderedList.singleton]
      · simp [Function.onFun, OrderedList.singleton]
      · exact (hne rfl).elim,
      by ext x; fin_cases x <;> simp [OrderedList.singleton],
      by simp [OrderedList.singleton, OrderedList.ext_iff]⟩), Finset.mem_insert_self _ _, rfl⟩
  | ⟨5, _⟩ => ⟨(OrderedList.singleton 1, ⟨{OrderedList.singleton 1, ⟨[0, 2], by decide⟩}, by
      intro x hx y hy hne; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · simp [Function.onFun, OrderedList.singleton]
      · simp [Function.onFun, OrderedList.singleton]
      · exact (hne rfl).elim,
      by ext x; fin_cases x <;> simp [OrderedList.singleton],
      by simp [OrderedList.singleton, OrderedList.ext_iff]⟩), Finset.mem_insert_self _ _, rfl⟩
  | ⟨6, _⟩ => ⟨(OrderedList.singleton 1, ⟨{OrderedList.singleton 1, ⟨[2, 0], by decide⟩}, by
      intro x hx y hy hne; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · simp [Function.onFun, OrderedList.singleton]
      · simp [Function.onFun, OrderedList.singleton]
      · exact (hne rfl).elim,
      by ext x; fin_cases x <;> simp [OrderedList.singleton],
      by simp [OrderedList.singleton, OrderedList.ext_iff]⟩), Finset.mem_insert_self _ _, rfl⟩
  | ⟨7, _⟩ => ⟨(OrderedList.singleton 2, ⟨{OrderedList.singleton 2, ⟨[0, 1], by decide⟩}, by
      intro x hx y hy hne; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · simp [Function.onFun, OrderedList.singleton]
      · simp [Function.onFun, OrderedList.singleton]
      · exact (hne rfl).elim,
      by ext x; fin_cases x <;> simp [OrderedList.singleton],
      by simp [OrderedList.singleton, OrderedList.ext_iff]⟩), Finset.mem_insert_self _ _, rfl⟩
  | ⟨8, _⟩ => ⟨(OrderedList.singleton 2, ⟨{OrderedList.singleton 2, ⟨[1, 0], by decide⟩}, by
      intro x hx y hy hne; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · simp [Function.onFun, OrderedList.singleton]
      · simp [Function.onFun, OrderedList.singleton]
      · exact (hne rfl).elim,
      by ext x; fin_cases x <;> simp [OrderedList.singleton],
      by simp [OrderedList.singleton, OrderedList.ext_iff]⟩), Finset.mem_insert_self _ _, rfl⟩

private lemma singleton_injective {α : Type*} :
    Function.Injective (OrderedList.singleton (α := α)) := fun x y h ↦ by
  have hx : x ∈ OrderedList.singleton x := OrderedList.mem_singleton_iff.mpr rfl
  rw [h, OrderedList.mem_singleton_iff] at hx
  exact hx

private lemma singleton_ne_mk_pair {α : Type*} (x a b : α) (h : [a, b].Nodup)
    (hxa : a ≠ x) : OrderedList.singleton x ≠ ⟨[a, b], h⟩ := fun heq ↦ by
  have ha : a ∈ (⟨[a, b], h⟩ : OrderedList α) := by simp
  rw [← heq, OrderedList.mem_singleton_iff] at ha
  exact hxa ha

private lemma card_discrete_fin3_parts :
    #(ListPartition.discrete (Finset.univ : Finset (Fin 3))).parts = 3 := by
  simpa [ListPartition.discrete_parts] using
    Finset.card_image_of_injective (Finset.univ : Finset (Fin 3)) singleton_injective

/-- The explicit $9$-element listing `pil31Elem` is injective. -/
theorem pil31Elem_injective : Function.Injective pil31Elem := by
  intro a b hab
  have h1 : (pil31Elem a).1.1 = (pil31Elem b).1.1 := congrArg (fun x ↦ x.1.1) hab
  have h2 : (pil31Elem a).1.2.parts = (pil31Elem b).1.2.parts :=
    congrArg (fun x ↦ x.1.2.parts) hab
  have hc : #(pil31Elem a).1.2.parts = #(pil31Elem b).1.2.parts := congrArg Finset.card h2
  have hc0 : #(pil31Elem ⟨0, by decide⟩).1.2.parts = 3 := card_discrete_fin3_parts
  have hc1 : #(pil31Elem ⟨1, by decide⟩).1.2.parts = 3 := card_discrete_fin3_parts
  have hc2 : #(pil31Elem ⟨2, by decide⟩).1.2.parts = 3 := card_discrete_fin3_parts
  have hc3 : #(pil31Elem ⟨3, by decide⟩).1.2.parts = 2 :=
    Finset.card_pair (singleton_ne_mk_pair 0 1 2 (by decide) (by decide))
  have hc4 : #(pil31Elem ⟨4, by decide⟩).1.2.parts = 2 :=
    Finset.card_pair (singleton_ne_mk_pair 0 2 1 (by decide) (by decide))
  have hc5 : #(pil31Elem ⟨5, by decide⟩).1.2.parts = 2 :=
    Finset.card_pair (singleton_ne_mk_pair 1 0 2 (by decide) (by decide))
  have hc6 : #(pil31Elem ⟨6, by decide⟩).1.2.parts = 2 :=
    Finset.card_pair (singleton_ne_mk_pair 1 2 0 (by decide) (by decide))
  have hc7 : #(pil31Elem ⟨7, by decide⟩).1.2.parts = 2 :=
    Finset.card_pair (singleton_ne_mk_pair 2 0 1 (by decide) (by decide))
  have hc8 : #(pil31Elem ⟨8, by decide⟩).1.2.parts = 2 :=
    Finset.card_pair (singleton_ne_mk_pair 2 1 0 (by decide) (by decide))
  have hm3 : (⟨[1, 2], by decide⟩ : OrderedList (Fin 3)) ∈
      (pil31Elem ⟨3, by decide⟩).1.2.parts := by simp [pil31Elem]
  have hm4 : (⟨[1, 2], by decide⟩ : OrderedList (Fin 3)) ∉
      (pil31Elem ⟨4, by decide⟩).1.2.parts := by
    simp only [pil31Elem, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(singleton_ne_mk_pair 0 1 2 (by decide) (by decide)).symm,
      fun h ↦ absurd (congrArg OrderedList.toList h) (by decide)⟩
  have hm5 : (⟨[0, 2], by decide⟩ : OrderedList (Fin 3)) ∈
      (pil31Elem ⟨5, by decide⟩).1.2.parts := by simp [pil31Elem]
  have hm6 : (⟨[0, 2], by decide⟩ : OrderedList (Fin 3)) ∉
      (pil31Elem ⟨6, by decide⟩).1.2.parts := by
    simp only [pil31Elem, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(singleton_ne_mk_pair 1 0 2 (by decide) (by decide)).symm,
      fun h ↦ absurd (congrArg OrderedList.toList h) (by decide)⟩
  have hm7 : (⟨[0, 1], by decide⟩ : OrderedList (Fin 3)) ∈
      (pil31Elem ⟨7, by decide⟩).1.2.parts := by simp [pil31Elem]
  have hm8 : (⟨[0, 1], by decide⟩ : OrderedList (Fin 3)) ∉
      (pil31Elem ⟨8, by decide⟩).1.2.parts := by
    simp only [pil31Elem, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(singleton_ne_mk_pair 2 0 1 (by decide) (by decide)).symm,
      fun h ↦ absurd (congrArg OrderedList.toList h) (by decide)⟩
  fin_cases a <;> fin_cases b <;> (dsimp only at h1 h2 hc; first
    | rfl
    | (exfalso; simp only [pil31Elem] at h1; exact absurd (singleton_injective h1) (by decide))
    | (exfalso; simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8] at hc; omega)
    | (exfalso; rw [h2] at hm3; exact hm4 hm3)
    | (exfalso; rw [← h2] at hm3; exact hm4 hm3)
    | (exfalso; rw [h2] at hm5; exact hm6 hm5)
    | (exfalso; rw [← h2] at hm5; exact hm6 hm5)
    | (exfalso; rw [h2] at hm7; exact hm8 hm7)
    | (exfalso; rw [← h2] at hm7; exact hm8 hm7))

/-- Example `\label{ex:PIL31}`: `PIL(3, 1)` has cardinality $9$. -/
theorem card_pil31_eq_nine :
    Fintype.card (listPartitionWithListOfLength (Finset.univ : Finset (Fin 3)) 1) = 9 := by
  rw [card_withListOfLength_of_one_le (le_refl 1),
    ResidualListPartition.card_residualListPartition_fin, card_listPartition_fin_small.2.2.1]
  decide

/-- Explicit bijection `Fin 9 ≃ PIL(3, 1)` certifying Example `\label{ex:PIL31}`. -/
noncomputable def pil31EquivFinNine :
    Fin 9 ≃ listPartitionWithListOfLength (Finset.univ : Finset (Fin 3)) 1 :=
  Equiv.ofBijective pil31Elem
    ((Fintype.bijective_iff_injective_and_card pil31Elem).2
      ⟨pil31Elem_injective, by rw [Fintype.card_fin, card_pil31_eq_nine]⟩)

@[simp]
theorem pil31EquivFinNine_apply (k : Fin 9) : pil31EquivFinNine k = pil31Elem k := by rfl

/-! ### Formal exponential generating functions (`PowerSeries`) -/

section PowerSeriesEGF
open PowerSeries

private lemma coeff_subst_mul_eq {R : Type*} [CommRing R] (f : R⟦X⟧) {g : R⟦X⟧}
    (hg : constantCoeff g = 0) (h : R⟦X⟧) (n : ℕ) :
    coeff n (f.subst g * h) = ∑ k ∈ Finset.range (n + 1), coeff k f * coeff n (g ^ k * h) := by
  rw [coeff_mul]
  have hterm : ∀ x ∈ Finset.antidiagonal n, coeff x.1 (f.subst g) * coeff x.2 h =
      ∑ k ∈ Finset.range (n + 1), coeff k f * (coeff x.1 (g ^ k) * coeff x.2 h) := fun x hx ↦ by
    have hx1 : x.1 ≤ n := (Finset.mem_antidiagonal.mp hx) ▸ Nat.le_add_right _ _
    rw [coeff_subst_eq_sum_range f hg x.1, show (∑ k ∈ Finset.range (x.1 + 1),
        coeff k f • coeff x.1 (g ^ k)) = ∑ k ∈ Finset.range (n + 1), coeff k f * coeff x.1 (g ^ k)
      from Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hx1)) fun k _ hkn ↦ by
        simp [coeff_of_lt_order _ ((Nat.cast_lt.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self x.1)
          (Nat.not_lt.mp (Finset.mem_range.not.mp hkn)))).trans_le
          (le_order_pow_of_constantCoeff_eq_zero k hg))], Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, coeff_mul]

private lemma invOneSubPow_one_pow (R : Type*) [CommRing R] (k : ℕ) :
    ((invOneSubPow R 1 : R⟦X⟧) ^ k) = (invOneSubPow R k : R⟦X⟧) := by
  induction k with
  | zero => simp [invOneSubPow_zero]
  | succ k ih => rw [pow_succ, ih, invOneSubPow_add R k 1, Units.val_mul]

private lemma choose_factorial_div_eq (n r : ℕ) (hr : r ≤ n) :
    ((n.choose (n - r) : ℚ) / ((n - r).factorial : ℚ)) =
      ((n.choose r : ℚ) ^ 2 * (r.factorial : ℚ)) / (n.factorial : ℚ) := by
  have hchQ : (n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  rw [Nat.choose_symm hr, div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ← hchQ]; ring

/-- Exponential generating series `exp (X / (1 - X))` enumerating `ListPartition (Fin n)`. -/
theorem coeff_exp_X_div_one_sub_X (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    coeff n ((exp R).subst (X * (invOneSubPow R 1 : R⟦X⟧))) = algebraMap ℚ R
      ((Fintype.card (ListPartition (Finset.univ : Finset (Fin n))) : ℚ) / (n.factorial : ℚ)) := by
  have hg : constantCoeff (X * (invOneSubPow R 1 : R⟦X⟧)) = 0 := by simp
  rw [coeff_subst_eq_sum_range (exp R) hg n]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', show coeff 0 (exp R) • coeff (n + 1)
      ((X * (invOneSubPow R 1 : R⟦X⟧)) ^ 0) = 0 by simp, add_zero]
    have hterm : ∀ k ∈ Finset.range (n + 1), coeff (k + 1) (exp R) •
        coeff (n + 1) ((X * (invOneSubPow R 1 : R⟦X⟧)) ^ (k + 1)) =
        algebraMap ℚ R ((n.choose k : ℚ) / ((k + 1).factorial : ℚ)) := fun k hk ↦ by
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_pow, invOneSubPow_one_pow, coeff_X_pow_mul']
      simp only [Nat.succ_le_succ hk_le, ↓reduceIte,
        invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, Nat.succ_sub_succ, coeff_exp, smul_eq_mul]
      rw [show k + (n - k) = n by omega, ← map_natCast (algebraMap ℚ R), ← map_mul]; congr 1; ring
    rw [Finset.sum_congr rfl hterm, ← map_sum, card_listPartition_fin]
    conv_rhs => rw [Finset.sum_range_succ', show (n + 1).lahNumber 0 = 0 from rfl, add_zero,
      Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine congrArg (algebraMap ℚ R) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hlahQ : (((k + 1).factorial : ℚ) * ((n + 1).lahNumber (k + 1) : ℚ)) =
        (((n + 1).factorial : ℚ) * (n.choose k : ℚ)) := by
      exact_mod_cast Nat.factorial_succ_mul_lahNumber_succ n k
    rw [← div_eq_mul_inv, div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]; linarith

/-- Coefficient identity for `X^i * exp (X / (1 - X))` enumerating `ResidualListPartition`. -/
theorem coeff_X_pow_mul_exp_X_div_one_sub_X (R : Type*) [CommRing R] [Algebra ℚ R] (i n : ℕ) :
    coeff n (X ^ i * (exp R).subst (X * (invOneSubPow R 1 : R⟦X⟧))) =
      if n < i then 0 else algebraMap ℚ R
        ((Fintype.card (ResidualListPartition (Finset.univ : Finset (Fin n)) i) : ℚ) /
          (n.factorial : ℚ)) := by
  rw [coeff_X_pow_mul']; split_ifs with hin hni hni
  · omega
  · rw [coeff_exp_X_div_one_sub_X, ResidualListPartition.card_residualListPartition_fin]; congr 1
    have hmulQ : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    push_cast; rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ← hmulQ]; ring
  · rfl
  · omega

/-- Unbranched coefficient identity for `X^i * exp (X / (1 - X))`. -/
theorem coeff_X_pow_mul_exp_X_div_one_sub_X_eq (R : Type*) [CommRing R] [Algebra ℚ R] (i n : ℕ) :
    coeff n (X ^ i * (exp R).subst (X * (invOneSubPow R 1 : R⟦X⟧))) = algebraMap ℚ R
      ((Fintype.card (ResidualListPartition (Finset.univ : Finset (Fin n)) i) : ℚ) /
        (n.factorial : ℚ)) := by
  rw [coeff_X_pow_mul_exp_X_div_one_sub_X]; split_ifs with hlt
  · rw [ResidualListPartition.card_residualListPartition_fin, Nat.choose_eq_zero_of_lt hlt]; simp
  · rfl

/-- Exact coefficient identity for `(exp (X / (1 - X)) - 1) / (1 - X)` for all `n : ℕ`. -/
theorem coeff_exp_X_div_one_sub_X_sub_one_div_one_sub_X (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    coeff n (((exp R).subst (X * (invOneSubPow R 1 : R⟦X⟧)) - 1) * (invOneSubPow R 1 : R⟦X⟧)) =
      algebraMap ℚ R ((Fintype.card (StrictPartialPerm (Fin n)) : ℚ) / (n.factorial : ℚ)) := by
  have hg : constantCoeff (X * (invOneSubPow R 1 : R⟦X⟧)) = 0 := by simp
  rw [show (exp R).subst (X * (invOneSubPow R 1 : R⟦X⟧)) - 1 =
      (exp R - 1).subst (X * (invOneSubPow R 1 : R⟦X⟧)) by
    rw [subst_sub (HasSubst.of_constantCoeff_zero' hg), subst_one],
    coeff_subst_mul_eq (exp R - 1) hg (invOneSubPow R 1 : R⟦X⟧) n]
  cases n with
  | zero => simp [StrictPartialPerm.card_strictPartialPerm]
  | succ n =>
    rw [Finset.sum_range_succ', show coeff 0 (exp R - 1) * coeff (n + 1)
      ((X * (invOneSubPow R 1 : R⟦X⟧)) ^ 0 * (invOneSubPow R 1 : R⟦X⟧)) = 0 by simp, add_zero]
    have hterm : ∀ k ∈ Finset.range (n + 1), coeff (k + 1) (exp R - 1) * coeff (n + 1)
        ((X * (invOneSubPow R 1 : R⟦X⟧)) ^ (k + 1) * (invOneSubPow R 1 : R⟦X⟧)) =
        algebraMap ℚ R (((n + 1).choose (k + 1) : ℚ) / ((k + 1).factorial : ℚ)) := fun k hk ↦ by
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_pow, mul_assoc, invOneSubPow_one_pow, ← Units.val_mul, ← invOneSubPow_add,
        coeff_X_pow_mul']
      simp only [Nat.succ_le_succ hk_le, ↓reduceIte,
        invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, Nat.succ_sub_succ, map_sub, coeff_exp,
        coeff_one, show k + 1 ≠ 0 by omega, sub_zero]
      rw [show k + 1 + (n - k) = n + 1 by omega, ← map_natCast (algebraMap ℚ R), ← map_mul]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm, ← map_sum]; congr 1
    rw [StrictPartialPerm.card_strictPartialPerm, Fintype.card_fin, Nat.cast_sum, div_eq_mul_inv,
      Finset.sum_mul, ← Finset.sum_range_reflect (fun k ↦
        ((n + 1).choose (k + 1) : ℚ) / ((k + 1).factorial : ℚ)) (n + 1)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show n + 1 - 1 - r + 1 = n + 1 - r by omega,
      choose_factorial_div_eq (n + 1) r (Nat.le_succ_of_le hr_le), div_eq_mul_inv]
    simp_rw [Nat.cast_mul, Nat.cast_pow]

/-- For `n ≥ 1`, the `[X^n]` coefficient of `(exp (X / (1 - X)) - X) / (1 - X)` equals
`algebraMap ℚ R (Fintype.card (StrictPartialPerm (Fin n)) / (n.factorial : ℚ))`. -/
theorem coeff_exp_X_div_one_sub_X_sub_X_div_one_sub_X (R : Type*) [CommRing R] [Algebra ℚ R]
    {n : ℕ} (hn : 1 ≤ n) :
    coeff n (((exp R).subst (X * (invOneSubPow R 1 : R⟦X⟧)) - X) * (invOneSubPow R 1 : R⟦X⟧)) =
      algebraMap ℚ R ((Fintype.card (StrictPartialPerm (Fin n)) : ℚ) / (n.factorial : ℚ)) := by
  have hmul : (1 - X : R⟦X⟧) * (invOneSubPow R 1 : R⟦X⟧) = 1 := by
    simpa [invOneSubPow] using (invOneSubPow R 1 : R⟦X⟧ˣ).inv_val
  rw [show ((exp R).subst (X * (invOneSubPow R 1 : R⟦X⟧)) - X) * (invOneSubPow R 1 : R⟦X⟧) =
      ((exp R).subst (X * (invOneSubPow R 1 : R⟦X⟧)) - 1) * (invOneSubPow R 1 : R⟦X⟧) +
      (1 - X) * (invOneSubPow R 1 : R⟦X⟧) by ring, hmul, map_add, coeff_one,
    ite_eq_right (fun h ↦ absurd h (by omega)), add_zero]
  exact coeff_exp_X_div_one_sub_X_sub_one_div_one_sub_X R n

/-- Sum of residual list partition counts over `k < n` equals
`Fintype.card (StrictPartialPerm (Fin n))`. -/
theorem card_sum_residualListPartition_eq_card_strictPartialPerm (n : ℕ) :
    ∑ k ∈ Finset.range n, Fintype.card (ResidualListPartition (Finset.univ : Finset (Fin n)) k) =
      Fintype.card (StrictPartialPerm (Fin n)) := by
  have heq : coeff n (((exp ℚ).subst (X * (invOneSubPow ℚ 1 : ℚ⟦X⟧)) - 1) *
      (invOneSubPow ℚ 1 : ℚ⟦X⟧)) = ∑ k ∈ Finset.range n, (Fintype.card
      (ResidualListPartition (Finset.univ : Finset (Fin n)) k) : ℚ) / (n.factorial : ℚ) := by
    rw [coeff_mul]
    simp_rw [show ∀ m : ℕ, coeff m (invOneSubPow ℚ 1 : ℚ⟦X⟧) = 1 from fun m ↦ by
      rw [invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]; simp, mul_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i _ ↦ coeff i ((exp ℚ).subst (X * (invOneSubPow ℚ 1 : ℚ⟦X⟧)) - 1))]
    rw [Finset.sum_range_succ', show coeff 0 ((exp ℚ).subst (X * (invOneSubPow ℚ 1 : ℚ⟦X⟧)) - 1)
      = 0 by rw [map_sub, coeff_exp_X_div_one_sub_X]; simp, add_zero,
      ← Finset.sum_range_reflect (fun k ↦ (Fintype.card (ResidualListPartition
        (Finset.univ : Finset (Fin n)) k) : ℚ) / (n.factorial : ℚ)) n]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hsub : n - (n - 1 - j) = j + 1 := by omega
    rw [map_sub, show coeff (j + 1) (1 : ℚ⟦X⟧) = 0 by simp, sub_zero, coeff_exp_X_div_one_sub_X,
      ResidualListPartition.card_residualListPartition_fin, hsub]
    have hchQ : (n.choose (n - 1 - j) : ℚ) * ((n - 1 - j).factorial : ℚ) *
        ((j + 1).factorial : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast (show n.choose (n - 1 - j) * (n - 1 - j).factorial * (j + 1).factorial =
        n.factorial from hsub ▸ Nat.choose_mul_factorial_mul_factorial (by omega))
    simp only [Nat.cast_mul, Algebra.algebraMap_self, RingHom.id_apply]
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ← hchQ]; ring
  rw [coeff_exp_X_div_one_sub_X_sub_one_div_one_sub_X] at heq
  simp only [Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv, ← Finset.sum_mul] at heq
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 := congrArg (· * (n.factorial : ℚ)) heq.symm
  simp only [Finset.sum_mul, inv_mul_cancel_right₀ hfn] at h1; exact_mod_cast h1
end PowerSeriesEGF

/-! ### Triangle counts, recursions, OEIS A070779 row sums, and complex EGFs -/

/-- Small-`n` evaluations of `Fintype.card (StrictPartialPerm (Fin n))` for `0 ≤ n ≤ 6`
(`0, 1, 5, 28, 185, 1426, 12607`, OEIS A070779). -/
theorem card_strictPartialPerm_fin_small :
    Fintype.card (StrictPartialPerm (Fin 0)) = 0 ∧ Fintype.card (StrictPartialPerm (Fin 1)) = 1 ∧
      Fintype.card (StrictPartialPerm (Fin 2)) = 5 ∧
      Fintype.card (StrictPartialPerm (Fin 3)) = 28 ∧
      Fintype.card (StrictPartialPerm (Fin 4)) = 185 ∧
      Fintype.card (StrictPartialPerm (Fin 5)) = 1426 ∧
      Fintype.card (StrictPartialPerm (Fin 6)) = 12607 := by
  simp only [StrictPartialPerm.card_strictPartialPerm, Fintype.card_fin, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]; norm_num [Nat.choose_zero_right, Nat.choose_succ_succ,
    Nat.factorial]

/-- The count $|PIL_{\mathrm{res}}(n, n - i)|$ corresponding to $|S_i \backslash \mathcal{B}_n|$
in one-based indexing $1 \le i \le n$ (with distinguished list length $n - i$). -/
def residualPILCount (n i : ℕ) : ℕ :=
  Fintype.card (ResidualListPartition (Finset.univ : Finset (Fin n)) (n - i))

/-- Definitional unfolding of `residualPILCount`. -/
theorem residualPILCount_def (n i : ℕ) :
    residualPILCount n i =
      Fintype.card (ResidualListPartition (Finset.univ : Finset (Fin n)) (n - i)) := by rfl

/-- Closed formula `\label{eq:countformula}` for `residualPILCount n i`:
$|PIL_{\mathrm{res}}(n, n - i)| = \binom{n}{n - i} (n - i)! |PIL(i)|$ for $i \le n$. -/
theorem residualPILCount_eq_choose_mul_factorial {n i : ℕ} (hi : i ≤ n) :
    residualPILCount n i =
      n.choose (n - i) * (n - i).factorial *
        Fintype.card (ListPartition (Finset.univ : Finset (Fin i))) := by
  rw [residualPILCount_def, ResidualListPartition.card_residualListPartition_fin,
    Nat.sub_sub_self hi]

/-- Falling-factorial formula `\label{eq:reducecount}`:
$|PIL_{\mathrm{res}}(n, n - i)| = (n! / i!) \cdot |PIL(i)|$ for $i \le n$. -/
theorem residualPILCount_eq_factorial_div_mul {n i : ℕ} (hi : i ≤ n) :
    residualPILCount n i =
      (n.factorial / i.factorial) *
        Fintype.card (ListPartition (Finset.univ : Finset (Fin i))) := by
  rw [residualPILCount_eq_choose_mul_factorial hi]
  congr 1
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n i)
  rw [Nat.sub_sub_self hi] at hch
  exact Nat.eq_div_of_mul_eq_left (Nat.factorial_ne_zero i) hch

/-- Recursion `\label{eq:nextone}` on residual list partitions: for $i \le n$,
$|PIL_{\mathrm{res}}(n + 1, n + 1 - i)| = (n + 1) \cdot |PIL_{\mathrm{res}}(n, n - i)|$. -/
theorem residualPILCount_succ_eq_mul {n i : ℕ} (hi : i ≤ n) :
    residualPILCount (n + 1) i = (n + 1) * residualPILCount n i := by
  rw [residualPILCount_eq_factorial_div_mul (Nat.le_succ_of_le hi),
    residualPILCount_eq_factorial_div_mul hi, ← mul_assoc]
  congr 1
  rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial hi)]

/-- Explicit $6$-row triangle of Example `\label{ex:formulatable}`: rows $n = 1, \dots, 6$ with
entries `residualPILCount n i` for $1 \le i \le n$. -/
theorem residualPILCount_triangle_rows :
    residualPILCount 1 1 = 1 ∧
      (residualPILCount 2 1 = 2 ∧ residualPILCount 2 2 = 3) ∧
      (residualPILCount 3 1 = 6 ∧ residualPILCount 3 2 = 9 ∧ residualPILCount 3 3 = 13) ∧
      (residualPILCount 4 1 = 24 ∧ residualPILCount 4 2 = 36 ∧
        residualPILCount 4 3 = 52 ∧ residualPILCount 4 4 = 73) ∧
      (residualPILCount 5 1 = 120 ∧ residualPILCount 5 2 = 180 ∧
        residualPILCount 5 3 = 260 ∧ residualPILCount 5 4 = 365 ∧ residualPILCount 5 5 = 501) ∧
      (residualPILCount 6 1 = 720 ∧ residualPILCount 6 2 = 1080 ∧
        residualPILCount 6 3 = 1560 ∧ residualPILCount 6 4 = 2190 ∧
        residualPILCount 6 5 = 3006 ∧ residualPILCount 6 6 = 4051) := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := card_listPartition_fin_small
  have hc : ∀ {n i : ℕ}, i ≤ n →
      residualPILCount n i = n.choose (n - i) * (n - i).factorial *
        Fintype.card (ListPartition (Finset.univ : Finset (Fin i))) :=
    fun h ↦ residualPILCount_eq_choose_mul_factorial h
  refine ⟨by rw [hc (by omega), h1]; decide,
    ⟨by rw [hc (by omega), h1]; decide, by rw [hc (by omega), h2]; decide⟩,
    ⟨by rw [hc (by omega), h1]; decide, by rw [hc (by omega), h2]; decide,
      by rw [hc (by omega), h3]; decide⟩,
    ⟨by rw [hc (by omega), h1]; decide, by rw [hc (by omega), h2]; decide,
      by rw [hc (by omega), h3]; decide, by rw [hc (by omega), h4]; decide⟩,
    ⟨by rw [hc (by omega), h1]; decide, by rw [hc (by omega), h2]; decide,
      by rw [hc (by omega), h3]; decide, by rw [hc (by omega), h4]; decide,
      by rw [hc (by omega), h5]; decide⟩,
    ⟨by rw [hc (by omega), h1]; decide, by rw [hc (by omega), h2]; decide,
      by rw [hc (by omega), h3]; decide, by rw [hc (by omega), h4]; decide,
      by rw [hc (by omega), h5]; decide, by rw [hc (by omega), h6]; decide⟩⟩

/-- For every $n \in \mathbb{N}$, the row sum $\sum_{i=1}^{n} |PIL_{\mathrm{res}}(n, n - i)|$
equals the number of strict partial permutations $|\mathcal{I}_n|$. -/
theorem residualPILCount_row_sums (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, residualPILCount n i = Fintype.card (StrictPartialPerm (Fin n)) := by
  rw [← card_sum_residualListPartition_eq_card_strictPartialPerm n]
  refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rcases Finset.mem_Icc.1 hi with ⟨h1, _⟩; exact Finset.mem_range.2 (by omega)
  · intro a ha b hb hab
    rcases Finset.mem_Icc.1 ha with ⟨_, ha2⟩; rcases Finset.mem_Icc.1 hb with ⟨_, hb2⟩; omega
  · intro k hk; have hkn : k < n := Finset.mem_range.1 hk
    exact ⟨n - k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩

/-- First six values of Example `\label{ex:firstsix}` (OEIS A070779):
$1, 5, 28, 185, 1426, 12607$. -/
theorem residualPILCount_row_sums_small :
    (∑ i ∈ Finset.Icc 1 1, residualPILCount 1 i) = 1 ∧
      (∑ i ∈ Finset.Icc 1 2, residualPILCount 2 i) = 5 ∧
      (∑ i ∈ Finset.Icc 1 3, residualPILCount 3 i) = 28 ∧
      (∑ i ∈ Finset.Icc 1 4, residualPILCount 4 i) = 185 ∧
      (∑ i ∈ Finset.Icc 1 5, residualPILCount 5 i) = 1426 ∧
      (∑ i ∈ Finset.Icc 1 6, residualPILCount 6 i) = 12607 := by
  simp only [residualPILCount_row_sums]
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := card_strictPartialPerm_fin_small
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Complex specialization of `\label{p:egfforSi}` at the combinatorial level: for any fixed
$i \in \mathbb{N}$ and every $n \in \mathbb{N}$, the $[X^n]$ coefficient of
$X^i \exp(X / (1 - X))$ in $\mathbb{C}\llbracket X \rrbracket$ equals
$|PIL_{\mathrm{res}}(n, i)| / n!$. -/
theorem coeff_X_pow_mul_exp_X_div_one_sub_X_complex (i n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.X ^ i *
          (PowerSeries.exp ℂ).subst
            (PowerSeries.X * (PowerSeries.invOneSubPow ℂ 1 : PowerSeries ℂ))) =
      (Fintype.card (ResidualListPartition (Finset.univ : Finset (Fin n)) i) : ℂ) /
        (n.factorial : ℂ) := by
  rw [coeff_X_pow_mul_exp_X_div_one_sub_X_eq ℂ i n]; simp

/-- Complex specialization of `\label{thm:bigegf}` at the combinatorial level: for every $n \ge 1$,
the $[X^n]$ coefficient of $(\exp(X / (1 - X)) - X) / (1 - X)$ in
$\mathbb{C}\llbracket X \rrbracket$ equals $|\mathcal{I}_n| / n!$. -/
theorem coeff_bigegf_complex {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n
        (((PowerSeries.exp ℂ).subst
            (PowerSeries.X * (PowerSeries.invOneSubPow ℂ 1 : PowerSeries ℂ)) -
          PowerSeries.X) * (PowerSeries.invOneSubPow ℂ 1 : PowerSeries ℂ)) =
      (Fintype.card (StrictPartialPerm (Fin n)) : ℂ) / (n.factorial : ℂ) := by
  rw [coeff_exp_X_div_one_sub_X_sub_X_div_one_sub_X ℂ hn]; simp

end Papers.arxiv_2502_10912
