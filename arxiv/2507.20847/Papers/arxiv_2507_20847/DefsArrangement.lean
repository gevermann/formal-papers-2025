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

public import PaperLib.Geometry.HyperplaneArrangement.SubspaceFiniteField
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2507_20847.DefsHypergraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Integer Subspace Arrangements, Clans, and Marked Series for `arXiv:2507.20847v2`

Foundational definitions and `@[simp]`/`_def` APIs for Section 6 of `arXiv:2507.20847v2`:

1. **Supports and hypergraphical integer defining matrices**:
   `subspaceSupp` and `hypergraphArrMat`.
2. **Marked multi-colorings of integer subspace arrangements**:
   `IsMarkedArrColoring` (with `supp(H_s) ⊆ supp(m)` and `j ∈ supp(m)`),
   `IsMarkedArrColoringLiteral` (for the `supp(m) ⊂neq [n]` counterexample),
   `markedArrColoringCount`, and `markedArrColoringCountLiteral`.
3. **Clan subspace arrangements `𝒜(λ, m)` and marked chromatic polynomials/series**:
   `clanDim`, `ClanArrIdx`, `clanArrMatrices`, `markedArrChromaticPoly`,
   `markedArrGenSeries`, `markedArrIndepSeriesAt`, `markedArrGenSeriesRat`, and
   `markedArrIndepSeriesRat`.

## Source correspondence

- `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`):
  Section 6 (lines 1375–1468 and 1621–1654).

## Formalization notes

- Definition (`main-myversionupdatedoct26.tex:1441–1442`): literal `IsMarkedArrColoringLiteral`
  quantifies over `1 ≤ j ≤ n` and all `1 ≤ s ≤ p`, while `IsMarkedArrColoring` carries the
  repaired `supp(H_s) ⊆ supp(m)` and `j ∈ supp(m)` restriction matching lines 1548–1551 and
  1661–1663.
-/

public section

namespace Papers.arxiv_2507_20847

open scoped Finset Polynomial
open HyperplaneArrangement MvPowerSeries

section SubspaceArrangements

/-- Intrinsic coordinate support `{i : Fin n | Pi.single i 1 ∉ W}` of a subspace `W ⊆ ℝ^n`. -/
noncomputable def subspaceSupp {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ Pi.single i (1 : ℝ) ∉ W

lemma subspaceSupp_def {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    [DecidablePred fun i : Fin n ↦ Pi.single i (1 : ℝ) ∉ W] :
    subspaceSupp W = Finset.univ.filter fun i ↦ Pi.single i (1 : ℝ) ∉ W := by
  classical ext i; simp [subspaceSupp]

@[simp, grind =] theorem mem_subspaceSupp_iff {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {i : Fin n} : i ∈ subspaceSupp W ↔ Pi.single i (1 : ℝ) ∉ W := by
  classical simp [subspaceSupp]

theorem mem_subspaceSupp_intMatrixSubspace_iff {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℤ)
    (j : Fin n) :
    j ∈ subspaceSupp (intMatrixSubspace ℝ M) ↔ ∃ k : Fin r, M k j ≠ 0 := by
  rw [mem_subspaceSupp_iff, mem_intMatrixSubspace_iff_forall]
  push Not
  refine exists_congr fun k ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    simp [Pi.single_eq_of_ne hlj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Integer defining matrix for `{x_{i_1} = ... = x_{i_r}}` associated to `e : Finset (Fin n)`. -/
@[expose] noncomputable def hypergraphArrMat {n : ℕ} (e : Finset (Fin n)) :
    Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ :=
  ⟨e.card - 1, Matrix.of fun k j ↦
    if h2 : 2 ≤ e.card then
      let v₀ := (e.orderIsoOfFin rfl ⟨0, by omega⟩ : Fin n)
      let v₁ := (e.orderIsoOfFin rfl ⟨k.1 + 1, by omega⟩ : Fin n)
      (if j = v₀ then 1 else 0) - (if j = v₁ then 1 else 0)
    else 0⟩

lemma hypergraphArrMat_ne_zero {n : ℕ} {e : Finset (Fin n)} (he : 2 ≤ e.card) :
    (hypergraphArrMat e).2 ≠ 0 := by
  intro h0
  dsimp only [hypergraphArrMat] at h0
  have hk : 0 < e.card - 1 := by omega
  let k0 : Fin (e.card - 1) := ⟨0, hk⟩
  let v₀ := (e.orderIsoOfFin rfl ⟨0, by omega⟩ : Fin n)
  let v₁ := (e.orderIsoOfFin rfl ⟨0 + 1, by omega⟩ : Fin n)
  have hvne : v₀ ≠ v₁ := by
    intro hveq
    have hsub := Subtype.ext hveq
    have hinj := (e.orderIsoOfFin rfl).injective hsub
    have := congrArg Fin.val hinj
    simp at this
  have hval := congrFun (congrFun h0 k0) v₀
  change (if h2 : 2 ≤ e.card then
    (if v₀ = v₀ then (1 : ℤ) else 0) - (if v₀ = v₁ then 1 else 0) else 0) = 0 at hval
  simp [he, hvne] at hval

theorem mem_intMatrixSubspace_hypergraphArrMat_iff {K : Type*} [CommRing K] {n : ℕ}
    {e : Finset (Fin n)} (he : 2 ≤ e.card) {v : Fin n → K} :
    v ∈ intMatrixSubspace K (hypergraphArrMat e).2 ↔ ∀ a ∈ e, ∀ b ∈ e, v a = v b := by
  dsimp only [hypergraphArrMat]
  rw [mem_intMatrixSubspace_iff_forall]
  have hrow : ∀ k : Fin (e.card - 1),
      ∑ j : Fin n, (((Matrix.of (fun (k : Fin (e.card - 1)) (j : Fin n) ↦
        if h2 : 2 ≤ e.card then
          let v₀ := (e.orderIsoOfFin rfl ⟨0, by omega⟩ : Fin n)
          let v₁ := (e.orderIsoOfFin rfl ⟨k.1 + 1, by omega⟩ : Fin n)
          (if j = v₀ then (1 : ℤ) else 0) - (if j = v₁ then 1 else 0)
        else 0) k j : ℤ) : K) * v j) =
        v (e.orderIsoOfFin rfl ⟨0, by omega⟩ : Fin n) -
          v (e.orderIsoOfFin rfl ⟨k.1 + 1, by omega⟩ : Fin n) := fun k ↦ by
    let v₀ := (e.orderIsoOfFin rfl ⟨0, by omega⟩ : Fin n)
    let v₁ := (e.orderIsoOfFin rfl ⟨k.1 + 1, by omega⟩ : Fin n)
    have hvne : v₀ ≠ v₁ := by
      intro hveq
      have hinj := (e.orderIsoOfFin rfl).injective (Subtype.ext hveq)
      have := congrArg Fin.val hinj
      simp at this
    have hterm : ∀ j : Fin n, (((Matrix.of (fun (k : Fin (e.card - 1)) (j : Fin n) ↦
        if h2 : 2 ≤ e.card then
          let v₀' := (e.orderIsoOfFin rfl ⟨0, by omega⟩ : Fin n)
          let v₁' := (e.orderIsoOfFin rfl ⟨k.1 + 1, by omega⟩ : Fin n)
          (if j = v₀' then (1 : ℤ) else 0) - (if j = v₁' then 1 else 0)
        else 0) k j : ℤ) : K) * v j) =
        (if j = v₀ then v j else 0) - (if j = v₁ then v j else 0) := fun j ↦ by
      rw [Matrix.of_apply, dite_eq_left_iff.mpr (fun h ↦ (h he).elim)]
      dsimp only
      change (((if j = v₀ then (1 : ℤ) else 0) - if j = v₁ then (1 : ℤ) else 0 : ℤ) : K) *
          v j =
        (if j = v₀ then v j else 0) - if j = v₁ then v j else 0
      by_cases h0 : j = v₀ <;> by_cases h1 : j = v₁
      · exact (hvne (h0.symm.trans h1)).elim
      · simp [h0, hvne]
      · simp [h1, hvne.symm]
      · simp [h0, h1]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [v₀, v₁]
  simp_rw [hrow, sub_eq_zero]
  constructor
  · intro hv a ha b hb
    have ha' : ∃ i : Fin e.card, (e.orderIsoOfFin rfl i : Fin n) = a :=
      ⟨(e.orderIsoOfFin rfl).symm ⟨a, ha⟩, by simp⟩
    have hb' : ∃ j : Fin e.card, (e.orderIsoOfFin rfl j : Fin n) = b :=
      ⟨(e.orderIsoOfFin rfl).symm ⟨b, hb⟩, by simp⟩
    obtain ⟨i, rfl⟩ := ha'
    obtain ⟨j, rfl⟩ := hb'
    have eq0 : ∀ r : Fin e.card,
        v (e.orderIsoOfFin rfl r : Fin n) = v (e.orderIsoOfFin rfl ⟨0, by omega⟩ : Fin n) := by
      intro r
      rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
      · have : r = ⟨0, by omega⟩ := Fin.ext hr0
        rw [this]
      · have hfin : r = ⟨r.1 - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
        exact (hv ⟨r.1 - 1, by omega⟩).symm
    exact (eq0 i).trans (eq0 j).symm
  · intro h k
    exact h _ ((e.orderIsoOfFin rfl ⟨0, by omega⟩).2) _
      ((e.orderIsoOfFin rfl ⟨k.1 + 1, by omega⟩).2)

/-- Repaired `S`-marked coloring of an integer-defined arrangement `M`:
(a) `C i` is `Nodup` for `i ∉ S`;
(b) `(C i).card = m i`;
(c) for every `s` with `supp(H_s) ⊆ supp(m)`, no vector `x` with `x j ∈ C j` (`j ∈ supp m`) lies
in `H_s(F)`. -/
def IsMarkedArrColoring (F : Type*) [CommRing F] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ)
    (C : Fin n → Multiset F) : Prop :=
  (∀ i ∉ S, (C i).Nodup) ∧ (∀ i, (C i).card = m i) ∧
    ∀ s : Fin p, subspaceSupp (intMatrixSubspace ℝ (M s).2) ⊆ supp m →
      ¬ ∃ x : Fin n → F, (∀ j ∈ supp m, x j ∈ C j) ∧ x ∈ intMatrixSubspace F (M s).2

lemma isMarkedArrColoring_def (F : Type*) [CommRing F] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ)
    (C : Fin n → Multiset F) :
    IsMarkedArrColoring F M S m C ↔
      (∀ i ∉ S, (C i).Nodup) ∧ (∀ i, (C i).card = m i) ∧
        ∀ s : Fin p, subspaceSupp (intMatrixSubspace ℝ (M s).2) ⊆ supp m →
          ¬ ∃ x : Fin n → F, (∀ j ∈ supp m, x j ∈ C j) ∧
            x ∈ intMatrixSubspace F (M s).2 := by rfl

@[simp, grind =] theorem isMarkedArrColoring_iff {F : Type*} [CommRing F] {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)} {m : Fin n → ℕ}
    {C : Fin n → Multiset F} :
    IsMarkedArrColoring F M S m C ↔
      (∀ i ∉ S, (C i).Nodup) ∧ (∀ i, (C i).card = m i) ∧
        ∀ s : Fin p, subspaceSupp (intMatrixSubspace ℝ (M s).2) ⊆ supp m →
          ¬ ∃ x : Fin n → F, (∀ j ∈ supp m, x j ∈ C j) ∧
            x ∈ intMatrixSubspace F (M s).2 := by rfl

/-- Literal source Definition (Section 6, `main-myversionupdatedoct26.tex:1441–1442`) imposing
`x j ∈ C j` for all `1 ≤ j ≤ n` and all `1 ≤ s ≤ p`, included solely to witness the
`supp(m) ⊂neq [n]` counterexample. -/
def IsMarkedArrColoringLiteral (F : Type*) [CommRing F] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ)
    (C : Fin n → Multiset F) : Prop :=
  (∀ i ∉ S, (C i).Nodup) ∧ (∀ i, (C i).card = m i) ∧
    ∀ s : Fin p, ¬ ∃ x : Fin n → F, (∀ j : Fin n, x j ∈ C j) ∧ x ∈ intMatrixSubspace F (M s).2

lemma isMarkedArrColoringLiteral_def (F : Type*) [CommRing F] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ)
    (C : Fin n → Multiset F) :
    IsMarkedArrColoringLiteral F M S m C ↔
      (∀ i ∉ S, (C i).Nodup) ∧ (∀ i, (C i).card = m i) ∧
        ∀ s : Fin p, ¬ ∃ x : Fin n → F, (∀ j : Fin n, x j ∈ C j) ∧
          x ∈ intMatrixSubspace F (M s).2 := by rfl

theorem finite_isMarkedArrColoring (F : Type*) [CommRing F] [Finite F] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ) :
    Finite {C : Fin n → Multiset F // IsMarkedArrColoring F M S m C} := by
  classical
  refine Finite.of_injective
    (fun C : {C : Fin n → Multiset F // IsMarkedArrColoring F M S m C} ↦
      fun i : Fin n ↦ fun c : F ↦
        (⟨(C.1 i).count c, Nat.lt_succ_of_le
          (by rw [← C.2.2.1 i]; exact Multiset.count_le_card c (C.1 i))⟩ : Fin (m i + 1))) ?_
  intro C₁ C₂ h
  ext i c
  exact congrArg Fin.val (congrFun (congrFun h i) c)

theorem finite_isMarkedArrColoringLiteral (F : Type*) [CommRing F] [Finite F] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ) :
    Finite {C : Fin n → Multiset F // IsMarkedArrColoringLiteral F M S m C} := by
  classical
  refine Finite.of_injective
    (fun C : {C : Fin n → Multiset F // IsMarkedArrColoringLiteral F M S m C} ↦
      fun i : Fin n ↦ fun c : F ↦
        (⟨(C.1 i).count c, Nat.lt_succ_of_le
          (by rw [← C.2.2.1 i]; exact Multiset.count_le_card c (C.1 i))⟩ : Fin (m i + 1))) ?_
  intro C₁ C₂ h
  ext i c
  exact congrArg Fin.val (congrFun (congrFun h i) c)

/-- Number of `S`-marked `F`-colorings of `M` associated to `m`. -/
noncomputable def markedArrColoringCount (F : Type*) [CommRing F] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ) : ℕ :=
  Nat.card {C : Fin n → Multiset F // IsMarkedArrColoring F M S m C}

lemma markedArrColoringCount_def (F : Type*) [CommRing F] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ) :
    markedArrColoringCount F M S m =
      Nat.card {C : Fin n → Multiset F // IsMarkedArrColoring F M S m C} := by rfl

/-- Number of literal `S`-marked `F`-colorings under the un-repaired source condition. -/
noncomputable def markedArrColoringCountLiteral (F : Type*) [CommRing F] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ) : ℕ :=
  Nat.card {C : Fin n → Multiset F // IsMarkedArrColoringLiteral F M S m C}

lemma markedArrColoringCountLiteral_def (F : Type*) [CommRing F] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ) :
    markedArrColoringCountLiteral F M S m =
      Nat.card {C : Fin n → Multiset F // IsMarkedArrColoringLiteral F M S m C} := by rfl

/-- Ambient dimension `|lam| = ∑ i, ℓ(lam i)` of the clan arrangement `𝒜(lam, m)`. -/
abbrev clanDim {n : ℕ} {m : Fin n → ℕ} (lam : ∀ i : Fin n, Nat.Partition (m i)) : ℕ :=
  ∑ i : Fin n, (lam i).parts.card

lemma clanDim_def {n : ℕ} {m : Fin n → ℕ} (lam : ∀ i : Fin n, Nat.Partition (m i)) :
    clanDim lam = ∑ i : Fin n, (lam i).parts.card := by rfl

/-- Index type for subspaces in the clan arrangement `𝒜(lam, m)`:
either diagonal hyperplanes `x_{i, r} = x_{i, s}` (`r < s`) or transversal subspace lifts
`H_{s, k}`. -/
abbrev ClanArrIdx {p n : ℕ} (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ)
    (m : Fin n → ℕ) (lam : ∀ i : Fin n, Nat.Partition (m i)) : Type :=
  (Σ i : Fin n, {q : Fin (lam i).parts.card × Fin (lam i).parts.card // q.1 < q.2}) ⊕
    Σ _ : {s : Fin p // subspaceSupp (intMatrixSubspace ℝ (M s).2) ⊆ supp m},
      (i : Fin n) → i ∈ supp m → Fin (lam i).parts.card

/-- Integer defining matrices of the clan arrangement `𝒜(lam, m)` in `Fin (clanDim lam) → K`. -/
@[expose] noncomputable def clanArrMatrices {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ)
    (m : Fin n → ℕ) (lam : ∀ i : Fin n, Nat.Partition (m i)) :
    ClanArrIdx M m lam → Σ r : ℕ, Matrix (Fin r) (Fin (clanDim lam)) ℤ
  | Sum.inl ⟨i, ⟨⟨r, s⟩, _⟩⟩ =>
    let jr : Fin (clanDim lam) := finSigmaFinEquiv ⟨i, r⟩
    let js : Fin (clanDim lam) := finSigmaFinEquiv ⟨i, s⟩
    ⟨1, Matrix.of fun _ j ↦ (if j = jr then 1 else 0) - (if j = js then 1 else 0)⟩
  | Sum.inr ⟨⟨s, _⟩, k⟩ =>
    ⟨(M s).1, Matrix.of fun row j ↦
      let ⟨i, c⟩ := finSigmaFinEquiv.symm j
      if hi : i ∈ supp m then
        if c = k i hi then (M s).2 row i else 0
      else 0⟩

theorem clanArrMatrices_ne_zero {p n : ℕ} {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ}
    (hne : ∀ s : Fin p, (M s).2 ≠ 0) (m : Fin n → ℕ)
    (lam : ∀ i : Fin n, Nat.Partition (m i)) (idx : ClanArrIdx M m lam) :
    (clanArrMatrices M m lam idx).2 ≠ 0 := by
  intro h0
  rcases idx with ⟨i, ⟨⟨r, s⟩, hrs⟩⟩ | ⟨⟨s, hs⟩, k⟩
  · dsimp only [clanArrMatrices] at h0
    have hne_idx : (finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card) ⟨i, r⟩ :
        Fin (clanDim lam)) ≠ finSigmaFinEquiv ⟨i, s⟩ := by
      intro heq
      have hsub := finSigmaFinEquiv.injective heq
      exact hrs.ne (eq_of_heq (Sigma.mk.inj hsub).2)
    have hv := congrFun (congrFun h0 0)
      (finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card) ⟨i, r⟩)
    change (if finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card) ⟨i, r⟩ =
          finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card) ⟨i, r⟩ then (1 : ℤ) else 0) -
        (if finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card) ⟨i, r⟩ =
          finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card) ⟨i, s⟩ then 1 else 0) = 0 at hv
    simp [hne_idx] at hv
  · dsimp only [clanArrMatrices] at h0
    have hnz : ∃ row j, (M s).2 row j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne s (Matrix.ext fun r c ↦ hall r c)
    obtain ⟨row, j, hj⟩ := hnz
    have hj_supp : j ∈ supp m :=
      hs ((mem_subspaceSupp_intMatrixSubspace_iff (M s).2 j).mpr ⟨row, hj⟩)
    have hj_val := congrFun (congrFun h0 row)
      (finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card) ⟨j, k j hj_supp⟩)
    have hmat : (Matrix.of (fun (row : Fin (M s).1) (j : Fin (clanDim lam)) ↦
        let ⟨i, c⟩ := finSigmaFinEquiv.symm j
        if hi : i ∈ supp m then if c = k i hi then (M s).2 row i else 0 else 0) row
          (finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card) ⟨j, k j hj_supp⟩)) =
        (M s).2 row j := by
      rw [Matrix.of_apply]
      dsimp only
      rw [Equiv.symm_apply_apply (finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card))
        ⟨j, k j hj_supp⟩]
      simp [hj_supp]
    exact hj (hmat.symm.trans hj_val)

theorem mem_intMatrixSubspace_clanArrMatrices_inl_iff (K : Type*) [CommRing K] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (m : Fin n → ℕ)
    (lam : ∀ i : Fin n, Nat.Partition (m i))
    (i : Fin n) {r s : Fin (lam i).parts.card} (hrs : r < s) (v : Fin (clanDim lam) → K) :
    v ∈ intMatrixSubspace K (clanArrMatrices M m lam (Sum.inl ⟨i, ⟨⟨r, s⟩, hrs⟩⟩)).2 ↔
      v (finSigmaFinEquiv ⟨i, r⟩) = v (finSigmaFinEquiv ⟨i, s⟩) := by
  dsimp only [clanArrMatrices]
  rw [mem_intMatrixSubspace_iff_forall, Fin.forall_fin_one]
  let jr : Fin (clanDim lam) := finSigmaFinEquiv ⟨i, r⟩
  let js : Fin (clanDim lam) := finSigmaFinEquiv ⟨i, s⟩
  have hne : jr ≠ js := fun heq ↦ by
    have hsub := finSigmaFinEquiv.injective heq
    exact hrs.ne (eq_of_heq (Sigma.mk.inj hsub).2)
  have hsum : ∑ j : Fin (clanDim lam),
      ((Matrix.of (fun (_ : Fin 1) (j : Fin (clanDim lam)) ↦
        (if j = jr then (1 : ℤ) else 0) - (if j = js then 1 else 0)) 0 j : ℤ) : K) * v j =
      v jr - v js := by
    have hterm : ∀ j : Fin (clanDim lam),
        ((Matrix.of (fun (_ : Fin 1) (j : Fin (clanDim lam)) ↦
          (if j = jr then (1 : ℤ) else 0) - (if j = js then 1 else 0)) 0 j : ℤ) : K) * v j =
          (if j = jr then v j else 0) - (if j = js then v j else 0) := fun j ↦ by
      rw [Matrix.of_apply]
      by_cases h1 : j = jr <;> by_cases h2 : j = js
      · exact (hne (h1.symm.trans h2)).elim
      · simp [h1, hne]
      · simp [h2, hne.symm]
      · simp [h1, h2]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  rw [hsum, sub_eq_zero]

theorem mem_intMatrixSubspace_clanArrMatrices_inr_iff (K : Type*) [CommRing K] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (m : Fin n → ℕ)
    (lam : ∀ i : Fin n, Nat.Partition (m i))
    {s : Fin p} (hs : subspaceSupp (intMatrixSubspace ℝ (M s).2) ⊆ supp m)
    (k : (i : Fin n) → i ∈ supp m → Fin (lam i).parts.card) (v : Fin (clanDim lam) → K) :
    v ∈ intMatrixSubspace K (clanArrMatrices M m lam (Sum.inr ⟨⟨s, hs⟩, k⟩)).2 ↔
      (fun i : Fin n ↦ if hi : i ∈ supp m then v (finSigmaFinEquiv ⟨i, k i hi⟩) else 0) ∈
        intMatrixSubspace K (M s).2 := by
  dsimp only [clanArrMatrices]
  rw [mem_intMatrixSubspace_iff_forall, mem_intMatrixSubspace_iff_forall]
  refine forall_congr' fun row ↦ ?_
  have hlhs : ∑ j : Fin (clanDim lam),
      (((Matrix.of (fun (row : Fin (M s).1) (j : Fin (clanDim lam)) ↦
        let ⟨i, c⟩ := finSigmaFinEquiv.symm j
        if hi : i ∈ supp m then if c = k i hi then (M s).2 row i else 0 else 0) row j : ℤ) : K) *
        v j) =
      ∑ q : Σ i : Fin n, Fin (lam i).parts.card,
        (if hi : q.1 ∈ supp m then if q.2 = k q.1 hi then ((M s).2 row q.1 : K) *
          v (finSigmaFinEquiv q) else 0 else 0) := by
    refine Fintype.sum_equiv (finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card)).symm _ _
      fun j ↦ ?_
    change (((let ⟨i, c⟩ := finSigmaFinEquiv.symm j
      if hi : i ∈ supp m then if c = k i hi then (M s).2 row i else 0 else 0 : ℤ) : K) *
        v j) = _
    rcases hp : finSigmaFinEquiv.symm j with ⟨i, c⟩
    have hjeq : finSigmaFinEquiv ⟨i, c⟩ = j := by
      have := congrArg (finSigmaFinEquiv (n := fun i ↦ (lam i).parts.card)) hp
      simpa using this.symm
    dsimp only
    rw [hjeq]
    split_ifs <;> simp
  have heq : (∑ q : Σ i : Fin n, Fin (lam i).parts.card,
        (if hi : q.1 ∈ supp m then if q.2 = k q.1 hi then ((M s).2 row q.1 : K) *
          v (finSigmaFinEquiv q) else 0 else 0)) =
      ∑ i : Fin n, ((M s).2 row i : K) *
        if hi : i ∈ supp m then v (finSigmaFinEquiv ⟨i, k i hi⟩) else 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ supp m
    · rw [Finset.sum_eq_single (k i hi)]
      · simp [hi]
      · intro c _ hck; simp [hi, hck]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hM0 : (M s).2 row i = 0 := by
        by_contra hnz
        exact hi (hs ((mem_subspaceSupp_intMatrixSubspace_iff (M s).2 i).mpr ⟨row, hnz⟩))
      simp [hi, hM0]
  rw [hlhs, heq]

/-- Marked chromatic polynomial `{}_{m}Π^{mark}_𝒜(q) ∈ ℚ[X]` defined by Theorem 7
(`\label{mainthmarrangement}`, `main-myversionupdatedoct26.tex:1646–1654`)
`∑ lam ∈ S(m), χ_{𝒜(lam, m)}(q) / (∏_i ∏_k d^{lam_i}_k!)`. -/
noncomputable def markedArrChromaticPoly {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ) :
    Polynomial ℚ :=
  ∑ lam ∈ markedPartitionSet S m,
    ((partMultDenom lam : ℚ)⁻¹) •
      (charPolySubspace (intSubspaceArr ℝ Finset.univ (clanArrMatrices M m lam))).map
        (Int.castRingHom ℚ)

lemma markedArrChromaticPoly_def {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ) :
    markedArrChromaticPoly M S m =
      ∑ lam ∈ markedPartitionSet S m,
        ((partMultDenom lam : ℚ)⁻¹) •
          (charPolySubspace (intSubspaceArr ℝ Finset.univ (clanArrMatrices M m lam))).map
            (Int.castRingHom ℚ) := by rfl

/-- Generating series `∑_{m ≥ 0} {}_{m}Π^{mark}_𝒜(t) x^m` at parameter `t : ℚ`. -/
noncomputable def markedArrGenSeries {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (t : ℚ) :
    MvPowerSeries (Fin n) ℚ :=
  fun d ↦ (markedArrChromaticPoly M S fun i ↦ d i).eval t

lemma markedArrGenSeries_def {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (t : ℚ) :
    markedArrGenSeries M S t =
      fun d ↦ (markedArrChromaticPoly M S fun i ↦ d i).eval t := by rfl

@[simp] theorem coeff_markedArrGenSeries {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (t : ℚ)
    (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (markedArrGenSeries M S t) =
      (markedArrChromaticPoly M S fun i ↦ d i).eval t := by
  rfl

/-- Parameterized marked independence series `I^{mark}_t(𝒜, x) = (∑ {}_{m}Π^{mark}_𝒜(t) x^m)^{1/t}`
(`arXiv:2507.20847v2`, Section 6, lines 1460–1467) for nonzero `t : ℚ`. -/
noncomputable def markedArrIndepSeriesAt {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (t : ℚ) :
    MvPowerSeries (Fin n) ℚ :=
  MvPowerSeries.formalBinom (t⁻¹) (markedArrGenSeries M S t - 1)

lemma markedArrIndepSeriesAt_def {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (t : ℚ) :
    markedArrIndepSeriesAt M S t =
      MvPowerSeries.formalBinom (t⁻¹) (markedArrGenSeries M S t - 1) := by rfl

/-- Generating series `∑_{m ≥ 0} {}_{m}Π^{mark}_𝒜(q) x^m` over `RatFunc ℚ` (indeterminate `q`). -/
noncomputable def markedArrGenSeriesRat {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) :
    MvPowerSeries (Fin n) (RatFunc ℚ) :=
  fun d ↦ RatFunc.coePolynomial (markedArrChromaticPoly M S fun i ↦ d i)

@[simp] theorem coeff_markedArrGenSeriesRat {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (markedArrGenSeriesRat M S) =
      RatFunc.coePolynomial (markedArrChromaticPoly M S fun i ↦ d i) := by
  rfl

/-- Marked independence series `I^{mark}(𝒜, x)` over `RatFunc ℚ` (`(∑ Π_𝒜(q) x^m)^{1/q}`). -/
noncomputable def markedArrIndepSeriesRat {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) :
    MvPowerSeries (Fin n) (RatFunc ℚ) :=
  MvPowerSeries.formalBinom ((RatFunc.X : RatFunc ℚ)⁻¹) (markedArrGenSeriesRat M S - 1)

lemma markedArrIndepSeriesRat_def {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) :
    markedArrIndepSeriesRat M S =
      MvPowerSeries.formalBinom ((RatFunc.X : RatFunc ℚ)⁻¹) (markedArrGenSeriesRat M S - 1) := by
  rfl

end SubspaceArrangements

end Papers.arxiv_2507_20847
