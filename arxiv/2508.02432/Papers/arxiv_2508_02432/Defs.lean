module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import PaperLib.Combinatorics.SignedPermutation.TypeD
public import TauCeti.GroupTheory.Perm.Partition

import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Signed Permutation Statistics and Cyclic Permutations in Types B and D

This module formalizes the foundational definitions and finite-set combinatorics from Section 1 and
Section 2 (`\label{sec:background1}`, `\label{sec:background2}`) of Kevin Liu, *Descent sets of
cyclic permutations in types B and D* (`arXiv:2508.02432`), built on the canonical upstream carriers
`SignedPerm n`, `SignedPerm.typeDSubgroup n`, `Equiv.Perm (Fin n)`, and `Equiv.Perm.fullCycleType`.

## Main declarations

- `Papers.«arxiv-2508.02432».evalSigned`: 1-based signed evaluation $\sigma(i) \in \mathbb{Z}$ with
  fixed-point convention $\sigma(0) = 0$.
- `Papers.«arxiv-2508.02432».descentSet`, `Papers.«arxiv-2508.02432».negativeSet`,
  `Papers.«arxiv-2508.02432».desStat`, `Papers.«arxiv-2508.02432».majStat`,
  `Papers.«arxiv-2508.02432».negStat`, `Papers.«arxiv-2508.02432».fmajStat`: Type-$B$ descent set
  $\mathrm{Des}(\sigma) \subseteq \{0, \dots, n - 1\}$, negative set $\mathrm{Neg}(\sigma)$, and
  statistics $\mathrm{des}$, $\mathrm{maj}$, $\mathrm{neg}$, and $\mathrm{fmaj}$.
- `Papers.«arxiv-2508.02432».negPerm`, `Papers.«arxiv-2508.02432».flipOnePerm`: sign-negation
  involution $-\sigma$ and position-$1$ sign-interchange $(-1) \in B_n$.
- `Papers.«arxiv-2508.02432».IsCyclicPerm`, `Papers.«arxiv-2508.02432».cyclicPerms`,
  `Papers.«arxiv-2508.02432».IsCyclicSignedPerm`, `Papers.«arxiv-2508.02432».cyclicSignedPerms`,
  `Papers.«arxiv-2508.02432».cyclicTypeDPerms`, `Papers.«arxiv-2508.02432».cyclicTypeDComplPerms`,
  `Papers.«arxiv-2508.02432».cyclicSignedPermsPos`,
  `Papers.«arxiv-2508.02432».cyclicSignedPermsNeg`: cyclic permutations $\mathfrak{C}_{S, n}$,
  $\mathfrak{C}_{B, n}$, $\mathfrak{C}_{D, n}$, $\overline{\mathfrak{C}_{D, n}}$,
  $\mathfrak{C}_{B, n+1}^+$, and $\mathfrak{C}_{B, n+1}^-$, with exact cardinality formulas.

## Source correspondence

- `main.tex` (`arXiv:2508.02432`):
  - Section 2.1 (`\label{sec:background1}`), lines 148–203, `\label{ex:1}`, `\label{ex:2}`.
  - Section 2.2 (`\label{sec:background2}`), lines 208–224 (Example 2.5).
  - Section 3.3, lines 786–793 (`-\pi` and `(-1)`).
-/

public section

namespace Papers.arxiv_2508_02432

open Equiv

section EvaluationAndStatistics

variable {n : ℕ}

/-- One-based signed evaluation $\sigma(i) \in \mathbb{Z}$ for $\sigma \in B_n$: returns $0$ at
$i = 0$ (matching the convention $\sigma(0) = 0$) and the signed value $\sigma(i) \in \{\pm 1,
\dots, \pm n\}$ for $1 \le i \le n$ (returning $0$ outside $\{0, \dots, n\}$). -/
@[expose] def evalSigned (σ : SignedPerm n) (i : ℕ) : ℤ :=
  if h : 1 ≤ i ∧ i ≤ n then σ.signedVal ⟨i - 1, by omega⟩ else 0

lemma evalSigned_def (σ : SignedPerm n) (i : ℕ) :
    evalSigned σ i = if h : 1 ≤ i ∧ i ≤ n then σ.signedVal ⟨i - 1, by omega⟩ else 0 := by rfl

@[simp, grind =] lemma evalSigned_zero (σ : SignedPerm n) : evalSigned σ 0 = 0 := by
  simp [evalSigned_def]

@[simp, grind =] lemma evalSigned_succ (σ : SignedPerm n) (k : Fin n) :
    evalSigned σ (k.val + 1) = σ.signedVal k := by
  have h : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ n := ⟨by omega, by omega⟩
  simp [evalSigned_def, h]

lemma evalSigned_of_mem {σ : SignedPerm n} {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    evalSigned σ i = σ.signedVal ⟨i - 1, by omega⟩ := by
  simp [evalSigned_def, hi1, hin]

/-- Two signed permutations in $B_n$ are equal iff their 1-based evaluations agree on
$\{1, \dots, n\}$. -/
theorem eq_of_forall_evalSigned {σ τ : SignedPerm n}
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ n → evalSigned σ i = evalSigned τ i) : σ = τ := by
  refine SignedPerm.eq_of_forall_signedVal fun k ↦ ?_
  simpa using h (k.val + 1) (by omega) (by omega)

/-- Computably construct a signed permutation from a vector `v : Fin n → ℤ`, returning `1` if the
absolute values do not form a permutation of `{1, ..., n}` or contain `0`. -/
@[expose] def ofOneLine {n : ℕ} (v : Fin n → ℤ) : SignedPerm n :=
  if h : ∀ i : Fin n, 1 ≤ (v i).natAbs ∧ (v i).natAbs ≤ n ∧
      ∀ j : Fin n, (v i).natAbs = (v j).natAbs → i = j then
    let toF : Fin n → Fin n :=
      fun i ↦ ⟨(v i).natAbs - 1, by have := (h i).1; have := (h i).2.1; omega⟩
    let invF : Fin n → Fin n := fun k ↦
      match (List.finRange n).find? fun j ↦ decide (toF j = k) with
      | some j => j
      | none => k
    have hto_inj : Function.Injective toF := fun i j hij ↦ by
      have hi := (h i).1
      have hj := (h j).1
      have hv : (v i).natAbs - 1 = (v j).natAbs - 1 := congrArg Fin.val hij
      exact (h i).2.2 j (by omega)
    have hto_surj : Function.Surjective toF := Finite.injective_iff_surjective.mp hto_inj
    have hleft : Function.LeftInverse invF toF := fun i ↦ by
      dsimp only [invF]
      cases hfind : (List.finRange n).find? fun j ↦ decide (toF j = toF i) with
      | none =>
        have hall := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp at hall
      | some j =>
        have hpred := List.find?_some hfind
        simp only [decide_eq_true_eq] at hpred
        exact hto_inj hpred
    have hright : Function.RightInverse invF toF := fun k ↦ by
      obtain ⟨i, rfl⟩ := hto_surj k
      exact congrArg toF (hleft i)
    ⟨⟨toF, invF, hleft, hright⟩, fun i ↦ decide (v i < 0)⟩
  else 1

/-- When `v : Fin n → ℤ` has distinct absolute values in `{1, ..., n}`, `(ofOneLine v).signedVal`
recovers `v`. -/
theorem signedVal_ofOneLine {n : ℕ} (v : Fin n → ℤ)
    (h : ∀ i : Fin n, 1 ≤ (v i).natAbs ∧ (v i).natAbs ≤ n ∧
      ∀ j : Fin n, (v i).natAbs = (v j).natAbs → i = j) (k : Fin n) :
    (ofOneLine v).signedVal k = v k := by
  rw [ofOneLine, dite_eq_left h, SignedPerm.signedVal_def]
  dsimp only [Equiv.coe_fn_mk]
  have hk1 := (h k).1
  by_cases hneg : v k < 0
  · simp only [decide_eq_true hneg, ↓reduceIte]; omega
  · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]; omega

/-- The Type-$B$ descent set $\mathrm{Des}(\sigma) = \{i \in \{0, \dots, n - 1\} \mid
\sigma(i) > \sigma(i + 1)\}$ of $\sigma \in B_n$, where $\sigma(0) = 0$. -/
@[expose] def descentSet (σ : SignedPerm n) : Finset ℕ :=
  (Finset.range n).filter fun i ↦ evalSigned σ (i + 1) < evalSigned σ i

lemma descentSet_def (σ : SignedPerm n) :
    descentSet σ = (Finset.range n).filter fun i ↦ evalSigned σ (i + 1) < evalSigned σ i := by rfl

@[simp, grind =] lemma mem_descentSet_iff (σ : SignedPerm n) (i : ℕ) :
    i ∈ descentSet σ ↔ i < n ∧ evalSigned σ (i + 1) < evalSigned σ i := by
  simp [descentSet_def]

@[simp, grind =] lemma descentSet_zero (σ : SignedPerm 0) : descentSet σ = ∅ := by
  simp [descentSet_def]

/-- Position $0$ lies in $\mathrm{Des}(\sigma)$ iff $\sigma(1) < 0$ (for $n \ge 1$). -/
theorem zero_mem_descentSet_iff {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) :
    0 ∈ descentSet σ ↔ evalSigned σ 1 < 0 := by
  rw [mem_descentSet_iff, evalSigned_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn, h⟩⟩

/-- Bridge between `descentSet` on `SignedPerm (m + 1)` and right descents of the canonical
Type-$B$ Coxeter system `SignedPerm.coxeterSystemRev (m + 1)`. -/
theorem mem_descentSet_iff_isRightDescent {m : ℕ} (σ : SignedPerm (m + 1)) (i : Fin (m + 1)) :
    i.val ∈ descentSet σ ↔ (SignedPerm.coxeterSystemRev (m + 1)).IsRightDescent σ i := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.val_zero, SignedPerm.isRightDescent_coxeterSystemRev_zero_iff,
      SignedPerm.isNegative_iff_signedVal_lt_zero, mem_descentSet_iff]
    simp [evalSigned_of_mem]
  | succ k =>
    rw [Fin.val_succ, SignedPerm.isRightDescent_coxeterSystemRev_succ_iff, mem_descentSet_iff]
    have hk1 : k.val + 1 < m + 1 := Nat.succ_lt_succ k.isLt
    simp only [hk1, true_and]
    rw [evalSigned_of_mem (by omega) (by omega), evalSigned_of_mem (by omega) (by omega)]
    rfl

/-- Compatibility with unsigned permutations: for $\omega \in S_n$ embedded positively via
`SignedPerm.permEmbedHom n`, $0 \notin \mathrm{Des}(\omega)$ and the positive descents match
`Equiv.Perm.descentSet` shifted by $+1$. -/
theorem mem_descentSet_permEmbedHom_iff (ω : Equiv.Perm (Fin n)) (i : ℕ) :
    i ∈ descentSet (SignedPerm.permEmbedHom n ω) ↔
      ∃ h : 1 ≤ i ∧ i < n, (⟨i - 1, by omega⟩ : Fin n) ∈ ω.descentSet := by
  rw [mem_descentSet_iff]
  rcases eq_or_ne i 0 with rfl | hi0
  · constructor
    · rintro ⟨hn, hlt⟩
      rw [evalSigned_zero, evalSigned_of_mem le_rfl hn, SignedPerm.signedVal_permEmbedHom] at hlt
      omega
    · rintro ⟨⟨h1, _⟩, _⟩; omega
  · constructor
    · rintro ⟨hin, hlt⟩
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      refine ⟨⟨hi1, hin⟩, ?_⟩
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
      refine ⟨by dsimp; omega, ?_⟩
      rw [evalSigned_of_mem (by omega) (by omega), evalSigned_of_mem hi1 hin.le,
        SignedPerm.signedVal_permEmbedHom, SignedPerm.signedVal_permEmbedHom] at hlt
      have heq : (⟨(⟨i - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
          ⟨i + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      exact Fin.lt_def.mpr (by omega)
    · rintro ⟨⟨hi1, hin⟩, hmem⟩
      rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hmem
      refine ⟨hin, ?_⟩
      rw [evalSigned_of_mem (by omega) (by omega), evalSigned_of_mem hi1 hin.le,
        SignedPerm.signedVal_permEmbedHom, SignedPerm.signedVal_permEmbedHom]
      have hval : (ω ⟨(⟨i - 1, by omega⟩ : Fin n).val + 1, hmem.1⟩).val <
          (ω ⟨i - 1, by omega⟩).val := hmem.2
      have heq : (⟨i + 1 - 1, by omega⟩ : Fin n) =
          ⟨(⟨i - 1, by omega⟩ : Fin n).val + 1, hmem.1⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      omega

/-- The negative set $\mathrm{Neg}(\sigma) = \{i \in \{1, \dots, n\} \mid \sigma(i) < 0\}$. -/
def negativeSet (σ : SignedPerm n) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun i ↦ evalSigned σ i < 0

lemma negativeSet_def (σ : SignedPerm n) :
    negativeSet σ = (Finset.Icc 1 n).filter fun i ↦ evalSigned σ i < 0 := by rfl

@[simp, grind =] lemma mem_negativeSet_iff (σ : SignedPerm n) (i : ℕ) :
    i ∈ negativeSet σ ↔ (1 ≤ i ∧ i ≤ n) ∧ evalSigned σ i < 0 := by
  simp [negativeSet_def]

/-- The descent statistic $\mathrm{des}(\sigma) = |\mathrm{Des}(\sigma)|$. -/
def desStat (σ : SignedPerm n) : ℕ := (descentSet σ).card

lemma desStat_def (σ : SignedPerm n) : desStat σ = (descentSet σ).card := by rfl

/-- The major index statistic $\mathrm{maj}(\sigma) = \sum_{i \in \mathrm{Des}(\sigma)} i$. -/
def majStat (σ : SignedPerm n) : ℕ := ∑ i ∈ descentSet σ, i

lemma majStat_def (σ : SignedPerm n) : majStat σ = ∑ i ∈ descentSet σ, i := by rfl

/-- The negative statistic $\mathrm{neg}(\sigma) = |\mathrm{Neg}(\sigma)|$. -/
def negStat (σ : SignedPerm n) : ℕ := (negativeSet σ).card

lemma negStat_def (σ : SignedPerm n) : negStat σ = (negativeSet σ).card := by rfl

/-- `negStat σ` coincides with the canonical coordinate count `SignedPerm.negCount σ`. -/
@[simp, grind =] theorem negStat_eq_negCount (σ : SignedPerm n) :
    negStat σ = σ.negCount := by
  rw [negStat_def, SignedPerm.negCount_eq_card_signedVal_lt_zero]
  refine Finset.card_bij (fun i hi ↦ ⟨i - 1, by
      have := (mem_negativeSet_iff σ i).mp hi; omega⟩) ?_ ?_ ?_
  · intro i hi
    obtain ⟨⟨h1, hn⟩, hlt⟩ := (mem_negativeSet_iff σ i).mp hi
    rw [evalSigned_of_mem h1 hn] at hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := ((mem_negativeSet_iff σ i₁).mp hi₁).1.1
    have h2 := ((mem_negativeSet_iff σ i₂).mp hi₂).1.1
    have hv : i₁ - 1 = i₂ - 1 := congrArg Fin.val heq
    omega
  · intro k hk
    have hlt : σ.signedVal k < 0 := (Finset.mem_filter.mp hk).2
    refine ⟨k.val + 1, ?_, Fin.ext rfl⟩
    rw [mem_negativeSet_iff]
    exact ⟨⟨by omega, by omega⟩, by simpa using hlt⟩

/-- The flag major index statistic $\mathrm{fmaj}(\sigma) = 2 \cdot \mathrm{maj}(\sigma) +
\mathrm{neg}(\sigma)$. -/
def fmajStat (σ : SignedPerm n) : ℕ := 2 * majStat σ + negStat σ

lemma fmajStat_def (σ : SignedPerm n) : fmajStat σ = 2 * majStat σ + negStat σ := by rfl

@[simp] theorem desStat_one (n : ℕ) : desStat (1 : SignedPerm n) = 0 := by
  rw [desStat_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨hin, hlt⟩ := (mem_descentSet_iff 1 i).mp hi
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [evalSigned_zero, evalSigned_of_mem le_rfl hin, SignedPerm.signedVal_one] at hlt
    omega
  · rw [evalSigned_of_mem (by omega) hin, evalSigned_of_mem (by omega) hin.le,
      SignedPerm.signedVal_one, SignedPerm.signedVal_one] at hlt
    dsimp at hlt
    omega

@[simp] theorem majStat_one (n : ℕ) : majStat (1 : SignedPerm n) = 0 := by
  have h : descentSet (1 : SignedPerm n) = ∅ := Finset.card_eq_zero.mp (desStat_one n)
  simp [majStat_def, h]

@[simp] theorem fmajStat_one (n : ℕ) : fmajStat (1 : SignedPerm n) = 0 := by
  simp [fmajStat_def]

end EvaluationAndStatistics

section SignOperations

variable {n : ℕ}

/-- Full sign negation $-\sigma = [-1, -2, \dots, -n] \sigma$ on `SignedPerm n`, defined via left
multiplication by `SignedPerm.longestElement n`. -/
@[expose] def negPerm (σ : SignedPerm n) : SignedPerm n :=
  SignedPerm.longestElement n * σ

lemma negPerm_def (σ : SignedPerm n) : negPerm σ = SignedPerm.longestElement n * σ := by rfl

@[simp, grind =] lemma negPerm_perm (σ : SignedPerm n) : (negPerm σ).perm = σ.perm := by
  simp [negPerm_def, SignedPerm.longestElement_perm]

@[simp, grind =] lemma negPerm_sign (σ : SignedPerm n) (k : Fin n) :
    (negPerm σ).sign k = !σ.sign k := by
  simp [negPerm_def, SignedPerm.longestElement_sign]

@[simp, grind =] lemma signedVal_negPerm (σ : SignedPerm n) (k : Fin n) :
    (negPerm σ).signedVal k = -σ.signedVal k :=
  SignedPerm.signedVal_longestElement_mul σ k

@[simp, grind =] lemma evalSigned_negPerm (σ : SignedPerm n) (i : ℕ) :
    evalSigned (negPerm σ) i = -evalSigned σ i := by
  by_cases h : 1 ≤ i ∧ i ≤ n
  · simp [evalSigned_def, h]
  · simp [evalSigned_def, h]

@[simp, grind =] theorem negPerm_negPerm (σ : SignedPerm n) : negPerm (negPerm σ) = σ := by
  rw [negPerm_def, negPerm_def, ← mul_assoc, SignedPerm.longestElement_mul_self, one_mul]

theorem negPerm_involutive : Function.Involutive (negPerm (n := n)) := negPerm_negPerm

/-- Negating all signs complements the descent set inside `{0, ..., n - 1}`. -/
@[simp] theorem descentSet_negPerm (σ : SignedPerm n) :
    descentSet (negPerm σ) = Finset.range n \ descentSet σ := by
  ext i
  simp only [mem_descentSet_iff, Finset.mem_sdiff, Finset.mem_range, evalSigned_negPerm,
    neg_lt_neg_iff]
  refine ⟨fun ⟨hin, hlt⟩ ↦ ⟨hin, fun ⟨_, hgt⟩ ↦ lt_asymm hlt hgt⟩, fun ⟨hin, hnot⟩ ↦ ⟨hin, ?_⟩⟩
  have hnot' : ¬ evalSigned σ (i + 1) < evalSigned σ i := fun h ↦ hnot ⟨hin, h⟩
  have hne : evalSigned σ i ≠ evalSigned σ (i + 1) := by
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [evalSigned_zero, evalSigned_of_mem le_rfl hin]
      exact (σ.signedVal_ne_zero _).symm
    · rw [evalSigned_of_mem (by omega) hin.le, evalSigned_of_mem (by omega) hin]
      intro heq
      have habs := congrArg Int.natAbs heq
      simp only [SignedPerm.natAbs_signedVal] at habs
      have hfin : (⟨i - 1, by omega⟩ : Fin n) = ⟨i, hin⟩ :=
        σ.perm.injective (Fin.ext (Nat.succ.inj habs))
      have hv := congrArg Fin.val hfin
      dsimp at hv
      omega
  omega

/-- Negating all signs replaces `desStat σ` by `n - desStat σ`. -/
theorem desStat_negPerm (σ : SignedPerm n) : desStat (negPerm σ) = n - desStat σ := by
  have hsub : descentSet σ ⊆ Finset.range n :=
    fun i hi ↦ Finset.mem_range.mpr ((mem_descentSet_iff σ i).mp hi).1
  rw [desStat_def, descentSet_negPerm, Finset.card_sdiff_of_subset hsub, Finset.card_range,
    desStat_def]

/-- Negating all signs replaces `negCount` by `n - σ.negCount`. -/
theorem negCount_negPerm (σ : SignedPerm n) : (negPerm σ).negCount = n - σ.negCount := by
  rw [SignedPerm.negCount_def, SignedPerm.negCount_def]
  have hcompl : Finset.univ.filter (negPerm σ).IsNegative =
      Finset.univ \ Finset.univ.filter σ.IsNegative := by
    ext k
    simp [SignedPerm.isNegative_iff]
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- The signed permutation $(-1) = [-1, 2, \dots, n] \in B_n$ that interchanges $\pm 1$ with
$\mp 1$ and fixes all other elements (returning `1` at $n = 0$). -/
@[expose] def flipOnePerm (n : ℕ) : SignedPerm n :=
  if h : 0 < n then SignedPerm.flipGen ⟨0, h⟩ else 1

lemma flipOnePerm_of_pos {n : ℕ} (hn : 0 < n) :
    flipOnePerm n = SignedPerm.flipGen ⟨0, hn⟩ := dite_eq_left hn

@[simp, grind =] theorem flipOnePerm_mul_self (n : ℕ) :
    flipOnePerm n * flipOnePerm n = 1 := by
  by_cases hn : 0 < n
  · simp [flipOnePerm_of_pos hn]
  · simp [flipOnePerm, hn]

@[simp, grind =] lemma mul_flipOnePerm_cancel_left (σ : SignedPerm n) :
    flipOnePerm n * (flipOnePerm n * σ) = σ := by
  rw [← mul_assoc, flipOnePerm_mul_self, one_mul]

@[simp, grind =] lemma flipOnePerm_perm (n : ℕ) : (flipOnePerm n).perm = 1 := by
  by_cases hn : 0 < n <;> simp [flipOnePerm, hn]

/-- Left multiplication by `flipOnePerm n` negates the unique coordinate `k` with `|σ(k)| = 1`
and leaves all other entries unchanged. -/
theorem signedVal_flipOnePerm_mul {n : ℕ} (σ : SignedPerm n) (k : Fin n) :
    (flipOnePerm n * σ).signedVal k =
      if (σ.signedVal k).natAbs = 1 then -σ.signedVal k else σ.signedVal k := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos k).ne'
  rw [flipOnePerm_of_pos hn, SignedPerm.signedVal_mul, SignedPerm.signedVal_flipGen,
    SignedPerm.natAbs_signedVal]
  by_cases h0 : (σ.perm k).val = 0
  · have hfk : σ.perm k = ⟨0, hn⟩ := Fin.ext h0
    have h1 : (σ.perm k).val + 1 = 1 := by omega
    rw [ite_eq_left hfk, ite_eq_left h1, SignedPerm.signedVal_def, hfk]
    by_cases hs : σ.sign k = true <;> simp [hs]
  · have hfk : σ.perm k ≠ ⟨0, hn⟩ := fun h ↦ h0 (congrArg Fin.val h)
    have h1 : (σ.perm k).val + 1 ≠ 1 := by omega
    rw [ite_eq_right hfk, ite_eq_right h1, SignedPerm.signedVal_def]

/-- Left multiplication by `flipOnePerm n` commutes with `negPerm`. -/
theorem negPerm_flipOnePerm_mul (σ : SignedPerm n) :
    negPerm (flipOnePerm n * σ) = flipOnePerm n * negPerm σ := by
  rw [negPerm_def, negPerm_def, ← mul_assoc, SignedPerm.longestElement_mul_comm (flipOnePerm n),
    mul_assoc]

private lemma flipOnePerm_mul_eq_reverseInterval {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) :
    flipOnePerm n * σ = σ.reverseInterval (σ.perm⁻¹ ⟨0, hn⟩) (σ.perm⁻¹ ⟨0, hn⟩) := by
  refine SignedPerm.eq_of_forall_signedVal fun k ↦ ?_
  rw [signedVal_flipOnePerm_mul]
  by_cases hk : k = σ.perm⁻¹ ⟨0, hn⟩
  · subst hk
    rw [SignedPerm.signedVal_reverseInterval_of_mem le_rfl le_rfl]
    have hp : σ.perm (σ.perm⁻¹ ⟨0, hn⟩) = ⟨0, hn⟩ := σ.perm.apply_symm_apply ⟨0, hn⟩
    have habs : (σ.signedVal (σ.perm⁻¹ ⟨0, hn⟩)).natAbs = 1 := by
      rw [SignedPerm.natAbs_signedVal, hp]
    rw [ite_eq_left habs]
    simp [SignedPerm.revRangePerm_self]
  · rw [SignedPerm.signedVal_reverseInterval_of_not_mem (fun h ↦ hk (le_antisymm h.2 h.1))]
    have habs : (σ.signedVal k).natAbs ≠ 1 := by
      rw [SignedPerm.natAbs_signedVal]
      intro h1
      have hp : σ.perm k = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
      exact hk (by rw [← hp]; exact (σ.perm.symm_apply_apply k).symm)
    rw [ite_eq_right habs]

/-- For $1 \le n$, left multiplication by `flipOnePerm n` changes `negCount` by $\pm 1$, toggling
its parity and membership in $D_n$. -/
theorem negCount_flipOnePerm_mul {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) :
    (flipOnePerm n * σ).negCount =
      if σ.IsNegative (σ.perm⁻¹ ⟨0, hn⟩) then σ.negCount - 1 else σ.negCount + 1 := by
  rw [flipOnePerm_mul_eq_reverseInterval hn σ, SignedPerm.negCount_reverseInterval_self]

theorem even_negCount_flipOnePerm_mul_iff {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) :
    Even (flipOnePerm n * σ).negCount ↔ ¬ Even σ.negCount := by
  rw [flipOnePerm_mul_eq_reverseInterval hn σ, SignedPerm.even_negCount_reverseInterval_self_iff]

theorem mem_typeDSubgroup_flipOnePerm_mul_iff {n : ℕ} (hn : 1 ≤ n) (σ : SignedPerm n) :
    flipOnePerm n * σ ∈ SignedPerm.typeDSubgroup n ↔ σ ∉ SignedPerm.typeDSubgroup n := by
  simp [SignedPerm.mem_typeDSubgroup_iff, even_negCount_flipOnePerm_mul_iff hn]

/-- When $\sigma(1) = \pm 1$, multiplying on the left by $(-1)$ flips $\sigma(1)$ to $\mp 1$ and
leaves $\sigma(2), \dots, \sigma(n)$ unchanged, hence toggles membership of $0$ in
$\mathrm{Des}(\sigma)$ while preserving all descents in $\{1, \dots, n - 1\}$. -/
theorem descentSet_flipOnePerm_mul_of_natAbs_one {n : ℕ} (hn : 1 ≤ n) {σ : SignedPerm n}
    (h1 : (evalSigned σ 1).natAbs = 1) :
    descentSet (flipOnePerm n * σ) =
      if 0 ∈ descentSet σ then descentSet σ \ {0} else insert 0 (descentSet σ) := by
  have hk0 : (σ.signedVal ⟨0, hn⟩).natAbs = 1 := by
    rwa [evalSigned_of_mem le_rfl hn] at h1
  have heval_gt : ∀ i : ℕ, 2 ≤ i → i ≤ n →
      evalSigned (flipOnePerm n * σ) i = evalSigned σ i := by
    intro i hi2 hin
    rw [evalSigned_of_mem (by omega) hin, evalSigned_of_mem (by omega) hin,
      signedVal_flipOnePerm_mul]
    have hne : (σ.signedVal ⟨i - 1, by omega⟩).natAbs ≠ 1 := by
      intro heq
      rw [SignedPerm.natAbs_signedVal] at hk0 heq
      have hfin : (⟨i - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ :=
        σ.perm.injective (Fin.ext (by omega))
      have hv := congrArg Fin.val hfin
      dsimp at hv
      omega
    rw [ite_eq_right hne]
  have heval_one : evalSigned (flipOnePerm n * σ) 1 = -evalSigned σ 1 := by
    rw [evalSigned_of_mem le_rfl hn, evalSigned_of_mem le_rfl hn, signedVal_flipOnePerm_mul,
      ite_eq_left hk0]
  ext i
  rcases eq_or_ne i 0 with rfl | hi0
  · by_cases h0 : 0 ∈ descentSet σ
    · simp only [h0, ↓reduceIte, Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false,
        and_false, iff_false]
      rw [zero_mem_descentSet_iff hn] at h0 ⊢
      rw [heval_one]
      omega
    · simp only [h0, ↓reduceIte, Finset.mem_insert, true_or, iff_true]
      rw [zero_mem_descentSet_iff hn] at h0 ⊢
      rw [heval_one]
      have hnz : evalSigned σ 1 ≠ 0 := by omega
      omega
  · have hsame : i ∈ descentSet (flipOnePerm n * σ) ↔ i ∈ descentSet σ := by
      rw [mem_descentSet_iff, mem_descentSet_iff]
      refine and_congr_right fun hin ↦ ?_
      rw [heval_gt (i + 1) (by omega) hin]
      rcases eq_or_ne i 1 with rfl | hi1
      · rw [heval_one]
        have h12 : (1 : ℕ) + 1 = 2 := rfl
        rw [h12]
        have hgt2 : 2 ≤ (evalSigned σ 2).natAbs := by
          have hne1 : (evalSigned σ 2).natAbs ≠ 1 := by
            rw [evalSigned_of_mem (by omega) hin, SignedPerm.natAbs_signedVal]
            rw [SignedPerm.natAbs_signedVal] at hk0
            intro heq
            dsimp at heq
            have hfin : (⟨1, hin⟩ : Fin n) = ⟨0, hn⟩ :=
              σ.perm.injective (Fin.ext (by omega))
            have hv := congrArg Fin.val hfin
            dsimp at hv
            omega
          have hpos : 1 ≤ (evalSigned σ 2).natAbs := by
            rw [evalSigned_of_mem (by omega) hin, SignedPerm.natAbs_signedVal]; omega
          omega
        have h1_cases : evalSigned σ 1 = 1 ∨ evalSigned σ 1 = -1 := Int.natAbs_eq_iff.mp h1
        have h2_cases : 2 ≤ evalSigned σ 2 ∨ evalSigned σ 2 ≤ -2 := by omega
        rcases h1_cases with h1c | h1c <;> rcases h2_cases with h2c | h2c <;> omega
      · rw [heval_gt i (by omega) hin.le]
    by_cases h0 : 0 ∈ descentSet σ <;> simp [h0, hi0, hsame]

end SignOperations

section CyclicPermutations

/-- An unsigned permutation $\omega \in S_n$ (`Equiv.Perm (Fin n)`) is *cyclic* if its full cycle
type (including fixed points at $n = 1$) consists of a single cycle of length $n$. -/
def IsCyclicPerm {n : ℕ} (ω : Equiv.Perm (Fin n)) : Prop :=
  ω.fullCycleType = {n}

lemma isCyclicPerm_def {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    IsCyclicPerm ω = (ω.fullCycleType = {n}) := by rfl

@[simp, grind =] lemma isCyclicPerm_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    IsCyclicPerm ω ↔ ω.fullCycleType = {n} := Iff.rfl

instance instDecidablePredIsCyclicPerm (n : ℕ) : DecidablePred (IsCyclicPerm (n := n)) :=
  fun ω ↦ inferInstanceAs (Decidable (ω.fullCycleType = {n}))

/-- For $n \ge 2$, $\omega \in S_n$ is cyclic iff $\omega.\mathrm{cycleType} = \{n\}$. -/
theorem isCyclicPerm_iff_cycleType {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) :
    IsCyclicPerm ω ↔ ω.cycleType = {n} := by
  rw [isCyclicPerm_iff]
  constructor
  · intro hfull
    have hfilt := congrArg (Multiset.filter (fun k ↦ 2 ≤ k)) hfull
    rw [ω.filter_fullCycleType_eq_cycleType, Multiset.filter_singleton, ite_eq_left hn] at hfilt
    exact hfilt
  · intro hct
    obtain ⟨hcyc, hcard⟩ := ω.cycleType_eq_singleton_iff.mp hct
    have hsupp : ω.support = Finset.univ :=
      Finset.eq_univ_of_card ω.support (by simpa [Fintype.card_fin] using hcard)
    rw [ω.fullCycleType_eq_cycleType hsupp, hct]

/-- For $n \ge 1$, $\omega \in S_n$ is cyclic iff all elements of `Fin n` lie in a single
$\omega$-cycle (`∀ x y, ω.SameCycle x y`). -/
theorem isCyclicPerm_iff_forall_sameCycle {n : ℕ} (hn : 1 ≤ n) (ω : Equiv.Perm (Fin n)) :
    IsCyclicPerm ω ↔ ∀ x y : Fin n, ω.SameCycle x y := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp only [isCyclicPerm_iff, Subsingleton.elim ω 1, Equiv.Perm.fullCycleType_one,
      Fintype.card_fin, Multiset.replicate_one, true_iff]
    intro x y
    rw [Subsingleton.elim x y]
  · rw [isCyclicPerm_iff_cycleType hgt, ω.cycleType_eq_singleton_iff]
    constructor
    · rintro ⟨hcyc, hcard⟩ x y
      have hsupp : ω.support = Finset.univ :=
        Finset.eq_univ_of_card ω.support (by simpa [Fintype.card_fin] using hcard)
      exact hcyc.sameCycle (by rw [← Equiv.Perm.mem_support, hsupp]; exact Finset.mem_univ x)
        (by rw [← Equiv.Perm.mem_support, hsupp]; exact Finset.mem_univ y)
    · intro hsame
      have hpow_fix : ∀ {z : Fin n}, ω z = z → ∀ r : ℤ, (ω ^ r) z = z := by
        intro z hz r
        induction r using Int.induction_on with
        | zero => rfl
        | succ k ih =>
          rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hz, ih]
        | pred k ih =>
          have hinv : ω⁻¹ z = z := Equiv.Perm.inv_eq_iff_eq.mpr hz.symm
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
      have h0 : ω ⟨0, hn⟩ ≠ ⟨0, hn⟩ := by
        intro hfix
        obtain ⟨r, hr⟩ := hsame ⟨0, hn⟩ ⟨1, hgt⟩
        rw [hpow_fix hfix r] at hr
        exact absurd (congrArg Fin.val hr) (by dsimp; omega)
      have hsupp : ω.support = Finset.univ := by
        ext y
        simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
        intro hy
        obtain ⟨r, hr⟩ := hsame y ⟨0, hn⟩
        rw [hpow_fix hy r] at hr
        exact h0 (hr ▸ hy)
      refine ⟨⟨⟨0, hn⟩, h0, fun y _ ↦ hsame ⟨0, hn⟩ y⟩, ?_⟩
      simp [hsupp]

/-- Conjugation in $S_n$ preserves cyclicity. -/
theorem IsCyclicPerm.conj {n : ℕ} {ω : Equiv.Perm (Fin n)} (hω : IsCyclicPerm ω)
    (g : Equiv.Perm (Fin n)) : IsCyclicPerm (g * ω * g⁻¹) := by
  rw [isCyclicPerm_iff, Equiv.Perm.fullCycleType_conj]
  exact hω

/-- Inversion in $S_n$ preserves cyclicity. -/
theorem IsCyclicPerm.inv {n : ℕ} {ω : Equiv.Perm (Fin n)} (hω : IsCyclicPerm ω) :
    IsCyclicPerm ω⁻¹ := by
  rw [isCyclicPerm_iff, Equiv.Perm.fullCycleType_inv]
  exact hω

/-- The finset $\mathfrak{C}_{S, n}$ of cyclic unsigned permutations in $S_n$. -/
def cyclicPerms (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter IsCyclicPerm

@[simp, grind =] lemma mem_cyclicPerms_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω ∈ cyclicPerms n ↔ IsCyclicPerm ω := by
  simp [cyclicPerms]

/-- The number of cyclic permutations in $S_{n + 1}$ is $n!$. -/
@[simp] theorem card_cyclicPerms_succ (n : ℕ) :
    (cyclicPerms (n + 1)).card = n.factorial := by
  rcases n with _ | m
  · have heq : cyclicPerms 1 = Finset.univ := by
      ext ω
      simp [isCyclicPerm_iff, Subsingleton.elim ω 1, Equiv.Perm.fullCycleType_one]
    rw [heq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rfl
  · have hfilt : cyclicPerms (m + 2) =
        Finset.univ.filter (fun g : Equiv.Perm (Fin (m + 2)) ↦ g.cycleType = {m + 2}) := by
      ext g
      rw [mem_cyclicPerms_iff, Finset.mem_filter, isCyclicPerm_iff_cycleType (by omega : 2 ≤ m + 2)]
      simp
    rw [hfilt]
    have hc := Equiv.Perm.card_of_cycleType_singleton (α := Fin (m + 2)) (n := m + 2)
      (by omega) (by simp)
    simpa [Fintype.card_fin] using hc

/-- A signed permutation $\pi \in B_n$ is *cyclic* if its underlying permutation is cyclic. -/
def IsCyclicSignedPerm {n : ℕ} (π : SignedPerm n) : Prop :=
  IsCyclicPerm π.perm

@[simp, grind =] lemma isCyclicSignedPerm_iff {n : ℕ} (π : SignedPerm n) :
    IsCyclicSignedPerm π ↔ IsCyclicPerm π.perm := Iff.rfl

instance instDecidablePredIsCyclicSignedPerm (n : ℕ) :
    DecidablePred (IsCyclicSignedPerm (n := n)) :=
  fun π ↦ inferInstanceAs (Decidable (IsCyclicPerm π.perm))

/-- The finset $\mathfrak{C}_{B, n}$ of cyclic signed permutations in $B_n$. -/
def cyclicSignedPerms (n : ℕ) : Finset (SignedPerm n) :=
  Finset.univ.filter IsCyclicSignedPerm

/-- The finset $\mathfrak{C}_{D, n} = \mathfrak{C}_{B, n} \cap D_n$. -/
def cyclicTypeDPerms (n : ℕ) : Finset (SignedPerm n) :=
  (cyclicSignedPerms n).filter (· ∈ SignedPerm.typeDSubgroup n)

/-- The finset $\overline{\mathfrak{C}_{D, n}} = \mathfrak{C}_{B, n} \setminus D_n$. -/
def cyclicTypeDComplPerms (n : ℕ) : Finset (SignedPerm n) :=
  (cyclicSignedPerms n).filter (· ∉ SignedPerm.typeDSubgroup n)

/-- The finset $\mathfrak{C}_{B, n + 1}^+$ of cyclic signed permutations in $B_{n + 1}$ in which
$+(n + 1)$ appears (i.e. the unique coordinate mapping to $n + 1$ carries a positive sign). -/
def cyclicSignedPermsPos (n : ℕ) : Finset (SignedPerm (n + 1)) :=
  (cyclicSignedPerms (n + 1)).filter fun π ↦ ¬ π.IsNegative (π.perm⁻¹ (Fin.last n))

/-- The finset $\mathfrak{C}_{B, n + 1}^-$ of cyclic signed permutations in $B_{n + 1}$ in which
$-(n + 1)$ appears. -/
def cyclicSignedPermsNeg (n : ℕ) : Finset (SignedPerm (n + 1)) :=
  (cyclicSignedPerms (n + 1)).filter fun π ↦ π.IsNegative (π.perm⁻¹ (Fin.last n))

@[simp, grind =] lemma mem_cyclicSignedPerms_iff {n : ℕ} (π : SignedPerm n) :
    π ∈ cyclicSignedPerms n ↔ IsCyclicSignedPerm π := by simp [cyclicSignedPerms]

@[simp, grind =] lemma mem_cyclicTypeDPerms_iff {n : ℕ} (π : SignedPerm n) :
    π ∈ cyclicTypeDPerms n ↔ IsCyclicSignedPerm π ∧ π ∈ SignedPerm.typeDSubgroup n := by
  simp [cyclicTypeDPerms]

@[simp, grind =] lemma mem_cyclicTypeDComplPerms_iff {n : ℕ} (π : SignedPerm n) :
    π ∈ cyclicTypeDComplPerms n ↔ IsCyclicSignedPerm π ∧ π ∉ SignedPerm.typeDSubgroup n := by
  simp [cyclicTypeDComplPerms]

@[simp, grind =] lemma mem_cyclicSignedPermsPos_iff {n : ℕ} (π : SignedPerm (n + 1)) :
    π ∈ cyclicSignedPermsPos n ↔
      IsCyclicSignedPerm π ∧ ¬ π.IsNegative (π.perm⁻¹ (Fin.last n)) := by
  simp [cyclicSignedPermsPos]

@[simp, grind =] lemma mem_cyclicSignedPermsNeg_iff {n : ℕ} (π : SignedPerm (n + 1)) :
    π ∈ cyclicSignedPermsNeg n ↔
      IsCyclicSignedPerm π ∧ π.IsNegative (π.perm⁻¹ (Fin.last n)) := by
  simp [cyclicSignedPermsNeg]

/-- A cyclic signed permutation $\pi \in \mathfrak{C}_{B, n + 1}$ lies in either
$\mathfrak{C}_{B, n + 1}^+$ or $\mathfrak{C}_{B, n + 1}^-$ exclusively. -/
theorem mem_cyclicSignedPermsPos_or_neg {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPerms (n + 1)) :
    π ∈ cyclicSignedPermsPos n ∨ π ∈ cyclicSignedPermsNeg n := by
  rw [mem_cyclicSignedPerms_iff] at hπ
  by_cases hneg : π.IsNegative (π.perm⁻¹ (Fin.last n))
  · exact Or.inr (mem_cyclicSignedPermsNeg_iff π |>.mpr ⟨hπ, hneg⟩)
  · exact Or.inl (mem_cyclicSignedPermsPos_iff π |>.mpr ⟨hπ, hneg⟩)

/-- Full sign negation swaps $\mathfrak{C}_{B, n + 1}^+$ and $\mathfrak{C}_{B, n + 1}^-$. -/
theorem negPerm_mem_cyclicSignedPermsPos_iff {n : ℕ} (π : SignedPerm (n + 1)) :
    negPerm π ∈ cyclicSignedPermsPos n ↔ π ∈ cyclicSignedPermsNeg n := by
  simp [IsCyclicSignedPerm, SignedPerm.isNegative_iff]

theorem negPerm_mem_cyclicSignedPermsNeg_iff {n : ℕ} (π : SignedPerm (n + 1)) :
    negPerm π ∈ cyclicSignedPermsNeg n ↔ π ∈ cyclicSignedPermsPos n := by
  simp [IsCyclicSignedPerm, SignedPerm.isNegative_iff]

/-- Cardinality of $\mathfrak{C}_{B, n + 1}$: $|\mathfrak{C}_{B, n + 1}| = 2^{n + 1} n!$. -/
@[simp] theorem card_cyclicSignedPerms_succ (n : ℕ) :
    (cyclicSignedPerms (n + 1)).card = 2 ^ (n + 1) * n.factorial := by
  have heq : Fintype.card {π : SignedPerm (n + 1) // π ∈ cyclicSignedPerms (n + 1)} =
      Fintype.card ({ω : Equiv.Perm (Fin (n + 1)) // ω ∈ cyclicPerms (n + 1)} ×
        (Fin (n + 1) → Bool)) := by
    refine Fintype.card_congr
      { toFun := fun p ↦
          (⟨p.1.perm, (mem_cyclicPerms_iff _).mpr ((mem_cyclicSignedPerms_iff _).mp p.2)⟩,
            p.1.sign)
        invFun := fun q ↦
          ⟨⟨q.1.1, q.2⟩, (mem_cyclicSignedPerms_iff _).mpr ((mem_cyclicPerms_iff _).mp q.1.2)⟩
        left_inv := fun p ↦ Subtype.ext rfl
        right_inv := fun q ↦ Prod.ext (Subtype.ext rfl) rfl }
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, card_cyclicPerms_succ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm] at heq
  exact heq

/-- Cardinality of $\mathfrak{C}_{B, n + 1}^+$: $|\mathfrak{C}_{B, n + 1}^+| = 2^n n!$. -/
@[simp] theorem card_cyclicSignedPermsPos (n : ℕ) :
    (cyclicSignedPermsPos n).card = 2 ^ n * n.factorial := by
  have hpart : (cyclicSignedPermsPos n).card + (cyclicSignedPermsNeg n).card =
      (cyclicSignedPerms (n + 1)).card := by
    rw [cyclicSignedPermsPos, cyclicSignedPermsNeg, add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have hbij : (cyclicSignedPermsPos n).card = (cyclicSignedPermsNeg n).card := by
    refine Finset.card_bij (fun π _ ↦ negPerm π) ?_ ?_ ?_
    · intro π hπ; exact (negPerm_mem_cyclicSignedPermsNeg_iff π).mpr hπ
    · intro a _ b _ h; simpa using congrArg negPerm h
    · intro b hb; exact ⟨negPerm b, (negPerm_mem_cyclicSignedPermsPos_iff b).mpr hb, by simp⟩
  rw [← hbij, card_cyclicSignedPerms_succ, pow_succ] at hpart
  linarith

/-- Cardinality of $\mathfrak{C}_{D, n + 1}$: $|\mathfrak{C}_{D, n + 1}| = 2^n n!$. -/
@[simp] theorem card_cyclicTypeDPerms_succ (n : ℕ) :
    (cyclicTypeDPerms (n + 1)).card = 2 ^ n * n.factorial := by
  have hpart : (cyclicTypeDPerms (n + 1)).card + (cyclicTypeDComplPerms (n + 1)).card =
      (cyclicSignedPerms (n + 1)).card :=
    Finset.card_filter_add_card_filter_not _
  have hbij : (cyclicTypeDPerms (n + 1)).card = (cyclicTypeDComplPerms (n + 1)).card := by
    refine Finset.card_bij (fun π _ ↦ flipOnePerm (n + 1) * π) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hc, hd⟩ := (mem_cyclicTypeDPerms_iff π).mp hπ
      refine (mem_cyclicTypeDComplPerms_iff _).mpr ⟨?_, ?_⟩
      · simpa [IsCyclicSignedPerm] using hc
      · exact (mem_typeDSubgroup_flipOnePerm_mul_iff (Nat.succ_pos n) π).not.mpr (not_not.mpr hd)
    · intro a _ b _ h
      simpa using congrArg (flipOnePerm (n + 1) * ·) h
    · intro b hb
      obtain ⟨hc, hnd⟩ := (mem_cyclicTypeDComplPerms_iff b).mp hb
      refine ⟨flipOnePerm (n + 1) * b, ?_, mul_flipOnePerm_cancel_left b⟩
      refine (mem_cyclicTypeDPerms_iff _).mpr ⟨by simpa [IsCyclicSignedPerm] using hc, ?_⟩
      exact (mem_typeDSubgroup_flipOnePerm_mul_iff (Nat.succ_pos n) b).mpr hnd
  rw [← hbij, card_cyclicSignedPerms_succ, pow_succ] at hpart
  linarith

/-- Cardinality of $\overline{\mathfrak{C}_{D, n + 1}}$:
$|\overline{\mathfrak{C}_{D, n + 1}}| = 2^n n!$. -/
@[simp] theorem card_cyclicTypeDComplPerms_succ (n : ℕ) :
    (cyclicTypeDComplPerms (n + 1)).card = 2 ^ n * n.factorial := by
  have hpart : (cyclicTypeDPerms (n + 1)).card + (cyclicTypeDComplPerms (n + 1)).card =
      (cyclicSignedPerms (n + 1)).card :=
    Finset.card_filter_add_card_filter_not _
  rw [card_cyclicTypeDPerms_succ, card_cyclicSignedPerms_succ, pow_succ] at hpart
  linarith

end CyclicPermutations

section ExamplesSec2

/-- Example 2.1 (`\label{ex:1}`): $\sigma = [-3, 1, 2, -5, -4, 6] \in B_6$. -/
def exampleSigma6 : SignedPerm 6 :=
  ofOneLine ![-3, 1, 2, -5, -4, 6]

/-- Example 2.2 (`\label{ex:2}`): $\pi = [1, -3, -2, 5, 6, 4] \in B_6$. -/
def examplePi6 : SignedPerm 6 :=
  ofOneLine ![1, -3, -2, 5, 6, 4]

/-- Verification of Examples 2.1, 2.2, and 2.5 (`\label{ex:1}`, `\label{ex:2}`, and statistics on
`exampleSigma6`). -/
theorem examples_sec2_verified :
    examplePi6 * exampleSigma6 = ofOneLine ![2, 1, -3, -6, -5, 4] ∧
      examplePi6 ∈ SignedPerm.typeDSubgroup 6 ∧
      exampleSigma6 ∉ SignedPerm.typeDSubgroup 6 ∧
      examplePi6 * exampleSigma6 ∉ SignedPerm.typeDSubgroup 6 ∧
      descentSet exampleSigma6 = {0, 3} ∧
      negativeSet exampleSigma6 = {1, 4, 5} ∧
      desStat exampleSigma6 = 2 ∧
      majStat exampleSigma6 = 3 ∧
      negStat exampleSigma6 = 3 ∧
      fmajStat exampleSigma6 = 9 := by
  decide

end ExamplesSec2

end Papers.arxiv_2508_02432
