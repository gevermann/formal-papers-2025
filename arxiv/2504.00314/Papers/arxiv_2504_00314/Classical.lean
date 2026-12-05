module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "The Chung-Graham Expansion",
   arXiv:2504.00314 (v1), https://arxiv.org/abs/2504.00314 (2025). Original paper copyright (c)
   2025 Sungkon Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2504_00314.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Zeckendorf Expansions, Classical Chung–Graham Rule, and Rule 1.1 Discrepancy

This module formalizes Zeckendorf's rule, the classical `d = 2` Chung–Graham rule, the `d = 2`
specialization of `IsChungGraham`, and the Rule 1.1 literal-wording discrepancy from Sections 1–2
of Sungkon Chang, *"The Chung-Graham Expansion"* (`arXiv:2504.00314v1`).

## Main declarations

* `IsZeckendorfSeq`, `existsUnique_zeckendorfSeq`: Zeckendorf's rule of expansion and unique
  representation for positive integers, proved via `Nat.zeckendorfEquiv`.
* `IsClassicalChungGraham`, `IsLiteralRuleCG`, `literalRuleCG_not_unique`: intended classical
  Chung–Graham rule for $F_{2k}$ and a non-uniqueness counterexample at `n = 21` for the literal
  wording with $\epsilon^{(k)}_i = 0$.
* `isClassicalChungGraham_iff_isChungGraham_two`: equivalence between `IsClassicalChungGraham`
  and `IsChungGraham 2`, together with the `d = 2` witnesses from Section 2.

## Source correspondence

* `CG-Decomp-public.tex` (`arXiv:2504.00314v1`):
  * Section 1 —
    `IsZeckendorfSeq`, `existsUnique_zeckendorfSeq`, `IsClassicalChungGraham`, `IsLiteralRuleCG`,
    `literalRuleCG_not_unique`, `not_isClassicalChungGraham_two_one_two`,
    `isClassicalChungGraham_single_three_one`.
  * Section 2 (discussion after `\label{def:rule}`) —
    `isClassicalChungGraham_iff_isChungGraham_two`,
    `example_isChungGraham_two_one_one_one_one_two`,
    `example_not_isChungGraham_two_two_one_one_one_two`.

## Formalization Notes

* Rule 1.1 (`\label{rule:CG}`, item (2), line 92 of `CG-Decomp-public.tex` in `arXiv:2504.00314v1`)
  literally writes $\epsilon^{(k)}_i = 0$ instead of $\epsilon^{(n)}_i = 0$. Under the literal
  wording (`IsLiteralRuleCG`), uniqueness fails for every family representing all positive integers
  by $F_{2r}$: at `n = 21`, both `(2, 1, 2)` and `(0, 0, 0, 1)` satisfy `IsLiteralRuleCG` and
  evaluate to `21` (`literalRuleCG_not_unique`), whereas `(2, 1, 2)` is rejected by the intended
  condition `IsClassicalChungGraham`.
-/

public section

namespace Papers.arxiv_2504_00314

/-! ### Zeckendorf's rule and theorem -/

/-- Zeckendorf's rule of expansion in `0`-based indexing (`ε k` corresponds to $\epsilon_{k+1}$):
$\epsilon_1 = 0$, $\epsilon_k \in \{0, 1\}$, and no two consecutive `1`s occur. -/
def IsZeckendorfSeq (ε : ℕ →₀ ℕ) : Prop :=
  ε 0 = 0 ∧ (∀ k, ε k ≤ 1) ∧ (∀ k, ε k = 1 → ε (k + 1) = 0)

/-- Unfolding equivalence for `IsZeckendorfSeq`. -/
theorem isZeckendorfSeq_iff {ε : ℕ →₀ ℕ} :
    IsZeckendorfSeq ε ↔ ε 0 = 0 ∧ (∀ k, ε k ≤ 1) ∧ (∀ k, ε k = 1 → ε (k + 1) = 0) :=
  Iff.rfl

/-- The zero coefficient sequence satisfies Zeckendorf's rule. -/
@[simp]
theorem isZeckendorfSeq_zero : IsZeckendorfSeq 0 := by
  simp [isZeckendorfSeq_iff]

private local instance instIsTransGapTwo : IsTrans ℕ fun a b ↦ b + 2 ≤ a :=
  ⟨fun _ _ _ _ _ ↦ by omega⟩

private noncomputable def zeckListToSeq : List ℕ → (ℕ →₀ ℕ)
  | [] => 0
  | a :: t => Finsupp.single (a - 1) 1 + zeckListToSeq t

private theorem zeckListToSeq_apply {l : List ℕ} (hl : l.IsZeckendorfRep) (k : ℕ) :
    zeckListToSeq l k = if k + 1 ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [zeckListToSeq]
  | cons a t ih =>
    have ha2 : 2 ≤ a := hl.two_le_of_mem List.mem_cons_self
    have hanot : a ∉ t := (List.nodup_cons.mp hl.nodup).1
    have ht : t.IsZeckendorfRep := hl.of_cons
    rw [zeckListToSeq, Finsupp.add_apply, ih ht]
    by_cases hka : k + 1 = a
    · have hat : a ∉ t := hanot
      have hsingle : Finsupp.single (a - 1) 1 k = 1 := by
        rw [show a - 1 = k by omega, Finsupp.single_eq_same]
      simp [hka, hat, hsingle]
    · have hsingle : Finsupp.single (a - 1) 1 k = 0 :=
        Finsupp.single_eq_of_ne (by omega)
      simp [hka, hsingle]

private theorem evalSeq_zeckListToSeq {l : List ℕ} (hl : l.IsZeckendorfRep) :
    evalSeq (fun k ↦ Nat.fib (k + 1)) (zeckListToSeq l) = (l.map Nat.fib).sum := by
  induction l with
  | nil => simp [zeckListToSeq]
  | cons a t ih =>
    have ha2 : 2 ≤ a := hl.two_le_of_mem List.mem_cons_self
    have ht : t.IsZeckendorfRep := hl.of_cons
    rw [zeckListToSeq, evalSeq_add, evalSeq_single, one_mul, show a - 1 + 1 = a by omega, ih ht]
    simp

private theorem isZeckendorfSeq_zeckListToSeq {l : List ℕ} (hl : l.IsZeckendorfRep) :
    IsZeckendorfSeq (zeckListToSeq l) := by
  rw [isZeckendorfSeq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [zeckListToSeq_apply hl 0, ite_eq_right_iff]
    intro hmem
    have h2 := hl.two_le_of_mem hmem
    omega
  · intro k
    rw [zeckListToSeq_apply hl k]
    split_ifs <;> omega
  · intro k hk
    rw [zeckListToSeq_apply hl k] at hk
    have hkmem : k + 1 ∈ l := by
      by_contra hnot
      simp [hnot] at hk
    rw [zeckListToSeq_apply hl (k + 1), ite_eq_right_iff]
    intro hnext
    have hgap : ∀ {m : List ℕ}, m.Pairwise (fun a b ↦ b + 2 ≤ a) →
        ∀ x ∈ m, ∀ y ∈ m, x = y ∨ x + 2 ≤ y ∨ y + 2 ≤ x := by
      intro m hm
      induction m with
      | nil => intro x hx; cases hx
      | cons z zs ihz =>
        rw [List.pairwise_cons] at hm
        intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hxt <;>
          rcases List.mem_cons.mp hy with rfl | hyt
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hm.1 y hyt))
        · exact Or.inr (Or.inl (hm.1 x hxt))
        · exact ihz hm.2 x hxt y hyt
    rcases hgap hl.pairwise_add_two_le (k + 1) hkmem (k + 2) hnext with h | h | h <;> omega

/-- **Zeckendorf's Theorem** for finitely supported sequences: every positive integer `n` has a
unique expansion `n = ∑ k, ε k * F_{k+1}` satisfying `IsZeckendorfSeq ε`. -/
theorem existsUnique_zeckendorfSeq {n : ℕ} (hn : 0 < n) :
    ∃! ε : ℕ →₀ ℕ, IsZeckendorfSeq ε ∧ evalSeq (fun k ↦ Nat.fib (k + 1)) ε = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨zeckListToSeq (Nat.zeckendorfEquiv (m + 1)).1, ?_, ?_⟩
  · have hl := (Nat.zeckendorfEquiv (m + 1)).2
    refine ⟨isZeckendorfSeq_zeckListToSeq hl, ?_⟩
    rw [evalSeq_zeckListToSeq hl]
    exact Nat.sum_zeckendorf_fib (m + 1)
  · rintro ε ⟨hε, heval⟩
    rw [isZeckendorfSeq_iff] at hε
    let sList : List ℕ := ε.support.sort (· ≥ ·)
    let l : List ℕ := sList.map (· + 1)
    have hsort_nodup : sList.Nodup := ε.support.sort_nodup (· ≥ ·)
    have hsort_pair : sList.Pairwise (· ≥ ·) := ε.support.pairwise_sort (· ≥ ·)
    have hpair_add2 : l.Pairwise (fun a b ↦ b + 2 ≤ a) := by
      rw [List.pairwise_map]
      have hgt : sList.Pairwise (· > ·) := by
        rw [List.pairwise_iff_getElem] at hsort_pair ⊢
        intro i j hi hj hij
        have hge := hsort_pair i j hi hj hij
        have hne : sList[i] ≠ sList[j] := hsort_nodup.getElem_inj_iff.not.mpr hij.ne
        omega
      refine hgt.imp_of_mem fun {a b} ha hb hab ↦ ?_
      have ha1 : ε a = 1 := by
        have ha0 : ε a ≠ 0 := Finsupp.mem_support_iff.mp ((ε.support.mem_sort (· ≥ ·)).mp ha)
        have hle := hε.2.1 a
        omega
      have hb1 : ε b = 1 := by
        have hb0 : ε b ≠ 0 := Finsupp.mem_support_iff.mp ((ε.support.mem_sort (· ≥ ·)).mp hb)
        have hle := hε.2.1 b
        omega
      have hnext0 : ε (b + 1) = 0 := hε.2.2 b hb1
      have hne : a ≠ b + 1 := fun heq ↦ by rw [heq, hnext0] at ha1; exact one_ne_zero ha1.symm
      omega
    have hl2 : ∀ a ∈ l, 2 ≤ a := fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨k, hk, rfl⟩
      have hk0 : ε k ≠ 0 := Finsupp.mem_support_iff.mp ((ε.support.mem_sort (· ≥ ·)).mp hk)
      have hkne : k ≠ 0 := fun h0 ↦ hk0 (h0 ▸ hε.1)
      omega
    have hl_rep : l.IsZeckendorfRep := by
      rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
      exact ⟨hpair_add2, List.pairwise_singleton _ _, fun a ha b hb ↦
        List.mem_singleton.mp hb ▸ hl2 a ha⟩
    have hsum_eq : (l.map Nat.fib).sum = m + 1 := by
      rw [← heval, evalSeq_def, Finsupp.sum,
        show l.map Nat.fib = sList.map (fun k ↦ Nat.fib (k + 1)) from by
          simp [l, List.map_map, Function.comp_def],
        ((Finset.sort_perm_toList ε.support (· ≥ ·)).map (fun k ↦ Nat.fib (k + 1))).sum_eq,
        Finset.sum_map_toList (s := ε.support) (f := fun k ↦ Nat.fib (k + 1))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : ε k ≠ 0 := Finsupp.mem_support_iff.mp hk
      have hle := hε.2.1 k
      rw [show ε k = 1 by omega, one_mul]
    have hl_eq : l = (Nat.zeckendorfEquiv (m + 1)).1 := by
      have hsymm : Nat.zeckendorfEquiv.symm ⟨l, hl_rep⟩ = m + 1 := by
        simpa [Nat.zeckendorfEquiv] using hsum_eq
      exact congrArg Subtype.val ((Nat.zeckendorfEquiv.symm_apply_eq).mp hsymm)
    ext k
    rw [zeckListToSeq_apply (Nat.zeckendorfEquiv (m + 1)).2 k, ← hl_eq]
    have hmem_iff : k + 1 ∈ l ↔ k ∈ ε.support := by
      simp only [l, List.mem_map, add_left_inj, exists_eq_right]
      exact ε.support.mem_sort (· ≥ ·)
    by_cases hk : k ∈ ε.support
    · have hk1 : k + 1 ∈ l := hmem_iff.mpr hk
      have hk0 : ε k ≠ 0 := Finsupp.mem_support_iff.mp hk
      have hle := hε.2.1 k
      rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hk1).elim)]
      omega
    · have hk1 : k + 1 ∉ l := fun h ↦ hk (hmem_iff.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ (hk1 h).elim), Finsupp.notMem_support_iff.mp hk]

/-! ### Classical Chung–Graham rule and literal Rule 1.1 discrepancy -/

/-- Intended classical Chung–Graham rule of expansion for `F_{2(k+1)}`:
every entry is at most `2`, and between any two occurrences of `2` there is a `0`. -/
def IsClassicalChungGraham (ε : ℕ →₀ ℕ) : Prop :=
  (∀ k, ε k ≤ 2) ∧
    (∀ k j, k < j → ε k = 2 → ε j = 2 → ∃ i, k < i ∧ i < j ∧ ε i = 0)

/-- Unfolding equivalence for `IsClassicalChungGraham`. -/
theorem isClassicalChungGraham_iff {ε : ℕ →₀ ℕ} :
    IsClassicalChungGraham ε ↔
      (∀ k, ε k ≤ 2) ∧
        (∀ k j, k < j → ε k = 2 → ε j = 2 → ∃ i, k < i ∧ i < j ∧ ε i = 0) :=
  Iff.rfl

/-- The zero coefficient sequence satisfies the classical Chung–Graham rule. -/
@[simp]
theorem isClassicalChungGraham_zero : IsClassicalChungGraham 0 := by
  simp [isClassicalChungGraham_iff]

/-- Literal wording of the classical Chung–Graham rule in which the gap witness condition checks
`(seqFamily (k + 1)) i = 0` (the literal $\epsilon^{(k)}_i = 0$ with `1`-based superscript
`k + 1`) rather than `ε i = 0`. -/
def IsLiteralRuleCG (seqFamily : ℕ → ℕ →₀ ℕ) (ε : ℕ →₀ ℕ) : Prop :=
  (∀ k, ε k ≤ 2) ∧
    (∀ k j, k < j → ε k = 2 → ε j = 2 →
      ∃ i, k < i ∧ i < j ∧ seqFamily (k + 1) i = 0)

/-- Unfolding equivalence for `IsLiteralRuleCG`. -/
theorem isLiteralRuleCG_iff {seqFamily : ℕ → ℕ →₀ ℕ} {ε : ℕ →₀ ℕ} :
    IsLiteralRuleCG seqFamily ε ↔
      (∀ k, ε k ≤ 2) ∧
        (∀ k j, k < j → ε k = 2 → ε j = 2 →
          ∃ i, k < i ∧ i < j ∧ seqFamily (k + 1) i = 0) :=
  Iff.rfl

/-- Non-uniqueness counterexample for `IsLiteralRuleCG`: for any family `seqFamily` representing
all positive integers `m ≥ 1` by `F_{2(r+1)}`, both `(2, 1, 2)` and `(0, 0, 0, 1)` satisfy
`IsLiteralRuleCG seqFamily` and evaluate to `21`. -/
theorem literalRuleCG_not_unique (seqFamily : ℕ → ℕ →₀ ℕ)
    (hrep : ∀ m, 1 ≤ m → evalSeq (fibStepSeq 2) (seqFamily m) = m) :
    ∃ ε₁ ε₂ : ℕ →₀ ℕ, ε₁ ≠ ε₂ ∧
      IsLiteralRuleCG seqFamily ε₁ ∧ IsLiteralRuleCG seqFamily ε₂ ∧
      evalSeq (fibStepSeq 2) ε₁ = 21 ∧ evalSeq (fibStepSeq 2) ε₂ = 21 := by
  let ε₁ : ℕ →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 2
  let ε₂ : ℕ →₀ ℕ := Finsupp.single 3 1
  have h11 : seqFamily 1 1 = 0 := by
    have hle := apply_mul_le_evalSeq (fibStepSeq 2) (seqFamily 1) 1
    rw [hrep 1 le_rfl, fibStepSeq_two] at hle
    have hf4 : Nat.fib (2 * (1 + 1)) = 3 := by decide
    rw [hf4] at hle
    omega
  refine ⟨ε₁, ε₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) heq
    simp [ε₁, ε₂] at h0
  · rw [isLiteralRuleCG_iff]
    refine ⟨fun k ↦ ?_, fun k j hkj hk hj ↦ ?_⟩
    · simp only [ε₁, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    · have hk_bound : k = 0 ∨ k = 2 := by
        simp only [ε₁, Finsupp.add_apply, Finsupp.single_apply] at hk
        split_ifs at hk <;> omega
      have hj_bound : j = 0 ∨ j = 2 := by
        simp only [ε₁, Finsupp.add_apply, Finsupp.single_apply] at hj
        split_ifs at hj <;> omega
      rcases hk_bound with rfl | rfl <;> rcases hj_bound with rfl | rfl
      · omega
      · exact ⟨1, by omega, by omega, h11⟩
      · omega
      · omega
  · rw [isLiteralRuleCG_iff]
    refine ⟨fun k ↦ ?_, fun k j _ hk _ ↦ ?_⟩
    · simp only [ε₂, Finsupp.single_apply]
      split_ifs <;> omega
    · simp only [ε₂, Finsupp.single_apply] at hk
      split_ifs at hk
      omega
  · simp only [ε₁, evalSeq_add, evalSeq_single, fibStepSeq_two]
    have hval : 2 * Nat.fib (2 * (0 + 1)) + 1 * Nat.fib (2 * (1 + 1)) +
        2 * Nat.fib (2 * (2 + 1)) = 21 := by decide
    exact hval
  · simp only [ε₂, evalSeq_single, fibStepSeq_two]
    decide

/-- The tuple `(2, 1, 2)` is rejected by the intended classical Chung–Graham rule
`IsClassicalChungGraham`. -/
theorem not_isClassicalChungGraham_two_one_two :
    ¬ IsClassicalChungGraham (Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 2) := by
  intro h
  rw [isClassicalChungGraham_iff] at h
  obtain ⟨i, hi0, hi2, hi⟩ := h.2 0 2 (by decide) (by simp) (by simp)
  have hi1 : i = 1 := by omega
  subst hi1
  simp at hi

/-- The tuple `(0, 0, 0, 1)` satisfies `IsClassicalChungGraham`. -/
theorem isClassicalChungGraham_single_three_one :
    IsClassicalChungGraham (Finsupp.single 3 1) := by
  rw [isClassicalChungGraham_iff]
  refine ⟨fun k ↦ ?_, fun k _ _ hk _ ↦ ?_⟩
  · simp only [Finsupp.single_apply]
    split_ifs <;> omega
  · simp only [Finsupp.single_apply] at hk
    split_ifs at hk
    omega

/-- At `d = 2`, the generalized rule `IsChungGraham 2` is equivalent to the classical
Chung–Graham rule `IsClassicalChungGraham`. -/
theorem isClassicalChungGraham_iff_isChungGraham_two (ε : ℕ →₀ ℕ) :
    IsClassicalChungGraham ε ↔ IsChungGraham 2 ε := by
  classical
  rw [isClassicalChungGraham_iff, isChungGraham_iff, paramA_two, paramB_two]
  constructor
  · rintro ⟨hle, hgap⟩
    refine ⟨⟨hle 0, fun k _ ↦ hle k⟩, fun m hm1 hm hmid ↦ ?_, fun k j _ hkj hk hj ↦ ?_⟩
    · by_contra hnot
      have h0 : ε 0 = 2 := by have := hle 0; omega
      obtain ⟨i, hi0, him, hi⟩ := hgap 0 m hm1 h0 hm
      have hi1 : ε i = 1 := hmid i hi0 him
      omega
    · obtain ⟨c, hkc, hcj, hc⟩ := hgap k j hkj hk hj
      exact ⟨c, hkc, hcj, by omega⟩
  · rintro ⟨⟨h0, hge1⟩, hitem2, hitem3⟩
    have hle : ∀ k, ε k ≤ 2 := fun k ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact h0
      · exact hge1 k hk
    refine ⟨hle, fun k j hkj hk hj ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · let S : Finset ℕ := (Finset.Ioc 0 j).filter (fun i ↦ ε i = 2)
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkj, le_rfl⟩, hj⟩
      let m := S.min' ⟨j, hjS⟩
      have hmS : m ∈ S := Finset.min'_mem S ⟨j, hjS⟩
      rw [Finset.mem_filter, Finset.mem_Ioc] at hmS
      have hm1 : 1 ≤ m := hmS.1.1
      have hmj : m ≤ j := hmS.1.2
      have hm2 : ε m = 2 := hmS.2
      have hnot_lt : ¬ ε 0 < 2 := by omega
      have hnot_all : ¬ ∀ i, 1 ≤ i → i < m → ε i = 1 := fun hall ↦
        hnot_lt (hitem2 m hm1 hm2 hall)
      push Not at hnot_all
      obtain ⟨i, hi1, him, hine⟩ := hnot_all
      have hi2 : ε i ≠ 2 := fun heq ↦ by
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi1, him.le.trans hmj⟩, heq⟩
        have hle_m : m ≤ i := Finset.min'_le S i hiS
        omega
      have hile : ε i ≤ 2 := hle i
      exact ⟨i, hi1, him.trans_le hmj, by omega⟩
    · obtain ⟨c, hkc, hcj, hc⟩ := hitem3 k j hk1 hkj hk hj
      exact ⟨c, hkc, hcj, by omega⟩

/-- Positive witness at `d = 2`: `(1, 1, 1, 1, 2)` satisfies `IsChungGraham 2`. -/
theorem example_isChungGraham_two_one_one_one_one_two :
    IsChungGraham 2
      (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 +
        Finsupp.single 3 1 + Finsupp.single 4 2) := by
  refine isChungGraham_of_bounded (d := 2) (N := 5) (by decide) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  · refine ⟨by simp [paramB_two], fun k hk1 hk5 ↦ ?_⟩
    rw [paramA_two]; interval_cases k <;> simp
  · intro m hm1 hm5 hm hmid
    rw [paramA_two] at hm hmid; rw [paramB_two]
    have hm4 : m = 4 := by interval_cases m <;> simp_all
    subst hm4; have h1 := hmid 1 (by omega) (by omega); simp at h1; simp
  · intro k j hk1 hkj hj5 hk hj
    rw [paramA_two] at hk hj; interval_cases j <;> simp at hj; interval_cases k <;> simp at hk

/-- Negative witness at `d = 2`: `(2, 1, 1, 1, 2)` does not satisfy `IsChungGraham 2`. -/
theorem example_not_isChungGraham_two_two_one_one_one_two :
    ¬ IsChungGraham 2
      (Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1 +
        Finsupp.single 3 1 + Finsupp.single 4 2) := by
  intro h
  rw [isChungGraham_iff, paramA_two, paramB_two] at h
  have hlt := h.2.1 4 (by decide) (by simp) (fun k hk1 hk4 ↦ by interval_cases k <;> simp)
  simp at hlt

end Papers.arxiv_2504_00314

end
