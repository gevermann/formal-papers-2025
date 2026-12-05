module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Semisimple algebras
   related to immaculate tableaux", arXiv:2507.02539, https://arxiv.org/abs/2507.02539v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2507_02539.ImmaculateCount

/-!
# Immacutations and the Bijection to Standard Immaculate Tableau Pairs

This module formalizes order-$n$ immacutations, their recursive enumeration by the $a$-sequence
(`aSeq`, OEIS A101514), the recursive peeling bijection $f : \mathcal{B}_n \to \mathcal{C}_n$
from pairs of standard immaculate tableaux of the same shape to order-$n$ immacutations, and the
worked examples at $n = 4$ and $n = 6$.

## Main declarations

- `Papers.arxiv_2507_02539.IsImmacutationClass`,
  `Papers.arxiv_2507_02539.IsImmacutationEntries`,
  `Papers.arxiv_2507_02539.isImmacutationEntries_iff_forall`,
  `Papers.arxiv_2507_02539.immacutationClass_eq_of_entries_eq`,
  `Papers.arxiv_2507_02539.Immacutation`,
  `Papers.arxiv_2507_02539.emptyImmacutation`,
  `Papers.arxiv_2507_02539.instUniqueImmacutationZero`.
- `Papers.arxiv_2507_02539.shiftUpFinset`,
  `Papers.arxiv_2507_02539.shiftDownFinset`,
  `Papers.arxiv_2507_02539.shiftDownFinset_shiftUpFinset`,
  `Papers.arxiv_2507_02539.shiftUpFinset_shiftDownFinset`.
- `Papers.arxiv_2507_02539.ImmacutationStepDom`,
  `Papers.arxiv_2507_02539.immacutationStepEquiv`,
  `Papers.arxiv_2507_02539.card_immacutation_succ`,
  `Papers.arxiv_2507_02539.card_immacutation`,
  `Papers.arxiv_2507_02539.card_immacutation_pos`.
- `Papers.arxiv_2507_02539.tableauPairToImmacutation`,
  `Papers.arxiv_2507_02539.tableauPairEquivImmacutation`,
  `Papers.arxiv_2507_02539.tableauPairToImmacutation_bijective`,
  `Papers.arxiv_2507_02539.card_immacutation_eq_sum_sq_immaculateCount`.
- Worked examples: `Papers.arxiv_2507_02539.immacutationFour320`,
  `Papers.arxiv_2507_02539.immacutationFour3210`,
  `Papers.arxiv_2507_02539.immacutationFour3210_unique`,
  `Papers.arxiv_2507_02539.immacutationFour310_11`,
  `Papers.arxiv_2507_02539.immacutationFour310_12`,
  `Papers.arxiv_2507_02539.immacutationFour310_21`,
  `Papers.arxiv_2507_02539.immacutationFour310_22`,
  `Papers.arxiv_2507_02539.immacutationFour310_classification`,
  `Papers.arxiv_2507_02539.card_immacutation_four`,
  `Papers.arxiv_2507_02539.exampleComp1212`,
  `Papers.arxiv_2507_02539.exampleLeftSit6`,
  `Papers.arxiv_2507_02539.exampleRightSit6`,
  `Papers.arxiv_2507_02539.tableauPairToImmacutation_example6`.

## Source correspondence

- Source file: `ImmaculateV617.tex`.
- Immacutations and enumeration by $a(n)$: `IsImmacutationClass`, `IsImmacutationEntries`,
  `Immacutation`, `immacutationStepEquiv`, `card_immacutation`, `card_immacutation_pos`.
- Recursive peeling bijection $f : \mathcal{B}_n \to \mathcal{C}_n$ and Frobenius--Young identity:
  `tableauPairToImmacutation`, `tableauPairEquivImmacutation`,
  `tableauPairToImmacutation_bijective`, `card_immacutation_eq_sum_sq_immaculateCount`.
- Worked examples at orders $4$ and $6$: `immacutationFour320`, `immacutationFour3210`,
  `immacutationFour310_classification`, `card_immacutation_four`,
  `tableauPairToImmacutation_example6`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_02539

open Finset

/-! ### Immacutation classes, entry predicates, and the `Immacutation` type -/

section ImmacutationDefs

/-- A tuple $\lambda$ is a valid immacutation class of order $n$: at $n = 0$ it is the empty
tuple `[]`, and for $n \ge 1$ it is a nonempty strictly decreasing list of natural numbers ending
with $0$ whose entries are at most $n - 1$. -/
def IsImmacutationClass (n : ℕ) (lam : List ℕ) : Prop :=
  if n = 0 then lam = []
  else lam ≠ [] ∧ lam.getLast? = some 0 ∧ List.IsChain (· > ·) lam ∧ ∀ x ∈ lam, x ≤ n - 1

/-- Definitional unfolding of `IsImmacutationClass`. -/
theorem isImmacutationClass_def (n : ℕ) (lam : List ℕ) :
    IsImmacutationClass n lam =
      if n = 0 then lam = []
      else lam ≠ [] ∧ lam.getLast? = some 0 ∧ List.IsChain (· > ·) lam ∧
        ∀ x ∈ lam, x ≤ n - 1 :=
  rfl

/-- At order $0$, the unique immacutation class is `[]`. -/
@[simp, grind =]
theorem isImmacutationClass_zero_iff (lam : List ℕ) :
    IsImmacutationClass 0 lam ↔ lam = [] := by
  simp [IsImmacutationClass]

/-- Characterization of `IsImmacutationClass n lam` for positive $n$. -/
theorem isImmacutationClass_pos_iff {n : ℕ} (hn : 0 < n) (lam : List ℕ) :
    IsImmacutationClass n lam ↔
      lam ≠ [] ∧ lam.getLast? = some 0 ∧ List.IsChain (· > ·) lam ∧ ∀ x ∈ lam, x ≤ n - 1 := by
  simp [IsImmacutationClass, hn.ne']

/-- Recursive characterization of an order-$(n + 1)$ immacutation class starting with `k`:
`k :: lam` is valid for $n + 1$ iff $k \le n$ and `lam` is a valid class of order $k$. -/
theorem isImmacutationClass_succ_cons_iff (n k : ℕ) (lam : List ℕ) :
    IsImmacutationClass (n + 1) (k :: lam) ↔ k ≤ n ∧ IsImmacutationClass k lam := by
  rw [isImmacutationClass_pos_iff (Nat.succ_pos n)]
  simp only [Nat.add_one_sub_one, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and,
    List.forall_mem_cons]
  constructor
  · rintro ⟨hlast, hchain, hk, hmem⟩
    refine ⟨hk, ?_⟩
    by_cases hk0 : k = 0
    · subst hk0
      rw [isImmacutationClass_zero_iff]
      rcases lam with _ | ⟨b, bs⟩
      · rfl
      · rw [List.isChain_cons_cons] at hchain
        exact False.elim (Nat.not_lt_zero b hchain.1)
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [isImmacutationClass_pos_iff hkpos]
      have hne : lam ≠ [] := by
        intro hnil
        subst hnil
        rw [List.getLast?_singleton, Option.some.injEq] at hlast
        exact hk0 hlast
      refine ⟨hne, ?_, (List.isChain_cons.mp hchain).2, ?_⟩
      · rwa [List.getLast?_cons_of_ne_nil hne] at hlast
      · intro x hx
        have hlt : k > x := hchain.rel_cons hx
        omega
  · rintro ⟨hk, hclass⟩
    by_cases hk0 : k = 0
    · subst hk0
      rw [isImmacutationClass_zero_iff] at hclass
      subst hclass
      exact ⟨rfl, List.isChain_singleton 0, hk, by simp⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [isImmacutationClass_pos_iff hkpos] at hclass
      rcases hclass with ⟨hne, hlast, hchain, hmem⟩
      refine ⟨?_, ?_, hk, fun x hx ↦ Nat.le_trans (hmem x hx) (by omega)⟩
      · rwa [List.getLast?_cons_of_ne_nil hne]
      · refine hchain.cons fun y hy ↦ ?_
        have hmemy : y ∈ lam := List.mem_of_mem_head? hy
        have hyle : y ≤ k - 1 := hmem y hmemy
        omega

private instance instDecidableIsChainGt : ∀ l : List ℕ, Decidable (List.IsChain (· > ·) l)
  | [] => isTrue List.isChain_nil
  | [a] => isTrue (List.isChain_singleton a)
  | a :: b :: l => by
    let _ := instDecidableIsChainGt (b :: l)
    exact decidable_of_iff (a > b ∧ List.IsChain (· > ·) (b :: l)) List.isChain_cons_cons.symm

/-- Decidability of `IsImmacutationClass n`. -/
instance instDecidablePredIsImmacutationClass (n : ℕ) :
    DecidablePred (IsImmacutationClass n) := fun lam ↦ by
  by_cases hn : n = 0
  · subst hn
    exact decidable_of_iff (lam = []) (isImmacutationClass_zero_iff lam).symm
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    exact decidable_of_iff
      (lam ≠ [] ∧ lam.getLast? = some 0 ∧ List.IsChain (· > ·) lam ∧ ∀ x ∈ lam, x ≤ n - 1)
      (isImmacutationClass_pos_iff hn' lam).symm

/-- Any order-$n$ immacutation class has length at most $n$. -/
theorem IsImmacutationClass.length_le {n : ℕ} {lam : List ℕ}
    (h : IsImmacutationClass n lam) : lam.length ≤ n := by
  induction lam generalizing n with
  | nil => exact Nat.zero_le n
  | cons k rest ih =>
    rcases n with _ | m
    · rw [isImmacutationClass_zero_iff] at h
      exact False.elim (List.cons_ne_nil k rest h)
    · rw [isImmacutationClass_succ_cons_iff] at h
      have hlen : rest.length ≤ k := ih h.2
      simp only [List.length_cons]
      omega

/-- Recursive pair condition verifying that `t` is a valid tuple of entry sets for immacutation
class `lam` at order `m`. -/
def IsImmacutationEntries : ℕ → List ℕ → List (Finset ℕ) → Prop
  | _, [], [] => True
  | m, k :: lam, s₁ :: s₂ :: t =>
    0 < m ∧ k ≤ m - 1 ∧
      s₁ ⊆ Finset.Icc 1 (m - 1) ∧ s₁.card = m - 1 - k ∧
      s₂ ⊆ Finset.Icc 1 (m - 1) ∧ s₂.card = m - 1 - k ∧
      (lam = [] → k = 0) ∧
      IsImmacutationEntries k lam t
  | _, _, _ => False

/-- Unfolding `IsImmacutationEntries` on the empty class `[]`. -/
theorem isImmacutationEntries_nil_iff (m : ℕ) (t : List (Finset ℕ)) :
    IsImmacutationEntries m [] t ↔ t = [] := by
  cases t <;> simp [IsImmacutationEntries]

/-- Unfolding `IsImmacutationEntries` on a nonempty class `k :: lam`. -/
theorem isImmacutationEntries_cons_iff (m k : ℕ) (lam : List ℕ) (t : List (Finset ℕ)) :
    IsImmacutationEntries m (k :: lam) t ↔
      ∃ s₁ s₂ t', t = s₁ :: s₂ :: t' ∧
        0 < m ∧ k ≤ m - 1 ∧
        s₁ ⊆ Finset.Icc 1 (m - 1) ∧ s₁.card = m - 1 - k ∧
        s₂ ⊆ Finset.Icc 1 (m - 1) ∧ s₂.card = m - 1 - k ∧
        (lam = [] → k = 0) ∧
        IsImmacutationEntries k lam t' := by
  rcases t with _ | ⟨s₁, _ | ⟨s₂, t'⟩⟩
  · simp [IsImmacutationEntries]
  · simp [IsImmacutationEntries]
  · simp [IsImmacutationEntries]

/-- Decidability of `IsImmacutationEntries m lam t`. -/
instance instDecidableIsImmacutationEntries (m : ℕ) (lam : List ℕ) (t : List (Finset ℕ)) :
    Decidable (IsImmacutationEntries m lam t) :=
  match lam, t with
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id
  | _ :: _, [_] => isFalse id
  | k :: lam, s₁ :: s₂ :: t =>
    let _ := instDecidableIsImmacutationEntries k lam t
    inferInstanceAs (Decidable
      (0 < m ∧ k ≤ m - 1 ∧
        s₁ ⊆ Finset.Icc 1 (m - 1) ∧ s₁.card = m - 1 - k ∧
        s₂ ⊆ Finset.Icc 1 (m - 1) ∧ s₂.card = m - 1 - k ∧
        (lam = [] → k = 0) ∧
        IsImmacutationEntries k lam t))

/-- Length of `t` when `IsImmacutationEntries m lam t` holds. -/
theorem IsImmacutationEntries.length_eq {m : ℕ} {lam : List ℕ} {t : List (Finset ℕ)}
    (h : IsImmacutationEntries m lam t) : t.length = 2 * lam.length := by
  induction lam generalizing m t with
  | nil =>
    rw [isImmacutationEntries_nil_iff] at h
    subst h
    rfl
  | cons k rest ih =>
    rw [isImmacutationEntries_cons_iff] at h
    rcases h with ⟨s₁, s₂, t', rfl, _, _, _, _, _, _, _, hrest⟩
    have hlen := ih hrest
    simp only [List.length_cons]
    omega

/-- Every entry in `t` is a subset of `Finset.Icc 1 (m - 1)` when `IsImmacutationEntries m lam t`
holds. -/
theorem IsImmacutationEntries.subset_Icc {m : ℕ} {lam : List ℕ} {t : List (Finset ℕ)}
    (h : IsImmacutationEntries m lam t) {s : Finset ℕ} (hs : s ∈ t) :
    s ⊆ Finset.Icc 1 (m - 1) := by
  induction lam generalizing m t with
  | nil =>
    rw [isImmacutationEntries_nil_iff] at h
    subst h
    exact False.elim (List.not_mem_nil hs)
  | cons k rest ih =>
    rw [isImmacutationEntries_cons_iff] at h
    rcases h with ⟨s₁, s₂, t', rfl, _, hk, hs₁, _, hs₂, _, _, hrest⟩
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hs₁
    · rcases List.mem_cons.mp hs' with rfl | hs''
      · exact hs₂
      · exact (ih hrest hs'').trans (Finset.Icc_subset_Icc_right (by omega))

/-- Uniqueness of the immacutation class determined by `n` and the entry list `t`. -/
theorem immacutationClass_eq_of_entries_eq {n : ℕ} {lam₁ lam₂ : List ℕ} {t : List (Finset ℕ)}
    (he₁ : IsImmacutationEntries n lam₁ t) (he₂ : IsImmacutationEntries n lam₂ t) :
    lam₁ = lam₂ := by
  induction lam₁ generalizing n lam₂ t with
  | nil =>
    rw [isImmacutationEntries_nil_iff] at he₁
    subst he₁
    rcases lam₂ with _ | ⟨k₂, rest₂⟩
    · rfl
    · rw [isImmacutationEntries_cons_iff] at he₂
      rcases he₂ with ⟨s₁, s₂, t', hnil, _⟩
      exact False.elim ((List.cons_ne_nil s₁ (s₂ :: t')).symm hnil)
  | cons k₁ rest₁ ih =>
    rw [isImmacutationEntries_cons_iff] at he₁
    rcases he₁ with ⟨s₁, s₂, t', rfl, _, hk₁, _, hcard₁, _, _, _, hrest₁⟩
    rcases lam₂ with _ | ⟨k₂, rest₂⟩
    · rw [isImmacutationEntries_nil_iff] at he₂
      exact False.elim (List.cons_ne_nil s₁ (s₂ :: t') he₂)
    · rw [isImmacutationEntries_cons_iff] at he₂
      rcases he₂ with ⟨s₁', s₂', t'', heq, _, hk₂, _, hcard₂, _, _, _, hrest₂⟩
      injection heq with hs₁ heq'
      injection heq' with hs₂ ht'
      subst hs₁
      subst hs₂
      subst ht'
      have hk : k₁ = k₂ := by omega
      subst hk
      exact congrArg (k₁ :: ·) (ih hrest₁ hrest₂)

/-- Equivalence between the recursive definition `IsImmacutationClass n lam ∧
IsImmacutationEntries n lam t` and the literal indexed definition for positive orders $n$. -/
theorem isImmacutationEntries_iff_forall {n : ℕ} (hn : 0 < n) (lam : List ℕ)
    (t : List (Finset ℕ)) :
    IsImmacutationClass n lam ∧ IsImmacutationEntries n lam t ↔
      IsImmacutationClass n lam ∧
        ∃ (hlen : t.length = 2 * lam.length) (hlam : 0 < lam.length),
          t[0]'(by omega) ⊆ Finset.Icc 1 (n - 1) ∧
          (t[0]'(by omega)).card = n - 1 - lam[0] ∧
          t[1]'(by omega) ⊆ Finset.Icc 1 (n - 1) ∧
          (t[1]'(by omega)).card = n - 1 - lam[0] ∧
          ∀ (i : ℕ) (_hi1 : 1 ≤ i) (hi2 : i < lam.length),
            t[2 * i]'(by omega) ⊆ Finset.Icc 1 (lam[i - 1] - 1) ∧
            (t[2 * i]'(by omega)).card = lam[i - 1] - 1 - lam[i] ∧
            t[2 * i + 1]'(by omega) ⊆ Finset.Icc 1 (lam[i - 1] - 1) ∧
            (t[2 * i + 1]'(by omega)).card = lam[i - 1] - 1 - lam[i] := by
  induction lam generalizing n t with
  | nil =>
    constructor
    · rintro ⟨hc, _⟩
      exact False.elim (((isImmacutationClass_pos_iff hn []).mp hc).1 rfl)
    · rintro ⟨hc, _⟩
      exact False.elim (((isImmacutationClass_pos_iff hn []).mp hc).1 rfl)
  | cons k rest ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    constructor
    · rintro ⟨hc, he⟩
      refine ⟨hc, he.length_eq, Nat.succ_pos _, ?_⟩
      rw [isImmacutationClass_succ_cons_iff] at hc
      rw [isImmacutationEntries_cons_iff] at he
      rcases he with ⟨s₁, s₂, t', rfl, _, _, hs₁, hc₁, hs₂, hc₂, _, hrest⟩
      refine ⟨hs₁, hc₁, hs₂, hc₂, ?_⟩
      rcases rest with _ | ⟨k', rest'⟩
      · intro i hi1 hi2
        simp only [List.length_singleton] at hi2
        omega
      · have hkpos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          subst hk0'
          rw [isImmacutationClass_zero_iff] at hc
          exact List.cons_ne_nil k' rest' hc.2
        obtain ⟨_, _, _, ht'0, hc'0, ht'1, hc'1, hrest_all⟩ :=
          (ih hkpos t').mp ⟨hc.2, hrest⟩
        intro i hi1 hi2
        rcases eq_or_lt_of_le hi1 with rfl | hgt
        · exact ⟨ht'0, hc'0, ht'1, hc'1⟩
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hgt
          have hi_eq : i = r + 2 := by omega
          subst hi_eq
          have hsub := hrest_all (r + 1) (by omega) (by simpa using hi2)
          simpa [Nat.mul_add, Nat.add_assoc] using hsub
    · rintro ⟨hc, hlen, _, ht0, hc0, ht1, hc1, hall⟩
      refine ⟨hc, ?_⟩
      rw [isImmacutationClass_succ_cons_iff] at hc
      rcases t with _ | ⟨s₁, _ | ⟨s₂, t'⟩⟩
      · simp at hlen
      · simp only [List.length_cons, List.length_nil] at hlen
        omega
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ,
          Nat.add_one_sub_one] at ht0 hc0 ht1 hc1
        rw [isImmacutationEntries_cons_iff]
        refine ⟨s₁, s₂, t', rfl, Nat.succ_pos m, hc.1, ht0, hc0, ht1, hc1, ?_, ?_⟩
        · intro hnil
          subst hnil
          by_contra hk0
          have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          exact ((isImmacutationClass_pos_iff hkpos []).mp hc.2).1 rfl
        · rcases rest with _ | ⟨k', rest'⟩
          · have ht'nil : t' = [] := by
              rw [← List.length_eq_zero_iff]
              simp only [List.length_cons, List.length_nil] at hlen
              omega
            subst ht'nil
            trivial
          · have hkpos : 0 < k := by
              by_contra hk0
              have hk0' : k = 0 := by omega
              subst hk0'
              rw [isImmacutationClass_zero_iff] at hc
              exact List.cons_ne_nil k' rest' hc.2
            have ht'len : t'.length = 2 * (k' :: rest').length := by
              simp only [List.length_cons] at hlen ⊢
              omega
            refine ((ih hkpos t').mpr ⟨hc.2, ht'len, Nat.succ_pos _, ?_⟩).2
            have h1 := hall 1 (le_refl 1) (by simp)
            refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, ?_⟩
            intro j hj1 hj2
            obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
            have hj' := hall (r + 2) (by omega) (by simpa using hj2)
            simpa [Nat.mul_add, Nat.add_assoc] using hj'

/-- An order-$n$ immacutation, pairing its tuple of entry sets `entries` with its immacutation
class `immacutationClass` and proofs of `IsImmacutationClass` and `IsImmacutationEntries`. -/
structure Immacutation (n : ℕ) where
  /-- The tuple $(t_1, \dots, t_{2\ell(\lambda)})$ of subsets of $\{1, \dots, n - 1\}$. -/
  entries : List (Finset ℕ)
  /-- The strictly decreasing immacutation class $\lambda$ ending with $0$. -/
  immacutationClass : List ℕ
  /-- Proof that `immacutationClass` is a valid class of order $n$. -/
  class_valid : IsImmacutationClass n immacutationClass
  /-- Proof that `entries` satisfies the subset and cardinality constraints for `immacutationClass`
  at order $n$. -/
  entries_valid : IsImmacutationEntries n immacutationClass entries

namespace Immacutation

/-- Extensionality for `Immacutation n`: two order-$n$ immacutations with the same `entries` are
equal, since the immacutation class is uniquely determined by `n` and `entries`. -/
@[ext]
theorem ext {n : ℕ} {t₁ t₂ : Immacutation n} (h : t₁.entries = t₂.entries) : t₁ = t₂ := by
  rcases t₁ with ⟨e₁, c₁, hc₁, he₁⟩
  rcases t₂ with ⟨e₂, c₂, hc₂, he₂⟩
  dsimp only at h
  subst h
  have hc : c₁ = c₂ := immacutationClass_eq_of_entries_eq he₁ he₂
  subst hc
  rfl

/-- Decidable equality on `Immacutation n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (Immacutation n) :=
  fun t₁ t₂ ↦ decidable_of_iff (t₁.entries = t₂.entries) Immacutation.ext_iff.symm

/-- Length of `t.entries` equals `2 * t.immacutationClass.length`. -/
theorem entries_length {n : ℕ} (t : Immacutation n) :
    t.entries.length = 2 * t.immacutationClass.length :=
  t.entries_valid.length_eq

/-- Upper bound `t.entries.length ≤ 2 * n`. -/
theorem entries_length_le {n : ℕ} (t : Immacutation n) : t.entries.length ≤ 2 * n := by
  rw [t.entries_length]
  exact Nat.mul_le_mul_left 2 t.class_valid.length_le

/-- Every entry of `t : Immacutation n` is a subset of `Finset.Icc 1 (n - 1)`. -/
theorem mem_entries_subset_Icc_pred {n : ℕ} (t : Immacutation n) {s : Finset ℕ}
    (hs : s ∈ t.entries) : s ⊆ Finset.Icc 1 (n - 1) :=
  t.entries_valid.subset_Icc hs

/-- Every entry of `t : Immacutation n` is a subset of `Finset.Icc 1 n`. -/
theorem mem_entries_subset_Icc {n : ℕ} (t : Immacutation n) {s : Finset ℕ}
    (hs : s ∈ t.entries) : s ⊆ Finset.Icc 1 n :=
  (t.mem_entries_subset_Icc_pred hs).trans (Finset.Icc_subset_Icc_right (Nat.sub_le n 1))

private theorem encodeFintype_injective (n : ℕ) :
    Function.Injective (fun t : Immacutation n ↦
      (⟨t.entries.length, Nat.lt_succ_of_le t.entries_length_le⟩,
       fun i : Fin (2 * n) ↦
         if hi : i.1 < t.entries.length then
           (Finset.univ : Finset (Finset.Icc 1 n)).filter (fun x ↦ x.1 ∈ t.entries[i.1])
         else ∅) :
      Immacutation n → Fin (2 * n + 1) × (Fin (2 * n) → Finset (Finset.Icc 1 n))) := by
  intro t₁ t₂ h
  have hlen : t₁.entries.length = t₂.entries.length :=
    congrArg (fun p ↦ p.1.1) h
  have hfn : (fun i : Fin (2 * n) ↦
      if hi : i.1 < t₁.entries.length then
        (Finset.univ : Finset (Finset.Icc 1 n)).filter (fun x ↦ x.1 ∈ t₁.entries[i.1])
      else ∅) =
      (fun i : Fin (2 * n) ↦
        if hi : i.1 < t₂.entries.length then
          (Finset.univ : Finset (Finset.Icc 1 n)).filter (fun x ↦ x.1 ∈ t₂.entries[i.1])
        else ∅) :=
    congrArg Prod.snd h
  refine Immacutation.ext (List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_)
  have hi_bound : i < 2 * n := Nat.lt_of_lt_of_le hi₁ t₁.entries_length_le
  have hset := congrFun hfn ⟨i, hi_bound⟩
  simp only [hi₁, hi₂, ↓reduceDIte] at hset
  ext a
  have hsub₁ := t₁.mem_entries_subset_Icc (List.getElem_mem hi₁)
  have hsub₂ := t₂.mem_entries_subset_Icc (List.getElem_mem hi₂)
  constructor
  · intro ha
    have hmem : (⟨a, hsub₁ ha⟩ : Finset.Icc 1 n) ∈
        (Finset.univ : Finset (Finset.Icc 1 n)).filter (fun x ↦ x.1 ∈ t₁.entries[i]) := by
      simp [ha]
    rw [hset, Finset.mem_filter] at hmem
    exact hmem.2
  · intro ha
    have hmem : (⟨a, hsub₂ ha⟩ : Finset.Icc 1 n) ∈
        (Finset.univ : Finset (Finset.Icc 1 n)).filter (fun x ↦ x.1 ∈ t₂.entries[i]) := by
      simp [ha]
    rw [← hset, Finset.mem_filter] at hmem
    exact hmem.2

/-- Finite type instance on `Immacutation n`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (Immacutation n) :=
  Fintype.ofInjective
    (fun t : Immacutation n ↦
      (⟨t.entries.length, by exact Nat.lt_succ_of_le t.entries_length_le⟩,
       fun i : Fin (2 * n) ↦
         if hi : i.1 < t.entries.length then
           (Finset.univ : Finset (Finset.Icc 1 n)).filter (fun x ↦ x.1 ∈ t.entries[i.1])
         else ∅) :
      Immacutation n → Fin (2 * n + 1) × (Fin (2 * n) → Finset (Finset.Icc 1 n)))
    (by exact encodeFintype_injective n)

end Immacutation

/-- The unique immacutation of order $0$, with empty tuple of sets and empty class. -/
def emptyImmacutation : Immacutation 0 where
  entries := []
  immacutationClass := []
  class_valid := (isImmacutationClass_zero_iff []).mpr rfl
  entries_valid := trivial

/-- Order-$0$ immacutations form a unique singleton type. -/
instance instUniqueImmacutationZero : Unique (Immacutation 0) where
  default := emptyImmacutation
  uniq t := by
    apply Immacutation.ext
    have hc : t.immacutationClass = [] := (isImmacutationClass_zero_iff _).mp t.class_valid
    have he := t.entries_valid
    rw [hc, isImmacutationEntries_nil_iff] at he
    exact he

end ImmacutationDefs

/-! ### Index-shifting helpers between `Finset (Fin n)` and subsets of $\{1, \dots, n\}$ -/

section ShiftHelpers

/-- Shift a subset $S \subseteq \mathrm{Fin}\, n$ upwards by $1$ into `Finset ℕ`, obtaining a
subset of $\{1, \dots, n\}$. -/
def shiftUpFinset {n : ℕ} (S : Finset (Fin n)) : Finset ℕ :=
  S.image (fun x ↦ x.1 + 1)

/-- Definitional unfolding of `shiftUpFinset`. -/
theorem shiftUpFinset_def {n : ℕ} (S : Finset (Fin n)) :
    shiftUpFinset S = S.image (fun x ↦ x.1 + 1) :=
  rfl

/-- Shift a subset $U \subseteq \mathbb{N}$ downwards by $1$ into `Finset (Fin n)` by keeping
elements $x \in \mathrm{Fin}\, n$ with $x + 1 \in U$. -/
def shiftDownFinset (n : ℕ) (U : Finset ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun x ↦ x.1 + 1 ∈ U)

/-- Definitional unfolding of `shiftDownFinset`. -/
theorem shiftDownFinset_def (n : ℕ) (U : Finset ℕ) :
    shiftDownFinset n U = (Finset.univ : Finset (Fin n)).filter (fun x ↦ x.1 + 1 ∈ U) :=
  rfl

/-- Membership characterization for `shiftUpFinset`. -/
@[simp, grind =]
theorem mem_shiftUpFinset_iff {n : ℕ} (S : Finset (Fin n)) (a : ℕ) :
    a ∈ shiftUpFinset S ↔ ∃ x ∈ S, x.1 + 1 = a :=
  Finset.mem_image

/-- Membership characterization for `shiftDownFinset`. -/
@[simp, grind =]
theorem mem_shiftDownFinset_iff (n : ℕ) (U : Finset ℕ) (x : Fin n) :
    x ∈ shiftDownFinset n U ↔ x.1 + 1 ∈ U := by
  simp [shiftDownFinset]

/-- Shifting the empty subset upwards yields `∅`. -/
@[simp, grind =]
theorem shiftUpFinset_empty {n : ℕ} : shiftUpFinset (∅ : Finset (Fin n)) = ∅ :=
  rfl

/-- Shifting `∅` downwards yields `∅`. -/
@[simp, grind =]
theorem shiftDownFinset_empty (n : ℕ) : shiftDownFinset n ∅ = ∅ := by
  ext x
  simp

/-- Any upwards-shifted subset of `Fin n` lies in `Finset.Icc 1 n`. -/
theorem shiftUpFinset_subset_Icc {n : ℕ} (S : Finset (Fin n)) :
    shiftUpFinset S ⊆ Finset.Icc 1 n := by
  intro a ha
  rw [mem_shiftUpFinset_iff] at ha
  rcases ha with ⟨x, _, rfl⟩
  rw [Finset.mem_Icc]
  exact ⟨Nat.succ_pos x.1, x.2⟩

/-- `shiftUpFinset` preserves cardinality. -/
@[simp, grind =]
theorem card_shiftUpFinset {n : ℕ} (S : Finset (Fin n)) :
    (shiftUpFinset S).card = S.card := by
  refine Finset.card_image_of_injective S fun x y h ↦ ?_
  exact Fin.ext (Nat.succ.inj h)

/-- Roundtrip: shifting up then down recovers `S`. -/
@[simp, grind =]
theorem shiftDownFinset_shiftUpFinset {n : ℕ} (S : Finset (Fin n)) :
    shiftDownFinset n (shiftUpFinset S) = S := by
  ext x
  rw [mem_shiftDownFinset_iff, mem_shiftUpFinset_iff]
  exact ⟨fun ⟨y, hy, h⟩ ↦ by rwa [← Fin.ext (Nat.succ.inj h)], fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Roundtrip: shifting down then up recovers `U` whenever `U ⊆ Finset.Icc 1 n`. -/
theorem shiftUpFinset_shiftDownFinset {n : ℕ} {U : Finset ℕ} (hU : U ⊆ Finset.Icc 1 n) :
    shiftUpFinset (shiftDownFinset n U) = U := by
  ext a
  rw [mem_shiftUpFinset_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_shiftDownFinset_iff n U x).mp hx
  · intro ha
    have haIcc := Finset.mem_Icc.mp (hU ha)
    let x : Fin n := ⟨a - 1, by omega⟩
    have hx1 : x.1 + 1 = a := by dsimp only [x]; omega
    exact ⟨x, (mem_shiftDownFinset_iff n U x).mpr (by rwa [hx1]), hx1⟩

/-- `shiftDownFinset` preserves cardinality whenever `U ⊆ Finset.Icc 1 n`. -/
theorem card_shiftDownFinset {n : ℕ} {U : Finset ℕ} (hU : U ⊆ Finset.Icc 1 n) :
    (shiftDownFinset n U).card = U.card := by
  rw [← card_shiftUpFinset, shiftUpFinset_shiftDownFinset hU]

end ShiftHelpers

/-! ### Recursive decomposition of order-$(n + 1)$ immacutations and enumeration by $a(n)$ -/

section Enumeration

/-- Step domain for order-$(n + 1)$ immacutations: a size $k \le n$, two $(n - k)$-element subsets
$S_1, S_2 \subseteq \mathrm{Fin}\, n$, and an immacutation of order $k$. -/
abbrev ImmacutationStepDom (n : ℕ) : Type :=
  (k : Fin (n + 1)) ×
    {S₁ : Finset (Fin n) // S₁.card = n - k.1} ×
    {S₂ : Finset (Fin n) // S₂.card = n - k.1} ×
    Immacutation k.1

private theorem immacutation_succ_uncons {n : ℕ} (u : Immacutation (n + 1)) :
    u.immacutationClass ≠ [] ∧
      u.immacutationClass.getD 0 0 ≤ n ∧
      IsImmacutationClass (u.immacutationClass.getD 0 0) u.immacutationClass.tail ∧
      2 ≤ u.entries.length ∧
      u.entries.getD 0 ∅ ⊆ Finset.Icc 1 n ∧
      (u.entries.getD 0 ∅).card = n - u.immacutationClass.getD 0 0 ∧
      u.entries.getD 1 ∅ ⊆ Finset.Icc 1 n ∧
      (u.entries.getD 1 ∅).card = n - u.immacutationClass.getD 0 0 ∧
      IsImmacutationEntries (u.immacutationClass.getD 0 0) u.immacutationClass.tail
        (u.entries.drop 2) ∧
      u.entries = u.entries.getD 0 ∅ :: u.entries.getD 1 ∅ :: u.entries.drop 2 := by
  have hc := u.class_valid
  have he := u.entries_valid
  have hne : u.immacutationClass ≠ [] :=
    ((isImmacutationClass_pos_iff (Nat.succ_pos n) _).mp hc).1
  obtain ⟨k, lam, hlam⟩ := List.exists_cons_of_ne_nil hne
  rw [hlam, isImmacutationClass_succ_cons_iff] at hc
  rw [hlam, isImmacutationEntries_cons_iff] at he
  rcases he with ⟨s₁, s₂, t', ht, _, _, hs₁, hc₁, hs₂, hc₂, _, ht'⟩
  have hget0 : u.immacutationClass.getD 0 0 = k := by rw [hlam]; rfl
  have htail : u.immacutationClass.tail = lam := by rw [hlam]; rfl
  have he0 : u.entries.getD 0 ∅ = s₁ := by rw [ht]; rfl
  have he1 : u.entries.getD 1 ∅ = s₂ := by rw [ht]; rfl
  have hdrop : u.entries.drop 2 = t' := by rw [ht]; rfl
  rw [hget0, htail, he0, he1, hdrop]
  refine ⟨hne, hc.1, hc.2, ?_, hs₁, hc₁, hs₂, hc₂, ht', ht⟩
  rw [ht]
  simp

/-- Explicit bijection between `ImmacutationStepDom n` and `Immacutation (n + 1)`, prepending the
shifted sets $(S_1, S_2)$ and class head $k$. -/
def immacutationStepEquiv (n : ℕ) : ImmacutationStepDom n ≃ Immacutation (n + 1) where
  toFun x :=
    { entries := shiftUpFinset x.2.1.1 :: shiftUpFinset x.2.2.1.1 :: x.2.2.2.entries
      immacutationClass := x.1.1 :: x.2.2.2.immacutationClass
      class_valid := by
        exact (isImmacutationClass_succ_cons_iff n x.1.1 x.2.2.2.immacutationClass).mpr
          ⟨Nat.lt_succ_iff.mp x.1.2, x.2.2.2.class_valid⟩
      entries_valid := by
        rw [isImmacutationEntries_cons_iff]
        refine ⟨shiftUpFinset x.2.1.1, shiftUpFinset x.2.2.1.1, x.2.2.2.entries, rfl,
          Nat.succ_pos n, Nat.lt_succ_iff.mp x.1.2,
          shiftUpFinset_subset_Icc _, by rw [card_shiftUpFinset, x.2.1.2]; omega,
          shiftUpFinset_subset_Icc _, by rw [card_shiftUpFinset, x.2.2.1.2]; omega,
          ?_, x.2.2.2.entries_valid⟩
        intro hnil
        by_contra hk0
        have hkpos : 0 < x.1.1 := Nat.pos_of_ne_zero hk0
        exact ((isImmacutationClass_pos_iff hkpos _).mp x.2.2.2.class_valid).1 hnil }
  invFun u :=
    ⟨⟨u.immacutationClass.getD 0 0, by exact Nat.lt_succ_iff.mpr (immacutation_succ_uncons u).2.1⟩,
     ⟨shiftDownFinset n (u.entries.getD 0 ∅), by
       have hu := immacutation_succ_uncons u
       rw [card_shiftDownFinset hu.2.2.2.2.1, hu.2.2.2.2.2.1]⟩,
     ⟨shiftDownFinset n (u.entries.getD 1 ∅), by
       have hu := immacutation_succ_uncons u
       rw [card_shiftDownFinset hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.1]⟩,
     { entries := u.entries.drop 2
       immacutationClass := u.immacutationClass.tail
       class_valid := by exact (immacutation_succ_uncons u).2.2.1
       entries_valid := by exact (immacutation_succ_uncons u).2.2.2.2.2.2.2.2.1 }⟩
  left_inv x := by
    rcases x with ⟨k, S₁, S₂, t⟩
    refine Sigma.ext (Fin.ext rfl) (heq_of_eq ?_)
    dsimp only
    ext : 1
    · exact Subtype.ext (shiftDownFinset_shiftUpFinset S₁.1)
    · ext : 1
      · exact Subtype.ext (shiftDownFinset_shiftUpFinset S₂.1)
      · exact Immacutation.ext rfl
  right_inv u := by
    have hu := immacutation_succ_uncons u
    apply Immacutation.ext
    dsimp only
    rw [shiftUpFinset_shiftDownFinset hu.2.2.2.2.1,
      shiftUpFinset_shiftDownFinset hu.2.2.2.2.2.2.1, ← hu.2.2.2.2.2.2.2.2.2]

/-- Forward evaluation of `immacutationStepEquiv`. -/
@[simp, grind =]
theorem immacutationStepEquiv_apply (n : ℕ) (k : Fin (n + 1))
    (S₁ : {S : Finset (Fin n) // S.card = n - k.1})
    (S₂ : {S : Finset (Fin n) // S.card = n - k.1})
    (t : Immacutation k.1) :
    (immacutationStepEquiv n ⟨k, S₁, S₂, t⟩).entries =
      shiftUpFinset S₁.1 :: shiftUpFinset S₂.1 :: t.entries :=
  rfl

/-- Class component of `immacutationStepEquiv`. -/
@[simp, grind =]
theorem immacutationStepEquiv_class (n : ℕ) (k : Fin (n + 1))
    (S₁ : {S : Finset (Fin n) // S.card = n - k.1})
    (S₂ : {S : Finset (Fin n) // S.card = n - k.1})
    (t : Immacutation k.1) :
    (immacutationStepEquiv n ⟨k, S₁, S₂, t⟩).immacutationClass =
      k.1 :: t.immacutationClass :=
  rfl

/-- Inverse evaluation of `immacutationStepEquiv`. -/
@[simp, grind =]
theorem immacutationStepEquiv_symm_apply (n : ℕ) (u : Immacutation (n + 1)) :
    (immacutationStepEquiv n).symm u =
      ⟨⟨u.immacutationClass.getD 0 0, by
        exact Nat.lt_succ_iff.mpr (immacutation_succ_uncons u).2.1⟩,
       ⟨shiftDownFinset n (u.entries.getD 0 ∅), by
         have hu := immacutation_succ_uncons u
         rw [card_shiftDownFinset hu.2.2.2.2.1, hu.2.2.2.2.2.1]⟩,
       ⟨shiftDownFinset n (u.entries.getD 1 ∅), by
         have hu := immacutation_succ_uncons u
         rw [card_shiftDownFinset hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.1]⟩,
       { entries := u.entries.drop 2
         immacutationClass := u.immacutationClass.tail
         class_valid := by exact (immacutation_succ_uncons u).2.2.1
         entries_valid := by exact (immacutation_succ_uncons u).2.2.2.2.2.2.2.2.1 }⟩ :=
  rfl

/-- Recurrence for the number of order-$(n + 1)$ immacutations:
$\lvert \mathcal{C}_{n+1} \rvert = \sum_{k=0}^n \binom{n}{k}^2 \lvert \mathcal{C}_k \rvert$. -/
theorem card_immacutation_succ (n : ℕ) :
    Fintype.card (Immacutation (n + 1)) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 * Fintype.card (Immacutation k) := by
  rw [← Fintype.card_congr (immacutationStepEquiv n), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦
      Fintype.card ({S₁ : Finset (Fin n) // S₁.card = n - k} ×
        {S₂ : Finset (Fin n) // S₂.card = n - k} × Immacutation k))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin,
    ← mul_assoc, ← sq, Nat.choose_symm hk']

/-- The number of order-$n$ immacutations equals $a(n)$ for every $n \in \mathbb{N}$. -/
theorem card_immacutation (n : ℕ) : Fintype.card (Immacutation n) = aSeq n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [Fintype.card_unique, aSeq_zero]
    | succ m =>
      rw [card_immacutation_succ, aSeq_succ]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ih k (Finset.mem_range.mp hk)]

/-- Positivity-guarded enumeration of immacutations: for positive integers $n$, the number of
order-$n$ immacutations equals $a(n)$. -/
theorem card_immacutation_pos {n : ℕ} (_hn : 0 < n) :
    Fintype.card (Immacutation n) = aSeq n :=
  card_immacutation n

end Enumeration

/-! ### Recursive peeling map $f : \mathcal{B}_n \to \mathcal{C}_n$ and bijection theorem -/

section PeelingBijection

/-- The recursive peeling map $f : \mathcal{B}_n \to \mathcal{C}_n$ taking a pair $(T_1, T_2)$ of
standard immaculate tableaux of the same shape $\alpha \vDash n$ to an order-$n$ immacutation by
repeatedly recording the upwards-shifted first-row right subsets and truncating the first row. -/
noncomputable def tableauPairToImmacutation : ∀ {n : ℕ}, SITPair n → Immacutation n
  | 0, _ => emptyImmacutation
  | n + 1, ⟨α, T₁, T₂⟩ =>
    immacutationStepEquiv n
      ⟨⟨n + 1 - α.blocks.getD 0 0, by have := getD_zero_pos α; omega⟩,
       ⟨firstRowRightSubset T₁, by
         rw [card_firstRowRightSubset]
         dsimp only
         have h1 := getD_zero_pos α
         have h2 := getD_zero_le α
         omega⟩,
       ⟨firstRowRightSubset T₂, by
         rw [card_firstRowRightSubset]
         dsimp only
         have h1 := getD_zero_pos α
         have h2 := getD_zero_le α
         omega⟩,
       tableauPairToImmacutation
         ⟨tailComposition α, truncateFirstRow T₁, truncateFirstRow T₂⟩⟩
termination_by n => n
decreasing_by
  have := getD_zero_pos α
  omega

/-- Base case of `tableauPairToImmacutation` at order $0$. -/
@[simp]
theorem tableauPairToImmacutation_zero (p : SITPair 0) :
    tableauPairToImmacutation p = emptyImmacutation := by
  rw [tableauPairToImmacutation]

/-- Recursive unfolding of `tableauPairToImmacutation` at order $n + 1$. -/
theorem tableauPairToImmacutation_succ (n : ℕ) (α : Composition (n + 1))
    (T₁ T₂ : StandardImmaculateTableau α) :
    tableauPairToImmacutation ⟨α, T₁, T₂⟩ =
      immacutationStepEquiv n
        ⟨⟨n + 1 - α.blocks.getD 0 0, by have := getD_zero_pos α; omega⟩,
         ⟨firstRowRightSubset T₁, by
           rw [card_firstRowRightSubset]
           dsimp only
           have h1 := getD_zero_pos α
           have h2 := getD_zero_le α
           omega⟩,
         ⟨firstRowRightSubset T₂, by
           rw [card_firstRowRightSubset]
           dsimp only
           have h1 := getD_zero_pos α
           have h2 := getD_zero_le α
           omega⟩,
         tableauPairToImmacutation
           ⟨tailComposition α, truncateFirstRow T₁, truncateFirstRow T₂⟩⟩ := by
  rw [tableauPairToImmacutation]

/-- Entry list of `tableauPairToImmacutation` at order $n + 1$, matching the recursive peeling
construction. -/
theorem tableauPairToImmacutation_succ_entries (n : ℕ) (α : Composition (n + 1))
    (T₁ T₂ : StandardImmaculateTableau α) :
    (tableauPairToImmacutation ⟨α, T₁, T₂⟩).entries =
      shiftUpFinset (firstRowRightSubset T₁) ::
        shiftUpFinset (firstRowRightSubset T₂) ::
        (tableauPairToImmacutation
          ⟨tailComposition α, truncateFirstRow T₁, truncateFirstRow T₂⟩).entries := by
  rw [tableauPairToImmacutation_succ, immacutationStepEquiv_apply]

/-- Class of `tableauPairToImmacutation` at order $n + 1$. -/
theorem tableauPairToImmacutation_succ_class (n : ℕ) (α : Composition (n + 1))
    (T₁ T₂ : StandardImmaculateTableau α) :
    (tableauPairToImmacutation ⟨α, T₁, T₂⟩).immacutationClass =
      (n + 1 - α.blocks.getD 0 0) ::
        (tableauPairToImmacutation
          ⟨tailComposition α, truncateFirstRow T₁, truncateFirstRow T₂⟩).immacutationClass := by
  rw [tableauPairToImmacutation_succ, immacutationStepEquiv_class]

/-- Order-$0$ tableau pairs form a unique singleton type. -/
noncomputable scoped instance instUniqueSITPairZero : Unique (SITPair 0) where
  default := ⟨Composition.ones 0, default, default⟩
  uniq p := by
    rcases p with ⟨α, T₁, T₂⟩
    have hα : α = Composition.ones 0 := Composition.ext (by simp)
    subst hα
    exact congrArg (fun x ↦ (⟨Composition.ones 0, x⟩ : SITPair 0))
      (Subsingleton.elim (T₁, T₂) (default, default))

/-- Explicit equivalence $\mathcal{B}_n \simeq \mathcal{C}_n$ built inductively from `varphiEquiv`
and `immacutationStepEquiv`. -/
noncomputable def tableauPairEquivImmacutation : ∀ n : ℕ, SITPair n ≃ Immacutation n
  | 0 =>
    { toFun := fun _ ↦ emptyImmacutation
      invFun := fun _ ↦ default
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  | n + 1 =>
    let stepDomEquiv : DomainA n ≃ ImmacutationStepDom n :=
      Equiv.sigmaCongrRight fun k ↦
        Equiv.prodCongrRight fun _ ↦
          Equiv.prodCongrRight fun _ ↦
            tableauPairEquivImmacutation k.1
    (varphiEquiv n).symm.trans (stepDomEquiv.trans (immacutationStepEquiv n))
termination_by n => n

/-- The equivalence `tableauPairEquivImmacutation n` agrees pointwise with the peeling map
`tableauPairToImmacutation`. -/
theorem tableauPairEquivImmacutation_apply (n : ℕ) (p : SITPair n) :
    tableauPairEquivImmacutation n p = tableauPairToImmacutation p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [tableauPairToImmacutation_zero]
      exact Subsingleton.elim _ _
    | succ m =>
      rcases p with ⟨α, T₁, T₂⟩
      rw [tableauPairEquivImmacutation]
      dsimp only [Equiv.trans_apply]
      rw [varphiEquiv_symm_apply]
      dsimp only [Equiv.sigmaCongrRight, Equiv.prodCongrRight, Equiv.coe_fn_mk]
      have hk : m + 1 - α.blocks.getD 0 0 < m + 1 := by
        have := getD_zero_pos α
        omega
      rw [ih (m + 1 - α.blocks.getD 0 0) hk
          ⟨tailComposition α, truncateFirstRow T₁, truncateFirstRow T₂⟩,
        tableauPairToImmacutation_succ]

/-- The peeling map `tableauPairToImmacutation` is a bijection from $\mathcal{B}_n$ to
$\mathcal{C}_n$ for every $n \in \mathbb{N}$. -/
theorem tableauPairToImmacutation_bijective (n : ℕ) :
    Function.Bijective (tableauPairToImmacutation (n := n)) := by
  have hfun : (tableauPairToImmacutation (n := n)) = tableauPairEquivImmacutation n :=
    funext fun p ↦ (tableauPairEquivImmacutation_apply n p).symm
  rw [hfun]
  exact (tableauPairEquivImmacutation n).bijective

/-- Frobenius--Young-type identity for immacutations:
$\lvert \mathcal{C}_n \rvert = \sum_{\alpha \vDash n} (g^\alpha)^2$. -/
theorem card_immacutation_eq_sum_sq_immaculateCount (n : ℕ) :
    Fintype.card (Immacutation n) = ∑ α : Composition n, immaculateCount α ^ 2 := by
  rw [← Fintype.card_congr (tableauPairEquivImmacutation n), card_sitPair]

end PeelingBijection

/-! ### Worked examples from the paper -/

section Examples

/-- The order-$4$ immacutation $(\varnothing, \varnothing, \varnothing, \varnothing, \{1\}, \{1\})$
of class $(3, 2, 0)$. -/
def immacutationFour320 : Immacutation 4 where
  entries := [∅, ∅, ∅, ∅, {1}, {1}]
  immacutationClass := [3, 2, 0]
  class_valid := by decide
  entries_valid := by decide

/-- Entries of `immacutationFour320`. -/
theorem immacutationFour320_entries :
    immacutationFour320.entries = [∅, ∅, ∅, ∅, {1}, {1}] :=
  rfl

/-- Class of `immacutationFour320`. -/
theorem immacutationFour320_class :
    immacutationFour320.immacutationClass = [3, 2, 0] :=
  rfl

/-- The unique order-$4$ immacutation of class $(3, 2, 1, 0)$, consisting of eight empty sets. -/
def immacutationFour3210 : Immacutation 4 where
  entries := [∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅]
  immacutationClass := [3, 2, 1, 0]
  class_valid := by decide
  entries_valid := by decide

/-- Every order-$4$ immacutation of class $(3, 2, 1, 0)$ equals `immacutationFour3210`. -/
theorem immacutationFour3210_unique (t : Immacutation 4)
    (h : t.immacutationClass = [3, 2, 1, 0]) :
    t = immacutationFour3210 := by
  have he := t.entries_valid
  rw [h, isImmacutationEntries_cons_iff] at he
  rcases he with ⟨s₁, s₂, t₁, heq₁, _, _, _, hc₁, _, hc₂, _, he₁⟩
  rw [isImmacutationEntries_cons_iff] at he₁
  rcases he₁ with ⟨s₃, s₄, t₂, heq₂, _, _, _, hc₃, _, hc₄, _, he₂⟩
  rw [isImmacutationEntries_cons_iff] at he₂
  rcases he₂ with ⟨s₅, s₆, t₃, heq₃, _, _, _, hc₅, _, hc₆, _, he₃⟩
  rw [isImmacutationEntries_cons_iff] at he₃
  rcases he₃ with ⟨s₇, s₈, t₄, heq₄, _, _, _, hc₇, _, hc₈, _, he₄⟩
  rw [isImmacutationEntries_nil_iff] at he₄
  subst he₄
  rw [Finset.card_eq_zero.mp hc₁, Finset.card_eq_zero.mp hc₂] at heq₁
  rw [Finset.card_eq_zero.mp hc₃, Finset.card_eq_zero.mp hc₄] at heq₂
  rw [Finset.card_eq_zero.mp hc₅, Finset.card_eq_zero.mp hc₆] at heq₃
  rw [Finset.card_eq_zero.mp hc₇, Finset.card_eq_zero.mp hc₈] at heq₄
  subst heq₄
  subst heq₃
  subst heq₂
  exact Immacutation.ext heq₁

/-- The order-$4$ immacutation $(\varnothing, \varnothing, \{1\}, \{1\}, \varnothing, \varnothing)$
of class $(3, 1, 0)$. -/
def immacutationFour310_11 : Immacutation 4 where
  entries := [∅, ∅, {1}, {1}, ∅, ∅]
  immacutationClass := [3, 1, 0]
  class_valid := by decide
  entries_valid := by decide

/-- The order-$4$ immacutation $(\varnothing, \varnothing, \{1\}, \{2\}, \varnothing, \varnothing)$
of class $(3, 1, 0)$. -/
def immacutationFour310_12 : Immacutation 4 where
  entries := [∅, ∅, {1}, {2}, ∅, ∅]
  immacutationClass := [3, 1, 0]
  class_valid := by decide
  entries_valid := by decide

/-- The order-$4$ immacutation $(\varnothing, \varnothing, \{2\}, \{1\}, \varnothing, \varnothing)$
of class $(3, 1, 0)$. -/
def immacutationFour310_21 : Immacutation 4 where
  entries := [∅, ∅, {2}, {1}, ∅, ∅]
  immacutationClass := [3, 1, 0]
  class_valid := by decide
  entries_valid := by decide

/-- The order-$4$ immacutation $(\varnothing, \varnothing, \{2\}, \{2\}, \varnothing, \varnothing)$
of class $(3, 1, 0)$. -/
def immacutationFour310_22 : Immacutation 4 where
  entries := [∅, ∅, {2}, {2}, ∅, ∅]
  immacutationClass := [3, 1, 0]
  class_valid := by decide
  entries_valid := by decide

private lemma singleton_subset_Icc_one_two {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 2) (hc : s.card = 1) : s = {1} ∨ s = {2} := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
  have ha := Finset.mem_Icc.mp (hs (Finset.mem_singleton_self a))
  have ha12 : a = 1 ∨ a = 2 := by omega
  rcases ha12 with rfl | rfl
  · left; rfl
  · right; rfl

/-- Complete classification of order-$4$ immacutations of class $(3, 1, 0)$: there are exactly the
four immacutations `immacutationFour310_11`, `immacutationFour310_12`, `immacutationFour310_21`,
and `immacutationFour310_22`. -/
theorem immacutationFour310_classification (t : Immacutation 4)
    (h : t.immacutationClass = [3, 1, 0]) :
    t = immacutationFour310_11 ∨ t = immacutationFour310_12 ∨
      t = immacutationFour310_21 ∨ t = immacutationFour310_22 := by
  have he := t.entries_valid
  rw [h, isImmacutationEntries_cons_iff] at he
  rcases he with ⟨s₁, s₂, t₁, heq₁, _, _, _, hc₁, _, hc₂, _, he₁⟩
  rw [isImmacutationEntries_cons_iff] at he₁
  rcases he₁ with ⟨s₃, s₄, t₂, heq₂, _, _, hs₃, hc₃, hs₄, hc₄, _, he₂⟩
  rw [isImmacutationEntries_cons_iff] at he₂
  rcases he₂ with ⟨s₅, s₆, t₃, heq₃, _, _, _, hc₅, _, hc₆, _, he₃⟩
  rw [isImmacutationEntries_nil_iff] at he₃
  subst he₃
  rw [Finset.card_eq_zero.mp hc₁, Finset.card_eq_zero.mp hc₂] at heq₁
  rw [Finset.card_eq_zero.mp hc₅, Finset.card_eq_zero.mp hc₆] at heq₃
  subst heq₃
  subst heq₂
  rcases singleton_subset_Icc_one_two hs₃ hc₃ with rfl | rfl <;>
    rcases singleton_subset_Icc_one_two hs₄ hc₄ with rfl | rfl
  · left; exact Immacutation.ext heq₁
  · right; left; exact Immacutation.ext heq₁
  · right; right; left; exact Immacutation.ext heq₁
  · right; right; right; exact Immacutation.ext heq₁

/-- Total count of order-$4$ immacutations: $\lvert \mathcal{C}_4 \rvert = a(4) = 35$. -/
theorem card_immacutation_four : Fintype.card (Immacutation 4) = 35 := by
  rw [card_immacutation 4]
  have h := congrArg (fun l : List ℕ ↦ l.getD 4 0) aSeq_values
  simpa using h

/-- The composition $(1, 2, 1, 2) \vDash 6$. -/
def exampleComp1212 : Composition 6 :=
  ⟨[1, 2, 1, 2], by decide, rfl⟩

/-- The left standard immaculate tableau of shape $(1, 2, 1, 2)$ in the $n = 6$ peeling example
(1-indexed rows bottom-to-top: `[1]`, `[2, 6]`, `[3]`, `[4, 5]`). -/
def exampleLeftSit6 : StandardImmaculateTableau exampleComp1212 where
  toFun p :=
    match p.1 with
    | (0, 0) => 0
    | (1, 0) => 1
    | (1, 1) => 5
    | (2, 0) => 2
    | (3, 0) => 3
    | _ => 4
  bijective' := by decide
  row_strictMono' := by decide
  firstCol_strictMono' := by decide

/-- The right standard immaculate tableau of shape $(1, 2, 1, 2)$ in the $n = 6$ peeling example
(1-indexed rows bottom-to-top: `[1]`, `[2, 4]`, `[3]`, `[5, 6]`). -/
def exampleRightSit6 : StandardImmaculateTableau exampleComp1212 where
  toFun p :=
    match p.1 with
    | (0, 0) => 0
    | (1, 0) => 1
    | (1, 1) => 3
    | (2, 0) => 2
    | (3, 0) => 4
    | _ => 5
  bijective' := by decide
  row_strictMono' := by decide
  firstCol_strictMono' := by decide

private lemma orderEmbOfFin_eq_fun {n k : ℕ} {s : Finset (Fin n)} (h : s.card = k)
    (f : Fin k → Fin n) (hfs : ∀ x, f x ∈ s) (hmono : StrictMono f) (x : Fin k) :
    s.orderEmbOfFin h x = f x :=
  (congrFun (Finset.orderEmbOfFin_unique h hfs hmono) x).symm

private lemma tableauPairToImmacutation_congr {m n : ℕ} (hm : m = n)
    {α : Composition m} {β : Composition n} (hα : α.blocks = β.blocks)
    {T₁ T₂ : StandardImmaculateTableau α} {U₁ U₂ : StandardImmaculateTableau β}
    (h₁ : ∀ (i j : ℕ) (hT : (i, j) ∈ α.compDiagram) (hU : (i, j) ∈ β.compDiagram),
      (T₁ ⟨(i, j), hT⟩ : ℕ) = (U₁ ⟨(i, j), hU⟩ : ℕ))
    (h₂ : ∀ (i j : ℕ) (hT : (i, j) ∈ α.compDiagram) (hU : (i, j) ∈ β.compDiagram),
      (T₂ ⟨(i, j), hT⟩ : ℕ) = (U₂ ⟨(i, j), hU⟩ : ℕ)) :
    (tableauPairToImmacutation ⟨α, T₁, T₂⟩).entries =
      (tableauPairToImmacutation ⟨β, U₁, U₂⟩).entries ∧
    (tableauPairToImmacutation ⟨α, T₁, T₂⟩).immacutationClass =
      (tableauPairToImmacutation ⟨β, U₁, U₂⟩).immacutationClass := by
  subst hm
  have hα' : α = β := Composition.ext hα
  subst hα'
  have hT₁ : T₁ = U₁ := by
    ext ⟨⟨i, j⟩, hp⟩
    exact h₁ i j hp hp
  have hT₂ : T₂ = U₂ := by
    ext ⟨⟨i, j⟩, hp⟩
    exact h₂ i j hp hp
  subst hT₁
  subst hT₂
  exact ⟨rfl, rfl⟩

private lemma tableauPairToImmacutation_zero_of_eq {m : ℕ} (hm : m = 0) (p : SITPair m) :
    (tableauPairToImmacutation p).entries = [] ∧
    (tableauPairToImmacutation p).immacutationClass = [] := by
  subst hm
  rw [tableauPairToImmacutation_zero]
  exact ⟨rfl, rfl⟩

private lemma firstRowRightSubset_eq_empty_of_one {n : ℕ} {α : Composition (n + 1)}
    (hrow0 : α.blocks.getD 0 0 = 1) (T : StandardImmaculateTableau α) :
    firstRowRightSubset T = ∅ := by
  ext x
  rw [mem_firstRowRightSubset_iff]
  refine ⟨?_, fun h ↦ False.elim (Finset.notMem_empty x h)⟩
  rintro ⟨j, hj, _⟩
  have hj' := ((α.mem_compDiagram_iff (0, j + 1)).mp hj).2
  dsimp only at hj'
  omega

private lemma firstRowRightSubset_eq_singleton_of_two {n : ℕ} {α : Composition (n + 1)}
    (_hrow0 : α.blocks.getD 0 0 = 2) (T : StandardImmaculateTableau α)
    (h01 : (0, 1) ∈ α.compDiagram) {v : Fin n} (hv : T ⟨(0, 1), h01⟩ = v.succ) :
    firstRowRightSubset T = {v} := by
  ext x
  rw [mem_firstRowRightSubset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, hT⟩
    have hj' := ((α.mem_compDiagram_iff (0, j + 1)).mp hj).2
    dsimp only at hj'
    have hj0 : j = 0 := by omega
    subst hj0
    exact Fin.succ_inj.mp (hT.symm.trans hv)
  · rintro rfl
    exact ⟨0, h01, hv⟩

private lemma truncateFirstRow_val_eq_of_emb {n k : ℕ} {α : Composition (n + 1)}
    (T : StandardImmaculateTableau α) (hk : n + 1 - α.blocks.getD 0 0 = k)
    (f : Fin k → Fin n)
    (hfs : ∀ x, f x ∈ Finset.univ \ firstRowRightSubset T)
    (hmono : StrictMono f)
    {i j : ℕ} (hp : (i, j) ∈ (tailComposition α).compDiagram)
    (hp' : (i + 1, j) ∈ α.compDiagram)
    {v : Fin k} (hv : (f v).succ = T ⟨(i + 1, j), hp'⟩) :
    (truncateFirstRow T ⟨(i, j), hp⟩ : ℕ) = v.1 := by
  subst hk
  have heq := orderEmbOfFin_truncateFirstRow_succ T hp hp'
  rw [orderEmbOfFin_eq_fun (card_univ_sdiff_firstRowRightSubset T) f hfs hmono] at heq
  have hinj : f (truncateFirstRow T ⟨(i, j), hp⟩) = f v := Fin.succ_inj.mp (heq.trans hv.symm)
  exact congrArg Fin.val (hmono.injective hinj)

private lemma mem_comp12_cases {i j : ℕ}
    (hp : (i, j) ∈ (⟨[1, 2], by decide, rfl⟩ : Composition 3).compDiagram) :
    (i, j) = (0, 0) ∨ (i, j) = (1, 0) ∨ (i, j) = (1, 1) := by
  rw [Composition.mem_compDiagram_iff] at hp
  rcases hp with ⟨hi, hj⟩
  change i < 2 at hi
  rcases i with _ | _ | i
  · change j < 1 at hj
    rcases j with _ | j
    · left; rfl
    · omega
  · change j < 2 at hj
    rcases j with _ | _ | j
    · right; left; rfl
    · right; right; rfl
    · omega
  · omega

private lemma mem_compTwoOneTwo_cases {i j : ℕ} (hp : (i, j) ∈ compTwoOneTwo.compDiagram) :
    (i, j) = (0, 0) ∨ (i, j) = (0, 1) ∨ (i, j) = (1, 0) ∨
      (i, j) = (2, 0) ∨ (i, j) = (2, 1) := by
  have hlen : compTwoOneTwo.length = 3 := rfl
  have hb0 : compTwoOneTwo.blocks.getD 0 0 = 2 := rfl
  have hb1 : compTwoOneTwo.blocks.getD 1 0 = 1 := rfl
  have hb2 : compTwoOneTwo.blocks.getD 2 0 = 2 := rfl
  rw [Composition.mem_compDiagram_iff] at hp
  rcases hp with ⟨hi, hj⟩
  rw [hlen] at hi
  rcases i with _ | _ | _ | i
  · rw [hb0] at hj
    rcases j with _ | _ | j <;> (first | left; rfl | right; left; rfl | omega)
  · rw [hb1] at hj
    rcases j with _ | j <;> (first | right; right; left; rfl | omega)
  · rw [hb2] at hj
    rcases j with _ | _ | j <;>
      (first | right; right; right; left; rfl | right; right; right; right; rfl | omega)
  · omega

/-- Evaluation of `tableauPairToImmacutation` on the $n = 6$ pair of shape $(1, 2, 1, 2)$,
yielding the immacutation $(\varnothing, \varnothing, \{4\}, \{2\}, \varnothing, \varnothing,
\{1\}, \{1\})$ of class $(5, 3, 2, 0)$. -/
theorem tableauPairToImmacutation_example6 :
    (tableauPairToImmacutation ⟨exampleComp1212, exampleLeftSit6, exampleRightSit6⟩).entries =
      [∅, ∅, {4}, {2}, ∅, ∅, {1}, {1}] ∧
    (tableauPairToImmacutation
        ⟨exampleComp1212, exampleLeftSit6, exampleRightSit6⟩).immacutationClass =
      [5, 3, 2, 0] := by
  let β₃ : Composition 3 := ⟨[1, 2], by decide, rfl⟩
  let β₂ : Composition 2 := Composition.single 2 (by decide)
  have hR6L : firstRowRightSubset exampleLeftSit6 = ∅ :=
    firstRowRightSubset_eq_empty_of_one rfl exampleLeftSit6
  have hR6R : firstRowRightSubset exampleRightSit6 = ∅ :=
    firstRowRightSubset_eq_empty_of_one rfl exampleRightSit6
  have hstep6 :=
    tableauPairToImmacutation_congr (m := 5 + 1 - exampleComp1212.blocks.getD 0 0) (n := 5)
      (by decide) (α := tailComposition exampleComp1212) (β := compTwoOneTwo) rfl
      (T₁ := truncateFirstRow exampleLeftSit6) (T₂ := truncateFirstRow exampleRightSit6)
      (U₁ := sitTwoOneTwo₁) (U₂ := sitTwoOneTwo₂)
      (fun i j hT hU ↦ by
        have hfs : ∀ x : Fin 5, x ∈ Finset.univ \ firstRowRightSubset exampleLeftSit6 := by
          rw [hR6L]
          simp
        rcases mem_compTwoOneTwo_cases hU with h | h | h | h | h <;> cases h
        · exact truncateFirstRow_val_eq_of_emb exampleLeftSit6 (k := 5) rfl id hfs strictMono_id
            hT (by decide) (v := 0) rfl
        · exact truncateFirstRow_val_eq_of_emb exampleLeftSit6 (k := 5) rfl id hfs strictMono_id
            hT (by decide) (v := 4) rfl
        · exact truncateFirstRow_val_eq_of_emb exampleLeftSit6 (k := 5) rfl id hfs strictMono_id
            hT (by decide) (v := 1) rfl
        · exact truncateFirstRow_val_eq_of_emb exampleLeftSit6 (k := 5) rfl id hfs strictMono_id
            hT (by decide) (v := 2) rfl
        · exact truncateFirstRow_val_eq_of_emb exampleLeftSit6 (k := 5) rfl id hfs strictMono_id
            hT (by decide) (v := 3) rfl)
      (fun i j hT hU ↦ by
        have hfs : ∀ x : Fin 5, x ∈ Finset.univ \ firstRowRightSubset exampleRightSit6 := by
          rw [hR6R]
          simp
        rcases mem_compTwoOneTwo_cases hU with h | h | h | h | h <;> cases h
        · exact truncateFirstRow_val_eq_of_emb exampleRightSit6 (k := 5) rfl id hfs strictMono_id
            hT (by decide) (v := 0) rfl
        · exact truncateFirstRow_val_eq_of_emb exampleRightSit6 (k := 5) rfl id hfs strictMono_id
            hT (by decide) (v := 2) rfl
        · exact truncateFirstRow_val_eq_of_emb exampleRightSit6 (k := 5) rfl id hfs strictMono_id
            hT (by decide) (v := 1) rfl
        · exact truncateFirstRow_val_eq_of_emb exampleRightSit6 (k := 5) rfl id hfs strictMono_id
            hT (by decide) (v := 3) rfl
        · exact truncateFirstRow_val_eq_of_emb exampleRightSit6 (k := 5) rfl id hfs strictMono_id
            hT (by decide) (v := 4) rfl)
  have hR5L : firstRowRightSubset sitTwoOneTwo₁ = {3} :=
    firstRowRightSubset_eq_singleton_of_two rfl sitTwoOneTwo₁ (by decide) rfl
  have hR5R : firstRowRightSubset sitTwoOneTwo₂ = {1} :=
    firstRowRightSubset_eq_singleton_of_two rfl sitTwoOneTwo₂ (by decide) rfl
  have hstep5 :=
    tableauPairToImmacutation_congr (m := 4 + 1 - compTwoOneTwo.blocks.getD 0 0) (n := 3)
      (by decide) (α := tailComposition compTwoOneTwo) (β := β₃) rfl
      (T₁ := truncateFirstRow sitTwoOneTwo₁) (T₂ := truncateFirstRow sitTwoOneTwo₂)
      (U₁ := StandardImmaculateTableau.source β₃) (U₂ := StandardImmaculateTableau.source β₃)
      (fun i j hT hU ↦ by
        let f : Fin 3 → Fin 4 := fun x ↦ x.castSucc
        have hfmono : StrictMono f := fun a b hab ↦ hab
        have hfs : ∀ x : Fin 3, f x ∈ Finset.univ \ firstRowRightSubset sitTwoOneTwo₁ := by
          rw [hR5L]
          decide
        rcases mem_comp12_cases hU with h | h | h <;> cases h
        · rw [truncateFirstRow_val_eq_of_emb sitTwoOneTwo₁ (k := 3) rfl f hfs hfmono hT
            (by decide) (v := 0) rfl]
          simp [β₃, Composition.sizeUpTo]
        · rw [truncateFirstRow_val_eq_of_emb sitTwoOneTwo₁ (k := 3) rfl f hfs hfmono hT
            (by decide) (v := 1) rfl]
          simp [β₃, Composition.sizeUpTo]
        · rw [truncateFirstRow_val_eq_of_emb sitTwoOneTwo₁ (k := 3) rfl f hfs hfmono hT
            (by decide) (v := 2) rfl]
          simp [β₃, Composition.sizeUpTo])
      (fun i j hT hU ↦ by
        let f : Fin 3 → Fin 4 := fun x ↦ match x with | 0 => 0 | 1 => 2 | 2 => 3
        have hfmono : StrictMono f := by decide
        have hfs : ∀ x : Fin 3, f x ∈ Finset.univ \ firstRowRightSubset sitTwoOneTwo₂ := by
          rw [hR5R]
          decide
        rcases mem_comp12_cases hU with h | h | h <;> cases h
        · rw [truncateFirstRow_val_eq_of_emb sitTwoOneTwo₂ (k := 3) rfl f hfs hfmono hT
            (by decide) (v := 0) rfl]
          simp [β₃, Composition.sizeUpTo]
        · rw [truncateFirstRow_val_eq_of_emb sitTwoOneTwo₂ (k := 3) rfl f hfs hfmono hT
            (by decide) (v := 1) rfl]
          simp [β₃, Composition.sizeUpTo]
        · rw [truncateFirstRow_val_eq_of_emb sitTwoOneTwo₂ (k := 3) rfl f hfs hfmono hT
            (by decide) (v := 2) rfl]
          simp [β₃, Composition.sizeUpTo])
  have hR3 : firstRowRightSubset (StandardImmaculateTableau.source β₃) = ∅ :=
    firstRowRightSubset_eq_empty_of_one rfl (StandardImmaculateTableau.source β₃)
  have hstep3_eq : ∀ (i j : ℕ) (hT : (i, j) ∈ (tailComposition β₃).compDiagram)
      (hU : (i, j) ∈ β₂.compDiagram),
      (truncateFirstRow (StandardImmaculateTableau.source β₃) ⟨(i, j), hT⟩ : ℕ) =
        (StandardImmaculateTableau.source β₂ ⟨(i, j), hU⟩ : ℕ) := by
    intro i j hT hU
    have hfs : ∀ x : Fin 2, x ∈ Finset.univ \
        firstRowRightSubset (StandardImmaculateTableau.source β₃) := by
      rw [hR3]
      simp
    rcases (β₂.mem_compDiagram_iff (i, j)).mp hU with ⟨hi, hj⟩
    have hi0 : i = 0 := by
      have hi1 : i < 1 := hi
      omega
    subst hi0
    have hj01 : j = 0 ∨ j = 1 := by
      have hj2 : j < 2 := hj
      omega
    rcases hj01 with rfl | rfl
    · rw [truncateFirstRow_val_eq_of_emb (StandardImmaculateTableau.source β₃) (k := 2) rfl id
        hfs strictMono_id hT (by decide) (v := 0) (Fin.ext (by simp [β₃, Composition.sizeUpTo]))]
      simp [β₂, Composition.sizeUpTo]
    · rw [truncateFirstRow_val_eq_of_emb (StandardImmaculateTableau.source β₃) (k := 2) rfl id
        hfs strictMono_id hT (by decide) (v := 1) (Fin.ext (by simp [β₃, Composition.sizeUpTo]))]
      simp [β₂, Composition.sizeUpTo]
  have hstep3 :=
    tableauPairToImmacutation_congr (m := 2 + 1 - β₃.blocks.getD 0 0) (n := 2)
      (by decide) (α := tailComposition β₃) (β := β₂) rfl
      (T₁ := truncateFirstRow (StandardImmaculateTableau.source β₃))
      (T₂ := truncateFirstRow (StandardImmaculateTableau.source β₃))
      (U₁ := StandardImmaculateTableau.source β₂) (U₂ := StandardImmaculateTableau.source β₂)
      hstep3_eq hstep3_eq
  have hR2 : firstRowRightSubset (StandardImmaculateTableau.source β₂) = {0} :=
    firstRowRightSubset_eq_singleton_of_two rfl (StandardImmaculateTableau.source β₂)
      (by decide) (Fin.ext (by simp [β₂, Composition.sizeUpTo]))
  have hstep2 :=
    tableauPairToImmacutation_zero_of_eq (m := 1 + 1 - β₂.blocks.getD 0 0) (by decide)
      ⟨tailComposition β₂,
       truncateFirstRow (StandardImmaculateTableau.source β₂),
       truncateFirstRow (StandardImmaculateTableau.source β₂)⟩
  have hE2 :
      (tableauPairToImmacutation
        ⟨β₂, StandardImmaculateTableau.source β₂, StandardImmaculateTableau.source β₂⟩).entries =
        [{1}, {1}] := by
    rw [tableauPairToImmacutation_succ_entries, hR2, hstep2.1]
    decide
  have hC2 :
      (tableauPairToImmacutation
        ⟨β₂, StandardImmaculateTableau.source β₂,
          StandardImmaculateTableau.source β₂⟩).immacutationClass = [0] := by
    rw [tableauPairToImmacutation_succ_class, hstep2.2]
    rfl
  have hE3 :
      (tableauPairToImmacutation
        ⟨β₃, StandardImmaculateTableau.source β₃, StandardImmaculateTableau.source β₃⟩).entries =
        [∅, ∅, {1}, {1}] := by
    rw [tableauPairToImmacutation_succ_entries, hR3, hstep3.1, hE2]
    simp
  have hC3 :
      (tableauPairToImmacutation
        ⟨β₃, StandardImmaculateTableau.source β₃,
          StandardImmaculateTableau.source β₃⟩).immacutationClass = [2, 0] := by
    rw [tableauPairToImmacutation_succ_class, hstep3.2, hC2]
    rfl
  have hE5 :
      (tableauPairToImmacutation ⟨compTwoOneTwo, sitTwoOneTwo₁, sitTwoOneTwo₂⟩).entries =
        [{4}, {2}, ∅, ∅, {1}, {1}] := by
    rw [tableauPairToImmacutation_succ_entries, hR5L, hR5R, hstep5.1, hE3]
    simp [shiftUpFinset]
  have hC5 :
      (tableauPairToImmacutation
        ⟨compTwoOneTwo, sitTwoOneTwo₁, sitTwoOneTwo₂⟩).immacutationClass = [3, 2, 0] := by
    rw [tableauPairToImmacutation_succ_class, hstep5.2, hC3]
    rfl
  constructor
  · rw [tableauPairToImmacutation_succ_entries, hR6L, hR6R, hstep6.1, hE5]
    simp
  · rw [tableauPairToImmacutation_succ_class, hstep6.2, hC5]
    rfl

end Examples

end Papers.arxiv_2507_02539
