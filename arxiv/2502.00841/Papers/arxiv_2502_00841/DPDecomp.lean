module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Mathlib.Algebra.Order.Monoid.OrderDual
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming for Decomposable Permutation Problems (`lem:presort_decomp`)

Formalizes Lemma 2 (`\label{lem:presort_decomp}`, Section 4, Figure 3) of Bampis et al.,
*Polynomial Time Learning-Augmented Algorithms for NP-hard Permutation Problems*
(`arXiv:2502.00841`):

* Candidate index-set families `LSet`, `SSet`, `RSet`, `validPartitions`, and `validSplits`,
  with exact cardinality bounds `≤ 2^(2k)`, `≤ 2^(4k)`, `≤ 2^(6k)`, and `≤ 2^(2k)`.
* Balanced binary-tree dynamic program `dpDecompMin` and `dpDecompMax` working for **all** `n`
  (using length-1 and length-2 leaves and strict midpoints `i < s < j` on intervals of length
  `≥ 3`).
* Exact optimality (`dpDecompMin_optimal`, `dpDecompMax_optimal`) on every `k`-position-enhanced
  decomposable problem.
* Exact transition-count bound `dpDecompWork_root_le` showing `≤ 2 * n * 2^(8k)` DP evaluations,
  giving `O(n^(d+1) * 2^(8k))` time when leaf/combination evaluations take `O(n^d)` time, and
  polynomial time `O(n^(d + 1 + 8c))` when `k ≤ c * log₂ n`.
-/

public section

namespace Papers.arxiv_2502_00841

open Finset

/-! ### Candidate Index-Set Families (`fig:dp_sets`) and Exact Cardinality Bounds -/

/-- Mandatory left prefix elements `I_L⁻(i) = {x : x + k < i}`. -/
def leftMin (n k i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.val + k < i

/-- Allowed left prefix elements `I_L⁺(i) = {x : x < i + k}`. -/
def leftMax (n k i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.val < i + k

/-- Mandatory interval elements `I⁻(i, j) = {x : i + k ≤ x ∧ x + k ≤ j}`. -/
def midMin (n k i j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ i + k ≤ x.val ∧ x.val + k ≤ j

/-- Allowed interval elements `I⁺(i, j) = {x : i ≤ x + k ∧ x ≤ j + k}`. -/
def midMax (n k i j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ i ≤ x.val + k ∧ x.val ≤ j + k

/-- Mandatory right suffix elements `I_R⁻(j) = {x : j + k < x}`. -/
def rightMin (n k j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ j + k < x.val

/-- Allowed right suffix elements `I_R⁺(j) = {x : j < x + k}`. -/
def rightMax (n k j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ j < x.val + k

/-- Candidate left sets `ℒ(i - 1)`: subsets of size `i` between `leftMin` and `leftMax`. -/
def LSet (n k i : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun L : Finset (Fin n) ↦
    L.card = i ∧ leftMin n k i ⊆ L ∧ L ⊆ leftMax n k i

/-- Characterization of membership in `LSet n k i`. -/
theorem mem_LSet {n k i : ℕ} {L : Finset (Fin n)} :
    L ∈ LSet n k i ↔
      L.card = i ∧ (∀ x : Fin n, x.val + k < i → x ∈ L) ∧ (∀ x ∈ L, x.val < i + k) := by
  simp only [LSet, leftMin, leftMax, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.subset_iff]

/-- Candidate middle sets `𝒮(i, j)`: subsets of size `j + 1 - i` between `midMin` and `midMax`. -/
def SSet (n k i j : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S : Finset (Fin n) ↦
    S.card = j + 1 - i ∧ midMin n k i j ⊆ S ∧ S ⊆ midMax n k i j

/-- Candidate right sets `ℛ(j + 1)`: subsets of size `n - 1 - j` between `rightMin` and
`rightMax`. -/
def RSet (n k j : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun R : Finset (Fin n) ↦
    R.card = n - 1 - j ∧ rightMin n k j ⊆ R ∧ R ⊆ rightMax n k j

/-- Valid DP state pairs `(L, S)` at interval `[i, j]`; the right set is uniquely determined as
`R = (L ∪ S)ᶜ`. -/
def validPartitions (n k i j : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (LSet n k i ×ˢ SSet n k i j).filter fun p ↦
    Disjoint p.1 p.2 ∧ (p.1 ∪ p.2)ᶜ ∈ RSet n k j

/-- Valid splits `S₁` of `S` across `[i, s]` and `[s + 1, j]`. -/
def validSplits (n k i s j : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  S.powerset.filter fun S₁ ↦ S₁ ∈ SSet n k i s ∧ S \ S₁ ∈ SSet n k (s + 1) j

/-- Any family of subsets sandwiched between `A` and `B` has cardinality at most
`2 ^ (B \ A).card`. -/
private theorem card_sandwiched_le {α : Type*} [DecidableEq α]
    (A B : Finset α) (ℱ : Finset (Finset α)) (hℱ : ∀ X ∈ ℱ, A ⊆ X ∧ X ⊆ B) :
    ℱ.card ≤ 2 ^ (B \ A).card := by
  have hinj : Set.InjOn (fun X : Finset α ↦ X \ A) ℱ := by
    intro X hX Y hY heq
    dsimp only at heq
    have hAX := (hℱ X hX).1
    have hAY := (hℱ Y hY).1
    have h1 : A ∪ (X \ A) = X := Finset.union_sdiff_of_subset hAX
    have h2 : A ∪ (Y \ A) = Y := Finset.union_sdiff_of_subset hAY
    rw [← h1, ← h2, heq]
  have hsub : ℱ.image (fun X ↦ X \ A) ⊆ (B \ A).powerset := by
    intro Y hY
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
    rw [Finset.mem_powerset]
    exact Finset.sdiff_subset_sdiff (hℱ X hX).2 Subset.rfl
  calc ℱ.card = (ℱ.image (fun X ↦ X \ A)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (B \ A).powerset.card := Finset.card_le_card hsub
    _ = 2 ^ (B \ A).card := Finset.card_powerset _

private theorem card_fin_filter_Ico_le (n a b : ℕ) :
    (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b).card ≤ b - a := by
  have hsub : (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b).image Fin.val ⊆
      Finset.Ico a b := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_Ico.mpr hx
  calc (Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b).card
      = ((Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Ico a b).card := Finset.card_le_card hsub
    _ = b - a := Nat.card_Ico a b

/-- `|LSet n k i| ≤ 2^(2k)` (`lem:presort_decomp`, Figure 3). -/
theorem card_LSet_le (n k i : ℕ) : (LSet n k i).card ≤ 2 ^ (2 * k) := by
  have h1 := card_sandwiched_le (leftMin n k i) (leftMax n k i) (LSet n k i) (fun L hL ↦ by
    simp only [LSet, Finset.mem_filter, Finset.mem_univ, true_and] at hL
    exact hL.2)
  refine h1.trans (Nat.pow_le_pow_right (by omega) ?_)
  have hsub : leftMax n k i \ leftMin n k i ⊆
      Finset.univ.filter fun x : Fin n ↦ i - k ≤ x.val ∧ x.val < i + k := by
    intro x hx
    simp only [Finset.mem_sdiff, leftMax, leftMin, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    omega
  exact (Finset.card_le_card hsub).trans ((card_fin_filter_Ico_le n (i - k) (i + k)).trans
    (by omega))

/-- `|SSet n k i j| ≤ 2^(4k)` (`lem:presort_decomp`, Figure 3). -/
theorem card_SSet_le (n k i j : ℕ) : (SSet n k i j).card ≤ 2 ^ (4 * k) := by
  have h1 := card_sandwiched_le (midMin n k i j) (midMax n k i j) (SSet n k i j) (fun S hS ↦ by
    simp only [SSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact hS.2)
  refine h1.trans (Nat.pow_le_pow_right (by omega) ?_)
  set A := Finset.univ.filter fun x : Fin n ↦ i - k ≤ x.val ∧ x.val < i + k
  set B := Finset.univ.filter fun x : Fin n ↦ j + 1 - k ≤ x.val ∧ x.val < j + k + 1
  have hsub : midMax n k i j \ midMin n k i j ⊆ A ∪ B := by
    intro x hx
    simp only [Finset.mem_sdiff, midMax, midMin, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, A, B] at hx ⊢
    omega
  calc (midMax n k i j \ midMin n k i j).card
      ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ (i + k - (i - k)) + (j + k + 1 - (j + 1 - k)) :=
        Nat.add_le_add (card_fin_filter_Ico_le n _ _) (card_fin_filter_Ico_le n _ _)
    _ ≤ 4 * k := by omega

/-- At most `2^(6k)` valid DP states `(L, S, R)` per interval `[i, j]` (`lem:presort_decomp`). -/
theorem card_validPartitions_le (n k i j : ℕ) :
    (validPartitions n k i j).card ≤ 2 ^ (6 * k) := by
  calc (validPartitions n k i j).card
      ≤ (LSet n k i ×ˢ SSet n k i j).card := Finset.card_filter_le _ _
    _ = (LSet n k i).card * (SSet n k i j).card := Finset.card_product _ _
    _ ≤ 2 ^ (2 * k) * 2 ^ (4 * k) := Nat.mul_le_mul (card_LSet_le n k i) (card_SSet_le n k i j)
    _ = 2 ^ (6 * k) := by rw [← pow_add]; congr 1; omega

/-- At most `2^(2k)` valid splits `(S₁, S₂)` per DP state (`lem:presort_decomp`). -/
theorem card_validSplits_le (n k i s j : ℕ) (S : Finset (Fin n)) :
    (validSplits n k i s j S).card ≤ 2 ^ (2 * k) := by
  set A := S.filter fun x : Fin n ↦ x.val + k ≤ s
  set B := S.filter fun x : Fin n ↦ x.val ≤ s + k
  have h1 := card_sandwiched_le A B (validSplits n k i s j S) fun S₁ hS₁ ↦ by
    simp only [validSplits, Finset.mem_filter, Finset.mem_powerset, SSet, Finset.mem_univ,
      true_and] at hS₁
    obtain ⟨hS₁sub, ⟨_, _, hS₁max⟩, ⟨_, _, hS₂max⟩⟩ := hS₁
    constructor
    · intro x hx
      simp only [A, Finset.mem_filter] at hx
      by_contra hnot
      have hmem2 : x ∈ S \ S₁ := Finset.mem_sdiff.mpr ⟨hx.1, hnot⟩
      have hm := hS₂max hmem2
      simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      omega
    · intro x hx
      simp only [B, Finset.mem_filter]
      refine ⟨hS₁sub hx, ?_⟩
      have hm := hS₁max hx
      simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm.2
  refine h1.trans (Nat.pow_le_pow_right (by omega) ?_)
  have hsub : B \ A ⊆ Finset.univ.filter fun x : Fin n ↦ s + 1 - k ≤ x.val ∧ x.val < s + k + 1 := by
    intro x hx
    simp only [Finset.mem_sdiff, B, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hgt : ¬ x.val + k ≤ s := fun h ↦ hx.2 ⟨hx.1.1, h⟩
    have hle : x.val ≤ s + k := hx.1.2
    omega
  exact (Finset.card_le_card hsub).trans
    ((card_fin_filter_Ico_le n (s + 1 - k) (s + k + 1)).trans (by omega))

/-! ### Membership of `k`-Close Permutations in Candidate Families -/

/-- If `σ` is `k`-close, its left set belongs to `LSet n k i`. -/
theorem leftSet_mem_LSet {n k i : ℕ} {σ : Equiv.Perm (Fin n)} (hk : IsKClose k σ) (hi : i ≤ n) :
    leftSet σ i ∈ LSet n k i := by
  have hks := isKClose_symm_iff.mpr hk
  simp only [LSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨card_leftSet σ hi, ?_, ?_⟩
  · intro x hx
    simp only [leftMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [mem_leftSet]
    have hdx := hks.apply x
    omega
  · intro x hx
    rw [mem_leftSet] at hx
    simp only [leftMax, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdx := hks.apply x
    omega

/-- If `σ` is `k`-close, its middle set belongs to `SSet n k i j`. -/
theorem midSet_mem_SSet {n k i j : ℕ} {σ : Equiv.Perm (Fin n)} (hk : IsKClose k σ)
    (hij : i ≤ j) (hjn : j < n) : midSet σ i j ∈ SSet n k i j := by
  have hks := isKClose_symm_iff.mpr hk
  simp only [SSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨card_midSet σ hij hjn, ?_, ?_⟩
  · intro x hx
    simp only [midMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [mem_midSet]
    have hdx := hks.apply x
    omega
  · intro x hx
    rw [mem_midSet] at hx
    simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdx := hks.apply x
    omega

/-- If `σ` is `k`-close, its right set belongs to `RSet n k j`. -/
theorem rightSet_mem_RSet {n k j : ℕ} {σ : Equiv.Perm (Fin n)} (hk : IsKClose k σ) (hjn : j < n) :
    rightSet σ j ∈ RSet n k j := by
  have hks := isKClose_symm_iff.mpr hk
  simp only [RSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨card_rightSet σ hjn, ?_, ?_⟩
  · intro x hx
    simp only [rightMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [mem_rightSet]
    have hdx := hks.apply x
    omega
  · intro x hx
    rw [mem_rightSet] at hx
    simp only [rightMax, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdx := hks.apply x
    omega

/-- The right set of `σ` after `j` equals `(leftSet σ i ∪ midSet σ i j)ᶜ` for `i ≤ j + 1`. -/
theorem rightSet_eq_compl_union {n i j : ℕ} (σ : Equiv.Perm (Fin n)) (hij : i ≤ j + 1) :
    rightSet σ j = (leftSet σ i ∪ midSet σ i j)ᶜ := by
  ext x
  simp only [mem_rightSet, Finset.mem_compl, Finset.mem_union, mem_leftSet, mem_midSet]
  omega

/-- If `σ` is `k`-close, `(leftSet σ i, midSet σ i j)` is a valid DP state. -/
theorem partition_mem_validPartitions {n k i j : ℕ} {σ : Equiv.Perm (Fin n)} (hk : IsKClose k σ)
    (hij : i ≤ j) (hjn : j < n) : (leftSet σ i, midSet σ i j) ∈ validPartitions n k i j := by
  simp only [validPartitions, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨leftSet_mem_LSet hk (by omega), midSet_mem_SSet hk hij hjn⟩, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_leftSet] at hx1
    rw [mem_midSet] at hx2
    omega
  · rw [← rightSet_eq_compl_union σ (by omega)]
    exact rightSet_mem_RSet hk hjn

/-! ### Valid `k`-Close Subpermutations and Full-Permutation Extension -/

/-- A list `l` is a valid `k`-close subpermutation of `S` on positions `[i, j]` if it lists
`S` without duplicates and places every element within `k` of its index. -/
def ValidSubperm (n k i j : ℕ) (S : Finset (Fin n)) (l : List (Fin n)) : Prop :=
  l.Nodup ∧ l.toFinset = S ∧ l.length = j + 1 - i ∧
    ∀ (t : ℕ) (ht : t < l.length), Int.natAbs ((l[t].val : ℤ) - ((i + t : ℕ) : ℤ)) ≤ k

/-- The subpermutation of any `k`-close permutation `σ` on `[i, j]` satisfies `ValidSubperm`. -/
theorem validSubperm_subperm {n k i j : ℕ} {σ : Equiv.Perm (Fin n)} (hk : IsKClose k σ)
    (hij : i ≤ j) (hjn : j < n) : ValidSubperm n k i j (midSet σ i j) (subperm σ i j) := by
  refine ⟨subperm_nodup σ i j, subperm_toFinset σ i j, subperm_length σ hij hjn, ?_⟩
  intro t ht
  rw [subperm_getElem σ hij hjn t ht]
  exact hk.apply ⟨i + t, by rw [subperm_length σ hij hjn] at ht; omega⟩

/-- Concatenating valid `k`-close subpermutations on `[i, s]` and `[s + 1, j]` gives a valid
`k`-close subpermutation on `[i, j]`. -/
theorem ValidSubperm.append {n k i s j : ℕ} {S₁ S₂ : Finset (Fin n)} {l₁ l₂ : List (Fin n)}
    (his : i ≤ s) (hsj : s < j) (hdisj : Disjoint S₁ S₂)
    (h₁ : ValidSubperm n k i s S₁ l₁) (h₂ : ValidSubperm n k (s + 1) j S₂ l₂) :
    ValidSubperm n k i j (S₁ ∪ S₂) (l₁ ++ l₂) := by
  obtain ⟨hnd₁, hto₁, hlen₁, hcl₁⟩ := h₁
  obtain ⟨hnd₂, hto₂, hlen₂, hcl₂⟩ := h₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd₁, hnd₂, fun x hx₁ y hx₂ heq ↦ ?_⟩
    subst heq
    have hm1 : x ∈ S₁ := by rw [← hto₁]; exact List.mem_toFinset.mpr hx₁
    have hm2 : x ∈ S₂ := by rw [← hto₂]; exact List.mem_toFinset.mpr hx₂
    exact Finset.disjoint_left.mp hdisj hm1 hm2
  · rw [List.toFinset_append, hto₁, hto₂]
  · rw [List.length_append, hlen₁, hlen₂]; omega
  · intro t ht
    by_cases hlt : t < l₁.length
    · rw [List.getElem_append_left hlt]
      exact hcl₁ t hlt
    · have hge : l₁.length ≤ t := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have ht₂ : t - l₁.length < l₂.length := by rw [List.length_append] at ht; omega
      have hidx : i + t = (s + 1) + (t - l₁.length) := by omega
      rw [hidx]
      exact hcl₂ (t - l₁.length) ht₂

/-- Any partition `(L, S, R)` of `Fin n` with matching sizes and any duplicate-free list `l`
enumerating `S` extends to a full permutation `σ : Equiv.Perm (Fin n)` with `leftSet σ i = L`,
`rightSet σ j = R`, `midSet σ i j = S`, and `subperm σ i j = l`. -/
theorem exists_perm_extending {n i j : ℕ} (hij : i ≤ j) (hjn : j < n)
    {L S : Finset (Fin n)} (hLcard : L.card = i) (hScard : S.card = j + 1 - i)
    (hdisj : Disjoint L S) {l : List (Fin n)}
    (hnd : l.Nodup) (hto : l.toFinset = S) (hlen : l.length = j + 1 - i) :
    ∃ σ : Equiv.Perm (Fin n),
      leftSet σ i = L ∧ rightSet σ j = (L ∪ S)ᶜ ∧ midSet σ i j = S ∧ subperm σ i j = l := by
  set R := (L ∪ S)ᶜ
  set lL := L.toList
  set lR := R.toList
  have hLlen : lL.length = i := by simp [lL, hLcard]
  have hRcard : R.card = n - 1 - j := by
    have hu : (L ∪ S).card = i + (j + 1 - i) := by
      rw [Finset.card_union_of_disjoint hdisj, hLcard, hScard]
    have hc : R.card = n - (L ∪ S).card := by
      simp only [R, Finset.card_compl, Fintype.card_fin]
    omega
  have hRlen : lR.length = n - 1 - j := by simp [lR, hRcard]
  set full : List (Fin n) := lL ++ (l ++ lR)
  have hfulllen : full.length = n := by
    simp only [full, List.length_append, hLlen, hlen, hRlen]
    omega
  have hfullnd : full.Nodup := by
    have hndL : lL.Nodup := Finset.nodup_toList L
    have hndR : lR.Nodup := Finset.nodup_toList R
    have hnd2 : (l ++ lR).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd, hndR, fun x hx y hy heq ↦ ?_⟩
      subst heq
      have hxS : x ∈ S := by rw [← hto]; exact List.mem_toFinset.mpr hx
      have hxR : x ∈ R := Finset.mem_toList.mp hy
      exact (Finset.mem_compl.mp hxR) (Finset.mem_union_right L hxS)
    rw [List.nodup_append]
    refine ⟨hndL, hnd2, fun x hx y hy heq ↦ ?_⟩
    subst heq
    have hxL : x ∈ L := Finset.mem_toList.mp hx
    rcases List.mem_append.mp hy with hyl | hyR
    · have hxS : x ∈ S := by rw [← hto]; exact List.mem_toFinset.mpr hyl
      exact Finset.disjoint_left.mp hdisj hxL hxS
    · have hxR : x ∈ R := Finset.mem_toList.mp hyR
      exact (Finset.mem_compl.mp hxR) (Finset.mem_union_left S hxL)
  let f : Fin n → Fin n := fun t ↦ full[t.val]'(by omega)
  have hfinj : Function.Injective f := by
    intro a b hab
    have h1 := List.nodup_iff_injective_getElem.mp hfullnd
      (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab
    exact Fin.ext (congrArg (fun x : Fin full.length ↦ x.val) h1)
  have hfbi : Function.Bijective f := (Finite.injective_iff_bijective).mp hfinj
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hfbi
  have hσ_apply : ∀ t : Fin n, σ t = full[t.val]'(by omega) := fun _ ↦ rfl
  have hsub : subperm σ i j = l := by
    rw [subperm_eq_ofFn σ hij hjn]
    apply List.ext_getElem (by simp [hlen])
    intro t ht _
    simp only [List.getElem_ofFn, hσ_apply, full]
    have hge1 : lL.length ≤ i + t := by omega
    rw [List.getElem_append_right hge1]
    have hlt2 : i + t - lL.length < l.length := by simp at ht; omega
    rw [List.getElem_append_left hlt2]
    congr 1
    omega
  have hmid : midSet σ i j = S := by
    rw [← subperm_toFinset σ i j, hsub, hto]
  have hleft : leftSet σ i = L := by
    ext x
    rw [mem_leftSet]
    constructor
    · intro hx
      have hfx : x = full[(σ.symm x).val]'(by omega) := by
        simpa only [hσ_apply] using (Equiv.apply_symm_apply σ x).symm
      rw [hfx]
      simp only [full]
      rw [List.getElem_append_left (by omega)]
      exact Finset.mem_toList.mp (List.getElem_mem _)
    · intro hxL
      have hxmem : x ∈ lL := Finset.mem_toList.mpr hxL
      obtain ⟨t, ht, hxt⟩ := List.getElem_of_mem hxmem
      have hti : t < i := by omega
      have hσt : σ ⟨t, by omega⟩ = x := by
        rw [hσ_apply]
        simp only [full]
        rw [List.getElem_append_left ht]
        exact hxt
      have hsymm : σ.symm x = ⟨t, by omega⟩ := (Equiv.symm_apply_eq σ).mpr hσt.symm
      rw [hsymm]
      exact hti
  have hright : rightSet σ j = R := by
    rw [rightSet_eq_compl_union σ (i := i) (Nat.le_succ_of_le hij), hleft, hmid]
  exact ⟨σ, hleft, hright, hmid, hsub⟩

/-- Applying `Decomposition.split_eq` to concatenated valid subpermutations on `[i, s]` and
`[s + 1, j]` (without needing an explicit ambient permutation at call sites). -/
theorem Decomposition.split_validSubperm {n k i s j : ℕ} {α : Type*} [AddCommMonoid α]
    {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (his : i < s) (hsj : s < j) (hjn : j < n)
    {L S S₁ : Finset (Fin n)} (hLcard : L.card = i) (hdisjLS : Disjoint L S)
    (hS₁sub : S₁ ⊆ S) {l₁ l₂ : List (Fin n)}
    (h₁ : ValidSubperm n k i s S₁ l₁) (h₂ : ValidSubperm n k (s + 1) j (S \ S₁) l₂) :
    d.g i j L (L ∪ S)ᶜ (l₁ ++ l₂) =
      d.g i s L ((S \ S₁) ∪ (L ∪ S)ᶜ) l₁ +
      d.g (s + 1) j (L ∪ S₁) (L ∪ S)ᶜ l₂ +
      d.h L (L ∪ S)ᶜ S₁ (S \ S₁) := by
  have hdisj12 : Disjoint S₁ (S \ S₁) := Finset.disjoint_sdiff
  have hunion12 : S₁ ∪ (S \ S₁) = S := Finset.union_sdiff_of_subset hS₁sub
  have hv := h₁.append (by omega) hsj hdisj12 h₂
  rw [hunion12] at hv
  have hScard : S.card = j + 1 - i := by
    rw [← hv.2.1, List.toFinset_card_of_nodup hv.1, hv.2.2.1]
  obtain ⟨σ, hL, hR, hM, hsub⟩ :=
    exists_perm_extending (by omega) hjn hLcard hScard hdisjLS hv.1 hv.2.1 hv.2.2.1
  have hsub1 : subperm σ i s = l₁ := by
    have hsp := subperm_split σ (i := i) (s := s) (j := j) (by omega) (by omega)
    rw [hsub] at hsp
    have hlen1 : (subperm σ i s).length = l₁.length := by
      rw [subperm_length σ (by omega) (by omega), h₁.2.2.1]
    exact (List.append_inj hsp.symm hlen1).1
  have hsub2 : subperm σ (s + 1) j = l₂ := by
    have hsp := subperm_split σ (i := i) (s := s) (j := j) (by omega) (by omega)
    rw [hsub] at hsp
    have hlen1 : (subperm σ i s).length = l₁.length := by
      rw [subperm_length σ (by omega) (by omega), h₁.2.2.1]
    exact (List.append_inj hsp.symm hlen1).2
  have hM1 : midSet σ i s = S₁ := by rw [← subperm_toFinset σ i s, hsub1, h₁.2.1]
  have hM2 : midSet σ (s + 1) j = S \ S₁ := by rw [← subperm_toFinset σ (s + 1) j, hsub2, h₂.2.1]
  have hLs : leftSet σ (s + 1) = L ∪ S₁ := by
    rw [leftSet_union_midSet σ (i := i) (s := s) (by omega), hL, hM1]
  have hRs : rightSet σ s = (S \ S₁) ∪ (L ∪ S)ᶜ := by
    rw [midSet_union_rightSet σ (s := s) (j := j) (by omega), hM2, hR]
  have hsplit := d.split_eq σ i s j his hsj hjn
  rwa [hL, hR, hsub, hRs, hsub1, hLs, hsub2, hM1, hM2] at hsplit

/-! ### Balanced-Tree Dynamic Programming Algorithm and Optimality Proof -/

/-- Pick an element minimizing `val` from a list, returning `none` iff the list is empty. -/
private def pickMin {β α : Type*} [LinearOrder α] (val : β → α) : List β → Option β
  | [] => none
  | x :: xs =>
    match pickMin val xs with
    | none => some x
    | some y => if val x ≤ val y then some x else some y

private theorem pickMin_mem {β α : Type*} [LinearOrder α] (val : β → α) {l : List β} {b : β}
    (h : pickMin val l = some b) : b ∈ l := by
  induction l generalizing b with
  | nil => simp [pickMin] at h
  | cons x xs ih =>
    simp only [pickMin] at h
    cases hp : pickMin val xs with
    | none =>
      rw [hp] at h
      cases h
      exact List.mem_cons_self
    | some y =>
      rw [hp] at h
      dsimp only at h
      split_ifs at h
      · cases h; exact List.mem_cons_self
      · cases h; exact List.mem_cons_of_mem x (ih hp)

private theorem pickMin_exists_le {β α : Type*} [LinearOrder α] (val : β → α) {l : List β} {x : β}
    (hx : x ∈ l) : ∃ b, pickMin val l = some b ∧ val b ≤ val x := by
  induction l generalizing x with
  | nil => cases hx
  | cons a xs ih =>
    simp only [pickMin]
    cases hp : pickMin val xs with
    | none =>
      dsimp only
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact ⟨x, rfl, le_rfl⟩
      · obtain ⟨b, hb, _⟩ := ih hxs
        rw [hp] at hb
        cases hb
    | some y =>
      dsimp only
      have hy_le : ∀ z ∈ xs, val y ≤ val z := fun z hz ↦ by
        obtain ⟨b, hb, hle⟩ := ih hz
        rw [hp] at hb
        cases hb
        exact hle
      split_ifs with hle
      · refine ⟨a, rfl, ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact le_rfl
        · exact hle.trans (hy_le x hxs)
      · refine ⟨y, rfl, ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact le_of_not_ge hle
        · exact hy_le x hxs

/-- Check whether every element of list `l` placed starting at position `i` is within `k` of its
position. -/
private def isListKClose {n : ℕ} (k i : ℕ) : List (Fin n) → Bool
  | [] => true
  | x :: xs => decide (Int.natAbs ((x.val : ℤ) - (i : ℤ)) ≤ k) && isListKClose k (i + 1) xs

private theorem isListKClose_eq_true_iff {n : ℕ} (k i : ℕ) (l : List (Fin n)) :
    isListKClose k i l = true ↔
      ∀ (t : ℕ) (ht : t < l.length), Int.natAbs ((l[t].val : ℤ) - ((i + t : ℕ) : ℤ)) ≤ k := by
  induction l generalizing i with
  | nil => simp [isListKClose]
  | cons x xs ih =>
    simp only [isListKClose, Bool.and_eq_true, decide_eq_true_eq, ih (i + 1)]
    constructor
    · rintro ⟨hx, hxs⟩ t ht
      cases t with
      | zero => simpa using hx
      | succ t' =>
        simp only [List.length_cons] at ht
        have hstep := hxs t' (by omega)
        have hidx : i + (t' + 1) = (i + 1) + t' := by omega
        simpa only [List.getElem_cons_succ, hidx] using hstep
    · intro h
      have h0 := h 0 (by simp)
      refine ⟨by simpa using h0, fun t ht ↦ ?_⟩
      have hstep := h (t + 1) (by simp; omega)
      have hidx : i + (t + 1) = (i + 1) + t := by omega
      simpa only [List.getElem_cons_succ, hidx] using hstep

/-- Base-case candidate list for an interval of length 1 or 2 (`S.toList` has size 1 or 2). -/
private noncomputable def baseCandidates {n : ℕ} (k i : ℕ) (S : Finset (Fin n)) :
    List (List (Fin n)) :=
  let raw : List (List (Fin n)) :=
    match S.toList with
    | [x] => [[x]]
    | [x, y] => [[x, y], [y, x]]
    | _ => []
  raw.filter (isListKClose k i)

private theorem mem_baseCandidates_of_valid {n k i j : ℕ} {S : Finset (Fin n)} {l : List (Fin n)}
    (hlen_le : j ≤ i + 1) (hij : i ≤ j) (hv : ValidSubperm n k i j S l) :
    l ∈ baseCandidates k i S := by
  obtain ⟨hnd, hto, hlen, hcl⟩ := hv
  have hScard : S.card = j + 1 - i := by rw [← hto, List.toFinset_card_of_nodup hnd, hlen]
  have hSlen : S.toList.length = j + 1 - i := by rw [Finset.length_toList, hScard]
  have hcl_true : isListKClose k i l = true := (isListKClose_eq_true_iff k i l).mpr hcl
  unfold baseCandidates
  rw [List.mem_filter]
  refine ⟨?_, hcl_true⟩
  cases htoL : S.toList with
  | nil => rw [htoL] at hSlen; simp at hSlen; omega
  | cons x rest =>
    cases rest with
    | nil =>
      rw [htoL] at hSlen
      have hlen1 : l.length = 1 := by simp at hSlen; omega
      rcases l with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at hlen1
      · have ha : a ∈ S := by rw [← hto]; simp
        have hax : a = x := by
          have := Finset.mem_toList.mpr ha
          rw [htoL] at this
          simpa using this
        subst hax
        simp
      · simp at hlen1
    | cons y rest2 =>
      cases rest2 with
      | nil =>
        rw [htoL] at hSlen
        have hlen2 : l.length = 2 := by simp at hSlen; omega
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
        · simp at hlen2
        · simp at hlen2
        · have hab : a ≠ b := by simpa using hnd
          have haS : a ∈ S := by rw [← hto]; simp
          have hbS : b ∈ S := by rw [← hto]; simp
          have ha : a = x ∨ a = y := by
            have := Finset.mem_toList.mpr haS
            rw [htoL] at this
            simpa using this
          have hb : b = x ∨ b = y := by
            have := Finset.mem_toList.mpr hbS
            rw [htoL] at this
            simpa using this
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · simp
          · simp
          · exact absurd rfl hab
        · simp at hlen2
      | cons z rest3 =>
        rw [htoL] at hSlen
        simp at hSlen
        omega

private theorem valid_of_mem_baseCandidates {n k i j : ℕ} {S : Finset (Fin n)} {l : List (Fin n)}
    (hScard : S.card = j + 1 - i)
    (hl : l ∈ baseCandidates k i S) : ValidSubperm n k i j S l := by
  unfold baseCandidates at hl
  rw [List.mem_filter] at hl
  obtain ⟨hraw, hcl⟩ := hl
  have hSnd : S.toList.Nodup := Finset.nodup_toList S
  have hSlen : S.toList.length = j + 1 - i := by rw [Finset.length_toList, hScard]
  have hcl' := (isListKClose_eq_true_iff k i l).mp hcl
  cases htoL : S.toList with
  | nil => rw [htoL] at hraw; simp at hraw
  | cons x rest =>
    cases rest with
    | nil =>
      rw [htoL] at hraw hSlen
      simp only [List.mem_singleton] at hraw
      subst hraw
      refine ⟨List.nodup_singleton x, ?_, ?_, hcl'⟩
      · ext z
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
        rw [← Finset.mem_toList, htoL]
        simp
      · simp at hSlen ⊢; omega
    | cons y rest2 =>
      cases rest2 with
      | nil =>
        rw [htoL] at hraw hSlen hSnd
        have hxy : x ≠ y := by simpa using hSnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw
        rcases hraw with rfl | rfl
        · refine ⟨by simp [hxy], ?_, ?_, hcl'⟩
          · ext z
            rw [← Finset.mem_toList (s := S), htoL]
            simp
          · simp at hSlen ⊢; omega
        · refine ⟨by simp [hxy.symm], ?_, ?_, hcl'⟩
          · ext z
            rw [← Finset.mem_toList (s := S), htoL]
            simp [or_comm]
          · simp at hSlen ⊢; omega
      | cons z rest3 =>
        rw [htoL] at hraw
        simp at hraw

/-- Balanced-tree DP table returning, for each `(L, S)` at interval `[i, j]`, an optimal
`k`-close subpermutation `l` of `S` together with its `g`-value (`lem:presort_decomp`). -/
noncomputable def dpDecompTable {n : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (k : ℕ) :
    (i j : ℕ) → i ≤ j → j < n → Finset (Fin n) → Finset (Fin n) → Option (List (Fin n) × α) :=
  fun i j hij hjn L S ↦
    if hlen : j ≤ i + 1 then
      let cands := (baseCandidates k i S).map fun l ↦ (l, d.g i j L (L ∪ S)ᶜ l)
      pickMin Prod.snd cands
    else
      let s := (i + j) / 2
      have h1 : s - i < j - i := by omega
      have h2 : j - (s + 1) < j - i := by omega
      let tL := dpDecompTable d k i s (by omega) (by omega)
      let tR := dpDecompTable d k (s + 1) j (by omega) hjn
      let cands : List (List (Fin n) × α) :=
        (validSplits n k i s j S).toList.filterMap fun S₁ ↦
          match tL L S₁, tR (L ∪ S₁) (S \ S₁) with
          | some (l₁, c₁), some (l₂, c₂) =>
            some (l₁ ++ l₂, c₁ + c₂ + d.h L (L ∪ S)ᶜ S₁ (S \ S₁))
          | _, _ => none
      pickMin Prod.snd cands
termination_by i j _ _ _ _ => j - i

private theorem compl_union_split {n : ℕ} {L S S₁ : Finset (Fin n)}
    (hdisj : Disjoint L S) (hS₁sub : S₁ ⊆ S) :
    (L ∪ S₁)ᶜ = (S \ S₁) ∪ (L ∪ S)ᶜ := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · intro h
    push Not at h
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨hxS, h.2⟩
    · exact Or.inr (fun hu ↦ hu.elim h.1 hxS)
  · rintro (⟨hxS, hnot⟩ | hnot) (hxL | hxS₁)
    · exact Finset.disjoint_left.mp hdisj hxL hxS
    · exact hnot hxS₁
    · exact hnot (Or.inl hxL)
    · exact hnot (Or.inr (hS₁sub hxS₁))

/-- **Correctness of the decomposable DP table**: on every valid state `(L, S)` for `[i, j]`,
every returned `(l, c)` is a valid `k`-close subpermutation with `c = d.g i j L (L ∪ S)ᶜ l`, and
every valid `k`-close subpermutation `l'` over `S` is matched or beaten by the returned value
(`lem:presort_decomp`). -/
theorem dpDecompTable_spec {n : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (k : ℕ) :
    ∀ (m : ℕ) (i j : ℕ) (hij : i ≤ j) (hjn : j < n), j - i = m →
      ∀ (L S : Finset (Fin n)), (L, S) ∈ validPartitions n k i j →
        (∀ l c, dpDecompTable d k i j hij hjn L S = some (l, c) →
          ValidSubperm n k i j S l ∧ c = d.g i j L (L ∪ S)ᶜ l) ∧
        (∀ l', ValidSubperm n k i j S l' →
          ∃ l c, dpDecompTable d k i j hij hjn L S = some (l, c) ∧
            c ≤ d.g i j L (L ∪ S)ᶜ l') := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i j hij hjn hdiff L S hpart
    have hpart' := hpart
    simp only [validPartitions, Finset.mem_filter, Finset.mem_product, LSet, SSet, RSet,
      Finset.mem_univ, true_and] at hpart'
    obtain ⟨⟨⟨hLcard, hLmin, hLmax⟩, ⟨hScard, hSmin, hSmax⟩⟩, hdisjLS, hRmem⟩ := hpart'
    unfold dpDecompTable
    split_ifs with hlen
    · constructor
      · intro l c hres
        have hmem := pickMin_mem Prod.snd hres
        rw [List.mem_map] at hmem
        obtain ⟨l₀, hl₀, heq⟩ := hmem
        cases heq
        exact ⟨valid_of_mem_baseCandidates hScard hl₀, rfl⟩
      · intro l' hv'
        have hl'_mem : (l', d.g i j L (L ∪ S)ᶜ l') ∈
            (baseCandidates k i S).map fun l ↦ (l, d.g i j L (L ∪ S)ᶜ l) :=
          List.mem_map.mpr ⟨l', mem_baseCandidates_of_valid hlen hij hv', rfl⟩
        obtain ⟨⟨l, c⟩, hres, hle⟩ := pickMin_exists_le Prod.snd hl'_mem
        exact ⟨l, c, hres, hle⟩
    · set s := (i + j) / 2
      have his : i < s := by omega
      have hsj : s < j := by omega
      have ihL := ih (s - i) (by omega) i s (by omega) (by omega) rfl
      have ihR := ih (j - (s + 1)) (by omega) (s + 1) j (by omega) hjn rfl
      have hstate_of_split : ∀ S₁ ∈ validSplits n k i s j S,
          (L, S₁) ∈ validPartitions n k i s ∧ (L ∪ S₁, S \ S₁) ∈ validPartitions n k (s + 1) j := by
        intro S₁ hS₁
        simp only [validSplits, Finset.mem_filter, Finset.mem_powerset] at hS₁
        obtain ⟨hS₁sub, hS₁mem, hS₂mem⟩ := hS₁
        have hS₁' := hS₁mem
        have hS₂' := hS₂mem
        simp only [SSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁' hS₂'
        have hdisjLS₁ : Disjoint L S₁ := Disjoint.mono_right hS₁sub hdisjLS
        have hdisjLS₂ : Disjoint L (S \ S₁) := Disjoint.mono_right Finset.sdiff_subset hdisjLS
        have hunion_eq : (L ∪ S₁) ∪ (S \ S₁) = L ∪ S := by
          rw [Finset.union_assoc, Finset.union_sdiff_of_subset hS₁sub]
        have hR1 : (L ∪ S₁)ᶜ ∈ RSet n k s := by
          rw [compl_union_split hdisjLS hS₁sub]
          have hdisj2R : Disjoint (S \ S₁) (L ∪ S)ᶜ := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_compl.mp hx2) (Finset.mem_union_right L (Finset.mem_sdiff.mp hx1).1)
          simp only [RSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj2R, hS₂'.1, hRmem.1]
            omega
          · intro x hx
            simp only [rightMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            by_cases hxj : j + k < x.val
            · exact Finset.mem_union_right _ (hRmem.2.1 (by simp [rightMin, hxj]))
            · by_cases hxLS : x ∈ L ∪ S
              · have hxS : x ∈ S := by
                  rcases Finset.mem_union.mp hxLS with hxL | hxS
                  · have := hLmax hxL
                    simp only [leftMax, Finset.mem_filter, Finset.mem_univ, true_and] at this
                    omega
                  · exact hxS
                have hnotS₁ : x ∉ S₁ := fun hx₁ ↦ by
                  have := hS₁'.2.2 hx₁
                  simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and] at this
                  omega
                exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hnotS₁⟩)
              · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hxLS)
          · intro x hx
            simp only [rightMax, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Finset.mem_union.mp hx with hx2 | hxR
            · have := hS₂'.2.2 hx2
              simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and] at this
              omega
            · have := hRmem.2.2 hxR
              simp only [rightMax, Finset.mem_filter, Finset.mem_univ, true_and] at this
              omega
        have hL2 : L ∪ S₁ ∈ LSet n k (s + 1) := by
          simp only [LSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisjLS₁, hLcard, hS₁'.1]
            omega
          · intro x hx
            simp only [leftMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            by_cases hxi : x.val + k < i
            · exact Finset.mem_union_left _ (hLmin (by simp [leftMin, hxi]))
            · by_cases hxL : x ∈ L
              · exact Finset.mem_union_left _ hxL
              · have hxLS : x ∈ L ∪ S := by
                  by_contra hnot
                  have := hRmem.2.2 (Finset.mem_compl.mpr hnot)
                  simp only [rightMax, Finset.mem_filter, Finset.mem_univ, true_and] at this
                  omega
                have hxS : x ∈ S := (Finset.mem_union.mp hxLS).resolve_left hxL
                have hnotS₂ : x ∉ S \ S₁ := fun hx2 ↦ by
                  have := hS₂'.2.2 hx2
                  simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and] at this
                  omega
                have hxS₁ : x ∈ S₁ := by
                  by_contra h1
                  exact hnotS₂ (Finset.mem_sdiff.mpr ⟨hxS, h1⟩)
                exact Finset.mem_union_right _ hxS₁
          · intro x hx
            simp only [leftMax, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Finset.mem_union.mp hx with hxL | hxS₁
            · have := hLmax hxL
              simp only [leftMax, Finset.mem_filter, Finset.mem_univ, true_and] at this
              omega
            · have := hS₁'.2.2 hxS₁
              simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and] at this
              omega
        constructor
        · simp only [validPartitions, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨by simp [LSet, hLcard, hLmin, hLmax], hS₁mem⟩, hdisjLS₁, hR1⟩
        · simp only [validPartitions, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨hL2, hS₂mem⟩, ?_, ?_⟩
          · rw [Finset.disjoint_union_left]
            exact ⟨hdisjLS₂, Finset.disjoint_sdiff⟩
          · rw [hunion_eq]
            simp only [RSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hRmem
      constructor
      · intro l c hres
        have hmem := pickMin_mem Prod.snd hres
        rw [List.mem_filterMap] at hmem
        obtain ⟨S₁, hS₁list, hmatch⟩ := hmem
        have hS₁ : S₁ ∈ validSplits n k i s j S := Finset.mem_toList.mp hS₁list
        have hS₁sub : S₁ ⊆ S := by
          simp only [validSplits, Finset.mem_filter, Finset.mem_powerset] at hS₁
          exact hS₁.1
        obtain ⟨hpL, hpR⟩ := hstate_of_split S₁ hS₁
        cases htL : dpDecompTable d k i s (by omega) (by omega) L S₁ with
        | none => rw [htL] at hmatch; cases hmatch
        | some p₁ =>
          cases htR : dpDecompTable d k (s + 1) j (by omega) hjn (L ∪ S₁) (S \ S₁) with
          | none => rw [htL, htR] at hmatch; cases hmatch
          | some p₂ =>
            rw [htL, htR] at hmatch
            dsimp only at hmatch
            cases hmatch
            obtain ⟨hv₁, hc₁⟩ := (ihL L S₁ hpL).1 p₁.1 p₁.2 htL
            obtain ⟨hv₂, hc₂⟩ := (ihR (L ∪ S₁) (S \ S₁) hpR).1 p₂.1 p₂.2 htR
            have hv := hv₁.append (by omega) hsj Finset.disjoint_sdiff hv₂
            rw [Finset.union_sdiff_of_subset hS₁sub] at hv
            have hcompl1 : (L ∪ S₁)ᶜ = (S \ S₁) ∪ (L ∪ S)ᶜ := compl_union_split hdisjLS hS₁sub
            have hunion_eq : (L ∪ S₁) ∪ (S \ S₁) = L ∪ S := by
              rw [Finset.union_assoc, Finset.union_sdiff_of_subset hS₁sub]
            rw [hcompl1] at hc₁
            rw [hunion_eq] at hc₂
            refine ⟨hv, ?_⟩
            rw [hc₁, hc₂, d.split_validSubperm his hsj hjn hLcard hdisjLS hS₁sub hv₁ hv₂]
      · intro l' hv'
        obtain ⟨σ, hL, hR, hM, hsub⟩ :=
          exists_perm_extending hij hjn hLcard hScard hdisjLS hv'.1 hv'.2.1 hv'.2.2.1
        set l₁' := subperm σ i s
        set l₂' := subperm σ (s + 1) j
        set S₁ := midSet σ i s
        have hsp : l' = l₁' ++ l₂' := by
          rw [← hsub]
          exact subperm_split σ (i := i) (s := s) (j := j) (by omega) (by omega)
        have hlen₁' : l₁'.length = s + 1 - i := subperm_length σ (by omega) (by omega)
        have hlen₂' : l₂'.length = j + 1 - (s + 1) := subperm_length σ (by omega) hjn
        have hS₁sub : S₁ ⊆ S := by
          intro x hx
          rw [← hM, mem_midSet]
          rw [mem_midSet] at hx
          omega
        have hS₂eq : S \ S₁ = midSet σ (s + 1) j := by
          ext x
          rw [Finset.mem_sdiff, ← hM, mem_midSet, mem_midSet, mem_midSet]
          omega
        have hv₁' : ValidSubperm n k i s S₁ l₁' := by
          refine ⟨subperm_nodup σ i s, subperm_toFinset σ i s, hlen₁', fun t ht ↦ ?_⟩
          have ht' : t < l'.length := by rw [hsp, List.length_append]; omega
          have hget := hv'.2.2.2 t ht'
          simp only [hsp, List.getElem_append_left ht] at hget
          exact hget
        have hv₂' : ValidSubperm n k (s + 1) j (S \ S₁) l₂' := by
          refine ⟨subperm_nodup σ (s + 1) j, by rw [subperm_toFinset, hS₂eq], hlen₂',
            fun t ht ↦ ?_⟩
          have ht' : l₁'.length + t < l'.length := by rw [hsp, List.length_append]; omega
          have hget := hv'.2.2.2 (l₁'.length + t) ht'
          simp only [hsp, List.getElem_append_right (Nat.le_add_right l₁'.length t),
            Nat.add_sub_cancel_left] at hget
          have hidx : i + (l₁'.length + t) = (s + 1) + t := by omega
          rwa [hidx] at hget
        have hS₁_valid : S₁ ∈ validSplits n k i s j S := by
          simp only [validSplits, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨hS₁sub, ?_, ?_⟩
          · have hS₁card : S₁.card = s + 1 - i := by
              rw [← hv₁'.2.1, List.toFinset_card_of_nodup hv₁'.1, hv₁'.2.2.1]
            have hS₁max : S₁ ⊆ midMax n k i s := by
              intro x hx
              have hxmem : x ∈ l₁' := List.mem_toFinset.mp (hv₁'.2.1.symm ▸ hx)
              obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hxmem
              have hcl := hv₁'.2.2.2 t ht
              simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            have hS₂max : S \ S₁ ⊆ midMax n k (s + 1) j := by
              intro x hx
              have hxmem : x ∈ l₂' := List.mem_toFinset.mp (hv₂'.2.1.symm ▸ hx)
              obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hxmem
              have hcl := hv₂'.2.2.2 t ht
              simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            simp only [SSet, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hS₁card, ?_, hS₁max⟩
            intro x hx
            simp only [midMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hxS : x ∈ S := hSmin (by
              simp only [midMin, Finset.mem_filter, Finset.mem_univ, true_and]
              omega)
            by_contra hnot
            have hm := hS₂max (Finset.mem_sdiff.mpr ⟨hxS, hnot⟩)
            simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            omega
          · have hS₂card : (S \ S₁).card = j + 1 - (s + 1) := by
              rw [← hv₂'.2.1, List.toFinset_card_of_nodup hv₂'.1, hv₂'.2.2.1]
            have hS₁max : S₁ ⊆ midMax n k i s := by
              intro x hx
              have hxmem : x ∈ l₁' := List.mem_toFinset.mp (hv₁'.2.1.symm ▸ hx)
              obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hxmem
              have hcl := hv₁'.2.2.2 t ht
              simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            have hS₂max : S \ S₁ ⊆ midMax n k (s + 1) j := by
              intro x hx
              have hxmem : x ∈ l₂' := List.mem_toFinset.mp (hv₂'.2.1.symm ▸ hx)
              obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hxmem
              have hcl := hv₂'.2.2.2 t ht
              simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            simp only [SSet, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hS₂card, ?_, hS₂max⟩
            intro x hx
            simp only [midMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hxS : x ∈ S := hSmin (by
              simp only [midMin, Finset.mem_filter, Finset.mem_univ, true_and]
              omega)
            refine Finset.mem_sdiff.mpr ⟨hxS, fun hx₁ ↦ ?_⟩
            have hm := hS₁max hx₁
            simp only [midMax, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            omega
        obtain ⟨hpL, hpR⟩ := hstate_of_split S₁ hS₁_valid
        obtain ⟨l₁, c₁, htL, hle₁⟩ := (ihL L S₁ hpL).2 l₁' hv₁'
        obtain ⟨l₂, c₂, htR, hle₂⟩ := (ihR (L ∪ S₁) (S \ S₁) hpR).2 l₂' hv₂'
        have hcand_mem : (l₁ ++ l₂, c₁ + c₂ + d.h L (L ∪ S)ᶜ S₁ (S \ S₁)) ∈
            (validSplits n k i s j S).toList.filterMap (fun S₁ ↦
              match dpDecompTable d k i s (by omega) (by omega) L S₁,
                    dpDecompTable d k (s + 1) j (by omega) hjn (L ∪ S₁) (S \ S₁) with
              | some (l₁, c₁), some (l₂, c₂) =>
                some (l₁ ++ l₂, c₁ + c₂ + d.h L (L ∪ S)ᶜ S₁ (S \ S₁))
              | _, _ => none) := by
          rw [List.mem_filterMap]
          refine ⟨S₁, Finset.mem_toList.mpr hS₁_valid, ?_⟩
          rw [htL, htR]
        obtain ⟨⟨l, c⟩, hres, hle⟩ := pickMin_exists_le Prod.snd hcand_mem
        have hcompl1 : (L ∪ S₁)ᶜ = (S \ S₁) ∪ (L ∪ S)ᶜ := compl_union_split hdisjLS hS₁sub
        have hunion_eq : (L ∪ S₁) ∪ (S \ S₁) = L ∪ S := by
          rw [Finset.union_assoc, Finset.union_sdiff_of_subset hS₁sub]
        rw [hcompl1] at hle₁
        rw [hunion_eq] at hle₂
        refine ⟨l, c, hres, ?_⟩
        calc c ≤ c₁ + c₂ + d.h L (L ∪ S)ᶜ S₁ (S \ S₁) := hle
          _ ≤ d.g i s L ((S \ S₁) ∪ (L ∪ S)ᶜ) l₁' +
              d.g (s + 1) j (L ∪ S₁) (L ∪ S)ᶜ l₂' +
              d.h L (L ∪ S)ᶜ S₁ (S \ S₁) := add_le_add (add_le_add hle₁ hle₂) le_rfl
          _ = d.g i j L (L ∪ S)ᶜ (l₁' ++ l₂') :=
              (d.split_validSubperm his hsj hjn hLcard hdisjLS hS₁sub hv₁' hv₂').symm
          _ = d.g i j L (L ∪ S)ᶜ l' := by rw [← hsp]

/-- Convert a valid full-range list `l` into a permutation `Equiv.Perm (Fin n)`. -/
private noncomputable def permOfValidFull {n k : ℕ} {l : List (Fin n)} (hn : 0 < n)
    (hv : ValidSubperm n k 0 (n - 1) Finset.univ l) : Equiv.Perm (Fin n) :=
  let hlen : l.length = n := by have := hv.2.2.1; omega
  let f : Fin n → Fin n := fun t ↦ l[t.val]'(by omega)
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have h1 := (List.nodup_iff_injective_getElem.mp hv.1)
      (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab
    exact Fin.ext (congrArg (fun x : Fin l.length ↦ x.val) h1)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)

private theorem subperm_permOfValidFull {n k : ℕ} {l : List (Fin n)} (hn : 0 < n)
    (hv : ValidSubperm n k 0 (n - 1) Finset.univ l) :
    subperm (permOfValidFull hn hv) 0 (n - 1) = l := by
  have hlen : l.length = n := by have := hv.2.2.1; omega
  rw [subperm_full]
  apply List.ext_getElem (by simp [hlen])
  intro t ht _
  simp [permOfValidFull]

private theorem isKClose_permOfValidFull {n k : ℕ} {l : List (Fin n)} (hn : 0 < n)
    (hv : ValidSubperm n k 0 (n - 1) Finset.univ l) :
    IsKClose k (permOfValidFull hn hv) := by
  rw [isKClose_iff]
  intro i
  have hlen : l.length = n := by have := hv.2.2.1; omega
  have hcl := hv.2.2.2 i.val (by omega)
  simpa [permOfValidFull] using hcl

/-- **Dynamic programming solver for `k`-position-enhanced decomposable minimization problems**
(`lem:presort_decomp`, `arXiv:2502.00841` Section 4). -/
noncomputable def dpDecompMin {n : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  if hn : 0 < n then
    match h : dpDecompTable d k 0 (n - 1) (Nat.zero_le _) (by omega) ∅ Finset.univ with
    | some (l, c) =>
      have hroot : (∅, Finset.univ) ∈ validPartitions n k 0 (n - 1) := by
        have h1 := partition_mem_validPartitions (σ := (1 : Equiv.Perm (Fin n))) (isKClose_one k)
          (i := 0) (j := n - 1) (Nat.zero_le _) (by omega)
        have hmid : midSet (1 : Equiv.Perm (Fin n)) 0 (n - 1) = Finset.univ := by
          ext x
          simp only [mem_midSet, Finset.mem_univ, iff_true]
          have := x.isLt
          omega
        simpa only [leftSet_zero, hmid] using h1
      have hv := ((dpDecompTable_spec d k (n - 1) 0 (n - 1) (Nat.zero_le _) (by omega) rfl
        ∅ Finset.univ hroot).1 l c h).1
      permOfValidFull hn hv
    | none => 1
  else 1

/-- `dpDecompMin d k` always returns a `k`-close permutation. -/
theorem dpDecompMin_isKClose {n : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (k : ℕ) :
    IsKClose k (dpDecompMin d k) := by
  unfold dpDecompMin
  split_ifs with hn
  · split
    · exact isKClose_permOfValidFull hn _
    · exact isKClose_one k
  · exact isKClose_one k

/-- `dpDecompMin d k` achieves the exact minimum of `f` over all `k`-close permutations. -/
theorem dpDecompMin_le_of_isKClose {n : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (k : ℕ)
    {σ : Equiv.Perm (Fin n)} (hk : IsKClose k σ) :
    f (dpDecompMin d k) ≤ f σ := by
  by_cases hn : 0 < n
  · have hroot : (∅, Finset.univ) ∈ validPartitions n k 0 (n - 1) := by
      have h1 := partition_mem_validPartitions (σ := (1 : Equiv.Perm (Fin n))) (isKClose_one k)
        (i := 0) (j := n - 1) (Nat.zero_le _) (by omega)
      have hmid : midSet (1 : Equiv.Perm (Fin n)) 0 (n - 1) = Finset.univ := by
        ext x
        simp only [mem_midSet, Finset.mem_univ, iff_true]
        have := x.isLt
        omega
      simpa only [leftSet_zero, hmid] using h1
    have hspec := dpDecompTable_spec d k (n - 1) 0 (n - 1) (Nat.zero_le _) (by omega) rfl
      ∅ Finset.univ hroot
    have hmidσ : midSet σ 0 (n - 1) = Finset.univ := by
      ext x
      simp only [mem_midSet, Finset.mem_univ, iff_true]
      have := (σ.symm x).isLt
      omega
    have hvσ : ValidSubperm n k 0 (n - 1) Finset.univ (subperm σ 0 (n - 1)) := by
      rw [← hmidσ]
      exact validSubperm_subperm hk (Nat.zero_le _) (by omega)
    obtain ⟨l, c, hres, hle⟩ := hspec.2 (subperm σ 0 (n - 1)) hvσ
    obtain ⟨hv, hc⟩ := hspec.1 l c hres
    have hcompl : (∅ ∪ (Finset.univ : Finset (Fin n)))ᶜ = ∅ := by simp
    rw [hcompl] at hc hle
    have hdef : dpDecompMin d k = permOfValidFull hn hv := by
      unfold dpDecompMin
      simp only [hn, ↓reduceDIte]
      split
      next l' c' h' =>
        rw [hres] at h'
        cases h'
        rfl
      next h' =>
        rw [hres] at h'
        cases h'
    rw [hdef, d.root_eq, d.root_eq σ, subperm_permOfValidFull hn hv, ← hc]
    exact hle
  · have hn0 : n = 0 := by omega
    subst hn0
    have heq : dpDecompMin d k = σ := Subsingleton.elim _ _
    rw [heq]

/-- **Lemma 2 (`lem:presort_decomp`, minimization)**: if a decomposable minimization problem `f`
is `k`-position enhanced, then `dpDecompMin d k` returns a global minimizer of `f`. -/
theorem dpDecompMin_optimal {n : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (k : ℕ)
    (hpe : IsKPositionEnhancedMin f k) : IsOptimalMin f (dpDecompMin d k) := by
  obtain ⟨σStar, hopt, hk⟩ := isKPositionEnhancedMin_iff.mp hpe
  rw [isOptimalMin_iff]
  intro τ
  exact (dpDecompMin_le_of_isKClose d k hk).trans (hopt.le τ)

/-- **Dynamic programming solver for `k`-position-enhanced decomposable maximization problems**
(`lem:presort_decomp`, obtained by dualizing `dpDecompMin`). -/
noncomputable def dpDecompMax {n : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (k : ℕ) :
    Equiv.Perm (Fin n) :=
  dpDecompMin d.toDual k

/-- `dpDecompMax d k` always returns a `k`-close permutation. -/
theorem dpDecompMax_isKClose {n : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (k : ℕ) :
    IsKClose k (dpDecompMax d k) :=
  dpDecompMin_isKClose d.toDual k

/-- `dpDecompMax d k` achieves the exact maximum of `f` over all `k`-close permutations. -/
theorem dpDecompMax_ge_of_isKClose {n : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (k : ℕ)
    {σ : Equiv.Perm (Fin n)} (hk : IsKClose k σ) :
    f σ ≤ f (dpDecompMax d k) :=
  dpDecompMin_le_of_isKClose d.toDual k hk

/-- **Lemma 2 (`lem:presort_decomp`, maximization)**: if a decomposable maximization problem `f`
is `k`-position enhanced, then `dpDecompMax d k` returns a global maximizer of `f`. -/
theorem dpDecompMax_optimal {n : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : Equiv.Perm (Fin n) → α} (d : Decomposition f) (k : ℕ)
    (hpe : IsKPositionEnhancedMax f k) : IsOptimalMax f (dpDecompMax d k) := by
  obtain ⟨σStar, hopt, hk⟩ := isKPositionEnhancedMax_iff.mp hpe
  rw [isOptimalMax_iff]
  intro τ
  exact (hopt.ge τ).trans (dpDecompMax_ge_of_isKClose d k hk)

/-! ### Exact DP Tree Size and Transition-Count Bounds (`lem:presort_decomp`) -/

/-- Number of subproblem intervals visited in the balanced binary tree over `[i, j]`. -/
def dpDecompTreeNodes (i j : ℕ) : ℕ :=
  if j ≤ i + 1 then 1
  else
    let s := (i + j) / 2
    1 + dpDecompTreeNodes i s + dpDecompTreeNodes (s + 1) j
termination_by j - i

/-- The balanced binary tree over `[i, j]` visits at most `2 * (j - i) + 1` intervals. -/
theorem dpDecompTreeNodes_le (i j : ℕ) : dpDecompTreeNodes i j ≤ 2 * (j - i) + 1 := by
  induction h : j - i using Nat.strongRecOn generalizing i j with
  | ind m ih =>
    unfold dpDecompTreeNodes
    split_ifs with hlen
    · omega
    · dsimp only
      set s := (i + j) / 2
      have h1 := ih (s - i) (by omega) i s rfl
      have h2 := ih (j - (s + 1)) (by omega) (s + 1) j rfl
      omega

/-- Exact number of DP state-split evaluations performed across the entire tree over `[i, j]`. -/
def dpDecompWork (n k i j : ℕ) : ℕ :=
  if j ≤ i + 1 then
    (validPartitions n k i j).card * 2
  else
    let s := (i + j) / 2
    (∑ p ∈ validPartitions n k i j, (validSplits n k i s j p.2).card) +
      dpDecompWork n k i s + dpDecompWork n k (s + 1) j
termination_by j - i

/-- Total DP evaluations over `[i, j]` are bounded by `2 * dpDecompTreeNodes i j * 2^(8k)`
(and in fact by `dpDecompTreeNodes i j * 2^(8k)` for `k ≥ 1`). -/
theorem dpDecompWork_le (n k i j : ℕ) :
    dpDecompWork n k i j ≤ 2 * dpDecompTreeNodes i j * 2 ^ (8 * k) := by
  induction h : j - i using Nat.strongRecOn generalizing i j with
  | ind m ih =>
    unfold dpDecompWork dpDecompTreeNodes
    split_ifs with hlen
    · have hp := card_validPartitions_le n k i j
      have hpow : 2 ^ (6 * k) ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by omega) (by omega)
      calc (validPartitions n k i j).card * 2
          ≤ 2 ^ (6 * k) * 2 := Nat.mul_le_mul_right 2 hp
        _ ≤ 2 ^ (8 * k) * 2 := Nat.mul_le_mul_right 2 hpow
        _ = 2 * 1 * 2 ^ (8 * k) := by ring
    · dsimp only
      set s := (i + j) / 2
      have h1 := ih (s - i) (by omega) i s rfl
      have h2 := ih (j - (s + 1)) (by omega) (s + 1) j rfl
      have hnode : ∑ p ∈ validPartitions n k i j, (validSplits n k i s j p.2).card ≤
          2 ^ (8 * k) := by
        calc ∑ p ∈ validPartitions n k i j, (validSplits n k i s j p.2).card
            ≤ ∑ _p ∈ validPartitions n k i j, 2 ^ (2 * k) :=
              Finset.sum_le_sum fun p _ ↦ card_validSplits_le n k i s j p.2
          _ = (validPartitions n k i j).card * 2 ^ (2 * k) := by simp
          _ ≤ 2 ^ (6 * k) * 2 ^ (2 * k) :=
              Nat.mul_le_mul_right _ (card_validPartitions_le n k i j)
          _ = 2 ^ (8 * k) := by rw [← pow_add]; congr 1; omega
      have hnode2 : ∑ p ∈ validPartitions n k i j, (validSplits n k i s j p.2).card ≤
          2 * 1 * 2 ^ (8 * k) := by omega
      calc (∑ p ∈ validPartitions n k i j, (validSplits n k i s j p.2).card) +
              dpDecompWork n k i s + dpDecompWork n k (s + 1) j
          ≤ 2 * 1 * 2 ^ (8 * k) + 2 * dpDecompTreeNodes i s * 2 ^ (8 * k) +
              2 * dpDecompTreeNodes (s + 1) j * 2 ^ (8 * k) := by omega
        _ = 2 * (1 + dpDecompTreeNodes i s + dpDecompTreeNodes (s + 1) j) * 2 ^ (8 * k) := by ring

/-- **Running time bound of `lem:presort_decomp`**: across `[0, n - 1]`, the DP executes at most
`4 * n * 2^(8k)` state transitions; multiplying by `O(n^d)` per value evaluation yields
`O(n^(d+1) * 2^(8k))`, which is polynomial `O(n^(d + 1 + 8c))` when `k ≤ c * Nat.log 2 n`. -/
theorem dpDecompWork_root_le (n k : ℕ) (hn : 1 ≤ n) :
    dpDecompWork n k 0 (n - 1) ≤ 4 * n * 2 ^ (8 * k) := by
  have h1 := dpDecompWork_le n k 0 (n - 1)
  have h2 := dpDecompTreeNodes_le 0 (n - 1)
  have h3 : 2 * dpDecompTreeNodes 0 (n - 1) ≤ 4 * n := by omega
  exact h1.trans (Nat.mul_le_mul_right _ h3)

/-- When `k ≤ c * Nat.log 2 n` (`n ≥ 1`), the exponential factor `2^(8k)` is bounded by
`n^(8c)`, yielding a polynomial total DP transition count `≤ 4 * n^(8c + 1)`. -/
theorem dpDecompWork_root_poly_of_log {n k c : ℕ} (hn : 1 ≤ n) (hk : k ≤ c * Nat.log 2 n) :
    dpDecompWork n k 0 (n - 1) ≤ 4 * n ^ (8 * c + 1) := by
  have hpow : 2 ^ (8 * k) ≤ n ^ (8 * c) := by
    calc 2 ^ (8 * k) ≤ 2 ^ (8 * (c * Nat.log 2 n)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 8 hk)
      _ = (2 ^ Nat.log 2 n) ^ (8 * c) := by rw [← pow_mul]; congr 1; ring
      _ ≤ n ^ (8 * c) := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) (8 * c)
  calc dpDecompWork n k 0 (n - 1)
      ≤ 4 * n * 2 ^ (8 * k) := dpDecompWork_root_le n k hn
    _ ≤ 4 * n * n ^ (8 * c) := Nat.mul_le_mul_left _ hpow
    _ = 4 * n ^ (8 * c + 1) := by rw [pow_succ]; ring

end Papers.arxiv_2502_00841
