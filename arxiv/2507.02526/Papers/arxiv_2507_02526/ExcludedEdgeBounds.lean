module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.ParityAndInteractionConstraints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Excluded Edge Sets and High-Level Sequence-Subgraph Bounds

Set-theoretic decomposition of excluded arcs $B_k^*(n - 1) \setminus B(S, n)$ into degree-imbalance
and parity-exclusion subsets $U_{\mathrm{out}}, U_{\mathrm{in}}, P_{\mathrm{out}}, P_{\mathrm{in}}$
and the high-level sequence-subgraph bound of Section 2.6 (`arXiv:2507.02526v1`, Chris J. Mitchell
and Peter R. Wild, *New orientable sequences*, Lean with standard axioms):

1. **Excluded edge sets and cardinalities**:
   `excludedEdges` ($E(B_k^*(n - 1)) \setminus E(B(S, n))$), exact arc-balance identity
   `two_mul_add_card_excludedEdges`, and the four canonical excluded edge subsets
   `excludedOutUnequal`, `excludedInUnequal`, `excludedOutParity`, `excludedInParity` with exact
   cardinalities, membership properties, and mutual disjointness
   `disjoint_excludedOutUnequal_excludedOutParity` and
   `disjoint_excludedInUnequal_excludedInParity`.
2. **High-level bound (`sequenceSubgraph_arcCount_le_highLevel`)**:
   case split on $n = 2$, $n = 3$, $n = 4$, and $n \ge 5$ bounding $|B(S, n)|$ in terms of the four
   excluded sets and their pairwise intersections.

## Main declarations

- `excludedEdges`, `two_mul_add_card_excludedEdges`
- `excludedOutUnequal`, `excludedInUnequal`, `excludedOutParity`, `excludedInParity`
- `mem_excludedOutUnequal_prop`, `mem_excludedInUnequal_prop`, `mem_excludedOutParity_prop`,
  `mem_excludedInParity_prop`
- `card_excludedOutUnequal`, `card_excludedInUnequal`, `card_excludedOutParity`,
  `card_excludedInParity`
- `disjoint_excludedOutUnequal_excludedOutParity`, `disjoint_excludedInUnequal_excludedInParity`
- `sequenceSubgraph_arcCount_le_two`, `sequenceSubgraph_arcCount_le_three`,
  `sequenceSubgraph_arcCount_le_four`, `sequenceSubgraph_arcCount_le_general`,
  `sequenceSubgraph_arcCount_le_highLevel`

## Source correspondence

Formalizes Section 2.6 (`\label{lemma:bounds-high-level}`, lines 575–642) of
`arXiv:2507.02526` (`Orientable_tuple_construction_250703_w_bbl.tex`,
`arXiv:2507.02526v1`).

## Formalization notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2507_02526

/-! ### 1. Excluded Arc Sets and Their Exact Cardinalities -/

section ExcludedEdgeSets

/-- The `Finset` of `n`-tuples belonging to `asymDeBruijnDigraph k (n - 1)` ($B_k^*(n - 1)$)
that are absent from `sequenceSubgraph n S` ($B(S, n)$). -/
noncomputable def excludedEdges (k n : ℕ) [NeZero k] (S : ℤ → ZMod k) :
    Finset (Fin n → ZMod k) := by
  classical
  exact Finset.univ.filter
    fun u ↦ IsAsymmetricWord u ∧ ¬ (sequenceSubgraph n S).Adj (wordPrefix u) (wordSuffix u)

lemma excludedEdges_def (k n : ℕ) [NeZero k] (S : ℤ → ZMod k) :
    excludedEdges k n S = by
      classical
      exact Finset.univ.filter
        fun u ↦ IsAsymmetricWord u ∧ ¬ (sequenceSubgraph n S).Adj (wordPrefix u) (wordSuffix u) :=
  rfl

@[simp] theorem mem_excludedEdges {k n : ℕ} [NeZero k] {S : ℤ → ZMod k} {u : Fin n → ZMod k} :
    u ∈ excludedEdges k n S ↔
      IsAsymmetricWord u ∧ ¬ (sequenceSubgraph n S).Adj (wordPrefix u) (wordSuffix u) := by
  classical
  rw [excludedEdges_def, mem_filter]
  simp only [mem_univ, true_and]

/-- Exact arc-balance equation `2 * m + #(excludedEdges k n S) = k ^ n - k ^ ((n + 1) / 2)` for
any `k`-ary orientable sequence `S` of order `n` and period `m`. -/
theorem two_mul_add_card_excludedEdges {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) :
    2 * m + #(excludedEdges k n S) = k ^ n - k ^ ((n + 1) / 2) := by
  classical
  have hn := hS.isWindowSequence.two_le_n
  let A : Finset (Fin n → ZMod k) := univ.filter IsAsymmetricWord
  let B : Finset (Fin n → ZMod k) :=
    univ.filter fun u ↦ (sequenceSubgraph n S).Adj (wordPrefix u) (wordSuffix u)
  have hBA : B ⊆ A := fun u hu ↦ by
    simp only [B, mem_filter, mem_univ, true_and] at hu
    have hadj := sequenceSubgraph_le_asymDeBruijnDigraph hS hu
    rw [asymDeBruijnDigraph_eq_wordSubdigraph hn,
      wordSubdigraph_adj_wordPrefix_wordSuffix_iff hn] at hadj
    exact mem_filter.mpr ⟨mem_univ _, hadj⟩
  have hdiff : excludedEdges k n S = A \ B := by
    ext u
    simp only [mem_excludedEdges, A, B, mem_sdiff, mem_filter, mem_univ, true_and]
  have hA : #A = k ^ n - k ^ ((n + 1) / 2) := card_isAsymmetricWord_eq_sub_pow_div n
  have hB : #B = 2 * m := by
    have hseq := eq_wordSubdigraph_of_le_zmodDeBruijnDigraph hn
      (sequenceSubgraph_le_zmodDeBruijnDigraph n S)
    calc #B = (wordSubdigraph k n
          (fun u ↦ (sequenceSubgraph n S).Adj (wordPrefix u) (wordSuffix u))).arcCount := by
          rw [arcCount_wordSubdigraph hn]
      _ = (sequenceSubgraph n S).arcCount := by rw [← hseq]
      _ = 2 * m := arcCount_sequenceSubgraph hS
  have hcard_sdiff := card_sdiff_of_subset hBA
  have hle : #B ≤ #A := card_le_card hBA
  rw [← hdiff, hA, hB] at hcard_sdiff
  rw [hA, hB] at hle
  omega

/-- Outgoing arc selector used to build $U_{\mathrm{out}}$. -/
noncomputable def pickOutUnequal {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (a : Fin (n - 1) → ZMod k) : Fin n → ZMod k :=
  if h : 4 ≤ n ∧ ¬ IsUniformWord a ∧ ¬ IsAlternatingWord a ∧ IsLeftSemiSymmetric a then
    snocWord a
      (Classical.choose
        (exists_excluded_snocWord_of_isLeftSemiSymmetric_of_not_isAlternatingWord
          hS h.1 h.2.1 h.2.2.2 h.2.2.1))
  else snocWord a 0

private lemma injective_pickOutUnequal {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) : Injective (pickOutUnequal hS) := fun a₁ a₂ h ↦ by
  have hw : ∀ a, wordPrefix (pickOutUnequal hS a) = a := fun a ↦ by
    dsimp only [pickOutUnequal]; split_ifs <;> exact wordPrefix_snocWord a _
  simpa only [hw] using congrArg wordPrefix h

/-- The `Finset` $U_{\mathrm{out}}$ of outgoing arcs excluded by the unequal-degree constraint
at non-uniform non-alternating left-semi-symmetric `(n - 1)`-tuples (`4 ≤ n`). -/
noncomputable def excludedOutUnequal {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) : Finset (Fin n → ZMod k) :=
  if 4 ≤ n then
    (Finset.univ.filter
      (fun a ↦ ¬ IsUniformWord a ∧ ¬ IsAlternatingWord a ∧ IsLeftSemiSymmetric a)).image
      (pickOutUnequal hS)
  else ∅

/-- Incoming arc selector used to build $U_{\mathrm{in}}$. -/
noncomputable def pickInUnequal {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (a : Fin (n - 1) → ZMod k) : Fin n → ZMod k :=
  if h : 4 ≤ n ∧ ¬ IsUniformWord a ∧ ¬ IsAlternatingWord a ∧ IsRightSemiSymmetric a then
    consWord
      (Classical.choose
        (exists_excluded_consWord_of_isRightSemiSymmetric_of_not_isAlternatingWord
          hS h.1 h.2.1 h.2.2.2 h.2.2.1))
      a
  else consWord 0 a

private lemma injective_pickInUnequal {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) : Injective (pickInUnequal hS) := fun a₁ a₂ h ↦ by
  have hw : ∀ a, wordSuffix (pickInUnequal hS a) = a := fun a ↦ by
    dsimp only [pickInUnequal]; split_ifs <;> exact wordSuffix_consWord _ a
  simpa only [hw] using congrArg wordSuffix h

/-- The `Finset` $U_{\mathrm{in}}$ of incoming arcs excluded by the unequal-degree constraint
at non-uniform non-alternating right-semi-symmetric `(n - 1)`-tuples (`4 ≤ n`). -/
noncomputable def excludedInUnequal {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) : Finset (Fin n → ZMod k) :=
  if 4 ≤ n then
    (Finset.univ.filter
      (fun a ↦ ¬ IsUniformWord a ∧ ¬ IsAlternatingWord a ∧ IsRightSemiSymmetric a)).image
      (pickInUnequal hS)
  else ∅

/-- Outgoing arc selector used to build $P_{\mathrm{out}}$. -/
noncomputable def pickOutParity {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (a : Fin (n - 1) → ZMod k) : Fin n → ZMod k :=
  if h1 : Even k ∧ IsUniformWord a then
    snocWord a
      (Classical.choose (exists_excluded_snocWord_of_even_k_of_isUniformWord hS h1.1 h1.2))
  else if h2 : Odd k ∧ IsSymmetricWord a ∧ ¬ IsUniformWord a then
    snocWord a
      (Classical.choose
        (exists_excluded_snocWord_of_odd_k_of_isSymmetricWord hS h2.1 h2.2.1 h2.2.2))
  else snocWord a 0

private lemma injective_pickOutParity {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) : Injective (pickOutParity hS) := fun a₁ a₂ h ↦ by
  have hw : ∀ a, wordPrefix (pickOutParity hS a) = a := fun a ↦ by
    dsimp only [pickOutParity]; split_ifs <;> exact wordPrefix_snocWord a _
  simpa only [hw] using congrArg wordPrefix h

/-- The `Finset` $P_{\mathrm{out}}$ of outgoing arcs excluded by the degree-parity constraint at
uniform (if `Even k`) or symmetric non-uniform (if `Odd k`) `(n - 1)`-tuples. -/
noncomputable def excludedOutParity {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) : Finset (Fin n → ZMod k) := by
  classical
  exact if Even k then
    (Finset.univ.filter IsUniformWord).image (pickOutParity hS)
  else
    (Finset.univ.filter (fun a ↦ IsSymmetricWord a ∧ ¬ IsUniformWord a)).image
      (pickOutParity hS)

/-- Incoming arc selector used to build $P_{\mathrm{in}}$. -/
noncomputable def pickInParity {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (a : Fin (n - 1) → ZMod k) : Fin n → ZMod k :=
  if h1 : Even k ∧ IsUniformWord a then
    consWord
      (Classical.choose (exists_excluded_consWord_of_even_k_of_isUniformWord hS h1.1 h1.2)) a
  else if h2 : Odd k ∧ IsSymmetricWord a ∧ ¬ IsUniformWord a then
    consWord
      (Classical.choose
        (exists_excluded_consWord_of_odd_k_of_isSymmetricWord hS h2.1 h2.2.1 h2.2.2))
      a
  else consWord 0 a

private lemma injective_pickInParity {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) : Injective (pickInParity hS) := fun a₁ a₂ h ↦ by
  have hw : ∀ a, wordSuffix (pickInParity hS a) = a := fun a ↦ by
    dsimp only [pickInParity]; split_ifs <;> exact wordSuffix_consWord _ a
  simpa only [hw] using congrArg wordSuffix h

/-- The `Finset` $P_{\mathrm{in}}$ of incoming arcs excluded by the degree-parity constraint at
uniform (if `Even k`) or symmetric non-uniform (if `Odd k`) `(n - 1)`-tuples. -/
noncomputable def excludedInParity {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) : Finset (Fin n → ZMod k) := by
  classical
  exact if Even k then
    (Finset.univ.filter IsUniformWord).image (pickInParity hS)
  else
    (Finset.univ.filter (fun a ↦ IsSymmetricWord a ∧ ¬ IsUniformWord a)).image
      (pickInParity hS)

/-- Characterization of members `u ∈ excludedOutUnequal hS`. -/
theorem mem_excludedOutUnequal_prop {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    {hS : IsOrientableSequence k n m S} {u : Fin n → ZMod k}
    (hu : u ∈ excludedOutUnequal hS) :
    4 ≤ n ∧ u ∈ excludedEdges k n S ∧
      ¬ IsUniformWord (wordPrefix u) ∧ ¬ IsAlternatingWord (wordPrefix u) ∧
      IsLeftSemiSymmetric (wordPrefix u) := by
  dsimp only [excludedOutUnequal] at hu
  split_ifs at hu with hn
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    have ha' : ¬ IsUniformWord a ∧ ¬ IsAlternatingWord a ∧ IsLeftSemiSymmetric a :=
      (mem_filter.mp ha).2
    have hspec := Classical.choose_spec
      (exists_excluded_snocWord_of_isLeftSemiSymmetric_of_not_isAlternatingWord
        hS hn ha'.1 ha'.2.2 ha'.2.1)
    have hpick : pickOutUnequal hS a =
        snocWord a (Classical.choose
          (exists_excluded_snocWord_of_isLeftSemiSymmetric_of_not_isAlternatingWord
            hS hn ha'.1 ha'.2.2 ha'.2.1)) := by
      dsimp only [pickOutUnequal]
      simp only [hn, ha'.1, ha'.2.1, ha'.2.2, not_false_eq_true, and_self, ↓reduceDIte]
    rw [hpick, wordPrefix_snocWord]
    refine ⟨hn, mem_excludedEdges.mpr ⟨hspec.1, ?_⟩, ha'⟩
    simpa only [wordPrefix_snocWord] using hspec.2.2
  · exact (notMem_empty u hu).elim

/-- Characterization of members `u ∈ excludedInUnequal hS`. -/
theorem mem_excludedInUnequal_prop {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    {hS : IsOrientableSequence k n m S} {u : Fin n → ZMod k}
    (hu : u ∈ excludedInUnequal hS) :
    4 ≤ n ∧ u ∈ excludedEdges k n S ∧
      ¬ IsUniformWord (wordSuffix u) ∧ ¬ IsAlternatingWord (wordSuffix u) ∧
      IsRightSemiSymmetric (wordSuffix u) := by
  dsimp only [excludedInUnequal] at hu
  split_ifs at hu with hn
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    have ha' : ¬ IsUniformWord a ∧ ¬ IsAlternatingWord a ∧ IsRightSemiSymmetric a :=
      (mem_filter.mp ha).2
    have hspec := Classical.choose_spec
      (exists_excluded_consWord_of_isRightSemiSymmetric_of_not_isAlternatingWord
        hS hn ha'.1 ha'.2.2 ha'.2.1)
    have hpick : pickInUnequal hS a =
        consWord (Classical.choose
          (exists_excluded_consWord_of_isRightSemiSymmetric_of_not_isAlternatingWord
            hS hn ha'.1 ha'.2.2 ha'.2.1)) a := by
      dsimp only [pickInUnequal]
      simp only [hn, ha'.1, ha'.2.1, ha'.2.2, not_false_eq_true, and_self, ↓reduceDIte]
    rw [hpick, wordSuffix_consWord]
    refine ⟨hn, mem_excludedEdges.mpr ⟨hspec.1, ?_⟩, ha'⟩
    simpa only [wordSuffix_consWord] using hspec.2.2
  · exact (notMem_empty u hu).elim

/-- Characterization of members `u ∈ excludedOutParity hS`. -/
theorem mem_excludedOutParity_prop {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    {hS : IsOrientableSequence k n m S} {u : Fin n → ZMod k}
    (hu : u ∈ excludedOutParity hS) :
    u ∈ excludedEdges k n S ∧
      IsSymmetricWord (wordPrefix u) ∧
      (Even k → IsUniformWord (wordPrefix u)) ∧
      (Odd k → ¬ IsUniformWord (wordPrefix u)) := by
  dsimp only [excludedOutParity] at hu
  split_ifs at hu with hke
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    have hua : IsUniformWord a := (mem_filter.mp ha).2
    have hspec := Classical.choose_spec
      (exists_excluded_snocWord_of_even_k_of_isUniformWord hS hke hua)
    have hpick : pickOutParity hS a = snocWord a (Classical.choose
        (exists_excluded_snocWord_of_even_k_of_isUniformWord hS hke hua)) := by
      dsimp only [pickOutParity]
      simp only [hke, hua, and_self, ↓reduceDIte]
    rw [hpick, wordPrefix_snocWord]
    refine ⟨mem_excludedEdges.mpr ⟨hspec.1, ?_⟩, hua.isSymmetricWord, fun _ ↦ hua,
      fun hodd ↦ (Nat.not_odd_iff_even.mpr hke hodd).elim⟩
    simpa only [wordPrefix_snocWord] using hspec.2.2
  · have hko : Odd k := Nat.not_even_iff_odd.mp hke
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    have hsa : IsSymmetricWord a ∧ ¬ IsUniformWord a := (mem_filter.mp ha).2
    have hspec := Classical.choose_spec
      (exists_excluded_snocWord_of_odd_k_of_isSymmetricWord hS hko hsa.1 hsa.2)
    have hpick : pickOutParity hS a = snocWord a (Classical.choose
        (exists_excluded_snocWord_of_odd_k_of_isSymmetricWord hS hko hsa.1 hsa.2)) := by
      dsimp only [pickOutParity]
      simp only [hke, hko, hsa.1, hsa.2, not_false_eq_true, and_self, ↓reduceDIte]
    rw [hpick, wordPrefix_snocWord]
    refine ⟨mem_excludedEdges.mpr ⟨hspec.1, ?_⟩, hsa.1, fun hk ↦ (hke hk).elim, fun _ ↦ hsa.2⟩
    simpa only [wordPrefix_snocWord] using hspec.2.2

/-- Characterization of members `u ∈ excludedInParity hS`. -/
theorem mem_excludedInParity_prop {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    {hS : IsOrientableSequence k n m S} {u : Fin n → ZMod k}
    (hu : u ∈ excludedInParity hS) :
    u ∈ excludedEdges k n S ∧
      IsSymmetricWord (wordSuffix u) ∧
      (Even k → IsUniformWord (wordSuffix u)) ∧
      (Odd k → ¬ IsUniformWord (wordSuffix u)) := by
  dsimp only [excludedInParity] at hu
  split_ifs at hu with hke
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    have hua : IsUniformWord a := (mem_filter.mp ha).2
    have hspec := Classical.choose_spec
      (exists_excluded_consWord_of_even_k_of_isUniformWord hS hke hua)
    have hpick : pickInParity hS a = consWord (Classical.choose
        (exists_excluded_consWord_of_even_k_of_isUniformWord hS hke hua)) a := by
      dsimp only [pickInParity]
      simp only [hke, hua, and_self, ↓reduceDIte]
    rw [hpick, wordSuffix_consWord]
    refine ⟨mem_excludedEdges.mpr ⟨hspec.1, ?_⟩, hua.isSymmetricWord, fun _ ↦ hua,
      fun hodd ↦ (Nat.not_odd_iff_even.mpr hke hodd).elim⟩
    simpa only [wordSuffix_consWord] using hspec.2.2
  · have hko : Odd k := Nat.not_even_iff_odd.mp hke
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    have hsa : IsSymmetricWord a ∧ ¬ IsUniformWord a := (mem_filter.mp ha).2
    have hspec := Classical.choose_spec
      (exists_excluded_consWord_of_odd_k_of_isSymmetricWord hS hko hsa.1 hsa.2)
    have hpick : pickInParity hS a = consWord (Classical.choose
        (exists_excluded_consWord_of_odd_k_of_isSymmetricWord hS hko hsa.1 hsa.2)) a := by
      dsimp only [pickInParity]
      simp only [hke, hko, hsa.1, hsa.2, not_false_eq_true, and_self, ↓reduceDIte]
    rw [hpick, wordSuffix_consWord]
    refine ⟨mem_excludedEdges.mpr ⟨hspec.1, ?_⟩, hsa.1, fun hk ↦ (hke hk).elim, fun _ ↦ hsa.2⟩
    simpa only [wordSuffix_consWord] using hspec.2.2

/-- Exact cardinality of $U_{\mathrm{out}}$ for `4 ≤ n`. -/
theorem card_excludedOutUnequal {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (hn : 4 ≤ n) :
    #(excludedOutUnequal hS) =
      if Odd n then k ^ ((n + 1) / 2) - k ^ 2 else k ^ (n / 2) - k := by
  have hn1 : 1 ≤ n - 1 := by omega
  dsimp only [excludedOutUnequal]
  simp only [hn, ↓reduceIte]
  rw [card_image_of_injective _ (injective_pickOutUnequal hS),
    card_not_isUniformWord_and_not_isAlternatingWord_and_isLeftSemiSymmetric hn1]
  by_cases hodd : Odd n
  · have hev : Even (n - 1) := by obtain ⟨q, rfl⟩ := hodd; exact ⟨q, by omega⟩
    simp only [hodd, hev, ↓reduceIte, show n - 1 + 2 = n + 1 by omega]
  · have hev_n : Even n := Nat.not_odd_iff_even.mp hodd
    have hne_n1 : ¬ Even (n - 1) := by obtain ⟨q, rfl⟩ := hev_n; rintro ⟨r, hr⟩; omega
    simp only [hodd, hne_n1, ↓reduceIte, show n - 1 + 1 = n by omega]

/-- Exact cardinality of $U_{\mathrm{in}}$ for `4 ≤ n`. -/
theorem card_excludedInUnequal {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (hn : 4 ≤ n) :
    #(excludedInUnequal hS) =
      if Odd n then k ^ ((n + 1) / 2) - k ^ 2 else k ^ (n / 2) - k := by
  have hn1 : 1 ≤ n - 1 := by omega
  dsimp only [excludedInUnequal]
  simp only [hn, ↓reduceIte]
  rw [card_image_of_injective _ (injective_pickInUnequal hS),
    card_not_isUniformWord_and_not_isAlternatingWord_and_isRightSemiSymmetric hn1]
  by_cases hodd : Odd n
  · have hev : Even (n - 1) := by obtain ⟨q, rfl⟩ := hodd; exact ⟨q, by omega⟩
    simp only [hodd, hev, ↓reduceIte, show n - 1 + 2 = n + 1 by omega]
  · have hev_n : Even n := Nat.not_odd_iff_even.mp hodd
    have hne_n1 : ¬ Even (n - 1) := by obtain ⟨q, rfl⟩ := hev_n; rintro ⟨r, hr⟩; omega
    simp only [hodd, hne_n1, ↓reduceIte, show n - 1 + 1 = n by omega]

/-- Exact cardinality of $P_{\mathrm{out}}$: `k` when `Even k`, and `k ^ (n / 2) - k` when
`Odd k`. -/
theorem card_excludedOutParity {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) :
    #(excludedOutParity hS) = if Even k then k else k ^ (n / 2) - k := by
  have hn := hS.isWindowSequence.two_le_n
  have hn1 : 1 ≤ n - 1 := by omega
  dsimp only [excludedOutParity]
  split_ifs with hk
  · rw [card_image_of_injective _ (injective_pickOutParity hS), card_isUniformWord hn1]
  · rw [card_image_of_injective _ (injective_pickOutParity hS),
      card_isSymmetricWord_and_not_isUniformWord_eq_sub_pow_div hn1,
      show (n - 1 + 1) / 2 = n / 2 by omega]

/-- Exact cardinality of $P_{\mathrm{in}}$: `k` when `Even k`, and `k ^ (n / 2) - k` when `Odd k`.
-/
theorem card_excludedInParity {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) :
    #(excludedInParity hS) = if Even k then k else k ^ (n / 2) - k := by
  have hn := hS.isWindowSequence.two_le_n
  have hn1 : 1 ≤ n - 1 := by omega
  dsimp only [excludedInParity]
  split_ifs with hk
  · rw [card_image_of_injective _ (injective_pickInParity hS), card_isUniformWord hn1]
  · rw [card_image_of_injective _ (injective_pickInParity hS),
      card_isSymmetricWord_and_not_isUniformWord_eq_sub_pow_div hn1,
      show (n - 1 + 1) / 2 = n / 2 by omega]

/-- Outgoing excluded sets $U_{\mathrm{out}}$ and $P_{\mathrm{out}}$ are always disjoint. -/
theorem disjoint_excludedOutUnequal_excludedOutParity {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) :
    Disjoint (excludedOutUnequal hS) (excludedOutParity hS) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  obtain ⟨-, -, hnu, -, hl⟩ := mem_excludedOutUnequal_prop hu₁
  obtain ⟨-, hsym, -, -⟩ := mem_excludedOutParity_prop hu₂
  exact hnu (isUniformWord_of_isLeftSemiSymmetric_of_isSymmetricWord hl hsym)

/-- Incoming excluded sets $U_{\mathrm{in}}$ and $P_{\mathrm{in}}$ are always disjoint. -/
theorem disjoint_excludedInUnequal_excludedInParity {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) :
    Disjoint (excludedInUnequal hS) (excludedInParity hS) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  obtain ⟨-, -, hnu, -, hr⟩ := mem_excludedInUnequal_prop hu₁
  obtain ⟨-, hsym, -, -⟩ := mem_excludedInParity_prop hu₂
  exact hnu (isUniformWord_of_isRightSemiSymmetric_of_isSymmetricWord hr hsym)

end ExcludedEdgeSets

/-! ### 2. High-Level Sequence-Subgraph Bound (Section 2.6) -/

section HighLevelBounds

private lemma sequenceSubgraph_arcCount_add_card_excludedEdges {k n m : ℕ} [NeZero k]
    {S : ℤ → ZMod k} (hS : IsOrientableSequence k n m S) :
    ((sequenceSubgraph n S).arcCount : ℤ) + #(excludedEdges k n S) =
      (k : ℤ) ^ n - (k : ℤ) ^ ((n + 1) / 2) := by
  have hk2 : 2 ≤ k := hS.isWindowSequence.two_le_k
  have hn2 : 2 ≤ n := hS.isWindowSequence.two_le_n
  have harc : (sequenceSubgraph n S).arcCount = 2 * m := arcCount_sequenceSubgraph hS
  have htot : 2 * m + #(excludedEdges k n S) = k ^ n - k ^ ((n + 1) / 2) :=
    two_mul_add_card_excludedEdges hS
  have hpow_le : k ^ ((n + 1) / 2) ≤ k ^ n :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hz : ((2 * m + #(excludedEdges k n S) : ℕ) : ℤ) =
      ((k ^ n - k ^ ((n + 1) / 2) : ℕ) : ℤ) := congrArg Nat.cast htot
  rw [Nat.cast_add, Nat.cast_sub hpow_le] at hz
  rw [harc]
  push_cast at hz ⊢
  exact hz

/-- High-level upper bound on `|B(S, 2)|`: `k ^ 2 - k - |P_out|`. -/
theorem sequenceSubgraph_arcCount_le_two {k m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k 2 m S) :
    ((sequenceSubgraph 2 S).arcCount : ℤ) ≤
      (k : ℤ) ^ 2 - k - #(excludedOutParity hS) := by
  have htotZ := sequenceSubgraph_arcCount_add_card_excludedEdges hS
  have hsub_PO : excludedOutParity hS ⊆ excludedEdges k 2 S := fun u hu ↦
    (mem_excludedOutParity_prop hu).1
  have hcardZ : (#(excludedOutParity hS) : ℤ) ≤ #(excludedEdges k 2 S) := by
    exact_mod_cast card_le_card hsub_PO
  have hk_pow : (k : ℤ) ^ ((2 + 1) / 2) = (k : ℤ) := by norm_num
  rw [hk_pow] at htotZ
  linarith

/-- High-level upper bound on `|B(S, 3)|`: `k ^ 3 - k ^ 2 - |P_out| - |P_in| + |P_out ∩ P_in|`.
-/
theorem sequenceSubgraph_arcCount_le_three {k m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k 3 m S) :
    ((sequenceSubgraph 3 S).arcCount : ℤ) ≤
      (k : ℤ) ^ 3 - (k : ℤ) ^ 2 - #(excludedOutParity hS) - #(excludedInParity hS) +
        #(excludedOutParity hS ∩ excludedInParity hS) := by
  have htotZ := sequenceSubgraph_arcCount_add_card_excludedEdges hS
  have hsub_PO : excludedOutParity hS ⊆ excludedEdges k 3 S := fun u hu ↦
    (mem_excludedOutParity_prop hu).1
  have hsub_PI : excludedInParity hS ⊆ excludedEdges k 3 S := fun u hu ↦
    (mem_excludedInParity_prop hu).1
  have hcardZ : (#(excludedOutParity hS ∪ excludedInParity hS) : ℤ) ≤
      #(excludedEdges k 3 S) := by
    exact_mod_cast card_le_card (union_subset hsub_PO hsub_PI)
  have hunionZ : (#(excludedOutParity hS ∪ excludedInParity hS) : ℤ) +
      #(excludedOutParity hS ∩ excludedInParity hS) =
      #(excludedOutParity hS) + #(excludedInParity hS) := by
    exact_mod_cast card_union_add_card_inter (excludedOutParity hS) (excludedInParity hS)
  have hk_pow : (k : ℤ) ^ ((3 + 1) / 2) = (k : ℤ) ^ 2 := by norm_num
  rw [hk_pow] at htotZ
  linarith

/-- High-level upper bound on `|B(S, 4)|`: `k ^ 4 - k ^ 2 - |U_out| - |P_out|`. -/
theorem sequenceSubgraph_arcCount_le_four {k m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k 4 m S) :
    ((sequenceSubgraph 4 S).arcCount : ℤ) ≤
      (k : ℤ) ^ 4 - (k : ℤ) ^ 2 - #(excludedOutUnequal hS) - #(excludedOutParity hS) := by
  have htotZ := sequenceSubgraph_arcCount_add_card_excludedEdges hS
  have hsub_UO : excludedOutUnequal hS ⊆ excludedEdges k 4 S := fun u hu ↦
    (mem_excludedOutUnequal_prop hu).2.1
  have hsub_PO : excludedOutParity hS ⊆ excludedEdges k 4 S := fun u hu ↦
    (mem_excludedOutParity_prop hu).1
  have hcard : #(excludedOutUnequal hS ∪ excludedOutParity hS) ≤ #(excludedEdges k 4 S) :=
    card_le_card (union_subset hsub_UO hsub_PO)
  rw [card_union_of_disjoint (disjoint_excludedOutUnequal_excludedOutParity hS)] at hcard
  have hcardZ : (#(excludedOutUnequal hS) : ℤ) + #(excludedOutParity hS) ≤
      #(excludedEdges k 4 S) := by exact_mod_cast hcard
  have hk_pow : (k : ℤ) ^ ((4 + 1) / 2) = (k : ℤ) ^ 2 := by norm_num
  rw [hk_pow] at htotZ
  linarith

/-- General inclusion-exclusion upper bound on `|B(S, n)|` for any `IsOrientableSequence k n m S`.
-/
theorem sequenceSubgraph_arcCount_le_general {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) :
    ((sequenceSubgraph n S).arcCount : ℤ) ≤
      (k : ℤ) ^ n - (k : ℤ) ^ ⌈(n : ℚ) / 2⌉₊ -
        #(excludedOutUnequal hS) - #(excludedInUnequal hS) -
        #(excludedOutParity hS) - #(excludedInParity hS) +
        #(excludedOutUnequal hS ∩ excludedInParity hS) +
        #(excludedOutParity hS ∩ excludedInUnequal hS) +
        #(excludedOutUnequal hS ∩ excludedInUnequal hS) +
        #(excludedOutParity hS ∩ excludedInParity hS) := by
  classical
  have htotZ := sequenceSubgraph_arcCount_add_card_excludedEdges hS
  have hsub_UO : excludedOutUnequal hS ⊆ excludedEdges k n S := fun u hu ↦
    (mem_excludedOutUnequal_prop hu).2.1
  have hsub_UI : excludedInUnequal hS ⊆ excludedEdges k n S := fun u hu ↦
    (mem_excludedInUnequal_prop hu).2.1
  have hsub_PO : excludedOutParity hS ⊆ excludedEdges k n S := fun u hu ↦
    (mem_excludedOutParity_prop hu).1
  have hsub_PI : excludedInParity hS ⊆ excludedEdges k n S := fun u hu ↦
    (mem_excludedInParity_prop hu).1
  let A := excludedOutUnequal hS ∪ excludedOutParity hS
  let B := excludedInUnequal hS ∪ excludedInParity hS
  have hcard_all : #(A ∪ B) ≤ #(excludedEdges k n S) :=
    card_le_card (union_subset (union_subset hsub_UO hsub_PO) (union_subset hsub_UI hsub_PI))
  have hA : #A = #(excludedOutUnequal hS) + #(excludedOutParity hS) :=
    card_union_of_disjoint (disjoint_excludedOutUnequal_excludedOutParity hS)
  have hB : #B = #(excludedInUnequal hS) + #(excludedInParity hS) :=
    card_union_of_disjoint (disjoint_excludedInUnequal_excludedInParity hS)
  have hinter_sub : A ∩ B =
      ((excludedOutUnequal hS ∩ excludedInParity hS) ∪
        (excludedOutParity hS ∩ excludedInUnequal hS)) ∪
        ((excludedOutUnequal hS ∩ excludedInUnequal hS) ∪
        (excludedOutParity hS ∩ excludedInParity hS)) := by
    ext u; simp only [A, B, mem_inter, mem_union]; tauto
  have hinter_le : #(A ∩ B) ≤
      #(excludedOutUnequal hS ∩ excludedInParity hS) +
        #(excludedOutParity hS ∩ excludedInUnequal hS) +
        #(excludedOutUnequal hS ∩ excludedInUnequal hS) +
        #(excludedOutParity hS ∩ excludedInParity hS) := by
    rw [hinter_sub]
    calc #(((excludedOutUnequal hS ∩ excludedInParity hS) ∪
            (excludedOutParity hS ∩ excludedInUnequal hS)) ∪
            ((excludedOutUnequal hS ∩ excludedInUnequal hS) ∪
            (excludedOutParity hS ∩ excludedInParity hS)))
        ≤ #((excludedOutUnequal hS ∩ excludedInParity hS) ∪
            (excludedOutParity hS ∩ excludedInUnequal hS)) +
            #((excludedOutUnequal hS ∩ excludedInUnequal hS) ∪
            (excludedOutParity hS ∩ excludedInParity hS)) := card_union_le _ _
      _ ≤ (#(excludedOutUnequal hS ∩ excludedInParity hS) +
            #(excludedOutParity hS ∩ excludedInUnequal hS)) +
            (#(excludedOutUnequal hS ∩ excludedInUnequal hS) +
            #(excludedOutParity hS ∩ excludedInParity hS)) :=
          Nat.add_le_add (card_union_le _ _) (card_union_le _ _)
      _ = _ := by ring
  have h1 : (#(A ∪ B) : ℤ) + #(A ∩ B) = #A + #B := by
    exact_mod_cast card_union_add_card_inter A B
  have h2' : (#(A ∪ B) : ℤ) ≤ #(excludedEdges k n S) := by exact_mod_cast hcard_all
  have hA' : (#A : ℤ) = #(excludedOutUnequal hS) + #(excludedOutParity hS) := by
    exact_mod_cast hA
  have hB' : (#B : ℤ) = #(excludedInUnequal hS) + #(excludedInParity hS) := by
    exact_mod_cast hB
  have hinter' : (#(A ∩ B) : ℤ) ≤
      #(excludedOutUnequal hS ∩ excludedInParity hS) +
        #(excludedOutParity hS ∩ excludedInUnequal hS) +
        #(excludedOutUnequal hS ∩ excludedInUnequal hS) +
        #(excludedOutParity hS ∩ excludedInParity hS) := by exact_mod_cast hinter_le
  rw [nat_ceil_div_two n]; linarith

/-- High-level upper bound on `(sequenceSubgraph n S).arcCount` (`|B(S, n)|`) in terms of the four
excluded arc sets $U_{\mathrm{out}}, U_{\mathrm{in}}, P_{\mathrm{out}}, P_{\mathrm{in}}$ and
their pairwise intersections. -/
theorem sequenceSubgraph_arcCount_le_highLevel {k n m : ℕ} [NeZero k] {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) :
    (if n = 2 then
      ((sequenceSubgraph n S).arcCount : ℤ) ≤
        (k : ℤ) ^ 2 - k - #(excludedOutParity hS)
    else if n = 3 then
      ((sequenceSubgraph n S).arcCount : ℤ) ≤
        (k : ℤ) ^ 3 - (k : ℤ) ^ 2 - #(excludedOutParity hS) - #(excludedInParity hS) +
          #(excludedOutParity hS ∩ excludedInParity hS)
    else if n = 4 then
      ((sequenceSubgraph n S).arcCount : ℤ) ≤
        (k : ℤ) ^ 4 - (k : ℤ) ^ 2 - #(excludedOutUnequal hS) - #(excludedOutParity hS)
    else
      ((sequenceSubgraph n S).arcCount : ℤ) ≤
        (k : ℤ) ^ n - (k : ℤ) ^ ⌈(n : ℚ) / 2⌉₊ -
          #(excludedOutUnequal hS) - #(excludedInUnequal hS) -
          #(excludedOutParity hS) - #(excludedInParity hS) +
          #(excludedOutUnequal hS ∩ excludedInParity hS) +
          #(excludedOutParity hS ∩ excludedInUnequal hS) +
          #(excludedOutUnequal hS ∩ excludedInUnequal hS) +
          #(excludedOutParity hS ∩ excludedInParity hS)) := by
  split_ifs with h2 h3 h4
  · subst h2; exact sequenceSubgraph_arcCount_le_two hS
  · subst h3; exact sequenceSubgraph_arcCount_le_three hS
  · subst h4; exact sequenceSubgraph_arcCount_le_four hS
  · exact sequenceSubgraph_arcCount_le_general hS

end HighLevelBounds

end Papers.arxiv_2507_02526
