module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24546.ExampleLattice
public import Papers.arxiv_2512_24546.MainTheorem

/-!
# Explicit Examples and Subgroup-Lattice Non-Isomorphism Counterexample

This module formalizes Example 3.7 (`exam:pmn253case`), Example 3.9
(`exam:pmn253-product-extension`), Remark 3.11 (`eq:非同型だが束同型一致クラス`), and
Corollary 3.12 (line 1249) of Yuto Nogata, *"Non-isomorphic metacyclic
$p$-groups of split type with the same group zeta function"* (`arXiv:2512.24546`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2512_24546.isValidSplitPresentation_2_5_3_iff`: **Example 3.7**, Equation (3.15),
  characterizing the valid residues $k \in \{0, \dots, 31\}$ for $(p, m, n) = (2, 5, 3)$ as the
  $16$ odd residues.
* `Papers.arxiv_2512_24546.splitPresentation_2_5_3_iso_classes` and
  `Papers.arxiv_2512_24546.splitPresentation_2_5_3_reps_pairwise_nonMulEquiv`: **Example 3.7**,
  Equation (3.16), verifying the isomorphism classes among the $16$ valid parameters and pairwise
  non-isomorphism of the $8$ representatives $\{1, 3, 5, 7, 9, 15, 17, 31\}$.
* `Papers.arxiv_2512_24546.splitPresentation_2_5_3_zeta_classes`: **Example 3.7**,
  Equation (3.17), proving that the $8$ representatives partition into the three zeta-equality
  classes $\{1, 5, 9, 17\}$, $\{3\}$, and $\{7, 15, 31\}$.
* `Papers.arxiv_2512_24546.splitPresentation_2_5_3_prod_nonMulEquiv_same_zeta`: **Example 3.9**,
  showing that for any finite group $P'$ of odd order, the four direct products
  $G(2, 5, 3, k) \times P'$ ($k \in \{1, 5, 9, 17\}$) are pairwise non-isomorphic and have the
  same group zeta function.
* `Papers.arxiv_2512_24546.splitPresentation_2_5_3_not_subgroupLatticeIso_of_mem_7_15_31`,
  `Papers.arxiv_2512_24546.splitPresentation_2_5_3_not_subgroupLatticeIso_between_zeta_classes`,
  `Papers.arxiv_2512_24546.splitPresentation_2_5_3_7_15_not_subgroupLatticeIso`, and
  `Papers.arxiv_2512_24546.not_forall_subgroupLatticeIso_of_groupZeta_eq`: **Remark 3.11** and
  **Corollary 3.12**, proving that distinct $k \in \{7, 15, 31\}$ (and representatives from distinct
  zeta classes) give non-isomorphic subgroup lattices, refuting the converse of Lemma 3.10.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 3, Example 3.7 (`\label{exam:pmn253case}`, Eqs. (3.15)–(3.17)):
    `isValidSplitPresentation_2_5_3_iff`, `splitPresentation_2_5_3_iso_classes`,
    `splitPresentation_2_5_3_reps_pairwise_nonMulEquiv`, `splitPresentation_2_5_3_zeta_classes`.
  * Section 3, Example 3.9:
    `splitPresentation_2_5_3_prod_nonMulEquiv_same_zeta`.
  * Section 3, Remark 3.11 and Corollary 3.12 (line 1249):
    `splitPresentation_2_5_3_not_subgroupLatticeIso_of_mem_7_15_31`,
    `splitPresentation_2_5_3_not_subgroupLatticeIso_between_zeta_classes`,
    `splitPresentation_2_5_3_7_15_not_subgroupLatticeIso`,
    `not_forall_subgroupLatticeIso_of_groupZeta_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24546

/-! ### 1. Example 3.7: The Family $G(2, 5, 3, k)$ -/

/-- **Example 3.7, Equation (3.15)** (`arXiv:2512.24546`, Section 3): for $(p, m, n) = (2, 5, 3)$
and $0 \le k < 32$, $G(2, 5, 3, k)$ is valid if and only if $k$ is one of the $16$ odd residues
$\{1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31\}$. -/
theorem isValidSplitPresentation_2_5_3_iff {k : ℕ} (hk : k < 32) :
    IsValidSplitPresentation 2 5 3 (k : ℤ) ↔
      k ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31} : Finset ℕ) := by
  rw [isValidSplitPresentation_iff Nat.prime_two (by decide) (by decide)]
  revert k
  decide

/-- Validity condition $k^{2^3} \equiv 1 \pmod{2^5}$ for each of the $16$ odd residues in
$\{1, 3, \dots, 31\}$. -/
theorem two_five_three_cond {k : ℤ}
    (hk : k ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31} : Finset ℤ)) :
    (k : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := by
  revert k
  decide

/-- Validity condition $k^{2^3} \equiv 1 \pmod{2^5}$ for $k \in \{1, 5, 9, 17\}$. -/
theorem valid_of_mem_1_5_9_17 {k : ℤ}
    (hk : k ∈ ({1, 5, 9, 17} : Finset ℤ)) :
    (k : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := by
  revert k
  decide

/-- Validity condition $k^{2^3} \equiv 1 \pmod{2^5}$ for $k \in \{7, 15, 31\}$. -/
theorem valid_of_mem_7_15_31 {k : ℤ}
    (hk : k ∈ ({7, 15, 31} : Finset ℤ)) :
    (k : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := by
  revert k
  decide

/-- **Example 3.7, Equation (3.16)** (`arXiv:2512.24546`, Section 3): isomorphism witnesses within
each of the non-singleton isomorphism classes $\{3, 11, 19, 27\}$, $\{5, 13, 21, 29\}$,
$\{7, 23\}$, and $\{9, 25\}$ of $G(2, 5, 3, k)$. -/
theorem splitPresentation_2_5_3_iso_classes :
    (∀ k ∈ ({3, 11, 19, 27} : Finset ℤ),
      Nonempty (SplitMetacyclicPresentation 2 5 3 3 ≃* SplitMetacyclicPresentation 2 5 3 k)) ∧
    (∀ k ∈ ({5, 13, 21, 29} : Finset ℤ),
      Nonempty (SplitMetacyclicPresentation 2 5 3 5 ≃* SplitMetacyclicPresentation 2 5 3 k)) ∧
    Nonempty (SplitMetacyclicPresentation 2 5 3 7 ≃* SplitMetacyclicPresentation 2 5 3 23) ∧
    Nonempty (SplitMetacyclicPresentation 2 5 3 9 ≃* SplitMetacyclicPresentation 2 5 3 25) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [splitMetacyclicPresentation_mulEquiv_iff Nat.prime_two (by decide) (by decide)
      (by decide) (two_five_three_cond (by fin_cases hk <;> simp))]
    fin_cases hk
    · exact ⟨Units.mkOfMulEqOne 1 1 (by decide), by decide⟩
    · exact ⟨Units.mkOfMulEqOne 7 7 (by decide), by decide⟩
    · exact ⟨Units.mkOfMulEqOne 5 5 (by decide), by decide⟩
    · exact ⟨Units.mkOfMulEqOne 3 3 (by decide), by decide⟩
  · intro k hk
    rw [splitMetacyclicPresentation_mulEquiv_iff Nat.prime_two (by decide) (by decide)
      (by decide) (two_five_three_cond (by fin_cases hk <;> simp))]
    fin_cases hk
    · exact ⟨Units.mkOfMulEqOne 1 1 (by decide), by decide⟩
    · exact ⟨Units.mkOfMulEqOne 7 7 (by decide), by decide⟩
    · exact ⟨Units.mkOfMulEqOne 5 5 (by decide), by decide⟩
    · exact ⟨Units.mkOfMulEqOne 3 3 (by decide), by decide⟩
  · rw [splitMetacyclicPresentation_mulEquiv_iff Nat.prime_two (by decide) (by decide)
      (by decide) (by decide)]
    exact ⟨Units.mkOfMulEqOne 3 3 (by decide), by decide⟩
  · rw [splitMetacyclicPresentation_mulEquiv_iff Nat.prime_two (by decide) (by decide)
      (by decide) (by decide)]
    exact ⟨Units.mkOfMulEqOne 3 3 (by decide), by decide⟩

/-- **Example 3.7** (`arXiv:2512.24546`, Section 3): the eight representatives
$k \in \{1, 3, 5, 7, 9, 15, 17, 31\}$ yield pairwise non-isomorphic groups $G(2, 5, 3, k)$. -/
theorem splitPresentation_2_5_3_reps_pairwise_nonMulEquiv :
    ∀ k₁ ∈ ({1, 3, 5, 7, 9, 15, 17, 31} : Finset ℤ),
      ∀ k₂ ∈ ({1, 3, 5, 7, 9, 15, 17, 31} : Finset ℤ),
        k₁ ≠ k₂ →
        IsEmpty (SplitMetacyclicPresentation 2 5 3 k₁ ≃* SplitMetacyclicPresentation 2 5 3 k₂) := by
  intro k₁ hk₁ k₂ hk₂ hne
  rw [← not_nonempty_iff,
    splitMetacyclicPresentation_mulEquiv_iff Nat.prime_two (by decide) (by decide)
      (two_five_three_cond (by fin_cases hk₁ <;> simp))
      (two_five_three_cond (by fin_cases hk₂ <;> simp))]
  revert k₁ k₂
  decide

private lemma extPadicVal_two_eq_of_dvd {d : ℤ} {k : ℕ}
    (hd1 : ((2 ^ k : ℕ) : ℤ) ∣ d) (hd2 : ¬ ((2 ^ (k + 1) : ℕ) : ℤ) ∣ d) :
    extPadicVal 2 d = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_antisymm ?_ ((le_extPadicVal_iff_dvd (p := 2) k d).mpr hd1)
  by_contra hlt
  have hge : ((k + 1 : ℕ) : ℕ∞) ≤ extPadicVal 2 d := Order.add_one_le_of_lt (not_le.mp hlt)
  exact hd2 ((le_extPadicVal_iff_dvd (p := 2) (k + 1) d).mp hge)

private lemma extPadicVal_two_add_one_2_5_3 :
    extPadicVal 2 ((1 : ℤ) + 1) = 1 ∧
    extPadicVal 2 ((3 : ℤ) + 1) = 2 ∧
    extPadicVal 2 ((5 : ℤ) + 1) = 1 ∧
    extPadicVal 2 ((7 : ℤ) + 1) = 3 ∧
    extPadicVal 2 ((9 : ℤ) + 1) = 1 ∧
    extPadicVal 2 ((15 : ℤ) + 1) = 4 ∧
    extPadicVal 2 ((17 : ℤ) + 1) = 1 ∧
    extPadicVal 2 ((31 : ℤ) + 1) = 5 :=
  ⟨extPadicVal_two_eq_of_dvd (by decide) (by decide),
   extPadicVal_two_eq_of_dvd (by decide) (by decide),
   extPadicVal_two_eq_of_dvd (by decide) (by decide),
   extPadicVal_two_eq_of_dvd (by decide) (by decide),
   extPadicVal_two_eq_of_dvd (by decide) (by decide),
   extPadicVal_two_eq_of_dvd (by decide) (by decide),
   extPadicVal_two_eq_of_dvd (by decide) (by decide),
   extPadicVal_two_eq_of_dvd (by decide) (by decide)⟩

/-- **Example 3.7, Equation (3.17)** (`arXiv:2512.24546`, Section 3): among the eight isomorphism
representatives $\{1, 3, 5, 7, 9, 15, 17, 31\}$, the group zeta functions of $G(2, 5, 3, k)$
coincide within each of the three classes $\{1, 5, 9, 17\}$, $\{3\}$, and $\{7, 15, 31\}$, and
differ between distinct classes. -/
theorem splitPresentation_2_5_3_zeta_classes :
    (∀ k₁ ∈ ({1, 5, 9, 17} : Finset ℤ),
      ∀ k₂ ∈ ({1, 5, 9, 17} : Finset ℤ),
      groupZeta (SplitMetacyclicPresentation 2 5 3 k₁) =
        groupZeta (SplitMetacyclicPresentation 2 5 3 k₂)) ∧
    (∀ k₁ ∈ ({7, 15, 31} : Finset ℤ),
      ∀ k₂ ∈ ({7, 15, 31} : Finset ℤ),
      groupZeta (SplitMetacyclicPresentation 2 5 3 k₁) =
        groupZeta (SplitMetacyclicPresentation 2 5 3 k₂)) ∧
    (groupZeta (SplitMetacyclicPresentation 2 5 3 1) ≠
        groupZeta (SplitMetacyclicPresentation 2 5 3 3) ∧
      groupZeta (SplitMetacyclicPresentation 2 5 3 1) ≠
        groupZeta (SplitMetacyclicPresentation 2 5 3 7) ∧
      groupZeta (SplitMetacyclicPresentation 2 5 3 3) ≠
        groupZeta (SplitMetacyclicPresentation 2 5 3 7)) := by
  obtain ⟨hv1, hv3, hv5, hv7, hv9, hv15, hv17, hv31⟩ := extPadicVal_two_add_one_2_5_3
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ hk₁ k₂ hk₂
    have hiff :=
      groupZeta_two_eq_iff_of_lt (by decide : 1 ≤ 5) (by decide : 1 ≤ 3) (by decide : 3 < 5)
        (valid_of_mem_1_5_9_17 hk₁) (valid_of_mem_1_5_9_17 hk₂)
    rw [hiff]
    left
    fin_cases hk₁ <;> fin_cases hk₂ <;>
      simp only [hv1, hv5, hv9, hv17] <;> decide
  · intro k₁ hk₁ k₂ hk₂
    have hiff :=
      groupZeta_two_eq_iff_of_lt (by decide : 1 ≤ 5) (by decide : 1 ≤ 3) (by decide : 3 < 5)
        (valid_of_mem_7_15_31 hk₁) (valid_of_mem_7_15_31 hk₂)
    rw [hiff]
    right
    fin_cases hk₁ <;> fin_cases hk₂ <;>
      simp only [hv7, hv15, hv31, lt_min_iff] <;> decide
  · refine ⟨?_, ?_, ?_⟩
    · intro heq
      have hiff :=
        groupZeta_two_eq_iff_of_lt (by decide : 1 ≤ 5) (by decide : 1 ≤ 3) (by decide : 3 < 5)
          (by decide : ((1 : ℤ) : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1)
          (by decide : ((3 : ℤ) : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1)
      rw [hiff] at heq
      simp only [hv1, hv3, lt_min_iff] at heq
      revert heq; decide
    · intro heq
      have hiff :=
        groupZeta_two_eq_iff_of_lt (by decide : 1 ≤ 5) (by decide : 1 ≤ 3) (by decide : 3 < 5)
          (by decide : ((1 : ℤ) : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1)
          (by decide : ((7 : ℤ) : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1)
      rw [hiff] at heq
      simp only [hv1, hv7, lt_min_iff] at heq
      revert heq; decide
    · intro heq
      have hiff :=
        groupZeta_two_eq_iff_of_lt (by decide : 1 ≤ 5) (by decide : 1 ≤ 3) (by decide : 3 < 5)
          (by decide : ((3 : ℤ) : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1)
          (by decide : ((7 : ℤ) : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1)
      rw [hiff] at heq
      simp only [hv3, hv7, lt_min_iff] at heq
      revert heq; decide

/-! ### 2. Example 3.9: Direct Products with Odd-Order Finite Groups -/

/-- **Example 3.9** (`arXiv:2512.24546`, Section 3, `exam:pmn253-product-extension`): for any
finite group $P'$ with $2 \nmid |P'|$, the four groups $G(2, 5, 3, k) \times P'$ for
$k \in \{1, 5, 9, 17\}$ are pairwise non-isomorphic and have the same group zeta function. -/
theorem splitPresentation_2_5_3_prod_nonMulEquiv_same_zeta
    {P' : Type*} [Group P'] [Finite P'] (hpP' : ¬ 2 ∣ Nat.card P')
    {k₁ k₂ : ℤ}
    (hk₁ : k₁ ∈ ({1, 5, 9, 17} : Finset ℤ))
    (hk₂ : k₂ ∈ ({1, 5, 9, 17} : Finset ℤ))
    (hne : k₁ ≠ k₂) :
    IsEmpty ((SplitMetacyclicPresentation 2 5 3 k₁ × P') ≃*
        (SplitMetacyclicPresentation 2 5 3 k₂ × P')) ∧
      groupZeta (SplitMetacyclicPresentation 2 5 3 k₁ × P') =
        groupZeta (SplitMetacyclicPresentation 2 5 3 k₂ × P') := by
  have hc₁ : (k₁ : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := valid_of_mem_1_5_9_17 hk₁
  have hc₂ : (k₂ : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := valid_of_mem_1_5_9_17 hk₂
  have : Finite (SplitMetacyclicPresentation 2 5 3 k₁) :=
    finite_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hc₁
  have : Finite (SplitMetacyclicPresentation 2 5 3 k₂) :=
    finite_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hc₂
  have hp₁ := isPGroup_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hc₁
  have hp₂ := isPGroup_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hc₂
  have hnoniso :
      IsEmpty (SplitMetacyclicPresentation 2 5 3 k₁ ≃* SplitMetacyclicPresentation 2 5 3 k₂) :=
    splitPresentation_2_5_3_reps_pairwise_nonMulEquiv k₁ (by fin_cases hk₁ <;> simp)
      k₂ (by fin_cases hk₂ <;> simp) hne
  have hzeta : groupZeta (SplitMetacyclicPresentation 2 5 3 k₁) =
      groupZeta (SplitMetacyclicPresentation 2 5 3 k₂) :=
    splitPresentation_2_5_3_zeta_classes.1 k₁ hk₁ k₂ hk₂
  exact ⟨isEmpty_mulEquiv_prod_right_of_not_dvd Nat.prime_two hp₁ hp₂ hpP' hnoniso,
    groupZeta_prod_right_eq_of_not_dvd Nat.prime_two hp₁ hp₂ hpP' hzeta⟩

/-! ### 3. Remark 3.11 and Corollary 3.12: Failure of Converse of Lemma 3.10 -/

/-- **Remark 3.11 & Corollary 3.12** (`arXiv:2512.24546`, Section 3,
`eq:非同型だが束同型一致クラス`): for any distinct $k_1, k_2 \in \{7, 15, 31\}$, the groups
$G(2, 5, 3, k_1)$ and $G(2, 5, 3, k_2)$ have non-isomorphic subgroup lattices, separated by the
maximum upper-cover count of order-$4$ subgroups. -/
theorem splitPresentation_2_5_3_not_subgroupLatticeIso_of_mem_7_15_31 {k₁ k₂ : ℤ}
    (hk₁ : k₁ ∈ ({7, 15, 31} : Finset ℤ)) (hk₂ : k₂ ∈ ({7, 15, 31} : Finset ℤ))
    (hne : k₁ ≠ k₂) :
    IsEmpty (Subgroup (SplitMetacyclicPresentation 2 5 3 k₁) ≃o
      Subgroup (SplitMetacyclicPresentation 2 5 3 k₂)) := by
  refine ⟨fun Φ ↦ ?_⟩
  have hc₁ : (k₁ : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := valid_of_mem_7_15_31 hk₁
  have hc₂ : (k₂ : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := valid_of_mem_7_15_31 hk₂
  let e₁ := splitPresentationMulEquiv Nat.prime_two (by decide : 1 ≤ 3) hc₁
  let e₂ := splitPresentationMulEquiv Nat.prime_two (by decide : 1 ≤ 3) hc₂
  let Φ' := (e₁.symm.mapSubgroup.trans Φ).trans e₂.mapSubgroup
  exact (splitMetacyclicGroup_253_not_subgroupLatticeIso hk₁ hk₂ hne).false Φ'

/-- **Remark 3.11** (`arXiv:2512.24546`, Section 3): representatives in
$\{1, 3, 5, 7, 9, 15, 17, 31\}$ belonging to different group-zeta classes (namely $\{1, 5, 9, 17\}$,
$\{3\}$, and $\{7, 15, 31\}$) have non-isomorphic subgroup lattices. -/
theorem splitPresentation_2_5_3_not_subgroupLatticeIso_between_zeta_classes {k₁ k₂ : ℤ}
    (hk₁ : k₁ ∈ ({1, 3, 5, 7, 9, 15, 17, 31} : Finset ℤ))
    (hk₂ : k₂ ∈ ({1, 3, 5, 7, 9, 15, 17, 31} : Finset ℤ))
    (hdiff : ¬ ((k₁ ∈ ({1, 5, 9, 17} : Finset ℤ) ∧ k₂ ∈ ({1, 5, 9, 17} : Finset ℤ)) ∨
      (k₁ = 3 ∧ k₂ = 3) ∨
      (k₁ ∈ ({7, 15, 31} : Finset ℤ) ∧ k₂ ∈ ({7, 15, 31} : Finset ℤ)))) :
    IsEmpty (Subgroup (SplitMetacyclicPresentation 2 5 3 k₁) ≃o
      Subgroup (SplitMetacyclicPresentation 2 5 3 k₂)) := by
  refine ⟨fun Φ ↦ ?_⟩
  have hc₁ : (k₁ : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 :=
    two_five_three_cond (by fin_cases hk₁ <;> simp)
  have hc₂ : (k₂ : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 :=
    two_five_three_cond (by fin_cases hk₂ <;> simp)
  have : Finite (SplitMetacyclicPresentation 2 5 3 k₁) :=
    finite_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hc₁
  have : Finite (SplitMetacyclicPresentation 2 5 3 k₂) :=
    finite_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hc₂
  have hp₁ := isPGroup_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hc₁
  have hp₂ := isPGroup_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hc₂
  have hcard : Nat.card (SplitMetacyclicPresentation 2 5 3 k₁) =
      Nat.card (SplitMetacyclicPresentation 2 5 3 k₂) :=
    (natCard_splitMetacyclicPresentation Nat.prime_two (by decide) hc₁).trans
      (natCard_splitMetacyclicPresentation Nat.prime_two (by decide) hc₂).symm
  have hzeta := groupZeta_eq_of_subgroupLatticeIso Nat.prime_two hp₁ hp₂ hcard ⟨Φ⟩
  obtain ⟨hcls1, hcls7, hne13, hne17, hne37⟩ := splitPresentation_2_5_3_zeta_classes
  have hrep : ∀ k : ℤ, k ∈ ({1, 3, 5, 7, 9, 15, 17, 31} : Finset ℤ) →
      (k ∈ ({1, 5, 9, 17} : Finset ℤ) ∧
        groupZeta (SplitMetacyclicPresentation 2 5 3 k) =
          groupZeta (SplitMetacyclicPresentation 2 5 3 1)) ∨
      (k = 3 ∧
        groupZeta (SplitMetacyclicPresentation 2 5 3 k) =
          groupZeta (SplitMetacyclicPresentation 2 5 3 3)) ∨
      (k ∈ ({7, 15, 31} : Finset ℤ) ∧
        groupZeta (SplitMetacyclicPresentation 2 5 3 k) =
          groupZeta (SplitMetacyclicPresentation 2 5 3 7)) := by
    intro k hk
    fin_cases hk
    · exact Or.inl ⟨by decide, hcls1 1 (by decide) 1 (by decide)⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨by decide, hcls1 5 (by decide) 1 (by decide)⟩
    · exact Or.inr (Or.inr ⟨by decide, hcls7 7 (by decide) 7 (by decide)⟩)
    · exact Or.inl ⟨by decide, hcls1 9 (by decide) 1 (by decide)⟩
    · exact Or.inr (Or.inr ⟨by decide, hcls7 15 (by decide) 7 (by decide)⟩)
    · exact Or.inl ⟨by decide, hcls1 17 (by decide) 1 (by decide)⟩
    · exact Or.inr (Or.inr ⟨by decide, hcls7 31 (by decide) 7 (by decide)⟩)
  rcases hrep k₁ hk₁ with ⟨hm₁, hz₁⟩ | ⟨rfl, hz₁⟩ | ⟨hm₁, hz₁⟩ <;>
    rcases hrep k₂ hk₂ with ⟨hm₂, hz₂⟩ | ⟨rfl, hz₂⟩ | ⟨hm₂, hz₂⟩
  · exact hdiff (Or.inl ⟨hm₁, hm₂⟩)
  · exact hne13 (hz₁.symm.trans (hzeta.trans hz₂))
  · exact hne17 (hz₁.symm.trans (hzeta.trans hz₂))
  · exact hne13 (hz₂.symm.trans (hzeta.symm.trans hz₁))
  · exact hdiff (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact hne37 (hz₁.symm.trans (hzeta.trans hz₂))
  · exact hne17 (hz₂.symm.trans (hzeta.symm.trans hz₁))
  · exact hne37 (hz₂.symm.trans (hzeta.symm.trans hz₁))
  · exact hdiff (Or.inr (Or.inr ⟨hm₁, hm₂⟩))

/-- **Remark 3.11 & Corollary 3.12** (`arXiv:2512.24546`, Section 3): the groups $G(2, 5, 3, 7)$
and $G(2, 5, 3, 15)$ have non-isomorphic subgroup lattices. -/
theorem splitPresentation_2_5_3_7_15_not_subgroupLatticeIso :
    IsEmpty (Subgroup (SplitMetacyclicPresentation 2 5 3 7) ≃o
      Subgroup (SplitMetacyclicPresentation 2 5 3 15)) :=
  splitPresentation_2_5_3_not_subgroupLatticeIso_of_mem_7_15_31 (by decide) (by decide) (by decide)

/-- **Corollary 3.12** (`arXiv:2512.24546`, Section 3): in general, the converse of Lemma 3.10 does
not hold—there exist finite $p$-groups $G_1, G_2$ of the same order with
$\zeta_{G_1}(s) = \zeta_{G_2}(s)$ whose subgroup lattices are not isomorphic. -/
theorem not_forall_subgroupLatticeIso_of_groupZeta_eq :
    ¬ ∀ (p : ℕ), p.Prime →
      ∀ (G₁ G₂ : Type) [Group G₁] [Finite G₁] [Group G₂] [Finite G₂],
        IsPGroup p G₁ → IsPGroup p G₂ → Nat.card G₁ = Nat.card G₂ →
        groupZeta G₁ = groupZeta G₂ → Nonempty (Subgroup G₁ ≃o Subgroup G₂) := by
  intro hall
  have hk₇ : ((7 : ℤ) : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := by decide
  have hk₁₅ : ((15 : ℤ) : ZMod (2 ^ 5)) ^ (2 ^ 3) = 1 := by decide
  have hfin₇ := finite_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hk₇
  have hfin₁₅ := finite_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hk₁₅
  have := hfin₇
  have := hfin₁₅
  have hp₇ := isPGroup_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hk₇
  have hp₁₅ := isPGroup_splitMetacyclicPresentation Nat.prime_two (by decide : 1 ≤ 3) hk₁₅
  have hcard : Nat.card (SplitMetacyclicPresentation 2 5 3 7) =
      Nat.card (SplitMetacyclicPresentation 2 5 3 15) :=
    (natCard_splitMetacyclicPresentation Nat.prime_two (by decide) hk₇).trans
      (natCard_splitMetacyclicPresentation Nat.prime_two (by decide) hk₁₅).symm
  have hzeta : groupZeta (SplitMetacyclicPresentation 2 5 3 7) =
      groupZeta (SplitMetacyclicPresentation 2 5 3 15) :=
    splitPresentation_2_5_3_zeta_classes.2.1 7 (by decide) 15 (by decide)
  have hiso := hall 2 Nat.prime_two
    (SplitMetacyclicPresentation 2 5 3 7) (SplitMetacyclicPresentation 2 5 3 15)
    hp₇ hp₁₅ hcard hzeta
  exact splitPresentation_2_5_3_7_15_not_subgroupLatticeIso.false hiso.some

end Papers.arxiv_2512_24546
