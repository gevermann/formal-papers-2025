module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Chhajer, Sumana Hatui, Palash
   Sharma, "Finite groups with nearly half as many cyclic subgroups as elements",
   arXiv:2506.21163, https://arxiv.org/abs/2506.21163v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroupNum
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2506_21163.ConcreteGroups

import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_21163.HalfOrderMinusOneAndOdd
import Papers.arxiv_2506_21163.HalfOrderOneInvolution
import Papers.arxiv_2506_21163.HalfOrderThreeOrder32
import Papers.arxiv_2506_21163.HalfOrderThreeOrder48
import Papers.arxiv_2506_21163.HalfOrderThreeProps
import Papers.arxiv_2506_21163.KeyStep

/-!
# Main Classification Assembly and Pairwise Non-Isomorphism Checks

This module completes the top-level theorem assembly and pairwise non-isomorphism verifications
for Chhajer, Hatui, and Sharma (*Finite groups with nearly half as many cyclic subgroups as
elements*, `arXiv:2506.21163v2`) under standard Lean axioms:

1. **Rational-division formulations of the existence theorems**:
   - `infinitely_many_card_div_prime_rat`: auxiliary rational-division formulation of the infinite
     family with $|C(G)| = |G| / p$ for every prime $p$.
   - `theorem_mainresult_rat`: rational-division formulation of Theorem 1.1,
     giving infinite families with $|C(G)| = |G| / 2$, $|C(G)| = |G| / p^{q-1}$ (for odd prime $p$
     and prime $q \ne p$), and $|C(G)| = |G| / 2 + 2^k$ ($k \in \mathbb{N}$).
2. **Complete classification for $|C(G)| = |G| / 2$**:
   - `half_card_and_numInvolutions_eq_three_iff`, `theorem_mainresult_2_part_two`, and
     `theorem_mainresult_2_part_two_rat`: the exact $11$-group classification for
     $|C(G)| = |G| / 2$ and $\mathcal{O}_2(G) = 3$.
   - `theorem_mainresult_2` and `theorem_mainresult_2_rat`: full four-part theorem for
     $|C(G)| = |G| / 2$ (Theorem 1.2).
3. **Subtraction-guarded prime-divisor corollary for $\mathcal{O}_2(G) = 2r + 1$**:
   - `section4_lemma_part_two_sub`: explicit $1 \le r \le n - 3$ statement complementing
     `section4_lemma_part_two` (Lemma 3.9 item (2)), showing $G$ is a $\{2\}$-, $\{2, 3\}$-, or
     $\{2, 5\}$-group.
4. **Pairwise non-isomorphism checks for the $11$ groups with $\mathcal{O}_2(G) = 3$**:
   - Order $16$: $C_8 \times C_2 \not\cong M_{16}$.
   - Order $32$: pairwise non-isomorphism of `SmallGroup32_10`, `SmallGroup32_13`,
     `SmallGroup32_14`, and $Q_{16} \times C_2$ separated by maximum square-root multiplicities
     $8 < 12 < 16 < 20$.
   - Order $48$: complete pairwise non-isomorphism among $C_4 \times (\mathbb{Z}_3 \rtimes
     \mathbb{Z}_4)$, `SmallGroup48_12`, `SmallGroup48_13`, and $C_2 \times (\mathbb{Z}_3 \rtimes
     Q_8)$ (combining the three direct checks here with the three `SmallGroup48_12` checks from
     `ConcreteGroups`).

## Main declarations

* `Papers.arxiv_2506_21163.infinitely_many_card_div_prime_rat`
* `Papers.arxiv_2506_21163.theorem_mainresult_rat`
* `Papers.arxiv_2506_21163.half_card_and_numInvolutions_eq_three_iff`,
  `Papers.arxiv_2506_21163.theorem_mainresult_2_part_two`,
  `Papers.arxiv_2506_21163.theorem_mainresult_2_part_two_rat`,
  `Papers.arxiv_2506_21163.theorem_mainresult_2`,
  `Papers.arxiv_2506_21163.theorem_mainresult_2_rat`
* `Papers.arxiv_2506_21163.section4_lemma_part_two_sub`
* `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_zmod8_prod_zmod2_modular_two_one`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_smallGroup32_10_smallGroup32_13`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_smallGroup32_10_smallGroup32_14`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_smallGroup32_10_q16_prod_zmod2`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_smallGroup32_13_smallGroup32_14`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_smallGroup32_13_q16_prod_zmod2`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_smallGroup32_14_q16_prod_zmod2`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_zmod4_prod_z3Z4_smallGroup48_13`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_zmod4_prod_z3Z4_zmod2_prod_z3Q8`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_smallGroup48_13_zmod2_prod_z3Q8`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_zmod4_prod_z3Z4_smallGroup48_12`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_smallGroup48_13_smallGroup48_12`,
  `Papers.arxiv_2506_21163.not_nonempty_mulEquiv_smallGroup48_12_zmod2_prod_z3Q8`

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):
* Theorem 1.1 (`\label{mainresult}`, lines 183–185): `theorem_mainresult_rat` (together with
  auxiliary `infinitely_many_card_div_prime_rat` for $|C(G)| = |G| / p$).
* Theorem 1.2 (`\label{mainresult_2}`, lines 198–213, 561–566):
  `half_card_and_numInvolutions_eq_three_iff`, `theorem_mainresult_2_part_two`,
  `theorem_mainresult_2_part_two_rat`, `theorem_mainresult_2`, `theorem_mainresult_2_rat`.
* Lemma 3.9 unlabelled lemma item (2) (lines 721–727): `section4_lemma_part_two_sub`.
-/

public section

namespace Papers.arxiv_2506_21163

/-! ### 1. Rational-Division Existence Formulations -/

section MainExistenceAndBounds

/-- Auxiliary rational-division formulation of `infinitely_many_card_div_prime`: for every prime
$p$, there exist infinitely many pairwise non-isomorphic finite groups $G$ with
$|C(G)| = |G| / p$. -/
theorem infinitely_many_card_div_prime_rat (p : ℕ) (hp : p.Prime) :
    ∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, (Group.numCyclicSubgroups (f m) : ℚ) = (Nat.card (f m) : ℚ) / p := by
  obtain ⟨f, hG, hFin, hne, heq⟩ := infinitely_many_card_div_prime p hp
  refine ⟨f, hG, hFin, hne, fun m ↦ ?_⟩
  have hm : p * Group.numCyclicSubgroups (f m) = Nat.card (f m) := heq m
  have hq : ((p * Group.numCyclicSubgroups (f m) : ℕ) : ℚ) = (Nat.card (f m) : ℚ) :=
    congrArg Nat.cast hm
  push_cast at hq
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact eq_div_of_mul_eq hp0 (by linarith)

/-- Rational-division formulation of Theorem 1.1: for any odd prime $p$,
1. there exist infinitely many pairwise non-isomorphic finite groups $G$ with $|C(G)| = |G| / 2$;
2. for every prime $q \neq p$, there exist infinitely many pairwise non-isomorphic finite groups
   $G$ with $|C(G)| = |G| / p^{q-1}$;
3. for every $k \in \mathbb{N}$, there exist infinitely many pairwise non-isomorphic finite groups
   $G$ with $|C(G)| = |G| / 2 + 2^k$. -/
theorem theorem_mainresult_rat (p : ℕ) (hp : p.Prime) (hp_odd : Odd p) :
    (∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, (Group.numCyclicSubgroups (f m) : ℚ) = (Nat.card (f m) : ℚ) / 2) ∧
    (∀ q : ℕ, q.Prime → q ≠ p →
      ∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
        (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
        ∀ m, (Group.numCyclicSubgroups (f m) : ℚ) =
          (Nat.card (f m) : ℚ) / (p : ℚ) ^ (q - 1)) ∧
    (∀ k : ℕ, ∃ (f : ℕ → Type) (_ : ∀ m, Group (f m)) (_ : ∀ m, Finite (f m)),
      (∀ i j, i ≠ j → IsEmpty (f i ≃* f j)) ∧
      ∀ m, (Group.numCyclicSubgroups (f m) : ℚ) =
        (Nat.card (f m) : ℚ) / 2 + (2 : ℚ) ^ k) := by
  obtain ⟨h_half, h_pow, h_add⟩ := theorem_mainresult p hp hp_odd
  refine ⟨?_, fun q hq hqp ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨f, hG, hFin, hne, heq⟩ := h_half
    refine ⟨f, hG, hFin, hne, fun m ↦ ?_⟩
    have hm : 2 * Group.numCyclicSubgroups (f m) = Nat.card (f m) := heq m
    have hcast : ((2 * Group.numCyclicSubgroups (f m) : ℕ) : ℚ) = (Nat.card (f m) : ℚ) :=
      congrArg Nat.cast hm
    push_cast at hcast
    linarith
  · obtain ⟨f, hG, hFin, hne, heq⟩ := h_pow q hq hqp
    refine ⟨f, hG, hFin, hne, fun m ↦ ?_⟩
    have hm : Group.numCyclicSubgroups (f m) * p ^ (q - 1) = Nat.card (f m) := by
      rw [Nat.mul_comm]; exact heq m
    have hcast : ((Group.numCyclicSubgroups (f m) * p ^ (q - 1) : ℕ) : ℚ) =
        (Nat.card (f m) : ℚ) := congrArg Nat.cast hm
    rw [Nat.cast_mul, Nat.cast_pow] at hcast
    have hpq0 : (p : ℚ) ^ (q - 1) ≠ 0 := pow_ne_zero (q - 1) (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact eq_div_of_mul_eq hpq0 hcast
  · obtain ⟨f, hG, hFin, hne, heq⟩ := h_add k
    refine ⟨f, hG, hFin, hne, fun m ↦ ?_⟩
    have hm : 2 * Group.numCyclicSubgroups (f m) = Nat.card (f m) + 2 ^ (k + 1) := heq m
    have hcast : ((2 * Group.numCyclicSubgroups (f m) : ℕ) : ℚ) =
        ((Nat.card (f m) + 2 ^ (k + 1) : ℕ) : ℚ) := congrArg Nat.cast hm
    push_cast at hcast
    rw [pow_succ] at hcast
    linarith

end MainExistenceAndBounds

/-! ### 2. Complete Classification for $|C(G)| = |G| / 2$ -/

section MainResultTwo

/-- A finite group $G$ satisfies $2 |C(G)| = |G|$ and $\mathcal{O}_2(G) = 3$ if and only if $G$ is
isomorphic to one of the $11$ groups:
$C_8 \times C_2$, $M_{16}$, `SmallGroup32_10`, `SmallGroup32_13`, `SmallGroup32_14`,
$Q_{16} \times C_2$, $C_{12} \times C_2$, $C_4 \times (\mathbb{Z}_3 \rtimes \mathbb{Z}_4)$,
`SmallGroup48_12`, `SmallGroup48_13`, or $C_2 \times (\mathbb{Z}_3 \rtimes Q_8)$. -/
theorem half_card_and_numInvolutions_eq_three_iff {G : Type*} [Group G] [Finite G] :
    (2 * Group.numCyclicSubgroups G = Nat.card G ∧ Group.numInvolutions G = 3) ↔
      Nonempty (G ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* ModularMaximalCyclicGroup 2 1) ∨
        Nonempty (G ≃* SmallGroup32_10) ∨
        Nonempty (G ≃* SmallGroup32_13) ∨
        Nonempty (G ≃* SmallGroup32_14) ∨
        Nonempty (G ≃* QuaternionGroup 4 × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 4) × Z3SemidirectZ4) ∨
        Nonempty (G ≃* SmallGroup48_12) ∨
        Nonempty (G ≃* SmallGroup48_13) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8) := by
  constructor
  · intro h
    have hP2 := (half_card_numInvolutions_three_iff_propertyP2 G).mp h
    rcases (cyclicSubgroupCount_eight_or_twelve_of_propertyP2 hP2).2.2 with
      ⟨hc8, _⟩ | ⟨_, hc12⟩
    · rcases (lemma6_of_cyclicSubgroupCount hP2 hc8).2 with
        h1 | h2 | h3 | h4 | h5 | h6
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
    · rcases (lemma7_of_cyclicSubgroupCount hP2 hc12).2 with
        h7 | h8 | h9 | h10 | h11
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl h10)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr h11)))))))))
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_zmod8_prod_zmod2, natCard_zmod8_prod_zmod2,
        numInvolutions_zmod8_prod_zmod2]; decide
    · rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_modular_two_one, natCard_modular_two_one,
        numInvolutions_modular_two_one]; decide
    · rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_smallGroup32_10, natCard_smallGroup32_10,
        numInvolutions_smallGroup32_10]; decide
    · rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_smallGroup32_13, natCard_smallGroup32_13,
        numInvolutions_smallGroup32_13]; decide
    · rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_smallGroup32_14, natCard_smallGroup32_14,
        numInvolutions_smallGroup32_14]; decide
    · rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_q16_prod_zmod2, natCard_q16_prod_zmod2,
        numInvolutions_q16_prod_zmod2]; decide
    · rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_zmod12_prod_zmod2, natCard_zmod12_prod_zmod2,
        numInvolutions_zmod12_prod_zmod2]; decide
    · rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_zmod4_prod_z3SemidirectZ4, natCard_zmod4_prod_z3SemidirectZ4,
        numInvolutions_zmod4_prod_z3SemidirectZ4]; decide
    · rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_smallGroup48_12, natCard_smallGroup48_12,
        numInvolutions_smallGroup48_12]; decide
    · rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_smallGroup48_13, natCard_smallGroup48_13,
        numInvolutions_smallGroup48_13]; decide
    · rw [e.numCyclicSubgroups_eq, e.numInvolutions_eq, Nat.card_congr e.toEquiv,
        numCyclicSubgroups_zmod2_prod_z3SemidirectQ8, natCard_zmod2_prod_z3SemidirectQ8,
        numInvolutions_zmod2_prod_z3SemidirectQ8]; decide

/-- For a finite group $G$ satisfying $2 |C(G)| = |G|$, $\mathcal{O}_2(G) = 3$ if and only if $G$
is isomorphic to one of the $11$ groups $C_8 \times C_2$, $M_{16}$, `SmallGroup32_10`,
`SmallGroup32_13`, `SmallGroup32_14`, $Q_{16} \times C_2$, $C_{12} \times C_2$,
$C_4 \times (\mathbb{Z}_3 \rtimes \mathbb{Z}_4)$, `SmallGroup48_12`, `SmallGroup48_13`, or
$C_2 \times (\mathbb{Z}_3 \rtimes Q_8)$. -/
theorem theorem_mainresult_2_part_two {G : Type*} [Group G] [Finite G]
    (hC : 2 * Group.numCyclicSubgroups G = Nat.card G) :
    Group.numInvolutions G = 3 ↔
      Nonempty (G ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* ModularMaximalCyclicGroup 2 1) ∨
        Nonempty (G ≃* SmallGroup32_10) ∨
        Nonempty (G ≃* SmallGroup32_13) ∨
        Nonempty (G ≃* SmallGroup32_14) ∨
        Nonempty (G ≃* QuaternionGroup 4 × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 4) × Z3SemidirectZ4) ∨
        Nonempty (G ≃* SmallGroup48_12) ∨
        Nonempty (G ≃* SmallGroup48_13) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8) :=
  ⟨fun hinv ↦ half_card_and_numInvolutions_eq_three_iff.mp ⟨hC, hinv⟩,
   fun h ↦ (half_card_and_numInvolutions_eq_three_iff.mpr h).2⟩

/-- Rational-division form of `theorem_mainresult_2_part_two`. -/
theorem theorem_mainresult_2_part_two_rat {G : Type*} [Group G] [Finite G]
    (hC : (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2) :
    Group.numInvolutions G = 3 ↔
      Nonempty (G ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* ModularMaximalCyclicGroup 2 1) ∨
        Nonempty (G ≃* SmallGroup32_10) ∨
        Nonempty (G ≃* SmallGroup32_13) ∨
        Nonempty (G ≃* SmallGroup32_14) ∨
        Nonempty (G ≃* QuaternionGroup 4 × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 4) × Z3SemidirectZ4) ∨
        Nonempty (G ≃* SmallGroup48_12) ∨
        Nonempty (G ≃* SmallGroup48_13) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8) := by
  refine theorem_mainresult_2_part_two ?_
  exact_mod_cast (by linarith : 2 * (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ))

/-- **Complete four-part classification for $|C(G)| = |G| / 2$ (integer form)**:
let $G$ be a finite group with $2 |C(G)| = |G|$. Then:
1. $\mathcal{O}_2(G) = 1$ iff $G$ is isomorphic to $C_8$, $C_{12}$, $Q_{16}$, or
   $\mathbb{Z}_3 \rtimes Q_8$.
2. $\mathcal{O}_2(G) = 3$ iff $G$ is isomorphic to one of the $11$ groups $C_8 \times C_2$,
   $M_{16}$, `SmallGroup32_10`, `SmallGroup32_13`, `SmallGroup32_14`, $Q_{16} \times C_2$,
   $C_{12} \times C_2$, $C_4 \times (\mathbb{Z}_3 \rtimes \mathbb{Z}_4)$, `SmallGroup48_12`,
   `SmallGroup48_13`, or $C_2 \times (\mathbb{Z}_3 \rtimes Q_8)$.
3. $2 \mathcal{O}_2(G) + 6 = |G|$ iff $G \simeq^* C_8$.
4. Neither $2 \mathcal{O}_2(G) + 4 = |G|$ nor $2 \mathcal{O}_2(G) + 2 = |G|$ holds. -/
theorem theorem_mainresult_2 {G : Type*} [Group G] [Finite G]
    (hC : 2 * Group.numCyclicSubgroups G = Nat.card G) :
    (Group.numInvolutions G = 1 ↔
      Nonempty (G ≃* Multiplicative (ZMod 8)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 12)) ∨
        Nonempty (G ≃* QuaternionGroup 4) ∨
        Nonempty (G ≃* Z3SemidirectQ8)) ∧
    (Group.numInvolutions G = 3 ↔
      Nonempty (G ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* ModularMaximalCyclicGroup 2 1) ∨
        Nonempty (G ≃* SmallGroup32_10) ∨
        Nonempty (G ≃* SmallGroup32_13) ∨
        Nonempty (G ≃* SmallGroup32_14) ∨
        Nonempty (G ≃* QuaternionGroup 4 × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 4) × Z3SemidirectZ4) ∨
        Nonempty (G ≃* SmallGroup48_12) ∨
        Nonempty (G ≃* SmallGroup48_13) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8)) ∧
    (2 * Group.numInvolutions G + 6 = Nat.card G ↔
      Nonempty (G ≃* Multiplicative (ZMod 8))) ∧
    ¬ (2 * Group.numInvolutions G + 4 = Nat.card G ∨
      2 * Group.numInvolutions G + 2 = Nat.card G) :=
  ⟨theorem_mainresult_2_part_one hC,
   theorem_mainresult_2_part_two hC,
   theorem_mainresult_2_part_three hC,
   theorem_mainresult_2_part_four hC⟩

/-- **Complete four-part classification for $|C(G)| = |G| / 2$ (rational form)**:
let $G$ be a finite group with $|C(G)| = |G| / 2$ in $\mathbb{Q}$. Then:
1. $\mathcal{O}_2(G) = 1$ iff $G$ is isomorphic to $C_8$, $C_{12}$, $Q_{16}$, or
   $\mathbb{Z}_3 \rtimes Q_8$.
2. $\mathcal{O}_2(G) = 3$ iff $G$ is isomorphic to one of the $11$ groups $C_8 \times C_2$,
   $M_{16}$, `SmallGroup32_10`, `SmallGroup32_13`, `SmallGroup32_14`, $Q_{16} \times C_2$,
   $C_{12} \times C_2$, $C_4 \times (\mathbb{Z}_3 \rtimes \mathbb{Z}_4)$, `SmallGroup48_12`,
   `SmallGroup48_13`, or $C_2 \times (\mathbb{Z}_3 \rtimes Q_8)$.
3. $\mathcal{O}_2(G) = |G| / 2 - 3$ iff $G \simeq^* C_8$.
4. Neither $\mathcal{O}_2(G) = |G| / 2 - 2$ nor $\mathcal{O}_2(G) = |G| / 2 - 1$ holds. -/
theorem theorem_mainresult_2_rat {G : Type*} [Group G] [Finite G]
    (hC : (Group.numCyclicSubgroups G : ℚ) = (Nat.card G : ℚ) / 2) :
    (Group.numInvolutions G = 1 ↔
      Nonempty (G ≃* Multiplicative (ZMod 8)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 12)) ∨
        Nonempty (G ≃* QuaternionGroup 4) ∨
        Nonempty (G ≃* Z3SemidirectQ8)) ∧
    (Group.numInvolutions G = 3 ↔
      Nonempty (G ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* ModularMaximalCyclicGroup 2 1) ∨
        Nonempty (G ≃* SmallGroup32_10) ∨
        Nonempty (G ≃* SmallGroup32_13) ∨
        Nonempty (G ≃* SmallGroup32_14) ∨
        Nonempty (G ≃* QuaternionGroup 4 × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 4) × Z3SemidirectZ4) ∨
        Nonempty (G ≃* SmallGroup48_12) ∨
        Nonempty (G ≃* SmallGroup48_13) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8)) ∧
    ((Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 3 ↔
      Nonempty (G ≃* Multiplicative (ZMod 8))) ∧
    ¬ ((Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 2 ∨
      (Group.numInvolutions G : ℚ) = (Nat.card G : ℚ) / 2 - 1) :=
  ⟨theorem_mainresult_2_part_one_rat hC,
   theorem_mainresult_2_part_two_rat hC,
   theorem_mainresult_2_part_three_rat hC,
   theorem_mainresult_2_part_four_rat hC⟩

end MainResultTwo

/-! ### 3. Subtraction-Guarded Prime-Divisor Corollary -/

section SubtractionGuardedPrimeDivisors

/-- Prime-divisor restriction for $|G| = 2n$, $|C(G)| = n + r$, and $\mathcal{O}_2(G) = 2r + 1$
with $1 \le r \le n - 3$ (the hypothesis $1 \le r$ ensures $4 \le n$, avoiding natural-number
subtraction underflow in $n - 3$): $G$ is a $\{2\}$-group, $\{2, 3\}$-group, or $\{2, 5\}$-group
(equivalently, every prime dividing $|G|$ lies in $\{2, 3\}$, or every prime dividing $|G|$ lies
in $\{2, 5\}$). -/
theorem section4_lemma_part_two_sub {G : Type*} [Group G] [Finite G] {n r : ℕ}
    (hcard : Nat.card G = 2 * n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 3)
    (hC : Group.numCyclicSubgroups G = n + r)
    (hO2 : Group.numInvolutions G = 2 * r + 1) :
    (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 3) ∨
      (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 5) :=
  section4_lemma_part_two hcard (by omega) hC hO2

end SubtractionGuardedPrimeDivisors

/-! ### 4. Pairwise Non-Isomorphism Checks for $|C(G)| = |G|/2, \mathcal{O}_2(G) = 3$ -/

section PairwiseNonIsomorphism

/-- $C_8 \times C_2$ is commutative whereas `ModularMaximalCyclicGroup 2 1` ($M_{16}$) is not, so
they are not isomorphic. -/
theorem not_nonempty_mulEquiv_zmod8_prod_zmod2_modular_two_one :
    ¬ Nonempty
      ((Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ≃* ModularMaximalCyclicGroup 2 1) := by
  rintro ⟨e⟩
  have hcomm : IsMulCommutative (ModularMaximalCyclicGroup 2 1) :=
    ⟨⟨fun a b ↦ e.symm.injective (by simp [mul_comm])⟩⟩
  exact ModularMaximalCyclicGroup.not_isMulCommutative Nat.prime_two 1 hcomm

private lemma not_mulEquiv_of_sq_card_bound {G H : Type*} [Group G] [Group H]
    {m n : ℕ} (hmn : n < m)
    (hex : ∃ z : G, m ≤ Nat.card {g : G // g ^ 2 = z})
    (hbound : ∀ z : H, Nat.card {h : H // h ^ 2 = z} ≤ n) :
    ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  obtain ⟨z, hz⟩ := hex
  have hcongr : Nat.card {g : G // g ^ 2 = z} = Nat.card {h : H // h ^ 2 = e z} :=
    Nat.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨e g, by rw [← map_pow, hg]⟩
        invFun := fun ⟨h, hh⟩ ↦ ⟨e.symm h, by rw [← map_pow, hh, e.symm_apply_apply]⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (e.symm_apply_apply g)
        right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (e.apply_symm_apply h) }
  have := hbound (e z)
  omega

private lemma max_sq_smallGroup32_13 (z : SmallGroup32_13) :
    Nat.card {g : SmallGroup32_13 // g ^ 2 = z} ≤ 8 := by
  have : Finite SmallGroup32_13 :=
    Nat.finite_of_card_ne_zero (by rw [natCard_smallGroup32_13]; decide)
  let e : {g : SmallGroup32_13 // g ^ 2 = z} → Fin 4 × Bool := fun ⟨g, _⟩ ↦
    let i := Multiplicative.toAdd g.left
    let j := Multiplicative.toAdd g.right
    match j.val with
    | 0 => (0, decide (i.val < 4))
    | 2 => (1, decide (i.val < 4))
    | 1 => (⟨i.val / 2, by have := i.val_lt; omega⟩, true)
    | _ => (⟨i.val / 2, by have := i.val_lt; omega⟩, false)
  have he_inj : Function.Injective e := by
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ hinj
    obtain ⟨i₁, rfl⟩ := Multiplicative.ofAdd.surjective x₁
    obtain ⟨j₁, rfl⟩ := Multiplicative.ofAdd.surjective y₁
    obtain ⟨i₂, rfl⟩ := Multiplicative.ofAdd.surjective x₂
    obtain ⟨j₂, rfl⟩ := Multiplicative.ofAdd.surjective y₂
    have hsq := h₁.trans h₂.symm
    have hsq_eq : ∀ (i : ZMod 8) (j : ZMod 4),
        (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ : SmallGroup32_13) ^ 2 =
          ⟨Multiplicative.ofAdd (i + ((ZMod.unitOfCoprime 3 (by decide) ^
            (ZMod.cast j : ℤ) : (ZMod 8)ˣ) : ZMod 8) * i),
            Multiplicative.ofAdd (j + j)⟩ := fun i j ↦ by
      rw [sq]; apply SemidirectProduct.ext <;> simp [← ofAdd_add]
    rw [hsq_eq i₁ j₁, hsq_eq i₂ j₂, SemidirectProduct.ext_iff] at hsq
    obtain ⟨hleft, hright⟩ := hsq
    replace hleft := Multiplicative.ofAdd.injective hleft
    replace hright := Multiplicative.ofAdd.injective hright
    have hj_cases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    have hv2 : (2 : ZMod 4).val = 2 := by decide
    have hv3 : (3 : ZMod 4).val = 3 := by decide
    dsimp only [e] at hinj
    simp only [toAdd_ofAdd] at hinj
    have hj : j₁ = j₂ := by
      rcases hj_cases j₁ with rfl | rfl | rfl | rfl <;>
        rcases hj_cases j₂ with rfl | rfl | rfl | rfl
      · rfl
      · exfalso; revert hright; decide
      · simp only [ZMod.val_zero, hv2] at hinj
        exact absurd (congrArg Prod.fst hinj) (by decide : (0 : Fin 4) ≠ 1)
      · exfalso; revert hright; decide
      · exfalso; revert hright; decide
      · rfl
      · exfalso; revert hright; decide
      · simp only [hv3] at hinj
        exact absurd (congrArg Prod.snd hinj) (fun h ↦ Bool.noConfusion h)
      · simp only [ZMod.val_zero, hv2] at hinj
        exact absurd (congrArg Prod.fst hinj) (by decide : (1 : Fin 4) ≠ 0)
      · exfalso; revert hright; decide
      · rfl
      · exfalso; revert hright; decide
      · exfalso; revert hright; decide
      · simp only [hv3] at hinj
        exact absurd (congrArg Prod.snd hinj) (fun h ↦ Bool.noConfusion h)
      · exfalso; revert hright; decide
      · rfl
    subst hj
    have hi : i₁ = i₂ := by
      rcases hj_cases j₁ with rfl | rfl | rfl | rfl
      · simp only [ZMod.val_zero] at hinj
        have hsnd : decide (i₁.val < 4) = decide (i₂.val < 4) := congrArg Prod.snd hinj
        fin_cases i₁ <;> fin_cases i₂ <;>
          first | rfl | (exfalso; revert hsnd; decide) | (exfalso; revert hleft; decide)
      · have hfst : i₁.val / 2 = i₂.val / 2 := congrArg (fun p ↦ p.1.val) hinj
        fin_cases i₁ <;> fin_cases i₂ <;>
          first | rfl | (exfalso; revert hfst; decide) | (exfalso; revert hleft; decide)
      · simp only [hv2] at hinj
        have hsnd : decide (i₁.val < 4) = decide (i₂.val < 4) := congrArg Prod.snd hinj
        fin_cases i₁ <;> fin_cases i₂ <;>
          first | rfl | (exfalso; revert hsnd; decide) | (exfalso; revert hleft; decide)
      · simp only [hv3] at hinj
        have hfst : i₁.val / 2 = i₂.val / 2 := congrArg (fun p ↦ p.1.val) hinj
        fin_cases i₁ <;> fin_cases i₂ <;>
          first | rfl | (exfalso; revert hfst; decide) | (exfalso; revert hleft; decide)
    exact Subtype.ext (SemidirectProduct.ext (congrArg Multiplicative.ofAdd hi) rfl)
  have hle := Nat.card_le_card_of_injective e he_inj
  have hrhs : Nat.card (Fin 4 × Bool) = 8 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_bool]
  omega

private lemma exists_sq_12_smallGroup32_10 :
    ∃ z : SmallGroup32_10, 12 ≤ Nat.card {g : SmallGroup32_10 // g ^ 2 = z} := by
  refine ⟨⟨QuaternionGroup.a 2, 1⟩, ?_⟩
  let f : ({q : QuaternionGroup 2 // q ^ 2 = QuaternionGroup.a 2}) × Bool →
      {g : SmallGroup32_10 // g ^ 2 = ⟨QuaternionGroup.a 2, 1⟩} := fun ⟨⟨q, hq⟩, b⟩ ↦
    ⟨⟨q, cond b 1 (Multiplicative.ofAdd 2)⟩, by
      cases b
      · rw [sq]; apply SemidirectProduct.ext
        · simp only [Bool.cond_false, SemidirectProduct.mul_left,
            smallGroup32_10Action_ofAdd_two, MulAut.one_apply]
          simpa [sq] using hq
        · simp only [Bool.cond_false, SemidirectProduct.mul_right]; decide
      · rw [sq]; apply SemidirectProduct.ext
        · simp only [Bool.cond_true, SemidirectProduct.mul_left, map_one, MulAut.one_apply]
          simpa [sq] using hq
        · simp⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨q₁, hq₁⟩, b₁⟩ ⟨⟨q₂, hq₂⟩, b₂⟩ h
    have hq := congrArg (fun x ↦ x.1.left) h
    have hy := congrArg (fun x ↦ x.1.right) h
    dsimp only [f] at hq hy
    cases b₁ <;> cases b₂
    · exact Prod.ext (Subtype.ext hq) rfl
    · exact False.elim ((by decide : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1) hy)
    · exact False.elim ((by decide : (1 : Multiplicative (ZMod 4)) ≠ Multiplicative.ofAdd 2) hy)
    · exact Prod.ext (Subtype.ext hq) rfl
  let injQ : Fin 6 → {q : QuaternionGroup 2 // q ^ 2 = QuaternionGroup.a 2}
    | 0 => ⟨.a 1, by decide⟩
    | 1 => ⟨.a 3, by decide⟩
    | 2 => ⟨.xa 0, by decide⟩
    | 3 => ⟨.xa 1, by decide⟩
    | 4 => ⟨.xa 2, by decide⟩
    | 5 => ⟨.xa 3, by decide⟩
  have hinjQ : Function.Injective injQ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  have : Finite SmallGroup32_10 :=
    Nat.finite_of_card_ne_zero (by rw [natCard_smallGroup32_10]; decide)
  have hQ6 : 6 ≤ Nat.card {q : QuaternionGroup 2 // q ^ 2 = QuaternionGroup.a 2} := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective injQ hinjQ
  have h12 := Nat.card_le_card_of_injective f hf_inj
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [Nat.card_prod, hbool] at h12
  omega

private def q8SqCode : QuaternionGroup 2 → Fin 6
  | .a ⟨0, _⟩ => 0
  | .a ⟨1, _⟩ => 0
  | .a ⟨2, _⟩ => 1
  | .a ⟨3, _⟩ => 1
  | .xa ⟨0, _⟩ => 2
  | .xa ⟨1, _⟩ => 3
  | .xa ⟨2, _⟩ => 4
  | .xa ⟨3, _⟩ => 5

private lemma max_sq_smallGroup32_10 (z : SmallGroup32_10) :
    Nat.card {g : SmallGroup32_10 // g ^ 2 = z} ≤ 12 := by
  have : Finite SmallGroup32_10 :=
    Nat.finite_of_card_ne_zero (by rw [natCard_smallGroup32_10]; decide)
  let e : {g : SmallGroup32_10 // g ^ 2 = z} → Fin 6 × Bool :=
    fun ⟨g, _⟩ ↦ (q8SqCode g.left, decide ((Multiplicative.toAdd g.right).val < 2))
  have he_inj : Function.Injective e := by
    rintro ⟨⟨q₁, y₁⟩, h₁⟩ ⟨⟨q₂, y₂⟩, h₂⟩ hinj
    obtain ⟨j₁, rfl⟩ := Multiplicative.ofAdd.surjective y₁
    obtain ⟨j₂, rfl⟩ := Multiplicative.ofAdd.surjective y₂
    have hsq := h₁.trans h₂.symm
    have h10_sq : ∀ (q : QuaternionGroup 2) (j : ZMod 4),
        (⟨q, Multiplicative.ofAdd j⟩ : SmallGroup32_10) ^ 2 =
          ⟨q * (if j.val % 2 = 0 then q else q8SwapAut q), Multiplicative.ofAdd (j + j)⟩ :=
      fun q j ↦ by
        rw [sq]; apply SemidirectProduct.ext
        · change q * (if j.val % 2 = 0 then (1 : MulAut (QuaternionGroup 2)) else q8SwapAut) q = _
          split_ifs <;> rfl
        · simp [← ofAdd_add]
    rw [h10_sq q₁ j₁, h10_sq q₂ j₂, SemidirectProduct.ext_iff] at hsq
    obtain ⟨hleft, hright⟩ := hsq
    replace hright := Multiplicative.ofAdd.injective hright
    have hcode : q8SqCode q₁ = q8SqCode q₂ := congrArg Prod.fst hinj
    have hval : decide (j₁.val < 2) = decide (j₂.val < 2) := congrArg Prod.snd hinj
    have hj : j₁ = j₂ := by
      fin_cases j₁ <;> fin_cases j₂ <;>
        first | rfl | (exfalso; revert hval; decide) | (exfalso; revert hright; decide)
    subst hj
    have hsame_mul : q₁ * (if j₁.val % 2 = 0 then q₁ else q8SwapAut q₁) =
        q₂ * (if j₁.val % 2 = 0 then q₂ else q8SwapAut q₂) → q₁ = q₂ := by
      intro hm
      by_cases hev : j₁.val % 2 = 0
      · simp only [hev, ↓reduceIte] at hm
        rcases q₁ with i₁ | i₁ <;> rcases q₂ with i₂ | i₂ <;>
          fin_cases i₁ <;> fin_cases i₂ <;>
          first | rfl | (exfalso; revert hcode; decide) | (exfalso; revert hm; decide)
      · simp only [hev, ↓reduceIte] at hm
        rcases q₁ with i₁ | i₁ <;> rcases q₂ with i₂ | i₂ <;>
          fin_cases i₁ <;> fin_cases i₂ <;>
          first | rfl | (exfalso; revert hcode; decide) | (exfalso; revert hm; decide)
    exact Subtype.ext (SemidirectProduct.ext (hsame_mul hleft) rfl)
  have hle := Nat.card_le_card_of_injective e he_inj
  have hrhs : Nat.card (Fin 6 × Bool) = 12 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_bool]
  omega

private lemma exists_sq_16_smallGroup32_14 :
    ∃ z : SmallGroup32_14, 16 ≤ Nat.card {g : SmallGroup32_14 // g ^ 2 = z} := by
  refine ⟨⟨1, Multiplicative.ofAdd 2⟩, ?_⟩
  let f : ZMod 8 × Bool → {g : SmallGroup32_14 // g ^ 2 = ⟨1, Multiplicative.ofAdd 2⟩} :=
    fun ⟨i, b⟩ ↦ ⟨⟨Multiplicative.ofAdd i, Multiplicative.ofAdd (cond b 1 3)⟩, by
      rw [sq]; apply SemidirectProduct.ext
      · cases b <;> simp only [SemidirectProduct.mul_left, SplitMetacyclicGroup.action_ofAdd,
          Bool.cond_false, Bool.cond_true, ← ofAdd_add, ← ofAdd_zero]
        · rw [show ((ZMod.unitOfCoprime 7 (by decide) ^ (ZMod.cast (3 : ZMod 4) : ℤ) :
              (ZMod 8)ˣ) : ZMod 8) = 7 by decide]
          ring_nf; simp [show (8 : ZMod 8) = 0 by decide]
        · rw [show ((ZMod.unitOfCoprime 7 (by decide) ^ (ZMod.cast (1 : ZMod 4) : ℤ) :
              (ZMod 8)ˣ) : ZMod 8) = 7 by decide]
          ring_nf; simp [show (8 : ZMod 8) = 0 by decide]
      · cases b <;> simp only [SemidirectProduct.mul_right, Bool.cond_false, Bool.cond_true,
          ← ofAdd_add] <;> decide⟩
  have hf_inj : Function.Injective f := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦
    Prod.ext (Multiplicative.ofAdd.injective (congrArg (fun x ↦ x.1.left) h)) (by
      have hr := Multiplicative.ofAdd.injective (congrArg (fun x ↦ x.1.right) h)
      cases b₁ <;> cases b₂ <;> first | rfl | (exfalso; revert hr; decide))
  have : Finite SmallGroup32_14 :=
    Nat.finite_of_card_ne_zero (by rw [natCard_smallGroup32_14]; decide)
  have hle := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_bool] at hle
  omega

private lemma max_sq_smallGroup32_14 (z : SmallGroup32_14) :
    Nat.card {g : SmallGroup32_14 // g ^ 2 = z} ≤ 16 := by
  have : Finite SmallGroup32_14 :=
    Nat.finite_of_card_ne_zero (by rw [natCard_smallGroup32_14]; decide)
  let e : {g : SmallGroup32_14 // g ^ 2 = z} → ZMod 8 × Bool :=
    fun ⟨g, _⟩ ↦ (Multiplicative.toAdd g.left, decide ((Multiplicative.toAdd g.right).val < 2))
  have he_inj : Function.Injective e := by
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ hinj
    obtain ⟨i₁, rfl⟩ := Multiplicative.ofAdd.surjective x₁
    obtain ⟨j₁, rfl⟩ := Multiplicative.ofAdd.surjective y₁
    obtain ⟨i₂, rfl⟩ := Multiplicative.ofAdd.surjective x₂
    obtain ⟨j₂, rfl⟩ := Multiplicative.ofAdd.surjective y₂
    have hi : i₁ = i₂ := congrArg Prod.fst hinj
    subst hi
    have hval : decide (j₁.val < 2) = decide (j₂.val < 2) := congrArg Prod.snd hinj
    have hright : Multiplicative.ofAdd (j₁ + j₁) = Multiplicative.ofAdd (j₂ + j₂) := by
      have hr := congrArg SemidirectProduct.right (h₁.trans h₂.symm)
      simpa only [sq, SemidirectProduct.mul_right, ← ofAdd_add] using hr
    have hjj : j₁ + j₁ = j₂ + j₂ := Multiplicative.ofAdd.injective hright
    have hj : j₁ = j₂ := by
      fin_cases j₁ <;> fin_cases j₂ <;>
        first | rfl | (exfalso; revert hval; decide) | (exfalso; revert hjj; decide)
    exact Subtype.ext (SemidirectProduct.ext rfl (congrArg Multiplicative.ofAdd hj))
  have hle := Nat.card_le_card_of_injective e he_inj
  have hrhs : Nat.card (ZMod 8 × Bool) = 16 := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

private lemma exists_sq_20_q16_prod_zmod2 :
    ∃ z : QuaternionGroup 4 × Multiplicative (ZMod 2),
      20 ≤ Nat.card {g : QuaternionGroup 4 × Multiplicative (ZMod 2) // g ^ 2 = z} := by
  refine ⟨(QuaternionGroup.a 4, 1), ?_⟩
  let gQ : ZMod 8 ⊕ Bool → QuaternionGroup 4
    | Sum.inl i => QuaternionGroup.xa i
    | Sum.inr true => QuaternionGroup.a 2
    | Sum.inr false => QuaternionGroup.a 6
  let f : (ZMod 8 ⊕ Bool) × ZMod 2 →
      {g : QuaternionGroup 4 × Multiplicative (ZMod 2) //
        g ^ 2 = (QuaternionGroup.a 4, 1)} := fun ⟨s, j⟩ ↦
    ⟨(gQ s, Multiplicative.ofAdd j), by
      rw [Prod.pow_mk, Prod.mk.injEq]; constructor
      · rcases s with i | b
        · simp [gQ, sq]
        · cases b <;> decide
      · have hj_cases : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
        rcases hj_cases j with rfl | rfl <;> decide⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ h
    have hq : gQ s₁ = gQ s₂ := congrArg (fun x ↦ x.1.1) h
    have hj := Multiplicative.ofAdd.injective (congrArg (fun x ↦ x.1.2) h)
    refine Prod.ext ?_ hj
    rcases s₁ with i₁ | b₁ <;> rcases s₂ with i₂ | b₂
    · exact congrArg Sum.inl (QuaternionGroup.xa.inj hq)
    · exfalso; cases b₂ <;> nomatch hq
    · exfalso; cases b₁ <;> nomatch hq
    · cases b₁ <;> cases b₂ <;> first | rfl | (exfalso; revert hq; decide)
  have hle := Nat.card_le_card_of_injective f hf_inj
  have hlhs : Nat.card ((ZMod 8 ⊕ Bool) × ZMod 2) = 20 := by
    rw [Nat.card_prod, Nat.card_sum, Nat.card_zmod, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_bool]
  omega

/-- `SmallGroup32_10` is not isomorphic to `SmallGroup32_13`. -/
theorem not_nonempty_mulEquiv_smallGroup32_10_smallGroup32_13 :
    ¬ Nonempty (SmallGroup32_10 ≃* SmallGroup32_13) :=
  not_mulEquiv_of_sq_card_bound (by decide : 8 < 12)
    exists_sq_12_smallGroup32_10 max_sq_smallGroup32_13

/-- `SmallGroup32_10` is not isomorphic to `SmallGroup32_14`. -/
theorem not_nonempty_mulEquiv_smallGroup32_10_smallGroup32_14 :
    ¬ Nonempty (SmallGroup32_10 ≃* SmallGroup32_14) := fun ⟨e⟩ ↦
  not_mulEquiv_of_sq_card_bound (by decide : 12 < 16)
    exists_sq_16_smallGroup32_14 max_sq_smallGroup32_10 ⟨e.symm⟩

/-- `SmallGroup32_10` is not isomorphic to `QuaternionGroup 4 × Multiplicative (ZMod 2)`. -/
theorem not_nonempty_mulEquiv_smallGroup32_10_q16_prod_zmod2 :
    ¬ Nonempty (SmallGroup32_10 ≃* QuaternionGroup 4 × Multiplicative (ZMod 2)) := fun ⟨e⟩ ↦
  not_mulEquiv_of_sq_card_bound (by decide : 12 < 20)
    exists_sq_20_q16_prod_zmod2 max_sq_smallGroup32_10 ⟨e.symm⟩

/-- `SmallGroup32_13` is not isomorphic to `SmallGroup32_14`. -/
theorem not_nonempty_mulEquiv_smallGroup32_13_smallGroup32_14 :
    ¬ Nonempty (SmallGroup32_13 ≃* SmallGroup32_14) := fun ⟨e⟩ ↦
  not_mulEquiv_of_sq_card_bound (by decide : 8 < 16)
    exists_sq_16_smallGroup32_14 max_sq_smallGroup32_13 ⟨e.symm⟩

/-- `SmallGroup32_13` is not isomorphic to `QuaternionGroup 4 × Multiplicative (ZMod 2)`. -/
theorem not_nonempty_mulEquiv_smallGroup32_13_q16_prod_zmod2 :
    ¬ Nonempty (SmallGroup32_13 ≃* QuaternionGroup 4 × Multiplicative (ZMod 2)) := fun ⟨e⟩ ↦
  not_mulEquiv_of_sq_card_bound (by decide : 8 < 20)
    exists_sq_20_q16_prod_zmod2 max_sq_smallGroup32_13 ⟨e.symm⟩

/-- `SmallGroup32_14` is not isomorphic to `QuaternionGroup 4 × Multiplicative (ZMod 2)`. -/
theorem not_nonempty_mulEquiv_smallGroup32_14_q16_prod_zmod2 :
    ¬ Nonempty (SmallGroup32_14 ≃* QuaternionGroup 4 × Multiplicative (ZMod 2)) := fun ⟨e⟩ ↦
  not_mulEquiv_of_sq_card_bound (by decide : 16 < 20)
    exists_sq_20_q16_prod_zmod2 max_sq_smallGroup32_14 ⟨e.symm⟩

/-- `Multiplicative (ZMod 4) × Z3SemidirectZ4` is not isomorphic to `SmallGroup48_13`:
`(Multiplicative.ofAdd 1, 1)` is a central element of order `4` in the former, whereas every
central element of `SmallGroup48_13` squares to `1`. -/
theorem not_nonempty_mulEquiv_zmod4_prod_z3Z4_smallGroup48_13 :
    ¬ Nonempty (Multiplicative (ZMod 4) × Z3SemidirectZ4 ≃* SmallGroup48_13) := by
  rintro ⟨e⟩
  have hcenter_sq : ∀ z ∈ Subgroup.center SmallGroup48_13, z ^ 2 = 1 := by
    rintro ⟨x, y⟩ hz
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [Subgroup.mem_center_iff] at hz
    have ha := hz ⟨Multiplicative.ofAdd 1, 1⟩
    have hs := hz ⟨1, Multiplicative.ofAdd 1⟩
    rw [← ofAdd_zero] at ha hs
    simp only [SemidirectProduct.ext_iff, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SplitMetacyclicGroup.action_ofAdd, ← ofAdd_add, zero_add, add_zero, mul_zero,
      mul_one] at ha hs
    replace ha := Multiplicative.ofAdd.injective ha.1
    replace hs := Multiplicative.ofAdd.injective hs.1
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
      (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) j
    have hj : j = 0 ∨ j = 2 := by
      have hm0 : (-1 : (ZMod 12)ˣ) ^ (ZMod.cast (0 : ZMod 4) : ℤ) = 1 := by decide
      have hm1 : (-1 : (ZMod 12)ˣ) ^ (ZMod.cast (1 : ZMod 4) : ℤ) = -1 := by decide
      have hm3 : (-1 : (ZMod 12)ˣ) ^ (ZMod.cast (3 : ZMod 4) : ℤ) = -1 := by decide
      rcases hj_cases with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        rw [hm0, hm1, Units.val_neg, Units.val_one, one_mul, add_comm 1 i] at ha
        exact absurd (add_left_cancel ha) (by decide)
      · exact Or.inr rfl
      · exfalso
        rw [hm0, hm3, Units.val_neg, Units.val_one, one_mul, add_comm 1 i] at ha
        exact absurd (add_left_cancel ha) (by decide)
    have hi : i + i = 0 := by
      have hm1 : (-1 : (ZMod 12)ˣ) ^ (ZMod.cast (1 : ZMod 4) : ℤ) = -1 := by decide
      rw [hm1, Units.val_neg, Units.val_one, neg_one_mul] at hs
      calc
        i + i = i + (-i) := congrArg (i + ·) hs.symm
        _ = 0 := add_neg_cancel i
    rw [sq]; apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.one_left,
        SplitMetacyclicGroup.action_ofAdd, ← ofAdd_add]
      rcases hj with rfl | rfl
      · have hu : (-1 : (ZMod 12)ˣ) ^ (ZMod.cast (0 : ZMod 4) : ℤ) = 1 := by decide
        rw [hu, Units.val_one, one_mul, hi, ofAdd_zero]
      · have hu : (-1 : (ZMod 12)ˣ) ^ (ZMod.cast (2 : ZMod 4) : ℤ) = 1 := by decide
        rw [hu, Units.val_one, one_mul, hi, ofAdd_zero]
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.one_right, ← ofAdd_add]
      rcases hj with rfl | rfl <;> decide
  let w : Multiplicative (ZMod 4) × Z3SemidirectZ4 := (Multiplicative.ofAdd 1, 1)
  have hw_mem : w ∈ Subgroup.center (Multiplicative (ZMod 4) × Z3SemidirectZ4) :=
    Subgroup.mem_center_iff.mpr fun ⟨u, _⟩ ↦ Prod.ext (mul_comm u _) (by simp [w])
  have he_mem : e w ∈ Subgroup.center SmallGroup48_13 :=
    Subgroup.mem_center_iff.mpr fun g ↦ by
      have hcomm := congrArg e (Subgroup.mem_center_iff.mp hw_mem (e.symm g))
      simpa only [map_mul, e.apply_symm_apply] using hcomm
  have hsq : w ^ 2 = 1 :=
    e.injective (by rw [map_pow, map_one]; exact hcenter_sq (e w) he_mem)
  exact (by decide : w ^ 2 ≠ 1) hsq

/-- `Multiplicative (ZMod 4) × Z3SemidirectZ4` is not isomorphic to
`Multiplicative (ZMod 2) × Z3SemidirectQ8`: the former has a central element of order `4`, whereas
every central element of the latter squares to `1`. -/
theorem not_nonempty_mulEquiv_zmod4_prod_z3Z4_zmod2_prod_z3Q8 :
    ¬ Nonempty
      (Multiplicative (ZMod 4) × Z3SemidirectZ4 ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8) := by
  rintro ⟨e⟩
  let eProd : Multiplicative (ZMod 4) × Z3SemidirectZ4 ≃*
      Multiplicative (ZMod 2) × QuaternionGroup 6 :=
    e.trans (MulEquiv.prodCongr (MulEquiv.refl _) quaternionGroupSixMulEquiv.symm)
  let w : Multiplicative (ZMod 4) × Z3SemidirectZ4 := (Multiplicative.ofAdd 1, 1)
  have hw_mem : w ∈ Subgroup.center (Multiplicative (ZMod 4) × Z3SemidirectZ4) :=
    Subgroup.mem_center_iff.mpr fun ⟨u, _⟩ ↦ Prod.ext (mul_comm u _) (by simp [w])
  have he_mem : eProd w ∈ Subgroup.center (Multiplicative (ZMod 2) × QuaternionGroup 6) :=
    Subgroup.mem_center_iff.mpr fun g ↦ by
      have hcomm := congrArg eProd (Subgroup.mem_center_iff.mp hw_mem (eProd.symm g))
      simpa only [map_mul, eProd.apply_symm_apply] using hcomm
  have h2_mem : (eProd w).2 ∈ Subgroup.center (QuaternionGroup 6) :=
    Subgroup.mem_center_iff.mpr fun q ↦
      congrArg Prod.snd (Subgroup.mem_center_iff.mp he_mem (1, q))
  rw [QuaternionGroup.center_eq_zpowers_a (by decide), Subgroup.mem_zpowers_iff] at h2_mem
  obtain ⟨k, hk⟩ := h2_mem
  have hq_sq : (eProd w).2 ^ 2 = 1 := by
    rw [← hk, show ∀ q : QuaternionGroup 6, (q ^ k) ^ 2 = (q ^ 2) ^ k from fun q ↦ by group]
    rw [show (QuaternionGroup.a (6 : ℕ) : QuaternionGroup 6) ^ 2 = 1 by decide, one_zpow]
  have hu_sq : (eProd w).1 ^ 2 = 1 := by
    obtain ⟨i, hi⟩ := Multiplicative.ofAdd.surjective (eProd w).1
    rw [← hi]; fin_cases i <;> decide
  have hsq : w ^ 2 = 1 := eProd.injective (by
    rw [map_pow, map_one]; exact Prod.ext hu_sq hq_sq)
  exact (by decide : w ^ 2 ≠ 1) hsq

/-- `SmallGroup48_13` is not isomorphic to `Multiplicative (ZMod 2) × Z3SemidirectQ8`: two
distinct involutions are squares in `SmallGroup48_13`, whereas at most one involution is a square
in `Multiplicative (ZMod 2) × Z3SemidirectQ8`. -/
theorem not_nonempty_mulEquiv_smallGroup48_13_zmod2_prod_z3Q8 :
    ¬ Nonempty (SmallGroup48_13 ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8) := by
  rintro ⟨e⟩
  let eProd : SmallGroup48_13 ≃* Multiplicative (ZMod 2) × QuaternionGroup 6 :=
    e.trans (MulEquiv.prodCongr (MulEquiv.refl _) quaternionGroupSixMulEquiv.symm)
  let g₁ : SmallGroup48_13 := ⟨1, Multiplicative.ofAdd 1⟩
  let g₂ : SmallGroup48_13 := ⟨Multiplicative.ofAdd 3, 1⟩
  have hg1_sq : g₁ ^ 2 = ⟨1, Multiplicative.ofAdd 2⟩ := by
    rw [sq]; apply SemidirectProduct.ext
    · simp [g₁]
    · simp only [g₁, SemidirectProduct.mul_right, ← ofAdd_add]; decide
  have hg2_sq : g₂ ^ 2 = ⟨Multiplicative.ofAdd 6, 1⟩ := by
    rw [sq]; apply SemidirectProduct.ext
    · simp only [g₂, SemidirectProduct.mul_left, map_one, MulAut.one_apply, ← ofAdd_add]; decide
    · simp [g₂]
  have hg1_inv : Group.IsInvolution (g₁ ^ 2) := by
    rw [hg1_sq]; refine ⟨?_, fun h ↦ (by decide : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1)
      (congrArg SemidirectProduct.right h)⟩
    rw [sq]; apply SemidirectProduct.ext
    · simp
    · simp only [SemidirectProduct.mul_right, ← ofAdd_add]; decide
  have hg2_inv : Group.IsInvolution (g₂ ^ 2) := by
    rw [hg2_sq]; refine ⟨?_, fun h ↦ (by decide : Multiplicative.ofAdd (6 : ZMod 12) ≠ 1)
      (congrArg SemidirectProduct.left h)⟩
    rw [sq]; apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply, ← ofAdd_add]; decide
    · simp
  have hne : g₁ ^ 2 ≠ g₂ ^ 2 := by
    rw [hg1_sq, hg2_sq]; intro h
    exact (by decide : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1)
      (congrArg SemidirectProduct.right h)
  have huniq : ∀ x : Multiplicative (ZMod 2) × QuaternionGroup 6,
      Group.IsInvolution (x ^ 2) → x ^ 2 = (1, QuaternionGroup.a 6) := by
    rintro ⟨u, q⟩ huq
    have hu2 : u ^ 2 = 1 := by
      obtain ⟨i, hi⟩ := Multiplicative.ofAdd.surjective u; rw [← hi]; fin_cases i <;> decide
    have hq_inv : Group.IsInvolution (q ^ 2) :=
      ⟨by simpa [Prod.pow_mk] using congrArg Prod.snd huq.sq_eq_one,
        fun hq1 ↦ huq.ne_one (Prod.ext hu2 hq1)⟩
    exact Prod.ext hu2
      ((QuaternionGroup.orderOf_eq_two_iff (by decide)).mp hq_inv.orderOf_eq_two)
  have hmap_inv : ∀ g : SmallGroup48_13, Group.IsInvolution g →
      Group.IsInvolution (eProd g) := fun g hg ↦
    ⟨by rw [← map_pow, hg.sq_eq_one, map_one],
      fun h1 ↦ hg.ne_one (eProd.injective (h1.trans (map_one eProd).symm))⟩
  have h1 := huniq (eProd g₁) (by rw [← map_pow]; exact hmap_inv (g₁ ^ 2) hg1_inv)
  have h2 := huniq (eProd g₂) (by rw [← map_pow]; exact hmap_inv (g₂ ^ 2) hg2_inv)
  exact hne (eProd.injective (by rw [map_pow, map_pow, h1, h2]))

/-- `Multiplicative (ZMod 4) × Z3SemidirectZ4` is not isomorphic to `SmallGroup48_12`. -/
theorem not_nonempty_mulEquiv_zmod4_prod_z3Z4_smallGroup48_12 :
    ¬ Nonempty (Multiplicative (ZMod 4) × Z3SemidirectZ4 ≃* SmallGroup48_12) :=
  fun ⟨e⟩ ↦ not_nonempty_mulEquiv_smallGroup48_12_zmod4_prod_z3SemidirectZ4 ⟨e.symm⟩

/-- `SmallGroup48_13` is not isomorphic to `SmallGroup48_12`. -/
theorem not_nonempty_mulEquiv_smallGroup48_13_smallGroup48_12 :
    ¬ Nonempty (SmallGroup48_13 ≃* SmallGroup48_12) :=
  fun ⟨e⟩ ↦ not_nonempty_mulEquiv_smallGroup48_12_smallGroup48_13 ⟨e.symm⟩

/-- `SmallGroup48_12` is not isomorphic to `Multiplicative (ZMod 2) × Z3SemidirectQ8`. -/
theorem not_nonempty_mulEquiv_smallGroup48_12_zmod2_prod_z3Q8 :
    ¬ Nonempty (SmallGroup48_12 ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8) :=
  not_nonempty_mulEquiv_smallGroup48_12_zmod2_prod_z3SemidirectQ8

end PairwiseNonIsomorphism

end Papers.arxiv_2506_21163

end
