module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Maria P. Balmaceda, Dom Vito A.
   Briones, Joris Buloron, "Association Scheme on Triples from the Unitary Group",
   arXiv:2511.01604, https://arxiv.org/abs/2511.01604. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Triple.TernaryAlgebra
public import Papers.arxiv_2511_01604.DegenerateIntersections
public import Papers.arxiv_2511_01604.NondegenerateIntersections

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intersection Numbers Summary, Ternary Subalgebras, and Characteristic-2 Vanishing

This module collects the complete parameter summary for the association scheme on triples (AST)
`unitaryRel T` arising from the $2$-transitive action of $U(3, q^2)$ on the projective Hermitian
quadratic cone $\mathbb{P}C$, establishes prime-power non-vacuity, proves the $1$-dimensional
ternary subalgebra property for $\mathbb{C} A_4$, proves characteristic-$2$ vanishing and the
non-subalgebra theorem for $\mathbb{C} A_i$ ($i \ge 5$), and exhibits concrete witnesses on
`GaloisField 2 2` ($q = 2$) and `GaloisField 3 2` ($q = 3$) under standard Lean axioms:

1. **Complete parameter summary and prime-power inhabitation**:
   `unitaryAST_intersectionNumbers` packages the AST structure, $|\mathbb{P}C| = q^3 + 1$,
   nontrivial valencies $n_4 = q - 1$ and $n_i = q^2 - 1$ ($i \ge 5$), and all thirteen rows of
   intersection-number formulas. `exists_unitaryAST_intersectionNumbers_of_isPrimePow` exhibits
   concrete realizations for every prime power $q$.
2. **$1$-dimensional ternary subalgebra $\mathbb{C} A_4$**:
   `ternaryMul_unitaryRel_adjHypermatrix_four` proves $A_4 A_4 A_4 = (q - 2) A_4$, whence
   `span_singleton_adjHypermatrix_four_closed_ternaryMul`,
   `span_singleton_adjHypermatrix_four_le_nontrivialTernarySpan`, and
   `finrank_span_singleton_adjHypermatrix_four` show that $\mathrm{Span}_{\mathbb{C}}\{A_4\}$
   is a $1$-dimensional ternary subalgebra of $\mathcal{T}_0(\mathrm{unitaryRel}\, T)$.
3. **Characteristic-$2$ vanishing and non-subalgebra of $\mathbb{C} A_i$ ($i \ge 5$)**:
   `eq_of_sq_mem_inF0Units_of_charTwo` and `not_sq_mem_inF0Units_of_add_map_ne_zero_of_charTwo`
   yield $p_{k\ell k}^\ell = p_{\ell k k}^\ell = p_{k k \ell}^\ell = p_{\ell \ell \ell}^\ell = 0$
   for all $k, \ell \ge 5$ (in particular when $k \ne \ell$). We further prove
   `exists_intersectionNumber_unitaryRel_self_ne_zero_of_charTwo` ($p_{iii}^4 = q + 1 \ne 0$ when
   $b_i^3 + \sigma(b_i^3) = 0$, and $p_{iii}^\ell \ne 0$ for the class $\ell \ge 5$ representing
   $b_i^3$ otherwise), giving $A_i A_i A_i \ne 0$ and
   $A_i A_i A_i \notin \mathrm{Span}_{\mathbb{C}}\{A_i\}$ unconditionally in characteristic $2$.
4. **Concrete finite-field witnesses**:
   `unitaryAST_witness_galoisField_two_two` and `exists_unitaryAST_witness_galoisField_two_two`
   verify $q = 2$, $n_4 = 1$, $n_5 = 3$, $p_{444}^4 = 0$, $A_4^3 = 0$, $p_{555}^5 = 0$,
   $p_{555}^4 = 3$, and $A_5^3 \notin \mathrm{Span}_{\mathbb{C}}\{A_5\}$ on `GaloisField 2 2`;
   `unitaryAST_witness_galoisField_three_two` and
   `exists_unitaryAST_witness_galoisField_three_two` verify $q = 3$, $n_4 = 2$, $n_5 = 8$,
   $p_{444}^4 = 1$, and $A_4^3 = A_4 \ne 0$ on `GaloisField 3 2`.

## Main declarations

* `unitaryAST_intersectionNumbers`, `exists_unitaryAST_intersectionNumbers_of_isPrimePow`
* `ternaryMul_unitaryRel_adjHypermatrix_four`,
  `span_singleton_adjHypermatrix_four_closed_ternaryMul`,
  `span_singleton_adjHypermatrix_four_le_nontrivialTernarySpan`,
  `finrank_span_singleton_adjHypermatrix_four`
* `eq_of_sq_mem_inF0Units_and_add_map_add_mul_map_eq_zero`,
  `eq_of_sq_mem_inF0Units_of_charTwo`, `not_sq_mem_inF0Units_of_add_map_ne_zero_of_charTwo`,
  `intersectionNumber_unitaryRel_k_l_k_l_eq_zero_of_charTwo`,
  `intersectionNumber_unitaryRel_l_k_k_l_eq_zero_of_charTwo`,
  `intersectionNumber_unitaryRel_k_k_l_l_eq_zero_of_charTwo`,
  `intersectionNumber_unitaryRel_l_l_l_l_eq_zero_of_charTwo`,
  `intersectionNumber_unitaryRel_self_four_of_charTwo`,
  `exists_intersectionNumber_unitaryRel_self_ne_zero_of_charTwo`,
  `ternaryMul_unitaryRel_adjHypermatrix_self_ne_zero_of_charTwo`,
  `ternaryMul_unitaryRel_adjHypermatrix_self_notMem_span_singleton_of_charTwo`,
  `not_span_singleton_closed_ternaryMul_of_charTwo`
* `unitaryAST_witness_galoisField_two_two`, `exists_unitaryAST_witness_galoisField_two_two`,
  `unitaryAST_witness_galoisField_three_two`, `exists_unitaryAST_witness_galoisField_three_two`

## Source correspondence

* `current.tex`, Theorem 3.2, Table 1
  (`\label{tab:intnum}`, lines 563–615), Corollary 3.2 (lines 707–716), and Corollary 3.3
  (lines 729–746).

## Formalization Notes

* In Corollary 3.3 (`current.tex` line 745), the proof concludes that
  $\mathrm{Span}\{A_i\}$ ($5 \le i \le q + 4$) is not a ternary subalgebra solely from
  $p_{iii}^i = 0$, which rules out $A_i^3 = \lambda A_i$ with $\lambda \ne 0$ but leaves open
  whether $A_i^3 = 0 \in \mathrm{Span}\{A_i\}$. We complete the proof unconditionally by showing
  $p_{iii}^4 = q + 1 \ne 0$ when $b_i^3 + \sigma(b_i^3) = 0$ and $p_{iii}^\ell \ne 0$ for the
  class $\ell \ge 5$ representing $b_i^3$ when $b_i^3 + \sigma(b_i^3) \ne 0$, whence $A_i^3 \ne 0$
  and $A_i^3 \notin \mathrm{Span}\{A_i\}$.
* Underlying AST indexing and even-characteristic parameterization reflect the previously repaired
  coset count ($m = q + 4$ classes and $q + 5$ total relations rather than $q$ representatives in
  $F^\times / F_0^\times$) and the $i = q + 4$ trace-kernel counterexample in characteristic $2$.
-/

public section

namespace Papers.arxiv_2511_01604

open AssociationScheme.Triple
open scoped LinearAlgebra.Projectivization Matrix

private lemma val_four (q : ℕ) : (4 : Fin (q + 4 + 1)).val = 4 :=
  Nat.mod_eq_of_lt (show 4 < q + 4 + 1 by omega)

private lemma val_five {F : Type*} [Field F] [Finite F] {σ : F →+* F} :
    (5 : Fin (qParam F σ + 4 + 1)).val = 5 := by
  have hq : 1 < qParam F σ := one_lt_qParam (σ := σ)
  exact Nat.mod_eq_of_lt (show 5 < qParam F σ + 4 + 1 by omega)

/-! ### 1. Complete Intersection-Number Summary and Prime-Power Inhabitation -/

section TheoremSummary

variable {F : Type*} [Field F] [Finite F] {σ : F →+* F} [FiniteField.IsQuadraticInvolution σ]

/-- Complete parameter and intersection-number summary for `unitaryRel T`: AST structure,
cardinality of the projective Hermitian quadratic cone, nontrivial valencies, and all thirteen
intersection-number rows. -/
theorem unitaryAST_intersectionNumbers (T : UnitaryTransversal F σ) :
    IsTripleAssociationScheme (unitaryRel T) ∧
      Nat.card (IsotropicCone F σ) = qParam F σ ^ 3 + 1 ∧
      valency (unitaryRel T) 4 = qParam F σ - 1 ∧
      (∀ {i : Fin (qParam F σ + 4 + 1)}, 5 ≤ i.val →
        valency (unitaryRel T) i = qParam F σ ^ 2 - 1) ∧
      (intersectionNumber (unitaryRel T) 1 4 4 1 = qParam F σ - 1 ∧
        intersectionNumber (unitaryRel T) 4 2 4 2 = qParam F σ - 1 ∧
        intersectionNumber (unitaryRel T) 4 4 3 3 = qParam F σ - 1) ∧
      (∀ {i : Fin (qParam F σ + 4 + 1)}, 5 ≤ i.val →
        intersectionNumber (unitaryRel T) 1 4 i 1 = 0 ∧
        intersectionNumber (unitaryRel T) 1 i 4 1 = 0 ∧
        intersectionNumber (unitaryRel T) 4 2 i 2 = 0 ∧
        intersectionNumber (unitaryRel T) i 2 4 2 = 0 ∧
        intersectionNumber (unitaryRel T) 4 i 3 3 = 0 ∧
        intersectionNumber (unitaryRel T) i 4 3 3 = 0) ∧
      (∀ {i j : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val),
        intersectionNumber (unitaryRel T) 1 j i 1 =
          @ite _ (unitaryRel T j = MulAction.orbit (UnitaryGroup3 F σ)
              (ptU F σ, ptV F σ, ptOmegaPrime (conj_hbc T (toTransversalIdx hi))))
            (Classical.propDecidable _) (qParam F σ ^ 2 - 1) 0 ∧
        intersectionNumber (unitaryRel T) j 2 i 2 =
          @ite _ (unitaryRel T j = MulAction.orbit (UnitaryGroup3 F σ)
              (ptU F σ, ptV F σ, ptOmegaPrime (inv_hbc T (toTransversalIdx hi))))
            (Classical.propDecidable _) (qParam F σ ^ 2 - 1) 0 ∧
        intersectionNumber (unitaryRel T) j i 3 3 =
          @ite _ (MulAction.orbit (unitaryTwoPointStab F σ)
                (ptOmegaPrime (conj_hbc T (toTransversalIdx hi))) =
              MulAction.orbit (unitaryTwoPointStab F σ)
                (ptOmegaPrime (conjInv_hbc T (toTransversalIdx hj))))
            (Classical.propDecidable _) (qParam F σ ^ 2 - 1) 0) ∧
      intersectionNumber (unitaryRel T) 4 4 4 4 = qParam F σ - 2 ∧
      (∀ {i j k : Fin (qParam F σ + 4 + 1)},
        5 ≤ i.val → 5 ≤ j.val → 5 ≤ k.val →
          intersectionNumber (unitaryRel T) i 4 4 4 = 0 ∧
          intersectionNumber (unitaryRel T) 4 j 4 4 = 0 ∧
          intersectionNumber (unitaryRel T) 4 4 k 4 = 0 ∧
          intersectionNumber (unitaryRel T) i j 4 4 = 0 ∧
          intersectionNumber (unitaryRel T) i 4 k 4 = 0 ∧
          intersectionNumber (unitaryRel T) 4 j k 4 = 0) ∧
      (∀ {i j k : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val),
        5 ≤ k.val →
        intersectionNumber (unitaryRel T) i j k 4 =
          @ite _ (∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
              (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
                inF0Units σ (T.b (toTransversalIdx hj) * (σ b + T.a)⁻¹) ∧
                inF0Units σ (T.b (toTransversalIdx hi) * b * (σ b + T.a) * T.a⁻¹))
            (Classical.propDecidable _) (qParam F σ + 1) 0) ∧
      (∀ {i j k l : Fin (qParam F σ + 4 + 1)},
        5 ≤ i.val → 5 ≤ j.val → 5 ≤ k.val → 5 ≤ l.val →
          intersectionNumber (unitaryRel T) i 4 4 l = 0 ∧
          intersectionNumber (unitaryRel T) 4 j 4 l = 0 ∧
          intersectionNumber (unitaryRel T) 4 4 k l = 0 ∧
          intersectionNumber (unitaryRel T) 4 4 4 l = 0) ∧
      (∀ {j k l : Fin (qParam F σ + 4 + 1)} (hj : 5 ≤ j.val),
        5 ≤ k.val → ∀ (hl : 5 ≤ l.val),
        intersectionNumber (unitaryRel T) 4 j k l =
          (by
            classical
            exact if ∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
                (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
                  inF0Units σ (T.b (toTransversalIdx hj) *
                    (σ b + T.b (toTransversalIdx hl) +
                      σ c * T.c (toTransversalIdx hl))⁻¹) ∧
                  T.b (toTransversalIdx hl) * c = b * T.c (toTransversalIdx hl)
              then 1 else 0)) ∧
      (∀ {i k l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val),
        5 ≤ k.val → ∀ (hl : 5 ≤ l.val),
        intersectionNumber (unitaryRel T) i 4 k l =
          (by
            classical
            exact if ∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
                (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T k ∧
                  inF0Units σ (T.b (toTransversalIdx hi) * b *
                    (T.b (toTransversalIdx hl))⁻¹ *
                    (σ b + T.b (toTransversalIdx hl) +
                      σ c * T.c (toTransversalIdx hl))) ∧
                  c = T.c (toTransversalIdx hl)
              then 1 else 0)) ∧
      (∀ {i j l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val)
          (hl : 5 ≤ l.val),
        intersectionNumber (unitaryRel T) i j 4 l =
          (by
            classical
            exact if ∃ (g : F) (hg0 : g ≠ 0) (hg : g + σ g = 0),
                (ptU F σ, ptV F σ, ptOmega0 hg0 hg) ∈ unitaryRel T 4 ∧
                  inF0Units σ (T.b (toTransversalIdx hi) *
                    (σ g + T.b (toTransversalIdx hl)) * g *
                    (T.b (toTransversalIdx hl))⁻¹) ∧
                  inF0Units σ (T.b (toTransversalIdx hj) *
                    (σ g + T.b (toTransversalIdx hl))⁻¹)
              then 1 else 0)) ∧
      (∀ {i j k l : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) (hj : 5 ≤ j.val),
        5 ≤ k.val → ∀ (hl : 5 ≤ l.val),
        intersectionNumber (unitaryRel T) i j k l =
          Nat.card {t : IsotropicCone F σ × IsotropicCone F σ × IsotropicCone F σ |
            t ∈ unitaryRel T k ∧
              ∃ (b c : F) (hbc : b + σ b + c * σ c = 0),
                t = (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∧
                inF0Units σ (T.b (toTransversalIdx hi) * b *
                  (T.b (toTransversalIdx hl))⁻¹ *
                  (σ b + T.b (toTransversalIdx hl) +
                    σ c * T.c (toTransversalIdx hl))) ∧
                inF0Units σ (T.b (toTransversalIdx hj) *
                  (σ b + T.b (toTransversalIdx hl) +
                    σ c * T.c (toTransversalIdx hl))⁻¹)}) :=
  ⟨isTripleAssociationScheme_unitaryRel T,
    natCard_isotropicCone F σ,
    valency_unitaryRel_four T,
    fun hi ↦ valency_unitaryRel_of_five_le T hi,
    ⟨intersectionNumber_unitaryRel_one_four_four_one T,
      intersectionNumber_unitaryRel_four_two_four_two T,
      intersectionNumber_unitaryRel_four_four_three_three T⟩,
    fun hi ↦ ⟨intersectionNumber_unitaryRel_one_four_i_one T hi,
      intersectionNumber_unitaryRel_one_i_four_one T hi,
      intersectionNumber_unitaryRel_four_two_i_two T hi,
      intersectionNumber_unitaryRel_i_two_four_two T hi,
      intersectionNumber_unitaryRel_four_i_three_three T hi,
      intersectionNumber_unitaryRel_i_four_three_three T hi⟩,
    fun hi hj ↦ ⟨intersectionNumber_unitaryRel_one_j_i_one T hi hj,
      intersectionNumber_unitaryRel_j_two_i_two T hi hj,
      intersectionNumber_unitaryRel_j_i_three_three T hi hj⟩,
    intersectionNumber_unitaryRel_four_four_four_four T,
    fun hi hj hk ↦ ⟨intersectionNumber_unitaryRel_i_four_four_four T hi,
      intersectionNumber_unitaryRel_four_j_four_four T hj,
      intersectionNumber_unitaryRel_four_four_k_four T hk,
      intersectionNumber_unitaryRel_i_j_four_four T hi hj,
      intersectionNumber_unitaryRel_i_four_k_four T hi hk,
      intersectionNumber_unitaryRel_four_j_k_four T hj hk⟩,
    fun hi hj hk ↦ intersectionNumber_unitaryRel_i_j_k_four T hi hj hk,
    fun hi hj hk hl ↦ ⟨intersectionNumber_unitaryRel_i_four_four_l T hi hl,
      intersectionNumber_unitaryRel_four_j_four_l T hj hl,
      intersectionNumber_unitaryRel_four_four_k_l T hk hl,
      intersectionNumber_unitaryRel_four_four_four_l T hl⟩,
    fun hj hk hl ↦ intersectionNumber_unitaryRel_four_j_k_l T hj hk hl,
    fun hi hk hl ↦ intersectionNumber_unitaryRel_i_four_k_l T hi hk hl,
    fun hi hj hl ↦ intersectionNumber_unitaryRel_i_j_four_l T hi hj hl,
    fun hi hj hk hl ↦ intersectionNumber_unitaryRel_i_j_k_l_triple T hi hj hk hl⟩

/-- Prime-power non-vacuity: for every prime power `q`, there exists a finite field `F` with a
quadratic involution `σ` of fixed-subfield size `qParam F σ = q` and an explicit transversal
`T : UnitaryTransversal F σ` realizing the unitary AST and its valency and intersection-number
formulas. -/
theorem exists_unitaryAST_intersectionNumbers_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (σ : F →+* F)
      (_ : FiniteField.IsQuadraticInvolution σ) (T : UnitaryTransversal F σ),
      qParam F σ = q ∧
      IsTripleAssociationScheme (unitaryRel T) ∧
      Nat.card (IsotropicCone F σ) = q ^ 3 + 1 ∧
      valency (unitaryRel T) 4 = q - 1 ∧
      (∀ {i : Fin (qParam F σ + 4 + 1)}, 5 ≤ i.val →
        valency (unitaryRel T) i = q ^ 2 - 1) ∧
      (intersectionNumber (unitaryRel T) 1 4 4 1 = q - 1 ∧
        intersectionNumber (unitaryRel T) 4 2 4 2 = q - 1 ∧
        intersectionNumber (unitaryRel T) 4 4 3 3 = q - 1) ∧
      intersectionNumber (unitaryRel T) 4 4 4 4 = q - 2 ∧
      (∀ {i j k l : Fin (qParam F σ + 4 + 1)},
        5 ≤ i.val → 5 ≤ j.val → 5 ≤ k.val → 5 ≤ l.val →
          intersectionNumber (unitaryRel T) i 4 4 l = 0 ∧
          intersectionNumber (unitaryRel T) 4 j 4 l = 0 ∧
          intersectionNumber (unitaryRel T) 4 4 k l = 0 ∧
          intersectionNumber (unitaryRel T) 4 4 4 l = 0) := by
  obtain ⟨F, hF, hFin, σ, hσ, hq_eq⟩ := exists_isQuadraticInvolution_of_isPrimePow hq
  obtain ⟨T⟩ := nonempty_unitaryTransversal F σ
  have hsum := unitaryAST_intersectionNumbers T
  refine ⟨F, hF, hFin, σ, hσ, T, hq_eq, hsum.1, ?_, ?_, ?_, ?_, ?_, hsum.2.2.2.2.2.2.2.2.2.2.1⟩
  · simpa [hq_eq] using hsum.2.1
  · simpa [hq_eq] using hsum.2.2.1
  · intro i hi; simpa [hq_eq] using hsum.2.2.2.1 hi
  · simpa [hq_eq] using hsum.2.2.2.2.1
  · simpa [hq_eq] using hsum.2.2.2.2.2.2.2.1

end TheoremSummary

/-! ### 2. The $1$-Dimensional Ternary Subalgebra $\mathbb{C} A_4$ -/

section OneDimSubalgebra

/-- The complex line $\mathrm{Span}_{\mathbb{C}}\{A_4\}$ lies inside the nontrivial ternary
adjacency algebra `nontrivialTernarySpan (unitaryRel T)`. -/
theorem span_singleton_adjHypermatrix_four_le_nontrivialTernarySpan
    {F : Type*} [Field F] {σ : F →+* F} (T : UnitaryTransversal F σ) :
    Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ 4} ≤
      nontrivialTernarySpan (unitaryRel T) := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact adjHypermatrix_mem_nontrivialTernarySpan (unitaryRel T) (by rw [val_four])

section FiniteOneDimSubalgebra

variable {F : Type*} [Field F] [Finite F] {σ : F →+* F} [FiniteField.IsQuadraticInvolution σ]

private lemma intersectionNumber_unitaryRel_four_four_four_eq_zero_of_ne
    (T : UnitaryTransversal F σ) {l : Fin (qParam F σ + 4 + 1)} (hl : l ≠ 4) :
    intersectionNumber (unitaryRel T) 4 4 4 l = 0 := by
  have h4le : 4 ≤ (4 : Fin (qParam F σ + 4 + 1)).val := by rw [val_four]
  have hne : l.val ≠ 4 := fun h ↦ hl (Fin.ext (h.trans (val_four _).symm))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (isTripleAssociationScheme_unitaryRel T).intersectionNumber_lt_four_of_four_le
      h4le h4le h4le hlt
  · exact intersectionNumber_unitaryRel_four_four_four_l T (by omega)

/-- The ternary cube of $A_4$ in `unitaryRel T` satisfies $A_4 A_4 A_4 = (q - 2) A_4$. -/
theorem ternaryMul_unitaryRel_adjHypermatrix_four
    (T : UnitaryTransversal F σ) :
    ternaryMul (adjHypermatrix (unitaryRel T) ℂ 4)
        (adjHypermatrix (unitaryRel T) ℂ 4)
        (adjHypermatrix (unitaryRel T) ℂ 4) =
      ((qParam F σ - 2 : ℕ) : ℂ) • adjHypermatrix (unitaryRel T) ℂ 4 := by
  have hsmul := (ternaryMul_adjHypermatrix_self_eq_smul_iff
    (isTripleAssociationScheme_unitaryRel T) 4).mpr
    (fun _ hl ↦ intersectionNumber_unitaryRel_four_four_four_eq_zero_of_ne T hl)
  rwa [intersectionNumber_unitaryRel_four_four_four_four T] at hsmul

/-- The complex line $\mathrm{Span}_{\mathbb{C}}\{A_4\}$ is closed under the ternary product
`ternaryMul`. -/
theorem span_singleton_adjHypermatrix_four_closed_ternaryMul
    (T : UnitaryTransversal F σ) :
    ∀ A ∈ Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ 4},
    ∀ B ∈ Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ 4},
    ∀ C ∈ Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ 4},
    ternaryMul A B C ∈ Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ 4} :=
  (span_singleton_closed_ternaryMul_iff (isTripleAssociationScheme_unitaryRel T) 4).mpr
    (fun _ hl ↦ intersectionNumber_unitaryRel_four_four_four_eq_zero_of_ne T hl)

/-- The ternary subalgebra $\mathrm{Span}_{\mathbb{C}}\{A_4\}$ has complex dimension `1`. -/
theorem finrank_span_singleton_adjHypermatrix_four (T : UnitaryTransversal F σ) :
    Module.finrank ℂ (Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ 4}) = 1 :=
  finrank_span_singleton
    (adjHypermatrix_ne_zero ℂ ((isTripleAssociationScheme_unitaryRel T).nonempty 4))

end FiniteOneDimSubalgebra

end OneDimSubalgebra

/-! ### 3. Characteristic-2 Vanishing and Non-Subalgebra of $\mathbb{C} A_i$ ($i \ge 5$) -/

section CharTwoCorollary

private lemma charTwo_add_self' {F : Type*} [Field F] [CharP F 2] (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  rw [← two_mul, h2, zero_mul]

private lemma charTwo_add_eq_zero_iff' {F : Type*} [Field F] [CharP F 2] {x y : F} :
    x + y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ charTwo_add_self' y⟩
  calc x = x + (y + y) := by rw [charTwo_add_self', add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private lemma inF0Units_sq {F : Type*} [Field F] {σ : F →+* F} {x : F} (hx : inF0Units σ x) :
    inF0Units σ (x ^ 2) := by
  rw [sq]; exact inF0Units_mul hx hx

/-- Characteristic-free core identity for isotropic parameters `(h, e)` solving
`h + σ h + e * σ e = 0` (`e ≠ 0`): if `h ^ 2 ∈ F₀ˣ`, multiplying `h + e * σ e = -σ h` and
`h = -σ h - e * σ e` yields `h ^ 2 + h * (e * σ e) = (σ h) ^ 2 + σ h * (e * σ e)`, hence
`h = σ h`. -/
theorem eq_of_sq_mem_inF0Units_and_add_map_add_mul_map_eq_zero
    {F : Type*} [Field F] {σ : F →+* F} {h e : F}
    (hh : inF0Units σ (h ^ 2)) (hhe : h + σ h + e * σ e = 0) (he : e ≠ 0) :
    h = σ h := by
  have he1 : h + e * σ e = -σ h := by linear_combination hhe
  have he2 : h = -σ h - e * σ e := by linear_combination hhe
  have hprod : h ^ 2 + h * (e * σ e) = (σ h) ^ 2 + σ h * (e * σ e) := by
    calc h ^ 2 + h * (e * σ e) = (h + e * σ e) * h := by ring
      _ = (-σ h) * (-σ h - e * σ e) := by rw [he1, ← he2]
      _ = (σ h) ^ 2 + σ h * (e * σ e) := by ring
  have hsq : (σ h) ^ 2 = h ^ 2 := by rw [← map_pow, hh.2]
  have hfac : (h - σ h) * (e * σ e) = 0 := by linear_combination hprod + hsq
  have he_norm : e * σ e ≠ 0 := mul_ne_zero he ((map_ne_zero_iff σ σ.injective).mpr he)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right he_norm)

/-- In characteristic `2`, if `h ^ 2 ∈ F₀ˣ` for a ring endomorphism `σ : F →+* F`, then
`σ h = h`. -/
theorem eq_of_sq_mem_inF0Units_of_charTwo {F : Type*} [Field F] [CharP F 2]
    {σ : F →+* F} {h : F} (hh : inF0Units σ (h ^ 2)) : σ h = h := by
  have hsq : (σ h - h) * (σ h - h) = 0 := by
    have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
    have hσh : (σ h) ^ 2 = h ^ 2 := by rw [← map_pow, hh.2]
    calc (σ h - h) * (σ h - h) = (σ h) ^ 2 - 2 * (σ h * h) + h ^ 2 := by ring
      _ = h ^ 2 + h ^ 2 := by rw [h2, zero_mul, sub_zero, hσh]
      _ = 0 := charTwo_add_self' _
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)

/-- In characteristic `2`, if `h + σ h ≠ 0`, then `h ^ 2 ∉ F₀ˣ`. -/
theorem not_sq_mem_inF0Units_of_add_map_ne_zero_of_charTwo {F : Type*} [Field F] [CharP F 2]
    {σ : F →+* F} {h : F} (hh : h + σ h ≠ 0) : ¬ inF0Units σ (h ^ 2) := fun hsq ↦
  hh (by rw [eq_of_sq_mem_inF0Units_of_charTwo hsq]; exact charTwo_add_self' h)

private lemma inF0Units_inv_trace_of_ne_zero {F : Type*} [Field F] {σ : F →+* F}
    (hσ : Function.Involutive σ) {x : F} (hx : x + σ x ≠ 0) :
    inF0Units σ (x + σ x)⁻¹ :=
  inF0Units_inv ⟨hx, by rw [map_add, hσ x, add_comm]⟩

section CharTwoVanishing

variable {F : Type*} [Field F] [Finite F] [CharP F 2]
  {σ : F →+* F} [hσ : FiniteField.IsQuadraticInvolution σ]

/-- In characteristic `2`, the intersection number $p_{k\ell k}^\ell$ vanishes for all
$k, \ell \ge 5$ (in particular when $k \ne \ell$). -/
theorem intersectionNumber_unitaryRel_k_l_k_l_eq_zero_of_charTwo
    (T : UnitaryTransversal F σ) {k l : Fin (qParam F σ + 4 + 1)}
    (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) k l k l = 0 := by
  by_contra hne
  have hmul := inF0Units_mul_of_intersectionNumber_ne_zero T hk hl hk hl hne
  have hbl0 : T.b (toTransversalIdx hl) ≠ 0 := T.b_ne_zero (toTransversalIdx hl)
  have hsq : T.b (toTransversalIdx hk) * T.b (toTransversalIdx hl) *
      T.b (toTransversalIdx hk) * (T.b (toTransversalIdx hl))⁻¹ =
      T.b (toTransversalIdx hk) ^ 2 := by
    field_simp [hbl0]
  rw [hsq] at hmul
  have hbk_eq := eq_of_sq_mem_inF0Units_and_add_map_add_mul_map_eq_zero hmul
    (T.hbc (toTransversalIdx hk)) (T.c_ne_zero (toTransversalIdx hk))
  exact T.hb_trace (toTransversalIdx hk) (by rw [← hbk_eq]; exact charTwo_add_self' _)

/-- In characteristic `2`, the intersection number $p_{\ell k k}^\ell$ vanishes for all
$k, \ell \ge 5$ (in particular when $k \ne \ell$). -/
theorem intersectionNumber_unitaryRel_l_k_k_l_eq_zero_of_charTwo
    (T : UnitaryTransversal F σ) {k l : Fin (qParam F σ + 4 + 1)}
    (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) l k k l = 0 := by
  by_contra hne
  have hmul := inF0Units_mul_of_intersectionNumber_ne_zero T hl hk hk hl hne
  have hbl0 : T.b (toTransversalIdx hl) ≠ 0 := T.b_ne_zero (toTransversalIdx hl)
  have hsq : T.b (toTransversalIdx hl) * T.b (toTransversalIdx hk) *
      T.b (toTransversalIdx hk) * (T.b (toTransversalIdx hl))⁻¹ =
      T.b (toTransversalIdx hk) ^ 2 := by
    field_simp [hbl0]
  rw [hsq] at hmul
  exact not_sq_mem_inF0Units_of_add_map_ne_zero_of_charTwo (T.hb_trace (toTransversalIdx hk)) hmul

/-- In characteristic `2`, the intersection number $p_{k k \ell}^\ell$ vanishes for all
$k, \ell \ge 5$ (in particular when $k \ne \ell$). -/
theorem intersectionNumber_unitaryRel_k_k_l_l_eq_zero_of_charTwo
    (T : UnitaryTransversal F σ) {k l : Fin (qParam F σ + 4 + 1)}
    (hk : 5 ≤ k.val) (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) k k l l = 0 := by
  by_contra hne
  have hmul := inF0Units_mul_of_intersectionNumber_ne_zero T hk hk hl hl hne
  have hbl0 : T.b (toTransversalIdx hl) ≠ 0 := T.b_ne_zero (toTransversalIdx hl)
  have hsq : T.b (toTransversalIdx hk) * T.b (toTransversalIdx hk) *
      T.b (toTransversalIdx hl) * (T.b (toTransversalIdx hl))⁻¹ =
      T.b (toTransversalIdx hk) ^ 2 := by
    field_simp [hbl0]
  rw [hsq] at hmul
  exact not_sq_mem_inF0Units_of_add_map_ne_zero_of_charTwo (T.hb_trace (toTransversalIdx hk)) hmul

/-- In characteristic `2`, the self-intersection number $p_{\ell\ell\ell}^\ell$ vanishes for every
$\ell \ge 5$. -/
theorem intersectionNumber_unitaryRel_l_l_l_l_eq_zero_of_charTwo
    (T : UnitaryTransversal F σ) {l : Fin (qParam F σ + 4 + 1)} (hl : 5 ≤ l.val) :
    intersectionNumber (unitaryRel T) l l l l = 0 :=
  intersectionNumber_unitaryRel_k_l_k_l_eq_zero_of_charTwo T hl hl

/-- In characteristic `2`, if $b_i^3 + \sigma(b_i^3) = 0$ ($5 \le i$), then
$p_{iii}^4 = q + 1$. -/
theorem intersectionNumber_unitaryRel_self_four_of_charTwo
    (T : UnitaryTransversal F σ) {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val)
    (hcube : T.b (toTransversalIdx hi) ^ 3 + σ (T.b (toTransversalIdx hi) ^ 3) = 0) :
    intersectionNumber (unitaryRel T) i i i 4 = qParam F σ + 1 := by
  let bi : F := T.b (toTransversalIdx hi)
  have hbi0 : bi ≠ 0 := T.b_ne_zero (toTransversalIdx hi)
  have ha1 : (1 : F) + σ 1 = 0 := by rw [map_one]; exact charTwo_add_self' 1
  let y : F := (bi + σ bi)⁻¹
  have hy : inF0Units σ y :=
    inF0Units_inv_trace_of_ne_zero hσ.involutive (T.hb_trace (toTransversalIdx hi))
  let b : F := y * bi
  obtain ⟨c, hbc⟩ := exists_add_map_add_mul_map_eq_zero F σ b
  have hmem : (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T i :=
    (ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hi hbc).mpr ⟨y, hy, rfl⟩
  have hσb1 : σ b + 1 = b := by
    have hy_mul : y * (bi + σ bi) = 1 := inv_mul_cancel₀ (T.hb_trace (toTransversalIdx hi))
    have hσb : σ b = y * σ bi := by dsimp [b]; rw [map_mul, hy.2]
    rw [hσb, ← hy_mul]
    have hzero : y * σ bi + y * σ bi = 0 := charTwo_add_self' _
    linear_combination hzero
  have hin1 : inF0Units σ (bi * (σ b + 1)⁻¹) := by
    have heq : bi * (σ b + 1)⁻¹ = y⁻¹ := by
      rw [hσb1]; dsimp [b]; field_simp [hbi0, hy.1]
    rw [heq]
    exact inF0Units_inv hy
  have hin2 : inF0Units σ (bi * b * (σ b + 1) * (1 : F)⁻¹) := by
    have hcube_mem : inF0Units σ (bi ^ 3) :=
      ⟨pow_ne_zero 3 hbi0, (charTwo_add_eq_zero_iff'.mp hcube).symm⟩
    have heq : bi * b * (σ b + 1) * (1 : F)⁻¹ = y ^ 2 * bi ^ 3 := by
      rw [hσb1, inv_one, mul_one]; dsimp [b]; ring
    rw [heq]
    exact inF0Units_mul (inF0Units_sq hy) hcube_mem
  rw [intersectionNumber_unitaryRel_i_j_k_four_of_traceZero T hi hi hi one_ne_zero ha1]
  exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
    fun hnot ↦ False.elim (hnot ⟨b, c, hbc, hmem, hin1, hin2⟩)

omit hσ in
private lemma exists_inF0Units_sq_eq_of_charTwo {r : F} (hr : inF0Units σ r) :
    ∃ u : F, inF0Units σ u ∧ u ^ 2 = r := by
  let f : fixedSubfield F σ → fixedSubfield F σ := fun x ↦ x ^ 2
  have hinj : Function.Injective f := by
    intro x y hxy
    have hval : (x : F) ^ 2 = (y : F) ^ 2 := congrArg Subtype.val hxy
    have hsq : ((x : F) - (y : F)) * ((x : F) - (y : F)) = 0 := by
      have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
      calc ((x : F) - (y : F)) * ((x : F) - (y : F))
          = (x : F) ^ 2 - 2 * ((x : F) * (y : F)) + (y : F) ^ 2 := by ring
        _ = (x : F) ^ 2 + (x : F) ^ 2 := by rw [h2, zero_mul, sub_zero, hval]
        _ = 0 := charTwo_add_self' _
    exact Subtype.ext (sub_eq_zero.mp (mul_self_eq_zero.mp hsq))
  have hsurj : Function.Surjective f := (Finite.injective_iff_bijective.mp hinj).2
  obtain ⟨u₀, hu₀⟩ := hsurj ⟨r, mem_fixedSubfield_of_inF0Units hr⟩
  have hu2 : (u₀ : F) ^ 2 = r := congrArg Subtype.val hu₀
  refine ⟨u₀, ⟨fun h0 ↦ hr.1 ?_, mem_fixedSubfield_iff.mp u₀.2⟩, hu2⟩
  rw [← hu2, h0, zero_pow two_ne_zero]

/-- In characteristic `2`, for every $i \ge 5$, there exists an index $\ell$ (either $\ell = 4$ or
some $\ell \ge 5$) such that $p_{iii}^\ell \ne 0$. -/
theorem exists_intersectionNumber_unitaryRel_self_ne_zero_of_charTwo
    (T : UnitaryTransversal F σ) {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    ∃ l : Fin (qParam F σ + 4 + 1), intersectionNumber (unitaryRel T) i i i l ≠ 0 := by
  let ti := toTransversalIdx hi
  let bi : F := T.b ti
  have hbi0 : bi ≠ 0 := T.b_ne_zero ti
  by_cases hcube : bi ^ 3 + σ (bi ^ 3) = 0
  · refine ⟨4, ?_⟩
    rw [intersectionNumber_unitaryRel_self_four_of_charTwo T hi hcube]
    exact Nat.succ_ne_zero _
  · obtain ⟨tl, hcos_l⟩ := T.hb_cover (bi ^ 3) hcube
    let l := idxOfFive tl
    have hl : 5 ≤ l.val := five_le_idxOfFive tl
    let bl : F := T.b tl
    let cl : F := T.c tl
    have hbl0 : bl ≠ 0 := T.b_ne_zero tl
    have hbl_tr : bl + σ bl ≠ 0 := T.hb_trace tl
    have hbcl : bl + σ bl + cl * σ cl = 0 := T.hbc tl
    have hcl0 : cl ≠ 0 := T.c_ne_zero tl
    obtain ⟨u, hu, hu2⟩ := exists_inF0Units_sq_eq_of_charTwo
      (relNorm_mem_inF0Units hσ.involutive hbl0)
    let y : F := u * (bi + σ bi)⁻¹
    have hy : inF0Units σ y :=
      inF0Units_mul hu (inF0Units_inv_trace_of_ne_zero hσ.involutive (T.hb_trace ti))
    let b : F := y * bi
    let c : F := (u + σ bl) * (σ cl)⁻¹
    have hb_tr : b + σ b = u := by
      have hσb : σ b = y * σ bi := by dsimp [b]; rw [map_mul, hy.2]
      dsimp [b] at hσb ⊢
      rw [hσb, ← mul_add]
      dsimp [y]
      rw [mul_assoc, inv_mul_cancel₀ (T.hb_trace ti), mul_one]
    have hσc : σ c = (u + bl) * cl⁻¹ := by
      dsimp [c]; rw [map_mul, map_add, map_inv₀, hu.2, hσ.involutive bl, hσ.involutive cl]
    have hc_norm : c * σ c = u := by
      have hcl_prod : cl * σ cl = bl + σ bl := (charTwo_add_eq_zero_iff'.mp hbcl).symm
      have hu_add : u ^ 2 + bl * σ bl = 0 := by rw [hu2]; exact charTwo_add_self' _
      have hnum : (u + σ bl) * (u + bl) = u * (bl + σ bl) := by linear_combination hu_add
      dsimp [c]
      rw [hσc, mul_mul_mul_comm, hnum, ← mul_inv, mul_comm (σ cl), hcl_prod,
        mul_inv_cancel_right₀ hbl_tr]
    have hbc : b + σ b + c * σ c = 0 := by rw [hb_tr, hc_norm]; exact charTwo_add_self' u
    have hΔ : σ b + bl + σ c * cl = b := by
      have hσc_mul : σ c * cl = u + bl := by
        rw [hσc, mul_assoc, inv_mul_cancel₀ hcl0, mul_one]
      have hσb_add : y * σ bi + y * σ bi = 0 := charTwo_add_self' _
      have hbl_add : bl + bl = 0 := charTwo_add_self' _
      have hσb : σ b = y * σ bi := by dsimp [b]; rw [map_mul, hy.2]
      have hu_eq : u = b + y * σ bi := by rw [← hb_tr, hσb]
      rw [hσc_mul, hu_eq, hσb]
      linear_combination hσb_add + hbl_add
    have hmem_i : (ptU F σ, ptV F σ, ptOmegaPrime hbc) ∈ unitaryRel T i :=
      (ptU_ptV_ptOmegaPrime_mem_unitaryRel_of_five_le_iff T hi hbc).mpr ⟨y, hy, rfl⟩
    have hin_i : inF0Units σ (bi * b * (T.b (toTransversalIdx hl))⁻¹ *
        (σ b + T.b (toTransversalIdx hl) + σ c * T.c (toTransversalIdx hl))) := by
      rw [toTransversalIdx_idxOfFive]
      change inF0Units σ (bi * b * bl⁻¹ * (σ b + bl + σ c * cl))
      rw [hΔ]
      have hcos_div : inF0Units σ (bi ^ 3 / bl) :=
        (sameF0Coset_iff_div hbl0).mp hcos_l
      have heq : bi * b * bl⁻¹ * b = y ^ 2 * (bi ^ 3 / bl) := by
        dsimp [b]; rw [div_eq_mul_inv]; ring
      rw [heq]
      exact inF0Units_mul (inF0Units_sq hy) hcos_div
    have hin_j : inF0Units σ (bi * (σ b + T.b (toTransversalIdx hl) +
        σ c * T.c (toTransversalIdx hl))⁻¹) := by
      rw [toTransversalIdx_idxOfFive]
      change inF0Units σ (bi * (σ b + bl + σ c * cl)⁻¹)
      rw [hΔ]
      have heq : bi * b⁻¹ = y⁻¹ := by
        dsimp [b]; field_simp [hbi0, hy.1]
      rw [heq]
      exact inF0Units_inv hy
    refine ⟨l, ?_⟩
    rw [intersectionNumber_unitaryRel_i_j_k_l T hi hi hi hl]
    have hne : Nonempty {w : IsotropicCone F σ |
        (ptU F σ, ptV F σ, w) ∈ unitaryRel T i ∧
          ∃ (b' c' : F) (hbc' : b' + σ b' + c' * σ c' = 0), w = ptOmegaPrime hbc' ∧
            inF0Units σ (bi * b' * (T.b (toTransversalIdx hl))⁻¹ *
              (σ b' + T.b (toTransversalIdx hl) + σ c' * T.c (toTransversalIdx hl))) ∧
            inF0Units σ (bi * (σ b' + T.b (toTransversalIdx hl) +
              σ c' * T.c (toTransversalIdx hl))⁻¹)} :=
      ⟨⟨ptOmegaPrime hbc, hmem_i, b, c, hbc, rfl, hin_i, hin_j⟩⟩
    exact Nat.ne_of_gt Nat.card_pos

/-- In characteristic `2`, the ternary cube $A_i A_i A_i$ is nonzero for every $i \ge 5$. -/
theorem ternaryMul_unitaryRel_adjHypermatrix_self_ne_zero_of_charTwo
    (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    ternaryMul (adjHypermatrix (unitaryRel T) ℂ i)
        (adjHypermatrix (unitaryRel T) ℂ i)
        (adjHypermatrix (unitaryRel T) ℂ i) ≠ 0 := by
  intro hzero
  obtain ⟨l, hl⟩ := exists_intersectionNumber_unitaryRel_self_ne_zero_of_charTwo T hi
  exact hl ((ternaryMul_adjHypermatrix_self_eq_zero_iff
    (isTripleAssociationScheme_unitaryRel T) i).mp hzero l)

/-- In characteristic `2`, for every $i \ge 5$, the ternary cube $A_i A_i A_i$ does not belong to
$\mathrm{Span}_{\mathbb{C}}\{A_i\}$. -/
theorem ternaryMul_unitaryRel_adjHypermatrix_self_notMem_span_singleton_of_charTwo
    (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    ternaryMul (adjHypermatrix (unitaryRel T) ℂ i)
        (adjHypermatrix (unitaryRel T) ℂ i)
        (adjHypermatrix (unitaryRel T) ℂ i) ∉
      Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ i} :=
  ternaryMul_adjHypermatrix_self_notMem_span_singleton_of_ne_zero
    (isTripleAssociationScheme_unitaryRel T)
    (intersectionNumber_unitaryRel_l_l_l_l_eq_zero_of_charTwo T hi)
    (ternaryMul_unitaryRel_adjHypermatrix_self_ne_zero_of_charTwo T hi)

/-- In characteristic `2`, for every $i \ge 5$, the complex line
$\mathrm{Span}_{\mathbb{C}}\{A_i\}$ is not closed under `ternaryMul` (and hence is not a ternary
subalgebra of `nontrivialTernarySpan (unitaryRel T)`). -/
theorem not_span_singleton_closed_ternaryMul_of_charTwo
    (T : UnitaryTransversal F σ)
    {i : Fin (qParam F σ + 4 + 1)} (hi : 5 ≤ i.val) :
    ¬ (∀ A ∈ Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ i},
        ∀ B ∈ Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ i},
        ∀ C ∈ Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ i},
        ternaryMul A B C ∈ Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ i}) := by
  intro hclosed
  have hi_mem : adjHypermatrix (unitaryRel T) ℂ i ∈
      Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ i} :=
    Submodule.subset_span rfl
  exact ternaryMul_unitaryRel_adjHypermatrix_self_notMem_span_singleton_of_charTwo T hi
    (hclosed _ hi_mem _ hi_mem _ hi_mem)

end CharTwoVanishing

end CharTwoCorollary

/-! ### 4. Concrete Witnesses on `GaloisField 2 2` ($q = 2$) and `GaloisField 3 2` ($q = 3$) -/

section ConcreteWitnesses

/-- Concrete witness on `GaloisField 2 (2 * 1)` ($\mathrm{GF}(4)$, $q = 2$) with
`frobeniusInvolution 2 1`: $n_4 = 1$, $n_5 = 3$, $p_{444}^4 = 0$, $A_4 A_4 A_4 = 0$,
$p_{555}^5 = 0$, $p_{555}^4 = 3$, and $A_5 A_5 A_5 \notin \mathrm{Span}_{\mathbb{C}}\{A_5\}$. -/
theorem unitaryAST_witness_galoisField_two_two
    (T : UnitaryTransversal (GaloisField 2 (2 * 1)) (frobeniusInvolution 2 1)) :
    qParam (GaloisField 2 (2 * 1)) (frobeniusInvolution 2 1) = 2 ∧
      valency (unitaryRel T) 4 = 1 ∧
      valency (unitaryRel T) 5 = 3 ∧
      intersectionNumber (unitaryRel T) 4 4 4 4 = 0 ∧
      ternaryMul (adjHypermatrix (unitaryRel T) ℂ 4)
          (adjHypermatrix (unitaryRel T) ℂ 4)
          (adjHypermatrix (unitaryRel T) ℂ 4) = 0 ∧
      intersectionNumber (unitaryRel T) 5 5 5 5 = 0 ∧
      intersectionNumber (unitaryRel T) 5 5 5 4 = 3 ∧
      ternaryMul (adjHypermatrix (unitaryRel T) ℂ 5)
          (adjHypermatrix (unitaryRel T) ℂ 5)
          (adjHypermatrix (unitaryRel T) ℂ 5) ∉
        Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ 5} := by
  have hq : qParam (GaloisField 2 (2 * 1)) (frobeniusInvolution 2 1) = 2 := by
    simpa using qParam_frobeniusInvolution 2 1
  have h5 :
      5 ≤ (5 : Fin (qParam (GaloisField 2 (2 * 1)) (frobeniusInvolution 2 1) + 4 + 1)).val := by
    rw [val_five]
  have hn4 : valency (unitaryRel T) 4 = 1 := by
    rw [valency_unitaryRel_four T, hq]
  have hn5 : valency (unitaryRel T) 5 = 3 := by
    rw [valency_unitaryRel_of_five_le T h5, hq]; norm_num
  have hp444 : intersectionNumber (unitaryRel T) 4 4 4 4 = 0 := by
    rw [intersectionNumber_unitaryRel_four_four_four_four T, hq]
  have hA4 : ternaryMul (adjHypermatrix (unitaryRel T) ℂ 4)
      (adjHypermatrix (unitaryRel T) ℂ 4)
      (adjHypermatrix (unitaryRel T) ℂ 4) = 0 := by
    rw [ternaryMul_unitaryRel_adjHypermatrix_four T]
    have hsub : ((qParam (GaloisField 2 (2 * 1)) (frobeniusInvolution 2 1) - 2 : ℕ) : ℂ) = 0 := by
      rw [hq]; simp
    rw [hsub, zero_smul]
  have hp555 : intersectionNumber (unitaryRel T) 5 5 5 5 = 0 :=
    intersectionNumber_unitaryRel_l_l_l_l_eq_zero_of_charTwo T h5
  have hp5554 : intersectionNumber (unitaryRel T) 5 5 5 4 = 3 := by
    let b5 := T.b (toTransversalIdx h5)
    have hb5_ne : b5 ≠ 0 := T.b_ne_zero (toTransversalIdx h5)
    have hcard_units : Nat.card (GaloisField 2 (2 * 1))ˣ = 3 := by
      have heq : (GaloisField 2 (2 * 1))ˣ ≃ {x : GaloisField 2 (2 * 1) // x ≠ 0} :=
        ⟨fun u ↦ ⟨u.1, u.ne_zero⟩, fun x ↦ Units.mk0 x.1 x.2, fun u ↦ by ext; rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr heq,
        natCard_ne_zero (GaloisField 2 (2 * 1)) (frobeniusInvolution 2 1), hq]
      norm_num
    have hb5_cube : b5 ^ 3 = 1 := by
      let u : (GaloisField 2 (2 * 1))ˣ := Units.mk0 b5 hb5_ne
      have hu : u ^ Nat.card (GaloisField 2 (2 * 1))ˣ = 1 := pow_card_eq_one'
      rw [hcard_units] at hu
      simpa [u] using congrArg (Units.val : (GaloisField 2 (2 * 1))ˣ → _) hu
    have hcube : b5 ^ 3 + frobeniusInvolution 2 1 (b5 ^ 3) = 0 := by
      rw [hb5_cube, map_one]
      exact charTwo_add_self' (1 : GaloisField 2 (2 * 1))
    rw [intersectionNumber_unitaryRel_self_four_of_charTwo T h5 hcube, hq]
  exact ⟨hq, hn4, hn5, hp444, hA4, hp555, hp5554,
    ternaryMul_unitaryRel_adjHypermatrix_self_notMem_span_singleton_of_charTwo T h5⟩

/-- Joint satisfiability of the concrete `GaloisField 2 2` witness: an explicit transversal `T`
exists on `GaloisField 2 2` satisfying $q = 2$, $n_4 = 1$, $n_5 = 3$, $p_{444}^4 = 0$,
$A_4^3 = 0$, $p_{555}^5 = 0$, $p_{555}^4 = 3$, and $A_5^3 \notin \mathrm{Span}_{\mathbb{C}}\{A_5\}$.
-/
theorem exists_unitaryAST_witness_galoisField_two_two :
    ∃ (σ : GaloisField 2 2 →+* GaloisField 2 2)
      (_ : FiniteField.IsQuadraticInvolution σ)
      (T : UnitaryTransversal (GaloisField 2 2) σ),
      qParam (GaloisField 2 2) σ = 2 ∧
      valency (unitaryRel T) 4 = 1 ∧
      valency (unitaryRel T) 5 = 3 ∧
      intersectionNumber (unitaryRel T) 4 4 4 4 = 0 ∧
      ternaryMul (adjHypermatrix (unitaryRel T) ℂ 4)
          (adjHypermatrix (unitaryRel T) ℂ 4)
          (adjHypermatrix (unitaryRel T) ℂ 4) = 0 ∧
      intersectionNumber (unitaryRel T) 5 5 5 5 = 0 ∧
      intersectionNumber (unitaryRel T) 5 5 5 4 = 3 ∧
      ternaryMul (adjHypermatrix (unitaryRel T) ℂ 5)
          (adjHypermatrix (unitaryRel T) ℂ 5)
          (adjHypermatrix (unitaryRel T) ℂ 5) ∉
        Submodule.span ℂ {adjHypermatrix (unitaryRel T) ℂ 5} := by
  obtain ⟨T⟩ := nonempty_unitaryTransversal (GaloisField 2 (2 * 1)) (frobeniusInvolution 2 1)
  exact ⟨frobeniusInvolution 2 1, instIsQuadraticInvolution_frobeniusInvolution 2 1, T,
    unitaryAST_witness_galoisField_two_two T⟩

/-- Concrete witness on `GaloisField 3 (2 * 1)` ($\mathrm{GF}(9)$, $q = 3$) with
`frobeniusInvolution 3 1`: $n_4 = 2$, $n_5 = 8$, $p_{444}^4 = 1$, and
$A_4 A_4 A_4 = A_4 \ne 0$. -/
theorem unitaryAST_witness_galoisField_three_two
    (T : UnitaryTransversal (GaloisField 3 (2 * 1)) (frobeniusInvolution 3 1)) :
    qParam (GaloisField 3 (2 * 1)) (frobeniusInvolution 3 1) = 3 ∧
      valency (unitaryRel T) 4 = 2 ∧
      valency (unitaryRel T) 5 = 8 ∧
      intersectionNumber (unitaryRel T) 4 4 4 4 = 1 ∧
      ternaryMul (adjHypermatrix (unitaryRel T) ℂ 4)
          (adjHypermatrix (unitaryRel T) ℂ 4)
          (adjHypermatrix (unitaryRel T) ℂ 4) =
        adjHypermatrix (unitaryRel T) ℂ 4 ∧
      adjHypermatrix (unitaryRel T) ℂ 4 ≠ 0 := by
  have hq : qParam (GaloisField 3 (2 * 1)) (frobeniusInvolution 3 1) = 3 := by
    simpa using qParam_frobeniusInvolution 3 1
  have h5 :
      5 ≤ (5 : Fin (qParam (GaloisField 3 (2 * 1)) (frobeniusInvolution 3 1) + 4 + 1)).val := by
    rw [val_five]
  refine ⟨hq, ?_, ?_, ?_, ?_,
      adjHypermatrix_ne_zero ℂ ((isTripleAssociationScheme_unitaryRel T).nonempty 4)⟩
  · rw [valency_unitaryRel_four T, hq]
  · rw [valency_unitaryRel_of_five_le T h5, hq]; norm_num
  · rw [intersectionNumber_unitaryRel_four_four_four_four T, hq]
  · rw [ternaryMul_unitaryRel_adjHypermatrix_four T]
    have hsub : ((qParam (GaloisField 3 (2 * 1)) (frobeniusInvolution 3 1) - 2 : ℕ) : ℂ) = 1 := by
      rw [hq]; simp
    rw [hsub, one_smul]

/-- Joint satisfiability of the concrete `GaloisField 3 2` witness: an explicit transversal `T`
exists on `GaloisField 3 2` satisfying $q = 3$, $n_4 = 2$, $n_5 = 8$, $p_{444}^4 = 1$, and
$A_4^3 = A_4 \ne 0$. -/
theorem exists_unitaryAST_witness_galoisField_three_two :
    ∃ (σ : GaloisField 3 2 →+* GaloisField 3 2)
      (_ : FiniteField.IsQuadraticInvolution σ)
      (T : UnitaryTransversal (GaloisField 3 2) σ),
      qParam (GaloisField 3 2) σ = 3 ∧
      valency (unitaryRel T) 4 = 2 ∧
      valency (unitaryRel T) 5 = 8 ∧
      intersectionNumber (unitaryRel T) 4 4 4 4 = 1 ∧
      ternaryMul (adjHypermatrix (unitaryRel T) ℂ 4)
          (adjHypermatrix (unitaryRel T) ℂ 4)
          (adjHypermatrix (unitaryRel T) ℂ 4) =
        adjHypermatrix (unitaryRel T) ℂ 4 ∧
      adjHypermatrix (unitaryRel T) ℂ 4 ≠ 0 := by
  obtain ⟨T⟩ := nonempty_unitaryTransversal (GaloisField 3 (2 * 1)) (frobeniusInvolution 3 1)
  exact ⟨frobeniusInvolution 3 1, instIsQuadraticInvolution_frobeniusInvolution 3 1, T,
    unitaryAST_witness_galoisField_three_two T⟩

end ConcreteWitnesses

end Papers.arxiv_2511_01604
