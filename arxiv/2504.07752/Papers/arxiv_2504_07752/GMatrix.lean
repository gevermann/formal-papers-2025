module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.MutationChains

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_07752.OpenConeEuler

/-!
# The $g$-Matrix, $g$-Polynomial, Dual $f^*$-Formula, and Neighborly/Coneighborly Vanishing

Formalization of Section 3.1 (`sec:g-pair`, `def:g-pair`, `thm:f-g`, `thm:f*-g*`,
`cor:g-pair-dual`, and `prop:f-neighborly-coneighborly`) of Streltsova–Wagner (`arXiv:2504.07752`),
proved under standard Lean axioms.

## Main declarations

- `singleMutationEntry`, `gMatSingle`, `gMatChain`, `gPolyChain`: $g$-matrix and $g$-polynomial
  for single mutations and along finite `MutationChain`s (`def:g-pair`).
- `gMatChain_rev_left`, `gMatChain_rev_right`, `gMatChain_rev_rev`,
  `fPoly_sub_eq_of_mutationChain`: skew-symmetries and `eq:f-poly-g-poly` along a chain.
- `gMatChain_eq_of_chains`, `gMat`, `gMatReal`, `gPoly`, `gMat_eq_gMatChain`,
  `gMat_eq_of_isMutationOfType`, `gMat_eq_of_fPoly_sub_eq_sum`: path independence of `gMatChain`
  and canonical $g$-matrix and $g$-polynomial of a pair $(V, W)$.
- `gMat_rev_left`, `gMat_rev_right`, `gMat_rev_rev`, `gPoly_eval_inv_left`,
  `gPoly_eval_inv_right`, `gPoly_eval_inv_both`, `fPoly_sub_eq_gPoly`,
  `fPoly_sub_eval_eq_gPoly`, `fCount_sub_eq_gMat`, `gMat_swap`, `gMat_add`: properties of
  `thm:f-g` (`eq:g-skew`, `eq:g-poly-skew`, `eq:f-poly-g-poly`, `eq:f-g-coefficients`).
- `fStarPoly_sub_eq_gPoly`, `gMat_galeDual`: dual polynomial identity (`thm:f*-g*`, `eq:f*-g*`)
  and Gale duality of $g$-matrices (`cor:g-pair-dual`).
- `gMat_eq_zero_of_isConeighborly`, `gMat_eq_zero_of_isNeighborly`,
  `prop_f_neighborly_coneighborly`: vanishing of $g(V \to W)$ and equality of $f$- and
  $f^*$-matrices for pairs of coneighborly or neighborly configurations
  (`prop:f-neighborly-coneighborly`).

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 1.1 (`thm:f-g`, L270–298) & Section 3.1 (`def:g-pair`, L602–628): `gMatSingle`,
  `gMatChain`, `gMat`, `gMatReal`, `gPoly`, `gMatChain_eq_of_chains`, `fPoly_sub_eq_gPoly`,
  `fCount_sub_eq_gMat`, `gMat_swap`.
- Section 1.2 (`thm:f*-g*`, L385–392) & Section 3.1 (L656–664): `fStarPoly_sub_eq_gPoly`,
  `gMat_galeDual`.
- Section 3.1 (`prop:f-neighborly-coneighborly`, L667–673): `prop_f_neighborly_coneighborly`.

## Formalization notes

- `lem:g-f` (`eq:f-g-to-be-inverted`, L632–654) omits the factor `(x - 1)^{j - (t - k)}` in its
  polynomial recovery identity (disproved via `counterexW → counterexV` in `Errata.lean`);
  downstream uniqueness and coneighborly vanishing proofs here use the repaired
  `[y^t]`-coefficient recovery under $x \mapsto X - 1$.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Single-Mutation and Chain $g$-Matrices (`def:g-pair`) -/

section ChainGMatrix

/-- Single-mutation `g`-matrix entry at `(j, k)` for a mutation of type `(i, l)` in rank `r` and
corank `m = n - r`: `+1` at `(i, l)` and `(r - i, m - l)`, `-1` at `(r - i, l)` and
`(i, m - l)` (canceling to `0` when `2 * i = r` or `2 * l = m`). -/
def singleMutationEntry (r m i l j k : ℕ) : ℤ :=
  ((if j = i then (1 : ℤ) else 0) - (if j = r - i then 1 else 0)) *
    ((if k = l then (1 : ℤ) else 0) - (if k = m - l then 1 else 0))

lemma singleMutationEntry_def (r m i l j k : ℕ) :
    singleMutationEntry r m i l j k =
      ((if j = i then (1 : ℤ) else 0) - (if j = r - i then 1 else 0)) *
        ((if k = l then (1 : ℤ) else 0) - (if k = m - l then 1 else 0)) := by rfl

lemma singleMutationEntry_rev_left {r m i l j k : ℕ} (hi : i ≤ r) (hj : j ≤ r) :
    singleMutationEntry r m i l (r - j) k = -singleMutationEntry r m i l j k := by
  simp only [singleMutationEntry_def]
  have h1 : (r - j = i) ↔ (j = r - i) := by omega
  have h2 : (r - j = r - i) ↔ (j = i) := by omega
  simp only [h1, h2]
  ring

lemma singleMutationEntry_rev_right {r m i l j k : ℕ} (hl : l ≤ m) (hk : k ≤ m) :
    singleMutationEntry r m i l j (m - k) = -singleMutationEntry r m i l j k := by
  simp only [singleMutationEntry_def]
  have h1 : (m - k = l) ↔ (k = m - l) := by omega
  have h2 : (m - k = m - l) ↔ (k = l) := by omega
  simp only [h1, h2]
  ring

lemma singleMutationEntry_eq_zero_of_two_mul_left {r m i l j k : ℕ} (h : 2 * i = r) :
    singleMutationEntry r m i l j k = 0 := by
  have hsub : r - i = i := by omega
  simp [singleMutationEntry_def, hsub]

lemma singleMutationEntry_eq_zero_of_two_mul_right {r m i l j k : ℕ} (h : 2 * l = m) :
    singleMutationEntry r m i l j k = 0 := by
  have hsub : m - l = l := by omega
  simp [singleMutationEntry_def, hsub]

lemma singleMutationEntry_flip {r m i l j k : ℕ} (hi : i ≤ r) :
    singleMutationEntry r m (r - i) l j k = -singleMutationEntry r m i l j k := by
  simp only [singleMutationEntry_def, Nat.sub_sub_self hi]
  ring

private lemma sum_singleMutationEntry_mvPoly {n r i l : ℕ} (hi : i ≤ r) (hl : l ≤ n - r) :
    ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
      MvPolynomial.C (singleMutationEntry r (n - r) i l j k) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
        (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * MvPolynomial.X (1 : Fin 2) ^ k =
      (MvPolynomial.X (1 : Fin 2) ^ l - MvPolynomial.X (1 : Fin 2) ^ (n - r - l)) *
        ((MvPolynomial.X (0 : Fin 2) + 1) ^ (r - i) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ i -
         (MvPolynomial.X (0 : Fin 2) + 1) ^ i *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ (r - i)) := by
  let A : ℕ → MvPolynomial (Fin 2) ℤ := fun j ↦
    (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
      (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j)
  let B : ℕ → MvPolynomial (Fin 2) ℤ := fun k ↦ MvPolynomial.X (1 : Fin 2) ^ k
  have hre : ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
      MvPolynomial.C (singleMutationEntry r (n - r) i l j k) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
        (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * MvPolynomial.X (1 : Fin 2) ^ k =
      ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
        MvPolynomial.C (singleMutationEntry r (n - r) i l j k) * A j * B k := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [A, B]; ring
  have hterm : ∀ j k : ℕ,
      MvPolynomial.C (singleMutationEntry r (n - r) i l j k) * A j * B k =
        (MvPolynomial.C ((if j = i then (1 : ℤ) else 0) - (if j = r - i then 1 else 0)) *
          A j) *
        (MvPolynomial.C ((if k = l then (1 : ℤ) else 0) - (if k = n - r - l then 1 else 0)) *
          B k) := fun j k ↦ by
    simp only [singleMutationEntry_def, map_mul]
    ring
  have hfact : ∑ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1),
      MvPolynomial.C (singleMutationEntry r (n - r) i l j k) * A j * B k =
      (∑ j ∈ Finset.range (r + 1),
        MvPolynomial.C ((if j = i then (1 : ℤ) else 0) - (if j = r - i then 1 else 0)) * A j) *
      (∑ k ∈ Finset.range (n - r + 1),
        MvPolynomial.C ((if k = l then (1 : ℤ) else 0) - (if k = n - r - l then 1 else 0)) *
          B k) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hterm j k
  have hsumA : ∑ j ∈ Finset.range (r + 1),
      MvPolynomial.C ((if j = i then (1 : ℤ) else 0) - (if j = r - i then 1 else 0)) * A j =
      A i - A (r - i) := by
    have hsplit : ∑ j ∈ Finset.range (r + 1),
        MvPolynomial.C ((if j = i then (1 : ℤ) else 0) - (if j = r - i then 1 else 0)) * A j =
        (∑ j ∈ Finset.range (r + 1), (if j = i then A j else 0)) -
        (∑ j ∈ Finset.range (r + 1), (if j = r - i then A j else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).elim),
      ite_eq_left_iff.mpr
        (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le r i)))).elim)]
  have hsumB : ∑ k ∈ Finset.range (n - r + 1),
      MvPolynomial.C ((if k = l then (1 : ℤ) else 0) - (if k = n - r - l then 1 else 0)) *
        B k =
      B l - B (n - r - l) := by
    have hsplit : ∑ k ∈ Finset.range (n - r + 1),
        MvPolynomial.C ((if k = l then (1 : ℤ) else 0) - (if k = n - r - l then 1 else 0)) *
          B k =
        (∑ k ∈ Finset.range (n - r + 1), (if k = l then B k else 0)) -
        (∑ k ∈ Finset.range (n - r + 1), (if k = n - r - l then B k else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).elim),
      ite_eq_left_iff.mpr
        (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le (n - r) l)))).elim)]
  rw [hre, hfact, hsumA, hsumB]
  have hsub : r - (r - i) = i := Nat.sub_sub_self hi
  dsimp only [A, B]
  rw [hsub, add_comm (1 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X (0 : Fin 2))]
  ring

private lemma sum_singleMutationEntry_mvPoly_fin {n r i l : ℕ} (hi : i ≤ r) (hl : l ≤ n - r) :
    ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      MvPolynomial.C (singleMutationEntry r (n - r) i l j.1 k.1) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
        (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1 =
      (MvPolynomial.X (1 : Fin 2) ^ l - MvPolynomial.X (1 : Fin 2) ^ (n - r - l)) *
        ((MvPolynomial.X (0 : Fin 2) + 1) ^ (r - i) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ i -
         (MvPolynomial.X (0 : Fin 2) + 1) ^ i *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ (r - i)) := by
  have h := sum_singleMutationEntry_mvPoly (n := n) hi hl
  rw [← h]
  let f : ℕ → MvPolynomial (Fin 2) ℤ := fun j ↦
    ∑ k ∈ Finset.range (n - r + 1),
      MvPolynomial.C (singleMutationEntry r (n - r) i l j k) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
        (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * MvPolynomial.X (1 : Fin 2) ^ k
  calc ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (singleMutationEntry r (n - r) i l j.1 k.1) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1
      = ∑ j : Fin (r + 1), f j.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Fin.sum_univ_eq_sum_range (fun k ↦
          MvPolynomial.C (singleMutationEntry r (n - r) i l j.1 k) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k)
          (n - r + 1)
    _ = ∑ j ∈ Finset.range (r + 1), f j := Fin.sum_univ_eq_sum_range f (r + 1)

private lemma eq_zero_of_sum_sub_one_pow_mul_X_pow_eq_zero_int {r : ℕ} (c : ℕ → ℤ)
    (hsum : ∑ j ∈ Finset.range (r + 1),
      Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) = 0) :
    ∀ j ≤ r, c j = 0 := by
  have hind : ∀ k ≤ r, c (r - k) = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have htrunc : ∑ j ∈ Finset.range (r - k + 1),
          Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) = 0 := by
        rw [← hsum]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le r k)))
          fun j hj hnot ↦ ?_
        have hj1 : r - k + 1 ≤ j := by simp only [Finset.mem_range] at hnot; omega
        have hj2 : j ≤ r := by simp only [Finset.mem_range] at hj; omega
        have hlt : r - j < k := by omega
        have hcj : c j = 0 := by
          have := ih (r - j) hlt (Nat.sub_le r j)
          rwa [Nat.sub_sub_self hj2] at this
        simp [hcj]
      have hfac : ∑ j ∈ Finset.range (r - k + 1),
            Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) =
          Polynomial.X ^ k * ∑ j ∈ Finset.range (r - k + 1),
            Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - k - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjrk : j ≤ r - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : k + (r - k - j) = r - j := by omega
        calc Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j)
            = Polynomial.C (c j) * (Polynomial.X - 1) ^ j *
                (Polynomial.X ^ k * Polynomial.X ^ (r - k - j)) := by rw [← pow_add, hexp]
          _ = Polynomial.X ^ k *
                (Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - k - j)) := by
              ring
      rw [hfac] at htrunc
      have hinner : ∑ j ∈ Finset.range (r - k + 1),
          Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - k - j) = 0 :=
        (mul_eq_zero.mp htrunc).resolve_left (pow_ne_zero k Polynomial.X_ne_zero)
      have heval := congrArg (Polynomial.evalRingHom (0 : ℤ)) hinner
      rw [map_zero, map_sum, Finset.sum_range_succ] at heval
      have hlt_zero : ∑ j ∈ Finset.range (r - k),
          Polynomial.evalRingHom (0 : ℤ)
            (Polynomial.C (c j) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - k - j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjlt : j < r - k := Finset.mem_range.mp hj
        simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X,
          zero_pow (show r - k - j ≠ 0 by omega), mul_zero]
      rw [hlt_zero, zero_add, Nat.sub_self, pow_zero, mul_one, map_mul, map_pow, map_sub,
        map_one, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
        zero_sub] at heval
      exact (mul_eq_zero.mp heval).resolve_right (pow_ne_zero _ (by decide))
  intro j hj
  have := hind (r - j) (Nat.sub_le r j)
  rwa [Nat.sub_sub_self hj] at this

private lemma inductive_g_recovery_zero {n r t : ℕ} (ht : t ≤ n - r)
    (g : Fin (r + 1) → Fin (n - r + 1) → ℤ)
    (P : MvPolynomial (Fin 2) ℤ)
    (hP : P = ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      MvPolynomial.C (g j k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
        (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1)
    (ht_lt : ∀ k : Fin (n - r + 1), k.1 < t → ∀ j : Fin (r + 1), g j k = 0)
    (ht_coeff : ∀ s : ℕ,
      P.coeff (Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t) = 0) :
    ∀ j : Fin (r + 1), g j ⟨t, Nat.lt_succ_of_le ht⟩ = 0 := by
  let φ : MvPolynomial (Fin 2) ℤ →+* Polynomial (Polynomial ℤ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      ![Polynomial.C (Polynomial.X - 1), Polynomial.X]
  have hcoeff := congrArg (fun Q ↦ (φ Q).coeff t) hP
  have hlhs : (φ P).coeff t = 0 := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm : m = Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) := by
      ext i; fin_cases i <;> simp
    have hmon : MvPolynomial.monomial m (P.coeff m) =
        MvPolynomial.C (P.coeff m) * MvPolynomial.X (0 : Fin 2) ^ m 0 *
          MvPolynomial.X (1 : Fin 2) ^ m 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
        Fin.prod_univ_two, mul_assoc]
    rw [hmon, map_mul, map_mul, map_pow, map_pow]
    simp only [φ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.coe_comp,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hmt
    · have hc0 : P.coeff m = 0 := by
        have hm' : m = Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) t :=
          hmt ▸ hm
        rw [hm']; exact ht_coeff (m 0)
      simp [hc0]
    · rfl
  have hrhs : (φ (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      MvPolynomial.C (g j k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
        (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) *
        MvPolynomial.X (1 : Fin 2) ^ k.1)).coeff t =
      ∑ j ∈ Finset.range (r + 1),
        (if hj : j < r + 1 then
          Polynomial.C (g ⟨j, hj⟩ ⟨t, Nat.lt_succ_of_le ht⟩) *
            (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j)
        else 0) := by
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hfin : ∀ b : Fin (r + 1),
        (φ (∑ k : Fin (n - r + 1),
          MvPolynomial.C (g b k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ b.1 *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - b.1) *
            MvPolynomial.X (1 : Fin 2) ^ k.1)).coeff t =
          if hj : b.1 < r + 1 then
            (φ (∑ k : Fin (n - r + 1),
              MvPolynomial.C (g ⟨b.1, hj⟩ k) *
                (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ b.1 *
                (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - b.1) *
                MvPolynomial.X (1 : Fin 2) ^ k.1)).coeff t
          else 0 := fun b ↦ by
      split_ifs with hb
      · rfl
      · exact (hb b.2).elim
    let termFn : ℕ → Polynomial ℤ := fun j ↦
      if hj : j < r + 1 then
        (φ (∑ k : Fin (n - r + 1),
          MvPolynomial.C (g ⟨j, hj⟩ k) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) *
            MvPolynomial.X (1 : Fin 2) ^ k.1)).coeff t
      else 0
    have hsum_eq : ∑ b : Fin (r + 1),
        (φ (∑ k : Fin (n - r + 1),
          MvPolynomial.C (g b k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ b.1 *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - b.1) *
            MvPolynomial.X (1 : Fin 2) ^ k.1)).coeff t =
        ∑ j ∈ Finset.range (r + 1), termFn j := by
      calc ∑ b : Fin (r + 1), _
          = ∑ b : Fin (r + 1), termFn b.1 := Finset.sum_congr rfl fun b _ ↦ hfin b
        _ = ∑ j ∈ Finset.range (r + 1), termFn j := Fin.sum_univ_eq_sum_range termFn (r + 1)
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < r + 1 := Finset.mem_range.mp hj
    simp only [termFn, hj_lt, ↓reduceDIte, map_sum, Polynomial.finsetSum_coeff]
    have hkt : (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (n - r + 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨t, Nat.lt_succ_of_le ht⟩]
    · have h1 : (1 : Polynomial (Polynomial ℤ)) + Polynomial.C (Polynomial.X - 1) =
          Polynomial.C Polynomial.X := by
        rw [← Polynomial.C_1, ← Polynomial.C_add]
        congr 1; ring
      have hterm : φ (MvPolynomial.C (g ⟨j, hj_lt⟩ ⟨t, Nat.lt_succ_of_le ht⟩) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * MvPolynomial.X (1 : Fin 2) ^ t) =
          Polynomial.C (Polynomial.C (g ⟨j, hj_lt⟩ ⟨t, Nat.lt_succ_of_le ht⟩) *
            Polynomial.X ^ (r - j)) *
            (Polynomial.C (Polynomial.X - 1) + Polynomial.X) ^ j * Polynomial.X ^ t := by
        simp only [φ, map_mul, map_pow, map_add, map_one, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', RingHom.coe_comp, Function.comp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, h1]
        ring
      rw [hterm, Polynomial.coeff_mul_X_pow', ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim),
        Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_zero]
      ring
    · intro k _ hkne
      rcases lt_trichotomy k.1 t with hlt | heq | hgt
      · simp [ht_lt k hlt ⟨j, hj_lt⟩]
      · exact (hkne (Fin.ext heq)).elim
      · have hterm : φ (MvPolynomial.C (g ⟨j, hj_lt⟩ k) *
              (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j *
              (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * MvPolynomial.X (1 : Fin 2) ^ k.1) =
            (Polynomial.C (Polynomial.C (g ⟨j, hj_lt⟩ k)) *
              (Polynomial.C (Polynomial.X - 1) + Polynomial.X) ^ j *
              (1 + Polynomial.C (Polynomial.X - 1)) ^ (r - j)) * Polynomial.X ^ k.1 := by
          simp only [φ, map_mul, map_pow, map_add, map_one, MvPolynomial.eval₂Hom_C,
            MvPolynomial.eval₂Hom_X', RingHom.coe_comp, Function.comp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hterm, Polynomial.coeff_mul_X_pow',
          ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hgt h).elim)]
    · intro hnot; exact (hnot hkt).elim
  rw [hlhs, hrhs] at hcoeff
  have hpoly0 : ∑ j ∈ Finset.range (r + 1),
      Polynomial.C (if hj : j < r + 1 then g ⟨j, hj⟩ ⟨t, Nat.lt_succ_of_le ht⟩
        else 0) * (Polynomial.X - 1) ^ j * Polynomial.X ^ (r - j) = 0 := by
    rw [hcoeff]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < r + 1 := Finset.mem_range.mp hj
    simp [hj_lt]
  intro j
  have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
  have hz := eq_zero_of_sum_sub_one_pow_mul_X_pow_eq_zero_int _ hpoly0 j.1 hjr
  simpa [j.2] using hz

private lemma gMat_uniqueness_int {n r : ℕ} (g₁ g₂ : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℤ)
    (heq :
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (g₁ j k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1 =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (g₂ j k) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1) :
    g₁ = g₂ := by
  have hdiff0 : (0 : MvPolynomial (Fin 2) ℤ) =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C ((g₁ - g₂) j k) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1 := by
    have hsub := (sub_eq_zero.mpr heq).symm
    rw [← Finset.sum_sub_distrib] at hsub
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.sub_apply, map_sub]
    ring
  have hind : ∀ t, ∀ ht : t ≤ n - r, ∀ j : Fin (r + 1),
      (g₁ - g₂) j ⟨t, Nat.lt_succ_of_le ht⟩ = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht j
      exact inductive_g_recovery_zero ht (g₁ - g₂) 0 hdiff0
        (fun k hk i ↦ ih k.1 hk (Nat.lt_succ_iff.mp k.2) i) (fun _ ↦ by simp) j
  ext j k
  have hk : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
  exact sub_eq_zero.mp (hind k.1 hk j)

private lemma isSingleMutation_bounds {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {R : Finset (Fin n)} {hR : R.card = r} (hmut : IsSingleMutation V W R hR) :
    1 ≤ r ∧ r ≤ n := by
  have hrn : r ≤ n := by
    simpa [hR] using Finset.card_le_univ R
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hV : minorDet V R hR = 1 := by simp [minorDet_def]
    have hW : minorDet W R hR = 1 := by simp [minorDet_def]
    have hsign := ((isSingleMutation_def V W R hR).mp hmut).2.2.1
    rw [hV, hW] at hsign
    simp at hsign
  exact ⟨Nat.pos_of_ne_zero hr0, hrn⟩

/-- The $g$-matrix of a single mutation `IsSingleMutation V W R hR` (`def:g-pair`). -/
noncomputable def gMatSingle {n r : ℕ} {V W : Fin n → Fin r → ℝ} {R : Finset (Fin n)}
    {hR : R.card = r} (hmut : IsSingleMutation V W R hR) :
    Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℤ := by
  classical
  have h := isSingleMutation_bounds hmut
  let Y := Classical.choose (exists_isMutationCell h.1 h.2 hmut)
  exact Matrix.of fun j k ↦ singleMutationEntry r (n - r)
    (R.filter fun m ↦ Y m = -1).card (Rᶜ.filter fun m ↦ Y m = -1).card j.1 k.1

/-- Characterization of `gMatSingle` using any mutation cell `Y` witnessing
`IsMutationCell V W R Y` (`1 ≤ r ≤ n`). -/
theorem gMatSingle_eq_of_isMutationCell {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} {R : Finset (Fin n)} {hR : R.card = r}
    (hmut : IsSingleMutation V W R hR) {Y : Fin n → SignType} (hY : IsMutationCell V W R Y) :
    gMatSingle hmut =
      Matrix.of fun j k ↦ singleMutationEntry r (n - r)
        (R.filter fun m ↦ Y m = -1).card (Rᶜ.filter fun m ↦ Y m = -1).card j.1 k.1 := by
  classical
  let Y₀ := Classical.choose (exists_isMutationCell hr hrn hmut)
  have hY₀ : IsMutationCell V W R Y₀ := Classical.choose_spec (exists_isMutationCell hr hrn hmut)
  have hval : gMatSingle hmut = Matrix.of fun j k ↦ singleMutationEntry r (n - r)
      (R.filter fun m ↦ Y₀ m = -1).card (Rᶜ.filter fun m ↦ Y₀ m = -1).card j.1 k.1 := by
    rfl
  let i₀ := (R.filter fun m ↦ Y₀ m = -1).card
  let l₀ := (Rᶜ.filter fun m ↦ Y₀ m = -1).card
  let i := (R.filter fun m ↦ Y m = -1).card
  let l := (Rᶜ.filter fun m ↦ Y m = -1).card
  have hmut₀ : IsMutationOfType V W i₀ l₀ :=
    (isMutationOfType_def V W i₀ l₀).mpr ⟨R, hR, Y₀, hmut, hY₀, rfl, rfl⟩
  have hmut₁ : IsMutationOfType V W i l :=
    (isMutationOfType_def V W i l).mpr ⟨R, hR, Y, hmut, hY, rfl, rfl⟩
  have hpoly₀ := sum_singleMutationEntry_mvPoly_fin (n := n) hmut₀.bounds.1 hmut₀.bounds.2
  have hpoly₁ := sum_singleMutationEntry_mvPoly_fin (n := n) hmut₁.bounds.1 hmut₁.bounds.2
  have hf₀ := fPoly_sub_of_isMutationOfType hr hrn hmut₀
  have hf₁ := fPoly_sub_of_isMutationOfType hr hrn hmut₁
  have heq :
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (singleMutationEntry r (n - r) i₀ l₀ j.1 k.1) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1 =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (singleMutationEntry r (n - r) i l j.1 k.1) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1 := by
    rw [hpoly₀, hpoly₁, ← hf₀, ← hf₁]
  rw [hval]
  exact gMat_uniqueness_int _ _ heq

theorem gMatSingle_symm {n r : ℕ} {V W : Fin n → Fin r → ℝ} {R : Finset (Fin n)}
    {hR : R.card = r} (hmut : IsSingleMutation V W R hR) :
    gMatSingle hmut.symm = -gMatSingle hmut := by
  have h := isSingleMutation_bounds hmut
  obtain ⟨Y, hY⟩ := exists_isMutationCell h.1 h.2 hmut
  rw [gMatSingle_eq_of_isMutationCell h.1 h.2 hmut hY,
    gMatSingle_eq_of_isMutationCell h.1 h.2 hmut.symm hY.symm_flip]
  have hY' := (isMutationCell_def V W R Y).mp hY
  have hsum := card_filter_neg_add_card_filter_neg_self R hY'.1
  have hfltR : (R.filter fun m ↦ flipOn R Y m = -1) = R.filter fun m ↦ (-Y) m = -1 := by
    ext m; simp only [Finset.mem_filter, flipOn_apply, and_congr_right_iff]
    intro hm; simp [hm]
  have hfltC : (Rᶜ.filter fun m ↦ flipOn R Y m = -1) = Rᶜ.filter fun m ↦ Y m = -1 := by
    ext m; simp only [Finset.mem_filter, Finset.mem_compl, flipOn_apply, and_congr_right_iff]
    intro hm; simp [hm]
  have hi : (R.filter fun m ↦ Y m = -1).card ≤ r := by
    rw [← hR]; exact Finset.card_filter_le _ _
  have hflip_card : (R.filter fun m ↦ flipOn R Y m = -1).card =
      r - (R.filter fun m ↦ Y m = -1).card := by
    rw [hfltR]; omega
  ext j k
  simp only [Matrix.neg_apply, Matrix.of_apply, hfltC, hflip_card]
  exact singleMutationEntry_flip hi

theorem gMatSingle_rev_left {n r : ℕ} {V W : Fin n → Fin r → ℝ} {R : Finset (Fin n)}
    {hR : R.card = r} (hmut : IsSingleMutation V W R hR) (j : Fin (r + 1))
    (k : Fin (n - r + 1)) :
    gMatSingle hmut (Fin.rev j) k = -gMatSingle hmut j k := by
  have h := isSingleMutation_bounds hmut
  obtain ⟨Y, hY⟩ := exists_isMutationCell h.1 h.2 hmut
  rw [gMatSingle_eq_of_isMutationCell h.1 h.2 hmut hY]
  have hi : (R.filter fun m ↦ Y m = -1).card ≤ r := by
    rw [← hR]; exact Finset.card_filter_le _ _
  have hj : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
  have hrev : (Fin.rev j).1 = r - j.1 := by simp [Fin.val_rev]
  simp only [Matrix.of_apply, hrev]
  exact singleMutationEntry_rev_left hi hj

theorem gMatSingle_rev_right {n r : ℕ} {V W : Fin n → Fin r → ℝ} {R : Finset (Fin n)}
    {hR : R.card = r} (hmut : IsSingleMutation V W R hR) (j : Fin (r + 1))
    (k : Fin (n - r + 1)) :
    gMatSingle hmut j (Fin.rev k) = -gMatSingle hmut j k := by
  have h := isSingleMutation_bounds hmut
  obtain ⟨Y, hY⟩ := exists_isMutationCell h.1 h.2 hmut
  rw [gMatSingle_eq_of_isMutationCell h.1 h.2 hmut hY]
  have hl : (Rᶜ.filter fun m ↦ Y m = -1).card ≤ n - r := by
    have hcard := Finset.card_filter_le Rᶜ (fun m ↦ Y m = -1)
    rwa [Finset.card_compl, Fintype.card_fin, hR] at hcard
  have hk : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
  have hrev : (Fin.rev k).1 = (n - r) - k.1 := by simp [Fin.val_rev]
  simp only [Matrix.of_apply, hrev]
  exact singleMutationEntry_rev_right hl hk

/-- The $g$-matrix accumulated along a finite `MutationChain V W` (`def:g-pair`). -/
noncomputable def gMatChain {n r : ℕ} :
    ∀ {V W : Fin n → Fin r → ℝ}, MutationChain V W →
      Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℤ
  | _, _, .refl _ _ => 0
  | _, _, .step hmut rest => gMatSingle hmut + gMatChain rest

@[simp]
lemma gMatChain_refl {n r : ℕ} (V : Fin n → Fin r → ℝ) (hV : TauCeti.InGeneralPosition V) :
    gMatChain (MutationChain.refl V hV) = 0 := by rfl

@[simp]
lemma gMatChain_step {n r : ℕ} {V U W : Fin n → Fin r → ℝ} {R : Finset (Fin n)}
    {hR : R.card = r} (hmut : IsSingleMutation V U R hR) (rest : MutationChain U W) :
    gMatChain (MutationChain.step hmut rest) = gMatSingle hmut + gMatChain rest := by rfl

/-- First skew-symmetry of `gMatChain` (`eq:g-skew`): `g_{r - j, k} = -g_{j, k}`. -/
theorem gMatChain_rev_left {n r : ℕ} {V W : Fin n → Fin r → ℝ} (C : MutationChain V W)
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    gMatChain C (Fin.rev j) k = -gMatChain C j k := by
  induction C with
  | refl _ _ => simp
  | step hmut rest ih =>
    simp only [gMatChain_step, Matrix.add_apply, gMatSingle_rev_left, ih]
    ring

/-- Second skew-symmetry of `gMatChain` (`eq:g-skew`): `g_{j, n - r - k} = -g_{j, k}`. -/
theorem gMatChain_rev_right {n r : ℕ} {V W : Fin n → Fin r → ℝ} (C : MutationChain V W)
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    gMatChain C j (Fin.rev k) = -gMatChain C j k := by
  induction C with
  | refl _ _ => simp
  | step hmut rest ih =>
    simp only [gMatChain_step, Matrix.add_apply, gMatSingle_rev_right, ih]
    ring

/-- Antipodal symmetry of `gMatChain` (`eq:g-skew`): `g_{r - j, n - r - k} = g_{j, k}`. -/
theorem gMatChain_rev_rev {n r : ℕ} {V W : Fin n → Fin r → ℝ} (C : MutationChain V W)
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    gMatChain C (Fin.rev j) (Fin.rev k) = gMatChain C j k := by
  rw [gMatChain_rev_left, gMatChain_rev_right, neg_neg]

/-- The $g$-polynomial `g(x, y) = ∑_{j,k} g_{j,k} x^j y^k` associated with a `MutationChain V W`.
-/
noncomputable def gPolyChain {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (C : MutationChain V W) : MvPolynomial (Fin 2) ℤ :=
  ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
    MvPolynomial.C (gMatChain C j k) * MvPolynomial.X (0 : Fin 2) ^ j.1 *
      MvPolynomial.X (1 : Fin 2) ^ k.1

lemma gPolyChain_def {n r : ℕ} {V W : Fin n → Fin r → ℝ} (C : MutationChain V W) :
    gPolyChain C = ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      MvPolynomial.C (gMatChain C j k) * MvPolynomial.X (0 : Fin 2) ^ j.1 *
        MvPolynomial.X (1 : Fin 2) ^ k.1 := by
  rfl

/-- Polynomial difference identity `eq:f-poly-g-poly` along any `MutationChain V W` (`1 ≤ r ≤ n`).
-/
theorem fPoly_sub_eq_of_mutationChain {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (C : MutationChain V W) :
    fPoly W - fPoly V =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (gMatChain C j k) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1 := by
  induction C with
  | refl _ _ => simp
  | @step V U W R hR hmut rest ih =>
    obtain ⟨Y, hY⟩ := exists_isMutationCell hr hrn hmut
    let i := (R.filter fun m ↦ Y m = -1).card
    let l := (Rᶜ.filter fun m ↦ Y m = -1).card
    have hmut_type : IsMutationOfType V U i l :=
      (isMutationOfType_def V U i l).mpr ⟨R, hR, Y, hmut, hY, rfl, rfl⟩
    have hsingle := gMatSingle_eq_of_isMutationCell hr hrn hmut hY
    have hpoly_single := sum_singleMutationEntry_mvPoly_fin (n := n)
      hmut_type.bounds.1 hmut_type.bounds.2
    have hsum_single : fPoly U - fPoly V =
        ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
          MvPolynomial.C (gMatSingle hmut j k) *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1 := by
      rw [fPoly_sub_of_isMutationOfType hr hrn hmut_type, ← hpoly_single, hsingle]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp [i, l]
    calc fPoly W - fPoly V
        = (fPoly U - fPoly V) + (fPoly W - fPoly U) := by ring
      _ = (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
            MvPolynomial.C (gMatSingle hmut j k) *
              (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
              (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) *
              MvPolynomial.X (1 : Fin 2) ^ k.1) +
          (∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
            MvPolynomial.C (gMatChain rest j k) *
              (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
              (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) *
              MvPolynomial.X (1 : Fin 2) ^ k.1) := by
          rw [hsum_single, ih]
      _ = ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
            MvPolynomial.C ((gMatSingle hmut + gMatChain rest) j k) *
              (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
              (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) *
              MvPolynomial.X (1 : Fin 2) ^ k.1 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.add_apply, map_add]
          ring

end ChainGMatrix

/-! ### 2. Path Independence and Canonical $g$-Matrix (`def:g-pair`) -/

section CanonicalGMatrix

/-- Path independence of the $g$-matrix (`1 ≤ r ≤ n`): any two `MutationChain`s from `V` to `W`
produce the same $g$-matrix. -/
theorem gMatChain_eq_of_chains {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (C₁ C₂ : MutationChain V W) :
    gMatChain C₁ = gMatChain C₂ :=
  gMat_uniqueness_int _ _
    ((fPoly_sub_eq_of_mutationChain hr hrn C₁).symm.trans
      (fPoly_sub_eq_of_mutationChain hr hrn C₂))

/-- Canonical integer $g$-matrix `g(V → W)` of a pair of configurations (`def:g-pair`), defined for
`1 ≤ r ≤ n` and configurations in general position via `exists_mutationChain` and `0` otherwise.
-/
noncomputable def gMat {n r : ℕ} (V W : Fin n → Fin r → ℝ) :
    Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℤ := by
  classical
  exact if h : 1 ≤ r ∧ r ≤ n ∧ TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W then
    gMatChain (Classical.choice (exists_mutationChain h.1 h.2.1 h.2.2.1 h.2.2.2))
  else 0

lemma gMat_eq_zero_of_not_bounds {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (hnot : ¬ (1 ≤ r ∧ r ≤ n ∧ TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W)) :
    gMat V W = 0 := by
  classical
  simp only [gMat, dite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]

/-- Canonical $g$-matrix agrees with `gMatChain C` for any `C : MutationChain V W` (`1 ≤ r ≤ n`).
-/
theorem gMat_eq_gMatChain {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (C : MutationChain V W) :
    gMat V W = gMatChain C := by
  classical
  have h : 1 ≤ r ∧ r ≤ n ∧ TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W :=
    ⟨hr, hrn, C.inGeneralPosition_left, C.inGeneralPosition_right⟩
  have hg : gMat V W =
      gMatChain (Classical.choice (exists_mutationChain h.1 h.2.1 h.2.2.1 h.2.2.2)) := by
    change (if h' : 1 ≤ r ∧ r ≤ n ∧ TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W then
      gMatChain (Classical.choice (exists_mutationChain h'.1 h'.2.1 h'.2.2.1 h'.2.2.2))
      else 0) = _
    split_ifs
    rfl
  rw [hg]
  exact gMatChain_eq_of_chains hr hrn _ C

/-- Real $g$-matrix `g(V → W) : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ`. -/
noncomputable def gMatReal {n r : ℕ} (V W : Fin n → Fin r → ℝ) :
    Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℝ :=
  Matrix.of fun j k ↦ (gMat V W j k : ℝ)

lemma gMatReal_def {n r : ℕ} (V W : Fin n → Fin r → ℝ) :
    gMatReal V W = Matrix.of fun j k ↦ (gMat V W j k : ℝ) := by rfl

@[simp]
lemma gMatReal_apply {n r : ℕ} (V W : Fin n → Fin r → ℝ)
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    gMatReal V W j k = (gMat V W j k : ℝ) := by rfl

/-- Canonical bivariate $g$-polynomial `g_{V → W}(x, y) = ∑_{j,k} g_{j,k} x^j y^k` in
`MvPolynomial (Fin 2) ℤ`. -/
noncomputable def gPoly {n r : ℕ} (V W : Fin n → Fin r → ℝ) : MvPolynomial (Fin 2) ℤ :=
  ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
    MvPolynomial.C (gMat V W j k) * MvPolynomial.X (0 : Fin 2) ^ j.1 *
      MvPolynomial.X (1 : Fin 2) ^ k.1

lemma gPoly_def {n r : ℕ} (V W : Fin n → Fin r → ℝ) :
    gPoly V W = ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      MvPolynomial.C (gMat V W j k) * MvPolynomial.X (0 : Fin 2) ^ j.1 *
        MvPolynomial.X (1 : Fin 2) ^ k.1 := by rfl

theorem gPoly_eq_gPolyChain {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (C : MutationChain V W) :
    gPoly V W = gPolyChain C := by
  rw [gPoly_def, gPolyChain_def, gMat_eq_gMatChain hr hrn C]

/-- Uniqueness characterization of `gMat V W` from `eq:f-poly-g-poly`: any matrix satisfying the
expansion for `fPoly W - fPoly V` equals `gMat V W`. -/
theorem gMat_eq_of_fPoly_sub_eq_sum {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) (g : Matrix (Fin (r + 1)) (Fin (n - r + 1)) ℤ)
    (hfg : fPoly W - fPoly V =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (g j k) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1) :
    gMat V W = g := by
  obtain ⟨C⟩ := exists_mutationChain hr hrn hV hW
  rw [gMat_eq_gMatChain hr hrn C]
  exact gMat_uniqueness_int _ _ ((fPoly_sub_eq_of_mutationChain hr hrn C).symm.trans hfg)

/-- Value of `gMat V W` for a mutation of type `(i, l)`. -/
theorem gMat_eq_of_isMutationOfType {n r i l : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hmut : IsMutationOfType V W i l) :
    gMat V W = Matrix.of fun j k ↦ singleMutationEntry r (n - r) i l j.1 k.1 := by
  obtain ⟨R, hR, Y, hsm, hY, hi, hl⟩ := (isMutationOfType_def V W i l).mp hmut
  have hsm' := (isSingleMutation_def V W R hR).mp hsm
  have hchain : gMatChain (MutationChain.step hsm (MutationChain.refl W hsm'.2.1)) =
      Matrix.of fun j k ↦ singleMutationEntry r (n - r) i l j.1 k.1 := by
    rw [gMatChain_step, gMatChain_refl, add_zero,
      gMatSingle_eq_of_isMutationCell hr hrn hsm hY, ← hi, ← hl]
  rw [gMat_eq_gMatChain hr hrn (MutationChain.step hsm (MutationChain.refl W hsm'.2.1)), hchain]

end CanonicalGMatrix

/-! ### 3. Main Properties of $g(V \to W)$ (`thm:f-g`) -/

section TheoremFG

/-- First skew-symmetry of `gMat` (`thm:f-g`, `eq:g-skew`): `g_{r - j, k} = -g_{j, k}`. -/
theorem gMat_rev_left {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    gMat V W (Fin.rev j) k = -gMat V W j k := by
  by_cases h : 1 ≤ r ∧ r ≤ n ∧ TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W
  · obtain ⟨C⟩ := exists_mutationChain h.1 h.2.1 h.2.2.1 h.2.2.2
    rw [gMat_eq_gMatChain h.1 h.2.1 C]
    exact gMatChain_rev_left C j k
  · rw [gMat_eq_zero_of_not_bounds h]; simp

/-- Second skew-symmetry of `gMat` (`thm:f-g`, `eq:g-skew`): `g_{j, n - r - k} = -g_{j, k}`. -/
theorem gMat_rev_right {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    gMat V W j (Fin.rev k) = -gMat V W j k := by
  by_cases h : 1 ≤ r ∧ r ≤ n ∧ TauCeti.InGeneralPosition V ∧ TauCeti.InGeneralPosition W
  · obtain ⟨C⟩ := exists_mutationChain h.1 h.2.1 h.2.2.1 h.2.2.2
    rw [gMat_eq_gMatChain h.1 h.2.1 C]
    exact gMatChain_rev_right C j k
  · rw [gMat_eq_zero_of_not_bounds h]; simp

/-- Antipodal symmetry of `gMat` (`thm:f-g`, `eq:g-skew`): `g_{r - j, n - r - k} = g_{j, k}`. -/
theorem gMat_rev_rev {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    gMat V W (Fin.rev j) (Fin.rev k) = gMat V W j k := by
  rw [gMat_rev_left, gMat_rev_right, neg_neg]

/-- Skew-symmetry of `gPoly` in `x` (`thm:f-g`, `eq:g-poly-skew`):
`g(x, y) = -x^r g(1 / x, y)`. -/
theorem gPoly_eval_inv_left {K : Type*} [Field K] {n r : ℕ} (V W : Fin n → Fin r → ℝ)
    {x : K} (hx : x ≠ 0) (y : K) :
    MvPolynomial.eval₂ (Int.castRingHom K) ![x, y] (gPoly V W) =
      -(x ^ r * MvPolynomial.eval₂ (Int.castRingHom K) ![x⁻¹, y] (gPoly V W)) := by
  rw [gPoly_def, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    map_sum, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hjrev : (Fin.rev j).1 = r - j.1 := by simp [Fin.val_rev]
  have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
  have hpow : x ^ r = x ^ j.1 * x ^ (r - j.1) := by rw [← pow_add, Nat.add_sub_cancel' hjr]
  simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.revPerm_apply, gMat_rev_left, map_neg]
  rw [hjrev, hpow, inv_pow]
  field_simp

/-- Skew-symmetry of `gPoly` in `y` (`thm:f-g`, `eq:g-poly-skew`):
`g(x, y) = -y^(n - r) g(x, 1 / y)`. -/
theorem gPoly_eval_inv_right {K : Type*} [Field K] {n r : ℕ} (V W : Fin n → Fin r → ℝ)
    (x : K) {y : K} (hy : y ≠ 0) :
    MvPolynomial.eval₂ (Int.castRingHom K) ![x, y] (gPoly V W) =
      -(y ^ (n - r) * MvPolynomial.eval₂ (Int.castRingHom K) ![x, y⁻¹] (gPoly V W)) := by
  rw [gPoly_def, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    map_sum, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkrev : (Fin.rev k).1 = (n - r) - k.1 := by simp [Fin.val_rev]
  have hknr : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
  have hpow : y ^ (n - r) = y ^ k.1 * y ^ ((n - r) - k.1) := by
    rw [← pow_add, Nat.add_sub_cancel' hknr]
  simp only [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.revPerm_apply, gMat_rev_right, map_neg]
  rw [hkrev, hpow, inv_pow]
  field_simp

/-- Antipodal symmetry of `gPoly` (`thm:f-g`, `eq:g-poly-skew`):
`g(x, y) = x^r y^(n - r) g(1 / x, 1 / y)`. -/
theorem gPoly_eval_inv_both {K : Type*} [Field K] {n r : ℕ} (V W : Fin n → Fin r → ℝ)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    MvPolynomial.eval₂ (Int.castRingHom K) ![x, y] (gPoly V W) =
      x ^ r * y ^ (n - r) * MvPolynomial.eval₂ (Int.castRingHom K) ![x⁻¹, y⁻¹] (gPoly V W) := by
  rw [gPoly_eval_inv_left V W hx y, gPoly_eval_inv_right V W x⁻¹ hy]
  ring

/-- Main polynomial difference identity (`thm:f-g`, `eq:f-poly-g-poly`) in `MvPolynomial (Fin 2) ℤ`:
`f_W(x, y) - f_V(x, y) = ∑_{j,k} g_{j,k} (x + y)^j (1 + x)^(r - j) y^k`. -/
theorem fPoly_sub_eq_gPoly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) :
    fPoly W - fPoly V =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (gMat V W j k) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ j.1 *
          (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j.1) * MvPolynomial.X (1 : Fin 2) ^ k.1 := by
  obtain ⟨C⟩ := exists_mutationChain hr hrn hV hW
  rw [gMat_eq_gMatChain hr hrn C]
  exact fPoly_sub_eq_of_mutationChain hr hrn C

/-- Rational substitution form of `eq:f-poly-g-poly` (`thm:f-g`): over any field `K`, for
`1 + x ≠ 0`, `f_W(x, y) - f_V(x, y) = (1 + x)^r g((x + y) / (1 + x), y)`. -/
theorem fPoly_sub_eval_eq_gPoly {K : Type*} [Field K] {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) (x y : K) (hx : 1 + x ≠ 0) :
    MvPolynomial.eval₂ (Int.castRingHom K) ![x, y] (fPoly W - fPoly V) =
      (1 + x) ^ r *
        MvPolynomial.eval₂ (Int.castRingHom K) ![(x + y) / (1 + x), y] (gPoly V W) := by
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom K) ![x, y])
    (fPoly_sub_eq_gPoly hr hrn hV hW)
  simp only [MvPolynomial.coe_eval₂Hom] at h
  rw [h, gPoly_def, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom, map_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
  have hpow : (1 + x) ^ r = (1 + x) ^ j.1 * (1 + x) ^ (r - j.1) := by
    rw [← pow_add, Nat.add_sub_cancel' hjr]
  simp only [map_mul, map_pow, map_add, map_one, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hpow, div_pow]
  field_simp

private lemma coeff_X0_pow_mul_X1_pow (a b s t : ℕ) :
    ((MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b :
        MvPolynomial (Fin 2) ℤ)).coeff
      (Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t) =
      if a = s ∧ b = t then 1 else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  have heq : Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b =
      Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t ↔ a = s ∧ b = t := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0 h1
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  simp [heq]

private lemma coeff_fPoly {n r : ℕ} (V : Fin n → Fin r → ℝ) (s t : ℕ) :
    (fPoly V).coeff (Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t) =
      (fCount V s t : ℤ) := by
  classical
  rw [fPoly_def, MvPolynomial.coeff_sum]
  have hsum : ∑ F ∈ dissectionFinset V,
      (MvPolynomial.X (0 : Fin 2) ^ zeroCount F * MvPolynomial.X (1 : Fin 2) ^ negCount F).coeff
        (Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t) =
      ∑ F ∈ dissectionFinset V, if zeroCount F = s ∧ negCount F = t then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun F _ ↦ coeff_X0_pow_mul_X1_pow (zeroCount F) (negCount F) s t
  rw [hsum, Finset.sum_boole, fCount_def]

private lemma coeff_fPoly_gTerm (r j k s t : ℕ) :
    ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ j *
        (1 + MvPolynomial.X (0 : Fin 2)) ^ (r - j) * MvPolynomial.X (1 : Fin 2) ^ k).coeff
      (Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t) =
      if k ≤ t ∧ j + k ≤ s + t then
        (Nat.choose j (t - k) : ℤ) * (Nat.choose (r - j) (s + t - j - k) : ℤ)
      else 0 := by
  let μ : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t
  have h1 : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) :
        MvPolynomial (Fin 2) ℤ) ^ j =
      ∑ a ∈ Finset.range (j + 1), MvPolynomial.C (Nat.choose j a : ℤ) *
        MvPolynomial.X (0 : Fin 2) ^ (j - a) * MvPolynomial.X (1 : Fin 2) ^ a := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← MvPolynomial.C_eq_natCast]; ring
  have h2 : (1 + MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ (r - j) =
      ∑ b ∈ Finset.range (r - j + 1), MvPolynomial.C (Nat.choose (r - j) b : ℤ) *
        MvPolynomial.X (0 : Fin 2) ^ b := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← MvPolynomial.C_eq_natCast]; simp [mul_comm]
  rw [h1, h2, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ a ∈ Finset.range (j + 1), ∀ b ∈ Finset.range (r - j + 1),
      (MvPolynomial.C (Nat.choose j a : ℤ) * MvPolynomial.X (0 : Fin 2) ^ (j - a) *
          MvPolynomial.X (1 : Fin 2) ^ a *
          (MvPolynomial.C (Nat.choose (r - j) b : ℤ) * MvPolynomial.X (0 : Fin 2) ^ b) *
          MvPolynomial.X (1 : Fin 2) ^ k).coeff μ =
        if j - a + b = s ∧ a + k = t then
          (Nat.choose j a : ℤ) * (Nat.choose (r - j) b : ℤ) else 0 := by
    intro a _ b _
    have hmul :
        MvPolynomial.C (Nat.choose j a : ℤ) * MvPolynomial.X (0 : Fin 2) ^ (j - a) *
            MvPolynomial.X (1 : Fin 2) ^ a *
            (MvPolynomial.C (Nat.choose (r - j) b : ℤ) * MvPolynomial.X (0 : Fin 2) ^ b) *
            MvPolynomial.X (1 : Fin 2) ^ k =
          MvPolynomial.C ((Nat.choose j a : ℤ) * (Nat.choose (r - j) b : ℤ)) *
            (MvPolynomial.X (0 : Fin 2) ^ (j - a + b) * MvPolynomial.X (1 : Fin 2) ^ (a + k)) := by
      rw [map_mul, pow_add, pow_add]; ring
    rw [hmul, MvPolynomial.coeff_C_mul, coeff_X0_pow_mul_X1_pow]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl (hterm a ha)]
  by_cases hcond : k ≤ t ∧ j + k ≤ s + t
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim)]
    by_cases ha_le : t - k ≤ j
    · have ha_mem : t - k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (t - k)]
      · by_cases hb_le : s + t - j - k ≤ r - j
        · have hb_mem : s + t - j - k ∈ Finset.range (r - j + 1) :=
            Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single (s + t - j - k)]
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, by omega⟩).elim)]
          · intro b _ hbne
            rw [ite_eq_right_iff.mpr (fun ⟨h, _⟩ ↦ (hbne (by omega)).elim)]
          · intro hnot; exact (hnot hb_mem).elim
        · have hzero : Nat.choose (r - j) (s + t - j - k) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp only [hzero, Nat.cast_zero, mul_zero]
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hb' : b ≤ r - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [ite_eq_right_iff.mpr (fun ⟨h, _⟩ ↦ (hb_le (by omega)).elim)]
      · intro a _ hane
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ (hane (by omega)).elim)]
      · intro hnot; exact (hnot ha_mem).elim
    · have hzero : Nat.choose j (t - k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [hzero, Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have ha' : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [ite_eq_right_iff.mpr (fun ⟨_, h⟩ ↦ (ha_le (by omega)).elim)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have ha' : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ ↦ (hcond ⟨by omega, by omega⟩).elim)]

/-- Coefficient-wise linear relation (`thm:f-g`, `eq:f-g-coefficients`): for all `s, t : ℕ`,
`f_{s,t}(W) - f_{s,t}(V) = ∑_{j,k} C(j, t - k) * C(r - j, s + t - j - k) * g_{j,k}(V → W)`
(where terms with `t < k` or `s + t < j + k` vanish). -/
theorem fCount_sub_eq_gMat {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) (s t : ℕ) :
    (fCount W s t : ℤ) - (fCount V s t : ℤ) =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        if k.1 ≤ t ∧ j.1 + k.1 ≤ s + t then
          (Nat.choose j.1 (t - k.1) : ℤ) *
            (Nat.choose (r - j.1) (s + t - j.1 - k.1) : ℤ) * gMat V W j k
        else 0 := by
  have hpoly := congrArg (fun P : MvPolynomial (Fin 2) ℤ ↦
    P.coeff (Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t))
    (fPoly_sub_eq_gPoly hr hrn hV hW)
  rw [MvPolynomial.coeff_sub, coeff_fPoly, coeff_fPoly, MvPolynomial.coeff_sum] at hpoly
  rw [hpoly]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, mul_assoc, MvPolynomial.coeff_C_mul, ← mul_assoc, coeff_fPoly_gTerm]
  split_ifs <;> ring

/-- Antisymmetry of the $g$-matrix (`thm:f-g` part 3): `g(W → V) = -g(V → W)`. -/
theorem gMat_swap {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) :
    gMat W V = -gMat V W := by
  refine gMat_eq_of_fPoly_sub_eq_sum hr hrn hW hV (-gMat V W) ?_
  have h := congrArg (-·) (fPoly_sub_eq_gPoly hr hrn hV hW)
  rw [neg_sub] at h
  rw [h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.neg_apply, map_neg]
  ring

theorem gMat_self {n r : ℕ} (V : Fin n → Fin r → ℝ) : gMat V V = 0 := by
  by_cases h : 1 ≤ r ∧ r ≤ n ∧ TauCeti.InGeneralPosition V
  · rw [gMat_eq_gMatChain h.1 h.2.1 (MutationChain.refl V h.2.2), gMatChain_refl]
  · refine gMat_eq_zero_of_not_bounds fun ⟨h1, h2, h3, _⟩ ↦ h ⟨h1, h2, h3⟩

theorem gMat_add {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) {V U W : Fin n → Fin r → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hU : TauCeti.InGeneralPosition U)
    (hW : TauCeti.InGeneralPosition W) :
    gMat V U + gMat U W = gMat V W := by
  symm
  refine gMat_eq_of_fPoly_sub_eq_sum hr hrn hV hW (gMat V U + gMat U W) ?_
  have h1 := fPoly_sub_eq_gPoly hr hrn hV hU
  have h2 := fPoly_sub_eq_gPoly hr hrn hU hW
  calc fPoly W - fPoly V
      = (fPoly U - fPoly V) + (fPoly W - fPoly U) := by ring
    _ = _ := by
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.add_apply, map_add]
        ring

theorem gMat_eq_of_sameMinorSign {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V V' W W' : Fin n → Fin r → ℝ} (hV : SameMinorSign V V') (hW : SameMinorSign W W') :
    gMat V' W' = gMat V W := by
  have hV' := (sameMinorSign_def V V').mp hV
  have hW' := (sameMinorSign_def W W').mp hW
  refine gMat_eq_of_fPoly_sub_eq_sum hr hrn hV'.2.1 hW'.2.1 (gMat V W) ?_
  rw [← fPoly_eq_of_same_minorSign hrn hV, ← fPoly_eq_of_same_minorSign hrn hW]
  exact fPoly_sub_eq_gPoly hr hrn hV'.1 hW'.1

theorem gPoly_swap {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) :
    gPoly W V = -gPoly V W := by
  simp only [gPoly_def, gMat_swap hr hrn hV hW, Matrix.neg_apply, map_neg, neg_mul,
    Finset.sum_neg_distrib]

end TheoremFG

/-! ### 4. Dual $f^*$-Polynomial Formula and Gale Duality (`thm:f*-g*`, `cor:g-pair-dual`) -/

section DualFGStar

/-- Dual bivariate polynomial identity (`thm:f*-g*`, `eq:f*-g*`):
`f^*_W(x, y) - f^*_V(x, y) = ∑_{j,k} g_{j,k}(W → V) (x + y)^k (x + 1)^{n - r - k} y^j`. -/
theorem fStarPoly_sub_eq_gPoly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) :
    fStarPoly W - fStarPoly V =
      ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
        MvPolynomial.C (gMat W V j k) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ k.1 *
          (MvPolynomial.X (0 : Fin 2) + 1) ^ (n - r - k.1) *
          MvPolynomial.X (1 : Fin 2) ^ j.1 := by
  let LHS : MvPolynomial (Fin 2) ℤ := fStarPoly W - fStarPoly V
  let RHS : MvPolynomial (Fin 2) ℤ :=
    ∑ j : Fin (r + 1), ∑ k : Fin (n - r + 1),
      MvPolynomial.C (gMat W V j k) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ k.1 *
        (MvPolynomial.X (0 : Fin 2) + 1) ^ (n - r - k.1) *
        MvPolynomial.X (1 : Fin 2) ^ j.1
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.map (Int.castRingHom ℝ) (LHS - RHS)
  have hzero : ∀ x y : ℝ, x + 1 ≠ 0 → MvPolynomial.eval ![x, y] P = 0 := by
    intro x y hx
    have hP_eval : MvPolynomial.eval ![x, y] P =
        MvPolynomial.eval₂ (Int.castRingHom ℝ) ![x, y] LHS -
          MvPolynomial.eval₂ (Int.castRingHom ℝ) ![x, y] RHS := by
      simp only [P, MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, map_sub]
    have hLHS : MvPolynomial.eval₂ (Int.castRingHom ℝ) ![x, y] LHS =
        -((x + 1) ^ n * MvPolynomial.eval₂ (Int.castRingHom ℝ)
          ![-x / (x + 1), (x + y) / (x + 1)] (fPoly W - fPoly V)) := by
      dsimp only [LHS]
      simp only [← MvPolynomial.coe_eval₂Hom, map_sub]
      simp only [MvPolynomial.coe_eval₂Hom, fStarPoly_eval_eq_fPoly hr hrn hW x y hx,
        fStarPoly_eval_eq_fPoly hr hrn hV x y hx]
      ring
    have hfg := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom ℝ)
      ![-x / (x + 1), (x + y) / (x + 1)]) (fPoly_sub_eq_gPoly hr hrn hV hW)
    simp only [MvPolynomial.coe_eval₂Hom] at hfg
    rw [hP_eval, hLHS, hfg]
    dsimp only [RHS]
    rw [← MvPolynomial.coe_eval₂Hom, map_sum, ← MvPolynomial.coe_eval₂Hom, map_sum,
      Finset.mul_sum, ← Finset.sum_neg_distrib, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hjr : j.1 ≤ r := Nat.lt_succ_iff.mp j.2
    have hknr : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
    have hswap : gMat W V j k = -gMat V W j k := by rw [gMat_swap hr hrn hV hW]; simp
    have hexp : j.1 + (r - j.1) + k.1 + (n - r - k.1) = n := by omega
    have hpow : (x + 1) ^ n = (x + 1) ^ j.1 * (x + 1) ^ (r - j.1) *
        (x + 1) ^ k.1 * (x + 1) ^ (n - r - k.1) := by
      rw [← pow_add, ← pow_add, ← pow_add, hexp]
    have hxy_add : -x / (x + 1) + (x + y) / (x + 1) = y / (x + 1) := by
      field_simp; ring
    have h1x : 1 + -x / (x + 1) = 1 / (x + 1) := by
      field_simp; ring
    simp only [map_mul, map_pow, map_add, map_one, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, hswap, map_neg,
      hxy_add, h1x]
    rw [hpow, div_pow, div_pow, div_pow]
    have hgoal : (x + 1) ^ j.1 * (x + 1) ^ (r - j.1) * (x + 1) ^ k.1 *
        (x + 1) ^ (n - r - k.1) *
        (-(Int.castRingHom ℝ (gMat V W j k)) * (y ^ j.1 / (x + 1) ^ j.1) *
          (1 / (x + 1) ^ (r - j.1)) * ((x + y) ^ k.1 / (x + 1) ^ k.1)) =
        -(Int.castRingHom ℝ (gMat V W j k) * (x + y) ^ k.1 * (x + 1) ^ (n - r - k.1) *
          y ^ j.1) := by
      field_simp
    simpa [one_pow] using hgoal
  have hP0 : P = 0 := by
    by_contra hne
    obtain ⟨xy, hxy, hxy_ne⟩ := exists_nonroot_in_box P hne (fun _ ↦ 0) (fun _ ↦ 1)
      (fun _ ↦ zero_lt_one)
    have hxy_eq : ![xy 0, xy 1] = xy := by
      ext i; fin_cases i <;> rfl
    have hx1 : xy 0 + 1 ≠ 0 := by linarith [(hxy 0).1]
    have hz := hzero (xy 0) (xy 1) hx1
    rw [hxy_eq] at hz
    exact hxy_ne hz
  have h0 : MvPolynomial.map (Int.castRingHom ℝ) (LHS - RHS) =
      MvPolynomial.map (Int.castRingHom ℝ) 0 := by
    rw [map_zero]
    exact hP0
  exact sub_eq_zero.mp (MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective h0)

/-- Gale duality of $g$-matrices (`cor:g-pair-dual`): if `V^*, W^*` are Gale duals of `V, W`
(`r + m = n`, `1 ≤ r`), then `g_{j,k}(V → W) = -g_{k,j}(V^* → W^*)`. -/
theorem gMat_galeDual {n r m : ℕ} (hr : 1 ≤ r) (hm : r + m = n)
    {V W : Fin n → Fin r → ℝ} {Vstar Wstar : Fin n → Fin m → ℝ}
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hGV : IsGaleDualConfig V Vstar) (hGW : IsGaleDualConfig W Wstar)
    (j : Fin (r + 1)) (k : Fin (n - r + 1)) :
    gMat V W j k = -gMat Vstar Wstar (k.cast (by omega)) (j.cast (by omega)) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hk_eq : Fin.rev k = k := by ext; simp; omega
    have hskew : gMat V W j k = -gMat V W j k := by
      conv_lhs => rw [← hk_eq, gMat_rev_right]
    have h0 : gMat V W j k = 0 := by omega
    have hstar0 : gMat Vstar Wstar (k.cast (by omega)) (j.cast (by omega)) = 0 := by
      rw [gMat_eq_zero_of_not_bounds (by omega)]; simp
    rw [h0, hstar0, neg_zero]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hmn : m ≤ n := by omega
    have hVstar : TauCeti.InGeneralPosition Vstar := hGV.inGeneralPosition_right hm hV
    have hWstar : TauCeti.InGeneralPosition Wstar := hGW.inGeneralPosition_right hm hW
    have hfs := fStarPoly_sub_eq_gPoly hr (by omega) hV hW
    have hfstar : fStarPoly W - fStarPoly V = fPoly Wstar - fPoly Vstar := by
      rw [hGW.fStarPoly_eq_fPoly hm, hGV.fStarPoly_eq_fPoly hm]
    rw [hfstar] at hfs
    have hnr : n - r + 1 = m + 1 := by omega
    have hmr : r + 1 = n - m + 1 := by omega
    let g₁ : Matrix (Fin (m + 1)) (Fin (n - m + 1)) ℤ :=
      Matrix.of fun k' j' ↦ gMat V W (j'.cast hmr.symm) (k'.cast hnr.symm)
    have hswap_sum :
        ∑ j' : Fin (r + 1), ∑ k' : Fin (n - r + 1),
          MvPolynomial.C (gMat W V j' k') *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ k'.1 *
            (MvPolynomial.X (0 : Fin 2) + 1) ^ (n - r - k'.1) *
            MvPolynomial.X (1 : Fin 2) ^ j'.1 =
        ∑ k' : Fin (m + 1), ∑ j' : Fin (n - m + 1),
          MvPolynomial.C ((-g₁) k' j') *
            (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) ^ k'.1 *
            (1 + MvPolynomial.X (0 : Fin 2)) ^ (m - k'.1) *
            MvPolynomial.X (1 : Fin 2) ^ j'.1 := by
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv (Fin.castOrderIso hnr).toEquiv _ _ fun k' ↦ ?_
      refine Fintype.sum_equiv (Fin.castOrderIso hmr).toEquiv _ _ fun j' ↦ ?_
      have hsub_eq : n - r - k'.1 = m - k'.1 := by omega
      have hswap : gMat W V j' k' = -gMat V W j' k' := by rw [gMat_swap hr (by omega) hV hW]; simp
      simp only [g₁, Matrix.neg_apply, Matrix.of_apply, RelIso.coe_fn_toEquiv,
        Fin.castOrderIso_apply, Fin.val_cast, hswap, Fin.cast_cast, Fin.cast_eq_self,
        add_comm (1 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X (0 : Fin 2))]
      rw [hsub_eq]
    have heq : gMat Vstar Wstar = -g₁ :=
      gMat_eq_of_fPoly_sub_eq_sum hm1 hmn hVstar hWstar (-g₁) (hfs.trans hswap_sum)
    have hkj := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (n - m + 1)) ℤ ↦
      M (k.cast (by omega)) (j.cast (by omega))) heq
    simp only [g₁, Matrix.neg_apply, Matrix.of_apply, Fin.cast_cast, Fin.cast_eq_self] at hkj
    omega

end DualFGStar

/-! ### 5. Neighborly and Coneighborly Pairs (`prop:f-neighborly-coneighborly`) -/

section NeighborlyConeighborlyVanishing

private lemma coeff_fStarPoly {n r : ℕ} (V : Fin n → Fin r → ℝ) {s : ℕ} (hs : s ≤ n) (t : ℕ) :
    (fStarPoly V).coeff (Finsupp.single (0 : Fin 2) (n - s) + Finsupp.single (1 : Fin 2) t) =
      (fStarCount V s t : ℤ) := by
  classical
  rw [fStarPoly_def, MvPolynomial.coeff_sum]
  have hsum : ∑ F ∈ dependencyFinset V,
      (MvPolynomial.X (0 : Fin 2) ^ zeroCount F * MvPolynomial.X (1 : Fin 2) ^ negCount F).coeff
        (Finsupp.single (0 : Fin 2) (n - s) + Finsupp.single (1 : Fin 2) t) =
      ∑ F ∈ dependencyFinset V,
        if posCount F + negCount F = s ∧ negCount F = t then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [coeff_X0_pow_mul_X1_pow]
    have htot := zeroCount_add_negCount_add_posCount F
    have hiff : (zeroCount F = n - s ∧ negCount F = t) ↔
        (posCount F + negCount F = s ∧ negCount F = t) := by omega
    simp [hiff]
  rw [hsum, Finset.sum_boole, fStarCount_def]

/-- Face count vanishing for coneighborly configurations (`1 ≤ r ≤ n`, general position):
`t + 1 ≤ (n - r + 1) / 2 → f_{s,t}(V) = 0`. -/
theorem fCount_eq_zero_of_isConeighborly {n r : ℕ} (hrn : r ≤ n)
    {V : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V) (hVc : IsConeighborly V)
    {s t : ℕ} (ht : t + 1 ≤ (n - r + 1) / 2) : fCount V s t = 0 := by
  by_cases hnr : r = n
  · subst hnr; omega
  · have hm1 : 1 ≤ n - r := by omega
    have hmn : n - r ≤ n := Nat.sub_le n r
    have hm : r + (n - r) = n := Nat.add_sub_of_le hrn
    obtain ⟨Vstar, hGV⟩ := exists_isGaleDualConfig hrn hV
    have hVstar := hGV.inGeneralPosition_right hm hV
    have hVnb : IsNeighborly Vstar :=
      (hGV.symm.isNeighborly_iff_isConeighborly hm1 (by omega) hVstar).mpr hVc
    have hfstar0 := (isNeighborly_iff_fStarCount_eq_zero hm1 hmn hVstar).mp hVnb
    by_cases hsn : s ≤ n
    · have hfc := hGV.symm.fStarCount_eq_fCount (by omega) (s := n - s) (t := t) (Nat.sub_le n s)
      have hsub : n - (n - s) = s := Nat.sub_sub_self hsn
      rw [hsub] at hfc
      rw [← hfc]
      exact hfstar0 (n - s) t (by omega)
    · exact fCount_eq_zero_of_not_bounds hV (fun hb ↦ by omega)

/-- For coneighborly configurations `V, W`, `gMat V W = 0` (`prop:f-neighborly-coneighborly`). -/
theorem gMat_eq_zero_of_isConeighborly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) (hVc : IsConeighborly V) (hWc : IsConeighborly W) :
    gMat V W = 0 := by
  have hfg := fPoly_sub_eq_gPoly hr hrn hV hW
  have hind : ∀ t : ℕ, (ht : t ≤ n - r) → t + 1 ≤ (n - r + 1) / 2 →
      ∀ j : Fin (r + 1), gMat V W j ⟨t, Nat.lt_succ_of_le ht⟩ = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht hhalf j
      refine inductive_g_recovery_zero ht (gMat V W) (fPoly W - fPoly V) hfg
        (fun k hk i ↦ ih k.1 hk (Nat.lt_succ_iff.mp k.2) (by omega) i) (fun s ↦ ?_) j
      rw [MvPolynomial.coeff_sub, coeff_fPoly, coeff_fPoly,
        fCount_eq_zero_of_isConeighborly hrn hV hVc hhalf,
        fCount_eq_zero_of_isConeighborly hrn hW hWc hhalf, sub_self]
  ext j k
  have hk_le : k.1 ≤ n - r := Nat.lt_succ_iff.mp k.2
  by_cases hk_half : k.1 + 1 ≤ (n - r + 1) / 2
  · exact hind k.1 hk_le hk_half j
  · by_cases hmid : 2 * k.1 = n - r
    · have hkrev : Fin.rev k = k := by ext; simp; omega
      have hskew : gMat V W j k = -gMat V W j k := by
        conv_lhs => rw [← hkrev, gMat_rev_right]
      simp only [Matrix.zero_apply]; omega
    · have hkrev_half : (Fin.rev k).1 + 1 ≤ (n - r + 1) / 2 := by
        simp only [Fin.val_rev]; omega
      have hkrev_le : (Fin.rev k).1 ≤ n - r := Nat.lt_succ_iff.mp (Fin.rev k).2
      have hrev0 := hind (Fin.rev k).1 hkrev_le hkrev_half j
      have hkeq : (⟨(Fin.rev k).1, Nat.lt_succ_of_le hkrev_le⟩ : Fin (n - r + 1)) =
          Fin.rev k := Fin.ext rfl
      rw [hkeq, gMat_rev_right] at hrev0
      simp only [Matrix.zero_apply]; omega

/-- For neighborly configurations `V, W`, `gMat V W = 0` (`prop:f-neighborly-coneighborly`). -/
theorem gMat_eq_zero_of_isNeighborly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) (hVn : IsNeighborly V) (hWn : IsNeighborly W) :
    gMat V W = 0 := by
  by_cases hnr : r = n
  · subst hnr
    ext j k
    have hk_eq : Fin.rev k = k := by ext; simp; omega
    have hskew : gMat V W j k = -gMat V W j k := by
      conv_lhs => rw [← hk_eq, gMat_rev_right]
    simp only [Matrix.zero_apply]; omega
  · have hm1 : 1 ≤ n - r := by omega
    have hmn : n - r ≤ n := Nat.sub_le n r
    have hm : r + (n - r) = n := Nat.add_sub_of_le hrn
    obtain ⟨Vstar, hGV⟩ := exists_isGaleDualConfig hrn hV
    obtain ⟨Wstar, hGW⟩ := exists_isGaleDualConfig hrn hW
    have hVstar := hGV.inGeneralPosition_right hm hV
    have hWstar := hGW.inGeneralPosition_right hm hW
    have hVsc : IsConeighborly Vstar := (hGV.isNeighborly_iff_isConeighborly hr hm hV).mp hVn
    have hWsc : IsConeighborly Wstar := (hGW.isNeighborly_iff_isConeighborly hr hm hW).mp hWn
    have hdual0 : gMat Vstar Wstar = 0 :=
      gMat_eq_zero_of_isConeighborly hm1 hmn hVstar hWstar hVsc hWsc
    ext j k
    rw [gMat_galeDual hr hm hV hW hGV hGW j k, hdual0]
    simp

/-- Both coneighborly and neighborly pairs satisfy `g(V → W) = 0`, `f(V) = f(W)`, and
`f^*(V) = f^*(W)` (`prop:f-neighborly-coneighborly`). -/
theorem prop_f_neighborly_coneighborly {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W)
    (hVW : (IsConeighborly V ∧ IsConeighborly W) ∨ (IsNeighborly V ∧ IsNeighborly W)) :
    gMat V W = 0 ∧ fCount V = fCount W ∧ fStarCount V = fStarCount W := by
  have hg0 : gMat V W = 0 := by
    rcases hVW with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact gMat_eq_zero_of_isConeighborly hr hrn hV hW h1 h2
    · exact gMat_eq_zero_of_isNeighborly hr hrn hV hW h1 h2
  have hfpoly : fPoly W = fPoly V := by
    have h := fPoly_sub_eq_gPoly hr hrn hV hW
    rw [hg0] at h
    simp only [Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at h
    exact sub_eq_zero.mp h
  have hf : fCount V = fCount W := by
    ext s t
    have hc := congrArg (fun P : MvPolynomial (Fin 2) ℤ ↦
      P.coeff (Finsupp.single (0 : Fin 2) s + Finsupp.single (1 : Fin 2) t)) hfpoly
    rw [coeff_fPoly, coeff_fPoly] at hc
    exact Int.ofNat.inj hc.symm
  have hfstarpoly : fStarPoly W = fStarPoly V := by
    have h := fStarPoly_sub_eq_gPoly hr hrn hV hW
    rw [gMat_swap hr hrn hV hW, hg0, neg_zero] at h
    simp only [Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at h
    exact sub_eq_zero.mp h
  have hfstar : fStarCount V = fStarCount W := by
    ext s t
    by_cases hsn : s ≤ n
    · have hc := congrArg (fun P : MvPolynomial (Fin 2) ℤ ↦
        P.coeff (Finsupp.single (0 : Fin 2) (n - s) + Finsupp.single (1 : Fin 2) t)) hfstarpoly
      rw [coeff_fStarPoly W hsn t, coeff_fStarPoly V hsn t] at hc
      exact Int.ofNat.inj hc.symm
    · rw [fStarCount_eq_zero_of_not_bounds hrn hV (fun hb ↦ hsn hb.2.1),
        fStarCount_eq_zero_of_not_bounds hrn hW (fun hb ↦ hsn hb.2.1)]
  exact ⟨hg0, hf, hfstar⟩

end NeighborlyConeighborlyVanishing

end Papers.arxiv_2504_07752
