module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Offutt, "Automatic Bounds on
   Constant Term Sequences Modulo Primes", arXiv:2504.19031 (v1),
   https://arxiv.org/abs/2504.19031v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2504_19031.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Digits

/-!
# Rowland–Zeilberger Automata, Worst-Case Bounds, and Automaticity Bounds

Formalization of the Rowland–Zeilberger finite-state automaton modulo primes, `p`-automaticity of
multivariate and univariate Laurent constant term sequences over `𝔽_p`, the general worst-case
first-zero bound `p^{p^{(2 \deg(P) - 1)^r}}`, and the minimal-automaton automaticity bound
`n_0 < p^{\kappa(P, p)}` together with a genuine counterexample to the claimed lower bound
`p^{\kappa(P, p) - 1} ≤ n_0` and sharpness of the upper bound on minimal `κ`-state automata,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_19031.mvCartier`, `pow_prime_eq_mapDomainRingHom`,
  `mvCartier_pow_prime_mul`, `mvConstantTerm_pow_mul_add`: multivariate `p`-th root Cartier
  extraction on `AddMonoidAlgebra R (Fin r → ℤ)`, the characteristic-`p` Frobenius identity on
  Laurent polynomials over `ZMod p`, and the constant term recurrence
  `\mathrm{ct}[P^{p q + k} Q] = \mathrm{ct}[P^q \Lambda_p(P^k Q)]`.
- `Papers.arxiv_2504_19031.rzBoxFinset`, `RZState`, `RZPoly`, `rzPolyEquivRZState`,
  `rzPolyDFAO`, `rzDFAO`, `output_eval_rzDFAO`: symmetric exponent box `[-m, m]^r` of cardinality
  `(2 m + 1)^r`, finite state space of size `p^{(2 m + 1)^r}`, the Rowland–Zeilberger
  deterministic finite automaton with output for `P` (`1 ≤ mvLaurentDeg P`), and evaluation
  correctness on all base-`p` digit words (including words with trailing zeros).
- `Papers.arxiv_2504_19031.isAutomatic_mvConstantTermSeq_zmod`,
  `isAutomatic_constantTermSeq_zmod`, `isAutomatic_modConstantTermSeq`: `p`-automaticity of
  multivariate and univariate constant term sequences modulo primes.
- `Papers.arxiv_2504_19031.natFind_lt_pow_card_of_dfao_computes`,
  `exists_lt_pow_card_of_dfao_computes`, `exists_lt_pow_card_sub_one_of_all_words`: general
  shortest-witness bounds for `k`-automatic sequences computed by finite-state `DFAO`s on canonical
  unpadded base-`k` digits and on arbitrary zero-padded digit words.
- `Papers.arxiv_2504_19031.rowlandZeilbergerBound`, `exists_zero_lt_rowlandZeilbergerBound`,
  `exists_firstZero_bound_mvLaurent`, `exists_zero_lt_rowlandZeilbergerBound_univariate`:
  unconditional Rowland–Zeilberger / Kohen upper bound `p^{p^{(2 \deg(P) - 1)^r}}` on the first
  index `n_0` with `p ∣ \mathrm{ct}[P^{n_0}]` for arbitrary multivariate and univariate integer
  Laurent polynomials.
- `Papers.arxiv_2504_19031.laurentAutomaticity`, `exists_dfao_laurentAutomaticity`,
  `laurentAutomaticity_le_card`, `laurentAutomaticity_le_rowlandZeilberger`,
  `firstZero_lt_pow_laurentAutomaticity`, `exists_firstZero_lt_pow_laurentAutomaticity`,
  `exists_firstZero_modConstantTermSeq_lt_pow_laurentAutomaticity`: minimal `DFAO` state count
  `κ(P, p)` for `A_p(n) = \mathrm{ct}[P(t)^n]` over `𝔽_p`, comparison with the Rowland–Zeilberger
  state bound `p^{2 \deg(P) - 1}`, and the sharp upper bound `n_0 < p^{\kappa(P, p)}` on the first
  zero.
- `Papers.arxiv_2504_19031.lowerBoundCounterexamplePoly`,
  `laurentAutomaticity_lowerBoundCounterexamplePoly`,
  `not_pow_laurentAutomaticity_sub_one_le_firstZero`,
  `two_lt_three_pow_card_sub_one_of_computes_counterexample`,
  `sharpUpperBoundDFAO`, `exists_minimal_dfao_firstZero_ge_pow_sub_one`,
  `exists_minimal_dfao_zmod_firstZero_ge_pow_sub_one`: explicit degree-1 counterexample
  `P(t) = t + 2 + t⁻¹ ∈ 𝔽_3[t, t⁻¹]` (`n_0 = 2`, `κ(P, 3) = 3`, `3^{3 - 1} = 9 > 2`) refuting the
  lower bound of Section 5 independently of digit-encoding conventions, contrasted with minimal
  `κ`-state `DFAO`s attaining `k^{κ - 1} ≤ n_0 < k^κ`.

## Source correspondence

- `main.tex`, Section 2.2 (Automata and Base-`p` Representation of
  Constant Term Sequences, lines 145–205): `mvCartier`, `mvConstantTerm_pow_mul_add`, `rzDFAO`,
  `output_eval_rzDFAO`, `isAutomatic_mvConstantTermSeq_zmod`, `isAutomatic_constantTermSeq_zmod`,
  `isAutomatic_modConstantTermSeq`.
- `main.tex`, Section 2.3, Proposition 2.2 (`\label{check_bound}`,
  lines 210–220): `rzBoxFinset`, `card_rzBoxFinset`, `RZState`, `card_rzState`,
  `rowlandZeilbergerBound`, `exists_zero_lt_rowlandZeilbergerBound`,
  `exists_firstZero_bound_mvLaurent`, `exists_zero_lt_rowlandZeilbergerBound_univariate`.
- `main.tex`, Section 5, Proposition 5.1,
  Figure 4, and Remark (lines 362–430): `laurentAutomaticity`,
  `exists_dfao_laurentAutomaticity`, `laurentAutomaticity_le_card`,
  `laurentAutomaticity_le_rowlandZeilberger`, `firstZero_lt_pow_laurentAutomaticity`,
  `exists_firstZero_lt_pow_laurentAutomaticity`,
  `exists_firstZero_modConstantTermSeq_lt_pow_laurentAutomaticity`, `sharpUpperBoundDFAO`,
  `exists_minimal_dfao_firstZero_ge_pow_sub_one`,
  `exists_minimal_dfao_zmod_firstZero_ge_pow_sub_one`.

## Formalization Notes

- In `main.tex` (`arXiv:2504.19031v1`), Section 5, Proposition 5.1
  (`\label{auto_bound}`, lines 364–395), Figure 4 (`\label{fig:kappa_bounds}`, lines 398–419), and
  Section 6 (lines 436–439), the upper bound `n_0 < p^{\kappa(P, p)}` on the first zero `n_0` of
  `A_p(n) = \mathrm{ct}[P(t)^n]` holds unconditionally (`firstZero_lt_pow_laurentAutomaticity`,
  `exists_firstZero_lt_pow_laurentAutomaticity`), whereas the accompanying lower bound
  `p^{\kappa(P, p) - 1} ≤ n_0` does not hold in general: Case 1 of the source proof notes that an
  input of fewer than `κ(P, p)` base-`p` digits is not guaranteed to reach a zero-outputting state,
  which does not preclude a zero-outputting state from lying at shorter depth from the start state.
  Concretely, for `p = 3` and `P(t) = t + 2 + t⁻¹ ∈ 𝔽_3[t, t⁻¹]` (`lowerBoundCounterexamplePoly`,
  symmetric Laurent degree `1`), one has `A_3(0) = 1`, `A_3(1) = 2`, and `A_3(2) = 0`, so the first
  zero occurs at `n_0 = 2`, while `{0, 1, 2} ⊆ \mathrm{range}(A_3)` forces `κ(P, 3) = 3` and hence
  `3^{\kappa(P, 3) - 1} = 9 > 2` (`laurentAutomaticity_lowerBoundCounterexamplePoly`,
  `not_pow_laurentAutomaticity_sub_one_le_firstZero`, and representation-independently
  `two_lt_three_pow_card_sub_one_of_computes_counterexample`).
-/

@[expose] public section

open scoped LaurentPolynomial
open Finset

namespace Papers.arxiv_2504_19031

/-! ### Multivariate Cartier Operator and Frobenius–Cartier Recurrence -/

private theorem zsmul_natCast_injective (p : ℕ) [NeZero p] (r : ℕ) :
    Function.Injective (fun e : Fin r → ℤ ↦ (p : ℤ) • e) := by
  intro e₁ e₂ h
  ext i
  have hi : (p : ℤ) * e₁ i = (p : ℤ) * e₂ i := congrFun h i
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  exact mul_left_cancel₀ hp0 hi

/-- Multivariate `p`-th root Cartier operator `\Lambda_p` on `AddMonoidAlgebra R (Fin r → ℤ)`,
extracting coefficients at `p`-divisible exponent vectors:
`(\Lambda_p F).coeff e = F.coeff ((p : ℤ) • e)`. -/
noncomputable def mvCartier (p : ℕ) [NeZero p] {R : Type*} [Semiring R] {r : ℕ}
    (F : AddMonoidAlgebra R (Fin r → ℤ)) : AddMonoidAlgebra R (Fin r → ℤ) :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (fun e : Fin r → ℤ ↦ (p : ℤ) • e) F.coeff
      (by exact (zsmul_natCast_injective p r).injOn))

/-- Definitional characterization of `mvCartier`. -/
theorem mvCartier_def (p : ℕ) [NeZero p] {R : Type*} [Semiring R] {r : ℕ}
    (F : AddMonoidAlgebra R (Fin r → ℤ)) :
    mvCartier p F = AddMonoidAlgebra.ofCoeff
      (Finsupp.comapDomain (fun e : Fin r → ℤ ↦ (p : ℤ) • e) F.coeff
        (by exact (zsmul_natCast_injective p r).injOn)) := rfl

section CartierSemiring

variable {p : ℕ} [NeZero p] {R : Type*} [Semiring R] {r : ℕ}

@[simp, grind =] theorem coeff_mvCartier (F : AddMonoidAlgebra R (Fin r → ℤ)) (e : Fin r → ℤ) :
    (mvCartier p F).coeff e = F.coeff ((p : ℤ) • e) := by
  rw [mvCartier_def, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.comapDomain_apply]

@[simp, grind =] theorem mvConstantTerm_mvCartier (F : AddMonoidAlgebra R (Fin r → ℤ)) :
    mvConstantTerm (mvCartier p F) = mvConstantTerm F := by
  rw [mvConstantTerm_def, mvConstantTerm_def, coeff_mvCartier, smul_zero]

@[simp, grind =] theorem mvCartier_zero :
    mvCartier p (0 : AddMonoidAlgebra R (Fin r → ℤ)) = 0 := by
  ext e
  simp

@[simp, grind =] theorem mvCartier_add (F G : AddMonoidAlgebra R (Fin r → ℤ)) :
    mvCartier p (F + G) = mvCartier p F + mvCartier p G := by
  ext e
  simp

private theorem coeff_single_mul_sub (d e : Fin r → ℤ) (c : R)
    (Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    (AddMonoidAlgebra.single d c * Q).coeff e = c * Q.coeff (e - d) := by
  induction Q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add Q₁ Q₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
  | single f b =>
    rw [AddMonoidAlgebra.single_mul_single]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, mul_ite, mul_zero]
    by_cases h : d + f = e
    · have hf : f = e - d := eq_sub_iff_add_eq'.mpr h
      simp [hf]
    · have hf : f ≠ e - d := fun h' ↦ h (eq_sub_iff_add_eq'.mp h')
      simp [h, hf]

/-- Semi-linearity of `mvCartier p` with respect to `p`-fold exponent scaling over any semiring:
`\Lambda_p(P(x^p) Q(x)) = P(x) \Lambda_p(Q(x))`. -/
theorem mvCartier_mapDomain_nsmul_mul (P Q : AddMonoidAlgebra R (Fin r → ℤ)) :
    mvCartier p (AddMonoidAlgebra.mapDomain (nsmulAddMonoidHom p) P * Q) =
      P * mvCartier p Q := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P₁ P₂ ih₁ ih₂ => simp [AddMonoidAlgebra.mapDomain_add, add_mul, ih₁, ih₂]
  | single d c =>
    ext e
    rw [AddMonoidAlgebra.mapDomain_single, nsmulAddMonoidHom_apply, ← natCast_zsmul,
      coeff_mvCartier, coeff_single_mul_sub, coeff_single_mul_sub, coeff_mvCartier, smul_sub]

end CartierSemiring

section FrobeniusCartier

variable {p r : ℕ} [Fact p.Prime]

private theorem charP_mvLaurentZMod : CharP (AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) p := by
  refine charP_of_injective_ringHom (f := AddMonoidAlgebra.singleZeroRingHom) ?_ p
  intro a b hab
  have h0 := congrArg (fun F ↦ F.coeff (0 : Fin r → ℤ)) hab
  simpa using h0

private theorem single_pow_eq (e : Fin r → ℤ) (c : ZMod p) (n : ℕ) :
    (AddMonoidAlgebra.single e c : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) ^ n =
      AddMonoidAlgebra.single (n • e) (c ^ n) := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, succ_nsmul, pow_succ]

/-- Frobenius identity on multivariate Laurent polynomials over `ZMod p`: raising `P` to the
prime power `p` scales every exponent vector by `p`, i.e., `P(x)^p = P(x^p)`. -/
theorem pow_prime_eq_mapDomainRingHom (P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) :
    P ^ p = AddMonoidAlgebra.mapDomainRingHom (ZMod p) (nsmulAddMonoidHom p) P := by
  have hp : p.Prime := Fact.out
  have hchar : CharP (AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) p := charP_mvLaurentZMod
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_pow hp.ne_zero]
  | add P₁ P₂ ih₁ ih₂ => rw [add_pow_char, map_add, ih₁, ih₂]
  | single e c =>
    rw [single_pow_eq, ZMod.pow_card]
    simp [AddMonoidAlgebra.mapDomainRingHom]

/-- Cartier–Frobenius projection formula `\Lambda_p(P^p Q) = P \Lambda_p(Q)` over `ZMod p`. -/
theorem mvCartier_pow_prime_mul (P Q : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) :
    mvCartier p (P ^ p * Q) = P * mvCartier p Q := by
  rw [pow_prime_eq_mapDomainRingHom]
  exact mvCartier_mapDomain_nsmul_mul P Q

private theorem mvConstantTerm_pow_prime_mul_aux (P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ))
    (q : ℕ) (H : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) :
    mvConstantTerm (P ^ (p * q) * H) = mvConstantTerm (P ^ q * mvCartier p H) := by
  induction q generalizing H with
  | zero => simp
  | succ q ih =>
    have hpow : P ^ (p * (q + 1)) * H = P ^ (p * q) * (P ^ p * H) := by
      rw [Nat.mul_succ, pow_add, mul_assoc]
    rw [hpow, ih (P ^ p * H), mvCartier_pow_prime_mul, ← mul_assoc, ← pow_succ]

/-- Frobenius–Cartier recurrence for multivariate constant term sequences over `ZMod p`:
`\mathrm{ct}[P^{p q + k} Q] = \mathrm{ct}[P^q \Lambda_p(P^k Q)]`. -/
theorem mvConstantTerm_pow_mul_add (P Q : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) (q k : ℕ) :
    mvConstantTermSeq P Q (p * q + k) = mvConstantTermSeq P (mvCartier p (P ^ k * Q)) q := by
  rw [mvConstantTermSeq_def, mvConstantTermSeq_def, pow_add, mul_assoc,
    mvConstantTerm_pow_prime_mul_aux]

end FrobeniusCartier

/-! ### Symmetric Exponent Box and the Rowland–Zeilberger Automaton -/

/-- Symmetric `r`-dimensional exponent box `[-m, m]^r ⊆ (Fin r → ℤ)`. -/
def rzBoxFinset (m r : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)

/-- Definitional characterization of `rzBoxFinset`. -/
theorem rzBoxFinset_def (m r : ℕ) :
    rzBoxFinset m r = Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-(m : ℤ)) (m : ℤ) := rfl

@[simp, grind =] theorem mem_rzBoxFinset_iff {m r : ℕ} {e : Fin r → ℤ} :
    e ∈ rzBoxFinset m r ↔ ∀ i : Fin r, (e i).natAbs ≤ m := by
  rw [rzBoxFinset_def, Fintype.mem_piFinset]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc]
  omega

/-- The zero exponent vector lies in every symmetric box `rzBoxFinset m r`. -/
theorem zero_mem_rzBoxFinset (m r : ℕ) : (0 : Fin r → ℤ) ∈ rzBoxFinset m r := by
  rw [mem_rzBoxFinset_iff]
  intro i
  simp

/-- Exact cardinality `|[-m, m]^r| = (2 m + 1)^r` of `rzBoxFinset m r`. -/
theorem card_rzBoxFinset (m r : ℕ) : (rzBoxFinset m r).card = (2 * m + 1) ^ r := by
  rw [rzBoxFinset_def, Fintype.card_piFinset]
  have hIcc : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hIcc]

/-- The support of `1` lies in `rzBoxFinset m r`. -/
theorem support_one_subset_rzBoxFinset {R : Type*} [Semiring R] (m r : ℕ) :
    (1 : AddMonoidAlgebra R (Fin r → ℤ)).coeff.support ⊆ rzBoxFinset m r := by
  intro e he
  rw [AddMonoidAlgebra.one_def] at he
  have he0 : e = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  rw [he0]
  exact zero_mem_rzBoxFinset m r

/-- Support invariance of the Rowland–Zeilberger box: if `1 ≤ mvLaurentDeg P`, `Q` is supported in
`rzBoxFinset (mvLaurentDeg P - 1) r`, and `k < p`, then `mvCartier p (P ^ k * Q)` is again
supported in `rzBoxFinset (mvLaurentDeg P - 1) r`. -/
theorem support_mvCartier_pow_mul_subset {p r : ℕ} [NeZero p] {R : Type*} [Semiring R]
    {P Q : AddMonoidAlgebra R (Fin r → ℤ)} (hd : 1 ≤ mvLaurentDeg P)
    (hQ : Q.coeff.support ⊆ rzBoxFinset (mvLaurentDeg P - 1) r) {k : ℕ} (hk : k < p) :
    (mvCartier p (P ^ k * Q)).coeff.support ⊆ rzBoxFinset (mvLaurentDeg P - 1) r := by
  intro e he
  rw [mem_rzBoxFinset_iff]
  intro i
  rw [Finsupp.mem_support_iff, coeff_mvCartier] at he
  have hdegQ : mvLaurentDeg Q ≤ mvLaurentDeg P - 1 :=
    mvLaurentDeg_le_iff.mpr fun x hx j ↦ (mem_rzBoxFinset_iff.mp (hQ hx)) j
  have hdegProd : mvLaurentDeg (P ^ k * Q) ≤ k * mvLaurentDeg P + (mvLaurentDeg P - 1) :=
    (mvLaurentDeg_mul_le (P ^ k) Q).trans
      (Nat.add_le_add (mvLaurentDeg_pow_le P k) hdegQ)
  have hpe : (((p : ℤ) • e) i).natAbs ≤ k * mvLaurentDeg P + (mvLaurentDeg P - 1) :=
    (le_mvLaurentDeg_of_coeff_ne_zero he i).trans hdegProd
  have hmul : p * (e i).natAbs ≤ k * mvLaurentDeg P + (mvLaurentDeg P - 1) := by
    simpa [Pi.smul_apply, Int.natAbs_mul] using hpe
  have hbound : k * mvLaurentDeg P + (mvLaurentDeg P - 1) < p * mvLaurentDeg P := by
    have hk1 : (k + 1) * mvLaurentDeg P ≤ p * mvLaurentDeg P :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
    calc
      k * mvLaurentDeg P + (mvLaurentDeg P - 1) < k * mvLaurentDeg P + mvLaurentDeg P := by omega
      _ = (k + 1) * mvLaurentDeg P := by ring
      _ ≤ p * mvLaurentDeg P := hk1
  have hlt : (e i).natAbs < mvLaurentDeg P :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul hbound)
  omega

/-- Finite state space `[-m, m]^r → ZMod p` of the Rowland–Zeilberger automaton, encoding
coefficient tables on `rzBoxFinset m r`. -/
abbrev RZState (p m r : ℕ) : Type := rzBoxFinset m r → ZMod p

/-- The Rowland–Zeilberger state space `RZState p m r` has exact cardinality
`p^{(2 m + 1)^r}`. -/
theorem card_rzState (p m r : ℕ) [NeZero p] :
    Fintype.card (RZState p m r) = p ^ ((2 * m + 1) ^ r) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, card_rzBoxFinset]

/-- Subtype of `r`-variate Laurent polynomials over `ZMod p` supported inside `rzBoxFinset m r`. -/
abbrev RZPoly (p m r : ℕ) : Type :=
  {Q : AddMonoidAlgebra (ZMod p) (Fin r → ℤ) // Q.coeff.support ⊆ rzBoxFinset m r}

/-- Reconstructs a Laurent polynomial over `ZMod p` from its coefficient table on
`rzBoxFinset m r`. -/
noncomputable def rzStateToPoly {p m r : ℕ} (s : RZState p m r) :
    AddMonoidAlgebra (ZMod p) (Fin r → ℤ) :=
  ∑ e : rzBoxFinset m r, AddMonoidAlgebra.single e.1 (s e)

private theorem coeff_rzStateToPoly {p m r : ℕ} (s : RZState p m r) (x : Fin r → ℤ) :
    (rzStateToPoly s).coeff x =
      if hx : x ∈ rzBoxFinset m r then s ⟨x, hx⟩ else 0 := by
  classical
  rw [rzStateToPoly, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hx
  · rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp
    · intro e _ hne
      have hex : e.1 ≠ x := fun h ↦ hne (Subtype.ext h)
      simp [hex]
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hex : e.1 ≠ x := fun h ↦ hx (h ▸ e.2)
    simp [hex]

private theorem support_rzStateToPoly_subset {p m r : ℕ} (s : RZState p m r) :
    (rzStateToPoly s).coeff.support ⊆ rzBoxFinset m r := by
  intro x hx
  rw [Finsupp.mem_support_iff, coeff_rzStateToPoly] at hx
  by_contra hnot
  simp [hnot] at hx

/-- Equivalence identifying Laurent polynomials supported in `rzBoxFinset m r` with finite
coefficient tables `RZState p m r`. -/
noncomputable def rzPolyEquivRZState (p m r : ℕ) :
    RZPoly p m r ≃ RZState p m r where
  toFun Q e := Q.1.coeff e.1
  invFun s := ⟨rzStateToPoly s, by exact support_rzStateToPoly_subset s⟩
  left_inv Q := by
    apply Subtype.ext
    ext x
    rw [coeff_rzStateToPoly]
    split_ifs with hx
    · rfl
    · symm
      by_contra hne
      exact hx (Q.2 (Finsupp.mem_support_iff.mpr hne))
  right_inv s := by
    ext e
    simp [coeff_rzStateToPoly, e.2]

/-- Polynomial-state Rowland–Zeilberger automaton on `RZPoly p (mvLaurentDeg P - 1) r`, stepping
`Q` on digit `d : Fin p` to `\Lambda_p(P^d Q)`. -/
noncomputable def rzPolyDFAO {p r : ℕ} [Fact p.Prime]
    (P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) (hd : 1 ≤ mvLaurentDeg P) :
    TauCeti.DFAO (Fin p) (RZPoly p (mvLaurentDeg P - 1) r) (ZMod p) where
  step Q d := ⟨mvCartier p (P ^ d.val * Q.1),
    by exact support_mvCartier_pow_mul_subset hd Q.2 d.isLt⟩
  start := ⟨1, by exact support_one_subset_rzBoxFinset _ _⟩
  output Q := mvConstantTerm Q.1

private theorem mvConstantTermSeq_evalFrom_rzPolyDFAO {p r : ℕ} [Fact p.Prime]
    (P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) (hd : 1 ≤ mvLaurentDeg P)
    (Q : RZPoly p (mvLaurentDeg P - 1) r) (w : List (Fin p)) (q : ℕ) :
    mvConstantTermSeq P ((rzPolyDFAO P hd).evalFrom Q w).1 q =
      mvConstantTermSeq P Q.1 (p ^ w.length * q + Nat.ofDigits p (w.map Fin.val)) := by
  induction w generalizing Q q with
  | nil => simp
  | cons d u ih =>
    rw [TauCeti.DFAO.evalFrom_cons, ih]
    change mvConstantTermSeq P (mvCartier p (P ^ d.val * Q.1))
        (p ^ u.length * q + Nat.ofDigits p (u.map Fin.val)) =
      mvConstantTermSeq P Q.1
        (p ^ (d :: u).length * q + Nat.ofDigits p ((d :: u).map Fin.val))
    rw [← mvConstantTerm_pow_mul_add]
    congr 1
    simp only [List.length_cons, List.map_cons, Nat.ofDigits_cons, pow_succ]
    ring

/-- Rowland–Zeilberger deterministic finite automaton with output over `Fin p` with state space
`RZState p (mvLaurentDeg P - 1) r` and output in `ZMod p`, computing `mvConstantTermSeq P 1` on
least-significant-first base-`p` digit words when `1 ≤ mvLaurentDeg P`. -/
noncomputable def rzDFAO {p r : ℕ} [Fact p.Prime]
    (P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) (hd : 1 ≤ mvLaurentDeg P) :
    TauCeti.DFAO (Fin p) (RZState p (mvLaurentDeg P - 1) r) (ZMod p) :=
  TauCeti.DFAO.reindex (rzPolyEquivRZState p (mvLaurentDeg P - 1) r) (rzPolyDFAO P hd)

/-- Definitional characterization of `rzDFAO`. -/
theorem rzDFAO_def {p r : ℕ} [Fact p.Prime]
    (P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) (hd : 1 ≤ mvLaurentDeg P) :
    rzDFAO P hd =
      TauCeti.DFAO.reindex (rzPolyEquivRZState p (mvLaurentDeg P - 1) r) (rzPolyDFAO P hd) := rfl

/-- All-word evaluation correctness of `rzDFAO`: on every base-`p` word `w : List (Fin p)`
(including words with trailing zeros), `rzDFAO P hd` outputs `\mathrm{ct}[P^n]` where
`n = Nat.ofDigits p (w.map Fin.val)`. -/
theorem output_eval_rzDFAO {p r : ℕ} [Fact p.Prime]
    (P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) (hd : 1 ≤ mvLaurentDeg P) (w : List (Fin p)) :
    (rzDFAO P hd).output ((rzDFAO P hd).eval w) =
      mvConstantTermSeq P 1 (Nat.ofDigits p (w.map Fin.val)) := by
  rw [rzDFAO_def, TauCeti.DFAO.output_eval_reindex, TauCeti.DFAO.eval_eq_evalFrom]
  have h := mvConstantTermSeq_evalFrom_rzPolyDFAO P hd (rzPolyDFAO P hd).start w 0
  simpa [rzPolyDFAO] using h

/-! ### `p`-Automaticity of Constant Term Sequences Modulo Primes -/

private theorem eq_single_zero_of_mvLaurentDeg_eq_zero {R : Type*} [Semiring R] {r : ℕ}
    {P : AddMonoidAlgebra R (Fin r → ℤ)} (hdeg : mvLaurentDeg P = 0) :
    P = AddMonoidAlgebra.single 0 (P.coeff 0) := by
  ext e
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases he : e = 0
  · subst he; simp
  · simp only [Ne.symm he, ↓reduceIte]
    by_contra hne
    apply he
    ext i
    have hi := le_mvLaurentDeg_of_coeff_ne_zero hne i
    rw [hdeg, Nat.le_zero, Int.natAbs_eq_zero] at hi
    exact hi

private theorem mvConstantTermSeq_of_mvLaurentDeg_eq_zero {R : Type*} [Semiring R] {r : ℕ}
    {P : AddMonoidAlgebra R (Fin r → ℤ)} (hdeg : mvLaurentDeg P = 0) (n : ℕ) :
    mvConstantTermSeq P 1 n = P.coeff 0 ^ n := by
  have hP := eq_single_zero_of_mvLaurentDeg_eq_zero hdeg
  have hpow : ∀ k : ℕ, P ^ k = AddMonoidAlgebra.single 0 (P.coeff 0 ^ k) := by
    intro k
    induction k with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ k ih =>
      conv_lhs => rw [pow_succ, ih]; rhs; rw [hP]
      rw [AddMonoidAlgebra.single_mul_single, add_zero, pow_succ]
  simp [mvConstantTermSeq_one, hpow]

/-- Every multivariate Laurent constant term sequence `n ↦ \mathrm{ct}[P^n]` over `ZMod p` is
`p`-automatic. -/
theorem isAutomatic_mvConstantTermSeq_zmod {p r : ℕ} [Fact p.Prime]
    (P : AddMonoidAlgebra (ZMod p) (Fin r → ℤ)) :
    TauCeti.IsAutomatic p (mvConstantTermSeq P 1) := by
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos (mvLaurentDeg P) with hdeg | hd
  · have hseq : mvConstantTermSeq P 1 = fun n : ℕ ↦ P.coeff 0 ^ n :=
      funext (mvConstantTermSeq_of_mvLaurentDeg_eq_zero hdeg)
    rw [hseq]
    refine TauCeti.isAutomatic_of_eventually_periodic (N := 1) (p := p - 1)
      (by have := hp.two_le; omega) fun n hn ↦ ?_
    have hn' : n + (p - 1) = (n - 1) + p := by have := hp.two_le; omega
    have hn1 : (n - 1) + 1 = n := by omega
    rw [hn', pow_add, ZMod.pow_card, ← pow_succ, hn1]
  · have hcomp : mvConstantTermSeq P 1 = fun n : ℕ ↦
        (rzDFAO P hd).output ((rzDFAO P hd).eval ((Nat.digits p n).map (Fin.ofNat p))) := by
      ext n
      rw [output_eval_rzDFAO, Nat.map_val_map_ofNat_digits hp.two_le, Nat.ofDigits_digits]
    rw [hcomp]
    exact (rzDFAO P hd).isAutomatic

/-- Every univariate Laurent constant term sequence `n ↦ \mathrm{ct}[P(t)^n]` over `ZMod p` is
`p`-automatic. -/
theorem isAutomatic_constantTermSeq_zmod {p : ℕ} [Fact p.Prime] (P : (ZMod p)[T;T⁻¹]) :
    TauCeti.IsAutomatic p (constantTermSeq P 1) := by
  have h : constantTermSeq P 1 = mvConstantTermSeq (univariateMvLaurentEquiv (ZMod p) P) 1 :=
    funext fun n ↦ (mvConstantTermSeq_univariateMvLaurentEquiv_one P n).symm
  rw [h]
  exact isAutomatic_mvConstantTermSeq_zmod (univariateMvLaurentEquiv (ZMod p) P)

/-- For every univariate integer Laurent polynomial `P : ℤ[T;T⁻¹]` and prime `p`, the modular
constant term sequence `A_p(n) = \mathrm{ct}(P^n) \bmod p` is `p`-automatic. -/
theorem isAutomatic_modConstantTermSeq (P : ℤ[T;T⁻¹]) {p : ℕ} [Fact p.Prime] :
    TauCeti.IsAutomatic p (modConstantTermSeq P p) := by
  have h : modConstantTermSeq P p =
      constantTermSeq (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) P) 1 :=
    funext (modConstantTermSeq_eq_constantTermSeq_map P p)
  rw [h]
  exact isAutomatic_constantTermSeq_zmod _

/-! ### General `DFAO` Shortest-Witness Bounds and the Rowland–Zeilberger First-Zero Bound -/

private theorem exists_shorter_eval_eq {α σ Δ : Type*} [Fintype σ]
    (M : TauCeti.DFAO α σ Δ) {u : List α} (hu : Fintype.card σ ≤ u.length) :
    ∃ u' : List α, u'.length < u.length ∧ M.eval u' = M.eval u := by
  let f : Fin (u.length + 1) → σ := fun i ↦ M.eval (u.take i.val)
  have hlt : Fintype.card σ < Fintype.card (Fin (u.length + 1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have step : ∀ a b : Fin (u.length + 1), a.val < b.val → f a = f b →
      ∃ u' : List α, u'.length < u.length ∧ M.eval u' = M.eval u := by
    intro a b hab heqab
    have hev : M.eval (u.take a.val) = M.eval (u.take b.val) := heqab
    refine ⟨u.take a.val ++ u.drop b.val, ?_, ?_⟩
    · have hb_le : b.val ≤ u.length := Nat.le_of_lt_succ b.isLt
      rw [List.length_append, List.length_take, List.length_drop]
      omega
    · have hsplit : u.take b.val ++ u.drop b.val = u := List.take_append_drop b.val u
      rw [TauCeti.DFAO.eval_append, hev, ← TauCeti.DFAO.eval_append, hsplit]
  rcases lt_trichotomy i.val j.val with hij_lt | hij_eq | hji_lt
  · exact step i j hij_lt heq
  · exact False.elim (hij (Fin.ext hij_eq))
  · exact step j i hji_lt heq.symm

private theorem exists_length_lt_card_eval_eq {α σ Δ : Type*} [Fintype σ] [Nonempty σ]
    (M : TauCeti.DFAO α σ Δ) (w : List α) :
    ∃ w' : List α, w'.length ≤ Fintype.card σ - 1 ∧ M.eval w' = M.eval w := by
  have hcard : 0 < Fintype.card σ := Fintype.card_pos
  suffices ∀ n : ℕ, ∀ u : List α, u.length = n →
      ∃ w' : List α, w'.length < Fintype.card σ ∧ M.eval w' = M.eval u by
    obtain ⟨w', hw', hev⟩ := this w.length w rfl
    exact ⟨w', by omega, hev⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u rfl
    by_cases hu : u.length < Fintype.card σ
    · exact ⟨u, hu, rfl⟩
    · obtain ⟨u', hu'_lt, hu'_ev⟩ := exists_shorter_eval_eq M (not_lt.mp hu)
      obtain ⟨w', hw'_lt, hw'_ev⟩ := ih u'.length hu'_lt u' rfl
      exact ⟨w', hw'_lt, hw'_ev.trans hu'_ev⟩

private theorem map_ofNat_map_val {k : ℕ} [NeZero k] (w : List (Fin k)) :
    (w.map Fin.val).map (Fin.ofNat k) = w := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id w]
  refine List.map_congr_left fun d _ ↦ ?_
  ext
  exact Nat.mod_eq_of_lt d.isLt

private theorem getLast_val_map_ofNat_digits_ne_zero {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : n ≠ 0) (hw : (Nat.digits k n).map (Fin.ofNat k) ≠ []) :
    (((Nat.digits k n).map (Fin.ofNat k)).getLast hw).val ≠ 0 := by
  have hdigits_ne : Nat.digits k n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hmap : ((Nat.digits k n).map (Fin.ofNat k)).map Fin.val = Nat.digits k n :=
    Nat.map_val_map_ofNat_digits hk n
  have hmap_ne : ((Nat.digits k n).map (Fin.ofNat k)).map Fin.val ≠ [] := by
    rw [hmap]
    exact hdigits_ne
  have hlast : (((Nat.digits k n).map (Fin.ofNat k)).map Fin.val).getLast hmap_ne =
      (((Nat.digits k n).map (Fin.ofNat k)).getLast hw).val :=
    List.getLast_map (f := Fin.val) hmap_ne
  have hlast' : (Nat.digits k n).getLast hdigits_ne ≠ 0 := Nat.getLast_digit_ne_zero k hn
  intro hd0
  apply hlast'
  rw [← hlast] at hd0
  simpa [hmap] using hd0

/-- Canonical unpadded base-`k` `DFAO` shortest-witness bound: if `M : DFAO (Fin k) σ Δ`
(`2 ≤ k`, `[Fintype σ]`) computes `a : ℕ → Δ` on least-significant-first canonical digits
`Nat.digits k n` and `a` attains `z`, then the least index `Nat.find hz` satisfies
`Nat.find hz < k ^ Fintype.card σ`. -/
theorem natFind_lt_pow_card_of_dfao_computes {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {σ Δ : Type*} [Fintype σ] (M : TauCeti.DFAO (Fin k) σ Δ) {a : ℕ → Δ}
    (hM : ∀ n, a n = M.output (M.eval ((Nat.digits k n).map (Fin.ofNat k))))
    {z : Δ} [DecidablePred fun n ↦ a n = z] (hz : ∃ n, a n = z) :
    Nat.find hz < k ^ Fintype.card σ := by
  let n₀ := Nat.find hz
  have hn₀_spec : a n₀ = z := Nat.find_spec hz
  rw [← Nat.digits_length_le_iff (by omega : 1 < k)]
  by_contra hgt
  have hlen : Fintype.card σ < (Nat.digits k n₀).length := not_le.mp hgt
  have hdigits_ne : Nat.digits k n₀ ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    omega
  have hn₀_ne : n₀ ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp hdigits_ne
  let w : List (Fin k) := (Nat.digits k n₀).map (Fin.ofNat k)
  have hw_ne : w ≠ [] := by simp [w, hdigits_ne]
  let u : List (Fin k) := w.dropLast
  let d : Fin k := w.getLast hw_ne
  have hw_split : u ++ [d] = w := List.dropLast_append_getLast hw_ne
  have hd_ne : d.val ≠ 0 := getLast_val_map_ofNat_digits_ne_zero hk hn₀_ne hw_ne
  have hu_len : Fintype.card σ ≤ u.length := by
    have hw_len : w.length = (Nat.digits k n₀).length := List.length_map _
    have hu_eq : u.length = w.length - 1 := List.length_dropLast
    omega
  obtain ⟨u', hu'_lt, hu'_ev⟩ := exists_shorter_eval_eq M hu_len
  let w' : List (Fin k) := u' ++ [d]
  let n' : ℕ := Nat.ofDigits k (w'.map Fin.val)
  have hw'_digits : Nat.digits k n' = w'.map Fin.val := by
    refine Nat.digits_ofDigits k (by omega) (w'.map Fin.val) ?_ ?_
    · intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact y.isLt
    · intro _
      have hmap_append : w'.map Fin.val = u'.map Fin.val ++ [d.val] := by simp [w']
      simpa [hmap_append] using hd_ne
  have hw'_eval : M.eval w' = M.eval w := by
    rw [show w' = u' ++ [d] from rfl, ← hw_split, TauCeti.DFAO.eval_append_singleton,
      TauCeti.DFAO.eval_append_singleton, hu'_ev]
  have han' : a n' = z := by
    rw [hM n', hw'_digits, map_ofNat_map_val w', hw'_eval, ← hM n₀, hn₀_spec]
  have hn'_lt : n' < n₀ := by
    have h1 : n' < k ^ (w'.map Fin.val).length :=
      Nat.ofDigits_lt_base_pow_length (by omega) fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.isLt
    have h2 : (w'.map Fin.val).length ≤ (Nat.digits k n₀).length - 1 := by
      have hw'_len : (w'.map Fin.val).length = u'.length + 1 := by simp [w']
      have hu_eq : u.length = (Nat.digits k n₀).length - 1 := by simp [u, w]
      omega
    have h3 : k ^ ((Nat.digits k n₀).length - 1) ≤ n₀ :=
      (Nat.lt_digits_length_iff (by omega : 1 < k) n₀).mp (by omega)
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)) h3
  exact Nat.find_min hz hn'_lt han'

/-- Existential form of the canonical unpadded base-`k` `DFAO` shortest-witness bound: if `M`
computes `a` on `Nat.digits k n` and `∃ n, a n = z`, then the least witness `n₀` satisfies
`n₀ < k ^ Fintype.card σ`. -/
theorem exists_lt_pow_card_of_dfao_computes {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {σ Δ : Type*} [Fintype σ] (M : TauCeti.DFAO (Fin k) σ Δ) {a : ℕ → Δ}
    (hM : ∀ n, a n = M.output (M.eval ((Nat.digits k n).map (Fin.ofNat k))))
    {z : Δ} (hz : ∃ n, a n = z) :
    ∃ n₀ < k ^ Fintype.card σ, a n₀ = z := by
  classical
  exact ⟨Nat.find hz, natFind_lt_pow_card_of_dfao_computes hk M hM hz, Nat.find_spec hz⟩

/-- Zero-padding-invariant `DFAO` shortest-witness bound: if `M : DFAO (Fin k) σ Δ` (`2 ≤ k`,
`[Fintype σ] [Nonempty σ]`) outputs `a (Nat.ofDigits k (w.map Fin.val))` on *every* word `w`
(including words with trailing zeros), then any value `z` attained by `a` occurs at some
`n₀ < k ^ (Fintype.card σ - 1)`. -/
theorem exists_lt_pow_card_sub_one_of_all_words {k : ℕ} (hk : 2 ≤ k)
    {σ Δ : Type*} [Fintype σ] [Nonempty σ] (M : TauCeti.DFAO (Fin k) σ Δ) {a : ℕ → Δ}
    (hM : ∀ w : List (Fin k), M.output (M.eval w) = a (Nat.ofDigits k (w.map Fin.val)))
    {z : Δ} (hz : ∃ n, a n = z) :
    ∃ n₀ < k ^ (Fintype.card σ - 1), a n₀ = z := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨n, hn⟩ := hz
  let w : List (Fin k) := (Nat.digits k n).map (Fin.ofNat k)
  obtain ⟨w', hw'_len, hw'_ev⟩ := exists_length_lt_card_eval_eq M w
  let n₀ : ℕ := Nat.ofDigits k (w'.map Fin.val)
  refine ⟨n₀, ?_, ?_⟩
  · have hlt : n₀ < k ^ (w'.map Fin.val).length :=
      Nat.ofDigits_lt_base_pow_length (by omega) fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact y.isLt
    rw [List.length_map] at hlt
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hw'_len)
  · rw [← hM w', hw'_ev, hM w, Nat.map_val_map_ofNat_digits hk n, Nat.ofDigits_digits, hn]

/-- Theoretical worst-case Rowland–Zeilberger / Kohen upper bound `p^{p^{(2 d - 1)^r}}` on the
first zero modulo `p` of the constant term sequence of an `r`-variate Laurent polynomial of
symmetric Laurent degree `d`. -/
def rowlandZeilbergerBound (p r d : ℕ) : ℕ :=
  p ^ (p ^ ((2 * d - 1) ^ r))

/-- Definitional characterization of `rowlandZeilbergerBound`. -/
theorem rowlandZeilbergerBound_def (p r d : ℕ) :
    rowlandZeilbergerBound p r d = p ^ (p ^ ((2 * d - 1) ^ r)) := rfl

/-- Rowland–Zeilberger / Kohen first-zero bound: for any `r : ℕ`, any `r`-variate integer Laurent
polynomial `P`, and any prime `p`, if `p ∣ \mathrm{ct}[P^n]` for some `n : ℕ`, then
`p ∣ \mathrm{ct}[P^{n_0}]` for some `n_0 < rowlandZeilbergerBound p r (mvLaurentDeg P)`. -/
theorem exists_zero_lt_rowlandZeilbergerBound {r : ℕ} (P : AddMonoidAlgebra ℤ (Fin r → ℤ))
    {p : ℕ} (hp : p.Prime) (h : ∃ n : ℕ, (p : ℤ) ∣ mvConstantTermSeq P 1 n) :
    ∃ n₀ < rowlandZeilbergerBound p r (mvLaurentDeg P), (p : ℤ) ∣ mvConstantTermSeq P 1 n₀ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let Pmod : AddMonoidAlgebra (ZMod p) (Fin r → ℤ) :=
    AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ P
  have hdvd_iff : ∀ n : ℕ, (p : ℤ) ∣ mvConstantTermSeq P 1 n ↔ mvConstantTermSeq Pmod 1 n = 0 := by
    intro n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change φ (mvConstantTermSeq P 1 n) = 0 ↔ mvConstantTermSeq Pmod 1 n = 0
    rw [← mvConstantTermSeq_mapRingHom_one]
  obtain ⟨n, hn⟩ := h
  have hn0 : mvConstantTermSeq Pmod 1 n = 0 := (hdvd_iff n).mp hn
  have hdeg_le : mvLaurentDeg Pmod ≤ mvLaurentDeg P := mvLaurentDeg_mapRingHom_le φ P
  rcases Nat.eq_zero_or_pos (mvLaurentDeg Pmod) with hdeg0 | hd_pos
  · rw [mvConstantTermSeq_of_mvLaurentDeg_eq_zero hdeg0] at hn0
    have hc0 : Pmod.coeff 0 = 0 := eq_zero_of_pow_eq_zero hn0
    refine ⟨1, ?_, (hdvd_iff 1).mpr ?_⟩
    · rw [rowlandZeilbergerBound_def]
      have hexp : 1 ≤ p ^ ((2 * mvLaurentDeg P - 1) ^ r) := Nat.one_le_pow _ _ hp.pos
      calc
        1 < p ^ 1 := by simpa using hp.one_lt
        _ ≤ p ^ (p ^ ((2 * mvLaurentDeg P - 1) ^ r)) := Nat.pow_le_pow_right hp.pos hexp
    · rw [mvConstantTermSeq_of_mvLaurentDeg_eq_zero hdeg0, hc0, pow_one]
  · have hnonempty : Nonempty (RZState p (mvLaurentDeg Pmod - 1) r) := ⟨0⟩
    have hall : ∀ w : List (Fin p),
        (rzDFAO Pmod hd_pos).output ((rzDFAO Pmod hd_pos).eval w) =
          mvConstantTermSeq Pmod 1 (Nat.ofDigits p (w.map Fin.val)) :=
      output_eval_rzDFAO Pmod hd_pos
    obtain ⟨n₀, hn₀_lt, hn₀_zero⟩ :=
      exists_lt_pow_card_sub_one_of_all_words hp.two_le (rzDFAO Pmod hd_pos) hall ⟨n, hn0⟩
    refine ⟨n₀, lt_of_lt_of_le hn₀_lt ?_, (hdvd_iff n₀).mpr hn₀_zero⟩
    rw [card_rzState, rowlandZeilbergerBound_def]
    refine Nat.pow_le_pow_right hp.pos ?_
    have hbox : 2 * (mvLaurentDeg Pmod - 1) + 1 ≤ 2 * mvLaurentDeg P - 1 := by omega
    exact (Nat.sub_le _ 1).trans
      (Nat.pow_le_pow_right hp.pos (Nat.pow_le_pow_left hbox r))

/-- Uniform degree-dependent first-zero bound: for every dimension `r`, degree bound `d`, and prime
`p`, there exists `B : ℕ` depending only on `(p, r, d)` such that every `r`-variate integer Laurent
polynomial `P` with `mvLaurentDeg P ≤ d` whose constant term sequence contains a multiple of `p`
has a multiple of `p` at some index `n₀ < B`. -/
theorem exists_firstZero_bound_mvLaurent (r d : ℕ) {p : ℕ} (hp : p.Prime) :
    ∃ B : ℕ, ∀ P : AddMonoidAlgebra ℤ (Fin r → ℤ), mvLaurentDeg P ≤ d →
      (∃ n : ℕ, (p : ℤ) ∣ mvConstantTermSeq P 1 n) →
      ∃ n₀ < B, (p : ℤ) ∣ mvConstantTermSeq P 1 n₀ := by
  refine ⟨rowlandZeilbergerBound p r d, fun P hdeg h ↦ ?_⟩
  obtain ⟨n₀, hn₀_lt, hn₀_dvd⟩ := exists_zero_lt_rowlandZeilbergerBound P hp h
  refine ⟨n₀, lt_of_lt_of_le hn₀_lt ?_, hn₀_dvd⟩
  rw [rowlandZeilbergerBound_def, rowlandZeilbergerBound_def]
  have hsub : 2 * mvLaurentDeg P - 1 ≤ 2 * d - 1 := by omega
  exact Nat.pow_le_pow_right hp.pos
    (Nat.pow_le_pow_right hp.pos (Nat.pow_le_pow_left hsub r))

/-- Univariate specialization of the Rowland–Zeilberger / Kohen first-zero bound for
`P : ℤ[T;T⁻¹]` (`n₀ < p^{p^{2 \deg(P) - 1}}`). -/
theorem exists_zero_lt_rowlandZeilbergerBound_univariate (P : ℤ[T;T⁻¹]) {p : ℕ} (hp : p.Prime)
    (h : ∃ n : ℕ, modConstantTermSeq P p n = 0) :
    ∃ n₀ < p ^ (p ^ (2 * laurentDeg P - 1)), modConstantTermSeq P p n₀ = 0 := by
  have hdvd : ∀ n : ℕ, modConstantTermSeq P p n = 0 ↔
      (p : ℤ) ∣ mvConstantTermSeq (univariateMvLaurentEquiv ℤ P) 1 n := by
    intro n
    rw [modConstantTermSeq_eq_zero_iff_dvd, ← constantTermSeq_one,
      ← mvConstantTermSeq_univariateMvLaurentEquiv_one]
  obtain ⟨n, hn⟩ := h
  obtain ⟨n₀, hn₀_lt, hn₀_dvd⟩ := exists_zero_lt_rowlandZeilbergerBound
    (univariateMvLaurentEquiv ℤ P) hp ⟨n, (hdvd n).mp hn⟩
  rw [mvLaurentDeg_univariateMvLaurentEquiv, rowlandZeilbergerBound_def, pow_one] at hn₀_lt
  exact ⟨n₀, hn₀_lt, (hdvd n₀).mpr hn₀_dvd⟩

/-! ### Minimal-Automaton Automaticity `κ(P, p)` and Repaired Upper Bound -/

/-- Minimal deterministic finite automaton state count `κ(P, p)` computing the univariate constant
term sequence `A_p(n) = \mathrm{ct}[P(t)^n]` of `P : (ZMod p)[T;T⁻¹]` from the canonical base-`p`
representation of `n`. -/
noncomputable def laurentAutomaticity {p : ℕ} [Fact p.Prime] (P : (ZMod p)[T;T⁻¹]) : ℕ :=
  sInf {m : ℕ | ∃ M : TauCeti.DFAO (Fin p) (Fin m) (ZMod p),
    ∀ n, constantTermSeq P 1 n = M.output (M.eval ((Nat.digits p n).map (Fin.ofNat p)))}

/-- Definitional characterization of `laurentAutomaticity`. -/
theorem laurentAutomaticity_def {p : ℕ} [Fact p.Prime] (P : (ZMod p)[T;T⁻¹]) :
    laurentAutomaticity P = sInf {m : ℕ | ∃ M : TauCeti.DFAO (Fin p) (Fin m) (ZMod p),
      ∀ n, constantTermSeq P 1 n = M.output (M.eval ((Nat.digits p n).map (Fin.ofNat p)))} := rfl

private theorem card_mem_laurentAutomaticity_set {p : ℕ} [Fact p.Prime] (P : (ZMod p)[T;T⁻¹])
    {σ : Type*} [Fintype σ] (M : TauCeti.DFAO (Fin p) σ (ZMod p))
    (hM : ∀ n, constantTermSeq P 1 n = M.output (M.eval ((Nat.digits p n).map (Fin.ofNat p)))) :
    Fintype.card σ ∈ {m : ℕ | ∃ N : TauCeti.DFAO (Fin p) (Fin m) (ZMod p),
      ∀ n, constantTermSeq P 1 n = N.output (N.eval ((Nat.digits p n).map (Fin.ofNat p)))} := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  exact ⟨TauCeti.DFAO.reindex e M, fun n ↦ by rw [hM n, TauCeti.DFAO.output_eval_reindex]⟩

/-- Witnessing minimal `DFAO`: there exists an automaton with `laurentAutomaticity P` states
computing `constantTermSeq P 1` on canonical base-`p` digits. -/
theorem exists_dfao_laurentAutomaticity {p : ℕ} [Fact p.Prime] (P : (ZMod p)[T;T⁻¹]) :
    ∃ M : TauCeti.DFAO (Fin p) (Fin (laurentAutomaticity P)) (ZMod p),
      ∀ n, constantTermSeq P 1 n = M.output (M.eval ((Nat.digits p n).map (Fin.ofNat p))) := by
  obtain ⟨σ, _, M, hM⟩ := TauCeti.isAutomatic_iff.mp (isAutomatic_constantTermSeq_zmod P)
  have hne : ({m : ℕ | ∃ N : TauCeti.DFAO (Fin p) (Fin m) (ZMod p),
      ∀ n, constantTermSeq P 1 n =
        N.output (N.eval ((Nat.digits p n).map (Fin.ofNat p)))}.Nonempty) :=
    ⟨Fintype.card σ, card_mem_laurentAutomaticity_set P M hM⟩
  rw [laurentAutomaticity_def]
  exact Nat.sInf_mem hne

/-- Minimality of `laurentAutomaticity P`: every finite-state `DFAO` computing `constantTermSeq P 1`
on canonical base-`p` digits has at least `laurentAutomaticity P` states. -/
theorem laurentAutomaticity_le_card {p : ℕ} [Fact p.Prime] (P : (ZMod p)[T;T⁻¹])
    {σ : Type*} [Fintype σ] (M : TauCeti.DFAO (Fin p) σ (ZMod p))
    (hM : ∀ n, constantTermSeq P 1 n = M.output (M.eval ((Nat.digits p n).map (Fin.ofNat p)))) :
    laurentAutomaticity P ≤ Fintype.card σ := by
  rw [laurentAutomaticity_def]
  exact Nat.sInf_le (card_mem_laurentAutomaticity_set P M hM)

/-- Every univariate Laurent polynomial over `ZMod p` has strictly positive automaticity
`0 < laurentAutomaticity P`. -/
theorem laurentAutomaticity_pos {p : ℕ} [Fact p.Prime] (P : (ZMod p)[T;T⁻¹]) :
    0 < laurentAutomaticity P := by
  obtain ⟨M, _⟩ := exists_dfao_laurentAutomaticity P
  exact M.start.pos

/-- Output-alphabet cardinality lower bound: `laurentAutomaticity P` is at least the number of
distinct values attained by `constantTermSeq P 1`. -/
theorem ncard_range_le_laurentAutomaticity {p : ℕ} [Fact p.Prime] (P : (ZMod p)[T;T⁻¹]) :
    (Set.range (constantTermSeq P 1)).ncard ≤ laurentAutomaticity P := by
  classical
  obtain ⟨M, hM⟩ := exists_dfao_laurentAutomaticity P
  have hsub : Set.range (constantTermSeq P 1) ⊆ ↑(Finset.univ.image M.output) := by
    rintro _ ⟨n, rfl⟩
    rw [hM n, Finset.mem_coe]
    exact Finset.mem_image_of_mem M.output (Finset.mem_univ _)
  calc
    (Set.range (constantTermSeq P 1)).ncard
        ≤ (↑(Finset.univ.image M.output) : Set (ZMod p)).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.image M.output).card := Set.ncard_coe_finset _
    _ ≤ (Finset.univ : Finset (Fin (laurentAutomaticity P))).card := Finset.card_image_le
    _ = laurentAutomaticity P := Finset.card_fin _

/-- Comparison with the Rowland–Zeilberger state bound: when `1 ≤ laurentDeg P`, the minimal
automaton size satisfies `laurentAutomaticity P ≤ p ^ (2 * laurentDeg P - 1)`. -/
theorem laurentAutomaticity_le_rowlandZeilberger {p : ℕ} [Fact p.Prime] (P : (ZMod p)[T;T⁻¹])
    (hd : 1 ≤ laurentDeg P) :
    laurentAutomaticity P ≤ p ^ (2 * laurentDeg P - 1) := by
  have hp : p.Prime := Fact.out
  let P₁ := univariateMvLaurentEquiv (ZMod p) P
  have hd₁ : 1 ≤ mvLaurentDeg P₁ := by simpa [P₁] using hd
  have hcomp : ∀ n : ℕ, constantTermSeq P 1 n =
      (rzDFAO P₁ hd₁).output ((rzDFAO P₁ hd₁).eval ((Nat.digits p n).map (Fin.ofNat p))) := by
    intro n
    rw [output_eval_rzDFAO, Nat.map_val_map_ofNat_digits hp.two_le, Nat.ofDigits_digits,
      mvConstantTermSeq_univariateMvLaurentEquiv_one]
  calc
    laurentAutomaticity P ≤ Fintype.card (RZState p (mvLaurentDeg P₁ - 1) 1) :=
      laurentAutomaticity_le_card P (rzDFAO P₁ hd₁) hcomp
    _ = p ^ ((2 * (laurentDeg P - 1) + 1) ^ 1) := by
      rw [card_rzState, mvLaurentDeg_univariateMvLaurentEquiv]
    _ = p ^ (2 * laurentDeg P - 1) := by
      rw [pow_one]
      congr 1
      omega

/-- Automaticity upper bound on the first zero (`Nat.find` form): if `constantTermSeq P 1` attains
`0` for `P : (ZMod p)[T;T⁻¹]`, then its least zero occurs strictly below
`p ^ laurentAutomaticity P`. -/
theorem firstZero_lt_pow_laurentAutomaticity {p : ℕ} [Fact p.Prime] (P : (ZMod p)[T;T⁻¹])
    [DecidablePred fun n ↦ constantTermSeq P 1 n = 0]
    (h : ∃ n : ℕ, constantTermSeq P 1 n = 0) :
    Nat.find h < p ^ laurentAutomaticity P := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, hM⟩ := exists_dfao_laurentAutomaticity P
  simpa using natFind_lt_pow_card_of_dfao_computes hp.two_le M hM h

/-- Repaired automaticity bound on the first zero: if `A_p(n) = \mathrm{ct}[P(t)^n]` over `ZMod p`
ever takes the value `0`, then the unique first zero `n₀` satisfies `n₀ < p ^ laurentAutomaticity P`
and `A_p(m) ≠ 0` for all `m < n₀`. -/
theorem exists_firstZero_lt_pow_laurentAutomaticity {p : ℕ} [Fact p.Prime] (P : (ZMod p)[T;T⁻¹])
    (h : ∃ n : ℕ, constantTermSeq P 1 n = 0) :
    ∃ n₀ < p ^ laurentAutomaticity P,
      constantTermSeq P 1 n₀ = 0 ∧ ∀ m < n₀, constantTermSeq P 1 m ≠ 0 := by
  classical
  exact ⟨Nat.find h, firstZero_lt_pow_laurentAutomaticity P h, Nat.find_spec h,
    fun m hm ↦ Nat.find_min h hm⟩

/-- Integer-polynomial corollary of the automaticity upper bound: for `P : ℤ[T;T⁻¹]` and prime `p`,
if `modConstantTermSeq P p` ever vanishes, then its first zero satisfies
`n₀ < p ^ laurentAutomaticity P_p`, where `P_p` is the reduction of `P` modulo `p`. -/
theorem exists_firstZero_modConstantTermSeq_lt_pow_laurentAutomaticity (P : ℤ[T;T⁻¹])
    {p : ℕ} [Fact p.Prime] (h : ∃ n : ℕ, modConstantTermSeq P p n = 0) :
    ∃ n₀ < p ^ laurentAutomaticity (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) P),
      modConstantTermSeq P p n₀ = 0 ∧ ∀ m < n₀, modConstantTermSeq P p m ≠ 0 := by
  let Pmod := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) P
  have heq : ∀ n, modConstantTermSeq P p n = constantTermSeq Pmod 1 n :=
    modConstantTermSeq_eq_constantTermSeq_map P p
  obtain ⟨n, hn⟩ := h
  obtain ⟨n₀, hn₀_lt, hn₀_zero, hn₀_min⟩ :=
    exists_firstZero_lt_pow_laurentAutomaticity Pmod ⟨n, (heq n).symm.trans hn⟩
  exact ⟨n₀, hn₀_lt, (heq n₀).trans hn₀_zero, fun m hm ↦ by rw [heq m]; exact hn₀_min m hm⟩

/-! ### Counterexample to the Lower Bound `p^{κ(P, p) - 1} ≤ n_0` and Upper-Bound Sharpness -/

/-- Explicit degree-1 univariate Laurent polynomial `P(t) = t + 2 + t⁻¹ ∈ (ZMod 3)[T;T⁻¹]`
refuting the lower bound `p^{\kappa(P, p) - 1} ≤ n_0`. -/
noncomputable def lowerBoundCounterexamplePoly : (ZMod 3)[T;T⁻¹] :=
  LaurentPolynomial.T 1 + LaurentPolynomial.C 2 + LaurentPolynomial.T (-1)

/-- Definitional characterization of `lowerBoundCounterexamplePoly`. -/
theorem lowerBoundCounterexamplePoly_def :
    lowerBoundCounterexamplePoly =
      LaurentPolynomial.T 1 + LaurentPolynomial.C 2 + LaurentPolynomial.T (-1) := rfl

/-- `lowerBoundCounterexamplePoly` has symmetric Laurent degree `1`. -/
@[simp] theorem laurentDeg_lowerBoundCounterexamplePoly :
    laurentDeg lowerBoundCounterexamplePoly = 1 := by
  refine laurentDeg_eq_of_le_of_coeff_ne_zero ?_ (k := 1) rfl ?_
  · rw [lowerBoundCounterexamplePoly_def]
    refine (laurentDeg_add_le _ _).trans (max_le ?_ ?_)
    · refine (laurentDeg_add_le _ _).trans (max_le ?_ ?_) <;> simp
    · simp
  · rw [lowerBoundCounterexamplePoly_def]
    simp

/-- Initial value `A₃(0) = 1` for `lowerBoundCounterexamplePoly`. -/
theorem constantTermSeq_lowerBoundCounterexamplePoly_zero :
    constantTermSeq lowerBoundCounterexamplePoly 1 0 = 1 :=
  constantTermSeq_one_zero lowerBoundCounterexamplePoly

@[simp] theorem constantTermSeq_lowerBoundCounterexamplePoly_one :
    constantTermSeq lowerBoundCounterexamplePoly 1 1 = 2 := by
  rw [constantTermSeq_eq_constantTerm, pow_one, mul_one, lowerBoundCounterexamplePoly_def]
  simp

@[simp] theorem constantTermSeq_lowerBoundCounterexamplePoly_two :
    constantTermSeq lowerBoundCounterexamplePoly 1 2 = 0 := by
  rw [constantTermSeq_eq_constantTerm, pow_two, mul_one, lowerBoundCounterexamplePoly_def]
  have hc1 : LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.C (2 : ZMod 3) =
      LaurentPolynomial.C 2 * LaurentPolynomial.T 1 := mul_comm _ _
  have hc2 : LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.C (2 : ZMod 3) =
      LaurentPolynomial.C 2 * LaurentPolynomial.T (-1) := mul_comm _ _
  simp only [add_mul, mul_add, ← LaurentPolynomial.T_add, ← map_mul, hc1, hc2,
    constantTerm_add, constantTerm_T, constantTerm_C, constantTerm_C_mul_T]
  decide

/-- Existence of a zero in `constantTermSeq lowerBoundCounterexamplePoly 1`
(attained at `n = 2`). -/
theorem exists_zero_lowerBoundCounterexamplePoly :
    ∃ n : ℕ, constantTermSeq lowerBoundCounterexamplePoly 1 n = 0 :=
  ⟨2, constantTermSeq_lowerBoundCounterexamplePoly_two⟩

/-- The unique first zero of `constantTermSeq lowerBoundCounterexamplePoly 1` is `n_0 = 2`. -/
theorem firstZero_lowerBoundCounterexamplePoly [DecidablePred
    fun n ↦ constantTermSeq lowerBoundCounterexamplePoly 1 n = 0] :
    Nat.find exists_zero_lowerBoundCounterexamplePoly = 2 := by
  refine (Nat.find_eq_iff exists_zero_lowerBoundCounterexamplePoly).mpr
    ⟨constantTermSeq_lowerBoundCounterexamplePoly_two, ?_⟩
  intro m hm
  interval_cases m
  · rw [constantTermSeq_lowerBoundCounterexamplePoly_zero]; decide
  · rw [constantTermSeq_lowerBoundCounterexamplePoly_one]; decide

/-- `lowerBoundCounterexamplePoly` has automaticity at least `3` over `ZMod 3` because its constant
term sequence attains all three elements `{0, 1, 2}` of `ZMod 3`. -/
theorem three_le_laurentAutomaticity_lowerBoundCounterexamplePoly :
    3 ≤ laurentAutomaticity lowerBoundCounterexamplePoly := by
  have hrange : Set.range (constantTermSeq lowerBoundCounterexamplePoly 1) = Set.univ := by
    ext x
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    fin_cases x
    · exact ⟨2, constantTermSeq_lowerBoundCounterexamplePoly_two⟩
    · exact ⟨0, constantTermSeq_lowerBoundCounterexamplePoly_zero⟩
    · exact ⟨1, constantTermSeq_lowerBoundCounterexamplePoly_one⟩
  have hcard : (Set.range (constantTermSeq lowerBoundCounterexamplePoly 1)).ncard = 3 := by
    rw [hrange, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  calc
    3 = (Set.range (constantTermSeq lowerBoundCounterexamplePoly 1)).ncard := hcard.symm
    _ ≤ laurentAutomaticity lowerBoundCounterexamplePoly :=
      ncard_range_le_laurentAutomaticity lowerBoundCounterexamplePoly

/-- Exact automaticity `κ(t + 2 + t⁻¹, 3) = 3`. -/
theorem laurentAutomaticity_lowerBoundCounterexamplePoly :
    laurentAutomaticity lowerBoundCounterexamplePoly = 3 := by
  apply le_antisymm
  · have hle := laurentAutomaticity_le_rowlandZeilberger lowerBoundCounterexamplePoly (by simp)
    simpa using hle
  · exact three_le_laurentAutomaticity_lowerBoundCounterexamplePoly

/-- Counterexample to the lower bound `p^{\kappa(P, p) - 1} ≤ n_0`: for
`P(t) = t + 2 + t⁻¹ ∈ (ZMod 3)[T;T⁻¹]`, the first zero is `n_0 = 2`, whereas
`3^{\kappa(P, 3) - 1} = 9` is strictly greater than `2`. -/
theorem not_pow_laurentAutomaticity_sub_one_le_firstZero :
    ¬ (3 ^ (laurentAutomaticity lowerBoundCounterexamplePoly - 1) ≤ 2) := by
  rw [laurentAutomaticity_lowerBoundCounterexamplePoly]
  decide

/-- Encoding-independent refutation of `p^{\kappa(P, p) - 1} ≤ n_0`: for *every* input alphabet `α`,
*every* finite state type `σ`, *every* digit-encoding map `enc : ℕ → List α`, and *every*
`M : DFAO α σ (ZMod 3)` computing `constantTermSeq lowerBoundCounterexamplePoly 1` along `enc`,
one has `2 < 3 ^ (Fintype.card σ - 1)`. -/
theorem two_lt_three_pow_card_sub_one_of_computes_counterexample {α σ : Type*} [Fintype σ]
    (enc : ℕ → List α) (M : TauCeti.DFAO α σ (ZMod 3))
    (hM : ∀ n, constantTermSeq lowerBoundCounterexamplePoly 1 n = M.output (M.eval (enc n))) :
    2 < 3 ^ (Fintype.card σ - 1) := by
  let g : Fin 3 → σ := fun i ↦ M.eval (enc i.val)
  have hg_inj : Function.Injective g := by
    refine Function.Injective.of_comp (f := M.output) fun i j hij ↦ ?_
    have hi : M.output (g i) = constantTermSeq lowerBoundCounterexamplePoly 1 i.val :=
      (hM i.val).symm
    have hj : M.output (g j) = constantTermSeq lowerBoundCounterexamplePoly 1 j.val :=
      (hM j.val).symm
    have hval : ∀ k : Fin 3,
        constantTermSeq lowerBoundCounterexamplePoly 1 k.val =
          match k with | 0 => 1 | 1 => 2 | 2 => 0 := by
      intro k
      fin_cases k
      · exact constantTermSeq_lowerBoundCounterexamplePoly_zero
      · exact constantTermSeq_lowerBoundCounterexamplePoly_one
      · exact constantTermSeq_lowerBoundCounterexamplePoly_two
    rw [Function.comp_apply, Function.comp_apply, hi, hj, hval i, hval j] at hij
    have hdec : ∀ a b : Fin 3,
        (match a with | 0 => (1 : ZMod 3) | 1 => 2 | 2 => 0) =
        (match b with | 0 => 1 | 1 => 2 | 2 => 0) → a = b := by decide
    exact hdec i j hij
  have hcard : 3 ≤ Fintype.card σ := by
    simpa using Fintype.card_le_of_injective g hg_inj
  have hpow : 3 ^ 2 ≤ 3 ^ (Fintype.card σ - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Minimal `κ`-state deterministic finite automaton over `Fin k` (`2 ≤ κ`) witnessing sharpness of
the upper bound `n_0 < k^κ`: reading base-`k` digits least-significant-first, its sequence is `true`
for all `n < k^{κ - 1}` and first attains `false` at `n_0 = k^{κ - 1}`. -/
def sharpUpperBoundDFAO (k κ : ℕ) (hκ : 2 ≤ κ) : TauCeti.DFAO (Fin k) (Fin κ) Bool where
  step q d :=
    ⟨if d.val = 0 then
        if q.val < κ - 1 then q.val + 1 else 0
      else
        if q.val < κ - 1 then 0 else κ - 1,
      by split_ifs <;> omega⟩
  start := ⟨0, by omega⟩
  output q := decide (q.val < κ - 1)

/-- Definitional characterization of `sharpUpperBoundDFAO`. -/
theorem sharpUpperBoundDFAO_def (k κ : ℕ) (hκ : 2 ≤ κ) :
    sharpUpperBoundDFAO k κ hκ =
      { step := fun q d ↦
          ⟨if d.val = 0 then
              if q.val < κ - 1 then q.val + 1 else 0
            else
              if q.val < κ - 1 then 0 else κ - 1,
            by split_ifs <;> omega⟩
        start := ⟨0, by omega⟩
        output := fun q ↦ decide (q.val < κ - 1) } := rfl

private theorem val_step_sharpUpperBoundDFAO_le (k κ : ℕ) (hκ : 2 ≤ κ) (q : Fin κ) (d : Fin k) :
    ((sharpUpperBoundDFAO k κ hκ).step q d).val ≤ q.val + 1 := by
  rw [sharpUpperBoundDFAO_def]
  dsimp only
  split_ifs <;> omega

private theorem val_evalFrom_sharpUpperBoundDFAO_le (k κ : ℕ) (hκ : 2 ≤ κ)
    (q : Fin κ) (u : List (Fin k)) :
    ((sharpUpperBoundDFAO k κ hκ).evalFrom q u).val ≤ q.val + u.length := by
  induction u generalizing q with
  | nil => simp
  | cons d u ih =>
    rw [TauCeti.DFAO.evalFrom_cons]
    have hstep := val_step_sharpUpperBoundDFAO_le k κ hκ q d
    have hih := ih ((sharpUpperBoundDFAO k κ hκ).step q d)
    simp only [List.length_cons]
    omega

private theorem val_step_sharpUpperBoundDFAO_eq_last_iff_of_ne_zero (k κ : ℕ) (hκ : 2 ≤ κ)
    (q : Fin κ) {d : Fin k} (hd : d.val ≠ 0) :
    ((sharpUpperBoundDFAO k κ hκ).step q d).val = κ - 1 ↔ q.val = κ - 1 := by
  rw [sharpUpperBoundDFAO_def]
  dsimp only
  simp only [hd, ↓reduceIte]
  split_ifs with hlt
  · omega
  · have hq : q.val = κ - 1 := by omega
    simp [hq]

private theorem val_evalFrom_sharpUpperBoundDFAO_replicate_zero {k κ : ℕ} (hk : 2 ≤ k) (hκ : 2 ≤ κ)
    {q m : ℕ} (hqm : q + m ≤ κ - 1) :
    ((sharpUpperBoundDFAO k κ hκ).evalFrom ⟨q, by omega⟩
      (List.replicate m (⟨0, by omega⟩ : Fin k))).val = q + m := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, TauCeti.DFAO.evalFrom_cons]
    have hstep : (sharpUpperBoundDFAO k κ hκ).step ⟨q, by omega⟩ ⟨0, by omega⟩ =
        ⟨q + 1, by omega⟩ := by
      have hlt : q < κ - 1 := by omega
      ext
      rw [sharpUpperBoundDFAO_def]
      dsimp only
      simp [hlt]
    rw [hstep, ih (q := q + 1) (by omega)]
    omega

private theorem map_ofNat_digits_pow {k : ℕ} [NeZero k] (hk : 2 ≤ k) (m : ℕ) :
    (Nat.digits k (k ^ m)).map (Fin.ofNat k) =
      List.replicate m (⟨0, by omega⟩ : Fin k) ++ [⟨1, by omega⟩] := by
  have hd : Nat.digits k (k ^ m) = List.replicate m 0 ++ [1] := by
    have h1 := Nat.digits_base_pow_mul (b := k) (k := m) (m := 1) (by omega) zero_lt_one
    rw [mul_one, Nat.digits_of_lt k 1 one_ne_zero (by omega)] at h1
    exact h1
  have hz : Fin.ofNat k 0 = (⟨0, by omega⟩ : Fin k) := by ext; simp
  have ho : Fin.ofNat k 1 = (⟨1, by omega⟩ : Fin k) := by
    ext
    exact Nat.mod_eq_of_lt (by omega)
  rw [hd, List.map_append, List.map_replicate, hz, List.map_singleton, ho]

/-- Sharpness of the automaticity upper bound on minimal `κ`-state `DFAO`s: for every base `k ≥ 2`
and state count `κ ≥ 2`, `sharpUpperBoundDFAO k κ hκ` is a minimal `κ`-state `DFAO` (no `DFAO` with
fewer than `κ` states computes its sequence on canonical base-`k` digits) whose least `false` value
occurs at `n_0 = k ^ (κ - 1)`, satisfying `k ^ (κ - 1) ≤ n_0 < k ^ κ`. -/
theorem exists_minimal_dfao_firstZero_ge_pow_sub_one {k κ : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hκ : 2 ≤ κ) :
    ∃ M : TauCeti.DFAO (Fin k) (Fin κ) Bool,
      let a := fun n ↦ M.output (M.eval ((Nat.digits k n).map (Fin.ofNat k)))
      (∀ {σ : Type*} [Fintype σ] (N : TauCeti.DFAO (Fin k) σ Bool),
        (∀ n, a n = N.output (N.eval ((Nat.digits k n).map (Fin.ofNat k)))) →
        κ ≤ Fintype.card σ) ∧
      (∃ n₀ : ℕ, k ^ (κ - 1) ≤ n₀ ∧ n₀ < k ^ κ ∧
        a n₀ = false ∧ ∀ m < n₀, a m = true) := by
  let a : ℕ → Bool := fun n ↦
    (sharpUpperBoundDFAO k κ hκ).output
      ((sharpUpperBoundDFAO k κ hκ).eval ((Nat.digits k n).map (Fin.ofNat k)))
  have ha_true : ∀ m < k ^ (κ - 1), a m = true := by
    intro m hm
    dsimp only [a]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [sharpUpperBoundDFAO_def]
      omega
    · have hlen : (Nat.digits k m).length ≤ κ - 1 :=
        (Nat.digits_length_le_iff (by omega : 1 < k) m).mpr hm
      have hdigits_ne : Nat.digits k m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
      let w : List (Fin k) := (Nat.digits k m).map (Fin.ofNat k)
      have hw_ne : w ≠ [] := by simp [w, hdigits_ne]
      let u : List (Fin k) := w.dropLast
      let d : Fin k := w.getLast hw_ne
      have hw_split : u ++ [d] = w := List.dropLast_append_getLast hw_ne
      have hd_ne : d.val ≠ 0 := getLast_val_map_ofNat_digits_ne_zero hk hm0 hw_ne
      have hu_lt : ((sharpUpperBoundDFAO k κ hκ).eval u).val < κ - 1 := by
        have hval :=
          val_evalFrom_sharpUpperBoundDFAO_le k κ hκ (sharpUpperBoundDFAO k κ hκ).start u
        have hstart : (sharpUpperBoundDFAO k κ hκ).start.val = 0 := rfl
        have hu_len : u.length = (Nat.digits k m).length - 1 := by simp [u, w]
        rw [TauCeti.DFAO.eval_eq_evalFrom]
        omega
      have hne_last : ((sharpUpperBoundDFAO k κ hκ).eval w).val ≠ κ - 1 := by
        rw [← hw_split, TauCeti.DFAO.eval_append_singleton]
        exact mt (val_step_sharpUpperBoundDFAO_eq_last_iff_of_ne_zero k κ hκ _ hd_ne).mp
          (ne_of_lt hu_lt)
      have hlt_last : ((sharpUpperBoundDFAO k κ hκ).eval w).val < κ - 1 := by
        have := ((sharpUpperBoundDFAO k κ hκ).eval w).isLt
        omega
      change decide (((sharpUpperBoundDFAO k κ hκ).eval w).val < κ - 1) = true
      exact decide_eq_true hlt_last
  have ha_pow : a (k ^ (κ - 1)) = false := by
    dsimp only [a]
    rw [map_ofNat_digits_pow hk (κ - 1), TauCeti.DFAO.eval_append_singleton,
      TauCeti.DFAO.eval_eq_evalFrom]
    have hrep : ((sharpUpperBoundDFAO k κ hκ).evalFrom (sharpUpperBoundDFAO k κ hκ).start
        (List.replicate (κ - 1) (⟨0, by omega⟩ : Fin k))).val = κ - 1 := by
      simpa [sharpUpperBoundDFAO_def] using
        val_evalFrom_sharpUpperBoundDFAO_replicate_zero hk hκ (q := 0) (m := κ - 1) (by omega)
    have hlast : ((sharpUpperBoundDFAO k κ hκ).step
        ((sharpUpperBoundDFAO k κ hκ).evalFrom (sharpUpperBoundDFAO k κ hκ).start
          (List.replicate (κ - 1) ⟨0, by omega⟩))
        ⟨1, by omega⟩).val = κ - 1 :=
      (val_step_sharpUpperBoundDFAO_eq_last_iff_of_ne_zero k κ hκ _
        (by simp : (⟨1, by omega⟩ : Fin k).val ≠ 0)).mpr hrep
    change decide (((sharpUpperBoundDFAO k κ hκ).step _ _).val < κ - 1) = false
    rw [hlast]
    simp
  refine ⟨sharpUpperBoundDFAO k κ hκ, ?_,
    ⟨k ^ (κ - 1), le_rfl, Nat.pow_lt_pow_right (by omega) (by omega), ha_pow, ha_true⟩⟩
  intro σ _ N hN
  let z : Fin k := ⟨0, by omega⟩
  let one : Fin k := ⟨1, by omega⟩
  let f : Fin κ → σ := fun i ↦ N.eval (List.replicate i.val z)
  have hdist : ∀ i j : Fin κ, i.val < j.val → f i ≠ f j := by
    intro i j hij_lt hij
    let v : List (Fin k) := List.replicate (κ - 1 - j.val) z ++ [one]
    have heval_eq : N.eval (List.replicate i.val z ++ v) =
        N.eval (List.replicate j.val z ++ v) := by
      rw [TauCeti.DFAO.eval_append, TauCeti.DFAO.eval_append]
      exact congrArg (fun s ↦ N.evalFrom s v) hij
    have hw_j : List.replicate j.val z ++ v =
        (Nat.digits k (k ^ (κ - 1))).map (Fin.ofNat k) := by
      rw [map_ofNat_digits_pow hk (κ - 1)]
      dsimp only [v, z, one]
      rw [← List.append_assoc, ← List.replicate_add]
      congr 2
      omega
    have hw_i : List.replicate i.val z ++ v =
        (Nat.digits k (k ^ (i.val + (κ - 1 - j.val)))).map (Fin.ofNat k) := by
      rw [map_ofNat_digits_pow hk (i.val + (κ - 1 - j.val))]
      dsimp only [v, z, one]
      rw [← List.append_assoc, ← List.replicate_add]
    have hout_j : N.output (N.eval (List.replicate j.val z ++ v)) = false := by
      rw [hw_j, ← hN (k ^ (κ - 1))]
      exact ha_pow
    have hout_i : N.output (N.eval (List.replicate i.val z ++ v)) = true := by
      have hexp_lt : k ^ (i.val + (κ - 1 - j.val)) < k ^ (κ - 1) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      rw [hw_i, ← hN _]
      exact ha_true _ hexp_lt
    rw [heval_eq, hout_j] at hout_i
    exact Bool.false_ne_true hout_i
  have hf_inj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact False.elim (hdist i j hlt hij)
    · exact Fin.ext heq
    · exact False.elim (hdist j i hgt hij.symm)
  simpa using Fintype.card_le_of_injective f hf_inj

/-- Finite-field (`ZMod p`) sharpness of the automaticity upper bound on minimal `κ`-state `DFAO`s:
for every prime `p` and `κ ≥ 2`, there exists a minimal `κ`-state `DFAO` over `Fin p` with output
in `ZMod p` whose least zero occurs at `n_0 = p ^ (κ - 1) ∈ [p ^ (κ - 1), p ^ κ)`. -/
theorem exists_minimal_dfao_zmod_firstZero_ge_pow_sub_one {p κ : ℕ} [Fact p.Prime]
    (hκ : 2 ≤ κ) :
    ∃ M : TauCeti.DFAO (Fin p) (Fin κ) (ZMod p),
      let a := fun n ↦ M.output (M.eval ((Nat.digits p n).map (Fin.ofNat p)))
      (∀ {σ : Type*} [Fintype σ] (N : TauCeti.DFAO (Fin p) σ (ZMod p)),
        (∀ n, a n = N.output (N.eval ((Nat.digits p n).map (Fin.ofNat p)))) →
        κ ≤ Fintype.card σ) ∧
      (∃ n₀ : ℕ, p ^ (κ - 1) ≤ n₀ ∧ n₀ < p ^ κ ∧
        a n₀ = 0 ∧ ∀ m < n₀, a m ≠ 0) := by
  have hp : p.Prime := Fact.out
  obtain ⟨M₀, hmin₀, n₀, hle, hlt, ha₀_false, ha₀_true⟩ :=
    exists_minimal_dfao_firstZero_ge_pow_sub_one hp.two_le hκ
  let toZMod : Bool → ZMod p := fun b ↦ if b then 1 else 0
  refine ⟨M₀.mapOutput toZMod, ?_, ⟨n₀, hle, hlt, ?_, ?_⟩⟩
  · intro σ _ N hN
    refine hmin₀ (N.mapOutput fun x ↦ decide (x ≠ 0)) fun n ↦ ?_
    have hn := hN n
    simp only [TauCeti.DFAO.mapOutput_output, TauCeti.DFAO.eval_mapOutput, ← hn]
    cases M₀.output (M₀.eval ((Nat.digits p n).map (Fin.ofNat p))) <;>
      simp [toZMod, one_ne_zero]
  · simp [TauCeti.DFAO.mapOutput_output, TauCeti.DFAO.eval_mapOutput, ha₀_false, toZMod]
  · intro m hm
    have htrue := ha₀_true m hm
    simp [TauCeti.DFAO.mapOutput_output, TauCeti.DFAO.eval_mapOutput, htrue, toZMod, one_ne_zero]

end Papers.arxiv_2504_19031
