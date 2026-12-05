module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Abdesselam, "Proof of a
   conjecture by Starr and log-concavity for random commuting permutations", arXiv:2506.06894 (v1),
   https://arxiv.org/abs/2506.06894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2506_06894.Defs

import PaperLib.Combinatorics.Analytic.LagrangeInversion
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Power Series Reversion Formula for $h_\ell^{-1}(v)$

This module formalizes the formal power series reversion formula from Section 4 of Abdelmalek
Abdesselam, *Proof of a conjecture by Starr and log-concavity for random commuting permutations*
(`arXiv:2506.06894v1`), proved under standard Lean axioms. Specifically, it identifies the
compositional inverse of $\sum_{j \ge 1} C_j t^j$ (`PowerSeries.mk (constC ℓ)`) with
$\sum_{p \ge 1} D_p v^p$ (`PowerSeries.mk (constD ℓ)`) by applying division-free
Lagrange--Bürmann inversion (`PowerSeries.nsmul_coeff_succ_subst_substInvOfIsUnit`), negative
binomial series (`PowerSeries.invOneSubPow`), and the multinomial theorem
(`Finset.sum_pow_eq_sum_piAntidiag`).

## Main declarations

- `Papers.arxiv_2506_06894.coeff_substInvOfIsUnit_constC`: coefficient-by-coefficient reversion
  identity $[v^p]\bigl(\sum_{j \ge 1} C_j t^j\bigr)^{\langle -1 \rangle} = D_p$.
- `Papers.arxiv_2506_06894.substInvOfIsUnit_constC`: equality of formal power series
  $\bigl(\sum_{j \ge 1} C_j t^j\bigr)^{\langle -1 \rangle} = \sum_{p \ge 1} D_p v^p$.
- `Papers.arxiv_2506_06894.constD_one`: specialization $D_1 = 1$.
- `Papers.arxiv_2506_06894.subst_mk_constC_mk_constD`,
  `Papers.arxiv_2506_06894.subst_mk_constD_mk_constC`: right and left compositional inverse
  identities between $\sum_{j \ge 1} C_j t^j$ and $\sum_{p \ge 1} D_p v^p$.

## Source correspondence

Source file: `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`):
- Lines 210--218: definition of $D_p$ (`Papers.arxiv_2506_06894.constD`).
- Lines 1372--1402: formal power series reversion $h_\ell^{-1}(v) = \sum_{p \ge 1} D_p v^p$ and
  $D_1 = 1$.

## Formalization Notes

As recorded in `Defs.lean`, line 215 of `BivariateAsymptoticsV1.tex` (`arXiv:2506.06894v1`) prints
the sign exponent in $D_p$ as $\sum_{j \ge 1} m_j$ while summing over $\mathbf{m} = (m_j)_{j \ge
2}$; `constD` sums over $j \ge 2$.
-/

public section

namespace Papers.arxiv_2506_06894

open Finset PowerSeries

/-! ### Factorization of $\sum_{j \ge 1} C_j X^j$ and inverse-power expansion -/

private noncomputable def constCTail (ℓ : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else constC ℓ (k + 1)

private theorem coeff_constCTail (ℓ k : ℕ) :
    coeff k (constCTail ℓ) = if k = 0 then 0 else constC ℓ (k + 1) :=
  coeff_mk _ _

private theorem constantCoeff_constCTail (ℓ : ℕ) :
    constantCoeff (constCTail ℓ) = 0 := by
  simp [constCTail]

private theorem mk_constC_eq_X_mul (ℓ : ℕ) :
    PowerSeries.mk (constC ℓ) = X * (1 + constCTail ℓ) := by
  ext k
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp [constCTail]
    | succ r => simp [constCTail]

private theorem unit_inv_pow_eq_subst_invOneSubPow (ℓ n : ℕ) {u : ℝ⟦X⟧ˣ}
    (hu : (u : ℝ⟦X⟧) = 1 + constCTail ℓ) :
    (↑(u⁻¹) : ℝ⟦X⟧) ^ (n + 1) =
      ((invOneSubPow ℝ (n + 1)).val).subst (-constCTail ℓ) := by
  have hW : constantCoeff (-constCTail ℓ) = 0 := by simp [constantCoeff_constCTail]
  have hsub : HasSubst (-constCTail ℓ) := .of_constantCoeff_zero' hW
  have hinv : (1 - X : ℝ⟦X⟧) ^ (n + 1) * (invOneSubPow ℝ (n + 1)).val = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow ℝ (n + 1)).inv_val
  have hmul :
      (u : ℝ⟦X⟧) ^ (n + 1) * ((invOneSubPow ℝ (n + 1)).val).subst (-constCTail ℓ) = 1 := by
    have h1 := congrArg (substAlgHom hsub) hinv
    rwa [map_mul, map_pow, map_sub, map_one, substAlgHom_X, sub_neg_eq_add,
      ← hu, coe_substAlgHom] at h1
  calc
    (↑(u⁻¹) : ℝ⟦X⟧) ^ (n + 1)
      = (↑(u⁻¹) : ℝ⟦X⟧) ^ (n + 1) *
          ((u : ℝ⟦X⟧) ^ (n + 1) * ((invOneSubPow ℝ (n + 1)).val).subst (-constCTail ℓ)) := by
        rw [hmul, mul_one]
    _ = ((↑(u⁻¹) : ℝ⟦X⟧) * (u : ℝ⟦X⟧)) ^ (n + 1) *
          ((invOneSubPow ℝ (n + 1)).val).subst (-constCTail ℓ) := by
        rw [← mul_assoc, ← mul_pow]
    _ = ((invOneSubPow ℝ (n + 1)).val).subst (-constCTail ℓ) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, one_mul]

private theorem coeff_subst_invOneSubPow_neg_constCTail (ℓ n : ℕ) :
    coeff n (((invOneSubPow ℝ (n + 1)).val).subst (-constCTail ℓ)) =
      ∑ R ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ R * ((n + R).choose n : ℝ) * coeff n ((constCTail ℓ) ^ R) := by
  rw [coeff_subst_eq_sum_range _ (by simp [constantCoeff_constCTail])]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, smul_eq_mul]
  have hneg : (-constCTail ℓ) ^ R = (-1 : ℝ) ^ R • (constCTail ℓ) ^ R := by
    rw [← neg_one_smul ℝ (constCTail ℓ), smul_pow]
  rw [hneg, coeff_smul, smul_eq_mul]
  ring

/-! ### Finite truncation and multinomial expansion -/

private noncomputable def constCTailTrunc (ℓ n : ℕ) : ℝ⟦X⟧ :=
  ∑ j ∈ Finset.Icc 2 (n + 1), PowerSeries.C (constC ℓ j) * X ^ (j - 1)

private theorem coeff_constCTail_eq_trunc (ℓ n : ℕ) :
    ∀ k ≤ n, coeff k (constCTail ℓ) = coeff k (constCTailTrunc ℓ n) := by
  intro k hk
  rw [constCTailTrunc, map_sum]
  simp_rw [coeff_C_mul_X_pow]
  cases k with
  | zero =>
    rw [coeff_constCTail, ite_eq_left rfl, eq_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [ite_eq_right (by omega)]
  | succ m =>
    rw [coeff_constCTail, ite_eq_right (Nat.succ_ne_zero m), eq_comm]
    have hmem : m + 2 ∈ Finset.Icc 2 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (m + 2)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hjne
      rw [ite_eq_right (by omega)]
    · intro hnot
      exact absurd hmem hnot

private theorem coeff_pow_eq_of_forall_le {f g : ℝ⟦X⟧} {n : ℕ}
    (h : ∀ k ≤ n, coeff k f = coeff k g) (R : ℕ) :
    ∀ k ≤ n, coeff k (f ^ R) = coeff k (g ^ R) := by
  induction R with
  | zero => simp
  | succ R ih =>
    intro k hk
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x.1 ≤ k := (Finset.mem_antidiagonal.mp hx) ▸ Nat.le_add_right _ _
    have hx2 : x.2 ≤ k := (Finset.mem_antidiagonal.mp hx) ▸ Nat.le_add_left _ _
    rw [ih x.1 (hx1.trans hk), h x.2 (hx2.trans hk)]

private theorem coeff_constCTailTrunc_pow (ℓ n R : ℕ) :
    coeff n ((constCTailTrunc ℓ n) ^ R) =
      ∑ m ∈ (Finset.Icc 2 (n + 1)).piAntidiag R,
        if (∑ j ∈ Finset.Icc 2 (n + 1), (j - 1) * m j) = n then
          (Nat.multinomial (Finset.Icc 2 (n + 1)) m : ℝ) *
            ∏ j ∈ Finset.Icc 2 (n + 1), constC ℓ j ^ m j
        else 0 := by
  rw [constCTailTrunc, Finset.sum_pow_eq_sum_piAntidiag, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hprod :
      ∏ j ∈ Finset.Icc 2 (n + 1), (PowerSeries.C (constC ℓ j) * X ^ (j - 1)) ^ m j =
        PowerSeries.C (∏ j ∈ Finset.Icc 2 (n + 1), constC ℓ j ^ m j) *
          X ^ (∑ j ∈ Finset.Icc 2 (n + 1), (j - 1) * m j) := by
    simp_rw [mul_pow, ← map_pow, ← pow_mul]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have hcast :
      (Nat.multinomial (Finset.Icc 2 (n + 1)) m : ℝ⟦X⟧) =
        PowerSeries.C (Nat.multinomial (Finset.Icc 2 (n + 1)) m : ℝ) := by
    rw [← map_natCast (PowerSeries.C : ℝ →+* ℝ⟦X⟧)]
  rw [hprod, hcast, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow]
  simp only [eq_comm]

private theorem coeff_succ_substInvOfIsUnit_constC_eq_sigma (ℓ n : ℕ)
    (hC1 : IsUnit (coeff 1 (PowerSeries.mk (constC ℓ)))) :
    coeff (n + 1) ((PowerSeries.mk (constC ℓ)).substInvOfIsUnit hC1) =
      ∑ x ∈ (Finset.range (n + 1)).sigma (fun R ↦ (Finset.Icc 2 (n + 1)).piAntidiag R),
        if (∑ j ∈ Finset.Icc 2 (n + 1), (j - 1) * x.2 j) = n then
          ((n + 1 : ℕ) : ℝ)⁻¹ * ((n + x.1).choose n : ℝ) *
            (Nat.multinomial (Finset.Icc 2 (n + 1)) x.2 : ℝ) *
            (-1 : ℝ) ^ x.1 * ∏ j ∈ Finset.Icc 2 (n + 1), constC ℓ j ^ x.2 j
        else 0 := by
  let C_ser : ℝ⟦X⟧ := PowerSeries.mk (constC ℓ)
  have hU_unit : IsUnit (constantCoeff (1 + constCTail ℓ)) := by
    simp [constantCoeff_constCTail]
  let u : ℝ⟦X⟧ˣ := (PowerSeries.isUnit_iff_constantCoeff.2 hU_unit).unit
  have hu : (u : ℝ⟦X⟧) = 1 + constCTail ℓ :=
    IsUnit.unit_spec (PowerSeries.isUnit_iff_constantCoeff.2 hU_unit)
  have hP : C_ser = X * (u : ℝ⟦X⟧) := by
    rw [hu]
    exact mk_constC_eq_X_mul ℓ
  have hlag := PowerSeries.nsmul_coeff_succ_subst_substInvOfIsUnit (X : ℝ⟦X⟧) hP hC1 n
  have hsub : HasSubst (C_ser.substInvOfIsUnit hC1) :=
    PowerSeries.HasSubst.substInvOfIsUnit C_ser hC1
  rw [subst_X hsub, derivative_X, one_mul, nsmul_eq_mul,
    unit_inv_pow_eq_subst_invOneSubPow ℓ n hu,
    coeff_subst_invOneSubPow_neg_constCTail] at hlag
  have htrunc :
      ∑ R ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ R * ((n + R).choose n : ℝ) * coeff n ((constCTail ℓ) ^ R) =
        ∑ R ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ R * ((n + R).choose n : ℝ) * coeff n ((constCTailTrunc ℓ n) ^ R) :=
    Finset.sum_congr rfl fun R _ ↦ by
      rw [coeff_pow_eq_of_forall_le (coeff_constCTail_eq_trunc ℓ n) R n le_rfl]
  rw [htrunc] at hlag
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hinv := congrArg (((n + 1 : ℕ) : ℝ)⁻¹ * ·) hlag
  rw [← mul_assoc, inv_mul_cancel₀ hn1, one_mul] at hinv
  rw [hinv, Finset.mul_sum]
  simp_rw [coeff_constCTailTrunc_pow, Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

/-! ### Reindexing `constD` and binomial-multinomial matching -/

private noncomputable def toFinsuppGeTwo (n : ℕ) (m : ℕ → ℕ) : {j : ℕ // 2 ≤ j} →₀ ℕ :=
  Finsupp.onFinset ((Finset.Icc 2 (n + 1)).subtype fun j ↦ 2 ≤ j)
    (fun j ↦ if j.1 ∈ Finset.Icc 2 (n + 1) then m j.1 else 0)
    (fun _ hj ↦ Finset.mem_subtype.mpr (by by_contra hnot; simp [hnot] at hj))

private theorem toFinsuppGeTwo_apply (n : ℕ) (m : ℕ → ℕ) (j : {k : ℕ // 2 ≤ k}) :
    toFinsuppGeTwo n m j = if j.1 ∈ Finset.Icc 2 (n + 1) then m j.1 else 0 :=
  Finsupp.onFinset_apply

private theorem support_toFinsuppGeTwo_subset (n : ℕ) (m : ℕ → ℕ) :
    (toFinsuppGeTwo n m).support ⊆ (Finset.Icc 2 (n + 1)).subtype (fun j ↦ 2 ≤ j) := by
  intro j hj
  rw [Finsupp.mem_support_iff, toFinsuppGeTwo_apply] at hj
  rw [Finset.mem_subtype]
  by_contra hnot
  simp [hnot] at hj

private theorem sum_toFinsuppGeTwo {A : Type*} [AddCommMonoid A] (n : ℕ) (m : ℕ → ℕ)
    (g : ℕ → ℕ → A) (hg : ∀ j, g j 0 = 0) :
    (toFinsuppGeTwo n m).sum (fun j mj ↦ g j.1 mj) =
      ∑ j ∈ Finset.Icc 2 (n + 1), g j (m j) := by
  rw [Finsupp.sum_of_support_subset _ (support_toFinsuppGeTwo_subset n m) _ (fun j _ ↦ hg j.1)]
  refine Finset.sum_nbij Subtype.val (fun x hx ↦ Finset.mem_subtype.mp hx)
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
  · intro j hj
    refine ⟨⟨j, (Finset.mem_Icc.mp hj).1⟩, ?_, rfl⟩
    simpa [Finset.mem_subtype] using hj
  · intro x hx
    rw [toFinsuppGeTwo_apply, ite_eq_left (Finset.mem_subtype.mp hx)]

private theorem prod_toFinsuppGeTwo {A : Type*} [CommMonoid A] (n : ℕ) (m : ℕ → ℕ)
    (g : ℕ → ℕ → A) (hg : ∀ j, g j 0 = 1) :
    (toFinsuppGeTwo n m).prod (fun j mj ↦ g j.1 mj) =
      ∏ j ∈ Finset.Icc 2 (n + 1), g j (m j) := by
  rw [Finsupp.prod_of_support_subset _ (support_toFinsuppGeTwo_subset n m) _ (fun j _ ↦ hg j.1)]
  refine Finset.prod_nbij Subtype.val (fun x hx ↦ Finset.mem_subtype.mp hx)
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
  · intro j hj
    refine ⟨⟨j, (Finset.mem_Icc.mp hj).1⟩, ?_, rfl⟩
    simpa [Finset.mem_subtype] using hj
  · intro x hx
    rw [toFinsuppGeTwo_apply, ite_eq_left (Finset.mem_subtype.mp hx)]

private theorem inv_succ_mul_choose_mul_multinomial (n R : ℕ) (s : Finset ℕ) (m : ℕ → ℕ)
    (hm : ∑ j ∈ s, m j = R) :
    ((n + 1 : ℕ) : ℝ)⁻¹ * ((n + R).choose n : ℝ) * (Nat.multinomial s m : ℝ) =
      (1 / ((n + 1).factorial : ℝ)) *
        (((n + R).factorial : ℝ) / ∏ j ∈ s, ((m j).factorial : ℝ)) := by
  have hnat :
      (n + R).choose n * Nat.multinomial s m * (n.factorial * ∏ j ∈ s, (m j).factorial) =
        (n + R).factorial := by
    calc
      (n + R).choose n * Nat.multinomial s m * (n.factorial * ∏ j ∈ s, (m j).factorial)
        = ((n + R).choose n * n.factorial) *
            ((∏ j ∈ s, (m j).factorial) * Nat.multinomial s m) := by ring
      _ = ((n + R).choose n * n.factorial) * R.factorial := by rw [Nat.multinomial_spec, hm]
      _ = (n + R).factorial := by
          simpa [Nat.add_sub_cancel_left, mul_assoc] using
            Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n R)
  have hreal : ((n + R).choose n : ℝ) * (Nat.multinomial s m : ℝ) *
      ((n.factorial : ℝ) * ∏ j ∈ s, ((m j).factorial : ℝ)) = ((n + R).factorial : ℝ) := by
    exact_mod_cast hnat
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hprod : (∏ j ∈ s, ((m j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hdiv :
      ((n + R).choose n : ℝ) * (Nat.multinomial s m : ℝ) =
        ((n + R).factorial : ℝ) / ((n.factorial : ℝ) * ∏ j ∈ s, ((m j).factorial : ℝ)) :=
    eq_div_of_mul_eq (mul_ne_zero hnf hprod) hreal
  rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, hdiv]
  field_simp

private noncomputable def constDSummand (ℓ n : ℕ) (M : {j : ℕ // 2 ≤ j} →₀ ℕ) : ℝ :=
  if (M.sum fun j mj ↦ (j.1 - 1) * mj) = n then
    (((M.sum fun j mj ↦ j.1 * mj).factorial : ℝ) /
      (M.prod fun _ mj ↦ (mj.factorial : ℝ))) *
      (-1 : ℝ) ^ (M.sum fun _ mj ↦ mj) *
      (M.prod fun j mj ↦ constC ℓ j.1 ^ mj)
  else 0

private noncomputable def sigmaPiAntidiag (n : ℕ) : Finset (Σ _ : ℕ, ℕ → ℕ) :=
  (Finset.range (n + 1)).sigma fun R ↦ (Finset.Icc 2 (n + 1)).piAntidiag R

private theorem constDSummand_support_subset (ℓ n : ℕ) :
    Function.support (constDSummand ℓ n) ⊆
      (((sigmaPiAntidiag n).image fun x ↦ toFinsuppGeTwo n x.2) :
        Set ({j : ℕ // 2 ≤ j} →₀ ℕ)) := by
  intro M hM
  rw [Function.mem_support] at hM
  have hsum_eq : (M.sum fun j mj ↦ (j.1 - 1) * mj) = n := by
    by_contra hne
    exact hM (by simp [constDSummand, hne])
  have hmem_supp : ∀ j ∈ M.support, j.1 ∈ Finset.Icc 2 (n + 1) := by
    intro j hj
    have hjpos : 1 ≤ M j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
    have h1 : j.1 - 1 ≤ (j.1 - 1) * M j := Nat.le_mul_of_pos_right _ hjpos
    have h2 : (j.1 - 1) * M j ≤ M.sum fun k mk ↦ (k.1 - 1) * mk :=
      Finset.single_le_sum (f := fun k ↦ (k.1 - 1) * M k) (fun _ _ ↦ Nat.zero_le _) hj
    rw [hsum_eq] at h2
    exact Finset.mem_Icc.mpr ⟨j.2, by omega⟩
  let R : ℕ := M.sum fun _ mj ↦ mj
  have hR_le : R ≤ n := by
    rw [← hsum_eq]
    refine Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left _ (by have := j.2; omega)
  let m : ℕ → ℕ := fun j ↦ if hj : 2 ≤ j then M ⟨j, hj⟩ else 0
  have hm_eq : toFinsuppGeTwo n m = M := by
    ext j
    rw [toFinsuppGeTwo_apply]
    by_cases hj : j.1 ∈ Finset.Icc 2 (n + 1)
    · rw [ite_eq_left hj]; simp [m, j.2]
    · rw [ite_eq_right hj]
      by_contra hne
      exact hj (hmem_supp j (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  have hm_pi : m ∈ (Finset.Icc 2 (n + 1)).piAntidiag R := by
    rw [Finset.mem_piAntidiag]
    refine ⟨by rw [← sum_toFinsuppGeTwo n m (fun _ mj ↦ mj) (fun _ ↦ rfl), hm_eq], fun j hj ↦ ?_⟩
    by_cases h2 : 2 ≤ j
    · exact hmem_supp ⟨j, h2⟩ (Finsupp.mem_support_iff.mpr (by simpa [m, h2] using hj))
    · simp [m, h2] at hj
  rw [Finset.mem_coe]
  refine Finset.mem_image.mpr ⟨⟨R, m⟩, ?_, hm_eq⟩
  exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hR_le), hm_pi⟩

private theorem toFinsuppGeTwo_injOn_sigma (n : ℕ) :
    ∀ x₁ ∈ sigmaPiAntidiag n, ∀ x₂ ∈ sigmaPiAntidiag n,
      toFinsuppGeTwo n x₁.2 = toFinsuppGeTwo n x₂.2 → x₁ = x₂ := by
  rintro ⟨R₁, m₁⟩ hx₁ ⟨R₂, m₂⟩ hx₂ hEq
  dsimp only at hx₁ hx₂ hEq
  have hm₁ := Finset.mem_piAntidiag.mp (Finset.mem_sigma.mp hx₁).2
  have hm₂ := Finset.mem_piAntidiag.mp (Finset.mem_sigma.mp hx₂).2
  dsimp only at hm₁ hm₂
  have hm_fun : m₁ = m₂ := by
    ext j
    by_cases hj : j ∈ Finset.Icc 2 (n + 1)
    · have h2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      simpa [toFinsuppGeTwo_apply, hj] using DFunLike.congr_fun hEq ⟨j, h2⟩
    · rw [not_not.mp fun h ↦ hj (hm₁.2 j h), not_not.mp fun h ↦ hj (hm₂.2 j h)]
  have hR : R₁ = R₂ := by rw [← hm₁.1, ← hm₂.1, hm_fun]
  subst hR hm_fun
  rfl

private theorem constD_succ_eq_sigma (ℓ n : ℕ) :
    constD ℓ (n + 1) =
      ∑ x ∈ sigmaPiAntidiag n,
        if (∑ j ∈ Finset.Icc 2 (n + 1), (j - 1) * x.2 j) = n then
          ((n + 1 : ℕ) : ℝ)⁻¹ * ((n + x.1).choose n : ℝ) *
            (Nat.multinomial (Finset.Icc 2 (n + 1)) x.2 : ℝ) *
            (-1 : ℝ) ^ x.1 * ∏ j ∈ Finset.Icc 2 (n + 1), constC ℓ j ^ x.2 j
        else 0 := by
  rw [constD_def, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
  change (1 / ((n + 1).factorial : ℝ)) * ∑ᶠ M, constDSummand ℓ n M = _
  rw [finsum_eq_sum_of_support_subset _ (constDSummand_support_subset ℓ n),
    Finset.sum_image (toFinsuppGeTwo_injOn_sigma n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hm_sum : ∑ j ∈ Finset.Icc 2 (n + 1), x.2 j = x.1 :=
    (Finset.mem_piAntidiag.mp (Finset.mem_sigma.mp hx).2).1
  simp only [constDSummand]
  rw [sum_toFinsuppGeTwo _ _ (fun j mj ↦ (j - 1) * mj) (fun _ ↦ Nat.mul_zero _),
    sum_toFinsuppGeTwo _ _ (fun _ mj ↦ mj) (fun _ ↦ rfl), hm_sum,
    sum_toFinsuppGeTwo _ _ (fun j mj ↦ j * mj) (fun _ ↦ Nat.mul_zero _),
    prod_toFinsuppGeTwo _ _ (fun _ mj ↦ (mj.factorial : ℝ)) (fun _ ↦ by simp),
    prod_toFinsuppGeTwo _ _ (fun j mj ↦ constC ℓ j ^ mj) (fun _ ↦ pow_zero _)]
  split_ifs with hcond
  · have hsum_j : ∑ j ∈ Finset.Icc 2 (n + 1), j * x.2 j = n + x.1 := by
      have hadd : ∑ j ∈ Finset.Icc 2 (n + 1), j * x.2 j =
          ∑ j ∈ Finset.Icc 2 (n + 1), ((j - 1) * x.2 j + x.2 j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
          rw [← add_one_mul, Nat.sub_add_cancel hj1]
      rw [hadd, Finset.sum_add_distrib, hcond, hm_sum]
    have hcoeff := inv_succ_mul_choose_mul_multinomial n x.1 (Finset.Icc 2 (n + 1)) x.2 hm_sum
    rw [hsum_j, ← mul_assoc, ← mul_assoc, ← hcoeff]
  · rw [mul_zero]

/-! ### Main reversion theorems -/

/-- Exact reversion formula for $\sum_{j \ge 1} C_j X^j$: for all $\ell, p \in \mathbb{N}$, the
$p$-th coefficient of the compositional inverse of `PowerSeries.mk (constC ℓ)` equals
`constD ℓ p`. -/
theorem coeff_substInvOfIsUnit_constC (ℓ p : ℕ) :
    PowerSeries.coeff p
      ((PowerSeries.mk (constC ℓ)).substInvOfIsUnit
        (by simp : IsUnit (PowerSeries.coeff 1 (PowerSeries.mk (constC ℓ))))) =
      constD ℓ p := by
  cases p with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_substInvOfIsUnit,
      constD_zero]
  | succ n =>
    rw [coeff_succ_substInvOfIsUnit_constC_eq_sigma, constD_succ_eq_sigma]
    rfl

/-- Equality of formal power series: the compositional inverse of `PowerSeries.mk (constC ℓ)` is
`PowerSeries.mk (constD ℓ)`. -/
theorem substInvOfIsUnit_constC (ℓ : ℕ) :
    (PowerSeries.mk (constC ℓ)).substInvOfIsUnit
      (by simp : IsUnit (PowerSeries.coeff 1 (PowerSeries.mk (constC ℓ)))) =
      PowerSeries.mk (constD ℓ) := by
  ext p; simp only [coeff_substInvOfIsUnit_constC, coeff_mk]

/-- Normalization $D_1 = 1$ for every $\ell \in \mathbb{N}$. -/
@[simp]
theorem constD_one (ℓ : ℕ) : constD ℓ 1 = 1 := by
  have h := (coeff_substInvOfIsUnit_constC ℓ 1).symm
  have h1 : (by simp : IsUnit (PowerSeries.coeff 1 (PowerSeries.mk (constC ℓ)))).unit = 1 := by
    ext; simp
  rwa [PowerSeries.coeff_one_substInvOfIsUnit, h1, inv_one, Units.val_one] at h

/-- Right compositional inverse identity $(f \circ g)(X) = X$ for $f = \sum_{j \ge 1} C_j X^j$
and $g = \sum_{p \ge 1} D_p X^p$. -/
theorem subst_mk_constC_mk_constD (ℓ : ℕ) :
    (PowerSeries.mk (constC ℓ)).subst (PowerSeries.mk (constD ℓ)) = PowerSeries.X := by
  rw [← substInvOfIsUnit_constC ℓ]
  exact PowerSeries.subst_substInvOfIsUnit_right _ (by simp) _

/-- Left compositional inverse identity $(g \circ f)(X) = X$ for $f = \sum_{j \ge 1} C_j X^j$
and $g = \sum_{p \ge 1} D_p X^p$. -/
theorem subst_mk_constD_mk_constC (ℓ : ℕ) :
    (PowerSeries.mk (constD ℓ)).subst (PowerSeries.mk (constC ℓ)) = PowerSeries.X := by
  rw [← substInvOfIsUnit_constC ℓ]
  exact PowerSeries.subst_substInvOfIsUnit_left _ (by simp) _

end Papers.arxiv_2506_06894
