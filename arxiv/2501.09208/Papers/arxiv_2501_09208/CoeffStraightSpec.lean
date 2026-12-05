module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2501_09208.AdmissibleGeneratingFunctions
public import Papers.arxiv_2501_09208.LagrangeInversion

/-!
# Specialized and Derivative Coefficient Extractions for Straight Shapes (Sections 6–7)

This file formalizes Sections 6 and 7 (Lemmas 15–18) of Christian Krattenthaler's
*Refined enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths*
(`arXiv:2501.09208v2`), together with the derivative bridge connecting Proposition 9 to the
cumulative down-step weight over admissible Motzkin paths used in Theorem 5.

## Main declarations

* `Papers.arxiv_2501_09208.coeff_straight_spec_term2`: Lemma 15, extracting `[z^n]` from the
  second term of the `x = y = α = 1` generating function (6.1).
* `Papers.arxiv_2501_09208.coeff_straight_spec_term3`: repaired Lemma 16 for all `n, t : ℕ`,
  retaining `- zchoose (n - 2) (n - t - 1)` from the algebraic residue substitution along
  `trinomCoord 1`.
* `Papers.arxiv_2501_09208.coeff_straight_spec_term3_printed`: printed Lemma 16 for `2 ≤ n`
  with `- zchoose (n - 2) (t - 1)`.
* `Papers.arxiv_2501_09208.lemma16_printed_counterexample`: explicit counterexample over `ℚ`
  showing that the printed form of Lemma 16 fails at `n = 1, t = 0`.
* `Papers.arxiv_2501_09208.hasDerivAt_coeff_straight_term2`,
  `Papers.arxiv_2501_09208.deriv_coeff_straight_term2`: Lemma 17, evaluating
  `(∂/∂α) [z^n] (α (z M)^(t + 2) / (1 + z M)^2) |_{α = 1}` via genuine real differentiation.
* `Papers.arxiv_2501_09208.hasDerivAt_coeff_straight_term3`,
  `Papers.arxiv_2501_09208.deriv_coeff_straight_term3`: Lemma 18, evaluating
  `(∂/∂α) [z^n] (α z M ((z M)^t - (z / (1 - z))^t) / ((1 + α z M)(1 + z M))) |_{α = 1}`.
* `Papers.arxiv_2501_09208.hasDerivAt_admissibleMotzkinGF_zero_coeff`,
  `Papers.arxiv_2501_09208.deriv_admissibleMotzkinGF_zero_coeff_eq_sum_downCount`,
  `Papers.arxiv_2501_09208.deriv_admissibleMotzkinGF_zero_coeff_eq_add`: Section 7 derivative
  bridge expressing `∑ P : AdmissibleMotzkinPath 0 t n, (P.1.downCount : ℝ)` as the sum of the
  derivatives in Lemmas 17 and 18.

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`):
* Section 6, Lemma 15 (`\TO`): `coeff_straight_spec_term2`.
* Section 6, Lemma 16 (`\TP`): `coeff_straight_spec_term3`, `coeff_straight_spec_term3_printed`,
  `lemma16_printed_counterexample`.
* Section 7, Lemma 17 (`\TQ`): `hasDerivAt_coeff_straight_term2`, `deriv_coeff_straight_term2`.
* Section 7, Lemma 18 (`\TR`): `hasDerivAt_coeff_straight_term3`, `deriv_coeff_straight_term3`.
* Section 7, Proposition 9 derivative reduction (lines 3811–3819):
  `hasDerivAt_admissibleMotzkinGF_zero_coeff`,
  `deriv_admissibleMotzkinGF_zero_coeff_eq_sum_downCount`,
  `deriv_admissibleMotzkinGF_zero_coeff_eq_add`.

## Formalization notes

* Section 6, Lemma 16 (`arXiv:2501.09208v2`, line 3755): the proof obtains
  `-\binom{n - 2}{n - t - 1}` (line 3797) and rewrites it as `-\binom{n - 2}{t - 1}`, which
  requires `n ≥ 2`. At `n = 1, t = 0`, the left-hand side vanishes while the printed right-hand
  side equals `1` (`lemma16_printed_counterexample`). Retaining `-\binom{n - 2}{n - t - 1}` yields
  a formula valid for all `n, t : ℕ` (`coeff_straight_spec_term3`), and the printed statement holds
  for all `2 ≤ n` (`coeff_straight_spec_term3_printed`).
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Laurent-series algebra and residue helpers -/

private theorem single_one_ne_zero {K : Type*} [Field K] :
    (single 1 (1 : K) : K⸨X⸩) ≠ 0 := by
  intro h0; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 1) h0; simp at hc

private theorem single_one_zpow {K : Type*} [Field K] (m : ℤ) :
    (single 1 (1 : K) : K⸨X⸩) ^ m = single m 1 :=
  (RatFunc.single_zpow m).symm

private theorem single_one_pow {K : Type*} [Field K] (k : ℕ) :
    (single 1 (1 : K) : K⸨X⸩) ^ k = single (k : ℤ) 1 := by
  rw [← zpow_natCast, single_one_zpow]

private theorem one_add_C_mul_single_ne_zero {K : Type*} [Field K] (c : K) :
    (1 + HahnSeries.C c * single 1 (1 : K) : K⸨X⸩) ≠ 0 := by
  intro h0; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
  simp [HahnSeries.C_apply, single_mul_single] at hc

private theorem one_add_single_ne_zero {K : Type*} [Field K] :
    (1 + single 1 (1 : K) : K⸨X⸩) ≠ 0 := by
  simpa using one_add_C_mul_single_ne_zero (1 : K)

private theorem trinomDenom_ne_zero {K : Type*} [Field K] (α : K) :
    (1 + single 1 (1 : K) + HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) ≠ 0 := by
  intro h0; have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
  simp [HahnSeries.C_apply, pow_two, single_mul_single] at hc

private theorem coeff_one_add_single_zpow {K : Type*} [Field K] (m k : ℤ) :
    ((1 + single 1 (1 : K) : K⸨X⸩) ^ m).coeff k = (zchoose m k : K) := by
  have h := coeff_one_add_C_mul_X_zpow (1 : K) m k
  simp only [HahnSeries.C_one, one_mul, one_pow, mul_one] at h
  rw [h]; split_ifs with hk
  · rw [zchoose_of_neg hk, Int.cast_zero]
  · rfl

private theorem coeff_one_sub_single_mul_one_add_single_zpow {K : Type*} [Field K] (m k : ℤ) :
    ((1 - single 1 (1 : K) : K⸨X⸩) * (1 + single 1 1) ^ m).coeff k =
      (zchoose m k - zchoose m (k - 1) : K) := by
  rw [sub_mul, one_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
    coeff_one_add_single_zpow, coeff_one_add_single_zpow]

private theorem zpow_mul_self_div_sq {K : Type*} [Field K] {a : K⸨X⸩} (ha : a ≠ 0) (m : ℤ) :
    a ^ m * a / a ^ 2 = a ^ (m - 1) := by
  rw [div_eq_mul_inv, ← zpow_natCast a 2, ← zpow_neg]
  conv_lhs => arg 1; arg 2; rw [← zpow_one a]
  rw [← zpow_add₀ ha, ← zpow_add₀ ha]
  congr 1; omega

private theorem coeff_pow_div_one_add_sq_mul_quad {K : Type*} [Field K] (n k : ℕ) :
    ((single 1 (1 : K) : K⸨X⸩) ^ k / (1 + single 1 1) ^ 2 *
      (1 + HahnSeries.C (1 + 1 : K) * single 1 1 +
        HahnSeries.C (1 : K) * single 1 1 ^ 2) ^ ((n : ℤ) - 1) *
      (1 - HahnSeries.C (1 : K) * single 1 1 ^ 2)).coeff (n : ℤ) =
    (zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - k) -
      zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - k - 1) : K) := by
  let z : K⸨X⸩ := single 1 1
  have h1z : (1 + z : K⸨X⸩) ≠ 0 := one_add_single_ne_zero
  have hquad : (1 + HahnSeries.C (1 + 1 : K) * z + HahnSeries.C (1 : K) * z ^ 2 : K⸨X⸩) =
      (1 + z) ^ 2 := by rw [map_add, HahnSeries.C_one]; ring
  have hsq : (1 - HahnSeries.C (1 : K) * z ^ 2 : K⸨X⸩) = (1 - z) * (1 + z) := by
    rw [HahnSeries.C_one]; ring
  have hpow : ((1 + z) ^ 2) ^ ((n : ℤ) - 1) = (1 + z) ^ (2 * (n : ℤ) - 2) := by
    rw [← zpow_natCast (1 + z) 2, ← zpow_mul]; congr 1; omega
  have hprod : z ^ k / (1 + z) ^ 2 *
      (1 + HahnSeries.C (1 + 1 : K) * z + HahnSeries.C (1 : K) * z ^ 2) ^ ((n : ℤ) - 1) *
      (1 - HahnSeries.C (1 : K) * z ^ 2) =
      single (k : ℤ) 1 * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 3)) := by
    rw [hquad, hpow, hsq, ← single_one_pow k]
    have hcomb := zpow_mul_self_div_sq h1z (2 * (n : ℤ) - 2)
    rw [show 2 * (n : ℤ) - 2 - 1 = 2 * (n : ℤ) - 3 by omega] at hcomb
    calc z ^ k / (1 + z) ^ 2 * (1 + z) ^ (2 * (n : ℤ) - 2) * ((1 - z) * (1 + z))
        = z ^ k * ((1 - z) * ((1 + z) ^ (2 * (n : ℤ) - 2) * (1 + z) / (1 + z) ^ 2)) := by ring
      _ = z ^ k * ((1 - z) * (1 + z) ^ (2 * (n : ℤ) - 3)) := by rw [hcomb]
  change (z ^ k / (1 + z) ^ 2 * _ * _).coeff (n : ℤ) = _
  rw [hprod, HahnSeries.coeff_single_mul, one_mul,
    coeff_one_sub_single_mul_one_add_single_zpow]

private theorem coeff_trinom_residue {K : Type*} [Field K] (α : K) (n t : ℕ) :
    ((single 1 (1 : K) : K⸨X⸩) *
      (single 1 1 / (1 + single 1 1 + HahnSeries.C α * single 1 1 ^ 2)) ^ t *
      (1 + HahnSeries.C (1 + 1 : K) * single 1 1 +
        HahnSeries.C α * single 1 1 ^ 2) ^ ((n : ℤ) - 1) *
      (1 - HahnSeries.C α * single 1 1 ^ 2) /
      ((1 + HahnSeries.C α * single 1 1) * (1 + single 1 1))).coeff (n : ℤ) =
    ((1 + single 1 (1 : K) : K⸨X⸩) ^ ((n : ℤ) - 1) /
      (1 + HahnSeries.C α * single 1 1)).coeff ((n : ℤ) - t - 1) := by
  let z : K⸨X⸩ := single 1 1
  let D : K⸨X⸩ := 1 + z + HahnSeries.C α * z ^ 2
  let Q : K⸨X⸩ := 1 + HahnSeries.C (1 + 1 : K) * z + HahnSeries.C α * z ^ 2
  let v : K⸨X⸩ := ((trinomCoord α).toPowerSeries : K⸨X⸩)
  have hz : z ≠ 0 := single_one_ne_zero
  have hD : D ≠ 0 := trinomDenom_ne_zero α
  have h1z : (1 + z : K⸨X⸩) ≠ 0 := one_add_single_ne_zero
  have h1αz : (1 + HahnSeries.C α * z : K⸨X⸩) ≠ 0 := one_add_C_mul_single_ne_zero α
  have hv : v = z / D := trinomCoord_coe α
  let f : K⸨X⸩ :=
    z ^ ((t : ℤ) - (n : ℤ)) * (1 + z) ^ ((n : ℤ) - 1) / (1 + HahnSeries.C α * z)
  have hf_coeff : f.coeff (-1) =
      ((1 + z) ^ ((n : ℤ) - 1) / (1 + HahnSeries.C α * z)).coeff ((n : ℤ) - t - 1) := by
    have hmul : f = single ((t : ℤ) - (n : ℤ)) 1 *
        ((1 + z) ^ ((n : ℤ) - 1) / (1 + HahnSeries.C α * z)) := by
      simp only [f, z, single_one_zpow]; ring
    rw [hmul, HahnSeries.coeff_single_mul, one_mul,
      show (-1 : ℤ) - ((t : ℤ) - (n : ℤ)) = (n : ℤ) - t - 1 by omega]
  have h1v : 1 + v = Q / D := by
    rw [hv, eq_div_iff hD, add_mul, one_mul, div_mul_cancel₀ _ hD]
    simp only [D, Q, map_add, map_one]; ring
  have h1αv : 1 + HahnSeries.C α * v = (1 + HahnSeries.C α * z) * (1 + z) / D := by
    rw [hv, eq_div_iff hD, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hD]
    simp only [D]; ring
  have hsubst : TauCeti.LaurentSeries.substAlgEquiv (trinomCoord α) f *
      _root_.LaurentSeries.derivative K ((trinomCoord α).toPowerSeries : K⸨X⸩) =
      (z * (z / D) ^ t * Q ^ ((n : ℤ) - 1) * (1 - HahnSeries.C α * z ^ 2) /
        ((1 + HahnSeries.C α * z) * (1 + z))) * single (-(n : ℤ) - 1) 1 := by
    have hmap : TauCeti.LaurentSeries.substAlgEquiv (trinomCoord α) f =
        v ^ ((t : ℤ) - (n : ℤ)) * (1 + v) ^ ((n : ℤ) - 1) / (1 + HahnSeries.C α * v) := by
      simp only [f, z]
      rw [map_div₀, map_mul, map_zpow₀, map_zpow₀, map_add, map_add, map_mul,
        map_one (TauCeti.LaurentSeries.substAlgEquiv (trinomCoord α)), substAlgEquiv_C,
        substAlgEquiv_single_one]
    rw [hmap, derivative_trinomCoord, h1v, h1αv, hv]
    have hpow_zD : (z / D) ^ ((t : ℤ) - (n : ℤ)) = (z / D) ^ t * z ^ (-(n : ℤ)) * D ^ (n : ℤ) := by
      rw [div_zpow, div_pow, zpow_sub₀ hz, zpow_sub₀ hD, zpow_neg]
      simp only [zpow_natCast]
      have hz_n : z ^ n ≠ 0 := pow_ne_zero _ hz
      have hD_n : D ^ n ≠ 0 := pow_ne_zero _ hD
      have hD_t : D ^ t ≠ 0 := pow_ne_zero _ hD
      field_simp [hz_n, hD_n, hD_t]
    have hpow_QD : (Q / D) ^ ((n : ℤ) - 1) = Q ^ ((n : ℤ) - 1) * D ^ (1 - (n : ℤ)) := by
      rw [div_zpow, div_eq_mul_inv, ← zpow_neg, show -((n : ℤ) - 1) = 1 - (n : ℤ) by omega]
    have hD_cancel : D ^ (n : ℤ) * D ^ (1 - (n : ℤ)) * D / D ^ 2 = 1 := by
      rw [← zpow_add₀ hD, show (n : ℤ) + (1 - (n : ℤ)) = 1 by omega, zpow_one,
        show D * D = D ^ 2 by ring, div_self (pow_ne_zero 2 hD)]
    have hzm : z * single (-(n : ℤ) - 1) 1 = z ^ (-(n : ℤ)) := by
      rw [single_one_zpow, show z = single 1 1 from rfl, single_mul_single, one_mul,
        show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by omega]
    rw [hpow_zD, hpow_QD]
    have hden_ne : (1 + HahnSeries.C α * z) * (1 + z) ≠ 0 := mul_ne_zero h1αz h1z
    calc (z / D) ^ t * z ^ (-(n : ℤ)) * D ^ (n : ℤ) *
            (Q ^ ((n : ℤ) - 1) * D ^ (1 - (n : ℤ))) /
            ((1 + HahnSeries.C α * z) * (1 + z) / D) *
            ((1 - HahnSeries.C α * z ^ 2) / D ^ 2)
        = (z / D) ^ t * z ^ (-(n : ℤ)) * Q ^ ((n : ℤ) - 1) * (1 - HahnSeries.C α * z ^ 2) /
            ((1 + HahnSeries.C α * z) * (1 + z)) *
            (D ^ (n : ℤ) * D ^ (1 - (n : ℤ)) * D / D ^ 2) := by field_simp [hD, hden_ne]
      _ = (z / D) ^ t * z ^ (-(n : ℤ)) * Q ^ ((n : ℤ) - 1) * (1 - HahnSeries.C α * z ^ 2) /
            ((1 + HahnSeries.C α * z) * (1 + z)) := by rw [hD_cancel, mul_one]
      _ = (z * (z / D) ^ t * Q ^ ((n : ℤ) - 1) * (1 - HahnSeries.C α * z ^ 2) /
            ((1 + HahnSeries.C α * z) * (1 + z))) * single (-(n : ℤ) - 1) 1 := by
          rw [← hzm]; ring
  have hres :=
    coeff_neg_one_substAlgEquiv_mul_derivative (trinomCoord α) f
  rw [hsubst, HahnSeries.coeff_mul_single, mul_one,
    show (-1 : ℤ) - (-(n : ℤ) - 1) = (n : ℤ) by omega, hf_coeff] at hres
  exact hres

/-! ### Section 6: Coefficient extraction, II (Lemmas 15 and 16) -/

/-- **Lemma 15**: `[z^n]` coefficient of the second term of the `x = y = α = 1` generating
function (6.1) for straight-shape two-rowed set-valued standard tableaux. -/
theorem coeff_straight_spec_term2 {K : Type*} [Field K] (n t : ℕ) :
    ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t + 2) /
      (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2).coeff (n : ℤ) =
      (zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 2) -
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 3) : K) := by
  let g : K⸨X⸩ := single 1 1 ^ (t + 2) / (1 + single 1 1) ^ 2
  have hg_img : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1) g =
      (single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ (t + 2) /
        (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 := by
    simp only [g]
    rw [map_div₀, map_pow, map_pow, map_add,
      map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)),
      motzkinCoord_laurentSubst_single]
  rw [← hg_img, coeff_subst_z_mul_motzkinGF]
  dsimp only [g]
  rw [coeff_pow_div_one_add_sq_mul_quad,
    show (n : ℤ) - ((t + 2 : ℕ) : ℤ) = (n : ℤ) - t - 2 by omega,
    show (n : ℤ) - t - 2 - 1 = (n : ℤ) - t - 3 by omega]

/-- **Lemma 16 (all-`n` repaired form)**: `[z^n]` coefficient of the third term of (6.1),
retaining `- zchoose (n - 2) (n - t - 1)` from the algebraic residue substitution along
`v = z / (1 + z + z^2)`. Valid for all `n, t : ℕ` over any field `K`. -/
theorem coeff_straight_spec_term3 {K : Type*} [Field K] (n t : ℕ) :
    (single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) *
      ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ t -
        (single 1 1 / (1 - single 1 1)) ^ t) /
      (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2).coeff (n : ℤ) =
      (zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 1) -
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 2) -
        zchoose ((n : ℤ) - 2) ((n : ℤ) - t - 1) : K) := by
  let g : K⸨X⸩ := single 1 1 *
    (single 1 1 ^ t - (single 1 1 / (1 + single 1 1 + single 1 1 ^ 2)) ^ t) /
    (1 + single 1 1) ^ 2
  have hg_img : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1) g =
      single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) *
        ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ t -
          (single 1 1 / (1 - single 1 1)) ^ t) /
        (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2 := by
    have hdiv : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)
        (single 1 1 / (1 + single 1 1 + single 1 1 ^ 2)) =
        single 1 1 / (1 - single 1 1) := by
      simpa only [HahnSeries.C_one, one_mul] using
        motzkinCoord_laurentSubst_div_one_sub_x (1 : K) 1 1
    simp only [g]
    rw [map_div₀, map_mul, map_sub, map_pow, map_pow, map_pow, map_add,
      map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : K) 1 1)),
      motzkinCoord_laurentSubst_single, hdiv]
  rw [← hg_img, coeff_subst_z_mul_motzkinGF]
  let Q : K⸨X⸩ := 1 + HahnSeries.C (1 + 1 : K) * single 1 1 + HahnSeries.C (1 : K) * single 1 1 ^ 2
  have h1z : (1 + single 1 (1 : K) : K⸨X⸩) ≠ 0 := one_add_single_ne_zero
  have hsplit : g * Q ^ ((n : ℤ) - 1) * (1 - HahnSeries.C (1 : K) * single 1 1 ^ 2) =
      single 1 1 ^ (t + 1) / (1 + single 1 1) ^ 2 * Q ^ ((n : ℤ) - 1) *
        (1 - HahnSeries.C (1 : K) * single 1 1 ^ 2) -
      single 1 1 * (single 1 1 / (1 + single 1 1 + HahnSeries.C (1 : K) * single 1 1 ^ 2)) ^ t *
        Q ^ ((n : ℤ) - 1) * (1 - HahnSeries.C (1 : K) * single 1 1 ^ 2) /
        ((1 + HahnSeries.C (1 : K) * single 1 1) * (1 + single 1 1)) := by
    simp only [g, HahnSeries.C_one, one_mul, pow_succ']; ring
  rw [hsplit, HahnSeries.coeff_sub]
  have hterm1 : ((single 1 (1 : K) : K⸨X⸩) ^ (t + 1) / (1 + single 1 1) ^ 2 * Q ^ ((n : ℤ) - 1) *
      (1 - HahnSeries.C (1 : K) * single 1 1 ^ 2)).coeff (n : ℤ) =
      (zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 1) -
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 2) : K) := by
    dsimp only [Q]
    rw [coeff_pow_div_one_add_sq_mul_quad,
      show (n : ℤ) - ((t + 1 : ℕ) : ℤ) = (n : ℤ) - t - 1 by omega,
      show (n : ℤ) - t - 1 - 1 = (n : ℤ) - t - 2 by omega]
  have hterm2 : ((single 1 (1 : K) : K⸨X⸩) *
      (single 1 1 / (1 + single 1 1 + HahnSeries.C (1 : K) * single 1 1 ^ 2)) ^ t *
      Q ^ ((n : ℤ) - 1) * (1 - HahnSeries.C (1 : K) * single 1 1 ^ 2) /
      ((1 + HahnSeries.C (1 : K) * single 1 1) * (1 + single 1 1))).coeff (n : ℤ) =
      (zchoose ((n : ℤ) - 2) ((n : ℤ) - t - 1) : K) := by
    rw [coeff_trinom_residue (1 : K) n t]
    have hdiv : (1 + single 1 (1 : K) : K⸨X⸩) ^ ((n : ℤ) - 1) /
        (1 + HahnSeries.C (1 : K) * single 1 1) = (1 + single 1 1) ^ ((n : ℤ) - 2) := by
      rw [HahnSeries.C_one, one_mul, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ h1z,
        show (n : ℤ) - 1 + -1 = (n : ℤ) - 2 by omega]
    rw [hdiv, coeff_one_add_single_zpow]
  rw [hterm1, hterm2]

/-- **Lemma 16 (printed form, `n ≥ 2`)**: when `2 ≤ n`, upper-index symmetry converts
`zchoose (n - 2) (n - t - 1)` to `zchoose (n - 2) (t - 1)`, recovering the printed identity. -/
theorem coeff_straight_spec_term3_printed {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩) *
      ((single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ t -
        (single 1 1 / (1 - single 1 1)) ^ t) /
      (1 + single 1 1 * (motzkinGF (1 : K) 1 1 : K⸨X⸩)) ^ 2).coeff (n : ℤ) =
      (zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 1) -
        zchoose (2 * (n : ℤ) - 3) ((n : ℤ) - t - 2) -
        zchoose ((n : ℤ) - 2) ((t : ℤ) - 1) : K) := by
  rw [coeff_straight_spec_term3 n t,
    zchoose_symm_of_nonneg (show 0 ≤ (n : ℤ) - 2 by omega) (k := (n : ℤ) - t - 1),
    show (n : ℤ) - 2 - ((n : ℤ) - t - 1) = (t : ℤ) - 1 by omega]

/-- **Explicit counterexample for printed Lemma 16 at `n = 1, t = 0`**: over `ℚ`, the left-hand
side equals `0`, whereas the printed right-hand side evaluates to `1 ≠ 0`. -/
theorem lemma16_printed_counterexample :
    (single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) *
      ((single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩)) ^ 0 -
        (single 1 1 / (1 - single 1 1)) ^ 0) /
      (1 + single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩)) ^ 2).coeff (1 : ℤ) = 0 ∧
    (zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - (0 : ℕ) - 1) -
      zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - (0 : ℕ) - 2) -
      zchoose ((1 : ℤ) - 2) (((0 : ℕ) : ℤ) - 1) : ℚ) = 1 ∧
    (single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) *
      ((single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩)) ^ 0 -
        (single 1 1 / (1 - single 1 1)) ^ 0) /
      (1 + single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩)) ^ 2).coeff (1 : ℤ) ≠
    (zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - (0 : ℕ) - 1) -
      zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - (0 : ℕ) - 2) -
      zchoose ((1 : ℤ) - 2) (((0 : ℕ) : ℤ) - 1) : ℚ) := by
  have hlhs :
      (single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩) *
        ((single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩)) ^ 0 -
          (single 1 1 / (1 - single 1 1)) ^ 0) /
        (1 + single 1 1 * (motzkinGF (1 : ℚ) 1 1 : ℚ⸨X⸩)) ^ 2).coeff (1 : ℤ) = 0 := by simp
  have hrhs :
      (zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - (0 : ℕ) - 1) -
        zchoose (2 * (1 : ℤ) - 3) ((1 : ℤ) - (0 : ℕ) - 2) -
        zchoose ((1 : ℤ) - 2) (((0 : ℕ) : ℤ) - 1) : ℚ) = 1 := by
    rw [show (1 : ℤ) - (0 : ℕ) - 1 = 0 by omega, zchoose_zero_right,
      zchoose_of_neg (by omega), zchoose_of_neg (by omega)]
    norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

/-! ### Section 7: Coefficientwise differentiation helpers -/

private theorem coeff_inv_one_add_C_mul_single {K : Type*} [Field K] (α : K) (k : ℤ) :
    ((1 + HahnSeries.C α * single 1 1 : K⸨X⸩)⁻¹).coeff k =
      if k < 0 then 0 else (-α) ^ k.toNat := by
  rw [← zpow_neg_one, coeff_one_add_C_mul_X_zpow]
  split_ifs with hk
  · rfl
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
    have hzc : zchoose (-1 : ℤ) (j : ℤ) = (-1 : ℤ) ^ j := by
      simpa using zchoose_neg_upper 0 j
    rw [Int.toNat_natCast, hzc, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow, neg_one_mul]

private theorem coeff_mul_neg_eq_zero {K : Type*} [Field K] {F G : K⸨X⸩}
    (hF : ∀ r : ℤ, r < 0 → F.coeff r = 0) (hG : ∀ r : ℤ, r < 0 → G.coeff r = 0)
    {r : ℤ} (hr : r < 0) : (F * G).coeff r = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have hij' := Finset.mem_antidiagonal.mp hij
  by_cases h1 : ij.1 < 0
  · rw [hF ij.1 h1, zero_mul]
  · rw [hG ij.2 (by omega), mul_zero]

private theorem coeff_mul_of_nonneg {K : Type*} [Field K] {F G : K⸨X⸩}
    (hF : ∀ r : ℤ, r < 0 → F.coeff r = 0) (hG : ∀ r : ℤ, r < 0 → G.coeff r = 0) (M : ℕ) :
    (F * G).coeff (M : ℤ) =
      ∑ j ∈ Finset.range (M + 1), F.coeff ((M - j : ℕ) : ℤ) * G.coeff (j : ℤ) := by
  let S : K⸨X⸩ := ∑ j ∈ Finset.range (M + 1), single (j : ℤ) (G.coeff (j : ℤ))
  have hS_coeff : ∀ r : ℤ, S.coeff r =
      if 0 ≤ r ∧ r ≤ (M : ℤ) then G.coeff r else 0 := by
    intro r
    simp only [S, HahnSeries.coeff_sum, HahnSeries.coeff_single]
    split_ifs with hr
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hr.1
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; rw [ite_eq_right (by omega)]
      · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      rw [ite_eq_right (by omega)]
  have hmatch : (F * G).coeff (M : ℤ) = (F * S).coeff (M : ℤ) := by
    rw [← sub_eq_zero, ← HahnSeries.coeff_sub, ← mul_sub, HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hij' := Finset.mem_antidiagonal.mp hij
    by_cases h1 : ij.1 < 0
    · rw [hF ij.1 h1, zero_mul]
    · by_cases h2 : ij.2 < 0
      · rw [HahnSeries.coeff_sub, hG ij.2 h2, hS_coeff ij.2, ite_eq_right (by omega),
          sub_zero, mul_zero]
      · rw [HahnSeries.coeff_sub, hS_coeff ij.2, ite_eq_left (by omega), sub_self, mul_zero]
  rw [hmatch, Finset.mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  rw [HahnSeries.coeff_mul_single, show (M : ℤ) - (j : ℤ) = ((M - j : ℕ) : ℤ) by omega]

private theorem coeff_neg_single_div_one_add_sq (r : ℤ) :
    ((-single 1 (1 : ℝ) / (1 + single 1 1) ^ 2 : ℝ⸨X⸩)).coeff r =
      if r < 0 then 0 else (-1 : ℝ) ^ r.toNat * (r.toNat : ℝ) := by
  have hrew : (-single 1 (1 : ℝ) / (1 + single 1 1) ^ 2 : ℝ⸨X⸩) =
      -(single 1 1 * (1 + single 1 1) ^ (-2 : ℤ)) := by
    rw [div_eq_mul_inv, neg_mul, ← zpow_natCast _ 2, ← zpow_neg, Nat.cast_ofNat]
  rw [hrew, HahnSeries.coeff_neg, HahnSeries.coeff_single_mul, one_mul, coeff_one_add_single_zpow]
  split_ifs with hr
  · rw [zchoose_of_neg (by omega), Int.cast_zero, neg_zero]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hr)
    cases j with
    | zero => simp
    | succ k =>
      have hzc : zchoose (-2 : ℤ) (k : ℤ) = (-1 : ℤ) ^ k * ((k + 1 : ℕ) : ℤ) := by
        have h := zchoose_neg_upper 1 k
        rw [show -((1 : ℕ) + 1 : ℤ) = -2 by omega, show 1 + k = k + 1 by omega,
          Nat.choose_succ_self_right] at h
        exact h
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, hzc, Int.toNat_natCast]
      push_cast; rw [pow_succ']; ring

private theorem hasDerivAt_coeff_div_one_add_C_mul_single
    {F : ℝ → ℝ⸨X⸩} {F' : ℝ⸨X⸩}
    (hF_neg : ∀ α : ℝ, ∀ r : ℤ, r < 0 → (F α).coeff r = 0)
    (hF'_neg : ∀ r : ℤ, r < 0 → F'.coeff r = 0)
    (hF_deriv : ∀ r : ℤ, HasDerivAt (fun α : ℝ ↦ (F α).coeff r) (F'.coeff r) 1)
    (r : ℤ) :
    HasDerivAt (fun α : ℝ ↦ (F α / (1 + HahnSeries.C α * single 1 1)).coeff r)
      ((F' / (1 + single 1 1) - F 1 * single 1 1 / (1 + single 1 1) ^ 2).coeff r) 1 := by
  have hinv_neg : ∀ α : ℝ, ∀ s : ℤ, s < 0 →
      ((1 + HahnSeries.C α * single 1 1 : ℝ⸨X⸩)⁻¹).coeff s = 0 := fun α s hs ↦ by
    rw [coeff_inv_one_add_C_mul_single, ite_eq_left hs]
  have hneg_sq : ∀ s : ℤ, s < 0 →
      ((-single 1 (1 : ℝ) / (1 + single 1 1) ^ 2 : ℝ⸨X⸩)).coeff s = 0 := fun s hs ↦ by
    rw [coeff_neg_single_div_one_add_sq, ite_eq_left hs]
  have hrhs_eq : (F' / (1 + single 1 1) - F 1 * single 1 1 / (1 + single 1 1) ^ 2 : ℝ⸨X⸩) =
      F' * (1 + HahnSeries.C (1 : ℝ) * single 1 1)⁻¹ +
        F 1 * (-single 1 1 / (1 + single 1 1) ^ 2) := by
    rw [HahnSeries.C_one, one_mul, div_eq_mul_inv]; ring
  rcases lt_or_ge r 0 with hr | hr
  · have hfun : (fun α : ℝ ↦ (F α / (1 + HahnSeries.C α * single 1 1)).coeff r) = fun _ ↦ 0 := by
      ext α; rw [div_eq_mul_inv]; exact coeff_mul_neg_eq_zero (hF_neg α) (hinv_neg α) hr
    have hrhs0 :
        (F' / (1 + single 1 1) - F 1 * single 1 1 / (1 + single 1 1) ^ 2).coeff r = 0 := by
      rw [hrhs_eq, HahnSeries.coeff_add, coeff_mul_neg_eq_zero hF'_neg (hinv_neg 1) hr,
        coeff_mul_neg_eq_zero (hF_neg 1) hneg_sq hr, add_zero]
    rw [hfun, hrhs0]; exact hasDerivAt_const 1 (0 : ℝ)
  · obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    have hfun : (fun α : ℝ ↦ (F α / (1 + HahnSeries.C α * single 1 1)).coeff (M : ℤ)) =
        fun α : ℝ ↦ ∑ j ∈ Finset.range (M + 1),
          (F α).coeff ((M - j : ℕ) : ℤ) * (-α) ^ j := by
      ext α
      rw [div_eq_mul_inv, coeff_mul_of_nonneg (hF_neg α) (hinv_neg α) M]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeff_inv_one_add_C_mul_single, ite_eq_right (by omega), Int.toNat_natCast]
    have hterm_deriv : ∀ j ∈ Finset.range (M + 1),
        HasDerivAt (fun α : ℝ ↦ (F α).coeff ((M - j : ℕ) : ℤ) * (-α) ^ j)
          (F'.coeff ((M - j : ℕ) : ℤ) * (-1 : ℝ) ^ j +
            (F 1).coeff ((M - j : ℕ) : ℤ) * ((-1 : ℝ) ^ j * (j : ℝ))) 1 := by
      intro j _
      have hpow : HasDerivAt (fun α : ℝ ↦ (-α) ^ j) ((-1 : ℝ) ^ j * (j : ℝ)) 1 := by
        have h1 : HasDerivAt (fun α : ℝ ↦ (-1 : ℝ) ^ j * α ^ j)
            ((-1 : ℝ) ^ j * ((j : ℝ) * (1 : ℝ) ^ (j - 1))) 1 :=
          (hasDerivAt_pow j (1 : ℝ)).const_mul ((-1 : ℝ) ^ j)
        have hfun_eq : (fun α : ℝ ↦ (-1 : ℝ) ^ j * α ^ j) = fun α : ℝ ↦ (-α) ^ j := by
          ext α; rw [← mul_pow, neg_one_mul]
        rw [hfun_eq, one_pow, mul_one] at h1
        exact h1
      simpa using (hF_deriv ((M - j : ℕ) : ℤ)).fun_mul hpow
    have hsum := HasDerivAt.fun_sum hterm_deriv
    have hrhs_val : (∑ j ∈ Finset.range (M + 1),
        (F'.coeff ((M - j : ℕ) : ℤ) * (-1 : ℝ) ^ j +
          (F 1).coeff ((M - j : ℕ) : ℤ) * ((-1 : ℝ) ^ j * (j : ℝ)))) =
        (F' / (1 + single 1 1) - F 1 * single 1 1 / (1 + single 1 1) ^ 2).coeff (M : ℤ) := by
      rw [hrhs_eq, HahnSeries.coeff_add, Finset.sum_add_distrib,
        coeff_mul_of_nonneg hF'_neg (hinv_neg 1) M,
        coeff_mul_of_nonneg (hF_neg 1) hneg_sq M]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_inv_one_add_C_mul_single, ite_eq_right (by omega), Int.toNat_natCast]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [coeff_neg_single_div_one_add_sq, ite_eq_right (by omega), Int.toNat_natCast]
    rw [hfun, ← hrhs_val]; exact hsum

private theorem hasDerivAt_sub_one_pow_mul (k : ℕ) {h : ℝ → ℝ} {h' : ℝ}
    (hh : HasDerivAt h h' 1) :
    HasDerivAt (fun α : ℝ ↦ (α - 1) ^ k * h α)
      (if k = 0 then h' else if k = 1 then h 1 else 0) 1 := by
  cases k with
  | zero => simpa using hh
  | succ k' =>
    cases k' with
    | zero =>
      have h1 : HasDerivAt (fun α : ℝ ↦ α - 1) 1 1 := (hasDerivAt_id (1 : ℝ)).sub_const 1
      simpa using h1.fun_mul hh
    | succ k'' =>
      have hsub : HasDerivAt (fun α : ℝ ↦ α - 1) 1 1 := (hasDerivAt_id (1 : ℝ)).sub_const 1
      have hpow0 : HasDerivAt (fun α : ℝ ↦ (α - 1) ^ (k'' + 2)) 0 1 := by
        simpa [sub_self, zero_pow (Nat.succ_ne_zero k'')] using hsub.fun_pow (k'' + 2)
      simpa [sub_self, zero_pow (Nat.succ_ne_zero (k'' + 1))] using hpow0.fun_mul hh

private noncomputable def coreSeries (m : ℕ) (α : ℝ) : ℝ⸨X⸩ :=
  HahnSeries.C α *
    (1 + HahnSeries.C (1 + 1 : ℝ) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ m *
    (1 - HahnSeries.C α * single 1 1 ^ 2)

private noncomputable def coreSeriesDeriv (m : ℕ) : ℝ⸨X⸩ :=
  HahnSeries.C (m : ℝ) * single 1 1 ^ 2 * (1 + single 1 1) ^ (2 * (m : ℤ) - 2) *
      (1 - single 1 1 ^ 2) +
    (1 + single 1 1) ^ (2 * (m : ℤ)) * (1 - HahnSeries.C (2 : ℝ) * single 1 1 ^ 2)

private theorem coreSeries_at_one (m : ℕ) :
    coreSeries m 1 = (1 + single 1 1) ^ (2 * (m : ℤ)) * (1 - single 1 1 ^ 2) := by
  simp only [coreSeries, HahnSeries.C_one, one_mul, map_add]
  have h1 : (1 + (1 + 1) * single 1 (1 : ℝ) + single 1 1 ^ 2 : ℝ⸨X⸩) = (1 + single 1 1) ^ 2 := by
    ring
  rw [h1, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]

private theorem coreSeriesDeriv_eq_factored (m : ℕ) :
    coreSeriesDeriv m =
      (1 + single 1 1) ^ (2 * (m : ℤ) - 1) *
        (1 + single 1 1 + HahnSeries.C ((m : ℝ) - 2) * single 1 1 ^ 2 -
          HahnSeries.C ((m : ℝ) + 2) * single 1 1 ^ 3) := by
  let z : ℝ⸨X⸩ := single 1 1
  let u : ℝ⸨X⸩ := 1 + z
  have hu : u ≠ 0 := one_add_single_ne_zero
  have hu2 : u ^ (2 * (m : ℤ)) = u ^ (2 * (m : ℤ) - 2) * u ^ 2 := by
    rw [← zpow_natCast u 2, ← zpow_add₀ hu, show 2 * (m : ℤ) - 2 + (2 : ℕ) = 2 * (m : ℤ) by omega]
  have hu1 : u ^ (2 * (m : ℤ) - 1) = u ^ (2 * (m : ℤ) - 2) * u := by
    conv_rhs => rhs; rw [← zpow_one u]
    rw [← zpow_add₀ hu, show 2 * (m : ℤ) - 2 + 1 = 2 * (m : ℤ) - 1 by omega]
  change HahnSeries.C (m : ℝ) * z ^ 2 * u ^ (2 * (m : ℤ) - 2) * (1 - z ^ 2) +
      u ^ (2 * (m : ℤ)) * (1 - HahnSeries.C (2 : ℝ) * z ^ 2) =
    u ^ (2 * (m : ℤ) - 1) *
      (1 + z + HahnSeries.C ((m : ℝ) - 2) * z ^ 2 - HahnSeries.C ((m : ℝ) + 2) * z ^ 3)
  rw [hu2, hu1, map_sub, map_add, map_ofNat]
  have hpoly : HahnSeries.C (m : ℝ) * z ^ 2 * (1 - z ^ 2) + u ^ 2 * (1 - 2 * z ^ 2) =
      u * (1 + z + (HahnSeries.C (m : ℝ) - 2) * z ^ 2 - (HahnSeries.C (m : ℝ) + 2) * z ^ 3) := by
    simp only [u]; ring
  calc HahnSeries.C (m : ℝ) * z ^ 2 * u ^ (2 * (m : ℤ) - 2) * (1 - z ^ 2) +
        u ^ (2 * (m : ℤ) - 2) * u ^ 2 * (1 - 2 * z ^ 2)
      = u ^ (2 * (m : ℤ) - 2) *
          (HahnSeries.C (m : ℝ) * z ^ 2 * (1 - z ^ 2) + u ^ 2 * (1 - 2 * z ^ 2)) := by ring
    _ = u ^ (2 * (m : ℤ) - 2) *
          (u * (1 + z + (HahnSeries.C (m : ℝ) - 2) * z ^ 2 -
            (HahnSeries.C (m : ℝ) + 2) * z ^ 3)) := by rw [hpoly]
    _ = _ := by ring

private theorem coeff_coreSeries_eq_sum (m : ℕ) (W : ℝ⸨X⸩) (α : ℝ) (r : ℤ) :
    (coreSeries m α * W).coeff r =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (α - 1) ^ k *
          (α * (single 1 1 ^ (2 * k) * (1 + single 1 1) ^ (2 * (m - k)) * W).coeff r -
            α ^ 2 * (single 1 1 ^ (2 * k + 2) * (1 + single 1 1) ^ (2 * (m - k)) * W).coeff r) := by
  have hquad : (1 + HahnSeries.C (1 + 1 : ℝ) * single 1 1 +
      HahnSeries.C α * single 1 1 ^ 2 : ℝ⸨X⸩) =
      HahnSeries.C (α - 1) * single 1 1 ^ 2 + (1 + single 1 1) ^ 2 := by
    rw [map_add, map_sub, HahnSeries.C_one]; ring
  have hexp : coreSeries m α * W =
      ∑ k ∈ Finset.range (m + 1),
        (HahnSeries.C ((m.choose k : ℝ) * (α - 1) ^ k * α) *
            (single 1 1 ^ (2 * k) * (1 + single 1 1) ^ (2 * (m - k)) * W) -
          HahnSeries.C ((m.choose k : ℝ) * (α - 1) ^ k * α ^ 2) *
            (single 1 1 ^ (2 * k + 2) * (1 + single 1 1) ^ (2 * (m - k)) * W)) := by
    rw [coreSeries, hquad, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, ← map_pow HahnSeries.C,
      show ((m.choose k : ℕ) : ℝ⸨X⸩) = HahnSeries.C (m.choose k : ℝ) by
        rw [← map_natCast HahnSeries.C]]
    simp only [map_mul, map_pow, pow_add, pow_two]; ring
  rw [hexp, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul]; ring

private theorem hasDerivAt_coeff_coreSeries_mul (m : ℕ) (W : ℝ⸨X⸩) (r : ℤ) :
    HasDerivAt (fun α : ℝ ↦ (coreSeries m α * W).coeff r) ((coreSeriesDeriv m * W).coeff r) 1 := by
  let A : ℕ → ℝ := fun k ↦
    ((single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * k) * (1 + single 1 1) ^ (2 * (m - k)) * W).coeff r
  let B : ℕ → ℝ := fun k ↦
    ((single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * k + 2) * (1 + single 1 1) ^ (2 * (m - k)) * W).coeff r
  have hfun : (fun α : ℝ ↦ (coreSeries m α * W).coeff r) =
      fun α : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * ((α - 1) ^ k * (α * A k - α ^ 2 * B k)) := by
    ext α; rw [coeff_coreSeries_eq_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm : ∀ k ∈ Finset.range (m + 1),
      HasDerivAt (fun α : ℝ ↦ (m.choose k : ℝ) * ((α - 1) ^ k * (α * A k - α ^ 2 * B k)))
        ((m.choose k : ℝ) * (if k = 0 then A k - 2 * B k else if k = 1 then A k - B k else 0))
        1 := by
    intro k _
    have hh : HasDerivAt (fun α : ℝ ↦ α * A k - α ^ 2 * B k) (A k - 2 * B k) 1 := by
      have h1 : HasDerivAt (fun α : ℝ ↦ α * A k) (1 * A k) 1 :=
        (hasDerivAt_id (1 : ℝ)).mul_const (A k)
      have h2 : HasDerivAt (fun α : ℝ ↦ α ^ 2 * B k) (((2 : ℕ) : ℝ) * (1 : ℝ) ^ 1 * B k) 1 :=
        (hasDerivAt_pow 2 (1 : ℝ)).mul_const (B k)
      simpa using h1.fun_sub h2
    simpa [one_mul, one_pow] using (hasDerivAt_sub_one_pow_mul k hh).const_mul (m.choose k : ℝ)
  have hsum := HasDerivAt.fun_sum hterm
  have hrhs_eq : (∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * (if k = 0 then A k - 2 * B k else if k = 1 then A k - B k else 0)) =
      (coreSeriesDeriv m * W).coeff r := by
    cases m with
    | zero =>
      simp only [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, ↓reduceIte,
        coreSeriesDeriv, Nat.cast_zero, HahnSeries.C_zero, zero_mul, zero_add, zpow_zero,
        A, B, mul_zero, Nat.sub_zero, pow_zero, mul_one]
      rw [show ((1 - HahnSeries.C (2 : ℝ) * single 1 1 ^ 2) * W : ℝ⸨X⸩) =
            W - HahnSeries.C (2 : ℝ) * (single 1 1 ^ 2 * W) by ring,
        HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    | succ m' =>
      have hrange : (∑ k ∈ Finset.range (m' + 2),
          ((m' + 1).choose k : ℝ) *
            (if k = 0 then A k - 2 * B k else if k = 1 then A k - B k else 0)) =
          (A 0 - 2 * B 0) + ((m' + 1 : ℕ) : ℝ) * (A 1 - B 1) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
        rw [Finset.sum_eq_zero (fun x _ ↦ by simp), zero_add, zero_add, Nat.choose_one_right,
          add_comm]
      rw [hrange]
      have h0 : A 0 - 2 * B 0 =
          ((1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * ((m' + 1 : ℕ) : ℤ)) *
            (1 - HahnSeries.C (2 : ℝ) * single 1 1 ^ 2) * W).coeff r := by
        simp only [A, B, mul_zero, pow_zero, one_mul, Nat.sub_zero, zero_add]
        rw [show (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * ((m' + 1 : ℕ) : ℤ)) =
              (1 + single 1 1) ^ (2 * (m' + 1)) by
            rw [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]]
        rw [show (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * (m' + 1)) *
              (1 - HahnSeries.C (2 : ℝ) * single 1 1 ^ 2) * W =
            (1 + single 1 1) ^ (2 * (m' + 1)) * W -
              HahnSeries.C (2 : ℝ) * (single 1 1 ^ 2 * (1 + single 1 1) ^ (2 * (m' + 1)) * W) by
          ring, HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
      have h1 : ((m' + 1 : ℕ) : ℝ) * (A 1 - B 1) =
          (HahnSeries.C ((m' + 1 : ℕ) : ℝ) * single 1 1 ^ 2 *
            (1 + single 1 1) ^ (2 * ((m' + 1 : ℕ) : ℤ) - 2) *
            (1 - single 1 1 ^ 2) * W).coeff r := by
        simp only [A, B, mul_one, Nat.add_sub_cancel]
        rw [show (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * ((m' + 1 : ℕ) : ℤ) - 2) =
              (1 + single 1 1) ^ (2 * m') by rw [← zpow_natCast]; congr 1; omega]
        rw [show HahnSeries.C ((m' + 1 : ℕ) : ℝ) * single 1 1 ^ 2 *
              (1 + single 1 1) ^ (2 * m') * (1 - single 1 1 ^ 2) * W =
            HahnSeries.C ((m' + 1 : ℕ) : ℝ) *
              (single 1 1 ^ 2 * (1 + single 1 1) ^ (2 * m') * W -
                single 1 1 ^ (2 + 2) * (1 + single 1 1) ^ (2 * m') * W) by rw [pow_add]; ring,
          HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_sub]
      rw [h0, h1, coreSeriesDeriv, add_mul, HahnSeries.coeff_add, add_comm]
  rw [hfun, ← hrhs_eq]; exact hsum

private theorem coeff_one_add_single_zpow_neg_eq_zero (k : ℤ) {r : ℤ} (hr : r < 0) :
    ((1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ k).coeff r = 0 := by
  rw [coeff_one_add_single_zpow, zchoose_of_neg hr, Int.cast_zero]

private theorem coeff_coreSeries_div_one_add_neg_eq_zero (m : ℕ) (α : ℝ) {r : ℤ} (hr : r < 0) :
    (coreSeries m α / (1 + single 1 1)).coeff r = 0 := by
  have hps : coreSeries m α / (1 + single 1 1) =
      (((PowerSeries.C α *
        (1 + PowerSeries.C (1 + 1 : ℝ) * PowerSeries.X +
          PowerSeries.C α * PowerSeries.X ^ 2) ^ m *
        (1 - PowerSeries.C α * PowerSeries.X ^ 2) : ℝ⟦X⟧) : ℝ⸨X⸩) *
      (1 + single 1 1) ^ (-1 : ℤ)) := by
    simp only [coreSeries, div_eq_mul_inv, zpow_neg_one, map_mul, map_pow, map_add, map_sub,
      map_one, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C]
  rw [hps]
  exact coeff_mul_neg_eq_zero (fun _ hs ↦ coeff_coe_neg_eq_zero hs)
    (fun _ hs ↦ coeff_one_add_single_zpow_neg_eq_zero (-1) hs) hr

private theorem coeff_coreSeriesDeriv_div_one_add_neg_eq_zero (m : ℕ) {r : ℤ} (hr : r < 0) :
    (coreSeriesDeriv m / (1 + single 1 1)).coeff r = 0 := by
  rw [coreSeriesDeriv_eq_factored]
  have h1z : (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ≠ 0 := one_add_single_ne_zero
  have hpow : (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * (m : ℤ) - 1) / (1 + single 1 1) =
      (1 + single 1 1) ^ (2 * (m : ℤ) - 2) := by
    rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ h1z]; congr 1; omega
  have hrew : (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * (m : ℤ) - 1) *
      (1 + single 1 1 + HahnSeries.C ((m : ℝ) - 2) * single 1 1 ^ 2 -
        HahnSeries.C ((m : ℝ) + 2) * single 1 1 ^ 3) / (1 + single 1 1) =
      (1 + single 1 1) ^ (2 * (m : ℤ) - 2) *
        (((1 + PowerSeries.X + PowerSeries.C ((m : ℝ) - 2) * PowerSeries.X ^ 2 -
          PowerSeries.C ((m : ℝ) + 2) * PowerSeries.X ^ 3 : ℝ⟦X⟧) : ℝ⸨X⸩)) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_one, PowerSeries.coe_X,
      HahnSeries.ofPowerSeries_C]
    rw [mul_div_right_comm, hpow]
  rw [hrew]
  exact coeff_mul_neg_eq_zero (fun _ hs ↦ coeff_one_add_single_zpow_neg_eq_zero _ hs)
    (fun _ hs ↦ coeff_coe_neg_eq_zero hs) hr

/-! ### Section 7: Coefficient extraction, III (Lemmas 17 and 18) -/

/-- **Lemma 17 (`HasDerivAt` form)**: derivative with respect to `α` at `α = 1` of the `z^n`
coefficient of the second term of Proposition 9 at `x = y = 1`. -/
theorem hasDerivAt_coeff_straight_term2 (n t : ℕ) :
    HasDerivAt (fun α : ℝ ↦
      (HahnSeries.C α * (single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ (t + 2) /
        (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ 2).coeff (n : ℤ))
      ((zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 2) : ℝ) +
        (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 3) : ℝ) +
        ((n : ℝ) - 3) * (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 4) : ℝ) -
        ((n : ℝ) + 1) * (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 5) : ℝ)) 1 := by
  cases n with
  | zero =>
    have hfun : (fun α : ℝ ↦
        (HahnSeries.C α * (single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ (t + 2) /
          (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ 2).coeff (0 : ℤ)) =
        fun _ ↦ 0 := by
      ext α
      have h1 : (invOneAddCXM (1 : ℝ) 1 1 α : ℝ⸨X⸩) =
          1 / (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) := by
        simpa [HahnSeries.C_one, one_mul, mul_assoc] using invOneAddCXM_coe (1 : ℝ) 1 1 α
      have hps : HahnSeries.C α * (single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ (t + 2) /
            (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ 2 =
          ((PowerSeries.X ^ (t + 2) *
            (PowerSeries.C α * motzkinGF (1 : ℝ) 1 α ^ (t + 2) *
              invOneAddCXM (1 : ℝ) 1 1 α ^ 2) : ℝ⟦X⟧) : ℝ⸨X⸩) := by
        simp only [map_mul, map_pow, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C, h1, mul_pow,
          inv_pow, div_eq_mul_inv]
        ring
      rw [hps]; exact coeff_coe_X_pow_mul_eq_zero (by omega : 0 < t + 2) _
    rw [Nat.cast_zero, hfun, zchoose_of_neg (by omega), zchoose_of_neg (by omega),
      zchoose_of_neg (by omega), zchoose_of_neg (by omega)]
    simpa using hasDerivAt_const (1 : ℝ) (0 : ℝ)
  | succ m =>
    have hfun : (fun α : ℝ ↦
        (HahnSeries.C α * (single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ (t + 2) /
          (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ 2).coeff ((m + 1 : ℕ) : ℤ)) =
        fun α : ℝ ↦ (coreSeries m α * (1 + single 1 1) ^ (-2 : ℤ)).coeff
          (((m + 1 : ℕ) : ℤ) - t - 2) := by
      ext α
      let g : ℝ⸨X⸩ := HahnSeries.C α * single 1 1 ^ (t + 2) / (1 + single 1 1) ^ 2
      have hg_img : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : ℝ) 1 α) g =
          HahnSeries.C α * (single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ (t + 2) /
            (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ 2 := by
        simp only [g]
        rw [map_div₀, map_mul, map_pow, map_pow, map_add,
          map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : ℝ) 1 α)),
          substAlgEquiv_C, motzkinCoord_laurentSubst_single]
      rw [← hg_img, coeff_subst_z_mul_motzkinGF]
      have hrew : g * (1 + HahnSeries.C (1 + 1 : ℝ) * single 1 1 +
            HahnSeries.C α * single 1 1 ^ 2) ^ (((m + 1 : ℕ) : ℤ) - 1) *
            (1 - HahnSeries.C α * single 1 1 ^ 2) =
          single ((t + 2 : ℕ) : ℤ) 1 * (coreSeries m α * (1 + single 1 1) ^ (-2 : ℤ)) := by
        simp only [g, coreSeries]
        rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast,
          ← single_one_pow (t + 2), show (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (-2 : ℤ) =
            ((1 + single 1 1) ^ 2)⁻¹ by rw [← zpow_natCast _ 2, zpow_neg, Nat.cast_ofNat],
          div_eq_mul_inv]
        ring
      rw [hrew, HahnSeries.coeff_single_mul, one_mul,
        show ((m + 1 : ℕ) : ℤ) - ((t + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - t - 2 by omega]
    have hderiv := hasDerivAt_coeff_coreSeries_mul m ((1 + single 1 1) ^ (-2 : ℤ))
      (((m + 1 : ℕ) : ℤ) - t - 2)
    have h1z : (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ≠ 0 := one_add_single_ne_zero
    have hval : (coreSeriesDeriv m * (1 + single 1 1) ^ (-2 : ℤ)).coeff
        (((m + 1 : ℕ) : ℤ) - t - 2) =
        (zchoose (2 * ((m + 1 : ℕ) : ℤ) - 5) (((m + 1 : ℕ) : ℤ) - t - 2) : ℝ) +
          (zchoose (2 * ((m + 1 : ℕ) : ℤ) - 5) (((m + 1 : ℕ) : ℤ) - t - 3) : ℝ) +
          (((m + 1 : ℕ) : ℝ) - 3) *
            (zchoose (2 * ((m + 1 : ℕ) : ℤ) - 5) (((m + 1 : ℕ) : ℤ) - t - 4) : ℝ) -
          (((m + 1 : ℕ) : ℝ) + 1) *
            (zchoose (2 * ((m + 1 : ℕ) : ℤ) - 5) (((m + 1 : ℕ) : ℤ) - t - 5) : ℝ) := by
      let e : ℤ := 2 * ((m + 1 : ℕ) : ℤ) - 5
      let k : ℤ := ((m + 1 : ℕ) : ℤ) - t - 2
      have hpow : (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * (m : ℤ) - 1) *
          (1 + single 1 1) ^ (-2 : ℤ) = (1 + single 1 1) ^ e := by
        rw [← zpow_add₀ h1z]; congr 1; omega
      have hfac : coreSeriesDeriv m * (1 + single 1 1) ^ (-2 : ℤ) =
          (1 + single 1 1) ^ e +
            single 1 1 * (1 + single 1 1) ^ e +
            HahnSeries.C ((m : ℝ) - 2) * (single 2 1 * (1 + single 1 1) ^ e) -
            HahnSeries.C ((m : ℝ) + 2) * (single 3 1 * (1 + single 1 1) ^ e) := by
        rw [coreSeriesDeriv_eq_factored,
          show (single 2 (1 : ℝ) : ℝ⸨X⸩) = single 1 1 ^ 2 by rw [single_one_pow]; rfl,
          show (single 3 (1 : ℝ) : ℝ⸨X⸩) = single 1 1 ^ 3 by rw [single_one_pow]; rfl, ← hpow]
        ring
      rw [hfac, HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_add,
        HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
        HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
        one_mul, one_mul, one_mul,
        coeff_one_add_single_zpow, coeff_one_add_single_zpow,
        coeff_one_add_single_zpow, coeff_one_add_single_zpow,
        show k - 1 = ((m + 1 : ℕ) : ℤ) - t - 3 by omega,
        show k - 2 = ((m + 1 : ℕ) : ℤ) - t - 4 by omega,
        show k - 3 = ((m + 1 : ℕ) : ℤ) - t - 5 by omega]
      dsimp only [e]; push_cast; ring
    rw [hfun, ← hval]; exact hderiv

/-- **Lemma 17**: derivative with respect to `α` at `α = 1` of the `z^n` coefficient of the second
term of Proposition 9 at `x = y = 1`. -/
theorem deriv_coeff_straight_term2 (n t : ℕ) :
    deriv (fun α : ℝ ↦
      (HahnSeries.C α * (single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ (t + 2) /
        (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ 2).coeff (n : ℤ)) 1 =
      (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 2) : ℝ) +
        (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 3) : ℝ) +
        ((n : ℝ) - 3) * (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 4) : ℝ) -
        ((n : ℝ) + 1) * (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 5) : ℝ) :=
  (hasDerivAt_coeff_straight_term2 n t).deriv

/-- **Lemma 18 (`HasDerivAt` form)**: derivative with respect to `α` at `α = 1` of the `z^n`
coefficient of the third term of Proposition 9 at `x = y = 1`. -/
theorem hasDerivAt_coeff_straight_term3 (n t : ℕ) :
    HasDerivAt (fun α : ℝ ↦
      (HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩) *
        ((single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ t -
          (single 1 1 / (1 - single 1 1)) ^ t) /
        ((1 + HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) *
          (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)))).coeff (n : ℤ))
      ((zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 1) : ℝ) +
        ((n : ℝ) - 3) * (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 3) : ℝ) -
        (n : ℝ) * (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 4) : ℝ) -
        (zchoose ((n : ℤ) - 3) ((n : ℤ) - t - 1) : ℝ)) 1 := by
  cases n with
  | zero =>
    have hfun : (fun α : ℝ ↦
        (HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩) *
          ((single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ t -
            (single 1 1 / (1 - single 1 1)) ^ t) /
          ((1 + HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) *
            (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)))).coeff (0 : ℤ)) =
        fun _ ↦ 0 := by
      ext α
      have h1 : (invOneAddCXM (1 : ℝ) 1 1 α : ℝ⸨X⸩) =
          1 / (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) := by
        simpa [HahnSeries.C_one, one_mul, mul_assoc] using invOneAddCXM_coe (1 : ℝ) 1 1 α
      have h2 : (invOneAddCXM α 1 1 α : ℝ⸨X⸩) =
          1 / (1 + HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) := by
        simpa [mul_assoc] using invOneAddCXM_coe α 1 1 α
      have h3 : (invOneSubCX (1 : ℝ) : ℝ⸨X⸩) = 1 / (1 - single 1 1) := by
        simpa [HahnSeries.C_one, one_mul] using invOneSubCX_coe (1 : ℝ)
      have hps : HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩) *
            ((single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ t -
              (single 1 1 / (1 - single 1 1)) ^ t) /
            ((1 + HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) *
              (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩))) =
          ((PowerSeries.X ^ 1 *
            (PowerSeries.C α * motzkinGF (1 : ℝ) 1 α *
              ((PowerSeries.X * motzkinGF (1 : ℝ) 1 α) ^ t -
                (PowerSeries.X * invOneSubCX (1 : ℝ)) ^ t) *
              invOneAddCXM α 1 1 α * invOneAddCXM (1 : ℝ) 1 1 α) : ℝ⟦X⟧) : ℝ⸨X⸩) := by
        simp only [map_mul, map_sub, map_pow, PowerSeries.coe_X, HahnSeries.ofPowerSeries_C,
          h1, h2, h3, pow_one, div_eq_mul_inv, mul_inv_rev]
        ring
      rw [hps]; exact coeff_coe_X_pow_mul_eq_zero (by omega : 0 < 1) _
    rw [Nat.cast_zero, hfun, zchoose_of_neg (by omega), zchoose_of_neg (by omega),
      zchoose_of_neg (by omega), zchoose_of_neg (by omega)]
    simpa using hasDerivAt_const (1 : ℝ) (0 : ℝ)
  | succ m =>
    let k : ℤ := ((m + 1 : ℕ) : ℤ) - t - 1
    let e : ℤ := 2 * ((m + 1 : ℕ) : ℤ) - 5
    have hfun : (fun α : ℝ ↦
        (HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩) *
          ((single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ t -
            (single 1 1 / (1 - single 1 1)) ^ t) /
          ((1 + HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) *
            (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)))).coeff ((m + 1 : ℕ) : ℤ)) =
        fun α : ℝ ↦
          ((coreSeries m α / (1 + single 1 1)) / (1 + HahnSeries.C α * single 1 1)).coeff k -
          (((HahnSeries.C α * (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m) /
            (1 + HahnSeries.C α * single 1 1)) : ℝ⸨X⸩).coeff k := by
      ext α
      let g : ℝ⸨X⸩ := HahnSeries.C α * single 1 1 *
        (single 1 1 ^ t -
          (single 1 1 / (1 + single 1 1 + HahnSeries.C α * single 1 1 ^ 2)) ^ t) /
        ((1 + HahnSeries.C α * single 1 1) * (1 + single 1 1))
      have hg_img : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : ℝ) 1 α) g =
          HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩) *
            ((single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ t -
              (single 1 1 / (1 - single 1 1)) ^ t) /
            ((1 + HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) *
              (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩))) := by
        have hdiv : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : ℝ) 1 α)
            (single 1 1 / (1 + single 1 1 + HahnSeries.C α * single 1 1 ^ 2)) =
            single 1 1 / (1 - single 1 1) := by
          simpa only [HahnSeries.C_one, one_mul] using
            motzkinCoord_laurentSubst_div_one_sub_x (1 : ℝ) 1 α
        simp only [g]
        rw [map_div₀, map_mul, map_mul, map_mul, map_sub, map_pow, map_pow, map_add, map_add,
          map_mul, map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord (1 : ℝ) 1 α)),
          substAlgEquiv_C, motzkinCoord_laurentSubst_single, hdiv]
        ring
      rw [← hg_img, coeff_subst_z_mul_motzkinGF]
      let Q : ℝ⸨X⸩ :=
        1 + HahnSeries.C (1 + 1 : ℝ) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
      have hsplit : g * Q ^ (((m + 1 : ℕ) : ℤ) - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2) =
          single ((t + 1 : ℕ) : ℤ) 1 *
            ((coreSeries m α / (1 + single 1 1)) / (1 + HahnSeries.C α * single 1 1)) -
          HahnSeries.C α *
            ((single 1 (1 : ℝ) : ℝ⸨X⸩) *
              (single 1 1 / (1 + single 1 1 + HahnSeries.C α * single 1 1 ^ 2)) ^ t *
              Q ^ (((m + 1 : ℕ) : ℤ) - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2) /
              ((1 + HahnSeries.C α * single 1 1) * (1 + single 1 1))) := by
        simp only [g, coreSeries, Q]
        rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast,
          ← single_one_pow (t + 1), pow_succ', div_div, mul_comm (1 + single 1 (1 : ℝ))]
        ring
      rw [hsplit, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
        show ((m + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) = k by omega]
      congr 1
      calc (HahnSeries.C α *
              ((single 1 (1 : ℝ) : ℝ⸨X⸩) *
                (single 1 1 / (1 + single 1 1 + HahnSeries.C α * single 1 1 ^ 2)) ^ t *
                Q ^ (((m + 1 : ℕ) : ℤ) - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2) /
                ((1 + HahnSeries.C α * single 1 1) * (1 + single 1 1)))).coeff ((m + 1 : ℕ) : ℤ)
          = α * ((single 1 (1 : ℝ) : ℝ⸨X⸩) *
              (single 1 1 / (1 + single 1 1 + HahnSeries.C α * single 1 1 ^ 2)) ^ t *
              Q ^ (((m + 1 : ℕ) : ℤ) - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2) /
              ((1 + HahnSeries.C α * single 1 1) * (1 + single 1 1))).coeff ((m + 1 : ℕ) : ℤ) := by
            conv_lhs => rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
        _ = α * ((1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m /
              (1 + HahnSeries.C α * single 1 1)).coeff k := by
            rw [coeff_trinom_residue α (m + 1) t,
              show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, zpow_natCast]
        _ = (HahnSeries.C α * (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m /
              (1 + HahnSeries.C α * single 1 1)).coeff k := by
            conv_rhs => rw [mul_div_assoc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
              smul_eq_mul]
    have h1z : (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ≠ 0 := one_add_single_ne_zero
    have hd1 : HasDerivAt
        (fun α : ℝ ↦ ((coreSeries m α / (1 + single 1 1)) /
          (1 + HahnSeries.C α * single 1 1)).coeff k)
        ((coreSeriesDeriv m / (1 + single 1 1) / (1 + single 1 1) -
          coreSeries m 1 / (1 + single 1 1) * single 1 1 / (1 + single 1 1) ^ 2).coeff k) 1 := by
      refine hasDerivAt_coeff_div_one_add_C_mul_single
        (fun α _ hr ↦ coeff_coreSeries_div_one_add_neg_eq_zero m α hr)
        (fun _ hr ↦ coeff_coreSeriesDeriv_div_one_add_neg_eq_zero m hr)
        (fun r ↦ ?_) k
      simpa only [div_eq_mul_inv, ← zpow_neg_one] using
        hasDerivAt_coeff_coreSeries_mul m ((1 + single 1 1) ^ (-1 : ℤ)) r
    have hd2 : HasDerivAt
        (fun α : ℝ ↦ (((HahnSeries.C α * (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m) /
          (1 + HahnSeries.C α * single 1 1)) : ℝ⸨X⸩).coeff k)
        ((((1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m / (1 + single 1 1) -
          HahnSeries.C (1 : ℝ) * (1 + single 1 1) ^ m * single 1 1 /
            (1 + single 1 1) ^ 2) : ℝ⸨X⸩).coeff k) 1 := by
      refine hasDerivAt_coeff_div_one_add_C_mul_single
        (F := fun α ↦ HahnSeries.C α * (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m)
        (F' := (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m)
        (fun α _ hr ↦ ?_) (fun _ hr ↦ ?_) (fun r ↦ ?_) k
      · rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, ← zpow_natCast,
          coeff_one_add_single_zpow_neg_eq_zero _ hr, mul_zero]
      · rw [← zpow_natCast]; exact coeff_one_add_single_zpow_neg_eq_zero _ hr
      · have hlin : (fun α : ℝ ↦ (HahnSeries.C α * (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m).coeff r) =
            fun α : ℝ ↦ α * ((1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m).coeff r := by
          ext α; rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
        rw [hlin]
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const (((1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m).coeff r)
    have hval1 : (coreSeriesDeriv m / (1 + single 1 1) / (1 + single 1 1) -
          coreSeries m 1 / (1 + single 1 1) * single 1 1 / (1 + single 1 1) ^ 2).coeff k =
        (zchoose e k : ℝ) +
          (((m + 1 : ℕ) : ℝ) - 3) * (zchoose e (((m + 1 : ℕ) : ℤ) - t - 3) : ℝ) -
          ((m + 1 : ℕ) : ℝ) * (zchoose e (((m + 1 : ℕ) : ℤ) - t - 4) : ℝ) := by
      have hp1 : (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * (m : ℤ) - 1) /
          (1 + single 1 1) / (1 + single 1 1) = (1 + single 1 1) ^ e := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ h1z, ← zpow_add₀ h1z]
        congr 1; omega
      have hp2 : (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * (m : ℤ)) /
          (1 + single 1 1) / (1 + single 1 1) ^ 2 = (1 + single 1 1) ^ e := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← zpow_neg_one, ← zpow_natCast _ 2, ← zpow_neg,
          ← zpow_add₀ h1z, ← zpow_add₀ h1z]
        congr 1; omega
      have hfac : coreSeriesDeriv m / (1 + single 1 1) / (1 + single 1 1) -
            coreSeries m 1 / (1 + single 1 1) * single 1 1 / (1 + single 1 1) ^ 2 =
          (1 + single 1 1) ^ e +
            HahnSeries.C ((m : ℝ) - 2) * (single 2 1 * (1 + single 1 1) ^ e) -
            HahnSeries.C ((m : ℝ) + 1) * (single 3 1 * (1 + single 1 1) ^ e) := by
        rw [coreSeriesDeriv_eq_factored, coreSeries_at_one,
          show (single 2 (1 : ℝ) : ℝ⸨X⸩) = single 1 1 ^ 2 by rw [single_one_pow]; rfl,
          show (single 3 (1 : ℝ) : ℝ⸨X⸩) = single 1 1 ^ 3 by rw [single_one_pow]; rfl]
        have hrew1 : ((1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * (m : ℤ) - 1) *
              (1 + single 1 1 + HahnSeries.C ((m : ℝ) - 2) * single 1 1 ^ 2 -
                HahnSeries.C ((m : ℝ) + 2) * single 1 1 ^ 3) /
              (1 + single 1 1) / (1 + single 1 1) : ℝ⸨X⸩) =
            (1 + single 1 1) ^ e *
              (1 + single 1 1 + HahnSeries.C ((m : ℝ) - 2) * single 1 1 ^ 2 -
                HahnSeries.C ((m : ℝ) + 2) * single 1 1 ^ 3) := by
          rw [mul_div_right_comm, mul_div_right_comm, hp1]
        have hrew2 : ((1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * (m : ℤ)) * (1 - single 1 1 ^ 2) /
              (1 + single 1 1) * single 1 1 / (1 + single 1 1) ^ 2 : ℝ⸨X⸩) =
            (1 + single 1 1) ^ e * (single 1 1 * (1 - single 1 1 ^ 2)) := by
          rw [show (1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ (2 * (m : ℤ)) * (1 - single 1 1 ^ 2) /
                (1 + single 1 1) * single 1 1 / (1 + single 1 1) ^ 2 =
              ((1 + single 1 1) ^ (2 * (m : ℤ)) / (1 + single 1 1) / (1 + single 1 1) ^ 2) *
                (single 1 1 * (1 - single 1 1 ^ 2)) by ring, hp2]
        rw [hrew1, hrew2, map_sub, map_add, map_add, map_ofNat, HahnSeries.C_one]; ring
      rw [hfac, HahnSeries.coeff_sub, HahnSeries.coeff_add,
        HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
        HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul,
        coeff_one_add_single_zpow, coeff_one_add_single_zpow, coeff_one_add_single_zpow,
        show k - 2 = ((m + 1 : ℕ) : ℤ) - t - 3 by omega,
        show k - 3 = ((m + 1 : ℕ) : ℤ) - t - 4 by omega]
      dsimp only [e]; push_cast; ring
    have hval2 : (((1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m / (1 + single 1 1) -
          HahnSeries.C (1 : ℝ) * (1 + single 1 1) ^ m * single 1 1 /
            (1 + single 1 1) ^ 2) : ℝ⸨X⸩).coeff k =
        (zchoose (((m + 1 : ℕ) : ℤ) - 3) k : ℝ) := by
      have hsimp : ((1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m / (1 + single 1 1) -
            HahnSeries.C (1 : ℝ) * (1 + single 1 1) ^ m * single 1 1 /
              (1 + single 1 1) ^ 2 : ℝ⸨X⸩) =
          (1 + single 1 1) ^ (((m + 1 : ℕ) : ℤ) - 3) := by
        rw [HahnSeries.C_one, one_mul]
        have hcomb : ((1 + single 1 (1 : ℝ) : ℝ⸨X⸩) ^ m / (1 + single 1 1) -
              (1 + single 1 1) ^ m * single 1 1 / (1 + single 1 1) ^ 2 : ℝ⸨X⸩) =
            (1 + single 1 1) ^ m / (1 + single 1 1) ^ 2 := by
          field_simp [h1z]; ring
        rw [hcomb, div_eq_mul_inv, ← zpow_natCast _ m, ← zpow_natCast _ 2, ← zpow_neg,
          ← zpow_add₀ h1z]
        congr 1; omega
      rw [hsimp, coeff_one_add_single_zpow]
    rw [hfun]
    simpa only [hval1, hval2] using hd1.fun_sub hd2

/-- **Lemma 18**: derivative with respect to `α` at `α = 1` of the `z^n` coefficient of the third
term of Proposition 9 at `x = y = 1`. -/
theorem deriv_coeff_straight_term3 (n t : ℕ) :
    deriv (fun α : ℝ ↦
      (HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩) *
        ((single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ t -
          (single 1 1 / (1 - single 1 1)) ^ t) /
        ((1 + HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) *
          (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)))).coeff (n : ℤ)) 1 =
      (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 1) : ℝ) +
        ((n : ℝ) - 3) * (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 3) : ℝ) -
        (n : ℝ) * (zchoose (2 * (n : ℤ) - 5) ((n : ℤ) - t - 4) : ℝ) -
        (zchoose ((n : ℤ) - 3) ((n : ℤ) - t - 1) : ℝ) :=
  (hasDerivAt_coeff_straight_term3 n t).deriv

/-! ### Section 7: Derivative bridge for Theorem 5 -/

/-- Differentiating `[z^n] admissibleMotzkinGF 0 t 1 1 α` at `α = 1` produces the cumulative
number of down-steps over all admissible two-coloured Motzkin paths from `(0, 0)` to `(n, t)`. -/
theorem hasDerivAt_admissibleMotzkinGF_zero_coeff (t n : ℕ) :
    HasDerivAt (fun α : ℝ ↦ (admissibleMotzkinGF 0 t (1 : ℝ) 1 α).coeff n)
      (∑ P : AdmissibleMotzkinPath 0 t n, (P.1.downCount : ℝ)) 1 := by
  have hfun : (fun α : ℝ ↦ (admissibleMotzkinGF 0 t (1 : ℝ) 1 α).coeff n) =
      fun α : ℝ ↦ ∑ P : AdmissibleMotzkinPath 0 t n, α ^ P.1.downCount := by
    ext α; rw [admissibleMotzkinGF_coeff_eq_sum_admissibleMotzkinPath]; simp
  rw [hfun]
  refine HasDerivAt.fun_sum fun P _ ↦ ?_
  simpa using hasDerivAt_pow P.1.downCount (1 : ℝ)

/-- Real-derivative form of `hasDerivAt_admissibleMotzkinGF_zero_coeff`. -/
theorem deriv_admissibleMotzkinGF_zero_coeff_eq_sum_downCount (t n : ℕ) :
    deriv (fun α : ℝ ↦ (admissibleMotzkinGF 0 t (1 : ℝ) 1 α).coeff n) 1 =
      ∑ P : AdmissibleMotzkinPath 0 t n, (P.1.downCount : ℝ) :=
  (hasDerivAt_admissibleMotzkinGF_zero_coeff t n).deriv

/-- Splitting `deriv (fun α : ℝ ↦ (admissibleMotzkinGF 0 t 1 1 α).coeff n) 1` via Proposition 9
into the sum of the derivatives evaluated in Lemmas 17 and 18 (the first term `(z / (1 - z))^t`
is independent of `α` and contributes `0`). -/
theorem deriv_admissibleMotzkinGF_zero_coeff_eq_add (t n : ℕ) :
    deriv (fun α : ℝ ↦ (admissibleMotzkinGF 0 t (1 : ℝ) 1 α).coeff n) 1 =
      deriv (fun α : ℝ ↦
        (HahnSeries.C α * (single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ (t + 2) /
          (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ 2).coeff (n : ℤ)) 1 +
      deriv (fun α : ℝ ↦
        (HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩) *
          ((single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ t -
            (single 1 1 / (1 - single 1 1)) ^ t) /
          ((1 + HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) *
            (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)))).coeff (n : ℤ)) 1 := by
  let c₀ : ℝ := (((single 1 (1 : ℝ) : ℝ⸨X⸩) / (1 - single 1 1)) ^ t).coeff (n : ℤ)
  have hfun : (fun α : ℝ ↦ (admissibleMotzkinGF 0 t (1 : ℝ) 1 α).coeff n) =
      fun α : ℝ ↦ c₀ +
        (HahnSeries.C α * (single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ (t + 2) /
          (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ 2).coeff (n : ℤ) +
        (HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩) *
          ((single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) ^ t -
            (single 1 1 / (1 - single 1 1)) ^ t) /
          ((1 + HahnSeries.C α * single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)) *
            (1 + single 1 1 * (motzkinGF (1 : ℝ) 1 α : ℝ⸨X⸩)))).coeff (n : ℤ) := by
    ext α
    rw [← coeff_coe_nat,
      admissibleMotzkinGF_zero_eq (K := ℝ) (x := 1) (y := 1) (α := α) (Or.inl one_ne_zero) t,
      HahnSeries.coeff_add, HahnSeries.coeff_add]
    simp only [c₀, HahnSeries.C_one, one_mul, pow_two]
  have hd2 := hasDerivAt_coeff_straight_term2 n t
  have hd3 := hasDerivAt_coeff_straight_term3 n t
  have hd_all := ((hasDerivAt_const (1 : ℝ) c₀).fun_add hd2).fun_add hd3
  rw [hfun, hd_all.deriv, zero_add, hd2.deriv, hd3.deriv]

end Papers.arxiv_2501_09208
