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

public import Papers.arxiv_2501_09208.CoeffSkew

/-!
# Skew-Shape Coefficient Extractions, Part 2 (Section 8: Lemmas 22–28)

This file completes Section 8 (Lemmas 22–28, `\TV`–`\TTB`) of Christian Krattenthaler's
*Refined enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths*
(`arXiv:2501.09208v2`), extracting `[z^n]` from the remaining summands in Proposition 10 over
any field `K` of characteristic zero. Lemmas 19–21 and the shared Laurent-series extraction
engines live in `Papers.arxiv_2501_09208.CoeffSkew`.

## Main declarations

* `Papers.arxiv_2501_09208.coeff_skew_lt_term4`: Lemma 22 (`\TV`).
* `Papers.arxiv_2501_09208.coeff_skew_lt_term5`: Lemma 23 (`\TW`).
* `Papers.arxiv_2501_09208.coeff_skew_term6`: Lemma 24 (`\TX`).
* `Papers.arxiv_2501_09208.coeff_skew_lt_term7`: Lemma 25 (`\TY`).
* `Papers.arxiv_2501_09208.coeff_skew_ge_term2`: Lemma 26 (`\TZ`).
* `Papers.arxiv_2501_09208.coeff_skew_ge_term4`: Lemma 27 (`\TTA`).
* `Papers.arxiv_2501_09208.coeff_skew_ge_term5`: Lemma 28 (`\TTB`).

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`), Section 8:
* Lemma 22 (`\TV`, lines 4295–4413): `coeff_skew_lt_term4`.
* Lemma 23 (`\TW`, lines 4415–4520): `coeff_skew_lt_term5`.
* Lemma 24 (`\TX`, lines 4522–4545): `coeff_skew_term6`.
* Lemma 25 (`\TY`, lines 4548–4638): `coeff_skew_lt_term7`.
* Lemma 26 (`\TZ`, lines 4640–4726): `coeff_skew_ge_term2`.
* Lemma 27 (`\TTA`, lines 4728–4743): `coeff_skew_ge_term4`.
* Lemma 28 (`\TTB`, lines 4745–4772): `coeff_skew_ge_term5`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 8, Lemma 22 (`\TV`) -/

/-- **Lemma 22 (`\TV`)**: for `n ≥ 1`, `t ≤ f`, and `x y α : K` in a characteristic-zero field,
extracts
`[z^n] ((α z / (1 - y z))^(f - t) * (1 - (α z^2 M(z) / (1 - y z))^t) / (1 + x z M(z)) *
  α (z M(z))^2 / (1 - α z^2 M(z)^2))`. -/
theorem coeff_skew_lt_term4 {K : Type*} [Field K] [CharZero K] {n f t : ℕ} (hn : 1 ≤ n)
    (htf : t ≤ f) (x y α : K) :
    ((HahnSeries.C α * single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ (f - t) *
      ((1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) /
          (1 - HahnSeries.C y * single 1 1)) ^ t) /
        (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
      (HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ 2 /
        (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2))).coeff (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((n - 1).factorial : ℚ) * ((n + t - cde.2.1 - f - 1).factorial : ℚ) /
              ((n : ℚ) - cde.2.1 - cde.2.2) *
              invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
              invFact ((cde.2.2 : ℤ) - f + t - 1) ^ 2 -
            ((n - 1).factorial : ℚ) * ((n - cde.2.1 - f - 1).factorial : ℚ) /
              ((n : ℚ) - cde.2.1 - cde.2.2) *
              invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
              invFact ((cde.2.2 : ℤ) - f - 1) * invFact ((cde.2.2 : ℤ) - f + t - 1)) : ℚ) : K) := by
  let W : K⸨X⸩ := 1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  let D : K⸨X⸩ := 1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  let g : K⸨X⸩ :=
    (HahnSeries.C α * (single 1 1 / W)) ^ (f - t) *
      ((1 - (HahnSeries.C α * single 1 1 * (single 1 1 / W)) ^ t) /
        (1 + HahnSeries.C x * single 1 1)) *
      (HahnSeries.C α * single 1 1 ^ 2 / (1 - HahnSeries.C α * single 1 1 ^ 2))
  have hsub : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α) g =
      (HahnSeries.C α * single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ (f - t) *
        ((1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) /
            (1 - HahnSeries.C y * single 1 1)) ^ t) /
          (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
        (HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ 2 /
          (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2)) := by
    have hq := motzkinCoord_laurentSubst_div_one_sub_y x y α
    simp only [g, W, map_mul, map_div₀, map_sub, map_pow, map_add,
      map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α)),
      substAlgEquiv_C, motzkinCoord_laurentSubst_single, hq]
    have h1 : (HahnSeries.C α * (single 1 1 / (1 - HahnSeries.C y * single 1 1)) : K⸨X⸩) =
        HahnSeries.C α * single 1 1 / (1 - HahnSeries.C y * single 1 1) := by ring
    have h2 : HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
        (single 1 1 / (1 - HahnSeries.C y * single 1 1)) =
        HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) /
          (1 - HahnSeries.C y * single 1 1) := by ring
    have h3 : HahnSeries.C x * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) =
        HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩) := by ring
    have h4 : (1 - HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ 2) =
        1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2 := by ring
    rw [h1, h2, h3, h4]
  rw [← hsub, coeff_subst_z_mul_motzkinGF, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    zpow_natCast]
  have hsplit : g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2) =
      HahnSeries.C α ^ (f - t + 1) * single ((f - t + 2 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) * (W ^ (-((f - t : ℕ) : ℤ)) / (1 + HahnSeries.C x * single 1 1))) -
      HahnSeries.C α ^ (f + 1) * single ((f + t + 2 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) * (W ^ (-(f : ℤ)) / (1 + HahnSeries.C x * single 1 1))) := by
    have hWne : W ≠ 0 := one_add_C_mul_single_add_sq_ne_zero x α
    have h1 : (HahnSeries.C α * (single 1 1 / W)) ^ (f - t) =
        HahnSeries.C α ^ (f - t) * single 1 1 ^ (f - t) * W ^ (-((f - t : ℕ) : ℤ)) := by
      rw [mul_pow, div_pow, div_eq_mul_inv, ← zpow_natCast W (f - t), ← zpow_neg]; ring
    have h2 : (HahnSeries.C α * single 1 1 * (single 1 1 / W)) ^ t =
        HahnSeries.C α ^ t * single 1 1 ^ (2 * t) * W ^ (-(t : ℤ)) := by
      rw [mul_pow, mul_pow, div_pow, div_eq_mul_inv, ← zpow_natCast W t, ← zpow_neg,
        show (single 1 (1 : K) : K⸨X⸩) ^ (2 * t) = single 1 1 ^ t * single 1 1 ^ t by
          rw [← pow_add, two_mul]]; ring
    have hWprod : W ^ (-((f - t : ℕ) : ℤ)) * W ^ (-(t : ℤ)) = W ^ (-(f : ℤ)) := by
      rw [← zpow_add₀ hWne]; congr 1; omega
    have hs1 : single ((f - t + 2 : ℕ) : ℤ) (1 : K) = single 1 1 ^ (f - t) * single 1 1 ^ 2 := by
      rw [← pow_add, single_one_pow]
    have hs2 : single ((f + t + 2 : ℕ) : ℤ) (1 : K) =
        single 1 1 ^ (f - t) * single 1 1 ^ (2 * t) * single 1 1 ^ 2 := by
      rw [← pow_add, ← pow_add, single_one_pow,
        show ((f - t + 2 * t + 2 : ℕ) : ℤ) = ((f + t + 2 : ℕ) : ℤ) by omega]
    have hα1 : (HahnSeries.C α : K⸨X⸩) ^ (f - t + 1) =
        HahnSeries.C α ^ (f - t) * HahnSeries.C α := by
      rw [pow_succ]
    have hα2 : (HahnSeries.C α : K⸨X⸩) ^ (f + 1) =
        HahnSeries.C α ^ (f - t) * HahnSeries.C α ^ t * HahnSeries.C α := by
      rw [← pow_add, ← pow_succ, show f - t + t + 1 = f + 1 by omega]
    have hcan : ((HahnSeries.C α * single 1 1 ^ 2 / (1 - HahnSeries.C α * single 1 1 ^ 2)) *
        (1 - HahnSeries.C α * single 1 1 ^ 2) : K⸨X⸩) = HahnSeries.C α * single 1 1 ^ 2 :=
      div_mul_cancel₀ _ (one_sub_C_mul_single_sq_ne_zero α)
    dsimp only [g]
    calc (HahnSeries.C α * (single 1 1 / W)) ^ (f - t) *
          ((1 - (HahnSeries.C α * single 1 1 * (single 1 1 / W)) ^ t) /
            (1 + HahnSeries.C x * single 1 1)) *
          (HahnSeries.C α * single 1 1 ^ 2 / (1 - HahnSeries.C α * single 1 1 ^ 2)) *
          D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)
        = (HahnSeries.C α * (single 1 1 / W)) ^ (f - t) *
          (1 - (HahnSeries.C α * single 1 1 * (single 1 1 / W)) ^ t) *
          (D ^ (n - 1) / (1 + HahnSeries.C x * single 1 1)) *
          ((HahnSeries.C α * single 1 1 ^ 2 / (1 - HahnSeries.C α * single 1 1 ^ 2)) *
            (1 - HahnSeries.C α * single 1 1 ^ 2)) := by ring
      _ = _ := by rw [hcan, h1, h2, hs1, hs2, hα1, hα2, ← hWprod]; ring
  change (g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)).coeff (n : ℤ) = _
  rw [hsplit, HahnSeries.coeff_sub]
  dsimp only [D, W]
  rw [coeff_binom_trinom_div_one_add hn f t (f - t) (f - t) (f - t) (by omega) le_rfl x y α,
    coeff_binom_trinom_div_one_add hn f t f (f + t) f (by omega) (by omega) x y α,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun cde hcde ↦ ?_
  rw [mem_skewTriples] at hcde
  rw [← mul_sub, ← Rat.cast_sub]; congr 2
  have hT1 :
      ((n - 1).factorial : ℚ) * ((n - cde.2.1 - (f - t) - 1).factorial : ℚ) /
          ((n : ℚ) - cde.2.1 - cde.2.2 + ((f - t : ℕ) : ℚ) - ((f - t : ℕ) : ℚ)) *
          invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
          invFact ((cde.2.2 : ℤ) - ((f - t : ℕ) : ℤ) - 1) *
          invFact ((cde.2.2 : ℤ) - ((f - t : ℕ) : ℤ) + ((f - t : ℕ) : ℤ) - ((f - t : ℕ) : ℤ) -
            1) =
      ((n - 1).factorial : ℚ) * ((n + t - cde.2.1 - f - 1).factorial : ℚ) /
          ((n : ℚ) - cde.2.1 - cde.2.2) *
          invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
          invFact ((cde.2.2 : ℤ) - f + t - 1) ^ 2 := by
    rw [show (cde.2.2 : ℤ) - ((f - t : ℕ) : ℤ) - 1 = (cde.2.2 : ℤ) - f + t - 1 by omega]
    by_cases he : (cde.2.2 : ℤ) - f + t - 1 < 0
    · simp [invFact_of_neg he]
    · rw [show (n : ℚ) - cde.2.1 - cde.2.2 + ((f - t : ℕ) : ℚ) - ((f - t : ℕ) : ℚ) =
          (n : ℚ) - cde.2.1 - cde.2.2 by ring,
        show (cde.2.2 : ℤ) - ((f - t : ℕ) : ℤ) + ((f - t : ℕ) : ℤ) - ((f - t : ℕ) : ℤ) - 1 =
          (cde.2.2 : ℤ) - f + t - 1 by omega,
        show n - cde.2.1 - (f - t) - 1 = n + t - cde.2.1 - f - 1 by omega]; ring
  have hT2 :
      ((n - 1).factorial : ℚ) * ((n - cde.2.1 - f - 1).factorial : ℚ) /
          ((n : ℚ) - cde.2.1 - cde.2.2 + f - f) *
          invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
          invFact ((cde.2.2 : ℤ) - f - 1) *
          invFact ((cde.2.2 : ℤ) - f + ((f + t : ℕ) : ℤ) - f - 1) =
      ((n - 1).factorial : ℚ) * ((n - cde.2.1 - f - 1).factorial : ℚ) /
          ((n : ℚ) - cde.2.1 - cde.2.2) *
          invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
          invFact ((cde.2.2 : ℤ) - f - 1) * invFact ((cde.2.2 : ℤ) - f + t - 1) := by
    rw [show (n : ℚ) - cde.2.1 - cde.2.2 + f - f = (n : ℚ) - cde.2.1 - cde.2.2 by ring,
      show (cde.2.2 : ℤ) - f + ((f + t : ℕ) : ℤ) - f - 1 = (cde.2.2 : ℤ) - f + t - 1 by omega]
  rw [hT1, hT2]

/-! ### Section 8, Lemma 23 (`\TW`) -/

/-- **Lemma 23 (`\TW`)**: for `n ≥ 1`, `t ≤ f`, and `x y α : K` with `x ≠ 0 ∨ α ≠ 0` in a
characteristic-zero field, extracts
`[z^n] (α^(f + 1) (z / (1 - y z))^(f - t) * ((z / (1 - y z))^t - (z M(z))^t) / (x + α z M(z)) *
  (z M(z))^(t + 1) / (1 - α z^2 M(z)^2))`. -/
theorem coeff_skew_lt_term5 {K : Type*} [Field K] [CharZero K] {n f t : ℕ} (hn : 1 ≤ n)
    (htf : t ≤ f) (x y α : K) (hxα : x ≠ 0 ∨ α ≠ 0) :
    (HahnSeries.C α ^ (f + 1) * (single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ (f - t) *
      (((single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ t -
        (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ t) /
        (HahnSeries.C x + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
      ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t + 1) /
        (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2))).coeff (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((n - 1).factorial : ℚ) * ((n - cde.2.1 - f - 1).factorial : ℚ) /
              ((cde.1 : ℚ) + cde.2.2 - f) *
              invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
              invFact ((cde.2.2 : ℤ) - f + t - 1) * invFact ((cde.2.2 : ℤ) - f - 1) -
            ((n - 1).factorial : ℚ) * ((n + t - cde.2.1 - f - 1).factorial : ℚ) /
              ((cde.1 : ℚ) + cde.2.2 - f) *
              invFact cde.1 * invFact cde.2.1 * invFact ((n : ℤ) - cde.2.1 - 1) *
              invFact ((cde.2.2 : ℤ) - f + 2 * t - 1) *
              invFact ((cde.2.2 : ℤ) - f - 1)) : ℚ) : K) := by
  let W : K⸨X⸩ := 1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  let D : K⸨X⸩ := 1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  let g : K⸨X⸩ :=
    HahnSeries.C α ^ (f + 1) * (single 1 1 / W) ^ (f - t) *
      (((single 1 1 / W) ^ t - single 1 1 ^ t) / (HahnSeries.C x + HahnSeries.C α * single 1 1)) *
      (single 1 1 ^ (t + 1) / (1 - HahnSeries.C α * single 1 1 ^ 2))
  have hsub : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α) g =
      HahnSeries.C α ^ (f + 1) * (single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ (f - t) *
        (((single 1 1 / (1 - HahnSeries.C y * single 1 1)) ^ t -
          (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ t) /
          (HahnSeries.C x + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
        ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t + 1) /
          (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2)) := by
    have hq := motzkinCoord_laurentSubst_div_one_sub_y x y α
    simp only [g, W, map_mul, map_div₀, map_sub, map_pow, map_add,
      map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α)),
      substAlgEquiv_C, motzkinCoord_laurentSubst_single, hq, mul_pow, mul_assoc]
  rw [← hsub, coeff_subst_z_mul_motzkinGF, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    zpow_natCast]
  have hrew : g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2) =
      HahnSeries.C α ^ (f + 1) * single ((f + t + 1 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) * ((W ^ (-(f : ℤ)) - W ^ (-((f - t : ℕ) : ℤ))) /
          (HahnSeries.C x + HahnSeries.C α * single 1 1))) := by
    have hWne : W ≠ 0 := one_add_C_mul_single_add_sq_ne_zero x α
    have h1 : (single 1 1 / W) ^ (f - t) = single 1 1 ^ (f - t) * W ^ (-((f - t : ℕ) : ℤ)) := by
      rw [div_pow, div_eq_mul_inv, ← zpow_natCast W (f - t), ← zpow_neg]
    have h2 : (single 1 1 / W) ^ t - single 1 1 ^ t = single 1 1 ^ t * (W ^ (-(t : ℤ)) - 1) := by
      rw [div_pow, div_eq_mul_inv, ← zpow_natCast W t, ← zpow_neg]; ring
    have hWprod : W ^ (-((f - t : ℕ) : ℤ)) * W ^ (-(t : ℤ)) = W ^ (-(f : ℤ)) := by
      rw [← zpow_add₀ hWne]; congr 1; omega
    have hs : single ((f + t + 1 : ℕ) : ℤ) (1 : K) =
        single 1 1 ^ (f - t) * single 1 1 ^ t * single 1 1 ^ (t + 1) := by
      rw [← pow_add, ← pow_add, single_one_pow,
        show ((f - t + t + (t + 1) : ℕ) : ℤ) = ((f + t + 1 : ℕ) : ℤ) by omega]
    have hcan : (((single 1 (1 : K) : K⸨X⸩) ^ (t + 1) / (1 - HahnSeries.C α * single 1 1 ^ 2)) *
        (1 - HahnSeries.C α * single 1 1 ^ 2) : K⸨X⸩) = single 1 1 ^ (t + 1) :=
      div_mul_cancel₀ _ (one_sub_C_mul_single_sq_ne_zero α)
    dsimp only [g]
    calc HahnSeries.C α ^ (f + 1) * (single 1 1 / W) ^ (f - t) *
          (((single 1 1 / W) ^ t - single 1 1 ^ t) /
            (HahnSeries.C x + HahnSeries.C α * single 1 1)) *
          (single 1 1 ^ (t + 1) / (1 - HahnSeries.C α * single 1 1 ^ 2)) *
          D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)
        = HahnSeries.C α ^ (f + 1) * (single 1 1 / W) ^ (f - t) *
          (((single 1 1 / W) ^ t - single 1 1 ^ t) /
            (HahnSeries.C x + HahnSeries.C α * single 1 1)) *
          D ^ (n - 1) *
          ((single 1 1 ^ (t + 1) / (1 - HahnSeries.C α * single 1 1 ^ 2)) *
            (1 - HahnSeries.C α * single 1 1 ^ 2)) := by ring
      _ = _ := by rw [hcan, h1, h2, hs, ← hWprod]; ring
  change (g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)).coeff (n : ℤ) = _
  rw [hrew]; dsimp only [D, W]
  rw [coeff_binom_sub_trinom_div hn f t f (f + t) f (f - t) (by omega) (by omega) (by omega) hxα]
  refine Finset.sum_congr rfl fun cde hcde ↦ ?_
  rw [mem_skewTriples] at hcde; congr 2
  by_cases he : (cde.2.2 : ℤ) - f - 1 < 0
  · simp [invFact_of_neg he]
  · rw [show (cde.2.2 : ℤ) - f + ((f + t : ℕ) : ℤ) - f - 1 = (cde.2.2 : ℤ) - f + t - 1 by omega,
      show (cde.2.2 : ℤ) - f + ((f + t : ℕ) : ℤ) - ((f - t : ℕ) : ℤ) - 1 =
        (cde.2.2 : ℤ) - f + 2 * t - 1 by omega,
      show n - cde.2.1 - (f - t) - 1 = n + t - cde.2.1 - f - 1 by omega]; ring

/-! ### Section 8, Lemma 24 (`\TX`) -/

/-- **Lemma 24 (`\TX`)**: for `n ≥ 1` and `f t : ℕ`, `x y α : K` in a characteristic-zero field,
extracts `[z^n] (α^(f + 1) (z M(z))^(f + t + 2) / ((1 + y z M(z))(1 + x z M(z))))`. -/
theorem coeff_skew_term6 {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (f t : ℕ) (x y α : K) :
    (HahnSeries.C α ^ (f + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f + t + 2) /
      ((1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
        (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩)))).coeff (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((n - 1).factorial : ℚ) / ((n : ℚ) - cde.1 - cde.2.2 + f) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f - 1) *
              invFact ((n : ℤ) - cde.1 - cde.2.1 - cde.2.2 + f - 1) -
            ∑ b ∈ Finset.Icc (n + f - cde.1 - cde.2.2 + 1) (n + f - cde.2.2 + 1),
              (-1 : ℚ) ^ ((n : ℤ) - b - cde.1 - cde.2.2 + f + 1) *
                (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
                  invFact cde.2.1 * invFact ((b : ℤ) - 1 - cde.2.1) *
                  invFact ((cde.2.2 : ℤ) - f - 1) *
                  invFact ((n : ℤ) - b - cde.2.2 + f + 1))) : ℚ) : K) := by
  have hmul :
      (HahnSeries.C α ^ (f + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f + t + 2) /
        ((1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
          (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩)))) =
      HahnSeries.C (α ^ f) *
        ((HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f + t + 2)) /
          ((1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
            (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)))) := by
    rw [map_pow, pow_succ]; ring
  rw [hmul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    coeff_straight_term2 hn (f + t) x y α, Finset.mul_sum]
  let rhsTerm : ℕ × ℕ × ℕ → K := fun cde ↦
    x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
      (((((n - 1).factorial : ℚ) / ((n : ℚ) - cde.1 - cde.2.2 + f) *
          invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f - 1) *
          invFact ((n : ℤ) - cde.1 - cde.2.1 - cde.2.2 + f - 1) -
        ∑ b ∈ Finset.Icc (n + f - cde.1 - cde.2.2 + 1) (n + f - cde.2.2 + 1),
          (-1 : ℚ) ^ ((n : ℤ) - b - cde.1 - cde.2.2 + f + 1) *
            (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
              invFact cde.2.1 * invFact ((b : ℤ) - 1 - cde.2.1) *
              invFact ((cde.2.2 : ℤ) - f - 1) *
              invFact ((n : ℤ) - b - cde.2.2 + f + 1))) : ℚ) : K)
  change _ = ∑ cde ∈ skewTriples n f t, rhsTerm cde
  rw [show ∑ cde ∈ skewTriples n f t, rhsTerm cde =
      ∑ cde ∈ (skewTriples n f t).filter (fun q ↦ f ≤ q.2.2), rhsTerm cde by
    rw [← Finset.sum_subset (Finset.filter_subset (fun q : ℕ × ℕ × ℕ ↦ f ≤ q.2.2) _)]
    intro cde hcde hnot; rw [Finset.mem_filter, not_and] at hnot
    have hlt : (cde.2.2 : ℤ) - f - 1 < 0 := by have := hnot hcde; omega
    simp [rhsTerm, invFact_of_neg hlt]]
  refine Finset.sum_bij (fun cde _ ↦ (cde.1, cde.2.1, cde.2.2 + f))
    (fun cde hmem ↦ by
      rw [mem_straightTriples] at hmem; simp only [Finset.mem_filter, mem_skewTriples]; omega)
    (fun ⟨c₁, d₁, e₁⟩ _ ⟨c₂, d₂, e₂⟩ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, he⟩ := heq
      exact Prod.ext rfl (Prod.ext rfl (Nat.add_right_cancel he)))
    (fun ⟨c, d, e⟩ hmem ↦ by
      simp only [Finset.mem_filter, mem_skewTriples] at hmem
      exact ⟨(c, d, e - f), by rw [mem_straightTriples]; dsimp; omega,
        by simp [show e - f + f = e by omega]⟩)
    (fun ⟨c, d, e⟩ hmem ↦ ?_)
  rw [mem_straightTriples] at hmem; dsimp at hmem ⊢
  dsimp only [rhsTerm]
  rw [← mul_assoc, show α ^ f * (x ^ c * y ^ d * α ^ e) = x ^ c * y ^ d * α ^ (e + f) by
    rw [pow_add]; ring]
  congr 2
  rw [show (n : ℚ) - c - ((e + f : ℕ) : ℚ) + f = (n : ℚ) - c - e by push_cast; ring,
    show ((e + f : ℕ) : ℤ) - f - 1 = (e : ℤ) - 1 by omega,
    show (n : ℤ) - c - d - ((e + f : ℕ) : ℤ) + f - 1 = (n : ℤ) - c - d - e - 1 by omega,
    show n + f - c - (e + f) + 1 = n - c - e + 1 by omega,
    show n + f - (e + f) + 1 = n - e + 1 by omega]
  congr 1
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [show (n : ℤ) - b - c - ((e + f : ℕ) : ℤ) + f + 1 = (n : ℤ) - b - c - e + 1 by omega,
      show (n : ℤ) - b - ((e + f : ℕ) : ℤ) + f + 1 = (n : ℤ) - b - e + 1 by omega]

/-! ### Section 8, Lemmas 25–28 (`\TY`, `\TZ`, `\TTA`, `\TTB`) -/

private theorem coeff_binom_trinom_div_one_add_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (f t p r : ℕ) (hpr : r + f = 2 * p + t) (x y α : K) :
    ((HahnSeries.C α ^ (p + 1) * single ((r + 2 : ℕ) : ℤ) 1 *
      ((1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) /
        (1 + HahnSeries.C x * single 1 1)) : K⸨X⸩)).coeff (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((n - 1).factorial : ℚ) / ((n : ℚ) - cde.2.1 - cde.2.2 + p) *
              invFact cde.1 * invFact cde.2.1 *
              invFact ((cde.2.2 : ℤ) - p - 1) *
              invFact ((cde.2.2 : ℤ) - p + r - 1)) : ℚ) : K) := by
  have h1 :
      (HahnSeries.C α ^ (p + 1) * single ((r + 2 : ℕ) : ℤ) 1 *
        ((1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) /
          (1 + HahnSeries.C x * single 1 1)) : K⸨X⸩) =
      HahnSeries.C α ^ (p + 1) * single ((r + 2 : ℕ) : ℤ) 1 *
        ((1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (n - 1) *
          ((1 + HahnSeries.C x * single 1 1 + HahnSeries.C α * single 1 1 ^ 2) ^ (-((0 : ℕ) : ℤ)) /
            (1 + HahnSeries.C x * single 1 1))) := by
    rw [Nat.cast_zero, neg_zero, zpow_zero]; ring
  rw [h1, coeff_binom_trinom_div_one_add hn f t p r 0 hpr (Nat.zero_le r) x y α]
  refine Finset.sum_congr rfl fun cde hcde ↦ ?_
  rw [mem_skewTriples] at hcde; congr 2
  by_cases he : (cde.2.2 : ℤ) - p - 1 < 0
  · simp [invFact_of_neg he]
  · have hinv : ((n - cde.2.1 - 0 - 1).factorial : ℚ) * invFact ((n : ℤ) - cde.2.1 - 1) = 1 := by
      rw [Nat.sub_zero, show (n : ℤ) - cde.2.1 - 1 = ((n - cde.2.1 - 1 : ℕ) : ℤ) by omega,
        invFact_natCast]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [Nat.cast_zero, sub_zero, show (cde.2.2 : ℤ) - p + r - (0 : ℕ) - 1 =
      (cde.2.2 : ℤ) - p + r - 1 by omega]
    calc _ = (((n - cde.2.1 - 0 - 1).factorial : ℚ) * invFact ((n : ℤ) - cde.2.1 - 1)) *
            (((n - 1).factorial : ℚ) / ((n : ℚ) - cde.2.1 - cde.2.2 + p) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - p - 1) *
              invFact ((cde.2.2 : ℤ) - p + r - 1)) := by ring
      _ = _ := by rw [hinv, one_mul]

/-- **Lemma 25 (`\TY`)**: for `n ≥ 1`, `t ≤ f`, and `x y α : K` in a characteristic-zero field,
extracts
`[z^n] ((1 - (α z^2 M(z)^2)^t) / (1 - α z^2 M(z)^2) *
  α^(f - t + 1) (z M(z))^(f - t + 2) / (1 + y z M(z)))`. -/
theorem coeff_skew_lt_term7 {K : Type*} [Field K] [CharZero K] {n f t : ℕ} (hn : 1 ≤ n)
    (htf : t ≤ f) (x y α : K) :
    ((1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) ^ t) /
        (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) *
      (HahnSeries.C α ^ (f - t + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f - t + 2) /
        (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)))).coeff (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((n - 1).factorial : ℚ) / ((n : ℚ) - cde.1 - cde.2.2 + f - t) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f + t - 1) *
              invFact ((cde.2.2 : ℤ) - 1) -
            ((n - 1).factorial : ℚ) / ((n : ℚ) - cde.1 - cde.2.2 + f) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f - 1) *
              invFact ((cde.2.2 : ℤ) + t - 1)) : ℚ) : K) := by
  let D : K⸨X⸩ := 1 + HahnSeries.C (y + x) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  let g : K⸨X⸩ :=
    (1 - (HahnSeries.C α * single 1 1 ^ 2) ^ t) / (1 - HahnSeries.C α * single 1 1 ^ 2) *
      (HahnSeries.C α ^ (f - t + 1) * single 1 1 ^ (f - t + 2) / (1 + HahnSeries.C y * single 1 1))
  have hsub : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord y x α) g =
      (1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) ^ t) /
        (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) *
      (HahnSeries.C α ^ (f - t + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f - t + 2) /
        (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩))) := by
    simp only [g, map_mul, map_div₀, map_sub, map_pow, map_add,
      map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord y x α)),
      substAlgEquiv_C, motzkinCoord_laurentSubst_single, motzkinGF_swap_xy,
      mul_pow, mul_assoc]
  rw [← hsub, coeff_subst_z_mul_motzkinGF, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    zpow_natCast]
  have hsplit : g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2) =
      HahnSeries.C α ^ (f - t + 1) * single ((f - t + 2 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) / (1 + HahnSeries.C y * single 1 1)) -
      HahnSeries.C α ^ (f + 1) * single ((f + t + 2 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) / (1 + HahnSeries.C y * single 1 1)) := by
    have hs1 : single ((f - t + 2 : ℕ) : ℤ) (1 : K) = single 1 1 ^ (f - t + 2) :=
      (single_one_pow (f - t + 2)).symm
    have hs2 : single ((f + t + 2 : ℕ) : ℤ) (1 : K) =
        single 1 1 ^ (f - t + 2) * (single 1 1 ^ 2) ^ t := by
      rw [← pow_mul, ← pow_add, single_one_pow,
        show ((f - t + 2 + 2 * t : ℕ) : ℤ) = ((f + t + 2 : ℕ) : ℤ) by omega]
    have hα : (HahnSeries.C α : K⸨X⸩) ^ (f + 1) =
        HahnSeries.C α ^ (f - t + 1) * HahnSeries.C α ^ t := by
      rw [← pow_add, show f - t + 1 + t = f + 1 by omega]
    have hcan : ((1 - (HahnSeries.C α * single 1 1 ^ 2) ^ t) /
        (1 - HahnSeries.C α * single 1 1 ^ 2) * (1 - HahnSeries.C α * single 1 1 ^ 2) : K⸨X⸩) =
        1 - HahnSeries.C α ^ t * (single 1 1 ^ 2) ^ t := by
      rw [div_mul_cancel₀ _ (one_sub_C_mul_single_sq_ne_zero α), mul_pow]
    dsimp only [g]
    calc (1 - (HahnSeries.C α * single 1 1 ^ 2) ^ t) / (1 - HahnSeries.C α * single 1 1 ^ 2) *
          (HahnSeries.C α ^ (f - t + 1) * single 1 1 ^ (f - t + 2) /
            (1 + HahnSeries.C y * single 1 1)) * D ^ (n - 1) *
          (1 - HahnSeries.C α * single 1 1 ^ 2)
        = (HahnSeries.C α ^ (f - t + 1) * single 1 1 ^ (f - t + 2) *
            (D ^ (n - 1) / (1 + HahnSeries.C y * single 1 1))) *
          ((1 - (HahnSeries.C α * single 1 1 ^ 2) ^ t) / (1 - HahnSeries.C α * single 1 1 ^ 2) *
            (1 - HahnSeries.C α * single 1 1 ^ 2)) := by ring
      _ = _ := by rw [hcan, hs1, hs2, hα]; ring
  change (g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)).coeff (n : ℤ) = _
  rw [hsplit, HahnSeries.coeff_sub]; dsimp only [D]
  rw [coeff_binom_trinom_div_one_add_zero hn f t (f - t) (f - t) (by omega) y x α,
    coeff_binom_trinom_div_one_add_zero hn f t f (f + t) (by omega) y x α,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_bij (fun p _ ↦ (p.2.1, p.1, p.2.2))
    (fun p hp ↦ by rw [mem_skewTriples] at hp ⊢; dsimp at hp ⊢; omega)
    (fun ⟨a₁, b₁, e₁⟩ _ ⟨a₂, b₂, e₂⟩ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq; rfl)
    (fun ⟨c, d, e⟩ hmem ↦
      ⟨(d, c, e), by rw [mem_skewTriples] at hmem ⊢; dsimp at hmem ⊢; omega, rfl⟩)
    (fun ⟨d, c, e⟩ _ ↦ ?_)
  dsimp only
  rw [show y ^ d * x ^ c * α ^ e = x ^ c * y ^ d * α ^ e by ring, ← mul_sub, ← Rat.cast_sub]
  congr 2
  rw [show (n : ℚ) - c - e + ((f - t : ℕ) : ℚ) = (n : ℚ) - c - e + f - t by
      rw [Nat.cast_sub htf]; ring,
    show (e : ℤ) - ((f - t : ℕ) : ℤ) - 1 = (e : ℤ) - f + t - 1 by omega,
    show (e : ℤ) - ((f - t : ℕ) : ℤ) + ((f - t : ℕ) : ℤ) - 1 = (e : ℤ) - 1 by omega,
    show (e : ℤ) - f + ((f + t : ℕ) : ℤ) - 1 = (e : ℤ) + t - 1 by omega]; ring

/-- **Lemma 26 (`\TZ`)**: for `n ≥ 1`, `f ≤ t`, and `x y α : K` in a characteristic-zero field,
extracts
`[z^n] ((α (z M(z))^(t - f + 2) - α^(f + 1) (z M(z))^(f + t + 2)) /
  ((1 + x z M(z))(1 - α z^2 M(z)^2)))`. -/
theorem coeff_skew_ge_term2 {K : Type*} [Field K] [CharZero K] {n f t : ℕ} (hn : 1 ≤ n)
    (hft : f ≤ t) (x y α : K) :
    ((HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t - f + 2) -
        HahnSeries.C α ^ (f + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f + t + 2)) /
      ((1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
        (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2))).coeff (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((n - 1).factorial : ℚ) / ((n : ℚ) - cde.2.1 - cde.2.2) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - 1) *
              invFact ((cde.2.2 : ℤ) - f + t - 1) -
            ((n - 1).factorial : ℚ) / ((n : ℚ) - cde.2.1 - cde.2.2 + f) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f - 1) *
              invFact ((cde.2.2 : ℤ) + t - 1)) : ℚ) : K) := by
  let D : K⸨X⸩ := 1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2
  let g : K⸨X⸩ :=
    (HahnSeries.C α * single 1 1 ^ (t - f + 2) -
      HahnSeries.C α ^ (f + 1) * single 1 1 ^ (f + t + 2)) /
    ((1 + HahnSeries.C x * single 1 1) * (1 - HahnSeries.C α * single 1 1 ^ 2))
  have hsub : TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α) g =
      (HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t - f + 2) -
        HahnSeries.C α ^ (f + 1) * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (f + t + 2)) /
      ((1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
        (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2)) := by
    simp only [g, map_div₀, map_sub, map_mul, map_pow, map_add,
      map_one (TauCeti.LaurentSeries.substAlgEquiv (motzkinCoord x y α)),
      substAlgEquiv_C, motzkinCoord_laurentSubst_single, mul_pow, mul_assoc]
  rw [← hsub, coeff_subst_z_mul_motzkinGF, show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    zpow_natCast]
  have hsplit : g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2) =
      HahnSeries.C α ^ (0 + 1) * single ((t - f + 2 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) / (1 + HahnSeries.C x * single 1 1)) -
      HahnSeries.C α ^ (f + 1) * single ((f + t + 2 : ℕ) : ℤ) 1 *
        (D ^ (n - 1) / (1 + HahnSeries.C x * single 1 1)) := by
    have hcan : ((1 - HahnSeries.C α * single 1 1 ^ 2) /
        ((1 + HahnSeries.C x * single 1 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)) : K⸨X⸩) =
        1 / (1 + HahnSeries.C x * single 1 1) := by
      rw [mul_comm (1 + HahnSeries.C x * single 1 1),
        div_mul_eq_div_div, div_self (one_sub_C_mul_single_sq_ne_zero α)]
    dsimp only [g]
    calc (HahnSeries.C α * single 1 1 ^ (t - f + 2) -
            HahnSeries.C α ^ (f + 1) * single 1 1 ^ (f + t + 2)) /
          ((1 + HahnSeries.C x * single 1 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)) *
          D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)
        = (HahnSeries.C α * single 1 1 ^ (t - f + 2) -
            HahnSeries.C α ^ (f + 1) * single 1 1 ^ (f + t + 2)) * D ^ (n - 1) *
          ((1 - HahnSeries.C α * single 1 1 ^ 2) /
            ((1 + HahnSeries.C x * single 1 1) * (1 - HahnSeries.C α * single 1 1 ^ 2))) := by ring
      _ = _ := by rw [hcan, single_one_pow, single_one_pow]; ring
  change (g * D ^ (n - 1) * (1 - HahnSeries.C α * single 1 1 ^ 2)).coeff (n : ℤ) = _
  rw [hsplit, HahnSeries.coeff_sub]; dsimp only [D]
  rw [coeff_binom_trinom_div_one_add_zero hn f t 0 (t - f) (by omega) x y α,
    coeff_binom_trinom_div_one_add_zero hn f t f (f + t) (by omega) x y α,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun cde _ ↦ ?_
  rw [← mul_sub, ← Rat.cast_sub]; congr 2
  rw [Nat.cast_zero, add_zero, show (cde.2.2 : ℤ) - (0 : ℕ) - 1 = (cde.2.2 : ℤ) - 1 by omega,
    show (cde.2.2 : ℤ) - (0 : ℕ) + ((t - f : ℕ) : ℤ) - 1 = (cde.2.2 : ℤ) - f + t - 1 by omega,
    show (cde.2.2 : ℤ) - f + ((f + t : ℕ) : ℤ) - 1 = (cde.2.2 : ℤ) + t - 1 by omega]

/-- **Lemma 27 (`\TTA`)**: for `n ≥ 1`, `f ≤ t`, and `x y α : K` with `y ≠ 0 ∨ α ≠ 0` in a
characteristic-zero field, extracts
`[z^n] (α z M(z) ((z M(z))^(t - f) - (z / (1 - x z))^(t - f)) /
  ((y + α z M(z))(1 + y z M(z))))`. -/
theorem coeff_skew_ge_term4 {K : Type*} [Field K] [CharZero K] {n f t : ℕ} (hn : 1 ≤ n)
    (hft : f ≤ t) (x y α : K) (hyα : y ≠ 0 ∨ α ≠ 0) :
    ((HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩) *
        ((single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t - f) -
          (single 1 1 / (1 - HahnSeries.C x * single 1 1)) ^ (t - f))) /
      ((HahnSeries.C y + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
        (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)))).coeff (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((t : ℚ) - f) * ((n - 1).factorial : ℚ) /
              (((cde.2.1 : ℚ) + cde.2.2) * ((n : ℚ) - cde.1 - cde.2.2)) *
              invFact ((n : ℤ) - cde.1 - cde.2.1 - cde.2.2 - 1) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - 1)) : ℚ) : K) := by
  rw [coeff_straight_term3 hn (t - f) x y α hyα]
  have hset : straightTriples n (t - f) = skewTriples n f t := by
    ext p; rw [mem_straightTriples, mem_skewTriples]; omega
  rw [hset]
  exact Finset.sum_congr rfl fun cde _ ↦ by rw [Nat.cast_sub hft]

/-- **Lemma 28 (`\TTB`)**: for `n ≥ 1`, `f ≤ t`, and `x y α : K` in a characteristic-zero field,
extracts
`[z^n] (α (z M(z))^(t - f + 2) / (1 + y z M(z)) *
  (1 - (α z^2 M(z)^2)^f) / (1 - α z^2 M(z)^2))`. -/
theorem coeff_skew_ge_term5 {K : Type*} [Field K] [CharZero K] {n f t : ℕ} (hn : 1 ≤ n)
    (hft : f ≤ t) (x y α : K) :
    ((HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t - f + 2) /
        (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
      ((1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) ^ f) /
        (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2))).coeff (n : ℤ) =
      ∑ cde ∈ skewTriples n f t,
        x ^ cde.1 * y ^ cde.2.1 * α ^ cde.2.2 *
          (((((n - 1).factorial : ℚ) / ((cde.2.1 : ℚ) + cde.2.2 - f + t) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - 1) *
              invFact ((cde.2.2 : ℤ) - f + t - 1) -
            ((n - 1).factorial : ℚ) / ((cde.2.1 : ℚ) + cde.2.2 + t) *
              invFact cde.1 * invFact cde.2.1 * invFact ((cde.2.2 : ℤ) - f - 1) *
              invFact ((cde.2.2 : ℤ) + t - 1)) : ℚ) : K) := by
  have hlhs :
      ((HahnSeries.C α * (single 1 1 * (motzkinGF x y α : K⸨X⸩)) ^ (t - f + 2) /
          (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
        ((1 - (HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) ^ f) /
          (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2))) =
      (HahnSeries.C α * (single 1 1 * (motzkinGF y x α : K⸨X⸩)) ^ (t - f + 2) -
        HahnSeries.C α ^ (f + 1) * (single 1 1 * (motzkinGF y x α : K⸨X⸩)) ^ (f + t + 2)) /
      ((1 + HahnSeries.C y * single 1 1 * (motzkinGF y x α : K⸨X⸩)) *
        (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF y x α : K⸨X⸩) ^ 2)) := by
    rw [motzkinGF_swap_xy x y α]
    set U : K⸨X⸩ := single 1 1 * (motzkinGF x y α : K⸨X⸩)
    have hU2 : HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2 =
        HahnSeries.C α * U ^ 2 := by dsimp only [U]; ring
    have hpow : (HahnSeries.C α * U ^ 2) ^ f * (HahnSeries.C α * U ^ (t - f + 2)) =
        HahnSeries.C α ^ (f + 1) * U ^ (f + t + 2) := by
      rw [mul_pow, ← pow_mul]
      calc HahnSeries.C α ^ f * U ^ (2 * f) * (HahnSeries.C α * U ^ (t - f + 2))
          = (HahnSeries.C α ^ f * HahnSeries.C α) * (U ^ (2 * f) * U ^ (t - f + 2)) := by ring
        _ = HahnSeries.C α ^ (f + 1) * U ^ (f + t + 2) := by
          rw [← pow_succ, ← pow_add, show 2 * f + (t - f + 2) = f + t + 2 by omega]
    rw [hU2, div_mul_div_comm, mul_sub, mul_one, mul_comm (HahnSeries.C α * U ^ (t - f + 2)), hpow]
  rw [hlhs, coeff_skew_ge_term2 hn hft y x α]
  refine Finset.sum_bij (fun p _ ↦ (p.2.1, p.1, p.2.2))
    (fun p hp ↦ by rw [mem_skewTriples] at hp ⊢; dsimp at hp ⊢; omega)
    (fun ⟨a₁, b₁, e₁⟩ _ ⟨a₂, b₂, e₂⟩ _ heq ↦ by
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq; rfl)
    (fun ⟨c, d, e⟩ hmem ↦
      ⟨(d, c, e), by rw [mem_skewTriples] at hmem ⊢; dsimp at hmem ⊢; omega, rfl⟩)
    (fun ⟨d, c, e⟩ hmem ↦ ?_)
  rw [mem_skewTriples] at hmem; dsimp at hmem ⊢
  have hsum_q : (n : ℚ) + f = (d : ℚ) + c + 2 * e + t := by exact_mod_cast hmem.symm
  rw [show y ^ d * x ^ c * α ^ e = x ^ c * y ^ d * α ^ e by ring]
  congr 2
  rw [show (n : ℚ) - c - e = (d : ℚ) + e - f + t by linarith,
    show (d : ℚ) + e - f + t + f = (d : ℚ) + e + t by ring]; ring

end Papers.arxiv_2501_09208
