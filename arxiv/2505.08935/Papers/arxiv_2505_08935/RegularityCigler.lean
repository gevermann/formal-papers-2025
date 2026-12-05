module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max A. Alekseyev, Tewodros Amdeberhan,
   Jeffrey Shallit, Ingrid Vukusic, "On the $p$-adic valuations of values of Legendre
   polynomials", arXiv:2505.08935, https://arxiv.org/abs/2505.08935, DOI:
   https://doi.org/10.1007/s40993-026-00743-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08935.Recurrence

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-Regularity of Legendre Valuations and Cigler's Problem

This module completes the formalization of Alekseyev–Amdeberhan–Shallit–Vukusic
(*On the $p$-adic valuations of values of Legendre polynomials*, `arXiv:2505.08935`):

- Corollary 7: `p`-regularity of `(ν_p(P_n(p)))_{n ≥ 0}` for every prime `p` (unifying the
  affine transition span for `p ≥ 3` with `ν_2(P_n(2)) = (n % 2) - n + s_2(n)` at `p = 2`);
- Theorem 8: resolution of Cigler's congruence problem,
  `ν_p(M_n(p)) = ν_p(P_n(p))` for every `n : ℕ` and prime `p ≥ 3`, deduced via the Möbius
  relation `M_n(x) = (2 - x)^n P_n(x / (2 - x))`.

## Main declarations

- `Papers.arxiv_2505_08935.isKRegular_int_padicValRat_legendre_eval`,
  `Papers.arxiv_2505_08935.isKRegular_rat_padicValRat_legendre_eval` (`Corollary 7`).
- `Papers.arxiv_2505_08935.padicValTop_ciglerPoly_eval_prime`,
  `Papers.arxiv_2505_08935.ciglerPoly_eval_prime_ne_zero`,
  `Papers.arxiv_2505_08935.padicValRat_ciglerPoly_eval_prime`.

## Source correspondence

- `legendre.tex`:
  - Section 3: Corollary 7 (lines 304–306), Theorem `\label{cigler}`.
  - Section 5: proofs of Corollary 7 and Theorem 8.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08935

open Polynomial PaperLib
open scoped Nat

/-! ### Corollary 7: `p`-Regularity of `(ν_p(P_n(p)))_{n ≥ 0}` for Every Prime `p` -/

section LegendreRegularity

private lemma isKRegular_int_of_invariant_finset {k : ℕ} {f : ℕ → ℤ} (S : Finset (ℕ → ℤ))
    (hf : f ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)))
    (hclosed : ∀ g ∈ S, ∀ d < k, (fun n ↦ g (k * n + d)) ∈ Submodule.span ℤ (S : Set (ℕ → ℤ))) :
    Computability.IsKRegular ℤ k f := by
  refine Computability.isKRegular_iff_exists_submodule_fg.mpr
    ⟨Submodule.span ℤ (S : Set (ℕ → ℤ)), Submodule.fg_span S.finite_toSet, hf, ?_⟩
  intro b hb d hd
  change (fun n ↦ b (k * n + d)) ∈ Submodule.span ℤ (S : Set (ℕ → ℤ))
  induction hb using Submodule.span_induction with
  | mem g hg => exact hclosed g hg d hd
  | zero => exact (Submodule.span ℤ (S : Set (ℕ → ℤ))).zero_mem
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => exact Submodule.smul_mem _ r hx

private lemma parityInt_isKRegular :
    Computability.IsKRegular ℤ 2 fun n : ℕ ↦ ((n % 2 : ℕ) : ℤ) := by
  classical
  let e : ℕ → ℤ := fun n ↦ ((n % 2 : ℕ) : ℤ)
  let c₁ : ℕ → ℤ := fun _ ↦ 1
  let S : Finset (ℕ → ℤ) := {e, c₁}
  have heS : e ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) :=
    Submodule.subset_span (by simp [S])
  have hcS : c₁ ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) :=
    Submodule.subset_span (by simp [S])
  refine isKRegular_int_of_invariant_finset S heS ?_
  intro g hg d hd
  rcases Finset.mem_insert.mp hg with rfl | hg'
  · have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with rfl | rfl
    · have he0 : (fun n ↦ e (2 * n + 0)) = 0 := by
        funext n
        simp [e]
      rw [he0]
      exact (Submodule.span ℤ (S : Set (ℕ → ℤ))).zero_mem
    · have he1 : (fun n ↦ e (2 * n + 1)) = c₁ := by
        funext n
        simp [e, c₁]
      rw [he1]
      exact hcS
  · rw [Finset.mem_singleton.mp hg']
    simpa [c₁] using hcS

private lemma sum_digits_two_isKRegular :
    Computability.IsKRegular ℤ 2 fun n : ℕ ↦ (((2 : ℕ).digits n).sum : ℤ) := by
  classical
  let s : ℕ → ℤ := fun n ↦ (((2 : ℕ).digits n).sum : ℤ)
  let c₁ : ℕ → ℤ := fun _ ↦ 1
  let S : Finset (ℕ → ℤ) := {s, c₁}
  have hsS : s ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) :=
    Submodule.subset_span (by simp [S])
  have hcS : c₁ ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) :=
    Submodule.subset_span (by simp [S])
  refine isKRegular_int_of_invariant_finset S hsS ?_
  intro g hg d hd
  rcases Finset.mem_insert.mp hg with rfl | hg'
  · have heq : (fun n ↦ s (2 * n + d)) = s + (d : ℤ) • c₁ := by
      funext n
      change (((2 : ℕ).digits (2 * n + d)).sum : ℤ) =
        (((2 : ℕ).digits n).sum : ℤ) + (d : ℤ) * 1
      rw [Nat.mul_comm 2 n, sum_digits_mul_add n hd, Nat.cast_add, mul_one]
    rw [heq]
    exact Submodule.add_mem _ hsS (Submodule.smul_mem _ (d : ℤ) hcS)
  · rw [Finset.mem_singleton.mp hg']
    simpa [c₁] using hcS

/-- For every prime `p`, the integer sequence `n ↦ padicValRat p ((Polynomial.legendre n).eval p)`
is `(ℤ, p)`-regular. -/
theorem isKRegular_int_padicValRat_legendre_eval {p : ℕ} (hp : p.Prime) :
    Computability.IsKRegular ℤ p fun n ↦ padicValRat p ((Polynomial.legendre n).eval (p : ℚ)) := by
  classical
  by_cases hp3 : 3 ≤ p
  · have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    let f : ℕ → ℤ := fun n ↦ padicValRat p ((Polynomial.legendre n).eval (p : ℚ))
    let e : ℕ → ℤ := fun n ↦ ((n % 2 : ℕ) : ℤ)
    let c₁ : ℕ → ℤ := fun _ ↦ 1
    let S : Finset (ℕ → ℤ) := {f, e, c₁}
    refine isKRegular_int_of_invariant_finset S (Submodule.subset_span (by simp [S, f])) ?_
    intro g hg d hd
    have hfS : f ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) :=
      Submodule.subset_span (by simp [S])
    have heS : e ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) :=
      Submodule.subset_span (by simp [S])
    have hcS : c₁ ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) :=
      Submodule.subset_span (by simp [S])
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · by_cases hde : Even d
      · have heq : (fun n ↦ f (p * n + d)) = f + e := by
          funext n
          simpa [f, e, hde] using padicValRat_legendre_eval_mul_add hp hp3 n hd
        rw [heq]
        exact Submodule.add_mem _ hfS heS
      · have heq : (fun n ↦ f (p * n + d)) = f + c₁ - e := by
          funext n
          change padicValRat p ((Polynomial.legendre (p * n + d)).eval (p : ℚ)) =
            f n + 1 - ((n % 2 : ℕ) : ℤ)
          simpa [f, e, c₁, hde] using padicValRat_legendre_eval_mul_add hp hp3 n hd
        rw [heq]
        exact Submodule.sub_mem _ (Submodule.add_mem _ hfS hcS) heS
    · rcases Finset.mem_insert.mp hg' with rfl | hg''
      · by_cases hde : Even d
        · have heq : (fun n ↦ e (p * n + d)) = e := by
            funext n
            have hd2 : d % 2 = 0 := Nat.even_iff.mp hde
            change (((p * n + d) % 2 : ℕ) : ℤ) = ((n % 2 : ℕ) : ℤ)
            have hmod : (p * n + d) % 2 = n % 2 := by
              rw [Nat.add_mod, Nat.mul_mod, hp_odd, hd2]
              omega
            rw [hmod]
          rw [heq]
          exact heS
        · have heq : (fun n ↦ e (p * n + d)) = c₁ - e := by
            funext n
            have hd2 : d % 2 = 1 := Nat.not_even_iff_odd.mp hde |> Nat.odd_iff.mp
            change (((p * n + d) % 2 : ℕ) : ℤ) = 1 - ((n % 2 : ℕ) : ℤ)
            have hmod : (p * n + d) % 2 = 1 - n % 2 := by
              rw [Nat.add_mod, Nat.mul_mod, hp_odd, hd2]
              omega
            rw [hmod]
            omega
          rw [heq]
          exact Submodule.sub_mem _ hcS heS
      · rw [Finset.mem_singleton.mp hg'']
        simpa [c₁] using hcS
  · have hp2 : p = 2 := by
      have := hp.two_le
      omega
    subst hp2
    have hformula :
        (fun n ↦ padicValRat 2 ((Polynomial.legendre n).eval ((2 : ℕ) : ℚ))) =
          (fun n : ℕ ↦ ((n % 2 : ℕ) : ℤ)) -
            ((fun n : ℕ ↦ (n : ℤ)) - fun n : ℕ ↦ (((2 : ℕ).digits n).sum : ℤ)) := by
      funext n
      have h2 := padicValRat_legendre_eval_two n
      have hleg := legendre_multiplicity_factorial_digitSum Nat.prime_two n
      have hd_le := Nat.digit_sum_le 2 n
      have hfac_z : (multiplicity 2 (n !) : ℤ) = (n : ℤ) - (((2 : ℕ).digits n).sum : ℤ) := by
        omega
      change padicValRat 2 ((Polynomial.legendre n).eval 2) =
        ((n % 2 : ℕ) : ℤ) - ((n : ℤ) - (((2 : ℕ).digits n).sum : ℤ))
      omega
    rw [hformula]
    exact parityInt_isKRegular.sub
      ((Computability.isKRegular_natCast ℤ 2).sub sum_digits_two_isKRegular)

/-- For every prime `p`, the rational valuation sequence
`n ↦ (padicValRat p ((Polynomial.legendre n).eval p) : ℚ)` is `(ℚ, p)`-regular. -/
theorem isKRegular_rat_padicValRat_legendre_eval {p : ℕ} (hp : p.Prime) :
    Computability.IsKRegular ℚ p fun n ↦
      (padicValRat p ((Polynomial.legendre n).eval (p : ℚ)) : ℚ) :=
  Computability.isKRegular_rat_iff_int.mpr (isKRegular_int_padicValRat_legendre_eval hp)

end LegendreRegularity

/-! ### Cigler's Problem -/

section CiglerProblem

private lemma padicValTop_two_sub_prime {p : ℕ} (hp3 : 3 ≤ p) :
    padicValTop p (2 - (p : ℚ)) = 0 := by
  have hsub : (2 : ℚ) - (p : ℚ) = -((p - 2 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_two]
    ring
  have hndvd : ¬ p ∣ p - 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hmult : multiplicity p (p - 2) = 0 := multiplicity_eq_zero_of_not_dvd hndvd
  rw [hsub, padicValTop_neg, padicValTop_natCast_of_ne_zero p (by omega), hmult, Nat.cast_zero]

private lemma padicValTop_prime_div_two_sub_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    padicValTop p ((p : ℚ) / (2 - (p : ℚ))) = 1 := by
  have hne : (2 : ℚ) - (p : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : 2 ≠ p))
  have h0 : padicValTop p (2 - (p : ℚ)) = 0 := padicValTop_two_sub_prime hp3
  have hr0 : padicValRat p (2 - (p : ℚ)) = 0 := by
    rw [padicValTop_of_ne_zero p hne] at h0
    exact WithTop.coe_eq_coe.mp h0
  rw [padicValTop_div hp (p : ℚ) hne, hr0, neg_zero, WithTop.coe_zero, add_zero,
    padicValTop_self hp]

/-- For every odd prime `p ≥ 3` and every `n : ℕ`, the extended `p`-adic valuation of the Cigler
polynomial evaluation `M_n(p)` equals that of `P_n(p)`. -/
theorem padicValTop_ciglerPoly_eval_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (n : ℕ) :
    padicValTop p ((ciglerPoly n).eval (p : ℚ)) =
      padicValTop p ((Polynomial.legendre n).eval (p : ℚ)) := by
  have hx : (p : ℚ) ≠ 2 := by exact_mod_cast (by omega : p ≠ 2)
  have h0 : padicValTop p (2 - (p : ℚ)) = 0 := padicValTop_two_sub_prime hp3
  have hr : padicValTop p ((p : ℚ) / (2 - (p : ℚ))) = 1 :=
    padicValTop_prime_div_two_sub_prime hp hp3
  have hleg_r := padicValTop_legendre_eval_eq hp (r := (p : ℚ) / (2 - (p : ℚ))) (by rw [hr]) n
  have hleg_p := padicValTop_legendre_eval_eq hp (r := (p : ℚ)) (by rw [padicValTop_self hp]) n
  have hnp1 :
      padicValTop p (((p : ℚ) / (2 - (p : ℚ))) * (n + 1)) =
        padicValTop p ((p : ℚ) * (n + 1)) := by
    rw [padicValTop_mul hp, padicValTop_mul hp, hr, padicValTop_self hp]
  rw [ciglerPoly_eval_eq_mul_legendre n hx, padicValTop_mul hp, padicValTop_pow hp, h0,
    smul_zero, zero_add, hleg_r, hleg_p, hnp1]

/-- For every odd prime `p ≥ 3` and `n : ℕ`, the Cigler polynomial value `M_n(p)` is nonzero. -/
theorem ciglerPoly_eval_prime_ne_zero {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (n : ℕ) :
    (ciglerPoly n).eval (p : ℚ) ≠ 0 := by
  rw [← padicValTop_ne_top_iff p, padicValTop_ciglerPoly_eval_prime hp hp3 n,
    padicValTop_ne_top_iff p]
  exact legendre_eval_prime_ne_zero hp n

/-- For every odd prime `p ≥ 3` and `n : ℕ`, the rational `p`-adic valuation of the Cigler
polynomial value `M_n(p)` equals that of `P_n(p)`. -/
theorem padicValRat_ciglerPoly_eval_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (n : ℕ) :
    padicValRat p ((ciglerPoly n).eval (p : ℚ)) =
      padicValRat p ((Polynomial.legendre n).eval (p : ℚ)) := by
  have htop := padicValTop_ciglerPoly_eval_prime hp hp3 n
  rw [padicValTop_of_ne_zero p (ciglerPoly_eval_prime_ne_zero hp hp3 n),
    padicValTop_legendre_eval_prime hp n] at htop
  exact WithTop.coe_eq_coe.mp htop

end CiglerProblem

/-! ### Non-Vacuity Witnesses (Intended Domain) -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness instantiating `p`-regularity of `(ν_p(P_n(p)))_{n ≥ 0}` at
both an odd prime (`p = 3`) and the even prime (`p = 2`). -/
theorem witness_isKRegular_legendre_three_and_two :
    Computability.IsKRegular ℚ 3
        (fun n ↦ (padicValRat 3 ((Polynomial.legendre n).eval 3) : ℚ)) ∧
      Computability.IsKRegular ℚ 2
        (fun n ↦ (padicValRat 2 ((Polynomial.legendre n).eval 2) : ℚ)) :=
  ⟨by simpa using isKRegular_rat_padicValRat_legendre_eval Nat.prime_three,
    by simpa using isKRegular_rat_padicValRat_legendre_eval Nat.prime_two⟩

/-- Concrete intended-domain witness for equality of `p`-adic valuations of Cigler and Legendre
polynomial evaluations at `p = 5`, `n = 5` (where `5 / (2 - 5) = -5 / 3 ≠ 5`, yet
`ν_5(M_5(5)) = 2 = ν_5(P_5(5))`). -/
theorem witness_ciglerPoly_eval_five_five :
    padicValRat 5 ((ciglerPoly 5).eval 5) = 2 := by
  have hp : Nat.Prime 5 := by decide
  rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, padicValRat_ciglerPoly_eval_prime hp (by decide) 5]
  exact witness_legendre_eval_five_five

end NonVacuityWitnesses

end Papers.arxiv_2505_08935
