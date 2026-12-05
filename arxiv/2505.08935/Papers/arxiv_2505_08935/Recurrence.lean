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

public import PaperLib.Computability.RegularSequence.Basic
public import PaperLib.Computability.RegularSequence.Closure
public import PaperLib.Computability.RegularSequence.ModularReduction
public import Papers.arxiv_2505_08935.PrimeValuations

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Binomial `p`-Regularity, Base-`p` Affine Recurrence, and Shallit's Conjecture

This module proves the Section 1 central-binomial example, Theorem 6, and
Conjecture 1 of Alekseyev–Amdeberhan–Shallit–Vukusic (*On the $p$-adic
valuations of values of Legendre polynomials*, `arXiv:2505.08935`):

- the Section 1 regularity remark for central binomial coefficients: the `p`-kernel of
  `n ↦ ν_p(C(2n, n))` is spanned (over `ℤ` and over `ℚ`) by `n ↦ ν_p(C(2n, n))`,
  `n ↦ ν_p(C(2(pn + p - 1), pn + p - 1))`, and the constant sequence `1`, so both
  `n ↦ (multiplicity p ((2 * n).choose n) : ℤ)` and
  `n ↦ (padicValRat p ((2 * n).choose n : ℚ) : ℚ)` are `p`-regular for every prime `p`;
- Theorem 6: the base-`p` affine recurrence for `f(n) := ν_p(P_n(p))` at
  any odd prime `p ≥ 3`:
  `f (p * n + a) = if Even a then f n + (n % 2) else f n + 1 - (n % 2)` for `a < p`;
- Conjecture 1 (`\label{jeffcon}`, proved): Shallit's `3`-adic recurrence on central Delannoy
  numbers `a(n) = P_n(3)`, obtained by specializing Theorem 6 to `p = 3`.

## Main declarations

- `Papers.arxiv_2505_08935.kernel_multiplicity_centralBinom_span_eq`,
  `Papers.arxiv_2505_08935.kernel_padicValRat_centralBinom_span_eq`,
  `Papers.arxiv_2505_08935.isKRegular_int_multiplicity_centralBinom`,
  `Papers.arxiv_2505_08935.isKRegular_rat_padicValRat_centralBinom` (Section 1 remark).
- `Papers.arxiv_2505_08935.padicValRat_legendre_eval_mul_add`,
  `Papers.arxiv_2505_08935.padicValTop_legendre_eval_mul_add`.
- `Papers.arxiv_2505_08935.shallitConjecture`,
  `Papers.arxiv_2505_08935.shallitConjecture_multiplicity`.

## Source correspondence

- `legendre.tex`:
  - Section 1 (`c(n) = C(2n, n)` is `p`-regular, lines 161–164).
  - Section 2: Conjecture `\label{jeffcon}`.
  - Section 3: Theorem `\label{thm:main}`.
  - Section 5: proofs of Theorem 6 and Conjecture 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08935

open Polynomial PaperLib
open scoped Nat

/-! ### Section 1 Remark: `p`-Regularity of Central Binomial Valuations -/

section CentralBinomRemark

private lemma centralBinom_sub_one_mul_multiplicity {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((p : ℤ) - 1) * (multiplicity p ((2 * n).choose n) : ℤ) =
      2 * ((p.digits n).sum : ℤ) - ((p.digits (2 * n)).sum : ℤ) := by
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.one_lt.ne')
  have hk := kummer_multiplicity_choose hp (n := 2 * n) (k := n) (by omega)
  rw [show 2 * n - n = n by omega] at hk
  refine Rat.intCast_inj.mp ?_
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
  rw [hk, mul_div_cancel₀ _ hp1]
  ring

private lemma centralBinom_sub_one_mul_shift {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((p : ℤ) - 1) *
        (multiplicity p ((2 * (p * n + (p - 1))).choose (p * n + (p - 1))) : ℤ) =
      2 * ((p.digits n).sum : ℤ) - ((p.digits (2 * n + 1)).sum : ℤ) + (p : ℤ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : (p.digits (p * n + (p - 1))).sum = (p.digits n).sum + (p - 1) := by
    rw [Nat.mul_comm p n]
    exact sum_digits_mul_add n (a := p - 1) (by omega)
  have heq2 : 2 * (p * n + (p - 1)) = (2 * n + 1) * p + (p - 2) := by
    have h2 : 2 * (p * n + (p - 1)) + 2 = ((2 * n + 1) * p + (p - 2)) + 2 := by
      calc
        2 * (p * n + (p - 1)) + 2 = 2 * (p * n) + (2 * (p - 1) + 2) := by ring
        _ = 2 * (p * n) + 2 * p := by rw [show 2 * (p - 1) + 2 = 2 * p by omega]
        _ = (2 * n + 1) * p + p := by ring
        _ = ((2 * n + 1) * p + (p - 2)) + 2 := by rw [add_assoc, Nat.sub_add_cancel hp2]
    exact Nat.add_right_cancel h2
  have h2 : (p.digits (2 * (p * n + (p - 1)))).sum = (p.digits (2 * n + 1)).sum + (p - 2) := by
    rw [heq2]
    exact sum_digits_mul_add (2 * n + 1) (a := p - 2) (by omega)
  have hbase := centralBinom_sub_one_mul_multiplicity hp (p * n + (p - 1))
  have h1z : ((p.digits (p * n + (p - 1))).sum : ℤ) = ((p.digits n).sum : ℤ) + (p : ℤ) - 1 := by
    rw [h1, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have h2z :
      ((p.digits (2 * (p * n + (p - 1)))).sum : ℤ) =
        ((p.digits (2 * n + 1)).sum : ℤ) + (p : ℤ) - 2 := by
    rw [h2, Nat.cast_add, Nat.cast_sub hp2, Nat.cast_ofNat]
    ring
  rw [hbase, h1z, h2z]
  ring

private lemma centralBinom_mul_add_eq {p : ℕ} (hp : p.Prime) (n : ℕ) {a : ℕ} (ha : a < p) :
    (multiplicity p ((2 * (p * n + a)).choose (p * n + a)) : ℤ) =
      if 2 * a < p then (multiplicity p ((2 * n).choose n) : ℤ)
      else (multiplicity p ((2 * (p * n + (p - 1))).choose (p * n + (p - 1))) : ℤ) := by
  have hp1_ne : (p : ℤ) - 1 ≠ 0 := by have := hp.two_le; omega
  refine mul_left_cancel₀ hp1_ne ?_
  have hs1 : (p.digits (p * n + a)).sum = (p.digits n).sum + a := by
    rw [Nat.mul_comm p n]
    exact sum_digits_mul_add n ha
  have hs1_z : ((p.digits (p * n + a)).sum : ℤ) = ((p.digits n).sum : ℤ) + (a : ℤ) := by
    rw [hs1, Nat.cast_add]
  have hLHS := centralBinom_sub_one_mul_multiplicity hp (p * n + a)
  by_cases h2a : 2 * a < p
  · rw [ite_eq_left h2a]
    have hs2 : (p.digits (2 * (p * n + a))).sum = (p.digits (2 * n)).sum + 2 * a := by
      rw [show 2 * (p * n + a) = (2 * n) * p + 2 * a by ring]
      exact sum_digits_mul_add (2 * n) h2a
    have hs2_z :
        ((p.digits (2 * (p * n + a))).sum : ℤ) = ((p.digits (2 * n)).sum : ℤ) + 2 * (a : ℤ) := by
      rw [hs2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hRHS := centralBinom_sub_one_mul_multiplicity hp n
    rw [hLHS, hs1_z, hs2_z, hRHS]
    ring
  · rw [ite_eq_right h2a]
    have heq2 : 2 * (p * n + a) = (2 * n + 1) * p + (2 * a - p) := by
      have hp_eq : 2 * (p * n + a) + p = ((2 * n + 1) * p + (2 * a - p)) + p := by
        calc
          2 * (p * n + a) + p = (2 * n + 1) * p + 2 * a := by ring
          _ = ((2 * n + 1) * p + (2 * a - p)) + p := by
            rw [add_assoc, Nat.sub_add_cancel (by omega)]
      exact Nat.add_right_cancel hp_eq
    have hs2 : (p.digits (2 * (p * n + a))).sum = (p.digits (2 * n + 1)).sum + (2 * a - p) := by
      rw [heq2]
      exact sum_digits_mul_add (2 * n + 1) (by omega)
    have hs2_z :
        ((p.digits (2 * (p * n + a))).sum : ℤ) =
          ((p.digits (2 * n + 1)).sum : ℤ) + 2 * (a : ℤ) - (p : ℤ) := by
      rw [hs2, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hRHS := centralBinom_sub_one_mul_shift hp n
    rw [hLHS, hs1_z, hs2_z, hRHS]
    ring

private lemma centralBinom_shift_mul_add_eq {p : ℕ} (hp : p.Prime) (n : ℕ) {b : ℕ} (hb : b < p) :
    (multiplicity p
        ((2 * (p * (p * n + b) + (p - 1))).choose (p * (p * n + b) + (p - 1))) : ℤ) =
      if 2 * b + 1 < p then (multiplicity p ((2 * n).choose n) : ℤ) + 1
      else (multiplicity p ((2 * (p * n + (p - 1))).choose (p * n + (p - 1))) : ℤ) + 1 := by
  have hp1_ne : (p : ℤ) - 1 ≠ 0 := by have := hp.two_le; omega
  refine mul_left_cancel₀ hp1_ne ?_
  have hs1 : (p.digits (p * n + b)).sum = (p.digits n).sum + b := by
    rw [Nat.mul_comm p n]
    exact sum_digits_mul_add n hb
  have hs1_z : ((p.digits (p * n + b)).sum : ℤ) = ((p.digits n).sum : ℤ) + (b : ℤ) := by
    rw [hs1, Nat.cast_add]
  have hLHS := centralBinom_sub_one_mul_shift hp (p * n + b)
  by_cases h2b : 2 * b + 1 < p
  · rw [ite_eq_left h2b]
    have hs2 : (p.digits (2 * (p * n + b) + 1)).sum = (p.digits (2 * n)).sum + (2 * b + 1) := by
      rw [show 2 * (p * n + b) + 1 = (2 * n) * p + (2 * b + 1) by ring]
      exact sum_digits_mul_add (2 * n) h2b
    have hs2_z :
        ((p.digits (2 * (p * n + b) + 1)).sum : ℤ) =
          ((p.digits (2 * n)).sum : ℤ) + 2 * (b : ℤ) + 1 := by
      rw [hs2, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      ring
    have hRHS := centralBinom_sub_one_mul_multiplicity hp n
    rw [show ((p : ℤ) - 1) * ((multiplicity p ((2 * n).choose n) : ℤ) + 1) =
        ((p : ℤ) - 1) * (multiplicity p ((2 * n).choose n) : ℤ) + ((p : ℤ) - 1) by ring,
      hLHS, hs1_z, hs2_z, hRHS]
    ring
  · rw [ite_eq_right h2b]
    have heq2 : 2 * (p * n + b) + 1 = (2 * n + 1) * p + (2 * b + 1 - p) := by
      have hp_eq : 2 * (p * n + b) + 1 + p = ((2 * n + 1) * p + (2 * b + 1 - p)) + p := by
        calc
          2 * (p * n + b) + 1 + p = (2 * n + 1) * p + (2 * b + 1) := by ring
          _ = ((2 * n + 1) * p + (2 * b + 1 - p)) + p := by
            rw [add_assoc, Nat.sub_add_cancel (by omega)]
      exact Nat.add_right_cancel hp_eq
    have hs2 :
        (p.digits (2 * (p * n + b) + 1)).sum = (p.digits (2 * n + 1)).sum + (2 * b + 1 - p) := by
      rw [heq2]
      exact sum_digits_mul_add (2 * n + 1) (by omega)
    have hs2_z :
        ((p.digits (2 * (p * n + b) + 1)).sum : ℤ) =
          ((p.digits (2 * n + 1)).sum : ℤ) + 2 * (b : ℤ) + 1 - (p : ℤ) := by
      rw [hs2, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      ring
    have hRHS := centralBinom_sub_one_mul_shift hp n
    rw [show ((p : ℤ) - 1) *
        ((multiplicity p ((2 * (p * n + (p - 1))).choose (p * n + (p - 1))) : ℤ) + 1) =
        ((p : ℤ) - 1) *
          (multiplicity p ((2 * (p * n + (p - 1))).choose (p * n + (p - 1))) : ℤ) +
          ((p : ℤ) - 1) by ring,
      hLHS, hs1_z, hs2_z, hRHS]
    ring

/-- For every prime `p`, the `ℤ`-submodule of `ℕ → ℤ` generated by the `p`-kernel of
`n ↦ multiplicity p ((2 * n).choose n)` equals the `ℤ`-span of
`n ↦ multiplicity p ((2 * n).choose n)`, its shifted decimation
`n ↦ multiplicity p ((2 * (p * n + p - 1)).choose (p * n + p - 1))`,
and the constant sequence `1`. -/
theorem kernel_multiplicity_centralBinom_span_eq {p : ℕ} (hp : p.Prime) :
    let v : ℕ → ℤ := fun n ↦ (multiplicity p ((2 * n).choose n) : ℤ)
    let w : ℕ → ℤ := fun n ↦ v (p * n + (p - 1))
    Submodule.span ℤ (TauCeti.kernel p v) =
      Submodule.span ℤ ({v, w, fun _ ↦ (1 : ℤ)} : Set (ℕ → ℤ)) := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  intro v w
  let c₁ : ℕ → ℤ := fun _ ↦ 1
  let S : Finset (ℕ → ℤ) := {v, w, c₁}
  have hScoe : (S : Set (ℕ → ℤ)) = {v, w, c₁} := by simp [S]
  suffices h : Submodule.span ℤ (TauCeti.kernel p v) = Submodule.span ℤ (S : Set (ℕ → ℤ)) by
    simpa [hScoe, c₁] using h
  have hvS : v ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) :=
    Submodule.subset_span (by simp [S])
  have hwS : w ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) :=
    Submodule.subset_span (by simp [S])
  have hcS : c₁ ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) :=
    Submodule.subset_span (by simp [S])
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    have hinv :
        ∀ g ∈ (Submodule.span ℤ (S : Set (ℕ → ℤ)) : Set (ℕ → ℤ)),
          ∀ d < p,
            (fun n ↦ g (p * n + d)) ∈ (Submodule.span ℤ (S : Set (ℕ → ℤ)) : Set (ℕ → ℤ)) := by
      intro g hg d hd
      change (fun n ↦ g (p * n + d)) ∈ Submodule.span ℤ (S : Set (ℕ → ℤ))
      change g ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) at hg
      induction hg using Submodule.span_induction with
      | mem s hs =>
        have hv_trans :
            ∀ d' < p, (fun n ↦ v (p * n + d')) ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) := by
          intro d' hd'
          by_cases h2d : 2 * d' < p
          · convert hvS using 1
            funext n
            simpa [v, h2d] using centralBinom_mul_add_eq hp n hd'
          · convert hwS using 1
            funext n
            simpa [v, w, h2d] using centralBinom_mul_add_eq hp n hd'
        have hw_trans :
            ∀ d' < p, (fun n ↦ w (p * n + d')) ∈ Submodule.span ℤ (S : Set (ℕ → ℤ)) := by
          intro d' hd'
          by_cases h2d : 2 * d' + 1 < p
          · convert Submodule.add_mem _ hvS hcS using 1
            funext n
            simpa [v, w, c₁, h2d] using centralBinom_shift_mul_add_eq hp n hd'
          · convert Submodule.add_mem _ hwS hcS using 1
            funext n
            simpa [v, w, c₁, h2d] using centralBinom_shift_mul_add_eq hp n hd'
        simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact hv_trans d hd
        · exact hw_trans d hd
        · simpa [c₁] using hcS
      | zero => exact (Submodule.span ℤ (S : Set (ℕ → ℤ))).zero_mem
      | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r _ _ hx => exact Submodule.smul_mem _ r hx
    exact TauCeti.kernel_subset_of_mem_of_forall hvS hinv
  · refine Submodule.span_le.mpr ?_
    rintro g hg
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact Submodule.subset_span (TauCeti.self_mem_kernel p v)
    · exact Submodule.subset_span (TauCeti.apply_mul_add_mem_kernel (a := v) (by omega))
    · have hw0 : (fun n ↦ w (p * n + 0)) ∈ TauCeti.kernel p v := by
        refine TauCeti.mem_kernel.mpr ⟨2, p - 1, ?_, ?_⟩
        · have hpp : p ≤ p * p := Nat.le_mul_self p
          rw [sq]
          omega
        · funext n
          change v (p * (p * n + 0) + (p - 1)) = v (p ^ 2 * n + (p - 1))
          congr 1
          ring
      have hdiff : c₁ = (fun n ↦ w (p * n + 0)) - v := by
        funext n
        change (1 : ℤ) =
          (multiplicity p
            ((2 * (p * (p * n + 0) + (p - 1))).choose (p * (p * n + 0) + (p - 1))) : ℤ) -
            (multiplicity p ((2 * n).choose n) : ℤ)
        have hstep := centralBinom_shift_mul_add_eq hp n (b := 0) hp.pos
        have hlt : 2 * 0 + 1 < p := by omega
        rw [ite_eq_left hlt] at hstep
        omega
      rw [hdiff]
      exact Submodule.sub_mem _ (Submodule.subset_span hw0)
        (Submodule.subset_span (TauCeti.self_mem_kernel p v))

/-- Rational `ℚ`-span counterpart of `kernel_multiplicity_centralBinom_span_eq`: the `ℚ`-span of
the `p`-kernel of `n ↦ (padicValRat p ((2 * n).choose n : ℚ) : ℚ)` equals the `ℚ`-span of
`n ↦ ν_p(C(2n, n))`, `n ↦ ν_p(C(2(pn + p - 1), pn + p - 1))`, and the constant sequence `1`. -/
theorem kernel_padicValRat_centralBinom_span_eq {p : ℕ} (hp : p.Prime) :
    let v : ℕ → ℚ := fun n ↦ (padicValRat p ((2 * n).choose n : ℚ) : ℚ)
    let w : ℕ → ℚ := fun n ↦ v (p * n + (p - 1))
    Submodule.span ℚ (TauCeti.kernel p v) =
      Submodule.span ℚ ({v, w, fun _ ↦ (1 : ℚ)} : Set (ℕ → ℚ)) := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  intro v w
  let v₀ : ℕ → ℤ := fun n ↦ (multiplicity p ((2 * n).choose n) : ℤ)
  let c₁ : ℕ → ℚ := fun _ ↦ 1
  let S : Finset (ℕ → ℚ) := {v, w, c₁}
  have hv_cast : ∀ n, v n = (v₀ n : ℚ) := fun n ↦ by simp [v, v₀, padicValRat.of_nat]
  have hw_cast : ∀ n, w n = (v₀ (p * n + (p - 1)) : ℚ) := fun n ↦ hv_cast _
  have hScoe : (S : Set (ℕ → ℚ)) = {v, w, c₁} := by simp [S]
  suffices h : Submodule.span ℚ (TauCeti.kernel p v) = Submodule.span ℚ (S : Set (ℕ → ℚ)) by
    simpa [hScoe, c₁] using h
  have hvS : v ∈ Submodule.span ℚ (S : Set (ℕ → ℚ)) := Submodule.subset_span (by simp [S])
  have hwS : w ∈ Submodule.span ℚ (S : Set (ℕ → ℚ)) := Submodule.subset_span (by simp [S])
  have hcS : c₁ ∈ Submodule.span ℚ (S : Set (ℕ → ℚ)) := Submodule.subset_span (by simp [S])
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    have hinv :
        ∀ g ∈ (Submodule.span ℚ (S : Set (ℕ → ℚ)) : Set (ℕ → ℚ)),
          ∀ d < p,
            (fun n ↦ g (p * n + d)) ∈ (Submodule.span ℚ (S : Set (ℕ → ℚ)) : Set (ℕ → ℚ)) := by
      intro g hg d hd
      change (fun n ↦ g (p * n + d)) ∈ Submodule.span ℚ (S : Set (ℕ → ℚ))
      change g ∈ Submodule.span ℚ (S : Set (ℕ → ℚ)) at hg
      induction hg using Submodule.span_induction with
      | mem s hs =>
        have hv_trans :
            ∀ d' < p, (fun n ↦ v (p * n + d')) ∈ Submodule.span ℚ (S : Set (ℕ → ℚ)) := by
          intro d' hd'
          by_cases h2d : 2 * d' < p
          · convert hvS using 1
            funext n
            rw [hv_cast, hv_cast]
            have hstep := congrArg (Int.cast (R := ℚ)) (centralBinom_mul_add_eq hp n hd')
            simpa [v₀, h2d] using hstep
          · convert hwS using 1
            funext n
            rw [hv_cast, hw_cast]
            have hstep := congrArg (Int.cast (R := ℚ)) (centralBinom_mul_add_eq hp n hd')
            simpa [v₀, h2d] using hstep
        have hw_trans :
            ∀ d' < p, (fun n ↦ w (p * n + d')) ∈ Submodule.span ℚ (S : Set (ℕ → ℚ)) := by
          intro d' hd'
          by_cases h2d : 2 * d' + 1 < p
          · convert Submodule.add_mem _ hvS hcS using 1
            funext n
            have hstep := congrArg (Int.cast (R := ℚ)) (centralBinom_shift_mul_add_eq hp n hd')
            simp only [Pi.add_apply, hv_cast, hw_cast, c₁]
            simpa [v₀, h2d] using hstep
          · convert Submodule.add_mem _ hwS hcS using 1
            funext n
            have hstep := congrArg (Int.cast (R := ℚ)) (centralBinom_shift_mul_add_eq hp n hd')
            simp only [Pi.add_apply, hw_cast, c₁]
            simpa [v₀, h2d] using hstep
        simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact hv_trans d hd
        · exact hw_trans d hd
        · simpa [c₁] using hcS
      | zero => exact (Submodule.span ℚ (S : Set (ℕ → ℚ))).zero_mem
      | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul r _ _ hx => exact Submodule.smul_mem _ r hx
    exact TauCeti.kernel_subset_of_mem_of_forall hvS hinv
  · refine Submodule.span_le.mpr ?_
    rintro g hg
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact Submodule.subset_span (TauCeti.self_mem_kernel p v)
    · exact Submodule.subset_span (TauCeti.apply_mul_add_mem_kernel (a := v) (by omega))
    · have hw0 : (fun n ↦ w (p * n + 0)) ∈ TauCeti.kernel p v := by
        refine TauCeti.mem_kernel.mpr ⟨2, p - 1, ?_, ?_⟩
        · have hpp : p ≤ p * p := Nat.le_mul_self p
          rw [sq]
          omega
        · funext n
          change v (p * (p * n + 0) + (p - 1)) = v (p ^ 2 * n + (p - 1))
          congr 1
          ring
      have hdiff : c₁ = (fun n ↦ w (p * n + 0)) - v := by
        funext n
        have hstep := congrArg (Int.cast (R := ℚ))
          (centralBinom_shift_mul_add_eq hp n (b := 0) hp.pos)
        have hlt : 2 * 0 + 1 < p := by omega
        rw [ite_eq_left hlt, Int.cast_add, Int.cast_one] at hstep
        simp only [Pi.sub_apply, hw_cast, hv_cast, c₁, v₀]
        rw [hstep]
        ring
      rw [hdiff]
      exact Submodule.sub_mem _ (Submodule.subset_span hw0)
        (Submodule.subset_span (TauCeti.self_mem_kernel p v))

/-- For every prime `p`, the integer central-binomial valuation sequence
`n ↦ (multiplicity p ((2 * n).choose n) : ℤ)` is `(ℤ, p)`-regular. -/
theorem isKRegular_int_multiplicity_centralBinom {p : ℕ} (hp : p.Prime) :
    Computability.IsKRegular ℤ p fun n ↦ (multiplicity p ((2 * n).choose n) : ℤ) := by
  classical
  let v : ℕ → ℤ := fun n ↦ (multiplicity p ((2 * n).choose n) : ℤ)
  let w : ℕ → ℤ := fun n ↦ v (p * n + (p - 1))
  let c₁ : ℕ → ℤ := fun _ ↦ 1
  let S : Finset (ℕ → ℤ) := {v, w, c₁}
  have hScoe : (S : Set (ℕ → ℤ)) = {v, w, c₁} := by simp [S]
  rw [Computability.isKRegular_iff, kernel_multiplicity_centralBinom_span_eq hp, ← hScoe]
  exact Submodule.fg_span S.finite_toSet

/-- For every prime `p`, the rational central-binomial valuation sequence
`n ↦ (padicValRat p ((2 * n).choose n : ℚ) : ℚ)` is `(ℚ, p)`-regular. -/
theorem isKRegular_rat_padicValRat_centralBinom {p : ℕ} (hp : p.Prime) :
    Computability.IsKRegular ℚ p fun n ↦ (padicValRat p ((2 * n).choose n : ℚ) : ℚ) := by
  have heq :
      (fun n : ℕ ↦ (padicValRat p ((2 * n).choose n : ℚ) : ℚ)) =
        fun n ↦ ((multiplicity p ((2 * n).choose n) : ℤ) : ℚ) := by
    funext n
    rw [padicValRat.of_nat]
  rw [heq]
  exact Computability.isKRegular_rat_iff_int.mpr (isKRegular_int_multiplicity_centralBinom hp)

end CentralBinomRemark

/-! ### Base-`p` Affine Recurrence at Odd Primes -/

section AffineRecurrence

private lemma digitSum_half_even_mul_add {p : ℕ} (m a : ℕ) (ha : a < p) :
    (p.digits ((p * (2 * m) + a) / 2)).sum = (p.digits m).sum + a / 2 := by
  rw [show p * (2 * m) + a = 2 * (p * m) + a by ring, Nat.mul_add_div zero_lt_two,
    Nat.mul_comm p m]
  exact sum_digits_mul_add m (by omega)

private lemma digitSum_half_odd_mul_even {p : ℕ} (hp_odd : p % 2 = 1) (m b : ℕ)
    (h2b : 2 * b < p) :
    (p.digits ((p * (2 * m + 1) + 2 * b) / 2)).sum = (p.digits m).sum + (b + (p - 1) / 2) := by
  have hp_div : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hnum : p * (2 * m + 1) + 2 * b = 2 * (p * m + b + (p - 1) / 2) + 1 := by
    calc
      p * (2 * m + 1) + 2 * b = p * (2 * m) + p + 2 * b := by ring
      _ = p * (2 * m) + (2 * ((p - 1) / 2) + 1) + 2 * b := by nth_rw 2 [hp_div]
      _ = 2 * (p * m + b + (p - 1) / 2) + 1 := by ring
  rw [hnum, Nat.mul_add_div zero_lt_two, show 1 / 2 = 0 by decide, add_zero,
    Nat.mul_comm p m, add_assoc]
  exact sum_digits_mul_add m (by omega)

private lemma digitSum_half_odd_mul_odd {p : ℕ} (hp_odd : p % 2 = 1) (m b : ℕ)
    (h2b : 2 * b + 1 < p) :
    (p.digits ((p * (2 * m + 1) + (2 * b + 1)) / 2)).sum =
      (p.digits m).sum + (b + (p + 1) / 2) := by
  have hdiv : 2 * ((p + 1) / 2) = p + 1 := by omega
  have hnum : p * (2 * m + 1) + (2 * b + 1) = 2 * (p * m + b + (p + 1) / 2) := by
    symm
    calc
      2 * (p * m + b + (p + 1) / 2) = p * (2 * m) + 2 * b + 2 * ((p + 1) / 2) := by ring
      _ = p * (2 * m) + 2 * b + (p + 1) := by rw [hdiv]
      _ = p * (2 * m + 1) + (2 * b + 1) := by ring
  rw [hnum, Nat.mul_div_right _ zero_lt_two, Nat.mul_comm p m, add_assoc]
  exact sum_digits_mul_add m (by omega)

/-- For every odd prime `p ≥ 3`, setting `f(n) := padicValRat p ((Polynomial.legendre n).eval p)`,
every `n : ℕ` and `a < p` satisfy `f (p * n + a) = f n + (n % 2)` when `Even a` and
`f (p * n + a) = f n + 1 - (n % 2)` when `¬ Even a`. -/
theorem padicValRat_legendre_eval_mul_add {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (n : ℕ) {a : ℕ} (ha : a < p) :
    padicValRat p ((Polynomial.legendre (p * n + a)).eval (p : ℚ)) =
      if Even a then
        padicValRat p ((Polynomial.legendre n).eval (p : ℚ)) + ((n % 2 : ℕ) : ℤ)
      else
        padicValRat p ((Polynomial.legendre n).eval (p : ℚ)) + 1 - ((n % 2 : ℕ) : ℤ) := by
  have hp1_ne : (p : ℤ) - 1 ≠ 0 := by omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  refine mul_left_cancel₀ hp1_ne ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    rcases Nat.even_or_odd a with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hm_eq : m + m = 2 * m := by omega
    have hb_eq : b + b = 2 * b := by omega
    rw [hm_eq]
    rw [hb_eq] at ha ⊢
    have hbe : Even (2 * b) := ⟨b, by omega⟩
    rw [ite_eq_left hbe]
    have hLHS := sub_one_mul_padicValRat_legendre_eval_prime hp hp3 (p * (2 * m) + 2 * b)
    have hn := sub_one_mul_padicValRat_legendre_eval_prime hp hp3 (2 * m)
    have hs_main : (p.digits (p * (2 * m) + 2 * b)).sum = (p.digits (2 * m)).sum + 2 * b := by
      rw [Nat.mul_comm p (2 * m)]
      exact sum_digits_mul_add (2 * m) ha
    have hs_half : (p.digits ((p * (2 * m) + 2 * b) / 2)).sum = (p.digits m).sum + b := by
      simpa [show 2 * b / 2 = b by omega] using digitSum_half_even_mul_add m (2 * b) ha
    have hmod_lhs : (p * (2 * m) + 2 * b) % 2 = 0 := by
      rw [show p * (2 * m) + 2 * b = 2 * (p * m + b) by ring]
      omega
    have hmod_n : (2 * m) % 2 = 0 := by omega
    have hdiv_n : (2 * m) / 2 = m := by omega
    rw [hmod_lhs, Nat.cast_zero, zero_mul, add_zero, hs_main, hs_half] at hLHS
    rw [hdiv_n, hmod_n, Nat.cast_zero, zero_mul, add_zero] at hn
    rw [show ((p : ℤ) - 1) *
        (padicValRat p ((Polynomial.legendre (2 * m)).eval (p : ℚ)) + (((2 * m) % 2 : ℕ) : ℤ)) =
        ((p : ℤ) - 1) * padicValRat p ((Polynomial.legendre (2 * m)).eval (p : ℚ)) +
          ((p : ℤ) - 1) * (((2 * m) % 2 : ℕ) : ℤ) by ring,
      hLHS, hn, hmod_n, Nat.cast_zero, mul_zero, add_zero]
    push_cast
    ring
  · have hm_eq : m + m = 2 * m := by omega
    rw [hm_eq]
    have hbo : ¬ Even (2 * b + 1) := Nat.not_even_iff_odd.mpr ⟨b, rfl⟩
    rw [ite_eq_right hbo]
    have hLHS := sub_one_mul_padicValRat_legendre_eval_prime hp hp3 (p * (2 * m) + (2 * b + 1))
    have hn := sub_one_mul_padicValRat_legendre_eval_prime hp hp3 (2 * m)
    have hs_main :
        (p.digits (p * (2 * m) + (2 * b + 1))).sum = (p.digits (2 * m)).sum + (2 * b + 1) := by
      rw [Nat.mul_comm p (2 * m)]
      exact sum_digits_mul_add (2 * m) ha
    have hs_half :
        (p.digits ((p * (2 * m) + (2 * b + 1)) / 2)).sum = (p.digits m).sum + b := by
      simpa [show (2 * b + 1) / 2 = b by omega] using digitSum_half_even_mul_add m (2 * b + 1) ha
    have hmod_lhs : (p * (2 * m) + (2 * b + 1)) % 2 = 1 := by
      rw [show p * (2 * m) + (2 * b + 1) = 2 * (p * m + b) + 1 by ring]
      omega
    have hmod_n : (2 * m) % 2 = 0 := by omega
    have hdiv_n : (2 * m) / 2 = m := by omega
    rw [hmod_lhs, Nat.cast_one, one_mul, hs_main, hs_half] at hLHS
    rw [hdiv_n, hmod_n, Nat.cast_zero, zero_mul, add_zero] at hn
    rw [show ((p : ℤ) - 1) *
        (padicValRat p ((Polynomial.legendre (2 * m)).eval (p : ℚ)) + 1 -
          (((2 * m) % 2 : ℕ) : ℤ)) =
        ((p : ℤ) - 1) * padicValRat p ((Polynomial.legendre (2 * m)).eval (p : ℚ)) +
          ((p : ℤ) - 1) - ((p : ℤ) - 1) * (((2 * m) % 2 : ℕ) : ℤ) by ring,
      hLHS, hn, hmod_n, Nat.cast_zero, mul_zero, sub_zero]
    push_cast
    ring
  · have hb_eq : b + b = 2 * b := by omega
    rw [hb_eq] at ha ⊢
    have hbe : Even (2 * b) := ⟨b, by omega⟩
    rw [ite_eq_left hbe]
    have hLHS := sub_one_mul_padicValRat_legendre_eval_prime hp hp3 (p * (2 * m + 1) + 2 * b)
    have hn := sub_one_mul_padicValRat_legendre_eval_prime hp hp3 (2 * m + 1)
    have hs_main :
        (p.digits (p * (2 * m + 1) + 2 * b)).sum = (p.digits (2 * m + 1)).sum + 2 * b := by
      rw [Nat.mul_comm p (2 * m + 1)]
      exact sum_digits_mul_add (2 * m + 1) ha
    have hs_half := digitSum_half_odd_mul_even hp_odd m b ha
    have hmod_lhs : (p * (2 * m + 1) + 2 * b) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, hp_odd]
      omega
    have hmod_n : (2 * m + 1) % 2 = 1 := by omega
    have hdiv_n : (2 * m + 1) / 2 = m := by omega
    have hp_half : (2 * (((p - 1) / 2 : ℕ) : ℤ)) = (p : ℤ) - 1 := by omega
    rw [hmod_lhs, Nat.cast_one, one_mul, hs_main, hs_half] at hLHS
    rw [hdiv_n, hmod_n, Nat.cast_one, one_mul] at hn
    rw [show ((p : ℤ) - 1) *
        (padicValRat p ((Polynomial.legendre (2 * m + 1)).eval (p : ℚ)) +
          (((2 * m + 1) % 2 : ℕ) : ℤ)) =
        ((p : ℤ) - 1) * padicValRat p ((Polynomial.legendre (2 * m + 1)).eval (p : ℚ)) +
          ((p : ℤ) - 1) * (((2 * m + 1) % 2 : ℕ) : ℤ) by ring,
      hLHS, hn, hmod_n, Nat.cast_one, mul_one]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith [hp_half]
  · have hbo : ¬ Even (2 * b + 1) := Nat.not_even_iff_odd.mpr ⟨b, rfl⟩
    rw [ite_eq_right hbo]
    have hLHS :=
      sub_one_mul_padicValRat_legendre_eval_prime hp hp3 (p * (2 * m + 1) + (2 * b + 1))
    have hn := sub_one_mul_padicValRat_legendre_eval_prime hp hp3 (2 * m + 1)
    have hs_main :
        (p.digits (p * (2 * m + 1) + (2 * b + 1))).sum =
          (p.digits (2 * m + 1)).sum + (2 * b + 1) := by
      rw [Nat.mul_comm p (2 * m + 1)]
      exact sum_digits_mul_add (2 * m + 1) ha
    have hs_half := digitSum_half_odd_mul_odd hp_odd m b ha
    have hmod_lhs : (p * (2 * m + 1) + (2 * b + 1)) % 2 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hp_odd]
      omega
    have hmod_n : (2 * m + 1) % 2 = 1 := by omega
    have hdiv_n : (2 * m + 1) / 2 = m := by omega
    have hp_half : (2 * (((p + 1) / 2 : ℕ) : ℤ)) = (p : ℤ) + 1 := by omega
    rw [hmod_lhs, Nat.cast_zero, zero_mul, add_zero, hs_main, hs_half] at hLHS
    rw [hdiv_n, hmod_n, Nat.cast_one, one_mul] at hn
    rw [show ((p : ℤ) - 1) *
        (padicValRat p ((Polynomial.legendre (2 * m + 1)).eval (p : ℚ)) + 1 -
          (((2 * m + 1) % 2 : ℕ) : ℤ)) =
        ((p : ℤ) - 1) * padicValRat p ((Polynomial.legendre (2 * m + 1)).eval (p : ℚ)) +
          ((p : ℤ) - 1) - ((p : ℤ) - 1) * (((2 * m + 1) % 2 : ℕ) : ℤ) by ring,
      hLHS, hn, hmod_n, Nat.cast_one, mul_one]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith [hp_half]

/-- Extended `WithTop ℤ` version of the base-`p` affine recurrence for `padicValTop p (P_n(p))`
at an odd prime `p ≥ 3`. -/
theorem padicValTop_legendre_eval_mul_add {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (n : ℕ) {a : ℕ} (ha : a < p) :
    padicValTop p ((Polynomial.legendre (p * n + a)).eval (p : ℚ)) =
      if Even a then
        padicValTop p ((Polynomial.legendre n).eval (p : ℚ)) + ((n % 2 : ℕ) : WithTop ℤ)
      else
        padicValTop p ((Polynomial.legendre n).eval (p : ℚ)) +
          ((1 - ((n % 2 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
  have hrec := padicValRat_legendre_eval_mul_add hp hp3 n ha
  rw [padicValTop_legendre_eval_prime hp (p * n + a), padicValTop_legendre_eval_prime hp n]
  by_cases hae : Even a
  · simp only [hae, ↓reduceIte] at hrec ⊢
    rw [hrec, WithTop.coe_add, WithTop.coe_natCast]
  · simp only [hae, ↓reduceIte] at hrec ⊢
    rw [hrec, ← WithTop.coe_add]
    congr 1
    omega

end AffineRecurrence

/-! ### Shallit's Conjecture on Central Delannoy Numbers -/

section ShallitConjecture

private lemma padicValRat_centralDelannoyNumber_mul_add (n : ℕ) {a : ℕ} (ha : a < 3) :
    padicValRat 3 (Nat.centralDelannoyNumber (3 * n + a) : ℚ) =
      if Even a then
        padicValRat 3 (Nat.centralDelannoyNumber n : ℚ) + ((n % 2 : ℕ) : ℤ)
      else
        padicValRat 3 (Nat.centralDelannoyNumber n : ℚ) + 1 - ((n % 2 : ℕ) : ℤ) := by
  have hrec := padicValRat_legendre_eval_mul_add Nat.prime_three (le_refl 3) n ha
  simpa only [Nat.cast_ofNat, legendre_eval_three_eq_centralDelannoyNumber] using hrec

/-- For every `i : ℕ`, the `3`-adic valuation `b(i) := padicValRat 3 (a(i))` of the central
Delannoy number satisfies `b(i) = b(i / 3) + (i / 3 % 2)` when `i % 3 ≠ 1` and
`b(i) = b(i / 9) + 1` when `i % 3 = 1`. -/
theorem shallitConjecture (i : ℕ) :
    padicValRat 3 (Nat.centralDelannoyNumber i : ℚ) =
      if i % 3 ≠ 1 then
        padicValRat 3 (Nat.centralDelannoyNumber (i / 3) : ℚ) + ((i / 3 % 2 : ℕ) : ℤ)
      else
        padicValRat 3 (Nat.centralDelannoyNumber (i / 9) : ℚ) + 1 := by
  set n := i / 3 with hn_def
  set a := i % 3 with ha_def
  have ha : a < 3 := Nat.mod_lt i (by decide)
  have hi : 3 * n + a = i := Nat.div_add_mod i 3
  have hstep := padicValRat_centralDelannoyNumber_mul_add n ha
  rw [hi] at hstep
  by_cases ha1 : a = 1
  · have hmod : ¬ (i % 3 ≠ 1) := by omega
    rw [ite_eq_right hmod]
    have hna : ¬ Even a := by rw [ha1]; decide
    rw [ite_eq_right hna] at hstep
    set m := n / 3 with hm_def
    set c := n % 3 with hc_def
    have hc : c < 3 := Nat.mod_lt n (by decide)
    have hn : 3 * m + c = n := Nat.div_add_mod n 3
    have hm9 : m = i / 9 := by
      rw [hm_def, hn_def, Nat.div_div_eq_div_mul]
    have hstep2 := padicValRat_centralDelannoyNumber_mul_add m hc
    rw [hn] at hstep2
    have hcases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hcases with hc0 | hc1 | hc2
    · have hce : Even c := by rw [hc0]; decide
      have hm2 : n % 2 = m % 2 := by omega
      rw [ite_eq_left hce] at hstep2
      rw [← hm9, hstep, hstep2, hm2]
      ring
    · have hco : ¬ Even c := by rw [hc1]; decide
      have hm2 : n % 2 + m % 2 = 1 := by omega
      rw [ite_eq_right hco] at hstep2
      rw [← hm9, hstep, hstep2]
      omega
    · have hce : Even c := by rw [hc2]; decide
      have hm2 : n % 2 = m % 2 := by omega
      rw [ite_eq_left hce] at hstep2
      rw [← hm9, hstep, hstep2, hm2]
      ring
  · have hmod : i % 3 ≠ 1 := ha1
    have hna : Even a := by
      have h02 : a = 0 ∨ a = 2 := by omega
      rcases h02 with ha0 | ha2
      · rw [ha0]; decide
      · rw [ha2]; decide
    rw [ite_eq_left hmod]
    rw [ite_eq_left hna] at hstep
    exact hstep

/-- Natural-number `multiplicity 3` formulation of the central-Delannoy recurrence for
`a(i) := Nat.centralDelannoyNumber i`. -/
theorem shallitConjecture_multiplicity (i : ℕ) :
    multiplicity 3 (Nat.centralDelannoyNumber i) =
      if i % 3 ≠ 1 then
        multiplicity 3 (Nat.centralDelannoyNumber (i / 3)) + i / 3 % 2
      else
        multiplicity 3 (Nat.centralDelannoyNumber (i / 9)) + 1 := by
  have hz := shallitConjecture i
  simp only [padicValRat.of_nat] at hz
  by_cases hmod : i % 3 ≠ 1
  · rw [ite_eq_left hmod] at hz ⊢
    omega
  · rw [ite_eq_right hmod] at hz ⊢
    omega

end ShallitConjecture

/-! ### Non-Vacuity Witnesses (Intended Domain) -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness for central-binomial `3`-regularity:
`(ℚ, 3)`-regularity of `(ν_3(C(2n, n)))_{n ≥ 0}` holds alongside nontrivial valuations
`ν_3(C(2, 1)) = 0` and `ν_3(C(4, 2)) = 1`. -/
theorem witness_centralBinom_three :
    Computability.IsKRegular ℚ 3 (fun n ↦ (padicValRat 3 ((2 * n).choose n : ℚ) : ℚ)) ∧
      (multiplicity 3 ((2 * 1).choose 1) : ℤ) = 0 ∧
      (multiplicity 3 ((2 * (3 * 0 + (3 - 1))).choose (3 * 0 + (3 - 1))) : ℤ) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨isKRegular_rat_padicValRat_centralBinom Nat.prime_three, ?_, ?_⟩
  · have hndvd : ¬ 3 ∣ (2 * 1).choose 1 := by decide
    rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]
  · rw [show 2 * (3 * 0 + (3 - 1)) = 4 by decide, show 3 * 0 + (3 - 1) = 2 by decide,
      show (4 : ℕ).choose 2 = 3 * 2 by decide, Nat.multiplicity_mul (by norm_num) (by norm_num),
      Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd (by decide)]
    norm_num

/-- Concrete intended-domain witness for the base-`p` recurrence at `p = 3`, `n = 3`, `a = 1`
(both `n` and `a` odd, giving a nontrivial valuation `ν_3(P_{10}(3)) = 2 = ν_3(P_3(3))`). -/
theorem witness_legendre_eval_mul_add_three_ten :
    padicValRat 3 ((Polynomial.legendre 10).eval 3) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrec := padicValRat_legendre_eval_mul_add Nat.prime_three (le_refl 3) 3 (a := 1) (by decide)
  have h3 := padicValRat_legendre_eval_odd_prime Nat.prime_three (le_refl 3) 1
  have h3m : multiplicity 3 (3 : ℕ) = 1 := Nat.Prime.multiplicity_self
  have h2c : multiplicity 3 ((2 : ℕ).choose 1) = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  rw [show 3 * 3 + 1 = 10 by decide, Nat.cast_ofNat] at hrec
  rw [show 2 * 1 + 1 = 3 by decide, show 2 * 1 = 2 by decide, Nat.cast_ofNat, h3m, h2c] at h3
  have ho : ¬ Even (1 : ℕ) := by decide
  rw [ite_eq_right ho] at hrec
  rw [hrec, h3]
  norm_num

/-- Concrete intended-domain witness for the `3`-adic central Delannoy recurrence testing both
congruence branches (`i = 9`, `i ≡ 0 (mod 3)`, `b(9) = 3`; and `i = 10`, `i ≡ 1 (mod 3)`,
`b(10) = 2`). -/
theorem witness_shallitConjecture_branches :
    padicValRat 3 (Nat.centralDelannoyNumber 9 : ℚ) = 3 ∧
      padicValRat 3 (Nat.centralDelannoyNumber 10 : ℚ) = 2 := by
  have h10 : padicValRat 3 (Nat.centralDelannoyNumber 10 : ℚ) = 2 := by
    simpa only [legendre_eval_three_eq_centralDelannoyNumber] using
      witness_legendre_eval_mul_add_three_ten
  have h3 : padicValRat 3 (Nat.centralDelannoyNumber 3 : ℚ) = 2 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hval := padicValRat_legendre_eval_odd_prime Nat.prime_three (le_refl 3) 1
    rw [show 2 * 1 + 1 = 3 by decide, show 2 * 1 = 2 by decide,
      Nat.cast_ofNat, legendre_eval_three_eq_centralDelannoyNumber,
      Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd (by decide)] at hval
    omega
  have h9 := shallitConjecture 9
  rw [ite_eq_left (by decide : 9 % 3 ≠ 1), show (9 : ℕ) / 3 = 3 by decide,
    show (3 : ℕ) % 2 = 1 by decide, Nat.cast_one] at h9
  exact ⟨by omega, h10⟩

end NonVacuityWitnesses

end Papers.arxiv_2505_08935
