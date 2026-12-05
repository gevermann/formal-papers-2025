module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, "On the Proof of the Genčev-Rucki
   Conjecture for Multiple Apéry-Like Series", arXiv:2510.09052 (v1),
   https://arxiv.org/abs/2510.09052. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2510_09052.Defs
public import Papers.arxiv_2510_09052.HypergeometricReduction

import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Digamma Closed Forms, Generating Series, and Proof of the Genčev–Rucki Conjecture

This module formalizes the specializations of Proposition 4.1, the digamma closed form for
${}_3F_2(1, 1, 3/2; 2 - x, 2 + x; 1)$, the generating-series identities, and the proof of the
Genčev–Rucki conjecture from Sections 1, 2, and 4 of Ce Xu, *"On the Proof of the Genčev-Rucki
Conjecture for Multiple Apéry-Like Series"* (`arXiv:2510.09052v1`):

* specializations of Proposition 4.1 at $a = 1$ (`tendsto_hypergeom_a_one`) and $b = 1/2, 1, 3/2$
  (`eq_hypergeom_b_half`, `eq_hypergeom_b_one`, `eq_hypergeom_b_one_csc`,
  `tendsto_hypergeom_b_three_halves`, `eq_hypergeom_b_three_halves`);
* Theorem 2.1 (`theorem_2_1`): digamma closed form
  ${}_3F_2(1, 1, 3/2; 2 - x, 2 + x; 1) = 4\log(2)(1 - x^2) +
  2(1 - x^2)(\psi(1 - x/2) + \psi(1 + x/2)) - 2(1 - x^2)(\psi(1 - x) + \psi(1 + x))$;
* power series expansion $\psi(1 + x) + \gamma = \sum_{n=1}^\infty (-1)^{n-1}\zeta(n+1) x^n$
  (`hasSum_digamma_one_add`) and the even generating series
  `eq_proof_thm_two_process_two`;
* finite and infinite generating series identities `hasSum_unsignedHarmonicStar_replicate_two` and
  `hasSum_apery_generating_series`, Theorem 2.2 (`theorem_2_2`), and Conjecture 1.1
  (`conjecture_1_1`).

## Main declarations

- `Papers.arxiv_2510_09052.tendsto_hypergeom_a_one`,
  `Papers.arxiv_2510_09052.eq_hypergeom_b_half`,
  `Papers.arxiv_2510_09052.eq_hypergeom_b_one`,
  `Papers.arxiv_2510_09052.eq_hypergeom_b_one_csc`,
  `Papers.arxiv_2510_09052.tendsto_hypergeom_b_three_halves`,
  `Papers.arxiv_2510_09052.eq_hypergeom_b_three_halves`
- `Papers.arxiv_2510_09052.theorem_2_1`
- `Papers.arxiv_2510_09052.hasSum_digamma_one_add`,
  `Papers.arxiv_2510_09052.eq_proof_thm_two_process_two`
- `Papers.arxiv_2510_09052.hasSum_unsignedHarmonicStar_replicate_two`,
  `Papers.arxiv_2510_09052.hasSum_apery_generating_series`
- `Papers.arxiv_2510_09052.theorem_2_2`, `Papers.arxiv_2510_09052.conjecture_1_1`

## Source correspondence

Corresponds to `ConjectureGPAperySeries20251010.tex`
(`arXiv:2510.09052v1`):
- Section 1, Conjecture 1.1 (`\label{con-one}`, Eq. `\eqref{equ-con-one}`): `conjecture_1_1`
- Section 2, Eqs. `\eqref{equ-b-one}`, `\eqref{equ-b-two}`:
  `hasSum_unsignedHarmonicStar_replicate_two`, `hasSum_apery_generating_series`
- Section 2, Theorem 2.1 (`\label{thm-one-hydigama}`, Eq. `\eqref{thm-one-equ-hydigama}`):
  `theorem_2_1`
- Section 2, Theorem 2.2 (`\label{thm-Apery-zeta}`, Eq. `\eqref{thm-equ-Apery-zeta}`,
  Eq. `\eqref{proof-thm-two-proecess-two}`): `hasSum_digamma_one_add`,
  `eq_proof_thm_two_process_two`, `theorem_2_2`
- Section 4, Eqs. `\eqref{Hypergenfunvtion0-main-resut2}`–`\eqref{thm-one-equ-hydigama-prv-2}`:
  `tendsto_hypergeom_a_one`, `eq_hypergeom_b_half`, `eq_hypergeom_b_one`,
  `eq_hypergeom_b_one_csc`, `tendsto_hypergeom_b_three_halves`,
  `eq_hypergeom_b_three_halves`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_09052

open Complex Filter Finset Polynomial
open scoped BigOperators Nat Topology

/-! ### 1. Specializations of Proposition 4.1 at `a = 1` and `b = 1/2, 1, 3/2` -/

private lemma prop41_pair_a_one {b : ℝ} (hb2 : ∀ m : ℕ, 2 - b ≠ -(m : ℝ)) (x : ℂ) (k : ℕ) :
    prop41Term x 1 b ((k + 1 : ℕ) : ℤ) + prop41Term x 1 b (-((k + 1 : ℕ) : ℤ)) =
      (-1 : ℂ) ^ (k + 1) *
        (((Polynomial.eval b (ascPochhammer ℝ k) : ℝ) : ℂ) /
          ((Polynomial.eval (2 - b) (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ)) *
        (1 / (x + (k + 1 : ℕ)) - 1 / (x - (k + 1 : ℕ))) := by
  have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
  have habs1 : Int.natAbs ((k + 1 : ℕ) : ℤ) = k + 1 := Int.natAbs_natCast (k + 1)
  have habs2 : Int.natAbs (-((k + 1 : ℕ) : ℤ)) = k + 1 := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hsgn1 : Int.sign ((k + 1 : ℕ) : ℤ) = 1 :=
    Int.sign_eq_one_of_pos (by exact_mod_cast hk1)
  have hsgn2 : Int.sign (-((k + 1 : ℕ) : ℤ)) = -1 :=
    Int.sign_eq_neg_one_of_neg (by omega)
  have hzpow1 : (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) = (-1 : ℂ) ^ (k + 1) := zpow_natCast (-1 : ℂ) (k + 1)
  have hzpow2 : (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ (k + 1) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
  have h1_poch : (Polynomial.eval (1 : ℝ) (ascPochhammer ℝ k) : ℝ) = (k ! : ℝ) := by
    simp [ascPochhammer_eval_one]
  have hG_num : Complex.Gamma (3 - (1 : ℂ) - (b : ℂ)) = ((Real.Gamma (2 - b) : ℝ) : ℂ) := by
    rw [show (3 - (1 : ℂ) - (b : ℂ)) = ((2 - b : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
  have hG_den1 : Complex.Gamma (2 + ((k + 1 : ℕ) : ℂ) - (1 : ℂ)) = (((k + 1)! : ℝ) : ℂ) := by
    rw [show (2 + ((k + 1 : ℕ) : ℂ) - (1 : ℂ)) = (((k + 1 : ℕ) : ℂ) + 1) by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
    push_cast
    rfl
  have hG_den2 : Complex.Gamma (2 + ((k + 1 : ℕ) : ℂ) - (b : ℂ)) =
      ((Real.Gamma ((2 - b) + (k + 1 : ℕ)) : ℝ) : ℂ) := by
    rw [show (2 + ((k + 1 : ℕ) : ℂ) - (b : ℂ)) = (((2 - b) + (k + 1 : ℕ) : ℝ) : ℂ) by
      push_cast; ring, Complex.Gamma_ofReal]
  have hG2_ne : Real.Gamma (2 - b) ≠ 0 := Real.Gamma_ne_zero hb2
  have hG2_shift : Real.Gamma ((2 - b) + (k + 1 : ℕ)) =
      (Polynomial.eval (2 - b) (ascPochhammer ℝ (k + 1)) : ℝ) * Real.Gamma (2 - b) := by
    have h := Real.Gamma_add_nat_div_Gamma_eq (2 - b) hb2 (n := k + 1)
    rw [div_eq_iff hG2_ne] at h
    exact h
  have hk1_ne : (((k + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  have hG2_c_ne : ((Real.Gamma (2 - b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG2_ne
  simp only [prop41Term_def, habs1, habs2, Nat.add_sub_cancel, hsgn1, hsgn2, hzpow1, hzpow2,
    h1_poch, Int.cast_natCast, Int.cast_neg, Int.cast_one, Complex.ofReal_one, hG_num, hG_den1,
    hG_den2, hG2_shift, ← sub_eq_add_neg]
  rw [Nat.factorial_succ]
  push_cast
  have hfac_c : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hfac_c, hk1_ne, hG2_c_ne]
  ring

/-- **Section 4 specialization (`a = 1`, Eq. `\eqref{Hypergenfunvtion0-main-resut2}`)**:
for $x \in \mathbb{C} \setminus (\mathbb{Z} \setminus \{0\})$ and $b < 2$ with
$2 - b \notin \{0, -1, -2, \ldots\}$, the symmetric partial sums converge to
$${}_3F_2\left({1, 1, b \atop 2 - x, 2 + x}; 1\right) = (x^2 - 1) \sum_{k=1}^\infty (-1)^k
  \frac{(b)_{k-1}}{(2 - b)_k} \left(\frac{1}{x + k} - \frac{1}{x - k}\right).$$ -/
theorem tendsto_hypergeom_a_one {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) {b : ℝ} (hb : b < 2)
    (hb2 : ∀ m : ℕ, 2 - b ≠ -(m : ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (x ^ 2 - 1) * ∑ k ∈ range N, (-1 : ℂ) ^ (k + 1) *
        (((Polynomial.eval b (ascPochhammer ℝ k) : ℝ) : ℂ) /
          ((Polynomial.eval (2 - b) (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ)) *
        (1 / (x + (k + 1 : ℕ)) - 1 / (x - (k + 1 : ℕ))))
      Filter.atTop
      (𝓝 (Hypergeometric.generalized ![1, 1, (b : ℂ)] ![2 - x, 2 + x] 1)) := by
  have hab : (1 : ℝ) + b < 3 := by linarith
  have hlim := proposition_4_1_paired hx hab
  simp only [Complex.ofReal_one] at hlim
  refine hlim.congr fun N ↦ ?_
  congr 1
  symm
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
      Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1⟩)
    (fun k _ ↦ ?_)
  have hpair := prop41_pair_a_one hb2 x k
  simpa only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one] using
    hpair.symm

private lemma ascPochhammer_three_halves_ne_zero (k : ℕ) :
    (Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ k) : ℝ) ≠ 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (by positivity)

private lemma ascPochhammer_three_halves_div_half (k : ℕ) :
    (Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ k) : ℝ) /
      (Polynomial.eval (1 / 2 : ℝ) (ascPochhammer ℝ (k + 1)) : ℝ) = 2 := by
  have h1 : (Polynomial.eval (1 / 2 : ℝ) (ascPochhammer ℝ (k + 1)) : ℝ) =
      (1 / 2 : ℝ) * (Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ k) : ℝ) := by
    rw [Hypergeometric.ascPochhammer_eval_succ_left, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring]
  have hne := ascPochhammer_three_halves_ne_zero k
  rw [h1]
  field_simp [hne]

private lemma ascPochhammer_half_div_three_halves (k : ℕ) :
    (Polynomial.eval (1 / 2 : ℝ) (ascPochhammer ℝ k) : ℝ) /
      (Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ (k + 1)) : ℝ) =
      1 / (2 * (((k + 1 : ℕ) : ℝ) ^ 2 - 1 / 4)) := by
  have h1 : (Polynomial.eval (1 / 2 : ℝ) (ascPochhammer ℝ (k + 1)) : ℝ) =
      (1 / 2 : ℝ) * (Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ k) : ℝ) := by
    rw [Hypergeometric.ascPochhammer_eval_succ_left, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring]
  have h2 : (Polynomial.eval (1 / 2 : ℝ) (ascPochhammer ℝ (k + 1)) : ℝ) =
      (Polynomial.eval (1 / 2 : ℝ) (ascPochhammer ℝ k) : ℝ) * (1 / 2 + (k : ℝ)) :=
    ascPochhammer_succ_eval k (1 / 2)
  have h3 : (Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ (k + 1)) : ℝ) =
      (Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ k) : ℝ) * (3 / 2 + (k : ℝ)) :=
    ascPochhammer_succ_eval k (3 / 2)
  have hne := ascPochhammer_three_halves_ne_zero k
  have hden1 : (3 / 2 + (k : ℝ)) ≠ 0 := by positivity
  have hden2 : 2 * (((k + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) ≠ 0 := by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  have hmul : (Polynomial.eval (1 / 2 : ℝ) (ascPochhammer ℝ k) : ℝ) * (1 / 2 + (k : ℝ)) =
      (1 / 2 : ℝ) * (Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ k) : ℝ) := by linarith
  rw [h3, div_eq_div_iff (mul_ne_zero hne hden1) hden2]
  push_cast
  linear_combination 2 * (3 / 2 + (k : ℝ)) * hmul

private lemma summable_inv_sq_sub_complex (x : ℂ) :
    Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ‖x‖ + 1)
  have hp := ((summable_nat_add_iff K).mpr
    (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left 2
  refine Summable.of_norm ?_
  rw [← summable_nat_add_iff K]
  refine hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  have hjK : 2 * ‖x‖ + 1 < ((j + K + 1 : ℕ) : ℝ) :=
    hK.trans_le (by exact_mod_cast (by omega : K ≤ j + K + 1))
  have hlow : ((j + K + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ ‖((j + K + 1 : ℕ) : ℂ) ^ 2 - x ^ 2‖ := by
    have htri := norm_sub_norm_le (((j + K + 1 : ℕ) : ℂ) ^ 2) (x ^ 2)
    rw [norm_pow, Complex.norm_natCast, norm_pow] at htri
    nlinarith [norm_nonneg x]
  have hpos : (0 : ℝ) < ((j + K + 1 : ℕ) : ℝ) ^ 2 / 2 := by positivity
  have hjk_pos : (0 : ℝ) < ((j + K : ℕ) : ℝ) :=
    (by linarith [norm_nonneg x] : (0 : ℝ) < (K : ℝ)).trans_le
      (by exact_mod_cast Nat.le_add_left K j)
  have hsq_pos : (0 : ℝ) < ((j + K : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hjk_pos
  have hjk_le : ((j + K : ℕ) : ℝ) ≤ ((j + K + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ (j + K)
  have hsq_le : ((j + K : ℕ) : ℝ) ^ 2 ≤ ((j + K + 1 : ℕ) : ℝ) ^ 2 := by gcongr
  rw [norm_div, norm_one]
  calc
    1 / ‖((j + K + 1 : ℕ) : ℂ) ^ 2 - x ^ 2‖
      ≤ 1 / (((j + K + 1 : ℕ) : ℝ) ^ 2 / 2) := one_div_le_one_div_of_le hpos hlow
    _ = 2 * (((j + K + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
    _ ≤ 2 * (((j + K : ℕ) : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hsq_pos hsq_le) zero_le_two

/-- **Section 4 specialization (`a = 1, b = 1/2`)**:
$${}_3F_2\left({1, 1, 1/2 \atop 2 - x, 2 + x}; 1\right) = (x^2 - 1) \sum_{k=1}^\infty
  \frac{(-1)^k k}{(k^2 - 1/4)(k^2 - x^2)}.$$ -/
theorem eq_hypergeom_b_half {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    Hypergeometric.generalized ![1, 1, (1 / 2 : ℂ)] ![2 - x, 2 + x] 1 =
      (x ^ 2 - 1) * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) /
        ((((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4) * (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) := by
  have hb2 : ∀ m : ℕ, 2 - (1 / 2 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlim := tendsto_hypergeom_a_one hx (b := 1 / 2) (by norm_num) hb2
  have hhalf_c : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  rw [hhalf_c] at hlim
  have hterm : ∀ k : ℕ, (-1 : ℂ) ^ (k + 1) *
      (((Polynomial.eval (1 / 2 : ℝ) (ascPochhammer ℝ k) : ℝ) : ℂ) /
        ((Polynomial.eval (2 - (1 / 2 : ℝ)) (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ)) *
      (1 / (x + (k + 1 : ℕ)) - 1 / (x - (k + 1 : ℕ))) =
      (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) /
        ((((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4) * (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) := by
    intro k
    have h2m : (2 : ℝ) - 1 / 2 = 3 / 2 := by ring
    rw [h2m, ← Complex.ofReal_div, ascPochhammer_half_div_three_halves k]
    have hxp : x + ((k + 1 : ℕ) : ℂ) ≠ 0 :=
      fun h0 ↦ hx (-((k + 1 : ℕ) : ℤ)) (by omega) (by push_cast at h0 ⊢; linear_combination h0)
    have hxm : x - ((k + 1 : ℕ) : ℂ) ≠ 0 :=
      fun h0 ↦ hx ((k + 1 : ℕ) : ℤ) (by omega) (by push_cast at h0 ⊢; linear_combination h0)
    have hden2 : (((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4) ≠ 0 := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, sq, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero, Complex.div_ofNat, Complex.one_re, Complex.zero_re] at hre
      norm_num at hre
      nlinarith
    have hden1 : (2 * (((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)) ≠ 0 := mul_ne_zero two_ne_zero hden2
    have hden3 : (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) ≠ 0 := fun h0 ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with h | h
      · exact hx ((k + 1 : ℕ) : ℤ) (by omega) (by push_cast at h ⊢; linear_combination -h)
      · exact hx (-((k + 1 : ℕ) : ℤ)) (by omega) (by push_cast at h ⊢; linear_combination h)
    have hmul_den : (((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4) * (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) ≠ 0 :=
      mul_ne_zero hden2 hden3
    simp only [one_div, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_natCast] at hden1 hmul_den ⊢
    rw [inv_sub_inv hxp hxm, mul_assoc ((-1 : ℂ) ^ (k + 1)), ← div_eq_inv_mul, div_div,
      ← mul_div_assoc,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hxp hxm) hden1) hmul_den]
    push_cast
    ring
  have hsum : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) /
      ((((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4) * (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2))) := by
    refine Summable.of_norm (((summable_inv_sq_sub_complex x).norm.mul_left 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hlow : ((k + 1 : ℕ) : ℝ) / 2 ≤ ‖((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4‖ := by
      have hre : ((k + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 ≤ (((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4).re := by
        simp [sq]
      have hle := Complex.re_le_norm (((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4)
      nlinarith
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / 2 := by positivity
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    have hden_pos : 0 < ‖((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2‖ := by
      rw [norm_pos_iff]
      intro h0
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with h | h
      · exact hx ((k + 1 : ℕ) : ℤ) (by omega) (by push_cast at h ⊢; linear_combination -h)
      · exact hx (-((k + 1 : ℕ) : ℤ)) (by omega) (by push_cast at h ⊢; linear_combination h)
    calc
      ((k + 1 : ℕ) : ℝ) /
          (‖((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4‖ * ‖((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2‖)
        ≤ ((k + 1 : ℕ) : ℝ) /
            ((((k + 1 : ℕ) : ℝ) / 2) * ‖((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2‖) := by
          gcongr
      _ = 2 * ‖1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)‖ := by
          rw [norm_div, norm_one]
          field_simp [hk1]
  have hlim' : Filter.Tendsto (fun N : ℕ ↦ (x ^ 2 - 1) * ∑ k ∈ range N,
      (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) /
        ((((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4) * (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)))
      Filter.atTop (𝓝 ((x ^ 2 - 1) * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) /
        ((((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4) * (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)))) :=
    hsum.hasSum.tendsto_sum_nat.const_mul (x ^ 2 - 1)
  have hlim_eq : Filter.Tendsto (fun N : ℕ ↦ (x ^ 2 - 1) * ∑ k ∈ range N,
      (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) /
        ((((k + 1 : ℕ) : ℂ) ^ 2 - 1 / 4) * (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)))
      Filter.atTop (𝓝 (Hypergeometric.generalized ![1, 1, (1 / 2 : ℂ)] ![2 - x, 2 + x] 1)) := by
    refine hlim.congr fun N ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  exact tendsto_nhds_unique hlim_eq hlim'

/-- **Section 4 specialization (`a = 1, b = 1`, series form)**:
$${}_3F_2\left({1, 1, 1 \atop 2 - x, 2 + x}; 1\right) = (x^2 - 1) \sum_{k=1}^\infty (-1)^k
  \left(\frac{1}{k(x + k)} - \frac{1}{k(x - k)}\right).$$ -/
theorem eq_hypergeom_b_one {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    Hypergeometric.generalized ![1, 1, 1] ![2 - x, 2 + x] 1 =
      (x ^ 2 - 1) * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
        (1 / (((k + 1 : ℕ) : ℂ) * (x + (k + 1 : ℕ))) -
          1 / (((k + 1 : ℕ) : ℂ) * (x - (k + 1 : ℕ)))) := by
  have hb2 : ∀ m : ℕ, 2 - (1 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlim := tendsto_hypergeom_a_one hx (b := 1) (by norm_num) hb2
  rw [Complex.ofReal_one] at hlim
  have hterm : ∀ k : ℕ, (-1 : ℂ) ^ (k + 1) *
      (((Polynomial.eval (1 : ℝ) (ascPochhammer ℝ k) : ℝ) : ℂ) /
        ((Polynomial.eval (2 - (1 : ℝ)) (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ)) *
      (1 / (x + (k + 1 : ℕ)) - 1 / (x - (k + 1 : ℕ))) =
      (-1 : ℂ) ^ (k + 1) *
        (1 / (((k + 1 : ℕ) : ℂ) * (x + (k + 1 : ℕ))) -
          1 / (((k + 1 : ℕ) : ℂ) * (x - (k + 1 : ℕ)))) := by
    intro k
    have h2m : (2 : ℝ) - 1 = 1 := by ring
    rw [h2m, ascPochhammer_eval_one, ascPochhammer_eval_one, Nat.factorial_succ]
    have hk1 : (((k + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have hxp : x + ((k + 1 : ℕ) : ℂ) ≠ 0 :=
      fun h0 ↦ hx (-((k + 1 : ℕ) : ℤ)) (by omega) (by push_cast at h0 ⊢; linear_combination h0)
    have hxm : x - ((k + 1 : ℕ) : ℂ) ≠ 0 :=
      fun h0 ↦ hx ((k + 1 : ℕ) : ℤ) (by omega) (by push_cast at h0 ⊢; linear_combination h0)
    push_cast at hk1 hxp hxm ⊢
    have hfac_c : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [one_div, one_div, one_div, one_div, inv_sub_inv hxp hxm,
      inv_sub_inv (mul_ne_zero hk1 hxp) (mul_ne_zero hk1 hxm),
      mul_assoc ((-1 : ℂ) ^ (k + 1)), div_mul_div_comm, ← mul_div_assoc, ← mul_div_assoc,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hk1 hfac_c) (mul_ne_zero hxp hxm))
        (mul_ne_zero (mul_ne_zero hk1 hxp) (mul_ne_zero hk1 hxm))]
    ring
  have hsum : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) *
      (1 / (((k + 1 : ℕ) : ℂ) * (x + (k + 1 : ℕ))) -
        1 / (((k + 1 : ℕ) : ℂ) * (x - (k + 1 : ℕ))))) := by
    refine Summable.of_norm (((summable_inv_sq_sub_complex x).norm.mul_left 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    have hk1 : (((k + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have hxp : x + ((k + 1 : ℕ) : ℂ) ≠ 0 :=
      fun h0 ↦ hx (-((k + 1 : ℕ) : ℤ)) (by omega) (by push_cast at h0 ⊢; linear_combination h0)
    have hxm : x - ((k + 1 : ℕ) : ℂ) ≠ 0 :=
      fun h0 ↦ hx ((k + 1 : ℕ) : ℤ) (by omega) (by push_cast at h0 ⊢; linear_combination h0)
    have hdiff_ne : ((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2 ≠ 0 := fun h0 ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with h | h
      · exact hx ((k + 1 : ℕ) : ℤ) (by omega) (by push_cast at h ⊢; linear_combination -h)
      · exact hx (-((k + 1 : ℕ) : ℤ)) (by omega) (by push_cast at h ⊢; linear_combination h)
    have heq : (-1 : ℂ) ^ (k + 1) *
        (1 / (((k + 1 : ℕ) : ℂ) * (x + (k + 1 : ℕ))) -
          1 / (((k + 1 : ℕ) : ℂ) * (x - (k + 1 : ℕ)))) =
        2 * ((-1 : ℂ) ^ (k + 1) * (1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2))) := by
      push_cast at hk1 hxp hxm hdiff_ne ⊢
      rw [one_div, one_div, one_div, inv_sub_inv (mul_ne_zero hk1 hxp) (mul_ne_zero hk1 hxm),
        ← div_eq_mul_inv, mul_div_assoc', mul_div_assoc',
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hk1 hxp) (mul_ne_zero hk1 hxm)) hdiff_ne]
      ring
    rw [heq, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    gcongr
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hlim' := hsum.hasSum.tendsto_sum_nat.const_mul (x ^ 2 - 1)
  have hlim_eq : Filter.Tendsto (fun N : ℕ ↦ (x ^ 2 - 1) * ∑ k ∈ range N, (-1 : ℂ) ^ (k + 1) *
      (1 / (((k + 1 : ℕ) : ℂ) * (x + (k + 1 : ℕ))) -
        1 / (((k + 1 : ℕ) : ℂ) * (x - (k + 1 : ℕ)))))
      Filter.atTop (𝓝 (Hypergeometric.generalized ![1, 1, 1] ![2 - x, 2 + x] 1)) := by
    refine hlim.congr fun N ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  exact tendsto_nhds_unique hlim_eq hlim'

/-- **Section 4 specialization (`a = 1, b = 1`, cosecant closed form)**:
for $x \in \mathbb{C} \setminus \mathbb{Z}$,
$${}_3F_2\left({1, 1, 1 \atop 2 - x, 2 + x}; 1\right) = \frac{x^2 - 1}{x}
  \left(\frac{1}{x} - \frac{\pi}{\sin(\pi x)}\right).$$ -/
theorem eq_hypergeom_b_one_csc {x : ℂ} (hx : ∀ k : ℤ, x ≠ k) :
    Hypergeometric.generalized ![1, 1, 1] ![2 - x, 2 + x] 1 =
      ((x ^ 2 - 1) / x) * (1 / x - (Real.pi : ℂ) / Complex.sin (Real.pi * x)) := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hxZ : x ∈ integerComplement := by
    rintro ⟨m, hm⟩
    exact hx m hm.symm
  have hx2Z : x / 2 ∈ integerComplement := by
    rintro ⟨m, hm⟩
    exact hx (2 * m) (by push_cast; linear_combination -2 * hm)
  have hcot1 := cot_series_rep' hxZ
  have hcot2 := cot_series_rep' hx2Z
  have hsin_ne : Complex.sin (Real.pi * x) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact hx k (mul_left_cancel₀ hpi (by linear_combination hk))
  have hsin2_ne : Complex.sin (Real.pi * (x / 2)) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact hx (2 * k) (mul_left_cancel₀ hpi (by push_cast; linear_combination 2 * hk))
  have hcos2_ne : Complex.cos (Real.pi * (x / 2)) ≠ 0 := by
    intro h0
    have hdouble : Complex.sin (Real.pi * x) =
        2 * Complex.sin (Real.pi * (x / 2)) * Complex.cos (Real.pi * (x / 2)) := by
      have : Real.pi * x = 2 * (Real.pi * (x / 2)) := by ring
      rw [this, Complex.sin_two_mul]
    rw [h0, mul_zero] at hdouble
    exact hsin_ne hdouble
  have htrig : (Real.pi : ℂ) * Complex.cot (Real.pi * (x / 2)) -
      (Real.pi : ℂ) * Complex.cot (Real.pi * x) =
      (Real.pi : ℂ) / Complex.sin (Real.pi * x) := by
    have hdouble_sin : Complex.sin (Real.pi * x) =
        2 * Complex.sin (Real.pi * (x / 2)) * Complex.cos (Real.pi * (x / 2)) := by
      have : Real.pi * x = 2 * (Real.pi * (x / 2)) := by ring
      rw [this, Complex.sin_two_mul]
    have hdouble_cos : Complex.cos (Real.pi * x) =
        2 * Complex.cos (Real.pi * (x / 2)) ^ 2 - 1 := by
      have : Real.pi * x = 2 * (Real.pi * (x / 2)) := by ring
      rw [this, Complex.cos_two_mul]
    rw [Complex.cot, Complex.cot, hdouble_sin, hdouble_cos]
    field_simp [hsin2_ne, hcos2_ne]
    ring
  have hsum_odd_even : (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2))) =
      -(1 / (2 * x)) * ((Real.pi : ℂ) / Complex.sin (Real.pi * x) - 1 / x) := by
    have hs1 : Summable (fun k : ℕ ↦ 1 / (x - (k + 1 : ℂ)) + 1 / (x + (k + 1 : ℂ))) := by
      refine Summable.of_norm (((summable_inv_sq_sub_complex x).norm.mul_left
        (2 * ‖x‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
      have hxp : x + (k + 1 : ℂ) ≠ 0 :=
        fun h0 ↦ hx (-((k + 1 : ℕ) : ℤ)) (by push_cast at h0 ⊢; linear_combination h0)
      have hxm : x - (k + 1 : ℂ) ≠ 0 :=
        fun h0 ↦ hx ((k + 1 : ℕ) : ℤ) (by push_cast at h0 ⊢; linear_combination h0)
      have hden1 : ((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2 ≠ 0 := fun h0 ↦ by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with h | h
        · exact hx ((k + 1 : ℕ) : ℤ) (by push_cast at h ⊢; linear_combination -h)
        · exact hx (-((k + 1 : ℕ) : ℤ)) (by push_cast at h ⊢; linear_combination h)
      have heq : 1 / (x - (k + 1 : ℂ)) + 1 / (x + (k + 1 : ℂ)) =
          -2 * x * (1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) := by
        rw [one_div, one_div, one_div, inv_add_inv hxm hxp, ← div_eq_mul_inv,
          div_eq_div_iff (mul_ne_zero hxm hxp) hden1]
        push_cast
        ring
      rw [heq, norm_mul, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hs2 : Summable (fun k : ℕ ↦ 1 / (x / 2 - (k + 1 : ℂ)) + 1 / (x / 2 + (k + 1 : ℂ))) := by
      have hx2_nonint : ∀ k : ℤ, k ≠ 0 → x / 2 ≠ k :=
        fun k _ h ↦ hx (2 * k) (by push_cast; linear_combination 2 * h)
      refine Summable.of_norm (((summable_inv_sq_sub_complex (x / 2)).norm.mul_left
        ‖x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
      have hxp : x + 2 * ((k + 1 : ℕ) : ℂ) ≠ 0 :=
        fun h0 ↦ hx (-(2 * ((k + 1 : ℕ) : ℤ))) (by push_cast at h0 ⊢; linear_combination h0)
      have hxm : x - 2 * ((k + 1 : ℕ) : ℂ) ≠ 0 :=
        fun h0 ↦ hx (2 * ((k + 1 : ℕ) : ℤ)) (by push_cast at h0 ⊢; linear_combination h0)
      have hden_half : ((k + 1 : ℕ) : ℂ) ^ 2 - (x / 2) ^ 2 ≠ 0 := fun h0 ↦ by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with h | h
        · exact hx2_nonint ((k + 1 : ℕ) : ℤ) (by omega)
            (by push_cast at h ⊢; linear_combination -h)
        · exact hx2_nonint (-((k + 1 : ℕ) : ℤ)) (by omega)
            (by push_cast at h ⊢; linear_combination h)
      have h1 : x / 2 - ((k : ℂ) + 1) ≠ 0 := fun h0 ↦ hxm (by push_cast; linear_combination 2 * h0)
      have h2 : x / 2 + ((k : ℂ) + 1) ≠ 0 := fun h0 ↦ hxp (by push_cast; linear_combination 2 * h0)
      have heq : 1 / (x / 2 - (k + 1 : ℂ)) + 1 / (x / 2 + (k + 1 : ℂ)) =
          -x * (1 / (((k + 1 : ℕ) : ℂ) ^ 2 - (x / 2) ^ 2)) := by
        rw [one_div, one_div, one_div, inv_add_inv h1 h2, ← div_eq_mul_inv,
          div_eq_div_iff (mul_ne_zero h1 h2) hden_half]
        push_cast
        ring
      rw [heq, norm_mul, norm_neg]
    have hs_plain : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) :=
      summable_inv_sq_sub_complex x
    have hs_even : Summable (fun k : ℕ ↦ 1 / (((2 * k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) :=
      hs_plain.comp_injective fun m n h ↦ by omega
    have hs_alt : Summable (fun k : ℕ ↦
        (-1 : ℂ) ^ (k + 1) * (1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2))) :=
      Summable.of_norm ((summable_inv_sq_sub_complex x).norm.congr fun k ↦ by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul])
    have hsplit_plain : (∑' k : ℕ, 1 / (((2 * k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) +
        (∑' k : ℕ, 1 / (((2 * k + 2 : ℕ) : ℂ) ^ 2 - x ^ 2)) =
        ∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) := by
      have hs_odd : Summable (fun k : ℕ ↦ 1 / (((2 * k + 2 : ℕ) : ℂ) ^ 2 - x ^ 2)) :=
        hs_plain.comp_injective fun m n h ↦ by omega
      have h1 := (hs_even.hasSum.add hs_odd.hasSum).tendsto_sum_nat
      have h2 := hs_plain.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m by omega) Filter.tendsto_id)
      have heq_s : (fun M : ℕ ↦ ∑ k ∈ range M,
          (1 / (((2 * k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) +
            1 / (((2 * k + 2 : ℕ) : ℂ) ^ 2 - x ^ 2))) =
          (fun N : ℕ ↦ ∑ k ∈ range N, 1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) ∘
            (fun M : ℕ ↦ 2 * M) := by
        ext M
        dsimp only [Function.comp_apply]
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih, show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, show 2 * M + 2 = 2 * M + 1 + 1 by omega]
          ring
      rw [heq_s] at h1
      exact tendsto_nhds_unique h1 h2
    have hsplit_alt : -(∑' k : ℕ, 1 / (((2 * k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) +
        (∑' k : ℕ, 1 / (((2 * k + 2 : ℕ) : ℂ) ^ 2 - x ^ 2)) =
        ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) := by
      have hs_odd : Summable (fun k : ℕ ↦ 1 / (((2 * k + 2 : ℕ) : ℂ) ^ 2 - x ^ 2)) :=
        hs_plain.comp_injective fun m n h ↦ by omega
      have h1 := (hs_even.neg.hasSum.add hs_odd.hasSum).tendsto_sum_nat
      have h2 := hs_alt.hasSum.tendsto_sum_nat.comp
        (Filter.tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m by omega) Filter.tendsto_id)
      have heq_s : (fun M : ℕ ↦ ∑ k ∈ range M,
          (-(1 / (((2 * k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) +
            1 / (((2 * k + 2 : ℕ) : ℂ) ^ 2 - x ^ 2))) =
          (fun N : ℕ ↦ ∑ k ∈ range N,
            (-1 : ℂ) ^ (k + 1) * (1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2))) ∘
            (fun M : ℕ ↦ 2 * M) := by
        ext M
        dsimp only [Function.comp_apply]
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih, show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, show 2 * M + 2 = 2 * M + 1 + 1 by omega]
          have hp1 : (-1 : ℂ) ^ (2 * M + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
          have hp2 : (-1 : ℂ) ^ (2 * M + 1 + 1) = 1 := by
            rw [show 2 * M + 1 + 1 = 2 * (M + 1) by omega, pow_mul]; norm_num
          rw [hp1, hp2]
          ring
      rw [heq_s, tsum_neg] at h1
      exact tendsto_nhds_unique h1 h2
    have hsum1 : (Real.pi : ℂ) * Complex.cot (Real.pi * x) - 1 / x =
        -2 * x * ∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) := by
      rw [hcot1, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hxp : x + (k + 1 : ℂ) ≠ 0 :=
        fun h0 ↦ hx (-((k + 1 : ℕ) : ℤ)) (by push_cast at h0 ⊢; linear_combination h0)
      have hxm : x - (k + 1 : ℂ) ≠ 0 :=
        fun h0 ↦ hx ((k + 1 : ℕ) : ℤ) (by push_cast at h0 ⊢; linear_combination h0)
      have hden1 : ((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2 ≠ 0 := fun h0 ↦ by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h0) with h | h
        · exact hx ((k + 1 : ℕ) : ℤ) (by push_cast at h ⊢; linear_combination -h)
        · exact hx (-((k + 1 : ℕ) : ℤ)) (by push_cast at h ⊢; linear_combination h)
      rw [one_div, one_div, one_div, inv_add_inv hxm hxp, ← div_eq_mul_inv,
        div_eq_div_iff (mul_ne_zero hxm hxp) hden1]
      push_cast
      ring
    have hsum2 : (Real.pi : ℂ) * Complex.cot (Real.pi * (x / 2)) - 1 / (x / 2) =
        -4 * x * ∑' k : ℕ, 1 / (((2 * k + 2 : ℕ) : ℂ) ^ 2 - x ^ 2) := by
      rw [hcot2, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hxp : x + 2 * ((k + 1 : ℕ) : ℂ) ≠ 0 :=
        fun h0 ↦ hx (-(2 * ((k + 1 : ℕ) : ℤ))) (by push_cast at h0 ⊢; linear_combination h0)
      have hxm : x - 2 * ((k + 1 : ℕ) : ℂ) ≠ 0 :=
        fun h0 ↦ hx (2 * ((k + 1 : ℕ) : ℤ)) (by push_cast at h0 ⊢; linear_combination h0)
      have hden2 : ((2 * k + 2 : ℕ) : ℂ) ^ 2 - x ^ 2 ≠ 0 := fun h0 ↦ by
        have hsq : (((2 * k + 2 : ℕ) : ℂ)) ^ 2 = x ^ 2 := by linear_combination h0
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact hx ((2 * k + 2 : ℕ) : ℤ) (by push_cast at h ⊢; linear_combination -h)
        · exact hx (-((2 * k + 2 : ℕ) : ℤ)) (by push_cast at h ⊢; linear_combination h)
      have h1 : x / 2 - ((k : ℂ) + 1) ≠ 0 := fun h0 ↦ hxm (by push_cast; linear_combination 2 * h0)
      have h2 : x / 2 + ((k : ℂ) + 1) ≠ 0 := fun h0 ↦ hxp (by push_cast; linear_combination 2 * h0)
      rw [one_div, one_div, one_div, inv_add_inv h1 h2, ← div_eq_mul_inv,
        div_eq_div_iff (mul_ne_zero h1 h2) hden2]
      push_cast
      ring
    have h4x : 4 * x ≠ 0 := mul_ne_zero (by norm_num) hx0
    have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx0
    have hS1 : (∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) =
        (1 / x - (Real.pi : ℂ) * Complex.cot (Real.pi * x)) / (2 * x) := by
      rw [eq_div_iff h2x]
      simp only [one_div] at hsum1 ⊢
      linear_combination hsum1
    have hS2 : (∑' k : ℕ, 1 / (((2 * k + 2 : ℕ) : ℂ) ^ 2 - x ^ 2)) =
        (1 / (x / 2) - (Real.pi : ℂ) * Complex.cot (Real.pi * (x / 2))) / (4 * x) := by
      rw [eq_div_iff h4x]
      have hinv2 : 1 / (x / 2) = 2 * x⁻¹ := by field_simp [hx0]
      rw [hinv2] at hsum2 ⊢
      simp only [one_div] at hsum2 ⊢
      linear_combination hsum2
    have hcomb : (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2))) =
        2 * (∑' k : ℕ, 1 / (((2 * k + 2 : ℕ) : ℂ) ^ 2 - x ^ 2)) -
          (∑' k : ℕ, 1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) := by
      linear_combination -(hsplit_alt + hsplit_plain)
    rw [hcomb, hS2, hS1, ← htrig]
    have hx2 : x / 2 ≠ 0 := div_ne_zero hx0 two_ne_zero
    field_simp [hx0, hx2]
    ring
  rw [eq_hypergeom_b_one (fun k _ ↦ hx k)]
  have hpair_eq : (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
      (1 / (((k + 1 : ℕ) : ℂ) * (x + (k + 1 : ℕ))) -
        1 / (((k + 1 : ℕ) : ℂ) * (x - (k + 1 : ℕ))))) =
      2 * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / (((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hxp : x + ((k + 1 : ℕ) : ℂ) ≠ 0 :=
      fun h0 ↦ hx (-((k + 1 : ℕ) : ℤ)) (by push_cast at h0 ⊢; linear_combination h0)
    have hxm : x - ((k + 1 : ℕ) : ℂ) ≠ 0 :=
      fun h0 ↦ hx ((k + 1 : ℕ) : ℤ) (by push_cast at h0 ⊢; linear_combination h0)
    have hdiff_ne : ((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2 ≠ 0 := by
      rw [show ((k + 1 : ℕ) : ℂ) ^ 2 - x ^ 2 =
        -((x + ((k + 1 : ℕ) : ℂ)) * (x - ((k + 1 : ℕ) : ℂ))) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero hxp hxm)
    rw [one_div, one_div, one_div, inv_sub_inv (mul_ne_zero hk1 hxp) (mul_ne_zero hk1 hxm),
      ← div_eq_mul_inv, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hk1 hxp) (mul_ne_zero hk1 hxm)) hdiff_ne]
    ring
  rw [hpair_eq, hsum_odd_even]
  field_simp [hx0]
  ring

/-- **Section 4 specialization (`a = 1, b = 3/2`, series form)**:
$${}_3F_2\left({1, 1, 3/2 \atop 2 - x, 2 + x}; 1\right) = 2(x^2 - 1) \sum_{k=1}^\infty (-1)^k
  \left(\frac{1}{x + k} - \frac{1}{x - k}\right),$$
interpreted as the limit of symmetric partial sums. -/
theorem tendsto_hypergeom_b_three_halves {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    Filter.Tendsto
      (fun N : ℕ ↦ 2 * (x ^ 2 - 1) * ∑ k ∈ range N, (-1 : ℂ) ^ (k + 1) *
        (1 / (x + (k + 1 : ℕ)) - 1 / (x - (k + 1 : ℕ))))
      Filter.atTop
      (𝓝 (Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] 1)) := by
  have hb2 : ∀ m : ℕ, 2 - (3 / 2 : ℝ) ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlim := tendsto_hypergeom_a_one hx (b := 3 / 2) (by norm_num) hb2
  have hcast : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; ring
  rw [hcast] at hlim
  refine hlim.congr fun N ↦ ?_
  have h2m : (2 : ℝ) - 3 / 2 = 1 / 2 := by ring
  have hquot : ∀ k : ℕ,
      (((Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ k) : ℝ) : ℂ) /
        ((Polynomial.eval (2 - (3 / 2 : ℝ)) (ascPochhammer ℝ (k + 1)) : ℝ) : ℂ)) = 2 := by
    intro k
    rw [h2m, ← Complex.ofReal_div, ascPochhammer_three_halves_div_half k]
    push_cast
    rfl
  simp_rw [hquot]
  have hsum2 :
      (∑ k ∈ range N, (-1 : ℂ) ^ (k + 1) * 2 *
        (1 / (x + (k + 1 : ℕ)) - 1 / (x - (k + 1 : ℕ)))) =
      2 * ∑ k ∈ range N, (-1 : ℂ) ^ (k + 1) *
        (1 / (x + (k + 1 : ℕ)) - 1 / (x - (k + 1 : ℕ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum2]
  ring

private lemma nonpole_one_sub_half {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    ∀ m : ℕ, 1 - x / 2 ≠ -(m : ℂ) := fun m h ↦
  hx (2 * (m + 1 : ℤ)) (by omega) (by push_cast; linear_combination -2 * h)

private lemma nonpole_one_add_half {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    ∀ m : ℕ, 1 + x / 2 ≠ -(m : ℂ) := fun m h ↦
  hx (-(2 * (m + 1 : ℤ))) (by omega) (by push_cast; linear_combination 2 * h)

private lemma nonpole_half_sub_half {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    ∀ m : ℕ, (1 - x) / 2 ≠ -(m : ℂ) := fun m h ↦
  hx (2 * (m : ℤ) + 1) (by omega) (by push_cast; linear_combination -2 * h)

private lemma nonpole_half_add_half {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    ∀ m : ℕ, (1 + x) / 2 ≠ -(m : ℂ) := fun m h ↦
  hx (-(2 * (m : ℤ) + 1)) (by omega) (by push_cast; linear_combination 2 * h)

private lemma nonpole_one_sub {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    ∀ m : ℕ, 1 - x ≠ -(m : ℂ) := fun m h ↦
  hx ((m + 1 : ℤ)) (by omega) (by push_cast; linear_combination -h)

private lemma nonpole_one_add {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    ∀ m : ℕ, 1 + x ≠ -(m : ℂ) := fun m h ↦
  hx (-((m + 1 : ℤ))) (by omega) (by push_cast; linear_combination h)

/-- **Section 4 specialization (`a = 1, b = 3/2`, digamma closed form, Eq.
`\eqref{thm-one-equ-hydigama-prv-2}`)**: for
$x \in \mathbb{C} \setminus (\mathbb{Z} \setminus \{0\})$,
$${}_3F_2\left({1, 1, 3/2 \atop 2 - x, 2 + x}; 1\right) = 4\log(2)(1 - x^2) +
  2(1 - x^2)(\psi(1 - x/2) + \psi(1 + x/2)) - 2(1 - x^2)(\psi(1 - x) + \psi(1 + x)).$$ -/
theorem eq_hypergeom_b_three_halves {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] 1 =
      4 * Complex.log 2 * (1 - x ^ 2) +
        2 * (1 - x ^ 2) * (Complex.digamma (1 - x / 2) + Complex.digamma (1 + x / 2)) -
        2 * (1 - x ^ 2) * (Complex.digamma (1 - x) + Complex.digamma (1 + x)) := by
  have hp1 := nonpole_one_sub_half hx
  have hp2 := nonpole_one_add_half hx
  have hp3 := nonpole_half_sub_half hx
  have hp4 := nonpole_half_add_half hx
  have hp5 := nonpole_one_sub hx
  have hp6 := nonpole_one_add hx
  have hgauss_comb :
      (1 - x ^ 2) * (Complex.digamma (1 - x / 2) - Complex.digamma ((1 - x) / 2) +
        Complex.digamma (1 + x / 2) - Complex.digamma ((1 + x) / 2)) =
      Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] 1 := by
    rw [Complex.digamma_eq_gaussSeries hp1, Complex.digamma_eq_gaussSeries hp3,
      Complex.digamma_eq_gaussSeries hp2, Complex.digamma_eq_gaussSeries hp4]
    have hs1 := Complex.summable_gaussSeries (1 - x / 2)
    have hs3 := Complex.summable_gaussSeries ((1 - x) / 2)
    have hs2 := Complex.summable_gaussSeries (1 + x / 2)
    have hs4 := Complex.summable_gaussSeries ((1 + x) / 2)
    have hsum_all := ((hs1.sub hs3).add (hs2.sub hs4)).hasSum.tendsto_sum_nat.const_mul (1 - x ^ 2)
    have h2m_top : Filter.Tendsto (fun M : ℕ ↦ 2 * M) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have hsubseq := (tendsto_hypergeom_b_three_halves hx).comp h2m_top
    have heq_seq : (fun M : ℕ ↦ (1 - x ^ 2) * ∑ k ∈ range M,
        ((1 / ((k : ℂ) + 1) - 1 / (1 - x / 2 + k)) -
          (1 / ((k : ℂ) + 1) - 1 / ((1 - x) / 2 + k)) +
          ((1 / ((k : ℂ) + 1) - 1 / (1 + x / 2 + k)) -
            (1 / ((k : ℂ) + 1) - 1 / ((1 + x) / 2 + k))))) =
        (fun N : ℕ ↦ 2 * (x ^ 2 - 1) * ∑ k ∈ range N, (-1 : ℂ) ^ (k + 1) *
          (1 / (x + (k + 1 : ℕ)) - 1 / (x - (k + 1 : ℕ)))) ∘ (fun M : ℕ ↦ 2 * M) := by
      ext M
      dsimp only [Function.comp_apply]
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, ih, show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
        have hp_odd : (-1 : ℂ) ^ (2 * M + 1) = -1 := by
          rw [pow_add, pow_mul]
          norm_num
        have hp_even : (-1 : ℂ) ^ (2 * M + 1 + 1) = 1 := by
          rw [show 2 * M + 1 + 1 = 2 * (M + 1) by omega, pow_mul]
          norm_num
        have h1 : 1 - x / 2 + (M : ℂ) ≠ 0 := by
          intro h0
          apply hp1 M
          linear_combination h0
        have h2 : (1 - x) / 2 + (M : ℂ) ≠ 0 := by
          intro h0
          apply hp3 M
          linear_combination h0
        have h3 : 1 + x / 2 + (M : ℂ) ≠ 0 := by
          intro h0
          apply hp2 M
          linear_combination h0
        have h4 : (1 + x) / 2 + (M : ℂ) ≠ 0 := by
          intro h0
          apply hp4 M
          linear_combination h0
        have ha1 : x + ((2 * M + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦
          hx (-((2 * M + 1 : ℕ) : ℤ)) (by omega) (by push_cast at h0 ⊢; linear_combination h0)
        have ha2 : x - ((2 * M + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦
          hx ((2 * M + 1 : ℕ) : ℤ) (by omega) (by push_cast at h0 ⊢; linear_combination h0)
        have hb1 : x + ((2 * M + 1 + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦
          hx (-((2 * M + 1 + 1 : ℕ) : ℤ)) (by omega) (by push_cast at h0 ⊢; linear_combination h0)
        have hb2 : x - ((2 * M + 1 + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦
          hx ((2 * M + 1 + 1 : ℕ) : ℤ) (by omega) (by push_cast at h0 ⊢; linear_combination h0)
        have hterm_eq :
            (1 - x ^ 2) *
              ((1 / ((M : ℂ) + 1) - 1 / (1 - x / 2 + M)) -
                (1 / ((M : ℂ) + 1) - 1 / ((1 - x) / 2 + M)) +
                ((1 / ((M : ℂ) + 1) - 1 / (1 + x / 2 + M)) -
                  (1 / ((M : ℂ) + 1) - 1 / ((1 + x) / 2 + M)))) =
            2 * (x ^ 2 - 1) *
              ((-1 : ℂ) ^ (2 * M + 1) *
                  (1 / (x + ((2 * M + 1 : ℕ) : ℂ)) - 1 / (x - ((2 * M + 1 : ℕ) : ℂ))) +
                (-1 : ℂ) ^ (2 * M + 1 + 1) *
                  (1 / (x + ((2 * M + 1 + 1 : ℕ) : ℂ)) - 1 / (x - ((2 * M + 1 + 1 : ℕ) : ℂ)))) := by
          have hf1 : 1 / ((1 - x) / 2 + (M : ℂ)) = -2 / (x - ((2 * M + 1 : ℕ) : ℂ)) := by
            rw [div_eq_div_iff h2 ha2]; push_cast; ring
          have hf2 : 1 / (1 - x / 2 + (M : ℂ)) = -2 / (x - ((2 * M + 1 + 1 : ℕ) : ℂ)) := by
            rw [div_eq_div_iff h1 hb2]; push_cast; ring
          have hf3 : 1 / ((1 + x) / 2 + (M : ℂ)) = 2 / (x + ((2 * M + 1 : ℕ) : ℂ)) := by
            rw [div_eq_div_iff h4 ha1]; push_cast; ring
          have hf4 : 1 / (1 + x / 2 + (M : ℂ)) = 2 / (x + ((2 * M + 1 + 1 : ℕ) : ℂ)) := by
            rw [div_eq_div_iff h3 hb1]; push_cast; ring
          rw [hp_odd, hp_even, hf1, hf2, hf3, hf4]
          ring
        linear_combination hterm_eq
    have hlim_lhs : Filter.Tendsto
        (fun M : ℕ ↦ (1 - x ^ 2) * ∑ k ∈ range M,
          ((1 / ((k : ℂ) + 1) - 1 / (1 - x / 2 + k)) -
            (1 / ((k : ℂ) + 1) - 1 / ((1 - x) / 2 + k)) +
            ((1 / ((k : ℂ) + 1) - 1 / (1 + x / 2 + k)) -
              (1 / ((k : ℂ) + 1) - 1 / ((1 + x) / 2 + k)))))
        Filter.atTop
        (𝓝 ((1 - x ^ 2) *
          ((-Real.eulerMascheroniConstant +
              ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / (1 - x / 2 + k))) -
            (-Real.eulerMascheroniConstant +
              ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((1 - x) / 2 + k))) +
            (-Real.eulerMascheroniConstant +
              ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / (1 + x / 2 + k))) -
            (-Real.eulerMascheroniConstant +
              ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((1 + x) / 2 + k)))))) := by
      convert hsum_all using 2
      rw [(hs1.sub hs3).tsum_add (hs2.sub hs4), hs1.tsum_sub hs3, hs2.tsum_sub hs4]
      ring
    rw [heq_seq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hsubseq
  have hdup1 := Complex.digamma_two_mul (s := (1 - x) / 2) (by
    simpa [show 2 * ((1 - x) / 2) = 1 - x by ring] using hp5)
  have hdup2 := Complex.digamma_two_mul (s := (1 + x) / 2) (by
    simpa [show 2 * ((1 + x) / 2) = 1 + x by ring] using hp6)
  rw [show 2 * ((1 - x) / 2) = 1 - x by ring, show (1 - x) / 2 + 1 / 2 = 1 - x / 2 by ring] at hdup1
  rw [show 2 * ((1 + x) / 2) = 1 + x by ring, show (1 + x) / 2 + 1 / 2 = 1 + x / 2 by ring] at hdup2
  rw [← hgauss_comb]
  linear_combination (2 * (1 - x ^ 2)) * (hdup1 + hdup2)

/-- **Theorem 2.1 (`\label{thm-one-hydigama}`, Eq. `\eqref{thm-one-equ-hydigama}`)**:
for $x \in \mathbb{C} \setminus (\mathbb{Z} \setminus \{0\})$,
$${}_3F_2\left({1, 1, 3/2 \atop 2 - x, 2 + x}; 1\right) = 4\log(2)(1 - x^2) +
  2(1 - x^2)(\psi(1 - x/2) + \psi(1 + x/2)) - 2(1 - x^2)(\psi(1 - x) + \psi(1 + x)).$$ -/
theorem theorem_2_1 {x : ℂ} (hx : ∀ k : ℤ, k ≠ 0 → x ≠ k) :
    Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] 1 =
      4 * Complex.log 2 * (1 - x ^ 2) +
        2 * (1 - x ^ 2) * (Complex.digamma (1 - x / 2) + Complex.digamma (1 + x / 2)) -
        2 * (1 - x ^ 2) * (Complex.digamma (1 - x) + Complex.digamma (1 + x)) :=
  eq_hypergeom_b_three_halves hx

/-! ### 2. Digamma Taylor Expansion, Generating Series, and the Genčev–Rucki Conjecture -/

private lemma hasSum_even_add_odd_complex {f : ℕ → ℂ} (hf : Summable f) :
    HasSum (fun m : ℕ ↦ f (2 * m) + f (2 * m + 1)) (∑' n : ℕ, f n) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have hsub := hf.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m by omega) Filter.tendsto_id)
    refine hsub.congr fun M ↦ ?_
    dsimp only [Function.comp_apply]
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
  · refine ((hf.norm.comp_injective fun _ _ h ↦ by omega).add
      (hf.norm.comp_injective fun _ _ h ↦ by omega)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun m ↦ norm_add_le _ _)

private lemma summable_digamma_prod {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ (-1 : ℂ) ^ p.2 * x ^ (p.2 + 1) / ((p.1 + 1 : ℂ) ^ (p.2 + 2))) := by
  have hsum_k : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 2)) := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr one_lt_two)
  have hmaj : Summable (fun p : ℕ × ℕ ↦ (1 / ((p.1 + 1 : ℝ) ^ 2)) * ‖x‖ ^ (p.2 + 1)) :=
    Summable.mul_of_nonneg hsum_k
      ((summable_geometric_of_lt_one (norm_nonneg x) hx).comp_injective (add_left_injective 1))
      (fun k ↦ one_div_nonneg.mpr (sq_nonneg ((k : ℝ) + 1)))
      (fun n ↦ pow_nonneg (norm_nonneg x) (n + 1))
  refine Summable.of_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
  have hnorm_p : ‖(p.1 : ℂ) + 1‖ = (p.1 : ℝ) + 1 := by
    have h1 : (p.1 : ℂ) + 1 = ((p.1 + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.norm_natCast]
    push_cast; rfl
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_pow,
    hnorm_p, div_eq_mul_inv, one_div]
  have hk1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
  have hpow_le : ((p.1 : ℝ) + 1) ^ 2 ≤ ((p.1 : ℝ) + 1) ^ (p.2 + 2) :=
    pow_le_pow_right₀ hk1 (by omega)
  have hsq_pos : (0 : ℝ) < ((p.1 : ℝ) + 1) ^ 2 := by positivity
  rw [mul_comm (‖x‖ ^ (p.2 + 1))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hsq_pos hpow_le)
    (pow_nonneg (norm_nonneg x) (p.2 + 1))

private lemma hasSum_digamma_row {x : ℂ} (hx : ‖x‖ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * x ^ (n + 1) / ((k + 1 : ℂ) ^ (n + 2)))
      (1 / ((k : ℂ) + 1) - 1 / (1 + x + k)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnorm_k : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    have h1 : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.norm_natCast]
    push_cast; rfl
  have hnorm_q : ‖-x / ((k : ℂ) + 1)‖ < 1 := by
    rw [norm_div, norm_neg, hnorm_k]
    exact (div_lt_one hk_pos).mpr (hx.trans_le hk1)
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_q).mul_left (x / ((k : ℂ) + 1) ^ 2)
  have hk_ne : (k : ℂ) + 1 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have h1xk_ne : 1 + x + (k : ℂ) ≠ 0 := by
    intro h0
    have hnorm : ‖(k + 1 : ℂ)‖ = ‖x‖ := by
      have : (k + 1 : ℂ) = -x := by linear_combination h0
      rw [this, norm_neg]
    have hm1 : (1 : ℝ) ≤ ‖(k + 1 : ℂ)‖ := by
      simpa only [← Nat.cast_add_one, Complex.norm_natCast] using
        (Nat.one_le_cast.mpr (Nat.succ_pos k))
    linarith
  have h1xk_ne' : (k : ℂ) + 1 + x ≠ 0 := fun h0 ↦ h1xk_ne (by linear_combination h0)
  have hsum_val : (x / ((k : ℂ) + 1) ^ 2) * (1 - -x / ((k : ℂ) + 1))⁻¹ =
      1 / ((k : ℂ) + 1) - 1 / (1 + x + k) := by
    field_simp [hk_ne, h1xk_ne, h1xk_ne']
    ring
  rw [hsum_val] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  rw [div_pow, neg_pow, pow_add x n 1, pow_one, add_comm n 2, pow_add ((k : ℂ) + 1) 2 n]
  field_simp [hk_ne]
  ring

/-- Taylor series expansion of the digamma function around $1$: for $\|x\| < 1$,
$$\psi(1 + x) + \gamma = \sum_{n=1}^\infty (-1)^{n-1} \zeta(n + 1) x^n.$$ -/
theorem hasSum_digamma_one_add {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * riemannZeta ((n + 2 : ℕ) : ℂ) * x ^ (n + 1))
      (Complex.digamma (1 + x) + Real.eulerMascheroniConstant) := by
  have h1x : ∀ m : ℕ, 1 + x ≠ -(m : ℂ) := by
    intro m h
    have hnorm : ‖(m + 1 : ℂ)‖ = ‖x‖ := by
      have : (m + 1 : ℂ) = -x := by linear_combination h
      rw [this, norm_neg]
    have hm1 : (1 : ℝ) ≤ ‖(m + 1 : ℂ)‖ := by
      simpa only [← Nat.cast_add_one, Complex.norm_natCast] using
        (Nat.one_le_cast.mpr (Nat.succ_pos m))
    linarith
  let g : ℕ × ℕ → ℂ :=
    fun p ↦ (-1 : ℂ) ^ p.2 * x ^ (p.2 + 1) / ((p.1 + 1 : ℂ) ^ (p.2 + 2))
  have hsum_prod : Summable g := summable_digamma_prod hx
  have hgauss_sum : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / (1 + x + k))
      (Complex.digamma (1 + x) + Real.eulerMascheroniConstant) := by
    rw [Complex.digamma_eq_gaussSeries h1x, neg_add_cancel_comm]
    exact (Complex.summable_gaussSeries (1 + x)).hasSum.congr_fun fun k ↦ by ring
  have hiter_row := hsum_prod.hasSum.prod_fiberwise
    fun k ↦ (hasSum_digamma_row hx k).summable.hasSum
  have htot_eq : (∑' p : ℕ × ℕ, g p) =
      Complex.digamma (1 + x) + Real.eulerMascheroniConstant :=
    (hiter_row.congr_fun fun k ↦ (hasSum_digamma_row hx k).tsum_eq.symm).unique hgauss_sum
  have hcol_sum : ∀ n : ℕ, Summable (fun k : ℕ ↦ g (k, n)) := fun n ↦
    hsum_prod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
  have hcol : ∀ n : ℕ,
      (∑' k : ℕ, g (k, n)) =
        (-1 : ℂ) ^ n * riemannZeta ((n + 2 : ℕ) : ℂ) * x ^ (n + 1) := fun n ↦ by
    have hre : (1 : ℝ) < (((n + 2 : ℕ) : ℂ)).re := by
      rw [Complex.natCast_re]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, ← tsum_mul_left,
      ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g]
    rw [cpow_natCast]
    ring
  have hswap_dig : (∑' p : ℕ × ℕ, g p.swap) = ∑' p : ℕ × ℕ, g p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq g
  have houter := hsum_prod.prod_symm.hasSum.prod_fiberwise fun n ↦ (hcol_sum n).hasSum
  rw [hswap_dig, htot_eq] at houter
  refine houter.congr_fun fun n ↦ (hcol n).symm

/-- **Section 2 generating identity (`\eqref{proof-thm-two-proecess-two}`)**:
for $\|x\| < 1$,
$$\frac{1}{2(1 - x^2)} {}_3F_2\left({1, 1, 3/2 \atop 2 - x, 2 + x}; 1\right) =
  2\log 2 + \sum_{n=1}^\infty 2(1 - 4^{-n})\zeta(2n + 1) x^{2n}.$$ -/
theorem eq_proof_thm_two_process_two {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        (if n = 0 then 2 * Complex.log 2
         else 2 * (1 - (4 : ℂ)⁻¹ ^ n) * riemannZeta ((2 * n + 1 : ℕ) : ℂ)) * x ^ (2 * n))
      ((1 / (2 * (1 - x ^ 2))) *
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] 1) := by
  have hx_nonint : ∀ k : ℤ, k ≠ 0 → x ≠ k := by
    intro k hk h
    have hnorm : (1 : ℝ) ≤ ‖x‖ := by
      rw [h, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hk
    linarith
  have hx2_lt : ‖x / 2‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hnegx_lt : ‖-x‖ < 1 := by rwa [norm_neg]
  have hnegx2_lt : ‖-(x / 2)‖ < 1 := by rwa [norm_neg]
  have hp_x := hasSum_digamma_one_add hx
  have hm_x := hasSum_digamma_one_add hnegx_lt
  have hp_x2 := hasSum_digamma_one_add hx2_lt
  have hm_x2 := hasSum_digamma_one_add hnegx2_lt
  have hsum_x : HasSum
      (fun m : ℕ ↦ -2 * riemannZeta ((2 * (m + 1) + 1 : ℕ) : ℂ) * x ^ (2 * (m + 1)))
      ((Complex.digamma (1 + x) + Real.eulerMascheroniConstant) +
        (Complex.digamma (1 + -x) + Real.eulerMascheroniConstant)) := by
    have hadd := hp_x.add hm_x
    have hev_od := hasSum_even_add_odd_complex hadd.summable
    rw [hadd.tsum_eq] at hev_od
    refine hev_od.congr_fun fun m ↦ ?_
    have hp_ev : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have hp_od : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hx_od : (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) := by rw [neg_pow, hp_od]; ring
    have hx_ev : (-x) ^ (2 * m + 1 + 1) = x ^ (2 * (m + 1)) := by
      rw [neg_pow, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
      norm_num
    have hidx : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
    rw [hp_ev, hp_od, hx_od, hx_ev, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hidx]
    ring
  have hsum_x2 : HasSum
      (fun m : ℕ ↦ -2 * (4 : ℂ)⁻¹ ^ (m + 1) * riemannZeta ((2 * (m + 1) + 1 : ℕ) : ℂ) *
        x ^ (2 * (m + 1)))
      ((Complex.digamma (1 + x / 2) + Real.eulerMascheroniConstant) +
        (Complex.digamma (1 + -(x / 2)) + Real.eulerMascheroniConstant)) := by
    have hadd := hp_x2.add hm_x2
    have hev_od := hasSum_even_add_odd_complex hadd.summable
    rw [hadd.tsum_eq] at hev_od
    refine hev_od.congr_fun fun m ↦ ?_
    have hp_ev : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have hp_od : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hx_od : (-(x / 2)) ^ (2 * m + 1) = -((x / 2) ^ (2 * m + 1)) := by
      rw [neg_pow, hp_od]; ring
    have hx_ev_pos : (x / 2) ^ (2 * (m + 1)) = (4 : ℂ)⁻¹ ^ (m + 1) * x ^ (2 * (m + 1)) := by
      rw [div_pow, pow_mul (2 : ℂ) 2 (m + 1), show (2 : ℂ) ^ 2 = 4 by norm_num, inv_pow,
        div_eq_mul_inv, mul_comm]
    have hx_ev1 : (-(x / 2)) ^ (2 * m + 1 + 1) = (4 : ℂ)⁻¹ ^ (m + 1) * x ^ (2 * (m + 1)) := by
      rw [neg_pow, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, ← pow_mul, hx_ev_pos]
      norm_num
    have hx_ev2 : (x / 2) ^ (2 * m + 1 + 1) = (4 : ℂ)⁻¹ ^ (m + 1) * x ^ (2 * (m + 1)) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hx_ev_pos]
    have hidx : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
    rw [hp_ev, hp_od, hx_od, hx_ev1, hx_ev2, hidx]
    ring
  have hdiff := hsum_x2.sub hsum_x
  have hval_eq : (1 / (2 * (1 - x ^ 2))) *
      Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] 1 =
      2 * Complex.log 2 +
        (((Complex.digamma (1 + x / 2) + Real.eulerMascheroniConstant) +
            (Complex.digamma (1 + -(x / 2)) + Real.eulerMascheroniConstant)) -
          ((Complex.digamma (1 + x) + Real.eulerMascheroniConstant) +
            (Complex.digamma (1 + -x) + Real.eulerMascheroniConstant))) := by
    have h1x2 : 1 - x ^ 2 ≠ 0 := fun h0 ↦ by
      have hx2 : x ^ 2 = 1 := by linear_combination -h0
      have hnorm2 : ‖x‖ ^ 2 = 1 := by rw [← norm_pow, hx2, norm_one]
      nlinarith [norm_nonneg x]
    rw [theorem_2_1 hx_nonint, ← sub_eq_add_neg, ← sub_eq_add_neg]
    field_simp [h1x2]
    ring
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ↓reduceIte, mul_zero, pow_zero, mul_one]
  rw [hval_eq, add_sub_cancel_left]
  refine hdiff.congr_fun fun m ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  ring

/-- **Section 2 finite generating product (`\eqref{equ-b-one}`)**:
for $n \in \mathbb{N}$ and $\|x\| < 1$,
$$\sum_{r=0}^\infty \zeta_n^\star(\{2\}_r) x^{2r} =
  \prod_{j=1}^n \left(1 - \frac{x^2}{j^2}\right)^{-1} =
  \frac{(1)_n^2}{(1 - x)_n (1 + x)_n}.$$ -/
theorem hasSum_unsignedHarmonicStar_replicate_two (n : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum
      (fun r : ℕ ↦ (MultipleZeta.unsignedHarmonicStar n (List.replicate r 2) : ℂ) * x ^ (2 * r))
      (((ascPochhammer ℂ n).eval 1) ^ 2 /
        ((ascPochhammer ℂ n).eval (1 - x) * (ascPochhammer ℂ n).eval (1 + x))) := by
  have hprod_eq : (((ascPochhammer ℂ n).eval 1) ^ 2 /
      ((ascPochhammer ℂ n).eval (1 - x) * (ascPochhammer ℂ n).eval (1 + x))) =
      ∏ k ∈ Finset.Icc 1 n, (1 - x ^ 2 / (k : ℂ) ^ 2)⁻¹ := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ← ih, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have h1mx : (1 - x + (m : ℂ)) ≠ 0 := fun h0 ↦ by
        have : x = ((m + 1 : ℕ) : ℂ) := by push_cast; linear_combination -h0
        have hnorm : (1 : ℝ) ≤ ‖x‖ := by
          rw [this, Complex.norm_natCast]
          exact_mod_cast Nat.succ_pos m
        linarith
      have h1px : (1 + x + (m : ℂ)) ≠ 0 := fun h0 ↦ by
        have : x = -((m + 1 : ℕ) : ℂ) := by push_cast; linear_combination h0
        have hnorm : (1 : ℝ) ≤ ‖x‖ := by
          rw [this, norm_neg, Complex.norm_natCast]
          exact_mod_cast Nat.succ_pos m
        linarith
      have h1m_sq : (1 - x ^ 2 / ((m + 1 : ℕ) : ℂ) ^ 2) ≠ 0 := fun h0 ↦ by
        have hx2 : x ^ 2 = ((m + 1 : ℕ) : ℂ) ^ 2 := by
          rw [sub_eq_zero, eq_div_iff (pow_ne_zero 2 hm1)] at h0
          linear_combination -h0
        have hnorm2 : ‖x‖ ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by
          rw [← norm_pow, hx2, norm_pow, Complex.norm_natCast]
        have hm1_r : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith [norm_nonneg x]
      have hfac_den : (1 - x + (m : ℂ)) * (1 + x + (m : ℂ)) =
          ((m + 1 : ℕ) : ℂ) ^ 2 - x ^ 2 := by
        push_cast
        ring
      have hden_rearr : (eval (1 - x) (ascPochhammer ℂ m) * (1 - x + (m : ℂ))) *
          (eval (1 + x) (ascPochhammer ℂ m) * (1 + x + (m : ℂ))) =
          (eval (1 - x) (ascPochhammer ℂ m) * eval (1 + x) (ascPochhammer ℂ m)) *
            (((m + 1 : ℕ) : ℂ) ^ 2 - x ^ 2) := by
        rw [← hfac_den]
        ring
      rw [hden_rearr]
      push_cast at hm1 h1m_sq ⊢
      field_simp [hm1, h1m_sq]
      ring
  have hprod := MultipleZeta.hasSum_unsignedHarmonicStarIcc_replicate_two le_rfl n
    (show ‖x‖ < ((1 : ℕ) : ℝ) by simpa using hx)
  simp_rw [MultipleZeta.unsignedHarmonicStarIcc_one_left] at hprod
  rwa [hprod_eq]

/-- **Section 2 double-series generating identity (`\eqref{equ-b-two}`)**:
for $\|x\| < 1$,
$$\sum_{r=0}^\infty \left(\sum_{n=1}^\infty \frac{\binom{2n}{n}}{n 4^n}
  \zeta_n^\star(\{2\}_r)\right) x^{2r} =
  \frac{1}{2(1 - x^2)} {}_3F_2\left({1, 1, 3/2 \atop 2 - x, 2 + x}; 1\right).$$ -/
theorem hasSum_apery_generating_series {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum
      (fun r : ℕ ↦
        ((∑' n : ℕ,
          (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
            MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2)) : ℂ) * x ^ (2 * r))
      ((1 / (2 * (1 - x ^ 2))) *
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] 1) := by
  have h1x2 : 1 - x ^ 2 ≠ 0 := fun h0 ↦ by
    have hx2 : x ^ 2 = 1 := by linear_combination -h0
    have hnorm2 : ‖x‖ ^ 2 = 1 := by rw [← norm_pow, hx2, norm_one]
    nlinarith [norm_nonneg x]
  have h_inv_le : ∀ n : ℕ,
      ∏ j ∈ Finset.Icc 1 (n + 1), (1 - ‖x‖ ^ 2 / (j : ℝ) ^ 2)⁻¹ ≤
        (∏' k : ℕ, (1 - (‖x‖ : ℂ) ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)⁻¹).re := by
    intro n
    have hm1 : 1 ≤ (1 : ℕ) := le_rfl
    have hw_lt : ‖(‖x‖ : ℂ)‖ < (1 : ℕ) := by simpa using hx
    have hmult := (MultipleZeta.multipliable_one_sub_div_sq hm1 (‖x‖ : ℂ)).inv₀
      (MultipleZeta.tprod_one_sub_div_sq_ne_zero hm1 hw_lt)
    have hge1 : ∀ k : ℕ, 1 ≤ (1 - ‖x‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun k ↦ by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hlt : ‖x‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 < 1 := by
        rw [div_lt_one (by positivity)]
        nlinarith [norm_nonneg x]
      have hle1 : 1 - ‖x‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
        linarith [show 0 ≤ ‖x‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 by positivity]
      exact (one_le_inv₀ (by linarith)).mpr hle1
    have hlim_real : Filter.Tendsto
        (fun N : ℕ ↦ ∏ k ∈ range N, (1 - ‖x‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)
        Filter.atTop
        (𝓝 (∏' k : ℕ, (1 - (‖x‖ : ℂ) ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)⁻¹).re) := by
      have h1 := ((Complex.continuous_re.tendsto _).comp hmult.hasProd.tendsto_prod_nat)
      refine h1.congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      have hcast_prod : (∏ k ∈ range N, (1 - (‖x‖ : ℂ) ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)⁻¹) =
          ((∏ k ∈ range N, (1 - ‖x‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast_prod, Complex.ofReal_re]
    have hIcc_eq : ∏ j ∈ Finset.Icc 1 (n + 1), (1 - ‖x‖ ^ 2 / (j : ℝ) ^ 2)⁻¹ =
        ∏ k ∈ range (n + 1), (1 - ‖x‖ ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      ring_nf
    rw [hIcc_eq]
    refine ge_of_tendsto hlim_real (eventually_atTop.mpr ⟨n + 1, fun N hN ↦ ?_⟩)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    clear hN
    generalize hm : n + 1 = m
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, Finset.prod_range_succ]
      exact ih.trans (le_mul_of_one_le_right
        (Finset.prod_nonneg fun k _ ↦ by have := hge1 k; linarith) (hge1 (m + d)))
  have hcb_sum : Summable (fun n : ℕ ↦ Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
    have hp := ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)))
    refine hp.of_nonneg_of_le
      (fun n ↦ div_nonneg (Real.centralBinomHalf_pos _).le (Nat.cast_nonneg _)) fun n ↦ ?_
    have hwallis := Real.centralBinomHalf_le_inv_sqrt (n + 1)
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq_le : Real.sqrt (((n + 1 : ℕ) : ℝ)) ≤ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    calc
      Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)
        ≤ (1 / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) + 1)) / ((n + 1 : ℕ) : ℝ) := by gcongr
      _ ≤ (1 / Real.sqrt (((n + 1 : ℕ) : ℝ))) / ((n + 1 : ℕ) : ℝ) := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hn1.le,
            ← Real.rpow_neg_one, ← Real.rpow_add hn1]
          congr 1
          ring
  let M_const : ℝ := (∏' k : ℕ, (1 - (‖x‖ : ℂ) ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)⁻¹).re
  let u : ℕ → ℝ := fun n ↦ Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)
  let v : ℕ → ℕ → ℝ := fun n r ↦
    MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) * ‖x‖ ^ (2 * r)
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n ↦
    div_nonneg (Real.centralBinomHalf_pos _).le (Nat.cast_nonneg _)
  have hv_nonneg : ∀ n r : ℕ, 0 ≤ v n r := fun n r ↦
    mul_nonneg (MultipleZeta.unsignedHarmonicStar_nonneg _ _) (pow_nonneg (norm_nonneg _) _)
  let f : ℕ × ℕ → ℂ := fun p ↦
    ((Real.centralBinomHalf (p.1 + 1) / ((p.1 + 1 : ℕ) : ℝ) *
      MultipleZeta.unsignedHarmonicStar (p.1 + 1) (List.replicate p.2 2)) : ℂ) *
      x ^ (2 * p.2)
  have hprod_sum : Summable f := by
    have hmaj : Summable (fun p : ℕ × ℕ ↦ u p.1 * v p.1 p.2) := by
      have hinner_sum : ∀ n : ℕ, Summable (v n) := by
        intro n
        have h1 := MultipleZeta.summable_norm_unsignedHarmonicStarIcc_replicate_two le_rfl (n + 1)
          (by simpa using hx : ‖x‖ < ((1 : ℕ) : ℝ))
        refine h1.congr fun r ↦ ?_
        dsimp only [v]
        rw [MultipleZeta.unsignedHarmonicStarIcc_one_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (MultipleZeta.unsignedHarmonicStar_nonneg _ _), norm_pow]
      have hinner_le : ∀ n : ℕ, (∑' r : ℕ, v n r) ≤ M_const := by
        intro n
        have h1 := MultipleZeta.hasSum_unsignedHarmonicStarIcc_replicate_two le_rfl (n + 1)
          (show ‖(‖x‖ : ℂ)‖ < ((1 : ℕ) : ℝ) by simpa using hx)
        have h1_re := congrArg Complex.re h1.tsum_eq
        have hcast_lhs : (∑' l : ℕ,
            (MultipleZeta.unsignedHarmonicStarIcc 1 (n + 1) (List.replicate l 2) : ℂ) *
              (‖x‖ : ℂ) ^ (2 * l)).re = ∑' r : ℕ, v n r := by
          rw [Complex.re_tsum h1.summable]
          refine tsum_congr fun r ↦ ?_
          dsimp only [v]
          rw [MultipleZeta.unsignedHarmonicStarIcc_one_left, ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        have hcast_rhs : (∏ k ∈ Finset.Icc 1 (n + 1),
            (1 - (‖x‖ : ℂ) ^ 2 / (k : ℂ) ^ 2)⁻¹).re =
            ∏ j ∈ Finset.Icc 1 (n + 1), (1 - ‖x‖ ^ 2 / (j : ℝ) ^ 2)⁻¹ := by
          have hprod_c : (∏ k ∈ Finset.Icc 1 (n + 1), (1 - (‖x‖ : ℂ) ^ 2 / (k : ℂ) ^ 2)⁻¹) =
              ((∏ j ∈ Finset.Icc 1 (n + 1), (1 - ‖x‖ ^ 2 / (j : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hprod_c, Complex.ofReal_re]
        rw [hcast_lhs, hcast_rhs] at h1_re
        exact h1_re.trans_le (h_inv_le n)
      refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (hu_nonneg p.1) (hv_nonneg p.1 p.2)).mpr
        ⟨fun n ↦ (hinner_sum n).mul_left (u n), ?_⟩
      simp_rw [tsum_mul_left]
      exact (hcb_sum.mul_right M_const).of_nonneg_of_le
        (fun n ↦ mul_nonneg (hu_nonneg n) (tsum_nonneg (hv_nonneg n)))
        (fun n ↦ mul_le_mul_of_nonneg_left (hinner_le n) (hu_nonneg n))
    refine Summable.of_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
    dsimp only [f, u, v]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_natCast, Real.norm_of_nonneg (Real.centralBinomHalf_pos _).le,
      Real.norm_of_nonneg (MultipleZeta.unsignedHarmonicStar_nonneg _ _),
      norm_pow, mul_assoc]
  have hrow : ∀ n : ℕ, HasSum (fun r : ℕ ↦ f (n, r))
      (((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) : ℂ) *
        (((ascPochhammer ℂ (n + 1)).eval 1) ^ 2 /
          ((ascPochhammer ℂ (n + 1)).eval (1 - x) * (ascPochhammer ℂ (n + 1)).eval (1 + x)))) := by
    intro n
    have h1 := (hasSum_unsignedHarmonicStar_replicate_two (n + 1) hx).mul_left
      (((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) : ℂ))
    refine h1.congr_fun fun r ↦ ?_
    dsimp only [f]
    push_cast
    ring
  have hx_nonint : ∀ k : ℤ, k ≠ 0 → x ≠ k := by
    intro k hk h
    have hnorm : (1 : ℝ) ≤ ‖x‖ := by
      rw [h, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hk
    linarith
  have hsum_rows : HasSum (fun n : ℕ ↦
      ((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) : ℂ) *
        (((ascPochhammer ℂ (n + 1)).eval 1) ^ 2 /
          ((ascPochhammer ℂ (n + 1)).eval (1 - x) * (ascPochhammer ℂ (n + 1)).eval (1 + x))))
      ((1 / (2 * (1 - x ^ 2))) *
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] 1) := by
    have hhg := summable_generalizedCoeff_prop41 hx_nonint (a := 1) (b := 3 / 2) (by norm_num)
    have hcast : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; ring
    rw [Complex.ofReal_one, hcast] at hhg
    have hhas := hhg.hasSum.mul_left (1 / (2 * (1 - x ^ 2)))
    rw [← Hypergeometric.generalized_def] at hhas
    refine hhas.congr_fun fun n ↦ ?_
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
      Real.centralBinomHalf_eq_ascPochhammer_div_factorial]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ascPochhammer_eval_one, one_pow, mul_one]
    have h_half_succ : ((Polynomial.eval (1 / 2 : ℝ) (ascPochhammer ℝ (n + 1)) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (ascPochhammer ℂ n).eval (3 / 2 : ℂ) := by
      have h1 := Hypergeometric.ascPochhammer_eval_succ_left n (1 / 2 : ℝ)
      rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by ring] at h1
      rw [h1]
      have hcast_p : ∀ (m : ℕ) (r : ℝ),
          ((Polynomial.eval r (ascPochhammer ℝ m) : ℝ) : ℂ) = (ascPochhammer ℂ m).eval (r : ℂ) := by
        intro m r
        induction m with
        | zero => simp
        | succ k ih => simp [ascPochhammer_succ_eval, ih]
      rw [Complex.ofReal_mul, hcast_p n (3 / 2 : ℝ)]
      push_cast
      ring
    have h1mx_succ : (ascPochhammer ℂ (n + 1)).eval (1 - x) =
        (1 - x) * (ascPochhammer ℂ n).eval (2 - x) := by
      simpa [show (1 - x) + 1 = 2 - x by ring] using
        Hypergeometric.ascPochhammer_eval_succ_left n (1 - x)
    have h1px_succ : (ascPochhammer ℂ (n + 1)).eval (1 + x) =
        (1 + x) * (ascPochhammer ℂ n).eval (2 + x) := by
      simpa [show (1 + x) + 1 = 2 + x by ring] using
        Hypergeometric.ascPochhammer_eval_succ_left n (1 + x)
    have hn1_ne : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h1mx_ne : 1 - x ≠ 0 := fun h0 ↦ by
      have hx1 : x = 1 := by linear_combination -h0
      have hnorm : ‖x‖ = 1 := by rw [hx1, norm_one]
      linarith
    have h1px_ne : 1 + x ≠ 0 := fun h0 ↦ by
      have hx1 : x = -1 := by linear_combination h0
      have hnorm : ‖x‖ = 1 := by rw [hx1, norm_neg, norm_one]
      linarith
    have h2mx_ne : (ascPochhammer ℂ n).eval (2 - x) ≠ 0 := by
      rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨m, _, hm⟩
      exact hx_nonint ((m + 2 : ℤ)) (by omega) (by push_cast; linear_combination -hm)
    have h2px_ne : (ascPochhammer ℂ n).eval (2 + x) ≠ 0 := by
      rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨m, _, hm⟩
      exact hx_nonint (-((m + 2 : ℤ))) (by omega) (by push_cast; linear_combination hm)
    rw [Complex.ofReal_div, h_half_succ, h1mx_succ, h1px_succ, Nat.factorial_succ]
    push_cast
    field_simp [hn1_ne, hfac_ne, h1mx_ne, h1px_ne, h2mx_ne, h2px_ne, h1x2]
    ring
  have hiter_row := hprod_sum.hasSum.prod_fiberwise fun n ↦ (hrow n).summable.hasSum
  have htot_eq : (∑' p : ℕ × ℕ, f p) =
      (1 / (2 * (1 - x ^ 2))) *
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - x, 2 + x] 1 :=
    (hsum_rows.unique (hiter_row.congr_fun fun n ↦ (hrow n).tsum_eq.symm)).symm
  have hcol_sum : ∀ r : ℕ, Summable (fun n : ℕ ↦ f (n, r)) := fun r ↦
    hprod_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
  have hiter_col := hprod_sum.prod_symm.hasSum.prod_fiberwise fun r ↦ (hcol_sum r).hasSum
  have hswap_tot : (∑' p : ℕ × ℕ, f p.swap) = ∑' p : ℕ × ℕ, f p :=
    (Equiv.prodComm ℕ ℕ).tsum_eq f
  rw [hswap_tot, htot_eq] at hiter_col
  refine hiter_col.congr_fun fun r ↦ ?_
  dsimp only [Prod.swap, f]
  exact tsum_mul_right.symm

/-- **Theorem 2.2 (`\label{thm-Apery-zeta}`, Eq. `\eqref{thm-equ-Apery-zeta}`)**:
for every positive integer $r \ge 1$,
$$\sum_{n=1}^\infty \frac{\binom{2n}{n}}{n 4^n} \zeta_n^\star(\{2\}_r) =
  2(1 - 4^{-r}) \zeta(2r + 1).$$ -/
theorem theorem_2_2 {r : ℕ} (hr : 1 ≤ r) :
    (∑' n : ℕ,
      (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2)) =
      2 * (1 - (4 : ℝ)⁻¹ ^ r) * (riemannZeta ((2 * r + 1 : ℕ) : ℂ)).re := by
  let a : ℕ → ℝ := fun m ↦
    ∑' n : ℕ,
      (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate m 2)
  let b : ℕ → ℝ := fun m ↦
    if m = 0 then 2 * Real.log 2
    else 2 * (1 - (4 : ℝ)⁻¹ ^ m) * (riemannZeta ((2 * m + 1 : ℕ) : ℂ)).re
  have hcoeff_eq := MultipleZeta.eq_of_hasSum_mul_pow_two_mul (a := a) (b := b)
    (g := fun q : ℝ ↦
      ((1 / (2 * (1 - (q : ℂ) ^ 2))) *
        Hypergeometric.generalized ![1, 1, (3 / 2 : ℂ)] ![2 - (q : ℂ), 2 + (q : ℂ)] 1).re)
    (fun {q} hq0 hq1 ↦ by
      have hq_norm : ‖(q : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact hq1
      have h1 := Complex.reCLM.hasSum (hasSum_apery_generating_series hq_norm)
      refine h1.congr_fun fun m ↦ ?_
      dsimp only [Complex.reCLM_apply, a]
      have hpow_c : ((q : ℂ)) ^ (2 * m) = ((q ^ (2 * m) : ℝ) : ℂ) := by push_cast; rfl
      have htsum_c : (∑' n : ℕ,
          ((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) : ℂ) *
            ((MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate m 2) : ℝ) : ℂ)) =
          ((∑' n : ℕ, (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
            MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate m 2) : ℝ) : ℂ) := by
        have hmul : ∀ n : ℕ,
            ((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) : ℂ) *
              ((MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate m 2) : ℝ) : ℂ) =
              ((Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ) *
                MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate m 2) : ℝ) : ℂ) := by
          intro n; push_cast; rfl
        simp_rw [hmul]
        rw [← Complex.ofReal_tsum]
      rw [hpow_c, htsum_c, ← Complex.ofReal_mul, Complex.ofReal_re])
    (fun {q} hq0 hq1 ↦ by
      have hq_norm : ‖(q : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact hq1
      have h1 := Complex.reCLM.hasSum (eq_proof_thm_two_process_two hq_norm)
      refine h1.congr_fun fun m ↦ ?_
      dsimp only [Complex.reCLM_apply, b]
      have hpow_c : ((q : ℂ)) ^ (2 * m) = ((q ^ (2 * m) : ℝ) : ℂ) := by push_cast; rfl
      rw [hpow_c]
      split_ifs with hm0
      · have hlog2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) :=
          (Complex.ofReal_log zero_le_two).symm
        have hlog : (2 * Complex.log 2 * ((q ^ (2 * m) : ℝ) : ℂ)) =
            ((2 * Real.log 2 * q ^ (2 * m) : ℝ) : ℂ) := by
          rw [hlog2]
          push_cast
          ring
        rw [hlog, Complex.ofReal_re]
      · have hcoef_c : 2 * (1 - (4 : ℂ)⁻¹ ^ m) * riemannZeta ((2 * m + 1 : ℕ) : ℂ) *
            ((q ^ (2 * m) : ℝ) : ℂ) =
            ((2 * (1 - (4 : ℝ)⁻¹ ^ m) * q ^ (2 * m) : ℝ) : ℂ) *
              riemannZeta ((2 * m + 1 : ℕ) : ℂ) := by
          push_cast
          ring
        rw [hcoef_c, Complex.re_ofReal_mul]
        ring)
    r
  dsimp only [a, b] at hcoeff_eq
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at hcoeff_eq
  exact hcoeff_eq

/-- **Conjecture 1.1 (`\label{con-one}`, Eq. `\eqref{equ-con-one}`,
Genčev–Rucki Conjecture)**: for every integer $r > 1$,
$$\sum_{n=1}^\infty \frac{\binom{2n}{n}}{n 4^n} \zeta_n^\star(\{2\}_r) =
  2(1 - 4^{-r}) \zeta(2r + 1).$$ -/
theorem conjecture_1_1 {r : ℕ} (hr : 1 < r) :
    (∑' n : ℕ,
      (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2)) =
      2 * (1 - (4 : ℝ)⁻¹ ^ r) * (riemannZeta ((2 * r + 1 : ℕ) : ℂ)).re :=
  theorem_2_2 (by omega)

end Papers.arxiv_2510_09052
