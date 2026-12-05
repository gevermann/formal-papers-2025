module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Interpolated
   multiple $t$-values of general level with fixed weight, depth and height", arXiv:2504.14599,
   https://arxiv.org/abs/2504.14599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Papers.arxiv_2504_14599.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Dougall
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

/-!
# Hypergeometric Summation Formulas and Shifted Gamma Expansions

This module proves the classical ${}_3F_2(1)$ summation identities and Gamma-ratio power-series
expansions used in Section 3 of Zhonghua Li and Zhenlu Wang (`arXiv:2504.14599`), all from
standard Lean axioms:

1. **PBM 7.4.4.28** (`hypergeometric_3F2_one_pbm_7_4_4_28`): ${}_3F_2(a, b, 1; c, 2+a+b-c; 1)$
   via exact telescoping and Euler's complex Gamma asymptotic.
2. **Dixon's ${}_3F_2(1)$ formula at $(1, 1/2, C)$** (`hypergeometric_3F2_one_dixon_one_half`):
   derived from Dougall's bilateral ${}_2H_2$ summation via index symmetry $f(-n - 1) = f(n)$.
3. **Shifted Gamma log-$t$-value expansion** (`Gamma_sub_div_Gamma_eq_exp_tsum_multipleTValue`,
   `gamma_ratio_eq_exp_tsum_multipleTValue`): the level-$N$ log-$t$ expansion and four-Gamma ratio.
4. **Legendre duplication and classical-$t$ Gamma ratio** (`Gamma_half_sub_half_eq`,
   `pi_div_eight_mul_gamma_ratio_sq_eq`): Gamma-ratio evaluation for weighted multiple $t$-sums.

## Main declarations

* `hypergeometric_3F2_one_pbm_7_4_4_28`, `hypergeometric_3F2_one_dixon_one_half`
* `Gamma_sub_div_Gamma_eq_exp_tsum_multipleTValue`, `gamma_ratio_eq_exp_tsum_multipleTValue`
* `Gamma_half_sub_half_eq`, `pi_div_eight_mul_gamma_ratio_sq_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.14599`), Section 3:
Eq. (3.1) (lines 335–337), `[Li-Wang, Lemma 2.8]` (lines 344–350), Dixon's specialization
(lines 378–386), and the duplication/Gamma expansion (lines 387–395).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_14599

open Asymptotics Complex Filter Finset Topology

/-! ### 1. Summation Formula PBM 7.4.4.28 -/

private lemma generalizedCoeff_three_two_one (a b c d : ℂ) (n : ℕ) :
    Hypergeometric.generalizedCoeff ![a, b, (1 : ℂ)] ![c, d] 1 n =
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b) /
        ((ascPochhammer ℂ n).eval c * (ascPochhammer ℂ n).eval d) := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma ascPochhammer_eval_ne_zero {w : ℂ} (hw : ∀ k : ℕ, w + (k : ℂ) ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval w ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (hw n)

private lemma ascPochhammer_eval_succ_left (w : ℂ) (n : ℕ) :
    (ascPochhammer ℂ (n + 1)).eval w = w * (ascPochhammer ℂ n).eval (w + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

private lemma ascPochhammer_eval_add_one_eq {w : ℂ} (hw0 : w ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval (w + 1) = (ascPochhammer ℂ n).eval w * (w + n) / w := by
  rw [eq_div_iff hw0, mul_comm, ← ascPochhammer_eval_succ_left, ascPochhammer_succ_eval]

private lemma gamma_add_nat_eq_mul_ascPochhammer {w : ℂ} (hw : ∀ k : ℕ, w + (k : ℂ) ≠ 0) (n : ℕ) :
    Complex.Gamma (w + n) = Complex.Gamma w * (ascPochhammer ℂ n).eval w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show w + ((n + 1 : ℕ) : ℂ) = (w + n) + 1 by push_cast; ring,
      Complex.Gamma_add_one (w + n) (hw n), ih, ascPochhammer_succ_eval]; ring

private lemma gamma_ne_zero_of_forall_add_nat {w : ℂ} (hw : ∀ k : ℕ, w + (k : ℂ) ≠ 0) :
    Complex.Gamma w ≠ 0 :=
  Complex.Gamma_ne_zero fun k hk ↦ hw k (by linear_combination hk)

private lemma generalizedCoeff_three_two_one_shift {a b c : ℂ}
    (hc : ∀ n : ℕ, c - 1 + (n : ℂ) ≠ 0) (hd : ∀ n : ℕ, 1 + a + b - c + (n : ℂ) ≠ 0) (n : ℕ) :
    Hypergeometric.generalizedCoeff ![a, b, (1 : ℂ)] ![c, 2 + a + b - c] 1 n =
      ((c - 1) * (1 + a + b - c)) *
        (((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b) /
          ((ascPochhammer ℂ n).eval (c - 1) * (ascPochhammer ℂ n).eval (1 + a + b - c))) /
        ((c - 1 + n) * (1 + a + b - c + n)) := by
  have hc0 : c - 1 ≠ 0 := by simpa using hc 0
  have hd0 : 1 + a + b - c ≠ 0 := by simpa using hd 0
  have hpc := ascPochhammer_eval_add_one_eq hc0 n; rw [sub_add_cancel] at hpc
  have hpd := ascPochhammer_eval_add_one_eq hd0 n
  rw [show 1 + a + b - c + 1 = 2 + a + b - c by ring] at hpd
  rw [generalizedCoeff_three_two_one, hpc, hpd]
  field_simp [hc0, hd0, hc n, hd n, ascPochhammer_eval_ne_zero hc n,
    ascPochhammer_eval_ne_zero hd n]

private lemma tendsto_pochhammer_ratio_pbm {a b c : ℂ}
    (hc : ∀ n : ℕ, c - 1 + (n : ℂ) ≠ 0) (hd : ∀ n : ℕ, 1 + a + b - c + (n : ℂ) ≠ 0)
    (ha : ∀ n : ℕ, a + (n : ℂ) ≠ 0) (hb : ∀ n : ℕ, b + (n : ℂ) ≠ 0) :
    Tendsto (fun n : ℕ ↦
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b) /
        ((ascPochhammer ℂ n).eval (c - 1) * (ascPochhammer ℂ n).eval (1 + a + b - c)))
      atTop
      (𝓝 (Complex.Gamma (c - 1) * Complex.Gamma (1 + a + b - c) /
        (Complex.Gamma a * Complex.Gamma b))) := by
  set d₁ : ℂ := 1 + a + b - c
  have hq := (IsEquivalent.refl (u := Function.const ℕ
      (Complex.Gamma (c - 1) * Complex.Gamma d₁ / (Complex.Gamma a * Complex.Gamma b)))).mul
    (((Complex.isEquivalent_Gamma_natCast_add_one_add (a - 1)).mul
      (Complex.isEquivalent_Gamma_natCast_add_one_add (b - 1))).div
      ((Complex.isEquivalent_Gamma_natCast_add_one_add (c - 2)).mul
        (Complex.isEquivalent_Gamma_natCast_add_one_add (d₁ - 1))))
  refine ((hq.congr_left ?_).congr_right ?_).tendsto_const
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    simp only [Pi.mul_apply, Pi.div_apply, Function.const_apply]
    rw [show (n : ℂ) + 1 + (a - 1) = a + n by ring, show (n : ℂ) + 1 + (b - 1) = b + n by ring,
      show (n : ℂ) + 1 + (c - 2) = c - 1 + n by ring,
      show (n : ℂ) + 1 + (d₁ - 1) = d₁ + n by ring,
      gamma_add_nat_eq_mul_ascPochhammer ha n, gamma_add_nat_eq_mul_ascPochhammer hb n,
      gamma_add_nat_eq_mul_ascPochhammer hc n, gamma_add_nat_eq_mul_ascPochhammer hd n]
    field_simp [gamma_ne_zero_of_forall_add_nat ha, gamma_ne_zero_of_forall_add_nat hb,
      gamma_ne_zero_of_forall_add_nat hc, gamma_ne_zero_of_forall_add_nat hd,
      ascPochhammer_eval_ne_zero hc n, ascPochhammer_eval_ne_zero hd n]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hpow : (n : ℂ) ^ (a - 1) * (n : ℂ) ^ (b - 1) = (n : ℂ) ^ (c - 2) * (n : ℂ) ^ (d₁ - 1) := by
      rw [← Complex.cpow_add _ _ hn_ne, ← Complex.cpow_add _ _ hn_ne]; congr 1; simp only [d₁]; ring
    have hden : (n : ℂ) ^ (c - 2) * (n : ℂ) ^ (d₁ - 1) ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne))
    simp only [Pi.mul_apply, Pi.div_apply, Function.const_apply]
    rw [show ((n : ℂ) ^ (a - 1) * (n.factorial : ℂ)) * ((n : ℂ) ^ (b - 1) * (n.factorial : ℂ)) /
          (((n : ℂ) ^ (c - 2) * (n.factorial : ℂ)) * ((n : ℂ) ^ (d₁ - 1) * (n.factorial : ℂ))) =
          ((n : ℂ) ^ (a - 1) * (n : ℂ) ^ (b - 1)) /
            ((n : ℂ) ^ (c - 2) * (n : ℂ) ^ (d₁ - 1)) by field_simp [hfac],
      hpow, div_self hden, mul_one]

private lemma summable_norm_three_two_one_pbm {a b c : ℂ}
    (hc : ∀ n : ℕ, c - 1 + (n : ℂ) ≠ 0) (hd : ∀ n : ℕ, 1 + a + b - c + (n : ℂ) ≠ 0)
    (ha : ∀ n : ℕ, a + (n : ℂ) ≠ 0) (hb : ∀ n : ℕ, b + (n : ℂ) ≠ 0) :
    Summable fun n : ℕ ↦
      ‖Hypergeometric.generalizedCoeff ![a, b, (1 : ℂ)] ![c, 2 + a + b - c] 1 n‖ := by
  set d₁ : ℂ := 1 + a + b - c
  simp_rw [generalizedCoeff_three_two_one_shift hc hd]
  obtain ⟨M, hM⟩ := (tendsto_pochhammer_ratio_pbm hc hd ha hb).norm.isBoundedUnder_le
  rw [Filter.eventually_map] at hM
  have hlin : ∀ s : ℂ, ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ ‖s + (n : ℂ)‖ := fun s ↦ by
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * ‖s‖) + 1)] with n hn
    have hns : 2 * ‖s‖ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * ‖s‖) ≤ n))
    have hrev := norm_sub_norm_le ((n : ℂ)) (-s)
    rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_natCast] at hrev; linarith
  refine ((Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2)).mul_left
    (4 * ‖(c - 1) * d₁‖ * max M 0)).of_norm_bounded_eventually_nat ?_
  filter_upwards [hM, hlin (c - 1), hlin d₁, eventually_gt_atTop 0] with n hMn hcn hdn hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_div, norm_mul ((c - 1) * d₁), norm_mul (c - 1 + n)]
  calc
    ‖(c - 1) * d₁‖ *
        ‖((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b) /
          ((ascPochhammer ℂ n).eval (c - 1) * (ascPochhammer ℂ n).eval d₁)‖ /
        (‖c - 1 + n‖ * ‖d₁ + n‖)
        ≤ (‖(c - 1) * d₁‖ * max M 0) / (((n : ℝ) / 2) * ((n : ℝ) / 2)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hMn.trans (le_max_left M 0)) (norm_nonneg _))
            (by positivity) (mul_le_mul hcn hdn (by positivity) (norm_nonneg _))
    _ = (4 * ‖(c - 1) * d₁‖ * max M 0) * (1 / (n : ℝ) ^ 2) := by ring

/-- **PBM 7.4.4.28** (`main.tex`, Eq. (3.1)): for `a, b, c : ℂ` away from the Gamma poles and with
`1 + a - c ≠ 0` and `1 + b - c ≠ 0`,
$${}_3F_2\left(\begin{matrix} a, b, 1 \\ c, 2+a+b-c \end{matrix}; 1\right)
  = \frac{1+a+b-c}{(1+a-c)(1+b-c)}\left(1 - c +
      \frac{\Gamma(c)\Gamma(1+a+b-c)}{\Gamma(a)\Gamma(b)}\right).$$ -/
theorem hypergeometric_3F2_one_pbm_7_4_4_28 {a b c : ℂ}
    (hc : ∀ n : ℕ, c - 1 + (n : ℂ) ≠ 0) (hd : ∀ n : ℕ, 1 + a + b - c + (n : ℂ) ≠ 0)
    (ha : ∀ n : ℕ, a + (n : ℂ) ≠ 0) (hb : ∀ n : ℕ, b + (n : ℂ) ≠ 0)
    (hac : 1 + a - c ≠ 0) (hbc : 1 + b - c ≠ 0) :
    Hypergeometric.generalized ![a, b, (1 : ℂ)] ![c, 2 + a + b - c] 1 =
      (1 + a + b - c) / ((1 + a - c) * (1 + b - c)) *
        (1 - c + Complex.Gamma c * Complex.Gamma (1 + a + b - c) /
          (Complex.Gamma a * Complex.Gamma b)) := by
  set d₁ : ℂ := 1 + a + b - c
  let U : ℕ → ℂ := fun n ↦
    ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b) /
      ((ascPochhammer ℂ n).eval (c - 1) * (ascPochhammer ℂ n).eval d₁)
  have hc0 : c - 1 ≠ 0 := by simpa using hc 0
  have hd0 : d₁ ≠ 0 := by simpa using hd 0
  have hstep : ∀ n : ℕ,
      Hypergeometric.generalizedCoeff ![a, b, (1 : ℂ)] ![c, 2 + a + b - c] 1 n =
        -((c - 1) * d₁ / ((1 + a - c) * (1 + b - c))) * (U n - U (n + 1)) := fun n ↦ by
    rw [generalizedCoeff_three_two_one_shift hc hd n]
    have hdiff : U n - U (n + 1) =
        (-(1 + a - c) * (1 + b - c)) * U n / ((c - 1 + n) * (d₁ + n)) := by
      simp only [U, ascPochhammer_succ_eval]
      have hpoly : (c - 1 + (n : ℂ)) * (d₁ + (n : ℂ)) - (a + (n : ℂ)) * (b + (n : ℂ)) =
          -(1 + a - c) * (1 + b - c) := by simp only [d₁]; ring
      field_simp [hc n, hd n, ascPochhammer_eval_ne_zero hc n, ascPochhammer_eval_ne_zero hd n]
      linear_combination (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b * hpoly
    rw [hdiff]; dsimp only [U, d₁]
    field_simp [hc0, hd0, hac, hbc, hc n, hd n]
  have hsum_range : ∀ M : ℕ,
      (∑ n ∈ Finset.range M,
          Hypergeometric.generalizedCoeff ![a, b, (1 : ℂ)] ![c, 2 + a + b - c] 1 n) =
        -((c - 1) * d₁ / ((1 + a - c) * (1 + b - c))) * (1 - U M) := fun M ↦ by
    simp_rw [hstep, ← Finset.mul_sum]; congr 1; simpa [U] using Finset.sum_range_sub' U M
  have hlim : Tendsto
      (fun M : ℕ ↦ ∑ n ∈ Finset.range M,
        Hypergeometric.generalizedCoeff ![a, b, (1 : ℂ)] ![c, 2 + a + b - c] 1 n)
      atTop
      (𝓝 ((1 + a + b - c) / ((1 + a - c) * (1 + b - c)) *
        (1 - c + Complex.Gamma c * Complex.Gamma (1 + a + b - c) /
          (Complex.Gamma a * Complex.Gamma b)))) := by
    simp_rw [hsum_range]
    have hlim' := ((tendsto_const_nhds (x := (1 : ℂ))).sub
      (tendsto_pochhammer_ratio_pbm hc hd ha hb)).const_mul
      (-((c - 1) * d₁ / ((1 + a - c) * (1 + b - c))))
    have hval :
        -((c - 1) * d₁ / ((1 + a - c) * (1 + b - c))) *
            (1 - Complex.Gamma (c - 1) * Complex.Gamma d₁ / (Complex.Gamma a * Complex.Gamma b)) =
          (1 + a + b - c) / ((1 + a - c) * (1 + b - c)) *
            (1 - c + Complex.Gamma c * Complex.Gamma (1 + a + b - c) /
              (Complex.Gamma a * Complex.Gamma b)) := by
      rw [show Complex.Gamma c = (c - 1) * Complex.Gamma (c - 1) by
        simpa [sub_add_cancel] using Complex.Gamma_add_one (c - 1) hc0]
      simp only [d₁]
      field_simp [hac, hbc, gamma_ne_zero_of_forall_add_nat ha,
        gamma_ne_zero_of_forall_add_nat hb]
      ring
    rwa [hval] at hlim'
  rw [Hypergeometric.generalized_def]
  exact ((hasSum_iff_tendsto_nat_of_summable_norm
    (summable_norm_three_two_one_pbm hc hd ha hb)).mpr hlim).tsum_eq

/-! ### 2. Dixon's ${}_3F_2(1)$ Formula at $(1, 1/2, C)$ via Dougall's Bilateral Sum -/

private lemma bilateralPochhammer_dixon_symm (C : ℂ) (hC1 : C ≠ 1) (n : ℕ) :
    (Hypergeometric.bilateralPochhammer (1 / 2 : ℂ) (Int.negSucc n) *
        Hypergeometric.bilateralPochhammer C (Int.negSucc n)) /
      (Hypergeometric.bilateralPochhammer (3 / 2 : ℂ) (Int.negSucc n) *
        Hypergeometric.bilateralPochhammer (2 - C) (Int.negSucc n)) =
    (Hypergeometric.bilateralPochhammer (1 / 2 : ℂ) (n : ℤ) *
        Hypergeometric.bilateralPochhammer C (n : ℤ)) /
      (Hypergeometric.bilateralPochhammer (3 / 2 : ℂ) (n : ℤ) *
        Hypergeometric.bilateralPochhammer (2 - C) (n : ℤ)) := by
  simp only [Hypergeometric.bilateralPochhammer_negSucc, Hypergeometric.bilateralPochhammer_natCast]
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℂ) - 3 / 2 = -(1 / 2) by norm_num,
    show (1 : ℂ) - (2 - C) = C - 1 by ring, ascPochhammer_eval_succ_left (1 / 2 : ℂ) n,
    ascPochhammer_eval_succ_left (1 - C) n, ascPochhammer_eval_succ_left (-(1 / 2 : ℂ)) n,
    ascPochhammer_eval_succ_left (C - 1) n, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
    show (1 - C) + 1 = 2 - C by ring, show -(1 / 2 : ℂ) + 1 = 1 / 2 by norm_num,
    show (C - 1) + 1 = C by ring]
  have h1 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have h2 : (-(1 / 2 : ℂ)) ≠ 0 := by norm_num
  have h3 : 1 - C ≠ 0 := sub_ne_zero.mpr hC1.symm
  have h4 : C - 1 ≠ 0 := sub_ne_zero.mpr hC1
  have hpow : (-1 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show ((-1 : ℂ) ^ (n + 1) / ((1 / 2 : ℂ) * (ascPochhammer ℂ n).eval (3 / 2 : ℂ)) *
        ((-1 : ℂ) ^ (n + 1) / ((1 - C) * (ascPochhammer ℂ n).eval (2 - C)))) /
      ((-1 : ℂ) ^ (n + 1) / (-(1 / 2 : ℂ) * (ascPochhammer ℂ n).eval (1 / 2 : ℂ)) *
        ((-1 : ℂ) ^ (n + 1) / ((C - 1) * (ascPochhammer ℂ n).eval C))) =
      ((-(1 / 2 : ℂ) * (C - 1)) / ((1 / 2 : ℂ) * (1 - C))) *
        (((ascPochhammer ℂ n).eval (1 / 2 : ℂ) * (ascPochhammer ℂ n).eval C) /
          ((ascPochhammer ℂ n).eval (3 / 2 : ℂ) * (ascPochhammer ℂ n).eval (2 - C))) by
      field_simp [h1, h2, h3, h4, hpow],
    show (-(1 / 2 : ℂ) * (C - 1)) / ((1 / 2 : ℂ) * (1 - C)) = 1 by field_simp [h1, h3]; ring,
    one_mul]

private lemma tsum_int_eq_tsum_nat_add_tsum_negSucc {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (Int.negSucc n) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) Int.negSucc
      invFun := fun k ↦ match k with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun k ↦ by cases k <;> rfl }
  have hf_sum : Summable (f ∘ e) := (Equiv.summable_iff e).mpr hf
  rw [← Equiv.tsum_eq e f]
  exact Summable.tsum_sum (hf_sum.comp_injective Sum.inl_injective)
    (hf_sum.comp_injective Sum.inr_injective)

/-- **Dixon's ${}_3F_2(1)$ evaluation at $(1, 1/2, C)$** (`main.tex`, lines 378–386): for
`Re(C) < 1` with `C ∉ ℤ`,
$${}_3F_2\left(\begin{matrix} C, \tfrac{1}{2}, 1 \\ 2 - C, \tfrac{3}{2} \end{matrix}; 1\right)
  = \frac{\sqrt{\pi}}{2} \frac{\Gamma(\frac{3}{2})\Gamma(2 - C)\Gamma(1 - C)}
      {\Gamma(\frac{3}{2} - C)^2}.$$ -/
theorem hypergeometric_3F2_one_dixon_one_half {C : ℂ} (hC_re : C.re < 1)
    (hC_int : ∀ n : ℤ, C ≠ n) :
    Hypergeometric.generalized ![C, (1 / 2 : ℂ), (1 : ℂ)] ![2 - C, (3 / 2 : ℂ)] 1 =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) / 2 *
        (Complex.Gamma (3 / 2 : ℂ) * Complex.Gamma (2 - C) * Complex.Gamma (1 - C) /
          Complex.Gamma (3 / 2 - C) ^ 2) := by
  let f : ℤ → ℂ := fun n ↦
    (Hypergeometric.bilateralPochhammer (1 / 2 : ℂ) n *
        Hypergeometric.bilateralPochhammer C n) /
      (Hypergeometric.bilateralPochhammer (3 / 2 : ℂ) n *
        Hypergeometric.bilateralPochhammer (2 - C) n)
  have hre : 1 < ((3 / 2 : ℂ) + (2 - C) - 1 / 2 - C).re := by
    simp only [add_re, sub_re, div_ofNat_re, one_re, re_ofNat]; linarith
  have hpos_add : ∀ {w : ℂ}, 0 < w.re → ∀ k : ℕ, w + (k : ℂ) ≠ 0 := fun hw k h0 ↦ by
    have := congrArg Complex.re h0
    simp only [add_re, natCast_re, zero_re] at this; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc : ∀ n : ℤ, (3 / 2 : ℂ) + n ≠ 0 := fun n h0 ↦ by
    have hre0 := congrArg Complex.re h0
    simp only [add_re, div_ofNat_re, re_ofNat, intCast_re, zero_re] at hre0
    have hint : (2 * n + 3 : ℤ) = 0 := by
      have : ((2 * n + 3 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    omega
  have hd : ∀ n : ℤ, (2 - C) + n ≠ 0 := fun n h0 ↦
    hC_int (n + 2) (by push_cast; linear_combination -h0)
  have hcb : ∀ k : ℕ, (3 / 2 : ℂ) - C + k ≠ 0 := hpos_add (by simp; linarith)
  have hdb : ∀ k : ℕ, (2 - C) - C + k ≠ 0 := hpos_add (by simp; linarith)
  have hdougall := Complex.hasSum_bilateralPochhammer_dougall hre
    (hpos_add (by norm_num)) (hpos_add (by simp; linarith)) hc hd
    (hpos_add (by norm_num)) (hpos_add (by simp; linarith)) hcb hdb
  have hsymm : (∑' n : ℕ, f (Int.negSucc n)) = ∑' n : ℕ, f (n : ℤ) :=
    tsum_congr fun n ↦ bilateralPochhammer_dixon_symm C (by simpa using hC_int 1) n
  have hnat : (∑' n : ℕ, f (n : ℤ)) =
      Hypergeometric.generalized ![C, (1 / 2 : ℂ), (1 : ℂ)] ![2 - C, (3 / 2 : ℂ)] 1 := by
    rw [Hypergeometric.generalized_def]
    refine tsum_congr fun n ↦ ?_
    rw [generalizedCoeff_three_two_one]; simp only [f, Hypergeometric.bilateralPochhammer_natCast]
    ring
  have htwo : 2 * Hypergeometric.generalized ![C, (1 / 2 : ℂ), (1 : ℂ)] ![2 - C, (3 / 2 : ℂ)] 1 =
      (Complex.Gamma (3 / 2 : ℂ) * Complex.Gamma (2 - C) * Complex.Gamma (1 - 1 / 2 : ℂ) *
          Complex.Gamma (1 - C) * Complex.Gamma ((3 / 2 : ℂ) + (2 - C) - 1 / 2 - C - 1)) /
        (Complex.Gamma ((3 / 2 : ℂ) - 1 / 2) * Complex.Gamma ((2 - C) - 1 / 2) *
          Complex.Gamma ((3 / 2 : ℂ) - C) * Complex.Gamma ((2 - C) - C)) := by
    calc
      2 * Hypergeometric.generalized ![C, (1 / 2 : ℂ), (1 : ℂ)] ![2 - C, (3 / 2 : ℂ)] 1
          = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (Int.negSucc n) := by
            rw [← hnat, two_mul, hsymm]
      _ = ∑' n : ℤ, f n := (tsum_int_eq_tsum_nat_add_tsum_negSucc hdougall.summable).symm
      _ = _ := hdougall.tsum_eq
  rw [show (3 / 2 : ℂ) + (2 - C) - 1 / 2 - C - 1 = (2 - C) - C by ring,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, show (3 / 2 : ℂ) - 1 / 2 = 1 by norm_num,
    show (2 - C) - 1 / 2 = 3 / 2 - C by ring, Complex.Gamma_one_half_eq, Complex.Gamma_one] at htwo
  have htwo' : 2 * Hypergeometric.generalized ![C, (1 / 2 : ℂ), (1 : ℂ)] ![2 - C, (3 / 2 : ℂ)] 1 =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
        (Complex.Gamma (3 / 2 : ℂ) * Complex.Gamma (2 - C) * Complex.Gamma (1 - C) /
          Complex.Gamma (3 / 2 - C) ^ 2) := by
    rw [htwo]; field_simp [gamma_ne_zero_of_forall_add_nat hdb, gamma_ne_zero_of_forall_add_nat hcb]
  linear_combination htwo' / 2

/-! ### 3. Shifted Gamma Log-$t$-Value Expansion -/

private lemma shift_div_ne_neg_nat {N a : ℕ} (haN : a ≤ N) {w : ℂ} (hw : ‖w‖ < (a : ℝ)) (m : ℕ) :
    ((a : ℂ) - w) / (N : ℂ) ≠ -(m : ℂ) := fun hm ↦ by
  have hN0 : (0 : ℝ) < (N : ℝ) := ((norm_nonneg w).trans_lt hw).trans_le (by exact_mod_cast haN)
  have hre' : ((a : ℝ) - w.re) / (N : ℝ) = -(m : ℝ) := by
    have : (((a : ℂ) - w) / (N : ℂ)).re = ((a : ℝ) - w.re) / (N : ℝ) := by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]; simp
    rw [← this, hm]; simp
  have hnum : 0 < (a : ℝ) - w.re := by linarith [Complex.re_le_norm w]
  linarith [div_pos hnum hN0, Nat.cast_nonneg (α := ℝ) m]

private lemma summable_one_div_shift_sq {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) :
    Summable fun q : ℕ ↦ 1 / ((q * N + a : ℕ) : ℝ) ^ 2 := by
  have h1 : Summable fun q : ℕ ↦ 1 / ((q + 1 : ℕ) : ℝ) ^ 2 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2))
  refine h1.of_nonneg_of_le (fun _ ↦ by positivity) fun q ↦ ?_
  have hN : 1 ≤ N := ha1.trans haN
  have hle : ((q + 1 : ℕ) : ℝ) ≤ ((q * N + a : ℕ) : ℝ) := by exact_mod_cast (by nlinarith)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)

private lemma one_div_shift_pow_le {N a : ℕ} (ha1 : 1 ≤ a) (m q : ℕ) :
    1 / ((q * N + a : ℕ) : ℝ) ^ (m + 2) ≤
      (1 / ((q * N + a : ℕ) : ℝ) ^ 2) * (1 / (a : ℝ) ^ m) := by
  have hqa : (a : ℝ) ≤ ((q * N + a : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left a (q * N)
  have hpow : (a : ℝ) ^ m ≤ ((q * N + a : ℕ) : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hqa m
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqa0 : (0 : ℝ) < ((q * N + a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [pow_add, mul_comm (((q * N + a : ℕ) : ℝ) ^ m), one_div_mul_one_div]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma multipleTValue_singleton_le_mul_inv_pow {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (m : ℕ) :
    multipleTValue N a [m + 2] ≤
      (∑' q : ℕ, 1 / ((q * N + a : ℕ) : ℝ) ^ 2) * (1 / (a : ℝ) ^ m) := by
  rw [multipleTValue_singleton ha1 haN (m + 2), ← tsum_mul_right]
  have hsq := (summable_one_div_shift_sq ha1 haN).mul_right (1 / (a : ℝ) ^ m)
  exact Summable.tsum_le_tsum (one_div_shift_pow_le ha1 m)
    (hsq.of_nonneg_of_le (fun _ ↦ by positivity) (one_div_shift_pow_le ha1 m)) hsq

private lemma hasDerivAt_tsum_multipleTValue_div_mul_pow {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {z : ℂ} (hz : ‖z‖ < (a : ℝ)) :
    HasDerivAt
      (fun w : ℂ ↦
        ∑' m : ℕ, (multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) * w ^ (m + 2))
      (∑' m : ℕ, (multipleTValue N a [m + 2] : ℂ) * z ^ (m + 1)) z := by
  obtain ⟨r, hzr, hra⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  set C : ℝ := ∑' q : ℕ, 1 / ((q * N + a : ℕ) : ℝ) ^ 2
  have hC0 : 0 ≤ C := tsum_nonneg fun _ ↦ by positivity
  have hu : Summable (fun m : ℕ ↦ (C * r) * (r / (a : ℝ)) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one ha0).mpr hra)).mul_left (C * r)
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (m : ℕ) (w : ℂ) ↦
      (multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) * w ^ (m + 2))
    (g' := fun (m : ℕ) (w : ℂ) ↦ (multipleTValue N a [m + 2] : ℂ) * w ^ (m + 1))
    hu Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (y₀ := 0)
    (fun m w _ ↦ ?_) (fun m w hw ↦ ?_) (Metric.mem_ball_self hr0) (by simp)
    (by rwa [Metric.mem_ball, dist_zero_right])
  · refine ((hasDerivAt_pow (m + 2) w).const_mul _).congr_deriv ?_
    have hm_ne : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show m + 2 - 1 = m + 1 by omega]; field_simp [hm_ne]
  · rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (multipleTValue_nonneg _ _ _)]
    calc
      multipleTValue N a [m + 2] * ‖w‖ ^ (m + 1)
          ≤ (C * (1 / (a : ℝ) ^ m)) * r ^ (m + 1) :=
            mul_le_mul (multipleTValue_singleton_le_mul_inv_pow ha1 haN m)
              (pow_le_pow_left₀ (norm_nonneg w) hw.le _) (by positivity) (by positivity)
      _ = (C * r) * (r / (a : ℝ)) ^ m := by rw [div_pow, pow_succ']; ring

private lemma tsum_multipleTValue_mul_pow_eq_digamma_sub {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {z : ℂ} (hz : ‖z‖ < (a : ℝ)) :
    (∑' m : ℕ, (multipleTValue N a [m + 2] : ℂ) * z ^ (m + 1)) =
      -(Complex.digamma (((a : ℂ) - z) / (N : ℂ)) - Complex.digamma ((a : ℂ) / (N : ℂ))) /
        (N : ℂ) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℕ × ℕ → ℂ := fun p ↦ z ^ (p.1 + 1) / (((p.2 * N + a : ℕ) : ℂ) ^ (p.1 + 2))
  have hF_norm : ∀ p : ℕ × ℕ,
      ‖F p‖ = ‖z‖ ^ (p.1 + 1) / (((p.2 * N + a : ℕ) : ℝ) ^ (p.1 + 2)) := fun ⟨m, q⟩ ↦ by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  have hsum_norm : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun m ↦ ?_, ?_⟩
    · simp_rw [hF_norm]
      have hs := ((summable_one_div_shift_sq ha1 haN).mul_right (1 / (a : ℝ) ^ m)).of_nonneg_of_le
        (fun _ ↦ by positivity) (one_div_shift_pow_le ha1 m)
      exact (hs.mul_left (‖z‖ ^ (m + 1))).congr fun q ↦ by ring
    · set C : ℝ := ∑' q : ℕ, 1 / ((q * N + a : ℕ) : ℝ) ^ 2
      refine ((summable_geometric_of_lt_one (by positivity)
        ((div_lt_one ha0).mpr hz)).mul_left (C * ‖z‖)).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
      simp_rw [hF_norm, div_eq_mul_inv, tsum_mul_left]
      rw [show (∑' q : ℕ, (((q * N + a : ℕ) : ℝ) ^ (m + 2))⁻¹) = multipleTValue N a [m + 2] by
        rw [multipleTValue_singleton ha1 haN (m + 2)]; exact tsum_congr fun _ ↦ by rw [one_div]]
      calc
        ‖z‖ ^ (m + 1) * multipleTValue N a [m + 2]
            ≤ ‖z‖ ^ (m + 1) * (C * (1 / (a : ℝ) ^ m)) :=
              mul_le_mul_of_nonneg_left (multipleTValue_singleton_le_mul_inv_pow ha1 haN m)
                (by positivity)
        _ = (C * ‖z‖) * (‖z‖ / (a : ℝ)) ^ m := by rw [div_pow, pow_succ']; ring
  have hrow : ∀ m : ℕ, (∑' q : ℕ, F (m, q)) = (multipleTValue N a [m + 2] : ℂ) * z ^ (m + 1) :=
    fun m ↦ by
      rw [multipleTValue_singleton ha1 haN (m + 2), Complex.ofReal_tsum, ← tsum_mul_right]
      exact tsum_congr fun q ↦ by simp only [F]; push_cast; ring
  have hcol : ∀ q : ℕ,
      (∑' m : ℕ, F (m, q)) =
        (1 / (((a : ℂ) - z) / (N : ℂ) + (q : ℂ)) - 1 / ((a : ℂ) / (N : ℂ) + (q : ℂ))) /
          (N : ℂ) := fun q ↦ by
    set d : ℂ := ((q * N + a : ℕ) : ℂ)
    have hd_pos : (0 : ℝ) < ((q * N + a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_ne : d ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hratio : ‖z / d‖ < 1 := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_lt_one hd_pos).mpr (hz.trans_le (by exact_mod_cast Nat.le_add_left a (q * N)))
    have hdz_ne : d - z ≠ 0 := fun h0 ↦ by
      rw [show z = d by linear_combination -h0, div_self hd_ne, norm_one] at hratio
      exact lt_irrefl 1 hratio
    have hmul := (hasSum_geometric_of_norm_lt_one hratio).mul_left (z / d ^ 2)
    rw [show (fun m : ℕ ↦ z / d ^ 2 * (z / d) ^ m) = fun m ↦ F (m, q) by
      funext m; simp only [F, d, div_pow]
      rw [div_mul_div_comm, ← pow_succ', ← pow_add, show 2 + m = m + 2 by omega]] at hmul
    rw [hmul.tsum_eq, show (1 : ℂ) - z / d = (d - z) / d by field_simp [hd_ne], inv_div,
      show ((a : ℂ) - z) / (N : ℂ) + (q : ℂ) = (d - z) / (N : ℂ) by
        simp only [d]; push_cast; field_simp [hN_ne]; ring,
      show (a : ℂ) / (N : ℂ) + (q : ℂ) = d / (N : ℂ) by
        simp only [d]; push_cast; field_simp [hN_ne]; ring]
    field_simp [hN_ne, hd_ne, hdz_ne]; ring
  have hsub_tsum :
      (∑' q : ℕ, (1 / (((a : ℂ) - z) / (N : ℂ) + (q : ℂ)) - 1 / ((a : ℂ) / (N : ℂ) + (q : ℂ)))) =
        -(Complex.digamma (((a : ℂ) - z) / (N : ℂ)) - Complex.digamma ((a : ℂ) / (N : ℂ))) := by
    rw [Complex.digamma_eq_gaussSeries (shift_div_ne_neg_nat haN hz),
      Complex.digamma_eq_gaussSeries (by simpa using shift_div_ne_neg_nat haN (w := 0) (by simpa))]
    have hsub := (Complex.summable_gaussSeries ((a : ℂ) / (N : ℂ))).tsum_sub
      (Complex.summable_gaussSeries (((a : ℂ) - z) / (N : ℂ)))
    have hcongr :
        (∑' q : ℕ, (1 / (((a : ℂ) - z) / (N : ℂ) + (q : ℂ)) -
            1 / ((a : ℂ) / (N : ℂ) + (q : ℂ)))) =
          ∑' q : ℕ, ((1 / ((q : ℂ) + 1) - 1 / ((a : ℂ) / (N : ℂ) + (q : ℂ))) -
            (1 / ((q : ℂ) + 1) - 1 / (((a : ℂ) - z) / (N : ℂ) + (q : ℂ)))) :=
      tsum_congr fun q ↦ by ring
    rw [hcongr, hsub]; ring
  simp_rw [← hrow, (Summable.tsum_comm (f := fun m q ↦ F (m, q)) hsum_norm.of_norm).symm, hcol,
    tsum_div_const, hsub_tsum]

/-- **Shifted Gamma log-$t$-value expansion** (`[Li-Wang, Lemma 2.8]`, `main.tex` lines 344–350):
for integers $1 \le a \le N$ and $z \in \mathbb{C}$ with $\|z\| < a$,
$$\frac{\Gamma\left(\frac{a - z}{N}\right)}{\Gamma\left(\frac{a}{N}\right)}
  = \exp\left(-\frac{\psi(a / N)}{N} z +
      \sum_{m=0}^\infty \frac{t_{N,a}(m + 2)}{m + 2} z^{m + 2}\right).$$ -/
theorem Gamma_sub_div_Gamma_eq_exp_tsum_multipleTValue {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {z : ℂ} (hz : ‖z‖ < (a : ℝ)) :
    Complex.Gamma (((a : ℂ) - z) / (N : ℂ)) / Complex.Gamma ((a : ℂ) / (N : ℂ)) =
      Complex.exp (-Complex.digamma ((a : ℂ) / (N : ℂ)) / (N : ℂ) * z +
        ∑' m : ℕ, (multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) * z ^ (m + 2)) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let U : Set ℂ := Metric.ball 0 (a : ℝ)
  let G : ℂ → ℂ := fun w ↦
    -Complex.digamma ((a : ℂ) / (N : ℂ)) / (N : ℂ) * w +
      ∑' m : ℕ, (multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) * w ^ (m + 2)
  let H : ℂ → ℂ := fun w ↦
    Complex.Gamma (((a : ℂ) - w) / (N : ℂ)) / Complex.Gamma ((a : ℂ) / (N : ℂ)) *
      Complex.exp (-G w)
  have hmemU : ∀ {w : ℂ}, w ∈ U → ‖w‖ < (a : ℝ) := fun hw ↦ by simpa [U] using hw
  have h0U : (0 : ℂ) ∈ U := by simpa [U] using ha0
  have hGa_ne : Complex.Gamma ((a : ℂ) / (N : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero (by simpa using shift_div_ne_neg_nat haN (hmemU h0U))
  have hH_hasDeriv : ∀ w ∈ U, HasDerivAt H 0 w := fun w hw ↦ by
    have hnp := shift_div_ne_neg_nat haN (hmemU hw)
    have hG_deriv : HasDerivAt G (-Complex.digamma (((a : ℂ) - w) / (N : ℂ)) / (N : ℂ)) w := by
      refine (((hasDerivAt_id w).const_mul _).add
        (hasDerivAt_tsum_multipleTValue_div_mul_pow ha1 haN (hmemU hw))).congr_deriv ?_
      rw [mul_one, tsum_multipleTValue_mul_pow_eq_digamma_sub ha1 haN (hmemU hw)]; ring
    have hlin : HasDerivAt (fun u : ℂ ↦ ((a : ℂ) - u) / (N : ℂ)) (-(1 : ℂ) / (N : ℂ)) w := by
      simpa using (((hasDerivAt_const w (a : ℂ)).sub (hasDerivAt_id w)).div_const (N : ℂ))
    have hGam : HasDerivAt
        (fun u : ℂ ↦ Complex.Gamma (((a : ℂ) - u) / (N : ℂ)) / Complex.Gamma ((a : ℂ) / (N : ℂ)))
        ((deriv Complex.Gamma (((a : ℂ) - w) / (N : ℂ)) * (-(1 : ℂ) / (N : ℂ))) /
          Complex.Gamma ((a : ℂ) / (N : ℂ))) w :=
      (HasDerivAt.comp w (Complex.differentiableAt_Gamma _ hnp).hasDerivAt hlin).div_const _
    have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (-G u))
        (Complex.exp (-G w) * (Complex.digamma (((a : ℂ) - w) / (N : ℂ)) / (N : ℂ))) w :=
      (by simpa [neg_div] using hG_deriv.fun_neg :
        HasDerivAt (fun u : ℂ ↦ -G u) (Complex.digamma (((a : ℂ) - w) / (N : ℂ)) / (N : ℂ)) w).cexp
    refine (hGam.mul hexp).congr_deriv ?_
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp [hN_ne, hGa_ne, Complex.Gamma_ne_zero hnp]; ring
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) (a : ℝ)).isPreconnected
    (fun w hw ↦ (hH_hasDeriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hH_hasDeriv w hw).deriv) (by simpa [U] using hz) h0U
  rw [show H 0 = 1 by
    simp only [H, G, sub_zero, mul_zero, zero_pow (Nat.succ_ne_zero _), zero_add, tsum_zero,
      neg_zero, Complex.exp_zero, mul_one, div_self hGa_ne]] at hconst
  exact mul_right_cancel₀ (Complex.exp_ne_zero (-G z))
    (hconst.trans (by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]))

private lemma summable_multipleTValue_div_mul_pow {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {z : ℂ} (hz : ‖z‖ < (a : ℝ)) :
    Summable fun m : ℕ ↦
      (multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) * z ^ (m + 2) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  set C : ℝ := ∑' q : ℕ, 1 / ((q * N + a : ℕ) : ℝ) ^ 2
  have hC0 : 0 ≤ C := tsum_nonneg fun _ ↦ by positivity
  refine Summable.of_norm (((summable_geometric_of_lt_one (by positivity)
    ((div_lt_one ha0).mpr hz)).mul_left (C * ‖z‖ ^ 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun m ↦ ?_)
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (multipleTValue_nonneg _ _ _),
    Complex.norm_natCast, norm_pow]
  have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
  calc
    multipleTValue N a [m + 2] / ((m + 2 : ℕ) : ℝ) * ‖z‖ ^ (m + 2)
        ≤ multipleTValue N a [m + 2] * ‖z‖ ^ (m + 2) :=
          mul_le_mul_of_nonneg_right (div_le_self (multipleTValue_nonneg _ _ _) hm1) (by positivity)
    _ ≤ (C * (1 / (a : ℝ) ^ m)) * ‖z‖ ^ (m + 2) :=
          mul_le_mul_of_nonneg_right (multipleTValue_singleton_le_mul_inv_pow ha1 haN m)
            (by positivity)
    _ = (C * ‖z‖ ^ 2) * (‖z‖ / (a : ℝ)) ^ m := by rw [div_pow, pow_add]; ring

/-- **Four-Gamma ratio expansion for maximal-height sums** (`main.tex`, Corollary 3.2):
for $1 \le a \le N$ and $\alpha_1, \alpha_2, \gamma_1, \gamma_2 \in \mathbb{C}$ inside the disk
$\|z\| < a$ satisfying $\alpha_1 + \alpha_2 = \gamma_1 + \gamma_2$,
$$\frac{\Gamma(\frac{a - \alpha_1}{N})\Gamma(\frac{a - \alpha_2}{N})}
       {\Gamma(\frac{a - \gamma_1}{N})\Gamma(\frac{a - \gamma_2}{N})}
  = \exp\left(\sum_{m=0}^\infty \frac{t_{N,a}(m + 2)}{m + 2}
      (\alpha_1^{m+2} + \alpha_2^{m+2} - \gamma_1^{m+2} - \gamma_2^{m+2})\right).$$ -/
theorem gamma_ratio_eq_exp_tsum_multipleTValue {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {α₁ α₂ γ₁ γ₂ : ℂ} (hα₁ : ‖α₁‖ < (a : ℝ)) (hα₂ : ‖α₂‖ < (a : ℝ))
    (hγ₁ : ‖γ₁‖ < (a : ℝ)) (hγ₂ : ‖γ₂‖ < (a : ℝ))
    (hsum : α₁ + α₂ = γ₁ + γ₂) :
    (Complex.Gamma (((a : ℂ) - α₁) / (N : ℂ)) * Complex.Gamma (((a : ℂ) - α₂) / (N : ℂ))) /
      (Complex.Gamma (((a : ℂ) - γ₁) / (N : ℂ)) * Complex.Gamma (((a : ℂ) - γ₂) / (N : ℂ))) =
      Complex.exp (∑' m : ℕ,
        (multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) *
          (α₁ ^ (m + 2) + α₂ ^ (m + 2) - γ₁ ^ (m + 2) - γ₂ ^ (m + 2))) := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hGa_ne : Complex.Gamma ((a : ℂ) / (N : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero (by simpa using shift_div_ne_neg_nat haN (w := 0) (by simpa))
  rw [show (Complex.Gamma (((a : ℂ) - α₁) / (N : ℂ)) * Complex.Gamma (((a : ℂ) - α₂) / (N : ℂ))) /
        (Complex.Gamma (((a : ℂ) - γ₁) / (N : ℂ)) * Complex.Gamma (((a : ℂ) - γ₂) / (N : ℂ))) =
      ((Complex.Gamma (((a : ℂ) - α₁) / (N : ℂ)) / Complex.Gamma ((a : ℂ) / (N : ℂ))) *
        (Complex.Gamma (((a : ℂ) - α₂) / (N : ℂ)) / Complex.Gamma ((a : ℂ) / (N : ℂ)))) /
      ((Complex.Gamma (((a : ℂ) - γ₁) / (N : ℂ)) / Complex.Gamma ((a : ℂ) / (N : ℂ))) *
        (Complex.Gamma (((a : ℂ) - γ₂) / (N : ℂ)) / Complex.Gamma ((a : ℂ) / (N : ℂ)))) by
      field_simp [hGa_ne],
    Gamma_sub_div_Gamma_eq_exp_tsum_multipleTValue ha1 haN hα₁,
    Gamma_sub_div_Gamma_eq_exp_tsum_multipleTValue ha1 haN hα₂,
    Gamma_sub_div_Gamma_eq_exp_tsum_multipleTValue ha1 haN hγ₁,
    Gamma_sub_div_Gamma_eq_exp_tsum_multipleTValue ha1 haN hγ₂,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  have sα₁ := summable_multipleTValue_div_mul_pow ha1 haN hα₁
  have sα₂ := summable_multipleTValue_div_mul_pow ha1 haN hα₂
  have sγ₁ := summable_multipleTValue_div_mul_pow ha1 haN hγ₁
  have sγ₂ := summable_multipleTValue_div_mul_pow ha1 haN hγ₂
  have hcomb := (sα₁.add sα₂).tsum_sub (sγ₁.add sγ₂)
  rw [sα₁.tsum_add sα₂, sγ₁.tsum_add sγ₂] at hcomb
  rw [← tsum_congr (fun m ↦ by ring : ∀ m : ℕ,
    ((multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) * α₁ ^ (m + 2) +
        (multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) * α₂ ^ (m + 2)) -
      ((multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) * γ₁ ^ (m + 2) +
        (multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) * γ₂ ^ (m + 2)) =
    (multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) *
      (α₁ ^ (m + 2) + α₂ ^ (m + 2) - γ₁ ^ (m + 2) - γ₂ ^ (m + 2))), hcomb]
  linear_combination (-Complex.digamma ((a : ℂ) / (N : ℂ)) / (N : ℂ)) * hsum

/-! ### 4. Legendre Duplication and Classical-$t$ Gamma Ratio -/

private lemma gamma_one_sub_half_ne_zero {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.Gamma (1 - z / 2) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m hm ↦ ?_
  have hre := congrArg Complex.re hm
  simp only [sub_re, one_re, div_ofNat_re, neg_re, natCast_re] at hre
  linarith [Complex.re_le_norm z, Nat.cast_nonneg (α := ℝ) m]

/-- **Legendre duplication specialization** (`main.tex`, line 389): for `‖z‖ < 1`,
$$\Gamma\left(\frac{1}{2} - \frac{z}{2}\right)
  = \frac{\sqrt{\pi}\, 2^z\, \Gamma(1 - z)}{\Gamma(1 - z / 2)}.$$ -/
theorem Gamma_half_sub_half_eq {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.Gamma (1 / 2 - z / 2) =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ z * Complex.Gamma (1 - z) /
        Complex.Gamma (1 - z / 2) := by
  have hdup := Complex.Gamma_mul_Gamma_add_half ((1 - z) / 2)
  rw [show (1 - z) / 2 + 1 / 2 = 1 - z / 2 by ring,
    show 2 * ((1 - z) / 2) = 1 - z by ring, show 1 - (1 - z) = z by ring,
    show (1 - z) / 2 = 1 / 2 - z / 2 by ring,
    show ((√Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num] at hdup
  rw [eq_div_iff (gamma_one_sub_half_ne_zero hz), hdup]; ring

private lemma summable_riemannZeta_div_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦ riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * z ^ (m + 2) := by
  refine (summable_multipleTValue_div_mul_pow (N := 1) (a := 1) le_rfl le_rfl
    (by simpa using hz)).congr fun m ↦ ?_
  rw [multipleTValue_one_one, MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by omega)]
  push_cast; ring

/-- **Combined duplication and Gamma expansion for Corollary 3.3** (`main.tex`, lines 385–395):
for `‖z‖ < 1`,
$$\frac{\pi}{8} \left(\frac{\Gamma(\frac{1}{2} - \frac{z}{2})}{\Gamma(1 - \frac{z}{2})}\right)^2
  = 2^{2z}\, t(2)\,
    \exp\left(\sum_{m=0}^\infty \frac{4(2^{m+1} - 1)\, t(m + 2)}{(m + 2)(2^{m+2} - 1)}
      z^{m+2}\right).$$ -/
theorem pi_div_eight_mul_gamma_ratio_sq_eq {z : ℂ} (hz : ‖z‖ < 1) :
    (Real.pi : ℂ) / 8 *
        (Complex.Gamma (1 / 2 - z / 2) / Complex.Gamma (1 - z / 2)) ^ 2 =
      (2 : ℂ) ^ (2 * z) * (classicalMultipleT [2] : ℂ) *
        Complex.exp (∑' m : ℕ,
          (4 * ((2 : ℂ) ^ (m + 1) - 1) * (classicalMultipleT [m + 2] : ℂ)) /
            (((m + 2 : ℕ) : ℂ) * ((2 : ℂ) ^ (m + 2) - 1)) * z ^ (m + 2)) := by
  rw [Gamma_half_sub_half_eq hz]
  have hz2 : ‖z / 2‖ < 1 := by rw [norm_div, Complex.norm_ofNat]; linarith [norm_nonneg z]
  have hpi_sq : ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (Real.pi : ℂ) := by
    rw [show (Real.pi : ℂ) ^ (1 / 2 : ℂ) = ((√Real.pi : ℝ) : ℂ) by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num,
      ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have h2_sq : ((2 : ℂ) ^ z) ^ 2 = (2 : ℂ) ^ (2 * z) := by
    rw [sq, ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), two_mul]
  have hexp_ratio :
      (Complex.Gamma (1 - z) / Complex.Gamma (1 - z / 2) ^ 2) ^ 2 =
        Complex.exp (∑' m : ℕ,
          (4 * ((2 : ℂ) ^ (m + 1) - 1) * (classicalMultipleT [m + 2] : ℂ)) /
            (((m + 2 : ℕ) : ℂ) * ((2 : ℂ) ^ (m + 2) - 1)) * z ^ (m + 2)) := by
    rw [Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta hz,
      Complex.Gamma_one_sub_eq_exp_tsum_riemannZeta hz2, div_pow, ← pow_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub]
    congr 1
    rw [show ((2 : ℕ) : ℂ) * ((Real.eulerMascheroniConstant : ℂ) * z +
            ∑' m : ℕ, riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * z ^ (m + 2)) -
          ((2 * 2 : ℕ) : ℂ) * ((Real.eulerMascheroniConstant : ℂ) * (z / 2) +
            ∑' m : ℕ, riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * (z / 2) ^ (m + 2)) =
          (2 : ℂ) * (∑' m : ℕ, riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * z ^ (m + 2)) -
            (4 : ℂ) *
              (∑' m : ℕ, riemannZeta ((m : ℂ) + 2) / ((m : ℂ) + 2) * (z / 2) ^ (m + 2)) by
        push_cast; ring,
      ← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_riemannZeta_div_mul_pow hz).mul_left 2).tsum_sub
        ((summable_riemannZeta_div_mul_pow hz2).mul_left 4)]
    refine tsum_congr fun m ↦ ?_
    have h2pow_ne : (2 : ℂ) ^ (m + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2sub_ne : (2 : ℂ) ^ (m + 2) - 1 ≠ 0 := fun h0 ↦ by
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (m + 2) :=
        lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ m + 2))
      have hre := congrArg Complex.re h0
      rw [sub_re, one_re, zero_re, show ((2 : ℂ) ^ (m + 2)).re = (2 : ℝ) ^ (m + 2) by
        norm_cast] at hre
      linarith
    have hzeta_eq : riemannZeta ((m + 2 : ℕ) : ℂ) =
        (2 : ℂ) ^ (m + 2) / ((2 : ℂ) ^ (m + 2) - 1) * (classicalMultipleT [m + 2] : ℂ) := by
      rw [ofReal_classicalMultipleT_singleton (by omega), zpow_neg, zpow_natCast]
      field_simp [h2pow_ne, h2sub_ne]
    rw [show (m : ℂ) + 2 = ((m + 2 : ℕ) : ℂ) by push_cast; ring, hzeta_eq, div_pow,
      show (2 : ℂ) ^ (m + 2) = 2 * (2 : ℂ) ^ (m + 1) by rw [pow_succ']]
    field_simp [Nat.cast_ne_zero.mpr (by omega : m + 2 ≠ 0), h2pow_ne, h2sub_ne]; ring
  rw [show (classicalMultipleT [2] : ℂ) = (Real.pi : ℂ) ^ 2 / 8 by
      rw [classicalMultipleT_two]; push_cast; ring,
    ← hexp_ratio]
  calc
    (Real.pi : ℂ) / 8 *
        ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ z * Complex.Gamma (1 - z) /
          Complex.Gamma (1 - z / 2) / Complex.Gamma (1 - z / 2)) ^ 2
        = (Real.pi : ℂ) / 8 * (((Real.pi : ℂ) ^ (1 / 2 : ℂ)) ^ 2 * ((2 : ℂ) ^ z) ^ 2 *
            (Complex.Gamma (1 - z) / Complex.Gamma (1 - z / 2) ^ 2) ^ 2) := by
          field_simp [gamma_one_sub_half_ne_zero hz]
    _ = (2 : ℂ) ^ (2 * z) * ((Real.pi : ℂ) ^ 2 / 8) *
          (Complex.Gamma (1 - z) / Complex.Gamma (1 - z / 2) ^ 2) ^ 2 := by
          rw [hpi_sq, h2_sq]; ring

end Papers.arxiv_2504_14599
