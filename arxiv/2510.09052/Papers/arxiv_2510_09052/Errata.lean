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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2510_09052.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Counterexamples for Source Domain Omissions in `arXiv:2510.09052v1`

This module formalizes compiling counterexamples on genuine carriers for the two convergence-domain
omissions in Section 4 of Ce Xu, *"On the Proof of the Genčev-Rucki Conjecture for Multiple
Apéry-Like Series"* (`arXiv:2510.09052v1`):

1. **Proposition 4.1**: the preprint requires
   $a, b \in \mathbb{R} \setminus (\mathbb{Z} \setminus \{0, 1\})$ and
   $a + b \notin \{3, 4, 5, \ldots\}$ instead of $a + b < 3$. At $x = 1/2$, $a = 5/2$, $b = 7/4$
   ($a + b = 17/4 \notin \{3, 4, 5, \ldots\}$), the hypergeometric series
   ${}_3F_2(1, 5/2, 7/4; 3/2, 5/2; 1)$ diverges (`erratum_proposition_4_1_not_summable`).
2. **Theorem 4.2**: the preprint states the
   parametric identity for all integers $k, r \ge 0$ and $a \notin \mathbb{Z}$, omitting $a < 1$.
   At $k = 0$, $r = 0$, $a = 7/2 \notin \mathbb{Z}$, the left-hand series diverges
   (`erratum_theorem_4_2_not_summable`).

## Main declarations

- `Papers.arxiv_2510_09052.erratum_proposition_4_1_not_summable`
- `Papers.arxiv_2510_09052.erratum_theorem_4_2_not_summable`

## Source correspondence

Corresponds to `ConjectureGPAperySeries20251010.tex`
(`arXiv:2510.09052v1`), Section 4:
- Proposition 4.1:
  `erratum_proposition_4_1_not_summable`
- Theorem 4.2:
  `erratum_theorem_4_2_not_summable`

## Formalization Notes

* Proposition 4.1: requires $a + b < 3$ for convergence of
  ${}_3F_2(1, a, b; 2 - x, 2 + x; 1)$ (see `proposition_4_1_paired` and
  `proposition_4_1_bilateral` in `HypergeometricReduction.lean`).
* Theorem 4.2: requires $a < 1$ (with
  $a \notin \mathbb{Z}$) for convergence of both series (see `theorem_4_2` in
  `ParametricPolylog.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2510_09052

open Complex Filter Polynomial
open scoped Nat

private lemma ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma one_le_ascPochhammer_seven_fourths_div_three_halves (n : ℕ) :
    (1 : ℝ) ≤
      (ascPochhammer ℝ n).eval (7 / 4 : ℝ) / (ascPochhammer ℝ n).eval (3 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hden_pos : 0 < (ascPochhammer ℝ n).eval (3 / 2 : ℝ) :=
      ascPochhammer_eval_pos_of_pos (by norm_num) n
    have hfac_pos : (0 : ℝ) < 3 / 2 + (n : ℝ) := by positivity
    have hstep : (1 : ℝ) ≤ (7 / 4 + (n : ℝ)) / (3 / 2 + (n : ℝ)) := by
      rw [one_le_div hfac_pos]
      linarith
    have hmul : (1 : ℝ) * 1 ≤
        ((ascPochhammer ℝ n).eval (7 / 4 : ℝ) / (ascPochhammer ℝ n).eval (3 / 2 : ℝ)) *
          ((7 / 4 + (n : ℝ)) / (3 / 2 + (n : ℝ))) :=
      mul_le_mul ih hstep zero_le_one (by positivity)
    calc
      (1 : ℝ) ≤ ((ascPochhammer ℝ n).eval (7 / 4 : ℝ) / (ascPochhammer ℝ n).eval (3 / 2 : ℝ)) *
          ((7 / 4 + (n : ℝ)) / (3 / 2 + (n : ℝ))) := by linarith
      _ = ((ascPochhammer ℝ n).eval (7 / 4 : ℝ) * (7 / 4 + (n : ℝ))) /
            ((ascPochhammer ℝ n).eval (3 / 2 : ℝ) * (3 / 2 + (n : ℝ))) := by
          rw [div_mul_div_comm]

/-- **Erratum counterexample for Proposition 4.1**:
at $x = 1/2 \in \mathbb{C} \setminus (\mathbb{Z} \setminus \{0\})$,
$a = 5/2 \in \mathbb{R} \setminus (\mathbb{Z} \setminus \{0, 1\})$, and
$b = 7/4 \in \mathbb{R} \setminus (\mathbb{Z} \setminus \{0, 1\})$, we have
$a + b = 17/4 \notin \{3, 4, 5, \ldots\}$, yet the series
${}_3F_2(1, 5/2, 7/4; 3/2, 5/2; 1)$ diverges because its $n$-th term is at least $1$. -/
theorem erratum_proposition_4_1_not_summable :
    (∀ k : ℤ, k ≠ 0 → (1 / 2 : ℂ) ≠ k) ∧
      (∀ k : ℤ, k ≠ 0 → k ≠ 1 → (5 / 2 : ℝ) ≠ k) ∧
      (∀ k : ℤ, k ≠ 0 → k ≠ 1 → (7 / 4 : ℝ) ≠ k) ∧
      (∀ m : ℕ, 3 ≤ m → (5 / 2 : ℝ) + (7 / 4 : ℝ) ≠ m) ∧
      ¬ Summable (Hypergeometric.generalizedCoeff
        ![1, ((5 / 2 : ℝ) : ℂ), ((7 / 4 : ℝ) : ℂ)]
        ![2 - (1 / 2 : ℂ), 2 + (1 / 2 : ℂ)] 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ h
    have hre := congrArg Complex.re h
    norm_num at hre
    have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  · intro k _ _ h
    have h2 : (5 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (5 : ℝ) = 2 * (k : ℝ))
    omega
  · intro k _ _ h
    have h4 : (7 : ℤ) = 4 * k := by exact_mod_cast (by linarith : (7 : ℝ) = 4 * (k : ℝ))
    omega
  · intro m _ h
    have h4 : (17 : ℤ) = 4 * (m : ℤ) := by
      exact_mod_cast (by linarith : (17 : ℝ) = 4 * ((m : ℕ) : ℝ))
    omega
  · intro hsum
    have htend : Tendsto (Hypergeometric.generalizedCoeff
        ![1, ((5 / 2 : ℝ) : ℂ), ((7 / 4 : ℝ) : ℂ)]
        ![2 - (1 / 2 : ℂ), 2 + (1 / 2 : ℂ)] 1) atTop (nhds 0) :=
      Nat.cofinite_eq_atTop ▸ hsum.tendsto_cofinite_zero
    have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖Hypergeometric.generalizedCoeff
        ![1, ((5 / 2 : ℝ) : ℂ), ((7 / 4 : ℝ) : ℂ)]
        ![2 - (1 / 2 : ℂ), 2 + (1 / 2 : ℂ)] 1 n‖) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp htend
    have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖Hypergeometric.generalizedCoeff
        ![1, ((5 / 2 : ℝ) : ℂ), ((7 / 4 : ℝ) : ℂ)]
        ![2 - (1 / 2 : ℂ), 2 + (1 / 2 : ℂ)] 1 n‖ := by
      intro n
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ascPochhammer_eval_one, one_pow, mul_one]
      have h2m : (2 : ℂ) - (1 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
      have h2p : (2 : ℂ) + (1 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h2m, h2p]
      have hcast : ∀ (m : ℕ) (r : ℝ),
          (ascPochhammer ℂ m).eval (r : ℂ) = ((Polynomial.eval r (ascPochhammer ℝ m) : ℝ) : ℂ) := by
        intro m r
        induction m with
        | zero => simp
        | succ k ih => simp [ascPochhammer_succ_eval, ih]
      rw [hcast n (5 / 2 : ℝ), hcast n (7 / 4 : ℝ), hcast n (3 / 2 : ℝ)]
      have hn_ne : (n ! : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have h52_ne : (((Polynomial.eval (5 / 2 : ℝ) (ascPochhammer ℝ n) : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (ascPochhammer_eval_pos_of_pos (by norm_num) n).ne'
      have hdiv : (n ! : ℂ) *
          ((Polynomial.eval (5 / 2 : ℝ) (ascPochhammer ℝ n) : ℝ) : ℂ) *
          ((Polynomial.eval (7 / 4 : ℝ) (ascPochhammer ℝ n) : ℝ) : ℂ) /
          ((n ! : ℂ) *
            (((Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ n) : ℝ) : ℂ) *
              ((Polynomial.eval (5 / 2 : ℝ) (ascPochhammer ℝ n) : ℝ) : ℂ))) =
          ((((Polynomial.eval (7 / 4 : ℝ) (ascPochhammer ℝ n) : ℝ) /
            (Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ n) : ℝ)) : ℝ) : ℂ) := by
        rw [mul_assoc (n ! : ℂ), mul_div_mul_left _ _ hn_ne,
          mul_comm (((Polynomial.eval (3 / 2 : ℝ) (ascPochhammer ℝ n) : ℝ) : ℂ)),
          mul_div_mul_left _ _ h52_ne, Complex.ofReal_div]
      rw [hdiv, Complex.norm_real, Real.norm_of_nonneg (by
        have := one_le_ascPochhammer_seven_fourths_div_three_halves n; linarith)]
      exact one_le_ascPochhammer_seven_fourths_div_three_halves n
    have hlim_ge : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_tend hge
    norm_num at hlim_ge

private lemma one_le_ascPochhammer_seven_halves_div_factorial_mul (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (ascPochhammer ℝ n).eval (7 / 2 : ℝ) / ((n ! : ℝ) * (n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [ascPochhammer_one]
    norm_num
  | succ m hm ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
    have hstep : (1 : ℝ) ≤ ((7 / 2 + (m : ℝ)) * (m : ℝ)) / (((m + 1 : ℕ) : ℝ) ^ 2) := by
      rw [one_le_div (sq_pos_of_pos hm1_pos)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast
      nlinarith
    have hmul : (1 : ℝ) * 1 ≤
        ((ascPochhammer ℝ m).eval (7 / 2 : ℝ) / ((m ! : ℝ) * (m : ℝ))) *
          (((7 / 2 + (m : ℝ)) * (m : ℝ)) / (((m + 1 : ℕ) : ℝ) ^ 2)) :=
      mul_le_mul ih hstep zero_le_one (by positivity)
    calc
      (1 : ℝ) ≤ ((ascPochhammer ℝ m).eval (7 / 2 : ℝ) / ((m ! : ℝ) * (m : ℝ))) *
          (((7 / 2 + (m : ℝ)) * (m : ℝ)) / (((m + 1 : ℕ) : ℝ) ^ 2)) := by linarith
      _ = ((ascPochhammer ℝ m).eval (7 / 2 : ℝ) * (7 / 2 + (m : ℝ))) /
            ((((m + 1) * m ! : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hm_pos.ne', hm1_pos.ne', hfac_pos.ne']

/-- **Erratum counterexample for Theorem 4.2**:
at $k = 0$, $r = 0$, and $a = 7/2 \notin \mathbb{Z}$, the left-hand series
$\sum_{n=1}^\infty \frac{(7/2)_n}{n!\,n}\,\zeta_n^\star(\{2\}_0)\,\zeta_n(\{1\}_0; 7/2)$
diverges because its $n$-th term for $n \ge 1$ is at least $1$. -/
theorem erratum_theorem_4_2_not_summable :
    (∀ m : ℤ, (7 / 2 : ℝ) ≠ m) ∧
      ¬ Summable (fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else
          ((ascPochhammer ℝ n).eval (7 / 2 : ℝ) / ((n ! : ℝ) * (n : ℝ))) *
            MultipleZeta.unsignedHarmonicStar n (List.replicate 0 2) *
            hurwitzHarmonic n (List.replicate 0 1) (7 / 2 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro m h
    have h2 : (7 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (7 : ℝ) = 2 * (m : ℝ))
    omega
  · intro hsum
    have htend : Tendsto (fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else
          ((ascPochhammer ℝ n).eval (7 / 2 : ℝ) / ((n ! : ℝ) * (n : ℝ))) *
            MultipleZeta.unsignedHarmonicStar n (List.replicate 0 2) *
            hurwitzHarmonic n (List.replicate 0 1) (7 / 2 : ℝ)) atTop (nhds 0) :=
      Nat.cofinite_eq_atTop ▸ hsum.tendsto_cofinite_zero
    have hev : ∀ᶠ n : ℕ in atTop,
        (1 : ℝ) ≤ if n = 0 then (0 : ℝ) else
          ((ascPochhammer ℝ n).eval (7 / 2 : ℝ) / ((n ! : ℝ) * (n : ℝ))) *
            MultipleZeta.unsignedHarmonicStar n (List.replicate 0 2) *
            hurwitzHarmonic n (List.replicate 0 1) (7 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, List.replicate_zero, MultipleZeta.unsignedHarmonicStar_nil,
        hurwitzHarmonic_nil, mul_one]
      exact one_le_ascPochhammer_seven_halves_div_factorial_mul n hn
    have hlim_ge : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
    norm_num at hlim_ge

end Papers.arxiv_2510_09052
