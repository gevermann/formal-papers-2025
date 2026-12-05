module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "$q$-analogues of
   $\pi$-formulas due to Ramanujan and Guillera", arXiv:2509.05897,
   https://arxiv.org/abs/2509.05897v1. Original paper copyright (c) 2025 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaRatio
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Papers.arxiv_2509_05897.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hypergeometric Parametric Family, Beta/Pochhammer Kernel, and Carlson Engine

Shared analytic machinery for the first half of Section 6 of John M. Campbell's paper
*$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera* (`arXiv:2509.05897`,
lines 1176--1227 of `qRamanujanV267.tex`):

1. **One-parameter hypergeometric family (`\eqref{generalization1Conclude}`)**: `hypergeomGenOne`
   defining $\mathcal{F}_\alpha(n, k; \beta)$ via `ascPochhammer` and its definitional bridge
   `hypergeomGenOne_def`.
2. **Pochhammer duplication, triplication, and `EKHAD` prefactor helpers**:
   real/complex `ascPochhammer` identities (`poch_half_two_mul`, `poch_quarter_two_mul`,
   `poch_three_mul_add_two`, `poch_three_sub_two_mul`, `poch_neg_quarter_eq`,
   `poch_neg_eighth_eq`) and the inductive prefactor lemma `ekhad_prefactor_ind`.
3. **Pole-free right-half-plane Beta/Pochhammer kernel**:
   `betaPair`, `ratF`, `ratG`, analyticity/continuity on $\{0 \le \mathrm{Re}(k)\}$, uniform
   norm bounds (`norm_betaPair_le_one`, `norm_ratF_le_inv_shift`, `norm_cubic_poly_mul_ratG_le`),
   diagonal Pochhammer reductions (`ratF_succ_diag_mul_eq`, `ratG_diag_mul_eq`), and the
   common complex-`k` WZ difference lemma `ratF_beta_wz_common`.
4. **Linear-growth Carlson specialization theorem**:
   `hasSum_campbell_kernel` and `isWZPair_ekhadNormalize_of_scale`.

## Main declarations

* `Papers.arxiv_2509_05897.hypergeomGenOne`,
  `Papers.arxiv_2509_05897.hypergeomGenOne_def`: parametric family
  `\eqref{generalization1Conclude}`.
* `Papers.arxiv_2509_05897.betaPair`, `Papers.arxiv_2509_05897.betaPair_def`,
  `Papers.arxiv_2509_05897.ratF`, `Papers.arxiv_2509_05897.ratF_def`,
  `Papers.arxiv_2509_05897.ratG`, `Papers.arxiv_2509_05897.ratG_def`: pole-free Beta and
  rational factors on `{k : ℂ | 0 ≤ k.re}`.
* `Papers.arxiv_2509_05897.hasSum_campbell_kernel`,
  `Papers.arxiv_2509_05897.isWZPair_ekhadNormalize_of_scale`: shared Carlson specialization and
  `EKHAD`-normalization bridge.

## Source correspondence

* Section 6 (`\eqref{generalization1Conclude}`, lines 1176--1183): `hypergeomGenOne`.
* Section 6 (lines 1184--1227): shared `betaPair`/`ratF`/`ratG` analytic WZ and Carlson kernel.

## Formalization Notes

None for lines 1176--1227 of Section 6.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Polynomial Set Topology

/-! ### Parametric family `\eqref{generalization1Conclude}` -/

section ParametricFamily

/-- One-parameter hypergeometric family `\eqref{generalization1Conclude}`:
$\mathcal{F}_\alpha(n, k; \beta) =
\left[\begin{smallmatrix} \alpha, 1/2, 1 - \alpha \\
3/2 - 2n, n + 1, n + 1 \end{smallmatrix}\right]_{k + \beta n}$. -/
noncomputable def hypergeomGenOne (α : ℂ) (β n k : ℕ) : ℂ :=
  ((ascPochhammer ℂ (k + β * n)).eval α * (ascPochhammer ℂ (k + β * n)).eval (1 / 2) *
      (ascPochhammer ℂ (k + β * n)).eval (1 - α)) /
    ((ascPochhammer ℂ (k + β * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)) *
      (ascPochhammer ℂ (k + β * n)).eval ((n : ℂ) + 1) ^ 2)

/-- Definitional expansion of `hypergeomGenOne`. -/
theorem hypergeomGenOne_def (α : ℂ) (β n k : ℕ) :
    hypergeomGenOne α β n k =
      ((ascPochhammer ℂ (k + β * n)).eval α * (ascPochhammer ℂ (k + β * n)).eval (1 / 2) *
          (ascPochhammer ℂ (k + β * n)).eval (1 - α)) /
        ((ascPochhammer ℂ (k + β * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)) *
          (ascPochhammer ℂ (k + β * n)).eval ((n : ℂ) + 1) ^ 2) := by rfl

end ParametricFamily

/-! ### Shared Pochhammer, complex Beta-kernel, rational factor, and Carlson helpers -/

section KernelAndCarlsonHelpers

/-- Successor step for real ascending Pochhammer symbols. -/
theorem pochR_succ (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = (ascPochhammer ℝ n).eval a * (a + (n : ℝ)) :=
  ascPochhammer_succ_eval n a

/-- Nonvanishing of `(ascPochhammer ℝ n).eval a` for `0 < a`. -/
theorem pochR_ne_zero (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (ascPochhammer ℝ n).eval a ≠ 0 := (ascPochhammer_pos n a ha).ne'

/-- Nonnegativity of `(ascPochhammer ℝ n).eval a` for `0 ≤ a`. -/
theorem pochR_nonneg_of_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pochR_succ]; exact mul_nonneg ih (by positivity)

/-- Monotonicity `(a)_n ≤ (1)_n` for `0 ≤ a ≤ 1`. -/
theorem poch_le_one_of_pos_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochR_succ, pochR_succ]
    exact mul_le_mul ih (by linarith) (by positivity) (pochR_nonneg_of_nonneg n zero_le_one)

/-- Duplication identity `(1/2)_{2n} = 4^n (1/4)_n (3/4)_n`. -/
theorem poch_half_two_mul (n : ℕ) :
    (ascPochhammer ℝ (2 * n)).eval (1 / 2) =
      4 ^ n * (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (3 / 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pochR_succ (2 * n + 1) (1 / 2),
      pochR_succ (2 * n) (1 / 2), ih, pow_succ, pochR_succ n (1 / 4), pochR_succ n (3 / 4)]
    push_cast; ring

/-- Duplication identity `(1/4)_{2n} (3/4)_{2n} = 16^n (1/8)_n (3/8)_n (5/8)_n (7/8)_n`. -/
theorem poch_quarter_two_mul (n : ℕ) :
    (ascPochhammer ℝ (2 * n)).eval (1 / 4) * (ascPochhammer ℝ (2 * n)).eval (3 / 4) =
      16 ^ n * (ascPochhammer ℝ n).eval (1 / 8) * (ascPochhammer ℝ n).eval (3 / 8) *
        (ascPochhammer ℝ n).eval (5 / 8) * (ascPochhammer ℝ n).eval (7 / 8) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pochR_succ (2 * n + 1) (1 / 4),
      pochR_succ (2 * n) (1 / 4), pochR_succ (2 * n + 1) (3 / 4), pochR_succ (2 * n) (3 / 4),
      pochR_succ n (1 / 8), pochR_succ n (3 / 8), pochR_succ n (5 / 8), pochR_succ n (7 / 8),
      pow_succ]
    have hmul :
        ((ascPochhammer ℝ (2 * n)).eval (1 / 4) * (1 / 4 + ((2 * n : ℕ) : ℝ)) *
            (1 / 4 + ((2 * n + 1 : ℕ) : ℝ))) *
          ((ascPochhammer ℝ (2 * n)).eval (3 / 4) * (3 / 4 + ((2 * n : ℕ) : ℝ)) *
            (3 / 4 + ((2 * n + 1 : ℕ) : ℝ))) =
          ((ascPochhammer ℝ (2 * n)).eval (1 / 4) * (ascPochhammer ℝ (2 * n)).eval (3 / 4)) *
            ((1 / 4 + ((2 * n : ℕ) : ℝ)) * (1 / 4 + ((2 * n + 1 : ℕ) : ℝ)) *
              (3 / 4 + ((2 * n : ℕ) : ℝ)) * (3 / 4 + ((2 * n + 1 : ℕ) : ℝ))) := by ring
    rw [hmul, ih]; push_cast; ring

/-- Triplication identity `(1)_{3n+2} = 2 · 27^n (4/3)_n (5/3)_n (1)_n`. -/
theorem poch_three_mul_add_two (n : ℕ) :
    (ascPochhammer ℝ (3 * n + 2)).eval 1 =
      2 * 27 ^ n * (ascPochhammer ℝ n).eval (4 / 3) * (ascPochhammer ℝ n).eval (5 / 3) *
        (ascPochhammer ℝ n).eval 1 := by
  induction n with
  | zero => rw [Nat.mul_zero, zero_add, pochR_succ 1 1]; simp; norm_num
  | succ n ih =>
    rw [show 3 * (n + 1) + 2 = (3 * n + 2) + 1 + 1 + 1 by omega,
      pochR_succ ((3 * n + 2) + 1 + 1) 1, pochR_succ ((3 * n + 2) + 1) 1,
      pochR_succ (3 * n + 2) 1, ih, pow_succ, pochR_succ n (4 / 3), pochR_succ n (5 / 3),
      pochR_succ n 1]
    push_cast; ring

/-- Coercion of real `ascPochhammer` evaluations to `ℂ`. -/
theorem pochC_ofReal (n : ℕ) (a : ℝ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = Complex.ofReal ((ascPochhammer ℝ n).eval a) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma pochC_add_nat (a : ℂ) (m n : ℕ) :
    (ascPochhammer ℂ (m + n)).eval a =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval (a + (m : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih]
    push_cast; ring

private lemma pochR_succ_left (m : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (m + 1)).eval a = a * (ascPochhammer ℝ m).eval (a + 1) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih => rw [pochR_succ, ih a, pochR_succ m (a + 1)]; push_cast; ring

private lemma pochR_eval_succ_two (m : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (m + 2)).eval a = a * (a + 1) * (ascPochhammer ℝ m).eval (a + 2) := by
  rw [show m + 2 = (m + 1) + 1 by omega, pochR_succ_left (m + 1) a, pochR_succ_left m (a + 1),
    add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, mul_assoc]

/-- Reversal identity `(3/2 - 2n)_{2n} = - 4^n (1/4)_n (3/4)_n / (4n - 1)`. -/
theorem poch_three_sub_two_mul (n : ℕ) :
    (ascPochhammer ℝ (2 * n)).eval (3 / 2 - 2 * (n : ℝ)) =
      -(4 ^ n * (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (3 / 4)) /
        (4 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (ascPochhammer ℝ (2 * (n + 1))).eval (3 / 2 - 2 * ((n + 1 : ℕ) : ℝ)) =
        (3 / 2 - 2 * ((n + 1 : ℕ) : ℝ)) * (5 / 2 - 2 * ((n + 1 : ℕ) : ℝ)) *
          (ascPochhammer ℝ (2 * n)).eval (3 / 2 - 2 * (n : ℝ)) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pochR_eval_succ_two,
        show 3 / 2 - 2 * ((n + 1 : ℕ) : ℝ) + 1 = 5 / 2 - 2 * ((n + 1 : ℕ) : ℝ) by ring,
        show 3 / 2 - 2 * ((n + 1 : ℕ) : ℝ) + 2 = 3 / 2 - 2 * (n : ℝ) by push_cast; ring]
    have h4n1 : 4 * (n : ℝ) - 1 ≠ 0 := by rcases n with _ | m <;> [norm_num; (push_cast; linarith)]
    have h4n1' : 4 * ((n : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hstep, ih, pow_succ, pochR_succ n (1 / 4), pochR_succ n (3 / 4)]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff h4n1 h4n1']
    ring

/-- Shift identity `(-1/4)_n = -(3/4)_n / (4n - 1)`. -/
theorem poch_neg_quarter_eq (n : ℕ) :
    (ascPochhammer ℝ n).eval (-1 / 4) =
      -(ascPochhammer ℝ n).eval (3 / 4) / (4 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : 4 * (m : ℝ) - 1 ≠ 0 := by rcases m with _ | k <;> [norm_num; (push_cast; linarith)]
    have h1' : 4 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [pochR_succ, ih, pochR_succ m (3 / 4)]
    push_cast
    rw [div_mul_eq_mul_div, div_eq_div_iff h1 h1']
    ring

/-- Shift identity `(-1/8)_n = -(7/8)_n / (8n - 1)`. -/
theorem poch_neg_eighth_eq (n : ℕ) :
    (ascPochhammer ℝ n).eval (-1 / 8) =
      -(ascPochhammer ℝ n).eval (7 / 8) / (8 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : 8 * (m : ℝ) - 1 ≠ 0 := by rcases m with _ | k <;> [norm_num; (push_cast; linarith)]
    have h1' : 8 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [pochR_succ, ih, pochR_succ m (7 / 8)]
    push_cast
    rw [div_mul_eq_mul_div, div_eq_div_iff h1 h1']
    ring

/-- Inductive prefactor product identity for `EKHAD`-normalized coefficients. -/
theorem ekhad_prefactor_ind {p₁ p₂ : ℕ → ℂ} {A : ℕ → ℝ} {c : ℂ}
    (h1 : c * (-1 : ℂ) = (A 1 : ℂ))
    (hstep : ∀ k : ℕ, 1 ≤ k → (A (k + 1) : ℂ) = (A k : ℂ) * (-1 : ℂ) * (p₁ k / p₂ k))
    {n : ℕ} (hn : 1 ≤ n) :
    c * ((-1 : ℂ) ^ n * (∏ i ∈ Finset.Ico 1 n, p₁ i / p₂ i)) = (A n : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [Finset.prod_Ico_succ_top hm1 _, pow_succ (-1 : ℂ) (m + 1), hstep (m + 1) hm1, ← ih hm1]
    ring

/-- Pole-free complex Beta-pair kernel $\frac{\Gamma(z+\alpha)}{\Gamma(\alpha)\Gamma(z+1)}
\frac{\Gamma(z+1-\alpha)}{\Gamma(1-\alpha)\Gamma(z+1)}$. -/
noncomputable def betaPair (α : ℝ) (z : ℂ) : ℂ :=
  (Complex.Gamma (z + (α : ℂ)) / (Complex.Gamma (α : ℂ) * Complex.Gamma (z + 1))) *
    (Complex.Gamma (z + ((1 - α : ℝ) : ℂ)) /
      (Complex.Gamma ((1 - α : ℝ) : ℂ) * Complex.Gamma (z + 1)))

/-- Definitional expansion of `betaPair`. -/
theorem betaPair_def (α : ℝ) (z : ℂ) :
    betaPair α z =
      (Complex.Gamma (z + (α : ℂ)) / (Complex.Gamma (α : ℂ) * Complex.Gamma (z + 1))) *
        (Complex.Gamma (z + ((1 - α : ℝ) : ℂ)) /
          (Complex.Gamma ((1 - α : ℝ) : ℂ) * Complex.Gamma (z + 1))) := by rfl

private lemma complex_Gamma_add_nat_eq_poch {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Complex.Gamma ((m : ℂ) + (a : ℂ)) =
      Complex.Gamma (a : ℂ) * (((ascPochhammer ℝ m).eval a : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : (m : ℂ) + (a : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Nat.cast_succ, show (m : ℂ) + 1 + (a : ℂ) = ((m : ℂ) + (a : ℂ)) + 1 by ring,
      Complex.Gamma_add_one _ hne, ih, pochR_succ]
    push_cast; ring

/-- Evaluation of `betaPair α m` at `m : ℕ` in terms of `ascPochhammer`. -/
theorem betaPair_natCast {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    betaPair α (m : ℂ) =
      ((((ascPochhammer ℝ m).eval α * (ascPochhammer ℝ m).eval (1 - α)) /
        (ascPochhammer ℝ m).eval 1 ^ 2 : ℝ) : ℂ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hGα : Complex.Gamma (α : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hα0)
  have hG1α : Complex.Gamma (1 - (α : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hm1 : (((ascPochhammer ℝ m).eval 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pochR_ne_zero m zero_lt_one)
  rw [betaPair, complex_Gamma_add_nat_eq_poch hα0 m, complex_Gamma_add_nat_eq_poch h1α m,
    show (m : ℂ) + 1 = ((m : ℂ) + ((1 : ℝ) : ℂ)) by simp,
    complex_Gamma_add_nat_eq_poch zero_lt_one m, Complex.ofReal_one, Complex.Gamma_one, one_mul]
  push_cast; field_simp [hGα, hG1α, hm1]

/-- Shift relation for `betaPair α (z + 1)` on `{0 ≤ z.re}`. -/
theorem betaPair_add_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : 0 ≤ z.re) :
    betaPair α (z + 1) =
      (((z + (α : ℂ)) * (z + ((1 - α : ℝ) : ℂ))) / (z + 1) ^ 2) * betaPair α z := by
  have hre : ∀ r : ℝ, 0 < r → z + (r : ℂ) ≠ 0 := fun r hr h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hGα : Complex.Gamma (α : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hα0)
  have hG1α : Complex.Gamma ((1 - α : ℝ) : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGz1 : Complex.Gamma (z + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [betaPair, betaPair, show z + 1 + (α : ℂ) = (z + (α : ℂ)) + 1 by ring,
    show z + 1 + ((1 - α : ℝ) : ℂ) = (z + ((1 - α : ℝ) : ℂ)) + 1 by ring,
    Complex.Gamma_add_one _ (hre α hα0), Complex.Gamma_add_one _ (hre (1 - α) (sub_pos.mpr hα1)),
    Complex.Gamma_add_one _ (by simpa using hre 1 zero_lt_one)]
  field_simp [hGα, hG1α, hGz1, show z + 1 ≠ 0 by simpa using hre 1 zero_lt_one]

private lemma norm_Gamma_add_div_Gamma_mul_Gamma_add_one_le
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.Gamma (z + (α : ℂ)) / (Complex.Gamma (α : ℂ) * Complex.Gamma (z + 1))‖ ≤ 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hza_re : 0 < (z + (α : ℂ)).re := by simp; linarith
  have hα_re : 0 < (α : ℂ).re := by simpa using hα0
  have h1α_re : 0 < (((1 - α : ℝ) : ℂ)).re := by simpa using h1α
  have hBeta := Complex.integral_Ioc_cpow_mul_one_sub_cpow hza_re h1α_re
  rw [show z + (α : ℂ) + ((1 - α : ℝ) : ℂ) = z + 1 by push_cast; ring] at hBeta
  have hG1α_ne : Complex.Gamma ((1 - α : ℝ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1α_re
  have hdiv : Complex.Gamma (z + (α : ℂ)) / (Complex.Gamma (α : ℂ) * Complex.Gamma (z + 1)) =
      (∫ t in Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (z + (α : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (((1 - α : ℝ) : ℂ) - 1)) /
      (Complex.Gamma (α : ℂ) * Complex.Gamma ((1 - α : ℝ) : ℂ)) := by
    rw [hBeta]; field_simp [hG1α_ne, Complex.Gamma_ne_zero_of_re_pos hα_re,
      Complex.Gamma_ne_zero_of_re_pos (show 0 < (z + 1).re by simp; linarith)]
  have hfun : ∀ t ∈ Ioc (0 : ℝ) 1,
      (t : ℂ) ^ ((α : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (((1 - α : ℝ) : ℂ) - 1) =
        ((t ^ (α - 1) * (1 - t) ^ ((1 - α) - 1) : ℝ) : ℂ) := fun t ht ↦ by
    rw [show ((α : ℂ) - 1) = ((α - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (((1 - α : ℝ) : ℂ) - 1) = (((1 - α) - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2),
      ← Complex.ofReal_mul]
  have hint_real :
      ∫ t in Ioc (0 : ℝ) 1, t ^ (α - 1) * (1 - t) ^ ((1 - α) - 1) =
        Real.Gamma α * Real.Gamma (1 - α) := by
    have hBetaR := Complex.integral_Ioc_cpow_mul_one_sub_cpow hα_re h1α_re
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hfun, integral_complex_ofReal,
      show (α : ℂ) + ((1 - α : ℝ) : ℂ) = 1 by push_cast; ring, Complex.Gamma_one, div_one,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hBetaR
    exact Complex.ofReal_injective (by simpa using hBetaR)
  have hint_re : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ (α - 1) * (1 - t) ^ ((1 - α) - 1)) (Ioc 0 1) :=
    (Complex.integrableOn_cpow_mul_one_sub_cpow_Ioc hα_re h1α_re).re.congr_fun
      (fun t ht ↦ by simp only [RCLike.re_to_complex, hfun t ht, Complex.ofReal_re])
      measurableSet_Ioc
  have hnorm_int : ‖∫ t in Ioc (0 : ℝ) 1,
      (t : ℂ) ^ (z + (α : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ (((1 - α : ℝ) : ℂ) - 1)‖ ≤
      Real.Gamma α * Real.Gamma (1 - α) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_le_of_eq ?_ hint_real)
    refine MeasureTheory.setIntegral_mono_on
      ((Complex.integrableOn_cpow_mul_one_sub_cpow_Ioc hza_re h1α_re).norm)
      hint_re measurableSet_Ioc fun t ht ↦ ?_
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    rcases eq_or_lt_of_le (sub_nonneg.mpr ht.2) with h1t0 | h1t_pos
    · have hexp_ne : (((1 - α : ℝ) : ℂ) - 1) ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      rw [← h1t0, Complex.ofReal_zero, Complex.zero_cpow hexp_ne,
        Real.zero_rpow (by linarith), norm_zero, mul_zero, mul_zero]
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos h1t_pos, Complex.sub_re, Complex.add_re,
        Complex.ofReal_re, Complex.one_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)) (Real.rpow_nonneg h1t_pos.le _)
  have hden_pos : 0 < Real.Gamma α * Real.Gamma (1 - α) :=
    mul_pos (Real.Gamma_pos_of_pos hα0) (Real.Gamma_pos_of_pos h1α)
  rw [hdiv, norm_div, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  exact (div_le_one hden_pos).mpr hnorm_int

/-- Uniform right-half-plane bound `‖betaPair α z‖ ≤ 1` for `0 < α < 1` and `0 ≤ z.re`. -/
theorem norm_betaPair_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖betaPair α z‖ ≤ 1 := by
  have h1 := norm_Gamma_add_div_Gamma_mul_Gamma_add_one_le hα0 hα1 hz
  have h2 := norm_Gamma_add_div_Gamma_mul_Gamma_add_one_le (sub_pos.mpr hα1) (by linarith) hz
  rw [betaPair, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2

/-- Holomorphy of `betaPair α` on the open right half-plane `{k : ℂ | 0 < k.re}`. -/
theorem differentiableOn_betaPair {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    DifferentiableOn ℂ (betaPair α) {k : ℂ | 0 < k.re} := by
  have hGα : Complex.Gamma (α : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hα0)
  have hG1α : Complex.Gamma ((1 - α : ℝ) : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hdiff : ∀ {a : ℝ}, 0 < a →
      DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma (z + (a : ℂ))) {k : ℂ | 0 < k.re} :=
    fun {a} ha z hz ↦ ((Complex.differentiableAt_Gamma _ fun m h ↦ by
      have hz0 : 0 < z.re := hz
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp z
      (differentiableAt_id.add_const (a : ℂ))).differentiableWithinAt
  have hG1_ne : ∀ z ∈ {k : ℂ | 0 < k.re}, Complex.Gamma (z + 1) ≠ 0 := fun z hz ↦
    Complex.Gamma_ne_zero_of_re_pos (by have : 0 < z.re := hz; simp; linarith)
  exact ((hdiff hα0).div (by simpa using (hdiff zero_lt_one).const_mul _)
      fun z hz ↦ mul_ne_zero hGα (hG1_ne z hz)).mul
    ((hdiff (sub_pos.mpr hα1)).div (by simpa using (hdiff zero_lt_one).const_mul _)
      fun z hz ↦ mul_ne_zero hG1α (hG1_ne z hz))

/-- Continuity of `betaPair α` on the closed right half-plane `{k : ℂ | 0 ≤ k.re}`. -/
theorem continuousOn_betaPair {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (betaPair α) {k : ℂ | 0 ≤ k.re} := by
  have hGα : Complex.Gamma (α : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hα0)
  have hG1α : Complex.Gamma ((1 - α : ℝ) : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hcont : ∀ {a : ℝ}, 0 < a →
      ContinuousOn (fun z : ℂ ↦ Complex.Gamma (z + (a : ℂ))) {k : ℂ | 0 ≤ k.re} :=
    fun {a} ha z hz ↦ ((Complex.continuousAt_Gamma _ fun m h ↦ by
      have hz0 : 0 ≤ z.re := hz
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp
      (f := fun w : ℂ ↦ w + (a : ℂ))
      (continuous_id.add continuous_const).continuousAt).continuousWithinAt
  have hG1_ne : ∀ z ∈ {k : ℂ | 0 ≤ k.re}, Complex.Gamma (z + 1) ≠ 0 := fun z hz ↦
    Complex.Gamma_ne_zero_of_re_pos (by have : 0 ≤ z.re := hz; simp; linarith)
  exact ((hcont hα0).div (by simpa using (hcont zero_lt_one).const_mul _)
      fun z hz ↦ mul_ne_zero hGα (hG1_ne z hz)).mul
    ((hcont (sub_pos.mpr hα1)).div (by simpa using (hcont zero_lt_one).const_mul _)
      fun z hz ↦ mul_ne_zero hG1α (hG1_ne z hz))

/-- Exact evaluation `betaPair (1 / 2) (1 / 2) = 4 / π²`. -/
theorem betaPair_half_half : betaPair (1 / 2) (1 / 2) = ((4 / Real.pi ^ 2 : ℝ) : ℂ) := by
  have hG32 : Complex.Gamma ((3 / 2 : ℝ) : ℂ) = ((Real.sqrt Real.pi / 2 : ℝ) : ℂ) := by
    rw [Complex.Gamma_ofReal, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; push_cast; ring
  have hG12 : Complex.Gamma ((1 / 2 : ℝ) : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Complex.Gamma_ofReal, Real.Gamma_one_half_eq]
  rw [betaPair, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
    show (1 / 2 : ℂ) + (((1 / 2 : ℝ) : ℂ)) = 1 by norm_num, Complex.Gamma_one,
    show (1 / 2 : ℂ) + 1 = (((3 / 2 : ℝ) : ℂ)) by norm_num, hG32, hG12]
  have hsqrt : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  push_cast; field_simp [hsqrt]
  rw [show ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 4 = (((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2) ^ 2 by ring,
    hsq]; ring

/-- Exact evaluation `betaPair (1 / 4) (1 / 2) = 1 / π`. -/
theorem betaPair_quarter_half : betaPair (1 / 4) (1 / 2) = ((1 / Real.pi : ℝ) : ℂ) := by
  have hR : (Real.Gamma (3 / 4) / (Real.Gamma (1 / 4) * Real.Gamma (3 / 2))) *
      (Real.Gamma (5 / 4) / (Real.Gamma (3 / 4) * Real.Gamma (3 / 2))) = 1 / Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num)]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).ne',
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).ne',
      (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [Real.sq_sqrt Real.pi_pos.le]; ring
  rw [betaPair, show (1 / 2 : ℂ) + ((1 / 4 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) + (((1 - 1 / 4 : ℝ) : ℂ)) = ((5 / 4 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) by norm_num,
    show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num]
  simp only [Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  exact congrArg Complex.ofReal hR

/-- Rational factor of `F(n, k)` complementary to `betaPair α (k + n)`. -/
noncomputable def ratF (n : ℕ) (k : ℂ) : ℂ :=
  (∏ j ∈ Finset.range (2 * n - 1), (k + (3 / 2 : ℂ) - (n : ℂ) + (j : ℂ))) /
    (∏ i ∈ Finset.range n, (k + (n : ℂ) + 1 + (i : ℂ))) ^ 2

/-- Definitional expansion of `ratF`. -/
theorem ratF_def (n : ℕ) (k : ℂ) :
    ratF n k =
      (∏ j ∈ Finset.range (2 * n - 1), (k + (3 / 2 : ℂ) - (n : ℂ) + (j : ℂ))) /
        (∏ i ∈ Finset.range n, (k + (n : ℂ) + 1 + (i : ℂ))) ^ 2 := by rfl

/-- Rational factor of `G(n, k)` complementary to `betaPair α (k + n)`. -/
noncomputable def ratG (n : ℕ) (k : ℂ) : ℂ :=
  (∏ j ∈ Finset.range (2 * n), (k + (1 / 2 : ℂ) - (n : ℂ) + (j : ℂ))) /
    (∏ i ∈ Finset.range (n + 1), (k + (n : ℂ) + 1 + (i : ℂ))) ^ 2

/-- Definitional expansion of `ratG`. -/
theorem ratG_def (n : ℕ) (k : ℂ) :
    ratG n k =
      (∏ j ∈ Finset.range (2 * n), (k + (1 / 2 : ℂ) - (n : ℂ) + (j : ℂ))) /
        (∏ i ∈ Finset.range (n + 1), (k + (n : ℂ) + 1 + (i : ℂ))) ^ 2 := by rfl

/-- Closed form `ratF 1 k = (k + 1 / 2) / (k + 2) ^ 2`. -/
theorem ratF_one (k : ℂ) : ratF 1 k = (k + 1 / 2) / (k + 2) ^ 2 := by
  simp [ratF]; ring

/-- Closed form `ratG 0 k = 1 / (k + 1) ^ 2`. -/
theorem ratG_zero (k : ℂ) : ratG 0 k = 1 / (k + 1) ^ 2 := by
  simp [ratG]

private lemma half_sub_nat_ne_zero (a : ℤ) : (1 / 2 : ℂ) + (a : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have heq : ((1 / 2 : ℂ) + (a : ℂ)).re = 1 / 2 + (a : ℝ) := by simp
  rw [heq, Complex.zero_re] at hre
  have ha : (2 : ℤ) * a + 1 = 0 := by exact_mod_cast (by linarith : (2 : ℝ) * (a : ℝ) + 1 = 0)
  omega

private lemma prod_range_add_eq_poch (a : ℂ) (r : ℕ) :
    ∏ i ∈ Finset.range r, (a + (i : ℂ)) = (ascPochhammer ℂ r).eval a := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.prod_range_succ, ascPochhammer_succ_eval, ih]

private lemma pochC_eval_half_sub_ne_zero (a : ℤ) (r : ℕ) :
    (ascPochhammer ℂ r).eval ((1 / 2 : ℂ) + (a : ℂ)) ≠ 0 := by
  rw [← prod_range_add_eq_poch]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  rw [add_assoc, show (a : ℂ) + (j : ℂ) = ((a + (j : ℤ) : ℤ) : ℂ) by push_cast; ring]
  exact half_sub_nat_ne_zero _

private lemma pochC_eval_pos_ne_zero {a : ℝ} (ha : 0 < a) (r : ℕ) :
    (ascPochhammer ℂ r).eval (a : ℂ) ≠ 0 := by
  rw [pochC_ofReal]; exact Complex.ofReal_ne_zero.mpr (pochR_ne_zero r ha)

private lemma natCast_sub_one {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
  have h' : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast Nat.sub_add_cancel hn
  linear_combination h'

private lemma prod_half_sub_eq_poch {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℂ) * (∏ j ∈ Finset.range (2 * n - 1), ((3 / 2 : ℂ) - (n : ℂ) + (j : ℂ))) =
      (ascPochhammer ℂ n).eval ((3 / 2 : ℂ) - (n : ℂ)) * (ascPochhammer ℂ n).eval (1 / 2) := by
  rw [show 2 * n - 1 = (n - 1) + n by omega, Finset.prod_range_add]
  have hL : ∏ j ∈ Finset.range (n - 1), ((3 / 2 : ℂ) - (n : ℂ) + (j : ℂ)) =
      (ascPochhammer ℂ (n - 1)).eval ((3 / 2 : ℂ) - (n : ℂ)) := prod_range_add_eq_poch _ _
  have hR : ∏ j ∈ Finset.range n, ((3 / 2 : ℂ) - (n : ℂ) + (((n - 1) + j : ℕ) : ℂ)) =
      (ascPochhammer ℂ n).eval (1 / 2) := by
    rw [← prod_range_add_eq_poch]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.cast_add, natCast_sub_one hn]; ring
  have hstep : (ascPochhammer ℂ n).eval ((3 / 2 : ℂ) - (n : ℂ)) =
      (ascPochhammer ℂ (n - 1)).eval ((3 / 2 : ℂ) - (n : ℂ)) * (1 / 2 : ℂ) := by
    rw [show ascPochhammer ℂ n = ascPochhammer ℂ ((n - 1) + 1) by congr 1; omega,
      ascPochhammer_succ_eval, natCast_sub_one hn]; ring
  rw [hL, hR, hstep]; ring

private lemma ratF_mul_betaPair_natCast_half {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (1 / 2 : ℂ) * (∏ j ∈ Finset.range (2 * n - 1), ((m : ℂ) + (3 / 2 : ℂ) - (n : ℂ) + (j : ℂ))) *
        (ascPochhammer ℂ (m + n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)) =
      (ascPochhammer ℂ (2 * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)) *
        (ascPochhammer ℂ (m + n)).eval (1 / 2) := by
  have hprod : ∀ k : ℕ,
      ∏ j ∈ Finset.range (2 * n - 1), ((k : ℂ) + (3 / 2 : ℂ) - (n : ℂ) + (j : ℂ)) =
        (ascPochhammer ℂ (2 * n - 1)).eval ((k : ℂ) + (3 / 2 : ℂ) - (n : ℂ)) := fun k ↦ by
    rw [← prod_range_add_eq_poch]
  rw [hprod m]
  induction m with
  | zero =>
    have hsplit : (ascPochhammer ℂ (2 * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)) =
        (ascPochhammer ℂ n).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)) *
          (ascPochhammer ℂ n).eval ((3 / 2 : ℂ) - (n : ℂ)) := by
      rw [show 2 * n = n + n by omega, pochC_add_nat]; congr 2; ring
    have h0 : (ascPochhammer ℂ (2 * n - 1)).eval (((0 : ℕ) : ℂ) + (3 / 2 : ℂ) - (n : ℂ)) =
        ∏ j ∈ Finset.range (2 * n - 1), ((3 / 2 : ℂ) - (n : ℂ) + (j : ℂ)) := by
      rw [← hprod 0]; exact Finset.prod_congr rfl fun j _ ↦ by ring
    rw [zero_add, h0, hsplit]
    have h1 : (1 / 2 : ℂ) * (∏ j ∈ Finset.range (2 * n - 1), (3 / 2 - (n : ℂ) + (j : ℂ))) *
        (ascPochhammer ℂ n).eval (3 / 2 - 2 * (n : ℂ)) =
        ((1 / 2 : ℂ) * (∏ j ∈ Finset.range (2 * n - 1), (3 / 2 - (n : ℂ) + (j : ℂ)))) *
        (ascPochhammer ℂ n).eval (3 / 2 - 2 * (n : ℂ)) := by ring
    rw [h1, prod_half_sub_eq_poch hn]; ring
  | succ m ih =>
    have h2n : ((2 * n - 1 : ℕ) : ℂ) = 2 * (n : ℂ) - 1 := by
      have h' : ((2 * n - 1 : ℕ) : ℂ) + 1 = 2 * (n : ℂ) := by
        exact_mod_cast (by omega : (2 * n - 1) + 1 = 2 * n)
      linear_combination h'
    have hshift : ((m : ℂ) + (3 / 2 : ℂ) - (n : ℂ)) *
          (ascPochhammer ℂ (2 * n - 1)).eval (((m + 1 : ℕ) : ℂ) + (3 / 2 : ℂ) - (n : ℂ)) =
        (ascPochhammer ℂ (2 * n - 1)).eval ((m : ℂ) + (3 / 2 : ℂ) - (n : ℂ)) *
          ((m : ℂ) + (n : ℂ) + (1 / 2 : ℂ)) := by
      rw [show ((m + 1 : ℕ) : ℂ) + (3 / 2 : ℂ) - (n : ℂ) =
          ((m : ℂ) + (3 / 2 : ℂ) - (n : ℂ)) + 1 by push_cast; ring, ascPochhammer_eval_succ, h2n]
      congr 1; ring
    have hne_mn : (m : ℂ) + (3 / 2 : ℂ) - (n : ℂ) ≠ 0 := by
      rw [show (m : ℂ) + (3 / 2 : ℂ) - (n : ℂ) = (1 / 2 : ℂ) + (((m : ℤ) + 1 - n : ℤ) : ℂ) by
        push_cast; ring]
      exact half_sub_nat_ne_zero _
    apply mul_left_cancel₀ hne_mn
    calc
      ((m : ℂ) + 3 / 2 - (n : ℂ)) * ((1 / 2 : ℂ) *
          (ascPochhammer ℂ (2 * n - 1)).eval (((m + 1 : ℕ) : ℂ) + 3 / 2 - (n : ℂ)) *
          (ascPochhammer ℂ (m + 1 + n)).eval (3 / 2 - 2 * (n : ℂ)))
          = (1 / 2 : ℂ) * (((m : ℂ) + 3 / 2 - (n : ℂ)) *
              (ascPochhammer ℂ (2 * n - 1)).eval (((m + 1 : ℕ) : ℂ) + 3 / 2 - (n : ℂ))) *
              ((ascPochhammer ℂ (m + n)).eval (3 / 2 - 2 * (n : ℂ)) *
                (3 / 2 - 2 * (n : ℂ) + ((m + n : ℕ) : ℂ))) := by
              rw [show m + 1 + n = (m + n) + 1 by omega, ascPochhammer_succ_eval]; ring
      _ = ((1 / 2 : ℂ) * (ascPochhammer ℂ (2 * n - 1)).eval ((m : ℂ) + 3 / 2 - (n : ℂ)) *
            (ascPochhammer ℂ (m + n)).eval (3 / 2 - 2 * (n : ℂ))) *
            ((m : ℂ) + (n : ℂ) + 1 / 2) * ((m : ℂ) + 3 / 2 - (n : ℂ)) := by
            rw [hshift]; push_cast; ring
      _ = ((m : ℂ) + 3 / 2 - (n : ℂ)) * ((ascPochhammer ℂ (2 * n)).eval (3 / 2 - 2 * (n : ℂ)) *
            (ascPochhammer ℂ (m + 1 + n)).eval (1 / 2)) := by
            rw [ih, show m + 1 + n = (m + n) + 1 by omega, ascPochhammer_succ_eval]; push_cast; ring

/-- Bridge relating `ratF n m * betaPair α (m + n)` at natural numbers to `hypergeomGenOne`. -/
theorem ratF_mul_betaPair_natCast {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((1 / 2 : ℂ) * ((ascPochhammer ℂ n).eval 1 ^ 2 /
          (ascPochhammer ℂ (2 * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)))) *
        ratF n (m : ℂ) * betaPair α ((m : ℂ) + (n : ℂ)) =
      hypergeomGenOne (α : ℂ) 1 n m := by
  have hmn : ((m : ℂ) + (n : ℂ)) = (((m + n : ℕ) : ℂ)) := by push_cast; rfl
  rw [hmn, betaPair_natCast hα0 hα1 (m + n), hypergeomGenOne_def, one_mul, ratF]
  have hprod_den : ∏ i ∈ Finset.range n, ((m : ℂ) + (n : ℂ) + 1 + (i : ℂ)) =
      (ascPochhammer ℂ n).eval (((m + n : ℕ) : ℂ) + 1) := by
    rw [← prod_range_add_eq_poch]; exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  have hden_poch : (ascPochhammer ℂ n).eval (((m + n : ℕ) : ℂ) + 1) *
      (ascPochhammer ℂ (m + n)).eval 1 =
      (ascPochhammer ℂ (m + n)).eval ((n : ℂ) + 1) * (ascPochhammer ℂ n).eval 1 := by
    have h1 := factorial_mul_ascPochhammer ℂ (m + n) n
    have h2 := factorial_mul_ascPochhammer ℂ n (m + n)
    rw [show (m + n) + n = n + (m + n) by omega] at h1
    simp only [← ascPochhammer_eval_one, Nat.cast_add] at h1 h2
    rw [hmn] at h1
    linear_combination h1 - h2
  have h1α : ((1 - α : ℝ) : ℂ) = 1 - (α : ℂ) := by push_cast; rfl
  have hne1 : (ascPochhammer ℂ (2 * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)) ≠ 0 := by
    rw [show (3 / 2 : ℂ) - 2 * (n : ℂ) = (1 / 2 : ℂ) + (((1 - 2 * (n : ℤ) : ℤ)) : ℂ) by
      push_cast; ring]
    exact pochC_eval_half_sub_ne_zero _ _
  have hne2 : (ascPochhammer ℂ (m + n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)) ≠ 0 := by
    rw [show (3 / 2 : ℂ) - 2 * (n : ℂ) = (1 / 2 : ℂ) + (((1 - 2 * (n : ℤ) : ℤ)) : ℂ) by
      push_cast; ring]
    exact pochC_eval_half_sub_ne_zero _ _
  have hne_1b : (ascPochhammer ℂ n).eval 1 ≠ 0 := by
    simpa using pochC_eval_pos_ne_zero zero_lt_one n
  have hne_n1 : (ascPochhammer ℂ (m + n)).eval ((n : ℂ) + 1) ≠ 0 := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl]
    exact pochC_eval_pos_ne_zero (by positivity) (m + n)
  rw [hprod_den]; push_cast
  rw [← hmn] at hden_poch
  have hp1_eq : (((ascPochhammer ℝ (m + n)).eval 1 : ℝ) : ℂ) =
      (ascPochhammer ℂ (m + n)).eval 1 := by
    rw [← Complex.ofReal_one, ← pochC_ofReal (m + n) 1]
  rw [← pochC_ofReal (m + n) α, ← pochC_ofReal (m + n) (1 - α), hp1_eq, h1α]
  set Pnum := ∏ j ∈ Finset.range (2 * n - 1), ((m : ℂ) + 3 / 2 - (n : ℂ) + (j : ℂ))
  have hhalf_eq : (1 / 2 : ℂ) * Pnum *
      (ascPochhammer ℂ (m + n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)) =
      (ascPochhammer ℂ (2 * n)).eval ((3 / 2 : ℂ) - 2 * (n : ℂ)) *
        (ascPochhammer ℂ (m + n)).eval (1 / 2) :=
    ratF_mul_betaPair_natCast_half hn m
  rw [show (1 / 2 : ℂ) * ((ascPochhammer ℂ n).eval 1 ^ 2 /
      (ascPochhammer ℂ (2 * n)).eval (3 / 2 - 2 * (n : ℂ))) *
      (Pnum / (ascPochhammer ℂ n).eval ((m : ℂ) + (n : ℂ) + 1) ^ 2) *
      ((ascPochhammer ℂ (m + n)).eval (α : ℂ) * (ascPochhammer ℂ (m + n)).eval (1 - (α : ℂ)) /
        (ascPochhammer ℂ (m + n)).eval 1 ^ 2) =
      (((1 / 2 : ℂ) * Pnum) * (ascPochhammer ℂ n).eval 1 ^ 2 *
        (ascPochhammer ℂ (m + n)).eval (α : ℂ) * (ascPochhammer ℂ (m + n)).eval (1 - (α : ℂ))) /
        ((ascPochhammer ℂ (2 * n)).eval (3 / 2 - 2 * (n : ℂ)) *
          ((ascPochhammer ℂ n).eval ((m : ℂ) + (n : ℂ) + 1) *
            (ascPochhammer ℂ (m + n)).eval 1) ^ 2) by ring,
    show ((ascPochhammer ℂ n).eval ((m : ℂ) + (n : ℂ) + 1) * (ascPochhammer ℂ (m + n)).eval 1) ^ 2 =
      ((ascPochhammer ℂ (m + n)).eval ((n : ℂ) + 1) * (ascPochhammer ℂ n).eval 1) ^ 2 by
      rw [hden_poch],
    div_eq_div_iff (mul_ne_zero hne1 (pow_ne_zero 2 (mul_ne_zero hne_n1 hne_1b)))
      (mul_ne_zero hne2 (pow_ne_zero 2 hne_n1))]
  linear_combination (ascPochhammer ℂ n).eval 1 ^ 2 *
    (ascPochhammer ℂ (m + n)).eval (α : ℂ) * (ascPochhammer ℂ (m + n)).eval (1 - (α : ℂ)) *
    (ascPochhammer ℂ (m + n)).eval ((n : ℂ) + 1) ^ 2 * hhalf_eq

private lemma ratG_eq_mul_ratF {n : ℕ} (hn : 1 ≤ n) (k : ℂ) :
    ratG n k = ((k - (n : ℂ) + 1 / 2) / (k + 2 * (n : ℂ) + 1) ^ 2) * ratF n k := by
  have h2n : 2 * n = 1 + (2 * n - 1) := by omega
  rw [ratG, ratF]; nth_rw 1 [h2n]
  rw [Finset.prod_range_add, Finset.prod_range_one, Finset.prod_range_succ]
  have hnum : ∏ x ∈ Finset.range (2 * n - 1),
        (k + 1 / 2 - (n : ℂ) + ((1 + x : ℕ) : ℂ)) =
      ∏ j ∈ Finset.range (2 * n - 1), (k + 3 / 2 - (n : ℂ) + (j : ℂ)) :=
    Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
  rw [hnum, show k + (n : ℂ) + 1 + (n : ℂ) = k + 2 * (n : ℂ) + 1 by ring]
  simp only [Nat.cast_zero, add_zero, div_eq_mul_inv, mul_pow, mul_inv]
  ring

/-- Common rational factorization of `ratF n k * betaPair`, `ratF (n+1) k * betaPair`,
`ratG n k * betaPair`, and `ratG n (k+1) * betaPair` on `{0 ≤ k.re}`. -/
theorem ratF_beta_wz_common {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) {k : ℂ} (hk : 0 ≤ k.re) :
    ∃ C : ℂ,
      ratF n k * betaPair α (k + (n : ℂ)) = C / (k + (n : ℂ) + 1) ^ 2 ∧
      ratF (n + 1) k * betaPair α (k + ((n + 1 : ℕ) : ℂ)) =
        C * ((k + 1 / 2 - (n : ℂ)) * (k + (n : ℂ) + 1 / 2) *
          (k + (n : ℂ) + (α : ℂ)) * (k + (n : ℂ) + ((1 - α : ℝ) : ℂ))) /
          ((k + (n : ℂ) + 1) ^ 2 * (k + 2 * (n : ℂ) + 1) ^ 2 * (k + 2 * (n : ℂ) + 2) ^ 2) ∧
      ratG n k * betaPair α (k + (n : ℂ)) =
        C * (k + 1 / 2 - (n : ℂ)) /
          ((k + (n : ℂ) + 1) ^ 2 * (k + 2 * (n : ℂ) + 1) ^ 2) ∧
      ratG n (k + 1) * betaPair α (k + 1 + (n : ℂ)) =
        C * ((k + (n : ℂ) + 1 / 2) *
          (k + (n : ℂ) + (α : ℂ)) * (k + (n : ℂ) + ((1 - α : ℝ) : ℂ))) /
          ((k + (n : ℂ) + 1) ^ 2 * (k + 2 * (n : ℂ) + 1) ^ 2 * (k + 2 * (n : ℂ) + 2) ^ 2) := by
  have hbeta := betaPair_add_one hα0 hα1 (show 0 ≤ (k + (n : ℂ)).re by
    simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  let Pnum := ∏ j ∈ Finset.range (2 * n - 1), (k + (3 / 2 : ℂ) - (n : ℂ) + (j : ℂ))
  let Pden := ∏ i ∈ Finset.range (n - 1), (k + (n : ℂ) + 2 + (i : ℂ))
  let C := (Pnum / Pden ^ 2) * betaPair α (k + (n : ℂ))
  have hden_n : ∏ i ∈ Finset.range n, (k + (n : ℂ) + 1 + (i : ℂ)) = (k + (n : ℂ) + 1) * Pden := by
    have hn1 : n = 1 + (n - 1) := by omega
    nth_rw 1 [hn1]; rw [Finset.prod_range_add, Finset.prod_range_one]
    simp only [Nat.cast_zero, add_zero]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  have hden_n1 : ∏ i ∈ Finset.range (n + 1), (k + ((n + 1 : ℕ) : ℂ) + 1 + (i : ℂ)) =
      Pden * (k + 2 * (n : ℂ) + 1) * (k + 2 * (n : ℂ) + 2) := by
    have hn1 : n + 1 = (n - 1) + 1 + 1 := by omega
    nth_rw 1 [hn1]; rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hP : ∏ x ∈ Finset.range (n - 1), (k + ((n + 1 : ℕ) : ℂ) + 1 + (x : ℂ)) = Pden :=
      Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    have hsub : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := natCast_sub_one hn
    rw [hP]; push_cast; rw [hsub]; ring
  have hnum_n1 :
      ∏ j ∈ Finset.range (2 * (n + 1) - 1), (k + (3 / 2 : ℂ) - ((n + 1 : ℕ) : ℂ) + (j : ℂ)) =
        (k + 1 / 2 - (n : ℂ)) * Pnum * (k + (n : ℂ) + 1 / 2) := by
    rw [show 2 * (n + 1) - 1 = (1 + (2 * n - 1)) + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_add, Finset.prod_range_one]
    have hmid : ∏ x ∈ Finset.range (2 * n - 1),
          (k + (3 / 2 : ℂ) - ((n + 1 : ℕ) : ℂ) + ((1 + x : ℕ) : ℂ)) = Pnum :=
      Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    have hlast : k + (3 / 2 : ℂ) - ((n + 1 : ℕ) : ℂ) + ((1 + (2 * n - 1) : ℕ) : ℂ) =
        k + (n : ℂ) + 1 / 2 := by
      rw [show 1 + (2 * n - 1) = 2 * n by omega]; push_cast; ring
    rw [hmid, hlast]; push_cast; ring
  have hden_G1 : ∏ i ∈ Finset.range (n + 1), (k + 1 + (n : ℂ) + 1 + (i : ℂ)) =
      Pden * (k + 2 * (n : ℂ) + 1) * (k + 2 * (n : ℂ) + 2) := by
    rw [← hden_n1]; exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  have hnum_G1 : ∏ j ∈ Finset.range (2 * n), (k + 1 + (1 / 2 : ℂ) - (n : ℂ) + (j : ℂ)) =
      Pnum * (k + (n : ℂ) + 1 / 2) := by
    rw [show 2 * n = (2 * n - 1) + 1 by omega, Finset.prod_range_succ]
    have hmid : ∏ x ∈ Finset.range (2 * n - 1),
          (k + 1 + (1 / 2 : ℂ) - (n : ℂ) + (x : ℂ)) = Pnum :=
      Finset.prod_congr rfl fun j _ ↦ by ring
    have hc : ((2 * n - 1 : ℕ) : ℂ) = 2 * (n : ℂ) - 1 := by
      have h' : ((2 * n - 1 : ℕ) : ℂ) + 1 = 2 * (n : ℂ) := by
        exact_mod_cast (by omega : (2 * n - 1) + 1 = 2 * n)
      linear_combination h'
    rw [hmid, hc]; ring
  have hFn : ratF n k * betaPair α (k + (n : ℂ)) = C / (k + (n : ℂ) + 1) ^ 2 := by
    dsimp only [C]; rw [ratF, hden_n]
    change Pnum / ((k + (n : ℂ) + 1) * Pden) ^ 2 * betaPair α (k + (n : ℂ)) =
      Pnum / Pden ^ 2 * betaPair α (k + (n : ℂ)) / (k + (n : ℂ) + 1) ^ 2
    simp only [div_eq_mul_inv, mul_pow, mul_inv]; ring
  refine ⟨C, hFn, ?_, ?_, ?_⟩
  · dsimp only [C]; rw [ratF, hnum_n1, hden_n1,
      show k + ((n + 1 : ℕ) : ℂ) = k + (n : ℂ) + 1 by push_cast; ring, hbeta]
    simp only [div_eq_mul_inv, mul_pow, mul_inv]; ring
  · rw [ratG_eq_mul_ratF hn k, mul_assoc, hFn]
    simp only [div_eq_mul_inv, mul_inv]; ring
  · dsimp only [C]; rw [ratG, hnum_G1, hden_G1,
      show k + 1 + (n : ℂ) = k + (n : ℂ) + 1 by ring, hbeta]
    simp only [div_eq_mul_inv, mul_pow, mul_inv]; ring

private lemma norm_add_real_le_of_re_nonneg {k : ℂ} (hk : 0 ≤ k.re) {a b : ℝ}
    (ha : |a| ≤ b) : ‖k + (a : ℂ)‖ ≤ ‖k + (b : ℂ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  have hba : 0 ≤ b - a := sub_nonneg.mpr (le_trans (le_abs_self a) ha)
  have hba2 : 0 ≤ b + a := by linarith [neg_le_abs a]
  nlinarith

private lemma norm_ratG_le_inv_sq {n : ℕ} {k : ℂ} (hk : 0 ≤ k.re) :
    ‖ratG n k‖ ≤ 1 / ‖k + 2 * (n : ℂ) + 1‖ ^ 2 := by
  rw [ratG, norm_div, norm_pow, Finset.prod_range_succ, norm_mul, norm_prod, norm_prod]
  have hsplit : ∏ j ∈ Finset.range (2 * n), ‖k + (1 / 2 : ℂ) - (n : ℂ) + (j : ℂ)‖ =
      (∏ i ∈ Finset.range n, ‖k + (1 / 2 : ℂ) - (n : ℂ) + (i : ℂ)‖) *
        (∏ i ∈ Finset.range n, ‖k + (1 / 2 : ℂ) - (n : ℂ) + ((n + i : ℕ) : ℂ)‖) := by
    rw [show 2 * n = n + n by omega, Finset.prod_range_add]
  have hle1 : ∏ i ∈ Finset.range n, ‖k + (1 / 2 : ℂ) - (n : ℂ) + (i : ℂ)‖ ≤
      ∏ i ∈ Finset.range n, ‖k + (n : ℂ) + 1 + (i : ℂ)‖ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
    rw [show k + (1 / 2 : ℂ) - (n : ℂ) + (i : ℂ) = k + (((1 / 2 - (n : ℝ) + (i : ℝ)) : ℝ) : ℂ)
        by push_cast; ring,
      show k + (n : ℂ) + 1 + (i : ℂ) = k + ((((n : ℝ) + 1 + (i : ℝ)) : ℝ) : ℂ) by push_cast; ring]
    refine norm_add_real_le_of_re_nonneg hk ?_
    have hiR : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  have hle2 : ∏ i ∈ Finset.range n, ‖k + (1 / 2 : ℂ) - (n : ℂ) + ((n + i : ℕ) : ℂ)‖ ≤
      ∏ i ∈ Finset.range n, ‖k + (n : ℂ) + 1 + (i : ℂ)‖ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    rw [show k + (1 / 2 : ℂ) - (n : ℂ) + ((n + i : ℕ) : ℂ) =
        k + ((((1 / 2 + (i : ℝ)) : ℝ)) : ℂ) by push_cast; ring,
      show k + (n : ℂ) + 1 + (i : ℂ) = k + ((((n : ℝ) + 1 + (i : ℝ)) : ℝ) : ℂ) by push_cast; ring]
    refine norm_add_real_le_of_re_nonneg hk ?_
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) i]
  have hnum_le : ∏ j ∈ Finset.range (2 * n), ‖k + (1 / 2 : ℂ) - (n : ℂ) + (j : ℂ)‖ ≤
      (∏ i ∈ Finset.range n, ‖k + (n : ℂ) + 1 + (i : ℂ)‖) ^ 2 := by
    rw [hsplit, sq]; exact mul_le_mul hle1 hle2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hlast : ‖k + (n : ℂ) + 1 + (n : ℂ)‖ = ‖k + 2 * (n : ℂ) + 1‖ := by congr 1; ring
  have hden1 : 0 < ∏ x ∈ Finset.range n, ‖k + (n : ℂ) + 1 + (x : ℂ)‖ :=
    Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr fun h ↦ by
      have := congrArg Complex.re h; simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) i]
  have hden2 : 0 < ‖k + 2 * (n : ℂ) + 1‖ ^ 2 := by
    rw [← hlast]; exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [mul_pow, hlast, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hden1) hden2) hden2, one_mul]
  exact mul_le_mul_of_nonneg_right hnum_le (sq_nonneg _)

private lemma norm_pow_div_shift_sq_le {n d : ℕ} (hd : d ≤ 3) {k : ℂ} (hk : 0 ≤ k.re) :
    ‖k‖ ^ d / ‖k + 2 * (n : ℂ) + 1‖ ^ 2 ≤ 1 + ‖k‖ := by
  have hk_le : ‖k‖ ≤ ‖k + 2 * (n : ℂ) + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.one_re, Complex.one_im,
      add_zero, Complex.mul_im]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h1_le : 1 ≤ ‖k + 2 * (n : ℂ) + 1‖ :=
    (show (1 : ℝ) ≤ (k + 2 * (n : ℂ) + 1).re by simp; linarith [Nat.cast_nonneg (α := ℝ) n]).trans
      (Complex.re_le_norm _)
  rw [div_le_iff₀ (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one h1_le))]
  rcases Nat.lt_or_ge 2 d with hd3 | hd2
  · obtain rfl : d = 3 := by omega
    calc
      ‖k‖ ^ 3 = ‖k‖ * ‖k‖ * ‖k‖ := by ring
      _ ≤ ‖k‖ * ‖k + 2 * (n : ℂ) + 1‖ * ‖k + 2 * (n : ℂ) + 1‖ := by gcongr
      _ ≤ (1 + ‖k‖) * ‖k + 2 * (n : ℂ) + 1‖ ^ 2 := by nlinarith [sq_nonneg ‖k + 2 * (n : ℂ) + 1‖]
  · calc
      ‖k‖ ^ d ≤ ‖k + 2 * (n : ℂ) + 1‖ ^ d := pow_le_pow_left₀ (norm_nonneg _) hk_le d
      _ ≤ ‖k + 2 * (n : ℂ) + 1‖ ^ 2 := pow_le_pow_right₀ h1_le hd2
      _ ≤ (1 + ‖k‖) * ‖k + 2 * (n : ℂ) + 1‖ ^ 2 := by
            nlinarith [norm_nonneg k, sq_nonneg ‖k + 2 * (n : ℂ) + 1‖]

/-- Linear-growth bound in `‖k‖` for a cubic polynomial times `ratG n k` on `{0 ≤ k.re}`. -/
theorem norm_cubic_poly_mul_ratG_le {n : ℕ} {k : ℂ} (hk : 0 ≤ k.re)
    {Q0 Q1 Q2 Q3 : ℂ} {B0 B1 B2 B3 : ℝ}
    (h0 : ‖Q0‖ ≤ B0) (h1 : ‖Q1‖ ≤ B1) (h2 : ‖Q2‖ ≤ B2) (h3 : ‖Q3‖ ≤ B3) :
    ‖(Q0 + Q1 * k + Q2 * k ^ 2 + Q3 * k ^ 3) * ratG n k‖ ≤ (B0 + B1 + B2 + B3) * (1 + ‖k‖) := by
  have hrg := norm_ratG_le_inv_sq (n := n) hk
  have hb0 : ‖ratG n k‖ ≤ 1 + ‖k‖ := by
    simpa [pow_zero] using hrg.trans (norm_pow_div_shift_sq_le (n := n) (d := 0) (by norm_num) hk)
  have hb1 : ‖k‖ * ‖ratG n k‖ ≤ 1 + ‖k‖ := by
    have hd := norm_pow_div_shift_sq_le (n := n) (d := 1) (by norm_num) hk
    rw [pow_one, div_eq_mul_one_div] at hd
    exact (mul_le_mul_of_nonneg_left hrg (norm_nonneg _)).trans hd
  have hb2 : ‖k‖ ^ 2 * ‖ratG n k‖ ≤ 1 + ‖k‖ := by
    have hd := norm_pow_div_shift_sq_le (n := n) (d := 2) (by norm_num) hk
    rw [div_eq_mul_one_div] at hd
    exact (mul_le_mul_of_nonneg_left hrg (sq_nonneg _)).trans hd
  have hb3 : ‖k‖ ^ 3 * ‖ratG n k‖ ≤ 1 + ‖k‖ := by
    have hd := norm_pow_div_shift_sq_le (n := n) (d := 3) (by norm_num) hk
    rw [div_eq_mul_one_div] at hd
    exact (mul_le_mul_of_nonneg_left hrg (pow_nonneg (norm_nonneg _) 3)).trans hd
  rw [show (Q0 + Q1 * k + Q2 * k ^ 2 + Q3 * k ^ 3) * ratG n k =
      Q0 * ratG n k + Q1 * (k * ratG n k) + Q2 * (k ^ 2 * ratG n k) + Q3 * (k ^ 3 * ratG n k) by
        ring]
  have t1 : ‖Q0 * ratG n k + Q1 * (k * ratG n k)‖ ≤
      ‖Q0‖ * ‖ratG n k‖ + ‖Q1‖ * (‖k‖ * ‖ratG n k‖) := by
    simpa using norm_add_le (Q0 * ratG n k) (Q1 * (k * ratG n k))
  have t2 : ‖Q0 * ratG n k + Q1 * (k * ratG n k) + Q2 * (k ^ 2 * ratG n k)‖ ≤
      ‖Q0‖ * ‖ratG n k‖ + ‖Q1‖ * (‖k‖ * ‖ratG n k‖) + ‖Q2‖ * (‖k‖ ^ 2 * ‖ratG n k‖) :=
    (norm_add_le _ _).trans (add_le_add t1 (by simp [norm_pow]))
  have htri : ‖Q0 * ratG n k + Q1 * (k * ratG n k) + Q2 * (k ^ 2 * ratG n k) +
        Q3 * (k ^ 3 * ratG n k)‖ ≤
      ‖Q0‖ * ‖ratG n k‖ + ‖Q1‖ * (‖k‖ * ‖ratG n k‖) + ‖Q2‖ * (‖k‖ ^ 2 * ‖ratG n k‖) +
        ‖Q3‖ * (‖k‖ ^ 3 * ‖ratG n k‖) :=
    (norm_add_le _ _).trans (add_le_add t2 (by simp [norm_pow]))
  have hB0 : 0 ≤ B0 := (norm_nonneg _).trans h0
  have hB1 : 0 ≤ B1 := (norm_nonneg _).trans h1
  have hB2 : 0 ≤ B2 := (norm_nonneg _).trans h2
  have hB3 : 0 ≤ B3 := (norm_nonneg _).trans h3
  calc
    _ ≤ ‖Q0‖ * ‖ratG n k‖ + ‖Q1‖ * (‖k‖ * ‖ratG n k‖) + ‖Q2‖ * (‖k‖ ^ 2 * ‖ratG n k‖) +
          ‖Q3‖ * (‖k‖ ^ 3 * ‖ratG n k‖) := htri
    _ ≤ B0 * (1 + ‖k‖) + B1 * (1 + ‖k‖) + B2 * (1 + ‖k‖) + B3 * (1 + ‖k‖) :=
          add_le_add (add_le_add (add_le_add
            (mul_le_mul h0 hb0 (norm_nonneg _) hB0)
            (mul_le_mul h1 hb1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB1))
            (mul_le_mul h2 hb2 (mul_nonneg (sq_nonneg _) (norm_nonneg _)) hB2))
            (mul_le_mul h3 hb3 (mul_nonneg (pow_nonneg (norm_nonneg _) 3) (norm_nonneg _)) hB3)
    _ = (B0 + B1 + B2 + B3) * (1 + ‖k‖) := by ring

/-- Degree-`d` polynomial bound in `n` for degree-6 polynomials in `n : ℕ`. -/
theorem norm_nat_poly_le {c0 c1 c2 c3 c4 c5 c6 B : ℝ} {d : ℕ} (hd4 : 4 ≤ d)
    (hd5 : c5 = 0 ∨ 5 ≤ d) (hd6 : c6 = 0 ∨ 6 ≤ d)
    (hc : |c0| + |c1| + |c2| + |c3| + |c4| + |c5| + |c6| ≤ B) (n : ℕ) :
    ‖((c0 : ℂ) + (c1 : ℂ) * (n : ℂ) + (c2 : ℂ) * (n : ℂ) ^ 2 + (c3 : ℂ) * (n : ℂ) ^ 3 +
        (c4 : ℂ) * (n : ℂ) ^ 4 + (c5 : ℂ) * (n : ℂ) ^ 5 + (c6 : ℂ) * (n : ℂ) ^ 6)‖ ≤
      B * ((n + 1 : ℕ) : ℝ) ^ d := by
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hp : ∀ j : ℕ, j ≤ d → (n : ℝ) ^ j ≤ ((n + 1 : ℕ) : ℝ) ^ d := fun j hj ↦
    (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le j).trans (pow_le_pow_right₀ hn1 hj)
  have hreal : ((c0 : ℂ) + (c1 : ℂ) * (n : ℂ) + (c2 : ℂ) * (n : ℂ) ^ 2 +
      (c3 : ℂ) * (n : ℂ) ^ 3 + (c4 : ℂ) * (n : ℂ) ^ 4 + (c5 : ℂ) * (n : ℂ) ^ 5 +
      (c6 : ℂ) * (n : ℂ) ^ 6) =
      (((c0 + c1 * (n : ℝ) + c2 * (n : ℝ) ^ 2 + c3 * (n : ℝ) ^ 3 + c4 * (n : ℝ) ^ 4 +
        c5 * (n : ℝ) ^ 5 + c6 * (n : ℝ) ^ 6 : ℝ)) : ℂ) := by push_cast; ring
  rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  have habs : |c0 + c1 * (n : ℝ) + c2 * (n : ℝ) ^ 2 + c3 * (n : ℝ) ^ 3 + c4 * (n : ℝ) ^ 4 +
      c5 * (n : ℝ) ^ 5 + c6 * (n : ℝ) ^ 6| ≤
      |c0| + |c1| * (n : ℝ) + |c2| * (n : ℝ) ^ 2 + |c3| * (n : ℝ) ^ 3 + |c4| * (n : ℝ) ^ 4 +
      |c5| * (n : ℝ) ^ 5 + |c6| * (n : ℝ) ^ 6 := by
    have hnn : ∀ j : ℕ, |((n : ℝ) ^ j)| = (n : ℝ) ^ j := fun j ↦ abs_of_nonneg (by positivity)
    have hstep :=
      (abs_add_le (c0 + c1 * (n : ℝ) + c2 * (n : ℝ) ^ 2 + c3 * (n : ℝ) ^ 3 +
          c4 * (n : ℝ) ^ 4 + c5 * (n : ℝ) ^ 5) (c6 * (n : ℝ) ^ 6)).trans
        (add_le_add
          ((abs_add_le (c0 + c1 * (n : ℝ) + c2 * (n : ℝ) ^ 2 + c3 * (n : ℝ) ^ 3 +
              c4 * (n : ℝ) ^ 4) (c5 * (n : ℝ) ^ 5)).trans
            (add_le_add
              ((abs_add_le (c0 + c1 * (n : ℝ) + c2 * (n : ℝ) ^ 2 + c3 * (n : ℝ) ^ 3)
                  (c4 * (n : ℝ) ^ 4)).trans
                (add_le_add
                  ((abs_add_le (c0 + c1 * (n : ℝ) + c2 * (n : ℝ) ^ 2) (c3 * (n : ℝ) ^ 3)).trans
                    (add_le_add
                      ((abs_add_le (c0 + c1 * (n : ℝ)) (c2 * (n : ℝ) ^ 2)).trans
                        (add_le_add (abs_add_le c0 (c1 * (n : ℝ))) le_rfl))
                      le_rfl))
                  le_rfl))
              le_rfl))
          le_rfl)
    simpa only [abs_mul, hnn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hstep
  refine habs.trans ?_
  have hterm5 : |c5| * (n : ℝ) ^ 5 ≤ |c5| * ((n + 1 : ℕ) : ℝ) ^ d := by
    rcases hd5 with rfl | hd5'
    · simp
    · exact mul_le_mul_of_nonneg_left (hp 5 hd5') (abs_nonneg _)
  have hterm6 : |c6| * (n : ℝ) ^ 6 ≤ |c6| * ((n + 1 : ℕ) : ℝ) ^ d := by
    rcases hd6 with rfl | hd6'
    · simp
    · exact mul_le_mul_of_nonneg_left (hp 6 hd6') (abs_nonneg _)
  calc
    |c0| + |c1| * (n : ℝ) + |c2| * (n : ℝ) ^ 2 + |c3| * (n : ℝ) ^ 3 + |c4| * (n : ℝ) ^ 4 +
        |c5| * (n : ℝ) ^ 5 + |c6| * (n : ℝ) ^ 6
        ≤ |c0| * ((n + 1 : ℕ) : ℝ) ^ d + |c1| * ((n + 1 : ℕ) : ℝ) ^ d +
          |c2| * ((n + 1 : ℕ) : ℝ) ^ d + |c3| * ((n + 1 : ℕ) : ℝ) ^ d +
          |c4| * ((n + 1 : ℕ) : ℝ) ^ d + |c5| * ((n + 1 : ℕ) : ℝ) ^ d +
          |c6| * ((n + 1 : ℕ) : ℝ) ^ d := by
            refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_)
              ?_) ?_) hterm5) hterm6
            · exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hn1)
            · exact mul_le_mul_of_nonneg_left (by simpa [pow_one] using hp 1 (by omega))
                (abs_nonneg _)
            · exact mul_le_mul_of_nonneg_left (hp 2 (by omega)) (abs_nonneg _)
            · exact mul_le_mul_of_nonneg_left (hp 3 (by omega)) (abs_nonneg _)
            · exact mul_le_mul_of_nonneg_left (hp 4 hd4) (abs_nonneg _)
    _ = (|c0| + |c1| + |c2| + |c3| + |c4| + |c5| + |c6|) * ((n + 1 : ℕ) : ℝ) ^ d := by ring
    _ ≤ B * ((n + 1 : ℕ) : ℝ) ^ d := mul_le_mul_of_nonneg_right hc (by positivity)

/-- Uniform bound `‖ratF n k‖ ≤ 1 / (n + 1)` on `{0 ≤ k.re}` for `1 ≤ n`. -/
theorem norm_ratF_le_inv_shift {n : ℕ} (hn : 1 ≤ n) {k : ℂ} (hk : 0 ≤ k.re) :
    ‖ratF n k‖ ≤ 1 / ((n : ℝ) + 1) := by
  rw [ratF, norm_div, norm_pow, norm_prod, norm_prod]
  have hnum_split :
      ∏ j ∈ Finset.range (2 * n - 1), ‖k + (3 / 2 : ℂ) - (n : ℂ) + (j : ℂ)‖ =
        (∏ j ∈ Finset.range (n - 1), ‖k + (3 / 2 : ℂ) - (n : ℂ) + (j : ℂ)‖) *
          (∏ j ∈ Finset.range n, ‖k + (3 / 2 : ℂ) - (n : ℂ) + (((n - 1) + j : ℕ) : ℂ)‖) := by
    rw [show 2 * n - 1 = (n - 1) + n by omega, Finset.prod_range_add]
  have hn1R : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h' : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    linarith
  have hle1 : ∏ j ∈ Finset.range (n - 1), ‖k + (3 / 2 : ℂ) - (n : ℂ) + (j : ℂ)‖ ≤
      ∏ i ∈ Finset.range (n - 1), ‖k + (n : ℂ) + 1 + (i : ℂ)‖ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
    rw [show k + (3 / 2 : ℂ) - (n : ℂ) + (j : ℂ) = k + (((3 / 2 - (n : ℝ) + (j : ℝ)) : ℝ) : ℂ)
        by push_cast; ring,
      show k + (n : ℂ) + 1 + (j : ℂ) = k + ((((n : ℝ) + 1 + (j : ℝ)) : ℝ) : ℂ) by push_cast; ring]
    refine norm_add_real_le_of_re_nonneg hk ?_
    have hjR : (j : ℝ) + 1 ≤ (n : ℝ) - 1 := by
      have : (j : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
      linarith
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  have hle2 : ∏ j ∈ Finset.range n, ‖k + (3 / 2 : ℂ) - (n : ℂ) + (((n - 1) + j : ℕ) : ℂ)‖ ≤
      ∏ i ∈ Finset.range n, ‖k + (n : ℂ) + 1 + (i : ℂ)‖ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    rw [show k + (3 / 2 : ℂ) - (n : ℂ) + (((n - 1) + j : ℕ) : ℂ) =
        k + ((((1 / 2 + (j : ℝ)) : ℝ)) : ℂ) by
          rw [Nat.cast_add, natCast_sub_one hn]; push_cast; ring,
      show k + (n : ℂ) + 1 + (j : ℂ) = k + ((((n : ℝ) + 1 + (j : ℝ)) : ℝ) : ℂ) by push_cast; ring]
    refine norm_add_real_le_of_re_nonneg hk ?_
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
  have hden_split : ∏ i ∈ Finset.range n, ‖k + (n : ℂ) + 1 + (i : ℂ)‖ =
      (∏ i ∈ Finset.range (n - 1), ‖k + (n : ℂ) + 1 + (i : ℂ)‖) *
        ‖k + (n : ℂ) + 1 + (((n - 1 : ℕ) : ℂ))‖ := by
    have hn1 : n = (n - 1) + 1 := by omega
    nth_rw 1 [hn1]; rw [Finset.prod_range_succ]
  have hden_pos : 0 < ∏ i ∈ Finset.range n, ‖k + (n : ℂ) + 1 + (i : ℂ)‖ :=
    Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr fun h ↦ by
      have := congrArg Complex.re h; simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) i]
  have hlast_ge : (n : ℝ) + 1 ≤ ‖k + (n : ℂ) + 1 + (((n - 1 : ℕ) : ℂ))‖ :=
    (show (n : ℝ) + 1 ≤ (k + (n : ℂ) + 1 + (((n - 1 : ℕ) : ℂ))).re by
      simp; linarith [Nat.cast_nonneg (α := ℝ) (n - 1)]).trans (Complex.re_le_norm _)
  rw [div_le_div_iff₀ (sq_pos_of_pos hden_pos) (by positivity), one_mul, hnum_split]
  have hden_n0 : 0 ≤ ∏ i ∈ Finset.range (n - 1), ‖k + (n : ℂ) + 1 + (i : ℂ)‖ :=
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  calc
    (∏ j ∈ Finset.range (n - 1), ‖k + 3 / 2 - (n : ℂ) + (j : ℂ)‖) *
        (∏ j ∈ Finset.range n, ‖k + 3 / 2 - (n : ℂ) + ((n - 1 + j : ℕ) : ℂ)‖) * ((n : ℝ) + 1)
        ≤ (∏ i ∈ Finset.range (n - 1), ‖k + (n : ℂ) + 1 + (i : ℂ)‖) *
            (∏ i ∈ Finset.range n, ‖k + (n : ℂ) + 1 + (i : ℂ)‖) *
            ‖k + (n : ℂ) + 1 + (((n - 1 : ℕ) : ℂ))‖ :=
          mul_le_mul (mul_le_mul hle1 hle2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hden_n0)
            hlast_ge (by positivity) (mul_nonneg hden_n0 hden_pos.le)
    _ = (∏ i ∈ Finset.range n, ‖k + (n : ℂ) + 1 + (i : ℂ)‖) ^ 2 := by
          rw [sq]; conv_rhs => arg 1; rw [hden_split]
          ring

/-- Holomorphy of `k ↦ ratG n k * betaPair α (k + n)` on `{k : ℂ | 0 < k.re}`. -/
theorem differentiableOn_ratG_mul_betaPair {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    DifferentiableOn ℂ (fun k : ℂ ↦ ratG n k * betaPair α (k + (n : ℂ))) {k : ℂ | 0 < k.re} := by
  have hnum : DifferentiableOn ℂ
      (fun k : ℂ ↦ ∏ j ∈ Finset.range (2 * n), (k + (1 / 2 : ℂ) - (n : ℂ) + (j : ℂ)))
      {k : ℂ | 0 < k.re} := by
    induction (2 * n) with
    | zero => simp [differentiableOn_const]
    | succ r ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul (((differentiableOn_id.add_const (1 / 2 : ℂ)).sub_const (n : ℂ)).add_const _)
  have hden : DifferentiableOn ℂ
      (fun k : ℂ ↦ (∏ i ∈ Finset.range (n + 1), (k + (n : ℂ) + 1 + (i : ℂ))) ^ 2)
      {k : ℂ | 0 < k.re} := by
    refine DifferentiableOn.pow ?_ 2
    induction (n + 1) with
    | zero => simp [differentiableOn_const]
    | succ r ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul (((differentiableOn_id.add_const (n : ℂ)).add_const 1).add_const _)
  have hratG : DifferentiableOn ℂ (ratG n) {k : ℂ | 0 < k.re} :=
    hnum.div hden fun k hk ↦ pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
      have := congrArg Complex.re h0; simp at this
      have : 0 < k.re := hk; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) i])
  exact hratG.mul ((differentiableOn_betaPair hα0 hα1).comp
    (differentiableOn_id.add_const _) fun k hk ↦ by
      have : 0 < k.re := hk; change 0 < (k + (n : ℂ)).re; simp
      linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Continuity of `k ↦ ratG n k * betaPair α (k + n)` on `{k : ℂ | 0 ≤ k.re}`. -/
theorem continuousOn_ratG_mul_betaPair {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    ContinuousOn (fun k : ℂ ↦ ratG n k * betaPair α (k + (n : ℂ))) {k : ℂ | 0 ≤ k.re} := by
  have hnum : ContinuousOn
      (fun k : ℂ ↦ ∏ j ∈ Finset.range (2 * n), (k + (1 / 2 : ℂ) - (n : ℂ) + (j : ℂ)))
      {k : ℂ | 0 ≤ k.re} :=
    continuousOn_finsetProd _ fun j _ ↦
      ((continuousOn_id.add continuousOn_const).sub continuousOn_const).add continuousOn_const
  have hden : ContinuousOn
      (fun k : ℂ ↦ (∏ i ∈ Finset.range (n + 1), (k + (n : ℂ) + 1 + (i : ℂ))) ^ 2)
      {k : ℂ | 0 ≤ k.re} :=
    (continuousOn_finsetProd _ fun i _ ↦
      ((continuousOn_id.add continuousOn_const).add continuousOn_const).add
        continuousOn_const).pow 2
  have hratG : ContinuousOn (ratG n) {k : ℂ | 0 ≤ k.re} :=
    hnum.div hden fun k hk ↦ pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ by
      have := congrArg Complex.re h0; simp at this
      have : 0 ≤ k.re := hk; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) i])
  exact hratG.mul ((continuousOn_betaPair hα0 hα1).comp
    (continuousOn_id.add continuousOn_const) fun k hk ↦ by
      have : 0 ≤ k.re := hk; change 0 ≤ (k + (n : ℂ)).re; simp
      linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Holomorphy of a cubic polynomial times `ratG n k * betaPair α (k + n)` on `{0 < k.re}`. -/
theorem differentiableOn_ratG_cubic {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ)
    (s : ℂ) (Q0 Q1 Q2 Q3 : ℂ) :
    DifferentiableOn ℂ (fun k : ℂ ↦ s * (Q0 + Q1 * k + Q2 * k ^ 2 + Q3 * k ^ 3) *
        ratG n k * betaPair α (k + (n : ℂ))) {k : ℂ | 0 < k.re} := by
  have hpoly : DifferentiableOn ℂ (fun k : ℂ ↦ s * (Q0 + Q1 * k + Q2 * k ^ 2 + Q3 * k ^ 3))
      {k : ℂ | 0 < k.re} :=
    (differentiableOn_const _).mul ((((differentiableOn_const _).add ((differentiableOn_const _).mul
      differentiableOn_id)).add ((differentiableOn_const _).mul (differentiableOn_id.pow 2))).add
      ((differentiableOn_const _).mul (differentiableOn_id.pow 3)))
  exact (hpoly.mul (differentiableOn_ratG_mul_betaPair hα0 hα1 n)).congr fun k _ ↦ by
    change s * (Q0 + Q1 * k + Q2 * k ^ 2 + Q3 * k ^ 3) * ratG n k * betaPair α (k + (n : ℂ)) =
      (s * (Q0 + Q1 * k + Q2 * k ^ 2 + Q3 * k ^ 3)) * (ratG n k * betaPair α (k + (n : ℂ)))
    ring

/-- Continuity of a cubic polynomial times `ratG n k * betaPair α (k + n)` on `{0 ≤ k.re}`. -/
theorem continuousOn_ratG_cubic {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ)
    (s : ℂ) (Q0 Q1 Q2 Q3 : ℂ) :
    ContinuousOn (fun k : ℂ ↦ s * (Q0 + Q1 * k + Q2 * k ^ 2 + Q3 * k ^ 3) *
        ratG n k * betaPair α (k + (n : ℂ))) {k : ℂ | 0 ≤ k.re} := by
  have hpoly : ContinuousOn (fun k : ℂ ↦ s * (Q0 + Q1 * k + Q2 * k ^ 2 + Q3 * k ^ 3))
      {k : ℂ | 0 ≤ k.re} :=
    continuousOn_const.mul ((((continuousOn_const).add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul (continuousOn_id.pow 2))).add
      (continuousOn_const.mul (continuousOn_id.pow 3)))
  exact (hpoly.mul (continuousOn_ratG_mul_betaPair hα0 hα1 n)).congr fun k _ ↦ by
    change s * (Q0 + Q1 * k + Q2 * k ^ 2 + Q3 * k ^ 3) * ratG n k * betaPair α (k + (n : ℂ)) =
      (s * (Q0 + Q1 * k + Q2 * k ^ 2 + Q3 * k ^ 3)) * (ratG n k * betaPair α (k + (n : ℂ)))
    ring

/-- Vanishing `ratG n (1 / 2) = 0` for all `1 ≤ n`. -/
theorem ratG_succ_one_half_eq_zero {n : ℕ} (hn : 1 ≤ n) : ratG n (1 / 2) = 0 := by
  rw [ratG]
  have hzero : ∏ j ∈ Finset.range (2 * n),
      ((1 / 2 : ℂ) + (1 / 2 : ℂ) - (n : ℂ) + (j : ℂ)) = 0 :=
    Finset.prod_eq_zero (i := n - 1) (Finset.mem_range.mpr (by omega))
      (by rw [natCast_sub_one hn]; ring)
  rw [hzero, zero_div]

/-- Polynomial-to-exponential bound `(n + 1)^4 ≤ 64 · 2^n`. -/
theorem nat_pow_four_le (n : ℕ) : ((n + 1 : ℕ) : ℝ) ^ 4 ≤ 64 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases lt_or_ge n 5 with hn | hn
    · interval_cases n <;> norm_num
    · have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hstep : ((n + 2 : ℕ) : ℝ) ≤ (7 / 6 : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hratio : ((n + 2 : ℕ) : ℝ) ^ 4 ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 :=
        ((pow_le_pow_left₀ (by positivity) hstep 4).trans_eq (mul_pow _ _ 4)).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      calc
        ((n + 1 + 1 : ℕ) : ℝ) ^ 4 ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 := hratio
        _ ≤ 2 * (64 * (2 : ℝ) ^ n) := by gcongr
        _ = 64 * (2 : ℝ) ^ (n + 1) := by rw [pow_succ']; ring

/-- Polynomial-to-exponential bound `(n + 1)^6 ≤ 4096 · 2^n`. -/
theorem nat_pow_six_le (n : ℕ) : ((n + 1 : ℕ) : ℝ) ^ 6 ≤ 4096 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases lt_or_ge n 8 with hn | hn
    · interval_cases n <;> norm_num
    · have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h10 : ((n + 2 : ℕ) : ℝ) ≤ (10 / 9 : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hstep : ((n + 2 : ℕ) : ℝ) ^ 6 ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 6 :=
        ((pow_le_pow_left₀ (by positivity) h10 6).trans_eq (mul_pow _ _ 6)).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      calc
        ((n + 1 + 1 : ℕ) : ℝ) ^ 6 ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 6 := hstep
        _ ≤ 2 * (4096 * (2 : ℝ) ^ n) := by gcongr
        _ = 4096 * (2 : ℝ) ^ (n + 1) := by rw [pow_succ']; ring

private lemma nat_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ']
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast; linarith

/-- Shared linear-growth Carlson specialization and triangular WZ evaluation theorem. -/
theorem hasSum_campbell_kernel {F G : ℕ → ℂ → ℂ} {term : ℕ → ℝ} {L : ℝ}
    {MF MG : ℝ} (hMF : 0 ≤ MF) (hMG : 0 ≤ MG)
    (hWZ : ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → F (n + 1) k - F n k = G n (k + 1) - G n k)
    (hF0 : ∀ {k : ℂ}, 0 ≤ k.re → F 0 k = 0)
    (hF_bd : ∀ N : ℕ, 1 ≤ N → ∀ {k : ℂ}, 0 ≤ k.re → ‖F N k‖ ≤ MF * (1 / 32 : ℝ) ^ N)
    (hG_bd : ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re → ‖G n k‖ ≤ MG * (1 / 32 : ℝ) ^ n * (1 + ‖k‖))
    (hG_diff : ∀ n : ℕ, DifferentiableOn ℂ (G n) {k : ℂ | 0 < k.re})
    (hG_cont : ∀ n : ℕ, ContinuousOn (G n) {k : ℂ | 0 ≤ k.re})
    (hG_half : ∀ n : ℕ, G (n + 1) (1 / 2) = 0)
    (hG0 : G 0 (1 / 2) = (L : ℂ))
    (hdiag : ∀ n : ℕ,
      wzCompanionH (fun m k ↦ F m (k : ℂ)) (fun m k ↦ G m (k : ℂ)) n 0 = (term n : ℂ)) :
    HasSum term L := by
  let M : ℕ → ℝ := fun n ↦ MG * (1 / 32 : ℝ) ^ n
  have hM : Summable M :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left MG
  have hFinf : ∀ {k : ℂ}, 0 ≤ k.re → Tendsto (fun N : ℕ ↦ F N k) atTop (nhds 0) := fun {k} hk ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (g := fun N : ℕ ↦ MF * (1 / 32 : ℝ) ^ N) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hF_bd N hN hk)
      (by simpa using ((summable_geometric_of_lt_one (r := (1 / 32 : ℝ)) (by norm_num)
        (by norm_num)).tendsto_atTop_zero.const_mul MF))
  let S : ℂ → ℂ := fun k ↦ ∑' n : ℕ, G n k
  have hS_shift : ∀ {k : ℂ}, 0 ≤ k.re → S (k + 1) = S k := fun {k} hk ↦ by
    have hsum_k : Summable (fun n : ℕ ↦ G n k) :=
      Summable.of_norm_bounded (hM.mul_right _) fun n ↦ hG_bd n hk
    have hsum_k1 : Summable (fun n : ℕ ↦ G n (k + 1)) :=
      Summable.of_norm_bounded (hM.mul_right _) fun n ↦ hG_bd n (by simp; linarith)
    have htel : HasSum (fun n : ℕ ↦ F (n + 1) k - F n k) (0 - F 0 k) :=
      hasSum_iff_tendsto_nat_of_summable_norm
        ((hsum_k1.sub hsum_k).norm.congr fun n ↦ by rw [hWZ n hk]) |>.mpr <|
          ((hFinf hk).sub_const (F 0 k)).congr fun N ↦
            (Finset.sum_range_sub (fun n ↦ F n k) N).symm
    have htel' : HasSum (fun n : ℕ ↦ G n (k + 1) - G n k) 0 := by
      rw [hF0 hk, sub_zero] at htel
      exact htel.congr_fun fun n ↦ (hWZ n hk).symm
    exact sub_eq_zero.mp ((hsum_k1.hasSum.sub hsum_k.hasSum).unique htel')
  have hS_nat : ∀ n : ℕ, S (n : ℂ) = S 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hS_shift (by simp), ih]
  have hS_cont : ContinuousOn S {k : ℂ | 0 ≤ k.re} := by
    intro z hz
    let R : ℝ := ‖z‖ + 1
    let B : Set ℂ := Metric.ball (0 : ℂ) R
    have hz_mem : z ∈ B := by simp [B, R, Metric.mem_ball, dist_zero_right]
    have hB_unif : TendstoUniformlyOn (fun (s : Finset ℕ) (k : ℂ) ↦ ∑ n ∈ s, G n k) S atTop
        ({k : ℂ | 0 ≤ k.re} ∩ B) :=
      tendstoUniformlyOn_tsum (hM.mul_right (1 + R)) fun n k hk ↦
        (hG_bd n hk.1).trans (mul_le_mul_of_nonneg_left (by
          have hkR : ‖k‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hk.2
          linarith) (by positivity))
    have hB_cont : ContinuousOn S ({k : ℂ | 0 ≤ k.re} ∩ B) :=
      hB_unif.continuousOn (Eventually.of_forall fun s ↦
        (continuousOn_finsetSum s fun a _ ↦ hG_cont a).mono inter_subset_left).frequently
    exact (hB_cont z ⟨hz, hz_mem⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds hz_mem))
  have hS_diff : DifferentiableOn ℂ S {k : ℂ | 0 < k.re} := by
    intro z hz
    let R : ℝ := ‖z‖ + 1
    let U : Set ℂ := {k : ℂ | 0 < k.re} ∩ Metric.ball (0 : ℂ) R
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
    have hz_mem : z ∈ U := ⟨hz, by simp [R, Metric.mem_ball, dist_zero_right]⟩
    have hU_diff : DifferentiableOn ℂ S U :=
      Complex.differentiableOn_tsum_of_summable_norm (hM.mul_right (1 + R))
        (fun n ↦ (hG_diff n).mono inter_subset_left) hU_open fun n k hk ↦
          (hG_bd n (le_of_lt hk.1)).trans (mul_le_mul_of_nonneg_left (by
            have hkR : ‖k‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hk.2
            linarith) (by positivity))
    exact ((hU_diff z hz_mem).differentiableAt (hU_open.mem_nhds hz_mem)).differentiableWithinAt
  have hS_poly : ∃ (C : ℝ) (deg : ℕ), ∀ k : ℂ, 0 ≤ k.re → ‖S k‖ ≤ C * (1 + ‖k‖) ^ deg := by
    refine ⟨∑' n : ℕ, M n, 1, fun k hk ↦ ?_⟩
    simp only [pow_one]
    have hMk : Summable (fun n : ℕ ↦ M n * (1 + ‖k‖)) := hM.mul_right _
    have hns : Summable (fun n : ℕ ↦ ‖G n k‖) :=
      hMk.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hG_bd n hk
    exact (norm_tsum_le_tsum_norm hns).trans
      ((hns.tsum_le_tsum (fun n ↦ hG_bd n hk) hMk).trans_eq tsum_mul_right)
  have hEq : Set.EqOn S (fun _ ↦ S 0) {k : ℂ | 0 ≤ k.re} :=
    Complex.eqOn_of_polyGrowth_halfPlane_of_eq_shift (x₀ := 0) (N₀ := 0)
      hS_cont hS_diff hS_poly continuousOn_const (differentiableOn_const (S 0))
      ⟨‖S 0‖, 0, fun _ _ ↦ by simp⟩ fun n _ ↦ by simpa using hS_nat n
  have hG_sum : HasSum (fun n : ℕ ↦ G n ((0 : ℕ) : ℂ)) (L : ℂ) := by
    have hval : S (1 / 2) = G 0 (1 / 2) := by
      dsimp only [S]; rw [tsum_eq_single 0]
      intro n hn; cases n with | zero => exact absurd rfl hn | succ n => exact hG_half n
    rw [← hG0, ← hval, hEq (show 0 ≤ ((1 / 2 : ℂ)).re by norm_num), Nat.cast_zero]
    exact (Summable.of_norm_bounded (hM.mul_right _) fun n ↦ hG_bd n (by simp)).hasSum
  have hH_sum : Summable (fun n : ℕ ↦ wzCompanionH (fun m k ↦ F m (k : ℂ))
      (fun m k ↦ G m (k : ℂ)) n 0) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (r := (1 / 16 : ℝ))
      (by norm_num) (by norm_num)).mul_left (MF + MG)) fun n ↦ ?_
    have hF1 : ‖F (n + 1) (n : ℂ)‖ ≤ MF * (1 / 16 : ℝ) ^ n := by
      refine (hF_bd (n + 1) (by omega) (by simp)).trans ?_
      have h1 : (1 / 32 : ℝ) ^ (n + 1) ≤ (1 / 16 : ℝ) ^ n := by
        rw [pow_succ]
        exact (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
          (by norm_num) (by norm_num) (by positivity)).trans_eq (mul_one _)
      exact mul_le_mul_of_nonneg_left h1 hMF
    have hG1 : ‖G n (n : ℂ)‖ ≤ MG * (1 / 16 : ℝ) ^ n := by
      refine (hG_bd n (by simp)).trans ?_
      have h1 : 1 + ‖(n : ℂ)‖ ≤ (2 : ℝ) ^ n := by
        rw [Complex.norm_natCast, add_comm]; exact nat_add_one_le_two_pow n
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
        (by rw [mul_assoc, ← mul_pow]; norm_num)
    rw [wzCompanionH_def, add_zero]
    exact (norm_add_le _ _).trans (by linarith)
  have hF_row : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, F N (k : ℂ)) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (g := fun N : ℕ ↦ MF * (1 / 16 : ℝ) ^ N)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by linarith [nat_add_one_le_two_pow N]
      calc
        ‖∑ k ∈ Finset.range N, F N (k : ℂ)‖
            ≤ ∑ k ∈ Finset.range N, ‖F N (k : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, (MF * (1 / 32 : ℝ) ^ N) :=
              Finset.sum_le_sum fun k _ ↦ hF_bd N hN (by simp)
        _ = MF * ((N : ℝ) * (1 / 32 : ℝ) ^ N) := by simp; ring
        _ ≤ MF * ((2 : ℝ) ^ N * (1 / 32 : ℝ) ^ N) := by gcongr
        _ = MF * (1 / 16 : ℝ) ^ N := by rw [← mul_pow]; norm_num
    · simpa using ((summable_geometric_of_lt_one (r := (1 / 16 : ℝ)) (by norm_num)
        (by norm_num)).tendsto_atTop_zero.const_mul MF)
  have hHasSumC := hasSum_wzCompanionH_of_hasSum_G
    ((isWZPair_iff (fun m k ↦ F m (k : ℂ)) (fun m k ↦ G m (k : ℂ))).mpr
      fun n k ↦ by simpa [Nat.cast_add] using hWZ n (k := (k : ℂ)) (by simp))
    hG_sum hH_sum hF_row
  have hsum_term : Summable term :=
    Summable.of_norm_bounded hH_sum.norm fun n ↦ by rw [hdiag n, Complex.norm_real]
  rw [hsum_term.hasSum_iff_tendsto_nat]
  have hHasSumR := (Complex.continuous_re.tendsto _).comp hHasSumC.tendsto_sum_nat
  rw [Complex.ofReal_re] at hHasSumR
  refine hHasSumR.congr fun N ↦ ?_
  dsimp; simp_rw [hdiag]; rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Transfer of a WZ difference equation through scalar rescaling of `ekhadNormalizeF`. -/
theorem isWZPair_ekhadNormalize_of_scale {P1 P2 : ℕ → ℂ} {seed : ℕ → ℕ → ℂ}
    {F G : ℕ → ℕ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hp1 : ∀ m : ℕ, 1 ≤ m → P1 m ≠ 0) (hp2 : ∀ m : ℕ, 1 ≤ m → P2 m ≠ 0)
    (hF : ∀ j k : ℕ, 1 ≤ j → F j k = c * ekhadNormalizeF P1 P2 seed j k)
    (hwz : ∀ n k : ℕ, F (n + 1) k - F n k = G n (k + 1) - G n k)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ekhadNormalizeF P1 P2 seed (n + 1) k - ekhadNormalizeF P1 P2 seed n k =
      ekhadNormalizeG P1 P2 (fun m j ↦ c⁻¹ * G m j /
          ((-1 : ℂ) ^ (m + 1) * (∏ i ∈ Finset.Ico 1 m, P1 i / P2 i)) * P2 m) n (k + 1) -
        ekhadNormalizeG P1 P2 (fun m j ↦ c⁻¹ * G m j /
          ((-1 : ℂ) ^ (m + 1) * (∏ i ∈ Finset.Ico 1 m, P1 i / P2 i)) * P2 m) n k := by
  have hprod_ne : (∏ i ∈ Finset.Ico 1 n, P1 i / P2 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      div_ne_zero (hp1 i (Finset.mem_Ico.mp hi).1) (hp2 i (Finset.mem_Ico.mp hi).1)
  have hG : ∀ j : ℕ,
      ekhadNormalizeG P1 P2 (fun m i ↦ c⁻¹ * G m i /
          ((-1 : ℂ) ^ (m + 1) * (∏ t ∈ Finset.Ico 1 m, P1 t / P2 t)) * P2 m) n j =
        c⁻¹ * G n j := fun j ↦ by
    rw [ekhadNormalizeG_def]
    have hpn' : (-1 : ℂ) ^ (n + 1) * (∏ t ∈ Finset.Ico 1 n, P1 t / P2 t) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hprod_ne
    field_simp [hp2 n hn, hpn']
  have hF1 : ekhadNormalizeF P1 P2 seed (n + 1) k = c⁻¹ * F (n + 1) k := by
    rw [hF (n + 1) k (by omega)]; field_simp [hc]
  have hF0 : ekhadNormalizeF P1 P2 seed n k = c⁻¹ * F n k := by
    rw [hF n k hn]; field_simp [hc]
  rw [hF1, hF0, hG (k + 1), hG k]
  linear_combination c⁻¹ * hwz n k

/-- Diagonal Pochhammer reduction of `ratF (n + 1) n`. -/
theorem ratF_succ_diag_mul_eq (n : ℕ) :
    ratF (n + 1) (n : ℂ) =
      ((((ascPochhammer ℝ (2 * n)).eval (1 / 2) * (2 * (n : ℝ) + 1 / 2)) /
        ((ascPochhammer ℝ (3 * n + 2)).eval 1 /
          ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1))) ^ 2 : ℝ) : ℂ) := by
  have hp2n : (ascPochhammer ℝ (2 * n)).eval 1 ≠ 0 := pochR_ne_zero (2 * n) zero_lt_one
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hnumC : ∏ j ∈ Finset.range (2 * (n + 1) - 1),
        ((n : ℂ) + (3 / 2 : ℂ) - ((n + 1 : ℕ) : ℂ) + (j : ℂ)) =
      (((ascPochhammer ℝ (2 * n)).eval (1 / 2) * (2 * (n : ℝ) + 1 / 2) : ℝ) : ℂ) := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    have hcongr : ∏ j ∈ Finset.range (2 * n + 1),
          ((n : ℂ) + (3 / 2 : ℂ) - ((n + 1 : ℕ) : ℂ) + (j : ℂ)) =
        ∏ j ∈ Finset.range (2 * n + 1), ((1 / 2 : ℂ) + (j : ℂ)) :=
      Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    rw [hcongr, prod_range_add_eq_poch, ascPochhammer_succ_eval,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, pochC_ofReal]
    push_cast; ring
  have hdenR : ((∏ i ∈ Finset.range (n + 1), (2 * (n : ℝ) + 2 + (i : ℝ)))) =
      (ascPochhammer ℝ (3 * n + 2)).eval 1 /
        ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1)) := by
    have hprodR : ∏ i ∈ Finset.range (n + 1), (2 * (n : ℝ) + 2 + (i : ℝ)) =
        (ascPochhammer ℝ (n + 1)).eval (((2 * n + 1 : ℕ) : ℝ) + 1) := by
      have hid : ∏ i ∈ Finset.range (n + 1), (2 * (n : ℝ) + 2 + (i : ℝ)) =
          ∏ i ∈ Finset.range (n + 1), ((((2 * n + 1 : ℕ) : ℝ) + 1) + (i : ℝ)) :=
        Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
      rw [hid]
      clear hid
      induction (n + 1) with
      | zero => simp
      | succ r ih => rw [Finset.prod_range_succ, ascPochhammer_succ_eval, ih]
    rw [hprodR, eq_div_iff (mul_ne_zero hp2n h2n1), mul_comm,
      show (ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1) =
        (ascPochhammer ℝ (2 * n)).eval 1 * (1 + ((2 * n : ℕ) : ℝ)) by push_cast; ring,
      ← pochR_succ (2 * n) 1, ascPochhammer_eval_one, ascPochhammer_eval_one,
      factorial_mul_ascPochhammer, show (2 * n + 1) + (n + 1) = 3 * n + 2 by omega]
  have hdenC : ∏ i ∈ Finset.range (n + 1), ((n : ℂ) + ((n + 1 : ℕ) : ℂ) + 1 + (i : ℂ)) =
      (((ascPochhammer ℝ (3 * n + 2)).eval 1 /
        ((ascPochhammer ℝ (2 * n)).eval 1 * (2 * (n : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [← hdenR]
    push_cast
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [ratF, hnumC, hdenC]
  push_cast; rfl

/-- Diagonal Pochhammer reduction of `ratG n n`. -/
theorem ratG_diag_mul_eq (n : ℕ) :
    ratG n (n : ℂ) =
      (((ascPochhammer ℝ (2 * n)).eval (1 / 2) /
        ((ascPochhammer ℝ (3 * n + 2)).eval 1 /
          ((ascPochhammer ℝ (2 * n)).eval 1 * (3 * (n : ℝ) + 2))) ^ 2 : ℝ) : ℂ) := by
  have hp2n : (ascPochhammer ℝ (2 * n)).eval 1 ≠ 0 := pochR_ne_zero (2 * n) zero_lt_one
  have h3n2 : (3 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hnumC : ∏ j ∈ Finset.range (2 * n), ((n : ℂ) + (1 / 2 : ℂ) - (n : ℂ) + (j : ℂ)) =
      (((ascPochhammer ℝ (2 * n)).eval (1 / 2) : ℝ) : ℂ) := by
    have hcongr : ∏ j ∈ Finset.range (2 * n), ((n : ℂ) + (1 / 2 : ℂ) - (n : ℂ) + (j : ℂ)) =
        ∏ j ∈ Finset.range (2 * n), ((1 / 2 : ℂ) + (j : ℂ)) :=
      Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hcongr, prod_range_add_eq_poch, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      pochC_ofReal]
  have hdenR : (∏ i ∈ Finset.range (n + 1), (2 * (n : ℝ) + 1 + (i : ℝ))) =
      (ascPochhammer ℝ (3 * n + 2)).eval 1 /
        ((ascPochhammer ℝ (2 * n)).eval 1 * (3 * (n : ℝ) + 2)) := by
    have hprodR : ∏ i ∈ Finset.range (n + 1), (2 * (n : ℝ) + 1 + (i : ℝ)) =
        (ascPochhammer ℝ (n + 1)).eval (((2 * n : ℕ) : ℝ) + 1) := by
      have hid : ∏ i ∈ Finset.range (n + 1), (2 * (n : ℝ) + 1 + (i : ℝ)) =
          ∏ i ∈ Finset.range (n + 1), ((((2 * n : ℕ) : ℝ) + 1) + (i : ℝ)) :=
        Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
      rw [hid]
      clear hid
      induction (n + 1) with
      | zero => simp
      | succ r ih => rw [Finset.prod_range_succ, ascPochhammer_succ_eval, ih]
    rw [hprodR, eq_div_iff (mul_ne_zero hp2n h3n2), ← mul_assoc,
      mul_comm _ ((ascPochhammer ℝ _).eval _), ascPochhammer_eval_one,
      factorial_mul_ascPochhammer, show 2 * n + (n + 1) = 3 * n + 1 by omega,
      ← ascPochhammer_eval_one, pochR_succ (3 * n + 1) 1]
    push_cast; ring
  have hdenC : ∏ i ∈ Finset.range (n + 1), ((n : ℂ) + (n : ℂ) + 1 + (i : ℂ)) =
      (((ascPochhammer ℝ (3 * n + 2)).eval 1 /
        ((ascPochhammer ℝ (2 * n)).eval 1 * (3 * (n : ℝ) + 2)) : ℝ) : ℂ) := by
    rw [← hdenR]
    push_cast
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [ratG, hnumC, hdenC]
  push_cast; rfl

end KernelAndCarlsonHelpers

end Papers.arxiv_2509_05897
