module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David G. Radcliffe, "Elementary Bounds on
   Digital Sums of Powers, Factorials, and LCMs", arXiv:2511.15850,
   https://arxiv.org/abs/2511.15850. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz
public import Papers.arxiv_2511_15850.Digits
public import Papers.arxiv_2511_15850.PowersOtherBases
public import TauCeti.NumberTheory.Height.NumberField

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stewart's Theorem via Linear Forms in Logarithms

This module formalizes Section 6 of David G. Radcliffe, *Elementary Bounds on Digital Sums of
Powers, Factorials, and LCMs* (`arXiv:2511.15850`, 2026), proving Stewart's lower bound on the
number of nonzero base-$b$ digits $c_b(a^n)$ and the base-$b$ digital sum $s_b(a^n)$ when
$\log a / \log b$ is irrational:
- the necessity of irrationality: when $\log a / \log b = r / s \in \mathbb{Q}$, $a^{ns} = b^{nr}$
  has only one nonzero base-$b$ digit (`rational_log_ratio_sparse_pow`);
- the linear lower and upper growth $\log t \asymp n$ for the base-$b$-free factor $t$ in
  $a^n = b^r t$, permitting trailing zeros to be disregarded (`digit_position_growth`);
- the three-logarithm integer specialization of the Baker–Wüstholz lower bound
  (`baker_wustholz_three_int_log`);
- Stewart's theorem $c_b(a^n) > \log n / (\log \log n + C)$ (`stewart_digit_lower_bound`) and
  its digital-sum consequence $s_b(a^n) > \log n / (\log \log n + C)$
  (`stewart_digitSum_lower_bound`).

## Main declarations

- `Papers.arxiv_2511_15850.rational_log_ratio_sparse_pow`:
  if $\log a / \log b = r / s$, then $a^{ns} = b^{nr}$ and $c_b(a^{ns}) = 1$.
- `Papers.arxiv_2511_15850.digit_position_growth`:
  linear growth $C n \le \log t \le C' n$ whenever $a^n = b^r t$ and
  $\log a / \log b \notin \mathbb{Q}$.
- `Papers.arxiv_2511_15850.baker_wustholz_three_int_log`,
  `Papers.arxiv_2511_15850.baker_wustholz_three_int_log_48_pow_ten`:
  Baker–Wüstholz lower bound on $\log |\Lambda|$ for linear forms in logarithms of three
  positive integers (both with `bakerWustholzConst 3 1` and the literal $48^{10}$ constant).
- `Papers.arxiv_2511_15850.stewart_digit_lower_bound`:
  Stewart's theorem $c_b(a^n) > \log n / (\log \log n + C)$ for sufficiently large $n$.
- `Papers.arxiv_2511_15850.stewart_digitSum_lower_bound`:
  digital-sum form $s_b(a^n) > \log n / (\log \log n + C)$ for sufficiently large $n$.

## Source correspondence

- `sections/06-stewarts-theorem.tex`:
  - Opening remark on rational log ratios: `rational_log_ratio_sparse_pow`.
  - `\label{lem:digit-position-growth}`: `digit_position_growth`.
  - `\label{baker}` (specialized to $n = 3$ rational integers): `baker_wustholz_three_int_log`,
    `baker_wustholz_three_int_log_48_pow_ten`.
  - `\label{thm:digit-lower-bound}`: `stewart_digit_lower_bound`, `stewart_digitSum_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_15850

/-! ### Rational Log Ratios and Digit-Position Growth -/

/-- When $\log a / \log b = r / s$ for integers $a \ge 1$, $b \ge 2$, and $s \ge 1$, every power
$a^{ns}$ equals $b^{nr}$ and therefore has a single nonzero base-$b$ digit. -/
theorem rational_log_ratio_sparse_pow {a b r s : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hs : 1 ≤ s)
    (hratio : Real.log (a : ℝ) / Real.log (b : ℝ) = (r : ℝ) / (s : ℝ)) (n : ℕ) :
    a ^ (n * s) = b ^ (n * r) ∧ nonzeroDigitCount b (a ^ (n * s)) = 1 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hlogb_ne : Real.log (b : ℝ) ≠ 0 := ne_of_gt hlogb_pos
  have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hcross : (s : ℝ) * Real.log (a : ℝ) = (r : ℝ) * Real.log (b : ℝ) := by
    have h1 := (div_eq_div_iff hlogb_ne hs_ne).mp hratio
    linarith
  have hlog_eq : Real.log (((a ^ (n * s) : ℕ) : ℝ)) = Real.log (((b ^ (n * r) : ℕ) : ℝ)) := by
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    calc (n : ℝ) * (s : ℝ) * Real.log (a : ℝ)
        = (n : ℝ) * ((s : ℝ) * Real.log (a : ℝ)) := by ring
      _ = (n : ℝ) * ((r : ℝ) * Real.log (b : ℝ)) := by rw [hcross]
      _ = (n : ℝ) * (r : ℝ) * Real.log (b : ℝ) := by ring
  have hpow_pos1 : (0 : ℝ) < ((a ^ (n * s) : ℕ) : ℝ) := by positivity
  have hpow_pos2 : (0 : ℝ) < ((b ^ (n * r) : ℕ) : ℝ) := by positivity
  have hcast_eq : ((a ^ (n * s) : ℕ) : ℝ) = ((b ^ (n * r) : ℕ) : ℝ) :=
    Real.log_injOn_pos hpow_pos1 hpow_pos2 hlog_eq
  have hpow_eq : a ^ (n * s) = b ^ (n * r) := Nat.cast_inj.mp hcast_eq
  refine ⟨hpow_eq, ?_⟩
  rw [hpow_eq]
  exact nonzeroDigitCount_pow hb

/-- **Lemma**: Let $a, b \ge 2$ be integers with
$\log a / \log b$ irrational. Then there exist positive constants $C, C' > 0$ (depending only on
$a$ and $b$) such that $C n \le \log t \le C' n$ whenever $a^n = b^r t$. -/
theorem digit_position_growth {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hirr : Irrational (Real.log (a : ℝ) / Real.log (b : ℝ))) :
    ∃ C > 0, ∃ C' > 0, ∀ n r t : ℕ, a ^ n = b ^ r * t →
      C * (n : ℝ) ≤ Real.log (t : ℝ) ∧ Real.log (t : ℝ) ≤ C' * (n : ℝ) := by
  obtain ⟨p, C₁, hC₁, hp, _, hnu⟩ := nu_p_estimate ha hb hirr
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
  refine ⟨C₁ * Real.log (p : ℝ), mul_pos hC₁ hlogp_pos, Real.log (a : ℝ), hloga_pos, ?_⟩
  intro n r t heq
  have han_pos : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
  have ht_ne0 : t ≠ 0 := by
    intro ht0
    rw [ht0, mul_zero] at heq
    omega
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht_ne0
  have hbr_pos : 1 ≤ b ^ r := Nat.one_le_pow r b (by omega)
  have ht_le_an : t ≤ a ^ n := by
    calc t = 1 * t := (one_mul t).symm
      _ ≤ b ^ r * t := Nat.mul_le_mul_right t hbr_pos
      _ = a ^ n := heq.symm
  refine ⟨?_, ?_⟩
  · have hnu_n : C₁ * (n : ℝ) ≤ (padicValNat p t : ℝ) := hnu n r t ht1 heq
    have : Fact p.Prime := ⟨hp⟩
    have hdvd : p ^ padicValNat p t ∣ t := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p t
    have hpow_le : p ^ padicValNat p t ≤ t := Nat.le_of_dvd ht1 hdvd
    have hpow_le_r : (p : ℝ) ^ padicValNat p t ≤ (t : ℝ) := by exact_mod_cast hpow_le
    have hlog_le : (padicValNat p t : ℝ) * Real.log (p : ℝ) ≤ Real.log (t : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_le_r
    have hmul : (C₁ * (n : ℝ)) * Real.log (p : ℝ) ≤ (padicValNat p t : ℝ) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right hnu_n (le_of_lt hlogp_pos)
    linarith [show C₁ * Real.log (p : ℝ) * (n : ℝ) = (C₁ * (n : ℝ)) * Real.log (p : ℝ) by ring]
  · have ht_le_r : (t : ℝ) ≤ (a : ℝ) ^ n := by exact_mod_cast ht_le_an
    have hlog_le : Real.log (t : ℝ) ≤ (n : ℝ) * Real.log (a : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) ht_le_r
    linarith [show Real.log (a : ℝ) * (n : ℝ) = (n : ℝ) * Real.log (a : ℝ) by ring]

/-! ### Three-Logarithm Integer Baker–Wüstholz Lower Bound -/

private lemma bakerModifiedHeight_ratCast_nat {m : ℕ} (hm : 1 ≤ m) :
    NumberField.bakerModifiedHeight (Complex.ofRealHom.comp (Rat.castHom ℝ)) (m : ℚ) =
      max (Real.log (m : ℝ)) 1 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
  have hlog_eq :
      ‖Complex.log ((Complex.ofRealHom.comp (Rat.castHom ℝ)) (m : ℚ))‖ = Real.log (m : ℝ) := by
    rw [map_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (m : ℝ)),
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn]
  rw [NumberField.bakerModifiedHeight_def, NumberField.absLogHeight₁_natCast,
    Module.finrank_self, Nat.cast_one, div_one, div_one, hlog_eq, ← max_assoc, max_self]

/-- **Theorem (`\label{baker}`, three-logarithm integer form)**: For positive integers
$x_1, x_2, x_3 \ge 1$, integer coefficients $c_1, c_2, c_3 \in \mathbb{Z}$, and $B \ge e$ with
$|c_i| \le B$, whenever $\Lambda = c_1 \log x_1 + c_2 \log x_2 + c_3 \log x_3 \ne 0$, we have
$\log |\Lambda| \ge -C(3, 1) \max(\log x_1, 1) \max(\log x_2, 1) \max(\log x_3, 1) \log B$. -/
theorem baker_wustholz_three_int_log {x₁ x₂ x₃ : ℕ} (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hx₃ : 1 ≤ x₃)
    (c₁ c₂ c₃ : ℤ) {B : ℝ} (hBe : Real.exp 1 ≤ B)
    (hc₁ : |(c₁ : ℝ)| ≤ B) (hc₂ : |(c₂ : ℝ)| ≤ B) (hc₃ : |(c₃ : ℝ)| ≤ B)
    (hΛ : (c₁ : ℝ) * Real.log (x₁ : ℝ) + (c₂ : ℝ) * Real.log (x₂ : ℝ) +
      (c₃ : ℝ) * Real.log (x₃ : ℝ) ≠ 0) :
    -NumberField.bakerWustholzConst 3 1 * max (Real.log (x₁ : ℝ)) 1 *
      max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1 * Real.log B ≤
      Real.log |(c₁ : ℝ) * Real.log (x₁ : ℝ) + (c₂ : ℝ) * Real.log (x₂ : ℝ) +
        (c₃ : ℝ) * Real.log (x₃ : ℝ)| := by
  let α : Fin 3 → ℚ := fun i ↦ match i with | 0 => (x₁ : ℚ) | 1 => (x₂ : ℚ) | 2 => (x₃ : ℚ)
  let b : Fin 3 → ℤ := fun i ↦ match i with | 0 => c₁ | 1 => c₂ | 2 => c₃
  have hα_pos : ∀ i : Fin 3, 0 < Rat.castHom ℝ (α i) := by
    intro i
    fin_cases i <;> exact Nat.cast_pos.mpr (by omega)
  have hsum_eq :
      (∑ i : Fin 3, (b i : ℝ) * Real.log (Rat.castHom ℝ (α i))) =
        (c₁ : ℝ) * Real.log (x₁ : ℝ) + (c₂ : ℝ) * Real.log (x₂ : ℝ) +
          (c₃ : ℝ) * Real.log (x₃ : ℝ) := by
    simp [Fin.sum_univ_three, α, b, add_assoc]
  have hbw := Real.bakerWustholz_linearForm_log (Rat.castHom ℝ) (by decide : 1 ≤ 3) α hα_pos b
    (hsum_eq.symm ▸ hΛ)
  rw [Module.finrank_self, hsum_eq] at hbw
  have hprod :
      (∏ i : Fin 3,
        NumberField.bakerModifiedHeight (Complex.ofRealHom.comp (Rat.castHom ℝ)) (α i)) =
      max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1 := by
    rw [Fin.prod_univ_three]
    dsimp only [α]
    rw [bakerModifiedHeight_ratCast_nat hx₁, bakerModifiedHeight_ratCast_nat hx₂,
      bakerModifiedHeight_ratCast_nat hx₃, mul_assoc]
  have hcoeff_le : NumberField.bakerCoeffBound b ≤ B := by
    rw [NumberField.bakerCoeffBound_def]
    refine max_le hBe ?_
    have hsup : (Finset.univ.sup fun i : Fin 3 ↦ (b i).natAbs) ≤
        max (max c₁.natAbs c₂.natAbs) c₃.natAbs := by
      refine Finset.sup_le fun i _ ↦ ?_
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    have hsup_r : ((Finset.univ.sup fun i : Fin 3 ↦ (b i).natAbs : ℕ) : ℝ) ≤
        max (max (c₁.natAbs : ℝ) (c₂.natAbs : ℝ)) (c₃.natAbs : ℝ) := by
      exact_mod_cast hsup
    have hc1' : (c₁.natAbs : ℝ) ≤ B := by rwa [Nat.cast_natAbs, Int.cast_abs]
    have hc2' : (c₂.natAbs : ℝ) ≤ B := by rwa [Nat.cast_natAbs, Int.cast_abs]
    have hc3' : (c₃.natAbs : ℝ) ≤ B := by rwa [Nat.cast_natAbs, Int.cast_abs]
    exact hsup_r.trans (max_le (max_le hc1' hc2') hc3')
  have hlogB_le : Real.log (NumberField.bakerCoeffBound b) ≤ Real.log B :=
    Real.log_le_log (NumberField.bakerCoeffBound_pos b) hcoeff_le
  have hC_nn :
      0 ≤ NumberField.bakerWustholzConst 3 1 *
        max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1 := by
    have := NumberField.bakerWustholzConst_nonneg 3 1
    positivity
  have hmul_le :
      NumberField.bakerWustholzConst 3 1 *
        max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1 *
        Real.log (NumberField.bakerCoeffBound b) ≤
      NumberField.bakerWustholzConst 3 1 *
        max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1 *
        Real.log B :=
    mul_le_mul_of_nonneg_left hlogB_le hC_nn
  rw [hprod] at hbw
  linarith [show -(NumberField.bakerWustholzConst 3 1 *
      (max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1) *
      Real.log (NumberField.bakerCoeffBound b)) =
    -(NumberField.bakerWustholzConst 3 1 *
      max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1 *
      Real.log (NumberField.bakerCoeffBound b)) by ring,
    show -NumberField.bakerWustholzConst 3 1 *
      max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1 *
      Real.log B =
    -(NumberField.bakerWustholzConst 3 1 *
      max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1 *
      Real.log B) by ring]

/-- **Theorem (`\label{baker}`, literal $48^{10}$ specialization from Section 6)**: For $n = 3$
and $d = 1$, $(16 n d)^{2(n + 2)} = 48^{10} > C(3, 1)$, yielding the literal lower bound stated in
Section 6 of `arXiv:2511.15850`. -/
theorem baker_wustholz_three_int_log_48_pow_ten {x₁ x₂ x₃ : ℕ}
    (hx₁ : 1 ≤ x₁) (hx₂ : 1 ≤ x₂) (hx₃ : 1 ≤ x₃)
    (c₁ c₂ c₃ : ℤ) {B : ℝ} (hBe : Real.exp 1 ≤ B)
    (hc₁ : |(c₁ : ℝ)| ≤ B) (hc₂ : |(c₂ : ℝ)| ≤ B) (hc₃ : |(c₃ : ℝ)| ≤ B)
    (hΛ : (c₁ : ℝ) * Real.log (x₁ : ℝ) + (c₂ : ℝ) * Real.log (x₂ : ℝ) +
      (c₃ : ℝ) * Real.log (x₃ : ℝ) ≠ 0) :
    -(48 : ℝ) ^ 10 * max (Real.log (x₁ : ℝ)) 1 *
      max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1 * Real.log B ≤
      Real.log |(c₁ : ℝ) * Real.log (x₁ : ℝ) + (c₂ : ℝ) * Real.log (x₂ : ℝ) +
        (c₃ : ℝ) * Real.log (x₃ : ℝ)| := by
  have hbw := baker_wustholz_three_int_log hx₁ hx₂ hx₃ c₁ c₂ c₃ hBe hc₁ hc₂ hc₃ hΛ
  have hlog6_lt : Real.log 6 < 2 := by
    have hexp2 : (6 : ℝ) < Real.exp 2 := by
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 6) hexp2
    rwa [Real.log_exp] at h
  have hconst_le : NumberField.bakerWustholzConst 3 1 ≤ (48 : ℝ) ^ 10 := by
    rw [NumberField.bakerWustholzConst_def]
    have hlog_lt' : Real.log (2 * (3 : ℝ) * (1 : ℝ)) < 2 := by
      convert hlog6_lt using 2
      norm_num
    have hfac : (Nat.factorial (3 + 1) : ℝ) = 24 := by
      norm_num [Nat.factorial]
    rw [hfac]
    norm_num at hlog_lt' ⊢
    nlinarith
  have hlogB_nn : 0 ≤ Real.log B := by
    have h := Real.log_le_log (Real.exp_pos 1) hBe
    rw [Real.log_exp] at h
    linarith
  have hprod_nn :
      0 ≤ max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 *
        max (Real.log (x₃ : ℝ)) 1 * Real.log B := by
    positivity
  have hmul_le :
      NumberField.bakerWustholzConst 3 1 *
        (max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 *
          max (Real.log (x₃ : ℝ)) 1 * Real.log B) ≤
      (48 : ℝ) ^ 10 *
        (max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 *
          max (Real.log (x₃ : ℝ)) 1 * Real.log B) :=
    mul_le_mul_of_nonneg_right hconst_le hprod_nn
  linarith [show -(NumberField.bakerWustholzConst 3 1 *
      max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1 *
      Real.log B) =
    -(NumberField.bakerWustholzConst 3 1 *
      (max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 *
        max (Real.log (x₃ : ℝ)) 1 * Real.log B)) by ring,
    show -(48 : ℝ) ^ 10 *
      max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 * max (Real.log (x₃ : ℝ)) 1 *
      Real.log B =
    -((48 : ℝ) ^ 10 *
      (max (Real.log (x₁ : ℝ)) 1 * max (Real.log (x₂ : ℝ)) 1 *
        max (Real.log (x₃ : ℝ)) 1 * Real.log B)) by ring]

/-! ### Auxiliary Base-$b$ Digit Expansion Bounds -/

private lemma sum_digits_lt_pow {ι : Type*} {b : ℕ} (hb : 2 ≤ b) :
    ∀ (M : ℕ) (S : Finset ι) (d e : ι → ℕ),
      (∀ j ∈ S, d j < b) → (∀ j ∈ S, e j < M) → Set.InjOn e S →
      ∑ j ∈ S, d j * b ^ e j < b ^ M
  | 0, S, d, e, _, he, _ => by
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ Nat.not_lt_zero _ (he j hj)
    subst hS
    simp
  | M + 1, S, d, e, hd, he, hinj => by
    classical
    let S_top := S.filter (fun j ↦ e j = M)
    let S_low := S.filter (fun j ↦ ¬ e j = M)
    have hsplit : ∑ j ∈ S, d j * b ^ e j =
        (∑ j ∈ S_top, d j * b ^ e j) + (∑ j ∈ S_low, d j * b ^ e j) :=
      (Finset.sum_filter_add_sum_filter_not S (fun j ↦ e j = M) _).symm
    have htop_card : S_top.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      simp only [S_top, Finset.mem_filter] at hx hy
      exact hinj hx.1 hy.1 (hx.2.trans hy.2.symm)
    have htop_le : ∑ j ∈ S_top, d j * b ^ e j ≤ (b - 1) * b ^ M := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp htop_card with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]
        simp
      · obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp h1
        have hj₀_mem : j₀ ∈ S_top := hj₀_eq ▸ Finset.mem_singleton_self j₀
        simp only [S_top, Finset.mem_filter] at hj₀_mem
        rw [hj₀_eq, Finset.sum_singleton, hj₀_mem.2]
        have hdj : d j₀ ≤ b - 1 := by
          have := hd j₀ hj₀_mem.1
          omega
        exact Nat.mul_le_mul_right _ hdj
    have hlow_lt : ∑ j ∈ S_low, d j * b ^ e j < b ^ M := by
      refine sum_digits_lt_pow hb M S_low d e
        (fun j hj ↦ hd j (Finset.mem_filter.mp hj).1)
        (fun j hj ↦ ?_)
        (hinj.mono (Finset.filter_subset _ _))
      have hj' := Finset.mem_filter.mp hj
      have := he j hj'.1
      have := hj'.2
      omega
    have hpow_eq : (b - 1) * b ^ M + b ^ M = b ^ (M + 1) := by
      calc (b - 1) * b ^ M + b ^ M = ((b - 1) + 1) * b ^ M := by ring
        _ = b * b ^ M := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
        _ = b ^ (M + 1) := (pow_succ' b M).symm
    omega

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.mul_one, Nat.cast_one] at h
    norm_num at h
    linarith
  have h2 := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h1
  rwa [Real.log_exp] at h2

private lemma sum_sub_succ_range : ∀ (r : ℕ) (f : ℕ → ℝ),
    ∑ i ∈ Finset.range r, (f (i + 1) - f i) = f r - f 0
  | 0, _ => by simp
  | r + 1, f => by
    rw [Finset.sum_range_succ, sum_sub_succ_range r f]
    ring

private lemma ordered_sum_ge_leading {b m k : ℕ} (hk : 1 ≤ k) {d pos : Fin k → ℕ}
    (hd : ∀ j, 1 ≤ d j ∧ d j < b) (hpos0 : pos ⟨0, hk⟩ = 1) :
    b ^ (m - 1) ≤ ∑ j : Fin k, d j * b ^ (m - pos j) := by
  have hterm : b ^ (m - 1) ≤ d ⟨0, hk⟩ * b ^ (m - pos ⟨0, hk⟩) := by
    rw [hpos0]
    exact Nat.le_mul_of_pos_left _ (by have := (hd ⟨0, hk⟩).1; omega)
  exact hterm.trans (Finset.single_le_sum (f := fun j ↦ d j * b ^ (m - pos j))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))

private lemma split_ordered_digits {b m k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) {d pos : Fin k → ℕ}
    (hd : ∀ j, 1 ≤ d j ∧ d j < b) (hpos0 : pos ⟨0, by omega⟩ = 1) (hmono : StrictMono pos)
    (hbounds : ∀ j, 1 ≤ pos j ∧ pos j ≤ m) (i : Fin (k - 1)) :
    let i0 : Fin k := ⟨i.1, by omega⟩
    let i1 : Fin k := ⟨i.1 + 1, by omega⟩
    let q := ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ i.1),
      d j * b ^ (pos i0 - pos j)
    let r := ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i.1 < j.1),
      d j * b ^ (m - pos j)
    (∑ j : Fin k, d j * b ^ (m - pos j)) = b ^ (m - pos i0) * q + r ∧
      b ^ (pos i0 - 1) ≤ q ∧ q < b ^ pos i0 ∧
      1 ≤ r ∧ r < b ^ (m - pos i1 + 1) := by
  intro i0 i1 q r
  let S₁ := Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ i.1)
  let S₂ := Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 ≤ i.1)
  have hS₂_eq : Finset.univ.filter (fun j : Fin k ↦ i.1 < j.1) = S₂ := by
    ext j
    simp [S₂]
  have hpart : (∑ j : Fin k, d j * b ^ (m - pos j)) =
      (∑ j ∈ S₁, d j * b ^ (m - pos j)) + (∑ j ∈ S₂, d j * b ^ (m - pos j)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ j.1 ≤ i.1) _).symm
  have hS₁_eq : (∑ j ∈ S₁, d j * b ^ (m - pos j)) = b ^ (m - pos i0) * q := by
    dsimp only [q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ i0 := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj).2
    have hpos_le : pos j ≤ pos i0 := hmono.monotone hj_le
    have hpos_m : pos i0 ≤ m := (hbounds i0).2
    have hexp : (m - pos i0) + (pos i0 - pos j) = m - pos j := by omega
    calc d j * b ^ (m - pos j)
        = d j * b ^ ((m - pos i0) + (pos i0 - pos j)) := by rw [hexp]
      _ = b ^ (m - pos i0) * (d j * b ^ (pos i0 - pos j)) := by
          rw [pow_add]
          ring
  have hq_ge : b ^ (pos i0 - 1) ≤ q := by
    have h0_mem : (⟨0, by omega⟩ : Fin k) ∈ S₁ := by simp [S₁]
    have hterm : b ^ (pos i0 - 1) ≤
        d ⟨0, by omega⟩ * b ^ (pos i0 - pos ⟨0, by omega⟩) := by
      rw [hpos0]
      exact Nat.le_mul_of_pos_left _ (by have := (hd ⟨0, by omega⟩).1; omega)
    dsimp only [q]
    exact hterm.trans (Finset.single_le_sum (f := fun j ↦ d j * b ^ (pos i0 - pos j))
      (fun _ _ ↦ Nat.zero_le _) h0_mem)
  have hq_lt : q < b ^ pos i0 := by
    refine sum_digits_lt_pow hb (pos i0) S₁ d (fun j ↦ pos i0 - pos j)
      (fun j _ ↦ (hd j).2) (fun j _ ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    · have h1 : 1 ≤ pos i0 := (hbounds i0).1
      have h2 : 1 ≤ pos j := (hbounds j).1
      omega
    · dsimp only at heq
      have hle₁ : pos j₁ ≤ pos i0 :=
        hmono.monotone (Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj₁).2)
      have hle₂ : pos j₂ ≤ pos i0 :=
        hmono.monotone (Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj₂).2)
      exact hmono.injective (by omega : pos j₁ = pos j₂)
  have hr_ge : 1 ≤ r := by
    have hsucc_mem : i1 ∈ Finset.univ.filter (fun j : Fin k ↦ i.1 < j.1) := by
      simp [i1]
    have hterm : 1 ≤ d i1 * b ^ (m - pos i1) :=
      Nat.mul_pos (by have := (hd i1).1; omega) (pow_pos (by omega) _)
    dsimp only [r]
    exact hterm.trans (Finset.single_le_sum (f := fun j ↦ d j * b ^ (m - pos j))
      (fun _ _ ↦ Nat.zero_le _) hsucc_mem)
  have hr_lt : r < b ^ (m - pos i1 + 1) := by
    refine sum_digits_lt_pow hb (m - pos i1 + 1)
      (Finset.univ.filter (fun j : Fin k ↦ i.1 < j.1)) d (fun j ↦ m - pos j)
      (fun j _ ↦ (hd j).2) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    · have hlt : i1 ≤ j :=
        Fin.le_iff_val_le_val.mpr (by have := (Finset.mem_filter.mp hj).2; simp [i1]; omega)
      have hpos_ge : pos i1 ≤ pos j := hmono.monotone hlt
      have hpos_m : pos j ≤ m := (hbounds j).2
      omega
    · dsimp only at heq
      have hle₁ : pos j₁ ≤ m := (hbounds j₁).2
      have hle₂ : pos j₂ ≤ m := (hbounds j₂).2
      exact hmono.injective (by omega : pos j₁ = pos j₂)
  refine ⟨?_, hq_ge, hq_lt, hr_ge, hr_lt⟩
  dsimp only [r]
  rw [hpart, hS₁_eq, hS₂_eq]

private lemma neg_log_one_sub_lt_two_mul {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    -Real.log (1 - ε) < 2 * ε := by
  have h1 : 1 < (1 + 2 * ε) * (1 - ε) := by nlinarith
  have h2 : 1 + 2 * ε ≤ Real.exp (2 * ε) := by linarith [Real.add_one_le_exp (2 * ε)]
  have h3 : 1 < Real.exp (2 * ε) * (1 - ε) :=
    lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right h2 (by linarith))
  have h4 : Real.exp (-(2 * ε)) < 1 - ε := by
    have hmul := mul_lt_mul_of_pos_left h3 (Real.exp_pos (-(2 * ε)))
    rw [mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hlog := Real.log_lt_log (Real.exp_pos _) h4
  rw [Real.log_exp] at hlog
  linarith

/-! ### Per-Gap Baker Estimate -/

private structure GapConstants (a b : ℕ) where
  K_m : ℝ
  C₆ : ℝ
  hKm_ge4 : 4 ≤ K_m
  hC₆_ge2 : 2 ≤ C₆

private noncomputable def mkGapConstants (a b : ℕ) : GapConstants a b :=
  let L_a := Real.log (a : ℝ)
  let L_b := Real.log (b : ℝ)
  let K_0 := NumberField.bakerWustholzConst 3 1 * max L_a 1 * max L_b 1
  let M_q1 := max (2 * L_b) 1
  let C_case1 := 2 + 1 / L_b + 2 * K_0 * M_q1 / L_b
  let C_case2 := 2 + 1 / L_b + 2 * K_0
  { K_m := max (L_a / L_b + 1) 4
    C₆ := max 2 (max C_case1 C_case2)
    hKm_ge4 := le_max_right _ _
    hC₆_ge2 := le_max_left _ _ }

private lemma gap_ratio_lt_of_three_le {a b m n q r pos_i pos_succ : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hn3 : 3 ≤ n)
    (hKm_lt : (mkGapConstants a b).K_m < (n : ℝ))
    (hpos_i1 : 1 ≤ pos_i) (hpos_im : pos_i ≤ m) (hpos_succ3 : 3 ≤ pos_succ)
    (hpos_succ_m : pos_succ ≤ m)
    (hq_ge : b ^ (pos_i - 1) ≤ q) (hq_lt : q < b ^ pos_i)
    (hr_ge : 1 ≤ r) (hr_lt : r < b ^ (m - pos_succ + 1))
    (hbm_le : b ^ (m - 1) ≤ a ^ n)
    (hsplit : a ^ n = b ^ (m - pos_i) * q + r) :
    (pos_succ : ℝ) / (pos_i : ℝ) < (mkGapConstants a b).C₆ * Real.log (n : ℝ) := by
  have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  set L_a : ℝ := Real.log (a : ℝ)
  set L_b : ℝ := Real.log (b : ℝ)
  have hLa_pos : 0 < L_a := Real.log_pos ha_gt1
  have hLb_pos : 0 < L_b := Real.log_pos hb_gt1
  have hn_gt3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hexp1_lt_n : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hn_gt3
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp1_lt_n
    rwa [Real.log_exp] at h
  have han_pos : (0 : ℝ) < (a : ℝ) ^ n := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : 1 ≤ q := le_trans (Nat.one_le_pow _ b (by omega)) hq_ge
    exact_mod_cast (by omega : 0 < q)
  have hm_le_Km : (m : ℝ) ≤ (mkGapConstants a b).K_m * (n : ℝ) := by
    have h1 : ((b ^ (m - 1) : ℕ) : ℝ) ≤ ((a ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hbm_le
    push_cast at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have : 1 ≤ m := by omega
      simp [Nat.cast_sub this]
    rw [hm1_cast] at h2
    have hm_div : (m : ℝ) ≤ L_a / L_b * (n : ℝ) + 1 := by
      have : (m : ℝ) - 1 ≤ (n : ℝ) * L_a / L_b := (le_div_iff₀ hLb_pos).mpr h2
      linarith [show (n : ℝ) * L_a / L_b = L_a / L_b * (n : ℝ) by ring]
    have hKm_ge : L_a / L_b + 1 ≤ (mkGapConstants a b).K_m := le_max_left _ _
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    nlinarith
  set ε : ℝ := (r : ℝ) / ((a : ℝ) ^ n)
  have hε_pos : 0 < ε := div_pos hr_pos han_pos
  have hε_lt_b : ε < ((b : ℝ) ^ (pos_succ - 2))⁻¹ := by
    have hr_lt_r : (r : ℝ) < (b : ℝ) ^ (m - pos_succ + 1) := by exact_mod_cast hr_lt
    have hbm_le_r : (b : ℝ) ^ (m - 1) ≤ (a : ℝ) ^ n := by exact_mod_cast hbm_le
    have hexp_eq : (m - pos_succ + 1) + (pos_succ - 2) = m - 1 := by omega
    have hmul : (r : ℝ) * (b : ℝ) ^ (pos_succ - 2) < (a : ℝ) ^ n := by
      calc (r : ℝ) * (b : ℝ) ^ (pos_succ - 2)
          < (b : ℝ) ^ (m - pos_succ + 1) * (b : ℝ) ^ (pos_succ - 2) :=
            mul_lt_mul_of_pos_right hr_lt_r (by positivity)
        _ = (b : ℝ) ^ ((m - pos_succ + 1) + (pos_succ - 2)) := (pow_add _ _ _).symm
        _ = (b : ℝ) ^ (m - 1) := by rw [hexp_eq]
        _ ≤ (a : ℝ) ^ n := hbm_le_r
    rw [div_lt_iff₀ han_pos, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    linarith
  have hε_half : ε < 1 / 2 := by
    have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) ^ (pos_succ - 2) := by
      have h1 : 2 ≤ b ^ (pos_succ - 2) :=
        le_trans (by simpa using hb) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ pos_succ - 2))
      exact_mod_cast h1
    have hinv : ((b : ℝ) ^ (pos_succ - 2))⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hb_ge2
    linarith
  set c₁ : ℤ := -(n : ℤ)
  set c₂ : ℤ := (m : ℤ) - (pos_i : ℤ)
  set c₃ : ℤ := 1
  set Λ : ℝ := (c₁ : ℝ) * L_a + (c₂ : ℝ) * L_b + (c₃ : ℝ) * Real.log (q : ℝ)
  have hΛ_eq : Λ = Real.log (1 - ε) := by
    have h1_sub : 1 - ε = ((b : ℝ) ^ (m - pos_i) * (q : ℝ)) / ((a : ℝ) ^ n) := by
      have hsplit_r : (a : ℝ) ^ n = (b : ℝ) ^ (m - pos_i) * (q : ℝ) + (r : ℝ) := by
        exact_mod_cast hsplit
      dsimp only [ε]
      field_simp
      linarith
    rw [h1_sub, Real.log_div (by positivity) (ne_of_gt han_pos),
      Real.log_mul (by positivity) (ne_of_gt hq_pos), Real.log_pow, Real.log_pow]
    have hc₂_cast : (c₂ : ℝ) = ((m - pos_i : ℕ) : ℝ) := by
      dsimp only [c₂]
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_sub hpos_im]
    dsimp only [Λ, c₁, c₃, L_a, L_b]
    rw [hc₂_cast]
    push_cast
    ring
  have hΛ_neg : Λ < 0 := by
    rw [hΛ_eq]
    exact Real.log_neg (by linarith) (by linarith)
  have hΛ_ne : Λ ≠ 0 := ne_of_lt hΛ_neg
  have habs_Λ_lt : |Λ| < 2 * ε := by
    rw [abs_of_neg hΛ_neg, hΛ_eq]
    exact neg_log_one_sub_lt_two_mul hε_pos hε_half
  set B : ℝ := (mkGapConstants a b).K_m * (n : ℝ)
  have hBe : Real.exp 1 ≤ B := by
    have hKm4 : (4 : ℝ) ≤ (mkGapConstants a b).K_m := (mkGapConstants a b).hKm_ge4
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have h4B : (4 : ℝ) ≤ B := by dsimp only [B]; nlinarith
    linarith [Real.exp_one_lt_d9]
  have hc₁B : |(c₁ : ℝ)| ≤ B := by
    have hKm1 : (1 : ℝ) ≤ (mkGapConstants a b).K_m := by linarith [(mkGapConstants a b).hKm_ge4]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by linarith
    have habs : |(c₁ : ℝ)| = (n : ℝ) := by simp [c₁, abs_of_nonneg hn_nn]
    rw [habs]
    dsimp only [B]
    nlinarith
  have hc₂B : |(c₂ : ℝ)| ≤ B := by
    have hpos_im_r : (pos_i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos_im
    have hc₂_nn : (0 : ℝ) ≤ (c₂ : ℝ) := by
      dsimp only [c₂]
      push_cast
      linarith
    have hc₂_le : (c₂ : ℝ) ≤ (m : ℝ) := by
      dsimp only [c₂]
      have : (0 : ℝ) ≤ (pos_i : ℝ) := Nat.cast_nonneg _
      push_cast
      linarith
    rw [abs_of_nonneg hc₂_nn]
    exact hc₂_le.trans hm_le_Km
  have hc₃B : |(c₃ : ℝ)| ≤ B := by
    have hKm4 : (4 : ℝ) ≤ (mkGapConstants a b).K_m := (mkGapConstants a b).hKm_ge4
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    simp only [c₃, Int.cast_one, abs_one]
    dsimp only [B]
    nlinarith
  have hbw := baker_wustholz_three_int_log (by omega : 1 ≤ a) (by omega : 1 ≤ b)
    (by have := Nat.one_le_pow (pos_i - 1) b (by omega); omega : 1 ≤ q)
    c₁ c₂ c₃ hBe hc₁B hc₂B hc₃B hΛ_ne
  set K_0 : ℝ := NumberField.bakerWustholzConst 3 1 * max L_a 1 * max L_b 1
  have hK0_pos : 0 < K_0 := by
    have := NumberField.bakerWustholzConst_pos (by decide : 1 ≤ 3) (by decide : 1 ≤ 1)
    positivity
  have hlogB_le : Real.log B ≤ 2 * Real.log (n : ℝ) := by
    have hKm_pos : 0 < (mkGapConstants a b).K_m := by linarith [(mkGapConstants a b).hKm_ge4]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have h1 : Real.log B = Real.log (mkGapConstants a b).K_m + Real.log (n : ℝ) :=
      Real.log_mul (ne_of_gt hKm_pos) (ne_of_gt hn_pos)
    have h2 : Real.log (mkGapConstants a b).K_m ≤ Real.log (n : ℝ) :=
      Real.log_le_log hKm_pos hKm_lt.le
    linarith
  have hlogΛ_lt : Real.log |Λ| < 1 - ((pos_succ - 2 : ℕ) : ℝ) * L_b := by
    have h1 : |Λ| < 2 * ((b : ℝ) ^ (pos_succ - 2))⁻¹ := by linarith only [habs_Λ_lt, hε_lt_b]
    have h2 := Real.log_lt_log (abs_pos.mpr hΛ_ne) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_inv, Real.log_pow] at h2
    have hlog2 := log_two_lt_one
    linarith only [h2, hlog2]
  have hmain_bw : ((pos_succ - 2 : ℕ) : ℝ) * L_b <
      1 + 2 * K_0 * max (Real.log (q : ℝ)) 1 * Real.log (n : ℝ) := by
    have hmax_pos : 0 < max (Real.log (q : ℝ)) 1 := by positivity
    have hmul_B : K_0 * max (Real.log (q : ℝ)) 1 * Real.log B ≤
        K_0 * max (Real.log (q : ℝ)) 1 * (2 * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogB_le (by positivity)
    dsimp only [K_0, L_a, L_b, Λ] at hbw hmul_B ⊢
    linarith only [hbw, hlogΛ_lt, hmul_B]
  have hsucc_eq : (pos_succ : ℝ) = ((pos_succ - 2 : ℕ) : ℝ) + 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ pos_succ)]
    norm_num
  have hposi_ge1 : (1 : ℝ) ≤ (pos_i : ℝ) := by exact_mod_cast hpos_i1
  rcases le_or_gt pos_i 2 with hpi2 | hpi3
  · have hq_lt_b2 : (q : ℝ) < (b : ℝ) ^ 2 := by
      have h1 : q < b ^ 2 := lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by omega) hpi2)
      exact_mod_cast h1
    have hlogq_le : Real.log (q : ℝ) ≤ 2 * L_b := by
      have h := Real.log_le_log hq_pos hq_lt_b2.le
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hmax_le : max (Real.log (q : ℝ)) 1 ≤ max (2 * L_b) 1 := max_le_max_right 1 hlogq_le
    set M_q1 : ℝ := max (2 * L_b) 1
    have h1 : ((pos_succ - 2 : ℕ) : ℝ) * L_b < 1 + 2 * K_0 * M_q1 * Real.log (n : ℝ) := by
      have hmul : 2 * K_0 * max (Real.log (q : ℝ)) 1 * Real.log (n : ℝ) ≤
          2 * K_0 * M_q1 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by positivity)) (by linarith)
      linarith only [hmain_bw, hmul]
    have h2 : ((pos_succ - 2 : ℕ) : ℝ) < (1 + 2 * K_0 * M_q1 * Real.log (n : ℝ)) / L_b :=
      (lt_div_iff₀ hLb_pos).mpr h1
    have h3 : (pos_succ : ℝ) < (2 + 1 / L_b + 2 * K_0 * M_q1 / L_b) * Real.log (n : ℝ) := by
      have hconst_nn : 0 ≤ 2 + 1 / L_b := by positivity
      have hmul_log : (2 + 1 / L_b) * 1 ≤ (2 + 1 / L_b) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlogn_gt1.le hconst_nn
      have hring : (2 + 1 / L_b + 2 * K_0 * M_q1 / L_b) * Real.log (n : ℝ) =
          (2 + 1 / L_b) * Real.log (n : ℝ) + (2 * K_0 * M_q1 * Real.log (n : ℝ)) / L_b := by ring
      have hadd_div : (1 + 2 * K_0 * M_q1 * Real.log (n : ℝ)) / L_b =
          1 / L_b + (2 * K_0 * M_q1 * Real.log (n : ℝ)) / L_b := add_div _ _ _
      linarith only [hsucc_eq, h2, hmul_log, hring, hadd_div]
    have hdiv_le : (pos_succ : ℝ) / (pos_i : ℝ) ≤ (pos_succ : ℝ) :=
      div_le_self (Nat.cast_nonneg _) hposi_ge1
    have hC_le : 2 + 1 / L_b + 2 * K_0 * M_q1 / L_b ≤ (mkGapConstants a b).C₆ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hC_mul : (2 + 1 / L_b + 2 * K_0 * M_q1 / L_b) * Real.log (n : ℝ) ≤
        (mkGapConstants a b).C₆ * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hC_le (by linarith)
    linarith only [hdiv_le, h3, hC_mul]
  · have hq_ge_b2 : b ^ 2 ≤ q :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ pos_i - 1)) hq_ge
    have hq_ge4 : (4 : ℝ) ≤ (q : ℝ) := by
      have : 4 ≤ q := le_trans (by nlinarith : 4 ≤ b ^ 2) hq_ge_b2
      exact_mod_cast this
    have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
      have hexp1_lt_q : Real.exp 1 < (q : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h := Real.log_lt_log (Real.exp_pos 1) hexp1_lt_q
      rwa [Real.log_exp] at h
    have hmax_eq : max (Real.log (q : ℝ)) 1 = Real.log (q : ℝ) := max_eq_left hlogq_gt1.le
    have hq_lt_r : (q : ℝ) < (b : ℝ) ^ pos_i := by exact_mod_cast hq_lt
    have hlogq_lt : Real.log (q : ℝ) < (pos_i : ℝ) * L_b := by
      have h := Real.log_lt_log hq_pos hq_lt_r
      rwa [Real.log_pow] at h
    rw [hmax_eq] at hmain_bw
    have h1 : ((pos_succ - 2 : ℕ) : ℝ) * L_b <
        1 + 2 * K_0 * ((pos_i : ℝ) * L_b) * Real.log (n : ℝ) := by
      have hmul : 2 * K_0 * Real.log (q : ℝ) * Real.log (n : ℝ) <
          2 * K_0 * ((pos_i : ℝ) * L_b) * Real.log (n : ℝ) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlogq_lt (by positivity)) (by linarith)
      linarith only [hmain_bw, hmul]
    have h2 : ((pos_succ - 2 : ℕ) : ℝ) <
        1 / L_b + 2 * K_0 * (pos_i : ℝ) * Real.log (n : ℝ) := by
      have hring : (1 / L_b + 2 * K_0 * (pos_i : ℝ) * Real.log (n : ℝ)) * L_b =
          1 + 2 * K_0 * ((pos_i : ℝ) * L_b) * Real.log (n : ℝ) := by
        field_simp
      have hmul_lt : ((pos_succ - 2 : ℕ) : ℝ) * L_b <
          (1 / L_b + 2 * K_0 * (pos_i : ℝ) * Real.log (n : ℝ)) * L_b := by
        linarith only [h1, hring]
      exact lt_of_mul_lt_mul_right hmul_lt hLb_pos.le
    have h3 : (pos_succ : ℝ) / (pos_i : ℝ) < (2 + 1 / L_b + 2 * K_0) * Real.log (n : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]
      have hconst_nn : 0 ≤ 2 + 1 / L_b := by positivity
      have hprod_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) * (pos_i : ℝ) :=
        one_le_mul_of_one_le_of_one_le hlogn_gt1.le hposi_ge1
      have hmul_log : (2 + 1 / L_b) * 1 ≤ (2 + 1 / L_b) * (Real.log (n : ℝ) * (pos_i : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_ge1 hconst_nn
      have hring : (2 + 1 / L_b + 2 * K_0) * Real.log (n : ℝ) * (pos_i : ℝ) =
          (2 + 1 / L_b) * (Real.log (n : ℝ) * (pos_i : ℝ)) +
            2 * K_0 * (pos_i : ℝ) * Real.log (n : ℝ) := by ring
      linarith only [hsucc_eq, h2, hmul_log, hring]
    have hC_le : 2 + 1 / L_b + 2 * K_0 ≤ (mkGapConstants a b).C₆ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hC_mul : (2 + 1 / L_b + 2 * K_0) * Real.log (n : ℝ) ≤
        (mkGapConstants a b).C₆ * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hC_le (by linarith)
    linarith only [h3, hC_mul]

/-! ### Stewart's Theorem -/

/-- **Theorem (`\label{thm:digit-lower-bound}`, Stewart's theorem)**: Let $a, b \ge 2$ be integers
such that $\log a / \log b$ is irrational. Then there exists a constant $C > 0$ (depending only on
$a$ and $b$) such that
\[
  c_b(a^n) > \frac{\log n}{\log \log n + C}
\]
for all sufficiently large $n$. -/
theorem stewart_digit_lower_bound {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hirr : Irrational (Real.log (a : ℝ) / Real.log (b : ℝ))) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Real.log (n : ℝ) / (Real.log (Real.log (n : ℝ)) + C) <
        (nonzeroDigitCount b (a ^ n) : ℝ) := by
  obtain ⟨C₀, hC₀, _, _, hgrowth⟩ := digit_position_growth ha hb hirr
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  set L_b : ℝ := Real.log (b : ℝ)
  have hLb_pos : 0 < L_b := Real.log_pos hb_gt1
  set gc := mkGapConstants a b
  set C : ℝ := max (Real.log gc.C₆) 1
  have hC_pos : 0 < C := by positivity
  set T₁ : ℝ := L_b / C₀
  set T₂ : ℝ := gc.K_m
  set T₃ : ℝ := Real.exp (Real.exp (max 0 (-Real.log (C₀ / L_b) - C)))
  refine ⟨C, hC_pos,
    max 3 (max (Nat.ceil T₁ + 1) (max (Nat.ceil T₂ + 1) (Nat.ceil T₃ + 1))),
    fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hexp1_lt_n : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hn_ge3
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp1_lt_n
    rwa [Real.log_exp] at h
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hden_pos : 0 < Real.log (Real.log (n : ℝ)) + C := by linarith
  have hT₁_lt : T₁ < (n : ℝ) := by
    have hceil : Nat.ceil T₁ + 1 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have h1 : T₁ ≤ (Nat.ceil T₁ : ℝ) := Nat.le_ceil T₁
    have h2 : (Nat.ceil T₁ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
    linarith
  have hT₂_lt : T₂ < (n : ℝ) := by
    have hceil : Nat.ceil T₂ + 1 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have h1 : T₂ ≤ (Nat.ceil T₂ : ℝ) := Nat.le_ceil T₂
    have h2 : (Nat.ceil T₂ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
    linarith
  have hT₃_lt : T₃ < (n : ℝ) := by
    have hceil : Nat.ceil T₃ + 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have h1 : T₃ ≤ (Nat.ceil T₃ : ℝ) := Nat.le_ceil T₃
    have h2 : (Nat.ceil T₃ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
    linarith
  -- Step 1: Decompose `a ^ n` into ordered nonzero base-`b` digits and rule out `k = 1`
  have han_pos : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
  set m : ℕ := (Nat.digits b (a ^ n)).length
  set k : ℕ := nonzeroDigitCount b (a ^ n)
  obtain ⟨hk, d, pos, hd, hpos0, hmono, hbounds, hsum⟩ := exists_ordered_nonzero_digits hb han_pos
  have hk_ge2 : 2 ≤ k := by
    by_contra! hlt
    have hk1 : k = 1 := by omega
    have han_eq : a ^ n = b ^ (m - 1) * d ⟨0, hk⟩ := by
      have hsingle : (∑ j : Fin k, d j * b ^ (m - pos j)) = d ⟨0, hk⟩ * b ^ (m - pos ⟨0, hk⟩) := by
        have hfin : (Finset.univ : Finset (Fin k)) = {⟨0, hk⟩} := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          ext
          omega
        rw [hfin, Finset.sum_singleton]
      conv_lhs => rw [hsum]
      rw [hsingle, hpos0, mul_comm]
    have hlow := (hgrowth n (m - 1) (d ⟨0, hk⟩) han_eq).1
    have hd_lt : (d ⟨0, hk⟩ : ℝ) < (b : ℝ) := by exact_mod_cast (hd ⟨0, hk⟩).2
    have hd_pos : (0 : ℝ) < (d ⟨0, hk⟩ : ℝ) := by
      exact_mod_cast (by have := (hd ⟨0, hk⟩).1; omega)
    have hlog_lt : Real.log (d ⟨0, hk⟩ : ℝ) < L_b := Real.log_lt_log hd_pos hd_lt
    have hLb_lt : L_b < C₀ * (n : ℝ) := by linarith [(div_lt_iff₀ hC₀).mp hT₁_lt]
    linarith
  -- Steps 2–4: Bound every gap ratio `pos i1 / pos i0 < C₆ * log n`
  have hbm_le : b ^ (m - 1) ≤ a ^ n := by
    conv_rhs => rw [hsum]
    exact ordered_sum_ge_leading hk hd hpos0
  let posAt (r : ℕ) : ℕ := if hr : r < k then pos ⟨r, hr⟩ else 1
  have hgap : ∀ i : Fin (k - 1),
      (posAt (i.1 + 1) : ℝ) / (posAt i.1 : ℝ) < gc.C₆ * Real.log (n : ℝ) := by
    intro i
    have hi_lt : i.1 < k - 1 := i.isLt
    let i0 : Fin k := ⟨i.1, by omega⟩
    let i1 : Fin k := ⟨i.1 + 1, by omega⟩
    have hAt0 : posAt i.1 = pos i0 := dite_eq_left (by omega)
    have hAt1 : posAt (i.1 + 1) = pos i1 := dite_eq_left (by omega)
    rw [hAt0, hAt1]
    have hpi1 : 1 ≤ pos i0 := (hbounds i0).1
    have hpim : pos i0 ≤ m := (hbounds i0).2
    have hpsucc_m : pos i1 ≤ m := (hbounds i1).2
    rcases le_or_gt (pos i1) 2 with hps2 | hps3
    · have hps_le : (pos i1 : ℝ) ≤ 2 := by exact_mod_cast hps2
      have hpi_ge : (1 : ℝ) ≤ (pos i0 : ℝ) := by exact_mod_cast hpi1
      have hdiv_le : (pos i1 : ℝ) / (pos i0 : ℝ) ≤ 2 :=
        (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hC₆2 : (2 : ℝ) ≤ gc.C₆ := gc.hC₆_ge2
      nlinarith
    · obtain ⟨hsp, hq_ge, hq_lt, hr_ge, hr_lt⟩ :=
        split_ordered_digits hb hk_ge2 hd hpos0 hmono hbounds i
      rw [← hsum] at hsp
      exact gap_ratio_lt_of_three_le ha hb hn3 hT₂_lt hpi1 hpim hps3 hpsucc_m
        hq_ge hq_lt hr_ge hr_lt hbm_le hsp
  -- Step 5: Telescope `∑ log (posAt (i + 1) / posAt i) = log (pos ⟨k - 1, _⟩)`
  let last : Fin k := ⟨k - 1, by omega⟩
  have hlog_gap : ∀ i ∈ Finset.range (k - 1),
      Real.log (posAt (i + 1) : ℝ) - Real.log (posAt i : ℝ) <
        Real.log (Real.log (n : ℝ)) + C := by
    intro i hi
    have hi_lt : i < k - 1 := Finset.mem_range.mp hi
    let fi : Fin (k - 1) := ⟨i, hi_lt⟩
    have hAt0 : posAt i = pos ⟨i, by omega⟩ := dite_eq_left (by omega)
    have hAt1 : posAt (i + 1) = pos ⟨i + 1, by omega⟩ := dite_eq_left (by omega)
    have hpi_pos : (0 : ℝ) < (posAt i : ℝ) := by
      rw [hAt0]
      exact_mod_cast (by have := (hbounds ⟨i, by omega⟩).1; omega)
    have hps_pos : (0 : ℝ) < (posAt (i + 1) : ℝ) := by
      rw [hAt1]
      exact_mod_cast (by have := (hbounds ⟨i + 1, by omega⟩).1; omega)
    have hC₆_pos : 0 < gc.C₆ := by linarith [gc.hC₆_ge2]
    have h1 := Real.log_lt_log (div_pos hps_pos hpi_pos) (hgap fi)
    rw [Real.log_div (ne_of_gt hps_pos) (ne_of_gt hpi_pos),
      Real.log_mul (ne_of_gt hC₆_pos) (by linarith)] at h1
    have hC_ge : Real.log gc.C₆ ≤ C := le_max_left _ _
    linarith
  have hne_gaps : (Finset.range (k - 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne_gaps hlog_gap
  have htele : (∑ i ∈ Finset.range (k - 1),
      (Real.log (posAt (i + 1) : ℝ) - Real.log (posAt i : ℝ))) =
      Real.log (pos last : ℝ) := by
    rw [sum_sub_succ_range (k - 1) (fun r ↦ Real.log (posAt r : ℝ))]
    have hlast_f : posAt (k - 1) = pos last := dite_eq_left (by omega)
    have hzero_f : posAt 0 = 1 := by simp [posAt, hpos0]
    rw [hlast_f, hzero_f]
    simp
  rw [htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
  -- Apply `digit_position_growth` to `a ^ n = b ^ (m - pos last) * t`
  set t : ℕ := ∑ j : Fin k, d j * b ^ (pos last - pos j)
  have han_t : a ^ n = b ^ (m - pos last) * t := by
    conv_lhs => rw [hsum]
    dsimp only [t]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : j ≤ last := Fin.le_iff_val_le_val.mpr (by have := j.isLt; dsimp only [last]; omega)
    have hpos_le : pos j ≤ pos last := hmono.monotone hj_le
    have hpos_m : pos last ≤ m := (hbounds last).2
    have hexp : (m - pos last) + (pos last - pos j) = m - pos j := by omega
    calc d j * b ^ (m - pos j) = d j * b ^ ((m - pos last) + (pos last - pos j)) := by rw [hexp]
      _ = b ^ (m - pos last) * (d j * b ^ (pos last - pos j)) := by rw [pow_add]; ring
  have ht_lt : t < b ^ pos last := by
    refine sum_digits_lt_pow hb (pos last) Finset.univ d (fun j ↦ pos last - pos j)
      (fun j _ ↦ (hd j).2) (fun j _ ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_)
    · have h1 : 1 ≤ pos j := (hbounds j).1
      have h2 : 1 ≤ pos last := (hbounds last).1
      omega
    · dsimp only at heq
      have hj₁ : pos j₁ ≤ pos last :=
        hmono.monotone (Fin.le_iff_val_le_val.mpr (by have := j₁.isLt; dsimp only [last]; omega))
      have hj₂ : pos j₂ ≤ pos last :=
        hmono.monotone (Fin.le_iff_val_le_val.mpr (by have := j₂.isLt; dsimp only [last]; omega))
      exact hmono.injective (by omega : pos j₁ = pos j₂)
  have ht_pos : 1 ≤ t := by
    have hterm : 1 ≤ d last * b ^ (pos last - pos last) :=
      Nat.mul_pos (by have := (hd last).1; omega) (pow_pos (by omega) _)
    dsimp only [t]
    exact hterm.trans (Finset.single_le_sum (f := fun j ↦ d j * b ^ (pos last - pos j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ last))
  have ht_growth := (hgrowth n (m - pos last) t han_t).1
  have ht_lt_r : (t : ℝ) < (b : ℝ) ^ pos last := by exact_mod_cast ht_lt
  have ht_pos_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlogt_lt : Real.log (t : ℝ) < (pos last : ℝ) * L_b := by
    have h := Real.log_lt_log ht_pos_r ht_lt_r
    rwa [Real.log_pow] at h
  have hposlast_gt : (C₀ / L_b) * (n : ℝ) < (pos last : ℝ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hLb_pos]
    linarith
  have hlog_poslast : Real.log (C₀ / L_b) + Real.log (n : ℝ) < Real.log (pos last : ℝ) := by
    have h1 := Real.log_lt_log (mul_pos (div_pos hC₀ hLb_pos) (by linarith)) hposlast_gt
    rwa [Real.log_mul (ne_of_gt (div_pos hC₀ hLb_pos)) (by linarith)] at h1
  have hT₃_bound : -Real.log (C₀ / L_b) ≤ Real.log (Real.log (n : ℝ)) + C := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hT₃_lt
    rw [Real.log_exp] at h1
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    have h3 : -Real.log (C₀ / L_b) - C ≤ max 0 (-Real.log (C₀ / L_b) - C) := le_max_right _ _
    linarith
  have hk_sub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  rw [hk_sub_cast] at hsum_lt
  rw [div_lt_iff₀ hden_pos]
  nlinarith

/-- **Corollary (`\label{thm:digit-lower-bound}`, digital sum form)**: Let $a, b \ge 2$ be integers
such that $\log a / \log b$ is irrational. Then there exists $C > 0$ (depending only on $a$ and
$b$) such that
\[
  s_b(a^n) > \frac{\log n}{\log \log n + C}
\]
for all sufficiently large $n$. -/
theorem stewart_digitSum_lower_bound {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hirr : Irrational (Real.log (a : ℝ) / Real.log (b : ℝ))) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Real.log (n : ℝ) / (Real.log (Real.log (n : ℝ)) + C) < (Nat.digitSum b (a ^ n) : ℝ) := by
  obtain ⟨C, hC, n₀, hn₀⟩ := stewart_digit_lower_bound ha hb hirr
  refine ⟨C, hC, n₀, fun n hn ↦ ?_⟩
  have hle : (nonzeroDigitCount b (a ^ n) : ℝ) ≤ (Nat.digitSum b (a ^ n) : ℝ) :=
    Nat.cast_le.mpr (nonzeroDigitCount_le_digitSum b (a ^ n))
  exact lt_of_lt_of_le (hn₀ n hn) hle

end Papers.arxiv_2511_15850
