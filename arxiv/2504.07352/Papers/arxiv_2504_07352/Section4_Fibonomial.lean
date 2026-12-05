module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Interesting Deformed
   $q$-Series Involving The Central Fibonomial Coefficient", arXiv:2504.07352,
   https://arxiv.org/abs/2504.07352. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07352.Section2_3_DeformedQ
public import PaperLib.NumberTheory.FibonacciPolynomial.Fibonomial
import PaperLib.Algebra.LinearRecurrence.Lucas

/-!
# Section 4 and Section 5.1 Preliminaries: Central Fibonomials and Lehmer Rewrites

Formalization of Section 4 (`main.tex` L335–399) and Section 5.1 Type I/II deformed Lehmer series
rewrites (`main.tex` L402–422) of Ronald Orozco López, *Interesting Deformed $q$-Series Involving
The Central Fibonomial Coefficient* (`arXiv:2504.07352v1`), proved under standard Lean axioms.

## Main declarations

* Section 4 (characteristic roots, both Binet branches, reflection law, and central/half-integer
  Fibonomial formulas): `fibConst_add_fibConstConj`, `fibConst_mul_fibConstConj`,
  `fibConstConj_eq_neg_div`, `genFib_natCast`, `lucasU_repeated_root`,
  `lucasU_repeated_root_pm_I_sqrt`, `genFib_neg_cpow_of_real`, `genFibonomial_eq_qPochhammer`,
  `fibonomial_two_mul_self_eq_qBinom`, `central_fibonomial_eq_qPochhammer`,
  `eqn1_bino_half_repaired`, `eqn3_bino_half`, `eqn1_bino_neg_half`, `eqn2_bino_neg_half`.
* Section 5.1 (Type I and Type II deformed Lehmer series rewrites): `deformedLehmerTypeI_rewrite`,
  `deformedLehmerTypeI_rewrite_sum`, `deformedLehmerTypeII_rewrite`,
  `deformedLehmerTypeII_rewrite_sum`.

## Source correspondence

* Section 4 (`arXiv:2504.07352v1`, `main.tex` L335–399): generalized Fibonacci polynomials, both
  distinct-root (`genFib_natCast`) and repeated-root (`lucasU_repeated_root`,
  `lucasU_repeated_root_pm_I_sqrt`, `eqn_binet` L352–357) Binet formulas, reflection law
  (`eqn_neg_fibo` L371), central Fibonomials (`eqn_fibo3`, `eqn_fibo2`, `eqn_stCBC`), and
  $\pm 1/2$ evaluations (`eqn1_bino_(1/2)`, `eqn3_bino_(1/2)`, `eqn1_bino_(-1/2)`,
  `eqn2_bino_(-1/2)`).
* Section 5.1 (`arXiv:2504.07352v1`, `main.tex` L402–422): Type I and Type II deformed Lehmer
  series rewrites (`deformedLehmerTypeI_rewrite`, `deformedLehmerTypeII_rewrite`).
-/

@[expose] public section

namespace Papers.arxiv_2504_07352

/-! ### Central Fibonomial Coefficients (Section 4) and Section 5.1 Rewrites -/

section FibonomialAndLehmerRewrites

/-- Sum of characteristic roots $\varphi_{s,t} + \varphi'_{s,t} = s$. -/
theorem fibConst_add_fibConstConj (s t : ℂ) :
    LucasSequence.fibConst s t + LucasSequence.fibConstConj s t = s :=
  LucasSequence.fibConst_add_fibConstConj s t

/-- Product of characteristic roots $\varphi_{s,t} \varphi'_{s,t} = -t$. -/
theorem fibConst_mul_fibConstConj (s t : ℂ) :
    LucasSequence.fibConst s t * LucasSequence.fibConstConj s t = -t :=
  LucasSequence.fibConst_mul_fibConstConj s t

/-- Conjugate root quotient $\varphi'_{s,t} = -t / \varphi_{s,t}$ when $\varphi_{s,t} \ne 0$. -/
theorem fibConstConj_eq_neg_div {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0) :
    LucasSequence.fibConstConj s t = -t / LucasSequence.fibConst s t :=
  LucasSequence.fibConstConj_eq_neg_div hφ

/-- Natural-number Binet bridge $\{n\}_{s,t} = U_n(s, -t)$ whenever $s^2 + 4 t \ne 0$. -/
theorem genFib_natCast {s t : ℂ} (hdisc : s ^ 2 + 4 * t ≠ 0) (n : ℕ) :
    LucasSequence.genFib s t n = LinearRecurrence.lucasU s (-t) n :=
  LucasSequence.genFib_natCast hdisc n

/-- Repeated-root Binet formula: when `s = 2 * r` and `r ^ 2 = -t` (so `s ^ 2 + 4 * t = 0`),
the $(s, t)$-Fibonacci sequence satisfies $U_{n + 1}(s, -t) = (n + 1) r^n$ for all $n \in
\mathbb{N}$ (and $U_0(s, -t) = 0$). -/
theorem lucasU_repeated_root {s t r : ℂ} (hr : r ^ 2 = -t) (hs : s = 2 * r) (n : ℕ) :
    LinearRecurrence.lucasU s (-t) (n + 1) = ((n + 1 : ℕ) : ℂ) * r ^ n := by
  subst hs
  rw [← hr]
  have hu := LinearRecurrence.isSolution_orderTwo_lucasU (2 * r) (r ^ 2)
  have h := LinearRecurrence.succ_eq_of_isSolution_orderTwo_sq hu n
  simp only [LinearRecurrence.lucasU_zero, LinearRecurrence.lucasU_one, mul_zero, sub_zero,
    zero_add, mul_one] at h
  push_cast
  exact h

/-- Repeated-root Binet formula in the $\pm i \sqrt{t}$ parametrization: whenever `σ = 1 ∨ σ = -1`
and `s = ± 2 i √t`, $U_{n + 1}(s, -t) = (n + 1) (\pm i \sqrt{t})^n$ for all $n \in \mathbb{N}$
(with $U_0(s, -t) = 0$). -/
theorem lucasU_repeated_root_pm_I_sqrt {s t σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hs : s = 2 * (σ * Complex.I * t ^ (1 / 2 : ℂ))) (n : ℕ) :
    LinearRecurrence.lucasU s (-t) (n + 1) =
      ((n + 1 : ℕ) : ℂ) * (σ * Complex.I * t ^ (1 / 2 : ℂ)) ^ n := by
  refine lucasU_repeated_root ?_ hs n
  have hsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ht : (t ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = t := by
    rw [← Complex.cpow_nat_mul]; norm_num
  calc (σ * Complex.I * t ^ (1 / 2 : ℂ)) ^ 2
      = σ ^ 2 * Complex.I ^ 2 * (t ^ (1 / 2 : ℂ)) ^ (2 : ℕ) := by ring
    _ = 1 * (-1) * t := by rw [hsq, Complex.I_sq, ht]
    _ = -t := by ring

/-- Reflection law $\{-\alpha\}_{s,t} = -(-t)^{-\alpha} \{\alpha\}_{s,t}$ for real $s > 0$,
$t \ne 0$, and $s^2 + 4 t > 0$. -/
theorem genFib_neg_cpow_of_real {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (α : ℂ) :
    LucasSequence.genFib (s : ℂ) t (-α) =
      -((-t : ℂ) ^ (-α)) * LucasSequence.genFib s t α :=
  LucasSequence.genFib_neg_cpow_of_real hs ht hdisc α

/-- General $q$-Pochhammer representation of $\left\{\begin{smallmatrix}\alpha\\k
\end{smallmatrix}\right\}_{s,t}$ for real $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$. -/
theorem genFibonomial_eq_qPochhammer {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (α : ℂ) (k : ℕ) :
    LucasSequence.genFibonomial (s : ℂ) t α k =
      (TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (-α)) (LucasSequence.fibRatio s t) k /
          TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) k) *
        (-(LucasSequence.fibConst s t ^ (α - 1) * LucasSequence.fibRatio s t ^ α)) ^ k *
        (LucasSequence.fibConst s t ^ 2 * LucasSequence.fibRatio s t) ^ (-(k.choose 2 : ℤ)) :=
  LucasSequence.genFibonomial_eq_qPochhammer hs ht hdisc α k

/-- Central Fibonomial Gaussian $q$-binomial identity
$\left\{\begin{smallmatrix}2 n\\n\end{smallmatrix}\right\}_{s,t} =
\varphi_{s,t}^{n^2} \binom{2 n}{n}_q$ for real $s > 0$ and $s^2 + 4 t > 0$. -/
theorem fibonomial_two_mul_self_eq_qBinom {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (n : ℕ) :
    LucasSequence.fibonomial (s : ℂ) t (2 * n) n =
      LucasSequence.fibConst s t ^ (n ^ 2) *
        QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n :=
  LucasSequence.fibonomial_two_mul_self_eq_qBinom hs hdisc n

/-- Central Fibonomial $q$-Pochhammer factorization:
$\left\{\begin{smallmatrix}2 n\\n\end{smallmatrix}\right\}_{s,t} =
\varphi_{s,t}^{n^2} \frac{(\sqrt{q}; q)_n (-\sqrt{q}; q)_n (-q; q)_n}{(q; q)_n}$. -/
theorem central_fibonomial_eq_qPochhammer {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (n : ℕ) :
    LucasSequence.fibonomial (s : ℂ) t (2 * n) n =
      LucasSequence.fibConst s t ^ (n ^ 2) *
        (TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
            (LucasSequence.fibRatio s t) n *
          TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
            (LucasSequence.fibRatio s t) n *
          TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n /
          TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) := by
  have hq : ‖LucasSequence.fibRatio (s : ℂ) t‖ < 1 :=
    LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  rw [LucasSequence.fibonomial_two_mul_self_eq_qBinom hs hdisc n,
    LucasSequence.qBinom_two_mul_self_eq_qPochhammer hq n]

private lemma mul_cpow_of_pos_local {a : ℝ} (ha : 0 < a) (b r : ℂ) :
    ((a : ℂ) * b) ^ r = (a : ℂ) ^ r * b ^ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, Complex.zero_cpow hr, mul_zero]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have harg : (a : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg ha.le
  have hlog : Complex.log ((a : ℂ) * b) = Complex.log (a : ℂ) + Complex.log b :=
    Complex.log_mul ha0 hb (by
      rw [harg, zero_add]
      exact ⟨Complex.neg_pi_lt_arg b, Complex.arg_le_pi b⟩)
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hb), Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hb, hlog, add_mul, Complex.exp_add]

private lemma ofReal_sq_cpow_local {r : ℝ} (hr : 0 < r) (α : ℂ) :
    ((r : ℂ) ^ (2 : ℕ)) ^ α = (r : ℂ) ^ (2 * α) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hr2C : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2.ne'
  have hlog_r : Complex.log (r : ℂ) = (Real.log r : ℂ) := by
    apply Complex.ext
    · rw [Complex.log_re, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hr.le]
    · rw [Complex.log_im, Complex.ofReal_im, Complex.arg_ofReal_of_nonneg hr.le]
  have hlog_r2 : Complex.log ((r ^ 2 : ℝ) : ℂ) = (Real.log (r ^ 2) : ℂ) := by
    apply Complex.ext
    · rw [Complex.log_re, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hr2.le]
    · rw [Complex.log_im, Complex.ofReal_im, Complex.arg_ofReal_of_nonneg hr2.le]
  have hcast : ((r : ℂ) ^ (2 : ℕ)) = ((r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.cpow_def_of_ne_zero hr2C, Complex.cpow_def_of_ne_zero hrC, hlog_r2, hlog_r,
    Real.log_pow]
  congr 1
  push_cast
  ring

private lemma neg_real_cpow_eq_fibConst_mul_fibRatio {s t : ℝ} (hs : 0 < s)
    (hdisc : 0 < s ^ 2 + 4 * t) (α : ℂ) :
    (-t : ℂ) ^ α =
      LucasSequence.fibConst s t ^ (2 * α) * LucasSequence.fibRatio s t ^ α := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hφ_re : 0 < φ.re := LucasSequence.fibConst_pos_of_real hs hdisc.le
  have hφ_im : φ.im = 0 := LucasSequence.fibConst_im_of_real hdisc.le
  have hφ_real : φ = (φ.re : ℂ) := Complex.ext rfl hφ_im
  have hmul : (-t : ℂ) = ((φ.re ^ 2 : ℝ) : ℂ) * q := by
    have hm : (-t : ℂ) = φ ^ 2 * q := by
      rw [mul_comm]; exact (LucasSequence.fibRatio_mul_fibConst_sq (s : ℂ) t).symm
    rw [hm]
    conv_lhs => rw [hφ_real]
    push_cast
    rfl
  rw [hmul, mul_cpow_of_pos_local (sq_pos_of_pos hφ_re)]
  have hcast : ((φ.re ^ 2 : ℝ) : ℂ) = (φ.re : ℂ) ^ (2 : ℕ) := by push_cast; rfl
  rw [hcast, ofReal_sq_cpow_local hφ_re, ← hφ_real]

private lemma norm_cpow_ofReal_exp_local {q : ℂ} (hq0 : q ≠ 0) (r : ℝ) :
    ‖q ^ (r : ℂ)‖ = ‖q‖ ^ r := by
  rw [Complex.norm_cpow_of_ne_zero hq0, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Real.exp_zero, div_one]

private lemma qPochhammer_sqrt_ne_zero_local {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ h
  by_cases hq0 : q = 0
  · subst hq0; norm_num at h
  · have hlt : ‖q ^ (1 / 2 : ℂ) * q ^ j‖ < 1 := by
      rw [norm_mul, norm_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_ofReal_exp_local hq0 (1 / 2 : ℝ)]
      have hhalf : ‖q‖ ^ (1 / 2 : ℝ) < 1 :=
        Real.rpow_lt_one (norm_nonneg q) hq (by norm_num : (0 : ℝ) < 1 / 2)
      exact (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg q) _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hhalf
    rw [h, norm_one] at hlt
    exact lt_irrefl 1 hlt

private lemma qPochhammer_neg_sqrt_ne_zero_local {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ h
  by_cases hq0 : q = 0
  · subst hq0; norm_num at h
  · have hlt : ‖-(q ^ (1 / 2 : ℂ)) * q ^ j‖ < 1 := by
      rw [norm_mul, norm_neg, norm_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        norm_cpow_ofReal_exp_local hq0 (1 / 2 : ℝ)]
      have hhalf : ‖q‖ ^ (1 / 2 : ℝ) < 1 :=
        Real.rpow_lt_one (norm_nonneg q) hq (by norm_num : (0 : ℝ) < 1 / 2)
      exact (mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg q) _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hhalf
    rw [h, norm_one] at hlt
    exact lt_irrefl 1 hlt

private lemma qPochhammer_neg_self_ne_zero_local {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (-q) q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j _ h
  have hlt : ‖(-q) * q ^ j‖ < 1 := by
    rw [norm_mul, norm_neg, norm_pow, ← pow_succ']
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero j)
  rw [h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qBinom_two_mul_self_ne_zero_local {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    QAnalogue.qBinom q (2 * n) n ≠ 0 := by
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (n := 2 * n) (k := n) (by omega),
    show 2 * n - n = n by omega]
  exact div_ne_zero (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * n))
    (mul_ne_zero (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n)
      (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n))

/-- Repaired half-integer Fibonomial identity at $\alpha = 1/2$, expressing
$\left\{\begin{smallmatrix}1/2\\n\end{smallmatrix}\right\}_{s,t}$ via $\binom{2n}{n}_q$ for all
$n \in \mathbb{N}$ whenever $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$. -/
theorem eqn1_bino_half_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    LucasSequence.genFibonomial (s : ℂ) t (1 / 2 : ℂ) n =
      -QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
          LucasSequence.fibConst s t ^ ((-3 * (n : ℂ) + 2) / 2) * (-1 : ℂ) ^ n *
          (-t : ℂ) ^ (-(((n : ℂ) - 1) ^ 2 / 2)) *
          (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) /
        (TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
          TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
            (LucasSequence.fibRatio s t) n *
          (1 - (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hφ : φ ≠ 0 := LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  have hq0 : q ≠ 0 := LucasSequence.fibRatio_ne_zero_of_real hs ht hdisc.le
  have hq_lt : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have hsqq0 : q ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hcpow_zpow : (q ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1) = q ^ ((n : ℂ) - 1 / 2) := by
    have h2 : (q ^ (1 / 2 : ℂ)) ^ (2 : ℤ) = q := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← Complex.cpow_nat_mul]; norm_num
    rw [sub_eq_add_neg, zpow_add₀ hsqq0, zpow_mul (q ^ (1 / 2 : ℂ)) 2 (n : ℤ), h2, zpow_neg_one,
      ← Complex.cpow_neg, zpow_natCast, ← Complex.cpow_natCast q n, ← Complex.cpow_add _ _ hq0,
      ← sub_eq_add_neg]
  have hden_ne : 1 - q ^ ((n : ℂ) - 1 / 2) ≠ 0 := by
    intro h
    have hnorm : ‖q ^ ((n : ℂ) - 1 / 2)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
    rw [show ((n : ℂ) - 1 / 2 : ℂ) = (((n : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_ofReal_exp_local hq0 ((n : ℝ) - 1 / 2)] at hnorm
    cases n with
    | zero =>
      have hgt : 1 < ‖q‖ ^ ((0 : ℝ) - 1 / 2) :=
        Real.one_lt_rpow_of_pos_of_lt_one_of_neg (norm_pos_iff.mpr hq0) hq_lt (by norm_num)
      linarith
    | succ m =>
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
      have hlt : ‖q‖ ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) < 1 :=
        Real.rpow_lt_one (norm_nonneg q) hq_lt hpos
      linarith
  have hneg_q_ne : TauCeti.qPochhammer (-q) q n ≠ 0 := qPochhammer_neg_self_ne_zero_local hq_lt n
  have hneg_half_ne : TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n ≠ 0 :=
    qPochhammer_neg_sqrt_ne_zero_local hq_lt n
  have h1_half : 1 - q ^ (-(1 / 2 : ℂ)) = -(q ^ (-(1 / 2 : ℂ))) * (1 - q ^ (1 / 2 : ℂ)) := by
    have hmul : q ^ (-(1 / 2 : ℂ)) * q ^ (1 / 2 : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hq0]; simp
    linear_combination -hmul
  have hφ_comb : φ ^ ((-3 * (n : ℂ) + 2) / 2) * φ ^ (2 * (-(((n : ℂ) - 1) ^ 2 / 2))) =
      φ ^ ((n : ℂ) / 2 - (n : ℂ) ^ 2) := by
    rw [← Complex.cpow_add _ _ hφ]
    congr 1
    ring
  have hq_comb : q ^ (-(1 / 2 : ℂ)) * q ^ ((n : ℂ) * (2 - (n : ℂ)) / 2) =
      q ^ (-(((n : ℂ) - 1) ^ 2 / 2)) := by
    rw [← Complex.cpow_add _ _ hq0]
    congr 1
    ring
  rw [LucasSequence.genFibonomial_half_eq_qBinom_div_qPochhammer hs ht hdisc n,
    neg_real_cpow_eq_fibConst_mul_fibRatio hs hdisc (-(((n : ℂ) - 1) ^ 2 / 2))]
  change ((1 - q ^ (-(1 / 2 : ℂ))) / (1 - q ^ ((n : ℂ) - 1 / 2))) *
      (QAnalogue.qBinom q (2 * n) n /
        (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n)) *
      (-1 : ℂ) ^ n * φ ^ ((n : ℂ) / 2 - (n : ℂ) ^ 2) * q ^ ((n : ℂ) * (2 - (n : ℂ)) / 2) =
    -QAnalogue.qBinom q (2 * n) n * φ ^ ((-3 * (n : ℂ) + 2) / 2) * (-1 : ℂ) ^ n *
        (φ ^ (2 * (-(((n : ℂ) - 1) ^ 2 / 2))) * q ^ (-(((n : ℂ) - 1) ^ 2 / 2))) *
        (1 - q ^ (1 / 2 : ℂ)) /
      (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
        (1 - (q ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1)))
  rw [hcpow_zpow, h1_half]
  calc (-(q ^ (-(1 / 2 : ℂ))) * (1 - q ^ (1 / 2 : ℂ)) / (1 - q ^ ((n : ℂ) - 1 / 2))) *
          (QAnalogue.qBinom q (2 * n) n /
            (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n)) *
          (-1 : ℂ) ^ n * φ ^ ((n : ℂ) / 2 - (n : ℂ) ^ 2) * q ^ ((n : ℂ) * (2 - (n : ℂ)) / 2)
      = -QAnalogue.qBinom q (2 * n) n * φ ^ ((n : ℂ) / 2 - (n : ℂ) ^ 2) * (-1 : ℂ) ^ n *
            (q ^ (-(1 / 2 : ℂ)) * q ^ ((n : ℂ) * (2 - (n : ℂ)) / 2)) * (1 - q ^ (1 / 2 : ℂ)) /
          (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
            (1 - q ^ ((n : ℂ) - 1 / 2))) := by
          field_simp [hden_ne, hneg_q_ne, hneg_half_ne]
    _ = -QAnalogue.qBinom q (2 * n) n *
            (φ ^ ((-3 * (n : ℂ) + 2) / 2) * φ ^ (2 * (-(((n : ℂ) - 1) ^ 2 / 2)))) *
            (-1 : ℂ) ^ n * q ^ (-(((n : ℂ) - 1) ^ 2 / 2)) * (1 - q ^ (1 / 2 : ℂ)) /
          (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
            (1 - q ^ ((n : ℂ) - 1 / 2))) := by
          rw [hφ_comb, hq_comb]
    _ = _ := by ring

/-- Half-integer Fibonomial $q$-Pochhammer identity valid for all $n \in \mathbb{N}$
when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$:
$\left\{\begin{smallmatrix}1/2\\n\end{smallmatrix}\right\}_{s,t} =
\frac{(q^{-1/2}; q)_n}{(q; q)_n} \left(-\varphi_{s,t}^{-1/2} q^{1/2}\right)^n
(-t)^{-\binom{n}{2}}$. -/
theorem eqn3_bino_half {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    LucasSequence.genFibonomial (s : ℂ) t (1 / 2 : ℂ) n =
      (TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (-(1 / 2 : ℂ)))
          (LucasSequence.fibRatio s t) n /
        TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
        (-(LucasSequence.fibConst s t ^ (-(1 / 2 : ℂ)) *
          LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))) ^ n *
        (-t : ℂ) ^ (-(n.choose 2 : ℤ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hφ : φ ≠ 0 := LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  have hq0 : q ≠ 0 := LucasSequence.fibRatio_ne_zero_of_real hs ht hdisc.le
  have hch : 2 * ((n.choose 2 : ℕ) : ℂ) + (n : ℂ) = (n : ℂ) ^ 2 := by
    have hn : 2 * n.choose 2 + n = n ^ 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      cases n with | zero => simp | succ u => simp only [Nat.add_sub_cancel]; ring
    exact_mod_cast hn
  have hpow : (-(φ ^ (-(1 / 2 : ℂ)) * q ^ (1 / 2 : ℂ))) ^ n =
      (-1 : ℂ) ^ n * φ ^ (-(1 / 2 : ℂ) * (n : ℂ)) * q ^ ((1 / 2 : ℂ) * (n : ℂ)) := by
    rw [← neg_one_mul (φ ^ (-(1 / 2 : ℂ)) * q ^ (1 / 2 : ℂ)), mul_pow, mul_pow,
      ← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul, mul_comm (n : ℂ) (-(1 / 2 : ℂ)),
      mul_comm (n : ℂ) (1 / 2 : ℂ), ← mul_assoc]
  have ht_pow : (-t : ℂ) ^ (-(n.choose 2 : ℤ)) =
      φ ^ (2 * (-(n.choose 2 : ℂ))) * q ^ (-(n.choose 2 : ℂ)) := by
    rw [← Complex.cpow_intCast (-t : ℂ) (-(n.choose 2 : ℤ))]
    push_cast
    exact neg_real_cpow_eq_fibConst_mul_fibRatio hs hdisc (-(n.choose 2 : ℂ))
  have hφ_exp : φ ^ (-(1 / 2 : ℂ) * (n : ℂ)) * φ ^ (2 * (-(n.choose 2 : ℂ))) =
      φ ^ ((n : ℂ) / 2 - (n : ℂ) ^ 2) := by
    rw [← Complex.cpow_add _ _ hφ]
    congr 1
    linear_combination -hch
  have hq_exp : q ^ ((1 / 2 : ℂ) * (n : ℂ)) * q ^ (-(n.choose 2 : ℂ)) =
      q ^ ((n : ℂ) * (2 - (n : ℂ)) / 2) := by
    rw [← Complex.cpow_add _ _ hq0]
    congr 1
    linear_combination -hch / 2
  rw [LucasSequence.genFibonomial_half_eq_qPochhammer hs ht hdisc n]
  change (TauCeti.qPochhammer (q ^ (-(1 / 2 : ℂ))) q n / TauCeti.qPochhammer q q n) *
      (-1 : ℂ) ^ n * φ ^ ((n : ℂ) / 2 - (n : ℂ) ^ 2) * q ^ ((n : ℂ) * (2 - (n : ℂ)) / 2) =
    (TauCeti.qPochhammer (q ^ (-(1 / 2 : ℂ))) q n / TauCeti.qPochhammer q q n) *
      (-(φ ^ (-(1 / 2 : ℂ)) * q ^ (1 / 2 : ℂ))) ^ n * (-t : ℂ) ^ (-(n.choose 2 : ℤ))
  rw [hpow, ht_pow]
  calc (TauCeti.qPochhammer (q ^ (-(1 / 2 : ℂ))) q n / TauCeti.qPochhammer q q n) *
          (-1 : ℂ) ^ n * φ ^ ((n : ℂ) / 2 - (n : ℂ) ^ 2) * q ^ ((n : ℂ) * (2 - (n : ℂ)) / 2)
      = (TauCeti.qPochhammer (q ^ (-(1 / 2 : ℂ))) q n / TauCeti.qPochhammer q q n) *
          (-1 : ℂ) ^ n * (φ ^ (-(1 / 2 : ℂ) * (n : ℂ)) * φ ^ (2 * (-(n.choose 2 : ℂ)))) *
          (q ^ ((1 / 2 : ℂ) * (n : ℂ)) * q ^ (-(n.choose 2 : ℂ))) := by
          rw [hφ_exp, hq_exp]
    _ = _ := by ring

/-- Central $q$-binomial factorization at $\alpha = -1/2$ valid for all $n \in \mathbb{N}$
when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$. -/
theorem eqn1_bino_neg_half {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    LucasSequence.genFibonomial (s : ℂ) t (-(1 / 2 : ℂ)) n =
      (-1 : ℂ) ^ n * QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibConst s t ^ (-(n : ℂ) / 2) * (-t : ℂ) ^ (-((n : ℂ) ^ 2 / 2)) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hφ : φ ≠ 0 := LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  have hφ_exp : φ ^ (-(n : ℂ) / 2) * φ ^ (2 * (-((n : ℂ) ^ 2 / 2))) =
      φ ^ (-(n : ℂ) ^ 2 - (n : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hφ]
    congr 1
    ring
  rw [LucasSequence.genFibonomial_neg_half_eq_qBinom_div_qPochhammer hs ht hdisc n,
    neg_real_cpow_eq_fibConst_mul_fibRatio hs hdisc (-((n : ℂ) ^ 2 / 2))]
  change (QAnalogue.qBinom q (2 * n) n /
        (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n)) *
      (-1 : ℂ) ^ n * φ ^ (-(n : ℂ) ^ 2 - (n : ℂ) / 2) * q ^ (-((n : ℂ) ^ 2 / 2)) =
    (-1 : ℂ) ^ n * QAnalogue.qBinom q (2 * n) n *
      (φ ^ (-(n : ℂ) / 2) * (φ ^ (2 * (-((n : ℂ) ^ 2 / 2))) * q ^ (-((n : ℂ) ^ 2 / 2))) /
        (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n))
  rw [← hφ_exp]
  ring

/-- Simplified $q$-Pochhammer representation at $\alpha = -1/2$ valid for all
$n \in \mathbb{N}$ when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$. -/
theorem eqn2_bino_neg_half {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    LucasSequence.genFibonomial (s : ℂ) t (-(1 / 2 : ℂ)) n =
      (-t : ℂ) ^ (-((n : ℂ) ^ 2 / 2)) *
        (TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
            (LucasSequence.fibRatio s t) n /
          TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
        LucasSequence.fibConst s t ^ (-(n : ℂ) / 2) * (-1 : ℂ) ^ n := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hφ : φ ≠ 0 := LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  have hφ_exp : φ ^ (-(n : ℂ) / 2) * φ ^ (2 * (-((n : ℂ) ^ 2 / 2))) =
      φ ^ (-(n : ℂ) ^ 2 - (n : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ hφ]
    congr 1
    ring
  rw [LucasSequence.genFibonomial_neg_half_eq_qPochhammer hs ht hdisc n,
    neg_real_cpow_eq_fibConst_mul_fibRatio hs hdisc (-((n : ℂ) ^ 2 / 2))]
  change (TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n / TauCeti.qPochhammer q q n) *
      (-1 : ℂ) ^ n * φ ^ (-(n : ℂ) ^ 2 - (n : ℂ) / 2) * q ^ (-((n : ℂ) ^ 2 / 2)) =
    φ ^ (2 * (-((n : ℂ) ^ 2 / 2))) * q ^ (-((n : ℂ) ^ 2 / 2)) *
      (TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n / TauCeti.qPochhammer q q n) *
      φ ^ (-(n : ℂ) / 2) * (-1 : ℂ) ^ n
  rw [← hφ_exp]
  ring

private lemma deformedLehmerTypeI_term_eq {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (a : ℕ → ℂ) (u : ℂ) (n : ℕ) :
    a n * u ^ (n.choose 2) * LucasSequence.fibonomial (s : ℂ) t (2 * n) n =
        a n * (LucasSequence.fibConst s t ^ 2 * u) ^ (n.choose 2) *
          QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
          LucasSequence.fibConst s t ^ n ∧
      a n * (LucasSequence.fibConst s t ^ 2 * u) ^ (n.choose 2) *
          QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
          LucasSequence.fibConst s t ^ n =
        a n * (LucasSequence.fibConst s t ^ 2 * u) ^ (n.choose 2) *
          (TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n /
            TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          LucasSequence.fibConst s t ^ n := by
  have hq : ‖LucasSequence.fibRatio (s : ℂ) t‖ < 1 :=
    LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have hsq : n ^ 2 = 2 * n.choose 2 + n := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
  constructor
  · rw [LucasSequence.fibonomial_two_mul_self_eq_qBinom hs hdisc n, hsq, pow_add, pow_mul, mul_pow]
    ring
  · rw [LucasSequence.qBinom_two_mul_self_eq_qPochhammer hq n]

/-- Type I deformed Lehmer series rewrites for infinite series over $\mathbb{C}$ when $s > 0$
and $s^2 + 4 t > 0$. -/
theorem deformedLehmerTypeI_rewrite {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (a : ℕ → ℂ) (u : ℂ) :
    (∑' n : ℕ, a n * u ^ (n.choose 2) * LucasSequence.fibonomial (s : ℂ) t (2 * n) n) =
        (∑' n : ℕ, a n * (LucasSequence.fibConst s t ^ 2 * u) ^ (n.choose 2) *
          QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
          LucasSequence.fibConst s t ^ n) ∧
      (∑' n : ℕ, a n * (LucasSequence.fibConst s t ^ 2 * u) ^ (n.choose 2) *
          QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
          LucasSequence.fibConst s t ^ n) =
        (∑' n : ℕ, a n * (LucasSequence.fibConst s t ^ 2 * u) ^ (n.choose 2) *
          (TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n /
            TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          LucasSequence.fibConst s t ^ n) :=
  ⟨tsum_congr fun n ↦ (deformedLehmerTypeI_term_eq hs hdisc a u n).1,
   tsum_congr fun n ↦ (deformedLehmerTypeI_term_eq hs hdisc a u n).2⟩

/-- Finite-sum form of `deformedLehmerTypeI_rewrite`. -/
theorem deformedLehmerTypeI_rewrite_sum {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (S : Finset ℕ) (a : ℕ → ℂ) (u : ℂ) :
    (∑ n ∈ S, a n * u ^ (n.choose 2) * LucasSequence.fibonomial (s : ℂ) t (2 * n) n) =
        (∑ n ∈ S, a n * (LucasSequence.fibConst s t ^ 2 * u) ^ (n.choose 2) *
          QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
          LucasSequence.fibConst s t ^ n) ∧
      (∑ n ∈ S, a n * (LucasSequence.fibConst s t ^ 2 * u) ^ (n.choose 2) *
          QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
          LucasSequence.fibConst s t ^ n) =
        (∑ n ∈ S, a n * (LucasSequence.fibConst s t ^ 2 * u) ^ (n.choose 2) *
          (TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n /
            TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          LucasSequence.fibConst s t ^ n) :=
  ⟨Finset.sum_congr rfl fun n _ ↦ (deformedLehmerTypeI_term_eq hs hdisc a u n).1,
   Finset.sum_congr rfl fun n _ ↦ (deformedLehmerTypeI_term_eq hs hdisc a u n).2⟩

private lemma deformedLehmerTypeII_term_eq {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (a : ℕ → ℂ) (u : ℂ) (n : ℕ) :
    a n * u ^ (n.choose 2) / LucasSequence.fibonomial (s : ℂ) t (2 * n) n =
        (a n * (LucasSequence.fibConst s t ^ (-2 : ℤ) * u) ^ (n.choose 2) /
          QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n) *
          LucasSequence.fibConst s t ^ (-(n : ℤ)) ∧
      (a n * (LucasSequence.fibConst s t ^ (-2 : ℤ) * u) ^ (n.choose 2) /
          QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n) *
          LucasSequence.fibConst s t ^ (-(n : ℤ)) =
        a n * (LucasSequence.fibConst s t ^ (-2 : ℤ) * u) ^ (n.choose 2) *
          (TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n /
            (TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
                (LucasSequence.fibRatio s t) n *
              TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
                (LucasSequence.fibRatio s t) n *
              TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n)) *
          LucasSequence.fibConst s t ^ (-(n : ℤ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hφ : φ ≠ 0 := LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have hqb : QAnalogue.qBinom q (2 * n) n ≠ 0 := qBinom_two_mul_self_ne_zero_local hq n
  have h1 : TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n ≠ 0 := qPochhammer_sqrt_ne_zero_local hq n
  have h2 : TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n ≠ 0 :=
    qPochhammer_neg_sqrt_ne_zero_local hq n
  have h3 : TauCeti.qPochhammer (-q) q n ≠ 0 := qPochhammer_neg_self_ne_zero_local hq n
  have h4 : TauCeti.qPochhammer q q n ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hsq : n ^ 2 = 2 * n.choose 2 + n := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
  constructor
  · rw [LucasSequence.fibonomial_two_mul_self_eq_qBinom hs hdisc n, hsq, pow_add, pow_mul]
    change a n * u ^ (n.choose 2) /
        ((φ ^ 2) ^ (n.choose 2) * φ ^ n * QAnalogue.qBinom q (2 * n) n) =
      (a n * (φ ^ (-2 : ℤ) * u) ^ (n.choose 2) / QAnalogue.qBinom q (2 * n) n) * φ ^ (-(n : ℤ))
    simp only [mul_pow, zpow_neg, zpow_ofNat, zpow_natCast, inv_pow]
    field_simp [hφ, hqb]
  · rw [LucasSequence.qBinom_two_mul_self_eq_qPochhammer hq n]
    field_simp [h1, h2, h3, h4]

/-- Type II deformed Lehmer series rewrites for infinite series over $\mathbb{C}$ when $s > 0$
and $s^2 + 4 t > 0$. -/
theorem deformedLehmerTypeII_rewrite {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (a : ℕ → ℂ) (u : ℂ) :
    (∑' n : ℕ, a n * u ^ (n.choose 2) / LucasSequence.fibonomial (s : ℂ) t (2 * n) n) =
        (∑' n : ℕ,
          (a n * (LucasSequence.fibConst s t ^ (-2 : ℤ) * u) ^ (n.choose 2) /
            QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n) *
            LucasSequence.fibConst s t ^ (-(n : ℤ))) ∧
      (∑' n : ℕ,
          (a n * (LucasSequence.fibConst s t ^ (-2 : ℤ) * u) ^ (n.choose 2) /
            QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n) *
            LucasSequence.fibConst s t ^ (-(n : ℤ))) =
        (∑' n : ℕ,
          a n * (LucasSequence.fibConst s t ^ (-2 : ℤ) * u) ^ (n.choose 2) *
            (TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n /
              (TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
                  (LucasSequence.fibRatio s t) n *
                TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
                  (LucasSequence.fibRatio s t) n *
                TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n)) *
            LucasSequence.fibConst s t ^ (-(n : ℤ))) :=
  ⟨tsum_congr fun n ↦ (deformedLehmerTypeII_term_eq hs hdisc a u n).1,
   tsum_congr fun n ↦ (deformedLehmerTypeII_term_eq hs hdisc a u n).2⟩

/-- Finite-sum form of `deformedLehmerTypeII_rewrite`. -/
theorem deformedLehmerTypeII_rewrite_sum {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (S : Finset ℕ) (a : ℕ → ℂ) (u : ℂ) :
    (∑ n ∈ S, a n * u ^ (n.choose 2) / LucasSequence.fibonomial (s : ℂ) t (2 * n) n) =
        (∑ n ∈ S,
          (a n * (LucasSequence.fibConst s t ^ (-2 : ℤ) * u) ^ (n.choose 2) /
            QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n) *
            LucasSequence.fibConst s t ^ (-(n : ℤ))) ∧
      (∑ n ∈ S,
          (a n * (LucasSequence.fibConst s t ^ (-2 : ℤ) * u) ^ (n.choose 2) /
            QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n) *
            LucasSequence.fibConst s t ^ (-(n : ℤ))) =
        (∑ n ∈ S,
          a n * (LucasSequence.fibConst s t ^ (-2 : ℤ) * u) ^ (n.choose 2) *
            (TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n /
              (TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
                  (LucasSequence.fibRatio s t) n *
                TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
                  (LucasSequence.fibRatio s t) n *
                TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n)) *
            LucasSequence.fibConst s t ^ (-(n : ℤ))) :=
  ⟨Finset.sum_congr rfl fun n _ ↦ (deformedLehmerTypeII_term_eq hs hdisc a u n).1,
   Finset.sum_congr rfl fun n _ ↦ (deformedLehmerTypeII_term_eq hs hdisc a u n).2⟩

end FibonomialAndLehmerRewrites

end Papers.arxiv_2504_07352
