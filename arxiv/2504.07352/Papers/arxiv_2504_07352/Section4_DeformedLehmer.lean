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

public import Papers.arxiv_2504_07352.Section4_Fibonomial

/-!
# Section 5: Deformed Lehmer $q$-Series (`arXiv:2504.07352v1`)

Formalization of Section 5 (`main.tex` L402–790) of Ronald Orozco López, *Interesting Deformed
$q$-Series Involving The Central Fibonomial Coefficient* (`arXiv:2504.07352v1`), covering the
$u$-deformed $(s, t)$-binomial function $\mathbf{R}_\alpha(x; u \mid s, t)$, its deformed basic
hypergeometric and deformed $q$-exponential representations, and the eight deformed $q$-analogues
of the Lehmer series of Type I.

## Main declarations

* Section 5.1: `deformedBinomFn`, `deformedBinomFn_def`, `deformedBinomFn_zero_right`,
  `theo_rep_dbhs`, `summable_norm_deformedBinomFn_term`, `summable_deformedBinomFn_term`,
  `theo_rep_deformedQExp`.
* Section 5.2: `summable_dfg_iden1_term`, `theo_dfg_iden1_repaired`, `summable_dfg_iden2_term`,
  `theo_dfg_iden2`, `theo_dfg_iden3`, `theo_dfg_iden4`, `theo_dfg_iden5_repaired`,
  `theo_dfg_iden6`, `theo_dfg_iden7_repaired`, `theo_dfg_iden8_repaired`, `theo_dfg_iden8_div_x`.

## Source correspondence & errata

* Section 5.1 (`main.tex` L423–464): $\mathbf{R}_\alpha$, `theo_rep_dbhs`, and repaired
  `theo_rep_deformedQExp` (requiring $\lVert q^{-\alpha} \rVert < 1$ and $\lVert u / t \rVert < 1$
  or ($\lVert u / t \rVert \le 1$ and $\lVert \varphi_{s,t}^{\alpha - 1} q^\alpha x \rVert < 1$)).
* Section 5.2 (`main.tex` L468–790): `theo_dfg_iden1`–`theo_dfg_iden8` via `deformedBinomFn`,
  Jackson $q$-integration, and $x D_q$, with repaired statements in `theo_dfg_iden1_repaired`
  (minus sign and $\varphi_{s,t}$), `theo_dfg_iden5_repaired` ($(1 - q)^3$),
  `theo_dfg_iden7_repaired` ($(1 - q)$ and second ${}_1\Phi_0$ sign), and
  `theo_dfg_iden8_repaired` / `theo_dfg_iden8_div_x` ($n = 0$, $x$, and $\sqrt{-t\varphi_{s,t}}$).
-/

@[expose] public section

namespace Papers.arxiv_2504_07352

/-! ### Private Algebraic and Convergence Helpers -/

section Helpers

private lemma mul_cpow_of_pos_sec4 {a : ℝ} (ha : 0 < a) (b r : ℂ) :
    ((a : ℂ) * b) ^ r = (a : ℂ) ^ r * b ^ r := by
  rcases eq_or_ne r 0 with rfl | hr; · simp
  rcases eq_or_ne b 0 with rfl | hb; · rw [mul_zero, Complex.zero_cpow hr, mul_zero]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hb), Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hb, Complex.log_mul ha0 hb (by
      rw [Complex.arg_ofReal_of_nonneg ha.le, zero_add]
      exact ⟨Complex.neg_pi_lt_arg b, Complex.arg_le_pi b⟩), add_mul, Complex.exp_add]

private lemma ofReal_sq_cpow_sec4 {r : ℝ} (hr : 0 < r) (α : ℂ) :
    ((r : ℂ) ^ (2 : ℕ)) ^ α = (r : ℂ) ^ (2 * α) := by
  have hlog : ∀ {y : ℝ}, 0 < y → Complex.log (y : ℂ) = (Real.log y : ℂ) := fun hy ↦ Complex.ext
    (by rw [Complex.log_re, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hy.le])
    (by rw [Complex.log_im, Complex.ofReal_im, Complex.arg_ofReal_of_nonneg hy.le])
  rw [show (r : ℂ) ^ (2 : ℕ) = ((r ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hr).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    hlog (sq_pos_of_pos hr), hlog hr, Real.log_pow]
  congr 1; push_cast; ring

private lemma neg_t_cpow_eq {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) (α : ℂ) :
    (-t : ℂ) ^ α = LucasSequence.fibConst s t ^ (2 * α) * LucasSequence.fibRatio s t ^ α := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  have hφ_re : 0 < φ.re := LucasSequence.fibConst_pos_of_real hs hdisc.le
  have hφ_real : φ = (φ.re : ℂ) := Complex.ext rfl (LucasSequence.fibConst_im_of_real hdisc.le)
  have hmul : (-t : ℂ) = ((φ.re ^ 2 : ℝ) : ℂ) * LucasSequence.fibRatio s t := by
    calc (-t : ℂ) = φ ^ 2 * LucasSequence.fibRatio s t := by
          rw [mul_comm]; exact (LucasSequence.fibRatio_mul_fibConst_sq (s : ℂ) t).symm
      _ = (φ.re : ℂ) ^ 2 * LucasSequence.fibRatio s t := by rw [← hφ_real]
      _ = ((φ.re ^ 2 : ℝ) : ℂ) * LucasSequence.fibRatio s t := by push_cast; rfl
  rw [hmul, mul_cpow_of_pos_sec4 (sq_pos_of_pos hφ_re),
    show ((φ.re ^ 2 : ℝ) : ℂ) = (φ.re : ℂ) ^ (2 : ℕ) by push_cast; rfl,
    ofReal_sq_cpow_sec4 hφ_re, ← hφ_real]

private lemma neg_t_mul_fibConst_half {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) :
    ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) =
      (-t : ℂ) ^ (1 / 2 : ℂ) * LucasSequence.fibConst s t ^ (1 / 2 : ℂ) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  have hφ_re : 0 < φ.re := LucasSequence.fibConst_pos_of_real hs hdisc.le
  have hφ_real : φ = (φ.re : ℂ) := Complex.ext rfl (LucasSequence.fibConst_im_of_real hdisc.le)
  rw [mul_comm (-t : ℂ) φ]; conv_lhs => rw [hφ_real]
  rw [mul_cpow_of_pos_sec4 hφ_re, ← hφ_real, mul_comm]

private lemma neg_t_half_eq_fibConst_mul_sqrt {s t : ℝ} (hs : 0 < s)
    (hdisc : 0 < s ^ 2 + 4 * t) :
    (-t : ℂ) ^ (1 / 2 : ℂ) =
      LucasSequence.fibConst s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) := by
  rw [neg_t_cpow_eq hs hdisc (1 / 2 : ℂ), mul_one_div_cancel two_ne_zero, Complex.cpow_one]

private lemma neg_t_mul_fibConst_half_ne_zero {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) :
    ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht))
    (LucasSequence.fibConst_ne_zero_of_real hs hdisc.le)))

private lemma one_sub_fibRatio_ne_zero {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) :
    1 - LucasSequence.fibRatio (s : ℂ) t ≠ 0 :=
  sub_ne_zero.mpr (LucasSequence.fibRatio_ne_one_of_real hs hdisc).symm

private lemma one_sub_pow_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ}
    (hk : k ≠ 0) : 1 - q ^ k ≠ 0 := by
  intro h; have hlt : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma norm_sqrt_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ (1 / 2 : ℂ)‖ < 1 := by
  by_cases hq0 : q = 0
  · subst hq0; norm_num
  · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_of_ne_zero hq0,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_lt_one (norm_nonneg q) hq (by norm_num : (0 : ℝ) < 1 / 2)

private lemma qPochhammer_ne_zero_of_norm_lt_one {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1)
    (n : ℕ) : TauCeti.qPochhammer a q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ h
  have hlt : ‖a * q ^ j‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha
  rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma qPochhammer_neg_sqrt_ne_zero_sec4 {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n ≠ 0 :=
  qPochhammer_ne_zero_of_norm_lt_one (by rw [norm_neg]; exact norm_sqrt_lt_one hq) hq n

private lemma qPochhammer_neg_self_ne_zero_sec4 {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer (-q) q n ≠ 0 :=
  qPochhammer_ne_zero_of_norm_lt_one (by rw [norm_neg]; exact hq) hq n

private lemma qPochhammer_pow_mul_sqrt_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k n : ℕ) :
    TauCeti.qPochhammer (q ^ k * q ^ (1 / 2 : ℂ)) q n ≠ 0 :=
  qPochhammer_ne_zero_of_norm_lt_one (by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt (norm_sqrt_lt_one hq)) hq n

private lemma qPochhammer_neg_pow_mul_sqrt_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k n : ℕ) :
    TauCeti.qPochhammer (-(q ^ k * q ^ (1 / 2 : ℂ))) q n ≠ 0 :=
  qPochhammer_ne_zero_of_norm_lt_one (by
    rw [norm_neg, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt (norm_sqrt_lt_one hq)) hq n

private lemma qPochhammer_pow_ne_zero_sec4 {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m)
    (n : ℕ) : TauCeti.qPochhammer (q ^ m) q n ≠ 0 :=
  qPochhammer_ne_zero_of_norm_lt_one
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne') hq n

private lemma huz_mul_q_of_huz {q u z : ℂ} (hq : ‖q‖ < 1)
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖q * z‖ < 1) := by
  rcases huz with hu | ⟨hu, hz⟩
  · exact Or.inl hu
  · exact Or.inr ⟨hu,
      by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg z) hq.le).trans_lt hz⟩

private lemma huz_mul_u_of_huz {u z : ℂ} (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖u * z‖ < 1) := by
  rcases huz with hu | ⟨hu, hz⟩
  · exact Or.inl hu
  · exact Or.inr ⟨hu,
      by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg z) hu).trans_lt hz⟩

end Helpers

/-! ### Section 5.1: The $u$-Deformed $(s, t)$-Binomial Function $\mathbf{R}_\alpha$ -/

section Section5_1

/-- The $u$-deformed $(s, t)$-binomial function
$\mathbf{R}_\alpha(x; u \mid s, t) =
\sum_{n = 0}^\infty \left\{\begin{smallmatrix}\alpha\\n\end{smallmatrix}\right\}_{s,t}
u^{\binom{n}{2}} x^n$. -/
noncomputable def deformedBinomFn (s t : ℝ) (α x u : ℂ) : ℂ :=
  ∑' n : ℕ, LucasSequence.genFibonomial s t α n * u ^ (n.choose 2) * x ^ n

/-- Defining series formula for `deformedBinomFn`. -/
theorem deformedBinomFn_def (s t : ℝ) (α x u : ℂ) :
    deformedBinomFn s t α x u =
      ∑' n : ℕ, LucasSequence.genFibonomial s t α n * u ^ (n.choose 2) * x ^ n := rfl

/-- Evaluation at $x = 0$: $\mathbf{R}_\alpha(0; u \mid s, t) = 1$. -/
@[simp, grind =]
theorem deformedBinomFn_zero_right (s t : ℝ) (α u : ℂ) :
    deformedBinomFn s t α 0 u = 1 := by
  rw [deformedBinomFn_def, tsum_eq_single 0]
  · simp
  · intro n hn; rw [zero_pow hn, mul_zero]

private lemma deformedBinomFn_term_eq_dbhs {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (α x u : ℂ) (n : ℕ) :
    LucasSequence.genFibonomial s t α n * u ^ (n.choose 2) * x ^ n =
      QCalculus.deformedBasicHypergeomTerm ![LucasSequence.fibRatio s t ^ (-α)] ![]
        (LucasSequence.fibRatio s t) (-u / t)
        (-(LucasSequence.fibConst s t ^ (α - 1) * LucasSequence.fibRatio s t ^ α * x)) n := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hprod : φ ^ 2 * q = -t := by
    rw [mul_comm]; exact LucasSequence.fibRatio_mul_fibConst_sq (s : ℂ) t
  rw [LucasSequence.genFibonomial_eq_qPochhammer hs ht hdisc α n, hprod,
    QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
  simp only [show ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = (0 : ℤ) from rfl, zpow_zero, mul_one,
    Matrix.cons_val_zero]
  rw [show (-u / (t : ℂ)) ^ (n.choose 2) = (-t : ℂ) ^ (-(n.choose 2 : ℤ)) * u ^ (n.choose 2) by
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv,
        show (-u * (t : ℂ)⁻¹) = (-t : ℂ)⁻¹ * u by ring, mul_pow, inv_pow],
    show (-(φ ^ (α - 1) * q ^ α * x)) ^ n = (-(φ ^ (α - 1) * q ^ α)) ^ n * x ^ n by
      rw [show -(φ ^ (α - 1) * q ^ α * x) = (-(φ ^ (α - 1) * q ^ α)) * x by ring, mul_pow]]
  ring

/-- DBHS representation of $\mathbf{R}_\alpha(x; u \mid s, t)$, holding unconditionally as a `tsum`
identity when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$:
$\mathbf{R}_\alpha(x; u \mid s, t) =
{}_1\Phi_0(q^{-\alpha}; -; q, -u / t, -\varphi_{s,t}^{\alpha - 1} q^\alpha x)$. -/
theorem theo_rep_dbhs {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (α x u : ℂ) :
    deformedBinomFn s t α x u =
      QCalculus.deformedBasicHypergeom ![LucasSequence.fibRatio s t ^ (-α)] ![]
        (LucasSequence.fibRatio s t) (-u / t)
        (-(LucasSequence.fibConst s t ^ (α - 1) * LucasSequence.fibRatio s t ^ α * x)) := by
  rw [deformedBinomFn_def, QCalculus.deformedBasicHypergeom_def]
  exact tsum_congr (deformedBinomFn_term_eq_dbhs hs ht hdisc α x u)

/-- Absolute summability of the defining series for `deformedBinomFn` whenever $s > 0$, $t \ne 0$,
$s^2 + 4 t > 0$, and either $\lVert u / t \rVert < 1$ or
($\lVert u / t \rVert \le 1$ and $\lVert \varphi_{s,t}^{\alpha - 1} q^\alpha x \rVert < 1$). -/
theorem summable_norm_deformedBinomFn_term {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) {α x u : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧
        ‖LucasSequence.fibConst s t ^ (α - 1) * LucasSequence.fibRatio s t ^ α * x‖ < 1)) :
    Summable fun n : ℕ ↦ ‖LucasSequence.genFibonomial s t α n * u ^ (n.choose 2) * x ^ n‖ := by
  have hux' : ‖-u / (t : ℂ)‖ < 1 ∨
      (‖-u / (t : ℂ)‖ ≤ 1 ∧
        ‖-(LucasSequence.fibConst s t ^ (α - 1) * LucasSequence.fibRatio s t ^ α * x)‖ < 1) := by
    simpa only [neg_div, norm_neg] using hux
  exact (QCalculus.summable_norm_deformedBasicHypergeomTerm_of_eq_succ (r := 1) (s := 0) rfl
    ![LucasSequence.fibRatio s t ^ (-α)] (b := ![])
    (LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc) (fun j ↦ Fin.elim0 j) hux').congr
    fun n ↦ by rw [deformedBinomFn_term_eq_dbhs hs ht hdisc α x u n]

/-- Summability of the defining series for `deformedBinomFn`. -/
theorem summable_deformedBinomFn_term {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) {α x u : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧
        ‖LucasSequence.fibConst s t ^ (α - 1) * LucasSequence.fibRatio s t ^ α * x‖ < 1)) :
    Summable fun n : ℕ ↦ LucasSequence.genFibonomial s t α n * u ^ (n.choose 2) * x ^ n :=
  (summable_norm_deformedBinomFn_term hs ht hdisc hux).of_norm

/-- Repaired deformed $q$-exponential representation of $\mathbf{R}_\alpha(x; u \mid s, t)$: for
$s > 0$, $t \ne 0$, $s^2 + 4 t > 0$, $\lVert q^{-\alpha} \rVert < 1$, and either
$\lVert u / t \rVert < 1$ or ($\lVert u / t \rVert \le 1$ and
$\lVert \varphi_{s,t}^{\alpha - 1} q^\alpha x \rVert < 1$),
$\mathbf{R}_\alpha(x; u \mid s, t) =
(q^{-\alpha}; q)_\infty \sum_{n = 0}^\infty \frac{(q^{-\alpha})^n}{(q; q)_n}
\mathrm{e}_q(-\varphi_{s,t}^{\alpha - 1} q^{\alpha + n} x, -u / t)$. -/
theorem theo_rep_deformedQExp {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {α x u : ℂ} (hα : ‖LucasSequence.fibRatio s t ^ (-α)‖ < 1)
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧
        ‖LucasSequence.fibConst s t ^ (α - 1) * LucasSequence.fibRatio s t ^ α * x‖ < 1)) :
    deformedBinomFn s t α x u =
      TauCeti.qPochhammerInf (LucasSequence.fibRatio s t ^ (-α)) (LucasSequence.fibRatio s t) *
        ∑' n : ℕ,
          ((LucasSequence.fibRatio s t ^ (-α)) ^ n /
              TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
            QCalculus.deformedQExp (LucasSequence.fibRatio s t) (-u / t)
              (-(LucasSequence.fibConst s t ^ (α - 1) *
                LucasSequence.fibRatio s t ^ (α + n) * x)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hq0 : q ≠ 0 := LucasSequence.fibRatio_ne_zero_of_real hs ht hdisc.le
  have hux' : ‖-u / (t : ℂ)‖ < 1 ∨
      (‖-u / (t : ℂ)‖ ≤ 1 ∧ ‖-(φ ^ (α - 1) * q ^ α * x)‖ < 1) := by
    simpa only [neg_div, norm_neg] using hux
  rw [theo_rep_dbhs hs ht hdisc α x u,
    theo_1Phi0 (LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc) hα hux']
  congr 1; refine tsum_congr fun n ↦ ?_; congr 2
  rw [Complex.cpow_add α n hq0, Complex.cpow_natCast]; ring

end Section5_1

/-! ### Section 5.2: Deformed $q$-Analogues of Lehmer Series -/

section Section5_2

private lemma one_sub_sqrt_zpow_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    1 - (q ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1) ≠ 0 := by
  rw [show (q ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1) = q ^ ((n : ℂ) - 1 / 2) by
    rw [sub_eq_add_neg, zpow_add₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)),
      zpow_mul (q ^ (1 / 2 : ℂ)) 2 (n : ℤ),
      show (q ^ (1 / 2 : ℂ)) ^ (2 : ℤ) = q by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← Complex.cpow_nat_mul]; norm_num,
      zpow_neg_one, ← Complex.cpow_neg, zpow_natCast, ← Complex.cpow_natCast q n,
      ← Complex.cpow_add _ _ hq0, ← sub_eq_add_neg]]
  intro h
  have hnorm : ‖q ^ ((n : ℂ) - 1 / 2)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [show ((n : ℂ) - 1 / 2 : ℂ) = (((n : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_of_ne_zero hq0, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Real.exp_zero, div_one] at hnorm
  cases n with
  | zero =>
    linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg (norm_pos_iff.mpr hq0) hq
      (by norm_num : ((0 : ℝ) - 1 / 2) < 0)]
  | succ m =>
    linarith [Real.rpow_lt_one (norm_nonneg q) hq
      (by push_cast; linarith : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - 1 / 2)]

private lemma one_sub_sqrt_ne_zero_sec4 {q : ℂ} (hq : ‖q‖ < 1) : 1 - q ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h; have hlt := norm_sqrt_lt_one hq; rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma two_mul_choose_two_add_eq (n : ℕ) :
    2 * ((n.choose 2 : ℕ) : ℂ) + (n : ℂ) = (n : ℂ) ^ 2 := by
  have hn : 2 * n.choose 2 + n = n ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    cases n with | zero => simp | succ u => simp only [Nat.add_sub_cancel]; ring
  exact_mod_cast hn

private lemma neg_div_pow_choose_two (u : ℂ) (t : ℝ) (n : ℕ) :
    (-u / (t : ℂ)) ^ (n.choose 2) = (-t : ℂ) ^ (-(n.choose 2 : ℂ)) * u ^ (n.choose 2) := by
  rw [div_eq_mul_inv, show (-u * (t : ℂ)⁻¹) = (-t : ℂ)⁻¹ * u by ring, mul_pow,
    ← Complex.cpow_neg_one (-t : ℂ), ← Complex.cpow_nat_mul]
  congr 1; ring_nf

private lemma dfg_iden1_term_eq {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (u x : ℂ) (n : ℕ) :
    QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-1 : ℂ) ^ n * (-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            (1 - (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) *
          (LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) ^ n) =
      -((-t : ℂ) ^ (1 / 2 : ℂ)) /
          ((1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * LucasSequence.fibConst s t) *
        (LucasSequence.genFibonomial s t (1 / 2 : ℂ) n * u ^ (n.choose 2) * x ^ n) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have hφ : φ ≠ 0 := LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  have hq0 : q ≠ 0 := LucasSequence.fibRatio_ne_zero_of_real hs ht hdisc.le
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have htC : (-t : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht)
  have h1sqq : 1 - sqq ≠ 0 := one_sub_sqrt_ne_zero_sec4 hq
  have hnq_ne : TauCeti.qPochhammer (-q) q n ≠ 0 := qPochhammer_neg_self_ne_zero_sec4 hq n
  have hnsq_ne : TauCeti.qPochhammer (-sqq) q n ≠ 0 := qPochhammer_neg_sqrt_ne_zero_sec4 hq n
  have hden_ne : 1 - sqq ^ (2 * (n : ℤ) - 1) ≠ 0 := one_sub_sqrt_zpow_ne_zero hq0 hq n
  rw [eqn1_bino_half_repaired hs ht hdisc n]
  change QAnalogue.qBinom q (2 * n) n *
        ((-1 : ℂ) ^ n * (-u / (t : ℂ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-sqq) q n *
            (1 - sqq ^ (2 * (n : ℤ) - 1))) *
          (φ ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) ^ n) =
      -((-t : ℂ) ^ (1 / 2 : ℂ)) / ((1 - sqq) * φ) *
        ((-QAnalogue.qBinom q (2 * n) n * φ ^ ((-3 * (n : ℂ) + 2) / 2) * (-1 : ℂ) ^ n *
            (-t : ℂ) ^ (-(((n : ℂ) - 1) ^ 2 / 2)) * (1 - sqq) /
          (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-sqq) q n *
            (1 - sqq ^ (2 * (n : ℤ) - 1)))) * u ^ (n.choose 2) * x ^ n)
  have hch := two_mul_choose_two_add_eq n
  have hx_pow : (φ ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) ^ n =
      φ ^ (-(3 * (n : ℂ) / 2)) * (-t : ℂ) ^ ((n : ℂ) / 2) * x ^ n := by
    rw [mul_pow, mul_pow, ← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul,
      show (n : ℂ) * -(3 / 2 : ℂ) = -(3 * (n : ℂ) / 2) by ring,
      show (n : ℂ) * (1 / 2 : ℂ) = (n : ℂ) / 2 by ring]
  have ht_exp : (-t : ℂ) ^ (1 / 2 : ℂ) * (-t : ℂ) ^ (-(((n : ℂ) - 1) ^ 2 / 2)) =
      (-t : ℂ) ^ (-(n.choose 2 : ℂ)) * (-t : ℂ) ^ ((n : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ htC, ← Complex.cpow_add _ _ htC]; congr 1; linear_combination hch / 2
  have hφ_exp : φ ^ ((-3 * (n : ℂ) + 2) / 2) = φ * φ ^ (-(3 * (n : ℂ) / 2)) := by
    rw [show (-3 * (n : ℂ) + 2) / 2 = (1 : ℂ) + -(3 * (n : ℂ) / 2) by ring,
      Complex.cpow_add _ _ hφ, Complex.cpow_one]
  rw [neg_div_pow_choose_two, hx_pow]
  have hfac : -((-t : ℂ) ^ (1 / 2 : ℂ)) / ((1 - sqq) * φ) *
        ((-QAnalogue.qBinom q (2 * n) n * φ ^ ((-3 * (n : ℂ) + 2) / 2) * (-1 : ℂ) ^ n *
            (-t : ℂ) ^ (-(((n : ℂ) - 1) ^ 2 / 2)) * (1 - sqq) /
          (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-sqq) q n *
            (1 - sqq ^ (2 * (n : ℤ) - 1)))) * u ^ (n.choose 2) * x ^ n) =
      QAnalogue.qBinom q (2 * n) n * ((-1 : ℂ) ^ n * u ^ (n.choose 2) * x ^ n *
          ((-t : ℂ) ^ (1 / 2 : ℂ) * (-t : ℂ) ^ (-(((n : ℂ) - 1) ^ 2 / 2))) *
          φ ^ ((-3 * (n : ℂ) + 2) / 2) / (φ * (TauCeti.qPochhammer (-q) q n *
            TauCeti.qPochhammer (-sqq) q n * (1 - sqq ^ (2 * (n : ℤ) - 1))))) := by
    field_simp [hφ, h1sqq, hnq_ne, hnsq_ne, hden_ne]
  rw [hfac, ht_exp, hφ_exp]
  field_simp [hφ, hnq_ne, hnsq_ne, hden_ne]

/-- Summability of the series in `theo_dfg_iden1_repaired` whenever $s > 0$, $t \ne 0$,
$s^2 + 4 t > 0$, and either $\lVert u / t \rVert < 1$ or
($\lVert u / t \rVert \le 1$ and $\lVert \varphi_{s,t}^{-1/2} q^{1/2} x \rVert < 1$). -/
theorem summable_dfg_iden1_term {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧
        ‖LucasSequence.fibConst s t ^ (-(1 / 2 : ℂ)) *
          LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) * x‖ < 1)) :
    Summable fun n : ℕ ↦
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-1 : ℂ) ^ n * (-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            (1 - (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) *
          (LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) ^ n) := by
  have hux' : ‖u / t‖ < 1 ∨ (‖u / t‖ ≤ 1 ∧ ‖LucasSequence.fibConst s t ^ ((1 / 2 : ℂ) - 1) *
      LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) * x‖ < 1) := by
    simpa only [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num] using hux
  exact ((summable_deformedBinomFn_term hs ht hdisc hux').mul_left (-((-t : ℂ) ^ (1 / 2 : ℂ)) /
    ((1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * LucasSequence.fibConst s t))).congr
    fun n ↦ (dfg_iden1_term_eq hs ht hdisc u x n).symm

/-- Repaired first deformed $q$-Lehmer identity, fixing the overall minus sign and the factor
$\varphi_{s,t}$ (in place of $\sqrt{\varphi_{s,t}}$) on the right-hand side, holding
unconditionally as a `tsum` equality for $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$. -/
theorem theo_dfg_iden1_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (u x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-1 : ℂ) ^ n * (-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            (1 - (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) *
          (LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) ^ n)) =
      -((-t : ℂ) ^ (1 / 2 : ℂ)) /
          ((1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * LucasSequence.fibConst s t) *
        QCalculus.deformedBasicHypergeom ![LucasSequence.fibRatio s t ^ (-(1 / 2 : ℂ))] ![]
          (LucasSequence.fibRatio s t) (-u / t)
          (-(LucasSequence.fibConst s t ^ (-(1 / 2 : ℂ)) *
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) * x)) := by
  rw [tsum_congr (dfg_iden1_term_eq hs ht hdisc u x), tsum_mul_left, ← deformedBinomFn_def,
    theo_rep_dbhs hs ht hdisc (1 / 2 : ℂ) x u, show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num]

private lemma dfg_iden2_arg_eq {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) (x : ℂ) :
    -(LucasSequence.fibConst s t ^ (-(1 / 2 : ℂ) - 1) *
        LucasSequence.fibRatio s t ^ (-(1 / 2 : ℂ)) * (-4 * x)) =
      4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hφ : φ ≠ 0 := LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  have hφ32 : φ * φ ^ (1 / 2 : ℂ) = φ ^ (3 / 2 : ℂ) := by
    calc φ * φ ^ (1 / 2 : ℂ) = φ ^ (1 : ℂ) * φ ^ (1 / 2 : ℂ) := by rw [Complex.cpow_one]
      _ = φ ^ (3 / 2 : ℂ) := by rw [← Complex.cpow_add _ _ hφ]; norm_num
  rw [neg_t_mul_fibConst_half hs hdisc, neg_t_half_eq_fibConst_mul_sqrt hs hdisc,
    show φ * q ^ (1 / 2 : ℂ) * φ ^ (1 / 2 : ℂ) = φ ^ (3 / 2 : ℂ) * q ^ (1 / 2 : ℂ) by
      rw [mul_right_comm, hφ32],
    show -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_neg]
  ring

private lemma dfg_iden2_term_eq_binom {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (u x : ℂ) (n : ℕ) :
    QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n) =
      LucasSequence.genFibonomial s t (-(1 / 2 : ℂ)) n * u ^ (n.choose 2) * (-4 * x) ^ n := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have htC : (-t : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht)
  have htf_ne : ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) ≠ 0 := neg_t_mul_fibConst_half_ne_zero hs ht hdisc
  have hnsq_ne : TauCeti.qPochhammer (-sqq) q n ≠ 0 := qPochhammer_neg_sqrt_ne_zero_sec4 hq n
  have hnq_ne : TauCeti.qPochhammer (-q) q n ≠ 0 := qPochhammer_neg_self_ne_zero_sec4 hq n
  rw [eqn1_bino_neg_half hs ht hdisc n]
  change QAnalogue.qBinom q (2 * n) n * ((-u / (t : ℂ)) ^ (n.choose 2) /
      (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
      (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n) =
    ((-1 : ℂ) ^ n * QAnalogue.qBinom q (2 * n) n * (φ ^ (-(n : ℂ) / 2) *
      (-t : ℂ) ^ (-((n : ℂ) ^ 2 / 2)) / (TauCeti.qPochhammer (-sqq) q n *
        TauCeti.qPochhammer (-q) q n))) * u ^ (n.choose 2) * (-4 * x) ^ n
  have hch := two_mul_choose_two_add_eq n
  have hm1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have ht_pow_ne : (-t : ℂ) ^ ((n : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl htC)
  have hφ_pow_ne : φ ^ ((n : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (LucasSequence.fibConst_ne_zero_of_real hs hdisc.le))
  rw [neg_div_pow_choose_two, div_pow,
    show (((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n = (-t : ℂ) ^ ((n : ℂ) / 2) * φ ^ ((n : ℂ) / 2) by
      rw [neg_t_mul_fibConst_half hs hdisc, mul_pow, ← Complex.cpow_nat_mul,
        ← Complex.cpow_nat_mul, show (n : ℂ) * (1 / 2 : ℂ) = (n : ℂ) / 2 by ring],
    show φ ^ (-(n : ℂ) / 2) = (φ ^ ((n : ℂ) / 2))⁻¹ by rw [← Complex.cpow_neg]; congr 1; ring,
    show (-t : ℂ) ^ (-((n : ℂ) ^ 2 / 2)) =
      (-t : ℂ) ^ (-(n.choose 2 : ℂ)) * ((-t : ℂ) ^ ((n : ℂ) / 2))⁻¹ by
      rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ htC]; congr 1; linear_combination hch / 2,
    show (-4 * x) ^ n = (-1 : ℂ) ^ n * (4 * x) ^ n by
      rw [show (-4 * x) = (-1 : ℂ) * (4 * x) by ring, mul_pow]]
  field_simp [hnsq_ne, hnq_ne, htf_ne, ht_pow_ne, hφ_pow_ne]
  calc QAnalogue.qBinom q (2 * n) n * (-t : ℂ) ^ (-(n.choose 2 : ℂ)) * u ^ (n.choose 2) *
          (4 * x) ^ n
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * QAnalogue.qBinom q (2 * n) n *
          (-t : ℂ) ^ (-(n.choose 2 : ℂ)) * u ^ (n.choose 2) * (4 * x) ^ n := by rw [hm1, one_mul]
    _ = _ := by ring

private lemma dfg_iden2_term_eq_dbhs {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (u x : ℂ) (n : ℕ) :
    QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n) =
      QCalculus.deformedBasicHypergeomTerm ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
        (LucasSequence.fibRatio s t) (-u / t)
        (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) n := by
  rw [dfg_iden2_term_eq_binom hs ht hdisc u x n,
    deformedBinomFn_term_eq_dbhs hs ht hdisc (-(1 / 2 : ℂ)) (-4 * x) u n,
    neg_neg, dfg_iden2_arg_eq hs hdisc x]

/-- Absolute summability of the series in `theo_dfg_iden2` whenever $s > 0$, $t \ne 0$,
$s^2 + 4 t > 0$, and either $\lVert u / t \rVert < 1$ or
($\lVert u / t \rVert \le 1$ and $\lVert 4 x / \sqrt{-t \varphi_{s,t}} \rVert < 1$). -/
theorem summable_norm_dfg_iden2_term {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    Summable fun n : ℕ ↦
      ‖QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)‖ := by
  have hux' : ‖-u / (t : ℂ)‖ < 1 ∨
      (‖-u / (t : ℂ)‖ ≤ 1 ∧
        ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1) := by
    simpa only [neg_div, norm_neg] using hux
  exact (QCalculus.summable_norm_deformedBasicHypergeomTerm_of_eq_succ (r := 1) (s := 0) rfl
    ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] (b := ![])
    (LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc) (fun j ↦ Fin.elim0 j) hux').congr
    fun n ↦ by rw [dfg_iden2_term_eq_dbhs hs ht hdisc u x n]

/-- Summability of the series in `theo_dfg_iden2`. -/
theorem summable_dfg_iden2_term {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    Summable fun n : ℕ ↦
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n) :=
  (summable_norm_dfg_iden2_term hs ht hdisc hux).of_norm

/-- Second deformed $q$-Lehmer identity, holding unconditionally as a `tsum` equality for
$s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q
\frac{(-u / t)^{\binom{n}{2}}}{(-\sqrt{q}; q)_n (-q; q)_n}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^n =
{}_1\Phi_0(\sqrt{q}; -; q, -u / t, 4 x / \sqrt{-t \varphi_{s,t}})$. -/
theorem theo_dfg_iden2 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (u x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      QCalculus.deformedBasicHypergeom ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
        (LucasSequence.fibRatio s t) (-u / t)
        (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  rw [tsum_congr (dfg_iden2_term_eq_binom hs ht hdisc u x), ← deformedBinomFn_def,
    theo_rep_dbhs hs ht hdisc (-(1 / 2 : ℂ)) (-4 * x) u, neg_neg, dfg_iden2_arg_eq hs hdisc x]

private noncomputable def dfg_iden2_c (s t : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
    ((-u / t) ^ (n.choose 2) /
      (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
          (LucasSequence.fibRatio s t) n *
        TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
      (4 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)

private noncomputable def dfg_iden2_d (s t : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  (-u / t) ^ (n.choose 2) *
    (TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
        (LucasSequence.fibRatio s t) n /
      TauCeti.qPochhammer (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
      (4 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)

private lemma dfg_iden2_c_mul_pow (s t : ℝ) (u x : ℂ) (n : ℕ) :
    dfg_iden2_c s t u n * x ^ n =
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n) := by
  dsimp only [dfg_iden2_c]
  rw [show 4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) =
    (4 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) * x by ring, mul_pow]; ring

private lemma dfg_iden2_c_eq_d {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (u : ℂ) (n : ℕ) : dfg_iden2_c s t u n = dfg_iden2_d s t u n := by
  have h2 := dfg_iden2_term_eq_dbhs hs ht hdisc u 1 n
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_one, Fin.prod_univ_zero, mul_one] at h2
  simp only [show ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = (0 : ℤ) from rfl, zpow_zero, mul_one,
    Matrix.cons_val_zero] at h2
  simpa only [dfg_iden2_c, dfg_iden2_d, mul_one] using h2

private lemma dfg_iden2_c_norm_summable {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    Summable fun n : ℕ ↦ ‖dfg_iden2_c s t u n * x ^ n‖ :=
  (summable_norm_dfg_iden2_term hs ht hdisc hux).congr fun n ↦ by rw [dfg_iden2_c_mul_pow]

/-- Third deformed $q$-Lehmer identity, proved via Jackson $q$-integration
(`jacksonIntegral_zero_tsum`) applied to `theo_dfg_iden2`:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q
\frac{(-u / t)^{\binom{n}{2}}}{(-\sqrt{q}; q)_n (-q; q)_n (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\frac{1}{1 - q} {}_2\Phi_1(\sqrt{q}, q; q^2; q, -u / t, 4 x / \sqrt{-t \varphi_{s,t}})$. -/
theorem theo_dfg_iden3 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (1 / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ), LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2]
          (LucasSequence.fibRatio s t) (-u / t)
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have h1q : 1 - q ≠ 0 := one_sub_fibRatio_ne_zero hs hdisc
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  by_cases hx : x = 0
  · subst hx
    rw [show (4 * (0 : ℂ) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) = 0 by simp,
      QCalculus.deformedBasicHypergeom_zero_right, mul_one, tsum_eq_single 0]
    · simp
    · intro n hn; rw [zero_pow hn, mul_zero, mul_zero]
  · have hfun : (fun θ : ℂ ↦ ∑' n : ℕ, dfg_iden2_c s t u n * θ ^ n) =
        fun θ : ℂ ↦ ∑' n : ℕ, dfg_iden2_d s t u n * θ ^ n := by
      ext θ; exact tsum_congr fun n ↦ by rw [dfg_iden2_c_eq_d hs ht hdisc]
    have hc_norm := dfg_iden2_c_norm_summable hs ht hdisc hux
    have hd_norm : Summable fun n : ℕ ↦ ‖dfg_iden2_d s t u n * x ^ n‖ :=
      hc_norm.congr fun n ↦ by rw [dfg_iden2_c_eq_d hs ht hdisc]
    have hint := congrArg (fun f ↦ QCalculus.jacksonIntegral q f x) hfun
    rw [jacksonIntegral_zero_tsum hq hc_norm, jacksonIntegral_zero_tsum hq hd_norm] at hint
    have hL_eq : (∑' n : ℕ, dfg_iden2_c s t u n * x ^ (n + 1) * (1 - q) / (1 - q ^ (n + 1))) =
        (x * (1 - q)) * ∑' n : ℕ, QAnalogue.qBinom q (2 * n) n *
          ((-u / t) ^ (n.choose 2) /
            (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n *
              (1 - q ^ (n + 1))) * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n) := by
      rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      have hnsq_ne : TauCeti.qPochhammer (-sqq) q n ≠ 0 := qPochhammer_neg_sqrt_ne_zero_sec4 hq n
      have hnq_ne : TauCeti.qPochhammer (-q) q n ≠ 0 := qPochhammer_neg_self_ne_zero_sec4 hq n
      have h1qn : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
      rw [pow_succ' x n, mul_left_comm (dfg_iden2_c s t u n) x, dfg_iden2_c_mul_pow]
      change (x * (QAnalogue.qBinom q (2 * n) n * ((-u / t) ^ (n.choose 2) /
            (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
            (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n))) * (1 - q) / (1 - q ^ (n + 1)) =
        x * (1 - q) * _
      field_simp [hnsq_ne, hnq_ne, h1qn]
    have hR_eq : (∑' n : ℕ, dfg_iden2_d s t u n * x ^ (n + 1) * (1 - q) / (1 - q ^ (n + 1))) =
        x * QCalculus.deformedBasicHypergeom ![sqq, q] ![q ^ 2] q (-u / t)
          (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) := by
      rw [QCalculus.deformedBasicHypergeom_def, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
        Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) from rfl, zpow_zero, mul_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hqq_ne : TauCeti.qPochhammer q q n ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
      have hq2_ne : TauCeti.qPochhammer (q ^ 2) q n ≠ 0 :=
        qPochhammer_pow_ne_zero_sec4 hq (by omega : 0 < 2) n
      have h1qn : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
      have hsub := one_sub_div_one_sub_pow_succ hq n
      have hq2_eq : TauCeti.qPochhammer (q ^ 2) q n =
          (1 - q ^ (n + 1)) / (1 - q) * TauCeti.qPochhammer q q n := by
        rw [div_eq_div_iff h1qn hq2_ne] at hsub; field_simp [h1q]; linear_combination hsub
      dsimp only [dfg_iden2_d]
      change ((-u / t) ^ (n.choose 2) * (TauCeti.qPochhammer sqq q n / TauCeti.qPochhammer q q n *
          (4 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n)) * x ^ (n + 1) * (1 - q) / (1 - q ^ (n + 1)) = _
      rw [show 4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
        (4 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) * x by ring, mul_pow, pow_succ' x n, hq2_eq]
      field_simp [h1q, h1qn, hqq_ne]
    rw [hL_eq, hR_eq] at hint
    have hint' : (1 - q) * ∑' n : ℕ, QAnalogue.qBinom q (2 * n) n *
        ((-u / t) ^ (n.choose 2) / (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n *
          (1 - q ^ (n + 1))) * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n) =
        QCalculus.deformedBasicHypergeom ![sqq, q] ![q ^ 2] q (-u / t)
          (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) :=
      mul_left_cancel₀ hx (by linear_combination hint)
    rw [← hint', ← mul_assoc, one_div_mul_cancel h1q, one_mul]

private lemma dfg_iden4_rhs_summable {s t : ℝ} (hs : 0 < s)
    (hdisc : 0 < s ^ 2 + 4 * t) {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    Summable fun n : ℕ ↦
      ‖QCalculus.deformedBasicHypergeomTerm
        ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
          LucasSequence.fibRatio s t, LucasSequence.fibRatio s t]
        ![LucasSequence.fibRatio s t ^ 2, LucasSequence.fibRatio s t ^ 2]
        (LucasSequence.fibRatio s t) (-u / t)
        (-4 * u * x / ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) n‖ := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have hb : ∀ j : Fin 2, ∀ k : ℕ, ![q ^ 2, q ^ 2] j * q ^ k ≠ 1 := by
    intro j k hj
    rw [show ![q ^ 2, q ^ 2] j = q ^ 2 by fin_cases j <;> rfl, ← pow_add] at hj
    exact one_sub_pow_ne_zero_of_norm_lt_one hq (by omega) (sub_eq_zero.mpr hj.symm)
  have hux' : ‖-u / (t : ℂ)‖ < 1 ∨
      (‖-u / (t : ℂ)‖ ≤ 1 ∧ ‖-4 * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))‖ < 1) := by
    rw [show -4 * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
        (-u / t) * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring,
      neg_div, norm_neg, neg_mul, norm_neg]
    exact huz_mul_u_of_huz hux
  exact QCalculus.summable_norm_deformedBasicHypergeomTerm_of_eq_succ (r := 3) (s := 2) rfl
    ![q * q ^ (1 / 2 : ℂ), q, q] (b := ![q ^ 2, q ^ 2]) hq hb hux'

private lemma dfg_iden4_lhs_term_eq_rhs_term {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (u x : ℂ) (n : ℕ) :
    QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((-u / t) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1) *
            (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1)) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((1 - LucasSequence.fibRatio s t) ^ 2 *
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) *
        QCalculus.deformedBasicHypergeomTerm
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t, LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2, LucasSequence.fibRatio s t ^ 2]
          (LucasSequence.fibRatio s t) (-u / t)
          (-4 * u * x / ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) n := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have h1q : 1 - q ≠ 0 := one_sub_fibRatio_ne_zero hs hdisc
  have h1qn : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
  have hqq_ne : TauCeti.qPochhammer q q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hq2_ne : TauCeti.qPochhammer (q ^ 2) q n ≠ 0 :=
    qPochhammer_pow_ne_zero_sec4 hq (by omega : 0 < 2) n
  have hnsq_ne : TauCeti.qPochhammer (-sqq) q (n + 1) ≠ 0 :=
    qPochhammer_neg_sqrt_ne_zero_sec4 hq (n + 1)
  have hnq_ne : TauCeti.qPochhammer (-q) q (n + 1) ≠ 0 :=
    qPochhammer_neg_self_ne_zero_sec4 hq (n + 1)
  have htf_ne : ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) ≠ 0 := neg_t_mul_fibConst_half_ne_zero hs ht hdisc
  rw [LucasSequence.qBinom_two_mul_self_eq_qPochhammer hq (n + 1),
    QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [show ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = (0 : ℤ) from rfl, zpow_zero, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  change (TauCeti.qPochhammer sqq q (n + 1) * TauCeti.qPochhammer (-sqq) q (n + 1) *
        TauCeti.qPochhammer (-q) q (n + 1) / TauCeti.qPochhammer q q (n + 1)) *
      ((-u / (t : ℂ)) ^ ((n + 1).choose 2) / (TauCeti.qPochhammer (-sqq) q (n + 1) *
        TauCeti.qPochhammer (-q) q (n + 1) * (1 - q ^ (n + 1))) *
        (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1)) =
    (4 * (1 - sqq) * x / ((1 - q) ^ 2 * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) *
      ((-u / (t : ℂ)) ^ (n.choose 2) * (TauCeti.qPochhammer (q * sqq) q n *
          TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q n /
          (TauCeti.qPochhammer q q n *
          (TauCeti.qPochhammer (q ^ 2) q n * TauCeti.qPochhammer (q ^ 2) q n)) *
        (-4 * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) ^ n))
  have hsub := one_sub_div_one_sub_pow_succ hq n
  have hq2_eq : TauCeti.qPochhammer (q ^ 2) q n =
      (1 - q ^ (n + 1)) / (1 - q) * TauCeti.qPochhammer q q n := by
    rw [div_eq_div_iff h1qn hq2_ne] at hsub; field_simp [h1q]; linear_combination hsub
  rw [show (n + 1).choose 2 = n.choose 2 + n by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm], pow_add,
    show TauCeti.qPochhammer sqq q (n + 1) = (1 - sqq) * TauCeti.qPochhammer (q * sqq) q n by
      rw [TauCeti.qPochhammer_succ_left, mul_comm sqq q],
    show TauCeti.qPochhammer q q (n + 1) = TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) by
      rw [TauCeti.qPochhammer_succ, ← pow_succ'],
    show -4 * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      (-u / (t : ℂ)) * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring,
    mul_pow, pow_succ (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) n, hq2_eq]
  field_simp [h1q, h1qn, hqq_ne, hnsq_ne, hnq_ne, htf_ne]

/-- Fourth deformed $q$-Lehmer identity, proved via Jackson $q$-integration
(`jacksonIntegral_zero_tsum`) applied to `theo_dfg_iden2`:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(-u / t)^{\binom{n + 1}{2}}}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{(1 - q)^2 \sqrt{-t \varphi_{s,t}}}
{}_3\Phi_2\left(q \sqrt{q}, q, q; q^2, q^2; q, -\frac{u}{t},
\frac{-4 u x}{t \sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem theo_dfg_iden4 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((-u / t) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1) *
            (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((1 - LucasSequence.fibRatio s t) ^ 2 *
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t, LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2, LucasSequence.fibRatio s t ^ 2]
          (LucasSequence.fibRatio s t) (-u / t)
          (-4 * u * x / ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  by_cases hx : x = 0
  · subst hx; simp
  · have hfun : (fun θ : ℂ ↦ ∑' n : ℕ, dfg_iden2_c s t u (n + 1) * θ ^ n) =
        fun θ : ℂ ↦ ∑' n : ℕ, dfg_iden2_d s t u (n + 1) * θ ^ n := by
      ext θ; exact tsum_congr fun n ↦ by rw [dfg_iden2_c_eq_d hs ht hdisc]
    have hc_norm : Summable fun n : ℕ ↦ ‖dfg_iden2_c s t u (n + 1) * x ^ n‖ := by
      have hs2 := (summable_nat_add_iff 1).mpr (dfg_iden2_c_norm_summable hs ht hdisc hux)
      refine (hs2.mul_left ‖x‖⁻¹).congr fun n ↦ ?_
      have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      simp only [pow_succ' x n, norm_mul]; field_simp [hx0]
    have hd_norm : Summable fun n : ℕ ↦ ‖dfg_iden2_d s t u (n + 1) * x ^ n‖ :=
      hc_norm.congr fun n ↦ by rw [dfg_iden2_c_eq_d hs ht hdisc]
    have hint := congrArg (fun f ↦ QCalculus.jacksonIntegral q f x) hfun
    rw [jacksonIntegral_zero_tsum hq hc_norm, jacksonIntegral_zero_tsum hq hd_norm] at hint
    have hL_term : ∀ n : ℕ, dfg_iden2_c s t u (n + 1) * x ^ (n + 1) * (1 - q) / (1 - q ^ (n + 1)) =
        (1 - q) * (QAnalogue.qBinom q (2 * (n + 1)) (n + 1) * ((-u / t) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1) *
            (1 - q ^ (n + 1))) * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1))) := by
      intro n
      have hnsq_ne : TauCeti.qPochhammer (-sqq) q (n + 1) ≠ 0 :=
        qPochhammer_neg_sqrt_ne_zero_sec4 hq (n + 1)
      have hnq_ne : TauCeti.qPochhammer (-q) q (n + 1) ≠ 0 :=
        qPochhammer_neg_self_ne_zero_sec4 hq (n + 1)
      have h1qn : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
      rw [dfg_iden2_c_mul_pow]
      change (QAnalogue.qBinom q (2 * (n + 1)) (n + 1) * ((-u / t) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1)) *
          (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1))) * (1 - q) / (1 - q ^ (n + 1)) =
        (1 - q) * _
      field_simp [hnsq_ne, hnq_ne, h1qn]
    have hL_eq :
        (∑' n : ℕ, dfg_iden2_c s t u (n + 1) * x ^ (n + 1) * (1 - q) / (1 - q ^ (n + 1))) =
        (1 - q) * ∑' n : ℕ, QAnalogue.qBinom q (2 * (n + 1)) (n + 1) *
          ((-u / t) ^ ((n + 1).choose 2) /
            (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1) *
              (1 - q ^ (n + 1))) * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1)) := by
      rw [← tsum_mul_left]; exact tsum_congr hL_term
    have hR_eq :
        (∑' n : ℕ, dfg_iden2_d s t u (n + 1) * x ^ (n + 1) * (1 - q) / (1 - q ^ (n + 1))) =
        (1 - q) * ((4 * (1 - sqq) * x / ((1 - q) ^ 2 * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) *
          QCalculus.deformedBasicHypergeom ![q * sqq, q, q] ![q ^ 2, q ^ 2] q (-u / t)
            (-4 * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)))) := by
      rw [QCalculus.deformedBasicHypergeom_def, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [← dfg_iden2_c_eq_d hs ht hdisc, hL_term n,
        dfg_iden4_lhs_term_eq_rhs_term hs ht hdisc u x n]
    rw [hL_eq, hR_eq] at hint
    exact mul_left_cancel₀ (one_sub_fibRatio_ne_zero hs hdisc) hint

/-- Repaired fifth deformed $q$-Lehmer identity, correcting the denominator
$(1 - q)^2 (1 + q)$ to $(1 - q)^3 (1 + q)$, proved via Jackson $q$-integration
(`jacksonIntegral_zero_tsum_succ`) applied to `theo_dfg_iden4`:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(-u / t)^{\binom{n + 1}{2}}}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1}) (1 - q^{n + 2})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{(1 - q)^3 (1 + q) \sqrt{-t \varphi_{s,t}}}
{}_3\Phi_2\left(q \sqrt{q}, q, q; q^2, q^3; q, -\frac{u}{t},
\frac{-4 u x}{t \sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem theo_dfg_iden5_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((-u / t) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1) *
            (1 - LucasSequence.fibRatio s t ^ (n + 1)) *
            (1 - LucasSequence.fibRatio s t ^ (n + 2))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((1 - LucasSequence.fibRatio s t) ^ 3 * (1 + LucasSequence.fibRatio s t) *
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t, LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2, LucasSequence.fibRatio s t ^ 3]
          (LucasSequence.fibRatio s t) (-u / t)
          (-4 * u * x / ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have h1q : 1 - q ≠ 0 := one_sub_fibRatio_ne_zero hs hdisc
  have h1pq : 1 + q ≠ 0 := by
    intro h; linarith [show ‖q‖ = 1 by rw [show q = -1 by linear_combination h, norm_neg, norm_one]]
  have htf_ne : ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) ≠ 0 := neg_t_mul_fibConst_half_ne_zero hs ht hdisc
  by_cases hx : x = 0
  · subst hx; simp
  · let c : ℕ → ℂ := fun n ↦ dfg_iden2_c s t u (n + 1) / (1 - q ^ (n + 1))
    let d : ℕ → ℂ := fun n ↦ (4 * (1 - sqq) / ((1 - q) ^ 2 * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) *
      QCalculus.deformedBasicHypergeomTerm ![q * sqq, q, q] ![q ^ 2, q ^ 2] q (-u / t)
        (-4 * u / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) n
    have hcd : ∀ n : ℕ, c n = d n := fun n ↦ by
      have h4 := dfg_iden4_lhs_term_eq_rhs_term hs ht hdisc u 1 n
      rw [show QAnalogue.qBinom q (2 * (n + 1)) (n + 1) * ((-u / (t : ℂ)) ^ ((n + 1).choose 2) /
            (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1) *
              (1 - q ^ (n + 1))) * (4 * 1 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1)) =
          dfg_iden2_c s t u (n + 1) / (1 - q ^ (n + 1)) by
        dsimp only [dfg_iden2_c]; rw [← div_div]; ring] at h4
      simpa only [c, d, mul_one] using h4
    have hfun : (fun θ : ℂ ↦ ∑' n : ℕ, c n * θ ^ (n + 1)) =
        fun θ : ℂ ↦ ∑' n : ℕ, d n * θ ^ (n + 1) := by
      ext θ; exact tsum_congr fun n ↦ by rw [hcd n]
    have hd_norm : Summable fun n : ℕ ↦ ‖d n * x ^ (n + 1)‖ := by
      refine ((dfg_iden4_rhs_summable hs hdisc hux).mul_left
        ‖4 * (1 - sqq) * x / ((1 - q) ^ 2 * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))‖).congr fun n ↦ ?_
      dsimp only [d]; rw [← norm_mul]; congr 1
      rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.deformedBasicHypergeomTerm_def,
        QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
        show -4 * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
          (-4 * u / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) * x by ring,
        mul_pow, pow_succ' x n]; ring
    have hc_norm : Summable fun n : ℕ ↦ ‖c n * x ^ (n + 1)‖ :=
      hd_norm.congr fun n ↦ by rw [hcd n]
    have hint := congrArg (fun f ↦ QCalculus.jacksonIntegral q f x) hfun
    rw [jacksonIntegral_zero_tsum_succ hq hc_norm,
      jacksonIntegral_zero_tsum_succ hq hd_norm] at hint
    have hL_eq : (∑' n : ℕ, c n * x ^ (n + 2) * (1 - q) / (1 - q ^ (n + 2))) =
        (x * (1 - q)) * ∑' n : ℕ, QAnalogue.qBinom q (2 * (n + 1)) (n + 1) *
          ((-u / t) ^ ((n + 1).choose 2) / (TauCeti.qPochhammer (-sqq) q (n + 1) *
            TauCeti.qPochhammer (-q) q (n + 1) * (1 - q ^ (n + 1)) * (1 - q ^ (n + 2))) *
            (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1)) := by
      rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      have hnsq_ne : TauCeti.qPochhammer (-sqq) q (n + 1) ≠ 0 :=
        qPochhammer_neg_sqrt_ne_zero_sec4 hq (n + 1)
      have hnq_ne : TauCeti.qPochhammer (-q) q (n + 1) ≠ 0 :=
        qPochhammer_neg_self_ne_zero_sec4 hq (n + 1)
      have h1qn1 : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
      have h1qn2 : 1 - q ^ (n + 2) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
      dsimp only [c]
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ' x (n + 1), div_mul_eq_mul_div,
        mul_left_comm (dfg_iden2_c s t u (n + 1)) x, dfg_iden2_c_mul_pow]
      change (x * (QAnalogue.qBinom q (2 * (n + 1)) (n + 1) * ((-u / t) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1)) *
          (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1))) / (1 - q ^ (n + 1))) *
          (1 - q) / (1 - q ^ (n + 2)) = x * (1 - q) * _
      field_simp [hnsq_ne, hnq_ne, h1qn1, h1qn2]
    have hR_eq : (∑' n : ℕ, d n * x ^ (n + 2) * (1 - q) / (1 - q ^ (n + 2))) =
        (x * (1 - q)) * ((4 * (1 - sqq) * x /
            ((1 - q) ^ 3 * (1 + q) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) *
          QCalculus.deformedBasicHypergeom ![q * sqq, q, q] ![q ^ 2, q ^ 3] q (-u / t)
            (-4 * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)))) := by
      rw [QCalculus.deformedBasicHypergeom_def, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_; dsimp only [d]
      rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.deformedBasicHypergeomTerm_def,
        QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def]
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_succ, show ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = (0 : ℤ) from rfl, zpow_zero]
      have hqq_ne : TauCeti.qPochhammer q q n ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
      have hq2_ne : TauCeti.qPochhammer (q ^ 2) q n ≠ 0 :=
        qPochhammer_pow_ne_zero_sec4 hq (by omega : 0 < 2) n
      have h1qn2 : 1 - q ^ (n + 2) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
      have hs1 : TauCeti.qPochhammer (q ^ 2) q (n + 1) =
          TauCeti.qPochhammer (q ^ 2) q n * (1 - q ^ (n + 2)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_add, add_comm 2 n]
      have hs2 : TauCeti.qPochhammer (q ^ 2) q (n + 1) =
          (1 - q ^ 2) * TauCeti.qPochhammer (q ^ 3) q n := by
        rw [TauCeti.qPochhammer_succ_left, show q ^ 2 * q = q ^ 3 by ring]
      have hq3_eq : TauCeti.qPochhammer (q ^ 3) q n =
          (1 - q ^ (n + 2)) * TauCeti.qPochhammer (q ^ 2) q n / ((1 - q) * (1 + q)) := by
        field_simp [h1q, h1pq]; linear_combination hs1 - hs2
      rw [show -4 * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
          (-4 * u / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) * x by ring,
        mul_pow, show n + 2 = (n + 1) + 1 by omega, pow_succ' x (n + 1), hq3_eq]
      field_simp [h1q, h1pq, htf_ne, hqq_ne, hq2_ne, h1qn2]; ring
    rw [hL_eq, hR_eq] at hint
    exact mul_left_cancel₀ (mul_ne_zero hx h1q) hint

private noncomputable def dfg_iden6_rhs_coeff (s t : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) /
      ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
    QCalculus.deformedBasicHypergeomTerm
      ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
      (LucasSequence.fibRatio s t) (-u / t)
      (-4 * u / ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) n

private lemma dfg_iden6_rhs_coeff_mul_pow (s t : ℝ) (u x : ℂ) (n : ℕ) :
    dfg_iden6_rhs_coeff s t u n * x ^ (n + 1) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.deformedBasicHypergeomTerm
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
          (LucasSequence.fibRatio s t) (-u / t)
          (-4 * u * x / ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) n := by
  dsimp only [dfg_iden6_rhs_coeff]
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.deformedBasicHypergeomTerm_def,
    QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    show -4 * u * x / ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) =
      (-4 * u / ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) * x by ring,
    mul_pow, pow_succ' x n]; ring

private lemma dfg_iden6_coeff_eq {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (u : ℂ) (n : ℕ) :
    dfg_iden2_c s t u (n + 1) * (1 - LucasSequence.fibRatio s t ^ (n + 1)) =
      dfg_iden6_rhs_coeff s t u n := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have htf_ne : ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) ≠ 0 := neg_t_mul_fibConst_half_ne_zero hs ht hdisc
  have hqq_ne : TauCeti.qPochhammer q q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have h1qn : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
  have h6 := dfg_iden6_rhs_coeff_mul_pow s t u 1 n
  simp only [mul_one, one_pow] at h6
  rw [dfg_iden2_c_eq_d hs ht hdisc, h6, QCalculus.deformedBasicHypergeomTerm_def,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
  simp only [show ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = (0 : ℤ) from rfl, zpow_zero, mul_one,
    Matrix.cons_val_zero]
  dsimp only [dfg_iden2_d]
  change ((-u / t) ^ ((n + 1).choose 2) * (TauCeti.qPochhammer sqq q (n + 1) /
        TauCeti.qPochhammer q q (n + 1) * (4 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1))) *
      (1 - q ^ (n + 1)) = (4 * (1 - sqq) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) *
    ((-u / t) ^ (n.choose 2) * (TauCeti.qPochhammer (q * sqq) q n / TauCeti.qPochhammer q q n *
      (-4 * u / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) ^ n))
  rw [show (n + 1).choose 2 = n.choose 2 + n by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm],
    pow_add, show TauCeti.qPochhammer sqq q (n + 1) = (1 - sqq) * TauCeti.qPochhammer (q * sqq) q n
      by rw [TauCeti.qPochhammer_succ_left, mul_comm sqq q],
    show TauCeti.qPochhammer q q (n + 1) = TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) by
      rw [TauCeti.qPochhammer_succ, ← pow_succ'],
    show -4 * u / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      (-u / t) * (4 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring,
    mul_pow, pow_succ' (4 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) n]
  field_simp [htf_ne, hqq_ne, h1qn]

private lemma dfg_iden6_rhs_summable {s t : ℝ} (hs : 0 < s)
    (hdisc : 0 < s ^ 2 + 4 * t) {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    Summable fun n : ℕ ↦ dfg_iden6_rhs_coeff s t u n * x ^ (n + 1) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hux' : ‖-u / (t : ℂ)‖ < 1 ∨
      (‖-u / (t : ℂ)‖ ≤ 1 ∧ ‖-4 * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))‖ < 1) := by
    rw [show -4 * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
        (-u / t) * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring,
      neg_div, norm_neg, neg_mul, norm_neg]
    exact huz_mul_u_of_huz hux
  exact ((QCalculus.summable_norm_deformedBasicHypergeomTerm_of_eq_succ (r := 1) (s := 0) rfl
    ![q * q ^ (1 / 2 : ℂ)] (b := ![]) (LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc)
    (fun j ↦ Fin.elim0 j) hux').of_norm.mul_left
    (4 * (1 - q ^ (1 / 2 : ℂ)) * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))).congr
    fun n ↦ (dfg_iden6_rhs_coeff_mul_pow s t u x n).symm

/-- Sixth deformed $q$-Lehmer identity, proved via the Euler $q$-difference operator $x D_q$
(`mul_qDiff_tsum_succ`) applied to `theo_dfg_iden2`:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(1 - q^{n + 1}) (-u / t)^{\binom{n + 1}{2}}}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{\sqrt{-t \varphi_{s,t}}}
{}_1\Phi_0\left(q \sqrt{q}; -; q, -\frac{u}{t},
\frac{-4 u x}{t \sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem theo_dfg_iden6 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) * (-u / t) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1)) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
          (LucasSequence.fibRatio s t) (-u / t)
          (-4 * u * x / ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have hux_q : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * (q * x) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)‖ < 1) := by
    rw [show 4 * (q * x) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
      q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring]
    exact huz_mul_q_of_huz hq hux
  have hcx := (dfg_iden2_c_norm_summable hs ht hdisc hux).of_norm
  have hcqx := (dfg_iden2_c_norm_summable hs ht hdisc hux_q).of_norm
  have hdiff : x * qDiff q (fun θ ↦ ∑' n : ℕ, dfg_iden2_c s t u n * θ ^ n) x =
      x * qDiff q (fun θ ↦ ∑' n : ℕ, dfg_iden2_d s t u n * θ ^ n) x := by
    rw [show (fun θ : ℂ ↦ ∑' n : ℕ, dfg_iden2_c s t u n * θ ^ n) =
      fun θ : ℂ ↦ ∑' n : ℕ, dfg_iden2_d s t u n * θ ^ n from
      funext fun θ ↦ tsum_congr fun n ↦ by rw [dfg_iden2_c_eq_d hs ht hdisc]]
  rw [mul_qDiff_tsum_succ hcx hcqx,
    mul_qDiff_tsum_succ (hcx.congr fun n ↦ by rw [dfg_iden2_c_eq_d hs ht hdisc])
      (hcqx.congr fun n ↦ by rw [dfg_iden2_c_eq_d hs ht hdisc])] at hdiff
  have hL_eq : (∑' n : ℕ, dfg_iden2_c s t u (n + 1) * (1 - q ^ (n + 1)) * x ^ (n + 1)) =
      ∑' n : ℕ, QAnalogue.qBinom q (2 * (n + 1)) (n + 1) *
        ((1 - q ^ (n + 1)) * (-u / t) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q (n + 1) *
            TauCeti.qPochhammer (-q) q (n + 1)) *
          (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1)) :=
    tsum_congr fun n ↦ by rw [mul_right_comm, dfg_iden2_c_mul_pow]; ring
  have hR_eq : (∑' n : ℕ, dfg_iden2_d s t u (n + 1) * (1 - q ^ (n + 1)) * x ^ (n + 1)) =
      (4 * (1 - q ^ (1 / 2 : ℂ)) * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) *
        QCalculus.deformedBasicHypergeom ![q * q ^ (1 / 2 : ℂ)] ![] q (-u / t)
          (-4 * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) := by
    rw [QCalculus.deformedBasicHypergeom_def, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [← dfg_iden6_rhs_coeff_mul_pow, ← dfg_iden6_coeff_eq hs ht hdisc,
      dfg_iden2_c_eq_d hs ht hdisc]
  rw [← hL_eq, ← hR_eq, hdiff]

/-- Repaired seventh deformed $q$-Lehmer identity, restoring the factor $(1 - q)$ in the first
term and fixing the sign in the second ${}_1\Phi_0$ argument, proved via $x D_q$
(`mul_qDiff_tsum_succ`) applied to `theo_dfg_iden6`:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(1 - q^{n + 1})^2 (-u / t)^{\binom{n + 1}{2}}}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - q)(1 - \sqrt{q}) x}{\sqrt{-t \varphi_{s,t}}}
{}_1\Phi_0\left(q \sqrt{q}; -; q, -\frac{u}{t},
\frac{-4 q u x}{t \sqrt{-t \varphi_{s,t}}}\right) +
\frac{4^2 (\sqrt{q}; q)_2 u x^2}{t^2 \varphi_{s,t}}
{}_1\Phi_0\left(q^2 \sqrt{q}; -; q, -\frac{u}{t},
\frac{4 u^2 x}{t^2 \sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem theo_dfg_iden7_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) ^ 2 * (-u / t) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1)) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t) * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
          (LucasSequence.fibRatio s t) (-u / t)
          (-4 * LucasSequence.fibRatio s t * u * x /
            ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) +
      (4 ^ 2 * TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) 2 * u * x ^ 2 /
          ((t : ℂ) ^ 2 * LucasSequence.fibConst s t)) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t ^ 2 * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
          (LucasSequence.fibRatio s t) (-u / t)
          (4 * u ^ 2 * x /
            ((t : ℂ) ^ 2 * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have hq0 : q ≠ 0 := LucasSequence.fibRatio_ne_zero_of_real hs ht hdisc.le
  have hφ : φ ≠ 0 := LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have htf_ne : ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) ≠ 0 := neg_t_mul_fibConst_half_ne_zero hs ht hdisc
  have hux_q : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * (q * x) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)‖ < 1) := by
    rw [show 4 * (q * x) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
      q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring]
    exact huz_mul_q_of_huz hq hux
  let c : ℕ → ℂ := fun m ↦
    match m with | 0 => 0 | n + 1 => dfg_iden2_c s t u (n + 1) * (1 - q ^ (n + 1))
  let d : ℕ → ℂ := fun m ↦ match m with | 0 => 0 | n + 1 => dfg_iden6_rhs_coeff s t u n
  have hcd : ∀ m : ℕ, c m = d m := fun m ↦ by
    cases m with | zero => rfl | succ n => exact dfg_iden6_coeff_eq hs ht hdisc u n
  have hdx_succ := dfg_iden6_rhs_summable hs hdisc hux
  have hdqx_succ := dfg_iden6_rhs_summable hs hdisc hux_q
  have hdx_sum : Summable fun m : ℕ ↦ d m * x ^ m := (summable_nat_add_iff 1).mp hdx_succ
  have hdqx_sum : Summable fun m : ℕ ↦ d m * (q * x) ^ m := (summable_nat_add_iff 1).mp hdqx_succ
  have hcx_sum : Summable fun m : ℕ ↦ c m * x ^ m := hdx_sum.congr fun m ↦ by rw [hcd m]
  have hcqx_sum : Summable fun m : ℕ ↦ c m * (q * x) ^ m := hdqx_sum.congr fun m ↦ by rw [hcd m]
  have hdiff : x * qDiff q (fun θ ↦ ∑' m : ℕ, c m * θ ^ m) x =
      x * qDiff q (fun θ ↦ ∑' m : ℕ, d m * θ ^ m) x := by
    rw [show (fun θ : ℂ ↦ ∑' m : ℕ, c m * θ ^ m) = fun θ : ℂ ↦ ∑' m : ℕ, d m * θ ^ m from
      funext fun θ ↦ tsum_congr fun m ↦ by rw [hcd m]]
  rw [mul_qDiff_tsum_succ hcx_sum hcqx_sum, mul_qDiff_tsum_succ hdx_sum hdqx_sum] at hdiff
  have hL_eq : (∑' n : ℕ, c (n + 1) * (1 - q ^ (n + 1)) * x ^ (n + 1)) =
      ∑' n : ℕ, QAnalogue.qBinom q (2 * (n + 1)) (n + 1) *
        ((1 - q ^ (n + 1)) ^ 2 * (-u / t) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1)) *
          (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1)) :=
    tsum_congr fun n ↦ by
      change dfg_iden2_c s t u (n + 1) * (1 - q ^ (n + 1)) * (1 - q ^ (n + 1)) * x ^ (n + 1) = _
      rw [mul_assoc (dfg_iden2_c s t u (n + 1)), mul_right_comm (dfg_iden2_c s t u (n + 1)),
        dfg_iden2_c_mul_pow]; ring
  let f1 : ℕ → ℂ := fun n ↦ dfg_iden6_rhs_coeff s t u n * ((1 - q) * q ^ n) * x ^ (n + 1)
  let f2 : ℕ → ℂ := fun n ↦ dfg_iden6_rhs_coeff s t u n * (1 - q ^ n) * x ^ (n + 1)
  have hf1_sum : Summable f1 := (hdqx_succ.mul_left ((1 - q) / q)).congr fun n ↦ by
    dsimp only [f1]; rw [mul_pow, pow_succ' q n]; field_simp [hq0]
  have hf2_sum : Summable f2 := (hdx_succ.sub (hdqx_succ.mul_left q⁻¹)).congr fun n ↦ by
    dsimp only [f2]; rw [mul_pow, pow_succ' q n]; field_simp [hq0]
  have hR_split : (∑' n : ℕ, d (n + 1) * (1 - q ^ (n + 1)) * x ^ (n + 1)) =
      (∑' n : ℕ, f1 n) + (∑' n : ℕ, f2 n) := by
    rw [← hf1_sum.tsum_add hf2_sum]; refine tsum_congr fun n ↦ ?_
    change dfg_iden6_rhs_coeff s t u n * (1 - q ^ (n + 1)) * x ^ (n + 1) = f1 n + f2 n
    dsimp only [f1, f2]; rw [pow_succ' q n]; ring
  have hR1 : (∑' n : ℕ, f1 n) =
      (4 * (1 - q) * (1 - sqq) * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) *
        QCalculus.deformedBasicHypergeom ![q * sqq] ![] q (-u / t)
          (-4 * q * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) := by
    rw [QCalculus.deformedBasicHypergeom_one_zero_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; dsimp only [f1, dfg_iden6_rhs_coeff]
    rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
      Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
    simp only [show ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = (0 : ℤ) from rfl, zpow_zero, mul_one,
      Matrix.cons_val_zero]
    rw [show -4 * q * u * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      q * ((-4 * u / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) * x) by ring,
      mul_pow, mul_pow, pow_succ' x n]; ring
  have hR2 : (∑' n : ℕ, f2 n) =
      (4 ^ 2 * TauCeti.qPochhammer sqq q 2 * u * x ^ 2 / ((t : ℂ) ^ 2 * φ)) *
        QCalculus.deformedBasicHypergeom ![q ^ 2 * sqq] ![] q (-u / t)
          (4 * u ^ 2 * x / ((t : ℂ) ^ 2 * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) := by
    have hf20 : f2 0 = 0 := by dsimp only [f2]; rw [pow_zero, sub_self, mul_zero, zero_mul]
    rw [hf2_sum.tsum_eq_zero_add, hf20, zero_add,
      QCalculus.deformedBasicHypergeom_one_zero_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_; dsimp only [f2, dfg_iden6_rhs_coeff]
    rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
      Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
    simp only [show ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = (0 : ℤ) from rfl, zpow_zero, mul_one,
      Matrix.cons_val_zero]
    have hqq_ne : TauCeti.qPochhammer q q m ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
    have h1qm : 1 - q ^ (m + 1) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
    set R : ℂ := ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)
    have hR0 : R ≠ 0 := htf_ne
    have hR2_sq : R ^ 2 = (-t : ℂ) * φ := by dsimp only [R]; rw [← Complex.cpow_nat_mul]; norm_num
    change (4 * (1 - sqq) / R * ((-u / t) ^ ((m + 1).choose 2) *
          (TauCeti.qPochhammer (q * sqq) q (m + 1) / TauCeti.qPochhammer q q (m + 1) *
            (-4 * u / ((t : ℂ) * R)) ^ (m + 1)))) * (1 - q ^ (m + 1)) * x ^ (m + 1 + 1) =
      4 ^ 2 * TauCeti.qPochhammer sqq q 2 * u * x ^ 2 / ((t : ℂ) ^ 2 * φ) *
        ((-u / t) ^ (m.choose 2) * (TauCeti.qPochhammer (q ^ 2 * sqq) q m /
          TauCeti.qPochhammer q q m * (4 * u ^ 2 * x / ((t : ℂ) ^ 2 * R)) ^ m))
    rw [show (m + 1).choose 2 = m.choose 2 + m by
        rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm], pow_add,
      show TauCeti.qPochhammer (q * sqq) q (m + 1) =
        (1 - q * sqq) * TauCeti.qPochhammer (q ^ 2 * sqq) q m by
        rw [TauCeti.qPochhammer_succ_left, show (q * sqq) * q = q ^ 2 * sqq by ring],
      show TauCeti.qPochhammer q q (m + 1) = TauCeti.qPochhammer q q m * (1 - q ^ (m + 1)) by
        rw [TauCeti.qPochhammer_succ, ← pow_succ'],
      show TauCeti.qPochhammer sqq q 2 = (1 - sqq) * (1 - q * sqq) by
        rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one, pow_one, mul_comm sqq q],
      show 4 * u ^ 2 * x / ((t : ℂ) ^ 2 * R) = (-u / t) * ((-4 * u / ((t : ℂ) * R)) * x) by ring,
      mul_pow, mul_pow, pow_succ' (-4 * u / ((t : ℂ) * R)) m,
      show (m + 1 + 1 : ℕ) = m + 2 by omega, pow_add x m 2]
    field_simp [hR0, hqq_ne, h1qm, htC, hφ]; rw [hR2_sq]; ring
  rw [← hL_eq, hdiff, hR_split, hR1, hR2]

/-- Repaired eighth deformed $q$-Lehmer identity, starting at $n = 0$, matching $x$ on the
left-hand side with $x / (1 - q)$ on the right-hand side, and correcting the hypergeometric
argument to $4 x^2 / \sqrt{-t \varphi_{s,t}}$, proved via even-power Jackson $q$-integration
(`jacksonIntegral_zero_tsum_two_mul`) applied to `theo_dfg_iden2`:
$x \sum_{n = 0}^\infty \binom{2 n}{n}_q
\frac{(-u / t)^{\binom{n}{2}}}{(-\sqrt{q}; q)_n (-q; q)_n (1 - q^{2 n + 1})}
\left(\frac{4 x^2}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\frac{x}{1 - q} {}_3\Phi_2\left(\sqrt{q}, \sqrt{q}, -\sqrt{q}; q \sqrt{q}, -q \sqrt{q}; q,
-\frac{u}{t}, \frac{4 x^2}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem theo_dfg_iden8_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    x * (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1))) *
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (x / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
          (LucasSequence.fibRatio s t) (-u / t)
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  set R : ℂ := ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (LucasSequence.fibRatio_ne_one_of_real hs hdisc).symm
  have hfun : (fun θ : ℂ ↦ ∑' n : ℕ, dfg_iden2_c s t u n * θ ^ (2 * n)) =
      fun θ : ℂ ↦ ∑' n : ℕ, dfg_iden2_d s t u n * θ ^ (2 * n) := by
    ext θ; exact tsum_congr fun n ↦ by rw [dfg_iden2_c_eq_d hs ht hdisc]
  have hc_norm : Summable fun n : ℕ ↦ ‖dfg_iden2_c s t u n * x ^ (2 * n)‖ :=
    (dfg_iden2_c_norm_summable hs ht hdisc hux).congr fun n ↦ by rw [pow_mul]
  have hd_norm : Summable fun n : ℕ ↦ ‖dfg_iden2_d s t u n * x ^ (2 * n)‖ :=
    hc_norm.congr fun n ↦ by rw [dfg_iden2_c_eq_d hs ht hdisc]
  have hint := congrArg (fun f ↦ QCalculus.jacksonIntegral q f x) hfun
  rw [jacksonIntegral_zero_tsum_two_mul hq hc_norm,
    jacksonIntegral_zero_tsum_two_mul hq hd_norm] at hint
  have hL_eq :
      (∑' n : ℕ, dfg_iden2_c s t u n * x ^ (2 * n + 1) * (1 - q) / (1 - q ^ (2 * n + 1))) =
      (1 - q) * (x * ∑' n : ℕ, QAnalogue.qBinom q (2 * n) n *
        ((-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n *
            (1 - q ^ (2 * n + 1))) * (4 * x ^ 2 / R) ^ n)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hnsq_ne : TauCeti.qPochhammer (-sqq) q n ≠ 0 := qPochhammer_neg_sqrt_ne_zero_sec4 hq n
    have hnq_ne : TauCeti.qPochhammer (-q) q n ≠ 0 := qPochhammer_neg_self_ne_zero_sec4 hq n
    have h1q2n : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
    rw [pow_succ' x (2 * n), pow_mul x 2 n, mul_left_comm (dfg_iden2_c s t u n) x,
      dfg_iden2_c_mul_pow]
    change (x * (QAnalogue.qBinom q (2 * n) n * ((-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
          (4 * x ^ 2 / R) ^ n))) * (1 - q) / (1 - q ^ (2 * n + 1)) = (1 - q) * (x * _)
    field_simp [hnsq_ne, hnq_ne, h1q2n]
  have hR_eq :
      (∑' n : ℕ, dfg_iden2_d s t u n * x ^ (2 * n + 1) * (1 - q) / (1 - q ^ (2 * n + 1))) =
      (1 - q) * ((x / (1 - q)) *
        QCalculus.deformedBasicHypergeom ![sqq, sqq, -sqq] ![q * sqq, -(q * sqq)] q (-u / t)
          (4 * x ^ 2 / R)) := by
    rw [QCalculus.deformedBasicHypergeom_def, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_succ, show ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = (0 : ℤ) from rfl, zpow_zero]
    have hqq_ne : TauCeti.qPochhammer q q n ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
    have hqsq_ne : TauCeti.qPochhammer (q * sqq) q n ≠ 0 := by
      simpa only [pow_one] using qPochhammer_pow_mul_sqrt_ne_zero hq 1 n
    have hnqsq_ne : TauCeti.qPochhammer (-(q * sqq)) q n ≠ 0 := by
      simpa only [pow_one] using qPochhammer_neg_pow_mul_sqrt_ne_zero hq 1 n
    have h1q2n : 1 - q ^ (2 * n + 1) ≠ 0 := one_sub_pow_ne_zero_of_norm_lt_one hq (by omega)
    have hsqq2 : sqq ^ 2 = q := by rw [← Complex.cpow_nat_mul]; norm_num
    have hp1 : TauCeti.qPochhammer sqq q n * (1 - sqq * q ^ n) =
        (1 - sqq) * TauCeti.qPochhammer (q * sqq) q n := by
      rw [← TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ_left, mul_comm sqq q]
    have hp2 : TauCeti.qPochhammer (-sqq) q n * (1 + sqq * q ^ n) =
        (1 + sqq) * TauCeti.qPochhammer (-(q * sqq)) q n := by
      rw [show 1 + sqq * q ^ n = 1 - (-sqq) * q ^ n by ring, ← TauCeti.qPochhammer_succ,
        TauCeti.qPochhammer_succ_left, show (-sqq) * q = -(q * sqq) by ring, sub_neg_eq_add]
    have h1 : (1 - sqq * q ^ n) * (1 + sqq * q ^ n) = 1 - q ^ (2 * n + 1) := by
      calc (1 - sqq * q ^ n) * (1 + sqq * q ^ n) = 1 - sqq ^ 2 * (q ^ n) ^ 2 := by ring
        _ = 1 - q ^ (2 * n + 1) := by rw [hsqq2, ← pow_mul, mul_comm n 2, ← pow_succ']
    have hrel : (1 - q) *
          (TauCeti.qPochhammer (q * sqq) q n * TauCeti.qPochhammer (-(q * sqq)) q n) =
        (1 - q ^ (2 * n + 1)) *
          (TauCeti.qPochhammer sqq q n * TauCeti.qPochhammer (-sqq) q n) := by
      rw [show 1 - q = (1 - sqq) * (1 + sqq) by rw [← hsqq2]; ring]
      calc (1 - sqq) * (1 + sqq) *
            (TauCeti.qPochhammer (q * sqq) q n * TauCeti.qPochhammer (-(q * sqq)) q n)
          = ((1 - sqq) * TauCeti.qPochhammer (q * sqq) q n) *
              ((1 + sqq) * TauCeti.qPochhammer (-(q * sqq)) q n) := by ring
        _ = (TauCeti.qPochhammer sqq q n * (1 - sqq * q ^ n)) *
              (TauCeti.qPochhammer (-sqq) q n * (1 + sqq * q ^ n)) := by rw [← hp1, ← hp2]
        _ = _ := by rw [← h1]; ring
    have hfrac : TauCeti.qPochhammer sqq q n / TauCeti.qPochhammer q q n *
          ((1 - q) / (1 - q ^ (2 * n + 1))) = (1 - q) * ((1 / (1 - q)) *
        (TauCeti.qPochhammer sqq q n * TauCeti.qPochhammer sqq q n *
            TauCeti.qPochhammer (-sqq) q n / (TauCeti.qPochhammer q q n *
            (TauCeti.qPochhammer (q * sqq) q n * TauCeti.qPochhammer (-(q * sqq)) q n)))) := by
      field_simp [h1q, h1q2n, hqq_ne, hqsq_ne, hnqsq_ne]
      linear_combination hrel * TauCeti.qPochhammer sqq q n
    dsimp only [dfg_iden2_d]
    change ((-u / t) ^ (n.choose 2) *
        (TauCeti.qPochhammer sqq q n / TauCeti.qPochhammer q q n * (4 / R) ^ n)) *
        x ^ (2 * n + 1) * (1 - q) / (1 - q ^ (2 * n + 1)) = _
    rw [show 4 * x ^ 2 / R = (4 / R) * x ^ 2 by ring, mul_pow, ← pow_mul x 2 n,
      pow_succ' x (2 * n), show ((-u / t) ^ (n.choose 2) * (TauCeti.qPochhammer sqq q n /
        TauCeti.qPochhammer q q n * (4 / R) ^ n)) * (x * x ^ (2 * n)) * (1 - q) /
          (1 - q ^ (2 * n + 1)) = x * (-u / t) ^ (n.choose 2) * ((4 / R) ^ n * x ^ (2 * n)) *
        (TauCeti.qPochhammer sqq q n / TauCeti.qPochhammer q q n *
          ((1 - q) / (1 - q ^ (2 * n + 1)))) by ring, hfrac]; ring
  rw [hL_eq, hR_eq] at hint
  exact mul_left_cancel₀ h1q hint

/-- Eighth deformed $q$-Lehmer identity with the common factor $x$ cancelled on both sides
(holding at $x = 0$ as well). -/
theorem theo_dfg_iden8_div_x {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {u x : ℂ}
    (hux : ‖u / t‖ < 1 ∨
      (‖u / t‖ ≤ 1 ∧ ‖4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-u / t) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1))) *
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (1 / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
          (LucasSequence.fibRatio s t) (-u / t)
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  by_cases hx : x = 0
  · subst hx
    rw [show (4 * (0 : ℂ) ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) = 0 by
        simp, QCalculus.deformedBasicHypergeom_zero_right, mul_one, tsum_eq_single 0]
    · simp
    · intro n hn; rw [zero_pow hn, mul_zero, mul_zero]
  · have h8 := theo_dfg_iden8_repaired hs ht hdisc hux
    rw [show x / (1 - LucasSequence.fibRatio s t) =
      x * (1 / (1 - LucasSequence.fibRatio s t)) by ring, mul_assoc] at h8
    exact mul_left_cancel₀ hx h8

/-- Non-vacuity check on canonical benchmark `(s, t) = (3, -2)`: `theo_dfg_iden1_repaired` holds
at `x = 0` with non-degenerate parameters `q = 1 / 2` and `φ = 2`. -/
theorem section4_nonvacuity_witness (u : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio (3 : ℂ) (-2)) (2 * n) n *
        ((-1 : ℂ) ^ n * (-u / (-2 : ℝ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio (3 : ℂ) (-2))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            (1 - (LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) *
          (LucasSequence.fibConst (3 : ℂ) (-2) ^ (-(3 / 2 : ℂ)) * (-(-2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
            0) ^ n)) =
      -((-(-2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) /
          ((1 - LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)) *
            LucasSequence.fibConst (3 : ℂ) (-2)) := by
  simpa [QCalculus.deformedBasicHypergeom_zero_right] using
    theo_dfg_iden1_repaired (s := 3) (t := -2) (by norm_num) (by norm_num) (by norm_num) u 0

end Section5_2

end Papers.arxiv_2504_07352
