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

public import Papers.arxiv_2504_07352.Section4_DeformedLehmer

/-!
# Section 6.1–6.3: Euler-Type and Rogers–Ramanujan-Type Specializations (`arXiv:2504.07352v1`)

Formalization of Sections 6.1, 6.2, and 6.3 (`main.tex` L794–1073) of Ronald Orozco López,
*Interesting Deformed $q$-Series Involving The Central Fibonomial Coefficient*
(`arXiv:2504.07352v1`), covering the Euler-Type 1 ($u = -t$), Euler-Type 2 ($u = -t q$), and
Rogers--Ramanujan-Type ($u = -t q^2$, $x \mapsto q x$) specializations of the eight deformed
$q$-Lehmer series, together with the Andrews $q$-series specializations in Section 6.2.

## Main declarations

* Section 6.1 (Euler-Type 1, $u = -t$): `sec5_1_iden1_repaired`, `sec5_1_iden2_repaired`,
  `sec5_1_iden3`, `sec5_1_iden4`, `sec5_1_iden5_repaired`, `sec5_1_iden6`,
  `sec5_1_iden7_repaired`, `sec5_1_iden8_repaired`, `sec5_1_iden8_div_x`.
* Section 6.2 (Euler-Type 2, $u = -t q$): `sec5_2_iden1_phi11`, `sec5_2_andrews_iden1_repaired`,
  `sec5_2_iden2_phi21`, `sec5_2_andrews_iden2_repaired`, `sec5_2_iden3`, `sec5_2_iden4`,
  `sec5_2_iden5_repaired`, `sec5_2_iden6_repaired`, `sec5_2_iden7_repaired`,
  `sec5_2_iden8_repaired`, `sec5_2_iden8_div_x`.
* Section 6.3 (Rogers--Ramanujan-Type, $u = -t q^2$, $x \mapsto q x$): `sec5_3_iden1_repaired`,
  `sec5_3_iden2`, `sec5_3_iden3`, `sec5_3_iden4`, `sec5_3_iden5_repaired`, `sec5_3_iden6`,
  `sec5_3_iden7_repaired`, `sec5_3_iden8_repaired`, `sec5_3_iden8_div_x`.

## Source correspondence

* Section 6.1 (`arXiv:2504.07352v1`, `main.tex` L794–876): Euler-I specialization ($u = -t$,
  $-u / t = 1$) of `theo_dfg_iden1_repaired` through `theo_dfg_iden8_repaired` via
  `deformedBasicHypergeom_eulerI` and `qBinomial_theorem`.
* Section 6.2 (`arXiv:2504.07352v1`, `main.tex` L880–974): Euler-II specialization ($u = -t q$,
  $-u / t = q$) via `deformedBasicHypergeom_eulerII`, `cor_gAndrews_repaired`, and
  `andrews_identity_all`.
* Section 6.3 (`arXiv:2504.07352v1`, `main.tex` L977–1073): Rogers--Ramanujan specialization
  ($u = -t q^2$, $-u / t = q^2$, $x \mapsto q x$) via `deformedBasicHypergeom_rogersRamanujan`.
-/

@[expose] public section

namespace Papers.arxiv_2504_07352

/-! ### Private Algebraic Helpers for Section 6 -/

section Helpers

private lemma mul_cpow_of_pos_sec5 {a : ℝ} (ha : 0 < a) (b r : ℂ) :
    ((a : ℂ) * b) ^ r = (a : ℂ) ^ r * b ^ r := by
  rcases eq_or_ne r 0 with rfl | hr; · simp
  rcases eq_or_ne b 0 with rfl | hb; · rw [mul_zero, Complex.zero_cpow hr, mul_zero]
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hb), Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hb, Complex.log_mul ha0 hb (by
      rw [Complex.arg_ofReal_of_nonneg ha.le, zero_add]
      exact ⟨Complex.neg_pi_lt_arg b, Complex.arg_le_pi b⟩), add_mul, Complex.exp_add]

private lemma ofReal_sq_cpow_sec5 {r : ℝ} (hr : 0 < r) (α : ℂ) :
    ((r : ℂ) ^ (2 : ℕ)) ^ α = (r : ℂ) ^ (2 * α) := by
  have hlog : ∀ {y : ℝ}, 0 < y → Complex.log (y : ℂ) = (Real.log y : ℂ) := fun hy ↦ Complex.ext
    (by rw [Complex.log_re, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hy.le])
    (by rw [Complex.log_im, Complex.ofReal_im, Complex.arg_ofReal_of_nonneg hy.le])
  rw [show (r : ℂ) ^ (2 : ℕ) = ((r ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hr).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    hlog (sq_pos_of_pos hr), hlog hr, Real.log_pow]
  congr 1; push_cast; ring

private lemma neg_t_half_eq_fibConst_mul_sqrt_sec5 {s t : ℝ} (hs : 0 < s)
    (hdisc : 0 < s ^ 2 + 4 * t) :
    (-t : ℂ) ^ (1 / 2 : ℂ) =
      LucasSequence.fibConst s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  have hφ_re : 0 < φ.re := LucasSequence.fibConst_pos_of_real hs hdisc.le
  have hφ_real : φ = (φ.re : ℂ) := Complex.ext rfl (LucasSequence.fibConst_im_of_real hdisc.le)
  have hmul : (-t : ℂ) = ((φ.re ^ 2 : ℝ) : ℂ) * LucasSequence.fibRatio s t := by
    calc (-t : ℂ) = φ ^ 2 * LucasSequence.fibRatio s t := by
          rw [mul_comm]; exact (LucasSequence.fibRatio_mul_fibConst_sq (s : ℂ) t).symm
      _ = (φ.re : ℂ) ^ 2 * LucasSequence.fibRatio s t := by rw [← hφ_real]
      _ = ((φ.re ^ 2 : ℝ) : ℂ) * LucasSequence.fibRatio s t := by push_cast; rfl
  rw [hmul, mul_cpow_of_pos_sec5 (sq_pos_of_pos hφ_re),
    show ((φ.re ^ 2 : ℝ) : ℂ) = (φ.re : ℂ) ^ (2 : ℕ) by push_cast; rfl,
    ofReal_sq_cpow_sec5 hφ_re, ← hφ_real, mul_one_div_cancel two_ne_zero, Complex.cpow_one]

private lemma cpow_neg_half_mul_self_sec5 {z : ℂ} (hz : z ≠ 0) :
    z ^ (-(1 / 2 : ℂ)) * z = z ^ (1 / 2 : ℂ) := by
  calc z ^ (-(1 / 2 : ℂ)) * z = z ^ (-(1 / 2 : ℂ)) * z ^ (1 : ℂ) := by rw [Complex.cpow_one]
    _ = z ^ (-(1 / 2 : ℂ) + 1) := (Complex.cpow_add _ _ hz).symm
    _ = z ^ (1 / 2 : ℂ) := by norm_num

private lemma fibConst_neg_three_halves_mul_neg_t_half {s t : ℝ} (hs : 0 < s)
    (hdisc : 0 < s ^ 2 + 4 * t) :
    LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) =
      LucasSequence.fibConst s t ^ (-(1 / 2 : ℂ)) * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) := by
  have hφ : LucasSequence.fibConst (s : ℂ) t ≠ 0 :=
    LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  rw [neg_t_half_eq_fibConst_mul_sqrt_sec5 hs hdisc, ← mul_assoc]
  congr 1
  calc LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * LucasSequence.fibConst s t
      = LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * LucasSequence.fibConst s t ^ (1 : ℂ) := by
        rw [Complex.cpow_one]
    _ = LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ) + 1) := (Complex.cpow_add _ _ hφ).symm
    _ = LucasSequence.fibConst s t ^ (-(1 / 2 : ℂ)) := by norm_num

private lemma two_mul_choose_two_add_eq_sec5 (n : ℕ) :
    2 * n.choose 2 + n = n ^ 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  cases n with | zero => simp | succ u => simp only [Nat.add_sub_cancel]; ring

private lemma choose_two_add_self_sec5 (n : ℕ) :
    n.choose 2 + n = (n + 1).choose 2 := by
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]

private lemma phi11_zero_neg_self_eq_andrews {a q : ℂ} (hq : ‖q‖ < 1) :
    QCalculus.phi11 a 0 q (-q) =
      TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (a * q) (q ^ 2) := by
  rw [QCalculus.phi11_eq_tsum, ← andrews_identity_all a hq]
  refine tsum_congr fun n ↦ ?_
  have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [TauCeti.qPochhammer_zero_left, mul_one, neg_pow q n, ← choose_two_add_self_sec5 n, pow_add]
  calc TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * ((-1 : ℂ) ^ n * q ^ n.choose 2) *
          ((-1 : ℂ) ^ n * q ^ n)
      = TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n *
          (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (q ^ n.choose 2 * q ^ n)) := by ring
    _ = _ := by rw [h1, one_mul]

private lemma hux_sec5_1 {t : ℝ} (ht : t ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖-(t : ℂ) / t‖ < 1 ∨ (‖-(t : ℂ) / t‖ ≤ 1 ∧ ‖z‖ < 1) :=
  Or.inr ⟨by rw [neg_div, div_self (Complex.ofReal_ne_zero.mpr ht), norm_neg, norm_one], hz⟩

private lemma hux_sec5_2 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (z : ℂ) :
    ‖-(t : ℂ) * LucasSequence.fibRatio s t / t‖ < 1 ∨
      (‖-(t : ℂ) * LucasSequence.fibRatio s t / t‖ ≤ 1 ∧ ‖z‖ < 1) :=
  Or.inl (by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [show -(t : ℂ) * LucasSequence.fibRatio s t / (t : ℂ) = -LucasSequence.fibRatio s t by
      field_simp [htC], norm_neg]
    exact LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc)

private lemma hux_sec5_3 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (z : ℂ) :
    ‖-(t : ℂ) * LucasSequence.fibRatio s t ^ 2 / t‖ < 1 ∨
      (‖-(t : ℂ) * LucasSequence.fibRatio s t ^ 2 / t‖ ≤ 1 ∧ ‖z‖ < 1) :=
  Or.inl (by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [show -(t : ℂ) * LucasSequence.fibRatio s t ^ 2 / (t : ℂ) =
      -(LucasSequence.fibRatio s t ^ 2) by field_simp [htC], norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc)
      two_ne_zero)

private lemma neg_neg_div_self_sec5 {t : ℝ} (ht : t ≠ 0) : -(-(t : ℂ)) / (t : ℂ) = 1 := by
  field_simp [Complex.ofReal_ne_zero.mpr ht]

private lemma neg_neg_mul_div_self_sec5 {t : ℝ} (ht : t ≠ 0) (w : ℂ) :
    -(-(t : ℂ) * w) / (t : ℂ) = w := by
  field_simp [Complex.ofReal_ne_zero.mpr ht]

private lemma sec5_2_arg {t : ℝ} (ht : t ≠ 0) (q φ x : ℂ) :
    -(-4 * (-(t : ℂ) * q) * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) =
      -4 * q * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) := by
  field_simp [Complex.ofReal_ne_zero.mpr ht]

private lemma sec5_3_arg1 {t : ℝ} (ht : t ≠ 0) (q φ x : ℂ) :
    -4 * (-(t : ℂ) * q ^ 2) * (q * x) / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      q * (4 * q ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) := by
  field_simp [Complex.ofReal_ne_zero.mpr ht]

private lemma add_neg_mul_eq_sub (a b c : ℂ) : a + (-b) * c = a - b * c := by ring

private lemma neg_div_four (x R : ℂ) : -(4 * x / R) = -4 * x / R := by ring

private lemma rr_pow_mul_pow (q a b x R : ℂ) (k : ℕ) :
    a * ((q ^ 2) ^ k.choose 2 / b * (q * (4 * x / R)) ^ k) =
      a * (q ^ (k ^ 2) / b * (4 * x / R) ^ k) := by
  rw [← two_mul_choose_two_add_eq_sec5 k, pow_add, pow_mul, mul_pow]; ring

private lemma rr_pow_mul_pow_alt (q a c b x R : ℂ) (k : ℕ) :
    a * (c * (q ^ 2) ^ k.choose 2 / b * (q * (4 * x / R)) ^ k) =
      a * (c * q ^ (k ^ 2) / b * (4 * x / R) ^ k) := by
  rw [← two_mul_choose_two_add_eq_sec5 k, pow_add, pow_mul, mul_pow]; ring

private lemma basicHypergeom_zero_arg {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ) (q : ℂ) :
    QCalculus.basicHypergeom a b q 0 = 1 := by
  rw [QCalculus.basicHypergeom_def, tsum_eq_single 0]
  · exact QCalculus.basicHypergeomTerm_zero _ _ _ _
  · intro k hk; rw [QCalculus.basicHypergeomTerm_def, zero_pow hk, mul_zero]

private lemma snoc_empty_zero (x : ℂ) :
    Fin.snoc (α := fun _ ↦ ℂ) (![] : Fin 0 → ℂ) x = ![x] := by ext i; fin_cases i; rfl

private lemma snoc_one_zero (a x : ℂ) :
    Fin.snoc (α := fun _ ↦ ℂ) ![a] x = ![a, x] := by ext i; fin_cases i <;> rfl

private lemma snoc_two_zero (a b x : ℂ) :
    Fin.snoc (α := fun _ ↦ ℂ) ![a, b] x = ![a, b, x] := by ext i; fin_cases i <;> rfl

private lemma snoc_empty_zero_zero (x y : ℂ) :
    Fin.snoc (α := fun _ ↦ ℂ) (Fin.snoc (![] : Fin 0 → ℂ) x) y = ![x, y] := by
  ext i; fin_cases i <;> rfl

private lemma snoc_one_zero_zero (a x y : ℂ) :
    Fin.snoc (α := fun _ ↦ ℂ) (Fin.snoc ![a] x) y = ![a, x, y] := by
  ext i; fin_cases i <;> rfl

private lemma snoc_two_zero_zero (a b x y : ℂ) :
    Fin.snoc (α := fun _ ↦ ℂ) (Fin.snoc ![a, b] x) y = ![a, b, x, y] := by
  ext i; fin_cases i <;> rfl

end Helpers

/-! ### Section 6.1: Case $u = -t = \varphi_{s,t} \varphi'_{s,t}$ (Euler-Type 1) -/

section Section6_1

/-- Repaired first Euler-Type 1 specialization ($u = -t$), fixing the overall minus sign, replacing
$\sqrt{\varphi_{s,t}}$ by $\varphi_{s,t}$ on the right-hand side, and adding the convergence
condition $\lVert \varphi_{s,t}^{-1/2} \sqrt{q} x \rVert < 1$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q \frac{(-1)^n (\varphi_{s,t}^{-3/2} \sqrt{-t} x)^n}
{(-q; q)_n (-\sqrt{q}; q)_n (1 - \sqrt{q}^{2 n - 1})} =
-\frac{\sqrt{-t}}{(1 - \sqrt{q}) \varphi_{s,t}}
\frac{(-\varphi_{s,t}^{-1/2} x; q)_\infty}{(-\varphi_{s,t}^{-1/2} \sqrt{q} x; q)_\infty}$. -/
theorem sec5_1_iden1_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {x : ℂ}
    (hx : ‖LucasSequence.fibConst s t ^ (-(1 / 2 : ℂ)) *
      LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) * x‖ < 1) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-1 : ℂ) ^ n /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            (1 - (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) *
          (LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) ^ n)) =
      -((-t : ℂ) ^ (1 / 2 : ℂ)) /
          ((1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * LucasSequence.fibConst s t) *
        (TauCeti.qPochhammerInf (-(LucasSequence.fibConst s t ^ (-(1 / 2 : ℂ)) * x))
            (LucasSequence.fibRatio s t) /
          TauCeti.qPochhammerInf
            (-(LucasSequence.fibConst s t ^ (-(1 / 2 : ℂ)) *
              LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) * x))
            (LucasSequence.fibRatio s t)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have hq0 : q ≠ 0 := LucasSequence.fibRatio_ne_zero_of_real hs ht hdisc.le
  have h1 := theo_dfg_iden1_repaired hs ht hdisc (-(t : ℂ)) x
  rw [neg_neg_div_self_sec5 ht, deformedBasicHypergeom_eulerI] at h1
  have hz : ‖-(φ ^ (-(1 / 2 : ℂ)) * sqq * x)‖ < 1 := by simpa only [norm_neg] using hx
  rw [QCalculus.basicHypergeom_one_zero (q ^ (-(1 / 2 : ℂ))) hq hz] at h1
  have hmul : q ^ (-(1 / 2 : ℂ)) * -(φ ^ (-(1 / 2 : ℂ)) * sqq * x) = -(φ ^ (-(1 / 2 : ℂ)) * x) := by
    have hqinv : q ^ (-(1 / 2 : ℂ)) * sqq = 1 := by rw [← Complex.cpow_add _ _ hq0]; simp
    calc q ^ (-(1 / 2 : ℂ)) * -(φ ^ (-(1 / 2 : ℂ)) * sqq * x)
        = -((q ^ (-(1 / 2 : ℂ)) * sqq) * (φ ^ (-(1 / 2 : ℂ)) * x)) := by ring
      _ = -(φ ^ (-(1 / 2 : ℂ)) * x) := by rw [hqinv, one_mul]
  rw [hmul] at h1
  simpa only [one_pow, mul_one] using h1

/-- Repaired second Euler-Type 1 specialization ($u = -t$), fixing $-x$ to $4 x$ on the
left-hand side and adding $\lVert 4 x / \sqrt{-t \varphi_{s,t}} \rVert < 1$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q \frac{1}{(-\sqrt{q}; q)_n (-q; q)_n}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\frac{(4 \sqrt{q} x / \sqrt{-t \varphi_{s,t}}; q)_\infty}
{(4 x / \sqrt{-t \varphi_{s,t}}; q)_\infty}$. -/
theorem sec5_1_iden2_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {x : ℂ} (hx : ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (1 /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      TauCeti.qPochhammerInf
          (4 * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) /
        TauCeti.qPochhammerInf
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) := by
  have hq : ‖LucasSequence.fibRatio (s : ℂ) t‖ < 1 :=
    LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have h2 := theo_dfg_iden2 hs ht hdisc (-(t : ℂ)) x
  rw [neg_neg_div_self_sec5 ht, deformedBasicHypergeom_eulerI,
    QCalculus.basicHypergeom_one_zero _ hq hx,
    show LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) *
        (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) =
      4 * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) * x /
        ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) by ring] at h2
  simpa only [one_pow] using h2

/-- Third Euler-Type 1 specialization ($u = -t$) under
$\lVert 4 x / \sqrt{-t \varphi_{s,t}} \rVert < 1$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q \frac{1}{(-\sqrt{q}; q)_n (-q; q)_n (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\frac{1}{1 - q} {}_2\phi_1\left(\sqrt{q}, q; q^2; q, \frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)$.
-/
theorem sec5_1_iden3 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) {x : ℂ}
    (hx : ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (1 /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (1 / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.phi21 (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) (LucasSequence.fibRatio s t)
          (LucasSequence.fibRatio s t ^ 2) (LucasSequence.fibRatio s t)
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have h3 := theo_dfg_iden3 hs ht hdisc (hux_sec5_1 ht hx)
  rw [neg_neg_div_self_sec5 ht, deformedBasicHypergeom_eulerI, ← QCalculus.phi21_def] at h3
  simpa only [one_pow] using h3

/-- Fourth Euler-Type 1 specialization ($u = -t$) under
$\lVert 4 x / \sqrt{-t \varphi_{s,t}} \rVert < 1$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{1}{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{(1 - q)^2 \sqrt{-t \varphi_{s,t}}}
{}_3\phi_2\left(q \sqrt{q}, q, q; q^2, q^2; q, \frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_1_iden4 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) {x : ℂ}
    (hx : ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        (1 /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1) *
            (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((1 - LucasSequence.fibRatio s t) ^ 2 *
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) *
        QCalculus.phi32
          (LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t)
          (LucasSequence.fibRatio s t ^ 2) (LucasSequence.fibRatio s t ^ 2)
          (LucasSequence.fibRatio s t)
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have h4 := theo_dfg_iden4 hs ht hdisc (hux_sec5_1 ht hx)
  rw [neg_neg_div_self_sec5 ht, show -4 * -(t : ℂ) * x /
        ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) =
      4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) by field_simp [htC],
    deformedBasicHypergeom_eulerI, ← QCalculus.phi32_def] at h4
  simpa only [one_pow] using h4

/-- Repaired fifth Euler-Type 1 specialization ($u = -t$), fixing $1 - q^{n + 1}$ in the
left-hand denominator, $(1 - q)^3$ in the right-hand denominator, and adding
$\lVert 4 x / \sqrt{-t \varphi_{s,t}} \rVert < 1$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{1}{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1}) (1 - q^{n + 2})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{(1 - q)^3 (1 + q) \sqrt{-t \varphi_{s,t}}}
{}_3\phi_2\left(q \sqrt{q}, q, q; q^2, q^3; q, \frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_1_iden5_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {x : ℂ} (hx : ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        (1 /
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
        QCalculus.phi32
          (LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t)
          (LucasSequence.fibRatio s t ^ 2) (LucasSequence.fibRatio s t ^ 3)
          (LucasSequence.fibRatio s t)
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have h5 := theo_dfg_iden5_repaired hs ht hdisc (hux_sec5_1 ht hx)
  rw [neg_neg_div_self_sec5 ht, show -4 * -(t : ℂ) * x /
        ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) =
      4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) by field_simp [htC],
    deformedBasicHypergeom_eulerI, ← QCalculus.phi32_def] at h5
  simpa only [one_pow] using h5

/-- Sixth Euler-Type 1 specialization ($u = -t$) under
$\lVert 4 x / \sqrt{-t \varphi_{s,t}} \rVert < 1$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{1 - q^{n + 1}}{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{\sqrt{-t \varphi_{s,t}}}
{}_1\phi_0\left(q \sqrt{q}; -; q, \frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_1_iden6 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) {x : ℂ}
    (hx : ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1)) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
          (LucasSequence.fibRatio s t)
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have h6 := theo_dfg_iden6 hs ht hdisc (hux_sec5_1 ht hx)
  rw [neg_neg_div_self_sec5 ht, show -4 * -(t : ℂ) * x /
        ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) =
      4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) by field_simp [htC],
    deformedBasicHypergeom_eulerI] at h6
  simpa only [one_pow, mul_one] using h6

/-- Repaired seventh Euler-Type 1 specialization ($u = -t$), dropping the unspecialized
$(-u/t)^{\binom{n}{2}}$ factor, restoring $(1 - q)$ in the first term, correcting the sign of the
second ${}_1\phi_0$ argument to $+4 x / \sqrt{-t \varphi_{s,t}}$, and adding
$\lVert 4 x / \sqrt{-t \varphi_{s,t}} \rVert < 1$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(1 - q^{n + 1})^2}{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - q)(1 - \sqrt{q}) x}{\sqrt{-t \varphi_{s,t}}}
{}_1\phi_0\left(q \sqrt{q}; -; q, \frac{4 q x}{\sqrt{-t \varphi_{s,t}}}\right) -
\frac{4^2 (\sqrt{q}; q)_2 x^2}{t \varphi_{s,t}}
{}_1\phi_0\left(q^2 \sqrt{q}; -; q, \frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_1_iden7_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {x : ℂ} (hx : ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) ^ 2 /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1)) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t) * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
          (LucasSequence.fibRatio s t)
          (4 * LucasSequence.fibRatio s t * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) -
      (4 ^ 2 * TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) 2 * x ^ 2 / ((t : ℂ) * LucasSequence.fibConst s t)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t ^ 2 * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
          (LucasSequence.fibRatio s t)
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have h7 := theo_dfg_iden7_repaired hs ht hdisc (hux_sec5_1 ht hx)
  rw [neg_neg_div_self_sec5 ht,
    show -4 * LucasSequence.fibRatio s t * -(t : ℂ) * x /
        ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) =
      4 * LucasSequence.fibRatio s t * x /
        ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) by field_simp [htC],
    show 4 * (-(t : ℂ)) ^ 2 * x /
        ((t : ℂ) ^ 2 * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) =
      4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) by field_simp [htC],
    show 4 ^ 2 * TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) 2 * -(t : ℂ) * x ^ 2 /
        ((t : ℂ) ^ 2 * LucasSequence.fibConst s t) =
      -(4 ^ 2 * TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
        (LucasSequence.fibRatio s t) 2 * x ^ 2 / ((t : ℂ) * LucasSequence.fibConst s t)) by
      field_simp [htC],
    deformedBasicHypergeom_eulerI, deformedBasicHypergeom_eulerI, add_neg_mul_eq_sub] at h7
  simpa only [one_pow, mul_one] using h7

/-- Repaired eighth Euler-Type 1 specialization ($u = -t$), starting at $n = 0$, restoring $x$
on both sides, correcting the argument to $4 x^2 / \sqrt{-t \varphi_{s,t}}$, and adding
$\lVert 4 x^2 / \sqrt{-t \varphi_{s,t}} \rVert < 1$:
$x \sum_{n = 0}^\infty \binom{2 n}{n}_q
\frac{1}{(-\sqrt{q}; q)_n (-q; q)_n (1 - q^{2 n + 1})}
\left(\frac{4 x^2}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\frac{x}{1 - q} {}_3\phi_2\left(\sqrt{q}, \sqrt{q}, -\sqrt{q}; q \sqrt{q}, -q \sqrt{q}; q,
\frac{4 x^2}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_1_iden8_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {x : ℂ} (hx : ‖4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1) :
    x * (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (1 /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1))) *
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (x / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.phi32 (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
          (LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (-(LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
          (LucasSequence.fibRatio s t)
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have h8 := theo_dfg_iden8_repaired hs ht hdisc (hux_sec5_1 ht hx)
  rw [neg_neg_div_self_sec5 ht, deformedBasicHypergeom_eulerI, ← QCalculus.phi32_def] at h8
  simpa only [one_pow] using h8

/-- Eighth Euler-Type 1 specialization with the common factor $x$ cancelled on both sides
(holding at $x = 0$ as well). -/
theorem sec5_1_iden8_div_x {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {x : ℂ} (hx : ‖4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (1 /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1))) *
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (1 / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.phi32 (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
          (LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (-(LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
          (LucasSequence.fibRatio s t)
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have h8 := theo_dfg_iden8_div_x hs ht hdisc (hux_sec5_1 ht hx)
  rw [neg_neg_div_self_sec5 ht, deformedBasicHypergeom_eulerI, ← QCalculus.phi32_def] at h8
  simpa only [one_pow] using h8

end Section6_1

/-! ### Section 6.2: Case $u = -t q = \varphi'_{s,t}{}^2$ (Euler-Type 2) -/

section Section6_2

/-- Repaired first Euler-Type 2 specialization ($u = -t q$) in ${}_1\phi_1$ form, valid for
all $x \in \mathbb{C}$ (noting that the corresponding ${}_2\phi_1(0, 0; \dots; q, q^{-1/2})$
diverges since $\lVert q^{-1/2} \rVert > 1$):
$\sum_{n = 0}^\infty \binom{2 n}{n}_q \frac{(-1)^n q^{\binom{n}{2}}}
{(-q; q)_n (-\sqrt{q}; q)_n (1 - \sqrt{q}^{2 n - 1})} (\varphi_{s,t}^{-3/2} \sqrt{-t} x)^n =
-\frac{\sqrt{-t}}{(1 - \sqrt{q}) \varphi_{s,t}}
{}_1\phi_1(q^{-1/2}; 0; q, \varphi_{s,t}^{-3/2} \sqrt{-t} x)$. -/
theorem sec5_2_iden1_phi11 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-1 : ℂ) ^ n * LucasSequence.fibRatio s t ^ (n.choose 2) /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            (1 - (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) *
          (LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) ^ n)) =
      -((-t : ℂ) ^ (1 / 2 : ℂ)) /
          ((1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * LucasSequence.fibConst s t) *
        QCalculus.phi11 (LucasSequence.fibRatio s t ^ (-(1 / 2 : ℂ))) 0 (LucasSequence.fibRatio s t)
          (LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) := by
  have h1 := theo_dfg_iden1_repaired hs ht hdisc (-(t : ℂ) * LucasSequence.fibRatio s t) x
  rw [neg_neg_mul_div_self_sec5 ht, deformedBasicHypergeom_eulerII, snoc_empty_zero, neg_neg,
    ← fibConst_neg_three_halves_mul_neg_t_half hs hdisc, ← QCalculus.phi11_def] at h1
  exact h1

/-- Repaired first Andrews-type Euler-Type 2 specialization, obtained by setting
$\varphi_{s,t}^{-3/2} \sqrt{-t} x = -q$ in `sec5_2_iden1_phi11` (cancelling
$(-1)^n$ on the left-hand side, fixing the prefactor, and replacing $(-\sqrt{q}; q^2)_\infty$
with $(\sqrt{q}; q^2)_\infty$):
$\sum_{n = 0}^\infty \binom{2 n}{n}_q \frac{q^{\binom{n + 1}{2}}}
{(-q; q)_n (-\sqrt{q}; q)_n (1 - \sqrt{q}^{2 n - 1})} =
-\frac{\sqrt{-t}}{(1 - \sqrt{q}) \varphi_{s,t}} (-q; q)_\infty (\sqrt{q}; q^2)_\infty$. -/
theorem sec5_2_andrews_iden1_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibRatio s t ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            (1 - (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))))) =
      -((-t : ℂ) ^ (1 / 2 : ℂ)) /
          ((1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * LucasSequence.fibConst s t) *
        (TauCeti.qPochhammerInf (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) *
          TauCeti.qPochhammerInf (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
            (LucasSequence.fibRatio s t ^ 2)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hφ : φ ≠ 0 := LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have hq0 : q ≠ 0 := LucasSequence.fibRatio_ne_zero_of_real hs ht hdisc.le
  have ht_half_ne : (-t : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht)))
  have hden : φ ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hφ)) ht_half_ne
  let x : ℂ := -q / (φ ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ))
  have h1 := sec5_2_iden1_phi11 hs ht hdisc x
  rw [show φ ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x = -q from
      mul_div_cancel₀ (-q) hden,
    phi11_zero_neg_self_eq_andrews hq, cpow_neg_half_mul_self_sec5 hq0] at h1
  refine (tsum_congr fun n ↦ ?_).trans h1
  have h1sq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [neg_pow q n, ← choose_two_add_self_sec5 n, pow_add]
  congr 1
  rw [div_mul_eq_mul_div]
  congr 1
  calc q ^ n.choose 2 * q ^ n
      = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (q ^ n.choose 2 * q ^ n) := by rw [h1sq, one_mul]
    _ = _ := by ring

/-- General ${}_2\phi_1$ representation of the second Euler-Type 2 series (`u = -t q`), valid for
all $x \in \mathbb{C}$ satisfying $(-4 x / \sqrt{-t \varphi_{s,t}}; q)_\infty \ne 0$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q \frac{q^{\binom{n}{2}}}{(-\sqrt{q}; q)_n (-q; q)_n}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\left(\frac{-4 x}{\sqrt{-t \varphi_{s,t}}}; q\right)_\infty (\sqrt{q}; q)_\infty
{}_2\phi_1\left(0, 0; \frac{-4 x}{\sqrt{-t \varphi_{s,t}}}; q, \sqrt{q}\right)$. -/
theorem sec5_2_iden2_phi21 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {x : ℂ}
    (hx : TauCeti.qPochhammerInf (-4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))
      (LucasSequence.fibRatio s t) ≠ 0) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibRatio s t ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      TauCeti.qPochhammerInf (-4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) *
        TauCeti.qPochhammerInf (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) *
        QCalculus.phi21 0 0 (-4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) := by
  have hq : ‖LucasSequence.fibRatio (s : ℂ) t‖ < 1 :=
    LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have hsqq : ‖LucasSequence.fibRatio (s : ℂ) t ^ (1 / 2 : ℂ)‖ < 1 := by
    by_cases hq0 : LucasSequence.fibRatio (s : ℂ) t = 0
    · rw [hq0, Complex.zero_cpow (by norm_num)]; norm_num
    · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_of_ne_zero hq0,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
      exact Real.rpow_lt_one (norm_nonneg _) hq (by norm_num)
  have h2 := theo_dfg_iden2 hs ht hdisc (-(t : ℂ) * LucasSequence.fibRatio s t) x
  rw [neg_neg_mul_div_self_sec5 ht, deformedBasicHypergeom_eulerII, snoc_empty_zero,
    ← QCalculus.phi11_def] at h2
  have hneg : -(4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) =
      -4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) := by ring
  have hx' :
      TauCeti.qPochhammerInf (-(4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)))
        (LucasSequence.fibRatio s t) ≠ 0 := by rwa [hneg]
  rw [h2, cor_gAndrews_repaired hq hsqq hx', hneg]

/-- Repaired second Andrews-type Euler-Type 2 specialization, restoring the factor
$\sqrt{\varphi_{s,t}}$ in $4 x = q \sqrt{-t \varphi_{s,t}}$ and $+4 x$ in the left-hand summand:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q \frac{q^{\binom{n}{2} + n}}
{(-\sqrt{q}; q)_n (-q; q)_n} = (-q; q)_\infty (q \sqrt{q}; q^2)_\infty$. -/
theorem sec5_2_andrews_iden2_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibRatio s t ^ (n.choose 2 + n) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n))) =
      TauCeti.qPochhammerInf (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) *
        TauCeti.qPochhammerInf
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) * LucasSequence.fibRatio s t)
          (LucasSequence.fibRatio s t ^ 2) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have hR_ne : ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (mul_ne_zero (neg_ne_zero.mpr htC)
      (LucasSequence.fibConst_ne_zero_of_real hs hdisc.le)))
  let x : ℂ := q * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) / 4
  have hx : 4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) = q := by
    dsimp only [x]
    rw [show 4 * (q * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) / 4) = q * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by
      ring, mul_div_cancel_right₀ _ hR_ne]
  have h2 := theo_dfg_iden2 hs ht hdisc (-(t : ℂ) * q) x
  rw [neg_neg_mul_div_self_sec5 ht, hx, deformedBasicHypergeom_eulerII, snoc_empty_zero,
    ← QCalculus.phi11_def, phi11_zero_neg_self_eq_andrews hq] at h2
  refine (tsum_congr fun n ↦ ?_).trans h2
  rw [pow_add]; ring

/-- Third Euler-Type 2 specialization ($u = -t q$), holding for all $x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q \frac{q^{\binom{n}{2}}}
{(-\sqrt{q}; q)_n (-q; q)_n (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\frac{1}{1 - q} {}_2\phi_2\left(\sqrt{q}, q; q^2, 0; q,
-\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_2_iden3 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibRatio s t ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (1 / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.basicHypergeom ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2, 0] (LucasSequence.fibRatio s t)
          (-4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have h3 := theo_dfg_iden3 hs ht hdisc
    (u := -(t : ℂ) * LucasSequence.fibRatio s t) (x := x) (hux_sec5_2 hs ht hdisc _)
  rw [neg_neg_mul_div_self_sec5 ht, deformedBasicHypergeom_eulerII, snoc_one_zero,
    neg_div_four] at h3
  exact h3

/-- Fourth Euler-Type 2 specialization ($u = -t q$), holding for all $x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{q^{\binom{n + 1}{2}}}{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{(1 - q)^2 \sqrt{-t \varphi_{s,t}}}
{}_3\phi_3\left(q \sqrt{q}, q, q; q^2, q^2, 0; q,
-\frac{4 q x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_2_iden4 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        (LucasSequence.fibRatio s t ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1) *
            (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((1 - LucasSequence.fibRatio s t) ^ 2 *
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t, LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2, LucasSequence.fibRatio s t ^ 2, 0]
          (LucasSequence.fibRatio s t)
          (-4 * LucasSequence.fibRatio s t * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have h4 := theo_dfg_iden4 hs ht hdisc
    (u := -(t : ℂ) * LucasSequence.fibRatio s t) (x := x) (hux_sec5_2 hs ht hdisc _)
  rw [neg_neg_mul_div_self_sec5 ht, deformedBasicHypergeom_eulerII, snoc_two_zero,
    sec5_2_arg ht] at h4
  exact h4

/-- Repaired fifth Euler-Type 2 specialization ($u = -t q$), fixing $1 - q^{n + 1}$ in the
left-hand denominator, $(1 - q)^3$ in the right-hand denominator, and replacing $\theta$ by $x$,
valid for all $x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{q^{\binom{n + 1}{2}}}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1}) (1 - q^{n + 2})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{(1 - q)^3 (1 + q) \sqrt{-t \varphi_{s,t}}}
{}_3\phi_3\left(q \sqrt{q}, q, q; q^2, q^3, 0; q,
-\frac{4 q x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_2_iden5_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        (LucasSequence.fibRatio s t ^ ((n + 1).choose 2) /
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
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t, LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2, LucasSequence.fibRatio s t ^ 3, 0]
          (LucasSequence.fibRatio s t)
          (-4 * LucasSequence.fibRatio s t * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have h5 := theo_dfg_iden5_repaired hs ht hdisc
    (u := -(t : ℂ) * LucasSequence.fibRatio s t) (x := x) (hux_sec5_2 hs ht hdisc _)
  rw [neg_neg_mul_div_self_sec5 ht, deformedBasicHypergeom_eulerII, snoc_two_zero,
    sec5_2_arg ht] at h5
  exact h5

/-- Repaired sixth Euler-Type 2 specialization ($u = -t q$), supplying the omitted lower
parameter $0$ in ${}_1\phi_1$, valid for all $x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(1 - q^{n + 1}) q^{\binom{n + 1}{2}}}{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{\sqrt{-t \varphi_{s,t}}}
{}_1\phi_1\left(q \sqrt{q}; 0; q, -\frac{4 q x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_2_iden6_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) *
            LucasSequence.fibRatio s t ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1)) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.phi11
          (LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) 0
          (LucasSequence.fibRatio s t)
          (-4 * LucasSequence.fibRatio s t * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have h6 := theo_dfg_iden6 hs ht hdisc
    (u := -(t : ℂ) * LucasSequence.fibRatio s t) (x := x) (hux_sec5_2 hs ht hdisc _)
  rw [neg_neg_mul_div_self_sec5 ht, deformedBasicHypergeom_eulerII, snoc_empty_zero,
    sec5_2_arg ht, ← QCalculus.phi11_def] at h6
  exact h6

/-- Repaired seventh Euler-Type 2 specialization ($u = -t q$), restoring $(1 - q)$ in the first
term, adding the omitted lower parameter $0$ to the first ${}_1\phi_1$, and replacing the second
${}_1\phi_0$ with ${}_1\phi_1(q^2 \sqrt{q}; 0; q, \dots)$, valid for all $x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(1 - q^{n + 1})^2 q^{\binom{n + 1}{2}}}{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - q)(1 - \sqrt{q}) x}{\sqrt{-t \varphi_{s,t}}}
{}_1\phi_1\left(q \sqrt{q}; 0; q, -\frac{4 q^2 x}{\sqrt{-t \varphi_{s,t}}}\right) -
\frac{4^2 (\sqrt{q}; q)_2 q x^2}{t \varphi_{s,t}}
{}_1\phi_1\left(q^2 \sqrt{q}; 0; q, -\frac{4 q^2 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_2_iden7_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) ^ 2 *
            LucasSequence.fibRatio s t ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1)) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t) * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.phi11
          (LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) 0
          (LucasSequence.fibRatio s t)
          (-4 * LucasSequence.fibRatio s t ^ 2 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) -
      (4 ^ 2 * TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) 2 * LucasSequence.fibRatio s t * x ^ 2 /
          ((t : ℂ) * LucasSequence.fibConst s t)) *
        QCalculus.phi11
          (LucasSequence.fibRatio s t ^ 2 * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) 0
          (LucasSequence.fibRatio s t)
          (-4 * LucasSequence.fibRatio s t ^ 2 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have h7 := theo_dfg_iden7_repaired hs ht hdisc
    (u := -(t : ℂ) * LucasSequence.fibRatio s t) (x := x) (hux_sec5_2 hs ht hdisc _)
  rw [neg_neg_mul_div_self_sec5 ht, deformedBasicHypergeom_eulerII, deformedBasicHypergeom_eulerII,
    snoc_empty_zero,
    show -(-4 * LucasSequence.fibRatio s t * (-(t : ℂ) * LucasSequence.fibRatio s t) * x /
        ((t : ℂ) * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) =
      -4 * LucasSequence.fibRatio s t ^ 2 * x /
        ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) by field_simp [htC],
    show -(4 * (-(t : ℂ) * LucasSequence.fibRatio s t) ^ 2 * x /
        ((t : ℂ) ^ 2 * ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) =
      -4 * LucasSequence.fibRatio s t ^ 2 * x /
        ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ) by field_simp [htC],
    show 4 ^ 2 * TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) 2 * (-(t : ℂ) * LucasSequence.fibRatio s t) * x ^ 2 /
        ((t : ℂ) ^ 2 * LucasSequence.fibConst s t) =
      -(4 ^ 2 * TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
        (LucasSequence.fibRatio s t) 2 * LucasSequence.fibRatio s t * x ^ 2 /
        ((t : ℂ) * LucasSequence.fibConst s t)) by field_simp [htC],
    ← QCalculus.phi11_def, ← QCalculus.phi11_def, add_neg_mul_eq_sub] at h7
  exact h7

/-- Repaired eighth Euler-Type 2 specialization ($u = -t q$), starting at $n = 0$, restoring $x$
on both sides, adding the lower parameter $0$ to ${}_3\phi_3$, and correcting the argument to
$-4 x^2 / \sqrt{-t \varphi_{s,t}}$, valid for all $x \in \mathbb{C}$:
$x \sum_{n = 0}^\infty \binom{2 n}{n}_q
\frac{q^{\binom{n}{2}}}{(-\sqrt{q}; q)_n (-q; q)_n (1 - q^{2 n + 1})}
\left(\frac{4 x^2}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\frac{x}{1 - q} {}_3\phi_3\left(\sqrt{q}, \sqrt{q}, -\sqrt{q}; q \sqrt{q}, -q \sqrt{q}, 0; q,
-\frac{4 x^2}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_2_iden8_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    x * (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibRatio s t ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1))) *
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (x / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
          (LucasSequence.fibRatio s t)
          (-4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have h8 := theo_dfg_iden8_repaired hs ht hdisc
    (u := -(t : ℂ) * LucasSequence.fibRatio s t) (x := x) (hux_sec5_2 hs ht hdisc _)
  rw [neg_neg_mul_div_self_sec5 ht, deformedBasicHypergeom_eulerII, snoc_two_zero,
    neg_div_four] at h8
  exact h8

/-- Eighth Euler-Type 2 specialization with the common factor $x$ cancelled on both sides
(holding at $x = 0$ as well). -/
theorem sec5_2_iden8_div_x {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibRatio s t ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1))) *
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (1 / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
          (LucasSequence.fibRatio s t)
          (-4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  have h8 := theo_dfg_iden8_div_x hs ht hdisc
    (u := -(t : ℂ) * LucasSequence.fibRatio s t) (x := x) (hux_sec5_2 hs ht hdisc _)
  rw [neg_neg_mul_div_self_sec5 ht, deformedBasicHypergeom_eulerII, snoc_two_zero,
    neg_div_four] at h8
  exact h8

end Section6_2

/-! ### Section 6.3: Case $u = -t q^2 = \varphi'_{s,t}{}^3 / \varphi_{s,t}$, $x \mapsto q x$
(Rogers--Ramanujan-Type) -/

section Section6_3

/-- Repaired first Rogers--Ramanujan-Type specialization ($u = -t q^2$, $x \mapsto q x$),
fixing the leading minus sign and replacing $\sqrt{\varphi_{s,t}}$ by $\varphi_{s,t}$, valid for
all $x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q \frac{(-1)^n q^{n^2}}
{(-q; q)_n (-\sqrt{q}; q)_n (1 - \sqrt{q}^{2 n - 1})} (\varphi_{s,t}^{-3/2} \sqrt{-t} x)^n =
-\frac{\sqrt{-t}}{(1 - \sqrt{q}) \varphi_{s,t}}
{}_1\phi_2\left(q^{-1/2}; 0, 0; q, -\varphi_{s,t}^{-1/2} q \sqrt{q} x\right)$. -/
theorem sec5_3_iden1_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-1 : ℂ) ^ n * LucasSequence.fibRatio s t ^ (n ^ 2) /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            (1 - (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) *
          (LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) ^ n)) =
      -((-t : ℂ) ^ (1 / 2 : ℂ)) /
          ((1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * LucasSequence.fibConst s t) *
        QCalculus.basicHypergeom ![LucasSequence.fibRatio s t ^ (-(1 / 2 : ℂ))] ![0, 0]
          (LucasSequence.fibRatio s t)
          (-(LucasSequence.fibConst s t ^ (-(1 / 2 : ℂ)) * LucasSequence.fibRatio s t *
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) * x)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have h1 := theo_dfg_iden1_repaired hs ht hdisc (-(t : ℂ) * q ^ 2) (q * x)
  rw [neg_neg_mul_div_self_sec5 ht,
    show -(φ ^ (-(1 / 2 : ℂ)) * sqq * (q * x)) = q * -(φ ^ (-(1 / 2 : ℂ)) * sqq * x) by ring,
    deformedBasicHypergeom_rogersRamanujan, snoc_empty_zero_zero,
    show q * -(φ ^ (-(1 / 2 : ℂ)) * sqq * x) = -(φ ^ (-(1 / 2 : ℂ)) * q * sqq * x) by ring] at h1
  refine (tsum_congr fun n ↦ ?_).trans h1
  rw [← two_mul_choose_two_add_eq_sec5 n, pow_add, pow_mul,
    show φ ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * (q * x) =
      (φ ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) * q by ring, mul_pow]
  ring

/-- Second Rogers--Ramanujan-Type specialization ($u = -t q^2$, $x \mapsto q x$), valid for
all $x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q \frac{q^{n^2}}{(-\sqrt{q}; q)_n (-q; q)_n}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^n =
{}_1\phi_2\left(\sqrt{q}; 0, 0; q, \frac{4 q x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_3_iden2 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibRatio s t ^ (n ^ 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      QCalculus.basicHypergeom ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![0, 0]
        (LucasSequence.fibRatio s t)
        (4 * LucasSequence.fibRatio s t * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have h2 := theo_dfg_iden2 hs ht hdisc (-(t : ℂ) * q ^ 2) (q * x)
  have harg : 4 * (q * x) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
      q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) := by ring
  rw [neg_neg_mul_div_self_sec5 ht, harg, deformedBasicHypergeom_rogersRamanujan,
    snoc_empty_zero_zero, show q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      4 * q * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by ring] at h2
  refine (tsum_congr fun n ↦ ?_).trans h2
  rw [show 4 * q * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
    q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring]
  exact (rr_pow_mul_pow q _ _ x _ n).symm

/-- Third Rogers--Ramanujan-Type specialization ($u = -t q^2$, $x \mapsto q x$), valid for all
$x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q \frac{q^{n^2}}{(-\sqrt{q}; q)_n (-q; q)_n (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\frac{1}{1 - q} {}_2\phi_3\left(\sqrt{q}, q; q^2, 0, 0; q,
\frac{4 q x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_3_iden3 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibRatio s t ^ (n ^ 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (1 / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ), LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2, 0, 0] (LucasSequence.fibRatio s t)
          (4 * LucasSequence.fibRatio s t * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have h3 := theo_dfg_iden3 hs ht hdisc (u := -(t : ℂ) * q ^ 2) (x := q * x)
    (hux_sec5_3 hs ht hdisc _)
  have harg : 4 * (q * x) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
      q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) := by ring
  rw [neg_neg_mul_div_self_sec5 ht, harg, deformedBasicHypergeom_rogersRamanujan,
    snoc_one_zero_zero, show q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      4 * q * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by ring] at h3
  refine (tsum_congr fun n ↦ ?_).trans h3
  rw [show 4 * q * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
    q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring]
  exact (rr_pow_mul_pow q _ _ x _ n).symm

/-- Fourth Rogers--Ramanujan-Type specialization ($u = -t q^2$, $x \mapsto q x$), valid for all
$x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{q^{(n + 1)^2}}{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) q x}{(1 - q)^2 \sqrt{-t \varphi_{s,t}}}
{}_3\phi_4\left(q \sqrt{q}, q, q; q^2, q^2, 0, 0; q,
\frac{4 q^3 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_3_iden4 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        (LucasSequence.fibRatio s t ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1) *
            (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * LucasSequence.fibRatio s t * x /
          ((1 - LucasSequence.fibRatio s t) ^ 2 *
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t, LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2, LucasSequence.fibRatio s t ^ 2, 0, 0]
          (LucasSequence.fibRatio s t)
          (4 * LucasSequence.fibRatio s t ^ 3 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have h4 := theo_dfg_iden4 hs ht hdisc (u := -(t : ℂ) * q ^ 2) (x := q * x)
    (hux_sec5_3 hs ht hdisc _)
  rw [neg_neg_mul_div_self_sec5 ht, sec5_3_arg1 ht, deformedBasicHypergeom_rogersRamanujan,
    snoc_two_zero_zero,
    show q * (4 * q ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      4 * q ^ 3 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by ring,
    show 4 * (1 - q ^ (1 / 2 : ℂ)) * (q * x) = 4 * (1 - q ^ (1 / 2 : ℂ)) * q * x by ring] at h4
  refine (tsum_congr fun n ↦ ?_).trans h4
  rw [show 4 * (q * x) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
    q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring]
  exact (rr_pow_mul_pow q _ _ x _ (n + 1)).symm

/-- Repaired fifth Rogers--Ramanujan-Type specialization ($u = -t q^2$, $x \mapsto q x$), fixing
$1 - q^{n + 1}$ in the left-hand denominator and $(1 - q)^3$ in the right-hand denominator,
valid for all $x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{q^{(n + 1)^2}}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1}) (1 - q^{n + 2})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) q x}{(1 - q)^3 (1 + q) \sqrt{-t \varphi_{s,t}}}
{}_3\phi_4\left(q \sqrt{q}, q, q; q^2, q^3, 0, 0; q,
\frac{4 q^3 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_3_iden5_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        (LucasSequence.fibRatio s t ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1) *
            (1 - LucasSequence.fibRatio s t ^ (n + 1)) *
            (1 - LucasSequence.fibRatio s t ^ (n + 2))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * LucasSequence.fibRatio s t * x /
          ((1 - LucasSequence.fibRatio s t) ^ 3 * (1 + LucasSequence.fibRatio s t) *
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t, LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2, LucasSequence.fibRatio s t ^ 3, 0, 0]
          (LucasSequence.fibRatio s t)
          (4 * LucasSequence.fibRatio s t ^ 3 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have h5 := theo_dfg_iden5_repaired hs ht hdisc (u := -(t : ℂ) * q ^ 2) (x := q * x)
    (hux_sec5_3 hs ht hdisc _)
  rw [neg_neg_mul_div_self_sec5 ht, sec5_3_arg1 ht, deformedBasicHypergeom_rogersRamanujan,
    snoc_two_zero_zero,
    show q * (4 * q ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      4 * q ^ 3 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by ring,
    show 4 * (1 - q ^ (1 / 2 : ℂ)) * (q * x) = 4 * (1 - q ^ (1 / 2 : ℂ)) * q * x by ring] at h5
  refine (tsum_congr fun n ↦ ?_).trans h5
  rw [show 4 * (q * x) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
    q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring]
  exact (rr_pow_mul_pow q _ _ x _ (n + 1)).symm

/-- Sixth Rogers--Ramanujan-Type specialization ($u = -t q^2$, $x \mapsto q x$), valid for all
$x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(1 - q^{n + 1}) q^{(n + 1)^2}}{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) q x}{\sqrt{-t \varphi_{s,t}}}
{}_1\phi_2\left(q \sqrt{q}; 0, 0; q, \frac{4 q^3 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_3_iden6 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) * LucasSequence.fibRatio s t ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1)) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * LucasSequence.fibRatio s t * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![0, 0]
          (LucasSequence.fibRatio s t)
          (4 * LucasSequence.fibRatio s t ^ 3 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have h6 := theo_dfg_iden6 hs ht hdisc (u := -(t : ℂ) * q ^ 2) (x := q * x)
    (hux_sec5_3 hs ht hdisc _)
  rw [neg_neg_mul_div_self_sec5 ht, sec5_3_arg1 ht, deformedBasicHypergeom_rogersRamanujan,
    snoc_empty_zero_zero, show q * (4 * q ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      4 * q ^ 3 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by ring,
    show 4 * (1 - q ^ (1 / 2 : ℂ)) * (q * x) = 4 * (1 - q ^ (1 / 2 : ℂ)) * q * x by ring] at h6
  refine (tsum_congr fun n ↦ ?_).trans h6
  rw [show 4 * (q * x) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
    q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring]
  exact (rr_pow_mul_pow_alt q _ _ _ x _ (n + 1)).symm

/-- Repaired seventh Rogers--Ramanujan-Type specialization ($u = -t q^2$, $x \mapsto q x$),
restoring $(1 - q)$ in the first right-hand term and fixing the first ${}_1\phi_2$ argument to
$4 q^4 x / \sqrt{-t \varphi_{s,t}}$, valid for all $x \in \mathbb{C}$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(1 - q^{n + 1})^2 q^{(n + 1)^2}}{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - q)(1 - \sqrt{q}) q x}{\sqrt{-t \varphi_{s,t}}}
{}_1\phi_2\left(q \sqrt{q}; 0, 0; q, \frac{4 q^4 x}{\sqrt{-t \varphi_{s,t}}}\right) -
\frac{4^2 (\sqrt{q}; q)_2 q^4 x^2}{t \varphi_{s,t}}
{}_1\phi_2\left(q^2 \sqrt{q}; 0, 0; q, \frac{4 q^5 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_3_iden7_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) ^ 2 *
            LucasSequence.fibRatio s t ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1)) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t) * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) *
          LucasSequence.fibRatio s t * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![0, 0]
          (LucasSequence.fibRatio s t)
          (4 * LucasSequence.fibRatio s t ^ 4 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) -
      (4 ^ 2 * TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) 2 * LucasSequence.fibRatio s t ^ 4 * x ^ 2 /
          ((t : ℂ) * LucasSequence.fibConst s t)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t ^ 2 * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![0, 0]
          (LucasSequence.fibRatio s t)
          (4 * LucasSequence.fibRatio s t ^ 5 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have h7 := theo_dfg_iden7_repaired hs ht hdisc (u := -(t : ℂ) * q ^ 2) (x := q * x)
    (hux_sec5_3 hs ht hdisc _)
  have harg1 :
      -4 * q * (-(t : ℂ) * q ^ 2) * (q * x) / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
        q * (4 * q ^ 3 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) := by field_simp [htC]
  have harg2 :
      4 * (-(t : ℂ) * q ^ 2) ^ 2 * (q * x) / ((t : ℂ) ^ 2 * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
        q * (4 * q ^ 4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) := by field_simp [htC]
  have hpre :
      4 ^ 2 * TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q 2 * (-(t : ℂ) * q ^ 2) * (q * x) ^ 2 /
          ((t : ℂ) ^ 2 * φ) =
        -(4 ^ 2 * TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q 2 * q ^ 4 * x ^ 2 / ((t : ℂ) * φ)) := by
    field_simp [htC]
  rw [neg_neg_mul_div_self_sec5 ht, harg1, harg2, hpre, deformedBasicHypergeom_rogersRamanujan,
    deformedBasicHypergeom_rogersRamanujan, snoc_empty_zero_zero,
    show q * (4 * q ^ 3 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      4 * q ^ 4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by ring,
    show q * (4 * q ^ 4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      4 * q ^ 5 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by ring,
    show 4 * (1 - q) * (1 - q ^ (1 / 2 : ℂ)) * (q * x) =
      4 * (1 - q) * (1 - q ^ (1 / 2 : ℂ)) * q * x by ring,
    add_neg_mul_eq_sub] at h7
  refine (tsum_congr fun n ↦ ?_).trans h7
  rw [show 4 * (q * x) / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
    q * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring]
  exact (rr_pow_mul_pow_alt q _ _ _ x _ (n + 1)).symm

/-- Repaired eighth Rogers--Ramanujan-Type specialization ($u = -t q^2$, $x \mapsto q x$),
starting at $n = 0$, restoring $x$ on both sides, correcting the exponent $n^2 + n + 1$ to
$n^2 + n$, and fixing the hypergeometric argument to $4 q^2 x^2 / \sqrt{-t \varphi_{s,t}}$,
valid for all $x \in \mathbb{C}$:
$x \sum_{n = 0}^\infty \binom{2 n}{n}_q
\frac{q^{n^2 + n}}{(-\sqrt{q}; q)_n (-q; q)_n (1 - q^{2 n + 1})}
\left(\frac{4 x^2}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\frac{x}{1 - q} {}_3\phi_4\left(\sqrt{q}, \sqrt{q}, -\sqrt{q}; q \sqrt{q}, -q \sqrt{q}, 0, 0;
q, \frac{4 q^2 x^2}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_3_iden8_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    x * (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibRatio s t ^ (n ^ 2 + n) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1))) *
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (x / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0, 0]
          (LucasSequence.fibRatio s t)
          (4 * LucasSequence.fibRatio s t ^ 2 * x ^ 2 /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  have hq0 : q ≠ 0 := LucasSequence.fibRatio_ne_zero_of_real hs ht hdisc.le
  have h8 := theo_dfg_iden8_repaired hs ht hdisc (u := -(t : ℂ) * q ^ 2) (x := q * x)
    (hux_sec5_3 hs ht hdisc _)
  have harg : 4 * (q * x) ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
      q * (4 * q * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) := by ring
  rw [neg_neg_mul_div_self_sec5 ht, harg, deformedBasicHypergeom_rogersRamanujan,
    snoc_two_zero_zero,
    show q * (4 * q * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      4 * q ^ 2 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by ring] at h8
  have hlhs_eq :
      (q * x) * (∑' n : ℕ, QAnalogue.qBinom q (2 * n) n *
        ((q ^ 2) ^ (n.choose 2) / (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
          TauCeti.qPochhammer (-q) q n * (1 - q ^ (2 * n + 1))) *
          (4 * q ^ 2 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n)) =
        q * (x * (∑' n : ℕ, QAnalogue.qBinom q (2 * n) n *
          (q ^ (n ^ 2 + n) / (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
            TauCeti.qPochhammer (-q) q n * (1 - q ^ (2 * n + 1))) *
            (4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n))) := by
    rw [mul_assoc q x]
    congr 2
    refine tsum_congr fun n ↦ ?_
    rw [← two_mul_choose_two_add_eq_sec5 n,
      show 2 * n.choose 2 + n + n = 2 * n.choose 2 + 2 * n by ring, pow_add, pow_mul,
      show 4 * q ^ 2 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) =
        q ^ 2 * (4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) by ring, mul_pow]
    ring
  rw [hlhs_eq, show (q * x) / (1 - q) = q * (x / (1 - q)) by ring, mul_assoc q (x / (1 - q))] at h8
  exact mul_left_cancel₀ hq0 h8

/-- Eighth Rogers--Ramanujan-Type specialization with the common factor $x$ cancelled on both
sides (holding at $x = 0$ as well). -/
theorem sec5_3_iden8_div_x {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibRatio s t ^ (n ^ 2 + n) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1))) *
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (1 / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0, 0]
          (LucasSequence.fibRatio s t)
          (4 * LucasSequence.fibRatio s t ^ 2 * x ^ 2 /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  by_cases hx : x = 0
  · subst hx
    have hlhs : (∑' n : ℕ, QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibRatio s t ^ (n ^ 2 + n) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1))) *
          (4 * (0 : ℂ) ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
        1 / (1 - LucasSequence.fibRatio s t) := by
      rw [tsum_eq_single 0]; · simp
      · intro n hn; simp [zero_pow hn]
    rw [hlhs, show (4 * LucasSequence.fibRatio s t ^ 2 * (0 : ℂ) ^ 2 /
        ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) = 0 by simp,
      basicHypergeom_zero_arg, mul_one]
  · have h8 := sec5_3_iden8_repaired hs ht hdisc x
    rw [show x / (1 - LucasSequence.fibRatio s t) =
      x * (1 / (1 - LucasSequence.fibRatio s t)) by ring, mul_assoc] at h8
    exact mul_left_cancel₀ hx h8

end Section6_3

/-! ### Non-Vacuity Witnesses for Both $t < 0$ and $t > 0$ -/

section NonVacuityWitnesses

/-- Non-vacuity check in the $t < 0$ regime at `(s, t) = (3, -2)` (`q = 1/2`, `φ = 2`) for
`sec5_1_iden1_repaired` at `x = 0` and `sec5_2_andrews_iden2_repaired`. -/
theorem sec5_nonvacuity_neg_t :
    ((∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ)) (2 * n) n *
        ((-1 : ℂ) ^ n /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ))
              (LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ)) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ)) n *
            (1 - (LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ) ^ (1 / 2 : ℂ)) ^
              (2 * (n : ℤ) - 1))) *
          (LucasSequence.fibConst (3 : ℝ) (-2 : ℝ) ^ (-(3 / 2 : ℂ)) *
            (-((-2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) * 0) ^ n)) =
      -((-((-2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) /
        ((1 - LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ) ^ (1 / 2 : ℂ)) *
          LucasSequence.fibConst (3 : ℝ) (-2 : ℝ))) ∧
    ((∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ)) (2 * n) n *
        (LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ) ^ (n.choose 2 + n) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ)) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ))
              (LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ)) n))) =
      TauCeti.qPochhammerInf (-LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ))
          (LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ)) *
        TauCeti.qPochhammerInf
          (LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ) ^ (1 / 2 : ℂ) *
            LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ))
          (LucasSequence.fibRatio (3 : ℝ) (-2 : ℝ) ^ 2)) := by
  refine ⟨?_, sec5_2_andrews_iden2_repaired (s := 3) (t := -2) (by norm_num) (by norm_num)
    (by norm_num)⟩
  have h := sec5_1_iden1_repaired (s := 3) (t := -2) (by norm_num) (by norm_num) (by norm_num)
    (x := 0) (by simp)
  simpa only [mul_zero, neg_zero, TauCeti.qPochhammerInf_zero_left, div_self one_ne_zero,
    mul_one] using h

/-- Non-vacuity check in the $t > 0$ regime at `(s, t) = (2, 1)` (`q = (1 - √2) / (1 + √2) < 0`)
for `sec5_1_iden1_repaired` at `x = 0` and `sec5_3_iden8_div_x` at `x = 0`. -/
theorem sec5_nonvacuity_pos_t :
    ((∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio (2 : ℝ) (1 : ℝ)) (2 * n) n *
        ((-1 : ℂ) ^ n /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio (2 : ℝ) (1 : ℝ))
              (LucasSequence.fibRatio (2 : ℝ) (1 : ℝ)) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio (2 : ℝ) (1 : ℝ) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (2 : ℝ) (1 : ℝ)) n *
            (1 - (LucasSequence.fibRatio (2 : ℝ) (1 : ℝ) ^ (1 / 2 : ℂ)) ^
              (2 * (n : ℤ) - 1))) *
          (LucasSequence.fibConst (2 : ℝ) (1 : ℝ) ^ (-(3 / 2 : ℂ)) *
            (-(1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * 0) ^ n)) =
      -((-(1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) /
        ((1 - LucasSequence.fibRatio (2 : ℝ) (1 : ℝ) ^ (1 / 2 : ℂ)) *
          LucasSequence.fibConst (2 : ℝ) (1 : ℝ))) ∧
    ((∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio (2 : ℝ) (1 : ℝ)) (2 * n) n *
        (LucasSequence.fibRatio (2 : ℝ) (1 : ℝ) ^ (n ^ 2 + n) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio (2 : ℝ) (1 : ℝ) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (2 : ℝ) (1 : ℝ)) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio (2 : ℝ) (1 : ℝ))
              (LucasSequence.fibRatio (2 : ℝ) (1 : ℝ)) n *
            (1 - LucasSequence.fibRatio (2 : ℝ) (1 : ℝ) ^ (2 * n + 1))) *
          (4 * (0 : ℂ) ^ 2 / ((-(1 : ℝ) : ℂ) * LucasSequence.fibConst (2 : ℝ) (1 : ℝ)) ^
            (1 / 2 : ℂ)) ^ n)) =
      1 / (1 - LucasSequence.fibRatio (2 : ℝ) (1 : ℝ))) := by
  refine ⟨?_, ?_⟩
  · have h := sec5_1_iden1_repaired (s := 2) (t := 1) (by norm_num) (by norm_num) (by norm_num)
      (x := 0) (by simp)
    simpa only [mul_zero, neg_zero, TauCeti.qPochhammerInf_zero_left, div_self one_ne_zero,
      mul_one] using h
  · have h := sec5_3_iden8_div_x (s := 2) (t := 1) (by norm_num) (by norm_num) (by norm_num) 0
    rw [show (4 * LucasSequence.fibRatio (2 : ℝ) (1 : ℝ) ^ 2 * (0 : ℂ) ^ 2 /
        ((-(1 : ℝ) : ℂ) * LucasSequence.fibConst (2 : ℝ) (1 : ℝ)) ^ (1 / 2 : ℂ)) = 0 by simp,
      basicHypergeom_zero_arg, mul_one] at h
    exact h

end NonVacuityWitnesses

end Papers.arxiv_2504_07352
