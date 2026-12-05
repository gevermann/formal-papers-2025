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
# Section 6.4–6.5: Exton-Type and $(s, t)$-Catalan $q$-Series (`arXiv:2504.07352v1`)

Formalization of Section 6.4 (Exton-type specialization $u = -t \sqrt{q}$, `main.tex` L1075–1171)
and Section 6.5 ($(s, t)$-Catalan specialization $u = -t \varphi_{s,t}^2$, `main.tex` L1174–1257)
of Ronald Orozco López, *Interesting Deformed $q$-Series Involving The Central Fibonomial
Coefficient* (`arXiv:2504.07352v1`).

## Main declarations

* Section 6.4 (Exton-type identities, $u = -t \sqrt{q}$, converging for all $x \in \mathbb{C}$):
  `summable_sec5_4_iden1_term`, `sec5_4_iden1_repaired`, `summable_norm_sec5_4_iden2_term`,
  `summable_sec5_4_iden2_term`, `sec5_4_iden2_repaired`, `sec5_4_iden3_repaired`,
  `sec5_4_iden4_repaired`, `sec5_4_iden5_repaired`, `sec5_4_iden6_repaired`,
  `sec5_4_iden7_repaired`, `sec5_4_iden8_repaired`, `sec5_4_iden8_div_x`.
* Section 6.5 ($(s, t)$-Catalan identities, $u = -t \varphi_{s,t}^2$):
  `stCatalan_eq_qPochhammer_quot`, `summable_norm_sec5_5_iden3_term`, `summable_sec5_5_iden3_term`,
  `sec5_5_iden3`, `sec5_5_iden4`, `sec5_5_iden5_repaired`, `sec5_5_iden6`,
  `sec5_5_iden7_repaired`, `sec5_5_iden8_repaired`, `sec5_5_iden8_div_x`.
* Non-vacuity witnesses: `sec5_catalan_neg_t_params`, `sec5_5_nonvacuity_neg_t_witness`,
  `sec5_pos_t_params`, `sec5_4_and_5_5_nonvacuity_pos_t_witness`.

## Source correspondence

* Section 6.4 (`arXiv:2504.07352v1`, `main.tex` L1075–1171): `sec5_4_iden1_repaired` through
  `sec5_4_iden8_repaired` and `sec5_4_iden8_div_x`, obtained from the deformed Lehmer series via
  `deformedBasicHypergeom_exton` using the iterated principal fourth root
  $q_4 = (q^{1 / 2})^{1 / 2}$, which preserves the squaring laws when $t > 0$ ($q < 0$).
* Section 6.5 (`arXiv:2504.07352v1`, `main.tex` L1174–1257): `stCatalan_eq_qPochhammer_quot`
  (L1182) and `sec5_5_iden3` through `sec5_5_iden8_repaired` and `sec5_5_iden8_div_x` (L1187–1256).
-/

@[expose] public section

namespace Papers.arxiv_2504_07352

/-! ### Private Branch-Cut, Exton, and Algebraic Helpers -/

section Helpers

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [← Complex.cpow_nat_mul]; norm_num

private lemma q4_sq (q : ℂ) : ((q ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = q ^ (1 / 2 : ℂ) :=
  cpow_half_sq _

private lemma q4_inv_sq (q : ℂ) :
    (((q ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ))⁻¹) ^ 2 = q ^ (-(1 / 2 : ℂ)) := by
  rw [inv_pow, q4_sq, ← Complex.cpow_neg]

private lemma q4_cube_sq (q : ℂ) :
    (((q ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3) ^ 2 = q * q ^ (1 / 2 : ℂ) := by
  calc (((q ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3) ^ 2
      = (((q ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 2) ^ 3 := by ring
    _ = (q ^ (1 / 2 : ℂ)) ^ 3 := by rw [q4_sq]
    _ = (q ^ (1 / 2 : ℂ)) ^ 2 * q ^ (1 / 2 : ℂ) := by ring
    _ = q * q ^ (1 / 2 : ℂ) := by rw [cpow_half_sq]

private lemma q_mul_q4_sq (q : ℂ) :
    (q * (q ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = q ^ 2 * q ^ (1 / 2 : ℂ) := by
  rw [mul_pow, q4_sq]

private lemma q_mul_sqrt_sq (q : ℂ) : (q * q ^ (1 / 2 : ℂ)) ^ 2 = q ^ 3 := by
  rw [mul_pow, cpow_half_sq]; ring

private lemma I_mul_q4_sq (q : ℂ) :
    (Complex.I * (q ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -(q ^ (1 / 2 : ℂ)) := by
  rw [mul_pow, Complex.I_sq, q4_sq, neg_one_mul]

private lemma I_mul_q4_cube_sq (q : ℂ) :
    (Complex.I * ((q ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3) ^ 2 = -(q * q ^ (1 / 2 : ℂ)) := by
  rw [mul_pow, Complex.I_sq, q4_cube_sq, neg_one_mul]

private lemma exton_r0 {q sqq a₀ sa₀ z : ℂ} (hsq : sqq ^ 2 = q) (ha₀ : sa₀ ^ 2 = a₀) :
    QCalculus.deformedBasicHypergeom ![a₀] ![] q sqq z =
      QCalculus.basicHypergeom ![sa₀, -sa₀] ![-sqq, 0] sqq (-z) := by
  rw [deformedBasicHypergeom_exton (a := ![a₀]) (b := ![]) (sa := ![sa₀]) (sb := ![])
    hsq (fun i ↦ by fin_cases i; exact ha₀) (fun j ↦ Fin.elim0 j) z]
  congr 1
  · ext i; fin_cases i <;> rfl
  · ext j; fin_cases j <;> simp [Fin.snoc]

private lemma exton_r1 {q sqq a₀ a₁ sa₀ sa₁ b₀ sb₀ z : ℂ} (hsq : sqq ^ 2 = q)
    (ha₀ : sa₀ ^ 2 = a₀) (ha₁ : sa₁ ^ 2 = a₁) (hb₀ : sb₀ ^ 2 = b₀) :
    QCalculus.deformedBasicHypergeom ![a₀, a₁] ![b₀] q sqq z =
      QCalculus.basicHypergeom ![sa₀, -sa₀, sa₁, -sa₁] ![sb₀, -sb₀, -sqq, 0] sqq (-z) := by
  rw [deformedBasicHypergeom_exton (a := ![a₀, a₁]) (b := ![b₀]) (sa := ![sa₀, sa₁])
    (sb := ![sb₀]) hsq (fun i ↦ by fin_cases i <;> [exact ha₀; exact ha₁])
    (fun j ↦ by fin_cases j; exact hb₀) z]
  congr 1
  · ext i; fin_cases i <;> rfl
  · ext j; fin_cases j <;> simp [Fin.snoc]

private lemma exton_r2 {q sqq a₀ a₁ a₂ sa₀ sa₁ sa₂ b₀ b₁ sb₀ sb₁ z : ℂ} (hsq : sqq ^ 2 = q)
    (ha₀ : sa₀ ^ 2 = a₀) (ha₁ : sa₁ ^ 2 = a₁) (ha₂ : sa₂ ^ 2 = a₂)
    (hb₀ : sb₀ ^ 2 = b₀) (hb₁ : sb₁ ^ 2 = b₁) :
    QCalculus.deformedBasicHypergeom ![a₀, a₁, a₂] ![b₀, b₁] q sqq z =
      QCalculus.basicHypergeom
        ![sa₀, -sa₀, sa₁, -sa₁, sa₂, -sa₂] ![sb₀, -sb₀, sb₁, -sb₁, -sqq, 0] sqq (-z) := by
  rw [deformedBasicHypergeom_exton (a := ![a₀, a₁, a₂]) (b := ![b₀, b₁])
    (sa := ![sa₀, sa₁, sa₂]) (sb := ![sb₀, sb₁]) hsq
    (fun i ↦ by fin_cases i <;> [exact ha₀; exact ha₁; exact ha₂])
    (fun j ↦ by fin_cases j <;> [exact hb₀; exact hb₁]) z]
  congr 1
  · ext i; fin_cases i <;> rfl
  · ext j; fin_cases j <;> simp [Fin.snoc]

private lemma norm_sqrt_lt_one_sec5 {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ (1 / 2 : ℂ)‖ < 1 := by
  by_cases hq0 : q = 0
  · subst hq0; norm_num
  · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_of_ne_zero hq0,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_lt_one (norm_nonneg q) hq (by norm_num : (0 : ℝ) < 1 / 2)

private lemma one_sub_fibRatio_ne_zero_sec5 {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t) :
    1 - LucasSequence.fibRatio (s : ℂ) t ≠ 0 :=
  sub_ne_zero.mpr (LucasSequence.fibRatio_ne_one_of_real hs hdisc).symm

private lemma one_sub_pow_ne_zero_sec5 {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    1 - q ^ k ≠ 0 := by
  intro h
  have hlt : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma neg_mul_sqq_div {t : ℝ} (ht : t ≠ 0) (sqq : ℂ) :
    -(-(t : ℂ) * sqq) / (t : ℂ) = sqq := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp [htC]

private lemma norm_neg_mul_sqq_div_lt_one {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) :
    ‖-(t : ℂ) * LucasSequence.fibRatio (s : ℂ) t ^ (1 / 2 : ℂ) / (t : ℂ)‖ < 1 := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [show -(t : ℂ) * LucasSequence.fibRatio (s : ℂ) t ^ (1 / 2 : ℂ) / (t : ℂ) =
      -(LucasSequence.fibRatio (s : ℂ) t ^ (1 / 2 : ℂ)) by field_simp [htC], norm_neg]
  exact norm_sqrt_lt_one_sec5 (LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc)

private lemma neg_mul_phi_sq_div {t : ℝ} (ht : t ≠ 0) (φ : ℂ) :
    -(-(t : ℂ) * φ ^ 2) / (t : ℂ) = φ ^ 2 := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp [htC]

private lemma norm_neg_mul_phi_sq_div {t : ℝ} (ht : t ≠ 0) (φ : ℂ) :
    ‖-(t : ℂ) * φ ^ 2 / (t : ℂ)‖ = ‖φ ^ 2‖ := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [show -(t : ℂ) * φ ^ 2 / (t : ℂ) = -(φ ^ 2) by field_simp [htC], norm_neg]

private lemma sec5_4_arg_sqq {t : ℝ} (ht : t ≠ 0) (φ sqq x : ℂ) :
    -(-4 * (-(t : ℂ) * sqq) * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) =
      -4 * sqq * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp [htC]

private lemma sec5_5_arg_phi_sq {t : ℝ} (ht : t ≠ 0) (φ x : ℂ) :
    -4 * (-(t : ℂ) * φ ^ 2) * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      4 * φ ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp [htC]

private lemma mul_div_mul_assoc_cancel (a b c d z : ℂ) :
    a * (b / (c * d) * z) = (a * b / d) / c * z := by
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma mul_div_mul3_assoc_cancel (a b c d e z : ℂ) :
    a * (b / (c * d * e) * z) = (a * b / e) / (c * d) * z := by
  simp only [div_eq_mul_inv, mul_inv]; ring

end Helpers

/-! ### Section 6.4: Exton-Type $q$-Analogues ($u = -t \sqrt{q}$) -/

section Section6_4

/-- Summability of the first Exton-type deformed $q$-Lehmer series for all $x \in \mathbb{C}$. -/
theorem summable_sec5_4_iden1_term {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (x : ℂ) :
    Summable fun n : ℕ ↦
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-1 : ℂ) ^ n * (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            (1 - (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) *
          (LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) ^ n) := by
  set sqq : ℂ := LucasSequence.fibRatio (s : ℂ) t ^ (1 / 2 : ℂ)
  have hsum := summable_dfg_iden1_term hs ht hdisc (u := -(t : ℂ) * sqq) (x := x)
    (Or.inl (norm_neg_mul_sqq_div_lt_one hs ht hdisc))
  simpa only [neg_mul_sqq_div ht sqq] using hsum

/-- First Exton-type deformed $q$-Lehmer identity ($u = -t \sqrt{q}$), holding unconditionally for
all $x \in \mathbb{C}$ when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q
\frac{(-1)^n (\sqrt{q})^{\binom{n}{2}}}
{(-q; q)_n (-\sqrt{q}; q)_n (1 - \sqrt{q}^{2 n - 1})}
(\varphi_{s,t}^{-3 / 2} \sqrt{-t} x)^n =
-\frac{\sqrt{-t}}{(1 - \sqrt{q}) \varphi_{s,t}}
{}_2\phi_2(q_4^{-1}, -q_4^{-1}; -\sqrt{q}, 0; \sqrt{q}, \varphi_{s,t}^{-1 / 2} \sqrt{q} x)$,
where $q_4 = (q^{1 / 2})^{1 / 2}$. -/
theorem sec5_4_iden1_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((-1 : ℂ) ^ n * (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            (1 - (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) *
          (LucasSequence.fibConst s t ^ (-(3 / 2 : ℂ)) * (-t : ℂ) ^ (1 / 2 : ℂ) * x) ^ n)) =
      -((-t : ℂ) ^ (1 / 2 : ℂ)) /
          ((1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * LucasSequence.fibConst s t) *
        QCalculus.basicHypergeom
          ![((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ))⁻¹,
            -(((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ))⁻¹)]
          ![-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibConst s t ^ (-(1 / 2 : ℂ)) *
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ) * x) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  set q4 : ℂ := sqq ^ (1 / 2 : ℂ)
  have h1 := theo_dfg_iden1_repaired hs ht hdisc (-(t : ℂ) * sqq) x
  rw [neg_mul_sqq_div ht sqq,
    exton_r0 (q := q) (sqq := sqq) (a₀ := q ^ (-(1 / 2 : ℂ))) (sa₀ := q4⁻¹)
      (cpow_half_sq q) (q4_inv_sq q), neg_neg] at h1
  exact h1

/-- Absolute summability of the second Exton-type deformed $q$-Lehmer series for all
$x \in \mathbb{C}$. -/
theorem summable_norm_sec5_4_iden2_term {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (x : ℂ) :
    Summable fun n : ℕ ↦
      ‖QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)‖ := by
  set sqq : ℂ := LucasSequence.fibRatio (s : ℂ) t ^ (1 / 2 : ℂ)
  have hsum := summable_norm_dfg_iden2_term hs ht hdisc (u := -(t : ℂ) * sqq) (x := x)
    (Or.inl (norm_neg_mul_sqq_div_lt_one hs ht hdisc))
  simpa only [neg_mul_sqq_div ht sqq] using hsum

/-- Summability of the second Exton-type deformed $q$-Lehmer series for all $x \in \mathbb{C}$. -/
theorem summable_sec5_4_iden2_term {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) (x : ℂ) :
    Summable fun n : ℕ ↦
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n) :=
  (summable_norm_sec5_4_iden2_term hs ht hdisc x).of_norm

/-- Second Exton-type deformed $q$-Lehmer identity ($u = -t \sqrt{q}$), holding unconditionally for
all $x \in \mathbb{C}$ when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q
\frac{(\sqrt{q})^{\binom{n}{2}}}{(-\sqrt{q}; q)_n (-q; q)_n}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^n =
{}_2\phi_2\left(q_4, -q_4; -\sqrt{q}, 0; \sqrt{q}, \frac{-4 x}{\sqrt{-t \varphi_{s,t}}}\right)$,
where $q_4 = (q^{1 / 2})^{1 / 2}$. -/
theorem sec5_4_iden2_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      QCalculus.basicHypergeom
        ![(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ),
          -((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ))]
        ![-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
        (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
        (-4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  set q4 : ℂ := sqq ^ (1 / 2 : ℂ)
  have h2 := theo_dfg_iden2 hs ht hdisc (-(t : ℂ) * sqq) x
  rw [neg_mul_sqq_div ht sqq,
    exton_r0 (q := q) (sqq := sqq) (a₀ := sqq) (sa₀ := q4) (cpow_half_sq q) (q4_sq q),
    show -(4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) = -4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by
      ring] at h2
  exact h2

/-- Third Exton-type deformed $q$-Lehmer identity ($u = -t \sqrt{q}$), holding unconditionally for
all $x \in \mathbb{C}$ when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$:
$\sum_{n = 0}^\infty \binom{2 n}{n}_q
\frac{(\sqrt{q})^{\binom{n}{2}}}{(-\sqrt{q}; q)_n (-q; q)_n (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\frac{1}{1 - q}
{}_4\phi_4\left(q_4, -q_4, \sqrt{q}, -\sqrt{q}; q, -q, -\sqrt{q}, 0; \sqrt{q},
\frac{-4 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_4_iden3_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (1 / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.basicHypergeom
          ![(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ),
            -((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)),
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
          ![LucasSequence.fibRatio s t, -LucasSequence.fibRatio s t,
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (-4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  set q4 : ℂ := sqq ^ (1 / 2 : ℂ)
  have h3 := theo_dfg_iden3 hs ht hdisc (u := -(t : ℂ) * sqq) (x := x)
    (Or.inl (norm_neg_mul_sqq_div_lt_one hs ht hdisc))
  rw [neg_mul_sqq_div ht sqq,
    exton_r1 (q := q) (sqq := sqq) (a₀ := sqq) (a₁ := q) (sa₀ := q4) (sa₁ := sqq)
      (b₀ := q ^ 2) (sb₀ := q) (cpow_half_sq q) (q4_sq q) (cpow_half_sq q) rfl,
    show -(4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) = -4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by
      ring] at h3
  exact h3

/-- Fourth Exton-type deformed $q$-Lehmer identity ($u = -t \sqrt{q}$), holding unconditionally for
all $x \in \mathbb{C}$ when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(\sqrt{q})^{\binom{n + 1}{2}}}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{(1 - q)^2 \sqrt{-t \varphi_{s,t}}}
{}_6\phi_6\left(q_4^3, -q_4^3, \sqrt{q}, -\sqrt{q}, \sqrt{q}, -\sqrt{q};
q, -q, q, -q, -\sqrt{q}, 0; \sqrt{q}, \frac{-4 \sqrt{q} x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_4_iden4_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ ((n + 1).choose 2) /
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
          ![((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3,
            -(((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3),
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)),
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
          ![LucasSequence.fibRatio s t, -LucasSequence.fibRatio s t,
            LucasSequence.fibRatio s t, -LucasSequence.fibRatio s t,
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (-4 * (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  set q4 : ℂ := sqq ^ (1 / 2 : ℂ)
  have h4 := theo_dfg_iden4 hs ht hdisc (u := -(t : ℂ) * sqq) (x := x)
    (Or.inl (norm_neg_mul_sqq_div_lt_one hs ht hdisc))
  rw [neg_mul_sqq_div ht sqq,
    exton_r2 (q := q) (sqq := sqq) (a₀ := q * sqq) (a₁ := q) (a₂ := q)
      (sa₀ := q4 ^ 3) (sa₁ := sqq) (sa₂ := sqq) (b₀ := q ^ 2) (b₁ := q ^ 2)
      (sb₀ := q) (sb₁ := q) (cpow_half_sq q) (q4_cube_sq q) (cpow_half_sq q) (cpow_half_sq q)
      rfl rfl,
    sec5_4_arg_sqq ht φ sqq x] at h4
  exact h4

/-- Fifth Exton-type deformed $q$-Lehmer identity ($u = -t \sqrt{q}$), holding unconditionally for
all $x \in \mathbb{C}$ when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(\sqrt{q})^{\binom{n + 1}{2}}}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1}) (1 - q^{n + 2})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{(1 - q)^3 (1 + q) \sqrt{-t \varphi_{s,t}}}
{}_6\phi_6\left(q_4^3, -q_4^3, \sqrt{q}, -\sqrt{q}, \sqrt{q}, -\sqrt{q};
q, -q, q \sqrt{q}, -q \sqrt{q}, -\sqrt{q}, 0; \sqrt{q},
\frac{-4 \sqrt{q} x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_4_iden5_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ ((n + 1).choose 2) /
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
          ![((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3,
            -(((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3),
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)),
            LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
          ![LucasSequence.fibRatio s t, -LucasSequence.fibRatio s t,
            LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (-4 * (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  set q4 : ℂ := sqq ^ (1 / 2 : ℂ)
  have h5 := theo_dfg_iden5_repaired hs ht hdisc (u := -(t : ℂ) * sqq) (x := x)
    (Or.inl (norm_neg_mul_sqq_div_lt_one hs ht hdisc))
  rw [neg_mul_sqq_div ht sqq,
    exton_r2 (q := q) (sqq := sqq) (a₀ := q * sqq) (a₁ := q) (a₂ := q)
      (sa₀ := q4 ^ 3) (sa₁ := sqq) (sa₂ := sqq) (b₀ := q ^ 2) (b₁ := q ^ 3)
      (sb₀ := q) (sb₁ := q * sqq) (cpow_half_sq q) (q4_cube_sq q) (cpow_half_sq q)
      (cpow_half_sq q) rfl (q_mul_sqrt_sq q),
    sec5_4_arg_sqq ht φ sqq x] at h5
  exact h5

/-- Sixth Exton-type deformed $q$-Lehmer identity ($u = -t \sqrt{q}$), holding unconditionally for
all $x \in \mathbb{C}$ when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(1 - q^{n + 1}) (\sqrt{q})^{\binom{n + 1}{2}}}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{\sqrt{-t \varphi_{s,t}}}
{}_2\phi_2\left(q_4^3, -q_4^3; -\sqrt{q}, 0; \sqrt{q},
\frac{-4 \sqrt{q} x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_4_iden6_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) *
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1)) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.basicHypergeom
          ![((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3,
            -(((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3)]
          ![-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (-4 * (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  set q4 : ℂ := sqq ^ (1 / 2 : ℂ)
  have h6 := theo_dfg_iden6 hs ht hdisc (u := -(t : ℂ) * sqq) (x := x)
    (Or.inl (norm_neg_mul_sqq_div_lt_one hs ht hdisc))
  rw [neg_mul_sqq_div ht sqq,
    exton_r0 (q := q) (sqq := sqq) (a₀ := q * sqq) (sa₀ := q4 ^ 3)
      (cpow_half_sq q) (q4_cube_sq q),
    sec5_4_arg_sqq ht φ sqq x] at h6
  exact h6

/-- Seventh Exton-type deformed $q$-Lehmer identity ($u = -t \sqrt{q}$), holding unconditionally for
all $x \in \mathbb{C}$ when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$:
$\sum_{n = 0}^\infty \binom{2 (n + 1)}{n + 1}_q
\frac{(1 - q^{n + 1})^2 (\sqrt{q})^{\binom{n + 1}{2}}}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - q)(1 - \sqrt{q}) x}{\sqrt{-t \varphi_{s,t}}}
{}_2\phi_2\left(q_4^3, -q_4^3; -\sqrt{q}, 0; \sqrt{q},
\frac{-4 q \sqrt{q} x}{\sqrt{-t \varphi_{s,t}}}\right) -
\frac{4^2 (\sqrt{q}; q)_2 \sqrt{q} x^2}{t \varphi_{s,t}}
{}_2\phi_2\left(q q_4, -q q_4; -\sqrt{q}, 0; \sqrt{q},
\frac{-4 q x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_4_iden7_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) ^ 2 *
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ ((n + 1).choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1)) *
          (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
      (4 * (1 - LucasSequence.fibRatio s t) * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.basicHypergeom
          ![((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3,
            -(((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3)]
          ![-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (-4 * LucasSequence.fibRatio s t * (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) -
      (4 ^ 2 * TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio s t) 2 *
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x ^ 2 /
          ((t : ℂ) * LucasSequence.fibConst s t)) *
        QCalculus.basicHypergeom
          ![LucasSequence.fibRatio s t * (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio s t *
              (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ))]
          ![-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (-4 * LucasSequence.fibRatio s t * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  set q4 : ℂ := sqq ^ (1 / 2 : ℂ)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hφ : φ ≠ 0 := LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  have h7 := theo_dfg_iden7_repaired hs ht hdisc (u := -(t : ℂ) * sqq) (x := x)
    (Or.inl (norm_neg_mul_sqq_div_lt_one hs ht hdisc))
  rw [neg_mul_sqq_div ht sqq,
    exton_r0 (q := q) (sqq := sqq) (a₀ := q * sqq) (sa₀ := q4 ^ 3)
      (cpow_half_sq q) (q4_cube_sq q),
    exton_r0 (q := q) (sqq := sqq) (a₀ := q ^ 2 * sqq) (sa₀ := q * q4)
      (cpow_half_sq q) (q_mul_q4_sq q),
    show -(-4 * q * (-(t : ℂ) * sqq) * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) =
      -4 * q * sqq * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by field_simp [htC],
    show -(4 * (-(t : ℂ) * sqq) ^ 2 * x / ((t : ℂ) ^ 2 * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) =
      -4 * q * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by
      rw [mul_pow, neg_sq, cpow_half_sq]; field_simp [htC],
    show (4 ^ 2 * TauCeti.qPochhammer sqq q 2 * (-(t : ℂ) * sqq) * x ^ 2 / ((t : ℂ) ^ 2 * φ)) =
      -(4 ^ 2 * TauCeti.qPochhammer sqq q 2 * sqq * x ^ 2 / ((t : ℂ) * φ)) by
      field_simp [htC, hφ]] at h7
  rw [h7]; ring

/-- Eighth Exton-type deformed $q$-Lehmer identity ($u = -t \sqrt{q}$), holding unconditionally for
all $x \in \mathbb{C}$ when $s > 0$, $t \ne 0$, and $s^2 + 4 t > 0$:
$x \sum_{n = 0}^\infty \binom{2 n}{n}_q
\frac{(\sqrt{q})^{\binom{n}{2}}}{(-\sqrt{q}; q)_n (-q; q)_n (1 - q^{2 n + 1})}
\left(\frac{4 x^2}{\sqrt{-t \varphi_{s,t}}}\right)^n =
\frac{x}{1 - q}
{}_6\phi_6\left(q_4, -q_4, q_4, -q_4, i q_4, -i q_4;
q_4^3, -q_4^3, i q_4^3, -i q_4^3, -\sqrt{q}, 0; \sqrt{q},
\frac{-4 x^2}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_4_iden8_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    x * (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1))) *
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (x / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.basicHypergeom
          ![(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ),
            -((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)),
            (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ),
            -((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)),
            Complex.I * (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ),
            -(Complex.I * (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ))]
          ![((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3,
            -(((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3),
            Complex.I * ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3,
            -(Complex.I * ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (-4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  set q4 : ℂ := sqq ^ (1 / 2 : ℂ)
  have h8 := theo_dfg_iden8_repaired hs ht hdisc (u := -(t : ℂ) * sqq) (x := x)
    (Or.inl (norm_neg_mul_sqq_div_lt_one hs ht hdisc))
  rw [neg_mul_sqq_div ht sqq,
    exton_r2 (q := q) (sqq := sqq) (a₀ := sqq) (a₁ := sqq) (a₂ := -sqq)
      (sa₀ := q4) (sa₁ := q4) (sa₂ := Complex.I * q4)
      (b₀ := q * sqq) (b₁ := -(q * sqq)) (sb₀ := q4 ^ 3) (sb₁ := Complex.I * q4 ^ 3)
      (cpow_half_sq q) (q4_sq q) (q4_sq q) (I_mul_q4_sq q) (q4_cube_sq q) (I_mul_q4_cube_sq q),
    show -(4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      -4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by ring] at h8
  exact h8

/-- Eighth Exton-type deformed $q$-Lehmer identity with the common factor $x$ cancelled on both
sides (valid at $x = 0$ as well). -/
theorem sec5_4_iden8_div_x {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    (x : ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1))) *
          (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n)) =
      (1 / (1 - LucasSequence.fibRatio s t)) *
        QCalculus.basicHypergeom
          ![(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ),
            -((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)),
            (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ),
            -((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)),
            Complex.I * (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ),
            -(Complex.I * (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ))]
          ![((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3,
            -(((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3),
            Complex.I * ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3,
            -(Complex.I * ((LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ^ 3),
            -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)), 0]
          (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
          (-4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  set q4 : ℂ := sqq ^ (1 / 2 : ℂ)
  have h8 := theo_dfg_iden8_div_x hs ht hdisc (u := -(t : ℂ) * sqq) (x := x)
    (Or.inl (norm_neg_mul_sqq_div_lt_one hs ht hdisc))
  rw [neg_mul_sqq_div ht sqq,
    exton_r2 (q := q) (sqq := sqq) (a₀ := sqq) (a₁ := sqq) (a₂ := -sqq)
      (sa₀ := q4) (sa₁ := q4) (sa₂ := Complex.I * q4)
      (b₀ := q * sqq) (b₁ := -(q * sqq)) (sb₀ := q4 ^ 3) (sb₁ := Complex.I * q4 ^ 3)
      (cpow_half_sq q) (q4_sq q) (q4_sq q) (I_mul_q4_sq q) (q4_cube_sq q) (I_mul_q4_cube_sq q),
    show -(4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      -4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by ring] at h8
  exact h8

end Section6_4

/-! ### Section 6.5: $(s, t)$-Catalan Series ($u = -t \varphi_{s,t}^2$) -/

section Section6_5

/-- Deformed $q$-analogue bridge for the $(s, t)$-Catalan numbers:
$C_{\{n\}} = \binom{2 n}{n}_q \varphi_{s,t}^{2 \binom{n}{2}} \frac{1 - q}{1 - q^{n + 1}}$
for real $s > 0$ and $s^2 + 4 t > 0$. -/
theorem stCatalan_eq_qPochhammer_quot {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (n : ℕ) :
    LucasSequence.stCatalan (s : ℂ) t n =
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        LucasSequence.fibConst s t ^ (2 * n.choose 2) *
        (1 - LucasSequence.fibRatio s t) / (1 - LucasSequence.fibRatio s t ^ (n + 1)) :=
  LucasSequence.stCatalan_eq_qBinom hs hdisc n

private lemma qBinom_mul_phi_sq_pow_div_one_sub_pow_succ {s t : ℝ} (hs : 0 < s)
    (hdisc : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibConst s t ^ 2) ^ (n.choose 2) /
        (1 - LucasSequence.fibRatio s t ^ (n + 1)) =
      (1 - LucasSequence.fibRatio s t)⁻¹ * LucasSequence.stCatalan (s : ℂ) t n := by
  have h1q : 1 - LucasSequence.fibRatio (s : ℂ) t ≠ 0 := one_sub_fibRatio_ne_zero_sec5 hs hdisc
  rw [stCatalan_eq_qPochhammer_quot hs hdisc n, ← pow_mul]
  field_simp [h1q]

private lemma qBinom_mul_phi_sq_pow_eq {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (n : ℕ) :
    QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * n) n *
        (LucasSequence.fibConst s t ^ 2) ^ (n.choose 2) =
      (1 - LucasSequence.fibRatio s t)⁻¹ *
        (LucasSequence.stCatalan (s : ℂ) t n * (1 - LucasSequence.fibRatio s t ^ (n + 1))) := by
  have h1q : 1 - LucasSequence.fibRatio (s : ℂ) t ≠ 0 := one_sub_fibRatio_ne_zero_sec5 hs hdisc
  have h1qn : 1 - LucasSequence.fibRatio (s : ℂ) t ^ (n + 1) ≠ 0 :=
    one_sub_pow_ne_zero_sec5 (LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc) (by omega)
  rw [stCatalan_eq_qPochhammer_quot hs hdisc n, ← pow_mul]
  field_simp [h1q, h1qn]

private lemma sec5_5_succ_tsum_factor {s t : ℝ} (hs : 0 < s) (hdisc : 0 < s ^ 2 + 4 * t)
    (f : ℕ → ℂ) :
    (∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
        ((LucasSequence.fibConst s t ^ 2) ^ ((n + 1).choose 2) * f n)) =
      (1 - LucasSequence.fibRatio s t)⁻¹ *
        ∑' n : ℕ,
          LucasSequence.stCatalan (s : ℂ) t (n + 1) *
            (1 - LucasSequence.fibRatio s t ^ (n + 2)) * f n := by
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have heq := qBinom_mul_phi_sq_pow_eq hs hdisc (n + 1)
  calc QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
          ((LucasSequence.fibConst s t ^ 2) ^ ((n + 1).choose 2) * f n)
      = (QAnalogue.qBinom (LucasSequence.fibRatio s t) (2 * (n + 1)) (n + 1) *
          (LucasSequence.fibConst s t ^ 2) ^ ((n + 1).choose 2)) * f n := by ring
    _ = ((1 - LucasSequence.fibRatio s t)⁻¹ *
          (LucasSequence.stCatalan (s : ℂ) t (n + 1) *
            (1 - LucasSequence.fibRatio s t ^ (n + 2)))) * f n := by rw [heq]
    _ = _ := by ring

private lemma hux_phi_sq_of {s t : ℝ} (ht : t ≠ 0) {x : ℂ}
    (hux : ‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ < 1 ∨
      (‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ ≤ 1 ∧
        ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    ‖-(t : ℂ) * LucasSequence.fibConst s t ^ 2 / (t : ℂ)‖ < 1 ∨
      (‖-(t : ℂ) * LucasSequence.fibConst s t ^ 2 / (t : ℂ)‖ ≤ 1 ∧
        ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1) := by
  simpa only [norm_neg_mul_phi_sq_div ht] using hux

/-- Absolute summability of the $(s, t)$-Catalan series under the deformed hypergeometric
convergence condition. -/
theorem summable_norm_sec5_5_iden3_term {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) {x : ℂ}
    (hux : ‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ < 1 ∨
      (‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ ≤ 1 ∧
        ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    Summable fun n : ℕ ↦
      ‖LucasSequence.stCatalan (s : ℂ) t n /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
        (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n‖ := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have h1q : 1 - q ≠ 0 := one_sub_fibRatio_ne_zero_sec5 hs hdisc
  have hq : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real hs hdisc
  have hsum := summable_norm_dfg_iden2_term hs ht hdisc (u := -(t : ℂ) * φ ^ 2) (x := x)
    (hux_phi_sq_of ht hux)
  have hterm : ∀ n : ℕ,
      ‖LucasSequence.stCatalan (s : ℂ) t n /
          (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
          (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n‖ ≤
        (‖1 - q‖ / (1 - ‖q‖)) *
          ‖QAnalogue.qBinom q (2 * n) n *
            ((-(-(t : ℂ) * φ ^ 2) / (t : ℂ)) ^ (n.choose 2) /
              (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
              (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n)‖ := fun n ↦ by
    have heq :
        LucasSequence.stCatalan (s : ℂ) t n /
            (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
            (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n * (1 - q ^ (n + 1)) =
          (1 - q) * (QAnalogue.qBinom q (2 * n) n *
            ((-(-(t : ℂ) * φ ^ 2) / (t : ℂ)) ^ (n.choose 2) /
              (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
              (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n)) := by
      rw [neg_mul_phi_sq_div ht φ]
      have hcat := qBinom_mul_phi_sq_pow_eq hs hdisc n
      change QAnalogue.qBinom q (2 * n) n * (φ ^ 2) ^ (n.choose 2) =
        (1 - q)⁻¹ * (LucasSequence.stCatalan (s : ℂ) t n * (1 - q ^ (n + 1))) at hcat
      calc LucasSequence.stCatalan (s : ℂ) t n /
              (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
              (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n * (1 - q ^ (n + 1))
          = ((1 - q) * ((1 - q)⁻¹ *
              (LucasSequence.stCatalan (s : ℂ) t n * (1 - q ^ (n + 1))))) /
              (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
              (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n := by
            rw [mul_inv_cancel_left₀ h1q]; ring
        _ = (1 - q) * (QAnalogue.qBinom q (2 * n) n *
              ((φ ^ 2) ^ (n.choose 2) /
                (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
                (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n)) := by
            rw [← hcat]; ring
    have h1qn_ne : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero_sec5 hq (by omega)
    have hmul :
        ‖LucasSequence.stCatalan (s : ℂ) t n /
            (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
            (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n‖ =
          ‖1 - q‖ *
            ‖QAnalogue.qBinom q (2 * n) n *
              ((-(-(t : ℂ) * φ ^ 2) / (t : ℂ)) ^ (n.choose 2) /
                (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
                (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n)‖ / ‖1 - q ^ (n + 1)‖ := by
      have hn := congrArg norm heq
      rw [norm_mul _ (1 - q ^ (n + 1)), norm_mul (1 - q)] at hn
      exact eq_div_of_mul_eq (norm_ne_zero_iff.mpr h1qn_ne) hn
    have hpos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
    have hlow : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
      have hpow : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
        rw [norm_pow, pow_succ]
        exact mul_le_of_le_one_left (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
      calc 1 - ‖q‖ ≤ 1 - ‖q ^ (n + 1)‖ := by linarith
        _ = ‖(1 : ℂ)‖ - ‖q ^ (n + 1)‖ := by rw [norm_one]
        _ ≤ ‖1 - q ^ (n + 1)‖ := norm_sub_norm_le _ _
    rw [hmul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (norm_nonneg _) hpos hlow) (norm_nonneg _)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    (hsum.mul_left (‖1 - q‖ / (1 - ‖q‖)))

/-- Summability of the $(s, t)$-Catalan series under the deformed hypergeometric convergence
condition. -/
theorem summable_sec5_5_iden3_term {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0)
    (hdisc : 0 < s ^ 2 + 4 * t) {x : ℂ}
    (hux : ‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ < 1 ∨
      (‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ ≤ 1 ∧
        ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    Summable fun n : ℕ ↦
      LucasSequence.stCatalan (s : ℂ) t n /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
        (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n :=
  (summable_norm_sec5_5_iden3_term hs ht hdisc hux).of_norm

/-- Third $(s, t)$-Catalan deformed $q$-Lehmer identity ($u = -t \varphi_{s,t}^2$):
$\sum_{n = 0}^\infty \frac{C_{\{n\}}}{(-\sqrt{q}; q)_n (-q; q)_n}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^n =
{}_2\Phi_1\left(\sqrt{q}, q; q^2; q, \varphi_{s,t}^2,
\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_5_iden3 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) {x : ℂ}
    (hux : ‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ < 1 ∨
      (‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ ≤ 1 ∧
        ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      LucasSequence.stCatalan (s : ℂ) t n /
        (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
            (LucasSequence.fibRatio s t) n *
          TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n) *
        (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n) =
      QCalculus.deformedBasicHypergeom
        ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ), LucasSequence.fibRatio s t]
        ![LucasSequence.fibRatio s t ^ 2]
        (LucasSequence.fibRatio s t) (LucasSequence.fibConst s t ^ 2)
        (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have h1q : 1 - q ≠ 0 := one_sub_fibRatio_ne_zero_sec5 hs hdisc
  have h3 := theo_dfg_iden3 hs ht hdisc (u := -(t : ℂ) * φ ^ 2) (x := x) (hux_phi_sq_of ht hux)
  rw [neg_mul_phi_sq_div ht φ] at h3
  have hL :
      (∑' n : ℕ,
        QAnalogue.qBinom q (2 * n) n *
          ((φ ^ 2) ^ (n.choose 2) /
            (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n *
              (1 - q ^ (n + 1))) *
            (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n)) =
        (1 - q)⁻¹ *
          ∑' n : ℕ,
            LucasSequence.stCatalan (s : ℂ) t n /
              (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
              (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have heq := qBinom_mul_phi_sq_pow_div_one_sub_pow_succ hs hdisc n
    rw [mul_div_mul_assoc_cancel]
    change (QAnalogue.qBinom q (2 * n) n * (φ ^ 2) ^ (n.choose 2) / (1 - q ^ (n + 1))) /
        (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n) *
        (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n = _
    rw [heq]; ring
  rw [hL, one_div (1 - q)] at h3
  exact mul_left_cancel₀ (inv_ne_zero h1q) h3

/-- Fourth $(s, t)$-Catalan deformed $q$-Lehmer identity ($u = -t \varphi_{s,t}^2$):
$\sum_{n = 0}^\infty
\frac{C_{\{n + 1\}} (1 - q^{n + 2})}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{(1 - q) \sqrt{-t \varphi_{s,t}}}
{}_3\Phi_2\left(q \sqrt{q}, q, q; q^2, q^2; q, \varphi_{s,t}^2,
\frac{4 \varphi_{s,t}^2 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_5_iden4 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) {x : ℂ}
    (hux : ‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ < 1 ∨
      (‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ ≤ 1 ∧
        ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      LucasSequence.stCatalan (s : ℂ) t (n + 1) * (1 - LucasSequence.fibRatio s t ^ (n + 2)) /
        (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
            (LucasSequence.fibRatio s t) (n + 1) *
          TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
            (LucasSequence.fibRatio s t) (n + 1) *
          (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
        (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1)) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((1 - LucasSequence.fibRatio s t) *
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t, LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2, LucasSequence.fibRatio s t ^ 2]
          (LucasSequence.fibRatio s t) (LucasSequence.fibConst s t ^ 2)
          (4 * LucasSequence.fibConst s t ^ 2 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have h1q : 1 - q ≠ 0 := one_sub_fibRatio_ne_zero_sec5 hs hdisc
  have h4 := theo_dfg_iden4 hs ht hdisc (u := -(t : ℂ) * φ ^ 2) (x := x) (hux_phi_sq_of ht hux)
  rw [neg_mul_phi_sq_div ht φ, sec5_5_arg_phi_sq ht φ x] at h4
  have hL :
      (∑' n : ℕ,
        QAnalogue.qBinom q (2 * (n + 1)) (n + 1) *
          ((φ ^ 2) ^ ((n + 1).choose 2) /
            (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1) *
              (1 - q ^ (n + 1))) *
            (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
        (1 - q)⁻¹ *
          ∑' n : ℕ,
            LucasSequence.stCatalan (s : ℂ) t (n + 1) * (1 - q ^ (n + 2)) /
              (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1) *
                (1 - q ^ (n + 1))) *
              (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1) := by
    have hfac := sec5_5_succ_tsum_factor hs hdisc fun n ↦
      (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1) *
        (1 - q ^ (n + 1)))⁻¹ * (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1)
    refine (tsum_congr fun n ↦ ?_).trans (hfac.trans (congrArg _ (tsum_congr fun n ↦ ?_)))
    · simp only [div_eq_mul_inv]; ring
    · simp only [div_eq_mul_inv]; ring
  have hR :
      (4 * (1 - sqq) * x / ((1 - q) ^ 2 * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) *
          QCalculus.deformedBasicHypergeom ![q * sqq, q, q] ![q ^ 2, q ^ 2] q (φ ^ 2)
            (4 * φ ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
        (1 - q)⁻¹ *
          ((4 * (1 - sqq) * x / ((1 - q) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) *
            QCalculus.deformedBasicHypergeom ![q * sqq, q, q] ![q ^ 2, q ^ 2] q (φ ^ 2)
              (4 * φ ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) := by
    field_simp [h1q]
  rw [hL, hR] at h4
  exact mul_left_cancel₀ (inv_ne_zero h1q) h4

/-- Repaired fifth $(s, t)$-Catalan deformed $q$-Lehmer identity ($u = -t \varphi_{s,t}^2$),
correcting the denominator $(1 - q)(1 + q)$ to $(1 - q)^2(1 + q)$:
$\sum_{n = 0}^\infty
\frac{C_{\{n + 1\}}}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1} (1 - q^{n + 1})}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - \sqrt{q}) x}{(1 - q)^2 (1 + q) \sqrt{-t \varphi_{s,t}}}
{}_3\Phi_2\left(q \sqrt{q}, q, q; q^2, q^3; q, \varphi_{s,t}^2,
\frac{4 \varphi_{s,t}^2 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_5_iden5_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {x : ℂ}
    (hux : ‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ < 1 ∨
      (‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ ≤ 1 ∧
        ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      LucasSequence.stCatalan (s : ℂ) t (n + 1) /
        (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
            (LucasSequence.fibRatio s t) (n + 1) *
          TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
            (LucasSequence.fibRatio s t) (n + 1) *
          (1 - LucasSequence.fibRatio s t ^ (n + 1))) *
        (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1)) =
      (4 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((1 - LucasSequence.fibRatio s t) ^ 2 * (1 + LucasSequence.fibRatio s t) *
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ))) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio s t, LucasSequence.fibRatio s t]
          ![LucasSequence.fibRatio s t ^ 2, LucasSequence.fibRatio s t ^ 3]
          (LucasSequence.fibRatio s t) (LucasSequence.fibConst s t ^ 2)
          (4 * LucasSequence.fibConst s t ^ 2 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have h1q : 1 - q ≠ 0 := one_sub_fibRatio_ne_zero_sec5 hs hdisc
  have h5 := theo_dfg_iden5_repaired hs ht hdisc (u := -(t : ℂ) * φ ^ 2) (x := x)
    (hux_phi_sq_of ht hux)
  rw [neg_mul_phi_sq_div ht φ, sec5_5_arg_phi_sq ht φ x] at h5
  have hL :
      (∑' n : ℕ,
        QAnalogue.qBinom q (2 * (n + 1)) (n + 1) *
          ((φ ^ 2) ^ ((n + 1).choose 2) /
            (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1) *
              (1 - q ^ (n + 1)) * (1 - q ^ (n + 2))) *
            (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
        (1 - q)⁻¹ *
          ∑' n : ℕ,
            LucasSequence.stCatalan (s : ℂ) t (n + 1) /
              (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1) *
                (1 - q ^ (n + 1))) *
              (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have heq := qBinom_mul_phi_sq_pow_div_one_sub_pow_succ hs hdisc (n + 1)
    rw [mul_div_mul3_assoc_cancel]
    change (QAnalogue.qBinom q (2 * (n + 1)) (n + 1) * (φ ^ 2) ^ ((n + 1).choose 2) /
          (1 - q ^ (n + 2))) /
        (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1) *
          (1 - q ^ (n + 1))) *
        (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1) = _
    rw [heq]; ring
  have hR :
      (4 * (1 - sqq) * x / ((1 - q) ^ 3 * (1 + q) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) *
          QCalculus.deformedBasicHypergeom ![q * sqq, q, q] ![q ^ 2, q ^ 3] q (φ ^ 2)
            (4 * φ ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
        (1 - q)⁻¹ *
          ((4 * (1 - sqq) * x / ((1 - q) ^ 2 * (1 + q) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) *
            QCalculus.deformedBasicHypergeom ![q * sqq, q, q] ![q ^ 2, q ^ 3] q (φ ^ 2)
              (4 * φ ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) := by
    field_simp [h1q]
  rw [hL, hR] at h5
  exact mul_left_cancel₀ (inv_ne_zero h1q) h5

/-- Sixth $(s, t)$-Catalan deformed $q$-Lehmer identity ($u = -t \varphi_{s,t}^2$):
$\sum_{n = 0}^\infty C_{\{n + 1\}}
\frac{(1 - q^{n + 1}) (1 - q^{n + 2})}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - q)(1 - \sqrt{q}) x}{\sqrt{-t \varphi_{s,t}}}
{}_1\Phi_0\left(q \sqrt{q}; -; q, \varphi_{s,t}^2,
\frac{4 \varphi_{s,t}^2 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_5_iden6 {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t) {x : ℂ}
    (hux : ‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ < 1 ∨
      (‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ ≤ 1 ∧
        ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      LucasSequence.stCatalan (s : ℂ) t (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) * (1 - LucasSequence.fibRatio s t ^ (n + 2)) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1))) *
        (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1)) =
      (4 * (1 - LucasSequence.fibRatio s t) * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) * x /
          ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
          (LucasSequence.fibRatio s t) (LucasSequence.fibConst s t ^ 2)
          (4 * LucasSequence.fibConst s t ^ 2 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have h1q : 1 - q ≠ 0 := one_sub_fibRatio_ne_zero_sec5 hs hdisc
  have h6 := theo_dfg_iden6 hs ht hdisc (u := -(t : ℂ) * φ ^ 2) (x := x) (hux_phi_sq_of ht hux)
  rw [neg_mul_phi_sq_div ht φ, sec5_5_arg_phi_sq ht φ x] at h6
  have hL :
      (∑' n : ℕ,
        QAnalogue.qBinom q (2 * (n + 1)) (n + 1) *
          ((1 - q ^ (n + 1)) * (φ ^ 2) ^ ((n + 1).choose 2) /
            (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1)) *
            (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
        (1 - q)⁻¹ *
          ∑' n : ℕ,
            LucasSequence.stCatalan (s : ℂ) t (n + 1) *
              ((1 - q ^ (n + 1)) * (1 - q ^ (n + 2)) /
                (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1))) *
              (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1) := by
    have hfac := sec5_5_succ_tsum_factor hs hdisc fun n ↦
      ((1 - q ^ (n + 1)) /
        (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1))) *
        (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1)
    refine (tsum_congr fun n ↦ ?_).trans (hfac.trans (congrArg _ (tsum_congr fun n ↦ ?_)))
    · ring
    · ring
  have hR :
      (4 * (1 - sqq) * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) *
          QCalculus.deformedBasicHypergeom ![q * sqq] ![] q (φ ^ 2)
            (4 * φ ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
        (1 - q)⁻¹ *
          ((4 * (1 - q) * (1 - sqq) * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) *
            QCalculus.deformedBasicHypergeom ![q * sqq] ![] q (φ ^ 2)
              (4 * φ ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) := by
    field_simp [h1q]
  rw [hL, hR] at h6
  exact mul_left_cancel₀ (inv_ne_zero h1q) h6

/-- Repaired seventh $(s, t)$-Catalan deformed $q$-Lehmer identity ($u = -t \varphi_{s,t}^2$),
restoring the factor $(1 - q)^2$ in the first term and correcting the sign of the second
hypergeometric argument:
$\sum_{n = 0}^\infty C_{\{n + 1\}}
\frac{(1 - q^{n + 1})^2 (1 - q^{n + 2})}
{(-\sqrt{q}; q)_{n + 1} (-q; q)_{n + 1}}
\left(\frac{4 x}{\sqrt{-t \varphi_{s,t}}}\right)^{n + 1} =
\frac{4 (1 - q)^2 (1 - \sqrt{q}) x}{\sqrt{-t \varphi_{s,t}}}
{}_1\Phi_0\left(q \sqrt{q}; -; q, \varphi_{s,t}^2,
\frac{4 q \varphi_{s,t}^2 x}{\sqrt{-t \varphi_{s,t}}}\right) -
\frac{4^2 (1 - q) (\sqrt{q}; q)_2 \varphi_{s,t}^2 x^2}{t \varphi_{s,t}}
{}_1\Phi_0\left(q^2 \sqrt{q}; -; q, \varphi_{s,t}^2,
\frac{4 \varphi_{s,t}^4 x}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_5_iden7_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {x : ℂ}
    (hux : ‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ < 1 ∨
      (‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ ≤ 1 ∧
        ‖4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      LucasSequence.stCatalan (s : ℂ) t (n + 1) *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) ^ 2 *
          (1 - LucasSequence.fibRatio s t ^ (n + 2)) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) (n + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t)
              (LucasSequence.fibRatio s t) (n + 1))) *
        (4 * x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ (n + 1)) =
      (4 * (1 - LucasSequence.fibRatio s t) ^ 2 * (1 - LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)) *
          x / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
          (LucasSequence.fibRatio s t) (LucasSequence.fibConst s t ^ 2)
          (4 * LucasSequence.fibRatio s t * LucasSequence.fibConst s t ^ 2 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) -
      (4 ^ 2 * (1 - LucasSequence.fibRatio s t) *
          TauCeti.qPochhammer (LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))
            (LucasSequence.fibRatio s t) 2 *
          LucasSequence.fibConst s t ^ 2 * x ^ 2 /
          ((t : ℂ) * LucasSequence.fibConst s t)) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio s t ^ 2 * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)] ![]
          (LucasSequence.fibRatio s t) (LucasSequence.fibConst s t ^ 2)
          (4 * LucasSequence.fibConst s t ^ 4 * x /
            ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hφ : φ ≠ 0 := LucasSequence.fibConst_ne_zero_of_real hs hdisc.le
  have h1q : 1 - q ≠ 0 := one_sub_fibRatio_ne_zero_sec5 hs hdisc
  have h7 := theo_dfg_iden7_repaired hs ht hdisc (u := -(t : ℂ) * φ ^ 2) (x := x)
    (hux_phi_sq_of ht hux)
  rw [neg_mul_phi_sq_div ht φ,
    show -4 * q * (-(t : ℂ) * φ ^ 2) * x / ((t : ℂ) * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      4 * q * φ ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by field_simp [htC],
    show 4 * (-(t : ℂ) * φ ^ 2) ^ 2 * x / ((t : ℂ) ^ 2 * ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
      4 * φ ^ 4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ) by
      rw [mul_pow, neg_sq]; field_simp [htC],
    show (4 ^ 2 * TauCeti.qPochhammer sqq q 2 * (-(t : ℂ) * φ ^ 2) * x ^ 2 / ((t : ℂ) ^ 2 * φ)) =
      -(4 ^ 2 * TauCeti.qPochhammer sqq q 2 * φ ^ 2 * x ^ 2 / ((t : ℂ) * φ)) by
      field_simp [htC, hφ]] at h7
  have hL :
      (∑' n : ℕ,
        QAnalogue.qBinom q (2 * (n + 1)) (n + 1) *
          ((1 - q ^ (n + 1)) ^ 2 * (φ ^ 2) ^ ((n + 1).choose 2) /
            (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1)) *
            (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1))) =
        (1 - q)⁻¹ *
          ∑' n : ℕ,
            LucasSequence.stCatalan (s : ℂ) t (n + 1) *
              ((1 - q ^ (n + 1)) ^ 2 * (1 - q ^ (n + 2)) /
                (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1))) *
              (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1) := by
    have hfac := sec5_5_succ_tsum_factor hs hdisc fun n ↦
      ((1 - q ^ (n + 1)) ^ 2 /
        (TauCeti.qPochhammer (-sqq) q (n + 1) * TauCeti.qPochhammer (-q) q (n + 1))) *
        (4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ (n + 1)
    refine (tsum_congr fun n ↦ ?_).trans (hfac.trans (congrArg _ (tsum_congr fun n ↦ ?_)))
    · ring
    · ring
  have hR :
      (4 * (1 - q) * (1 - sqq) * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) *
          QCalculus.deformedBasicHypergeom ![q * sqq] ![] q (φ ^ 2)
            (4 * q * φ ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) +
        -(4 ^ 2 * TauCeti.qPochhammer sqq q 2 * φ ^ 2 * x ^ 2 / ((t : ℂ) * φ)) *
          QCalculus.deformedBasicHypergeom ![q ^ 2 * sqq] ![] q (φ ^ 2)
            (4 * φ ^ 4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
        (1 - q)⁻¹ *
          ((4 * (1 - q) ^ 2 * (1 - sqq) * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) *
              QCalculus.deformedBasicHypergeom ![q * sqq] ![] q (φ ^ 2)
                (4 * q * φ ^ 2 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) -
            (4 ^ 2 * (1 - q) * TauCeti.qPochhammer sqq q 2 * φ ^ 2 * x ^ 2 / ((t : ℂ) * φ)) *
              QCalculus.deformedBasicHypergeom ![q ^ 2 * sqq] ![] q (φ ^ 2)
                (4 * φ ^ 4 * x / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) := by
    field_simp [h1q]; ring
  rw [hL, hR] at h7
  exact mul_left_cancel₀ (inv_ne_zero h1q) h7

/-- Repaired eighth $(s, t)$-Catalan deformed $q$-Lehmer identity ($u = -t \varphi_{s,t}^2$),
starting the sum at $n = 0$, matching $x$ on both sides, and correcting the hypergeometric
argument to $4 x^2 / \sqrt{-t \varphi_{s,t}}$:
$x \sum_{n = 0}^\infty C_{\{n\}}
\frac{1 - q^{n + 1}}{(-\sqrt{q}; q)_n (-q; q)_n (1 - q^{2 n + 1})}
\left(\frac{4 x^2}{\sqrt{-t \varphi_{s,t}}}\right)^n =
x \, {}_3\Phi_2\left(\sqrt{q}, \sqrt{q}, -\sqrt{q}; q \sqrt{q}, -q \sqrt{q};
q, \varphi_{s,t}^2, \frac{4 x^2}{\sqrt{-t \varphi_{s,t}}}\right)$. -/
theorem sec5_5_iden8_repaired {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {x : ℂ}
    (hux : ‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ < 1 ∨
      (‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ ≤ 1 ∧
        ‖4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    x * (∑' n : ℕ,
      LucasSequence.stCatalan (s : ℂ) t n *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1)))) *
        (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n) =
      x * QCalculus.deformedBasicHypergeom
        ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
          LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
          -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
        ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
          -(LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
        (LucasSequence.fibRatio s t) (LucasSequence.fibConst s t ^ 2)
        (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  set φ : ℂ := LucasSequence.fibConst (s : ℂ) t
  set q : ℂ := LucasSequence.fibRatio (s : ℂ) t
  set sqq : ℂ := q ^ (1 / 2 : ℂ)
  have h1q : 1 - q ≠ 0 := one_sub_fibRatio_ne_zero_sec5 hs hdisc
  have hux' : ‖-(t : ℂ) * φ ^ 2 / (t : ℂ)‖ < 1 ∨
      (‖-(t : ℂ) * φ ^ 2 / (t : ℂ)‖ ≤ 1 ∧
        ‖4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)‖ < 1) := by
    simpa only [norm_neg_mul_phi_sq_div ht] using hux
  have h8 := theo_dfg_iden8_repaired hs ht hdisc (u := -(t : ℂ) * φ ^ 2) (x := x) hux'
  rw [neg_mul_phi_sq_div ht φ] at h8
  have hL :
      x * (∑' n : ℕ,
        QAnalogue.qBinom q (2 * n) n *
          ((φ ^ 2) ^ (n.choose 2) /
            (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n *
              (1 - q ^ (2 * n + 1))) *
            (4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n)) =
        (1 - q)⁻¹ *
          (x * ∑' n : ℕ,
            LucasSequence.stCatalan (s : ℂ) t n *
              ((1 - q ^ (n + 1)) /
                (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n *
                  (1 - q ^ (2 * n + 1)))) *
              (4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n) := by
    rw [← tsum_mul_left]
    have hmul_x :
        (1 - q)⁻¹ *
            (x * ∑' n : ℕ,
              LucasSequence.stCatalan (s : ℂ) t n *
                ((1 - q ^ (n + 1)) /
                  (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n *
                    (1 - q ^ (2 * n + 1)))) *
                (4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n) =
          ∑' n : ℕ,
            (1 - q)⁻¹ * (x *
              (LucasSequence.stCatalan (s : ℂ) t n *
                ((1 - q ^ (n + 1)) /
                  (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n *
                    (1 - q ^ (2 * n + 1)))) *
                (4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n)) := by
      rw [← tsum_mul_left (a := x), ← tsum_mul_left]
    rw [hmul_x]
    refine tsum_congr fun n ↦ ?_
    have heq := qBinom_mul_phi_sq_pow_eq hs hdisc n
    rw [show x * (QAnalogue.qBinom q (2 * n) n *
        ((φ ^ 2) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n *
            (1 - q ^ (2 * n + 1))) *
          (4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n)) =
      x * ((QAnalogue.qBinom q (2 * n) n * (φ ^ 2) ^ (n.choose 2)) /
        (TauCeti.qPochhammer (-sqq) q n * TauCeti.qPochhammer (-q) q n *
          (1 - q ^ (2 * n + 1))) *
        (4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n) by ring, heq]
    ring
  have hR :
      (x / (1 - q)) *
          QCalculus.deformedBasicHypergeom ![sqq, sqq, -sqq] ![q * sqq, -(q * sqq)] q (φ ^ 2)
            (4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ)) =
        (1 - q)⁻¹ *
          (x * QCalculus.deformedBasicHypergeom ![sqq, sqq, -sqq] ![q * sqq, -(q * sqq)] q
            (φ ^ 2) (4 * x ^ 2 / ((-t : ℂ) * φ) ^ (1 / 2 : ℂ))) := by ring
  rw [hL, hR] at h8
  exact mul_left_cancel₀ (inv_ne_zero h1q) h8

/-- Eighth $(s, t)$-Catalan deformed $q$-Lehmer identity with the common factor $x$ cancelled on
both sides (valid at $x = 0$ as well). -/
theorem sec5_5_iden8_div_x {s t : ℝ} (hs : 0 < s) (ht : t ≠ 0) (hdisc : 0 < s ^ 2 + 4 * t)
    {x : ℂ}
    (hux : ‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ < 1 ∨
      (‖LucasSequence.fibConst (s : ℂ) t ^ 2‖ ≤ 1 ∧
        ‖4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)‖ < 1)) :
    (∑' n : ℕ,
      LucasSequence.stCatalan (s : ℂ) t n *
        ((1 - LucasSequence.fibRatio s t ^ (n + 1)) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio s t) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
            (1 - LucasSequence.fibRatio s t ^ (2 * n + 1)))) *
        (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) ^ n) =
      QCalculus.deformedBasicHypergeom
        ![LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
          LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
          -(LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
        ![LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ),
          -(LucasSequence.fibRatio s t * LucasSequence.fibRatio s t ^ (1 / 2 : ℂ))]
        (LucasSequence.fibRatio s t) (LucasSequence.fibConst s t ^ 2)
        (4 * x ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) := by
  by_cases hx : x = 0
  · subst hx
    rw [show (4 * (0 : ℂ) ^ 2 / ((-t : ℂ) * LucasSequence.fibConst s t) ^ (1 / 2 : ℂ)) = 0 by
        simp, QCalculus.deformedBasicHypergeom_zero_right, tsum_eq_single 0]
    · have h1q : 1 - LucasSequence.fibRatio (s : ℂ) t ≠ 0 := one_sub_fibRatio_ne_zero_sec5 hs hdisc
      simp only [zero_add, pow_one, mul_zero, TauCeti.qPochhammer_zero, mul_one,
        LucasSequence.stCatalan_zero, pow_zero, one_mul]
      field_simp [h1q]
    · intro n hn; rw [zero_pow hn, mul_zero]
  · exact mul_left_cancel₀ hx (sec5_5_iden8_repaired hs ht hdisc hux)

end Section6_5

/-! ### Non-Vacuity Witnesses ($t < 0$ and $t > 0$ Negative-$q$ Regimes) -/

section NonVacuity

/-- Concrete parameter evaluation at $(s, t) = (2 / 5, -3 / 100)$ ($t < 0$):
$\varphi_{s,t} = 3 / 10$, $q = 1 / 3$, and $\lVert \varphi_{s,t}^2 \rVert < 1$. -/
theorem sec5_catalan_neg_t_params :
    LucasSequence.fibConst (2 / 5 : ℂ) (-(3 / 100)) = 3 / 10 ∧
      LucasSequence.fibRatio (2 / 5 : ℂ) (-(3 / 100)) = 1 / 3 ∧
      ‖LucasSequence.fibConst (2 / 5 : ℂ) (-(3 / 100)) ^ 2‖ < 1 := by
  have hdisc : (0 : ℝ) ≤ (2 / 5 : ℝ) ^ 2 + 4 * (-(3 / 100 : ℝ)) := by norm_num
  have hφ := LucasSequence.fibConst_real_eq hdisc
  have hφ' := LucasSequence.fibConstConj_real_eq hdisc
  have hsqrt : Real.sqrt ((2 / 5 : ℝ) ^ 2 + 4 * -(3 / 100 : ℝ)) = 1 / 5 := by
    rw [show (2 / 5 : ℝ) ^ 2 + 4 * -(3 / 100 : ℝ) = (1 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hφ hφ'
  push_cast at hφ hφ'
  have hφ_eq : LucasSequence.fibConst (2 / 5 : ℂ) (-(3 / 100)) = 3 / 10 := by rw [hφ]; norm_num
  have hφ'_eq : LucasSequence.fibConstConj (2 / 5 : ℂ) (-(3 / 100)) = 1 / 10 := by
    rw [hφ']; norm_num
  have hq : LucasSequence.fibRatio (2 / 5 : ℂ) (-(3 / 100)) = 1 / 3 := by
    rw [LucasSequence.fibRatio_def, hφ_eq, hφ'_eq]; norm_num
  refine ⟨hφ_eq, hq, ?_⟩
  rw [hφ_eq]; norm_num

/-- Non-vacuity witness for the $(s, t)$-Catalan identity in the $t < 0$ regime at
$(s, t) = (2 / 5, -3 / 100)$: since $\lVert \varphi_{s,t}^2 \rVert = 9 / 100 < 1$, `sec5_5_iden3`
holds for all $x \in \mathbb{C}$. -/
theorem sec5_5_nonvacuity_neg_t_witness (x : ℂ) :
    (∑' n : ℕ,
      LucasSequence.stCatalan (2 / 5 : ℂ) (-(3 / 100)) n /
        (TauCeti.qPochhammer (-(LucasSequence.fibRatio (2 / 5 : ℂ) (-(3 / 100)) ^ (1 / 2 : ℂ)))
            (LucasSequence.fibRatio (2 / 5 : ℂ) (-(3 / 100))) n *
          TauCeti.qPochhammer (-LucasSequence.fibRatio (2 / 5 : ℂ) (-(3 / 100)))
            (LucasSequence.fibRatio (2 / 5 : ℂ) (-(3 / 100))) n) *
        (4 * x / ((3 / 100 : ℂ) * LucasSequence.fibConst (2 / 5 : ℂ) (-(3 / 100))) ^
          (1 / 2 : ℂ)) ^ n) =
      QCalculus.deformedBasicHypergeom
        ![LucasSequence.fibRatio (2 / 5 : ℂ) (-(3 / 100)) ^ (1 / 2 : ℂ),
          LucasSequence.fibRatio (2 / 5 : ℂ) (-(3 / 100))]
        ![LucasSequence.fibRatio (2 / 5 : ℂ) (-(3 / 100)) ^ 2]
        (LucasSequence.fibRatio (2 / 5 : ℂ) (-(3 / 100)))
        (LucasSequence.fibConst (2 / 5 : ℂ) (-(3 / 100)) ^ 2)
        (4 * x / ((3 / 100 : ℂ) * LucasSequence.fibConst (2 / 5 : ℂ) (-(3 / 100))) ^
          (1 / 2 : ℂ)) := by
  have h := sec5_5_iden3 (s := 2 / 5) (t := -(3 / 100)) (by norm_num) (by norm_num) (by norm_num)
    (x := x) (Or.inl (by
      simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] using
        sec5_catalan_neg_t_params.2.2))
  simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, neg_neg] using h

/-- Concrete parameter evaluation at $(s, t) = (1 / 5, 3 / 100)$ ($t > 0$, negative $q$):
$\varphi_{s,t} = 3 / 10$, $q = -1 / 3 < 0$, and $\lVert \varphi_{s,t}^2 \rVert < 1$. -/
theorem sec5_pos_t_params :
    LucasSequence.fibConst (1 / 5 : ℂ) (3 / 100) = 3 / 10 ∧
      LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100) = -(1 / 3) ∧
      ‖LucasSequence.fibConst (1 / 5 : ℂ) (3 / 100) ^ 2‖ < 1 := by
  have hdisc : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ 2 + 4 * (3 / 100 : ℝ) := by norm_num
  have hφ := LucasSequence.fibConst_real_eq hdisc
  have hφ' := LucasSequence.fibConstConj_real_eq hdisc
  have hsqrt : Real.sqrt ((1 / 5 : ℝ) ^ 2 + 4 * (3 / 100 : ℝ)) = 2 / 5 := by
    rw [show (1 / 5 : ℝ) ^ 2 + 4 * (3 / 100 : ℝ) = (2 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hφ hφ'
  push_cast at hφ hφ'
  have hφ_eq : LucasSequence.fibConst (1 / 5 : ℂ) (3 / 100) = 3 / 10 := by rw [hφ]; norm_num
  have hφ'_eq : LucasSequence.fibConstConj (1 / 5 : ℂ) (3 / 100) = -(1 / 10) := by
    rw [hφ']; norm_num
  have hq : LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100) = -(1 / 3) := by
    rw [LucasSequence.fibRatio_def, hφ_eq, hφ'_eq]; norm_num
  refine ⟨hφ_eq, hq, ?_⟩
  rw [hφ_eq]; norm_num

/-- Non-vacuity witness for both Exton-type and $(s, t)$-Catalan identities in the $t > 0$
negative-$q$ regime $(s, t) = (1 / 5, 3 / 100)$ ($q = -1 / 3 < 0$, $\varphi_{s,t} = 3 / 10 < 1$):
`sec5_4_iden2_repaired` and `sec5_5_iden3` hold simultaneously for all $x \in \mathbb{C}$. -/
theorem sec5_4_and_5_5_nonvacuity_pos_t_witness (x : ℂ) :
    ((∑' n : ℕ,
      QAnalogue.qBinom (LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100)) (2 * n) n *
        ((LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100) ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100)) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100))
              (LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100)) n) *
          (4 * x / ((-(3 / 100 : ℂ)) * LucasSequence.fibConst (1 / 5 : ℂ) (3 / 100)) ^
            (1 / 2 : ℂ)) ^ n)) =
      QCalculus.basicHypergeom
        ![(LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100) ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ),
          -((LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100) ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ))]
        ![-(LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100) ^ (1 / 2 : ℂ)), 0]
        (LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100) ^ (1 / 2 : ℂ))
        (-4 * x / ((-(3 / 100 : ℂ)) * LucasSequence.fibConst (1 / 5 : ℂ) (3 / 100)) ^
          (1 / 2 : ℂ))) ∧
    ((∑' n : ℕ,
      LucasSequence.stCatalan (1 / 5 : ℂ) (3 / 100) n /
        (TauCeti.qPochhammer (-(LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100) ^ (1 / 2 : ℂ)))
            (LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100)) n *
          TauCeti.qPochhammer (-LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100))
            (LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100)) n) *
        (4 * x / ((-(3 / 100 : ℂ)) * LucasSequence.fibConst (1 / 5 : ℂ) (3 / 100)) ^
          (1 / 2 : ℂ)) ^ n) =
      QCalculus.deformedBasicHypergeom
        ![LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100) ^ (1 / 2 : ℂ),
          LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100)]
        ![LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100) ^ 2]
        (LucasSequence.fibRatio (1 / 5 : ℂ) (3 / 100))
        (LucasSequence.fibConst (1 / 5 : ℂ) (3 / 100) ^ 2)
        (4 * x / ((-(3 / 100 : ℂ)) * LucasSequence.fibConst (1 / 5 : ℂ) (3 / 100)) ^
          (1 / 2 : ℂ))) := by
  have h2 := sec5_4_iden2_repaired (s := 1 / 5) (t := 3 / 100) (by norm_num) (by norm_num)
    (by norm_num) x
  have h3 := sec5_5_iden3 (s := 1 / 5) (t := 3 / 100) (by norm_num) (by norm_num) (by norm_num)
    (x := x) (Or.inl (by
      simpa only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] using
        sec5_pos_t_params.2.2))
  refine ⟨?_, ?_⟩
  · simpa only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] using h2
  · simpa only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] using h3

end NonVacuity

end Papers.arxiv_2504_07352
