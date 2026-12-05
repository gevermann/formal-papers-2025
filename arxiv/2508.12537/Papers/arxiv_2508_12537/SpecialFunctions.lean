module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.Defs
public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QGauss
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Special Functions, Theta Identities, and Polynomials $\mathsf{P}_n(\xi)$ (Appendices A–B)

Formalization of Appendices A and B of Sergey Sergeev, *On algebraic structures underlying the
rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms:

- **Appendix A (`A1-Section`)**: Jacobi triple-product expansions of $\theta_4, \theta_3,
  \Theta_4, \Theta_3, \mathsf{H}$ (eq. `ATTH`), shift and reflection laws for $\mathsf{H}$,
  Jacobi modular transform (eq. `Ajac`), theta-constant identities for $\Theta_4$ (eq. `AT4`),
  pentagonal expansion of $M_F$ (eq. `AFM`), and normalisation sum identities (eq. `AFnorm`).
- **Appendix B (`A2-Section`)**: Symmetry properties, the four recursion and difference
  equations (eqs. `A2`–`A5`), linear and bilinear generating functions (eqs. `A6`–`A7`), and the
  orthogonality relation (eq. `A8`) for the Laurent polynomials $\mathsf{P}_n(\xi)$.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti QCalculus Filter Topology

/-! ### Appendix A: Theta functions, modular transform, and normalisation sums -/

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  have h0 : 0 ≤ ‖q‖ := norm_nonneg q
  nlinarith

private lemma int_mul_pred_nonneg (n : ℤ) : 0 ≤ n * (n - 1) := by
  rcases le_or_gt n 0 with hn | hn
  · exact mul_nonneg_of_nonpos_of_nonpos hn (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma int_two_dvd_mul_pred (n : ℤ) : (2 : ℤ) ∣ n * (n - 1) := by
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (n - 1), ?_⟩
    rw [hk]
    ring
  · refine ⟨n * k, ?_⟩
    have h1 : n - 1 = 2 * k := by omega
    rw [h1]
    ring

private lemma zpow_sq_mul_pred_div_two (q : ℂ) (n : ℤ) :
    (q ^ 2) ^ (n * (n - 1) / 2) = q ^ (n * (n - 1)) := by
  have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Int.mul_ediv_cancel' (int_two_dvd_mul_pred n)
  have hnn : 0 ≤ n * (n - 1) / 2 := Int.ediv_nonneg (int_mul_pred_nonneg n) (by norm_num)
  lift (n * (n - 1) / 2) to ℕ using hnn with k hk
  rw [zpow_natCast, ← pow_mul, ← zpow_natCast]
  congr 1

/-- Triple-product series expansion of $\theta_4(u; q)$ (Appendix A, eq. `ATTH`). -/
theorem theta4_eq_tsum {qh u : ℂ} (hq : ‖qh‖ < 1) (hu : u ≠ 0) :
    theta4 qh u = ∑' n : ℤ, qh ^ (n ^ 2) * (-u) ^ n := by
  rw [theta4_def]
  by_cases hqh0 : qh = 0
  · subst hqh0
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      qPochhammerInf_zero_right, sub_zero, mul_one]
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro n hn
      rw [zero_zpow _ (fun h => hn (sq_eq_zero_iff.mp h)), zero_mul]
  · have hq2 : ‖qh ^ 2‖ < 1 := norm_sq_lt_one hq
    have htp := QCalculus.tsum_jacobi_triple_product (q := qh ^ 2) (z := qh * u) hq2
      (mul_ne_zero hqh0 hu)
    rw [show qh ^ 2 / (qh * u) = qh * u⁻¹ by field_simp [hqh0, hu]] at htp
    rw [show qPochhammerInf (qh * u) (qh ^ 2) * qPochhammerInf (qh * u⁻¹) (qh ^ 2) *
          qPochhammerInf (qh ^ 2) (qh ^ 2) =
        qPochhammerInf (qh ^ 2) (qh ^ 2) * qPochhammerInf (qh * u) (qh ^ 2) *
          qPochhammerInf (qh * u⁻¹) (qh ^ 2) by ring, ← htp]
    refine tsum_congr fun n => ?_
    rw [zpow_sq_mul_pred_div_two, mul_zpow, show (-u) ^ n = (-1 : ℂ) ^ n * u ^ n by
      rw [neg_eq_neg_one_mul, mul_zpow]]
    have hpow : qh ^ (n * (n - 1)) * qh ^ n = qh ^ (n ^ 2) := by
      rw [← zpow_add₀ hqh0]; congr 1; ring
    linear_combination (-1 : ℂ) ^ n * u ^ n * hpow

/-- Triple-product series expansion of $\theta_3(u; q)$ (Appendix A, eq. `ATTH`). -/
theorem theta3_eq_tsum {qh u : ℂ} (hq : ‖qh‖ < 1) (hu : u ≠ 0) :
    theta3 qh u = ∑' n : ℤ, qh ^ (n ^ 2) * u ^ n := by
  rw [theta3_def, theta4_eq_tsum hq (neg_ne_zero.mpr hu)]; simp

/-- Triple-product series expansion of $\Theta_4(u; q)$ (Appendix A, eq. `ATTH`). -/
theorem bigTheta4_eq_tsum {q u : ℂ} (hq : ‖q‖ < 1) (hu : u ≠ 0) :
    bigTheta4 q u = ∑' n : ℤ, q ^ (n ^ 2) * (-u) ^ n := by
  rw [show bigTheta4 q u = theta4 q u by rw [bigTheta4_def, theta4_def], theta4_eq_tsum hq hu]

/-- Triple-product series expansion of $\Theta_3(u; q)$ (Appendix A, eq. `ATTH`). -/
theorem bigTheta3_eq_tsum {q u : ℂ} (hq : ‖q‖ < 1) (hu : u ≠ 0) :
    bigTheta3 q u = ∑' n : ℤ, q ^ (n ^ 2) * u ^ n := by
  rw [bigTheta3_def, bigTheta4_eq_tsum hq (neg_ne_zero.mpr hu)]; simp

/-- Triple-product series expansion of $\mathsf{H}(u; q)$ (Appendix A, eq. `ATTH`). -/
theorem thetaH_eq_tsum {q u : ℂ} (hq : ‖q‖ < 1) (hu : u ≠ 0) :
    thetaH q u = ∑' n : ℤ, q ^ (n * (n - 1)) * (-1 : ℂ) ^ n * u ^ (2 * n - 1) := by
  rw [thetaH_def]
  have htp := QCalculus.tsum_jacobi_triple_product (q := q ^ 2) (z := u ^ 2)
    (norm_sq_lt_one hq) (pow_ne_zero 2 hu)
  rw [show q ^ 2 / u ^ 2 = q ^ 2 * u⁻¹ ^ 2 by rw [div_eq_mul_inv, inv_pow]] at htp
  rw [show u⁻¹ * qPochhammerInf (u ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2 * u⁻¹ ^ 2) (q ^ 2) *
        qPochhammerInf (q ^ 2) (q ^ 2) =
      u⁻¹ * (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (u ^ 2) (q ^ 2) *
        qPochhammerInf (q ^ 2 * u⁻¹ ^ 2) (q ^ 2)) by ring, ← htp, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [zpow_sq_mul_pred_div_two]
  have hupow : u⁻¹ * (u ^ 2) ^ n = u ^ (2 * n - 1) := by
    rw [← zpow_neg_one, ← zpow_natCast u 2, ← zpow_mul, ← zpow_add₀ hu]; congr 1; ring
  linear_combination q ^ (n * (n - 1)) * (-1 : ℂ) ^ n * hupow

/-- Oddness of $\mathsf{H}(u; q)$ under $u \mapsto -u$. -/
theorem thetaH_neg (q u : ℂ) : thetaH q (-u) = -thetaH q u := by
  rw [thetaH_def, thetaH_def]; simp only [inv_neg, neg_sq]; ring

/-- Inversion symmetry $\mathsf{H}(u^{-1}; q) = -\mathsf{H}(u; q)$. -/
theorem thetaH_inv {q u : ℂ} (hq : ‖q‖ < 1) (hu : u ≠ 0) :
    thetaH q u⁻¹ = -thetaH q u := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  rw [thetaH_def, thetaH_def, inv_inv,
    qPochhammerInf_eq_mul_shift hq2 (u⁻¹ ^ 2), qPochhammerInf_eq_mul_shift hq2 (u ^ 2),
    mul_comm (u⁻¹ ^ 2) (q ^ 2), mul_comm (u ^ 2) (q ^ 2)]
  have h3 : u * (1 - u⁻¹ ^ 2) = -u⁻¹ * (1 - u ^ 2) := by field_simp [hu]; ring
  linear_combination qPochhammerInf (q ^ 2 * u ^ 2) (q ^ 2) *
    qPochhammerInf (q ^ 2 * u⁻¹ ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) * h3

/-- Quasi-periodicity $\mathsf{H}(q u; q) = -q^{-1} u^{-2} \mathsf{H}(u; q)$. -/
theorem thetaH_mul_q {q u : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hu : u ≠ 0) :
    thetaH q (q * u) = -q⁻¹ * u⁻¹ ^ 2 * thetaH q u := by
  have hinv := thetaH_inv hq hu
  rw [thetaH_def] at hinv ⊢
  rw [mul_pow, show q ^ 2 * (q * u)⁻¹ ^ 2 = u⁻¹ ^ 2 by field_simp [hq0, hu]]
  have h3 : (q * u)⁻¹ = q⁻¹ * u⁻¹ ^ 2 * u := by field_simp [hq0, hu]
  rw [show (q * u)⁻¹ * qPochhammerInf (q ^ 2 * u ^ 2) (q ^ 2) *
        qPochhammerInf (u⁻¹ ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) =
      q⁻¹ * u⁻¹ ^ 2 * (u⁻¹⁻¹ * qPochhammerInf (u⁻¹ ^ 2) (q ^ 2) *
        qPochhammerInf (q ^ 2 * u⁻¹⁻¹ ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2)) by
      rw [inv_inv, h3]; ring, hinv]
  ring

private lemma norm_exp_I_pi_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (Complex.I * Real.pi * τ)‖ < 1 := by
  rw [Complex.norm_exp, show (Complex.I * Real.pi * τ).re = -(Real.pi * τ.im) by
    rw [show Complex.I * (Real.pi : ℂ) * τ = ((Real.pi : ℂ) * τ) * Complex.I by ring,
      mul_I_re, im_ofReal_mul], Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma thetaH_eq_mul_jacobiTheta₂ {τ x b : ℂ} (hτ : 0 < τ.im) :
    thetaH (Complex.exp (Complex.I * Real.pi * τ)) (Complex.exp (Real.pi * b * x)) =
      Complex.exp (-Real.pi * b * x) *
        jacobiTheta₂ (-Complex.I * b * x + 1 / 2 - τ / 2) τ := by
  rw [thetaH_eq_tsum (norm_exp_I_pi_mul_lt_one hτ) (Complex.exp_ne_zero _),
    jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add,
    show (-1 : ℂ) ^ n = Complex.exp (Complex.I * Real.pi * n) by
      rw [mul_comm (Complex.I * Real.pi), Complex.exp_int_mul, mul_comm Complex.I,
        Complex.exp_pi_mul_I],
    ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring_nf; simp only [I_sq]; ring

private lemma neg_I_mul_sq_cpow_half {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    (-Complex.I * b ^ 2) ^ (1 / 2 : ℂ) = Complex.exp (-Real.pi * Complex.I / 4) * b := by
  set w : ℂ := Complex.exp (-Real.pi * Complex.I / 4) * b
  have hsq : w ^ 2 = -Complex.I * b ^ 2 := by
    dsimp only [w]
    rw [mul_pow, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (-Real.pi * Complex.I / 4) = -(Real.pi / 2 * Complex.I) by
        push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hwre : 0 < w.re := by
    dsimp only [w]
    rw [show -Real.pi * Complex.I / 4 = (-(Real.pi / 4) : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [mul_re, add_re, cos_ofReal_re, sin_ofReal_re, sin_ofReal_im, add_im,
      cos_ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, zero_add]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hs : 0 < Real.sqrt 2 / 2 := by positivity
    nlinarith
  have hwne : w ≠ 0 := fun h => lt_irrefl (0 : ℝ) (by rwa [h, zero_re] at hwre)
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have him_lt : |w.im| < ‖w‖ := by
    have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have habs : |w.im| ^ 2 < ‖w‖ ^ 2 := by
      simpa [sq_abs] using (show w.im ^ 2 < ‖w‖ ^ 2 by nlinarith [sq_pos_of_pos hwre])
    nlinarith [abs_nonneg w.im, norm_nonneg w]
  have harg_eq : w.arg = Real.arcsin (w.im / ‖w‖) := by
    rw [Complex.arg, ite_eq_left_iff.mpr (fun h => absurd hwre.le h)]
  have harg_lt : w.arg < Real.pi / 2 := by
    rw [harg_eq]
    exact Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hnorm_pos).mpr (lt_of_le_of_lt (le_abs_self _)
      him_lt))
  have harg_gt : -(Real.pi / 2) < w.arg := by
    rw [harg_eq]
    exact Real.neg_pi_div_two_lt_arcsin.mpr ((lt_div_iff₀ hnorm_pos).mpr (by
      linarith [(abs_lt.mp him_lt).1]))
  have hlog : Complex.log (w * w) = Complex.log w + Complex.log w :=
    (Complex.log_mul_eq_add_log_iff hwne hwne).mpr ⟨by linarith, by linarith⟩
  rw [Complex.cpow_def_of_ne_zero (by rw [← hsq]; exact pow_ne_zero 2 hwne), ← hsq, sq, hlog,
    show (Complex.log w + Complex.log w) * (1 / 2 : ℂ) = Complex.log w by ring,
    Complex.exp_log hwne]

/-- Jacobi modular transformation for $\mathsf{H}(u; q)$ (Appendix A, eq. `Ajac`). -/
theorem thetaH_jacobi_transform {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ) :
    let q := Complex.exp (Complex.I * Real.pi * b ^ 2)
    let qbar := Complex.exp (-Complex.I * Real.pi * b⁻¹ ^ 2)
    let u := Complex.exp (Real.pi * b * x)
    let ubar := Complex.exp (Real.pi * b⁻¹ * x)
    let qqtr := Complex.exp (Complex.I * Real.pi * b ^ 2 / 4)
    let qbarqtr := Complex.exp (-Complex.I * Real.pi * b⁻¹ ^ 2 / 4)
    qqtr * thetaH q u =
      Complex.exp (3 * Real.pi * Complex.I / 4 + Complex.I * Real.pi * x ^ 2) *
        b⁻¹ * qbarqtr * thetaH qbar ubar := by
  intro q qbar u ubar qqtr qbarqtr
  have hb0 : b ≠ 0 := fun h => lt_irrefl (0 : ℝ) (by rwa [h, zero_re] at hbre)
  have hτ : 0 < (b ^ 2).im := by rw [sq, mul_im]; nlinarith
  have hτbar : 0 < (-b⁻¹ ^ 2).im := by
    rw [show -b⁻¹ ^ 2 = -1 / (b ^ 2) by field_simp [hb0], neg_div, neg_im, one_div, inv_im,
      neg_div, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr (pow_ne_zero 2 hb0))
  have hL : thetaH q u = Complex.exp (-Real.pi * b * x) *
      jacobiTheta₂ (-Complex.I * b * x + 1 / 2 - b ^ 2 / 2) (b ^ 2) :=
    thetaH_eq_mul_jacobiTheta₂ (τ := b ^ 2) (x := x) (b := b) hτ
  have hR : thetaH qbar ubar = Complex.exp (-Real.pi * b⁻¹ * x) *
      jacobiTheta₂ (-Complex.I * b⁻¹ * x + 1 / 2 - (-b⁻¹ ^ 2) / 2) (-b⁻¹ ^ 2) := by
    rw [show qbar = Complex.exp (Complex.I * Real.pi * (-b⁻¹ ^ 2)) by
      dsimp only [qbar]; congr 1; ring]
    exact thetaH_eq_mul_jacobiTheta₂ (τ := -b⁻¹ ^ 2) (x := x) (b := b⁻¹) hτbar
  set z : ℂ := -Complex.I * b * x + 1 / 2 - b ^ 2 / 2
  have hper :
      jacobiTheta₂ (z / (b ^ 2)) (-1 / (b ^ 2)) =
        jacobiTheta₂ (-Complex.I * b⁻¹ * x + 1 / 2 - (-b⁻¹ ^ 2) / 2) (-b⁻¹ ^ 2) := by
    rw [show -1 / (b ^ 2) = -b⁻¹ ^ 2 by field_simp [hb0],
      show z / (b ^ 2) = (-Complex.I * b⁻¹ * x + 1 / 2 - (-b⁻¹ ^ 2) / 2) - 1 by
        dsimp only [z]; field_simp [hb0]; ring]
    have hadd := jacobiTheta₂_add_left
      (-Complex.I * b⁻¹ * x + 1 / 2 - (-b⁻¹ ^ 2) / 2 - 1) (-b⁻¹ ^ 2)
    rw [sub_add_cancel] at hadd
    exact hadd.symm
  rw [hL, jacobiTheta₂_functional_equation z (b ^ 2), hper, hR,
    neg_I_mul_sq_cpow_half hbre hbim,
    show 1 / (Complex.exp (-Real.pi * Complex.I / 4) * b) =
        Complex.exp (Real.pi * Complex.I / 4) * b⁻¹ by
      rw [one_div, mul_inv, ← Complex.exp_neg]; congr 2; ring]
  dsimp only [qqtr, qbarqtr]
  have hcombL :
      Complex.exp (Complex.I * Real.pi * b ^ 2 / 4) * (Complex.exp (-Real.pi * b * x) *
        (Complex.exp (Real.pi * Complex.I / 4) * b⁻¹ *
          Complex.exp (-Real.pi * Complex.I * z ^ 2 / b ^ 2) *
          jacobiTheta₂ (-Complex.I * b⁻¹ * x + 1 / 2 - -b⁻¹ ^ 2 / 2) (-b⁻¹ ^ 2))) =
      b⁻¹ * Complex.exp (Complex.I * Real.pi * b ^ 2 / 4 + (-Real.pi * b * x) +
          Real.pi * Complex.I / 4 + (-Real.pi * Complex.I * z ^ 2 / b ^ 2)) *
        jacobiTheta₂ (-Complex.I * b⁻¹ * x + 1 / 2 - -b⁻¹ ^ 2 / 2) (-b⁻¹ ^ 2) := by
    simp only [Complex.exp_add]; ring
  have hcombR :
      Complex.exp (3 * Real.pi * Complex.I / 4 + Complex.I * Real.pi * x ^ 2) * b⁻¹ *
        Complex.exp (-Complex.I * Real.pi * b⁻¹ ^ 2 / 4) * (Complex.exp (-Real.pi * b⁻¹ * x) *
          jacobiTheta₂ (-Complex.I * b⁻¹ * x + 1 / 2 - -b⁻¹ ^ 2 / 2) (-b⁻¹ ^ 2)) =
      b⁻¹ * Complex.exp (3 * Real.pi * Complex.I / 4 + Complex.I * Real.pi * x ^ 2 +
          (-Complex.I * Real.pi * b⁻¹ ^ 2 / 4) + (-Real.pi * b⁻¹ * x)) *
        jacobiTheta₂ (-Complex.I * b⁻¹ * x + 1 / 2 - -b⁻¹ ^ 2 / 2) (-b⁻¹ ^ 2) := by
    simp only [Complex.exp_add]; ring
  rw [hcombL, hcombR]
  congr 3; dsimp only [z]; simp only [inv_pow]; field_simp [hb0]; ring_nf
  simp only [I_sq, I_pow_three]; ring

/-- Series expansion of the theta constant $\Theta_4 = \sum_{n \in \mathbb{Z}} (-1)^n q^{n^2}$
(Appendix A, eq. `AT4`). -/
theorem bigTheta4Const_eq_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    bigTheta4Const q = ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n ^ 2) := by
  rw [bigTheta4Const_def, bigTheta4_eq_tsum hq one_ne_zero]
  exact tsum_congr fun n => by ring

/-- Product ratio identity $\Theta_4 = (q; q)_\infty / (-q; q)_\infty$
(Appendix A, eq. `AT4`). -/
theorem bigTheta4Const_eq_div {q : ℂ} (hq : ‖q‖ < 1) :
    bigTheta4Const q = qPochhammerInf q q / qPochhammerInf (-q) q := by
  rw [bigTheta4Const_def, bigTheta4_def, mul_one, inv_one, mul_one]
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have h1 := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  have h2 := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have hqsq_ne : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hneg_ne : qPochhammerInf (-q) q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq (by simpa using hq)
  rw [show q * q = q ^ 2 by ring] at h1
  have hmul : qPochhammerInf q (q ^ 2) * qPochhammerInf (-q) q = 1 := by
    apply mul_left_cancel₀ hqsq_ne
    linear_combination -qPochhammerInf (-q) q * h1 - h2
  rw [eq_div_iff hneg_ne]
  linear_combination -qPochhammerInf q (q ^ 2) * qPochhammerInf (-q) q * h1 +
    qPochhammerInf q q * hmul

/-- Pentagonal-number series expansion of $M_F$ (Appendix A, eq. `AFM`). -/
theorem normMF_eq_tsum {qh : ℂ} (hq : ‖qh‖ < 1) :
    normMF qh = -qh⁻¹ * ∑' m : ℤ, (-1 : ℂ) ^ m * qh ^ (m * (3 * m + 1)) := by
  rw [normMF_def]; congr 1
  rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf (norm_sq_lt_one hq), ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Equiv.neg_apply]
  rw [show (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ m by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]]
  congr 1
  rw [show -m * (3 * -m - 1) = m * (3 * m + 1) by ring]
  have hdvd : (2 : ℤ) ∣ m * (3 * m + 1) := by
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (3 * m + 1), by rw [hk]; ring⟩
    · exact ⟨m * (3 * k + 2), by rw [hk]; ring⟩
  have hnn : 0 ≤ m * (3 * m + 1) := by
    rcases lt_or_ge m 0 with hm | hm
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hdivnn : 0 ≤ m * (3 * m + 1) / 2 := Int.ediv_nonneg hnn (by norm_num)
  have h2 : 2 * (m * (3 * m + 1) / 2) = m * (3 * m + 1) := Int.mul_ediv_cancel' hdvd
  lift (m * (3 * m + 1) / 2) to ℕ using hdivnn with k hk
  rw [zpow_natCast, ← pow_mul, ← zpow_natCast]; congr 1

/-- Double $q$-Pochhammer normalisation sum (Appendix A, eq. `AFnorm`, first identity). -/
theorem tsum_double_qPochhammer {q z₁ z₂ : ℂ} (hq : ‖q‖ < 1) (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1) :
    (∑' n₁ : ℕ, ∑' n₂ : ℕ,
      q ^ (2 * n₁ * n₂) /
        (qPochhammer (q ^ 2) (q ^ 2) n₁ * qPochhammer (q ^ 2) (q ^ 2) n₂) *
        z₁ ^ n₁ * z₂ ^ n₂) =
      qPochhammerInf (z₁ * z₂) (q ^ 2) /
        (qPochhammerInf z₁ (q ^ 2) * qPochhammerInf z₂ (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hz₂_ne : qPochhammerInf z₂ (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 hz₂
  have hinner : ∀ n₁ : ℕ,
      (∑' n₂ : ℕ,
        q ^ (2 * n₁ * n₂) /
          (qPochhammer (q ^ 2) (q ^ 2) n₁ * qPochhammer (q ^ 2) (q ^ 2) n₂) *
          z₁ ^ n₁ * z₂ ^ n₂) =
        (qPochhammerInf z₂ (q ^ 2))⁻¹ *
          (qPochhammer z₂ (q ^ 2) n₁ / qPochhammer (q ^ 2) (q ^ 2) n₁ * z₁ ^ n₁) := by
    intro n₁
    have ht : ‖z₂ * (q ^ 2) ^ n₁‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq2.le)
        (norm_nonneg _)) (by simpa using hz₂)
    have hterm : ∀ n₂ : ℕ,
        q ^ (2 * n₁ * n₂) /
          (qPochhammer (q ^ 2) (q ^ 2) n₁ * qPochhammer (q ^ 2) (q ^ 2) n₂) *
          z₁ ^ n₁ * z₂ ^ n₂ =
        (z₁ ^ n₁ / qPochhammer (q ^ 2) (q ^ 2) n₁) *
          ((z₂ * (q ^ 2) ^ n₁) ^ n₂ / qPochhammer (q ^ 2) (q ^ 2) n₂) := fun n₂ => by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * n₁ * n₂ = 2 * (n₁ * n₂) by ring]; ring
    simp_rw [hterm, tsum_mul_left, QCalculus.tsum_inv_qPochhammer_mul_pow hq2 ht]
    have hsplit := qPochhammerInf_eq_qPochhammer_mul hq2 z₂ n₁
    have hshift_ne : qPochhammerInf (z₂ * (q ^ 2) ^ n₁) (q ^ 2) ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one hq2 ht
    have hfin_ne : qPochhammer z₂ (q ^ 2) n₁ ≠ 0 := fun h =>
      hz₂_ne (by rw [hsplit, h, zero_mul])
    have hinv : (qPochhammerInf (z₂ * (q ^ 2) ^ n₁) (q ^ 2))⁻¹ =
        qPochhammer z₂ (q ^ 2) n₁ / qPochhammerInf z₂ (q ^ 2) := by
      rw [hsplit]; field_simp [hshift_ne, hz₂_ne, hfin_ne]
    rw [one_div, hinv]; ring
  simp_rw [hinner, tsum_mul_left]
  rw [QCalculus.tsum_qBinomial z₂ hq2 hz₁, mul_comm z₂ z₁]; ring

/-- Durfee-square normalisation sum (Appendix A, eq. `AFnorm`, third identity). -/
theorem tsum_durfee_sq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n ^ 2) / qPochhammer (q ^ 2) (q ^ 2) n ^ 2) =
      (qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hd := QCalculus.tsum_durfee hq2 (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
  rw [one_div] at hd; rw [← hd]
  refine tsum_congr fun n => ?_
  rw [sq (qPochhammer (q ^ 2) (q ^ 2) n)]; congr 1
  rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
  cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring

/-! ### Appendix B: Polynomials $\mathsf{P}_n(\xi)$ — symmetries and recursions -/

/-- $\mathsf{P}_0(\xi) = 1$ (Appendix B, eq. `A2`). -/
@[simp]
theorem polyP_zero {K : Type*} [Field K] (q xi : K) : polyP q 0 xi = 1 := by
  simp [polyP_def, QAnalogue.qBinom_self]

/-- $\mathsf{P}_1(\xi) = \xi + \xi^{-1}$ (Appendix B, eq. `A1`). -/
theorem polyP_one {K : Type*} [Field K] (q xi : K) : polyP q 1 xi = xi + xi⁻¹ := by
  rw [polyP_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.cast_one, zpow_neg_one, zero_mul, neg_zero,
    zpow_zero, mul_one, QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self, sub_self]
  have h1 : xi ^ ((2 : ℤ) - 1) = xi := by norm_num
  rw [h1]
  ring

/-- Parity $\mathsf{P}_n(-\xi) = (-1)^n \mathsf{P}_n(\xi)$ (Section 4.3 footnote). -/
theorem polyP_neg {K : Type*} [Field K] (q : K) (n : ℕ) (xi : K) :
    polyP q n (-xi) = (-1 : K) ^ n * polyP q n xi := by
  rw [polyP_def, polyP_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hneg : (-xi) ^ ((2 * k : ℤ) - (n : ℤ)) = (-1 : K) ^ n * xi ^ ((2 * k : ℤ) - (n : ℤ)) := by
    rw [neg_eq_neg_one_mul, mul_zpow]
    congr 1
    rw [zpow_sub₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul, zpow_two]
    simp only [neg_mul, one_mul, neg_neg, zpow_natCast, one_pow, one_div]
    rw [← inv_pow, inv_neg, inv_one]
  rw [hneg]
  ring

/-- Inversion symmetry $\mathsf{P}_n(\xi^{-1}) = \mathsf{P}_n(\xi)$. -/
theorem polyP_inv {K : Type*} [Field K] (q : K) (n : ℕ) (xi : K) :
    polyP q n xi⁻¹ = polyP q n xi := by
  rw [polyP_def, polyP_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub]
  have hcast : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hkn
  have hexp1 : (xi⁻¹) ^ ((2 * ((n - k : ℕ) : ℤ)) - (n : ℤ)) = xi ^ ((2 * k : ℤ) - (n : ℤ)) := by
    rw [inv_zpow, ← zpow_neg, hcast]
    congr 1
    ring
  have hexp2 : -(2 * (((n - k : ℕ) : ℤ) * ((n : ℤ) - ((n - k : ℕ) : ℤ)))) =
      -(2 * ((k : ℤ) * ((n : ℤ) - (k : ℤ)))) := by
    rw [hcast]
    ring
  rw [hexp1, hexp2, QAnalogue.qBinom_sub_self (q ^ 2) hkn]

private lemma polyP_shift_plus {K : Type*} [Field K] {q xi : K} (hq : q ≠ 0) (hxi : xi ≠ 0)
    (n : ℕ) :
    polyP q (n + 1) xi - xi⁻¹ * polyP q n xi = q ^ (-(n : ℤ)) * xi * polyP q n (q * xi) := by
  rw [polyP_def, polyP_def, polyP_def, Finset.mul_sum, Finset.mul_sum]
  nth_rw 1 [Finset.sum_range_succ']
  nth_rw 2 [Finset.sum_range_succ']
  have hzero :
      xi ^ ((2 * ((0 : ℕ) : ℤ)) - ((n + 1 : ℕ) : ℤ)) *
          q ^ (-(2 * (((0 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))))) *
          QAnalogue.qBinom (q ^ 2) (n + 1) 0 -
        xi⁻¹ * (xi ^ ((2 * ((0 : ℕ) : ℤ)) - (n : ℤ)) *
          q ^ (-(2 * (((0 : ℕ) : ℤ) * ((n : ℤ) - ((0 : ℕ) : ℤ))))) *
          QAnalogue.qBinom (q ^ 2) n 0) = 0 := by
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_sub, neg_zero, zpow_zero, mul_one,
      QAnalogue.qBinom_zero_right]
    have hx : xi⁻¹ * xi ^ (-(n : ℤ)) = xi ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hxi]
      congr 1
      push_cast
      ring
    rw [hx, sub_self]
  have hpad :
      ∑ k ∈ Finset.range n,
        (xi⁻¹ * (xi ^ ((2 * ((k + 1 : ℕ) : ℤ)) - (n : ℤ)) *
          q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
          QAnalogue.qBinom (q ^ 2) n (k + 1))) =
      ∑ k ∈ Finset.range (n + 1),
        (xi⁻¹ * (xi ^ ((2 * ((k + 1 : ℕ) : ℤ)) - (n : ℤ)) *
          q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
          QAnalogue.qBinom (q ^ 2) n (k + 1))) := by
    rw [Finset.sum_range_succ, QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_succ_self n)]
    simp
  have hhead :
      ∑ k ∈ Finset.range (n + 1),
        (xi ^ ((2 * ((k + 1 : ℕ) : ℤ)) - ((n + 1 : ℕ) : ℤ)) *
            q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
            QAnalogue.qBinom (q ^ 2) (n + 1) (k + 1)) -
      ∑ k ∈ Finset.range (n + 1),
        (xi⁻¹ * (xi ^ ((2 * ((k + 1 : ℕ) : ℤ)) - (n : ℤ)) *
          q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
          QAnalogue.qBinom (q ^ 2) n (k + 1))) =
      ∑ k ∈ Finset.range (n + 1),
        (q ^ (-(n : ℤ)) * xi * ((q * xi) ^ ((2 * (k : ℤ)) - (n : ℤ)) *
          q ^ (-(2 * ((k : ℤ) * ((n : ℤ) - (k : ℤ))))) * QAnalogue.qBinom (q ^ 2) n k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_zpow, QAnalogue.qBinom_succ_succ (q ^ 2) n k]
    have hx1 : ((2 * ((k + 1 : ℕ) : ℤ)) - ((n + 1 : ℕ) : ℤ)) = (2 * (k : ℤ)) + 1 - (n : ℤ) := by
      push_cast; ring
    have hx2 : xi⁻¹ * xi ^ ((2 * ((k + 1 : ℕ) : ℤ)) - (n : ℤ)) =
        xi ^ ((2 * (k : ℤ)) + 1 - (n : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hxi]; congr 1; push_cast; ring
    have hx3 : xi * xi ^ ((2 * (k : ℤ)) - (n : ℤ)) = xi ^ ((2 * (k : ℤ)) + 1 - (n : ℤ)) := by
      rw [← zpow_one_add₀ hxi]; congr 1; ring
    have hqR : q ^ (-(n : ℤ)) * q ^ ((2 * (k : ℤ)) - (n : ℤ)) *
        q ^ (-(2 * ((k : ℤ) * ((n : ℤ) - (k : ℤ))))) =
        q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))))) := by
      rw [← zpow_add₀ hq, ← zpow_add₀ hq]
      congr 1
      push_cast
      ring
    have hqmid :
        q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
          (q ^ 2) ^ (k + 1) =
        q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ))))) := by
      rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hq]
      congr 1
      push_cast
      ring
    rw [hx1]
    calc xi ^ ((2 * (k : ℤ)) + 1 - (n : ℤ)) *
            q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
            ((q ^ 2) ^ (k + 1) * QAnalogue.qBinom (q ^ 2) n (k + 1) +
              QAnalogue.qBinom (q ^ 2) n k) -
          xi⁻¹ * (xi ^ ((2 * ((k + 1 : ℕ) : ℤ)) - (n : ℤ)) *
            q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
            QAnalogue.qBinom (q ^ 2) n (k + 1))
        = xi ^ ((2 * (k : ℤ)) + 1 - (n : ℤ)) *
            (q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
              (q ^ 2) ^ (k + 1)) * QAnalogue.qBinom (q ^ 2) n (k + 1) +
          xi ^ ((2 * (k : ℤ)) + 1 - (n : ℤ)) *
            q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
            QAnalogue.qBinom (q ^ 2) n k -
          (xi⁻¹ * xi ^ ((2 * ((k + 1 : ℕ) : ℤ)) - (n : ℤ))) *
            q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * ((n : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
            QAnalogue.qBinom (q ^ 2) n (k + 1) := by ring
      _ = xi ^ ((2 * (k : ℤ)) + 1 - (n : ℤ)) *
            q ^ (-(2 * (((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))))) *
            QAnalogue.qBinom (q ^ 2) n k := by rw [hqmid, hx2]; ring
      _ = (xi * xi ^ ((2 * (k : ℤ)) - (n : ℤ))) *
            (q ^ (-(n : ℤ)) * q ^ ((2 * (k : ℤ)) - (n : ℤ)) *
              q ^ (-(2 * ((k : ℤ) * ((n : ℤ) - (k : ℤ)))))) *
            QAnalogue.qBinom (q ^ 2) n k := by rw [hx3, hqR]
      _ = q ^ (-(n : ℤ)) * xi *
            (q ^ ((2 * (k : ℤ)) - (n : ℤ)) * xi ^ ((2 * (k : ℤ)) - (n : ℤ)) *
              q ^ (-(2 * ((k : ℤ) * ((n : ℤ) - (k : ℤ))))) * QAnalogue.qBinom (q ^ 2) n k) := by
            ring
  rw [hpad]
  linear_combination hzero + hhead

private lemma polyP_shift_minus {K : Type*} [Field K] {q xi : K} (hq : q ≠ 0) (hxi : xi ≠ 0)
    (n : ℕ) :
    polyP q (n + 1) xi - xi * polyP q n xi = q ^ (-(n : ℤ)) * xi⁻¹ * polyP q n (xi / q) := by
  have h := polyP_shift_plus (q := q) (xi := xi⁻¹) hq (inv_ne_zero hxi) n
  rw [inv_inv, polyP_inv, polyP_inv] at h
  have hinv : q * xi⁻¹ = (xi / q)⁻¹ := by field_simp [hq, hxi]
  rw [hinv, polyP_inv] at h
  exact h

/-- Homogeneous difference equation for $\mathsf{P}_n(\xi)$ (Appendix B, eq. `A3`). -/
theorem polyP_diff_hom {K : Type*} [Field K] {q xi : K} (hq : q ≠ 0) (hxi : xi ≠ 0)
    (hxi1 : xi ^ 2 ≠ 1) (n : ℕ) :
    polyP q n xi =
      q ^ (-(n : ℤ)) * (xi * polyP q n (q * xi) - xi⁻¹ * polyP q n (xi / q)) / qBracket xi := by
  have hb : qBracket xi ≠ 0 := qBracket_ne_zero hxi hxi1
  rw [eq_div_iff hb, qBracket_def]
  have hp := polyP_shift_plus hq hxi n
  have hm := polyP_shift_minus hq hxi n
  linear_combination hp - hm

/-- First recursion for $\mathsf{P}_n(\xi)$ (Appendix B, eq. `A2`). -/
theorem polyP_rec_first {K : Type*} [Field K] {q xi : K} (hq : q ≠ 0) (hxi : xi ≠ 0)
    (hxi1 : xi ^ 2 ≠ 1) (n : ℕ) :
    polyP q (n + 1) xi =
      q ^ (-(n : ℤ)) * (xi ^ 2 * polyP q n (q * xi) - xi⁻¹ ^ 2 * polyP q n (xi / q)) /
        qBracket xi := by
  have hb : qBracket xi ≠ 0 := qBracket_ne_zero hxi hxi1
  rw [eq_div_iff hb, qBracket_def]
  have hp := polyP_shift_plus hq hxi n
  have hm := polyP_shift_minus hq hxi n
  linear_combination xi * hp - xi⁻¹ * hm

private lemma polyP_shift_up_rel {K : Type*} [Field K] {q xi : K} (hq : q ≠ 0) (hxi : xi ≠ 0)
    (n : ℕ) :
    q ^ (-((n + 1 : ℕ) : ℤ)) * polyP q (n + 1) (q * xi) =
      polyP q (n + 1) xi - (1 - q ^ (-(2 * (n + 1) : ℤ))) * xi⁻¹ * polyP q n xi := by
  have hp := polyP_shift_plus hq hxi n
  have hm := polyP_shift_minus (q := q) (xi := q * xi) hq (mul_ne_zero hq hxi) n
  have hdiv : q * xi / q = xi := mul_div_cancel_left₀ xi hq
  rw [hdiv] at hm
  have hq1 : q ^ (-((n + 1 : ℕ) : ℤ)) * (q * xi) = q ^ (-(n : ℤ)) * xi := by
    rw [← mul_assoc]
    congr 1
    rw [← zpow_add_one₀ hq]
    congr 1
    push_cast
    ring
  have hq2 : q ^ (-((n + 1 : ℕ) : ℤ)) * (q ^ (-(n : ℤ)) * (q * xi)⁻¹) =
      q ^ (-(2 * (n + 1) : ℤ)) * xi⁻¹ := by
    rw [mul_inv, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← zpow_neg_one, ← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    push_cast
    ring
  linear_combination q ^ (-((n + 1 : ℕ) : ℤ)) * hm - hp +
    polyP q n (q * xi) * hq1 + polyP q n xi * hq2

private lemma polyP_shift_down_rel {K : Type*} [Field K] {q xi : K} (hq : q ≠ 0) (hxi : xi ≠ 0)
    (n : ℕ) :
    q ^ (-((n + 1 : ℕ) : ℤ)) * polyP q (n + 1) (xi / q) =
      polyP q (n + 1) xi - (1 - q ^ (-(2 * (n + 1) : ℤ))) * xi * polyP q n xi := by
  have h := polyP_shift_up_rel (q := q) (xi := xi⁻¹) hq (inv_ne_zero hxi) n
  rw [inv_inv, polyP_inv, polyP_inv] at h
  have hinv : q * xi⁻¹ = (xi / q)⁻¹ := by field_simp [hq, hxi]
  rw [hinv, polyP_inv] at h
  exact h

/-- Second (three-term) recursion for $\mathsf{P}_n(\xi)$ (Appendix B, eq. `A4`). -/
theorem polyP_rec_second {K : Type*} [Field K] {q xi : K} (hq : q ≠ 0) (hxi : xi ≠ 0) (n : ℕ) :
    polyP q (n + 2) xi =
      (xi + xi⁻¹) * polyP q (n + 1) xi - (1 - q ^ (-(2 * (n + 1) : ℤ))) * polyP q n xi := by
  have hp := polyP_shift_plus hq hxi (n + 1)
  have hup := polyP_shift_up_rel hq hxi n
  have hxx : xi * xi⁻¹ = 1 := mul_inv_cancel₀ hxi
  linear_combination hp + xi * hup - (1 - q ^ (-(2 * (n + 1) : ℤ))) * polyP q n xi * hxx

/-- Backward recursion for $\mathsf{P}_n(\xi)$ (Appendix B, eq. `A5`). -/
theorem polyP_rec_backward {K : Type*} [Field K] {q xi : K} (hq : q ≠ 0) (hxi : xi ≠ 0)
    (hxi1 : xi ^ 2 ≠ 1) (n : ℕ) :
    (1 - q ^ (-(2 * (n + 1) : ℤ))) * polyP q n xi =
      q ^ (-((n + 1 : ℕ) : ℤ)) * (polyP q (n + 1) (q * xi) - polyP q (n + 1) (xi / q)) /
        qBracket xi := by
  have hb : qBracket xi ≠ 0 := qBracket_ne_zero hxi hxi1
  rw [eq_div_iff hb, qBracket_def]
  have hup := polyP_shift_up_rel hq hxi n
  have hdn := polyP_shift_down_rel hq hxi n
  linear_combination hdn - hup

/-! ### Appendix B: Generating functions (`A6`, `A7`) and orthogonality (`A8`) -/

private lemma qPochhammer_self_ne_zero {Q : ℂ} (hQ : ‖Q‖ < 1) (m : ℕ) :
    qPochhammer Q Q m ≠ 0 := by
  rw [qPochhammer_ne_zero_iff]
  intro k _ h
  have hn : ‖Q * Q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hQ.le)
      (norm_nonneg _)) (by simpa using hQ)
  rw [h, norm_one] at hn; exact lt_irrefl 1 hn

private lemma exists_pos_le_norm_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, δ ≤ ‖qPochhammer q q m‖ := by
  have hinf_pos : 0 < ‖qPochhammerInf q q‖ :=
    norm_pos_iff.mpr (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hev : ∀ᶠ m in Filter.atTop, ‖qPochhammerInf q q‖ / 2 < ‖qPochhammer q q m‖ :=
    (TauCeti.tendsto_qPochhammer hq q).norm.eventually (lt_mem_nhds (half_lt_self hinf_pos))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let S : Finset ℝ := insert (‖qPochhammerInf q q‖ / 2)
    ((Finset.range N).image (fun m => ‖qPochhammer q q m‖))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hSne, (Finset.lt_min'_iff S hSne).mpr fun y hy => ?_, fun m => ?_⟩
  · rcases Finset.mem_insert.mp hy with rfl | hy'
    · positivity
    · rcases Finset.mem_image.mp hy' with ⟨m, _, rfl⟩
      exact norm_pos_iff.mpr (qPochhammer_self_ne_zero hq m)
  · by_cases hm : m < N
    · exact Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)))
    · exact le_trans (Finset.min'_le S _ (Finset.mem_insert_self _ _)) (hN m (not_lt.mp hm)).le

private lemma summable_pow_of_bound {a : ℕ → ℂ} {R C : ℝ} (hR : 0 < R)
    (hbound : ∀ n : ℕ, ‖a n‖ ≤ C * R⁻¹ ^ n) {w : ℂ} (hw : ‖w‖ < R) :
    Summable (fun n : ℕ => a n * w ^ n) := by
  have hgeom : Summable (fun n : ℕ => C * (‖w‖ / R) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hR.le)
      ((div_lt_one hR).mpr hw)).mul_left C
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom).of_norm
  rw [norm_mul, norm_pow, div_pow, div_eq_mul_inv, ← inv_pow]
  calc ‖a n‖ * ‖w‖ ^ n ≤ (C * R⁻¹ ^ n) * ‖w‖ ^ n :=
        mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (norm_nonneg _) _)
    _ = C * (‖w‖ ^ n * R⁻¹ ^ n) := by ring

private lemma exists_polyP_bound {q xi : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hxi : xi ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖polyP q n xi‖ ≤ C * (Real.sqrt ‖q‖) ^ (-(n ^ 2 : ℤ)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_le_norm_qPochhammer hq2
  set M : ℝ := Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖))
  set B : ℝ := M / (δ * δ)
  have hBpos : 0 < B := by positivity
  have hqBinom_le : ∀ n k : ℕ, k ≤ n → ‖QAnalogue.qBinom (q ^ 2) n k‖ ≤ B := fun n k hkn => by
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq2 hkn, norm_div, norm_mul]
    exact div_le_div₀ (Real.exp_pos _).le (QCalculus.norm_qPochhammer_le_exp (q ^ 2) hq2 n)
      (mul_pos hδpos hδpos) (mul_le_mul (hδ k) (hδ (n - k)) hδpos.le (norm_nonneg _))
  set r : ℝ := Real.sqrt ‖q‖
  have hqnorm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hqnorm_pos
  have hr_sq : r ^ 2 = ‖q‖ := Real.sq_sqrt hqnorm_pos.le
  have hsum : Summable (fun m : ℤ => r ^ (m ^ 2) * ‖xi‖ ^ m) := by
    have htp := QCalculus.summable_norm_jacobi_triple_product
      (q := (‖q‖ : ℝ)) (z := r * ‖xi‖)
      (by simpa [Real.norm_of_nonneg hqnorm_pos.le] using hq)
      (mul_ne_zero hr_pos.ne' (norm_pos_iff.mpr hxi).ne')
    refine htp.congr fun m => ?_
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Real.norm_of_nonneg hqnorm_pos.le, Real.norm_of_nonneg (mul_nonneg hr_pos.le (norm_nonneg _)),
      mul_zpow, ← hr_sq]
    have h2 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
      Int.mul_ediv_cancel' (int_two_dvd_mul_pred m)
    have hpow : (r ^ 2) ^ (m * (m - 1) / 2) * r ^ m = r ^ (m ^ 2) := by
      rw [← zpow_natCast r 2, ← zpow_mul, ← zpow_add₀ hr_pos.ne']
      congr 1; linear_combination h2
    linear_combination ‖xi‖ ^ m * hpow
  set S : ℝ := ∑' m : ℤ, r ^ (m ^ 2) * ‖xi‖ ^ m
  have hSpos : 0 < S := by
    have hle : r ^ ((0 : ℤ) ^ 2) * ‖xi‖ ^ (0 : ℤ) ≤ S :=
      hsum.le_tsum (0 : ℤ) (fun m _ => mul_nonneg (zpow_nonneg hr_pos.le _)
        (zpow_nonneg (norm_nonneg _) _))
    have h1 : (1 : ℝ) ≤ S := by simpa using hle
    exact lt_of_lt_of_le one_pos h1
  refine ⟨B * S, mul_pos hBpos hSpos, fun n => ?_⟩
  have hrn_pos : 0 < r ^ (n ^ 2 : ℤ) := zpow_pos hr_pos _
  rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ hrn_pos, polyP_def]
  have htri : ‖∑ k ∈ Finset.range (n + 1),
      xi ^ ((2 * (k : ℤ)) - (n : ℤ)) * q ^ (-(2 * ((k : ℤ) * ((n : ℤ) - (k : ℤ))))) *
        QAnalogue.qBinom (q ^ 2) n k‖ * r ^ (n ^ 2 : ℤ) ≤
      B * ∑ k ∈ Finset.range (n + 1),
        r ^ (((2 * (k : ℤ)) - (n : ℤ)) ^ 2) * ‖xi‖ ^ ((2 * (k : ℤ)) - (n : ℤ)) := by
    calc _ ≤ (∑ k ∈ Finset.range (n + 1),
          ‖xi ^ ((2 * (k : ℤ)) - (n : ℤ)) * q ^ (-(2 * ((k : ℤ) * ((n : ℤ) - (k : ℤ))))) *
            QAnalogue.qBinom (q ^ 2) n k‖) * r ^ (n ^ 2 : ℤ) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) hrn_pos.le
      _ = ∑ k ∈ Finset.range (n + 1),
          ‖xi ^ ((2 * (k : ℤ)) - (n : ℤ)) * q ^ (-(2 * ((k : ℤ) * ((n : ℤ) - (k : ℤ))))) *
            QAnalogue.qBinom (q ^ 2) n k‖ * r ^ (n ^ 2 : ℤ) := Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
          B * (r ^ (((2 * (k : ℤ)) - (n : ℤ)) ^ 2) * ‖xi‖ ^ ((2 * (k : ℤ)) - (n : ℤ))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [norm_mul, norm_mul, norm_zpow, norm_zpow]
        have hqpow : ‖q‖ ^ (-(2 * ((k : ℤ) * ((n : ℤ) - (k : ℤ))))) * r ^ (n ^ 2 : ℤ) =
            r ^ (((2 * (k : ℤ)) - (n : ℤ)) ^ 2) := by
          rw [← hr_sq, ← zpow_natCast r 2, ← zpow_mul, ← zpow_add₀ hr_pos.ne']
          congr 1; push_cast; ring
        have hre : ‖xi‖ ^ ((2 * (k : ℤ)) - (n : ℤ)) *
            ‖q‖ ^ (-(2 * ((k : ℤ) * ((n : ℤ) - (k : ℤ))))) *
            ‖QAnalogue.qBinom (q ^ 2) n k‖ * r ^ (n ^ 2 : ℤ) =
            ‖QAnalogue.qBinom (q ^ 2) n k‖ *
            (r ^ (((2 * (k : ℤ)) - (n : ℤ)) ^ 2) * ‖xi‖ ^ ((2 * (k : ℤ)) - (n : ℤ))) := by
          linear_combination ‖QAnalogue.qBinom (q ^ 2) n k‖ * ‖xi‖ ^ ((2 * (k : ℤ)) - (n : ℤ)) *
            hqpow
        rw [hre]
        exact mul_le_mul_of_nonneg_right
          (hqBinom_le n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          (mul_nonneg (zpow_nonneg hr_pos.le _) (zpow_nonneg (norm_nonneg _) _))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hinj : Function.Injective (fun k : ℕ => (2 * (k : ℤ)) - (n : ℤ)) := fun a b h => by
    dsimp only at h; omega
  have hfin_le :
      ∑ k ∈ Finset.range (n + 1),
        r ^ (((2 * (k : ℤ)) - (n : ℤ)) ^ 2) * ‖xi‖ ^ ((2 * (k : ℤ)) - (n : ℤ)) ≤ S := by
    rw [← Finset.sum_image (f := fun m : ℤ => r ^ (m ^ 2) * ‖xi‖ ^ m)
      (g := fun k : ℕ => (2 * (k : ℤ)) - (n : ℤ)) (fun _ _ _ _ h => hinj h)]
    exact hsum.sum_le_tsum _ (fun m _ => mul_nonneg (zpow_nonneg hr_pos.le _)
      (zpow_nonneg (norm_nonneg _) _))
  exact le_trans htri (mul_le_mul_of_nonneg_left hfin_le hBpos.le)

private lemma tendsto_tsum_pow_zero {a : ℕ → ℂ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, ‖a n‖ ≤ C * R⁻¹ ^ n)
    {w : ℕ → ℂ} (hw : Filter.Tendsto w Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N => ∑' n : ℕ, a n * w N ^ n) Filter.atTop (nhds (a 0)) := by
  have hev_lt : ∀ᶠ N in Filter.atTop, ‖w N‖ < R / 2 :=
    hw.norm.eventually (gt_mem_nhds (by simpa using half_pos hR))
  have hev : ∀ᶠ N in Filter.atTop, ‖w N‖ ≤ R / 2 := hev_lt.mono fun _ h => h.le
  have hdiff : ∀ᶠ N in Filter.atTop,
      ‖(∑' n : ℕ, a n * w N ^ n) - a 0‖ ≤ (2 * C / R) * ‖w N‖ := by
    filter_upwards [hev] with N hN
    have hlt : ‖w N‖ < R := lt_of_le_of_lt hN (half_lt_self hR)
    have hsum := summable_pow_of_bound hR hbound hlt
    have hsum_norm : Summable (fun n : ℕ => ‖a n * w N ^ n‖) := by
      have hgeom : Summable (fun n : ℕ => C * (‖w N‖ / R) ^ n) :=
        (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hR.le)
          ((div_lt_one hR).mpr hlt)).mul_left C
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
      rw [norm_mul, norm_pow, div_pow, div_eq_mul_inv, ← inv_pow]
      calc ‖a n‖ * ‖w N‖ ^ n ≤ (C * R⁻¹ ^ n) * ‖w N‖ ^ n :=
            mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (norm_nonneg _) _)
        _ = C * (‖w N‖ ^ n * R⁻¹ ^ n) := by ring
    rw [hsum.tsum_eq_zero_add]
    simp only [pow_zero, mul_one, add_sub_cancel_left]
    have hshift : Summable (fun n : ℕ => ‖a (n + 1) * w N ^ (n + 1)‖) :=
      (summable_nat_add_iff 1).mpr hsum_norm
    have hgeom2 : Summable (fun n : ℕ => (C / R * ‖w N‖) * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle2 : (∑' n : ℕ, ‖a (n + 1) * w N ^ (n + 1)‖) ≤
        ∑' n : ℕ, (C / R * ‖w N‖) * (1 / 2 : ℝ) ^ n := by
      refine hshift.tsum_le_tsum (fun n => ?_) hgeom2
      rw [norm_mul, norm_pow, pow_succ]
      calc ‖a (n + 1)‖ * (‖w N‖ ^ n * ‖w N‖)
          ≤ (C * R⁻¹ ^ (n + 1)) * ((R / 2) ^ n * ‖w N‖) :=
            mul_le_mul (hbound (n + 1))
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hN n) (norm_nonneg _))
              (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
              (mul_nonneg hC (pow_nonneg (inv_nonneg.mpr hR.le) _))
        _ = (C / R * ‖w N‖) * (R⁻¹ * (R / 2)) ^ n := by
            rw [pow_succ, mul_pow, div_eq_mul_inv]; ring
        _ = (C / R * ‖w N‖) * (1 / 2 : ℝ) ^ n := by congr 2; field_simp [hR.ne']
    have htsum_geom : (∑' n : ℕ, (C / R * ‖w N‖) * (1 / 2 : ℝ) ^ n) = (2 * C / R) * ‖w N‖ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    exact le_trans (norm_tsum_le_tsum_norm hshift) (le_trans hle2 htsum_geom.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (hdiff.mono fun N hN => by simpa using hN) ?_
  simpa using hw.norm.const_mul (2 * C / R)

private lemma tsum_quad_functional_eq {a b : ℕ → ℂ} {w c₀ c₁ c₂ q : ℂ}
    (ha : Summable (fun n : ℕ => a n * w ^ n))
    (hb : Summable (fun n : ℕ => b n * (q * w) ^ n))
    (h0 : a 0 = b 0) (h1 : a 1 = q * b 1 - c₁ * b 0)
    (hrec : ∀ n : ℕ, a (n + 2) - c₀ * a n =
      q ^ (n + 2) * b (n + 2) - c₁ * q ^ (n + 1) * b (n + 1) + c₂ * q ^ n * b n) :
    (1 - c₀ * w ^ 2) * (∑' n : ℕ, a n * w ^ n) =
      (1 - c₁ * w + c₂ * w ^ 2) * (∑' n : ℕ, b n * (q * w) ^ n) := by
  have ha1 : Summable (fun n : ℕ => a (n + 1) * w ^ (n + 1)) := (summable_nat_add_iff 1).mpr ha
  have ha2 : Summable (fun n : ℕ => a (n + 2) * w ^ (n + 2)) := (summable_nat_add_iff 2).mpr ha
  have hb1 : Summable (fun n : ℕ => b (n + 1) * (q * w) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hb
  have hb2 : Summable (fun n : ℕ => b (n + 2) * (q * w) ^ (n + 2)) :=
    (summable_nat_add_iff 2).mpr hb
  have hsplitA : (∑' n : ℕ, a n * w ^ n) =
      a 0 + a 1 * w + ∑' n : ℕ, a (n + 2) * w ^ (n + 2) := by
    rw [ha.tsum_eq_zero_add, ha1.tsum_eq_zero_add]
    simp only [Nat.zero_add, pow_zero, mul_one, pow_one, add_assoc]
  have hsplitB : (∑' n : ℕ, b n * (q * w) ^ n) =
      b 0 + b 1 * (q * w) + ∑' n : ℕ, b (n + 2) * (q * w) ^ (n + 2) := by
    rw [hb.tsum_eq_zero_add, hb1.tsum_eq_zero_add]
    simp only [Nat.zero_add, pow_zero, mul_one, pow_one, add_assoc]
  have hL : (1 - c₀ * w ^ 2) * (∑' n : ℕ, a n * w ^ n) =
      a 0 + a 1 * w + ∑' n : ℕ, (a (n + 2) - c₀ * a n) * w ^ (n + 2) := by
    rw [sub_mul, one_mul, ← tsum_mul_left]; nth_rw 1 [hsplitA]
    have hsub : (∑' n : ℕ, a (n + 2) * w ^ (n + 2)) -
        (∑' n : ℕ, c₀ * w ^ 2 * (a n * w ^ n)) =
        ∑' n : ℕ, (a (n + 2) - c₀ * a n) * w ^ (n + 2) := by
      rw [← ha2.tsum_sub (ha.mul_left _)]
      exact tsum_congr fun n => by rw [pow_add]; ring
    linear_combination hsub
  have hR : (1 - c₁ * w + c₂ * w ^ 2) * (∑' n : ℕ, b n * (q * w) ^ n) =
      b 0 + (q * b 1 - c₁ * b 0) * w +
        ∑' n : ℕ, (q ^ (n + 2) * b (n + 2) - c₁ * q ^ (n + 1) * b (n + 1) +
          c₂ * q ^ n * b n) * w ^ (n + 2) := by
    rw [add_mul, sub_mul, one_mul, ← tsum_mul_left, ← tsum_mul_left]; nth_rw 1 [hsplitB]
    have hsp1 : (∑' n : ℕ, c₁ * w * (b n * (q * w) ^ n)) =
        c₁ * w * b 0 + ∑' n : ℕ, c₁ * w * (b (n + 1) * (q * w) ^ (n + 1)) := by
      rw [(hb.mul_left _).tsum_eq_zero_add]; simp only [pow_zero, mul_one]
    rw [hsp1]
    have hcomb : (∑' n : ℕ, b (n + 2) * (q * w) ^ (n + 2)) -
        (∑' n : ℕ, c₁ * w * (b (n + 1) * (q * w) ^ (n + 1))) +
        (∑' n : ℕ, c₂ * w ^ 2 * (b n * (q * w) ^ n)) =
        ∑' n : ℕ, (q ^ (n + 2) * b (n + 2) - c₁ * q ^ (n + 1) * b (n + 1) +
          c₂ * q ^ n * b n) * w ^ (n + 2) := by
      rw [← hb2.tsum_sub (hb1.mul_left _), ← (hb2.sub (hb1.mul_left _)).tsum_add (hb.mul_left _)]
      exact tsum_congr fun n => by
        rw [mul_pow, mul_pow, mul_pow, pow_add w n 2, pow_add w n 1]; ring
    linear_combination hcomb
  rw [hL, hR, h0, h1]
  congr 1; exact tsum_congr fun n => by rw [hrec n]

private lemma nat_two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩

private noncomputable def a6Coeff (q xi : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) / qPochhammer q q n * polyP q n xi

private lemma a6Coeff_bound {q xi : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hxi : xi ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖a6Coeff q xi n‖ ≤ C * (Real.sqrt ‖q‖)⁻¹ ^ n := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_le_norm_qPochhammer hq
  obtain ⟨Cp, hCppos, hCp⟩ := exists_polyP_bound hq hq0 hxi
  set r : ℝ := Real.sqrt ‖q‖
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hrpos : 0 < r := Real.sqrt_pos.mpr hqpos
  have hrsq : r ^ 2 = ‖q‖ := Real.sq_sqrt hqpos.le
  refine ⟨Cp / δ, div_pos hCppos hδpos, fun n => ?_⟩
  dsimp only [a6Coeff]
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have hqpow : ‖q‖ ^ (n * (n - 1) / 2) * r ^ (-(n ^ 2 : ℤ)) = r⁻¹ ^ n := by
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (nat_two_dvd_mul_pred n)
    rw [← hrsq, ← pow_mul, h2, ← zpow_natCast, ← zpow_add₀ hrpos.ne', inv_pow, ← zpow_natCast,
      ← zpow_neg]
    congr 1
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
  calc ‖q‖ ^ (n * (n - 1) / 2) / ‖qPochhammer q q n‖ * ‖polyP q n xi‖
      ≤ ‖q‖ ^ (n * (n - 1) / 2) / δ * (Cp * r ^ (-(n ^ 2 : ℤ))) :=
        mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) hδpos (hδ n))
          (hCp n) (norm_nonneg _) (div_nonneg (pow_nonneg (norm_nonneg _) _) hδpos.le)
    _ = Cp / δ * (‖q‖ ^ (n * (n - 1) / 2) * r ^ (-(n ^ 2 : ℤ))) := by ring
    _ = Cp / δ * r⁻¹ ^ n := by rw [hqpow]

private lemma a6Coeff_rec {q xi : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hxi : xi ≠ 0) (n : ℕ) :
    a6Coeff q xi (n + 2) - q⁻¹ * a6Coeff q xi n =
      q ^ (n + 2) * a6Coeff q xi (n + 2) - (xi + xi⁻¹) * q ^ (n + 1) * a6Coeff q xi (n + 1) +
        q ^ n * a6Coeff q xi n := by
  have hne1 : 1 - q ^ (n + 1) ≠ 0 := fun h =>
    qPochhammer_self_ne_zero hq (n + 1) (by rw [qPochhammer_succ, ← pow_succ', h, mul_zero])
  have hne2 : 1 - q ^ (n + 2) ≠ 0 := fun h =>
    qPochhammer_self_ne_zero hq (n + 2) (by rw [qPochhammer_succ, ← pow_succ', h, mul_zero])
  dsimp only [a6Coeff]
  rw [polyP_rec_second hq0 hxi n]
  rw [show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel]
  have hp1 : qPochhammer q q (n + 1) = qPochhammer q q n * (1 - q ^ (n + 1)) := by
    rw [qPochhammer_succ, ← pow_succ']
  have hp2 : qPochhammer q q (n + 2) = qPochhammer q q (n + 1) * (1 - q ^ (n + 2)) := by
    rw [qPochhammer_succ, ← pow_succ']
  have he1 : (n + 2) * (n + 1) / 2 = n * (n - 1) / 2 + (2 * n + 1) := by
    have hmul : (n + 2) * (n + 1) = n * (n - 1) + 2 * (2 * n + 1) := by
      cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.add_mul_div_left _ _ two_pos]
  have he2 : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
    have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.add_mul_div_left _ _ two_pos]
  have hqneg : q ^ (-(2 * ((n : ℤ) + 1))) = (q ^ (2 * n + 2))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg]; congr 1
  rw [hp2, hp1, he1, he2, hqneg]
  have hq2n : q ^ (2 * n + 2) = q ^ n * q ^ n * q ^ 2 := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have hq2n1 : q ^ (2 * n + 1) = q ^ n * q ^ n * q := by
    rw [← pow_add, ← pow_succ]; congr 1; ring
  have hqn1 : q ^ (n + 1) = q ^ n * q := pow_succ q n
  have hqn2 : q ^ (n + 2) = q ^ n * q ^ 2 := pow_add q n 2
  have hn1 : (-1 : ℂ) ^ (n + 1) = -(-1 : ℂ) ^ n := by rw [pow_succ]; ring
  have hn2 : (-1 : ℂ) ^ (n + 2) = (-1 : ℂ) ^ n := by rw [pow_add]; ring
  rw [pow_add q _ (2 * n + 1), pow_add q _ n, hq2n, hq2n1, hqn1, hqn2, hn1, hn2]
  have hqpn : qPochhammer q q n ≠ 0 := qPochhammer_self_ne_zero hq n
  have hne1' : 1 - q ^ n * q ≠ 0 := by rwa [← hqn1]
  have hne2' : 1 - q ^ n * q ^ 2 ≠ 0 := by rwa [← hqn2]
  field_simp [hq0, hqpn, hne1', hne2']; ring

/-- Linear generating function for $\mathsf{P}_n(\xi)$ (Appendix B, eq. `A6`). -/
theorem polyP_gen_fun {q xi z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hxi : xi ≠ 0)
    (hz : ‖z‖ < Real.sqrt ‖q‖) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * (z ^ n / qPochhammer q q n) *
      polyP q n xi) =
      qPochhammerInf (z * xi) q * qPochhammerInf (z / xi) q /
        qPochhammerInf (z ^ 2 / q) (q ^ 2) := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hrpos : 0 < Real.sqrt ‖q‖ := Real.sqrt_pos.mpr hqpos
  obtain ⟨C, hCpos, hC⟩ := a6Coeff_bound hq hq0 hxi
  set F : ℂ → ℂ := fun w => ∑' n : ℕ, a6Coeff q xi n * w ^ n
  have hfe : ∀ w : ℂ, ‖w‖ < Real.sqrt ‖q‖ →
      (1 - w ^ 2 / q) * F w = (1 - w * xi) * (1 - w / xi) * F (q * w) := by
    intro w hw
    have hqw : ‖q * w‖ < Real.sqrt ‖q‖ := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)) (by simpa using hw)
    have ha1 : a6Coeff q xi 1 = q * a6Coeff q xi 1 - (xi + xi⁻¹) * a6Coeff q xi 0 := by
      dsimp only [a6Coeff]
      simp only [Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, mul_one, qPochhammer_zero,
        div_one, polyP_zero, pow_one, qPochhammer_one, polyP_one]
      have h1q : 1 - q ≠ 0 := fun h =>
        lt_irrefl (1 : ℝ) (by rwa [← sub_eq_zero.mp h, norm_one] at hq)
      field_simp [h1q]; ring
    have hqfe := tsum_quad_functional_eq (a := a6Coeff q xi) (b := a6Coeff q xi)
      (w := w) (c₀ := q⁻¹) (c₁ := xi + xi⁻¹) (c₂ := 1) (q := q)
      (summable_pow_of_bound hrpos hC hw) (summable_pow_of_bound hrpos hC hqw) rfl ha1
      (fun n => by simpa using a6Coeff_rec hq hq0 hxi n)
    have hL : 1 - q⁻¹ * w ^ 2 = 1 - w ^ 2 / q := by rw [div_eq_mul_inv]; ring
    have hR : 1 - (xi + xi⁻¹) * w + 1 * w ^ 2 = (1 - w * xi) * (1 - w / xi) := by
      field_simp [hxi]; ring
    rwa [hL, hR] at hqfe
  have hiter : ∀ N : ℕ,
      qPochhammer (z ^ 2 / q) (q ^ 2) N * F z =
        qPochhammer (z * xi) q N * qPochhammer (z / xi) q N * F (q ^ N * z) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [qPochhammer_succ, qPochhammer_succ, qPochhammer_succ]
      have hqz : ‖q ^ N * z‖ < Real.sqrt ‖q‖ := by
        rw [norm_mul, norm_pow]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq.le)
          (norm_nonneg _)) (by simpa using hz)
      have hstep := hfe (q ^ N * z) hqz
      rw [show (q ^ N * z) ^ 2 / q = z ^ 2 / q * (q ^ 2) ^ N by
            rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul]; ring,
          show q ^ N * z * xi = z * xi * q ^ N by ring,
          show q ^ N * z / xi = z / xi * q ^ N by ring,
          show q * (q ^ N * z) = q ^ (N + 1) * z by rw [pow_succ']; ring] at hstep
      linear_combination (1 - z ^ 2 / q * (q ^ 2) ^ N) * ih +
        qPochhammer (z * xi) q N * qPochhammer (z / xi) q N * hstep
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hFtend : Filter.Tendsto (fun N => F (q ^ N * z)) Filter.atTop (nhds 1) := by
    rw [← (by simp [a6Coeff] : a6Coeff q xi 0 = 1)]
    exact tendsto_tsum_pow_zero hrpos hCpos.le hC
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const z)
  have heq : qPochhammerInf (z ^ 2 / q) (q ^ 2) * F z =
      qPochhammerInf (z * xi) q * qPochhammerInf (z / xi) q := by
    have hL := (TauCeti.tendsto_qPochhammer hq2 (z ^ 2 / q)).mul_const (F z)
    have hR := ((TauCeti.tendsto_qPochhammer hq (z * xi)).mul
      (TauCeti.tendsto_qPochhammer hq (z / xi))).mul hFtend
    simpa using tendsto_nhds_unique hL (hR.congr (fun N => (hiter N).symm))
  have hden_ne : qPochhammerInf (z ^ 2 / q) (q ^ 2) ≠ 0 := by
    apply qPochhammerInf_ne_zero_of_norm_lt_one hq2
    rw [norm_div, norm_pow, div_lt_one hqpos]
    have h1 : ‖z‖ ^ 2 < (Real.sqrt ‖q‖) ^ 2 := pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hqpos.le] at h1
  rw [show (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * (z ^ n / qPochhammer q q n) *
      polyP q n xi) = F z from tsum_congr fun n => by dsimp only [a6Coeff]; ring,
    eq_div_iff hden_ne, mul_comm]
  exact heq

private noncomputable def a7Coeff (q u v : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n * (n - 1)) / qPochhammer (q ^ 2) (q ^ 2) n *
    polyP q n u * polyP q n v

private lemma a7Coeff_bound {q u v : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖a7Coeff q u v n‖ ≤ C * ‖q‖⁻¹ ^ n := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_le_norm_qPochhammer (norm_sq_lt_one hq)
  obtain ⟨Cu, hCupos, hCu⟩ := exists_polyP_bound hq hq0 hu
  obtain ⟨Cv, hCvpos, hCv⟩ := exists_polyP_bound hq hq0 hv
  set r : ℝ := Real.sqrt ‖q‖
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hrpos : 0 < r := Real.sqrt_pos.mpr hqpos
  have hrsq : r ^ 2 = ‖q‖ := Real.sq_sqrt hqpos.le
  refine ⟨Cu * Cv / δ, by positivity, fun n => ?_⟩
  dsimp only [a7Coeff]
  rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow]
  have hqpow : ‖q‖ ^ (n * (n - 1)) * r ^ (-(n ^ 2 : ℤ)) * r ^ (-(n ^ 2 : ℤ)) = ‖q‖⁻¹ ^ n := by
    rw [← hrsq, ← pow_mul, ← zpow_natCast, ← zpow_add₀ hrpos.ne', ← zpow_add₀ hrpos.ne',
      inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    congr 1
    cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
  calc ‖q‖ ^ (n * (n - 1)) / ‖qPochhammer (q ^ 2) (q ^ 2) n‖ * ‖polyP q n u‖ * ‖polyP q n v‖
      ≤ ‖q‖ ^ (n * (n - 1)) / δ * (Cu * r ^ (-(n ^ 2 : ℤ))) * (Cv * r ^ (-(n ^ 2 : ℤ))) :=
        mul_le_mul (mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
          hδpos (hδ n)) (hCu n) (norm_nonneg _) (div_nonneg (pow_nonneg (norm_nonneg _) _)
            hδpos.le)) (hCv n) (norm_nonneg _) (by positivity)
    _ = Cu * Cv / δ * (‖q‖ ^ (n * (n - 1)) * r ^ (-(n ^ 2 : ℤ)) * r ^ (-(n ^ 2 : ℤ))) := by ring
    _ = Cu * Cv / δ * ‖q‖⁻¹ ^ n := by rw [hqpow]

private lemma a7Coeff_rec {q u v : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (n : ℕ) :
    a7Coeff q u v (n + 2) - q⁻¹ ^ 2 * a7Coeff q u v n =
      q ^ (n + 2) * a7Coeff q (q * u) v (n + 2) -
        u * (v + v⁻¹) * q ^ (n + 1) * a7Coeff q (q * u) v (n + 1) +
        u ^ 2 * q ^ n * a7Coeff q (q * u) v n := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hqp : ∀ m : ℕ, qPochhammer (q ^ 2) (q ^ 2) m ≠ 0 := qPochhammer_self_ne_zero hq2
  have hne1 : 1 - (q ^ 2) ^ (n + 1) ≠ 0 := fun h =>
    hqp (n + 1) (by rw [qPochhammer_succ, ← pow_succ' (q ^ 2), h, mul_zero])
  have hne2 : 1 - (q ^ 2) ^ (n + 2) ≠ 0 := fun h =>
    hqp (n + 2) (by rw [qPochhammer_succ, ← pow_succ' (q ^ 2), h, mul_zero])
  have hp1 : qPochhammer (q ^ 2) (q ^ 2) (n + 1) =
      qPochhammer (q ^ 2) (q ^ 2) n * (1 - (q ^ 2) ^ (n + 1)) := by
    rw [qPochhammer_succ, ← pow_succ' (q ^ 2)]
  have hp2 : qPochhammer (q ^ 2) (q ^ 2) (n + 2) =
      qPochhammer (q ^ 2) (q ^ 2) (n + 1) * (1 - (q ^ 2) ^ (n + 2)) := by
    rw [qPochhammer_succ, ← pow_succ' (q ^ 2)]
  have hup := polyP_shift_up_rel hq0 hu (n + 1)
  have hpl := polyP_shift_plus hq0 hu (n + 1)
  have hmi := polyP_shift_minus hq0 (mul_ne_zero hq0 hu) n
  rw [mul_div_cancel_left₀ u hq0] at hmi
  have hu_step : polyP q (n + 2) u - q ^ (n + 2) * polyP q (n + 2) (q * u) =
      (1 - (q ^ 2) ^ (n + 2)) * (q ^ (-(n + 1 : ℤ)) * u * polyP q (n + 1) (q * u)) := by
    have hqA : q ^ (2 * (n + 2)) * q ^ (-((n + 2 : ℕ) : ℤ)) = q ^ (n + 2) := by
      rw [← zpow_natCast, ← zpow_add₀ hq0, ← zpow_natCast]; congr 1; push_cast; ring
    have hqB : q ^ (2 * (n + 2)) * q ^ (-(2 * ((n + 1 : ℕ) + 1) : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hq0]
      rw [show ((2 * (n + 2) : ℕ) : ℤ) + -(2 * ((n + 1 : ℕ) + 1) : ℤ) = 0 by push_cast; ring,
        zpow_zero]
    rw [(pow_mul q 2 (n + 2)).symm]
    have hpl' : polyP q (n + 2) u - u⁻¹ * polyP q (n + 1) u =
        q ^ (-(n + 1 : ℤ)) * u * polyP q (n + 1) (q * u) := by simpa using hpl
    linear_combination -q ^ (2 * (n + 2)) * hup + (1 - q ^ (2 * (n + 2))) * hpl' +
      polyP q (n + 2) (q * u) * hqA - u⁻¹ * polyP q (n + 1) u * hqB
  have hu_low : q ^ (n + 1) * u * polyP q (n + 1) (q * u) =
      q ^ (n + 2) * u ^ 2 * polyP q n (q * u) + polyP q n u := by
    have hq1 : q ^ (n + 1) * u * (q ^ (-(n : ℤ)) * (q * u)⁻¹) = 1 := by
      rw [mul_inv, ← zpow_natCast]
      have hqq : q ^ ((n + 1 : ℕ) : ℤ) * q ^ (-(n : ℤ)) * q⁻¹ = 1 := by
        rw [← zpow_neg_one, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
        rw [show ((n + 1 : ℕ) : ℤ) + -(n : ℤ) + -1 = 0 by push_cast; ring, zpow_zero]
      calc q ^ ((n + 1 : ℕ) : ℤ) * u * (q ^ (-(n : ℤ)) * (q⁻¹ * u⁻¹))
          = (q ^ ((n + 1 : ℕ) : ℤ) * q ^ (-(n : ℤ)) * q⁻¹) * (u * u⁻¹) := by ring
        _ = 1 := by rw [hqq, mul_inv_cancel₀ hu, one_mul]
    linear_combination q ^ (n + 1) * u * hmi + polyP q n u * hq1
  dsimp only [a7Coeff]
  rw [hp2, hp1]
  have h1 : q ^ ((n + 2) * (n + 2 - 1)) = q ^ ((n + 1) * (n + 1 - 1)) * q ^ (2 * (n + 1)) := by
    rw [← pow_add]; congr 1
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub, Nat.add_sub_cancel]; ring
  have h2 : q ^ ((n + 1) * (n + 1 - 1)) = q ^ (n * (n - 1)) * q ^ (2 * n) := by
    rw [← pow_add]; congr 1
    cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
  have hpow_neg : q ^ (2 * (n + 1)) * q ^ (-(n + 1 : ℤ)) = q ^ (n + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hq0, ← zpow_natCast]; congr 1; push_cast; ring
  have hneg2 : (-1 : ℂ) ^ (n + 2) = (-1 : ℂ) ^ n := by rw [pow_add]; ring
  have hneg1 : (-1 : ℂ) ^ (n + 1) = -(-1 : ℂ) ^ n := by rw [pow_succ]; ring
  have hqpn : qPochhammer (q ^ 2) (q ^ 2) n ≠ 0 := hqp n
  have hsub_LHS :
      (-1 : ℂ) ^ (n + 2) * q ^ ((n + 2) * (n + 2 - 1)) /
          (qPochhammer (q ^ 2) (q ^ 2) n * (1 - (q ^ 2) ^ (n + 1)) * (1 - (q ^ 2) ^ (n + 2))) *
          polyP q (n + 2) u * polyP q (n + 2) v -
      q ^ (n + 2) * ((-1 : ℂ) ^ (n + 2) * q ^ ((n + 2) * (n + 2 - 1)) /
          (qPochhammer (q ^ 2) (q ^ 2) n * (1 - (q ^ 2) ^ (n + 1)) * (1 - (q ^ 2) ^ (n + 2))) *
          polyP q (n + 2) (q * u) * polyP q (n + 2) v) =
      (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 1 - 1)) * q ^ (n + 1) /
          (qPochhammer (q ^ 2) (q ^ 2) n * (1 - (q ^ 2) ^ (n + 1))) *
          (u * polyP q (n + 1) (q * u)) * polyP q (n + 2) v := by
    have hfac :
        (-1 : ℂ) ^ (n + 2) * q ^ ((n + 2) * (n + 2 - 1)) /
            (qPochhammer (q ^ 2) (q ^ 2) n * (1 - (q ^ 2) ^ (n + 1)) * (1 - (q ^ 2) ^ (n + 2))) *
            polyP q (n + 2) u * polyP q (n + 2) v -
        q ^ (n + 2) * ((-1 : ℂ) ^ (n + 2) * q ^ ((n + 2) * (n + 2 - 1)) /
            (qPochhammer (q ^ 2) (q ^ 2) n * (1 - (q ^ 2) ^ (n + 1)) * (1 - (q ^ 2) ^ (n + 2))) *
            polyP q (n + 2) (q * u) * polyP q (n + 2) v) =
        (-1 : ℂ) ^ (n + 2) * q ^ ((n + 2) * (n + 2 - 1)) *
            (polyP q (n + 2) u - q ^ (n + 2) * polyP q (n + 2) (q * u)) * polyP q (n + 2) v /
            (qPochhammer (q ^ 2) (q ^ 2) n * (1 - (q ^ 2) ^ (n + 1)) * (1 - (q ^ 2) ^ (n + 2))) :=
      by ring
    rw [hfac, hu_step, h1, hneg2]
    have hnum : (-1 : ℂ) ^ n * (q ^ ((n + 1) * (n + 1 - 1)) * q ^ (2 * (n + 1))) *
        ((1 - (q ^ 2) ^ (n + 2)) * (q ^ (-(n + 1 : ℤ)) * u * polyP q (n + 1) (q * u))) *
        polyP q (n + 2) v =
        (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 1 - 1)) * q ^ (n + 1) * (1 - (q ^ 2) ^ (n + 2)) *
        (u * polyP q (n + 1) (q * u)) * polyP q (n + 2) v := by
      linear_combination (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 1 - 1)) * (1 - (q ^ 2) ^ (n + 2)) *
        u * polyP q (n + 1) (q * u) * polyP q (n + 2) v * hpow_neg
    rw [hnum]
    field_simp [hq0, hqpn, hne1, hne2]
  have hgoal :
      (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 1 - 1)) * q ^ (n + 1) /
          (qPochhammer (q ^ 2) (q ^ 2) n * (1 - (q ^ 2) ^ (n + 1))) *
          (u * polyP q (n + 1) (q * u)) * polyP q (n + 2) v -
      q⁻¹ ^ 2 * ((-1 : ℂ) ^ n * q ^ (n * (n - 1)) / qPochhammer (q ^ 2) (q ^ 2) n *
          polyP q n u * polyP q n v) =
      -(u * (v + v⁻¹) * q ^ (n + 1) *
          ((-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 1 - 1)) /
            (qPochhammer (q ^ 2) (q ^ 2) n * (1 - (q ^ 2) ^ (n + 1))) *
            polyP q (n + 1) (q * u) * polyP q (n + 1) v)) +
      u ^ 2 * q ^ n *
          ((-1 : ℂ) ^ n * q ^ (n * (n - 1)) / qPochhammer (q ^ 2) (q ^ 2) n *
            polyP q n (q * u) * polyP q n v) := by
    rw [polyP_rec_second hq0 hv n, hneg1]
    have hqnegV : 1 - q ^ (-(2 * ((n : ℤ) + 1))) =
        -((q ^ 2) ^ (n + 1))⁻¹ * (1 - (q ^ 2) ^ (n + 1)) := by
      have hqv : q ^ (-(2 * ((n : ℤ) + 1))) = ((q ^ 2) ^ (n + 1))⁻¹ := by
        rw [← pow_mul, ← zpow_natCast, ← zpow_neg]; congr 1
      rw [hqv]
      have hq2n_ne : (q ^ 2) ^ (n + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hq0)
      field_simp [hq2n_ne]; ring
    rw [hqnegV]
    have hcancel :
        (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 1 - 1)) * q ^ (n + 1) /
            (qPochhammer (q ^ 2) (q ^ 2) n * (1 - (q ^ 2) ^ (n + 1))) *
            (u * polyP q (n + 1) (q * u)) *
            (-((q ^ 2) ^ (n + 1))⁻¹ * (1 - (q ^ 2) ^ (n + 1)) * polyP q n v) =
        -((-1 : ℂ) ^ n * q ^ (n * (n - 1)) * q⁻¹ ^ 2 / qPochhammer (q ^ 2) (q ^ 2) n *
            (q ^ (n + 1) * u * polyP q (n + 1) (q * u)) * polyP q n v) := by
      have hq2pow : (q ^ 2) ^ (n + 1) = q ^ (2 * n) * q ^ 2 := by
        rw [← pow_mul, ← pow_add]; congr 1
      have hne1' : 1 - q ^ (2 * n) * q ^ 2 ≠ 0 := by rwa [← hq2pow]
      rw [h2, hq2pow]
      field_simp [hq0, hqpn, hne1']
    have hlow2 : q⁻¹ ^ 2 * (q ^ (n + 2) * u ^ 2 * polyP q n (q * u)) =
        u ^ 2 * q ^ n * polyP q n (q * u) := by
      rw [pow_add q n 2]; field_simp [hq0]
    linear_combination -hcancel +
      (-1 : ℂ) ^ n * q ^ (n * (n - 1)) * q⁻¹ ^ 2 / qPochhammer (q ^ 2) (q ^ 2) n * polyP q n v *
        hu_low +
      (-1 : ℂ) ^ n * q ^ (n * (n - 1)) / qPochhammer (q ^ 2) (q ^ 2) n * polyP q n v * hlow2
  linear_combination hsub_LHS + hgoal

/-- Bilinear Mehler-type generating function for $\mathsf{P}_n$ (Appendix B, eq. `A7`). -/
theorem polyP_bilinear_gen_fun {q u v z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) (hz : ‖z‖ < ‖q‖) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n - 1)) * (z ^ n / qPochhammer (q ^ 2) (q ^ 2) n) *
      polyP q n u * polyP q n v) =
      qPochhammerInf (z * u * v) (q ^ 2) * qPochhammerInf (z / (u * v)) (q ^ 2) *
        qPochhammerInf (z * u / v) (q ^ 2) * qPochhammerInf (z * v / u) (q ^ 2) /
        qPochhammerInf (z ^ 2 / q ^ 2) (q ^ 2) := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  set G : ℂ → ℂ → ℂ → ℂ := fun w u' v' => ∑' n : ℕ, a7Coeff q u' v' n * w ^ n
  have hsumG : ∀ w u' v' : ℂ, u' ≠ 0 → v' ≠ 0 → ‖w‖ < ‖q‖ →
      Summable (fun n : ℕ => a7Coeff q u' v' n * w ^ n) := fun w u' v' hu' hv' hw => by
    obtain ⟨C, _, hC⟩ := a7Coeff_bound hq hq0 hu' hv'
    exact summable_pow_of_bound hqpos hC hw
  have hstep1 : ∀ w u' : ℂ, u' ≠ 0 → ‖w‖ < ‖q‖ →
      (1 - w ^ 2 / q ^ 2) * G w u' v =
        (1 - w * u' * v) * (1 - w * u' / v) * G (q * w) (q * u') v := by
    intro w u' hu' hw
    have hqw : ‖q * w‖ < ‖q‖ := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)) (by simpa using hw)
    have ha0 : a7Coeff q u' v 0 = a7Coeff q (q * u') v 0 := by simp [a7Coeff]
    have ha1 : a7Coeff q u' v 1 =
        q * a7Coeff q (q * u') v 1 - u' * (v + v⁻¹) * a7Coeff q (q * u') v 0 := by
      dsimp only [a7Coeff]
      simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, qPochhammer_zero, div_one, polyP_zero,
        pow_one, qPochhammer_one, polyP_one]
      have h1q2 : 1 - q ^ 2 ≠ 0 := fun h =>
        lt_irrefl (1 : ℝ) (by rwa [← sub_eq_zero.mp h, norm_one] at hq2)
      field_simp [hq0, hu', h1q2]; ring
    have hqfe := tsum_quad_functional_eq (a := a7Coeff q u' v) (b := a7Coeff q (q * u') v)
      (w := w) (c₀ := q⁻¹ ^ 2) (c₁ := u' * (v + v⁻¹)) (c₂ := u' ^ 2) (q := q)
      (hsumG w u' v hu' hv hw) (hsumG (q * w) (q * u') v (mul_ne_zero hq0 hu') hv hqw)
      ha0 ha1 (a7Coeff_rec hq hq0 hu' hv)
    have hL : 1 - q⁻¹ ^ 2 * w ^ 2 = 1 - w ^ 2 / q ^ 2 := by rw [div_eq_mul_inv, inv_pow]; ring
    have hR : 1 - u' * (v + v⁻¹) * w + u' ^ 2 * w ^ 2 = (1 - w * u' * v) * (1 - w * u' / v) := by
      field_simp [hv]; ring
    rwa [hL, hR] at hqfe
  have hG_inv : ∀ w u' : ℂ, G w u'⁻¹ v = G w u' v := fun w u' =>
    tsum_congr fun n => by dsimp only [a7Coeff]; rw [polyP_inv]
  have hfe : ∀ w : ℂ, ‖w‖ < ‖q‖ →
      (1 - w ^ 2 / q ^ 2) * (1 - w ^ 2) * G w u v =
        (1 - w * u * v) * (1 - w / (u * v)) * (1 - w * u / v) * (1 - w * v / u) *
          G (q ^ 2 * w) u v := by
    intro w hw
    have hqw : ‖q * w‖ < ‖q‖ := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)) (by simpa using hw)
    have h1 := hstep1 w u hu hw
    have h2 := hstep1 (q * w) (q * u)⁻¹ (inv_ne_zero (mul_ne_zero hq0 hu)) hqw
    rw [hG_inv, show q * (q * u)⁻¹ = u⁻¹ by field_simp [hq0, hu], hG_inv,
      show (q * w) ^ 2 / q ^ 2 = w ^ 2 by field_simp [hq0],
      show q * w * (q * u)⁻¹ * v = w * v / u by field_simp [hq0, hu],
      show q * w * (q * u)⁻¹ / v = w / (u * v) by field_simp [hq0, hu, hv],
      show q * (q * w) = q ^ 2 * w by ring] at h2
    linear_combination (1 - w ^ 2) * h1 + (1 - w * u * v) * (1 - w * u / v) * h2
  have hiter : ∀ N : ℕ,
      qPochhammer (z ^ 2 / q ^ 2) (q ^ 2) (2 * N) * G z u v =
        qPochhammer (z * u * v) (q ^ 2) N * qPochhammer (z / (u * v)) (q ^ 2) N *
          qPochhammer (z * u / v) (q ^ 2) N * qPochhammer (z * v / u) (q ^ 2) N *
          G ((q ^ 2) ^ N * z) u v := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, qPochhammer_succ, qPochhammer_succ,
        qPochhammer_succ, qPochhammer_succ, qPochhammer_succ, qPochhammer_succ]
      have hqz : ‖(q ^ 2) ^ N * z‖ < ‖q‖ := by
        rw [norm_mul, norm_pow]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq2.le)
          (norm_nonneg _)) (by simpa using hz)
      have hstep := hfe ((q ^ 2) ^ N * z) hqz
      rw [show ((q ^ 2) ^ N * z) ^ 2 / q ^ 2 = z ^ 2 / q ^ 2 * (q ^ 2) ^ (2 * N) by
            rw [mul_pow, ← pow_mul, mul_comm N 2]; ring,
          show ((q ^ 2) ^ N * z) ^ 2 = z ^ 2 / q ^ 2 * (q ^ 2) ^ (2 * N + 1) by
            rw [mul_pow, ← pow_mul, mul_comm N 2, pow_succ (q ^ 2) (2 * N)]; field_simp [hq0],
          show (q ^ 2) ^ N * z * u * v = z * u * v * (q ^ 2) ^ N by ring,
          show (q ^ 2) ^ N * z / (u * v) = z / (u * v) * (q ^ 2) ^ N by ring,
          show (q ^ 2) ^ N * z * u / v = z * u / v * (q ^ 2) ^ N by ring,
          show (q ^ 2) ^ N * z * v / u = z * v / u * (q ^ 2) ^ N by ring,
          show q ^ 2 * ((q ^ 2) ^ N * z) = (q ^ 2) ^ (N + 1) * z by rw [pow_succ']; ring] at hstep
      linear_combination (1 - z ^ 2 / q ^ 2 * (q ^ 2) ^ (2 * N)) *
        (1 - z ^ 2 / q ^ 2 * (q ^ 2) ^ (2 * N + 1)) * ih +
        qPochhammer (z * u * v) (q ^ 2) N * qPochhammer (z / (u * v)) (q ^ 2) N *
          qPochhammer (z * u / v) (q ^ 2) N * qPochhammer (z * v / u) (q ^ 2) N * hstep
  obtain ⟨C, hCpos, hC⟩ := a7Coeff_bound hq hq0 hu hv
  have h2N_atTop : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hGtend : Filter.Tendsto (fun N => G ((q ^ 2) ^ N * z) u v) Filter.atTop (nhds 1) := by
    rw [← (by simp [a7Coeff] : a7Coeff q u v 0 = 1)]
    exact tendsto_tsum_pow_zero hqpos hCpos.le hC
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2).mul_const z)
  have heq : qPochhammerInf (z ^ 2 / q ^ 2) (q ^ 2) * G z u v =
      qPochhammerInf (z * u * v) (q ^ 2) * qPochhammerInf (z / (u * v)) (q ^ 2) *
        qPochhammerInf (z * u / v) (q ^ 2) * qPochhammerInf (z * v / u) (q ^ 2) := by
    have hL :=
      ((TauCeti.tendsto_qPochhammer hq2 (z ^ 2 / q ^ 2)).comp h2N_atTop).mul_const (G z u v)
    have hR := ((((TauCeti.tendsto_qPochhammer hq2 (z * u * v)).mul
      (TauCeti.tendsto_qPochhammer hq2 (z / (u * v)))).mul
      (TauCeti.tendsto_qPochhammer hq2 (z * u / v))).mul
      (TauCeti.tendsto_qPochhammer hq2 (z * v / u))).mul hGtend
    simpa using tendsto_nhds_unique hL (hR.congr (fun N => (hiter N).symm))
  have hden_ne : qPochhammerInf (z ^ 2 / q ^ 2) (q ^ 2) ≠ 0 := by
    apply qPochhammerInf_ne_zero_of_norm_lt_one hq2
    rw [norm_div, norm_pow, norm_pow, div_lt_one (pow_pos hqpos 2)]
    exact pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero
  rw [show (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n - 1)) * (z ^ n / qPochhammer (q ^ 2) (q ^ 2) n) *
      polyP q n u * polyP q n v) = G z u v from tsum_congr fun n => by dsimp only [a7Coeff]; ring,
    eq_div_iff hden_ne, mul_comm]
  exact heq

private lemma qPochhammerInf_inv_pow_eq_zero {Q : ℂ} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (k : ℕ) :
    qPochhammerInf ((Q ^ k)⁻¹) Q = 0 := by
  rw [qPochhammerInf_eq_qPochhammer_mul hQ _ k, inv_mul_cancel₀ (pow_ne_zero k hQ0),
    qPochhammerInf_one_left, mul_zero]

private lemma qPochhammer_odd_neg_pow {q : ℂ} (hq0 : q ≠ 0) (m : ℕ) :
    qPochhammer (q ^ (1 - 2 * (m : ℤ))) (q ^ 2) m =
      (-1 : ℂ) ^ m * q ^ (-(m ^ 2 : ℤ)) * qPochhammer q (q ^ 2) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qPochhammer_succ_left, qPochhammer_succ]
    rw [show q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * q ^ 2 = q ^ (1 - 2 * (m : ℤ)) by
      rw [← zpow_natCast q 2, ← zpow_add₀ hq0]; congr 1; push_cast; ring, ih]
    have hfac : 1 - q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) =
        -q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * (1 - q * (q ^ 2) ^ m) := by
      rw [mul_sub, mul_one, neg_mul, ← pow_mul, ← pow_succ', ← zpow_natCast, ← zpow_add₀ hq0]
      rw [show (1 - 2 * ((m + 1 : ℕ) : ℤ)) + ((2 * m + 1 : ℕ) : ℤ) = 0 by push_cast; ring,
        zpow_zero]; ring
    have hqpow : q ^ (1 - 2 * ((m + 1 : ℕ) : ℤ)) * q ^ (-(m ^ 2 : ℤ)) =
        q ^ (-(((m + 1 : ℕ) : ℤ) ^ 2)) := by
      rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
    rw [hfac, pow_succ (-1 : ℂ) m]
    linear_combination -((-1 : ℂ) ^ m * (qPochhammer q (q ^ 2) m * (1 - q * (q ^ 2) ^ m))) * hqpow

/-- Orthogonality relation for $\mathsf{P}_n(q^{m+1/2})$ (Appendix B, eq. `A8`). -/
theorem polyP_orthogonality {qh : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0) (m m' : ℕ) :
    let q := qh ^ 2
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1)) *
      (polyP q n (qh ^ (2 * m + 1)) * polyP q n (qh ^ (2 * m' + 1)) /
        qPochhammer (q ^ 2) (q ^ 2) n)) =
      if m = m' then
        (-1 : ℂ) ^ m * (q ^ (-(m ^ 2 : ℤ)) / (1 - q ^ (2 * m + 1))) * bigTheta4Const q
      else 0 := by
  intro q
  have hq : ‖q‖ < 1 := norm_sq_lt_one hqh
  have hq0 : q ≠ 0 := pow_ne_zero 2 hqh0
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hu0 : qh ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hqh0
  have hv0 : qh ^ (2 * m' + 1) ≠ 0 := pow_ne_zero _ hqh0
  have hz : ‖q ^ 2‖ < ‖q‖ := by
    rw [norm_pow]; have hqp : 0 < ‖q‖ := norm_pos_iff.mpr hq0; nlinarith
  have hA7 := polyP_bilinear_gen_fun (q := q) (u := qh ^ (2 * m + 1)) (v := qh ^ (2 * m' + 1))
    (z := q ^ 2) hq hq0 hu0 hv0 hz
  have hsum_eq :
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1)) *
        (polyP q n (qh ^ (2 * m + 1)) * polyP q n (qh ^ (2 * m' + 1)) /
          qPochhammer (q ^ 2) (q ^ 2) n)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n - 1)) *
        ((q ^ 2) ^ n / qPochhammer (q ^ 2) (q ^ 2) n) *
        polyP q n (qh ^ (2 * m + 1)) * polyP q n (qh ^ (2 * m' + 1)) := by
    refine tsum_congr fun n => ?_
    have hqp : q ^ (n * (n - 1)) * (q ^ 2) ^ n = q ^ (n * (n + 1)) := by
      rw [← pow_mul q 2 n, ← pow_add]; congr 1
      cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
    linear_combination (polyP q n (qh ^ (2 * m + 1)) * polyP q n (qh ^ (2 * m' + 1)) /
      qPochhammer (q ^ 2) (q ^ 2) n) * (-1 : ℂ) ^ n * hqp.symm
  rw [hsum_eq, hA7, show (q ^ 2) ^ 2 / q ^ 2 = q ^ 2 by field_simp [hq0]]
  split_ifs with hmm
  · subst hmm
    have ha1 : q ^ 2 * qh ^ (2 * m + 1) * qh ^ (2 * m + 1) = q * (q ^ 2) ^ (m + 1) := by
      dsimp only [q]
      rw [← pow_mul qh 2 2, ← pow_add, ← pow_add, ← pow_mul qh (2 * 2) (m + 1), ← pow_add]
      congr 1; ring
    have ha2 : q ^ 2 / (qh ^ (2 * m + 1) * qh ^ (2 * m + 1)) = q ^ (1 - 2 * (m : ℤ)) := by
      dsimp only [q]
      rw [← pow_add, ← pow_mul qh 2 2, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hqh0,
        ← zpow_natCast qh 2, ← zpow_mul]
      congr 1; push_cast; ring
    rw [ha1, ha2, mul_div_cancel_right₀ _ hu0]
    have hq2inf_ne : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hsplit1 := qPochhammerInf_eq_qPochhammer_mul hq2 q (m + 1)
    have hsplit2 := qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ (1 - 2 * (m : ℤ))) m
    rw [show q ^ (1 - 2 * (m : ℤ)) * (q ^ 2) ^ m = q by
          rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hq0]
          rw [show (1 - 2 * (m : ℤ)) + ((2 * m : ℕ) : ℤ) = 1 by push_cast; ring, zpow_one],
      qPochhammer_odd_neg_pow hq0 m] at hsplit2
    rw [qPochhammer_succ, show q * (q ^ 2) ^ m = q ^ (2 * m + 1) by rw [← pow_mul, ← pow_succ']]
      at hsplit1
    have hqm_ne : qPochhammer q (q ^ 2) m ≠ 0 := by
      rw [qPochhammer_ne_zero_iff]
      intro k _ h
      have hn : ‖q * (q ^ 2) ^ k‖ < 1 := by
        rw [norm_mul, norm_pow (q ^ 2) k]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq2.le)
          (norm_nonneg q)) (by simpa using hq)
      rw [h, norm_one] at hn; exact lt_irrefl 1 hn
    have h1m_ne : 1 - q ^ (2 * m + 1) ≠ 0 := fun h => by
      have h1 : ‖q ^ (2 * m + 1)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
      have h2 : ‖q ^ (2 * m + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero _)
      linarith
    rw [bigTheta4Const_def, bigTheta4_def, mul_one, inv_one, mul_one, hsplit2,
      show qPochhammerInf (q * (q ^ 2) ^ (m + 1)) (q ^ 2) =
        qPochhammerInf q (q ^ 2) / (qPochhammer q (q ^ 2) m * (1 - q ^ (2 * m + 1))) by
          rw [eq_div_iff (mul_ne_zero hqm_ne h1m_ne), mul_comm]; exact hsplit1.symm]
    field_simp [hq2inf_ne, hqm_ne, h1m_ne]
  · rcases Nat.even_or_odd (m + m') with ⟨j, hj⟩ | ⟨j, hj⟩
    · rcases lt_or_gt_of_ne hmm with hlt | hgt
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, m' - m = 2 * k + 2 := ⟨(m' - m - 2) / 2, by omega⟩
        have harg : q ^ 2 * qh ^ (2 * m + 1) / qh ^ (2 * m' + 1) = ((q ^ 2) ^ k)⁻¹ := by
          dsimp only [q]
          rw [← pow_mul qh 2 2, ← pow_add, ← pow_mul, ← zpow_natCast, ← zpow_natCast,
            ← zpow_sub₀ hqh0, ← zpow_natCast, ← zpow_neg]
          congr 1; omega
        rw [harg, qPochhammerInf_inv_pow_eq_zero hq2 hq20 k]; simp
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, m - m' = 2 * k + 2 := ⟨(m - m' - 2) / 2, by omega⟩
        have harg : q ^ 2 * qh ^ (2 * m' + 1) / qh ^ (2 * m + 1) = ((q ^ 2) ^ k)⁻¹ := by
          dsimp only [q]
          rw [← pow_mul qh 2 2, ← pow_add, ← pow_mul, ← zpow_natCast, ← zpow_natCast,
            ← zpow_sub₀ hqh0, ← zpow_natCast, ← zpow_neg]
          congr 1; omega
        rw [harg, qPochhammerInf_inv_pow_eq_zero hq2 hq20 k]; simp
    · have harg : q ^ 2 / (qh ^ (2 * m + 1) * qh ^ (2 * m' + 1)) = ((q ^ 2) ^ j)⁻¹ := by
        dsimp only [q]
        rw [← pow_add, ← pow_mul qh 2 2, ← pow_mul, ← zpow_natCast, ← zpow_natCast,
          ← zpow_sub₀ hqh0, ← zpow_natCast, ← zpow_neg]
        congr 1; omega
      rw [harg, qPochhammerInf_inv_pow_eq_zero hq2 hq20 j]; simp

end Papers.arxiv_2508_12537
