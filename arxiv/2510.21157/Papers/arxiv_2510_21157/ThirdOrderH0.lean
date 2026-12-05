module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21157.CompletedMuModular
public import Papers.arxiv_2510_21157.NewOmegaIdentity
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.Sqrt

/-!
# Section 4.1: Appell–Lerch Form of $h_0$, Second New $\omega$ Identity, and $h_0$ $S$-Transform

Formalization of Section 4.1 (`subsec:anotherid`) and the first $S$-transformation (`eq:Stransh0`)
of Frank Garvan and Avi Mukhopadhyay, *Transformation of third order mock theta functions and new
$q$-series identities* (`arXiv:2510.21157`):

- Appell–Lerch and completed-$\widetilde{\mu}$ representations of $f_0(\tau)$ and $h_0(\tau)$.
- The second new identity for $\omega(q^3)$ in Appell–Lerch $\mu$ and Dedekind $\eta$-quotient
  forms, proved by substituting $\tau \mapsto \tau + 1/2$ into `new_omega_identity_mu` and
  applying `appellQSum_shift_identity`, together with a counterexample at $\tau = i$ disproving
  the printed $+4/3$ sign in the introduction.
- Modular $S$-transformation $(1 / \sqrt{-i\tau})\, h_0(-1/\tau) = h_1(\tau)$.

## Main declarations

* `Papers.arxiv_2510_21157.F0_eq_eta_add_mu`,
  `Papers.arxiv_2510_21157.h0_eq_eta_add_completedMu`: Appell–Lerch and
  completed-$\widetilde{\mu}$ representations of $f_0$ and $h_0$.
* `Papers.arxiv_2510_21157.new_omega_identity_two_mu`,
  `Papers.arxiv_2510_21157.new_omega_identity_two_eta`,
  `Papers.arxiv_2510_21157.new_omega_identity_two_unrepaired_false`: second new $\omega$ identity
  and counterexample to its printed sign in the introduction.
* `Papers.arxiv_2510_21157.h0_neg_one_div`: modular $S$-transformation of $h_0$.

## Source correspondence

Corresponds to Section 1 (`eq:NEWOMEGA2`), Section 4 (`eq:Stransh0`), and Section 4.1
(`subsec:anotherid`, `eq:newomid`) of `MockThetaWWatson.tex`
(`arXiv:2510.21157`).

## Formalization Notes

- The introduction's $\eta$-quotient form of the second $\omega$ identity prints $+4/3$ instead of
  $-4/3$; disproved at $\tau = i$ in `new_omega_identity_two_unrepaired_false` and proved with
  $-4/3$ in `new_omega_identity_two_eta`.
-/

public section

open Complex Filter Topology
open scoped Real ModularForm

namespace Papers.arxiv_2510_21157

/-! ### 1. Algebraic, Square-Root, Theta, and Summability Helpers -/

private lemma norm_pow_lt_one_of_pos {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma exp_pi_I_div_two : Complex.exp (π * I / 2) = I := by
  rw [show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]; simp

private lemma sqrt_three_ne_zero : (Real.sqrt 3 : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma sqrt_three_sq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma neg_one_zpow_neg' (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma two_mul_tri_div (n : ℤ) : 2 * (n * (n + 1) / 2) = n ^ 2 + n := by
  obtain ⟨k, hk⟩ := (Int.even_mul_succ_self n).two_dvd
  have hdiv : n * (n + 1) / 2 = k := by omega
  rw [hdiv]; linarith [show n * (n + 1) = n ^ 2 + n by ring]

private lemma two_mul_three_tri_div (n : ℤ) : 2 * (n * (3 * n + 1) / 2) = 3 * n ^ 2 + n := by
  have hev : Even (n * (3 * n + 1)) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  obtain ⟨k, hk⟩ := hev.two_dvd
  have hdiv : n * (3 * n + 1) / 2 = k := by omega
  rw [hdiv]; linarith [show n * (3 * n + 1) = 3 * n ^ 2 + n by ring]

private lemma zpow_ne_neg_one_of_norm_lt_one {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℤ) :
    q ^ n ≠ -1 := by
  intro heq
  rcases lt_trichotomy n 0 with hlt | rfl | hgt
  · have hn := congrArg norm heq; rw [norm_zpow, norm_neg, norm_one] at hn
    have := (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr hlt
    rw [zpow_zero] at this; linarith
  · norm_num at heq
  · have hn := congrArg norm heq; rw [norm_zpow, norm_neg, norm_one] at hn
    have := (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr hgt
    rw [zpow_zero] at this; linarith

private lemma ne_zpow_of_norm_zpow {q w : ℂ} {k : ℕ} {r : ℤ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hw : ‖w‖ = ‖q‖ ^ r) (hndvd : ∀ m : ℤ, (k : ℤ) * m ≠ r) (m : ℤ) :
    w ≠ (q ^ k) ^ m := by
  intro hm
  have hn := congrArg norm hm
  rw [hw, norm_zpow, norm_pow, ← zpow_natCast ‖q‖ k, ← zpow_mul] at hn
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  rcases lt_trichotomy ((k : ℤ) * m) r with hlt | heq | hgt
  · have := (zpow_lt_zpow_iff_right_of_lt_one₀ hq_pos hq).mpr hlt; linarith
  · exact hndvd m heq
  · have := (zpow_lt_zpow_iff_right_of_lt_one₀ hq_pos hq).mpr hgt; linarith

/-- Real part positivity of $\sqrt{-i\tau}$ on the upper half-plane. -/
lemma csqrt_neg_I_mul_re_pos {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (Complex.sqrt (-I * τ)).re :=
  (Complex.sqrt_re_pos_iff (-I * τ)).mpr
    (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa [mul_comm] using hτ)))

/-- Nonvanishing of $\sqrt{-i\tau}$ on the upper half-plane. -/
lemma csqrt_neg_I_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    Complex.sqrt (-I * τ) ≠ 0 := fun hzero ↦ by
  have hre := csqrt_neg_I_mul_re_pos hτ; rw [hzero, zero_re] at hre; exact hre.false

/-- Positive real scaling of $\sqrt{-i\tau}$: $\sqrt{-i(c\tau)} = \sqrt{c}\,\sqrt{-i\tau}$. -/
lemma csqrt_neg_I_mul_ofReal_mul {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    Complex.sqrt (-I * ((c : ℂ) * τ)) = (Real.sqrt c : ℂ) * Complex.sqrt (-I * τ) := by
  set x := Complex.sqrt (-I * ((c : ℂ) * τ))
  set y := (Real.sqrt c : ℂ) * Complex.sqrt (-I * τ)
  have hsq : x ^ 2 = y ^ 2 := by
    simp only [x, y, mul_pow, Complex.sq_sqrt, ← ofReal_pow, Real.sq_sqrt hc.le]; ring
  rcases mul_eq_zero.mp (by linear_combination hsq : (x - y) * (x + y) = 0) with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hx : 0 < x.re := csqrt_neg_I_mul_re_pos (by simp [hc, hτ])
    have hy : 0 < y.re := by
      simp only [y, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact mul_pos (Real.sqrt_pos.mpr hc) (csqrt_neg_I_mul_re_pos hτ)
    have hsum : (x + y).re = 0 := by rw [hadd, zero_re]
    simp only [add_re] at hsum; linarith

/-- Positive real division scaling of $\sqrt{-i\tau}$:
$\sqrt{-i(\tau/c)} = \sqrt{-i\tau} / \sqrt{c}$. -/
lemma csqrt_neg_I_mul_div_ofReal {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    Complex.sqrt (-I * (τ / (c : ℂ))) = Complex.sqrt (-I * τ) / (Real.sqrt c : ℂ) := by
  have h1 := csqrt_neg_I_mul_ofReal_mul (inv_pos.mpr hc) hτ
  rw [ofReal_inv, Real.sqrt_inv, ofReal_inv] at h1
  rw [show τ / (c : ℂ) = (c : ℂ)⁻¹ * τ by ring, h1]; ring

/-- Reciprocal square-root identity $\sqrt{-i(-1/\tau)}\,\sqrt{-i\tau} = 1$ on $\mathbb{H}$. -/
lemma csqrt_neg_I_mul_neg_one_div_mul {τ : ℂ} (hτ : 0 < τ.im) :
    Complex.sqrt (-I * (-1 / τ)) * Complex.sqrt (-I * τ) = 1 := by
  have hτ0 : τ ≠ 0 := fun hzero ↦ by simp [hzero] at hτ
  set x := Complex.sqrt (-I * (-1 / τ))
  set y := Complex.sqrt (-I * τ)
  have hxy_sq : (x * y) ^ 2 = 1 := by
    rw [mul_pow, Complex.sq_sqrt, Complex.sq_sqrt]
    have hI2 : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, I_sq]
    calc (-I * (-1 / τ)) * (-I * τ) = -((-I) ^ 2) * (τ / τ) := by ring
      _ = 1 := by rw [hI2, div_self hτ0]; ring
  have hy_ne : y ≠ 0 := csqrt_neg_I_mul_ne_zero hτ
  have hsq : x ^ 2 = y⁻¹ ^ 2 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left (by rwa [← mul_pow])
  rcases mul_eq_zero.mp (by linear_combination hsq : (x - y⁻¹) * (x + y⁻¹) = 0) with hsub | hadd
  · rw [sub_eq_zero.mp hsub, inv_mul_cancel₀ hy_ne]
  · exfalso
    have hx : 0 < x.re := csqrt_neg_I_mul_re_pos (im_neg_one_div_pos hτ)
    have hyinv : 0 < y⁻¹.re := by
      rw [Complex.inv_re]
      exact div_pos (csqrt_neg_I_mul_re_pos hτ) (Complex.normSq_pos.mpr hy_ne)
    have hsum : (x + y⁻¹).re = 0 := by rw [hadd, zero_re]
    simp only [add_re] at hsum; linarith

/-- Scalar multiplication pulls out of the Eichler period integral. -/
lemma eichlerIntegral_const_mul (c : ℂ) (g : ℂ → ℂ) (τ : ℂ) :
    eichlerIntegral (fun z ↦ c * g z) τ = c * eichlerIntegral g τ := by
  rw [eichlerIntegral_def, eichlerIntegral_def]
  simp_rw [mul_div_assoc]
  rw [MeasureTheory.integral_const_mul]; ring

/-- Congruence of the Eichler period integral for functions agreeing on the upper half-plane. -/
lemma eichlerIntegral_congr_im_pos {f g : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hfg : ∀ z : ℂ, 0 < z.im → f z = g z) :
    eichlerIntegral f τ = eichlerIntegral g τ := by
  rw [eichlerIntegral_def, eichlerIntegral_def]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have him : 0 < (-τ + I * (v : ℂ)).im := by
    simp only [add_im, neg_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    simp only [Set.mem_Ioi] at hv; linarith
  rw [hfg _ him]

private lemma jacobiThetaProd_eq_eulerProd_mul_qTheta {z Q : ℂ} (hQ : ‖Q‖ < 1) :
    jacobiThetaProd z Q = eulerProd Q * TauCeti.qTheta Q z := by
  rw [jacobiThetaProd_def, eulerProd_def, TauCeti.qTheta_eq_qPochhammerInf_mul hQ z, mul_comm Q z⁻¹]
  ring

private lemma jacobiThetaProd_cube_self {q : ℂ} (hq : ‖q‖ < 1) :
    jacobiThetaProd q (q ^ 3) = eulerProd q := by
  have hsplit := QCalculus.qPochhammerInf_eq_mul_cube q hq
  rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring] at hsplit
  rw [jacobiThetaProd_def, eulerProd_def, eulerProd_def, hsplit]
  have hq3_div : q⁻¹ * q ^ 3 = q ^ 2 := by
    by_cases hq0 : q = 0
    · subst hq0; simp
    · field_simp [hq0]
  rw [hq3_div]

private lemma jacobiThetaProd_sq_self {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    jacobiThetaProd q (q ^ 2) = eulerProd q ^ 2 / eulerProd (q ^ 2) := by
  have hsplit := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [show q * q = q ^ 2 by ring] at hsplit
  have hq2 := norm_pow_lt_one_of_pos hq two_pos
  have hE2 : eulerProd (q ^ 2) ≠ 0 := eulerProd_ne_zero hq2
  rw [jacobiThetaProd_def, show q⁻¹ * q ^ 2 = q by field_simp [hq0], eulerProd_def, eulerProd_def,
    eq_div_iff (by rwa [← eulerProd_def]), hsplit]
  ring

private lemma jacobiThetaProd_inv {z Q : ℂ} (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    jacobiThetaProd z⁻¹ Q = -z⁻¹ * jacobiThetaProd z Q := by
  rw [jacobiThetaProd_def, jacobiThetaProd_def, inv_inv,
    TauCeti.qPochhammerInf_eq_mul_shift hQ z⁻¹,
    TauCeti.qPochhammerInf_eq_mul_shift hQ z,
    show 1 - z⁻¹ = -z⁻¹ * (1 - z) by field_simp [hz]; ring]
  ring

private lemma jacobiThetaProd_div_self {z Q : ℂ} (hQ0 : Q ≠ 0) (hz : z ≠ 0) :
    jacobiThetaProd (Q / z) Q = jacobiThetaProd z Q := by
  rw [jacobiThetaProd_def, jacobiThetaProd_def,
    show (Q / z)⁻¹ * Q = z by field_simp [hQ0, hz],
    show Q / z = z⁻¹ * Q by ring]
  ring

/-- Evaluation $\vartheta(\tau; 3\tau) = -i e^{-\pi i \tau / 4} E(e^{2\pi i \tau})$ on $\mathbb{H}$.
-/
lemma jacobiThetaZwegers_tau_three_mul {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiThetaZwegers τ (3 * τ) =
      -I * Complex.exp (-π * I * τ / 4) * eulerProd (Complex.exp (2 * π * I * τ)) := by
  have h3τ : 0 < (3 * τ).im := by simp [hτ]
  have hq : ‖Complex.exp (2 * π * I * τ)‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have hq3 : ‖Complex.exp (2 * π * I * τ) ^ 3‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  rw [jacobiThetaZwegers_eq_mul_qTheta τ h3τ]
  have hexp3 : Complex.exp (2 * π * I * (3 * τ)) = Complex.exp (2 * π * I * τ) ^ 3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp3, mul_assoc (-I * Complex.exp _), ← jacobiThetaProd_eq_eulerProd_mul_qTheta hq3,
    jacobiThetaProd_cube_self hq]
  congr 2; congr 1; ring

/-- Summability of exponential Appell–Lerch summands for $u \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
lemma summable_appell_exp_term {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u)) := by
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_one_sub_exp_lin hτ hu
  have hc : 0 < π * τ.im := mul_pos Real.pi_pos hτ
  set α : ℝ := 1 / 2 + v.im / τ.im
  have hquad := summable_exp_neg_mul_int_add_sq hc α
  have hbase : Summable fun n : ℤ ↦
      Real.exp (-(π * τ.im) * (n : ℝ) ^ 2 - (π * τ.im + 2 * π * v.im) * (n : ℝ)) := by
    refine (hquad.mul_left (Real.exp (π * τ.im * α ^ 2))).congr fun n ↦ ?_
    rw [← Real.exp_add]; congr 1; dsimp only [α]; field_simp [hτ.ne']; ring
  refine Summable.of_norm ((hbase.mul_left δ⁻¹).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  have hre : (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v).re =
      -(π * τ.im) * (n : ℝ) ^ 2 - (π * τ.im + 2 * π * v.im) * (n : ℝ) := by
    simp [sq]; ring
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp,
    hre, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hlow n)) (Real.exp_nonneg _)

/-- A non-integer real number does not lie in the lattice $\mathbb{Z}\tau + \mathbb{Z}$ for
$\tau \in \mathbb{H}$. -/
lemma not_int_lattice_of_real_not_int {r : ℝ} (hr : ∀ l : ℤ, r ≠ l)
    {τ : ℂ} (hτ : 0 < τ.im) :
    ∀ m l : ℤ, (r : ℂ) ≠ m * τ + l := by
  intro m l heq
  have him := congrArg Complex.im heq
  simp only [ofReal_im, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero] at him
  have hm0 : m = 0 := by
    have : (m : ℝ) = 0 := (mul_eq_zero.mp him.symm).resolve_right hτ.ne'
    exact_mod_cast this
  subst hm0
  have hre := congrArg Complex.re heq
  simp only [ofReal_re, Int.cast_zero, zero_mul, zero_add, intCast_re] at hre
  exact hr l hre

/-- Elementary bound $e^{-2\pi} < 1/10$. -/
lemma exp_neg_two_pi_lt_one_tenth : Real.exp (-2 * π) < 1 / 10 := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have h1 : Real.exp (-2 * π) < Real.exp (-6) := Real.exp_lt_exp.mpr (by linarith)
  have h2 : (10 : ℝ) < Real.exp 6 := by
    have h3 := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    have hsq : (3 : ℝ) ^ 3 < (Real.exp 2) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
  have h3 : Real.exp (-6) < 1 / 10 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 6) (by norm_num)]; norm_num; exact h2
  exact h1.trans h3

/-- Lower bound on the norm of a bilateral series dominated geometrically away from $n = 0$. -/
lemma tsum_ne_zero_le_two_mul_geom {f : ℤ → ℂ} {r C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (_hC : 0 ≤ C)
    (hbound : ∀ n : ℤ, n ≠ 0 → ‖f n‖ ≤ C * r ^ n.natAbs) :
    Summable f ∧ ‖∑' n : ℤ, f n‖ ≥ ‖f 0‖ - 2 * C * r / (1 - r) := by
  have hgeom : Summable fun m : ℕ ↦ r ^ (m + 1) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective 1)
  have hgeom_sum : (∑' m : ℕ, r ^ (m + 1)) = r / (1 - r) := by
    simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
  have hpos_le : ∀ m : ℕ, ‖f ((m + 1 : ℕ) : ℤ)‖ ≤ C * r ^ (m + 1) := fun m ↦ by
    have h := hbound ((m + 1 : ℕ) : ℤ) (by omega); rwa [Int.natAbs_natCast] at h
  have hneg_le : ∀ m : ℕ, ‖f (-((m + 1 : ℕ) : ℤ))‖ ≤ C * r ^ (m + 1) := fun m ↦ by
    have h := hbound (-((m + 1 : ℕ) : ℤ)) (by omega)
    rwa [Int.natAbs_neg, Int.natAbs_natCast] at h
  have hnorm_sum : Summable fun n : ℤ ↦ ‖f n‖ := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · rw [← summable_nat_add_iff 1]
      exact (hgeom.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
        simpa [Nat.cast_add] using hpos_le m
    · rw [← summable_nat_add_iff 1]
      exact (hgeom.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
        simpa [Nat.cast_add] using hneg_le m
  have hf_sum : Summable f := Summable.of_norm hnorm_sum
  refine ⟨hf_sum, ?_⟩
  let g : ℤ → ℂ := fun n ↦ if n = 0 then 0 else f n
  have hg_norm : Summable fun n : ℤ ↦ ‖g n‖ :=
    hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by dsimp only [g]; split_ifs <;> simp
  have hg_sum : Summable g := Summable.of_norm hg_norm
  have hsplit : (∑' n : ℤ, f n) = f 0 + ∑' n : ℤ, g n := by
    have hf0 : Summable fun n : ℤ ↦ if n = 0 then f 0 else 0 := (hasSum_ite_eq 0 (f 0)).summable
    have hpt : f = fun n ↦ (if n = 0 then f 0 else 0) + g n := by
      funext n; dsimp only [g]; split_ifs with hn <;> simp [hn]
    conv_lhs => rw [hpt]
    rw [hf0.tsum_add hg_sum, tsum_ite_eq]
  have hgnat : Summable fun m : ℕ ↦ ‖g (m : ℤ)‖ := hg_norm.comp_injective Int.ofNat_injective
  have hgneg : Summable fun m : ℕ ↦ ‖g (-((m + 1 : ℕ) : ℤ))‖ :=
    hg_norm.comp_injective fun _ _ h ↦ by omega
  have htail : ‖∑' n : ℤ, g n‖ ≤ 2 * C * r / (1 - r) := by
    calc ‖∑' n : ℤ, g n‖ ≤ ∑' n : ℤ, ‖g n‖ := norm_tsum_le_tsum_norm hg_norm
      _ = (∑' m : ℕ, ‖g (m : ℤ)‖) + ∑' m : ℕ, ‖g (-((m + 1 : ℕ) : ℤ))‖ :=
          tsum_of_nat_of_neg_add_one hgnat hgneg
      _ ≤ (∑' m : ℕ, C * r ^ (m + 1)) + ∑' m : ℕ, C * r ^ (m + 1) := by
          have hpos_part : (∑' m : ℕ, ‖g (m : ℤ)‖) = ∑' m : ℕ, ‖g ((m + 1 : ℕ) : ℤ)‖ := by
            rw [hgnat.tsum_eq_zero_add]; simp [g]
          rw [hpos_part]
          refine add_le_add ?_ ?_
          · refine (hg_norm.comp_injective fun _ _ h ↦ by omega).tsum_le_tsum
              (fun m ↦ by
                dsimp only [g]; rw [ite_eq_right_iff.mpr (by omega)]; exact hpos_le m)
              (hgeom.mul_left C)
          · refine hgneg.tsum_le_tsum
              (fun m ↦ by
                dsimp only [g]; rw [ite_eq_right_iff.mpr (by omega)]; exact hneg_le m)
              (hgeom.mul_left C)
      _ = 2 * C * r / (1 - r) := by rw [tsum_mul_left, hgeom_sum]; ring
  rw [hsplit]
  have htri := norm_sub_norm_le (f 0) (-(∑' n : ℤ, g n))
  rw [sub_neg_eq_add, norm_neg] at htri
  linarith

/-! ### 2. Appell–Lerch Representation of $f_0(\tau)$ and $h_0(\tau)$ -/

/-- Representation of $f_0(\tau) = q^{-1/24} f(q)$ as a Dedekind $\eta$-quotient plus an
Appell–Lerch $\mu$-function: for $\tau \in \mathbb{H}$,
$$
f_0(\tau) = \frac{\eta(3\tau)^4}{\eta(\tau)\,\eta(6\tau)^2}
  + 4 e^{-2\pi i \tau / 6} \mu\!\left(2\tau + \tfrac{1}{2}, \tau; 3\tau\right).
$$ -/
theorem F0_eq_eta_add_mu {τ : ℂ} (hτ : 0 < τ.im) :
    F0 τ =
      ModularForm.eta (3 * τ) ^ 4 / (ModularForm.eta τ * ModularForm.eta (6 * τ) ^ 2) +
        4 * Complex.exp (-2 * π * I * τ / 6) * appellLerchMu (2 * τ + 1 / 2) τ (3 * τ) := by
  set q : ℂ := Complex.exp (2 * π * I * τ)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have hq3_0 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  have h3τ : 0 < (3 * τ).im := by simp [hτ]
  have h6τ : 0 < (6 * τ).im := by simp [hτ]
  have hhalf_lat : ∀ m l : ℤ, (1 / 2 : ℂ) ≠ m * (3 * τ) + l := by
    have hreal : ∀ l : ℤ, (1 / 2 : ℝ) ≠ l := fun l hl ↦ by
      have : (1 : ℝ) = (2 * l : ℤ) := by push_cast; linarith
      have : (1 : ℤ) = 2 * l := by exact_mod_cast this
      omega
    simpa using not_int_lattice_of_real_not_int hreal h3τ
  let t0 : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ (3 * (n * (n + 1) / 2) - n) / (1 + q ^ (3 * n))
  let t1 : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ (3 * (n * (n + 1) / 2)) / (1 + q ^ (3 * n))
  let t2 : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ (3 * (n * (n + 1) / 2) + n) / (1 + q ^ (3 * n))
  have ht_match : ∀ (k : ℤ),
      (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (3 * (n * (n + 1) / 2) + k * n) / (1 + q ^ (3 * n))) =
      fun n : ℤ ↦ (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (3 * τ) + 2 * π * I * n * ((k : ℂ) * τ)) /
        (1 - Complex.exp (2 * π * I * n * (3 * τ) + 2 * π * I * (1 / 2))) := by
    intro k; funext n
    have hnum : q ^ (3 * (n * (n + 1) / 2) + k * n) =
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (3 * τ) + 2 * π * I * n * ((k : ℂ) * τ)) := by
      dsimp only [q]; rw [← Complex.exp_int_mul]; congr 1
      have htriC : (2 : ℂ) * ((n * (n + 1) / 2 : ℤ) : ℂ) = (n : ℂ) ^ 2 + n := by
        exact_mod_cast two_mul_tri_div n
      push_cast; linear_combination (3 * π * I * τ) * htriC
    have hden : 1 + q ^ (3 * n) =
        1 - Complex.exp (2 * π * I * n * (3 * τ) + 2 * π * I * (1 / 2)) := by
      dsimp only [q]
      rw [show 2 * π * I * (n : ℂ) * (3 * τ) + 2 * π * I * (1 / 2) =
            ((3 * n : ℤ) : ℂ) * (2 * π * I * τ) + π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul]; ring
    rw [hnum, hden]
  have hs0 : Summable t0 := by
    have h := summable_appell_exp_term (v := (-1 : ℤ) * τ) h3τ hhalf_lat
    rw [← ht_match (-1)] at h
    exact h.congr fun n ↦ by dsimp only [t0]; congr 3; ring
  have hs1 : Summable t1 := by
    have h := summable_appell_exp_term (v := (0 : ℤ) * τ) h3τ hhalf_lat
    rw [← ht_match 0] at h; exact h.congr fun n ↦ by dsimp only [t1]; simp
  have hs2 : Summable t2 := by
    have h := summable_appell_exp_term (v := (1 : ℤ) * τ) h3τ hhalf_lat
    rw [← ht_match 1] at h; exact h.congr fun n ↦ by dsimp only [t2]; simp
  have hsplit_wat :
      (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 + q ^ n)) =
        (∑' n : ℤ, t0 n) - (∑' n : ℤ, t1 n) + (∑' n : ℤ, t2 n) := by
    have hpoint : ∀ n : ℤ,
        (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 + q ^ n) = t0 n - t1 n + t2 n := by
      intro n
      have hexp0 : n * (3 * n + 1) / 2 = 3 * (n * (n + 1) / 2) - n := by
        have hA := two_mul_three_tri_div n; have hB := two_mul_tri_div n; omega
      have hd1 : 1 + q ^ n ≠ 0 := fun hz ↦
        zpow_ne_neg_one_of_norm_lt_one hq0 hq n (by linear_combination hz)
      have hd3 : 1 + q ^ (3 * n) ≠ 0 := fun hz ↦
        zpow_ne_neg_one_of_norm_lt_one hq0 hq (3 * n) (by linear_combination hz)
      have hcube : 1 + q ^ (3 * n) = (1 + q ^ n) * (1 - q ^ n + (q ^ n) ^ 2) := by
        have hq3n : q ^ (3 * n) = (q ^ n) ^ 3 := by
          rw [mul_comm 3 n, zpow_mul]; norm_cast
        rw [hq3n]; ring
      have hp1 : q ^ (3 * (n * (n + 1) / 2)) = q ^ (3 * (n * (n + 1) / 2) - n) * q ^ n := by
        rw [← zpow_add₀ hq0]; congr 1; ring
      have hp2 : q ^ (3 * (n * (n + 1) / 2) + n) =
          q ^ (3 * (n * (n + 1) / 2) - n) * (q ^ n) ^ 2 := by
        rw [← zpow_natCast (q ^ n) 2, ← zpow_mul, ← zpow_add₀ hq0]; congr 1; ring
      dsimp only [t0, t1, t2]
      rw [hexp0, hp1, hp2]
      field_simp [hd1, hd3]
      rw [hcube]
    rw [tsum_congr hpoint, (hs0.sub hs1).tsum_add hs2, hs0.tsum_sub hs1]
  have ht2_eq_t0 : (∑' n : ℤ, t2 n) = ∑' n : ℤ, t0 n := by
    rw [← (Equiv.neg ℤ).tsum_eq t0]
    refine tsum_congr fun n ↦ ?_
    simp only [t0, t2, Equiv.neg_apply]
    have htri_neg : (-n) * (-n + 1) / 2 = n * (n + 1) / 2 - n := by
      have hA := two_mul_tri_div (-n); have hB := two_mul_tri_div n; linarith
    have hden_neg : 1 + q ^ (3 * -n) = q ^ (-(3 * n)) * (1 + q ^ (3 * n)) := by
      rw [mul_add, mul_one, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_neg]; ring
    have hq3n_ne : q ^ (-(3 * n)) ≠ 0 := zpow_ne_zero _ hq0
    have hd3 : 1 + q ^ (3 * n) ≠ 0 := fun hz ↦
      zpow_ne_neg_one_of_norm_lt_one hq0 hq (3 * n) (by linear_combination hz)
    have hexp_eq : q ^ (3 * (n * (n + 1) / 2 - n) - -n) =
        q ^ (-(3 * n)) * q ^ (3 * (n * (n + 1) / 2) + n) := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    rw [htri_neg, neg_one_zpow_neg', hden_neg, hexp_eq]
    field_simp [hq3n_ne, hd3]
  have ht1_eq : (∑' n : ℤ, t1 n) = eulerProd (q ^ 3) ^ 4 / (2 * eulerProd (q ^ 6) ^ 2) := by
    have hcrank := crank_generating_identity (q := q ^ 3) (z := -1) hq3_0 hq3
      (by norm_num) fun n hz ↦ by
        have hpow : (q ^ 3) ^ n = q ^ (3 * n) := by
          rw [← zpow_natCast q 3, ← zpow_mul]; congr 1
        rw [hpow] at hz
        exact zpow_ne_neg_one_of_norm_lt_one hq0 hq (3 * n) (by linear_combination -hz)
    have hneg_qp : TauCeti.qPochhammerInf (-1 * q ^ 3) (q ^ 3) =
        eulerProd (q ^ 6) / eulerProd (q ^ 3) := by
      rw [neg_one_mul]
      have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 3) hq3
      rw [show (q ^ 3) ^ 2 = q ^ 6 by ring] at hsq
      rw [eq_div_iff (eulerProd_ne_zero hq3), eulerProd_def, eulerProd_def, mul_comm, hsq]
    have hinv_neg : (-1 : ℂ)⁻¹ = -1 := by norm_num
    rw [hinv_neg, hneg_qp] at hcrank
    have hsum_eq : (∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) /
          (1 - -1 * (q ^ 3) ^ n)) = ∑' n : ℤ, t1 n := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [t1]
      have h1 : (q ^ 3) ^ (n * (n + 1) / 2) = q ^ (3 * (n * (n + 1) / 2)) := by
        rw [← zpow_natCast q 3, ← zpow_mul]; congr 1
      have h2 : (q ^ 3) ^ n = q ^ (3 * n) := by
        rw [← zpow_natCast q 3, ← zpow_mul]; congr 1
      rw [h1, h2]; ring
    rw [hsum_eq, show (1 - (-1 : ℂ)) = 2 by norm_num] at hcrank
    have hE3 := eulerProd_ne_zero hq3
    have hE6 := eulerProd_ne_zero hq6
    field_simp [hE3, hE6] at hcrank ⊢
    linear_combination -hcrank
  have ht0_eq : (∑' n : ℤ, t0 n) =
      eulerProd (q ^ 3) ^ 4 / (2 * eulerProd (q ^ 6) ^ 2) -
        q * appellQSum (-q ^ 2) q (q ^ 3) := by
    have hq_np : ∀ m : ℤ, q ≠ (q ^ 3) ^ m :=
      ne_zpow_of_norm_zpow (r := 1) hq0 hq (by rw [zpow_one]) (fun m hm ↦ by omega)
    have hqinv_np : ∀ m : ℤ, q⁻¹ ≠ (q ^ 3) ^ m :=
      ne_zpow_of_norm_zpow (r := -1) hq0 hq (by rw [norm_inv, zpow_neg_one]) (fun m hm ↦ by omega)
    have hq2_np : ∀ m : ℤ, q ^ 2 ≠ (q ^ 3) ^ m :=
      ne_zpow_of_norm_zpow (r := 2) hq0 hq (by rw [norm_pow]; norm_cast) (fun m hm ↦ by omega)
    have hnegq2_np : ∀ m : ℤ, -q ^ 2 ≠ (q ^ 3) ^ m :=
      ne_zpow_of_norm_zpow (r := 2) hq0 hq (by rw [norm_neg, norm_pow]; norm_cast)
        (fun m hm ↦ by omega)
    have hneg1_np : ∀ m : ℤ, (-1 : ℂ) ≠ (q ^ 3) ^ m := fun m hm ↦ by
      have hpow : (q ^ 3) ^ m = q ^ (3 * m) := by
        rw [← zpow_natCast q 3, ← zpow_mul]; congr 1
      rw [hpow] at hm
      exact zpow_ne_neg_one_of_norm_lt_one hq0 hq (3 * m) hm.symm
    have hshift := appellQSum_shift_identity (Q := q ^ 3) (a := -1) (b := q⁻¹) (c := q ^ 2)
      hq3_0 hq3 (inv_ne_zero hq0) (pow_ne_zero 2 hq0) (by norm_num)
      hqinv_np
      (by simpa [show q⁻¹ * q ^ 2 = q by field_simp [hq0]] using hq_np)
      hq2_np hneg1_np
      (by simpa [show (-1 : ℂ) * q ^ 2 = -q ^ 2 by ring] using hnegq2_np)
    rw [show q⁻¹ * q ^ 2 = q by field_simp [hq0],
      show (-1 : ℂ) * q ^ 2 = -q ^ 2 by ring,
      show (-1 : ℂ) * q⁻¹ * q ^ 2 = -q by field_simp [hq0]] at hshift
    have hj_inv : jacobiThetaProd q⁻¹ (q ^ 3) = -q⁻¹ * eulerProd q := by
      rw [jacobiThetaProd_inv hq3 hq0, jacobiThetaProd_cube_self hq]
    have hj_q : jacobiThetaProd q (q ^ 3) = eulerProd q := jacobiThetaProd_cube_self hq
    have hj_q2 : jacobiThetaProd (q ^ 2) (q ^ 3) = eulerProd q := by
      rw [show q ^ 2 = q ^ 3 / q by field_simp [hq0],
        jacobiThetaProd_div_self hq3_0 hq0, jacobiThetaProd_cube_self hq]
    have hj_negq : jacobiThetaProd (-q) (q ^ 3) = jacobiThetaProd (-q ^ 2) (q ^ 3) := by
      rw [show -q = q ^ 3 / (-q ^ 2) by field_simp [hq0],
        jacobiThetaProd_div_self hq3_0 (neg_ne_zero.mpr (pow_ne_zero 2 hq0))]
    have hj_neg1 :
        jacobiThetaProd (-1) (q ^ 3) = 2 * eulerProd (q ^ 6) ^ 2 / eulerProd (q ^ 3) := by
      have hneg_qp : TauCeti.qPochhammerInf (-q ^ 3) (q ^ 3) =
          eulerProd (q ^ 6) / eulerProd (q ^ 3) := by
        have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 3) hq3
        rw [show (q ^ 3) ^ 2 = q ^ 6 by ring] at hsq
        rw [eq_div_iff (eulerProd_ne_zero hq3), eulerProd_def, eulerProd_def, mul_comm, hsq]
      rw [jacobiThetaProd_def, show (-1 : ℂ)⁻¹ * q ^ 3 = -q ^ 3 by ring,
        TauCeti.qPochhammerInf_eq_mul_shift hq3 (-1),
        show (1 - (-1 : ℂ)) = 2 by norm_num, show (-1 : ℂ) * q ^ 3 = -q ^ 3 by ring, hneg_qp]
      have hE3 := eulerProd_ne_zero hq3
      field_simp [hE3]
    have hj_negq2_ne : jacobiThetaProd (-q ^ 2) (q ^ 3) ≠ 0 := by
      rw [jacobiThetaProd_eq_eulerProd_mul_qTheta hq3]
      exact mul_ne_zero (eulerProd_ne_zero hq3) (TauCeti.qTheta_ne_zero hq3 hnegq2_np)
    have ht0_as_app : appellQSum (-1) q⁻¹ (q ^ 3) = ∑' n : ℤ, t0 n := by
      rw [appellQSum_def]
      refine tsum_congr fun n ↦ ?_
      dsimp only [t0]
      have h1 : (q ^ 3) ^ (n * (n + 1) / 2) * (q⁻¹) ^ n = q ^ (3 * (n * (n + 1) / 2) - n) := by
        rw [← zpow_natCast q 3, ← zpow_mul, inv_zpow', ← zpow_add₀ hq0]
        rw [show ((3 : ℕ) : ℤ) * (n * (n + 1) / 2) + -n = 3 * (n * (n + 1) / 2) - n by
          push_cast; ring]
      have h2 : (q ^ 3) ^ n = q ^ (3 * n) := by
        rw [← zpow_natCast q 3, ← zpow_mul]; congr 1
      rw [mul_assoc, h1, h2]; ring
    rw [ht0_as_app, hj_inv, hj_q, hj_q2, hj_negq, hj_neg1] at hshift
    have hE := eulerProd_ne_zero hq
    have hE3 := eulerProd_ne_zero hq3
    have hE6 := eulerProd_ne_zero hq6
    field_simp [hq0, hE, hE3, hE6, hj_negq2_ne] at hshift ⊢
    linear_combination -hshift
  have hmu_eq :
      4 * Complex.exp (-2 * π * I * τ / 6) * appellLerchMu (2 * τ + 1 / 2) τ (3 * τ) =
        -4 * Complex.exp (-2 * π * I * τ / 24) * q / eulerProd q *
          appellQSum (-q ^ 2) q (q ^ 3) := by
    rw [appellLerchMu_def, jacobiThetaZwegers_tau_three_mul hτ, appellQSum_def]
    have hsum_mu :
        (∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (3 * τ) + 2 * π * I * n * τ) /
          (1 - Complex.exp (2 * π * I * n * (3 * τ) + 2 * π * I * (2 * τ + 1 / 2)))) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) * q ^ n /
          (1 - -q ^ 2 * (q ^ 3) ^ n) := by
      refine tsum_congr fun n ↦ ?_
      have hnum : Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (3 * τ) + 2 * π * I * n * τ) =
          (q ^ 3) ^ (n * (n + 1) / 2) * q ^ n := by
        dsimp only [q]
        rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
          ← Complex.exp_add]
        congr 1
        have htriC : (2 : ℂ) * ((n * (n + 1) / 2 : ℤ) : ℂ) = (n : ℂ) ^ 2 + n := by
          exact_mod_cast two_mul_tri_div n
        push_cast; linear_combination -(3 * π * I * τ) * htriC
      have hden : Complex.exp (2 * π * I * n * (3 * τ) + 2 * π * I * (2 * τ + 1 / 2)) =
          -q ^ 2 * (q ^ 3) ^ n := by
        dsimp only [q]
        rw [show 2 * π * I * (n : ℂ) * (3 * τ) + 2 * π * I * (2 * τ + 1 / 2) =
              π * I + ((2 : ℕ) : ℂ) * (2 * π * I * τ) +
                (n : ℂ) * ((3 : ℕ) : ℂ) * (2 * π * I * τ) by push_cast; ring,
          Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul,
          mul_assoc (n : ℂ), Complex.exp_int_mul, Complex.exp_nat_mul]
        ring
      rw [hnum, hden, mul_assoc]
    rw [hsum_mu, ← mul_assoc]
    congr 1
    have hE := eulerProd_ne_zero hq
    have hexp_pref : Complex.exp (-2 * π * I * τ / 6) * Complex.exp (π * I * (2 * τ + 1 / 2)) =
        I * Complex.exp (-2 * π * I * τ / 24) * q * Complex.exp (-π * I * τ / 4) := by
      dsimp only [q]
      rw [← Complex.exp_add,
        show I * Complex.exp (-2 * π * I * τ / 24) * Complex.exp (2 * π * I * τ) *
            Complex.exp (-π * I * τ / 4) =
          Complex.exp (π * I / 2) * Complex.exp (-2 * π * I * τ / 24) *
            Complex.exp (2 * π * I * τ) * Complex.exp (-π * I * τ / 4) by rw [exp_pi_I_div_two],
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have he_ne : Complex.exp (-π * I * τ / 4) ≠ 0 := Complex.exp_ne_zero _
    calc 4 * Complex.exp (-2 * π * I * τ / 6) *
          (Complex.exp (π * I * (2 * τ + 1 / 2)) /
            (-I * Complex.exp (-π * I * τ / 4) * eulerProd q))
        = 4 * (Complex.exp (-2 * π * I * τ / 6) * Complex.exp (π * I * (2 * τ + 1 / 2))) /
            (-I * Complex.exp (-π * I * τ / 4) * eulerProd q) := by ring
      _ = 4 * (I * Complex.exp (-2 * π * I * τ / 24) * q * Complex.exp (-π * I * τ / 4)) /
            (-I * Complex.exp (-π * I * τ / 4) * eulerProd q) := by rw [hexp_pref]
      _ = -4 * Complex.exp (-2 * π * I * τ / 24) * q / eulerProd q := by
            field_simp [I_ne_zero, he_ne, hE]
  have heta_eq :
      ModularForm.eta (3 * τ) ^ 4 / (ModularForm.eta τ * ModularForm.eta (6 * τ) ^ 2) =
        Complex.exp (-2 * π * I * τ / 24) *
          (eulerProd (q ^ 3) ^ 4 / (eulerProd q * eulerProd (q ^ 6) ^ 2)) := by
    rw [dedekindEta_eq_exp_mul_eulerProd h3τ, dedekindEta_eq_exp_mul_eulerProd hτ,
      dedekindEta_eq_exp_mul_eulerProd h6τ,
      show Complex.exp (2 * π * I * (3 * τ)) = q ^ 3 by
        dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show Complex.exp (2 * π * I * (6 * τ)) = q ^ 6 by
        dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    have hexp_rat :
        Complex.exp (2 * π * I * (3 * τ) / 24) ^ 4 /
          (Complex.exp (2 * π * I * τ / 24) * Complex.exp (2 * π * I * (6 * τ) / 24) ^ 2) =
        Complex.exp (-2 * π * I * τ / 24) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_sub]
      congr 1; push_cast; ring
    rw [← hexp_rat]; ring
  rw [F0_def, watson_f_identity hq0 hq (zpow_ne_neg_one_of_norm_lt_one hq0 hq), hsplit_wat,
    ht2_eq_t0, ht1_eq, ht0_eq, hmu_eq, heta_eq]
  ring

/-- Completed-$\widetilde{\mu}$ representation of $h_0(\tau)$: for $\tau \in \mathbb{H}$,
$$
h_0(\tau) = \frac{\eta(3\tau)^4}{\eta(\tau)\,\eta(6\tau)^2}
  + 4 e^{-2\pi i \tau / 6} \widetilde{\mu}\!\left(2\tau + \tfrac{1}{2}, \tau; 3\tau\right).
$$ -/
theorem h0_eq_eta_add_completedMu {τ : ℂ} (hτ : 0 < τ.im) :
    h0 τ =
      ModularForm.eta (3 * τ) ^ 4 / (ModularForm.eta τ * ModularForm.eta (6 * τ) ^ 2) +
        4 * Complex.exp (-2 * π * I * τ / 6) * completedMu (2 * τ + 1 / 2) τ (3 * τ) := by
  have h3τ : 0 < (3 * τ).im := by simp [hτ]
  have hG0 : G0 τ =
      -2 * I * Complex.exp (-2 * π * I * τ / 6) * zwegersR (τ + 1 / 2) (3 * τ) := by
    rw [G0_def, show g1 = fun z ↦ -unaryTheta (1 / 6) 0 (3 * z) from funext g1_eq_unaryTheta,
      show (fun z ↦ -unaryTheta (1 / 6) 0 (3 * z)) =
        fun z ↦ (-1 : ℂ) * unaryTheta (1 / 6) 0 (3 * z) from funext fun _ ↦ by ring,
      eichlerIntegral_const_mul, eichlerIntegral_comp_three_mul (unaryTheta (1 / 6) 0) hτ]
    have hEich := eichlerIntegral_unaryTheta_half_add (a := -(1 / 3 : ℝ)) (b := -(1 / 2 : ℝ))
      (by norm_num) (by norm_num) h3τ
    push_cast at hEich
    rw [show -(1 / 3 : ℂ) + 1 / 2 = 1 / 6 by norm_num,
      show -(1 / 2 : ℂ) + 1 / 2 = 0 by norm_num] at hEich
    rw [hEich]
    have hR : zwegersR (-(1 / 3 : ℂ) * (3 * τ) - -(1 / 2 : ℂ)) (3 * τ) =
        -zwegersR (τ + 1 / 2) (3 * τ) := by
      rw [show -(1 / 3 : ℂ) * (3 * τ) - -(1 / 2 : ℂ) = -(τ - 1 / 2) by ring, zwegersR_neg _ h3τ]
      have hadd := zwegersR_add_one (τ - 1 / 2) h3τ
      rw [show τ - 1 / 2 + 1 = τ + 1 / 2 by ring] at hadd
      linear_combination hadd
    rw [hR, show Complex.exp (-π * I * (-(1 / 3 : ℂ)) ^ 2 * (3 * τ) +
        2 * π * I * -(1 / 3 : ℂ) * 0) = Complex.exp (-2 * π * I * τ / 6) by congr 1; ring]
    have hsq3 := sqrt_three_ne_zero
    field_simp [hsq3]
  rw [h0_def, F0_eq_eta_add_mu hτ, hG0, completedMu_def,
    show 2 * τ + 1 / 2 - τ = τ + 1 / 2 by ring]
  ring

/-! ### 3. Second New $\omega(q)$ Identity and Counterexample to Its Printed Sign -/

private lemma appellLerchMu_sub_shift_two_mul {τ : ℂ} (hτ : 0 < τ.im) :
    appellLerchMu (τ - 2 / 3) (-1 / 3) (2 * τ) - appellLerchMu τ (1 / 3) (2 * τ) =
      -(1 / (Real.sqrt 3 : ℂ)) * Complex.exp (π * I * τ / 2 + 2 * π * I / 3) *
        (eulerProd (Complex.exp (2 * π * I * τ) ^ 2) ^ 4 /
          (eulerProd (Complex.exp (2 * π * I * τ) ^ 6) *
            eulerProd (Complex.exp (2 * π * I * τ)) ^ 2)) := by
  set q : ℂ := Complex.exp (2 * π * I * τ)
  set ζ : ℂ := rootOfUnity 3
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  have h2τ : 0 < (2 * τ).im := by simp [hτ]
  have hζ_def : ζ = Complex.exp (2 * π * I / 3) := by
    dsimp only [ζ]; rw [rootOfUnity_def]; push_cast; rfl
  have hζ0 : ζ ≠ 0 := by rw [hζ_def]; exact Complex.exp_ne_zero _
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [hζ_def, show 2 * π * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hζ3 : ζ ^ 3 = 1 := by
    rw [hζ_def, ← Complex.exp_nat_mul,
      show (3 : ℕ) * (2 * π * I / 3) = 2 * π * I by push_cast; ring, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    rw [hζ_def, show 2 * π * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin] at hre
    simp only [add_re, mul_re, I_re, mul_zero, I_im, mul_one, one_re, ofReal_re, ofReal_im] at hre
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at hre
    linarith
  have hζ2_ne1 : ζ ^ 2 ≠ 1 := fun h2 ↦ hζ_ne1 (by linear_combination hζ3 - ζ * h2)
  have hnot_pow_unit : ∀ {w : ℂ}, ‖w‖ = 1 → w ≠ 1 → ∀ m : ℤ, w ≠ (q ^ 2) ^ m := by
    intro w hw hw1 m hm
    rcases lt_trichotomy m 0 with hlt | rfl | hgt
    · have hn := congrArg norm hm; rw [hw, norm_zpow] at hn
      have := (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq2_0) hq2).mpr hlt
      rw [zpow_zero] at this; linarith
    · rw [zpow_zero] at hm; exact hw1 hm
    · have hn := congrArg norm hm; rw [hw, norm_zpow] at hn
      have := (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq2_0) hq2).mpr hgt
      rw [zpow_zero] at this; linarith
  have hnot_pow_q : ∀ {w : ℂ}, ‖w‖ = ‖q‖ → ∀ m : ℤ, w ≠ (q ^ 2) ^ m := fun hw ↦
    ne_zpow_of_norm_zpow hq0 hq (by rw [hw, zpow_one]) (fun m hm ↦ by omega)
  have hshift := appellQSum_shift_identity (Q := q ^ 2) (a := q) (b := ζ) (c := ζ)
    hq2_0 hq2 hζ0 hζ0 hq0
    (hnot_pow_unit hζ_norm hζ_ne1)
    (hnot_pow_unit (by rw [norm_mul, hζ_norm, mul_one]) (by simpa [sq] using hζ2_ne1))
    (hnot_pow_unit hζ_norm hζ_ne1)
    (hnot_pow_q rfl)
    (hnot_pow_q (by rw [norm_mul, hζ_norm, mul_one]))
  have hmu1 : appellLerchMu τ (1 / 3) (2 * τ) =
      I * Complex.exp (π * I * τ / 2 + π * I / 3) *
        (appellQSum q ζ (q ^ 2) / jacobiThetaProd ζ (q ^ 2)) := by
    rw [appellLerchMu_def, appellQSum_def, jacobiThetaZwegers_eq_mul_qTheta (1 / 3) h2τ,
      show Complex.exp (2 * π * I * (2 * τ)) = q ^ 2 by
        dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show Complex.exp (2 * π * I * (1 / 3 : ℂ)) = ζ by rw [hζ_def]; congr 1; ring,
      mul_assoc (-I * Complex.exp _), ← jacobiThetaProd_eq_eulerProd_mul_qTheta hq2]
    have hsum :
        (∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (2 * τ) + 2 * π * I * n * (1 / 3)) /
          (1 - Complex.exp (2 * π * I * n * (2 * τ) + 2 * π * I * τ))) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 2) ^ (n * (n + 1) / 2) * ζ ^ n /
          (1 - q * (q ^ 2) ^ n) := by
      refine tsum_congr fun n ↦ ?_
      have hnum : Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (2 * τ) + 2 * π * I * n * (1 / 3)) =
          (q ^ 2) ^ (n * (n + 1) / 2) * ζ ^ n := by
        dsimp only [q]; rw [hζ_def, ← Complex.exp_nat_mul, ← Complex.exp_int_mul,
          ← Complex.exp_int_mul, ← Complex.exp_add]
        congr 1
        have htriC : (2 : ℂ) * ((n * (n + 1) / 2 : ℤ) : ℂ) = (n : ℂ) ^ 2 + n := by
          exact_mod_cast two_mul_tri_div n
        push_cast; linear_combination -(2 * π * I * τ) * htriC
      have hden : Complex.exp (2 * π * I * n * (2 * τ) + 2 * π * I * τ) = q * (q ^ 2) ^ n := by
        dsimp only [q]
        rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hnum, hden, mul_assoc]
    rw [hsum]
    have hjp_ne : jacobiThetaProd ζ (q ^ 2) ≠ 0 := by
      rw [jacobiThetaProd_eq_eulerProd_mul_qTheta hq2]
      exact mul_ne_zero (eulerProd_ne_zero hq2)
        (TauCeti.qTheta_ne_zero hq2 (hnot_pow_unit hζ_norm hζ_ne1))
    have he_ne : Complex.exp (π * I * (2 * τ) / 4 - π * I * (1 / 3)) ≠ 0 := Complex.exp_ne_zero _
    have hexp_eq : Complex.exp (π * I * τ) =
        Complex.exp (π * I * τ / 2 + π * I / 3) *
          Complex.exp (π * I * (2 * τ) / 4 - π * I * (1 / 3)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_eq]; field_simp [I_ne_zero, he_ne, hjp_ne]; ring_nf; simp [I_sq]
  have hmu2 : appellLerchMu (τ - 2 / 3) (-1 / 3) (2 * τ) =
      I * Complex.exp (π * I * τ / 2 + π * I / 3) *
        (ζ * appellQSum (q * ζ) (ζ * ζ) (q ^ 2) / jacobiThetaProd (ζ * ζ) (q ^ 2)) := by
    have hζ2_exp : Complex.exp (2 * π * I * (-1 / 3 : ℂ)) = ζ * ζ := by
      rw [hζ_def, ← Complex.exp_add,
        show 2 * π * I * (-1 / 3 : ℂ) = (2 * π * I / 3 + 2 * π * I / 3) - 2 * π * I by ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [appellLerchMu_def, appellQSum_def, jacobiThetaZwegers_eq_mul_qTheta (-1 / 3) h2τ,
      show Complex.exp (2 * π * I * (2 * τ)) = q ^ 2 by
        dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      hζ2_exp, mul_assoc (-I * Complex.exp _), ← jacobiThetaProd_eq_eulerProd_mul_qTheta hq2]
    have hsum :
        (∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (2 * τ) + 2 * π * I * n * (-1 / 3)) /
          (1 - Complex.exp (2 * π * I * n * (2 * τ) + 2 * π * I * (τ - 2 / 3)))) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 2) ^ (n * (n + 1) / 2) * (ζ * ζ) ^ n /
          (1 - q * ζ * (q ^ 2) ^ n) := by
      refine tsum_congr fun n ↦ ?_
      have hnum : Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (2 * τ) + 2 * π * I * n * (-1 / 3)) =
          (q ^ 2) ^ (n * (n + 1) / 2) * (ζ * ζ) ^ n := by
        rw [← hζ2_exp]; dsimp only [q]
        rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
          ← Complex.exp_add]
        congr 1
        have htriC : (2 : ℂ) * ((n * (n + 1) / 2 : ℤ) : ℂ) = (n : ℂ) ^ 2 + n := by
          exact_mod_cast two_mul_tri_div n
        push_cast; linear_combination -(2 * π * I * τ) * htriC
      have hden : Complex.exp (2 * π * I * n * (2 * τ) + 2 * π * I * (τ - 2 / 3)) =
          q * ζ * (q ^ 2) ^ n := by
        dsimp only [q]
        rw [hζ_def, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add,
          ← Complex.exp_add,
          show 2 * π * I * (n : ℂ) * (2 * τ) + 2 * π * I * (τ - 2 / 3) =
            (2 * π * I * τ + 2 * π * I / 3 + (n : ℂ) * ((2 : ℕ) * (2 * π * I * τ))) -
              2 * π * I by push_cast; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      rw [hnum, hden, ← mul_assoc ((-1 : ℂ) ^ n)]
    rw [hsum]
    have hjp2_ne : jacobiThetaProd (ζ * ζ) (q ^ 2) ≠ 0 := by
      rw [jacobiThetaProd_eq_eulerProd_mul_qTheta hq2]
      exact mul_ne_zero (eulerProd_ne_zero hq2)
        (TauCeti.qTheta_ne_zero hq2
          (hnot_pow_unit (by rw [norm_mul, hζ_norm, mul_one]) (by simpa [sq] using hζ2_ne1)))
    have he_ne : Complex.exp (π * I * (2 * τ) / 4 - π * I * (-1 / 3)) ≠ 0 := Complex.exp_ne_zero _
    have hexp_eq : Complex.exp (π * I * (τ - 2 / 3)) =
        Complex.exp (π * I * τ / 2 + π * I / 3) * ζ *
          Complex.exp (π * I * (2 * τ) / 4 - π * I * (-1 / 3)) := by
      rw [hζ_def, ← Complex.exp_add, ← Complex.exp_add,
        show π * I * (τ - 2 / 3) =
          (π * I * τ / 2 + π * I / 3 + 2 * π * I / 3 +
            (π * I * (2 * τ) / 4 - π * I * (-1 / 3))) - 2 * π * I by ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [hexp_eq]; field_simp [I_ne_zero, he_ne, hjp2_ne]; ring_nf; simp [I_sq]
  have hj_q_q2 : jacobiThetaProd q (q ^ 2) = eulerProd q ^ 2 / eulerProd (q ^ 2) :=
    jacobiThetaProd_sq_self hq0 hq
  have hj_qζ2 : jacobiThetaProd (q * ζ * ζ) (q ^ 2) = jacobiThetaProd (q * ζ) (q ^ 2) := by
    have hdiv : q * ζ * ζ = q ^ 2 / (q * ζ) := by
      rw [eq_div_iff (mul_ne_zero hq0 hζ0),
        show q * ζ * ζ * (q * ζ) = q ^ 2 * ζ ^ 3 by ring, hζ3, mul_one]
    rw [hdiv, jacobiThetaProd_div_self hq2_0 (mul_ne_zero hq0 hζ0)]
  have hj_ζ : jacobiThetaProd ζ (q ^ 2) =
      -I * (Real.sqrt 3 : ℂ) * Complex.exp (π * I / 3) * eulerProd (q ^ 6) := by
    have hθ := jacobiThetaZwegers_one_third_two_mul hτ
    rw [jacobiThetaZwegers_eq_mul_qTheta (1 / 3) h2τ,
      show Complex.exp (2 * π * I * (2 * τ)) = q ^ 2 by
        dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show Complex.exp (12 * π * I * τ) = q ^ 6 by
        dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show Complex.exp (2 * π * I * (1 / 3 : ℂ)) = ζ by rw [hζ_def]; congr 1; ring,
      mul_assoc (-I * Complex.exp _), ← jacobiThetaProd_eq_eulerProd_mul_qTheta hq2,
      show Complex.exp (π * I * (2 * τ) / 4 - π * I * (1 / 3)) =
        Complex.exp (π * I * τ / 2) * Complex.exp (-π * I / 3) by
          rw [← Complex.exp_add]; congr 1; ring] at hθ
    have he1 : Complex.exp (π * I * τ / 2) ≠ 0 := Complex.exp_ne_zero _
    have he_inv : Complex.exp (π * I / 3) * Complex.exp (-π * I / 3) = 1 := by
      rw [← Complex.exp_add, show π * I / 3 + -π * I / 3 = 0 by ring, Complex.exp_zero]
    have hθ' := congrArg (· * (I * Complex.exp (π * I / 3) / Complex.exp (π * I * τ / 2))) hθ
    have hlhs : -I * (Complex.exp (π * I * τ / 2) * Complex.exp (-π * I / 3)) *
          jacobiThetaProd ζ (q ^ 2) *
          (I * Complex.exp (π * I / 3) / Complex.exp (π * I * τ / 2)) =
        jacobiThetaProd ζ (q ^ 2) := by
      calc _ = (-I * I) * (Complex.exp (π * I / 3) * Complex.exp (-π * I / 3)) *
              (Complex.exp (π * I * τ / 2) / Complex.exp (π * I * τ / 2)) *
              jacobiThetaProd ζ (q ^ 2) := by ring
        _ = jacobiThetaProd ζ (q ^ 2) := by rw [he_inv, div_self he1]; simp
    rw [hlhs] at hθ'
    rw [hθ']; field_simp [he1]
  have hj_ζ2 : jacobiThetaProd (ζ * ζ) (q ^ 2) =
      I * (Real.sqrt 3 : ℂ) * Complex.exp (-π * I / 3) * eulerProd (q ^ 6) := by
    have hinv_eq : ζ * ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination hζ3)
    rw [hinv_eq, jacobiThetaProd_inv hq2 hζ0, hj_ζ]
    have hζ_inv : ζ⁻¹ * Complex.exp (π * I / 3) = Complex.exp (-π * I / 3) := by
      rw [hζ_def, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
    calc -ζ⁻¹ * (-I * (Real.sqrt 3 : ℂ) * Complex.exp (π * I / 3) * eulerProd (q ^ 6))
        = I * (Real.sqrt 3 : ℂ) * (ζ⁻¹ * Complex.exp (π * I / 3)) * eulerProd (q ^ 6) := by ring
      _ = _ := by rw [hζ_inv]
  have hj_qζ_ne : jacobiThetaProd (q * ζ) (q ^ 2) ≠ 0 := by
    rw [jacobiThetaProd_eq_eulerProd_mul_qTheta hq2]
    exact mul_ne_zero (eulerProd_ne_zero hq2)
      (TauCeti.qTheta_ne_zero hq2 (hnot_pow_q (by rw [norm_mul, hζ_norm, mul_one])))
  have hj_ζ_ne : jacobiThetaProd ζ (q ^ 2) ≠ 0 := by
    rw [hj_ζ]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) sqrt_three_ne_zero)
      (Complex.exp_ne_zero _)) (eulerProd_ne_zero hq6)
  have hE := eulerProd_ne_zero hq
  have hE2 := eulerProd_ne_zero hq2
  have hE6 := eulerProd_ne_zero hq6
  have hsq3 := sqrt_three_ne_zero
  have he_m3 : Complex.exp (-π * I / 3) ≠ 0 := Complex.exp_ne_zero _
  have hexp_ratio : Complex.exp (π * I * τ / 2 + π * I / 3) / Complex.exp (-π * I / 3) =
      Complex.exp (π * I * τ / 2 + 2 * π * I / 3) := by
    rw [← Complex.exp_sub]; congr 1; ring
  rw [hmu2, hmu1, ← mul_sub, show (ζ * appellQSum (q * ζ) (ζ * ζ) (q ^ 2) /
      jacobiThetaProd (ζ * ζ) (q ^ 2) - appellQSum q ζ (q ^ 2) / jacobiThetaProd ζ (q ^ 2)) =
      -(appellQSum q ζ (q ^ 2) / jacobiThetaProd ζ (q ^ 2) -
        ζ * appellQSum (q * ζ) (ζ * ζ) (q ^ 2) / jacobiThetaProd (ζ * ζ) (q ^ 2)) by ring,
    hshift, hj_qζ2, hj_q_q2, hj_ζ2, ← hexp_ratio]
  field_simp [I_ne_zero, hsq3, he_m3, hE, hE2, hE6, hj_ζ_ne, hj_qζ_ne]

private lemma new_omega_identity_two_mu_two_mul {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (2 * π * I * τ)
    2 * q ^ 2 * mockThetaOmega (q ^ 3) =
      -2 * I / (Real.sqrt 3 : ℂ) +
        (2 / 3) * (eulerProd (q ^ 2) ^ 4 / (eulerProd (q ^ 6) * eulerProd q ^ 2)) -
        (4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 2 + π * I / 3) *
          appellLerchMu (τ - 2 / 3) (-1 / 3) (2 * τ) := by
  intro q
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_pos hq two_pos
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  have hτ_half : 0 < (τ + 1 / 2).im := by simp [hτ]
  have hbase := new_omega_identity_mu hτ_half
  dsimp only at hbase
  have hq_shift : Complex.exp (2 * π * I * (τ + 1 / 2)) = -q := by
    dsimp only [q]
    rw [show 2 * π * I * (τ + 1 / 2) = 2 * π * I * τ + π * I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hq_shift] at hbase
  have hE := eulerProd_ne_zero hq
  have hE2 := eulerProd_ne_zero hq2
  have hE4 := eulerProd_ne_zero hq4
  have hE6 := eulerProd_ne_zero hq6
  have heuler :
      eulerProd (-q) ^ 2 * eulerProd ((-q) ^ 4) ^ 2 /
        (eulerProd ((-q) ^ 2) ^ 2 * eulerProd ((-q) ^ 6)) =
      eulerProd (q ^ 2) ^ 4 / (eulerProd (q ^ 6) * eulerProd q ^ 2) := by
    rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring,
      show (-q) ^ 6 = q ^ 6 by ring, eulerProd_neg_eq hq]
    field_simp [hE, hE2, hE4, hE6]
  have hmu_red :
      appellLerchMu (τ + 1 / 2 + 1 / 2) (1 / 3) (2 * (τ + 1 / 2)) =
        -Complex.exp (-π * I / 4) * appellLerchMu τ (1 / 3) (2 * τ) := by
    rw [show τ + 1 / 2 + 1 / 2 = τ + 1 by ring, show 2 * (τ + 1 / 2) = 2 * τ + 1 by ring,
      appellLerchMu_add_one_tau, appellLerchMu_add_one_left]; ring
  have hexp_red :
      Complex.exp (-π * I * (τ + 1 / 2) / 2 - π * I / 6) * (-Complex.exp (-π * I / 4)) =
        Complex.exp (-π * I * τ / 2 + π * I / 3) := by
    rw [show -π * I * τ / 2 + π * I / 3 =
        ((-π * I * (τ + 1 / 2) / 2 - π * I / 6) + -π * I / 4) + π * I by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [heuler, hmu_red, show (-q) ^ 2 = q ^ 2 by ring, show -((-q) ^ 3) = q ^ 3 by ring] at hbase
  have hdiff := appellLerchMu_sub_shift_two_mul hτ
  have hmu_eq : appellLerchMu τ (1 / 3) (2 * τ) =
      appellLerchMu (τ - 2 / 3) (-1 / 3) (2 * τ) +
        (1 / (Real.sqrt 3 : ℂ)) * Complex.exp (π * I * τ / 2 + 2 * π * I / 3) *
          (eulerProd (q ^ 2) ^ 4 / (eulerProd (q ^ 6) * eulerProd q ^ 2)) := by
    linear_combination -hdiff
  have hexp_prod :
      Complex.exp (-π * I * τ / 2 + π * I / 3) * Complex.exp (π * I * τ / 2 + 2 * π * I / 3) =
        -1 := by
    rw [← Complex.exp_add, show -π * I * τ / 2 + π * I / 3 + (π * I * τ / 2 + 2 * π * I / 3) =
      π * I by ring, Complex.exp_pi_mul_I]
  have hsq3_sq := sqrt_three_sq
  rw [hbase,
    show (4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * (τ + 1 / 2) / 2 - π * I / 6) *
        (-Complex.exp (-π * I / 4) * appellLerchMu τ (1 / 3) (2 * τ)) =
      (4 / (Real.sqrt 3 : ℂ)) *
        (Complex.exp (-π * I * (τ + 1 / 2) / 2 - π * I / 6) * (-Complex.exp (-π * I / 4))) *
        appellLerchMu τ (1 / 3) (2 * τ) by ring,
    hexp_red, hmu_eq]
  have hcomb :
      (4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 2 + π * I / 3) *
        ((1 / (Real.sqrt 3 : ℂ)) * Complex.exp (π * I * τ / 2 + 2 * π * I / 3) *
          (eulerProd (q ^ 2) ^ 4 / (eulerProd (q ^ 6) * eulerProd q ^ 2))) =
      -(4 / 3) * (eulerProd (q ^ 2) ^ 4 / (eulerProd (q ^ 6) * eulerProd q ^ 2)) := by
    calc _ = (4 / ((Real.sqrt 3 : ℂ) ^ 2)) *
              (Complex.exp (-π * I * τ / 2 + π * I / 3) *
                Complex.exp (π * I * τ / 2 + 2 * π * I / 3)) *
              (eulerProd (q ^ 2) ^ 4 / (eulerProd (q ^ 6) * eulerProd q ^ 2)) := by ring
      _ = _ := by rw [hsq3_sq, hexp_prod]; ring
  linear_combination -hcomb

/-- Second new $\omega$ identity in Appell–Lerch $\mu$ form: for $\tau \in \mathbb{H}$,
$$
2 e^{2\pi i \tau / 3} \omega(e^{\pi i \tau}) =
  \frac{2 \eta(\tau/3)^4}{3 \eta(\tau)\,\eta(\tau/6)^2}
  - \frac{4}{\sqrt{3}} e^{-2\pi i \tau / 24} e^{\pi i / 3}
    \mu\!\left(\frac{\tau - 4}{6}, -\frac{1}{3}; \frac{\tau}{3}\right)
  - \frac{2i}{\sqrt{3}}.
$$ -/
theorem new_omega_identity_two_mu {τ : ℂ} (hτ : 0 < τ.im) :
    2 * Complex.exp (2 * π * I * τ / 3) * mockThetaOmega (Complex.exp (π * I * τ)) =
      2 * ModularForm.eta (τ / 3) ^ 4 / (3 * ModularForm.eta τ * ModularForm.eta (τ / 6) ^ 2) -
        (4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-2 * π * I * τ / 24) * Complex.exp (π * I / 3) *
          appellLerchMu ((τ - 4) / 6) (-1 / 3) (τ / 3) -
        2 * I / (Real.sqrt 3 : ℂ) := by
  have hτ6 : 0 < (τ / 6).im := by rw [div_ofNat_im]; positivity
  have hτ3 : 0 < (τ / 3).im := by rw [div_ofNat_im]; positivity
  have hbase := new_omega_identity_two_mu_two_mul hτ6
  dsimp only at hbase
  have hp2 : Complex.exp (2 * π * I * (τ / 6)) ^ 2 = Complex.exp (2 * π * I * τ / 3) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hp3 : Complex.exp (2 * π * I * (τ / 6)) ^ 3 = Complex.exp (π * I * τ) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have heta :
      eulerProd (Complex.exp (2 * π * I * (τ / 6)) ^ 2) ^ 4 /
        (eulerProd (Complex.exp (2 * π * I * (τ / 6)) ^ 6) *
          eulerProd (Complex.exp (2 * π * I * (τ / 6))) ^ 2) =
      ModularForm.eta (τ / 3) ^ 4 / (ModularForm.eta τ * ModularForm.eta (τ / 6) ^ 2) := by
    rw [dedekindEta_eq_exp_mul_eulerProd hτ3, dedekindEta_eq_exp_mul_eulerProd hτ,
      dedekindEta_eq_exp_mul_eulerProd hτ6,
      show Complex.exp (2 * π * I * (τ / 3)) = Complex.exp (2 * π * I * (τ / 6)) ^ 2 by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show Complex.exp (2 * π * I * τ) = Complex.exp (2 * π * I * (τ / 6)) ^ 6 by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    have hexp_cancel :
        Complex.exp (2 * π * I * (τ / 3) / 24) ^ 4 =
          Complex.exp (2 * π * I * τ / 24) * Complex.exp (2 * π * I * (τ / 6) / 24) ^ 2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    have he_ne : Complex.exp (2 * π * I * τ / 24) *
        Complex.exp (2 * π * I * (τ / 6) / 24) ^ 2 ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 2 (Complex.exp_ne_zero _))
    rw [mul_pow, mul_pow, hexp_cancel]
    calc eulerProd (Complex.exp (2 * π * I * (τ / 6)) ^ 2) ^ 4 /
          (eulerProd (Complex.exp (2 * π * I * (τ / 6)) ^ 6) *
            eulerProd (Complex.exp (2 * π * I * (τ / 6))) ^ 2)
        = (Complex.exp (2 * π * I * τ / 24) * Complex.exp (2 * π * I * (τ / 6) / 24) ^ 2) *
            eulerProd (Complex.exp (2 * π * I * (τ / 6)) ^ 2) ^ 4 /
          ((Complex.exp (2 * π * I * τ / 24) * Complex.exp (2 * π * I * (τ / 6) / 24) ^ 2) *
            (eulerProd (Complex.exp (2 * π * I * (τ / 6)) ^ 6) *
              eulerProd (Complex.exp (2 * π * I * (τ / 6))) ^ 2)) :=
            (mul_div_mul_left _ _ he_ne).symm
      _ = _ := by ring
  rw [heta, hp2, hp3, show τ / 6 - 2 / 3 = (τ - 4) / 6 by ring,
    show 2 * (τ / 6) = τ / 3 by ring,
    show -π * I * (τ / 6) / 2 + π * I / 3 = -2 * π * I * τ / 24 + π * I / 3 by ring,
    Complex.exp_add] at hbase
  rw [hbase]; ring

/-- Dedekind $\eta$-quotient form of the second new $\omega(q^3)$ identity (with repaired sign
$-4/3$): for $\tau \in \mathbb{H}$ with $q = e^{2\pi i \tau}$,
$$
2 q^2 \omega(q^3) = -\frac{2i}{\sqrt{3}}
  + \frac{2}{3} \frac{\eta(2\tau)^4}{\eta(6\tau)\,\eta(\tau)^2}
  - \frac{4}{3} \frac{e^{-\pi i / 3}}{E(q^6)}
    \sum_{n \in \mathbb{Z}} \frac{(-1)^n \zeta_3^{2n} q^{n^2 + n}}{1 - \zeta_3 q^{2n + 1}}.
$$ -/
theorem new_omega_identity_two_eta {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (2 * π * I * τ)
    2 * q ^ 2 * mockThetaOmega (q ^ 3) =
      -2 * I / (Real.sqrt 3 : ℂ) +
        (2 / 3) * (ModularForm.eta (2 * τ) ^ 4 /
          (ModularForm.eta (6 * τ) * ModularForm.eta τ ^ 2)) -
        (4 / 3) * (Complex.exp (-π * I / 3) / eulerProd (q ^ 6)) *
          ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ (2 * n) * q ^ (n ^ 2 + n) /
            (1 - rootOfUnity 3 * q ^ (2 * n + 1)) := by
  intro q
  have h2τ : 0 < (2 * τ).im := by simp [hτ]
  have h6τ : 0 < (6 * τ).im := by simp [hτ]
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one_of_pos hq (by norm_num)
  have hbase := new_omega_identity_two_mu_two_mul hτ
  dsimp only at hbase
  have heta :
      eulerProd (q ^ 2) ^ 4 / (eulerProd (q ^ 6) * eulerProd q ^ 2) =
        ModularForm.eta (2 * τ) ^ 4 / (ModularForm.eta (6 * τ) * ModularForm.eta τ ^ 2) := by
    rw [dedekindEta_eq_exp_mul_eulerProd h2τ, dedekindEta_eq_exp_mul_eulerProd h6τ,
      dedekindEta_eq_exp_mul_eulerProd hτ,
      show Complex.exp (2 * π * I * (2 * τ)) = q ^ 2 by
        dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      show Complex.exp (2 * π * I * (6 * τ)) = q ^ 6 by
        dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    have hexp_cancel :
        Complex.exp (2 * π * I * (2 * τ) / 24) ^ 4 =
          Complex.exp (2 * π * I * (6 * τ) / 24) * Complex.exp (2 * π * I * τ / 24) ^ 2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    have he_ne : Complex.exp (2 * π * I * (6 * τ) / 24) *
        Complex.exp (2 * π * I * τ / 24) ^ 2 ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 2 (Complex.exp_ne_zero _))
    rw [mul_pow, mul_pow, hexp_cancel]
    calc eulerProd (q ^ 2) ^ 4 / (eulerProd (q ^ 6) * eulerProd q ^ 2)
        = (Complex.exp (2 * π * I * (6 * τ) / 24) * Complex.exp (2 * π * I * τ / 24) ^ 2) *
            eulerProd (q ^ 2) ^ 4 /
          ((Complex.exp (2 * π * I * (6 * τ) / 24) * Complex.exp (2 * π * I * τ / 24) ^ 2) *
            (eulerProd (q ^ 6) * eulerProd q ^ 2)) := (mul_div_mul_left _ _ he_ne).symm
      _ = _ := by dsimp only [q]; ring
  have hmu_eq :
      (4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 2 + π * I / 3) *
        appellLerchMu (τ - 2 / 3) (-1 / 3) (2 * τ) =
      (4 / 3) * (Complex.exp (-π * I / 3) / eulerProd (q ^ 6)) *
        ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ (2 * n) * q ^ (n ^ 2 + n) /
          (1 - rootOfUnity 3 * q ^ (2 * n + 1)) := by
    rw [appellLerchMu_def, show (-1 / 3 : ℂ) = -(1 / 3 : ℂ) by ring,
      jacobiThetaZwegers_neg (1 / 3) (2 * τ), jacobiThetaZwegers_one_third_two_mul hτ,
      show Complex.exp (12 * π * I * τ) = q ^ 6 by
        dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    have hsum :
        (∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (2 * τ) + 2 * π * I * n * -(1 / 3)) /
          (1 - Complex.exp (2 * π * I * n * (2 * τ) + 2 * π * I * (τ - 2 / 3)))) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ (2 * n) * q ^ (n ^ 2 + n) /
          (1 - rootOfUnity 3 * q ^ (2 * n + 1)) := by
      refine tsum_congr fun n ↦ ?_
      have hnum : Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (2 * τ) + 2 * π * I * n * -(1 / 3)) =
          rootOfUnity 3 ^ (2 * n) * q ^ (n ^ 2 + n) := by
        dsimp only [q]
        rw [rootOfUnity_def, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add,
          show π * I * ((n : ℂ) ^ 2 + n) * (2 * τ) + 2 * π * I * n * -(1 / 3) =
            (((2 * n : ℤ) : ℂ) * (2 * π * I / ((3 : ℕ) : ℂ)) +
              ((n ^ 2 + n : ℤ) : ℂ) * (2 * π * I * τ)) -
              (n : ℂ) * (2 * π * I) by push_cast; ring,
          Complex.exp_sub, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, div_one]
      have hden : Complex.exp (2 * π * I * n * (2 * τ) + 2 * π * I * (τ - 2 / 3)) =
          rootOfUnity 3 * q ^ (2 * n + 1) := by
        dsimp only [q]
        rw [rootOfUnity_def, ← Complex.exp_int_mul, ← Complex.exp_add,
          show 2 * π * I * (n : ℂ) * (2 * τ) + 2 * π * I * (τ - 2 / 3) =
            (2 * π * I / ((3 : ℕ) : ℂ) + ((2 * n + 1 : ℤ) : ℂ) * (2 * π * I * τ)) -
              2 * π * I by push_cast; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      rw [hnum, hden, mul_assoc]
    rw [hsum, ← mul_assoc]
    congr 1
    have hsq3 := sqrt_three_ne_zero
    have hsq3_sq := sqrt_three_sq
    have hE6 := eulerProd_ne_zero hq6
    have he_ne : Complex.exp (π * I * τ / 2) ≠ 0 := Complex.exp_ne_zero _
    have hexp_comb :
        Complex.exp (-π * I * τ / 2 + π * I / 3) * Complex.exp (π * I * (τ - 2 / 3)) =
          Complex.exp (-π * I / 3) * Complex.exp (π * I * τ / 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    calc (4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-π * I * τ / 2 + π * I / 3) *
          (Complex.exp (π * I * (τ - 2 / 3)) /
            -(-(Real.sqrt 3 : ℂ) * Complex.exp (π * I * τ / 2) * eulerProd (q ^ 6)))
        = 4 * (Complex.exp (-π * I * τ / 2 + π * I / 3) * Complex.exp (π * I * (τ - 2 / 3))) /
            ((Real.sqrt 3 : ℂ) ^ 2 * Complex.exp (π * I * τ / 2) * eulerProd (q ^ 6)) := by
            field_simp [hsq3, he_ne, hE6]
      _ = 4 * (Complex.exp (-π * I / 3) * Complex.exp (π * I * τ / 2)) /
            (3 * Complex.exp (π * I * τ / 2) * eulerProd (q ^ 6)) := by
            rw [hexp_comb, hsq3_sq]
      _ = (4 / 3) * (Complex.exp (-π * I / 3) / eulerProd (q ^ 6)) := by
            field_simp [he_ne, hE6]
  rw [hbase, heta, hmu_eq]

/-- Counterexample at $\tau = i$ disproving the unrepaired sign $+4/3$ printed in the
introduction for the second $\omega(q^3)$ identity. -/
theorem new_omega_identity_two_unrepaired_false :
    ¬ (∀ {τ : ℂ}, 0 < τ.im →
      let q := Complex.exp (2 * π * I * τ)
      2 * q ^ 2 * mockThetaOmega (q ^ 3) =
        -2 * I / (Real.sqrt 3 : ℂ) +
          (2 / 3) * (ModularForm.eta (2 * τ) ^ 4 /
            (ModularForm.eta (6 * τ) * ModularForm.eta τ ^ 2)) +
          (4 / 3) * (Complex.exp (-π * I / 3) / eulerProd (q ^ 6)) *
            ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ (2 * n) * q ^ (n ^ 2 + n) /
              (1 - rootOfUnity 3 * q ^ (2 * n + 1))) := by
  intro hall
  have hI : 0 < (I : ℂ).im := by simp
  have hwrong := hall hI
  have htrue := new_omega_identity_two_eta hI
  dsimp only at hwrong htrue
  set q : ℂ := Complex.exp (2 * π * I * I)
  set S : ℂ := ∑' n : ℤ, (-1 : ℂ) ^ n * rootOfUnity 3 ^ (2 * n) * q ^ (n ^ 2 + n) /
    (1 - rootOfUnity 3 * q ^ (2 * n + 1))
  have hq_real : q = ((Real.exp (-2 * π) : ℝ) : ℂ) := by
    dsimp only [q]; rw [ofReal_exp]; congr 1
    calc 2 * π * I * I = 2 * π * I ^ 2 := by ring
      _ = ((-2 * π : ℝ) : ℂ) := by rw [I_sq]; push_cast; ring
  set r : ℝ := Real.exp (-2 * π)
  have hr0 : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 / 10 := exp_neg_two_pi_lt_one_tenth
  have hr1 : r < 1 := by linarith
  have hq_norm : ‖q‖ = r := by rw [hq_real, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one_of_pos (by rw [hq_norm]; exact hr1) (by norm_num)
  have hzero : (8 / 3 : ℂ) * (Complex.exp (-π * I / 3) / eulerProd (q ^ 6)) * S = 0 := by
    linear_combination htrue - hwrong
  have hpref_ne : (8 / 3 : ℂ) * (Complex.exp (-π * I / 3) / eulerProd (q ^ 6)) ≠ 0 :=
    mul_ne_zero (by norm_num) (div_ne_zero (Complex.exp_ne_zero _) (eulerProd_ne_zero hq6))
  have hS0 : S = 0 := (mul_eq_zero.mp hzero).resolve_left hpref_ne
  have hζ_norm : ‖rootOfUnity 3‖ = 1 := by
    rw [rootOfUnity_def,
      show 2 * π * I / ((3 : ℕ) : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let f : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * rootOfUnity 3 ^ (2 * n) * q ^ (n ^ 2 + n) /
    (1 - rootOfUnity 3 * q ^ (2 * n + 1))
  have hbound : ∀ n : ℤ, n ≠ 0 → ‖f n‖ ≤ (1 - r)⁻¹ * r ^ n.natAbs := by
    intro n hn
    dsimp only [f]
    rw [norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      norm_zpow, hζ_norm, one_zpow, one_mul, norm_zpow, hq_norm]
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have h2n1_neg : 2 * n + 1 ≤ -1 := by omega
      have hden_ge : r ^ (2 * n + 1) * (1 - r) ≤ ‖1 - rootOfUnity 3 * q ^ (2 * n + 1)‖ := by
        have h1 : r ^ (2 * n + 1) - 1 ≤ ‖1 - rootOfUnity 3 * q ^ (2 * n + 1)‖ := by
          have hrev := norm_sub_norm_le (rootOfUnity 3 * q ^ (2 * n + 1)) 1
          rw [norm_sub_rev, norm_mul, hζ_norm, one_mul, norm_zpow, hq_norm, norm_one] at hrev
          exact hrev
        have hr_le : 1 ≤ r ^ (2 * n + 1) * r := by
          have hmul : r ^ (2 * n + 1) * r = r ^ (2 * n + 2) := by
            rw [← zpow_add_one₀ hr0.ne']; congr 1; ring
          rw [hmul, ← zpow_zero r]
          exact zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (by omega)
        linarith
      have hden_pos : 0 < r ^ (2 * n + 1) * (1 - r) := mul_pos (zpow_pos hr0 _) (by linarith)
      calc r ^ (n ^ 2 + n) / ‖1 - rootOfUnity 3 * q ^ (2 * n + 1)‖
          ≤ r ^ (n ^ 2 + n) / (r ^ (2 * n + 1) * (1 - r)) :=
            div_le_div_of_nonneg_left (zpow_nonneg hr0.le _) hden_pos hden_ge
        _ = (1 - r)⁻¹ * r ^ (n ^ 2 - n - 1) := by
            rw [div_mul_eq_div_div, ← zpow_sub₀ hr0.ne', div_eq_inv_mul]; congr 2; ring
        _ ≤ (1 - r)⁻¹ * r ^ n.natAbs := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
            rw [← zpow_natCast]
            refine zpow_le_zpow_right_of_le_one₀ hr0 hr1.le ?_
            have habs : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hneg.le
            rw [habs]; nlinarith
    · have hden_ge : 1 - r ≤ ‖1 - rootOfUnity 3 * q ^ (2 * n + 1)‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (rootOfUnity 3 * q ^ (2 * n + 1))
        rw [norm_one, norm_mul, hζ_norm, one_mul, norm_zpow, hq_norm] at h1
        have hle : r ^ (2 * n + 1) ≤ r := by
          conv_rhs => rw [← zpow_one r]
          exact zpow_le_zpow_right_of_le_one₀ hr0 hr1.le (by omega)
        linarith
      calc r ^ (n ^ 2 + n) / ‖1 - rootOfUnity 3 * q ^ (2 * n + 1)‖
          ≤ r ^ (n ^ 2 + n) / (1 - r) :=
            div_le_div_of_nonneg_left (zpow_nonneg hr0.le _) (by linarith) hden_ge
        _ = (1 - r)⁻¹ * r ^ (n ^ 2 + n) := by rw [div_eq_inv_mul]
        _ ≤ (1 - r)⁻¹ * r ^ n.natAbs := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
            rw [← zpow_natCast]
            refine zpow_le_zpow_right_of_le_one₀ hr0 hr1.le ?_
            have habs : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hpos.le
            rw [habs]; nlinarith
  have hlow := (tsum_ne_zero_le_two_mul_geom hr0.le hr1 (inv_nonneg.mpr (by linarith)) hbound).2
  have hf0_ge : (1 + r)⁻¹ ≤ ‖f 0‖ := by
    have hf0_val : f 0 = 1 / (1 - rootOfUnity 3 * q) := by
      dsimp only [f]; norm_num
    rw [hf0_val, norm_div, norm_one, one_div]
    have hle : ‖1 - rootOfUnity 3 * q‖ ≤ 1 + r := by
      calc ‖1 - rootOfUnity 3 * q‖ ≤ ‖(1 : ℂ)‖ + ‖rootOfUnity 3 * q‖ := norm_sub_le _ _
        _ = 1 + r := by rw [norm_one, norm_mul, hζ_norm, one_mul, hq_norm]
    have hpos_den : 0 < ‖1 - rootOfUnity 3 * q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h1 ↦ by
      have hn := congrArg norm h1
      rw [norm_one, norm_mul, hζ_norm, one_mul, hq_norm] at hn; linarith)
    exact inv_anti₀ hpos_den hle
  have hS_norm : ‖S‖ = 0 := by rw [hS0, norm_zero]
  change ‖S‖ ≥ _ at hlow
  rw [hS_norm] at hlow
  have hbad : 2 * (1 - r)⁻¹ * r / (1 - r) < (1 + r)⁻¹ := by
    have h1r : 0 < 1 - r := by linarith
    have h1pr : 0 < 1 + r := by linarith
    rw [div_lt_iff₀ h1r, show 2 * (1 - r)⁻¹ * r = 2 * r / (1 - r) by ring, div_lt_iff₀ h1r,
      show (1 + r)⁻¹ * (1 - r) * (1 - r) = (1 - r) ^ 2 / (1 + r) by ring, lt_div_iff₀ h1pr]
    nlinarith
  linarith

/-! ### 4. Modular $S$-Transformation of $h_0(\tau)$ -/

/-- Modular $S$-transformation of $h_0$: for $\tau \in \mathbb{H}$,
$$
\frac{1}{\sqrt{-i\tau}}\, h_0\!\left(\frac{-1}{\tau}\right) = h_1(\tau).
$$ -/
theorem h0_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    (1 / Complex.sqrt (-I * τ)) * h0 (-1 / τ) = h1 τ := by
  have hτ0 : τ ≠ 0 := fun hz ↦ by simp [hz] at hτ
  have hinv_im : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hτ3 : 0 < (τ / 3).im := by rw [div_ofNat_im]; positivity
  have hτ6 : 0 < (τ / 6).im := by rw [div_ofNat_im]; positivity
  have hsq_ne : Complex.sqrt (-I * τ) ≠ 0 := csqrt_neg_I_mul_ne_zero hτ
  have hsq3 := sqrt_three_ne_zero
  have hsq3_sq := sqrt_three_sq
  have hsq6_sq : ((Real.sqrt 6 : ℂ)) ^ 2 = 6 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have heta_trans :
      (1 / Complex.sqrt (-I * τ)) *
        (ModularForm.eta (3 * (-1 / τ)) ^ 4 /
          (ModularForm.eta (-1 / τ) * ModularForm.eta (6 * (-1 / τ)) ^ 2)) =
      2 * ModularForm.eta (τ / 3) ^ 4 / (3 * ModularForm.eta τ * ModularForm.eta (τ / 6) ^ 2) := by
    have hs3 : Complex.sqrt (-I * (τ / 3)) = Complex.sqrt (-I * τ) / (Real.sqrt 3 : ℂ) := by
      simpa using csqrt_neg_I_mul_div_ofReal (by norm_num : (0 : ℝ) < 3) hτ
    have hs6 : Complex.sqrt (-I * (τ / 6)) = Complex.sqrt (-I * τ) / (Real.sqrt 6 : ℂ) := by
      simpa using csqrt_neg_I_mul_div_ofReal (by norm_num : (0 : ℝ) < 6) hτ
    rw [show 3 * (-1 / τ) = -1 / (τ / 3) by field_simp [hτ0],
      show 6 * (-1 / τ) = -1 / (τ / 6) by field_simp [hτ0],
      dedekindEta_neg_one_div hτ3, dedekindEta_neg_one_div hτ, dedekindEta_neg_one_div hτ6,
      hs3, hs6]
    have hpow4 : (Complex.sqrt (-I * τ) / (Real.sqrt 3 : ℂ)) ^ 4 =
        Complex.sqrt (-I * τ) ^ 4 / 9 := by
      rw [div_pow, show (Real.sqrt 3 : ℂ) ^ 4 = ((Real.sqrt 3 : ℂ) ^ 2) ^ 2 by ring, hsq3_sq]
      norm_num
    have hpow2 : (Complex.sqrt (-I * τ) / (Real.sqrt 6 : ℂ)) ^ 2 =
        Complex.sqrt (-I * τ) ^ 2 / 6 := by
      rw [div_pow, hsq6_sq]
    rw [mul_pow, hpow4, mul_pow, hpow2]
    set s := Complex.sqrt (-I * τ)
    have hs_ne : s ≠ 0 := hsq_ne
    calc (1 / s) * (s ^ 4 / 9 * ModularForm.eta (τ / 3) ^ 4 /
          (s * ModularForm.eta τ * (s ^ 2 / 6 * ModularForm.eta (τ / 6) ^ 2)))
        = (s ^ 4 / s ^ 4) * (2 * ModularForm.eta (τ / 3) ^ 4 /
            (3 * ModularForm.eta τ * ModularForm.eta (τ / 6) ^ 2)) := by ring
      _ = _ := by rw [div_self (pow_ne_zero 4 hs_ne), one_mul]
  have hu_lat : ∀ m l : ℤ, (τ - 4) / 6 ≠ m * (τ / 3) + l := by
    intro m l heq
    have him := congrArg Complex.im heq
    simp only [sub_im, add_im, mul_im, div_ofNat_im, im_ofNat, sub_zero, intCast_re, intCast_im,
      zero_mul, add_zero] at him
    have hmul : (1 : ℝ) = 2 * (m : ℝ) := by nlinarith
    have hint : (1 : ℤ) = 2 * m := by exact_mod_cast hmul
    omega
  have hv_lat : ∀ m l : ℤ, (-1 / 3 : ℂ) ≠ m * (τ / 3) + l := by
    have hreal : ∀ l : ℤ, (-1 / 3 : ℝ) ≠ l := fun l hl ↦ by
      have : (-1 : ℝ) = (3 * l : ℤ) := by push_cast; linarith
      have : (-1 : ℤ) = 3 * l := by exact_mod_cast this
      omega
    simpa using not_int_lattice_of_real_not_int hreal hτ3
  have hmu_trans :
      (1 / Complex.sqrt (-I * τ)) *
        (4 * Complex.exp (-2 * π * I * (-1 / τ) / 6) *
          completedMu (2 * (-1 / τ) + 1 / 2) (-1 / τ) (3 * (-1 / τ))) =
      -(4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-2 * π * I * τ / 24) * Complex.exp (π * I / 3) *
        completedMu ((τ - 4) / 6) (-1 / 3) (τ / 3) := by
    have hcm := completedMu_neg_one_div hτ3 hu_lat hv_lat
    rw [show ((τ - 4) / 6) / (τ / 3) = 2 * (-1 / τ) + 1 / 2 by field_simp [hτ0]; ring,
      show (-1 / 3 : ℂ) / (τ / 3) = -1 / τ by field_simp [hτ0],
      show (-1 : ℂ) / (τ / 3) = 3 * (-1 / τ) by field_simp [hτ0]] at hcm
    have hs3 : Complex.sqrt (-I * (τ / 3)) = Complex.sqrt (-I * τ) / (Real.sqrt 3 : ℂ) := by
      simpa using csqrt_neg_I_mul_div_ofReal (by norm_num : (0 : ℝ) < 3) hτ
    rw [hcm, hs3]
    have hexp_comb :
        Complex.exp (-2 * π * I * (-1 / τ) / 6) *
          Complex.exp (-π * I * ((τ - 4) / 6 - (-1 / 3)) ^ 2 / (τ / 3)) =
        Complex.exp (-2 * π * I * τ / 24) * Complex.exp (π * I / 3) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp [hτ0]; ring
    calc _ = -(4 / (Real.sqrt 3 : ℂ)) * (Complex.sqrt (-I * τ) / Complex.sqrt (-I * τ)) *
            (Complex.exp (-2 * π * I * (-1 / τ) / 6) *
              Complex.exp (-π * I * ((τ - 4) / 6 - (-1 / 3)) ^ 2 / (τ / 3))) *
            completedMu ((τ - 4) / 6) (-1 / 3) (τ / 3) := by ring
      _ = _ := by rw [div_self hsq_ne, mul_one, hexp_comb]; ring
  have hR_eval :
      zwegersR ((τ - 4) / 6 - (-1 / 3)) (τ / 3) =
        Complex.exp (2 * π * I * τ / 24 - π * I / 3) * (1 + 3 * eichlerIntegral g0 τ) := by
    have hR := zwegersR_neg_half_div_two_sub (-(1 / 3 : ℝ)) hτ3
    push_cast at hR
    rw [show -(1 / 3 : ℂ) + 1 / 2 = 1 / 6 by norm_num] at hR
    rw [show (τ - 4) / 6 - (-1 / 3) = -(-(τ / 3) / 2 - -(1 / 3 : ℂ)) by ring,
      zwegersR_neg _ hτ3, hR]
    have hEich : eichlerIntegral (unaryTheta 0 (1 / 6)) (τ / 3) =
        3 * I * eichlerIntegral g0 τ := by
      have hsc := eichlerIntegral_comp_div_three (unaryTheta 0 (1 / 6)) hτ
      have hcongr : eichlerIntegral (fun z ↦ unaryTheta 0 (1 / 6) (z / 3)) τ =
          (I * 3 * (Real.sqrt 3 : ℂ)) * eichlerIntegral g0 τ := by
        rw [← eichlerIntegral_const_mul]
        exact eichlerIntegral_congr_im_pos hτ fun z hz ↦ unaryTheta_zero_one_sixth_div_three hz
      rw [hcongr] at hsc
      have h := congrArg (· / (Real.sqrt 3 : ℂ)) hsc
      field_simp [hsq3] at h ⊢
      linear_combination -h
    rw [hEich]
    have hexp1 : Complex.exp (π * I * (τ / 3) / 4 + π * I * -(1 / 3 : ℂ)) =
        Complex.exp (2 * π * I * τ / 24 - π * I / 3) := by congr 1; ring
    have hexp2 : Complex.exp (π * I * (τ / 3) / 4 + π * I * (1 / 6 : ℂ)) =
        I * Complex.exp (2 * π * I * τ / 24 - π * I / 3) := by
      rw [show I * Complex.exp (2 * π * I * τ / 24 - π * I / 3) =
        Complex.exp (π * I / 2) * Complex.exp (2 * π * I * τ / 24 - π * I / 3) by
          rw [exp_pi_I_div_two],
        ← Complex.exp_add]
      congr 1; ring
    rw [hexp1, hexp2]
    linear_combination -(3 * Complex.exp (2 * π * I * τ / 24 - π * I / 3) *
      eichlerIntegral g0 τ) * I_sq
  rw [h0_eq_eta_add_completedMu hinv_im, mul_add, heta_trans, hmu_trans, completedMu_def, hR_eval,
    h1_def, F1_def, G1_def, new_omega_identity_two_mu hτ]
  have hexp_cancel :
      Complex.exp (-2 * π * I * τ / 24) * Complex.exp (π * I / 3) *
        Complex.exp (2 * π * I * τ / 24 - π * I / 3) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add,
      show -2 * π * I * τ / 24 + π * I / 3 + (2 * π * I * τ / 24 - π * I / 3) = 0 by ring,
      Complex.exp_zero]
  have hcorr :
      -(4 / (Real.sqrt 3 : ℂ)) * Complex.exp (-2 * π * I * τ / 24) * Complex.exp (π * I / 3) *
        (I / 2 * (Complex.exp (2 * π * I * τ / 24 - π * I / 3) *
          (1 + 3 * eichlerIntegral g0 τ))) =
      -(2 * I / (Real.sqrt 3 : ℂ)) - 2 * I * (Real.sqrt 3 : ℂ) * eichlerIntegral g0 τ := by
    calc _ = -(2 * I / (Real.sqrt 3 : ℂ)) *
            (Complex.exp (-2 * π * I * τ / 24) * Complex.exp (π * I / 3) *
              Complex.exp (2 * π * I * τ / 24 - π * I / 3)) *
            (1 + 3 * eichlerIntegral g0 τ) := by ring
      _ = -(2 * I / (Real.sqrt 3 : ℂ)) * (1 + 3 * eichlerIntegral g0 τ) := by
            rw [hexp_cancel, mul_one]
      _ = -(2 * I / (Real.sqrt 3 : ℂ)) - 2 * I * (Real.sqrt 3 : ℂ) * eichlerIntegral g0 τ := by
            field_simp [hsq3]; rw [hsq3_sq]; ring
  linear_combination hcorr

end Papers.arxiv_2510_21157
