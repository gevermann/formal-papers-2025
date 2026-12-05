module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On a BBP-type formula for
   $\pi^2$ in the golden ratio base", arXiv:2508.03743 (v1), https://arxiv.org/abs/2508.03743.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03743.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.Fin

/-!
# Golden-Ratio BBP-Type Formula for $\pi^2$

Formalization of Section 3 (Lemma 2, Figure `fig:geom_id`, Lemma 3, Table `tab:cos_vals`,
Theorem 1, and Remark) of Benoit Cloitre, *On a BBP-type formula for $\pi^2$ in the golden
ratio base*, `arXiv:2508.03743v1`.

## Main declarations

* `Papers.arxiv_2508_03743.one_sub_keyPentagonPoint`,
  `Papers.arxiv_2508_03743.norm_one_sub_keyPentagonPoint`, and
  `Papers.arxiv_2508_03743.arg_one_sub_keyPentagonPoint`: the geometric pentagon identity
  $1 - \phi^{-1} e^{2\pi i / 5} = e^{-i\pi/5}$ and its modulus and argument (Lemma 2 and
  Figure `fig:geom_id`).
* `Papers.arxiv_2508_03743.tsum_cos_two_pi_mul_div_five_div_goldenRatio_pow_mul_sq`:
  dilogarithmic evaluation $\sum_{k=0}^\infty \frac{\cos(2\pi(k+1)/5)}{\phi^{k+1}(k+1)^2} =
  \frac{\pi^2}{100}$ via Landen's identity and Clausen's cosine series (Lemma 3).
* `Papers.arxiv_2508_03743.cos_two_pi_mul_five_residues`: exact values of $\cos(2\pi r / 5)$
  for $r \in \{1, 2, 3, 4, 5\}$ (Table `tab:cos_vals`).
* `Papers.arxiv_2508_03743.bbpPiSqTerm` and `Papers.arxiv_2508_03743.bbp_formula_pi_sq`:
  five-dissection proof of the golden-ratio BBP-type formula for $\pi^2 / 50$ (Theorem 1).
* `Papers.arxiv_2508_03743.bbp_fifth_term_eq_polylog_two`: identification of the $r = 5$
  subseries with $\frac{2}{25}\mathrm{Li}_2(\phi^{-5})$ (Remark).

## Source correspondence

* Section 1, Theorem 1, Eq. `(eq:bbp_formula_main)`, and Section 3 (`lem:geom_id`,
  `fig:geom_id`, `eq:cos_sum`, `tab:cos_vals`, and Remark) of `BBP_golden_V19.tex`
  (`arXiv:2508.03743v1`).
-/

public section

namespace Papers.arxiv_2508_03743

open Complex Real TauCeti.Polylog

noncomputable section

/-! ### Lemma 2 and geometric interpretation (`fig:geom_id`) -/

private lemma keyPentagonPoint_eq_ofReal_mul_exp :
    keyPentagonPoint =
      ((Real.goldenRatio⁻¹ : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
  rw [keyPentagonPoint_def]
  push_cast
  ring_nf

private lemma keyPentagonPoint_re :
    keyPentagonPoint.re = Real.goldenRatio⁻¹ * Real.cos (2 * Real.pi / 5) := by
  rw [keyPentagonPoint_eq_ofReal_mul_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma keyPentagonPoint_im :
    keyPentagonPoint.im = Real.goldenRatio⁻¹ * Real.sin (2 * Real.pi / 5) := by
  rw [keyPentagonPoint_eq_ofReal_mul_exp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private lemma one_sub_inv_goldenRatio_mul_cos_two_pi_div_five :
    1 - Real.goldenRatio⁻¹ * Real.cos (2 * Real.pi / 5) = Real.goldenRatio / 2 := by
  rw [cos_two_pi_div_five]
  have hphi : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  generalize Real.goldenRatio = φ at hphi hsq ⊢
  field_simp [hphi]
  linear_combination (1 - φ) * hsq

private lemma inv_goldenRatio_mul_sin_two_pi_div_five :
    Real.goldenRatio⁻¹ * Real.sin (2 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
  have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h2, Real.sin_two_mul, cos_pi_div_five]
  have hphi : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  generalize Real.goldenRatio = φ at hphi ⊢
  field_simp [hphi]

/-- Lemma 2 (`lem:geom_id`): $1 - z = e^{-i\pi/5}$ for $z = \phi^{-1} e^{2\pi i / 5}$. -/
theorem one_sub_keyPentagonPoint :
    1 - keyPentagonPoint = Complex.exp (-((Real.pi : ℂ) * Complex.I / 5)) := by
  have hexp : -((Real.pi : ℂ) * Complex.I / 5) = ((-Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp]
  apply Complex.ext
  · rw [Complex.sub_re, Complex.one_re, keyPentagonPoint_re,
      one_sub_inv_goldenRatio_mul_cos_two_pi_div_five, Complex.exp_ofReal_mul_I_re]
    have hneg : -Real.pi / 5 = -(Real.pi / 5) := by ring
    rw [hneg, Real.cos_neg, cos_pi_div_five]
  · rw [Complex.sub_im, Complex.one_im, keyPentagonPoint_im,
      inv_goldenRatio_mul_sin_two_pi_div_five, Complex.exp_ofReal_mul_I_im]
    have hneg : -Real.pi / 5 = -(Real.pi / 5) := by ring
    rw [hneg, Real.sin_neg]
    ring

/-- The vector from $z = \phi^{-1} e^{2\pi i / 5}$ to $1$ has unit length (`fig:geom_id`). -/
theorem norm_one_sub_keyPentagonPoint : ‖1 - keyPentagonPoint‖ = 1 := by
  have hexp : -((Real.pi : ℂ) * Complex.I / 5) = ((-Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [one_sub_keyPentagonPoint, hexp, Complex.norm_exp_ofReal_mul_I]

/-- The vector from $z = \phi^{-1} e^{2\pi i / 5}$ to $1$ makes angle $-\pi/5$ with the
positive real axis (`fig:geom_id`). -/
theorem arg_one_sub_keyPentagonPoint : Complex.arg (1 - keyPentagonPoint) = -Real.pi / 5 := by
  have hexp : -((Real.pi : ℂ) * Complex.I / 5) = ((-Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [one_sub_keyPentagonPoint, hexp, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
  simp only [Set.mem_Ioc]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-! ### Lemma 3 (`eq:cos_sum`) via Landen's identity and Clausen's cosine series -/

private lemma norm_keyPentagonPoint : ‖keyPentagonPoint‖ = Real.goldenRatio⁻¹ := by
  rw [keyPentagonPoint_eq_ofReal_mul_exp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 Real.goldenRatio_pos)]

private lemma keyPentagonPoint_norm_le_one : ‖keyPentagonPoint‖ ≤ 1 := by
  rw [norm_keyPentagonPoint]
  exact inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le

private lemma keyPentagonPoint_mem_slitPlane : keyPentagonPoint ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [keyPentagonPoint_re, cos_two_pi_div_five]
  have hphi : 0 < Real.goldenRatio := Real.goldenRatio_pos
  positivity

private lemma one_sub_keyPentagonPoint_mem_slitPlane :
    1 - keyPentagonPoint ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [Complex.sub_re, Complex.one_re, keyPentagonPoint_re,
    one_sub_inv_goldenRatio_mul_cos_two_pi_div_five]
  linarith [Real.goldenRatio_pos]

private lemma conj_keyPentagonPoint_mem_slitPlane :
    starRingEnd ℂ keyPentagonPoint ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [Complex.conj_re, keyPentagonPoint_re, cos_two_pi_div_five]
  have hphi : 0 < Real.goldenRatio := Real.goldenRatio_pos
  positivity

private lemma one_sub_conj_keyPentagonPoint_mem_slitPlane :
    1 - starRingEnd ℂ keyPentagonPoint ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [Complex.sub_re, Complex.one_re, Complex.conj_re, keyPentagonPoint_re,
    one_sub_inv_goldenRatio_mul_cos_two_pi_div_five]
  linarith [Real.goldenRatio_pos]

private lemma one_sub_conj_keyPentagonPoint :
    1 - starRingEnd ℂ keyPentagonPoint = Complex.exp ((Real.pi : ℂ) * Complex.I / 5) := by
  have h1 : 1 - starRingEnd ℂ keyPentagonPoint = starRingEnd ℂ (1 - keyPentagonPoint) := by
    simp
  rw [h1, one_sub_keyPentagonPoint, ← Complex.exp_conj]
  congr 1
  simp [div_eq_mul_inv, map_ofNat]

private lemma summable_inv_nat_add_one_sq :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
  have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) := by
    simp [Real.summable_nat_pow_inv]
  rw [← summable_nat_add_iff 1] at hbase
  simp only [Nat.cast_add, Nat.cast_one] at hbase
  exact hbase

private lemma summable_unitCircle_dilogarithm {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Summable (fun k : ℕ ↦ w ^ (k + 1) / ((k + 1 : ℂ) ^ 2)) := by
  refine Summable.of_norm_bounded summable_inv_nat_add_one_sq (fun k ↦ ?_)
  rw [norm_div, norm_pow, norm_pow]
  have hnorm_k : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    exact_mod_cast Complex.norm_natCast (k + 1)
  rw [hnorm_k]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg w) hw) (by positivity)

private lemma summable_cos_goldenRatio_series :
    Summable (fun k : ℕ ↦
      Real.cos (2 * Real.pi * (k + 1 : ℝ) / 5) /
        (Real.goldenRatio ^ (k + 1) * ((k + 1 : ℝ) ^ 2))) := by
  refine Summable.of_norm_bounded summable_inv_nat_add_one_sq (fun k ↦ ?_)
  have hphi0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hden_pos : 0 < Real.goldenRatio ^ (k + 1) * ((k + 1 : ℝ) ^ 2) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  have hcos : |Real.cos (2 * Real.pi * (k + 1 : ℝ) / 5)| ≤ 1 := Real.abs_cos_le_one _
  have hphi : (1 : ℝ) ≤ Real.goldenRatio ^ (k + 1) :=
    one_le_pow₀ Real.one_lt_goldenRatio.le
  have hden : (k + 1 : ℝ) ^ 2 ≤ Real.goldenRatio ^ (k + 1) * ((k + 1 : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (k + 1 : ℝ)]
  calc
    |Real.cos (2 * Real.pi * (k + 1 : ℝ) / 5)| /
        (Real.goldenRatio ^ (k + 1) * ((k + 1 : ℝ) ^ 2)) ≤
      1 / (Real.goldenRatio ^ (k + 1) * ((k + 1 : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_right hcos hden_pos.le
    _ ≤ 1 / ((k + 1 : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hden

private lemma keyPentagonPoint_pow_add_conj (k : ℕ) :
    keyPentagonPoint ^ (k + 1) + (starRingEnd ℂ keyPentagonPoint) ^ (k + 1) =
      ((2 * (Real.cos (2 * Real.pi * (k + 1 : ℝ) / 5) / Real.goldenRatio ^ (k + 1)) : ℝ) :
        ℂ) := by
  have hpow : keyPentagonPoint ^ (k + 1) =
      (((Real.goldenRatio ^ (k + 1))⁻¹ : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (k + 1 : ℝ) / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [keyPentagonPoint_eq_ofReal_mul_exp, mul_pow, ← Complex.exp_nat_mul]
    congr 1
    · generalize Real.goldenRatio = φ
      push_cast
      ring
    · congr 1
      push_cast
      ring
  have hconj : (starRingEnd ℂ keyPentagonPoint) ^ (k + 1) =
      starRingEnd ℂ (keyPentagonPoint ^ (k + 1)) :=
    (map_pow (starRingEnd ℂ) keyPentagonPoint (k + 1)).symm
  rw [hconj, Complex.add_conj, hpow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  generalize Real.goldenRatio = φ
  push_cast
  ring

private lemma two_mul_cos_series_eq_polylog_add_conj :
    ((2 * ∑' k : ℕ,
        Real.cos (2 * Real.pi * (k + 1 : ℝ) / 5) /
          (Real.goldenRatio ^ (k + 1) * ((k + 1 : ℝ) ^ 2)) : ℝ) : ℂ) =
      polylog 2 keyPentagonPoint + polylog 2 (starRingEnd ℂ keyPentagonPoint) := by
  have hnorm1 : ‖keyPentagonPoint‖ ≤ 1 := keyPentagonPoint_norm_le_one
  have hnorm2 : ‖starRingEnd ℂ keyPentagonPoint‖ ≤ 1 := by
    rw [Complex.norm_conj]
    exact hnorm1
  rw [polylog_two_eq_tsum_of_norm_le_one hnorm1, polylog_two_eq_tsum_of_norm_le_one hnorm2,
    ← (summable_unitCircle_dilogarithm hnorm1).tsum_add
      (summable_unitCircle_dilogarithm hnorm2)]
  have hterm :
      (fun k : ℕ ↦
        keyPentagonPoint ^ (k + 1) / ((k + 1 : ℂ) ^ 2) +
          (starRingEnd ℂ keyPentagonPoint) ^ (k + 1) / ((k + 1 : ℂ) ^ 2)) =
      (fun k : ℕ ↦
        ((2 * (Real.cos (2 * Real.pi * (k + 1 : ℝ) / 5) /
          (Real.goldenRatio ^ (k + 1) * ((k + 1 : ℝ) ^ 2))) : ℝ) : ℂ)) := by
    ext k
    rw [← add_div, keyPentagonPoint_pow_add_conj]
    have hcast : ((k + 1 : ℂ) ^ 2) = ((((k + 1 : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_div]
    congr 1
    rw [mul_div_assoc, div_div]
  rw [hterm, ← Complex.ofReal_tsum, ← tsum_mul_left]

private lemma polylog_exp_pi_div_five_sum :
    polylog 2 (Complex.exp (-((Real.pi : ℂ) * Complex.I / 5))) +
      polylog 2 (Complex.exp ((Real.pi : ℂ) * Complex.I / 5)) =
      ((23 * Real.pi ^ 2 / 150 : ℝ) : ℂ) := by
  have hw1 : Complex.exp (-((Real.pi : ℂ) * Complex.I / 5)) =
      Complex.exp (((-Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring_nf
  have hw2 : Complex.exp ((Real.pi : ℂ) * Complex.I / 5) =
      Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring_nf
  have hnorm1 : ‖Complex.exp (-((Real.pi : ℂ) * Complex.I / 5))‖ ≤ 1 := by
    rw [hw1, Complex.norm_exp_ofReal_mul_I]
  have hnorm2 : ‖Complex.exp ((Real.pi : ℂ) * Complex.I / 5)‖ ≤ 1 := by
    rw [hw2, Complex.norm_exp_ofReal_mul_I]
  rw [polylog_two_eq_tsum_of_norm_le_one hnorm1, polylog_two_eq_tsum_of_norm_le_one hnorm2,
    ← (summable_unitCircle_dilogarithm hnorm1).tsum_add
      (summable_unitCircle_dilogarithm hnorm2)]
  have hterm :
      (fun k : ℕ ↦
        (Complex.exp (-((Real.pi : ℂ) * Complex.I / 5))) ^ (k + 1) / ((k + 1 : ℂ) ^ 2) +
          (Complex.exp ((Real.pi : ℂ) * Complex.I / 5)) ^ (k + 1) / ((k + 1 : ℂ) ^ 2)) =
      (fun k : ℕ ↦
        ((2 * (Real.cos ((k + 1 : ℝ) * (Real.pi / 5)) / ((k + 1 : ℝ) ^ 2)) : ℝ) : ℂ)) := by
    ext k
    rw [hw1, hw2, ← add_div, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have ha1 : (k + 1 : ℕ) * (((-Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
        (-((((k + 1 : ℝ) * (Real.pi / 5)) : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    have ha2 : (k + 1 : ℕ) * (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
        ((((k + 1 : ℝ) * (Real.pi / 5)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [ha1, ha2, add_comm, ← Complex.two_cos]
    push_cast
    ring
  rw [hterm, ← Complex.ofReal_tsum]
  congr 1
  rw [tsum_mul_left, clausen_cos_series]
  · rw [abs_of_pos (by linarith [Real.pi_pos])]
    ring
  · rw [abs_of_pos (by linarith [Real.pi_pos])]
    linarith [Real.pi_pos]

private lemma log_keyPentagonPoint_mul_log_one_sub_sum :
    Complex.log keyPentagonPoint * Complex.log (1 - keyPentagonPoint) +
      Complex.log (starRingEnd ℂ keyPentagonPoint) *
        Complex.log (1 - starRingEnd ℂ keyPentagonPoint) =
      ((4 * Real.pi ^ 2 / 25 : ℝ) : ℂ) := by
  have hz : keyPentagonPoint =
      Complex.exp ((-Real.log Real.goldenRatio : ℂ) +
        ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [keyPentagonPoint_eq_ofReal_mul_exp, Complex.exp_add, Complex.exp_neg,
      ← Complex.ofReal_exp, Real.exp_log Real.goldenRatio_pos, Complex.ofReal_inv]
  have hzbar : starRingEnd ℂ keyPentagonPoint =
      Complex.exp ((-Real.log Real.goldenRatio : ℂ) +
        ((-2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [hz, ← Complex.exp_conj]
    congr 1
    simp [div_eq_mul_inv, map_ofNat]
  have h1z : 1 - keyPentagonPoint =
      Complex.exp (((-Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [one_sub_keyPentagonPoint]
    push_cast
    ring_nf
  have h1zbar : 1 - starRingEnd ℂ keyPentagonPoint =
      Complex.exp (((Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [one_sub_conj_keyPentagonPoint]
    push_cast
    ring_nf
  have hlogz : Complex.log keyPentagonPoint =
      (-Real.log Real.goldenRatio : ℂ) + ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    rw [hz, Complex.log_exp] <;> simp <;> linarith [Real.pi_pos]
  have hlogzbar : Complex.log (starRingEnd ℂ keyPentagonPoint) =
      (-Real.log Real.goldenRatio : ℂ) + ((-2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    rw [hzbar, Complex.log_exp] <;> simp <;> linarith [Real.pi_pos]
  have hlog1z : Complex.log (1 - keyPentagonPoint) =
      ((-Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    rw [h1z, Complex.log_exp] <;> simp <;> linarith [Real.pi_pos]
  have hlog1zbar : Complex.log (1 - starRingEnd ℂ keyPentagonPoint) =
      ((Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    rw [h1zbar, Complex.log_exp] <;> simp <;> linarith [Real.pi_pos]
  rw [hlogz, hlogzbar, hlog1z, hlog1zbar]
  push_cast
  linear_combination -(4 * (Real.pi : ℂ) ^ 2 / 25) * Complex.I_sq

/-- Lemma 3 (`eq:cos_sum`):
$\sum_{k=0}^{\infty} \frac{\cos(2\pi(k+1)/5)}{\phi^{k+1}(k+1)^2} = \frac{\pi^2}{100}$. -/
theorem tsum_cos_two_pi_mul_div_five_div_goldenRatio_pow_mul_sq :
    (∑' k : ℕ, Real.cos (2 * Real.pi * (k + 1 : ℝ) / 5) /
      (Real.goldenRatio ^ (k + 1) * ((k + 1 : ℝ) ^ 2))) = Real.pi ^ 2 / 100 := by
  have hlanden1 := dilogarithm_landen keyPentagonPoint_mem_slitPlane
    one_sub_keyPentagonPoint_mem_slitPlane
  have hlanden2 := dilogarithm_landen conj_keyPentagonPoint_mem_slitPlane
    one_sub_conj_keyPentagonPoint_mem_slitPlane
  have hsum :
      polylog 2 keyPentagonPoint + polylog 2 (starRingEnd ℂ keyPentagonPoint) =
        ((Real.pi ^ 2 / 50 : ℝ) : ℂ) := by
    have hcomb :
        polylog 2 keyPentagonPoint + polylog 2 (starRingEnd ℂ keyPentagonPoint) =
          ((Real.pi ^ 2 / 3 : ℝ) : ℂ) -
            (polylog 2 (Complex.exp (-((Real.pi : ℂ) * Complex.I / 5))) +
              polylog 2 (Complex.exp ((Real.pi : ℂ) * Complex.I / 5))) -
            (Complex.log keyPentagonPoint * Complex.log (1 - keyPentagonPoint) +
              Complex.log (starRingEnd ℂ keyPentagonPoint) *
                Complex.log (1 - starRingEnd ℂ keyPentagonPoint)) := by
      rw [← one_sub_keyPentagonPoint, ← one_sub_conj_keyPentagonPoint]
      push_cast at hlanden1 hlanden2 ⊢
      linear_combination hlanden1 + hlanden2
    rw [hcomb, polylog_exp_pi_div_five_sum, log_keyPentagonPoint_mul_log_one_sub_sum]
    push_cast
    ring
  have h2S :
      ((2 * ∑' k : ℕ, Real.cos (2 * Real.pi * (k + 1 : ℝ) / 5) /
        (Real.goldenRatio ^ (k + 1) * ((k + 1 : ℝ) ^ 2)) : ℝ) : ℂ) =
        ((Real.pi ^ 2 / 50 : ℝ) : ℂ) :=
    two_mul_cos_series_eq_polylog_add_conj.trans hsum
  have hreal := Complex.ofReal_injective h2S
  linarith

/-! ### Table `tab:cos_vals`, Theorem 1 (`eq:bbp_formula_main`), and Remark -/

/-- Table 1 (`tab:cos_vals`): values of $\cos(2\pi r / 5)$ for $r \in \{1, 2, 3, 4, 5\}$. -/
theorem cos_two_pi_mul_five_residues :
    Real.cos (2 * Real.pi * 1 / 5) = Real.goldenRatio⁻¹ / 2 ∧
      Real.cos (2 * Real.pi * 2 / 5) = -Real.goldenRatio / 2 ∧
      Real.cos (2 * Real.pi * 3 / 5) = -Real.goldenRatio / 2 ∧
      Real.cos (2 * Real.pi * 4 / 5) = Real.goldenRatio⁻¹ / 2 ∧
      Real.cos (2 * Real.pi * 5 / 5) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 2 * Real.pi * 1 / 5 = 2 * Real.pi / 5 := by ring
    rw [h1, cos_two_pi_div_five]
    generalize Real.goldenRatio = φ
    ring
  · have h2 : 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 := by ring
    rw [h2, Real.cos_pi_sub, cos_pi_div_five]
    generalize Real.goldenRatio = φ
    ring
  · have h3 : 2 * Real.pi * 3 / 5 = Real.pi / 5 + Real.pi := by ring
    rw [h3, Real.cos_add_pi, cos_pi_div_five]
    generalize Real.goldenRatio = φ
    ring
  · have h4 : 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
    rw [h4, Real.cos_two_pi_sub, cos_two_pi_div_five]
    generalize Real.goldenRatio = φ
    ring
  · have h5 : 2 * Real.pi * 5 / 5 = 2 * Real.pi := by ring
    rw [h5, Real.cos_two_pi]

/-- The $k$-th summand in the golden-ratio BBP-type series for $\pi^2$
(`eq:bbp_formula_main`). -/
@[expose] def bbpPiSqTerm (k : ℕ) : ℝ :=
  (Real.goldenRatio ^ (5 * k))⁻¹ *
    ((Real.goldenRatio ^ 2)⁻¹ / ((5 * k + 1 : ℝ) ^ 2) -
      Real.goldenRatio⁻¹ / ((5 * k + 2 : ℝ) ^ 2) -
      (Real.goldenRatio ^ 2)⁻¹ / ((5 * k + 3 : ℝ) ^ 2) +
      (Real.goldenRatio ^ 5)⁻¹ / ((5 * k + 4 : ℝ) ^ 2) +
      2 * (Real.goldenRatio ^ 5)⁻¹ / ((5 * k + 5 : ℝ) ^ 2))

@[simp]
theorem bbpPiSqTerm_def (k : ℕ) :
    bbpPiSqTerm k =
      (Real.goldenRatio ^ (5 * k))⁻¹ *
        ((Real.goldenRatio ^ 2)⁻¹ / ((5 * k + 1 : ℝ) ^ 2) -
          Real.goldenRatio⁻¹ / ((5 * k + 2 : ℝ) ^ 2) -
          (Real.goldenRatio ^ 2)⁻¹ / ((5 * k + 3 : ℝ) ^ 2) +
          (Real.goldenRatio ^ 5)⁻¹ / ((5 * k + 4 : ℝ) ^ 2) +
          2 * (Real.goldenRatio ^ 5)⁻¹ / ((5 * k + 5 : ℝ) ^ 2)) :=
  rfl

private def modFiveEquiv : ℕ × Fin 5 ≃ ℕ where
  toFun p := 5 * p.1 + p.2.1
  invFun k := (k / 5, ⟨k % 5, Nat.mod_lt k (by decide)⟩)
  left_inv p := by
    ext
    · simp [Nat.mul_add_div (by decide : 0 < 5), Nat.div_eq_of_lt p.2.2]
    · simp [Nat.mod_eq_of_lt p.2.2]
  right_inv k := Nat.div_add_mod k 5

private lemma cos_two_pi_five_dissection_shift (j r : ℕ) :
    Real.cos (2 * Real.pi * ((5 * j + r : ℕ) : ℝ) / 5) =
      Real.cos (2 * Real.pi * (r : ℝ) / 5) := by
  have harg : 2 * Real.pi * ((5 * j + r : ℕ) : ℝ) / 5 =
      2 * Real.pi * (r : ℝ) / 5 + (j : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

private lemma inner_five_dissection (j : ℕ) :
    (∑ m : Fin 5,
      Real.cos (2 * Real.pi * ((5 * j + m.1 : ℕ) + 1 : ℝ) / 5) /
        (Real.goldenRatio ^ ((5 * j + m.1) + 1) * (((5 * j + m.1 : ℕ) + 1 : ℝ) ^ 2))) =
      (1 / 2 : ℝ) * bbpPiSqTerm j := by
  rcases cos_two_pi_mul_five_residues with ⟨hc1, hc2, hc3, hc4, hc5⟩
  rw [Fin.sum_univ_five]
  have h0 : 2 * Real.pi * ((5 * j + 0 : ℕ) + 1 : ℝ) / 5 =
      2 * Real.pi * ((5 * j + 1 : ℕ) : ℝ) / 5 := by push_cast; ring
  have h1 : 2 * Real.pi * ((5 * j + 1 : ℕ) + 1 : ℝ) / 5 =
      2 * Real.pi * ((5 * j + 2 : ℕ) : ℝ) / 5 := by push_cast; ring
  have h2 : 2 * Real.pi * ((5 * j + 2 : ℕ) + 1 : ℝ) / 5 =
      2 * Real.pi * ((5 * j + 3 : ℕ) : ℝ) / 5 := by push_cast; ring
  have h3 : 2 * Real.pi * ((5 * j + 3 : ℕ) + 1 : ℝ) / 5 =
      2 * Real.pi * ((5 * j + 4 : ℕ) : ℝ) / 5 := by push_cast; ring
  have h4 : 2 * Real.pi * ((5 * j + 4 : ℕ) + 1 : ℝ) / 5 =
      2 * Real.pi * ((5 * j + 5 : ℕ) : ℝ) / 5 := by push_cast; ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  change Real.cos (2 * Real.pi * ((5 * j + 0 : ℕ) + 1 : ℝ) / 5) /
        (Real.goldenRatio ^ ((5 * j + 0) + 1) * (((5 * j + 0 : ℕ) + 1 : ℝ) ^ 2)) +
      Real.cos (2 * Real.pi * ((5 * j + 1 : ℕ) + 1 : ℝ) / 5) /
        (Real.goldenRatio ^ ((5 * j + 1) + 1) * (((5 * j + 1 : ℕ) + 1 : ℝ) ^ 2)) +
      Real.cos (2 * Real.pi * ((5 * j + 2 : ℕ) + 1 : ℝ) / 5) /
        (Real.goldenRatio ^ ((5 * j + 2) + 1) * (((5 * j + 2 : ℕ) + 1 : ℝ) ^ 2)) +
      Real.cos (2 * Real.pi * ((5 * j + 3 : ℕ) + 1 : ℝ) / 5) /
        (Real.goldenRatio ^ ((5 * j + 3) + 1) * (((5 * j + 3 : ℕ) + 1 : ℝ) ^ 2)) +
      Real.cos (2 * Real.pi * ((5 * j + 4 : ℕ) + 1 : ℝ) / 5) /
        (Real.goldenRatio ^ ((5 * j + 4) + 1) * (((5 * j + 4 : ℕ) + 1 : ℝ) ^ 2)) =
    (1 / 2 : ℝ) * bbpPiSqTerm j
  rw [h0, cos_two_pi_five_dissection_shift, Nat.cast_one, hc1,
    h1, cos_two_pi_five_dissection_shift, Nat.cast_ofNat, hc2,
    h2, cos_two_pi_five_dissection_shift, Nat.cast_ofNat, hc3,
    h3, cos_two_pi_five_dissection_shift, Nat.cast_ofNat, hc4,
    h4, cos_two_pi_five_dissection_shift, Nat.cast_ofNat, hc5,
    bbpPiSqTerm_def]
  push_cast
  have hphi : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  generalize Real.goldenRatio = φ at hphi ⊢
  field_simp [hphi]
  ring

/-- Theorem 1 (`eq:bbp_formula_main`): BBP-type formula for $\pi^2$ in the golden ratio base:
$$\frac{\pi^2}{50} = \sum_{k=0}^{\infty} \frac{1}{\phi^{5k}} \left(
  \frac{\phi^{-2}}{(5k+1)^2} - \frac{\phi^{-1}}{(5k+2)^2} - \frac{\phi^{-2}}{(5k+3)^2} +
  \frac{\phi^{-5}}{(5k+4)^2} + \frac{2\phi^{-5}}{(5k+5)^2} \right).$$ -/
theorem bbp_formula_pi_sq :
    (∑' k : ℕ, bbpPiSqTerm k) = Real.pi ^ 2 / 50 := by
  have hsum_comp :
      Summable (fun p : ℕ × Fin 5 ↦
        Real.cos (2 * Real.pi * ((5 * p.1 + p.2.1 : ℕ) + 1 : ℝ) / 5) /
          (Real.goldenRatio ^ ((5 * p.1 + p.2.1) + 1) *
            (((5 * p.1 + p.2.1 : ℕ) + 1 : ℝ) ^ 2))) :=
    modFiveEquiv.summable_iff.mpr summable_cos_goldenRatio_series
  have hdissect :
      (∑' k : ℕ, Real.cos (2 * Real.pi * (k + 1 : ℝ) / 5) /
        (Real.goldenRatio ^ (k + 1) * ((k + 1 : ℝ) ^ 2))) =
        (1 / 2 : ℝ) * ∑' j : ℕ, bbpPiSqTerm j := by
    rw [← modFiveEquiv.tsum_eq]
    change ∑' p : ℕ × Fin 5,
      Real.cos (2 * Real.pi * ((5 * p.1 + p.2.1 : ℕ) + 1 : ℝ) / 5) /
        (Real.goldenRatio ^ ((5 * p.1 + p.2.1) + 1) *
          (((5 * p.1 + p.2.1 : ℕ) + 1 : ℝ) ^ 2)) =
      (1 / 2 : ℝ) * ∑' j : ℕ, bbpPiSqTerm j
    rw [hsum_comp.tsum_prod]
    simp_rw [tsum_fintype, inner_five_dissection, tsum_mul_left]
  rw [tsum_cos_two_pi_mul_div_five_div_goldenRatio_pow_mul_sq] at hdissect
  linarith

/-- Remark: the $r = 5$ subseries of the golden-ratio BBP-type formula for $\pi^2$ equals
$\frac{2}{25}\mathrm{Li}_2(\phi^{-5})$. -/
theorem bbp_fifth_term_eq_polylog_two :
    (∑' j : ℕ, 2 * (Real.goldenRatio ^ 5)⁻¹ /
      (Real.goldenRatio ^ (5 * j) * ((5 * j + 5 : ℝ) ^ 2))) =
      (2 / 25 : ℝ) *
        (TauCeti.Polylog.polylog 2 (((Real.goldenRatio ^ 5)⁻¹ : ℝ) : ℂ)).re := by
  have hnorm : ‖(((Real.goldenRatio ^ 5)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    have hphi0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ Real.one_lt_goldenRatio.le)
  rw [polylog_two_eq_tsum_of_norm_le_one hnorm]
  have hpoly_re :
      (∑' j : ℕ, (((Real.goldenRatio ^ 5)⁻¹ : ℝ) : ℂ) ^ (j + 1) / ((j + 1 : ℂ) ^ 2)).re =
        ∑' j : ℕ, ((Real.goldenRatio ^ 5)⁻¹) ^ (j + 1) / ((j + 1 : ℝ) ^ 2) := by
    have hcast :
        (fun j : ℕ ↦ (((Real.goldenRatio ^ 5)⁻¹ : ℝ) : ℂ) ^ (j + 1) / ((j + 1 : ℂ) ^ 2)) =
        (fun j : ℕ ↦
          ((((Real.goldenRatio ^ 5)⁻¹) ^ (j + 1) / ((j + 1 : ℝ) ^ 2) : ℝ) : ℂ)) := by
      ext j
      push_cast
      rfl
    rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hpoly_re, ← tsum_mul_left]
  congr 1
  ext j
  have hpow : Real.goldenRatio ^ (5 * j) = (Real.goldenRatio ^ 5) ^ j := by rw [pow_mul]
  have hsq : (5 * (j : ℝ) + 5) ^ 2 = 25 * (((j : ℝ) + 1) ^ 2) := by ring
  rw [hpow, hsq, pow_succ ((Real.goldenRatio ^ 5)⁻¹) j]
  generalize Real.goldenRatio ^ 5 = ψ
  simp only [div_eq_mul_inv, mul_inv]
  ring

end

end Papers.arxiv_2508_03743
