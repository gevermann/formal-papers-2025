module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_2509_14500.DiskAliasing

import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Disk Mass, Cross, and Stiffness Decay and Conditioning Blowup

Rapid eigenvalue decay, factorial conditioning blowup (`l2CondNumber → +∞`), cross derivative
integral formulas, and strict positive definiteness of `diskStiffnessMatrix` on an origin-centered
disk of radius `h > 0`, completing Section 3 of Joseph Coyle and Nilima Nigam, *"The whys and
hows of conditioning of DG plane wave Trefftz methods: a single element"*, `arXiv:2509.14500v1`,
under standard Lean axioms.

## Main declarations

- **Mass, cross, and stiffness asymptotics and blowup**: `abs_besselJ_two_mul_sin_le`,
  `tendsto_besselJ_two_mul_sin_zero`,
  `abs_fourier_diskMassGenFun_cos_le`, `circulantEig_diskMassMatrix_pos`,
  `two_pi_mul_h_le_l2_opNorm_diskMassMatrix`, `norm_circulantEig_diskMassMatrix_le_of_two_mul_le`,
  `norm_circulantEig_diskMassMatrix_half_le`, `factorial_le_l2CondNumber_diskMassMatrix`,
  `tendsto_l2CondNumber_diskMassMatrix_atTop`, `fourier_diskCrossGenFun_cos_eq_Ioo_deriv`,
  `fourier_diskCrossGenFun_cos_eq_integral_secondDeriv`, `abs_fourier_diskCrossGenFun_cos_le`,
  `tendsto_fourier_diskCrossGenFun_cos_zero`, `posDef_diskStiffnessMatrix`,
  `hasSum_diskStiffnessGenFun`, `circulantEig_diskStiffnessMatrix_eq_tsum_besselJ`,
  `abs_fourier_diskStiffnessGenFun_cos_le`, `tendsto_fourier_diskStiffnessGenFun_cos_zero`,
  `pi_mul_kappa_sq_mul_h_le_l2_opNorm_diskStiffnessMatrix`,
  `norm_circulantEig_diskStiffnessMatrix_le_of_two_mul_le`,
  `norm_circulantEig_diskStiffnessMatrix_half_le`,
  `factorial_le_l2CondNumber_diskStiffnessMatrix`, `tendsto_l2CondNumber_diskStiffnessMatrix_atTop`.

## Formalization Notes

- Lines 663–665 write $-(2ph)\int_0^{2\kappa h} \sqrt{4\kappa^2 h^2 - z^2} J''_{2L}(z)\,dz$; the
  true identity is $+2p \int_0^{2\kappa h} \sqrt{4\kappa^2 h^2 - z^2} J''_{2L}(z)\,dz$
  (`fourier_diskCrossGenFun_cos_eq_integral_secondDeriv`).
- Line 730 estimates ${\tt Cond}(\mathtt{D}^{\mathrm{disk}}) \approx C(p+2)!(\kappa h)^{-2-p}$,
  whereas the dominant small-argument term is $J_{p-2}$
  (`factorial_le_l2CondNumber_diskStiffnessMatrix`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Rapid Eigenvalue Decay and Conditioning Blowup of `diskMassMatrix` -/

/-- Uniform factorial bound $|J_{2s}(2\kappa h \sin t)| \le |\kappa h|^{2s} / (2s)!$. -/
theorem abs_besselJ_two_mul_sin_le (s : ℕ) (κ h t : ℝ) :
    |Real.besselJ (2 * s : ℕ) (2 * κ * h * Real.sin t)| ≤
      |κ * h| ^ (2 * s) / ((2 * s).factorial : ℝ) := by
  have harg : |2 * κ * h * Real.sin t / 2| ≤ |κ * h| := by
    rw [show 2 * κ * h * Real.sin t / 2 = (κ * h) * Real.sin t by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)
  exact (abs_besselJ_nat_le_pow_div_factorial (2 * s) (2 * κ * h * Real.sin t)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) harg (2 * s)) (by positivity))

/-- Rapid decay of $J_{2s}(2\kappa h \sin t)$ to $0$ as $s \to \infty$. -/
theorem tendsto_besselJ_two_mul_sin_zero (κ h t : ℝ) :
    Filter.Tendsto (fun s : ℕ ↦ Real.besselJ (2 * s : ℕ) (2 * κ * h * Real.sin t))
      Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun s : ℕ ↦ |κ * h| ^ (2 * s) / ((2 * s).factorial : ℝ))
      Filter.atTop (nhds 0) :=
    ((Real.summable_pow_div_factorial |κ * h|).tendsto_atTop_zero).comp
      (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun s (hs : N ≤ s) ↦ show N ≤ 2 * s by omega⟩)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun s ↦ by rw [Real.norm_eq_abs]; exact abs_besselJ_two_mul_sin_le s κ h t) hpow

/-- Exact Fourier-integral bound for `diskMassGenFun κ h` at integer mode `s : ℕ`. -/
theorem abs_fourier_diskMassGenFun_cos_le (κ h : ℝ) (p s : ℕ) :
    |((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskMassGenFun κ h x * Real.cos ((s : ℝ) * x)| ≤
      2 * Real.pi * |h| * (p : ℝ) * |κ * h| ^ (2 * s) / ((2 * s).factorial : ℝ) := by
  have hf := fourier_diskMassGenFun_cos κ h p (s : ℤ)
  rw [Int.cast_natCast] at hf
  rw [hf, abs_mul, abs_mul, abs_of_nonneg (a := (p : ℝ)) (Nat.cast_nonneg p)]
  have hint_le : |∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.besselJ (2 * (s : ℤ) : ℤ) (2 * κ * h * Real.sin t)| ≤
      2 * Real.pi * (|κ * h| ^ (2 * s) / ((2 * s).factorial : ℝ)) := by
    simpa only [show 2 * (κ * h) = 2 * κ * h by ring, Int.natAbs_mul,
      show (2 : ℤ).natAbs = 2 from rfl, Int.natAbs_natCast] using
      abs_integral_besselJ_sin_le (2 * (s : ℤ)) (κ * h)
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ |h| * (p : ℝ))).trans_eq (by ring)

private lemma dotProduct_circulantEigvec_self {p : ℕ} (q : Fin p) :
    star (circulantEigvec q) ⬝ᵥ circulantEigvec q = (p : ℂ) := by
  rw [dotProduct]
  have hterm : ∀ m : Fin p, star (circulantEigvec q m) * circulantEigvec q m = 1 := fun m ↦ by
    have hconj : conj (-Complex.I * (m.1 : ℂ) * (dirAngle p q.1 : ℂ)) +
        -Complex.I * (m.1 : ℂ) * (dirAngle p q.1 : ℂ) = 0 := by
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
      ring
    rw [circulantEigvec_apply, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add,
      hconj, Complex.exp_zero]
  simp_rw [Pi.star_apply, hterm]; simp

private lemma circulantEig_pos_of_posDef {p : ℕ} {C : Matrix (Fin p) (Fin p) ℂ}
    (hC : IsCirculantMatrix C) (hpos : C.PosDef) (q : Fin p) : 0 < (circulantEig C q).re := by
  have : NeZero p := ⟨q.pos.ne'⟩
  have hv_ne : circulantEigvec q ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 ⟨0, q.pos⟩; simp [circulantEigvec_apply] at h
  have hquad := hpos.dotProduct_mulVec_pos hv_ne
  rw [hC.mulVec_circulantEigvec q, dotProduct_smul, smul_eq_mul,
    dotProduct_circulantEigvec_self q] at hquad
  have hre : 0 < (circulantEig C q * (p : ℂ)).re := (Complex.lt_def.mp hquad).1
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
  exact pos_of_mul_pos_left hre (Nat.cast_nonneg p)

/-- Every discrete Fourier eigenvalue of `diskMassMatrix κ h p` is positive for `κ ≠ 0, h > 0`. -/
theorem circulantEig_diskMassMatrix_pos {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) {p : ℕ}
    (q : Fin p) : 0 < (circulantEig (diskMassMatrix κ h p) q).re :=
  circulantEig_pos_of_posDef (isCirculantMatrix_diskMassMatrix hh p)
    (posDef_diskMassMatrix hκ hh p) q

/-- Lower bound `2 * π * h ≤ ‖diskMassMatrix κ h p‖` from the diagonal entry `(0, 0)`. -/
theorem two_pi_mul_h_le_l2_opNorm_diskMassMatrix {κ h : ℝ} (hh : 0 < h) {p : ℕ} [NeZero p] :
    2 * Real.pi * h ≤ ‖diskMassMatrix κ h p‖ := by
  have hle := Matrix.norm_apply_le_l2_opNorm (diskMassMatrix κ h p) (0 : Fin p) (0 : Fin p)
  have h00 : diskMassMatrix κ h p 0 0 = ((2 * Real.pi * h : ℝ) : ℂ) := by
    rw [diskMassMatrix_apply hh 0 0, sub_self, aCoeff_zero, mul_zero]; simp
  rwa [h00, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos Real.two_pi_pos hh)] at hle

private lemma factorial_two_mul_add_ge (L r : ℕ) :
    ((2 * L).factorial : ℝ) * ((2 * r).factorial : ℝ) ≤ ((2 * (L + r)).factorial : ℝ) := by
  rw [mul_add]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.factorial_mul_factorial_dvd_factorial_add (2 * L) (2 * r))

private lemma tsum_besselJ_shift_bound (u : ℝ) {L₀ : ℕ} (r_fn : ℤ → ℕ)
    (hr0 : r_fn 0 = L₀) (hge : ∀ m : ℤ, L₀ ≤ r_fn m) (fpos fneg : ℕ → ℕ)
    (hfpos_inj : Function.Injective fpos) (hfneg_inj : Function.Injective fneg)
    (hpos_val : ∀ n : ℕ, r_fn ((n : ℤ) + 1) - L₀ = fpos n)
    (hneg_val : ∀ n : ℕ, r_fn (-((n : ℤ) + 1)) - L₀ = fneg n) :
    Summable (fun m : ℤ ↦ |u| ^ (2 * r_fn m) / ((2 * r_fn m).factorial : ℝ)) ∧
    ∑' m : ℤ, (|u| ^ (2 * r_fn m) / ((2 * r_fn m).factorial : ℝ)) ≤
      (1 + 2 * Real.exp (|u| ^ 2)) * (|u| ^ (2 * L₀) / ((2 * L₀).factorial : ℝ)) := by
  let base : ℝ := |u| ^ (2 * L₀) / ((2 * L₀).factorial : ℝ)
  let tail : ℕ → ℝ := fun r ↦ |u| ^ (2 * r) / ((2 * r).factorial : ℝ)
  have htail_le_exp : ∀ r : ℕ, tail r ≤ (|u| ^ 2) ^ r / (r.factorial : ℝ) := fun r ↦ by
    dsimp [tail]; rw [pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos r))
      (Nat.cast_le.mpr (Nat.factorial_le (by omega : r ≤ 2 * r)))
  have hexp_hasSum :
      HasSum (fun r : ℕ ↦ (|u| ^ 2) ^ r / (r.factorial : ℝ)) (Real.exp (|u| ^ 2)) := by
    simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (|u| ^ 2)
  have htail_sum : Summable tail :=
    hexp_hasSum.summable.of_nonneg_of_le (fun _ ↦ by dsimp [tail]; positivity) htail_le_exp
  have htail_tsum_le : ∑' r : ℕ, tail r ≤ Real.exp (|u| ^ 2) :=
    (Summable.tsum_le_tsum htail_le_exp htail_sum hexp_hasSum.summable).trans hexp_hasSum.tsum_eq.le
  let g : ℤ → ℝ := fun m ↦ base * tail (r_fn m - L₀)
  have hterm_le : ∀ m : ℤ, |u| ^ (2 * r_fn m) / ((2 * r_fn m).factorial : ℝ) ≤ g m := fun m ↦ by
    set r : ℕ := r_fn m - L₀
    have hk : L₀ + r = r_fn m := Nat.add_sub_cancel' (hge m)
    dsimp [g, base, tail]
    conv_lhs => rw [← hk]
    calc |u| ^ (2 * (L₀ + r)) / ((2 * (L₀ + r)).factorial : ℝ)
        = (|u| ^ (2 * L₀) * |u| ^ (2 * r)) / ((2 * (L₀ + r)).factorial : ℝ) := by
          rw [mul_add, pow_add]
      _ ≤ (|u| ^ (2 * L₀) * |u| ^ (2 * r)) /
            (((2 * L₀).factorial : ℝ) * ((2 * r).factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_two_mul_add_ge L₀ r)
      _ = (|u| ^ (2 * L₀) / ((2 * L₀).factorial : ℝ)) *
            (|u| ^ (2 * r) / ((2 * r).factorial : ℝ)) :=
          mul_div_mul_comm _ _ _ _
  have hg_pos_sum : Summable (fun n : ℕ ↦ g ((n : ℤ) + 1)) :=
    ((htail_sum.comp_injective hfpos_inj).mul_left base).congr fun n ↦ by
      dsimp [g, Function.comp_def]; rw [hpos_val]
  have hg_neg_sum : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) :=
    ((htail_sum.comp_injective hfneg_inj).mul_left base).congr fun n ↦ by
      dsimp [g, Function.comp_def]; rw [hneg_val]
  have hg_sum : Summable g := Summable.of_add_one_of_neg_add_one hg_pos_sum hg_neg_sum
  have hf_sum := hg_sum.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
  have hcomp_pos : ∑' n : ℕ, g ((n : ℤ) + 1) ≤ base * Real.exp (|u| ^ 2) := by
    rw [show (∑' n : ℕ, g ((n : ℤ) + 1)) = base * ∑' n : ℕ, tail (fpos n) by
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by dsimp [g]; rw [hpos_val]]
    have hle := (tsum_comp_le_tsum_of_inj htail_sum
      (fun _ ↦ by dsimp [tail]; positivity) hfpos_inj).trans htail_tsum_le
    exact mul_le_mul_of_nonneg_left hle (by dsimp [base]; positivity)
  have hcomp_neg : ∑' n : ℕ, g (-((n : ℤ) + 1)) ≤ base * Real.exp (|u| ^ 2) := by
    rw [show (∑' n : ℕ, g (-((n : ℤ) + 1))) = base * ∑' n : ℕ, tail (fneg n) by
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by dsimp [g]; rw [hneg_val]]
    have hle := (tsum_comp_le_tsum_of_inj htail_sum
      (fun _ ↦ by dsimp [tail]; positivity) hfneg_inj).trans htail_tsum_le
    exact mul_le_mul_of_nonneg_left hle (by dsimp [base]; positivity)
  refine ⟨hf_sum, (Summable.tsum_le_tsum hterm_le hf_sum hg_sum).trans ?_⟩
  rw [tsum_of_add_one_of_neg_add_one hg_pos_sum hg_neg_sum, show g 0 = base by simp [g, tail, hr0]]
  linarith

private lemma natAbs_add_mul_ge {p L : ℕ} [NeZero p] (hLp : 2 * L ≤ p) (m : ℤ) :
    L ≤ ((L : ℤ) + m * p).natAbs := by
  have hp1 : (1 : ℤ) ≤ (p : ℤ) := Nat.one_le_cast.mpr (NeZero.pos p)
  have hZ : (L : ℤ) ≤ |((L : ℤ) + m * p)| := by
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have : (p : ℤ) ≤ (-m) * (p : ℤ) := le_mul_of_one_le_left (by positivity) (by omega)
      exact le_trans (by linarith) (neg_le_abs _)
    · simp
    · have : 0 ≤ m * (p : ℤ) := mul_nonneg hm.le (by positivity)
      exact le_trans (by linarith) (le_abs_self _)
  rw [← Int.natCast_natAbs] at hZ
  exact Nat.cast_le.mp hZ

private lemma tsum_besselJ_aliasing_bound (u : ℝ) {p L : ℕ} [NeZero p] (hLp : 2 * L ≤ p) :
    Summable (fun m : ℤ ↦
      |u| ^ (2 * ((L : ℤ) + m * p).natAbs) / ((2 * ((L : ℤ) + m * p).natAbs).factorial : ℝ)) ∧
    ∑' m : ℤ,
      (|u| ^ (2 * ((L : ℤ) + m * p).natAbs) / ((2 * ((L : ℤ) + m * p).natAbs).factorial : ℝ)) ≤
      (1 + 2 * Real.exp (|u| ^ 2)) * (|u| ^ (2 * L) / ((2 * L).factorial : ℝ)) := by
  refine tsum_besselJ_shift_bound u (fun m ↦ ((L : ℤ) + m * p).natAbs) (by simp)
    (natAbs_add_mul_ge hLp) (fun n ↦ (n + 1) * p) (fun n ↦ (n + 1) * p - 2 * L) ?_ ?_ ?_ ?_
  · intro _ _ h; have : _ + 1 = _ + 1 := mul_right_cancel₀ (NeZero.ne p) h; omega
  · intro n₁ n₂ h
    dsimp only at h
    have h1 := hLp.trans (Nat.le_mul_of_pos_left p (by omega : 0 < n₁ + 1))
    have h2 := hLp.trans (Nat.le_mul_of_pos_left p (by omega : 0 < n₂ + 1))
    have : n₁ + 1 = n₂ + 1 := mul_right_cancel₀ (NeZero.ne p) (by omega); omega
  · intro n
    rw [show (L : ℤ) + ((n : ℤ) + 1) * p = ((L + (n + 1) * p : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast]; omega
  · intro n
    have hp1 : 1 ≤ p := NeZero.pos p
    have hle : L ≤ (n + 1) * p := (by omega : L ≤ p).trans (Nat.le_mul_of_pos_left p (by omega))
    rw [show (L : ℤ) + -((n : ℤ) + 1) * p = -(((n + 1) * p - L : ℕ) : ℤ) by
      rw [Nat.cast_sub hle]; push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]; omega

private lemma tsum_besselJ_aliasing_sub_one_bound (u : ℝ) {p L : ℕ} [NeZero p]
    (hL1 : 1 ≤ L) (hLp : 2 * L ≤ p) :
    Summable (fun m : ℤ ↦
      |u| ^ (2 * (((L : ℤ) + m * p).natAbs - 1)) /
        ((2 * (((L : ℤ) + m * p).natAbs - 1)).factorial : ℝ)) ∧
    ∑' m : ℤ,
      (|u| ^ (2 * (((L : ℤ) + m * p).natAbs - 1)) /
        ((2 * (((L : ℤ) + m * p).natAbs - 1)).factorial : ℝ)) ≤
      (1 + 2 * Real.exp (|u| ^ 2)) * (|u| ^ (2 * (L - 1)) / ((2 * (L - 1)).factorial : ℝ)) := by
  refine tsum_besselJ_shift_bound u (fun m ↦ ((L : ℤ) + m * p).natAbs - 1) (by simp)
    (fun m ↦ Nat.sub_le_sub_right (natAbs_add_mul_ge hLp m) 1)
    (fun n ↦ (n + 1) * p) (fun n ↦ (n + 1) * p - 2 * L) ?_ ?_ ?_ ?_
  · intro _ _ h; have : _ + 1 = _ + 1 := mul_right_cancel₀ (NeZero.ne p) h; omega
  · intro n₁ n₂ h
    dsimp only at h
    have h1 := hLp.trans (Nat.le_mul_of_pos_left p (by omega : 0 < n₁ + 1))
    have h2 := hLp.trans (Nat.le_mul_of_pos_left p (by omega : 0 < n₂ + 1))
    have : n₁ + 1 = n₂ + 1 := mul_right_cancel₀ (NeZero.ne p) (by omega); omega
  · intro n
    rw [show (L : ℤ) + ((n : ℤ) + 1) * p = ((L + (n + 1) * p : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast]; omega
  · intro n
    have hp1 : 1 ≤ p := NeZero.pos p
    have hle : L ≤ (n + 1) * p := (by omega : L ≤ p).trans (Nat.le_mul_of_pos_left p (by omega))
    have hle2 : 2 * L ≤ (n + 1) * p := hLp.trans (Nat.le_mul_of_pos_left p (by omega))
    rw [show (L : ℤ) + -((n : ℤ) + 1) * p = -(((n + 1) * p - L : ℕ) : ℤ) by
      rw [Nat.cast_sub hle]; push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]; omega

/-- Quantitative upper bound on `‖circulantEig (diskMassMatrix κ h p) ⟨L, ...⟩‖` (`2 * L ≤ p`). -/
theorem norm_circulantEig_diskMassMatrix_le_of_two_mul_le {κ h : ℝ} (hh : 0 < h)
    {p L : ℕ} [NeZero p] (hLp : 2 * L ≤ p) (hL_lt : L < p) :
    ‖circulantEig (diskMassMatrix κ h p) ⟨L, hL_lt⟩‖ ≤
      2 * Real.pi * h * (p : ℝ) * (1 + 2 * Real.exp (|κ * h| ^ 2)) *
        (|κ * h| ^ (2 * L) / ((2 * L).factorial : ℝ)) := by
  rw [circulantEig_diskMassMatrix_eq_tsum_besselJ hh ⟨L, hL_lt⟩, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos hh]
  obtain ⟨hf_sum, hf_tsum⟩ := tsum_besselJ_aliasing_bound (κ * h) hLp
  have hterm_le : ∀ m : ℤ,
      ‖((∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * ((L : ℤ) + m * p) : ℤ) (2 * κ * h * Real.sin t) : ℝ) : ℂ)‖ ≤
      2 * Real.pi * (|κ * h| ^ (2 * ((L : ℤ) + m * p).natAbs) /
        ((2 * ((L : ℤ) + m * p).natAbs).factorial : ℝ)) := fun m ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs, show 2 * (κ * h) = 2 * κ * h by ring,
      Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] using
      abs_integral_besselJ_sin_le (2 * ((L : ℤ) + m * p)) (κ * h)
  have hnorm_sum := (hf_sum.mul_left (2 * Real.pi)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have htsum_le : ‖∑' m : ℤ, ((∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * ((L : ℤ) + m * p) : ℤ) (2 * κ * h * Real.sin t) : ℝ) : ℂ)‖ ≤
      2 * Real.pi * (1 + 2 * Real.exp (|κ * h| ^ 2)) *
        (|κ * h| ^ (2 * L) / ((2 * L).factorial : ℝ)) :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans <|
      (Summable.tsum_le_tsum hterm_le hnorm_sum (hf_sum.mul_left _)).trans <| by
        rw [tsum_mul_left]
        exact (mul_le_mul_of_nonneg_left hf_tsum Real.two_pi_pos.le).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left htsum_le (by positivity : 0 ≤ h * (p : ℝ))).trans_eq (by ring)

/-- Upper bound on the Nyquist eigenvalue `‖circulantEig (diskMassMatrix κ h p) ⟨p / 2, ...⟩‖`. -/
theorem norm_circulantEig_diskMassMatrix_half_le {κ h : ℝ} (hh : 0 < h) {p : ℕ} [NeZero p] :
    ‖circulantEig (diskMassMatrix κ h p)
        ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩‖ ≤
      2 * Real.pi * h * (p : ℝ) * (1 + 2 * Real.exp (|κ * h| ^ 2)) *
        (|κ * h| ^ (2 * (p / 2)) / ((2 * (p / 2)).factorial : ℝ)) :=
  norm_circulantEig_diskMassMatrix_le_of_two_mul_le hh (by omega)
    (Nat.div_lt_self (NeZero.pos p) (by decide))

/-- Explicit factorial lower bound on `(diskMassMatrix κ h p).l2CondNumber`. -/
theorem factorial_le_l2CondNumber_diskMassMatrix {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] :
    (1 + 2 * Real.exp (|κ * h| ^ 2))⁻¹ * ((2 * (p / 2)).factorial : ℝ) /
        ((p : ℝ) * |κ * h| ^ (2 * (p / 2))) ≤
      (diskMassMatrix κ h p).l2CondNumber := by
  let q_half : Fin p := ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩
  have hunit := (posDef_diskMassMatrix hκ hh p).isUnit
  have hcond :=
    (isCirculantMatrix_diskMassMatrix hh p).l2_opNorm_div_norm_circulantEig_le_l2CondNumber
      hunit q_half
  have hlam_pos : 0 < ‖circulantEig (diskMassMatrix κ h p) q_half‖ :=
    norm_pos_iff.mpr ((isCirculantMatrix_diskMassMatrix hh p).isUnit_iff_circulantEig_ne_zero.mp
      hunit q_half)
  have hukh_pos : 0 < |κ * h| := abs_pos.mpr (mul_ne_zero hκ hh.ne')
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hC_pos : 0 < 1 + 2 * Real.exp (|κ * h| ^ 2) := by positivity
  have hfac : ((2 * (p / 2)).factorial : ℝ) ≠ 0 := by positivity
  rw [show (1 + 2 * Real.exp (|κ * h| ^ 2))⁻¹ * ((2 * (p / 2)).factorial : ℝ) /
        ((p : ℝ) * |κ * h| ^ (2 * (p / 2))) =
      (2 * Real.pi * h) / (2 * Real.pi * h * (p : ℝ) * (1 + 2 * Real.exp (|κ * h| ^ 2)) *
        (|κ * h| ^ (2 * (p / 2)) / ((2 * (p / 2)).factorial : ℝ))) by
    field_simp [Real.two_pi_pos.ne', hh.ne', hp_pos.ne', hC_pos.ne', hukh_pos.ne', hfac]]
  exact (div_le_div₀ (by positivity) (two_pi_mul_h_le_l2_opNorm_diskMassMatrix (κ := κ) hh) hlam_pos
    (norm_circulantEig_diskMassMatrix_half_le (κ := κ) hh)).trans hcond

private lemma two_mul_add_one_le_two_pow_two_mul : ∀ s : ℕ, 1 ≤ s → 2 * s + 1 ≤ 2 ^ (2 * s)
  | 0, hs => by omega
  | 1, _ => by norm_num
  | s + 2, _ => by
    have ih := two_mul_add_one_le_two_pow_two_mul (s + 1) (by omega)
    have hpow : 4 ≤ 2 ^ (2 * (s + 1)) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * (s + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hexp : 4 * 2 ^ (2 * (s + 1)) = 2 ^ (2 * (s + 2)) := by
      rw [show 2 * (s + 2) = 2 + 2 * (s + 1) by omega, pow_add]; norm_num
    calc 2 * (s + 2) + 1 = (2 * (s + 1) + 1) + 2 := by omega
      _ ≤ 2 ^ (2 * (s + 1)) + 2 := by omega
      _ ≤ 4 * 2 ^ (2 * (s + 1)) := by omega
      _ = 2 ^ (2 * (s + 2)) := hexp

/-- **Factorial conditioning blowup of the disk mass matrix**:
`(diskMassMatrix κ h p).l2CondNumber → +∞`. -/
theorem tendsto_l2CondNumber_diskMassMatrix_atTop {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) :
    Filter.Tendsto (fun p : ℕ ↦ (diskMassMatrix κ h p).l2CondNumber) Filter.atTop Filter.atTop := by
  let u : ℝ := |κ * h|
  have hu_pos : 0 < u := abs_pos.mpr (mul_ne_zero hκ hh.ne')
  let c : ℝ := (1 + 2 * Real.exp (u ^ 2))⁻¹
  have hc_pos : 0 < c := by positivity
  have hsub : Filter.Tendsto
      (fun p : ℕ ↦ (2 * u) ^ (2 * (p / 2)) / ((2 * (p / 2)).factorial : ℝ))
      Filter.atTop (nhds 0) :=
    ((Real.summable_pow_div_factorial (2 * u)).tendsto_atTop_zero).comp
      (Filter.tendsto_atTop_atTop.mpr fun N ↦
        ⟨2 * N, fun p (hp : 2 * N ≤ p) ↦ show N ≤ 2 * (p / 2) by omega⟩)
  have hsub_nhdsGT : Filter.Tendsto
      (fun p : ℕ ↦ (2 * u) ^ (2 * (p / 2)) / ((2 * (p / 2)).factorial : ℝ))
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub, Eventually.of_forall fun p ↦ Set.mem_Ioi.mpr (by positivity)⟩
  refine tendsto_atTop_mono' _ ?_
    (Filter.Tendsto.const_mul_atTop hc_pos hsub_nhdsGT.inv_tendsto_nhdsGT_zero)
  filter_upwards [Filter.eventually_ge_atTop 2] with p hp
  have : NeZero p := ⟨by omega⟩
  have hpow_le : (p : ℝ) * u ^ (2 * (p / 2)) ≤ (2 * u) ^ (2 * (p / 2)) := by
    have hp_le_pow : (p : ℝ) ≤ (2 : ℝ) ^ (2 * (p / 2)) := by
      exact_mod_cast (by omega : p ≤ 2 * (p / 2) + 1).trans
        (two_mul_add_one_le_two_pow_two_mul (p / 2) (by omega))
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hp_le_pow (by positivity)
  refine le_trans ?_ (factorial_le_l2CondNumber_diskMassMatrix hκ hh (p := p))
  simp only [Pi.inv_apply]
  rw [inv_div]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity) hpow_le) hc_pos.le).trans_eq (by ring)

/-! ### 2. Cross Matrix Derivative Integral Identities and Asymptotic Decay -/

/-- First-derivative Bessel integral form for `diskCrossGenFun` over `(0, 2κh)` (`κ, h > 0`). -/
theorem fourier_diskCrossGenFun_cos_eq_Ioo_deriv {κ h : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (p : ℕ) (L : ℤ) :
    ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x * Real.cos (L * x) =
      2 * (p : ℝ) * ∫ z in Set.Ioo (0 : ℝ) (2 * κ * h),
        (z / Real.sqrt ((2 * κ * h) ^ 2 - z ^ 2)) * deriv (Real.besselJ (2 * L : ℤ)) z := by
  let B : ℝ := 2 * κ * h
  have hB : 0 < B := by positivity
  let f : ℝ → ℝ := fun t ↦ B * Real.sin t
  have himg : f '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 B := by
    ext z; simp only [Set.mem_image, Set.mem_Ioo, f]
    constructor
    · rintro ⟨t, ⟨ht0, htpi⟩, rfl⟩
      have hsin_lt : Real.sin t < 1 := Real.sin_pi_div_two ▸ Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], htpi.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ htpi
      exact ⟨mul_pos hB (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])),
        (mul_lt_iff_lt_one_right hB).mpr hsin_lt⟩
    · rintro ⟨hz0, hzB⟩
      refine ⟨Real.arcsin (z / B), ⟨Real.arcsin_pos.mpr (div_pos hz0 hB), ?_⟩, ?_⟩
      · calc Real.arcsin (z / B) < Real.arcsin 1 :=
            Real.arcsin_lt_arcsin (by linarith [div_pos hz0 hB]) ((div_lt_one hB).mpr hzB) le_rfl
          _ = Real.pi / 2 := Real.arcsin_one
      · rw [Real.sin_arcsin (by linarith [div_pos hz0 hB]) ((div_lt_one hB).mpr hzB).le]
        field_simp [hB.ne']
  have hinj : Set.InjOn f (Set.Ioo 0 (Real.pi / 2)) := fun t₁ ht₁ t₂ ht₂ heq ↦
    Real.injOn_sin ⟨by linarith [ht₁.1, Real.pi_pos], ht₁.2.le⟩
      ⟨by linarith [ht₂.1, Real.pi_pos], ht₂.2.le⟩ (mul_left_cancel₀ hB.ne' heq)
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ ((Real.hasDerivAt_sin t).const_mul B).hasDerivWithinAt) hinj
    (fun z : ℝ ↦ (z / Real.sqrt (B ^ 2 - z ^ 2)) * deriv (Real.besselJ (2 * L : ℤ)) z)
  rw [himg] at hsub
  have hint_eq : (∫ z in Set.Ioo (0 : ℝ) B,
        (z / Real.sqrt (B ^ 2 - z ^ 2)) * deriv (Real.besselJ (2 * L : ℤ)) z) =
      B * ∫ t in (0 : ℝ)..(Real.pi / 2),
        Real.sin t * deriv (Real.besselJ (2 * L : ℤ)) (B * Real.sin t) := by
    rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul, hsub]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsqrt : Real.sqrt (B ^ 2 - (B * Real.sin t) ^ 2) = B * Real.cos t := by
      have hsq : B ^ 2 - (B * Real.sin t) ^ 2 = (B * Real.cos t) ^ 2 := by
        calc B ^ 2 - (B * Real.sin t) ^ 2 = B ^ 2 * (1 - Real.sin t ^ 2) := by ring
          _ = B ^ 2 * Real.cos t ^ 2 := by rw [Real.cos_sq']
          _ = (B * Real.cos t) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (mul_pos hB hcos_pos).le]
    rw [smul_eq_mul, abs_of_pos (mul_pos hB hcos_pos), hsqrt]
    field_simp [hB.ne', hcos_pos.ne']
  rw [fourier_diskCrossGenFun_cos_eq_deriv, hint_eq]; dsimp [B]; ring

private lemma besselJ_int_zero_of_ne_zero {n : ℤ} (hn : n ≠ 0) : Real.besselJ (n : ℝ) 0 = 0 := by
  have hc := Real.ofReal_besselJ_intCast n 0
  rw [Complex.ofReal_zero, Complex.besselJ_zero] at hc
  simp [hn]

private lemma deriv_besselJ_two_mul_zero (L : ℤ) :
    deriv (Real.besselJ ((2 * L : ℤ) : ℝ)) 0 = 0 := by
  rw [Real.deriv_besselJ_int_eq_sub_div,
    show ((2 * L : ℤ) : ℝ) - 1 = ((2 * L - 1 : ℤ) : ℝ) by push_cast; ring,
    show ((2 * L : ℤ) : ℝ) + 1 = ((2 * L + 1 : ℤ) : ℝ) by push_cast; ring,
    besselJ_int_zero_of_ne_zero (by omega), besselJ_int_zero_of_ne_zero (by omega)]
  ring

/-- Second-derivative integration-by-parts form for `diskCrossGenFun` (`0 ≤ κ`, `0 ≤ h`). -/
theorem fourier_diskCrossGenFun_cos_eq_integral_secondDeriv {κ h : ℝ} (hκ : 0 ≤ κ) (hh : 0 ≤ h)
    (p : ℕ) (L : ℤ) :
    ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x * Real.cos (L * x) =
      2 * (p : ℝ) * ∫ z in (0 : ℝ)..(2 * κ * h),
        Real.sqrt ((2 * κ * h) ^ 2 - z ^ 2) * deriv (deriv (Real.besselJ (2 * L : ℤ))) z := by
  let B : ℝ := 2 * κ * h
  have hB : 0 ≤ B := by positivity
  have hd1 : deriv (Real.besselJ ((2 * L : ℤ) : ℝ)) = fun z ↦
      (Real.besselJ ((2 * L - 1 : ℤ) : ℝ) z - Real.besselJ ((2 * L + 1 : ℤ) : ℝ) z) / 2 :=
    funext fun z ↦ by rw [Real.deriv_besselJ_int_eq_sub_div]; simp [Int.cast_sub, Int.cast_add]
  have hd2_expr : ∀ z : ℝ, HasDerivAt (deriv (Real.besselJ ((2 * L : ℤ) : ℝ)))
      (((Real.besselJ ((2 * L - 1 : ℤ) - 1 : ℝ) z - Real.besselJ ((2 * L - 1 : ℤ) + 1 : ℝ) z) / 2 -
        (Real.besselJ ((2 * L + 1 : ℤ) - 1 : ℝ) z -
          Real.besselJ ((2 * L + 1 : ℤ) + 1 : ℝ) z) / 2) / 2)
      z := fun z ↦ by
    rw [hd1]
    exact ((Real.hasDerivAt_besselJ_int (2 * L - 1) z).sub
      (Real.hasDerivAt_besselJ_int (2 * L + 1) z)).div_const 2
  have hd_at : ∀ z : ℝ, HasDerivAt (deriv (Real.besselJ ((2 * L : ℤ) : ℝ)))
      (deriv (deriv (Real.besselJ ((2 * L : ℤ) : ℝ))) z) z := fun z ↦ by
    rw [(hd2_expr z).deriv]; exact hd2_expr z
  have hcont_J2 : Continuous (deriv (deriv (Real.besselJ ((2 * L : ℤ) : ℝ)))) := by
    have hd2_eq : deriv (deriv (Real.besselJ ((2 * L : ℤ) : ℝ))) = fun z ↦
        (((Real.besselJ ((2 * L - 1 : ℤ) - 1 : ℝ) z -
            Real.besselJ ((2 * L - 1 : ℤ) + 1 : ℝ) z) / 2 -
          (Real.besselJ ((2 * L + 1 : ℤ) - 1 : ℝ) z -
            Real.besselJ ((2 * L + 1 : ℤ) + 1 : ℝ) z) / 2) / 2) :=
      funext fun z ↦ (hd2_expr z).deriv
    rw [hd2_eq]
    refine (((((Real.continuous_besselJ_int (2 * L - 2)).congr (fun _ ↦ by push_cast; ring)).sub
      ((Real.continuous_besselJ_int (2 * L)).congr (fun _ ↦ by push_cast; ring))).div_const 2).sub
      ((((Real.continuous_besselJ_int (2 * L)).congr (fun _ ↦ by push_cast; ring)).sub
        ((Real.continuous_besselJ_int (2 * L + 2)).congr
          (fun _ ↦ by push_cast; ring))).div_const 2)).div_const 2
  let u : ℝ → ℝ := fun t ↦ -B * Real.cos t
  let u' : ℝ → ℝ := fun t ↦ B * Real.sin t
  let v : ℝ → ℝ := fun t ↦ deriv (Real.besselJ ((2 * L : ℤ) : ℝ)) (B * Real.sin t)
  let v' : ℝ → ℝ := fun t ↦
    deriv (deriv (Real.besselJ ((2 * L : ℤ) : ℝ))) (B * Real.sin t) * (B * Real.cos t)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := Real.pi / 2)
    (fun t _ ↦ by simpa [u, u'] using ((Real.hasDerivAt_cos t).const_mul (-B)))
    (fun t _ ↦ (hd_at (B * Real.sin t)).comp t ((Real.hasDerivAt_sin t).const_mul B))
    ((by fun_prop : Continuous u').intervalIntegrable _ _)
    ((hcont_J2.comp (by fun_prop)).mul (by fun_prop) |>.intervalIntegrable _ _)
  have hbd : u (Real.pi / 2) * v (Real.pi / 2) - u 0 * v 0 = 0 := by
    dsimp only [u, v]
    rw [Real.cos_pi_div_two, Real.sin_zero, mul_zero B, deriv_besselJ_two_mul_zero]
    ring
  have hcomp := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi / 2)
    (f := fun t ↦ B * Real.sin t) (f' := fun t ↦ B * Real.cos t)
    (fun t _ ↦ (Real.hasDerivAt_sin t).const_mul B) (by fun_prop)
    (g := fun z ↦ Real.sqrt (B ^ 2 - z ^ 2) * deriv (deriv (Real.besselJ ((2 * L : ℤ) : ℝ))) z)
    ((Real.continuous_sqrt.comp (by fun_prop)).mul hcont_J2)
  rw [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at hcomp
  have hsub : (∫ t in (0 : ℝ)..(Real.pi / 2), u' t * v t) =
      ∫ z in (0 : ℝ)..(2 * κ * h), Real.sqrt ((2 * κ * h) ^ 2 - z ^ 2) *
        deriv (deriv (Real.besselJ ((2 * L : ℤ) : ℝ))) z := by
    dsimp only [Function.comp_def] at hibp
    simp_rw [← neg_mul] at hibp
    change (∫ t in (0 : ℝ)..(Real.pi / 2), u t * v' t) =
      u (Real.pi / 2) * v (Real.pi / 2) - u 0 * v 0 -
      ∫ t in (0 : ℝ)..(Real.pi / 2), u' t * v t at hibp
    rw [show (∫ t in (0 : ℝ)..(Real.pi / 2), u' t * v t) =
        -(∫ t in (0 : ℝ)..(Real.pi / 2), u t * v' t) by linarith,
      ← intervalIntegral.integral_neg, ← hcomp]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by positivity)] at ht
    have hcos_nonneg : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsqrt : Real.sqrt (B ^ 2 - (B * Real.sin t) ^ 2) = B * Real.cos t := by
      rw [show B ^ 2 - (B * Real.sin t) ^ 2 = (B * Real.cos t) ^ 2 by
          calc B ^ 2 - (B * Real.sin t) ^ 2 = B ^ 2 * (1 - Real.sin t ^ 2) := by ring
            _ = B ^ 2 * Real.cos t ^ 2 := by rw [Real.cos_sq']
            _ = (B * Real.cos t) ^ 2 := by ring,
        Real.sqrt_sq (mul_nonneg hB hcos_nonneg)]
    dsimp [Function.comp_def, u, v']; rw [hsqrt]; ring
  have hB_pull : 4 * (p : ℝ) * κ * h * ∫ t in (0 : ℝ)..(Real.pi / 2),
        Real.sin t * deriv (Real.besselJ ((2 * L : ℤ) : ℝ)) (2 * κ * h * Real.sin t) =
      2 * (p : ℝ) * ∫ t in (0 : ℝ)..(Real.pi / 2), u' t * v t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [B, u', v]; ring
  rw [fourier_diskCrossGenFun_cos_eq_deriv, hB_pull, hsub]

/-- Asymptotic factorial bound for the cross Fourier integral at integer mode `s ≥ 1`. -/
theorem abs_fourier_diskCrossGenFun_cos_le (κ h : ℝ) (p : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    |((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x * Real.cos ((s : ℝ) * x)| ≤
      Real.pi * (p : ℝ) * |κ * h| *
        (|κ * h| ^ (2 * s - 1) / ((2 * s - 1).factorial : ℝ) +
          |κ * h| ^ (2 * s + 1) / ((2 * s + 1).factorial : ℝ)) := by
  have hf := fourier_diskCrossGenFun_cos κ h p (s : ℤ)
  rw [Int.cast_natCast] at hf
  rw [hf, show 2 * (p : ℝ) * κ * h = (2 * (p : ℝ)) * (κ * h) by ring, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (p : ℝ))]
  have hint_le : |∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t *
      (Real.besselJ (2 * (s : ℤ) - 1 : ℤ) (2 * κ * h * Real.sin t) -
        Real.besselJ (2 * (s : ℤ) + 1 : ℤ) (2 * κ * h * Real.sin t))| ≤
      (Real.pi / 2) * (|κ * h| ^ (2 * s - 1) / ((2 * s - 1).factorial : ℝ) +
        |κ * h| ^ (2 * s + 1) / ((2 * s + 1).factorial : ℝ)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
    have hconst : (∫ _ in (0 : ℝ)..(Real.pi / 2),
        |κ * h| ^ (2 * s - 1) / ((2 * s - 1).factorial : ℝ) +
          |κ * h| ^ (2 * s + 1) / ((2 * s + 1).factorial : ℝ)) =
        (Real.pi / 2) * (|κ * h| ^ (2 * s - 1) / ((2 * s - 1).factorial : ℝ) +
          |κ * h| ^ (2 * s + 1) / ((2 * s + 1).factorial : ℝ)) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [← hconst]
    have hcont : Continuous fun t : ℝ ↦ Real.sin t *
        (Real.besselJ (2 * (s : ℤ) - 1 : ℤ) (2 * κ * h * Real.sin t) -
          Real.besselJ (2 * (s : ℤ) + 1 : ℤ) (2 * κ * h * Real.sin t)) :=
      Real.continuous_sin.mul (((Real.continuous_besselJ_int _).comp (by fun_prop)).sub
        ((Real.continuous_besselJ_int _).comp (by fun_prop)))
    refine intervalIntegral.integral_mono_on (by positivity) (hcont.abs.intervalIntegrable _ _)
      intervalIntegrable_const fun t _ ↦ ?_
    have habs : |2 * κ * h| / 2 = |κ * h| := by
      rw [show 2 * κ * h = 2 * (κ * h) by ring, abs_mul, abs_of_pos two_pos,
        mul_div_cancel_left₀ _ two_ne_zero]
    have hb1 : |Real.besselJ (2 * (s : ℤ) - 1 : ℤ) (2 * κ * h * Real.sin t)| ≤
        |κ * h| ^ (2 * s - 1) / ((2 * s - 1).factorial : ℝ) := by
      have h1 := abs_besselJ_int_sin_le (2 * (s : ℤ) - 1) (2 * κ * h) t
      rwa [habs, show (2 * (s : ℤ) - 1).natAbs = 2 * s - 1 by omega] at h1
    have hb2 : |Real.besselJ (2 * (s : ℤ) + 1 : ℤ) (2 * κ * h * Real.sin t)| ≤
        |κ * h| ^ (2 * s + 1) / ((2 * s + 1).factorial : ℝ) := by
      have h2 := abs_besselJ_int_sin_le (2 * (s : ℤ) + 1) (2 * κ * h) t
      rwa [habs, show (2 * (s : ℤ) + 1).natAbs = 2 * s + 1 by omega] at h2
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one t)).trans
      ((abs_sub _ _).trans (add_le_add hb1 hb2))
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 2 * (p : ℝ) * |κ * h|)).trans_eq
    (by ring)

/-- Rapid decay of the cross Fourier integral to `0` as `s → ∞`. -/
theorem tendsto_fourier_diskCrossGenFun_cos_zero (κ h : ℝ) (p : ℕ) :
    Filter.Tendsto (fun s : ℕ ↦ ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x * Real.cos ((s : ℝ) * x))
      Filter.atTop (nhds 0) := by
  have hpow := (Real.summable_pow_div_factorial |κ * h|).tendsto_atTop_zero
  have hm : Filter.Tendsto
      (fun s : ℕ ↦ |κ * h| ^ (2 * s - 1) / ((2 * s - 1).factorial : ℝ)) Filter.atTop (nhds 0) :=
    hpow.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦
      ⟨N + 1, fun s (hs : N + 1 ≤ s) ↦ show N ≤ 2 * s - 1 by omega⟩)
  have hp : Filter.Tendsto
      (fun s : ℕ ↦ |κ * h| ^ (2 * s + 1) / ((2 * s + 1).factorial : ℝ)) Filter.atTop (nhds 0) :=
    hpow.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦
      ⟨N, fun s (hs : N ≤ s) ↦ show N ≤ 2 * s + 1 by omega⟩)
  have hbd : Filter.Tendsto (fun s : ℕ ↦ Real.pi * (p : ℝ) * |κ * h| *
      (|κ * h| ^ (2 * s - 1) / ((2 * s - 1).factorial : ℝ) +
        |κ * h| ^ (2 * s + 1) / ((2 * s + 1).factorial : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul (hm.add hp))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd)
  filter_upwards [Filter.eventually_ge_atTop 1] with s hs
  rw [Real.norm_eq_abs]; exact abs_fourier_diskCrossGenFun_cos_le κ h p hs

/-! ### 3. Disk Stiffness Matrix Positivity, Decay, and Conditioning Blowup -/

private lemma besselJ_nat_lower_of_large {x : ℝ} (hx : x ≠ 0) {N : ℕ}
    (hN : 3 * (x / 2) ^ 2 ≤ (N : ℝ) + 1) :
    (1 / 2 : ℝ) * ((|x| / 2) ^ N / (N.factorial : ℝ)) ≤ |Real.besselJ (N : ℤ) x| := by
  let c : ℝ := (|x| / 2) ^ N / (N.factorial : ℝ)
  have hc_pos : 0 < c := div_pos (pow_pos (div_pos (abs_pos.mpr hx) two_pos) N)
    (Nat.cast_pos.mpr (Nat.factorial_pos N))
  let a : ℕ → ℂ := fun j ↦
    (-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * j + N) / ((j.factorial : ℂ) * ((j + N).factorial : ℂ))
  have ha : HasSum a (Real.besselJ (N : ℤ) x : ℂ) := by
    rw [Real.ofReal_besselJ_intCast]; simpa [a] using Complex.hasSum_besselJ_natCast N (x : ℂ)
  have ha0_norm : ‖a 0‖ = c := by
    simp [a, c, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  let b : ℕ → ℂ := fun j ↦ a j - if j = 0 then a 0 else 0
  have hb : HasSum b ((Real.besselJ (N : ℤ) x : ℂ) - a 0) := ha.sub (hasSum_ite_eq 0 (a 0))
  let g : ℕ → ℝ := fun j ↦ c * (1 / 3 : ℝ) ^ j - if j = 0 then c else 0
  have hg : HasSum g (c * (1 - 1 / 3)⁻¹ - c) :=
    ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c).sub (hasSum_ite_eq 0 c)
  have hratio : (|x| / 2) ^ 2 / ((N : ℝ) + 1) ≤ 1 / 3 := by
    rw [div_pow, sq_abs, ← div_pow, div_le_iff₀ (by positivity)]; linarith
  have hfac_mul : ∀ m : ℕ, (N.factorial : ℝ) * ((N : ℝ) + 1) ^ m ≤ ((m + N).factorial : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hstep : (N : ℝ) + 1 ≤ ((m + N : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : N + 1 ≤ (m + N) + 1)
      rw [pow_succ, show m + 1 + N = (m + N) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      exact (show (N.factorial : ℝ) * (((N : ℝ) + 1) ^ m * ((N : ℝ) + 1)) =
        ((N : ℝ) + 1) * ((N.factorial : ℝ) * ((N : ℝ) + 1) ^ m) by ring).trans_le
        (mul_le_mul hstep ih (by positivity) (by positivity))
  have hbound : ∀ j : ℕ, ‖b j‖ ≤ g j := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [b, g]
    · simp only [b, g, hj, ↓reduceIte, sub_zero]
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, norm_mul,
        Complex.norm_natCast, Complex.norm_natCast, pow_add, pow_mul]
      have hden :
          (N.factorial : ℝ) * ((N : ℝ) + 1) ^ j ≤ (j.factorial : ℝ) * ((j + N).factorial : ℝ) := by
        simpa using mul_le_mul (Nat.one_le_cast.mpr (Nat.factorial_pos j))
          (hfac_mul j) (by positivity) (by positivity)
      calc ((|x| / 2) ^ 2) ^ j * (|x| / 2) ^ N / ((j.factorial : ℝ) * ((j + N).factorial : ℝ))
          ≤ ((|x| / 2) ^ 2) ^ j * (|x| / 2) ^ N / ((N.factorial : ℝ) * ((N : ℝ) + 1) ^ j) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = c * ((|x| / 2) ^ 2 / ((N : ℝ) + 1)) ^ j := by simp only [c, div_pow]; ring
        _ ≤ c * (1 / 3 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio j) hc_pos.le
  have hb_sum := hg.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  have hsum_g_le : ∑' j, g j ≤ c / 2 := by
    rw [hg.tsum_eq]; ring_nf; rfl
  have htail_le : ‖(Real.besselJ (N : ℤ) x : ℂ) - a 0‖ ≤ c / 2 :=
    (by rw [hb.tsum_eq] : ‖(Real.besselJ (N : ℤ) x : ℂ) - a 0‖ = ‖∑' j, b j‖).trans_le
      ((norm_tsum_le_tsum_norm hb_sum).trans
        ((Summable.tsum_le_tsum hbound hb_sum hg.summable).trans hsum_g_le))
  have hrev := norm_sub_norm_le (a 0) (Real.besselJ (N : ℤ) x : ℂ)
  rw [norm_sub_rev, ha0_norm, Complex.norm_real, Real.norm_eq_abs] at hrev
  linarith

private lemma besselJ_sub_add_two_ne_zero_of_large {x : ℝ} (hx : x ≠ 0) {n : ℕ}
    (hn : 4 * (x / 2) ^ 2 + 2 ≤ (n : ℝ)) :
    Real.besselJ (n : ℤ) x - Real.besselJ ((n + 2 : ℕ) : ℤ) x ≠ 0 := by
  have hlow := besselJ_nat_lower_of_large hx (by linarith : 3 * (x / 2) ^ 2 ≤ (n : ℝ) + 1)
  have hhigh :
      |Real.besselJ ((n + 2 : ℕ) : ℤ) x| ≤ (1 / 4 : ℝ) * ((|x| / 2) ^ n / (n.factorial : ℝ)) := by
    have h := abs_besselJ_nat_le_pow_div_factorial (n + 2) x
    simp only [Int.cast_natCast] at h ⊢
    rw [show |x / 2| = |x| / 2 by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]] at h
    refine h.trans ?_
    have hfac2 : ((n + 2).factorial : ℝ) =
        ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [pow_add, hfac2]
    have hrat : (|x| / 2) ^ 2 / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤ 1 / 4 := by
      have hn2 : 4 * (|x| / 2) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have h2 : (|x| / 2) ^ 2 = (x / 2) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
        have h3 : 4 * (x / 2) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc (|x| / 2) ^ n * (|x| / 2) ^ 2 / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))
        = ((|x| / 2) ^ 2 / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) *
            ((|x| / 2) ^ n / (n.factorial : ℝ)) := by ring
      _ ≤ (1 / 4 : ℝ) * ((|x| / 2) ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hrat (by positivity)
  have hc_pos : 0 < (|x| / 2) ^ n / (n.factorial : ℝ) :=
    div_pos (pow_pos (div_pos (abs_pos.mpr hx) two_pos) n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  intro h0
  have heq : |Real.besselJ (n : ℤ) x| = |Real.besselJ ((n + 2 : ℕ) : ℤ) x| := by
    rw [sub_eq_zero.mp h0]
  linarith

private lemma integral_exp_cos_sub_mul_fourier (z θ : ℝ) (k : ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (z : ℂ) * (Real.cos (t - θ) : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * t)) =
      Complex.exp (-Complex.I * (k : ℂ) * θ) * Complex.exp (Complex.I * (k : ℂ) * (Real.pi / 2)) *
        (2 * (Real.pi : ℂ) * (Real.besselJ k z : ℂ)) := by
  let β : ℝ := θ - Real.pi / 2
  let g : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (z : ℂ) * Real.sin u - Complex.I * (k : ℂ) * u)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    dsimp [g]; rw [Real.sin_add_two_pi]
    rw [show Complex.I * (z : ℂ) * Real.sin u - Complex.I * (k : ℂ) * ((u + 2 * Real.pi : ℝ) : ℂ) =
        (Complex.I * (z : ℂ) * Real.sin u - Complex.I * (k : ℂ) * u) +
          ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift : (∫ t in (0 : ℝ)..(2 * Real.pi), g (t - β)) =
      2 * (Real.pi : ℂ) * (Real.besselJ k z : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_sub_right g β (a := 0) (b := 2 * Real.pi)
    have hper := hg_per.intervalIntegral_add_eq (-β) 0
    rw [zero_sub] at hcomp; rw [show -β + 2 * Real.pi = 2 * Real.pi - β by ring, zero_add] at hper
    rw [hcomp, hper, besselJ_int_eq_integral_two_pi]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi]
    dsimp only [g]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1; ring
  rw [← hshift, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hsin : Real.cos (t - θ) = Real.sin (t - β) := by
    rw [show t - β = (t - θ) + Real.pi / 2 by dsimp [β]; ring, Real.sin_add_pi_div_two]
  dsimp only [g]
  rw [hsin, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  dsimp only [β]
  push_cast
  ring

private lemma integral_normalDeriv_polar_mul_fourier (κ h : ℝ) (p : ℕ) (m : ℤ) (n : ℕ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
        normalDeriv (planeWave κ 0 (evenDir p m)) (polarVec h t) (polarVec 1 t) *
          Complex.exp (-Complex.I * (n : ℂ) * t)) =
      (Real.pi : ℂ) * (κ : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) *
        ((Real.besselJ ((n : ℤ) - 1 : ℤ) (κ * h) : ℂ) -
          (Real.besselJ ((n : ℤ) + 1 : ℤ) (κ * h) : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (dirAngle p m : ℂ)) := by
  let θ : ℝ := dirAngle p m
  have hsplit : ∀ t : ℝ,
      normalDeriv (planeWave κ 0 (evenDir p m)) (polarVec h t) (polarVec 1 t) *
          Complex.exp (-Complex.I * (n : ℂ) * t) =
        (Complex.I * (κ : ℂ) / 2 * Complex.exp (-Complex.I * θ)) *
          (Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ) * (Real.cos (t - θ) : ℂ)) *
            Complex.exp (-Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) * t)) +
        (Complex.I * (κ : ℂ) / 2 * Complex.exp (Complex.I * θ)) *
          (Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ) * (Real.cos (t - θ) : ℂ)) *
            Complex.exp (-Complex.I * (((n : ℤ) + 1 : ℤ) : ℂ) * t)) := fun t ↦ by
    rw [normalDeriv_planeWave_evenDir, planeWave_def, sub_zero, evenDir_def, polarVec_inner,
      ← Real.cos_neg (θ - t), neg_sub]
    have hcosC : (Real.cos (t - θ) : ℂ) =
        (Complex.exp (Complex.I * ((t - θ : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((t - θ : ℝ) : ℂ))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, mul_comm ((t - θ : ℝ) : ℂ) Complex.I,
        neg_mul, mul_comm ((t - θ : ℝ) : ℂ) Complex.I, ← neg_mul]
    have hexp1 :
        Complex.exp (Complex.I * ((t - θ : ℝ) : ℂ)) * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * (θ : ℂ)) *
          Complex.exp (-Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 :
        Complex.exp (-Complex.I * ((t - θ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) *
          Complex.exp (-Complex.I * (((n : ℤ) + 1 : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hpre : Complex.I * (κ : ℂ) *
        Complex.exp (Complex.I * (κ : ℂ) * ((1 * h * Real.cos (t - θ) : ℝ) : ℂ)) =
        Complex.I * (κ : ℂ) *
          Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ) * (Real.cos (t - θ) : ℂ)) := by
      congr 2; push_cast; ring
    rw [hpre]; conv_lhs => rw [show Complex.I * (κ : ℂ) *
        Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ) * (Real.cos (t - θ) : ℂ)) *
        (Real.cos (t - θ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) =
      Complex.I * (κ : ℂ) * Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ) * (Real.cos (t - θ) : ℂ)) *
        ((Complex.exp (Complex.I * ((t - θ : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((t - θ : ℝ) : ℂ))) / 2) *
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) by rw [hcosC]]
    have hsum12 :
        Complex.I * (κ : ℂ) *
            Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ) * (Real.cos (t - θ) : ℂ)) *
            ((Complex.exp (Complex.I * ((t - θ : ℝ) : ℂ)) +
              Complex.exp (-Complex.I * ((t - θ : ℝ) : ℂ))) / 2) *
            Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) =
          (Complex.I * (κ : ℂ) / 2) *
            Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ) * (Real.cos (t - θ) : ℂ)) *
            (Complex.exp (Complex.I * ((t - θ : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) +
              Complex.exp (-Complex.I * ((t - θ : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) := by ring
    rw [hsum12, hexp1, hexp2]; ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_cos_sub_mul_fourier (κ * h) θ ((n : ℤ) - 1),
    integral_exp_cos_sub_mul_fourier (κ * h) θ ((n : ℤ) + 1)]
  have hm_pi : Complex.exp (Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) * (Real.pi / 2)) =
      -Complex.I * Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) := by
    rw [show Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) * (Real.pi / 2) =
        Complex.I * (n : ℂ) * (Real.pi / 2) + (-(Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]; ring
  have hp_pi : Complex.exp (Complex.I * (((n : ℤ) + 1 : ℤ) : ℂ) * (Real.pi / 2)) =
      Complex.I * Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) := by
    rw [show Complex.I * (((n : ℤ) + 1 : ℤ) : ℂ) * (Real.pi / 2) =
        Complex.I * (n : ℂ) * (Real.pi / 2) + ((Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring
  have hm_th : Complex.exp (-Complex.I * θ) *
      Complex.exp (-Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) * θ) =
      Complex.exp (-Complex.I * (n : ℂ) * θ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hp_th : Complex.exp (Complex.I * θ) *
      Complex.exp (-Complex.I * (((n : ℤ) + 1 : ℤ) : ℂ) * θ) =
      Complex.exp (-Complex.I * (n : ℂ) * θ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hm_pi, hp_pi]
  have h1 : (Complex.I * (κ : ℂ) / 2 * Complex.exp (-Complex.I * θ)) *
      (Complex.exp (-Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) * θ) *
        (-Complex.I * Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2))) *
        (2 * (Real.pi : ℂ) * (Real.besselJ ((n : ℤ) - 1 : ℤ) (κ * h) : ℂ))) =
      (Real.pi : ℂ) * (κ : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) *
        (Real.besselJ ((n : ℤ) - 1 : ℤ) (κ * h) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * θ) := by
    rw [← hm_th]; ring_nf; rw [Complex.I_sq]; ring
  have h2 : (Complex.I * (κ : ℂ) / 2 * Complex.exp (Complex.I * θ)) *
      (Complex.exp (-Complex.I * (((n : ℤ) + 1 : ℤ) : ℂ) * θ) *
        (Complex.I * Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2))) *
        (2 * (Real.pi : ℂ) * (Real.besselJ ((n : ℤ) + 1 : ℤ) (κ * h) : ℂ))) =
      -((Real.pi : ℂ) * (κ : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) *
        (Real.besselJ ((n : ℤ) + 1 : ℤ) (κ * h) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * θ)) := by
    rw [← hp_th]; ring_nf; rw [Complex.I_sq]; ring
  rw [h1, h2]; simp only [θ]; ring

/-- For `κ ≠ 0` and `h > 0`, `diskStiffnessMatrix κ h p` is strictly positive definite. -/
theorem posDef_diskStiffnessMatrix {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) (p : ℕ) :
    (diskStiffnessMatrix κ h p).PosDef := by
  have hHerm : (diskStiffnessMatrix κ h p).IsHermitian := by
    rw [diskStiffnessMatrix_def]; exact isHermitian_stiffnessMatrix _ _ _ _
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun α hα ↦ ?_
  let Φ : Fin p → ℝ → ℂ := fun m t ↦
    normalDeriv (planeWave κ 0 (evenDir p m.1)) (polarVec h t) (polarVec 1 t)
  have hΦ : ∀ m, Continuous (Φ m) := fun m ↦ by
    have hfun : Φ m = fun t ↦ Complex.I * (κ : ℂ) *
        Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ) * (Real.cos (t - dirAngle p m.1) : ℂ)) *
        (Real.cos (dirAngle p m.1 - t) : ℂ) := funext fun t ↦ by
      dsimp only [Φ]
      rw [normalDeriv_planeWave_evenDir, planeWave_def, sub_zero,
        evenDir_def, polarVec_inner, ← Real.cos_neg (dirAngle p m.1 - t), neg_sub]
      congr 2; push_cast; ring
    rw [hfun]; fun_prop
  have hM : ∀ m ℓ, diskStiffnessMatrix κ h p m ℓ =
      ∫ t in (0 : ℝ)..(2 * Real.pi), Φ m t * star (Φ ℓ t) * (h : ℂ) := fun m ↦ fun ℓ ↦ by
    rw [diskStiffnessMatrix_def, stiffnessMatrix_apply, diskBoundary_def,
      boundaryLineIntegral_singleton]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp [Φ, evenDirFin_apply, curveOutwardNormal_polarVec hh t, curveSpeed_polarVec hh t]
  let β : Fin p → ℂ := fun m ↦ star (α m)
  let F : ℝ → ℂ := fun t ↦ ∑ m : Fin p, β m * Φ m t
  have hF_cont : Continuous F :=
    continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul (hΦ m)
  have hquad : star α ⬝ᵥ (diskStiffnessMatrix κ h p *ᵥ α) =
      ((h * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖F t‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hM]
    have hrow : ∀ m : Fin p, star (α m) * (∑ ℓ : Fin p,
          (∫ t in (0 : ℝ)..(2 * Real.pi), Φ m t * star (Φ ℓ t) * (h : ℂ)) * α ℓ) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), star (α m) * Φ m t * star (F t) * (h : ℂ) := fun m ↦ by
      rw [Finset.mul_sum]
      have hinner : ∀ ℓ : Fin p, star (α m) * ((∫ t in (0 : ℝ)..(2 * Real.pi),
            Φ m t * star (Φ ℓ t) * (h : ℂ)) * α ℓ) =
          ∫ t in (0 : ℝ)..(2 * Real.pi), star (α m) * Φ m t * (α ℓ * star (Φ ℓ t)) * (h : ℂ) :=
        fun ℓ ↦ by
          rw [← mul_assoc, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_mul_const]
          exact intervalIntegral.integral_congr fun t _ ↦ by ring
      simp_rw [hinner]
      rw [← intervalIntegral.integral_finsetSum (μ := volume)
        (f := fun ℓ t ↦ star (α m) * Φ m t * (α ℓ * star (Φ ℓ t)) * (h : ℂ)) fun ℓ _ ↦
        ((((continuous_const.mul (hΦ m)).mul (continuous_const.mul
          (continuous_star.comp (hΦ ℓ)))).mul continuous_const).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [F, β, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    simp_rw [hrow]
    rw [← intervalIntegral.integral_finsetSum (μ := volume)
      (f := fun m t ↦ star (α m) * Φ m t * star (F t) * (h : ℂ)) fun m _ ↦
      (((continuous_const.mul (hΦ m)).mul (continuous_star.comp hF_cont)).mul
        continuous_const).intervalIntegrable _ _]
    have hcongr : (∫ t in (0 : ℝ)..(2 * Real.pi),
        ∑ m : Fin p, star (α m) * Φ m t * star (F t) * (h : ℂ)) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), ((‖F t‖ ^ 2 : ℝ) : ℂ)) * (h : ℂ) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      change F t * star (F t) * (h : ℂ) = ((‖F t‖ ^ 2 : ℝ) : ℂ) * (h : ℂ)
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hcongr, intervalIntegral.integral_ofReal]; push_cast; ring
  rw [hquad, Complex.zero_lt_real]
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hα
  have hβ_ne : β ≠ 0 := Function.ne_iff.mpr ⟨m₀, star_ne_zero.mpr hm₀⟩
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖F t‖ ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  refine mul_pos hh (lt_of_le_of_ne hint_nonneg fun hint_zero ↦ ?_)
  have hF_zero : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), F t = 0 := by
    have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae Real.two_pi_pos.le
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((by fun_prop : Continuous fun t ↦ ‖F t‖ ^ 2).intervalIntegrable _ _)).mp hint_zero.symm
    have hIoo := MeasureTheory.Measure.eqOn_open_of_ae_eq
      (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) hae)
      isOpen_Ioo (by fun_prop : Continuous fun t : ℝ ↦ ‖F t‖ ^ 2).continuousOn continuousOn_const
    intro t ht; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hIoo ht))
  have hmode : ∀ n : ℕ,
      (Real.besselJ ((n : ℤ) - 1 : ℤ) (κ * h) - Real.besselJ ((n : ℤ) + 1 : ℤ) (κ * h) : ℝ) *
        (∑ m : Fin p, β m * Complex.exp (-Complex.I * (n : ℂ) * (dirAngle p m.1 : ℂ))) = 0 := by
    intro n
    have hintF :
        (∫ t in (0 : ℝ)..(2 * Real.pi), F t * Complex.exp (-Complex.I * (n : ℂ) * t)) = 0 := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        rw [hF_zero t ht, zero_mul]
    rw [show (fun t ↦ F t * Complex.exp (-Complex.I * (n : ℂ) * t)) =
        fun t ↦ ∑ m : Fin p, β m * (Φ m t * Complex.exp (-Complex.I * (n : ℂ) * t)) from
        funext fun t ↦ by simp only [F, Finset.sum_mul, mul_assoc],
      intervalIntegral.integral_finsetSum (μ := volume)
        (f := fun m t ↦ β m * (Φ m t * Complex.exp (-Complex.I * (n : ℂ) * t))) fun m _ ↦
        ((hΦ m).mul (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-Complex.I * (n : ℂ) * t))).const_mul _ |>.intervalIntegrable _ _] at hintF
    simp_rw [intervalIntegral.integral_const_mul, Φ,
      integral_normalDeriv_polar_mul_fourier] at hintF
    have hfac : (∑ m : Fin p, β m *
          ((Real.pi : ℂ) * (κ : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) *
            ((Real.besselJ ((n : ℤ) - 1 : ℤ) (κ * h) : ℂ) -
              (Real.besselJ ((n : ℤ) + 1 : ℤ) (κ * h) : ℂ)) *
            Complex.exp (-Complex.I * (n : ℂ) * (dirAngle p m.1 : ℂ)))) =
        ((Real.pi : ℂ) * (κ : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2))) *
          (((Real.besselJ ((n : ℤ) - 1 : ℤ) (κ * h) -
              Real.besselJ ((n : ℤ) + 1 : ℤ) (κ * h) : ℝ) : ℂ) *
            ∑ m : Fin p, β m * Complex.exp (-Complex.I * (n : ℂ) * (dirAngle p m.1 : ℂ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by
        rw [Complex.ofReal_sub]; ring
    rw [hfac] at hintF
    have hpref_ne :
        (Real.pi : ℂ) * (κ : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (Real.pi / 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (Complex.ofReal_ne_zero.mpr hκ)) (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp hintF).resolve_left hpref_ne
  let ζ : Fin p → ℂ := fun m ↦ Complex.exp (-Complex.I * (dirAngle p m.1 : ℂ))
  have hinj_ζ : Function.Injective ζ := fun m₁ m₂ heq ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have hmul_I : ((-dirAngle p m₁.1 : ℝ) : ℂ) * Complex.I =
        ((-dirAngle p m₂.1 + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination hk
    have hreal0 := Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hmul_I)
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₁.pos.ne'
    have hpiR : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    simp only [dirAngle_def, Int.cast_natCast] at hreal0
    have hint : (m₂.1 : ℤ) - (m₁.1 : ℤ) = k * (p : ℤ) := by
      exact_mod_cast (by have hmul := congrArg (fun x : ℝ ↦ x * (p : ℝ) / (2 * Real.pi)) hreal0
                         field_simp [hpR, hpiR] at hmul; linarith :
        (m₂.1 : ℝ) - (m₁.1 : ℝ) = (k : ℝ) * (p : ℝ))
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hkneg | hkpos
      · have : k * (p : ℤ) ≤ -(p : ℤ) := by nlinarith
        omega
      · have : (p : ℤ) ≤ k * (p : ℤ) := by nlinarith
        omega
    subst hk0; exact Fin.ext (by omega)
  have hdet_ne : ((Matrix.vandermonde ζ)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj_ζ
  obtain ⟨r₀, hr₀⟩ :=
    Function.ne_iff.mp (fun hv0 ↦ hβ_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hv0))
  have hdft_ne :
      ∑ m : Fin p, β m * Complex.exp (-Complex.I * (r₀.1 : ℂ) * (dirAngle p m.1 : ℂ)) ≠ 0 :=
    fun hsum0 ↦ hr₀ (by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply, ζ]
      rw [← hsum0]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Complex.exp_nat_mul, mul_comm (β m)]; congr 2; ring)
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * ((κ * h) / 2) ^ 2 + 3)
  let N : ℕ := r₀.1 + (k + 1) * p
  have hp_pos : 0 < p := m₀.pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hper_sum : (∑ m : Fin p, β m * Complex.exp (-Complex.I * (N : ℂ) * (dirAngle p m.1 : ℂ))) =
      ∑ m : Fin p, β m * Complex.exp (-Complex.I * (r₀.1 : ℂ) * (dirAngle p m.1 : ℂ)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      congr 1; let q : ℤ := -((k + 1 : ℕ) * m.1 : ℤ)
      have hexp_eq : -Complex.I * (N : ℂ) * (dirAngle p m.1 : ℂ) =
          -Complex.I * (r₀.1 : ℂ) * (dirAngle p m.1 : ℂ) +
            (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [N, q, dirAngle_def, Int.cast_natCast]; push_cast; field_simp [hpC]; ring
      rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I q, mul_one]
  have hJN_zero :
      Real.besselJ ((N : ℤ) - 1 : ℤ) (κ * h) - Real.besselJ ((N : ℤ) + 1 : ℤ) (κ * h) = 0 := by
    have hmN := hmode N; rw [hper_sum] at hmN
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmN).resolve_right hdft_ne)
  have hN_ge : 1 ≤ N := Nat.le_trans (Nat.mul_pos (Nat.succ_pos k) hp_pos) (Nat.le_add_left _ _)
  let n₀ : ℕ := N - 1
  have hk_le_n₀ : 4 * ((κ * h) / 2) ^ 2 + 2 ≤ (n₀ : ℝ) := by
    have hk_le_N : (k + 1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast
        Nat.le_trans (by simpa using Nat.mul_le_mul_left (k + 1) hp_pos) (Nat.le_add_left _ _)
    have hn₀_eq : (n₀ : ℝ) = (N : ℝ) - 1 := by
      dsimp [n₀]; rw [Nat.cast_sub hN_ge, Nat.cast_one]
    linarith
  have hn₀_m : ((n₀ : ℤ)) = (N : ℤ) - 1 := by omega
  have hn₀_p : ((n₀ + 2 : ℕ) : ℤ) = (N : ℤ) + 1 := by omega
  rw [← hn₀_m, ← hn₀_p] at hJN_zero
  exact besselJ_sub_add_two_ne_zero_of_large (mul_ne_zero hκ hh.ne') hk_le_n₀ hJN_zero

/-- Pointwise Bessel Fourier series of `diskStiffnessGenFun κ h x`. -/
theorem hasSum_diskStiffnessGenFun (κ h x : ℝ) :
    HasSum (fun k : ℤ ↦
        (((1 / 4 : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (Real.besselJ (2 * k + 2 : ℤ) (2 * κ * h * Real.sin t) +
            Real.besselJ (2 * k - 2 : ℤ) (2 * κ * h * Real.sin t) +
            2 * Real.besselJ (2 * k : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * x))
      (diskStiffnessGenFun κ h x : ℂ) := by
  let B : ℝ := 2 * κ * h
  let d₀ : ℤ → ℂ := fun k ↦
    (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.besselJ (2 * k : ℤ) (B * Real.sin t) : ℝ) : ℂ)
  let d₂ : ℤ → ℂ := fun k ↦
    (((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.besselJ (2 * k : ℤ) (B * Real.sin t) * Real.cos (2 * t) : ℝ) : ℂ)
  have h0 : HasSum (fun k : ℤ ↦ d₀ k * Complex.exp (Complex.I * (k : ℂ) * x))
      (Real.besselJ 0 (B * Real.sin (x / 2)) : ℂ) := by
    simpa [d₀] using hasSum_besselJ_two_mul_sin_half B 0 x
  have h2 : HasSum (fun k : ℤ ↦ d₂ k * Complex.exp (Complex.I * (k : ℂ) * x))
      (Real.besselJ 2 (B * Real.sin (x / 2)) : ℂ) := by
    simpa [d₂] using hasSum_besselJ_two_mul_sin_half B 1 x
  have hcos_plus : HasSum (fun k : ℤ ↦
      ((1 / 2 : ℂ) * d₀ (k - 1)) * Complex.exp (Complex.I * (k : ℂ) * x))
      ((1 / 2 : ℂ) * Complex.exp (Complex.I * (x : ℂ)) *
        (Real.besselJ 0 (B * Real.sin (x / 2)) : ℂ)) := by
    have hs := h0.mul_left ((1 / 2 : ℂ) * Complex.exp (Complex.I * (x : ℂ)))
    rw [← (Equiv.subRight (1 : ℤ)).hasSum_iff] at hs
    refine hs.congr_fun fun k ↦ ?_
    dsimp [Function.comp_def]
    have hkx : Complex.I * (k : ℂ) * (x : ℂ) =
        Complex.I * (x : ℂ) + Complex.I * ((k - 1 : ℤ) : ℂ) * (x : ℂ) := by
      push_cast; ring
    rw [show Equiv.subRight (1 : ℤ) k = k - 1 from rfl, hkx, Complex.exp_add]; ring
  have hcos_minus : HasSum (fun k : ℤ ↦
      ((1 / 2 : ℂ) * d₀ (k + 1)) * Complex.exp (Complex.I * (k : ℂ) * x))
      ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (x : ℂ)) *
        (Real.besselJ 0 (B * Real.sin (x / 2)) : ℂ)) := by
    have hs := h0.mul_left ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (x : ℂ)))
    rw [← (Equiv.addRight (1 : ℤ)).hasSum_iff] at hs
    refine hs.congr_fun fun k ↦ ?_
    dsimp [Function.comp_def]
    have hkx : Complex.I * (k : ℂ) * (x : ℂ) =
        -Complex.I * (x : ℂ) + Complex.I * ((k + 1 : ℤ) : ℂ) * (x : ℂ) := by
      push_cast; ring
    rw [hkx, Complex.exp_add]; ring
  have hcos_sum : HasSum (fun k : ℤ ↦
      ((1 / 2 : ℂ) * (d₀ (k - 1) + d₀ (k + 1))) * Complex.exp (Complex.I * (k : ℂ) * x))
      ((Real.cos x : ℂ) * (Real.besselJ 0 (B * Real.sin (x / 2)) : ℂ)) := by
    convert hcos_plus.add hcos_minus using 1
    · ext k; ring
    · rw [Complex.ofReal_cos, Complex.cos, mul_comm (x : ℂ) Complex.I, neg_mul,
        mul_comm (x : ℂ) Complex.I, ← neg_mul]; ring
  have htot := (hcos_sum.add h2).mul_left ((Real.pi * κ ^ 2 * h : ℝ) : ℂ)
  have hgen_eq : ((Real.pi * κ ^ 2 * h : ℝ) : ℂ) * ((Real.cos x : ℂ) *
        (Real.besselJ 0 (B * Real.sin (x / 2)) : ℂ) +
        (Real.besselJ 2 (B * Real.sin (x / 2)) : ℂ)) = (diskStiffnessGenFun κ h x : ℂ) := by
    rw [diskStiffnessGenFun_def]; dsimp [B]; push_cast; ring
  rw [hgen_eq] at htot
  refine htot.congr_fun fun k ↦ ?_
  have hc1 : Continuous fun t : ℝ ↦ Real.besselJ (2 * k + 2 : ℤ) (B * Real.sin t) :=
    (Real.continuous_besselJ_int _).comp (by fun_prop)
  have hc2 : Continuous fun t : ℝ ↦ Real.besselJ (2 * k - 2 : ℤ) (B * Real.sin t) :=
    (Real.continuous_besselJ_int _).comp (by fun_prop)
  have hc3 :
      Continuous fun t : ℝ ↦ 2 * Real.besselJ (2 * k : ℤ) (B * Real.sin t) * Real.cos (2 * t) :=
    (continuous_const.mul ((Real.continuous_besselJ_int _).comp (by fun_prop))).mul (by fun_prop)
  have hc12 : Continuous fun t : ℝ ↦
      Real.besselJ (2 * k + 2 : ℤ) (B * Real.sin t) +
        Real.besselJ (2 * k - 2 : ℤ) (B * Real.sin t) :=
    hc1.add hc2
  have hint_eq : (∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * k + 2 : ℤ) (B * Real.sin t) +
          Real.besselJ (2 * k - 2 : ℤ) (B * Real.sin t) +
          2 * Real.besselJ (2 * k : ℤ) (B * Real.sin t) * Real.cos (2 * t))) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.besselJ (2 * (k + 1) : ℤ) (B * Real.sin t)) +
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.besselJ (2 * (k - 1) : ℤ) (B * Real.sin t)) +
      2 * ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * k : ℤ) (B * Real.sin t) * Real.cos (2 * t) := by
    rw [intervalIntegral.integral_add (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      show (2 * k + 2 : ℤ) = 2 * (k + 1) by ring, show (2 * k - 2 : ℤ) = 2 * (k - 1) by ring]
    congr 1; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [B, d₀, d₂] at hint_eq ⊢
  rw [hint_eq]; push_cast; field_simp [hpiC]; ring

private lemma abs_diskStiffness_piece_le (κ h : ℝ) (k : ℤ) :
    |(1 / 4 : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * k + 2 : ℤ) (2 * κ * h * Real.sin t) +
          Real.besselJ (2 * k - 2 : ℤ) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (2 * k : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t))| ≤
      (Real.pi / 2) * κ ^ 2 * |h| *
        (|κ * h| ^ (2 * k + 2).natAbs / ((2 * k + 2).natAbs.factorial : ℝ) +
          |κ * h| ^ (2 * k - 2).natAbs / ((2 * k - 2).natAbs.factorial : ℝ) +
          2 * (|κ * h| ^ (2 * k).natAbs / ((2 * k).natAbs.factorial : ℝ))) := by
  let u : ℝ := |κ * h|
  have habs_int : ∀ n : ℤ, ∀ t : ℝ,
      |Real.besselJ n (2 * κ * h * Real.sin t)| ≤ u ^ n.natAbs / (n.natAbs.factorial : ℝ) := by
    intro n t
    have hb := abs_besselJ_int_sin_le n (2 * κ * h) t
    rwa [show |2 * κ * h| / 2 = u by
      dsimp [u]; rw [show 2 * κ * h = 2 * (κ * h) by ring, abs_mul, abs_of_pos two_pos,
        mul_div_cancel_left₀ _ two_ne_zero]] at hb
  rw [show (1 / 4 : ℝ) * κ ^ 2 * h = ((1 / 4 : ℝ) * κ ^ 2) * h by ring, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * κ ^ 2)]
  have hint_le : |∫ t in (0 : ℝ)..(2 * Real.pi),
      (Real.besselJ (2 * k + 2 : ℤ) (2 * κ * h * Real.sin t) +
        Real.besselJ (2 * k - 2 : ℤ) (2 * κ * h * Real.sin t) +
        2 * Real.besselJ (2 * k : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t))| ≤
      2 * Real.pi *
        (u ^ (2 * k + 2).natAbs / ((2 * k + 2).natAbs.factorial : ℝ) +
          u ^ (2 * k - 2).natAbs / ((2 * k - 2).natAbs.factorial : ℝ) +
          2 * (u ^ (2 * k).natAbs / ((2 * k).natAbs.factorial : ℝ))) := by
    refine (intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans ?_
    have hconst : (∫ _ in (0 : ℝ)..(2 * Real.pi),
        u ^ (2 * k + 2).natAbs / ((2 * k + 2).natAbs.factorial : ℝ) +
          u ^ (2 * k - 2).natAbs / ((2 * k - 2).natAbs.factorial : ℝ) +
          2 * (u ^ (2 * k).natAbs / ((2 * k).natAbs.factorial : ℝ))) =
        2 * Real.pi *
          (u ^ (2 * k + 2).natAbs / ((2 * k + 2).natAbs.factorial : ℝ) +
            u ^ (2 * k - 2).natAbs / ((2 * k - 2).natAbs.factorial : ℝ) +
            2 * (u ^ (2 * k).natAbs / ((2 * k).natAbs.factorial : ℝ))) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← hconst]
    have hcont : Continuous fun t : ℝ ↦
        Real.besselJ (2 * k + 2 : ℤ) (2 * κ * h * Real.sin t) +
          Real.besselJ (2 * k - 2 : ℤ) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (2 * k : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t) :=
      (((Real.continuous_besselJ_int _).comp (by fun_prop)).add
        ((Real.continuous_besselJ_int _).comp (by fun_prop))).add
        ((continuous_const.mul ((Real.continuous_besselJ_int _).comp (by fun_prop))).mul
          (by fun_prop))
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (hcont.abs.intervalIntegrable _ _)
      intervalIntegrable_const fun t _ ↦ ?_
    have h3 : |2 * Real.besselJ (2 * k : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t)| ≤
        2 * (u ^ (2 * k).natAbs / ((2 * k).natAbs.factorial : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)).trans (habs_int _ t)) two_pos.le
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (habs_int _ t) (habs_int _ t))) h3)
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)

/-- Exact Bessel aliasing formula for `diskStiffnessMatrix`. -/
theorem circulantEig_diskStiffnessMatrix_eq_tsum_besselJ {κ h : ℝ} (hh : 0 < h) {p : ℕ}
    (q : Fin p) :
    circulantEig (diskStiffnessMatrix κ h p) q =
      (p : ℂ) * ∑' m : ℤ,
        (((1 / 4 : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
          (Real.besselJ (2 * ((q.1 : ℤ) + m * p) + 2 : ℤ) (2 * κ * h * Real.sin t) +
            Real.besselJ (2 * ((q.1 : ℤ) + m * p) - 2 : ℤ) (2 * κ * h * Real.sin t) +
            2 * Real.besselJ (2 * ((q.1 : ℤ) + m * p) : ℤ) (2 * κ * h * Real.sin t) *
              Real.cos (2 * t)) : ℝ) : ℂ) := by
  have : NeZero p := ⟨q.pos.ne'⟩
  rw [circulantEig_diskStiffnessMatrix hh q]
  have hswap : (∑ j : Fin p, (diskStiffnessGenFun κ h (dirAngle p j.1) : ℂ) *
        Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ))) =
      ∑ j : Fin p, (diskStiffnessGenFun κ h (dirAngle p j.1) : ℂ) *
        Complex.exp (-Complex.I * ((q.1 : ℤ) : ℂ) * (dirAngle p j.1 : ℂ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [exp_neg_I_mul_dirAngle_comm j q, Int.cast_natCast]
  rw [hswap]
  exact poisson_aliasing_fourierSeries (p := p) (fun x ↦ hasSum_diskStiffnessGenFun κ h x)
    (q.1 : ℤ)

/-- Asymptotic factorial bound for the stiffness Fourier integral at mode `s ≥ 1`. -/
theorem abs_fourier_diskStiffnessGenFun_cos_le (κ h : ℝ) (p : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    |((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskStiffnessGenFun κ h x * Real.cos ((s : ℝ) * x)| ≤
      (Real.pi / 2) * κ ^ 2 * |h| * (p : ℝ) *
        (|κ * h| ^ (2 * s + 2) / ((2 * s + 2).factorial : ℝ) +
          |κ * h| ^ (2 * s - 2) / ((2 * s - 2).factorial : ℝ) +
          2 * (|κ * h| ^ (2 * s) / ((2 * s).factorial : ℝ))) := by
  have hf := fourier_diskStiffnessGenFun_cos κ h p (s : ℤ)
  rw [Int.cast_natCast] at hf
  rw [hf, show (1 / 4 : ℝ) * (p : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
      (Real.besselJ (2 * (s : ℤ) + 2 : ℤ) (2 * κ * h * Real.sin t) +
        Real.besselJ (2 * (s : ℤ) - 2 : ℤ) (2 * κ * h * Real.sin t) +
        2 * Real.besselJ (2 * (s : ℤ) : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t)) =
      (p : ℝ) * ((1 / 4 : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * (s : ℤ) + 2 : ℤ) (2 * κ * h * Real.sin t) +
          Real.besselJ (2 * (s : ℤ) - 2 : ℤ) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (2 * (s : ℤ) : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t))) by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
  have hpiece := abs_diskStiffness_piece_le κ h (s : ℤ)
  rw [show (2 * (s : ℤ) + 2).natAbs = 2 * s + 2 by omega,
    show (2 * (s : ℤ) - 2).natAbs = 2 * s - 2 by omega,
    show (2 * (s : ℤ)).natAbs = 2 * s by omega] at hpiece
  exact (mul_le_mul_of_nonneg_left hpiece (Nat.cast_nonneg p)).trans_eq (by ring)

/-- Rapid decay of the stiffness Fourier integral to `0` as `s → ∞`. -/
theorem tendsto_fourier_diskStiffnessGenFun_cos_zero (κ h : ℝ) (p : ℕ) :
    Filter.Tendsto (fun s : ℕ ↦ ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskStiffnessGenFun κ h x * Real.cos ((s : ℝ) * x))
      Filter.atTop (nhds 0) := by
  have hpow := (Real.summable_pow_div_factorial |κ * h|).tendsto_atTop_zero
  have hp2 : Filter.Tendsto
      (fun s : ℕ ↦ |κ * h| ^ (2 * s + 2) / ((2 * s + 2).factorial : ℝ)) Filter.atTop (nhds 0) :=
    hpow.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦
      ⟨N, fun s (hs : N ≤ s) ↦ show N ≤ 2 * s + 2 by omega⟩)
  have hm2 : Filter.Tendsto
      (fun s : ℕ ↦ |κ * h| ^ (2 * s - 2) / ((2 * s - 2).factorial : ℝ)) Filter.atTop (nhds 0) :=
    hpow.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦
      ⟨N + 1, fun s (hs : N + 1 ≤ s) ↦ show N ≤ 2 * s - 2 by omega⟩)
  have h0 : Filter.Tendsto
      (fun s : ℕ ↦ |κ * h| ^ (2 * s) / ((2 * s).factorial : ℝ)) Filter.atTop (nhds 0) :=
    hpow.comp (Filter.tendsto_atTop_atTop.mpr fun N ↦
      ⟨N, fun s (hs : N ≤ s) ↦ show N ≤ 2 * s by omega⟩)
  have hbd : Filter.Tendsto (fun s : ℕ ↦ (Real.pi / 2) * κ ^ 2 * |h| * (p : ℝ) *
      (|κ * h| ^ (2 * s + 2) / ((2 * s + 2).factorial : ℝ) +
        |κ * h| ^ (2 * s - 2) / ((2 * s - 2).factorial : ℝ) +
        2 * (|κ * h| ^ (2 * s) / ((2 * s).factorial : ℝ)))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul ((hp2.add hm2).add (tendsto_const_nhds.mul h0)))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd)
  filter_upwards [Filter.eventually_ge_atTop 1] with s hs
  rw [Real.norm_eq_abs]; exact abs_fourier_diskStiffnessGenFun_cos_le κ h p hs

/-- Lower bound `π * κ^2 * h ≤ ‖diskStiffnessMatrix κ h p‖` from the diagonal entry `(0, 0)`. -/
theorem pi_mul_kappa_sq_mul_h_le_l2_opNorm_diskStiffnessMatrix {κ h : ℝ} (hh : 0 < h)
    {p : ℕ} [NeZero p] : Real.pi * κ ^ 2 * h ≤ ‖diskStiffnessMatrix κ h p‖ := by
  have h00 : diskStiffnessMatrix κ h p 0 0 = ((Real.pi * κ ^ 2 * h : ℝ) : ℂ) := by
    rw [diskStiffnessMatrix_apply hh 0 0, sub_self, aCoeff_zero, mul_zero]
    have hj0 : Real.besselJ 0 0 = 1 := by
      have hc := Real.ofReal_besselJ_intCast 0 0
      rw [Int.cast_zero, Complex.ofReal_zero, Complex.besselJ_zero] at hc
      simp
    have hj2 : Real.besselJ 2 0 = 0 := besselJ_int_zero_of_ne_zero (n := 2) (by decide)
    simp [hj0, hj2]
  have hle := Matrix.norm_apply_le_l2_opNorm (diskStiffnessMatrix κ h p) (0 : Fin p) (0 : Fin p)
  rwa [h00, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle

/-- Quantitative upper bound on `‖circulantEig (diskStiffnessMatrix κ h p) ⟨L, ...⟩‖`. -/
theorem norm_circulantEig_diskStiffnessMatrix_le_of_two_mul_le {κ h : ℝ} (hh : 0 < h)
    {p L : ℕ} [NeZero p] (hL1 : 1 ≤ L) (hLp : 2 * L ≤ p) (hL_lt : L < p) :
    ‖circulantEig (diskStiffnessMatrix κ h p) ⟨L, hL_lt⟩‖ ≤
      (Real.pi / 2) * κ ^ 2 * h * (p : ℝ) * (1 + 2 * |κ * h| ^ 2 + |κ * h| ^ 4) *
        (1 + 2 * Real.exp (|κ * h| ^ 2)) *
        (|κ * h| ^ (2 * L - 2) / ((2 * L - 2).factorial : ℝ)) := by
  let u : ℝ := |κ * h|
  have hu_abs : |u| = u := abs_abs (κ * h)
  have h2L_sub : 2 * L - 2 = 2 * (L - 1) := by omega
  obtain ⟨hf_sum, hf_tsum⟩ := tsum_besselJ_aliasing_sub_one_bound u hL1 hLp
  simp only [hu_abs] at hf_sum hf_tsum
  have hterm_nat : ∀ n : ℕ, 1 ≤ n →
      u ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) +
        u ^ (2 * n - 2) / ((2 * n - 2).factorial : ℝ) +
        2 * (u ^ (2 * n) / ((2 * n).factorial : ℝ)) ≤
      (1 + 2 * u ^ 2 + u ^ 4) * (u ^ (2 * n - 2) / ((2 * n - 2).factorial : ℝ)) := fun n hn ↦ by
    have h1 : u ^ (2 * n) / ((2 * n).factorial : ℝ) ≤
        u ^ 2 * (u ^ (2 * n - 2) / ((2 * n - 2).factorial : ℝ)) := by
      have hpow : 2 * n = (2 * n - 2) + 2 := by omega
      rw [hpow, pow_add]
      calc u ^ (2 * n - 2) * u ^ 2 / (((2 * n - 2) + 2).factorial : ℝ)
          ≤ u ^ (2 * n - 2) * u ^ 2 / ((2 * n - 2).factorial : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
        _ = u ^ 2 * (u ^ (2 * n - 2) / ((2 * n - 2).factorial : ℝ)) := by ring
    have h2 : u ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) ≤
        u ^ 4 * (u ^ (2 * n - 2) / ((2 * n - 2).factorial : ℝ)) := by
      have hpow : 2 * n + 2 = (2 * n - 2) + 4 := by omega
      rw [hpow, pow_add]
      calc u ^ (2 * n - 2) * u ^ 4 / (((2 * n - 2) + 4).factorial : ℝ)
          ≤ u ^ (2 * n - 2) * u ^ 4 / ((2 * n - 2).factorial : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
        _ = u ^ 4 * (u ^ (2 * n - 2) / ((2 * n - 2).factorial : ℝ)) := by ring
    linarith
  have hk_ge : ∀ m : ℤ, 1 ≤ ((L : ℤ) + m * p).natAbs := fun m ↦ by
    have hZ : (L : ℤ) ≤ |((L : ℤ) + m * p)| := by
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := Nat.one_le_cast.mpr (NeZero.pos p)
      have hpZ : (p : ℤ) ≥ 2 * (L : ℤ) := by exact_mod_cast hLp
      rcases lt_trichotomy m 0 with hm | rfl | hm
      · have hmp : (p : ℤ) ≤ (-m) * (p : ℤ) := le_mul_of_one_le_left (by positivity) (by omega)
        have hneg_mp : (-m) * (p : ℤ) = -(m * (p : ℤ)) := by ring
        exact le_trans (by linarith) (neg_le_abs _)
      · simp
      · have : 0 ≤ m * (p : ℤ) := mul_nonneg hm.le (by positivity)
        exact le_trans (by linarith) (le_abs_self _)
    rw [← Int.natCast_natAbs] at hZ
    exact hL1.trans (Nat.cast_le.mp hZ)
  let C : ℝ := (Real.pi / 2) * κ ^ 2 * h * (1 + 2 * u ^ 2 + u ^ 4)
  have hterm_m_le : ∀ m : ℤ,
      ‖(((1 / 4 : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * ((L : ℤ) + m * p) + 2 : ℤ) (2 * κ * h * Real.sin t) +
          Real.besselJ (2 * ((L : ℤ) + m * p) - 2 : ℤ) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (2 * ((L : ℤ) + m * p) : ℤ) (2 * κ * h * Real.sin t) *
            Real.cos (2 * t)) : ℝ) : ℂ)‖ ≤
      C * (u ^ (2 * (((L : ℤ) + m * p).natAbs - 1)) /
        ((2 * (((L : ℤ) + m * p).natAbs - 1)).factorial : ℝ)) := by
    intro m
    set k : ℤ := (L : ℤ) + m * p
    set n : ℕ := k.natAbs
    have hn1 : 1 ≤ n := hk_ge m
    have hpiece := abs_diskStiffness_piece_le κ h k
    rw [abs_of_pos hh] at hpiece
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hset : ((2 * k + 2).natAbs = 2 * n + 2 ∧ (2 * k - 2).natAbs = 2 * n - 2) ∨
        ((2 * k + 2).natAbs = 2 * n - 2 ∧ (2 * k - 2).natAbs = 2 * n + 2) := by
      rcases le_or_gt 0 k with hk0 | hk0 <;> [left; right] <;> omega
    have hsum_eq : |κ * h| ^ (2 * k + 2).natAbs / ((2 * k + 2).natAbs.factorial : ℝ) +
          |κ * h| ^ (2 * k - 2).natAbs / ((2 * k - 2).natAbs.factorial : ℝ) +
          2 * (|κ * h| ^ (2 * k).natAbs / ((2 * k).natAbs.factorial : ℝ)) =
        u ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ) +
          u ^ (2 * n - 2) / ((2 * n - 2).factorial : ℝ) +
          2 * (u ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
      rcases hset with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; (rw [ha, hb]; ring)]
    rw [hsum_eq] at hpiece
    refine hpiece.trans ?_
    rw [show 2 * (n - 1) = 2 * n - 2 by omega]
    exact (mul_le_mul_of_nonneg_left (hterm_nat n hn1) (by positivity)).trans_eq
      (by dsimp [C]; ring)
  rw [circulantEig_diskStiffnessMatrix_eq_tsum_besselJ hh ⟨L, hL_lt⟩,
    norm_mul, Complex.norm_natCast]
  have hnorm_sum := (hf_sum.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_m_le
  have htsum_le : ‖∑' m : ℤ, (((1 / 4 : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * ((L : ℤ) + m * p) + 2 : ℤ) (2 * κ * h * Real.sin t) +
          Real.besselJ (2 * ((L : ℤ) + m * p) - 2 : ℤ) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (2 * ((L : ℤ) + m * p) : ℤ) (2 * κ * h * Real.sin t) *
            Real.cos (2 * t)) : ℝ) : ℂ)‖ ≤
      C * (1 + 2 * Real.exp (u ^ 2)) * (u ^ (2 * (L - 1)) / ((2 * (L - 1)).factorial : ℝ)) := by
    calc ‖∑' m : ℤ, (((1 / 4 : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
            (Real.besselJ (2 * ((L : ℤ) + m * p) + 2 : ℤ) (2 * κ * h * Real.sin t) +
              Real.besselJ (2 * ((L : ℤ) + m * p) - 2 : ℤ) (2 * κ * h * Real.sin t) +
              2 * Real.besselJ (2 * ((L : ℤ) + m * p) : ℤ) (2 * κ * h * Real.sin t) *
                Real.cos (2 * t)) : ℝ) : ℂ)‖
        ≤ ∑' m : ℤ, ‖(((1 / 4 : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
            (Real.besselJ (2 * ((L : ℤ) + m * p) + 2 : ℤ) (2 * κ * h * Real.sin t) +
              Real.besselJ (2 * ((L : ℤ) + m * p) - 2 : ℤ) (2 * κ * h * Real.sin t) +
              2 * Real.besselJ (2 * ((L : ℤ) + m * p) : ℤ) (2 * κ * h * Real.sin t) *
                Real.cos (2 * t)) : ℝ) : ℂ)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' m : ℤ, C * (u ^ (2 * (((L : ℤ) + m * p).natAbs - 1)) /
            ((2 * (((L : ℤ) + m * p).natAbs - 1)).factorial : ℝ)) :=
          Summable.tsum_le_tsum hterm_m_le hnorm_sum (hf_sum.mul_left C)
      _ = C * ∑' m : ℤ, (u ^ (2 * (((L : ℤ) + m * p).natAbs - 1)) /
            ((2 * (((L : ℤ) + m * p).natAbs - 1)).factorial : ℝ)) := tsum_mul_left
      _ ≤ C * ((1 + 2 * Real.exp (u ^ 2)) * (u ^ (2 * (L - 1)) / ((2 * (L - 1)).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hf_tsum (by positivity)
      _ = C * (1 + 2 * Real.exp (u ^ 2)) * (u ^ (2 * (L - 1)) / ((2 * (L - 1)).factorial : ℝ)) := by
          ring
  calc (p : ℝ) * ‖∑' m : ℤ, _‖
      ≤ (p : ℝ) * (C * (1 + 2 * Real.exp (u ^ 2)) *
          (u ^ (2 * (L - 1)) / ((2 * (L - 1)).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left htsum_le (Nat.cast_nonneg p)
    _ = _ := by dsimp [C, u]; rw [h2L_sub]; ring

/-- Upper bound on the Nyquist eigenvalue
`‖circulantEig (diskStiffnessMatrix κ h p) ⟨p / 2, ...⟩‖`. -/
theorem norm_circulantEig_diskStiffnessMatrix_half_le {κ h : ℝ} (hh : 0 < h)
    {p : ℕ} (hp : 2 ≤ p) :
    have : NeZero p := ⟨by omega⟩
    ‖circulantEig (diskStiffnessMatrix κ h p)
        ⟨p / 2, Nat.div_lt_self (by omega) (by decide)⟩‖ ≤
      (Real.pi / 2) * κ ^ 2 * h * (p : ℝ) * (1 + 2 * |κ * h| ^ 2 + |κ * h| ^ 4) *
        (1 + 2 * Real.exp (|κ * h| ^ 2)) *
        (|κ * h| ^ (2 * (p / 2) - 2) / ((2 * (p / 2) - 2).factorial : ℝ)) := by
  have : NeZero p := ⟨by omega⟩
  exact norm_circulantEig_diskStiffnessMatrix_le_of_two_mul_le hh (by omega) (by omega)
    (Nat.div_lt_self (by omega) (by decide))

/-- Explicit factorial lower bound on `(diskStiffnessMatrix κ h p).l2CondNumber` for `2 ≤ p`. -/
theorem factorial_le_l2CondNumber_diskStiffnessMatrix {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} (hp : 2 ≤ p) :
    (2⁻¹ * (1 + 2 * |κ * h| ^ 2 + |κ * h| ^ 4) * (1 + 2 * Real.exp (|κ * h| ^ 2)))⁻¹ *
        ((2 * (p / 2) - 2).factorial : ℝ) / ((p : ℝ) * |κ * h| ^ (2 * (p / 2) - 2)) ≤
      (diskStiffnessMatrix κ h p).l2CondNumber := by
  have : NeZero p := ⟨by omega⟩
  let q_half : Fin p := ⟨p / 2, Nat.div_lt_self (by omega) (by decide)⟩
  have hunit := (posDef_diskStiffnessMatrix hκ hh p).isUnit
  have hcond :=
    (isCirculantMatrix_diskStiffnessMatrix hh p).l2_opNorm_div_norm_circulantEig_le_l2CondNumber
      hunit q_half
  have hlam_pos : 0 < ‖circulantEig (diskStiffnessMatrix κ h p) q_half‖ :=
    norm_pos_iff.mpr
      ((isCirculantMatrix_diskStiffnessMatrix hh p).isUnit_iff_circulantEig_ne_zero.mp
        hunit q_half)
  have hukh_pos : 0 < |κ * h| := abs_pos.mpr (mul_ne_zero hκ hh.ne')
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hC_pos : 0 < (1 + 2 * |κ * h| ^ 2 + |κ * h| ^ 4) * (1 + 2 * Real.exp (|κ * h| ^ 2)) := by
    positivity
  have hfac : ((2 * (p / 2) - 2).factorial : ℝ) ≠ 0 := by positivity
  rw [show (2⁻¹ * (1 + 2 * |κ * h| ^ 2 + |κ * h| ^ 4) * (1 + 2 * Real.exp (|κ * h| ^ 2)))⁻¹ *
        ((2 * (p / 2) - 2).factorial : ℝ) / ((p : ℝ) * |κ * h| ^ (2 * (p / 2) - 2)) =
      (Real.pi * κ ^ 2 * h) /
        ((Real.pi / 2) * κ ^ 2 * h * (p : ℝ) * (1 + 2 * |κ * h| ^ 2 + |κ * h| ^ 4) *
          (1 + 2 * Real.exp (|κ * h| ^ 2)) *
          (|κ * h| ^ (2 * (p / 2) - 2) / ((2 * (p / 2) - 2).factorial : ℝ))) by
    field_simp [Real.pi_ne_zero, hκ, hh.ne', hp_pos.ne', hC_pos.ne', hukh_pos.ne', hfac]]
  have hlb := pi_mul_kappa_sq_mul_h_le_l2_opNorm_diskStiffnessMatrix (κ := κ) (p := p) hh
  exact (div_le_div₀ (by positivity) hlb hlam_pos
    (norm_circulantEig_diskStiffnessMatrix_half_le (κ := κ) hh hp)).trans hcond

/-- **Factorial conditioning blowup of the disk stiffness matrix**:
`(diskStiffnessMatrix κ h p).l2CondNumber → +∞`. -/
theorem tendsto_l2CondNumber_diskStiffnessMatrix_atTop {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) :
    Filter.Tendsto (fun p : ℕ ↦ (diskStiffnessMatrix κ h p).l2CondNumber)
      Filter.atTop Filter.atTop := by
  let u : ℝ := |κ * h|
  have hu_pos : 0 < u := abs_pos.mpr (mul_ne_zero hκ hh.ne')
  let c : ℝ := (2⁻¹ * (1 + 2 * u ^ 2 + u ^ 4) * (1 + 2 * Real.exp (u ^ 2)))⁻¹
  have hc_pos : 0 < c := by positivity
  have hsub : Filter.Tendsto
      (fun p : ℕ ↦ (2 * u) ^ (2 * (p / 2) - 2) / ((2 * (p / 2) - 2).factorial : ℝ))
      Filter.atTop (nhds 0) :=
    ((Real.summable_pow_div_factorial (2 * u)).tendsto_atTop_zero).comp
      (Filter.tendsto_atTop_atTop.mpr fun N ↦
        ⟨2 * N + 2, fun p (hp : 2 * N + 2 ≤ p) ↦ show N ≤ 2 * (p / 2) - 2 by omega⟩)
  have hsub_nhdsGT : Filter.Tendsto
      (fun p : ℕ ↦ (2 * u) ^ (2 * (p / 2) - 2) / ((2 * (p / 2) - 2).factorial : ℝ))
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub, Eventually.of_forall fun p ↦ Set.mem_Ioi.mpr (by positivity)⟩
  refine tendsto_atTop_mono' _ ?_
    (Filter.Tendsto.const_mul_atTop (div_pos hc_pos (by positivity : 0 < 4 * (1 + u ^ 2)))
      hsub_nhdsGT.inv_tendsto_nhdsGT_zero)
  filter_upwards [Filter.eventually_ge_atTop 4] with p hp
  have hpow_le : (p : ℝ) * u ^ (2 * (p / 2) - 2) ≤ 4 * (2 * u) ^ (2 * (p / 2) - 2) := by
    let r : ℕ := p / 2 - 1
    have h2r : 2 * (p / 2) - 2 = 2 * r := by omega
    have hp_le_pow : (p : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * r) := by
      exact_mod_cast (by omega : p ≤ 4 * (2 * r + 1)).trans
        (Nat.mul_le_mul_left 4 (two_mul_add_one_le_two_pow_two_mul r (by omega)))
    rw [h2r, mul_pow]
    exact (mul_le_mul_of_nonneg_right hp_le_pow (by positivity)).trans_eq (by ring)
  have h1u : (p : ℝ) * u ^ (2 * (p / 2) - 2) ≤ 4 * (1 + u ^ 2) * (2 * u) ^ (2 * (p / 2) - 2) :=
    hpow_le.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) (by positivity))
  refine le_trans ?_ (factorial_le_l2CondNumber_diskStiffnessMatrix hκ hh (by omega : 2 ≤ p))
  simp only [Pi.inv_apply]
  rw [inv_div]
  have hfac : ((2 * (p / 2) - 2).factorial : ℝ) ≠ 0 := by positivity
  have hden : 4 * (1 + u ^ 2) * (2 * u) ^ (2 * (p / 2) - 2) ≠ 0 := by positivity
  have hdiv : (c / (4 * (1 + u ^ 2))) *
        (((2 * (p / 2) - 2).factorial : ℝ) / (2 * u) ^ (2 * (p / 2) - 2)) =
      c * (((2 * (p / 2) - 2).factorial : ℝ) /
        (4 * (1 + u ^ 2) * (2 * u) ^ (2 * (p / 2) - 2))) := by
    field_simp [hden]
  rw [hdiv]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity) h1u) hc_pos.le).trans_eq (by ring)

end Papers.arxiv_2509_14500
