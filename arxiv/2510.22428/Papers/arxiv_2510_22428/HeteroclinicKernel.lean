module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Papers.arxiv_2510_22428.HeteroclinicMoments

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted Linearization Kernel Bound for `fPert`

Uniform comparison bound for the weighted linearization kernel of $\log \mathcal{T}_\lambda$
at `fPert p₁ p₂ u` around the exact affine reference $f_{\mathrm{ref}}(x) = 1 + x$
(`arXiv:2510.22428`).

## Main declarations
- `weightedKernelNorm_fPert_le`: for $0 < p_1$, $1 - 10p_1 < p_2 < 1$, $p_1 + R \le 1/5000$,
  and continuous $u$ with $|u| \le R$, the weighted $L^1$ norm of `linKernel (fPert p₁ p₂ u) a`
  is bounded uniformly on $(0, \infty)$ by $98/100 + 200000(p_1 + R)$.
-/

public section

namespace Papers.arxiv_2510_22428

open Filter MeasureTheory Set
open scoped Topology

private lemma tildeE_fPert_sub_fRef_le {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {a : ℝ} (ha : 0 < a) :
    |tildeE (fPert p₁ p₂ u) a - tildeE fRef a| ≤ 6000 * (p₁ + R) := by
  have hp1_le : p₁ ≤ 1 / 200 := by linarith
  have hR_le : R ≤ 1 / 200 := by linarith
  have hA := normMomentA_fPert_sub_fRef_le hp1_pos hp1_le hp2_low hp2_lt hR_le hu_cont hu ha
  have hC := normMomentC_fPert_sub_fRef_le hp1_pos hp1_le hp2_low hp2_lt hR_le hu_cont hu ha
  have hth := theta_fPert_sub_fRef_le hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu ha
  have hth_b := theta_fPert_bounds hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu ha
  have href := fRef_moment_bounds ha
  set A := normMomentA (fPert p₁ p₂ u) a; set Ar := normMomentA fRef a
  set C := normMomentC (fPert p₁ p₂ u) a; set Cr := normMomentC fRef a
  set th := theta (fPert p₁ p₂ u) a; set thr := theta fRef a
  have hA_b : 2 / 5 ≤ A ∧ A ≤ 2 := by
    rw [abs_le] at hA; constructor <;> linarith [href.1.1, href.1.2]
  have hC_b : 1 / 4 ≤ C ∧ C ≤ 2 := by
    rw [abs_le] at hC; constructor <;> linarith [href.2.2.1.1, href.2.2.1.2]
  have h1th : 1 / 4 ≤ 1 - th := by linarith [hth_b.2]
  have h1thr : 1 / 3 ≤ 1 - thr := by linarith [href.2.2.2.2]
  set u1 := th / (1 - th); set u0 := thr / (1 - thr)
  set v1 := A / C - 1; set v0 := Ar / Cr - 1
  have hu_diff : |u1 - u0| ≤ 3000 * (p₁ + R) := by
    have hpos : 0 < (1 - th) * (1 - thr) := mul_pos (by linarith) (by linarith)
    have heq : u1 - u0 = (th - thr) / ((1 - th) * (1 - thr)) := by
      dsimp [u1, u0]; field_simp [show 1 - th ≠ 0 by linarith, show 1 - thr ≠ 0 by linarith]; ring
    rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hden : (1 / 12 : ℝ) ≤ (1 - th) * (1 - thr) := by nlinarith
    calc |th - thr| ≤ 250 * (p₁ + R) := hth
      _ ≤ 3000 * (p₁ + R) * (1 / 12) := by linarith
      _ ≤ 3000 * (p₁ + R) * ((1 - th) * (1 - thr)) := by gcongr
  have hv_diff : |v1 - v0| ≤ 900 * (p₁ + R) := by
    have hC_pos : 0 < C := by linarith [hC_b.1]
    have hCr_pos : 0 < Cr := by linarith [href.2.2.1.1]
    have hpos : 0 < C * Cr := mul_pos hC_pos hCr_pos
    have heq : v1 - v0 = ((A - Ar) * Cr + Ar * (Cr - C)) / (C * Cr) := by
      dsimp [v1, v0]; field_simp [hC_pos.ne', hCr_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hnum : |(A - Ar) * Cr + Ar * (Cr - C)| ≤ 75 * (p₁ + R) := by
      calc |(A - Ar) * Cr + Ar * (Cr - C)|
          ≤ |A - Ar| * |Cr| + |Ar| * |Cr - C| := by
            simpa [abs_mul] using abs_add_le ((A - Ar) * Cr) (Ar * (Cr - C))
        _ ≤ (25 * (p₁ + R)) * 1 + 1 * (50 * (p₁ + R)) := by
            gcongr
            · rw [abs_of_nonneg (by linarith [href.2.2.1.1])]; exact href.2.2.1.2
            · rw [abs_of_nonneg (by linarith [href.1.1])]; exact href.1.2
            · rw [abs_sub_comm]; exact hC
        _ = 75 * (p₁ + R) := by ring
    have hden : (1 / 12 : ℝ) ≤ C * Cr := by nlinarith [hC_b.1, href.2.2.1.1]
    calc |(A - Ar) * Cr + Ar * (Cr - C)| ≤ 75 * (p₁ + R) := hnum
      _ = 900 * (p₁ + R) * (1 / 12) := by ring
      _ ≤ 900 * (p₁ + R) * (C * Cr) := by gcongr
  have hu1_bd : |u1| ≤ 3 := by
    dsimp [u1]; rw [abs_div, abs_of_nonneg (by linarith [hth_b.1]), abs_of_pos (by linarith),
      div_le_iff₀ (by linarith)]; linarith [hth_b.2]
  have hv0_bd : |v0| ≤ 1 := by
    have hu0_ge : 1 ≤ u0 := by
      dsimp [u0]; rw [one_le_div (by linarith)]; linarith [href.2.2.2.1]
    have hEr_eq : tildeE fRef a = u0 * v0 := by rw [tildeE_def]
    have hEr_bd : 0 ≤ u0 * v0 ∧ u0 * v0 ≤ 1 := by
      rw [← hEr_eq, tildeE_fRef ha]
      exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩
    rw [abs_le]; constructor <;> nlinarith
  rw [tildeE_def, tildeE_def]
  change |u1 * v1 - u0 * v0| ≤ 6000 * (p₁ + R)
  calc |u1 * v1 - u0 * v0| = |u1 * (v1 - v0) + (u1 - u0) * v0| := by congr 1; ring
    _ ≤ |u1| * |v1 - v0| + |u1 - u0| * |v0| := by
        simpa [abs_mul] using abs_add_le (u1 * (v1 - v0)) ((u1 - u0) * v0)
    _ ≤ 3 * (900 * (p₁ + R)) + (3000 * (p₁ + R)) * 1 := by gcongr
    _ ≤ 6000 * (p₁ + R) := by linarith

private lemma scale_diff_le {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {a : ℝ} (ha : 0 < a) :
    (0 ≤ wFn a / wFn (xBar (fPert p₁ p₂ u) a) ∧ wFn a / wFn (xBar (fPert p₁ p₂ u) a) ≤ 2) ∧
    |wFn a / wFn (xBar (fPert p₁ p₂ u) a) - wFn a / wFn (xBar fRef a)| ≤ 750 * (p₁ + R) := by
  set f := fPert p₁ p₂ u
  have hth := theta_fPert_sub_fRef_le hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu ha
  have hth_b := theta_fPert_bounds hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu ha
  have href := fRef_moment_bounds ha
  set th := theta f a; set thr := theta fRef a
  have h_scale_eq : ∀ (g : ℝ → ℝ) (hthg : 0 < theta g a) (hxb : xBar g a = a * theta g a),
      wFn a / wFn (xBar g a) =
        (1 / (1 + a)) * (Real.sqrt (theta g a))⁻¹ + (a / (1 + a)) * Real.sqrt (theta g a) := by
    intro g hthg hxb
    rw [hxb, wFn_def, wFn_def, Real.sqrt_mul ha.le]
    have hsa : (0 : ℝ) < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hst : (0 : ℝ) < Real.sqrt (theta g a) := Real.sqrt_pos.mpr hthg
    field_simp [hsa.ne', hst.ne', (by linarith : (0 : ℝ) < 1 + a).ne',
      (by nlinarith : (0 : ℝ) < 1 + a * theta g a).ne']
    rw [Real.sq_sqrt hthg.le]
  have h_xb_f : xBar f a = a * theta f a := (mul_theta_eq_xBar ha.ne' (fPert_pos ha).ne').symm
  have h_xb_r : xBar fRef a = a * theta fRef a := by rw [xBar_fRef ha, theta_fRef ha]; ring
  have hu_eq := h_scale_eq f (by linarith [hth_b.1]) h_xb_f
  have hr_eq := h_scale_eq fRef (by linarith [href.2.2.2.1]) h_xb_r
  have h1a : 0 ≤ 1 / (1 + a) := by positivity
  have ha1a : 0 ≤ a / (1 + a) := by positivity
  have hsum : 1 / (1 + a) + a / (1 + a) = 1 := by field_simp [show 1 + a ≠ 0 by linarith]
  have hu_bd : 0 ≤ wFn a / wFn (xBar f a) ∧ wFn a / wFn (xBar f a) ≤ 2 := by
    rw [hu_eq]
    have hinv : (Real.sqrt th)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith [hth_b.1])) (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by norm_num; linarith [hth_b.1])
    have hsq : Real.sqrt th ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hth_b.2])
    refine ⟨by positivity, ?_⟩
    calc (1 / (1 + a)) * (Real.sqrt th)⁻¹ + (a / (1 + a)) * Real.sqrt th
        ≤ (1 / (1 + a)) * 2 + (a / (1 + a)) * 2 := by gcongr; linarith
      _ = 2 * (1 / (1 + a) + a / (1 + a)) := by ring
      _ = 2 := by rw [hsum, mul_one]
  refine ⟨hu_bd, ?_⟩
  rw [hu_eq, hr_eq]
  have hsq_th : (1 / 2 : ℝ) ≤ Real.sqrt th :=
    Real.le_sqrt_of_sq_le (by norm_num; linarith [hth_b.1])
  have hsq_thr : (1 / 2 : ℝ) ≤ Real.sqrt thr :=
    Real.le_sqrt_of_sq_le (by norm_num; linarith [href.2.2.2.1])
  have hsum_pos : 0 < Real.sqrt th + Real.sqrt thr := by linarith [hsq_th, hsq_thr]
  have hdiff_sq : |Real.sqrt th - Real.sqrt thr| ≤ 250 * (p₁ + R) := by
    have heq : Real.sqrt th - Real.sqrt thr = (th - thr) / (Real.sqrt th + Real.sqrt thr) := by
      rw [eq_div_iff hsum_pos.ne']
      nlinarith [Real.sq_sqrt (by linarith [hth_b.1] : 0 ≤ th),
        Real.sq_sqrt (by linarith [href.2.2.2.1] : 0 ≤ thr)]
    rw [heq, abs_div, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
    calc |th - thr| ≤ 250 * (p₁ + R) := hth
      _ ≤ 250 * (p₁ + R) * (Real.sqrt th + Real.sqrt thr) :=
        le_mul_of_one_le_right (by positivity) (by linarith [hsq_th, hsq_thr])
  have hdiff_inv : |(Real.sqrt th)⁻¹ - (Real.sqrt thr)⁻¹| ≤ 750 * (p₁ + R) := by
    have hprod_pos : 0 < Real.sqrt th * Real.sqrt thr := mul_pos (by linarith) (by linarith)
    have heq : (Real.sqrt th)⁻¹ - (Real.sqrt thr)⁻¹ =
        (Real.sqrt thr - Real.sqrt th) / (Real.sqrt th * Real.sqrt thr) := by
      field_simp [(by linarith : (0 : ℝ) < Real.sqrt th).ne',
        (by linarith : (0 : ℝ) < Real.sqrt thr).ne']
    rw [heq, abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
    have hden : (1 / 3 : ℝ) ≤ Real.sqrt th * Real.sqrt thr := by
      rw [← Real.sqrt_mul (by linarith [hth_b.1])]
      exact Real.le_sqrt_of_sq_le (by norm_num; nlinarith [hth_b.1, href.2.2.2.1])
    calc |Real.sqrt thr - Real.sqrt th| ≤ 250 * (p₁ + R) := by rw [abs_sub_comm]; exact hdiff_sq
      _ = 750 * (p₁ + R) * (1 / 3) := by ring
      _ ≤ 750 * (p₁ + R) * (Real.sqrt th * Real.sqrt thr) := by gcongr
  calc |(1 / (1 + a) * (Real.sqrt th)⁻¹ + a / (1 + a) * Real.sqrt th) -
        (1 / (1 + a) * (Real.sqrt thr)⁻¹ + a / (1 + a) * Real.sqrt thr)|
      = |1 / (1 + a) * ((Real.sqrt th)⁻¹ - (Real.sqrt thr)⁻¹) +
          a / (1 + a) * (Real.sqrt th - Real.sqrt thr)| := by congr 1; ring
    _ ≤ |1 / (1 + a) * ((Real.sqrt th)⁻¹ - (Real.sqrt thr)⁻¹)| +
          |a / (1 + a) * (Real.sqrt th - Real.sqrt thr)| := abs_add_le _ _
    _ = (1 / (1 + a)) * |(Real.sqrt th)⁻¹ - (Real.sqrt thr)⁻¹| +
          (a / (1 + a)) * |Real.sqrt th - Real.sqrt thr| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1a, abs_of_nonneg ha1a]
    _ ≤ (1 / (1 + a)) * (750 * (p₁ + R)) + (a / (1 + a)) * (750 * (p₁ + R)) := by
        gcongr; linarith
    _ = 750 * (p₁ + R) := by rw [← add_mul, hsum, one_mul]

private lemma kernel_coeff_diff_bounds {A Ar B Br C Cr E Er r : ℝ} (hr0 : 0 ≤ r)
    (hA_lo : 2 / 5 ≤ A) (hB_lo : 1 / 4 ≤ B) (hC_lo : 1 / 4 ≤ C) (hE_bd : |E| ≤ 3)
    (hAr : 1 / 2 ≤ Ar ∧ Ar ≤ 1) (hBr : 1 / 3 ≤ Br ∧ Br ≤ 1 / 2)
    (hCr : 1 / 3 ≤ Cr ∧ Cr ≤ 1) (hEr : 0 ≤ Er ∧ Er ≤ 1)
    (hA : |A - Ar| ≤ 25 * r) (hB : |B - Br| ≤ 25 * r)
    (hC : |C - Cr| ≤ 50 * r) (hE : |E - Er| ≤ 6000 * r) :
    |2 / C - 2 / Cr| ≤ 1200 * r ∧
    |(1 - E) / A - (1 - Er) / Ar| ≤ 31000 * r ∧
    |E / B - Er / Br| ≤ 37000 * r ∧
    |2 / C| ≤ 8 ∧ |(1 - E) / A| ≤ 16 ∧ |E / B| ≤ 16 := by
  have hC_pos : 0 < C := by linarith
  have hCr_pos : 0 < Cr := by linarith [hCr.1]
  have hA_pos : 0 < A := by linarith
  have hAr_pos : 0 < Ar := by linarith [hAr.1]
  have hB_pos : 0 < B := by linarith
  have hBr_pos : 0 < Br := by linarith [hBr.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 < C * Cr := mul_pos hC_pos hCr_pos
    have heq : 2 / C - 2 / Cr = 2 * (Cr - C) / (C * Cr) := by
      field_simp [hC_pos.ne', hCr_pos.ne']
    rw [heq, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hpos,
      div_le_iff₀ hpos]
    have hden : (1 / 12 : ℝ) ≤ C * Cr := by nlinarith [hCr.1]
    calc 2 * |Cr - C| ≤ 2 * (50 * r) := by rw [abs_sub_comm]; gcongr
      _ = 1200 * r * (1 / 12) := by ring
      _ ≤ 1200 * r * (C * Cr) := by gcongr
  · have hpos : 0 < A * Ar := mul_pos hA_pos hAr_pos
    have heq : (1 - E) / A - (1 - Er) / Ar =
        ((Er - E) * Ar + (1 - Er) * (Ar - A)) / (A * Ar) := by
      field_simp [hA_pos.ne', hAr_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have h1Er : |1 - Er| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hEr.1, hEr.2]
    have hnum : |(Er - E) * Ar + (1 - Er) * (Ar - A)| ≤ 6025 * r := by
      calc |(Er - E) * Ar + (1 - Er) * (Ar - A)|
          ≤ |Er - E| * |Ar| + |1 - Er| * |Ar - A| := by
            simpa [abs_mul] using abs_add_le ((Er - E) * Ar) ((1 - Er) * (Ar - A))
        _ ≤ (6000 * r) * 1 + 1 * (25 * r) := by
            gcongr
            · rw [abs_sub_comm]; exact hE
            · rw [abs_of_pos hAr_pos]; exact hAr.2
            · rw [abs_sub_comm]; exact hA
        _ = 6025 * r := by ring
    have hden : (1 / 5 : ℝ) ≤ A * Ar := by nlinarith [hAr.1]
    calc |(Er - E) * Ar + (1 - Er) * (Ar - A)| ≤ 6025 * r := hnum
      _ ≤ 31000 * r * (1 / 5) := by linarith
      _ ≤ 31000 * r * (A * Ar) := by gcongr
  · have hpos : 0 < B * Br := mul_pos hB_pos hBr_pos
    have heq : E / B - Er / Br = ((E - Er) * Br + Er * (Br - B)) / (B * Br) := by
      field_simp [hB_pos.ne', hBr_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hnum : |(E - Er) * Br + Er * (Br - B)| ≤ 3025 * r := by
      calc |(E - Er) * Br + Er * (Br - B)|
          ≤ |E - Er| * |Br| + |Er| * |Br - B| := by
            simpa [abs_mul] using abs_add_le ((E - Er) * Br) (Er * (Br - B))
        _ ≤ (6000 * r) * (1 / 2) + 1 * (25 * r) := by
            gcongr
            · rw [abs_of_pos hBr_pos]; exact hBr.2
            · rw [abs_of_nonneg hEr.1]; exact hEr.2
            · rw [abs_sub_comm]; exact hB
        _ = 3025 * r := by ring
    have hden : (1 / 12 : ℝ) ≤ B * Br := by nlinarith [hBr.1]
    calc |(E - Er) * Br + Er * (Br - B)| ≤ 3025 * r := hnum
      _ ≤ 37000 * r * (1 / 12) := by linarith
      _ ≤ 37000 * r * (B * Br) := by gcongr
  · rw [abs_of_pos (div_pos (by norm_num) hC_pos), div_le_iff₀ hC_pos]; linarith
  · rw [abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos]
    have h1E : |1 - E| ≤ 4 := by rw [abs_le] at hE_bd ⊢; constructor <;> linarith
    linarith
  · rw [abs_div, abs_of_pos hB_pos, div_le_iff₀ hB_pos]; linarith

private lemma kernel_pointwise_diff_le {A Ar B Br C Cr E Er hu hr s Wu Wr Qu Qr r : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hr0 : 0 ≤ r) (hhu0 : 0 ≤ hu) (hhu2 : hu ≤ 2)
    (hS : |hu - hr| ≤ 750 * r)
    (hAr : 1 / 2 ≤ Ar) (hBr : 1 / 3 ≤ Br) (hCr : 1 / 3 ≤ Cr) (hEr : 0 ≤ Er ∧ Er ≤ 1)
    (hQ : 0 ≤ Qr ∧ Qr ≤ 1) (hW : 0 ≤ Wr ∧ Wr ≤ 1)
    (hcoef : |2 / C - 2 / Cr| ≤ 1200 * r ∧ |(1 - E) / A - (1 - Er) / Ar| ≤ 31000 * r ∧
      |E / B - Er / Br| ≤ 37000 * r ∧ |2 / C| ≤ 8 ∧ |(1 - E) / A| ≤ 16 ∧ |E / B| ≤ 16) :
    hu * |2 / C * Qu - (1 - E) / A * Wu - E / B * s * Wu| -
        hr * |2 / Cr * Qr - (1 - Er) / Ar * Wr - Er / Br * s * Wr| ≤
      750 * r * 11 + 2 * ((69200 * r + 8 * |Qu - Qr|) + 32 * |Wu - Wr|) := by
  set Ku := 2 / C * Qu - (1 - E) / A * Wu - E / B * s * Wu
  set Kr := 2 / Cr * Qr - (1 - Er) / Ar * Wr - Er / Br * s * Wr
  have hKr_bd : |Kr| ≤ 11 := by
    have h2C : |2 / Cr| ≤ 6 := by
      rw [abs_of_pos (div_pos (by norm_num) (by linarith)), div_le_iff₀ (by linarith)]; linarith
    have h1E : |(1 - Er) / Ar| ≤ 2 := by
      rw [abs_of_nonneg (div_nonneg (by linarith [hEr.2]) (by linarith)),
        div_le_iff₀ (by linarith)]; linarith [hEr.1]
    have hEB : |Er / Br| ≤ 3 := by
      rw [abs_of_nonneg (div_nonneg hEr.1 (by linarith)),
        div_le_iff₀ (by linarith)]; linarith [hEr.2]
    dsimp [Kr]
    calc |2 / Cr * Qr - (1 - Er) / Ar * Wr - Er / Br * s * Wr|
        ≤ |2 / Cr * Qr - (1 - Er) / Ar * Wr| + |Er / Br * s * Wr| := abs_sub _ _
      _ ≤ |2 / Cr * Qr| + |(1 - Er) / Ar * Wr| + |Er / Br * s * Wr| := by
          gcongr; exact abs_sub _ _
      _ ≤ 6 * 1 + 2 * 1 + 3 * 1 * 1 := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hs.1, abs_of_nonneg hQ.1,
            abs_of_nonneg hW.1]
          exact add_le_add (add_le_add (mul_le_mul h2C hQ.2 hQ.1 (by norm_num))
            (mul_le_mul h1E hW.2 hW.1 (by norm_num)))
            (mul_le_mul (mul_le_mul hEB hs.2.le hs.1.le (by norm_num)) hW.2 hW.1 (by norm_num))
      _ = 11 := by norm_num
  have h1 : |2 / C * Qu - 2 / Cr * Qr| ≤ 1200 * r + 8 * |Qu - Qr| := by
    calc |2 / C * Qu - 2 / Cr * Qr|
        = |(2 / C - 2 / Cr) * Qr + 2 / C * (Qu - Qr)| := by congr 1; ring
      _ ≤ |2 / C - 2 / Cr| * Qr + |2 / C| * |Qu - Qr| := by
          simpa [abs_mul, abs_of_nonneg hQ.1] using abs_add_le ((2 / C -
            2 / Cr) * Qr) (2 / C * (Qu - Qr))
      _ ≤ (1200 * r) * 1 + 8 * |Qu - Qr| :=
          add_le_add (mul_le_mul hcoef.1 hQ.2 hQ.1 (by positivity))
            (mul_le_mul_of_nonneg_right hcoef.2.2.2.1 (abs_nonneg _))
      _ = 1200 * r + 8 * |Qu - Qr| := by ring
  have h2 : |(1 - E) / A * Wu - (1 - Er) / Ar * Wr| ≤ 31000 * r + 16 * |Wu - Wr| := by
    calc |(1 - E) / A * Wu - (1 - Er) / Ar * Wr|
        = |((1 - E) / A - (1 - Er) / Ar) * Wr + (1 - E) / A * (Wu - Wr)| := by congr 1; ring
      _ ≤ |(1 - E) / A - (1 - Er) / Ar| * Wr + |(1 - E) / A| * |Wu - Wr| := by
          simpa [abs_mul, abs_of_nonneg hW.1] using
            abs_add_le (((1 - E) / A - (1 - Er) / Ar) * Wr) ((1 - E) / A * (Wu - Wr))
      _ ≤ (31000 * r) * 1 + 16 * |Wu - Wr| :=
          add_le_add (mul_le_mul hcoef.2.1 hW.2 hW.1 (by positivity))
            (mul_le_mul_of_nonneg_right hcoef.2.2.2.2.1 (abs_nonneg _))
      _ = 31000 * r + 16 * |Wu - Wr| := by ring
  have h3 : |E / B * s * Wu - Er / Br * s * Wr| ≤ 37000 * r + 16 * |Wu - Wr| := by
    calc |E / B * s * Wu - Er / Br * s * Wr|
        = |s * ((E / B - Er / Br) * Wr + E / B * (Wu - Wr))| := by congr 1; ring
      _ ≤ 1 * (|E / B - Er / Br| * Wr + |E / B| * |Wu - Wr|) := by
          rw [abs_mul, abs_of_pos hs.1]
          refine mul_le_mul hs.2.le ?_ (abs_nonneg _) (by norm_num)
          simpa [abs_mul, abs_of_nonneg hW.1] using
            abs_add_le ((E / B - Er / Br) * Wr) (E / B * (Wu - Wr))
      _ ≤ 1 * ((37000 * r) * 1 + 16 * |Wu - Wr|) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hcoef.2.2.1 hW.2 hW.1 (by positivity))
              (mul_le_mul_of_nonneg_right hcoef.2.2.2.2.2 (abs_nonneg _)))
            (by norm_num)
      _ = 37000 * r + 16 * |Wu - Wr| := by ring
  have hK_diff : |Ku - Kr| ≤ (69200 * r + 8 * |Qu - Qr|) + 32 * |Wu - Wr| := by
    calc |Ku - Kr|
        = |(2 / C * Qu - 2 / Cr * Qr) - ((1 - E) / A * Wu - (1 - Er) / Ar * Wr) -
            (E / B * s * Wu - Er / Br * s * Wr)| := by dsimp [Ku, Kr]; ring_nf
      _ ≤ |2 / C * Qu - 2 / Cr * Qr| + |(1 - E) / A * Wu - (1 - Er) / Ar * Wr| +
            |E / B * s * Wu - Er / Br * s * Wr| := by
          linarith [abs_sub ((2 / C * Qu - 2 / Cr * Qr) - ((1 - E) / A * Wu - (1 - Er) / Ar * Wr))
            (E / B * s * Wu - Er / Br * s * Wr),
            abs_sub (2 / C * Qu - 2 / Cr * Qr) ((1 - E) / A * Wu - (1 - Er) / Ar * Wr)]
      _ ≤ _ := by linarith
  calc hu * |Ku| - hr * |Kr|
      = (hu - hr) * |Kr| + hu * (|Ku| - |Kr|) := by ring
    _ ≤ |hu - hr| * |Kr| + hu * |Ku - Kr| :=
        add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub Ku Kr) hhu0)
    _ ≤ 750 * r * 11 + 2 * ((69200 * r + 8 * |Qu - Qr|) + 32 * |Wu - Wr|) :=
        add_le_add (mul_le_mul hS hKr_bd (abs_nonneg _) (by positivity))
          (mul_le_mul hhu2 hK_diff (abs_nonneg _) (by positivity))

/-- Uniform bound $\| \mathcal{K}_{f_u}(a, \cdot) \|_{L^1(w)} \le 98/100 + 200000(p_1 + R)$ for
the weighted linearization kernel norm of `fPert p₁ p₂ u` across all $a > 0$. -/
theorem weightedKernelNorm_fPert_le {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {a : ℝ} (ha : 0 < a) :
    (1 / wFn (xBar (fPert p₁ p₂ u) a)) *
      ∫ s in (0 : ℝ)..1, |linKernel (fPert p₁ p₂ u) a s| * wFn (a * s) ≤
      98 / 100 + 200000 * (p₁ + R) := by
  have hp1_le : p₁ ≤ 1 / 200 := by linarith
  have hR_le : R ≤ 1 / 200 := by linarith
  set f := fPert p₁ p₂ u
  have hA := normMomentA_fPert_sub_fRef_le hp1_pos hp1_le hp2_low hp2_lt hR_le hu_cont hu ha
  have hB := normMomentB_fPert_sub_fRef_le hp1_pos hp1_le hp2_low hp2_lt hR_le hu_cont hu ha
  have hC := normMomentC_fPert_sub_fRef_le hp1_pos hp1_le hp2_low hp2_lt hR_le hu_cont hu ha
  have hth_b := theta_fPert_bounds hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu ha
  have hE := tildeE_fPert_sub_fRef_le hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu ha
  have href := fRef_moment_bounds ha
  have hW := weighted_shape_integral_bounds hp1_pos hp2_low hp2_lt hr hu_cont hu ha
  have hS := scale_diff_le hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu ha
  set A := normMomentA f a; set Ar := normMomentA fRef a
  set B := normMomentB f a; set Br := normMomentB fRef a
  set C := normMomentC f a; set Cr := normMomentC fRef a
  set E := tildeE f a; set Er := tildeE fRef a
  have hA_lo : 2 / 5 ≤ A := by rw [abs_le] at hA; linarith only [hA.1, href.1.1, hr]
  have hB_lo : 1 / 4 ≤ B := by rw [abs_le] at hB; linarith only [hB.1, href.2.1.1, hr]
  have hC_lo : 1 / 4 ≤ C := by rw [abs_le] at hC; linarith only [hC.1, href.2.2.1.1, hr]
  have hEr_b : 0 ≤ Er ∧ Er ≤ 1 := by
    change 0 ≤ tildeE fRef a ∧ tildeE fRef a ≤ 1
    rw [tildeE_fRef ha]; exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩
  have hE_b : |E| ≤ 3 := by
    rw [abs_le] at hE; rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hEr_b.1, hEr_b.2, hr]
  have hcoef := kernel_coeff_diff_bounds (by linarith only [hp1_pos, hR0]) hA_lo hB_lo hC_lo hE_b
    href.1 href.2.1 href.2.2.1 hEr_b hA hB hC hE
  set hu_scale := wFn a / wFn (xBar f a); set hr_scale := wFn a / wFn (xBar fRef a)
  let W_u := fun s : ℝ ↦ rescaledShape f a s * (wFn (a * s) / wFn a)
  let Q_u := fun s : ℝ ↦ rescaledShape f a s ^ 2 * (wFn (a * s) / wFn a)
  let W_r := fun s : ℝ ↦ Real.sqrt s
  let Q_r := fun s : ℝ ↦ rescaledShape fRef a s * Real.sqrt s
  let K_u := fun s : ℝ ↦ (2 / C) * Q_u s - ((1 - E) / A) * W_u s - (E / B) * s * W_u s
  let K_r := fun s : ℝ ↦ (2 / Cr) * Q_r s - ((1 - Er) / Ar) * W_r s - (Er / Br) * s * W_r s
  have h_xb_f : xBar f a = a * theta f a := (mul_theta_eq_xBar ha.ne' (fPert_pos ha).ne').symm
  have h_xb_r : xBar fRef a = a * theta fRef a := by rw [xBar_fRef ha, theta_fRef ha]; ring
  have h_pt_u : ∀ s ∈ Ioo (0 : ℝ) 1,
      (1 / wFn (xBar f a)) * (|linKernel f a s| * wFn (a * s)) = hu_scale * |K_u s| := by
    intro s hs
    have hw_a : 0 < wFn a := wFn_pos ha
    have hw_xb : 0 < wFn (xBar f a) := by
      rw [h_xb_f]; exact wFn_pos (mul_pos ha (by linarith only [hth_b.1]))
    have hw_as : 0 ≤ wFn (a * s) := (wFn_pos (mul_pos ha hs.1)).le
    have hK_eq : linKernel f a s * (wFn (a * s) / wFn a) = K_u s := by
      dsimp [K_u, Q_u, W_u]; rw [linKernel_def]; ring
    have h_abs : |K_u s| = |linKernel f a s| * wFn (a * s) / wFn a := by
      rw [← hK_eq, abs_mul, abs_div, abs_of_nonneg hw_as, abs_of_pos hw_a, mul_div_assoc]
    rw [h_abs]; dsimp [hu_scale]; field_simp [hw_a.ne', hw_xb.ne']
  have h_pt_r : ∀ s ∈ Ioo (0 : ℝ) 1,
      (1 / wFn (xBar fRef a)) * (|linKernel fRef a s| * wFn (a * s)) = hr_scale * |K_r s| := by
    intro s hs
    have hw_a : 0 < wFn a := wFn_pos ha
    have hw_xb : 0 < wFn (xBar fRef a) := by
      rw [h_xb_r]; exact wFn_pos (mul_pos ha (by linarith only [href.2.2.2.1]))
    have hw_as : 0 ≤ wFn (a * s) := (wFn_pos (mul_pos ha hs.1)).le
    have hW_eq : rescaledShape fRef a s * (wFn (a * s) / wFn a) = W_r s := by
      dsimp [W_r]; rw [rescaledShape_def, fRef_def, fRef_def, wFn_def, wFn_def, Real.sqrt_mul ha.le]
      field_simp [(Real.sqrt_pos.mpr ha).ne', (by linarith only [ha] : (0 : ℝ) < 1 + a).ne',
        (by nlinarith only [ha, hs.1] : (0 : ℝ) < 1 + a * s).ne']
    have hQ_eq : rescaledShape fRef a s ^ 2 * (wFn (a * s) / wFn a) = Q_r s := by
      dsimp [Q_r]; rw [sq, mul_assoc, hW_eq]
    have hK_eq : linKernel fRef a s * (wFn (a * s) / wFn a) = K_r s := by
      dsimp [K_r]; rw [linKernel_def]; calc
        rescaledShape fRef a s *
            (2 / Cr * rescaledShape fRef a s - (1 - Er) / Ar - Er / Br * s) *
            (wFn (a * s) / wFn a)
          = (2 / Cr) * (rescaledShape fRef a s ^ 2 * (wFn (a * s) / wFn a)) -
              ((1 - Er) / Ar) * (rescaledShape fRef a s * (wFn (a * s) / wFn a)) -
              (Er / Br) * s * (rescaledShape fRef a s * (wFn (a * s) / wFn a)) := by ring
        _ = (2 / Cr) * Q_r s - ((1 - Er) / Ar) * W_r s - (Er / Br) * s * W_r s := by
            rw [hQ_eq, hW_eq]
    have h_abs : |K_r s| = |linKernel fRef a s| * wFn (a * s) / wFn a := by
      rw [← hK_eq, abs_mul, abs_div, abs_of_nonneg hw_as, abs_of_pos hw_a, mul_div_assoc]
    rw [h_abs]; dsimp [hr_scale]; field_simp [hw_a.ne', hw_xb.ne']
  have h_diff_pt : ∀ s ∈ Ioo (0 : ℝ) 1,
      hu_scale * |K_u s| - hr_scale * |K_r s| ≤
        750 * (p₁ + R) * 11 + 2 * ((69200 * (p₁ + R) + 8 * |Q_u s - Q_r s|) +
          32 * |W_u s - W_r s|) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    have hQr_bd : 0 ≤ Q_r s ∧ Q_r s ≤ 1 := by
      dsimp [Q_r]; rw [rescaledShape_def, fRef_def, fRef_def]
      exact ⟨mul_nonneg (by positivity) (Real.sqrt_nonneg s),
        (mul_le_of_le_one_left (Real.sqrt_nonneg s)
          (by rw [div_le_one (by linarith only [ha])]; nlinarith only [ha, hs1])).trans
          (Real.sqrt_le_one.mpr hs1.le)⟩
    have hWr_bd : 0 ≤ W_r s ∧ W_r s ≤ 1 := ⟨Real.sqrt_nonneg s, Real.sqrt_le_one.mpr hs1.le⟩
    exact kernel_pointwise_diff_le hs (by linarith only [hp1_pos, hR0]) hS.1.1 hS.1.2 hS.2
      href.1.1 href.2.1.1 href.2.2.1.1 hEr_b hQr_bd hWr_bd hcoef
  have hcont_w : ContinuousOn (fun s ↦ wFn (a * s) / wFn a) (uIcc 0 1) :=
    continuousOn_wFn_ratio ha
  have hW_int : IntervalIntegrable W_u volume 0 1 :=
    (integrable_rescaledShape_fPert p₂ hp1_pos hu_cont hu ha).mul_continuousOn hcont_w
  have hQ_int : IntervalIntegrable Q_u volume 0 1 :=
    (integrable_rescaledShape_sq_fPert p₂ hp1_pos hu_cont hu ha).mul_continuousOn hcont_w
  have hint_Ku : IntervalIntegrable (fun s ↦ hu_scale * |K_u s|) volume 0 1 := by
    have hsW_int : IntervalIntegrable (fun s ↦ (E / B) * s * W_u s) volume 0 1 := by
      have : (fun s ↦ (E / B) * s * W_u s) = fun s ↦ W_u s * ((E / B) * s) := by ext s; ring
      rw [this]; exact hW_int.mul_continuousOn (continuous_const.mul continuous_id).continuousOn
    exact (((hQ_int.const_mul (2 / C)).sub (hW_int.const_mul ((1 - E) / A))).sub
      hsW_int).abs.const_mul hu_scale
  have hint_Kr : IntervalIntegrable (fun s ↦ hr_scale * |K_r s|) volume 0 1 := by
    have hc : Continuous (fun s ↦ hr_scale * |K_r s|) := by
      dsimp [K_r, Q_r, W_r, rescaledShape_def, fRef_def]; fun_prop
    exact hc.intervalIntegrable 0 1
  have hint_Wdiff : IntervalIntegrable (fun s ↦ |W_u s - W_r s|) volume 0 1 :=
    (hW_int.sub (Real.continuous_sqrt.intervalIntegrable 0 1)).abs
  have hint_Qdiff : IntervalIntegrable (fun s ↦ |Q_u s - Q_r s|) volume 0 1 := by
    have h2 : Continuous Q_r := by dsimp [Q_r, rescaledShape_def, fRef_def]; fun_prop
    exact (hQ_int.sub (h2.intervalIntegrable 0 1)).abs
  have h_u_eq : (1 / wFn (xBar f a)) * ∫ s in (0 : ℝ)..1, |linKernel f a s| * wFn (a * s) =
      ∫ s in (0 : ℝ)..1, hu_scale * |K_u s| := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_uIoo (fun s hs ↦
      by rw [uIoo_of_le (by norm_num)] at hs; exact h_pt_u s hs)
  have h_r_eq : (1 / wFn (xBar fRef a)) * ∫ s in (0 : ℝ)..1, |linKernel fRef a s| * wFn (a * s) =
      ∫ s in (0 : ℝ)..1, hr_scale * |K_r s| := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_uIoo (fun s hs ↦
      by rw [uIoo_of_le (by norm_num)] at hs; exact h_pt_r s hs)
  rw [h_u_eq]
  have h_sub_le : ∫ s in (0 : ℝ)..1, (hu_scale * |K_u s| - hr_scale * |K_r s|) ≤
      200000 * (p₁ + R) := by
    have hi_in : IntervalIntegrable (fun s ↦
        (69200 * (p₁ + R) + 8 * |Q_u s - Q_r s|) + 32 * |W_u s - W_r s|) volume 0 1 :=
      (intervalIntegrable_const.add (hint_Qdiff.const_mul 8)).add (hint_Wdiff.const_mul 32)
    have hi_bd : IntervalIntegrable (fun s ↦ 750 * (p₁ + R) * 11 +
        2 * ((69200 * (p₁ + R) + 8 * |Q_u s - Q_r s|) + 32 * |W_u s - W_r s|)) volume 0 1 :=
      intervalIntegrable_const.add (hi_in.const_mul 2)
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
      (hint_Ku.sub hint_Kr) hi_bd h_diff_pt).trans ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const (hi_in.const_mul 2),
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_const.add (hint_Qdiff.const_mul 8))
        (hint_Wdiff.const_mul 32),
      intervalIntegral.integral_add intervalIntegrable_const (hint_Qdiff.const_mul 8),
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [smul_eq_mul, sub_zero, one_mul]
    linarith only [hW.1, hW.2, hp1_pos, hR0]
  have h_sub_split : (∫ s in (0 : ℝ)..1, hu_scale * |K_u s|) -
      (∫ s in (0 : ℝ)..1, hr_scale * |K_r s|) =
      ∫ s in (0 : ℝ)..1, (hu_scale * |K_u s| - hr_scale * |K_r s|) :=
    (intervalIntegral.integral_sub hint_Ku hint_Kr).symm
  have h_ref_lt := weightedKernelNorm_fRef_lt ha
  rw [h_r_eq] at h_ref_lt
  linarith only [h_sub_le, h_sub_split, h_ref_lt]

end Papers.arxiv_2510_22428
