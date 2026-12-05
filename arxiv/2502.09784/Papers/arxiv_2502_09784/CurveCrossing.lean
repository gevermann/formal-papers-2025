module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.BordersAndLinks
public import Papers.arxiv_2502_09784.Cones

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Local Cone and Line Crossings of Smooth Jordan Curves (`arXiv:2502.09784v1`)

This module formalizes the Section 4 crossing theorems for parameterized Jordan curves at smooth
points from Douglas S. Bridges, *On the Constructive Theory of Jordan Curves*
(`arXiv:2502.09784v1`), proved under standard Lean axioms on canonical `Mathlib` and `TauCeti`
carriers. Since `IsSmoothParamAt γ a b t₀` already supplies local Bishop differentiability on a
compact subinterval around `t₀`, global piecewise differentiability or piecewise smoothness
hypotheses are omitted, strictly generalizing the statements in the source.

## Main declarations

- `IsParamJordanCurve.exists_cone_crossing` (`\label{jun04p1}`): local localization, cone-complement
  distance bound, and index reversal across the tangent line inside an axis cone at a smooth point.
- `IsParamJordanCurve.exists_line_crossing` (`\label{jan24c1}`) and
  `IsParamJordanCurve.exists_normal_crossing`: transverse line and normal-line crossing segments
  lying in `curveIn` and `curveOut`.
- `wellContained_segment_metricCompl_of_cone_bound` (`\label{feb11c1}`) and
  `IsParamJordanCurve.exists_normal_wellContained`: well-containedness of closed normal subsegments
  in `metricCompl (pathCarrier γ a b)`.
- `IsParamJordanCurve.jordanCurveIndex_eq_on_openSegment` (`\label{aug09c1}`): constancy of the
  Jordan curve index on an open chord between two transverse smooth points.
- `IsParamJordanCurve.jordanCurveIndex_line_crossings` (`\label{aug08c1}`): parity law for the
  Jordan curve index across `N - 1` transverse line crossings (`N ≥ 2`).

## Source correspondence

- `main.tex` (`arXiv:2502.09784v1`), Section 4 (lines 1748–2241):
  Proposition `\label{jun04p1}`, Corollary `\label{jan24c1}`, Corollary `\label{feb11c1}`,
  Corollary `\label{aug09c1}`, and Corollary `\label{aug08c1}`.

## Formalization notes

- In `main.tex` (`arXiv:2502.09784v1`), Corollary `\label{aug08c1}`
  (lines 2200–2225), the line crosses the curve `N - 1` times at $\zeta_1, \dots, \zeta_{N-1}$
  ($N \ge 2$). The conclusion states equal indices for even $N$ and complementary indices for odd
  $N$; the parity is reversed, and `IsParamJordanCurve.jordanCurveIndex_line_crossings` proves the
  repaired statement (`Odd N` gives equal indices; `Even N` gives complementary indices).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### 1. Private geometry, frame, and constancy helpers -/

private lemma sin_cos_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < Real.sin θ ∧ 0 < Real.cos θ :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩⟩

private lemma index_eq_of_convex_subset_metricCompl {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsParamJordanCurve γ a b) {S : Set ℂ} (hconv : Convex ℝ S)
    (hsub : S ⊆ metricCompl (pathCarrier γ a b)) {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) :
    jordanCurveIndex γ a b w₁ = jordanCurveIndex γ a b w₂ := by
  have hcont := (isDiffPath_linPath w₁ w₂).isPiecewiseDiffPath.isParamPath.continuousOn
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, linPath w₁ w₂ t ∈ metricCompl (pathCarrier γ a b) := fun t ht ↦
    hsub (hconv.segment_subset hw₁ hw₂ (image_linPath_Icc w₁ w₂ ▸ mem_image_of_mem _ ht))
  have h := hγ.jordanCurveIndex_comp_eq_of_continuousOn hcont hoff (right_mem_Icc.mpr zero_le_one)
  rw [linPath_one, linPath_zero] at h
  exact h.symm

private lemma mem_openSegment_line {w v : ℂ} {c₁ c₂ c₃ : ℝ} (h₁₂ : c₁ < c₂) (h₂₃ : c₂ < c₃) :
    w + c₂ • v ∈ openSegment ℝ (w + c₁ • v) (w + c₃ • v) := by
  have h₁₃ : 0 < c₃ - c₁ := sub_pos.mpr (h₁₂.trans h₂₃)
  let t : ℝ := (c₂ - c₁) / (c₃ - c₁)
  have hlin : (1 - t) * c₁ + t * c₃ = c₂ := by dsimp only [t]; field_simp [h₁₃.ne']; ring
  rw [openSegment_eq_image_Ioo]
  refine ⟨t, ⟨div_pos (sub_pos.mpr h₁₂) h₁₃, (div_lt_one h₁₃).mpr (by linarith)⟩, ?_⟩
  dsimp only
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, sub_add_cancel, one_smul, smul_smul,
    smul_smul, ← add_smul, hlin]

private lemma mem_segment_line {w v : ℂ} {c₁ c₂ c₃ : ℝ} (h₁₂ : c₁ ≤ c₂) (h₂₃ : c₂ ≤ c₃) :
    w + c₂ • v ∈ segment ℝ (w + c₁ • v) (w + c₃ • v) := by
  rcases h₁₂.eq_or_lt with rfl | h₁
  · exact left_mem_segment ℝ _ _
  · rcases h₂₃.eq_or_lt with rfl | h₂
    · exact right_mem_segment ℝ _ _
    · exact openSegment_subset_segment ℝ _ _ (mem_openSegment_line h₁ h₂)

private lemma unit_frame_props {u : ℂ} (hu : u ≠ 0) :
    let eT : ℂ := (‖u‖⁻¹ : ℝ) • u
    let eN : ℂ := Complex.I * eT
    ‖eT‖ = 1 ∧ ‖eN‖ = 1 ∧ (∀ z : ℂ, z = ((z * star eT).re) • eT + ((z * star eT).im) • eN) ∧
      ∀ a b : ℝ, ((a • eT + b • eN) * star u).re = ‖u‖ * a ∧
        ((a • eT + b • eN) * star u).im = ‖u‖ * b ∧ ‖a • eT + b • eN‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set eT : ℂ := (‖u‖⁻¹ : ℝ) • u
  set eN : ℂ := Complex.I * eT
  have heT : ‖eT‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hmul : eT * star eT = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, heT, one_pow,
      Complex.ofReal_one]
  refine ⟨heT, by rw [norm_mul, Complex.norm_I, one_mul, heT], fun z ↦ ?_, fun a b ↦ ?_⟩
  · calc
      z = (z * star eT) * eT := by rw [mul_assoc, mul_comm (star eT) eT, hmul, mul_one]
      _ = (((z * star eT).re : ℂ) + ((z * star eT).im : ℂ) * Complex.I) * eT := by
        rw [Complex.re_add_im]
      _ = ((z * star eT).re) • eT + ((z * star eT).im) • eN := by
        dsimp only [eN]; simp only [Complex.real_smul]; ring
  · have hcoord : (a • eT + b • eN) * star eT = (a : ℂ) + (b : ℂ) * Complex.I := by
      have hf : (a • eT + b • eN) * star eT = ((a : ℂ) + (b : ℂ) * Complex.I) * (eT * star eT) := by
        dsimp only [eN]; simp only [Complex.real_smul]; ring
      rw [hf, hmul, mul_one]
    have hu_eq : u = ‖u‖ • eT := by
      dsimp only [eT]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    have hsu : (a • eT + b • eN) * star u = ‖u‖ • ((a : ℂ) + (b : ℂ) * Complex.I) := by
      conv_lhs => rw [hu_eq, star_smul, star_trivial, mul_smul_comm, hcoord]
    have hns : ‖(a • eT + b • eN) * star eT‖ = ‖a • eT + b • eN‖ := by
      rw [norm_mul, norm_star, heT, mul_one]
    refine ⟨by rw [hsu, Complex.smul_re, smul_eq_mul]; simp,
      by rw [hsu, Complex.smul_im, smul_eq_mul]; simp, ?_⟩
    rw [← hns, hcoord, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

/-! ### 2. Local cone crossing (`\label{jun04p1}`) -/

private lemma exists_smooth_local_radius {γ : ℝ → ℂ} {a b t₀ θ : ℝ}
    (ht₀ : IsSmoothParamAt γ a b t₀) (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    ∃ r > 0, a < t₀ - r ∧ t₀ + r < b ∧
      IsBishopDifferentiableOnCompact γ (Icc (t₀ - r) (t₀ + r)) ∧
      ∀ t ∈ Icc (t₀ - r) (t₀ + r),
        (t ≠ t₀ → γ t ∈ metricCompl (axisCone (γ t₀) (deriv γ t₀) θ)) ∧
        ‖deriv γ t₀‖ / 2 ≤ ‖deriv γ t‖ ∧ acuteAngle (deriv γ t) (deriv γ t₀) < θ := by
  obtain ⟨c, d, hac, hct, htd, hdb, hdiff, hu⟩ := isSmoothParamAt_iff.mp ht₀
  obtain ⟨g, hg⟩ := isBishopDifferentiableOnCompact_iff.mp hdiff
  set u := deriv γ t₀
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨hsin, hcos⟩ := sin_cos_pos hθ
  have hgt₀ : g t₀ = u := hg.eq_deriv_of_mem_Ioo ⟨hct, htd⟩
  have hg_cont : ContinuousAt g t₀ :=
    (hg.continuousOn_deriv t₀ ⟨hct.le, htd.le⟩).continuousAt (Icc_mem_nhds hct htd)
  set ε : ℝ := ‖u‖ * Real.sin θ / (2 * (Real.sin θ + Real.cos θ))
  have hε : 0 < ε := div_pos (mul_pos hu_pos hsin) (by linarith)
  have hev_a : ∀ᶠ t in 𝓝 t₀, ‖γ t - γ t₀ - (t - t₀) • u‖ ≤ ε * ‖t - t₀‖ :=
    (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp ht₀.hasDerivAt)) hε
  have hev_b : ∀ᶠ t in 𝓝 t₀, ‖u‖ / 2 < ‖g t‖ :=
    hg_cont.norm.eventually (Ioi_mem_nhds (show ‖u‖ / 2 < ‖g t₀‖ by rw [hgt₀]; linarith))
  let ψ : ℝ → ℝ := fun t ↦ |(g t * star u).im| / (‖g t‖ * ‖u‖)
  have hψ_cont : ContinuousAt ψ t₀ :=
    (continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp
      (hg_cont.mul continuousAt_const))).div (hg_cont.norm.mul continuousAt_const)
      (by rw [hgt₀]; positivity)
  have hψ₀ : ψ t₀ = 0 := by
    dsimp only [ψ]; rw [hgt₀, Complex.star_def, Complex.mul_conj, Complex.ofReal_im, abs_zero,
      zero_div]
  have hev_c : ∀ᶠ t in 𝓝 t₀, ψ t < Real.sin θ :=
    hψ_cont.eventually (Iio_mem_nhds (show ψ t₀ < Real.sin θ by rwa [hψ₀]))
  have hev_all : ∀ᶠ t in 𝓝 t₀,
      (t ∈ Ioo c d ∧ ‖γ t - γ t₀ - (t - t₀) • u‖ ≤ ε * ‖t - t₀‖) ∧
        ‖u‖ / 2 < ‖g t‖ ∧ ψ t < Real.sin θ :=
    (Filter.Eventually.and (Ioo_mem_nhds hct htd) hev_a).and (hev_b.and hev_c)
  obtain ⟨r₁, hr₁, hr₁_spec⟩ := Metric.eventually_nhds_iff.mp hev_all
  set r : ℝ := min (r₁ / 2) (min (t₀ - c) (d - t₀) / 2)
  have hr_pos : 0 < r :=
    lt_min (half_pos hr₁) (half_pos (lt_min (sub_pos.mpr hct) (sub_pos.mpr htd)))
  have hcr : c < t₀ - r := by
    have h1 : r ≤ min (t₀ - c) (d - t₀) / 2 := min_le_right _ _
    linarith [min_le_left (t₀ - c) (d - t₀)]
  have hrd : t₀ + r < d := by
    have h1 : r ≤ min (t₀ - c) (d - t₀) / 2 := min_le_right _ _
    linarith [min_le_right (t₀ - c) (d - t₀)]
  refine ⟨r, hr_pos, hac.trans_lt hcr, hrd.trans_le hdb,
    (isBishopDifferentiableOnCompact_iff.mpr ⟨g, hg⟩).mono isCompact_Icc
      (Icc_subset_Icc hcr.le hrd.le), fun t ht ↦ ?_⟩
  have hdist : dist t t₀ < r₁ := by
    rw [Real.dist_eq, abs_lt]
    have hle : r ≤ r₁ / 2 := min_le_left _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨⟨ht_Ioo, ha⟩, hb, hc⟩ := hr₁_spec hdist
  have hgt_eq : g t = deriv γ t := hg.eq_deriv_of_mem_Ioo ht_Ioo
  have hnorm_ge : ‖u‖ / 2 ≤ ‖deriv γ t‖ := by rw [← hgt_eq]; exact hb.le
  have hdt_ne : deriv γ t ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨fun hne ↦ ?_, hnorm_ge, ?_⟩
  · rw [mem_metricCompl_axisCone_iff hθ]
    set e : ℂ := (γ t - γ t₀ - (t - t₀) • u) * star u
    have hdecomp : (γ t - γ t₀) * star u = (((t - t₀) * ‖u‖ ^ 2 : ℝ) : ℂ) + e := by
      have hu_sq : ((t - t₀) • u) * star u = (((t - t₀) * ‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [smul_mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.real_smul, Complex.ofReal_mul]
      dsimp only [e]; rw [sub_mul, ← hu_sq]; ring
    have hre : ((γ t - γ t₀) * star u).re = (t - t₀) * ‖u‖ ^ 2 + e.re := by
      rw [hdecomp, Complex.add_re, Complex.ofReal_re]
    have him : ((γ t - γ t₀) * star u).im = e.im := by
      rw [hdecomp, Complex.add_im, Complex.ofReal_im, zero_add]
    have he_norm : ‖e‖ ≤ ε * |t - t₀| * ‖u‖ := by
      dsimp only [e]; rw [norm_mul, norm_star]; rw [Real.norm_eq_abs] at ha
      exact mul_le_mul_of_nonneg_right ha hu_pos.le
    have him_le : |((γ t - γ t₀) * star u).im| ≤ ε * |t - t₀| * ‖u‖ :=
      him ▸ (Complex.abs_im_le_norm e).trans he_norm
    have hre_ge : |t - t₀| * ‖u‖ ^ 2 - ε * |t - t₀| * ‖u‖ ≤ |((γ t - γ t₀) * star u).re| := by
      rw [hre]
      have htri := abs_add_le ((t - t₀) * ‖u‖ ^ 2 + e.re) (-e.re)
      rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos hu_pos)] at htri
      linarith [(Complex.abs_re_le_norm e).trans he_norm]
    have hε_eq : ε * (Real.sin θ + Real.cos θ) = ‖u‖ * Real.sin θ / 2 := by
      dsimp only [ε]; field_simp [show Real.sin θ + Real.cos θ ≠ 0 by linarith]
    have hcoef : ε * Real.cos θ < (‖u‖ - ε) * Real.sin θ := by nlinarith
    have hstrict := mul_lt_mul_of_pos_left hcoef
      (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hu_pos)
    nlinarith
  · have hsin_lt : Real.sin (acuteAngle (deriv γ t) u) < Real.sin θ := by
      rw [sin_acuteAngle hdt_ne hu, ← hgt_eq]; exact hc
    exact (Real.strictMonoOn_sin.lt_iff_lt
      ⟨by linarith [acuteAngle_nonneg (deriv γ t) u, Real.pi_pos],
        acuteAngle_le_pi_div_two (deriv γ t) u⟩
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩).mp hsin_lt

private lemma not_same_index_on_halfCones {γ : ℝ → ℂ} {a b t₀ θ r δ : ℝ}
    (hγ : IsParamJordanCurve γ a b) (ht₀ : IsSmoothParamAt γ a b t₀)
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (hδ : 0 < δ)
    (hdiff_r : IsBishopDifferentiableOnCompact γ (Icc (t₀ - r) (t₀ + r)))
    (hloc : ∀ t ∈ Icc a b, ‖γ t - γ t₀‖ ≤ 2 * δ → t ∈ Icc (t₀ - r) (t₀ + r))
    (hderiv_norm : ∀ t ∈ Icc (t₀ - r) (t₀ + r), ‖deriv γ t₀‖ / 2 ≤ ‖deriv γ t‖)
    (hderiv_ang : ∀ t ∈ Icc (t₀ - r) (t₀ + r), acuteAngle (deriv γ t) (deriv γ t₀) < θ)
    (hS_mc : interior (axisCone (γ t₀) (deriv γ t₀) θ) ∩ Metric.closedBall (γ t₀) δ ⊆
      metricCompl (pathCarrier γ a b))
    {idx : ℕ} (hidx : idx = 0 ∨ idx = 1)
    (hall : ∀ z ∈ interior (axisCone (γ t₀) (deriv γ t₀) θ) ∩ Metric.closedBall (γ t₀) δ,
      jordanCurveIndex γ a b z = idx) :
    False := by
  set ζ₀ := γ t₀
  set u := deriv γ t₀
  have hu : u ≠ 0 := ht₀.deriv_ne_zero
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨hsin, hcos⟩ := sin_cos_pos hθ
  have hζ₀_car : ζ₀ ∈ pathCarrier γ a b :=
    mem_pathCarrier_of_mem_Icc (Ioo_subset_Icc_self ht₀.mem_Ioo)
  let SameReg : Set ℂ := if idx = 1 then curveIn γ a b else curveOut γ a b
  let OppReg : Set ℂ := if idx = 1 then curveOut γ a b else curveIn γ a b
  have hReg : (interior (axisCone ζ₀ u θ) ∩ Metric.closedBall ζ₀ δ ⊆ SameReg) ∧
      Disjoint SameReg OppReg ∧ (∀ ε > 0, ∃ w ∈ OppReg, ‖w - ζ₀‖ < ε) ∧
      (OppReg ⊆ metricCompl (pathCarrier γ a b)) ∧
      (∀ w ∈ OppReg, Metric.ball w (Metric.infDist w (pathCarrier γ a b)) ⊆ OppReg) ∧
      (∀ w ∈ OppReg, Metric.closedBall w (Metric.infDist w (pathCarrier γ a b)) ⊆ closure OppReg) ∧
      (∀ w ∈ OppReg, Metric.infDist w SameReg = Metric.infDist w (pathCarrier γ a b)) ∧
      (∀ ξ ∈ closure SameReg, ∀ η ∈ closure OppReg, ∃ τ ∈ Icc a b, γ τ ∈ segment ℝ η ξ) := by
    rcases hidx with rfl | rfl
    · refine ⟨fun z hz ↦ by
          rw [show SameReg = curveOut γ a b by simp [SameReg], curveOut_def]
          exact ⟨hS_mc hz, hall z hz⟩,
        by simpa [SameReg, OppReg] using (disjoint_curveIn_curveOut γ a b).symm,
        fun ε hε ↦
          let ⟨w₁, hw₁, _, _, hlt, _⟩ := hγ.exists_mem_curveIn_and_curveOut_near hζ₀_car hε
          ⟨w₁, by simpa [OppReg] using hw₁, hlt⟩,
        fun _ hw ↦ by simp only [OppReg, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, curveIn_def] at hw
                      exact hw.1,
        fun w hw z hz ↦ by
          simp only [OppReg, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, curveIn_def] at hw ⊢
          obtain ⟨hM, hI⟩ := hγ.ball_subset_metricCompl_and_index_eq hw.1
          exact ⟨hM hz, (hI z hz).trans hw.2⟩,
        fun _ hw ↦ by simp only [OppReg, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hw ⊢
                      exact hγ.closedBall_subset_closure_curveIn (subset_closure hw),
        fun _ hw ↦ by simp only [SameReg, OppReg, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hw ⊢
                      exact hγ.infDist_curveOut_eq_infDist_pathCarrier (subset_closure hw),
        fun ξ hξ η hη ↦ by
          simp only [SameReg, OppReg, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hξ hη
          obtain ⟨p, hp_seg, hp_car⟩ := hγ.exists_mem_inter_pathCarrier_of_joins hη hξ
            (isPolygonalPath_linPath η ξ).isParamPath (linPath_zero η ξ) (linPath_one η ξ)
          rw [pathCarrier_linPath] at hp_seg
          obtain ⟨τ, hτ, rfl⟩ := hγ.isParamPath.pathCarrier_eq_image ▸ hp_car
          exact ⟨τ, hτ, hp_seg⟩⟩
    · refine ⟨fun z hz ↦ by
          rw [show SameReg = curveIn γ a b by simp [SameReg], curveIn_def]
          exact ⟨hS_mc hz, hall z hz⟩,
        by simpa [SameReg, OppReg] using disjoint_curveIn_curveOut γ a b,
        fun ε hε ↦
          let ⟨_, _, w₂, hw₂, _, hlt⟩ := hγ.exists_mem_curveIn_and_curveOut_near hζ₀_car hε
          ⟨w₂, by simpa [OppReg] using hw₂, hlt⟩,
        fun _ hw ↦ by simp only [OppReg, ↓reduceIte, curveOut_def] at hw; exact hw.1,
        fun w hw z hz ↦ by
          simp only [OppReg, ↓reduceIte, curveOut_def] at hw ⊢
          obtain ⟨hM, hI⟩ := hγ.ball_subset_metricCompl_and_index_eq hw.1
          exact ⟨hM hz, (hI z hz).trans hw.2⟩,
        fun _ hw ↦ by simp only [OppReg, ↓reduceIte] at hw ⊢
                      exact hγ.closedBall_subset_closure_curveOut (subset_closure hw),
        fun _ hw ↦ by simp only [SameReg, OppReg, ↓reduceIte] at hw ⊢
                      exact hγ.infDist_curveIn_eq_infDist_pathCarrier (subset_closure hw),
        fun ξ hξ η hη ↦ by
          simp only [SameReg, OppReg, ↓reduceIte] at hξ hη
          obtain ⟨p, hp_seg, hp_car⟩ := hγ.exists_mem_inter_pathCarrier_of_joins hξ hη
            (isPolygonalPath_linPath ξ η).isParamPath (linPath_zero ξ η) (linPath_one ξ η)
          rw [pathCarrier_linPath, segment_symm] at hp_seg
          obtain ⟨τ, hτ, rfl⟩ := hγ.isParamPath.pathCarrier_eq_image ▸ hp_car
          exact ⟨τ, hτ, hp_seg⟩⟩
  obtain ⟨hSame_sub, hDisj, hOpp_near, hOpp_sub, hOpp_ball, hOpp_cball, hInf_same, hJoins⟩ := hReg
  set eT : ℂ := (‖u‖⁻¹ : ℝ) • u
  set eN : ℂ := Complex.I * eT
  obtain ⟨heT_norm, heN_norm, hdecomp, hcoord⟩ := unit_frame_props hu
  have heN_ne : eN ≠ 0 := norm_pos_iff.mp (by rw [heN_norm]; exact one_pos)
  obtain ⟨w, hwOpp, hw_lt_cos⟩ := hOpp_near ((δ / 2) * Real.cos θ) (mul_pos (half_pos hδ) hcos)
  have hw_lt : ‖w - ζ₀‖ < δ / 2 :=
    hw_lt_cos.trans_le (mul_le_of_le_one_right (by positivity) (Real.cos_le_one θ))
  set d : ℝ := Metric.infDist w (pathCarrier γ a b)
  have hd_pos : 0 < d :=
    (mem_metricCompl_iff_infDist_pos hγ.isParamPath.nonempty_pathCarrier).mp (hOpp_sub hwOpp)
  have hd_lt : d < δ / 2 :=
    (show d ≤ ‖w - ζ₀‖ by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := w) hζ₀_car).trans_lt
      hw_lt
  set xw : ℝ := ((w - ζ₀) * star eT).re
  set yw : ℝ := ((w - ζ₀) * star eT).im
  have hw_eq : w = ζ₀ + (xw • eT + yw • eN) := by
    have hd := hdecomp (w - ζ₀); dsimp only [eT, eN, xw, yw] at hd ⊢; rw [← hd]; abel
  have hw_sq : ‖w - ζ₀‖ ^ 2 = xw ^ 2 + yw ^ 2 := by
    have h := (hcoord xw yw).2.2
    rwa [show xw • eT + yw • eN = w - ζ₀ by rw [hw_eq]; abel] at h
  have hxw_le : |xw| ≤ ‖w - ζ₀‖ :=
    le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg yw]) (norm_nonneg _)
  have hyw_le : |yw| ≤ ‖w - ζ₀‖ :=
    le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg xw]) (norm_nonneg _)
  have hmem_int (x y : ℝ) :
      ζ₀ + (x • eT + y • eN) ∈ interior (axisCone ζ₀ u θ) ↔
        |x| * Real.sin θ < |y| * Real.cos θ := by
    obtain ⟨hre, him, -⟩ := hcoord x y
    rw [mem_interior_axisCone_iff hu hθ, add_sub_cancel_left, hre, him, abs_mul, abs_mul,
      abs_of_pos hu_pos, mul_assoc, mul_assoc, mul_lt_mul_iff_right₀ hu_pos]
  have hd_le_xw : d ≤ |xw| := by
    by_contra hlt; push Not at hlt
    let p₀ : ℂ := ζ₀ + ((0 : ℝ) • eT + yw • eN)
    have hp₀_opp : p₀ ∈ OppReg := hOpp_ball w hwOpp (by
      rw [Metric.mem_ball, dist_eq_norm,
        show p₀ - w = (-xw) • eT by
          dsimp only [p₀]; rw [hw_eq, zero_smul, zero_add, neg_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_neg, heT_norm, mul_one]; exact hlt)
    rcases eq_or_ne yw 0 with hy0 | hy0
    · exact disjoint_left.mp (disjoint_self_metricCompl (pathCarrier γ a b)) hζ₀_car
        ((show p₀ = ζ₀ by simp [p₀, hy0]) ▸ hOpp_sub hp₀_opp)
    · exact disjoint_left.mp hDisj
        (hSame_sub ⟨(hmem_int 0 yw).mpr (by simp [abs_pos.mpr hy0, hcos]),
          by rw [Metric.mem_closedBall, dist_eq_norm, show p₀ - ζ₀ = yw • eN by simp [p₀],
               norm_smul, Real.norm_eq_abs, heN_norm, mul_one]; linarith⟩) hp₀_opp
  have hyw_cone : |yw| * Real.cos θ ≤ |xw| * Real.sin θ := by
    by_contra hgt; push Not at hgt
    exact disjoint_left.mp hDisj (hSame_sub ⟨by rw [hw_eq, hmem_int]; exact hgt,
      by rw [Metric.mem_closedBall, dist_eq_norm]; linarith⟩) hwOpp
  set ys : ℝ := |xw| * (Real.sin θ / Real.cos θ)
  have hys_cos : ys * Real.cos θ = |xw| * Real.sin θ := by dsimp only [ys]; field_simp [hcos.ne']
  have hys_pos : 0 < ys := mul_pos (hd_pos.trans_le hd_le_xw) (div_pos hsin hcos)
  have hyw_abs : |yw| ≤ ys := by nlinarith
  have hξ_norm (s : ℝ) (hs : |s| = ys) : ‖ζ₀ + (xw • eT + s • eN) - ζ₀‖ < δ / 2 := by
    have hval : xw ^ 2 + ys ^ 2 = (|xw| / Real.cos θ) ^ 2 := by
      dsimp only [ys]; rw [← sq_abs xw]; field_simp [hcos.ne']
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hlt_div : |xw| / Real.cos θ < δ / 2 := (div_lt_iff₀ hcos).mpr (hxw_le.trans_lt hw_lt_cos)
    rw [add_sub_cancel_left]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
      rw [(hcoord xw s).2.2, ← sq_abs s, hs, hval]
      exact sq_lt_sq' (by linarith [div_pos (hd_pos.trans_le hd_le_xw) hcos]) hlt_div)
  have hξ_cl (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      ζ₀ + (xw • eT + (sgn * ys) • eN) ∈ closure SameReg := by
    have hsg : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> simp
    rw [Metric.mem_closure_iff]
    intro ε hε
    set s : ℝ := min (ε / 2) (δ / 4)
    have hs_pos : 0 < s := lt_min (half_pos hε) (by positivity)
    let q : ℂ := ζ₀ + (xw • eT + (sgn * (ys + s)) • eN)
    have hdist_q : dist (ζ₀ + (xw • eT + (sgn * ys) • eN)) q = s := by
      rw [dist_eq_norm, show (ζ₀ + (xw • eT + (sgn * ys) • eN)) - q = (-(sgn * s)) • eN by
        dsimp only [q]; rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_smul,
          show sgn * ys - sgn * (ys + s) = -(sgn * s) by ring],
        norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, hsg, one_mul, abs_of_pos hs_pos, heN_norm,
        mul_one]
    have hq_int : q ∈ interior (axisCone ζ₀ u θ) := by
      rw [hmem_int, abs_mul, hsg, one_mul, abs_of_pos (show 0 < ys + s by linarith)]; nlinarith
    have hq_ball : q ∈ Metric.closedBall ζ₀ δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hξ_lt := hξ_norm (sgn * ys) (by rw [abs_mul, hsg, one_mul, abs_of_pos hys_pos])
      have htri := dist_triangle q (ζ₀ + (xw • eT + (sgn * ys) • eN)) ζ₀
      rw [dist_comm q (ζ₀ + (xw • eT + (sgn * ys) • eN)), hdist_q, dist_eq_norm,
        dist_eq_norm] at htri
      linarith [min_le_right (ε / 2) (δ / 4)]
    exact ⟨q, hSame_sub ⟨hq_int, hq_ball⟩, by rw [hdist_q]; linarith [min_le_left (ε / 2) (δ / 4)]⟩
  let ξ₁ : ℂ := ζ₀ + (xw • eT + ys • eN)
  let ξ₂ : ℂ := ζ₀ + (xw • eT + (-ys) • eN)
  have hξ₁_cl : ξ₁ ∈ closure SameReg := by simpa [ξ₁] using hξ_cl 1 (Or.inl rfl)
  have hξ₂_cl : ξ₂ ∈ closure SameReg := by simpa [ξ₂] using hξ_cl (-1) (Or.inr rfl)
  have hξ₁_eq : ξ₁ = w + (ys - yw) • eN := by dsimp only [ξ₁]; rw [hw_eq, sub_smul]; abel
  have hξ₂_eq : ξ₂ = w + (-ys - yw) • eN := by
    dsimp only [ξ₂]; rw [hw_eq, sub_smul, neg_smul]; abel
  have hd_le_top : d ≤ ys - yw := by
    have hle : d ≤ dist w ξ₁ := by
      dsimp only [d]; rw [← hInf_same w hwOpp, ← Metric.infDist_closure]
      exact Metric.infDist_le_dist_of_mem hξ₁_cl
    rwa [dist_comm, dist_eq_norm, hξ₁_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [(abs_le.mp hyw_abs).2]), heN_norm, mul_one] at hle
  have hd_le_bot : d ≤ ys + yw := by
    have hle : d ≤ dist w ξ₂ := by
      dsimp only [d]; rw [← hInf_same w hwOpp, ← Metric.infDist_closure]
      exact Metric.infDist_le_dist_of_mem hξ₂_cl
    rwa [dist_comm, dist_eq_norm, hξ₂_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      show |-ys - yw| = ys + yw by rw [show -ys - yw = -(ys + yw) by ring, abs_neg,
        abs_of_nonneg (by linarith [(abs_le.mp hyw_abs).1])], heN_norm, mul_one] at hle
  let η₁ : ℂ := w + d • eN
  let η₂ : ℂ := w + (-d) • eN
  let ξ'₁ : ℂ := w + (ys - yw + d) • eN
  let ξ'₂ : ℂ := w + (-ys - yw - d) • eN
  have hη_props (c : ℝ) (hc : |c| = d) :
      w + c • eN ∈ closure OppReg ∧ w + c • eN ∈ Metric.closedBall ζ₀ δ := by
    have hdist_w : ‖w + c • eN - w‖ = d := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hc, heN_norm, mul_one]
    refine ⟨hOpp_cball w hwOpp (by rw [Metric.mem_closedBall, dist_eq_norm, hdist_w]), ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖w + c • eN - ζ₀‖ ≤ ‖w - ζ₀‖ + ‖c • eN‖ := by
      calc ‖w + c • eN - ζ₀‖ = ‖(w - ζ₀) + c • eN‖ := by abel_nf
        _ ≤ ‖w - ζ₀‖ + ‖c • eN‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_eq_abs, hc, heN_norm, mul_one] at htri; linarith
  obtain ⟨hη₁_cl, hη₁_ball⟩ := hη_props d (abs_of_pos hd_pos)
  obtain ⟨hη₂_cl, hη₂_ball⟩ := hη_props (-d) (by rw [abs_neg, abs_of_pos hd_pos])
  obtain ⟨τ₁, hτ₁_ab, hτ₁_seg⟩ := hJoins ξ₁ hξ₁_cl η₁ hη₁_cl
  obtain ⟨τ₂, hτ₂_ab, hτ₂_seg⟩ := hJoins ξ₂ hξ₂_cl η₂ hη₂_cl
  have hτ₁_r : τ₁ ∈ Icc (t₀ - r) (t₀ + r) := by
    have hξ₁_ball : ξ₁ ∈ Metric.closedBall ζ₀ δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hξ_norm ys (abs_of_pos hys_pos)]
    have hb := (convex_closedBall ζ₀ δ).segment_subset hη₁_ball hξ₁_ball hτ₁_seg
    rw [Metric.mem_closedBall, dist_eq_norm] at hb; exact hloc τ₁ hτ₁_ab (by linarith)
  have hτ₂_r : τ₂ ∈ Icc (t₀ - r) (t₀ + r) := by
    have hξ₂_ball : ξ₂ ∈ Metric.closedBall ζ₀ δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [hξ_norm (-ys) (by rw [abs_neg, abs_of_pos hys_pos])]
    have hb := (convex_closedBall ζ₀ δ).segment_subset hη₂_ball hξ₂_ball hτ₂_seg
    rw [Metric.mem_closedBall, dist_eq_norm] at hb; exact hloc τ₂ hτ₂_ab (by linarith)
  have hτ₁_ext : γ τ₁ ∈ segment ℝ ξ'₁ η₁ := by
    rw [segment_symm]
    exact (convex_segment η₁ ξ'₁).segment_subset (left_mem_segment ℝ _ _)
      (hξ₁_eq ▸ mem_segment_line hd_le_top (by linarith)) hτ₁_seg
  have hτ₂_ext : γ τ₂ ∈ segment ℝ ξ'₂ η₂ :=
    (convex_segment ξ'₂ η₂).segment_subset (right_mem_segment ℝ _ _)
      (hξ₂_eq ▸ mem_segment_line (by linarith) (by linarith)) hτ₂_seg
  set ε : ℝ := (Real.pi / 2 - θ) / 2
  have hε : ε ∈ Ioo 0 (Real.pi / 2) := ⟨by dsimp only [ε]; linarith [hθ.2],
    by dsimp only [ε]; linarith [hθ.1, Real.pi_pos]⟩
  have hη_ne : η₁ ≠ η₂ := fun heq ↦ (smul_ne_zero (by linarith : (2 * d : ℝ) ≠ 0) heN_ne) (by
    have h0 := sub_eq_zero.mpr heq; dsimp only [η₁, η₂] at h0
    rwa [add_sub_add_left_eq_sub, ← sub_smul, sub_neg_eq_add, ← two_mul] at h0)
  have hsinε : 0 < Real.sin ε := (sin_cos_pos hε).1
  obtain ⟨hγ_ne, hang_chord⟩ := acuteAngleWithLine_sub_le_of_infDist_segment_le
    (isLine_lineThrough heN_ne) (add_smul_mem_lineThrough w eN _) (add_smul_mem_lineThrough w eN _)
    (add_smul_mem_lineThrough w eN _) (add_smul_mem_lineThrough w eN _) hη_ne
    (openSegment_symm ℝ η₂ ξ'₁ ▸ mem_openSegment_line (by linarith) (by linarith))
    (openSegment_symm ℝ ξ'₂ η₁ ▸ mem_openSegment_line (by linarith) (by linarith)) hε
    (by rw [Metric.infDist_zero_of_mem hτ₁_ext]; positivity)
    (by rw [Metric.infDist_zero_of_mem hτ₂_ext]; positivity)
  have hτ_ne : τ₁ ≠ τ₂ := fun heq ↦ hγ_ne (congrArg γ heq.symm)
  have hex_tc : ∃ tc ∈ Icc (t₀ - r) (t₀ + r), acuteAngle (deriv γ tc) (γ τ₂ - γ τ₁) = 0 := by
    have haux (a' b' : ℝ) (ha' : a' ∈ Icc (t₀ - r) (t₀ + r)) (hb' : b' ∈ Icc (t₀ - r) (t₀ + r))
        (hab' : a' < b') (hγab : γ a' ≠ γ b') :
        ∃ tc ∈ Icc (t₀ - r) (t₀ + r), acuteAngle (deriv γ tc) (γ b' - γ a') = 0 := by
      have hsub : Icc a' b' ⊆ Icc (t₀ - r) (t₀ + r) := Icc_subset_Icc ha'.1 hb'.2
      have hd : IsDiffPath γ a' b' := isDiffPath_iff.mpr ⟨hab', hdiff_r.mono isCompact_Icc hsub⟩
      obtain ⟨tc, htc, hang⟩ := hd.exists_mem_Ioo_acuteAngle_deriv_eq_zero hγab fun t ht ↦
        norm_pos_iff.mp (by linarith [hderiv_norm t (hsub (Ioo_subset_Icc_self ht))])
      exact ⟨tc, hsub (Ioo_subset_Icc_self htc), hang⟩
    rcases lt_or_gt_of_ne hτ_ne with hlt | hgt
    · exact haux τ₁ τ₂ hτ₁_r hτ₂_r hlt hγ_ne.symm
    · obtain ⟨tc, htc, hang⟩ := haux τ₂ τ₁ hτ₂_r hτ₁_r hgt hγ_ne
      exact ⟨tc, htc, by rwa [← acuteAngle_neg_right, neg_sub] at hang⟩
  obtain ⟨tc, htc_r, htc_chord⟩ := hex_tc
  have htc_ne : deriv γ tc ≠ 0 := norm_pos_iff.mp (by linarith [hderiv_norm tc htc_r])
  have htri := acuteAngleWithLine_triangle (u := deriv γ tc) (L := lineThrough w eN)
    (sub_ne_zero.mpr hγ_ne) (isLine_lineThrough (z₀ := w) heN_ne)
  have hline_eq : acuteAngleWithLine (deriv γ tc) (lineThrough w eN) =
      Real.pi / 2 - acuteAngle (deriv γ tc) u := by
    rw [acuteAngleWithLine_lineThrough heN_ne,
      show eN = (‖u‖⁻¹ : ℝ) • (Complex.I * u) by
        dsimp only [eN, eT]; simp only [Complex.real_smul]; ring,
      acuteAngle_smul_right (inv_ne_zero hu_pos.ne'), acuteAngle_mul_I_right htc_ne hu]
  have htc_lt := hderiv_ang tc htc_r
  dsimp only [ε] at hang_chord
  linarith [hθ.2]

/-- **Proposition `\label{jun04p1}`**: at any smooth parameter `t₀` of a parameterized Jordan curve
`γ` on `[a, b]` and any acute angle `θ ∈ (0, π / 2)`, there exist `r, δ > 0` with
`[t₀ - r, t₀ + r] ⊆ (a, b)` such that: (i) all points of `γ` within `2 * δ` of `γ t₀` come from
`[t₀ - r, t₀ + r]`; (ii) points `z` in `interior (axisCone (γ t₀) (deriv γ t₀) θ)` within `δ` of
`γ t₀` satisfy `0 < infDist z (-K) ≤ infDist z (pathCarrier γ a b)`; and (iii) any two such points
on opposite sides of `tangentLineAt γ t₀` have complementary Jordan curve indices. -/
theorem IsParamJordanCurve.exists_cone_crossing
    {γ : ℝ → ℂ} {a b t₀ θ : ℝ} (hγ : IsParamJordanCurve γ a b)
    (ht₀ : IsSmoothParamAt γ a b t₀) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ r > 0, ∃ δ > 0,
      a < t₀ - r ∧ t₀ + r < b ∧
      (∀ t ∈ Set.Icc a b, ‖γ t - γ t₀‖ ≤ 2 * δ → t ∈ Set.Icc (t₀ - r) (t₀ + r)) ∧
      (pathCarrier γ a b ∩ Metric.closedBall (γ t₀) (2 * δ) =
        γ '' Set.Icc (t₀ - r) (t₀ + r) ∩ Metric.closedBall (γ t₀) (2 * δ)) ∧
      (∀ z ∈ interior (axisCone (γ t₀) (deriv γ t₀) θ), ‖z - γ t₀‖ ≤ δ →
        0 < Metric.infDist z (metricCompl (axisCone (γ t₀) (deriv γ t₀) θ)) ∧
          Metric.infDist z (metricCompl (axisCone (γ t₀) (deriv γ t₀) θ)) ≤
            Metric.infDist z (pathCarrier γ a b)) ∧
      (∀ z ∈ interior (axisCone (γ t₀) (deriv γ t₀) θ) ∩ Metric.closedBall (γ t₀) δ,
        ∀ z' ∈ interior (axisCone (γ t₀) (deriv γ t₀) θ) ∩ Metric.closedBall (γ t₀) δ,
          OppositeSidesOfLine (tangentLineAt γ t₀) z z' →
            jordanCurveIndex γ a b z = 1 - jordanCurveIndex γ a b z') := by
  set ζ₀ := γ t₀
  set u := deriv γ t₀
  have hu : u ≠ 0 := ht₀.deriv_ne_zero
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨hsin, -⟩ := sin_cos_pos hθ
  obtain ⟨r, hr_pos, har, hrb, hdiff_r, hlocal⟩ := exists_smooth_local_radius ht₀ hθ
  obtain ⟨α, hα, hα_loc⟩ := hγ.exists_mem_Ioo_norm_sub_le_imp_mem_Icc ht₀.mem_Ioo hr_pos
    (lt_min (by linarith) (by linarith))
  set δ : ℝ := α / 2
  have hδ_pos : 0 < δ := half_pos hα.1
  have h2δ : 2 * δ = α := by dsimp only [δ]; ring
  have hloc : ∀ t ∈ Icc a b, ‖γ t - ζ₀‖ ≤ 2 * δ → t ∈ Icc (t₀ - r) (t₀ + r) := fun t ht hle ↦
    hα_loc t ht (h2δ ▸ hle)
  have hcar_eq : pathCarrier γ a b ∩ Metric.closedBall ζ₀ (2 * δ) =
      γ '' Icc (t₀ - r) (t₀ + r) ∩ Metric.closedBall ζ₀ (2 * δ) := by
    rw [hγ.isParamPath.pathCarrier_eq_image]
    refine Subset.antisymm ?_
      (inter_subset_inter_left _ (image_mono (Icc_subset_Icc har.le hrb.le)))
    rintro z ⟨⟨t, ht, rfl⟩, hball⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    exact ⟨⟨t, hloc t ht hball, rfl⟩, by rwa [Metric.mem_closedBall, dist_eq_norm]⟩
  set K := axisCone ζ₀ u θ
  have hζ₀_cl : ζ₀ ∈ closure (metricCompl K) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set s : ℝ := ε / (2 * ‖u‖)
    have hs : 0 < s := div_pos hε (by positivity)
    refine ⟨ζ₀ + s • u, (mem_metricCompl_axisCone_iff hθ).mpr ?_, ?_⟩
    · have hmul : ((ζ₀ + s • u) - ζ₀) * star u = ((s * ‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [add_sub_cancel_left, smul_mul_assoc, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.real_smul, Complex.ofReal_mul]
      rw [hmul, Complex.ofReal_im, Complex.ofReal_re, abs_zero, zero_mul,
        abs_of_pos (mul_pos hs (sq_pos_of_pos hu_pos))]
      exact mul_pos (mul_pos hs (sq_pos_of_pos hu_pos)) hsin
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
      dsimp only [s]; field_simp [hu_pos.ne']; linarith
  have hcone_bound : ∀ z ∈ interior K, ‖z - ζ₀‖ ≤ δ →
      0 < Metric.infDist z (metricCompl K) ∧
        Metric.infDist z (metricCompl K) ≤ Metric.infDist z (pathCarrier γ a b) := by
    intro z hz_int hz_norm
    have hz_not_cl : z ∉ closure (metricCompl K) := fun hcl ↦ by
      obtain ⟨w, hw_int, hw_mc⟩ := mem_closure_iff.mp hcl (interior K) isOpen_interior hz_int
      exact disjoint_left.mp ((disjoint_self_metricCompl K).mono_left interior_subset) hw_int hw_mc
    have hinf_pos : 0 < Metric.infDist z (metricCompl K) :=
      (Metric.infDist_pos_iff_notMem_closure (isLocated_metricCompl_axisCone hu hθ).nonempty).mp
        hz_not_cl
    have hinf_le_z : Metric.infDist z (metricCompl K) ≤ ‖z - ζ₀‖ := by
      rw [← Metric.infDist_closure]
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := z) hζ₀_cl
    refine ⟨hinf_pos, (Metric.le_infDist hγ.isParamPath.nonempty_pathCarrier).mpr fun p hp ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := hγ.isParamPath.pathCarrier_eq_image ▸ hp
    by_contra hlt; push Not at hlt
    have hnot_mc : γ t ∉ metricCompl K := fun hmc ↦
      not_lt_of_ge (Metric.infDist_le_dist_of_mem hmc) hlt
    rw [dist_eq_norm] at hlt
    have ht_ne : t ≠ t₀ := by rintro rfl; linarith
    have hγt_norm : ‖γ t - ζ₀‖ ≤ 2 * δ := by
      have htri : ‖γ t - ζ₀‖ ≤ ‖z - γ t‖ + ‖z - ζ₀‖ := by
        rw [norm_sub_rev z (γ t)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    exact hnot_mc ((hlocal t (hloc t ht hγt_norm)).1 ht_ne)
  set S₁ : Set ℂ := interior K ∩ posHalfPlane ζ₀ u ∩ Metric.closedBall ζ₀ δ
  set S₂ : Set ℂ := interior K ∩ negHalfPlane ζ₀ u ∩ Metric.closedBall ζ₀ δ
  have hS_sub : interior K ∩ Metric.closedBall ζ₀ δ ⊆ metricCompl (pathCarrier γ a b) := by
    rintro z ⟨hz_int, hz_ball⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_ball
    obtain ⟨hpos, hle⟩ := hcone_bound z hz_int hz_ball
    exact (mem_metricCompl_iff_infDist_pos hγ.isParamPath.nonempty_pathCarrier).mpr
      (hpos.trans_le hle)
  have hS₁_conv : Convex ℝ S₁ :=
    (convex_interior_axisCone_inter_posHalfPlane ζ₀ u hθ).inter (convex_closedBall ζ₀ δ)
  have hS₂_conv : Convex ℝ S₂ :=
    (convex_interior_axisCone_inter_negHalfPlane ζ₀ u hθ).inter (convex_closedBall ζ₀ δ)
  have hS₁_mc : S₁ ⊆ metricCompl (pathCarrier γ a b) := fun _ hz ↦ hS_sub ⟨hz.1.1, hz.2⟩
  have hS₂_mc : S₂ ⊆ metricCompl (pathCarrier γ a b) := fun _ hz ↦ hS_sub ⟨hz.1.1, hz.2⟩
  let z₁ : ℂ := ζ₀ + (δ / ‖u‖) • (Complex.I * u)
  let z₂ : ℂ := ζ₀ + (-(δ / ‖u‖)) • (Complex.I * u)
  have hz_pt (c : ℝ) (hc : |c| = δ / ‖u‖) :
      ζ₀ + c • (Complex.I * u) ∈ interior K ∧ ζ₀ + c • (Complex.I * u) ∈ Metric.closedBall ζ₀ δ ∧
        ((ζ₀ + c • (Complex.I * u) - ζ₀) * star u).im = c * ‖u‖ ^ 2 := by
    have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hc; exact (div_pos hδ_pos hu_pos).ne hc
    have hnorm : ‖ζ₀ + c • (Complex.I * u) - ζ₀‖ = δ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hc, norm_mul, Complex.norm_I, one_mul,
        div_mul_cancel₀ _ hu_pos.ne']
    have him : ((ζ₀ + c • (Complex.I * u) - ζ₀) * star u).im = c * ‖u‖ ^ 2 := by
      rw [add_sub_cancel_left, smul_mul_assoc, mul_assoc, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.smul_im, smul_eq_mul, Complex.I_mul_im,
        Complex.ofReal_re]
    exact ⟨mem_interior_axisCone_of_mem_normal hu hθ (add_smul_mem_lineThrough _ _ _)
        (fun h ↦ by rw [h, sub_self, norm_zero] at hnorm; linarith),
      by rw [Metric.mem_closedBall, dist_eq_norm, hnorm], him⟩
  obtain ⟨hz₁_int, hz₁_ball, hz₁_im⟩ := hz_pt (δ / ‖u‖) (abs_of_pos (div_pos hδ_pos hu_pos))
  obtain ⟨hz₂_int, hz₂_ball, hz₂_im⟩ :=
    hz_pt (-(δ / ‖u‖)) (by rw [abs_neg, abs_of_pos (div_pos hδ_pos hu_pos)])
  have hz₁_S₁ : z₁ ∈ S₁ := ⟨⟨hz₁_int, by
    rw [mem_posHalfPlane_iff, hz₁_im]; exact mul_pos (div_pos hδ_pos hu_pos) (by positivity)⟩,
    hz₁_ball⟩
  have hz₂_S₂ : z₂ ∈ S₂ := ⟨⟨hz₂_int, by
    rw [mem_negHalfPlane_iff, hz₂_im, neg_mul, neg_lt_zero]
    exact mul_pos (div_pos hδ_pos hu_pos) (by positivity)⟩, hz₂_ball⟩
  have hz₁₂_ne : jordanCurveIndex γ a b z₁ ≠ jordanCurveIndex γ a b z₂ := fun heq ↦
    not_same_index_on_halfCones hγ ht₀ hθ hδ_pos hdiff_r hloc
      (fun t ht ↦ (hlocal t ht).2.1) (fun t ht ↦ (hlocal t ht).2.2) hS_sub
      (jordanCurveIndex_eq_zero_or_one γ a b z₁) fun z hz ↦ by
        rcases interior_axisCone_subset_halfPlanes hu hθ hz.1 with hp | hn
        · exact index_eq_of_convex_subset_metricCompl hγ hS₁_conv hS₁_mc ⟨⟨hz.1, hp⟩, hz.2⟩ hz₁_S₁
        · exact (index_eq_of_convex_subset_metricCompl hγ hS₂_conv hS₂_mc ⟨⟨hz.1, hn⟩, hz.2⟩
            hz₂_S₂).trans heq.symm
  refine ⟨r, hr_pos, δ, hδ_pos, har, hrb, hloc, hcar_eq, hcone_bound, fun z hz z' hz' hopp ↦ ?_⟩
  rw [tangentLineAt_def] at hopp
  have h01₁ := jordanCurveIndex_eq_zero_or_one γ a b z₁
  have h01₂ := jordanCurveIndex_eq_zero_or_one γ a b z₂
  rcases interior_axisCone_subset_halfPlanes hu hθ hz.1 with hpz | hnz <;>
    rcases interior_axisCone_subset_halfPlanes hu hθ hz'.1 with hpz' | hnz'
  · exact absurd hopp (not_oppositeSidesOfLine_of_mem_posHalfPlane hpz hpz')
  · have h1 := index_eq_of_convex_subset_metricCompl hγ hS₁_conv hS₁_mc ⟨⟨hz.1, hpz⟩, hz.2⟩ hz₁_S₁
    have h2 := index_eq_of_convex_subset_metricCompl hγ hS₂_conv hS₂_mc
      ⟨⟨hz'.1, hnz'⟩, hz'.2⟩ hz₂_S₂
    omega
  · have h1 := index_eq_of_convex_subset_metricCompl hγ hS₂_conv hS₂_mc ⟨⟨hz.1, hnz⟩, hz.2⟩ hz₂_S₂
    have h2 := index_eq_of_convex_subset_metricCompl hγ hS₁_conv hS₁_mc
      ⟨⟨hz'.1, hpz'⟩, hz'.2⟩ hz₁_S₁
    omega
  · exact absurd hopp (not_oppositeSidesOfLine_of_mem_negHalfPlane hnz hnz')

/-! ### 3. Transverse line crossing (`\label{jan24c1}`) and normal well-containedness
(`\label{feb11c1}`) -/

/-- **Corollary `\label{jan24c1}`**: if a planar line `L` intersects `tangentLineAt γ t₀` uniquely
at a smooth point `γ t₀` of a parameterized Jordan curve `γ`, then there exist `r, δ > 0` and
points `z₁, z₂ ∈ L` on opposite sides of `tangentLineAt γ t₀` at distance `δ` from `γ t₀` such that
one half-open segment `(γ t₀, zₖ]` lies in `curveIn γ a b` and the other in `curveOut γ a b`. -/
theorem IsParamJordanCurve.exists_line_crossing
    {γ : ℝ → ℂ} {a b t₀ : ℝ} {L : Set ℂ} (hγ : IsParamJordanCurve γ a b)
    (ht₀ : IsSmoothParamAt γ a b t₀) (hL : IsLine L)
    (hLT : IntersectsUniquelyAt L (tangentLineAt γ t₀) (γ t₀)) :
    ∃ r > 0, ∃ δ > 0,
      a < t₀ - r ∧ t₀ + r < b ∧
      (∀ t ∈ Set.Icc a b, ‖γ t - γ t₀‖ ≤ 2 * δ → t ∈ Set.Icc (t₀ - r) (t₀ + r)) ∧
      (pathCarrier γ a b ∩ Metric.closedBall (γ t₀) (2 * δ) =
        γ '' Set.Icc (t₀ - r) (t₀ + r) ∩ Metric.closedBall (γ t₀) (2 * δ)) ∧
      ∃ z₁ ∈ L, ∃ z₂ ∈ L,
        OppositeSidesOfLine (tangentLineAt γ t₀) z₁ z₂ ∧
        ‖z₁ - γ t₀‖ = δ ∧ ‖z₂ - γ t₀‖ = δ ∧
        ((iocSegment (γ t₀) z₁ ⊆ curveIn γ a b ∧ iocSegment (γ t₀) z₂ ⊆ curveOut γ a b) ∨
          (iocSegment (γ t₀) z₁ ⊆ curveOut γ a b ∧ iocSegment (γ t₀) z₂ ⊆ curveIn γ a b)) := by
  set ζ₀ := γ t₀
  set u := deriv γ t₀
  have hu : u ≠ 0 := ht₀.deriv_ne_zero
  have hmem := (intersectsUniquelyAt_iff.mp hLT).1
  obtain ⟨v, hv, hL_eq⟩ := hL.exists_mem_eq_lineThrough hmem.1
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hφ_pos : 0 < acuteAngle v u := by
    have h := (intersectsUniquelyAt_iff_pos_acuteAngleOfLines hL ht₀.isLine_tangentLineAt hmem).mp
      hLT
    rwa [hL_eq, tangentLineAt_def, acuteAngleOfLines_lineThrough hv hu] at h
  set φ : ℝ := acuteAngle v u
  have hφ_le : φ ≤ Real.pi / 2 := acuteAngle_le_pi_div_two v u
  set θ : ℝ := φ / 2
  have hθ_eq : θ = φ / 2 := rfl
  have hθ : θ ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hL_in_cone : ∀ t : ℝ, t ≠ 0 → ζ₀ + t • v ∈ interior (axisCone ζ₀ u θ) := fun t ht ↦ by
    rw [mem_interior_axisCone_iff hu hθ, add_sub_cancel_left, smul_mul_assoc, Complex.smul_re,
      Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, mul_assoc, mul_assoc,
      mul_lt_mul_iff_right₀ (abs_pos.mpr ht)]
    have hsin_sub : 0 < Real.sin (φ - θ) :=
      (sin_cos_pos (show φ - θ ∈ Ioo 0 (Real.pi / 2) by constructor <;> linarith)).1
    rw [Real.sin_sub, sub_pos, sin_acuteAngle hv hu, cos_acuteAngle hv hu] at hsin_sub
    have hprod_pos : 0 < ‖v‖ * ‖u‖ := mul_pos hv_pos (norm_pos_iff.mpr hu)
    have hmul := mul_lt_mul_of_pos_left hsin_sub hprod_pos
    field_simp [hprod_pos.ne'] at hmul ⊢; linarith
  obtain ⟨r, hr, δ, hδ, har, hrb, hloc, hcar, hcone, hopp_idx⟩ :=
    hγ.exists_cone_crossing ht₀ hθ
  let z₁ : ℂ := ζ₀ + (δ / ‖v‖) • v
  let z₂ : ℂ := ζ₀ + (-(δ / ‖v‖)) • v
  have hz₁_norm : ‖z₁ - ζ₀‖ = δ := by
    rw [show z₁ - ζ₀ = (δ / ‖v‖) • v by simp [z₁], norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv_pos.ne']
  have hz₂_norm : ‖z₂ - ζ₀‖ = δ := by
    rw [show z₂ - ζ₀ = (-(δ / ‖v‖)) • v by simp [z₂], norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos hδ hv_pos), div_mul_cancel₀ _ hv_pos.ne']
  have hz₁₂_opp : OppositeSidesOfLine (tangentLineAt γ t₀) z₁ z₂ := by
    rw [tangentLineAt_def, oppositeSidesOfLine_lineThrough_iff hu,
      show z₁ - ζ₀ = (δ / ‖v‖) • v by simp [z₁], show z₂ - ζ₀ = (-(δ / ‖v‖)) • v by simp [z₂],
      smul_mul_assoc, smul_mul_assoc, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    have hsq : 0 < ((δ / ‖v‖) * (v * star u).im) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (div_pos hδ hv_pos).ne' ((acuteAngle_pos_iff hv hu).mp hφ_pos))
    nlinarith
  have hioc_mc (c : ℝ) (hc : |c| = δ / ‖v‖) :
      iocSegment ζ₀ (ζ₀ + c • v) ⊆ metricCompl (pathCarrier γ a b) := by
    rintro w hw
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := mem_iocSegment_iff.mp hw
    have hw_eq : (1 - s) • ζ₀ + s • (ζ₀ + c • v) = ζ₀ + (s * c) • v := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
    have hsc_ne : s * c ≠ 0 := mul_ne_zero hs0.ne' fun h0 ↦ by
      rw [h0, abs_zero] at hc; exact (div_pos hδ hv_pos).ne hc
    have hw_norm : ‖ζ₀ + (s * c) • v - ζ₀‖ ≤ δ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hs0, hc,
        mul_assoc, div_mul_cancel₀ _ hv_pos.ne']
      exact mul_le_of_le_one_left hδ.le hs1
    rw [hw_eq]
    obtain ⟨hpos, hle⟩ := hcone _ (hL_in_cone (s * c) hsc_ne) hw_norm
    exact (mem_metricCompl_iff_infDist_pos hγ.isParamPath.nonempty_pathCarrier).mpr
      (hpos.trans_le hle)
  have hmc₁ : iocSegment ζ₀ z₁ ⊆ metricCompl (pathCarrier γ a b) :=
    hioc_mc (δ / ‖v‖) (abs_of_pos (div_pos hδ hv_pos))
  have hmc₂ : iocSegment ζ₀ z₂ ⊆ metricCompl (pathCarrier γ a b) :=
    hioc_mc (-(δ / ‖v‖)) (by rw [abs_neg, abs_of_pos (div_pos hδ hv_pos)])
  have hidx_diff : jordanCurveIndex γ a b z₁ = 1 - jordanCurveIndex γ a b z₂ :=
    hopp_idx z₁ ⟨hL_in_cone _ (div_pos hδ hv_pos).ne', by
        rw [Metric.mem_closedBall, dist_eq_norm, hz₁_norm]⟩
      z₂ ⟨hL_in_cone _ (neg_ne_zero.mpr (div_pos hδ hv_pos).ne'), by
        rw [Metric.mem_closedBall, dist_eq_norm, hz₂_norm]⟩ hz₁₂_opp
  refine ⟨r, hr, δ, hδ, har, hrb, hloc, hcar, z₁, hL_eq ▸ add_smul_mem_lineThrough ζ₀ v _,
    z₂, hL_eq ▸ add_smul_mem_lineThrough ζ₀ v _, hz₁₂_opp, hz₁_norm, hz₂_norm, ?_⟩
  rcases jordanCurveIndex_eq_zero_or_one γ a b z₂ with h2 | h2
  · exact Or.inl ⟨fun w hw ↦ by
        rw [curveIn_def]
        exact ⟨hmc₁ hw, (index_eq_of_convex_subset_metricCompl hγ (convex_iocSegment _ _) hmc₁ hw
          (right_mem_iocSegment _ _)).trans (by omega)⟩,
      fun w hw ↦ by
        rw [curveOut_def]
        exact ⟨hmc₂ hw, (index_eq_of_convex_subset_metricCompl hγ (convex_iocSegment _ _) hmc₂ hw
          (right_mem_iocSegment _ _)).trans h2⟩⟩
  · exact Or.inr ⟨fun w hw ↦ by
        rw [curveOut_def]
        exact ⟨hmc₁ hw, (index_eq_of_convex_subset_metricCompl hγ (convex_iocSegment _ _) hmc₁ hw
          (right_mem_iocSegment _ _)).trans (by omega)⟩,
      fun w hw ↦ by
        rw [curveIn_def]
        exact ⟨hmc₂ hw, (index_eq_of_convex_subset_metricCompl hγ (convex_iocSegment _ _) hmc₂ hw
          (right_mem_iocSegment _ _)).trans h2⟩⟩

/-- Specialization of `IsParamJordanCurve.exists_line_crossing` to `normalLineAt γ t₀`. -/
theorem IsParamJordanCurve.exists_normal_crossing
    {γ : ℝ → ℂ} {a b t₀ : ℝ} (hγ : IsParamJordanCurve γ a b)
    (ht₀ : IsSmoothParamAt γ a b t₀) :
    ∃ r > 0, ∃ δ > 0,
      a < t₀ - r ∧ t₀ + r < b ∧
      (∀ t ∈ Set.Icc a b, ‖γ t - γ t₀‖ ≤ 2 * δ → t ∈ Set.Icc (t₀ - r) (t₀ + r)) ∧
      (pathCarrier γ a b ∩ Metric.closedBall (γ t₀) (2 * δ) =
        γ '' Set.Icc (t₀ - r) (t₀ + r) ∩ Metric.closedBall (γ t₀) (2 * δ)) ∧
      ∃ z₁ ∈ normalLineAt γ t₀, ∃ z₂ ∈ normalLineAt γ t₀,
        OppositeSidesOfLine (tangentLineAt γ t₀) z₁ z₂ ∧
        ‖z₁ - γ t₀‖ = δ ∧ ‖z₂ - γ t₀‖ = δ ∧
        ((iocSegment (γ t₀) z₁ ⊆ curveIn γ a b ∧ iocSegment (γ t₀) z₂ ⊆ curveOut γ a b) ∨
          (iocSegment (γ t₀) z₁ ⊆ curveOut γ a b ∧ iocSegment (γ t₀) z₂ ⊆ curveIn γ a b)) :=
  hγ.exists_line_crossing ht₀ ht₀.isLine_normalLineAt ht₀.intersectsUniquelyAt_normal_tangent

/-- **Corollary `\label{feb11c1}`**: under the cone distance bound of Proposition `\label{jun04p1}`,
for any `z₁ ∈ normalLineAt γ t₀` at distance `δ > 0` from `γ t₀` and any
`ζ ∈ iocSegment (γ t₀) z₁`, the closed segment `segment ℝ ζ z₁` is well-contained in
`metricCompl (pathCarrier γ a b)`. -/
theorem wellContained_segment_metricCompl_of_cone_bound
    {γ : ℝ → ℂ} {a b t₀ θ δ : ℝ} {z₁ ζ : ℂ}
    (ht₀ : IsSmoothParamAt γ a b t₀) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hδ : 0 < δ)
    (hcone : ∀ z ∈ interior (axisCone (γ t₀) (deriv γ t₀) θ), ‖z - γ t₀‖ ≤ δ →
      0 < Metric.infDist z (metricCompl (axisCone (γ t₀) (deriv γ t₀) θ)) ∧
        Metric.infDist z (metricCompl (axisCone (γ t₀) (deriv γ t₀) θ)) ≤
          Metric.infDist z (pathCarrier γ a b))
    (hz₁N : z₁ ∈ normalLineAt γ t₀) (hz₁_norm : ‖z₁ - γ t₀‖ = δ)
    (hζ : ζ ∈ iocSegment (γ t₀) z₁) :
    WellContained (segment ℝ ζ z₁) (metricCompl (pathCarrier γ a b)) := by
  set ζ₀ := γ t₀
  set u := deriv γ t₀
  have hu : u ≠ 0 := ht₀.deriv_ne_zero
  have hcos : 0 < Real.cos θ := (sin_cos_pos hθ).2
  obtain ⟨t₁, ⟨ht₁_pos, ht₁_le⟩, hζ_eq⟩ := mem_iocSegment_iff.mp hζ
  have hζ_sub : ζ - ζ₀ = t₁ • (z₁ - ζ₀) := by rw [← hζ_eq, sub_smul, one_smul, smul_sub]; abel
  have hζ_norm : ‖ζ - ζ₀‖ = t₁ * δ := by
    rw [hζ_sub, norm_smul, Real.norm_of_nonneg ht₁_pos.le, hz₁_norm]
  set ρ : ℝ := ‖ζ - ζ₀‖ * Real.cos θ
  have hρ_pos : 0 < ρ := mul_pos (hζ_norm.symm ▸ mul_pos ht₁_pos hδ) hcos
  have hseg_comp : IsCompact (segment ℝ ζ z₁) := by
    rw [segment_eq_image_Icc]; exact isCompact_Icc.image_of_continuousOn (by fun_prop)
  have hcar_ne : (pathCarrier γ a b).Nonempty :=
    ⟨ζ₀, mem_pathCarrier_of_mem_Icc (Ioo_subset_Icc_self ht₀.mem_Ioo)⟩
  rw [wellContained_iff]
  refine ⟨ρ / 2, half_pos hρ_pos, fun w hw ↦ ?_⟩
  rw [hseg_comp.cthickening_eq_biUnion_closedBall (half_pos hρ_pos).le] at hw
  obtain ⟨z, hz_seg, hzw⟩ := mem_iUnion₂.mp hw
  rw [Metric.mem_closedBall, dist_comm] at hzw
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := segment_eq_image_Icc ζ z₁ ▸ hz_seg
  set c : ℝ := (1 - s) * t₁ + s
  have hc_ge : t₁ ≤ c := by dsimp only [c]; nlinarith
  have hc_le : c ≤ 1 := by dsimp only [c]; nlinarith
  have hz_sub : ((1 - s) • ζ + s • z₁) - ζ₀ = c • (z₁ - ζ₀) := by
    rw [show ζ = ζ₀ + t₁ • (z₁ - ζ₀) by rw [← hζ_sub]; abel]
    simp only [c, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one]; ring
  have hz_norm : ‖((1 - s) • ζ + s • z₁) - ζ₀‖ = c * δ := by
    rw [hz_sub, norm_smul, Real.norm_of_nonneg (ht₁_pos.le.trans hc_ge), hz₁_norm]
  have hz_N : (1 - s) • ζ + s • z₁ ∈ normalLineAt γ t₀ := by
    have hN_conv : Convex ℝ (normalLineAt γ t₀) :=
      normalLineAt_def γ t₀ ▸ convex_lineThrough ζ₀ (Complex.I * u)
    have hζ₀_N : ζ₀ ∈ normalLineAt γ t₀ := normalLineAt_def γ t₀ ▸ self_mem_lineThrough _ _
    exact hN_conv (hN_conv.segment_subset hζ₀_N hz₁N
      (iocSegment_subset_segment _ _ hζ)) hz₁N (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  have hz_int : (1 - s) • ζ + s • z₁ ∈ interior (axisCone ζ₀ u θ) :=
    mem_interior_axisCone_of_mem_normal hu hθ (normalLineAt_def γ t₀ ▸ hz_N) fun heq ↦ by
      have : ‖((1 - s) • ζ + s • z₁) - ζ₀‖ = 0 := by rw [heq, sub_self, norm_zero]
      rw [hz_norm] at this; nlinarith
  have hle_car := (hcone _ hz_int (by rw [hz_norm]; nlinarith)).2
  rw [infDist_metricCompl_axisCone_of_mem_normal hu hθ (normalLineAt_def γ t₀ ▸ hz_N),
    hz_norm] at hle_car
  have htri := Metric.infDist_le_infDist_add_dist (x := (1 - s) • ζ + s • z₁) (y := w)
    (s := pathCarrier γ a b)
  dsimp only [ρ] at hzw; rw [hζ_norm] at hzw
  have hρ_le : t₁ * δ * Real.cos θ ≤ c * δ * Real.cos θ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_ge hδ.le) hcos.le
  have hρ_pos' : 0 < t₁ * δ * Real.cos θ := mul_pos (mul_pos ht₁_pos hδ) hcos
  exact (mem_metricCompl_iff_infDist_pos hcar_ne).mpr (by linarith)

/-- Existential form of Corollary `\label{feb11c1}`: at any smooth parameter `t₀` of a
parameterized Jordan curve `γ`, there exists `δ > 0` such that for every `z₁ ∈ normalLineAt γ t₀`
with `‖z₁ - γ t₀‖ = δ` and every `ζ ∈ iocSegment (γ t₀) z₁`, `segment ℝ ζ z₁` is well-contained in
`metricCompl (pathCarrier γ a b)`. -/
theorem IsParamJordanCurve.exists_normal_wellContained
    {γ : ℝ → ℂ} {a b t₀ : ℝ} (hγ : IsParamJordanCurve γ a b)
    (ht₀ : IsSmoothParamAt γ a b t₀) :
    ∃ δ > 0, ∀ z₁ ∈ normalLineAt γ t₀, ‖z₁ - γ t₀‖ = δ → ∀ ζ ∈ iocSegment (γ t₀) z₁,
      WellContained (segment ℝ ζ z₁) (metricCompl (pathCarrier γ a b)) := by
  have hθ : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  obtain ⟨_, _, δ, hδ, -, -, -, -, hcone, -⟩ := hγ.exists_cone_crossing ht₀ hθ
  exact ⟨δ, hδ, fun _ hz₁N hz₁_norm _ hζ ↦
    wellContained_segment_metricCompl_of_cone_bound ht₀ hθ hδ hcone hz₁N hz₁_norm hζ⟩

/-! ### 4. Open-chord index constancy (`\label{aug09c1}`) and multi-crossing parity
(`\label{aug08c1}`) -/

private lemma exists_ray_crossing {γ : ℝ → ℂ} {a b : ℝ} {ζ v : ℂ}
    (hγ : IsParamJordanCurve γ a b) (hζ : IsSmoothPointOf γ a b ζ) (hv : v ≠ 0)
    (hT : IntersectsUniquelyAt (lineThrough ζ v) (tangentLineAtPoint γ a b ζ) ζ) :
    ∃ ε : ℝ, 0 < ε ∧
      ((iocSegment ζ (ζ + ε • v) ⊆ curveIn γ a b ∧ iocSegment ζ (ζ - ε • v) ⊆ curveOut γ a b) ∨
      (iocSegment ζ (ζ + ε • v) ⊆ curveOut γ a b ∧ iocSegment ζ (ζ - ε • v) ⊆ curveIn γ a b)) := by
  obtain ⟨t₀, ht₀, rfl⟩ := isSmoothPointOf_iff.mp hζ
  rw [hγ.satisfiesJ1.tangentLineAtPoint_apply ht₀.mem_Ioo] at hT
  obtain ⟨_, _, δ, hδ, -, -, -, -, z₁, hz₁L, z₂, hz₂L, hopp, hz₁_norm, hz₂_norm, hregs⟩ :=
    hγ.exists_line_crossing ht₀ (isLine_lineThrough hv) hT
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set ε : ℝ := δ / ‖v‖
  obtain ⟨s₁, hs₁⟩ := mem_lineThrough_iff.mp hz₁L
  obtain ⟨s₂, hs₂⟩ := mem_lineThrough_iff.mp hz₂L
  have habs (z : ℂ) (s : ℝ) (hzs : z = γ t₀ + s • v) (hn : ‖z - γ t₀‖ = δ) : |s| = ε := by
    rw [hzs, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hn
    dsimp only [ε]; exact eq_div_of_mul_eq hv_pos.ne' hn
  have hs_ne : s₁ ≠ s₂ := fun h ↦ hopp.ne (hs₁.trans (h ▸ hs₂.symm))
  refine ⟨ε, div_pos hδ hv_pos, ?_⟩
  rcases eq_or_eq_neg_of_abs_eq (habs z₁ s₁ hs₁ hz₁_norm) with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq (habs z₂ s₂ hs₂ hz₂_norm) with rfl | rfl
  · exact absurd rfl hs_ne
  · rw [hs₁, hs₂, neg_smul, ← sub_eq_add_neg] at hregs; exact hregs
  · rw [hs₁, hs₂, neg_smul, ← sub_eq_add_neg] at hregs
    exact hregs.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)
  · exact absurd rfl hs_ne

private lemma index_eq_of_mem_iocSegment_ray {γ : ℝ → ℂ} {a b : ℝ} {ζ v : ℂ} {ε : ℝ}
    (hγ : IsParamJordanCurve γ a b) (hε : 0 < ε)
    (hreg : iocSegment ζ (ζ + ε • v) ⊆ curveIn γ a b ∨
      iocSegment ζ (ζ + ε • v) ⊆ curveOut γ a b)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioc 0 ε) (hs₂ : s₂ ∈ Ioc 0 ε) :
    jordanCurveIndex γ a b (ζ + s₁ • v) = jordanCurveIndex γ a b (ζ + s₂ • v) := by
  have hmem (s : ℝ) (hs : s ∈ Ioc 0 ε) : ζ + s • v ∈ iocSegment ζ (ζ + ε • v) := by
    rw [mem_iocSegment_iff]
    refine ⟨s / ε, ⟨div_pos hs.1 hε, (div_le_one hε).mpr hs.2⟩, ?_⟩
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      div_mul_cancel₀ _ hε.ne']
  have hsub : iocSegment ζ (ζ + ε • v) ⊆ metricCompl (pathCarrier γ a b) :=
    hreg.elim (fun h _ hw ↦ (curveIn_def γ a b ▸ h hw).1)
      (fun h _ hw ↦ (curveOut_def γ a b ▸ h hw).1)
  exact index_eq_of_convex_subset_metricCompl hγ (convex_iocSegment _ _) hsub
    (hmem s₁ hs₁) (hmem s₂ hs₂)

/-- **Corollary `\label{aug09c1}`**: if `ζ₁ ≠ ζ₂` are smooth points of a parameterized Jordan curve
`γ` whose tangents each intersect `lineThrough ζ₁ (ζ₂ - ζ₁)` uniquely, and
`openSegment ℝ ζ₁ ζ₂ ⊆ metricCompl (pathCarrier γ a b)`, then all points of `openSegment ℝ ζ₁ ζ₂`
have the same Jordan curve index. -/
theorem IsParamJordanCurve.jordanCurveIndex_eq_on_openSegment
    {γ : ℝ → ℂ} {a b : ℝ} {ζ₁ ζ₂ : ℂ} (hγ : IsParamJordanCurve γ a b)
    (hζ₁ : IsSmoothPointOf γ a b ζ₁) (hζ₂ : IsSmoothPointOf γ a b ζ₂) (hne : ζ₁ ≠ ζ₂)
    (hT₁ : IntersectsUniquelyAt (tangentLineAtPoint γ a b ζ₁) (lineThrough ζ₁ (ζ₂ - ζ₁)) ζ₁)
    (hT₂ : IntersectsUniquelyAt (tangentLineAtPoint γ a b ζ₂) (lineThrough ζ₁ (ζ₂ - ζ₁)) ζ₂)
    (hseg : openSegment ℝ ζ₁ ζ₂ ⊆ metricCompl (pathCarrier γ a b))
    {z z' : ℂ} (hz : z ∈ openSegment ℝ ζ₁ ζ₂) (hz' : z' ∈ openSegment ℝ ζ₁ ζ₂) :
    jordanCurveIndex γ a b z = jordanCurveIndex γ a b z' := by
  have hv₁ : ζ₂ - ζ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hv₂ : ζ₁ - ζ₂ ≠ 0 := sub_ne_zero.mpr hne
  have hL₁ : IsLine (lineThrough ζ₁ (ζ₂ - ζ₁)) := isLine_lineThrough hv₁
  have hL_eq : lineThrough ζ₁ (ζ₂ - ζ₁) = lineThrough ζ₂ (ζ₁ - ζ₂) := by
    have hmem : ζ₂ ∈ lineThrough ζ₁ (ζ₂ - ζ₁) := mem_lineThrough_iff.mpr ⟨1, by simp⟩
    rw [← lineThrough_eq_of_mem hmem, show ζ₁ - ζ₂ = -(ζ₂ - ζ₁) by abel, lineThrough_neg]
  obtain ⟨ε₁, hε₁, hreg₁⟩ := exists_ray_crossing hγ hζ₁ hv₁
    (hT₁.symm (hζ₁.isLine_tangentLineAtPoint hγ.satisfiesJ1) hL₁)
  obtain ⟨ε₂, hε₂, hreg₂⟩ := exists_ray_crossing hγ hζ₂ hv₂
    (by rw [← hL_eq]; exact hT₂.symm (hζ₂.isLine_tangentLineAtPoint hγ.satisfiesJ1) hL₁)
  set lam₁ : ℝ := min (1 / 3) ε₁
  set lam₂ : ℝ := max (2 / 3) (1 - ε₂)
  have hlam₁ : lam₁ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) hε₁, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hlam₂ : lam₂ ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  set α : ℝ := min (lam₁ / 2) ((1 - lam₂) / 2)
  have hα_pos : 0 < α := lt_min (half_pos hlam₁.1) (half_pos (sub_pos.mpr hlam₂.2))
  have hα_lt₁ : α < lam₁ := (min_le_left _ _).trans_lt (half_lt_self hlam₁.1)
  have hα_lt₂ : lam₂ < 1 - α := by linarith [min_le_right (lam₁ / 2) ((1 - lam₂) / 2)]
  let zp : ℝ → ℂ := fun t ↦ (1 - t) • ζ₁ + t • ζ₂
  have hzp_left (t : ℝ) : zp t = ζ₁ + t • (ζ₂ - ζ₁) := by
    dsimp only [zp]; rw [sub_smul, one_smul, smul_sub]; abel
  have hzp_right (t : ℝ) : zp t = ζ₂ + (1 - t) • (ζ₁ - ζ₂) := by
    simp only [zp, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hmid_sub : segment ℝ (zp α) (zp (1 - α)) ⊆ metricCompl (pathCarrier γ a b) := fun w hw ↦
    hseg ((convex_openSegment ζ₁ ζ₂).segment_subset
      (openSegment_eq_image_Ioo ζ₁ ζ₂ ▸ ⟨α, ⟨hα_pos, by linarith [hlam₁.2]⟩, rfl⟩)
      (openSegment_eq_image_Ioo ζ₁ ζ₂ ▸ ⟨1 - α, ⟨by linarith [hlam₂.1], by linarith⟩, rfl⟩) hw)
  have hmid_eq (t : ℝ) (ht : t ∈ Icc α (1 - α)) :
      jordanCurveIndex γ a b (zp t) = jordanCurveIndex γ a b (zp α) := by
    have ht_seg : zp t ∈ segment ℝ (zp α) (zp (1 - α)) := by
      rw [hzp_left, hzp_left, hzp_left]; exact mem_segment_line ht.1 ht.2
    exact index_eq_of_convex_subset_metricCompl hγ (convex_segment _ _) hmid_sub ht_seg
      (left_mem_segment ℝ _ _)
  have hconst : ∀ w ∈ openSegment ℝ ζ₁ ζ₂,
      jordanCurveIndex γ a b w = jordanCurveIndex γ a b (zp α) := by
    intro w hw
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := openSegment_eq_image_Ioo ζ₁ ζ₂ ▸ hw
    change jordanCurveIndex γ a b (zp t) = jordanCurveIndex γ a b (zp α)
    by_cases h1 : t ≤ lam₁
    · rw [hzp_left, hzp_left]
      exact index_eq_of_mem_iocSegment_ray hγ hε₁ (hreg₁.imp And.left And.left)
        ⟨ht0, h1.trans (min_le_right _ _)⟩ ⟨hα_pos, hα_lt₁.le.trans (min_le_right _ _)⟩
    · by_cases h2 : lam₂ ≤ t
      · have hr : jordanCurveIndex γ a b (zp t) = jordanCurveIndex γ a b (zp (1 - α)) := by
          rw [hzp_right, hzp_right]
          exact index_eq_of_mem_iocSegment_ray hγ hε₂ (hreg₂.imp And.left And.left)
            ⟨sub_pos.mpr ht1, by linarith [le_max_right (2 / 3 : ℝ) (1 - ε₂)]⟩
            ⟨by linarith [hlam₁.2], by linarith [le_max_right (2 / 3 : ℝ) (1 - ε₂)]⟩
        exact hr.trans (hmid_eq (1 - α) ⟨by linarith [hlam₁.2, hlam₂.1], le_rfl⟩)
      · exact hmid_eq t ⟨by linarith, by linarith⟩
  exact (hconst z hz).trans (hconst z' hz').symm

/-- **Corollary `\label{aug08c1}` (repaired parity)**: if a line `lineThrough ζ₀ v` (`‖v‖ = 1`)
meets a parameterized Jordan curve `γ` transversely at `N - 1` smooth points
`ζ₀ + lam k • v` (`1 ≤ k ≤ N - 1`, `N ≥ 2`, `0 = lam 0 < lam 1 < ⋯ < lam N`) and all intervening
segments lie in `metricCompl (pathCarrier γ a b)`, then `ζ₀ + lam (Fin.last N) • v` has the same
index as `ζ₀` when `N` is odd (`N - 1` crossings is even) and the complementary index when `N` is
even (`N - 1` crossings is odd). -/
theorem IsParamJordanCurve.jordanCurveIndex_line_crossings
    {γ : ℝ → ℂ} {a b : ℝ} {v ζ₀ : ℂ} {N : ℕ} {lam : Fin (N + 1) → ℝ}
    (hγ : IsParamJordanCurve γ a b) (hv : ‖v‖ = 1) (hN : 2 ≤ N)
    (hlam0 : lam 0 = 0) (hlam : StrictMono lam)
    (hinit : icoSegment (ζ₀ + lam 0 • v) (ζ₀ + lam ⟨1, by omega⟩ • v) ⊆
      metricCompl (pathCarrier γ a b))
    (hfinal : iocSegment (ζ₀ + lam ⟨N - 1, by omega⟩ • v) (ζ₀ + lam (Fin.last N) • v) ⊆
      metricCompl (pathCarrier γ a b))
    (hsmooth : ∀ k : Fin (N + 1), 1 ≤ k.val → k.val ≤ N - 1 →
      IsSmoothPointOf γ a b (ζ₀ + lam k • v))
    (hopen : ∀ k : Fin (N + 1), (hk1 : 1 ≤ k.val) → (hk2 : k.val ≤ N - 1) →
      openSegment ℝ (ζ₀ + lam k • v) (ζ₀ + lam ⟨k.val + 1, by omega⟩ • v) ⊆
        metricCompl (pathCarrier γ a b))
    (htrans : ∀ k : Fin (N + 1), 1 ≤ k.val → k.val ≤ N - 1 →
      IntersectsUniquelyAt (lineThrough ζ₀ v)
        (tangentLineAtPoint γ a b (ζ₀ + lam k • v)) (ζ₀ + lam k • v)) :
    (Odd N → jordanCurveIndex γ a b (ζ₀ + lam (Fin.last N) • v) =
      jordanCurveIndex γ a b ζ₀) ∧
    (Even N → jordanCurveIndex γ a b (ζ₀ + lam (Fin.last N) • v) =
      1 - jordanCurveIndex γ a b ζ₀) := by
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  let pt : (j : ℕ) → j ≤ N → ℂ := fun j hj ↦ ζ₀ + lam ⟨j, by omega⟩ • v
  let mid : (j : ℕ) → j < N → ℂ :=
    fun j hj ↦ ζ₀ + ((lam ⟨j, by omega⟩ + lam ⟨j + 1, by omega⟩) / 2) • v
  have hmid_open (j : ℕ) (hj : j < N) :
      mid j hj ∈ openSegment ℝ (pt j (by omega)) (pt (j + 1) (by omega)) := by
    have hlt : lam ⟨j, by omega⟩ < lam ⟨j + 1, by omega⟩ :=
      hlam (show (⟨j, by omega⟩ : Fin (N + 1)) < ⟨j + 1, by omega⟩ by simp [Fin.lt_def])
    exact mem_openSegment_line (by linarith) (by linarith)
  have hopen_eq (j : ℕ) (hj : j < N) {w₁ w₂ : ℂ}
      (hw₁ : w₁ ∈ openSegment ℝ (pt j (by omega)) (pt (j + 1) (by omega)))
      (hw₂ : w₂ ∈ openSegment ℝ (pt j (by omega)) (pt (j + 1) (by omega))) :
      jordanCurveIndex γ a b w₁ = jordanCurveIndex γ a b w₂ := by
    have hsub : openSegment ℝ (pt j (by omega)) (pt (j + 1) (by omega)) ⊆
        metricCompl (pathCarrier γ a b) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · exact (openSegment_subset_icoSegment _ _).trans hinit
      · exact hopen ⟨j, by omega⟩ hj_pos (by dsimp only; omega)
    exact index_eq_of_convex_subset_metricCompl hγ (convex_openSegment _ _) hsub hw₁ hw₂
  have hstep : ∀ (j : ℕ) (hj : j + 1 < N),
      jordanCurveIndex γ a b (mid (j + 1) hj) = 1 - jordanCurveIndex γ a b (mid j (by omega)) := by
    intro j hj
    let k : Fin (N + 1) := ⟨j + 1, by omega⟩
    have hk1 : 1 ≤ k.val := by simp [k]
    have hk2 : k.val ≤ N - 1 := by simp [k]; omega
    have hline_k : lineThrough ζ₀ v = lineThrough (ζ₀ + lam k • v) v :=
      (lineThrough_eq_of_mem (add_smul_mem_lineThrough ζ₀ v (lam k))).symm
    obtain ⟨ε, hε, hreg⟩ :=
      exists_ray_crossing hγ (hsmooth k hk1 hk2) hv0 (hline_k ▸ htrans k hk1 hk2)
    have hlt_prev : lam ⟨j, by omega⟩ < lam k :=
      hlam (show (⟨j, by omega⟩ : Fin (N + 1)) < k by simp [k, Fin.lt_def])
    have hlt_next : lam k < lam ⟨j + 2, by omega⟩ :=
      hlam (show k < (⟨j + 2, by omega⟩ : Fin (N + 1)) by simp [k, Fin.lt_def])
    set s₁ : ℝ := min (ε / 2) ((lam k - lam ⟨j, by omega⟩) / 2)
    set s₂ : ℝ := min (ε / 2) ((lam ⟨j + 2, by omega⟩ - lam k) / 2)
    have hs₁ : 0 < s₁ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hlt_prev))
    have hs₂ : 0 < s₂ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hlt_next))
    have hs₁_le : s₁ ≤ ε / 2 := min_le_left _ _
    have hs₂_le : s₂ ≤ ε / 2 := min_le_left _ _
    let p₁ : ℂ := ζ₀ + (lam k - s₁) • v
    let p₂ : ℂ := ζ₀ + (lam k + s₂) • v
    have hp₁_open : p₁ ∈ openSegment ℝ (pt j (by omega)) (pt (j + 1) (by omega)) :=
      mem_openSegment_line (by linarith [min_le_right (ε / 2) ((lam k - lam ⟨j, by omega⟩) / 2)])
        (by linarith)
    have hp₂_open : p₂ ∈ openSegment ℝ (pt (j + 1) (by omega)) (pt (j + 2) (by omega)) :=
      mem_openSegment_line (by linarith)
        (by linarith [min_le_right (ε / 2) ((lam ⟨j + 2, by omega⟩ - lam k) / 2)])
    have hp₁_ioc : p₁ ∈ iocSegment (ζ₀ + lam k • v) ((ζ₀ + lam k • v) - ε • v) := by
      rw [mem_iocSegment_iff]
      refine ⟨s₁ / ε, ⟨div_pos hs₁ hε, (div_le_one hε).mpr (by linarith)⟩, ?_⟩
      dsimp only [p₁]
      rw [smul_sub, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hε.ne', sub_smul]; abel
    have hp₂_ioc : p₂ ∈ iocSegment (ζ₀ + lam k • v) ((ζ₀ + lam k • v) + ε • v) := by
      rw [mem_iocSegment_iff]
      refine ⟨s₂ / ε, ⟨div_pos hs₂ hε, (div_le_one hε).mpr (by linarith)⟩, ?_⟩
      dsimp only [p₂]
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div,
        Complex.ofReal_one]
      have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      field_simp [hεc]; ring
    have hp_flip : jordanCurveIndex γ a b p₂ = 1 - jordanCurveIndex γ a b p₁ := by
      rcases hreg with ⟨hplus, hminus⟩ | ⟨hplus, hminus⟩
      · have h1 := hplus hp₂_ioc; have h2 := hminus hp₁_ioc
        rw [curveIn_def] at h1; rw [curveOut_def] at h2; rw [h1.2, h2.2]
      · have h1 := hplus hp₂_ioc; have h2 := hminus hp₁_ioc
        rw [curveOut_def] at h1; rw [curveIn_def] at h2; rw [h1.2, h2.2]
    rw [hopen_eq (j + 1) hj (hmid_open (j + 1) hj) hp₂_open, hp_flip,
      hopen_eq j (by omega) hp₁_open (hmid_open j (by omega))]
  have hmid0 : jordanCurveIndex γ a b (mid 0 (by omega)) = jordanCurveIndex γ a b ζ₀ := by
    have hleft_ico : ζ₀ ∈ icoSegment (ζ₀ + lam 0 • v) (ζ₀ + lam ⟨1, by omega⟩ • v) := by
      simpa only [hlam0, zero_smul, add_zero] using left_mem_icoSegment _ _
    exact index_eq_of_convex_subset_metricCompl hγ (convex_icoSegment _ _) hinit
      (openSegment_subset_icoSegment _ _ (hmid_open 0 (by omega))) hleft_ico
  have hmid_parity : ∀ (j : ℕ) (hj : j < N),
      (Even j → jordanCurveIndex γ a b (mid j hj) = jordanCurveIndex γ a b ζ₀) ∧
      (Odd j → jordanCurveIndex γ a b (mid j hj) = 1 - jordanCurveIndex γ a b ζ₀) := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨fun _ ↦ hmid0, fun hodd ↦ absurd hodd (by decide)⟩
    | succ j ih =>
      intro hj
      obtain ⟨ihe, iho⟩ := ih (by omega)
      have h01 := jordanCurveIndex_eq_zero_or_one γ a b ζ₀
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · rw [hstep j hj, iho (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev))]; omega
      · rw [hstep j hj, ihe (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd))]
  have hmid_last : jordanCurveIndex γ a b (ζ₀ + lam (Fin.last N) • v) =
      jordanCurveIndex γ a b (mid (N - 1) (by omega)) := by
    have hfin_eq : (⟨N - 1 + 1, by omega⟩ : Fin (N + 1)) = Fin.last N := by
      ext; simp [Fin.val_last]; omega
    have hmid_ioc : mid (N - 1) (by omega) ∈
        iocSegment (ζ₀ + lam ⟨N - 1, by omega⟩ • v) (ζ₀ + lam (Fin.last N) • v) := by
      simpa only [pt, hfin_eq] using
        openSegment_subset_iocSegment _ _ (hmid_open (N - 1) (by omega))
    exact index_eq_of_convex_subset_metricCompl hγ (convex_iocSegment _ _) hfinal
      (right_mem_iocSegment _ _) hmid_ioc
  obtain ⟨hlast_e, hlast_o⟩ := hmid_parity (N - 1) (by omega)
  have hN_eq : (N - 1) + 1 = N := by omega
  exact ⟨fun hodd ↦ hmid_last.trans
      (hlast_e (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (hN_eq.symm ▸ hodd)))),
    fun hev ↦ hmid_last.trans
      (hlast_o (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp (hN_eq.symm ▸ hev))))⟩

end Papers.arxiv_2502_09784

end

end
