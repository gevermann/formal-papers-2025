module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Papers.arxiv_2505_09645.SpectralBounds
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import TauCeti.Geometry.Polygon.Simple

import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Contour.Argument.Cycle
import TauCeti.Analysis.Contour.Cycle.Polygon
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.LocallyConstant
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Winding.StarConvex

/-!
# Polygonal Logarithmic-Derivative Integrals and Pentagon Argument Principle for `g^*(z)`

This module develops the complex-analytic contour infrastructure for Sections 3.5--3.7 of Benoit
Cloitre's *On the Orthorecursive Expansion of Unity* (`arXiv:2505.09645`), entirely within
`namespace Papers.arxiv_2505_09645` under standard Lean axioms:
1. Local simple-pole factorization `g^*(z) = (-2 / (z - 1)) u(z)` around `z = 1` with `u(1) = 1`,
   removable extension `(z - 1) g^*(z)` on `{Re(z) < 2}`, and vertical ceiling bound
   `‖g^*(z) - 1‖ < 1 / 2` on `0 ≤ Re(z) ≤ 5 / 2` for large `|Im(z)|`.
2. Principal-branch complex logarithm addition and quadrant imaginary-part bounds.
3. Affine segment path `orthorecursiveSegPath` and fundamental-theorem evaluation of segment and
   polygonal `logDeriv` contour integrals across slit-plane and punctured-pole arcs.
4. Winding-number formulas and the star-convex box argument principle for indented pentagons
   avoiding the simple pole at `z = 1`.

## Main declarations

- `Papers.arxiv_2505_09645.two_pi_I_ne_zero`,
  `Papers.arxiv_2505_09645.not_mem_natCast_of_im_ne_zero`,
  `Papers.arxiv_2505_09645.not_mem_natCast_of_re_Ioo`,
  `Papers.arxiv_2505_09645.isOpen_box_Ioo`,
  `Papers.arxiv_2505_09645.convex_box_Ioo`,
  `Papers.arxiv_2505_09645.mem_rect_iff_re_im`,
  `Papers.arxiv_2505_09645.convex_corner_right`,
  `Papers.arxiv_2505_09645.convex_corner_left`: rectangular and corner-wedge domain helpers.
- `Papers.arxiv_2505_09645.analyticAt_orthorecursiveMellin_of_re_lt_two`,
  `Papers.arxiv_2505_09645.exists_pole_one_factor`,
  `Papers.arxiv_2505_09645.pole_one_removable_extension`,
- `Papers.arxiv_2505_09645.exists_ceiling_bound`: local pole factorization at `z = 1`,
  analytic removable multiplier on `Re(z) < 2`, and high-ordinate slit-plane bound.
- `Papers.arxiv_2505_09645.log_add_log_eq_log_mul`,
  `Papers.arxiv_2505_09645.log_im_abs_lt_pi_div_two_of_re_pos`,
  `Papers.arxiv_2505_09645.log_im_mem_Ioo_of_re_pos_im_pos`,
  `Papers.arxiv_2505_09645.log_im_mem_Ioo_of_im_neg`,
  `Papers.arxiv_2505_09645.log_im_mem_Ioo_of_im_pos`,
  `Papers.arxiv_2505_09645.log_ofReal_mul_eq_add_of_pos`,
  `Papers.arxiv_2505_09645.log_I_mul_eq_of_re_pos`,
  `Papers.arxiv_2505_09645.log_neg_of_im_neg`: principal-branch logarithm identities and bounds.
- `Papers.arxiv_2505_09645.orthorecursiveSegPath`,
  `Papers.arxiv_2505_09645.integral_segPath_logDeriv_of_mem_slitPlane`,
  `Papers.arxiv_2505_09645.integral_segPath_logDeriv_of_neg_mem_slitPlane`,
  `Papers.arxiv_2505_09645.integral_segPath_logDeriv_mul`,
  `Papers.arxiv_2505_09645.integral_segPath_logDeriv_pole_one`,
  `Papers.arxiv_2505_09645.integral_segPath_logDeriv_pole_one_neg`,
  `Papers.arxiv_2505_09645.integral_polygon_logDeriv`: segment and polygonal logarithmic
  derivative integrals.
- `Papers.arxiv_2505_09645.mem_polygon_boundary_iff`,
  `Papers.arxiv_2505_09645.polygon_boundary_subset_box`,
  `Papers.arxiv_2505_09645.segPath_mem_boundary_of_eq`,
  `Papers.arxiv_2505_09645.meromorphicOrderAt_pos_of_removable_mul`,
  `Papers.arxiv_2505_09645.windingNumber_pentagon_eq_one_of_slit`,
  `Papers.arxiv_2505_09645.pentagon_windingNumber_one_eq_zero`,
  `Papers.arxiv_2505_09645.argumentPrinciple_pentagon_boxes`: pentagon winding numbers and
  zero-counting argument principle.

## Source correspondence

- Sections 3.5--3.7:
  `exists_pole_one_factor`, `pole_one_removable_extension`, `exists_ceiling_bound`,
  `integral_polygon_logDeriv`, `windingNumber_pentagon_eq_one_of_slit`,
  `argumentPrinciple_pentagon_boxes`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Real Set Topology intervalIntegral
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2505_09645

/-! ### 1. Simple-pole factorization at `z = 1`, removable extension, and ceiling bound -/

/-- The Cauchy period factor `2πi` is nonzero in `ℂ`. -/
theorem two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Any complex number with nonzero imaginary part avoids all natural-number casts `(n : ℂ)`. -/
theorem not_mem_natCast_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) (n : ℕ) : w ≠ (n : ℂ) :=
  fun h ↦ hw (by simpa using congrArg Complex.im h)

/-- Any complex number whose real part lies strictly between `k` and `k + 1` avoids all
`(n : ℂ)`. -/
theorem not_mem_natCast_of_re_Ioo {w : ℂ} {k : ℕ} (hlo : (k : ℝ) < w.re)
    (hhi : w.re < (k : ℝ) + 1) (n : ℕ) : w ≠ (n : ℂ) := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [natCast_re] at hre
  rcases le_or_gt n k with h1 | h2
  · have hn : (n : ℝ) ≤ k := by exact_mod_cast h1
    linarith
  · have hn : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
    linarith

private lemma strict_convex_lt {a x y α β : ℝ} (hx : a < x) (hy : a < y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) : a < α * x + β * y := by
  have hlt : 0 < α * (x - a) + β * (y - a) := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hα_pos (sub_pos.mpr hx))
        (mul_nonneg hβ (sub_pos.mpr hy).le)
  have hid : α * x + β * y - a = α * (x - a) + β * (y - a) := by
    calc α * x + β * y - a = α * x + β * y - (α + β) * a := by rw [hαβ, one_mul]
      _ = α * (x - a) + β * (y - a) := by ring
  linarith

private lemma strict_convex_gt {b x y α β : ℝ} (hx : x < b) (hy : y < b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) : α * x + β * y < b := by
  linarith [strict_convex_lt (a := -b) (x := -x) (y := -y) (by linarith) (by linarith) hα hβ hαβ]

/-- An open axis-aligned rectangle `{w : ℂ | a < Re(w) < b, c < Im(w) < d}` is open in `ℂ`. -/
theorem isOpen_box_Ioo (a b c d : ℝ) :
    IsOpen {w : ℂ | a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

/-- An open axis-aligned rectangle `{w : ℂ | a < Re(w) < b, c < Im(w) < d}` is convex over `ℝ`. -/
theorem convex_box_Ioo (a b c d : ℝ) :
    Convex ℝ {w : ℂ | a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d} := by
  rintro u ⟨hu1, hu2, hu3, hu4⟩ v ⟨hv1, hv2, hv3, hv4⟩ α β hα hβ hαβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [add_re, Complex.smul_re, smul_eq_mul]
    exact strict_convex_lt hu1 hv1 hα hβ hαβ
  · simp only [add_re, Complex.smul_re, smul_eq_mul]
    exact strict_convex_gt hu2 hv2 hα hβ hαβ
  · simp only [add_im, Complex.smul_im, smul_eq_mul]
    exact strict_convex_lt hu3 hv3 hα hβ hαβ
  · simp only [add_im, Complex.smul_im, smul_eq_mul]
    exact strict_convex_gt hu4 hv4 hα hβ hαβ

/-- Membership in `Complex.Rectangle z w` when `Re(z) ≤ Re(w)` and `Im(z) ≤ Im(w)` reduces to the
four coordinate inequalities. -/
theorem mem_rect_iff_re_im {z w p : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im) :
    p ∈ Complex.Rectangle z w ↔ z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le hre, uIcc_of_le him]
  simp only [Set.mem_Icc, and_assoc]

/-- `orthorecursiveMellin` (`g^*`) is complex analytic at every point `w ≠ 1` with `Re(w) < 2`. -/
theorem analyticAt_orthorecursiveMellin_of_re_lt_two {w : ℂ} (hw : w.re < 2) (hw1 : w ≠ 1) :
    AnalyticAt ℂ orthorecursiveMellin w := by
  refine analyticAt_orthorecursiveMellin fun n hwn ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · exact hw1 (by simpa using hwn)
  · have hre := congrArg Complex.re hwn
    simp only [add_re, natCast_re, one_re] at hre
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    linarith

/-- Local simple-pole factorization of `g^*(z)` around `z = 1`: there exist `ε₀ ∈ (0, 1 / 4]` and a
holomorphic unit `u` on `ball(1, 2ε₀)` with `u(1) = 1`, `‖u(z) - 1‖ < 1 / 2`,
`u(z) ∈ Complex.slitPlane`, and `g^*(z) = (-2 / (z - 1)) * u(z)` for `z ≠ 1`. -/
theorem exists_pole_one_factor :
    ∃ (u : ℂ → ℂ) (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ u 1 = 1 ∧
      (∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀),
        AnalyticAt ℂ u z ∧ ‖u z - 1‖ < 1 / 2 ∧ u z ∈ Complex.slitPlane) ∧
      (∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀), z ≠ 1 →
        orthorecursiveMellin z = (-2 / (z - 1)) * u z) := by
  have hnf := meromorphicNFOn_orthorecursiveMellin (Set.mem_univ (1 : ℂ))
  have hord := meromorphicOrderAt_orthorecursiveMellin_nat_add_one 0
  simp only [Nat.cast_zero, zero_add] at hord
  rcases hnf with han | ⟨n, g, hg_an, hg1_ne, hev⟩
  · have htop : meromorphicOrderAt orthorecursiveMellin (1 : ℂ) = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (nhdsWithin_le_nhds han)
    rw [hord] at htop; exact absurd htop (by decide)
  · have hn_eq : n = -1 := by
      have hnf' : MeromorphicNFAt orthorecursiveMellin (1 : ℂ) :=
        Or.inr ⟨n, g, hg_an, hg1_ne, hev⟩
      have hord' := (meromorphicOrderAt_eq_int_iff hnf'.meromorphicAt).mpr
        ⟨g, hg_an, hg1_ne, hev.filter_mono nhdsWithin_le_nhds⟩
      rw [hord] at hord'; exact WithTop.coe_inj.mp hord'.symm
    subst hn_eq
    have hg1 : g 1 = -2 := by
      let rhs : ℂ → ℂ := fun z ↦
        2 * (z - 1) - 2 * z + 2 * z * (z - 1) * altDigammaSeries (z - 2)
      have had : AnalyticAt ℂ (fun z : ℂ ↦ altDigammaSeries (z - 2)) 1 := by
        refine (analyticAt_altDigammaSeries fun k hk ↦ ?_).comp (by fun_prop)
        have hre := congrArg Complex.re hk
        simp only [sub_re, one_re, re_ofNat, natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrhs_cont : ContinuousAt rhs 1 :=
        (((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).sub
          (analyticAt_const.mul analyticAt_id)).add
          (((analyticAt_const.mul analyticAt_id).mul (analyticAt_id.sub analyticAt_const)).mul
            had)).continuousAt
      have heq_punc : g =ᶠ[𝓝[≠] (1 : ℂ)] rhs := by
        filter_upwards [nhdsWithin_le_nhds hev,
          nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
            (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))),
          self_mem_nhdsWithin] with z hzg hzball hz1
        rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hz1
        rw [Metric.mem_ball, dist_eq_norm] at hzball
        have hnat : ∀ k : ℕ, z ≠ (k : ℂ) := fun k hzk ↦ by
          have hre := (Complex.abs_re_le_norm (z - 1)).trans_lt hzball
          rw [hzk] at hre; simp only [sub_re, natCast_re, one_re, abs_lt] at hre
          have hk1 : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
          have hk2 : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
          exact hz1 (by rw [hzk, show k = 1 by omega, Nat.cast_one])
        have hsub1 := altDigammaSeries_sub_one hnat
        have hsub2 := altDigammaSeries_sub_one (z := z - 1) fun k hk ↦
          hnat (k + 1) (by push_cast; linear_combination hk)
        rw [show z - 1 - 1 = z - 2 by ring] at hsub2
        have hzg' : orthorecursiveMellin z = (z - 1)⁻¹ * g z := by
          simpa [zpow_neg_one, smul_eq_mul] using hzg
        rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat] at hzg'
        have hd_eq : altDigammaSeries z = 1 / z - 1 / (z - 1) + altDigammaSeries (z - 2) := by
          linear_combination hsub1 - hsub2
        have hz0 : z ≠ 0 := by simpa using hnat 0
        have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        have hg_eq : g z = (z - 1) * (2 * z * altDigammaSeries z) := by
          rw [hzg']; field_simp [hz1']
        rw [hg_eq, hd_eq]; dsimp only [rhs]; field_simp [hz0, hz1']
      have heq_val : g 1 = rhs 1 :=
        tendsto_nhds_unique (hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          ((hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_punc.symm)
      dsimp only [rhs] at heq_val; simpa using heq_val
    let u : ℂ → ℂ := fun z ↦ (-1 / 2 : ℂ) * g z
    have hu_an : AnalyticAt ℂ u 1 := analyticAt_const.mul hg_an
    have hu1 : u 1 = 1 := by dsimp [u]; rw [hg1]; norm_num
    have hnhds : ∀ᶠ z in 𝓝 (1 : ℂ),
        AnalyticAt ℂ u z ∧ ‖u z - 1‖ < 1 / 2 ∧
          (z ≠ 1 → orthorecursiveMellin z = (-2 / (z - 1)) * u z) := by
      have han_ev : ∀ᶠ z in 𝓝 (1 : ℂ), AnalyticAt ℂ u z :=
        (isOpen_analyticAt ℂ u).mem_nhds hu_an
      have hnorm_ev : ∀ᶠ z in 𝓝 (1 : ℂ), ‖u z - 1‖ < 1 / 2 :=
        (hu_an.continuousAt.sub continuousAt_const).norm.eventually
          (gt_mem_nhds (by dsimp; rw [hu1, sub_self, norm_zero]; norm_num))
      filter_upwards [han_ev, hnorm_ev, hev] with z hz_an hz_norm hzg
      refine ⟨hz_an, hz_norm, fun hz1 ↦ ?_⟩
      have hzg' : orthorecursiveMellin z = (z - 1)⁻¹ * g z := by
        simpa [zpow_neg_one, smul_eq_mul] using hzg
      rw [hzg']; dsimp only [u]; field_simp [sub_ne_zero.mpr hz1]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
    let ε₀ : ℝ := min (1 / 4) (δ / 4)
    refine ⟨u, ε₀, lt_min (by norm_num) (by linarith), min_le_left _ _, hu1, fun z hz ↦ ?_,
      fun z hz hz1 ↦ ?_⟩
    · rw [Metric.mem_ball] at hz
      have h2 : 2 * ε₀ ≤ δ / 2 := by dsimp [ε₀]; linarith [min_le_right (1 / 4 : ℝ) (δ / 4)]
      obtain ⟨han, hnorm, _⟩ := hδ (by linarith : dist z 1 < δ)
      have habs := (Complex.abs_re_le_norm (u z - 1)).trans_lt hnorm
      simp only [sub_re, one_re, abs_lt] at habs
      exact ⟨han, hnorm, Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))⟩
    · rw [Metric.mem_ball] at hz
      have h2 : 2 * ε₀ ≤ δ / 2 := by dsimp [ε₀]; linarith [min_le_right (1 / 4 : ℝ) (δ / 4)]
      exact (hδ (by linarith : dist z 1 < δ)).2.2 hz1

/-- Removable-singularity extension across `z = 1`: `(z - 1) * g^*(z)` extends to an analytic
function `g` on every subset of `{Re(z) < 2}` with `g(1) ≠ 0`. -/
theorem pole_one_removable_extension {u : ℂ → ℂ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hu1 : u 1 = 1)
    (hu : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀),
      AnalyticAt ℂ u z ∧ ‖u z - 1‖ < 1 / 2 ∧ u z ∈ Complex.slitPlane)
    (hfac : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀), z ≠ 1 →
      orthorecursiveMellin z = (-2 / (z - 1)) * u z) :
    ∃ g : ℂ → ℂ,
      (∀ Ω : Set ℂ, (∀ z ∈ Ω, z.re < 2) → AnalyticOnNhd ℂ g Ω) ∧
      (∀ z, z ≠ 1 → g z = (z - 1) * orthorecursiveMellin z) ∧ g 1 ≠ 0 := by
  let g : ℂ → ℂ := Function.update (fun z ↦ (z - 1) * orthorecursiveMellin z) 1 (-2)
  refine ⟨g, fun Ω hΩ z hzΩ ↦ ?_, fun z hz1 ↦ Function.update_of_ne hz1 _ _, by simp [g]⟩
  have h1mem : (1 : ℂ) ∈ Metric.ball (1 : ℂ) (2 * ε₀) := Metric.mem_ball_self (by linarith)
  rcases eq_or_ne z 1 with rfl | hz1
  · have hev : g =ᶠ[𝓝 (1 : ℂ)] fun w ↦ -2 * u w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h1mem] with w hw
      rcases eq_or_ne w 1 with rfl | hw1
      · simp [g, hu1]
      · dsimp [g]; rw [Function.update_of_ne hw1, hfac w hw hw1]; field_simp [sub_ne_zero.mpr hw1]
    exact (analyticAt_const.mul (hu 1 h1mem).1).congr hev.symm
  · have hev : g =ᶠ[𝓝 z] fun w ↦ (w - 1) * orthorecursiveMellin w := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw1; exact Function.update_of_ne hw1 _ _
    exact ((analyticAt_id.sub analyticAt_const).mul
      (analyticAt_orthorecursiveMellin_of_re_lt_two (hΩ z hzΩ) hz1)).congr hev.symm

/-- High-ordinate ceiling estimate on the strip `0 ≤ Re(z) ≤ 5 / 2`: there exists `T₀ ≥ 4` such
that `‖g^*(z) - 1‖ < 1 / 2` and `g^*(z) ∈ Complex.slitPlane` whenever `|Im(z)| ≥ T₀`. -/
theorem exists_ceiling_bound :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 5 / 2 → T₀ ≤ |z.im| →
      ‖orthorecursiveMellin z - 1‖ < 1 / 2 ∧ orthorecursiveMellin z ∈ Complex.slitPlane := by
  obtain ⟨C, hC⟩ := (altDigammaSeries_asymp_isBigO 0 (5 / 2)).bound
  rw [eventually_inf_principal, Filter.eventually_iff_exists_mem] at hC
  obtain ⟨S, hS_coc, hS⟩ := hC
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp hS_coc
  obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall 0
  let C' : ℝ := max C 1
  let T₀ : ℝ := max 4 (max (|R₀| + 2) (8 * C' + 4))
  have hT₀4 : 4 ≤ T₀ := le_max_left _ _
  refine ⟨T₀, hT₀4, fun z hz0 hz5 hy ↦ ?_⟩
  have hnorm_ge : T₀ ≤ ‖z‖ := hy.trans (Complex.abs_im_le_norm z)
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le (by linarith) hnorm_ge
  have hz_not_K : z ∉ K := fun hzK ↦ by
    have hb := Metric.mem_closedBall.mp (hR₀ hzK); rw [dist_zero_right] at hb
    linarith [le_abs_self R₀, (le_max_left (|R₀| + 2) (8 * C' + 4)).trans (le_max_right 4 _)]
  have hbound := hS z (hK_sub hz_not_K) ⟨hz0, hz5⟩
  have hnat := not_mem_natCast_of_im_ne_zero fun h0 ↦ by rw [h0, abs_zero] at hy; linarith
  have hrpow : ‖z‖ ^ (-3 : ℝ) = 1 / ‖z‖ ^ 3 := by
    rw [Real.rpow_neg (norm_nonneg z), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), hrpow] at hbound
  have hrem_le : ‖altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2))‖ ≤ C' / ‖z‖ ^ 3 := by
    calc ‖altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2))‖
        ≤ C * (1 / ‖z‖ ^ 3) := hbound
      _ ≤ C' * (1 / ‖z‖ ^ 3) := by gcongr; exact le_max_left _ _
      _ = C' / ‖z‖ ^ 3 := by ring
  have heq : orthorecursiveMellin z - 1 =
      2 * z * (altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2))) - 1 / (2 * z) := by
    rw [orthorecursiveMellin_eq_two_mul_altDigammaSeries hnat]
    field_simp [show z ≠ 0 by simpa using hnat 0]; ring
  have h1 :
      ‖2 * z * (altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2)))‖ ≤ 2 * C' / ‖z‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖z‖ * ‖altDigammaSeries z - (1 / (2 * z) - 1 / (4 * z ^ 2))‖
        ≤ 2 * ‖z‖ * (C' / ‖z‖ ^ 3) := by gcongr
      _ = 2 * C' / ‖z‖ ^ 2 := by field_simp [hnorm_pos.ne']
  have h2 : ‖1 / (2 * z)‖ = 1 / (2 * ‖z‖) := by
    rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, one_div]
  have hC'_pos : 1 ≤ C' := le_max_right _ _
  have h8 : 8 * C' + 4 ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hq1 : 2 * C' / ‖z‖ ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_pos_of_pos hnorm_pos]
  have hq2 : 1 / (2 * ‖z‖) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hnorm_lt : ‖orthorecursiveMellin z - 1‖ < 1 / 2 := by
    rw [heq]; exact (norm_sub_le _ _).trans_lt (by linarith)
  have habs := (Complex.abs_re_le_norm (orthorecursiveMellin z - 1)).trans_lt hnorm_lt
  simp only [sub_re, one_re, abs_lt] at habs
  exact ⟨hnorm_lt, Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))⟩

/-! ### 2. Principal logarithm branch lemmas -/

/-- Principal-branch logarithm additivity `log w₁ + log w₂ = log (w₁ * w₂)` whenever `Im(log w₁ +
log w₂) ∈ (-π, π]`. -/
theorem log_add_log_eq_log_mul {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hlo : -Real.pi < (Complex.log w₁ + Complex.log w₂).im)
    (hhi : (Complex.log w₁ + Complex.log w₂).im ≤ Real.pi) :
    Complex.log w₁ + Complex.log w₂ = Complex.log (w₁ * w₂) := by
  have hexp :
      Complex.exp (Complex.log w₁ + Complex.log w₂) = Complex.exp (Complex.log (w₁ * w₂)) := by
    rw [Complex.exp_add, Complex.exp_log hw₁, Complex.exp_log hw₂,
      Complex.exp_log (mul_ne_zero hw₁ hw₂)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, intCast_re, intCast_im,
    re_ofNat, im_ofNat, mul_one, mul_zero, sub_zero, add_zero, zero_mul] at him
  rw [add_im] at hlo hhi
  have hk0 : k = 0 := by
    have hk_lt : k < 1 := by
      exact_mod_cast (show (k : ℝ) < 1 by
        nlinarith [Real.pi_pos, Complex.neg_pi_lt_log_im (w₁ * w₂)])
    have hk_gt : -1 < k := by
      exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by
        nlinarith [Real.pi_pos, Complex.log_im_le_pi (w₁ * w₂)])
    omega
  rw [hk, hk0, Int.cast_zero, zero_mul, add_zero]

private theorem arg_pos_of_im_pos {w : ℂ} (him : 0 < w.im) : 0 < w.arg := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at him; exact lt_irrefl 0 him
  have hne : w.arg ≠ 0 := fun h0 ↦ by
    have hsin := Complex.sin_arg w; rw [h0, Real.sin_zero] at hsin
    linarith [div_pos him (norm_pos_iff.mpr hw0)]
  exact lt_of_le_of_ne (not_lt.mp (by rw [Complex.arg_neg_iff]; linarith)) hne.symm

/-- For `Re(w) > 0`, the imaginary part of the principal logarithm satisfies
`|Im(log w)| < π / 2`. -/
theorem log_im_abs_lt_pi_div_two_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    |(Complex.log w).im| < Real.pi / 2 := by
  rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)

/-- In the open first quadrant `Re(w) > 0, Im(w) > 0`, `Im(log w) ∈ (0, π / 2)`. -/
theorem log_im_mem_Ioo_of_re_pos_im_pos {w : ℂ} (hre : 0 < w.re) (him : 0 < w.im) :
    (Complex.log w).im ∈ Ioo 0 (Real.pi / 2) := by
  rw [Complex.log_im]
  exact ⟨arg_pos_of_im_pos him,
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2⟩

/-- In the open lower half-plane `Im(w) < 0`, `Im(log w) ∈ (-π, 0)`. -/
theorem log_im_mem_Ioo_of_im_neg {w : ℂ} (him : w.im < 0) :
    (Complex.log w).im ∈ Ioo (-Real.pi) 0 := by
  rw [Complex.log_im]; exact ⟨Complex.neg_pi_lt_arg w, Complex.arg_neg_iff.mpr him⟩

/-- In the open upper half-plane `Im(w) > 0`, `Im(log w) ∈ (0, π)`. -/
theorem log_im_mem_Ioo_of_im_pos {w : ℂ} (him : 0 < w.im) :
    (Complex.log w).im ∈ Ioo 0 Real.pi := by
  rw [Complex.log_im]
  exact ⟨arg_pos_of_im_pos him, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩

/-- Scaling by a positive real `c > 0` splits additively in the principal logarithm:
`log (c * w) = log c + log w` for `w ≠ 0`. -/
theorem log_ofReal_mul_eq_add_of_pos {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) :
    Complex.log ((c : ℂ) * w) = Complex.log (c : ℂ) + Complex.log w := by
  have hcim : (Complex.log (c : ℂ)).im = 0 := by
    rw [Complex.log_im, Complex.arg_ofReal_of_nonneg hc.le]
  exact (log_add_log_eq_log_mul (Complex.ofReal_ne_zero.mpr hc.ne') hw
    (by simp only [add_im, hcim, zero_add]; exact Complex.neg_pi_lt_log_im w)
    (by simp only [add_im, hcim, zero_add]; exact Complex.log_im_le_pi w)).symm

/-- Multiplying a right-half-plane point `Re(w) > 0` by `i` shifts the principal logarithm by
`(π / 2) i`. -/
theorem log_I_mul_eq_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Complex.log (Complex.I * w) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + Complex.log w := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw; exact lt_irrefl 0 hw
  have hIim : (Complex.log Complex.I).im = Real.pi / 2 := by rw [Complex.log_im, Complex.arg_I]
  have habs := abs_lt.mp (log_im_abs_lt_pi_div_two_of_re_pos hw)
  have h := log_add_log_eq_log_mul Complex.I_ne_zero hw0
    (by simp only [add_im, hIim]; linarith [Real.pi_pos])
    (by simp only [add_im, hIim]; linarith [Real.pi_pos])
  rw [Complex.log_I] at h; push_cast at h ⊢; exact h.symm

/-- Negating a lower-half-plane point `Im(w) < 0` shifts the principal logarithm by `π i`. -/
theorem log_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) = (Real.pi : ℂ) * Complex.I + Complex.log w := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at hw; exact lt_irrefl 0 hw
  have him := log_im_mem_Ioo_of_im_neg hw
  have hpi : (Complex.log (-1 : ℂ)).im = Real.pi := by rw [Complex.log_neg_one]; simp
  have h := log_add_log_eq_log_mul (by norm_num : (-1 : ℂ) ≠ 0) hw0
    (by simp only [add_im, hpi]; linarith [Real.pi_pos, him.1])
    (by simp only [add_im, hpi]; linarith [him.2])
  rw [Complex.log_neg_one, neg_one_mul] at h; exact h.symm

/-! ### 3. Segment path `orthorecursiveSegPath` and polygonal `logDeriv` integrals -/

/-- Affine parameterization `t ↦ a + t • (b - a)` of the directed line segment from `a` to `b`. -/
def orthorecursiveSegPath (a b : ℂ) (t : ℝ) : ℂ := a + t • (b - a)

/-- Explicit formula for `orthorecursiveSegPath`. -/
theorem orthorecursiveSegPath_def (a b : ℂ) (t : ℝ) :
    orthorecursiveSegPath a b t = a + t • (b - a) := by
  rfl

@[simp]
theorem orthorecursiveSegPath_zero (a b : ℂ) : orthorecursiveSegPath a b 0 = a := by
  simp [orthorecursiveSegPath]

@[simp]
theorem orthorecursiveSegPath_one (a b : ℂ) : orthorecursiveSegPath a b 1 = b := by
  simp [orthorecursiveSegPath]

/-- Real part `(1 - t) Re(a) + t Re(b)` along `orthorecursiveSegPath a b`. -/
theorem orthorecursiveSegPath_re (a b : ℂ) (t : ℝ) :
    (orthorecursiveSegPath a b t).re = (1 - t) * a.re + t * b.re := by
  simp only [orthorecursiveSegPath, add_re, real_smul, mul_re, ofReal_re, ofReal_im, sub_re,
    zero_mul, sub_zero]
  ring

/-- Imaginary part `(1 - t) Im(a) + t Im(b)` along `orthorecursiveSegPath a b`. -/
theorem orthorecursiveSegPath_im (a b : ℂ) (t : ℝ) :
    (orthorecursiveSegPath a b t).im = (1 - t) * a.im + t * b.im := by
  simp only [orthorecursiveSegPath, add_im, real_smul, mul_im, ofReal_re, ofReal_im, sub_im,
    zero_mul, add_zero]
  ring

/-- `orthorecursiveSegPath a b` has constant derivative `b - a` at every `t : ℝ`. -/
theorem hasDerivAt_orthorecursiveSegPath (a b : ℂ) (t : ℝ) :
    HasDerivAt (orthorecursiveSegPath a b) (b - a) t := by
  have h : HasDerivAt (fun x : ℝ ↦ a + (x : ℂ) * (b - a)) (b - a) t := by
    have hs := (hasDerivAt_id t).smul_const (b - a)
    have ha := hs.const_add a
    simpa [Complex.real_smul] using ha
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp [orthorecursiveSegPath_def, Complex.real_smul])

@[simp]
theorem deriv_orthorecursiveSegPath (a b : ℂ) (t : ℝ) :
    deriv (orthorecursiveSegPath a b) t = b - a :=
  (hasDerivAt_orthorecursiveSegPath a b t).deriv

/-- Continuity of the affine segment map `orthorecursiveSegPath a b`. -/
theorem continuous_orthorecursiveSegPath (a b : ℂ) : Continuous (orthorecursiveSegPath a b) :=
  continuous_const.add (continuous_id.smul continuous_const)

private lemma continuousOn_deriv_orthorecursiveSegPath (a b : ℂ) :
    ContinuousOn (deriv (orthorecursiveSegPath a b)) (Icc 0 1) := by
  rw [show deriv (orthorecursiveSegPath a b) = fun _ ↦ b - a from
    funext (deriv_orthorecursiveSegPath a b)]
  exact continuousOn_const

/-- Convexity bound showing `orthorecursiveSegPath a b t ∈ ball(1, 2ε₀)` for `t ∈ [0, 1]` when
both endpoints have real and imaginary offsets at most `ε < ε₀` from `1`. -/
theorem orthorecursiveSegPath_mem_ball_one_of_re_im_le {a b : ℂ} {ε ε₀ : ℝ} (hε : ε < ε₀)
    (ha_re : |(a - 1).re| ≤ ε) (ha_im : |(a - 1).im| ≤ ε)
    (hb_re : |(b - 1).re| ≤ ε) (hb_im : |(b - 1).im| ≤ ε)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    orthorecursiveSegPath a b t ∈ Metric.ball (1 : ℂ) (2 * ε₀) := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hre : (orthorecursiveSegPath a b t - 1).re = (1 - t) * (a - 1).re + t * (b - 1).re := by
    simp only [sub_re, one_re, orthorecursiveSegPath_re]; ring
  have him : (orthorecursiveSegPath a b t - 1).im = (1 - t) * (a - 1).im + t * (b - 1).im := by
    simp only [sub_im, one_im, orthorecursiveSegPath_im]; ring
  calc ‖orthorecursiveSegPath a b t - 1‖
      ≤ |(orthorecursiveSegPath a b t - 1).re| + |(orthorecursiveSegPath a b t - 1).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ((1 - t) * |(a - 1).re| + t * |(b - 1).re|) +
          ((1 - t) * |(a - 1).im| + t * |(b - 1).im|) := by
        rw [hre, him]
        exact add_le_add ((abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]))
          ((abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]))
    _ ≤ ((1 - t) * ε + t * ε) + ((1 - t) * ε + t * ε) := by
        nlinarith [ht.1, ht.2]
    _ < 2 * ε₀ := by linarith

/-- Inside the punctured simple-pole neighborhood `ball(1, 2ε₀) \ {1}`, `g^*(w) ≠ 0`. -/
theorem not_zero_in_ball_one {u : ℂ → ℂ} {ε₀ : ℝ}
    (hu : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀),
      AnalyticAt ℂ u z ∧ ‖u z - 1‖ < 1 / 2 ∧ u z ∈ Complex.slitPlane)
    (hfac : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀), z ≠ 1 →
      orthorecursiveMellin z = (-2 / (z - 1)) * u z)
    {w : ℂ} (hw : w ∈ Metric.ball (1 : ℂ) (2 * ε₀)) (hw1 : w ≠ 1) :
    orthorecursiveMellin w ≠ 0 := by
  rw [hfac w hw hw1]
  exact mul_ne_zero (div_ne_zero (by norm_num) (sub_ne_zero.mpr hw1))
    (Complex.slitPlane_ne_zero (hu w hw).2.2)

/-- Fundamental theorem of calculus for `logDeriv f` along a segment whose `f`-image stays in
`Complex.slitPlane`. -/
theorem integral_segPath_logDeriv_of_mem_slitPlane {f : ℂ → ℂ} {a b : ℂ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f (orthorecursiveSegPath a b t))
    (hslit : ∀ t ∈ Icc (0 : ℝ) 1, f (orthorecursiveSegPath a b t) ∈ Complex.slitPlane) :
    ∫ t in (0 : ℝ)..1,
      deriv (orthorecursiveSegPath a b) t • logDeriv f (orthorecursiveSegPath a b t) =
      Complex.log (f b) - Complex.log (f a) := by
  let h : ℝ → ℂ := fun t ↦ f (orthorecursiveSegPath a b t)
  let h' : ℝ → ℂ := fun t ↦ (b - a) * deriv f (orthorecursiveSegPath a b t)
  have hcont : ContinuousOn h (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun t ht ↦ (hf t ht).continuousAt.comp_continuousWithinAt
      (continuous_orthorecursiveSegPath a b).continuousWithinAt
  have hdiff : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1) \ (∅ : Set ℝ),
      HasDerivAt h (h' t) t := by
    intro t ht; rw [min_eq_left zero_le_one, max_eq_right zero_le_one, Set.sdiff_empty] at ht
    exact ((hf t (Ioo_subset_Icc_self ht)).differentiableAt.hasDerivAt).scomp t
      (hasDerivAt_orthorecursiveSegPath a b t)
  have hslit' : ∀ t ∈ uIcc (0 : ℝ) 1, h t ∈ Complex.slitPlane := by
    rw [uIcc_of_le zero_le_one]; exact hslit
  have hcont' : ContinuousOn h' (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul fun t ht ↦
      (hf t ht).deriv.continuousAt.comp_continuousWithinAt
        (continuous_orthorecursiveSegPath a b).continuousWithinAt
  have hcongr :
      (∫ t in (0 : ℝ)..1,
        deriv (orthorecursiveSegPath a b) t • logDeriv f (orthorecursiveSegPath a b t)) =
        ∫ t in (0 : ℝ)..1, h' t / h t :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [deriv_orthorecursiveSegPath, logDeriv_apply, smul_eq_mul, mul_div_assoc]
  rw [hcongr, TauCeti.Contour.integral_deriv_div_eq_log_sub_log countable_empty hcont hdiff hslit'
    ((hcont'.div hcont fun t ht ↦ Complex.slitPlane_ne_zero (hslit' t ht)).intervalIntegrable)]
  simp [h]

/-- Fundamental theorem of calculus for `logDeriv f` along a segment where `-f` stays in
`Complex.slitPlane` (avoiding `[0, ∞)`). -/
theorem integral_segPath_logDeriv_of_neg_mem_slitPlane {f : ℂ → ℂ} {a b : ℂ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f (orthorecursiveSegPath a b t))
    (hslit : ∀ t ∈ Icc (0 : ℝ) 1, -(f (orthorecursiveSegPath a b t)) ∈ Complex.slitPlane) :
    ∫ t in (0 : ℝ)..1,
      deriv (orthorecursiveSegPath a b) t • logDeriv f (orthorecursiveSegPath a b t) =
      Complex.log (-f b) - Complex.log (-f a) := by
  have hcongr :
      (∫ t in (0 : ℝ)..1,
        deriv (orthorecursiveSegPath a b) t • logDeriv f (orthorecursiveSegPath a b t)) =
        ∫ t in (0 : ℝ)..1,
          deriv (orthorecursiveSegPath a b) t •
            logDeriv (fun z ↦ -f z) (orthorecursiveSegPath a b t) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [logDeriv_apply]
  rw [hcongr]; exact integral_segPath_logDeriv_of_mem_slitPlane (fun t ht ↦ (hf t ht).neg) hslit

/-- Additivity of segment `logDeriv` integrals under pointwise products of nonvanishing analytic
functions. -/
theorem integral_segPath_logDeriv_mul {f₁ f₂ : ℂ → ℂ} {a b : ℂ}
    (hf₁ : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f₁ (orthorecursiveSegPath a b t))
    (hf₂ : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f₂ (orthorecursiveSegPath a b t))
    (hne₁ : ∀ t ∈ Icc (0 : ℝ) 1, f₁ (orthorecursiveSegPath a b t) ≠ 0)
    (hne₂ : ∀ t ∈ Icc (0 : ℝ) 1, f₂ (orthorecursiveSegPath a b t) ≠ 0) :
    ∫ t in (0 : ℝ)..1,
      deriv (orthorecursiveSegPath a b) t •
        logDeriv (fun z ↦ f₁ z * f₂ z) (orthorecursiveSegPath a b t) =
      (∫ t in (0 : ℝ)..1,
        deriv (orthorecursiveSegPath a b) t • logDeriv f₁ (orthorecursiveSegPath a b t)) +
        ∫ t in (0 : ℝ)..1,
          deriv (orthorecursiveSegPath a b) t • logDeriv f₂ (orthorecursiveSegPath a b t) := by
  have mk_int {g : ℂ → ℂ}
      (hg : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g (orthorecursiveSegPath a b t))
      (hgne : ∀ t ∈ Icc (0 : ℝ) 1, g (orthorecursiveSegPath a b t) ≠ 0) :
      IntervalIntegrable
        (fun t ↦ deriv (orthorecursiveSegPath a b) t • logDeriv g (orthorecursiveSegPath a b t))
        volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
    exact (continuousOn_deriv_orthorecursiveSegPath a b).smul fun t ht ↦
      (AnalyticAt.logDeriv (hg t ht)
        (hgne t ht)).continuousAt.comp_continuousWithinAt
        (continuous_orthorecursiveSegPath a b).continuousWithinAt
  have hcongr :
      (∫ t in (0 : ℝ)..1,
        deriv (orthorecursiveSegPath a b) t •
          logDeriv (fun z ↦ f₁ z * f₂ z) (orthorecursiveSegPath a b t)) =
        ∫ t in (0 : ℝ)..1,
          (deriv (orthorecursiveSegPath a b) t • logDeriv f₁ (orthorecursiveSegPath a b t) +
            deriv (orthorecursiveSegPath a b) t • logDeriv f₂ (orthorecursiveSegPath a b t)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le zero_le_one] at ht
    change deriv (orthorecursiveSegPath a b) t •
      logDeriv (f₁ * f₂) (orthorecursiveSegPath a b t) = _
    rw [logDeriv_mul _ (hne₁ t ht) (hne₂ t ht) (hf₁ t ht).differentiableAt
      (hf₂ t ht).differentiableAt, smul_add]
  rw [hcongr, intervalIntegral.integral_add (mk_int hf₁ hne₁) (mk_int hf₂ hne₂)]

private theorem integral_segPath_logDeriv_pole_one_aux {u : ℂ → ℂ} {ε₀ : ℝ}
    (hu : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀),
      AnalyticAt ℂ u z ∧ ‖u z - 1‖ < 1 / 2 ∧ u z ∈ Complex.slitPlane)
    (hfac : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀), z ≠ 1 →
      orthorecursiveMellin z = (-2 / (z - 1)) * u z)
    {a b : ℂ}
    (hball : ∀ t ∈ Icc (0 : ℝ) 1,
      orthorecursiveSegPath a b t ∈ Metric.ball (1 : ℂ) (2 * ε₀))
    (hne1 : ∀ t ∈ Icc (0 : ℝ) 1, orthorecursiveSegPath a b t ≠ 1) :
    ∫ t in (0 : ℝ)..1,
      deriv (orthorecursiveSegPath a b) t •
        logDeriv orthorecursiveMellin (orthorecursiveSegPath a b t) =
      (Complex.log (u b) - Complex.log (u a)) -
        ∫ t in (0 : ℝ)..1,
          (orthorecursiveSegPath a b t - 1)⁻¹ * deriv (orthorecursiveSegPath a b) t := by
  have hlogd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      logDeriv orthorecursiveMellin (orthorecursiveSegPath a b t) =
        logDeriv u (orthorecursiveSegPath a b t) - (orthorecursiveSegPath a b t - 1)⁻¹ := by
    have h1 := hne1 t ht
    have h1' : orthorecursiveSegPath a b t - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hev : orthorecursiveMellin =ᶠ[𝓝 (orthorecursiveSegPath a b t)]
        fun z ↦ (-2 / (z - 1)) * u z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hball t ht), isOpen_ne.mem_nhds h1]
        with z hzb hz1
      exact hfac z hzb hz1
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.self_of_nhds]
    let p₁ : ℂ → ℂ := fun z ↦ -2 / (z - 1)
    have hp₁_an : AnalyticAt ℂ p₁ (orthorecursiveSegPath a b t) :=
      analyticAt_const.div (analyticAt_id.sub analyticAt_const) h1'
    have hmul := logDeriv_mul (f := p₁) (g := u) (orthorecursiveSegPath a b t)
      (div_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) h1')
      (Complex.slitPlane_ne_zero (hu _ (hball t ht)).2.2)
      hp₁_an.differentiableAt (hu _ (hball t ht)).1.differentiableAt
    rw [logDeriv_apply, logDeriv_apply, logDeriv_apply] at hmul
    have hd : deriv p₁ (orthorecursiveSegPath a b t) =
        2 / (orthorecursiveSegPath a b t - 1) ^ 2 := by
      have h_inv := (((hasDerivAt_id (orthorecursiveSegPath a b t)).sub_const 1).inv h1').const_mul
        (-2 : ℂ)
      have hp₁_der : HasDerivAt p₁ (-2 * (-1 / (id (orthorecursiveSegPath a b t) - 1) ^ 2))
          (orthorecursiveSegPath a b t) :=
        h_inv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
          change (-2 : ℂ) * (id z - 1)⁻¹ = -2 / (z - 1); simp [div_eq_mul_inv])
      rw [hp₁_der.deriv, id_eq]; ring
    have heq_fn : (p₁ * u) = fun z ↦ (-2 / (z - 1)) * u z := rfl
    rw [← heq_fn, hmul, hd]
    dsimp [p₁]
    field_simp [h1']; ring
  have hint_u : IntervalIntegrable
      (fun t ↦ deriv (orthorecursiveSegPath a b) t • logDeriv u (orthorecursiveSegPath a b t))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
    exact (continuousOn_deriv_orthorecursiveSegPath a b).smul fun t ht ↦
      (AnalyticAt.logDeriv (hu _ (hball t ht)).1
        (Complex.slitPlane_ne_zero (hu _ (hball t ht)).2.2)).continuousAt.comp_continuousWithinAt
        (continuous_orthorecursiveSegPath a b).continuousWithinAt
  have hint_p : IntervalIntegrable
      (fun t ↦ (orthorecursiveSegPath a b t - 1)⁻¹ * deriv (orthorecursiveSegPath a b) t)
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
    exact (ContinuousOn.inv₀
      ((continuous_orthorecursiveSegPath a b).continuousOn.sub continuousOn_const)
      fun t ht ↦ sub_ne_zero.mpr (hne1 t ht)).mul (continuousOn_deriv_orthorecursiveSegPath a b)
  calc ∫ t in (0 : ℝ)..1,
        deriv (orthorecursiveSegPath a b) t •
          logDeriv orthorecursiveMellin (orthorecursiveSegPath a b t)
      = ∫ t in (0 : ℝ)..1,
          (deriv (orthorecursiveSegPath a b) t • logDeriv u (orthorecursiveSegPath a b t) -
            (orthorecursiveSegPath a b t - 1)⁻¹ * deriv (orthorecursiveSegPath a b) t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        rw [hlogd t ht, smul_sub, smul_eq_mul, smul_eq_mul,
          mul_comm (deriv (orthorecursiveSegPath a b) t) (orthorecursiveSegPath a b t - 1)⁻¹]
    _ = (∫ t in (0 : ℝ)..1,
          deriv (orthorecursiveSegPath a b) t • logDeriv u (orthorecursiveSegPath a b t)) -
        ∫ t in (0 : ℝ)..1,
          (orthorecursiveSegPath a b t - 1)⁻¹ * deriv (orthorecursiveSegPath a b) t :=
        intervalIntegral.integral_sub hint_u hint_p
    _ = (Complex.log (u b) - Complex.log (u a)) -
        ∫ t in (0 : ℝ)..1,
          (orthorecursiveSegPath a b t - 1)⁻¹ * deriv (orthorecursiveSegPath a b) t := by
        rw [integral_segPath_logDeriv_of_mem_slitPlane (fun t ht ↦ (hu _ (hball t ht)).1)
          (fun t ht ↦ (hu _ (hball t ht)).2.2)]

/-- Segment `logDeriv` integral of `g^*` near the pole `z = 1` when `γ(t) - 1 ∈ Complex.slitPlane`.
-/
theorem integral_segPath_logDeriv_pole_one {u : ℂ → ℂ} {ε₀ : ℝ}
    (hu : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀),
      AnalyticAt ℂ u z ∧ ‖u z - 1‖ < 1 / 2 ∧ u z ∈ Complex.slitPlane)
    (hfac : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀), z ≠ 1 →
      orthorecursiveMellin z = (-2 / (z - 1)) * u z)
    {a b : ℂ}
    (hball : ∀ t ∈ Icc (0 : ℝ) 1,
      orthorecursiveSegPath a b t ∈ Metric.ball (1 : ℂ) (2 * ε₀))
    (hne1 : ∀ t ∈ Icc (0 : ℝ) 1, orthorecursiveSegPath a b t ≠ 1)
    (hslit : ∀ t ∈ Icc (0 : ℝ) 1, orthorecursiveSegPath a b t - 1 ∈ Complex.slitPlane) :
    ∫ t in (0 : ℝ)..1,
      deriv (orthorecursiveSegPath a b) t •
        logDeriv orthorecursiveMellin (orthorecursiveSegPath a b t) =
      (Complex.log (u b) - Complex.log (u a)) -
        (Complex.log (b - 1) - Complex.log (a - 1)) := by
  rw [integral_segPath_logDeriv_pole_one_aux hu hfac hball hne1]; congr 1
  have hidx := TauCeti.Contour.integral_index_eq_log_sub_log
    (γ := orthorecursiveSegPath a b) (h := orthorecursiveSegPath a b) (s := 1)
    zero_le_one (continuous_orthorecursiveSegPath a b).continuousOn
    (fun t _ ↦ (hasDerivAt_orthorecursiveSegPath a b t).differentiableAt)
    (continuousOn_deriv_orthorecursiveSegPath a b) hslit (fun _ _ ↦ rfl) rfl rfl
  rwa [orthorecursiveSegPath_zero, orthorecursiveSegPath_one] at hidx

/-- Segment `logDeriv` integral of `g^*` near the pole `z = 1` when `1 - γ(t) ∈ Complex.slitPlane`.
-/
theorem integral_segPath_logDeriv_pole_one_neg {u : ℂ → ℂ} {ε₀ : ℝ}
    (hu : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀),
      AnalyticAt ℂ u z ∧ ‖u z - 1‖ < 1 / 2 ∧ u z ∈ Complex.slitPlane)
    (hfac : ∀ z ∈ Metric.ball (1 : ℂ) (2 * ε₀), z ≠ 1 →
      orthorecursiveMellin z = (-2 / (z - 1)) * u z)
    {a b : ℂ}
    (hball : ∀ t ∈ Icc (0 : ℝ) 1,
      orthorecursiveSegPath a b t ∈ Metric.ball (1 : ℂ) (2 * ε₀))
    (hne1 : ∀ t ∈ Icc (0 : ℝ) 1, orthorecursiveSegPath a b t ≠ 1)
    (hslit : ∀ t ∈ Icc (0 : ℝ) 1, 1 - orthorecursiveSegPath a b t ∈ Complex.slitPlane) :
    ∫ t in (0 : ℝ)..1,
      deriv (orthorecursiveSegPath a b) t •
        logDeriv orthorecursiveMellin (orthorecursiveSegPath a b t) =
      (Complex.log (u b) - Complex.log (u a)) -
        (Complex.log (1 - b) - Complex.log (1 - a)) := by
  rw [integral_segPath_logDeriv_pole_one_aux hu hfac hball hne1]; congr 1
  let γ : ℝ → ℂ := fun t ↦ 1 - orthorecursiveSegPath a b t
  have hdiff_γ : ∀ t, HasDerivAt γ (-(b - a)) t := fun t ↦ by
    have hsub := ((hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_orthorecursiveSegPath a b t))
    exact hsub.congr_deriv (by ring)
  have hd_const : ContinuousOn (deriv γ) (Icc 0 1) := by
    rw [show deriv γ = fun _ ↦ -(b - a) from funext fun t ↦ (hdiff_γ t).deriv]
    exact continuousOn_const
  have hidx := TauCeti.Contour.integral_index_eq_log_sub_log (γ := γ) (h := γ) (s := 0)
    zero_le_one (continuous_const.sub (continuous_orthorecursiveSegPath a b)).continuousOn
    (fun t _ ↦ (hdiff_γ t).differentiableAt) hd_const
    (fun t ht ↦ by simpa [γ] using hslit t ht) (fun _ _ ↦ rfl) rfl rfl
  have hcongr :
      (∫ t in (0 : ℝ)..1,
        (orthorecursiveSegPath a b t - 1)⁻¹ * deriv (orthorecursiveSegPath a b) t) =
        ∫ t in (0 : ℝ)..1, (γ t - 0)⁻¹ * deriv γ t := by
    refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_; rw [uIoo_of_le zero_le_one] at ht
    have h1 : orthorecursiveSegPath a b t - 1 ≠ 0 :=
      sub_ne_zero.mpr (hne1 t (Ioo_subset_Icc_self ht))
    rw [(hdiff_γ t).deriv, deriv_orthorecursiveSegPath]
    dsimp only [γ]; simp only [sub_zero]
    rw [show 1 - orthorecursiveSegPath a b t = -(orthorecursiveSegPath a b t - 1) by ring]
    field_simp [h1]
  have hγ0 : γ 0 - 0 = 1 - a := by simp [γ]
  have hγ1 : γ 1 - 0 = 1 - b := by simp [γ]
  rw [hcongr, hidx, hγ0, hγ1]

/-- Decomposition of the contour integral of `logDeriv f` around a closed `n`-gon `P` into the sum
of segment integrals along its `n` directed edges. -/
theorem integral_polygon_logDeriv {n : ℕ} [NeZero n] (P : Polygon ℂ n) {f : ℂ → ℂ}
    (hf : ∀ z ∈ P.boundary ℝ, AnalyticAt ℂ f z ∧ f z ≠ 0) :
    (∫ t in (0 : ℝ)..(n : ℝ), deriv P.boundaryParam t • logDeriv f (P.boundaryParam t)) =
      ∑ i : Fin n,
        ∫ t in (0 : ℝ)..1,
          deriv (orthorecursiveSegPath (P i) (P (finRotate n i))) t •
            logDeriv f (orthorecursiveSegPath (P i) (P (finRotate n i)) t) := by
  have hcyc := P.integral_contourCycle fun z hz ↦
    (AnalyticAt.logDeriv (hf z hz).1
      (hf z hz).2).continuousAt.continuousWithinAt
  rw [Polygon.contourCycle_def, Polygon.contourCurve_def,
    TauCeti.Contour.Cycle.integral_of_raw] at hcyc
  rw [hcyc]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hedge : P.edgePath ℝ i t = orthorecursiveSegPath (P i) (P (finRotate n i)) t := by
    simp [Polygon.edgePath, orthorecursiveSegPath, AffineMap.lineMap_apply_module', add_comm]
  rw [deriv_orthorecursiveSegPath, hedge]

/-! ### 4. Polygon boundary and pentagon argument principle -/

/-- Characterization of the boundary of an `n`-gon `P` as the union of its `n` directed segment
paths `orthorecursiveSegPath (P i) (P (finRotate n i))`. -/
theorem mem_polygon_boundary_iff {n : ℕ} (P : Polygon ℂ n) (z : ℂ) :
    z ∈ P.boundary ℝ ↔
      ∃ (i : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
        orthorecursiveSegPath (P i) (P (finRotate n i)) t = z := by
  simp only [Polygon.boundary, Polygon.edgeSet_eq_image_edgePath, Set.mem_iUnion, Set.mem_image]
  refine ⟨fun ⟨i, t, ht, htz⟩ ↦ ⟨i, t, ht, ?_⟩, fun ⟨i, t, ht, htz⟩ ↦ ⟨i, t, ht, ?_⟩⟩
  · simpa [Polygon.edgePath, orthorecursiveSegPath, AffineMap.lineMap_apply_module',
      add_comm] using htz
  · simpa [Polygon.edgePath, orthorecursiveSegPath, AffineMap.lineMap_apply_module',
      add_comm] using htz

/-- If all vertices of `P` lie in the closed rectangle `[x₀, x₁] ×ℂ [y₀, y₁]`, then so does the
entire polygonal boundary `P.boundary ℝ`. -/
theorem polygon_boundary_subset_box {n : ℕ} (P : Polygon ℂ n) {x₀ x₁ y₀ y₁ : ℝ}
    (hv : ∀ i : Fin n, x₀ ≤ (P i).re ∧ (P i).re ≤ x₁ ∧ y₀ ≤ (P i).im ∧ (P i).im ≤ y₁) :
    P.boundary ℝ ⊆ Icc x₀ x₁ ×ℂ Icc y₀ y₁ := by
  intro z hz
  obtain ⟨i, t, ht, rfl⟩ := (mem_polygon_boundary_iff P z).mp hz
  have hi := hv i
  have hj := hv (finRotate n i)
  rw [Complex.mem_reProdIm]
  refine ⟨?_, ?_⟩
  · rw [orthorecursiveSegPath_re]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  · rw [orthorecursiveSegPath_im]; exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

/-- A point realized along the `i`-th edge path for `t ∈ [0, 1]` belongs to `P.boundary ℝ`. -/
theorem segPath_mem_boundary_of_eq {n : ℕ} (P : Polygon ℂ n) (i : Fin n) {t : ℝ} {z : ℂ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : orthorecursiveSegPath (P i) (P (finRotate n i)) t = z) :
    z ∈ P.boundary ℝ :=
  (mem_polygon_boundary_iff P z).mpr ⟨i, t, ⟨ht0, ht1⟩, hz⟩

/-- Any zero `s ≠ p` of a non-identically-zero analytic function `g(z) = (z - p) * f(z)` on a
preconnected open set `Ω` gives `f` a finite positive integer meromorphic order at `s`. -/
theorem meromorphicOrderAt_pos_of_removable_mul {f g : ℂ → ℂ} {Ω : Set ℂ} {p s w₀ : ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) (hg_an : AnalyticOnNhd ℂ g Ω)
    (hsΩ : s ∈ Ω) (hsp : s ≠ p) (hgs0 : g s = 0) (hw₀Ω : w₀ ∈ Ω) (hgw₀ : g w₀ ≠ 0)
    (hg_eq : ∀ z ∈ Ω, z ≠ p → g z = (z - p) * f z)
    (hfs_an : AnalyticAt ℂ f s) :
    ∃ n : ℕ, 1 ≤ n ∧ meromorphicOrderAt f s = (n : WithTop ℤ) := by
  have hfs0 : f s = 0 := by
    have h := hg_eq s hsΩ hsp; rw [hgs0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hsp)
  have hnot_top : meromorphicOrderAt f s ≠ ⊤ := fun htop ↦ by
    have hgs_top : meromorphicOrderAt g s = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff] at htop ⊢
      filter_upwards [htop, nhdsWithin_le_nhds (hΩ_open.mem_nhds hsΩ),
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hsp)] with z hz hzΩ hzp
      rw [hg_eq z hzΩ hzp, hz, mul_zero]
    exact hgw₀ (hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hΩ_conn hsΩ
      (meromorphicOrderAt_eq_top_iff.mp hgs_top).frequently hw₀Ω)
  have hnonneg : 0 ≤ meromorphicOrderAt f s :=
    hfs_an.meromorphicNFAt.meromorphicOrderAt_nonneg_iff_analyticAt.mpr hfs_an
  cases hord : meromorphicOrderAt f s with
  | top => exact absurd hord hnot_top
  | coe m =>
    rw [hord] at hnonneg
    have hm0 : 0 ≤ m := WithTop.coe_le_coe.mp hnonneg
    have hm_ne : m ≠ 0 := fun hm_eq ↦ by
      rw [hm_eq, WithTop.coe_zero] at hord
      exact (hfs_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hord) hfs0
    exact ⟨m.toNat, by omega, by congr 1; omega⟩

/-- Winding number `1` around an interior point `w₀` of a positively oriented pentagon `P` whose
first three edges lie in `w₀ + slitPlane` and last two edges lie in `w₀ - slitPlane`. -/
theorem windingNumber_pentagon_eq_one_of_slit (P : Polygon ℂ 5) {w₀ : ℂ}
    (hw₀ : w₀ ∉ P.boundary ℝ)
    (hs0 : ∀ t ∈ Icc (0 : ℝ) 1,
      orthorecursiveSegPath (P 0) (P (finRotate 5 0)) t - w₀ ∈ Complex.slitPlane)
    (hs1 : ∀ t ∈ Icc (0 : ℝ) 1,
      orthorecursiveSegPath (P 1) (P (finRotate 5 1)) t - w₀ ∈ Complex.slitPlane)
    (hs2 : ∀ t ∈ Icc (0 : ℝ) 1,
      orthorecursiveSegPath (P 2) (P (finRotate 5 2)) t - w₀ ∈ Complex.slitPlane)
    (hs3 : ∀ t ∈ Icc (0 : ℝ) 1,
      -(orthorecursiveSegPath (P 3) (P (finRotate 5 3)) t - w₀) ∈ Complex.slitPlane)
    (hs4 : ∀ t ∈ Icc (0 : ℝ) 1,
      -(orthorecursiveSegPath (P 4) (P (finRotate 5 4)) t - w₀) ∈ Complex.slitPlane)
    (hbot : Complex.log (-(P 0 - w₀)) - Complex.log (P 0 - w₀) = (Real.pi : ℂ) * Complex.I)
    (htop : Complex.log (P 3 - w₀) - Complex.log (-(P 3 - w₀)) = (Real.pi : ℂ) * Complex.I) :
    TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) w₀ = 1 := by
  have han_seg : ∀ a b : ℂ, ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ (fun w : ℂ ↦ w - w₀) (orthorecursiveSegPath a b t) :=
    fun _ _ _ _ ↦ analyticAt_id.sub analyticAt_const
  have hint := integral_polygon_logDeriv P (f := fun w : ℂ ↦ w - w₀) fun z hz ↦
    ⟨analyticAt_id.sub analyticAt_const, sub_ne_zero.mpr fun h ↦ hw₀ (h ▸ hz)⟩
  rw [Fin.sum_univ_five,
    integral_segPath_logDeriv_of_mem_slitPlane (han_seg _ _) hs0,
    integral_segPath_logDeriv_of_mem_slitPlane (han_seg _ _) hs1,
    integral_segPath_logDeriv_of_mem_slitPlane (han_seg _ _) hs2,
    integral_segPath_logDeriv_of_neg_mem_slitPlane (han_seg _ _) hs3,
    integral_segPath_logDeriv_of_neg_mem_slitPlane (han_seg _ _) hs4] at hint
  have hr0 : finRotate 5 0 = 1 := rfl
  have hr1 : finRotate 5 1 = 2 := rfl
  have hr2 : finRotate 5 2 = 3 := rfl
  have hr3 : finRotate 5 3 = 4 := rfl
  have hr4 : finRotate 5 4 = 0 := rfl
  rw [hr0, hr1, hr2, hr3, hr4] at hint
  have hsum : (∫ t in (0 : ℝ)..(5 : ℝ), deriv P.boundaryParam t •
      logDeriv (fun w : ℂ ↦ w - w₀) (P.boundaryParam t)) = 2 * (Real.pi : ℂ) * Complex.I := by
    rw [Nat.cast_ofNat] at hint; rw [hint]; linear_combination hbot + htop
  have harg := TauCeti.Contour.argumentPrinciple_starConvex (f := fun w : ℂ ↦ w - w₀)
    (S := {w₀}) (ord := fun _ ↦ 1) (starConvex_univ w₀) isOpen_univ
    (fun z _ hz ↦ ⟨analyticAt_id.sub analyticAt_const, sub_ne_zero.mpr (by simpa using hz)⟩)
    (fun _ _ _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt)
    (fun s hs _ ↦ by
      rcases Finset.mem_singleton.mp hs with rfl
      have hnf : MeromorphicNFAt (fun w : ℂ ↦ w - s) s :=
        Or.inr ⟨1, fun _ ↦ 1, analyticAt_const, one_ne_zero,
          Filter.Eventually.of_forall fun w ↦ by simp⟩
      exact (meromorphicOrderAt_eq_int_iff hnf.meromorphicAt).mpr
        ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
          Filter.Eventually.of_forall fun w ↦ by simp⟩)
    P.isPolygonalOnInterval_boundaryParam.isPiecewiseC1On (fun _ _ ↦ trivial)
    (by simpa using (P.periodic_boundaryParam 0).symm)
    (fun t ht hmem ↦ by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hmem
      have hpt : P.boundaryParam t ∈ P.boundary ℝ :=
        Polygon.image_boundaryParam (poly := P) ▸ ⟨t, by simpa using ht, rfl⟩
      rw [hmem] at hpt; exact hw₀ hpt)
  rw [Nat.cast_ofNat, hsum, Finset.sum_singleton, Int.cast_one, mul_one] at harg
  exact mul_left_cancel₀ two_pi_I_ne_zero (by linear_combination -harg)

private theorem windingNumber_pentagon_eq_one_on_convex (P : Polygon ℂ 5) {U : Set ℂ}
    (hconv : Convex ℝ U) (hdisj : Disjoint U (P.boundary ℝ)) {w₀ : ℂ} (hw₀U : w₀ ∈ U)
    (hw₀_wn : TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) w₀ = 1)
    {z : ℂ} (hzU : z ∈ U) :
    TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) z = 1 := by
  have hsub : U ⊆ (P.boundaryParam '' uIcc (0 : ℝ) (5 : ℝ))ᶜ := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Polygon.image_boundaryParam]
    exact Set.disjoint_left.mp hdisj
  have hpw := P.isPolygonalOnInterval_boundaryParam.isPiecewiseC1On; rw [Nat.cast_ofNat] at hpw
  rw [TauCeti.IsPiecewiseC1On.windingNumber_eq_of_mem_connectedComponentIn hpw
    (by simpa using (P.periodic_boundaryParam 0).symm)
    (IsPreconnected.subset_connectedComponentIn hconv.isPreconnected hw₀U hsub hzU), hw₀_wn]

private theorem windingNumber_pentagon_eq_zero_of_notMem_box (P : Polygon ℂ 5) {a b c d : ℝ}
    (hbdry : P.boundary ℝ ⊆ Icc a b ×ℂ Icc c d)
    {z : ℂ} (hz : z ∉ Icc a b ×ℂ Icc c d) :
    TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) z = 0 := by
  have hpw := P.isPolygonalOnInterval_boundaryParam.isPiecewiseC1On; rw [Nat.cast_ofNat] at hpw
  have himg : ∀ t ∈ uIcc (0 : ℝ) (5 : ℝ), P.boundaryParam t ∈ Icc a b ×ℂ Icc c d := fun t ht ↦
    hbdry (Polygon.image_boundaryParam (poly := P) ▸ ⟨t, by simpa using ht, rfl⟩)
  have hconv_box : Convex ℝ (Icc a b ×ℂ Icc c d) := by
    rintro u hu v hv α β hα hβ hαβ
    rw [Complex.mem_reProdIm] at hu hv ⊢
    simp only [add_re, add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    exact ⟨by simpa [smul_eq_mul] using convex_Icc a b hu.1 hv.1 hα hβ hαβ,
      by simpa [smul_eq_mul] using convex_Icc c d hu.2 hv.2 hα hβ hαβ⟩
  exact TauCeti.Contour.windingNumber_eq_zero_of_starConvex
    (hconv_box.starConvex (himg 0 left_mem_uIcc)) hpw
    (by simpa using (P.periodic_boundaryParam 0).symm) himg hz

/-- If `1` lies in a convex set `C₁` disjoint from `P.boundary ℝ` that also contains a point
`z_out` outside an enclosing box `[a, b] ×ℂ [0, T]`, then the winding number of `P` around `1` is
zero. -/
theorem pentagon_windingNumber_one_eq_zero (P : Polygon ℂ 5) {a b T : ℝ}
    (hbdryK : P.boundary ℝ ⊆ Icc a b ×ℂ Icc 0 T)
    {C₁ : Set ℂ} (hC₁_conv : Convex ℝ C₁) (hC₁_disj : Disjoint C₁ (P.boundary ℝ))
    {z_out : ℂ} (hz_not_box : z_out ∉ Icc a b ×ℂ Icc 0 T) (hz_C₁ : z_out ∈ C₁)
    (h1_C₁ : (1 : ℂ) ∈ C₁) :
    TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) 1 = 0 := by
  have hsub : C₁ ⊆ (P.boundaryParam '' uIcc (0 : ℝ) (5 : ℝ))ᶜ := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Polygon.image_boundaryParam]
    exact Set.disjoint_left.mp hC₁_disj
  have hpw := P.isPolygonalOnInterval_boundaryParam.isPiecewiseC1On; rw [Nat.cast_ofNat] at hpw
  rw [TauCeti.IsPiecewiseC1On.windingNumber_eq_of_mem_connectedComponentIn hpw
    (by simpa using (P.periodic_boundaryParam 0).symm)
    (IsPreconnected.subset_connectedComponentIn hC₁_conv.isPreconnected hz_C₁ hsub h1_C₁),
    windingNumber_pentagon_eq_zero_of_notMem_box P hbdryK hz_not_box]

/-- Convexity of the lower-right corner wedge `{w : ℂ | r < Re(w), Im(w) < ε, r < Re(w) - Im(w)}`.
-/
theorem convex_corner_right (r ε : ℝ) :
    Convex ℝ {w : ℂ | r < w.re ∧ w.im < ε ∧ r < w.re - w.im} := by
  rintro u ⟨hu1, hu2, hu3⟩ v ⟨hv1, hv2, hv3⟩ α β hα hβ hαβ
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_re, Complex.smul_re, smul_eq_mul]
    exact strict_convex_lt hu1 hv1 hα hβ hαβ
  · simp only [add_im, Complex.smul_im, smul_eq_mul]
    exact strict_convex_gt hu2 hv2 hα hβ hαβ
  · simp only [add_re, add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    have hlt := strict_convex_lt hu3 hv3 hα hβ hαβ
    linarith

/-- Convexity of the lower-left corner wedge `{w : ℂ | Re(w) < r, Im(w) < ε, Re(w) + Im(w) < r}`.
-/
theorem convex_corner_left (r ε : ℝ) :
    Convex ℝ {w : ℂ | w.re < r ∧ w.im < ε ∧ w.re + w.im < r} := by
  rintro u ⟨hu1, hu2, hu3⟩ v ⟨hv1, hv2, hv3⟩ α β hα hβ hαβ
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_re, Complex.smul_re, smul_eq_mul]
    exact strict_convex_gt hu1 hv1 hα hβ hαβ
  · simp only [add_im, Complex.smul_im, smul_eq_mul]
    exact strict_convex_gt hu2 hv2 hα hβ hαβ
  · simp only [add_re, add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    have hlt := strict_convex_gt hu3 hv3 hα hβ hαβ
    linarith

/-- Argument principle on an indented pentagon `P` inside `[a, b] ×ℂ [c, d]` whose exterior avoids
the simple pole `z = 1` (`windingNumber = 0` at `1`) and whose interior convex chamber `U` has
winding number `1` and captures every zero of `f` in `[a, b] ×ℂ [c, d] \ {1}`. -/
theorem argumentPrinciple_pentagon_boxes (P : Polygon ℂ 5) {a b c d δ : ℝ}
    (hδ : 0 < δ)
    (hv : ∀ i : Fin 5, a ≤ (P i).re ∧ (P i).re ≤ b ∧ c ≤ (P i).im ∧ (P i).im ≤ d)
    {f g : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f
      ({z : ℂ | a - 2 * δ < z.re ∧ z.re < b + 2 * δ ∧ c - 2 * δ < z.im ∧ z.im < d + 2 * δ} \
        {1}))
    (hg_an : AnalyticOnNhd ℂ g
      {z : ℂ | a - 2 * δ < z.re ∧ z.re < b + 2 * δ ∧ c - 2 * δ < z.im ∧ z.im < d + 2 * δ})
    (hg_eq : ∀ z, z ≠ 1 → g z = (z - 1) * f z)
    (hg1 : g 1 ≠ 0)
    (hf_mero1 : MeromorphicAt f 1)
    (hf_ord1 : meromorphicOrderAt f 1 = (-1 : ℤ))
    (hf_bdry : ∀ z ∈ P.boundary ℝ, z ≠ 1 ∧ f z ≠ 0)
    {U : Set ℂ} (hconv : Convex ℝ U)
    (hUK : U ⊆ Icc a b ×ℂ Icc c d)
    (hdisj : Disjoint U (P.boundary ℝ))
    (h1_notU : (1 : ℂ) ∉ U)
    (hwn1 : TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) 1 = 0)
    (hzerosU : ∀ z ∈ Icc a b ×ℂ Icc c d, z ≠ 1 → f z = 0 → z ∈ U)
    {w₀ : ℂ} (hw₀U : w₀ ∈ U)
    (hw₀_wn : TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) w₀ = 1) :
    ∃ (S : Finset ℂ) (ord : ℂ → ℕ),
      (∀ z ∈ S, z ∈ U) ∧ (∀ z ∈ S, 1 ≤ ord z) ∧
      (∀ z ∈ S, meromorphicOrderAt f z = (ord z : ℤ)) ∧
      (∀ z ∈ U, f z = 0 ↔ z ∈ S) ∧
      (∫ t in (0 : ℝ)..(5 : ℝ), deriv P.boundaryParam t • logDeriv f (P.boundaryParam t)) =
        2 * (Real.pi : ℂ) * Complex.I * ∑ z ∈ S, (ord z : ℂ) := by
  classical
  let Ω₀ : Set ℂ :=
    {z : ℂ | a - 2 * δ < z.re ∧ z.re < b + 2 * δ ∧ c - 2 * δ < z.im ∧ z.im < d + 2 * δ}
  let K' : Set ℂ := Icc (a - δ) (b + δ) ×ℂ Icc (c - δ) (d + δ)
  let Ω' : Set ℂ := {z : ℂ | a - δ < z.re ∧ z.re < b + δ ∧ c - δ < z.im ∧ z.im < d + δ}
  let K : Set ℂ := Icc a b ×ℂ Icc c d
  have hK'_Ω₀ : K' ⊆ Ω₀ := fun z hz ↦
    ⟨by linarith [hz.1.1], by linarith [hz.1.2], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hΩ'K' : Ω' ⊆ K' := fun z hz ↦ ⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩
  have hbdryK : P.boundary ℝ ⊆ K := polygon_boundary_subset_box P hv
  have hKΩ' : K ⊆ Ω' := fun z hz ↦
    ⟨by linarith [hz.1.1], by linarith [hz.1.2], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have h0_bdry : P.boundaryParam 0 ∈ P.boundary ℝ :=
    Polygon.image_boundaryParam (poly := P) ▸ ⟨0, by simp, rfl⟩
  have hg0_ne : g (P.boundaryParam 0) ≠ 0 := by
    rw [hg_eq _ (hf_bdry _ h0_bdry).1]
    exact mul_ne_zero (sub_ne_zero.mpr (hf_bdry _ h0_bdry).1) (hf_bdry _ h0_bdry).2
  have hZ_fin : {z ∈ K' | g z = 0}.Finite :=
    hg_an.finite_setOf_mem_and_eq_zero_of_isCompact (convex_box_Ioo _ _ _ _).isPreconnected
      (hK'_Ω₀ (hΩ'K' (hKΩ' (hbdryK h0_bdry)))) hg0_ne (isCompact_Icc.reProdIm isCompact_Icc)
      hK'_Ω₀
  let S₀ : Finset ℂ := hZ_fin.toFinset
  have h1_not_S₀ : (1 : ℂ) ∉ S₀ := fun h1 ↦ hg1 (hZ_fin.mem_toFinset.mp h1).2
  have hord_ex (s : ℂ) (hs : s ∈ S₀) :
      ∃ n : ℕ, 1 ≤ n ∧ meromorphicOrderAt f s = (n : WithTop ℤ) := by
    have hs_mem := hZ_fin.mem_toFinset.mp hs
    have hs1 : s ≠ 1 := fun h1 ↦ h1_not_S₀ (h1 ▸ hs)
    exact meromorphicOrderAt_pos_of_removable_mul (isOpen_box_Ioo _ _ _ _)
      (convex_box_Ioo _ _ _ _).isPreconnected hg_an (hK'_Ω₀ hs_mem.1) hs1 hs_mem.2
      (hK'_Ω₀ (hΩ'K' (hKΩ' (hbdryK h0_bdry)))) hg0_ne (fun z _ hz1 ↦ hg_eq z hz1)
      (hf_an s ⟨hK'_Ω₀ hs_mem.1, hs1⟩)
  choose ord hord_pos hord_eq using hord_ex
  let S' : Finset ℂ := insert 1 S₀
  let ord' : ℂ → ℤ := fun s ↦ if hs : s ∈ S₀ then (ord s hs : ℤ) else -1
  have harg := TauCeti.Contour.argumentPrinciple_starConvex (f := f) (S := S') (ord := ord')
    ((convex_box_Ioo _ _ _ _).starConvex (hKΩ' (hbdryK h0_bdry))) (isOpen_box_Ioo _ _ _ _)
    (fun z hzΩ' hzS' ↦ by
      have hz1 : z ≠ 1 := fun h1 ↦ hzS' (Finset.mem_insert.mpr (Or.inl h1))
      refine ⟨hf_an z ⟨hK'_Ω₀ (hΩ'K' hzΩ'), hz1⟩, fun hfz ↦ hzS' ?_⟩
      refine Finset.mem_insert.mpr (Or.inr (hZ_fin.mem_toFinset.mpr ⟨hΩ'K' hzΩ', ?_⟩))
      rw [hg_eq z hz1, hfz, mul_zero])
    (fun s hs _ ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hs₀
      · exact hf_mero1
      · exact (hf_an s ⟨hK'_Ω₀ (hZ_fin.mem_toFinset.mp hs₀).1,
          fun h1 ↦ h1_not_S₀ (h1 ▸ hs₀)⟩).meromorphicAt)
    (fun s hs _ ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hs₀
      · simp [ord', h1_not_S₀, hf_ord1]
      · simp [ord', hs₀, hord_eq s hs₀])
    P.isPolygonalOnInterval_boundaryParam.isPiecewiseC1On
    (fun t ht ↦ hKΩ' (hbdryK (Polygon.image_boundaryParam (poly := P) ▸ ⟨t, ht, rfl⟩)))
    (by simpa using (P.periodic_boundaryParam 0).symm)
    (fun t ht hmem ↦ by
      have hpt : P.boundaryParam t ∈ P.boundary ℝ :=
        Polygon.image_boundaryParam (poly := P) ▸ ⟨t, ht, rfl⟩
      have hbd := hf_bdry _ hpt
      rcases Finset.mem_insert.mp hmem with h1 | hs₀
      · exact hbd.1 h1
      · have hgs0 := (hZ_fin.mem_toFinset.mp hs₀).2
        rw [hg_eq _ hbd.1, mul_eq_zero] at hgs0
        exact hbd.2 (hgs0.resolve_left (sub_ne_zero.mpr hbd.1)))
  let S : Finset ℂ := S₀.filter (fun z ↦ z ∈ U)
  have hsum_eq :
      (∑ z ∈ S', TauCeti.Contour.windingNumber P.boundaryParam 0 (5 : ℝ) z * (ord' z : ℂ)) =
        ∑ z ∈ S, (if hs : z ∈ S₀ then (ord z hs : ℂ) else 0) := by
    rw [Finset.sum_insert h1_not_S₀, hwn1, zero_mul, zero_add, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz1 : z ≠ 1 := fun h1 ↦ h1_not_S₀ (h1 ▸ hz)
    by_cases hzU : z ∈ U
    · simp only [hzU, ↓reduceIte,
        windingNumber_pentagon_eq_one_on_convex P hconv hdisj hw₀U hw₀_wn hzU, one_mul]
      simp [ord', hz]
    · simp only [hzU, ↓reduceIte]
      have hfz0 : f z = 0 := by
        have hgz0 := (hZ_fin.mem_toFinset.mp hz).2
        rw [hg_eq z hz1] at hgz0
        exact (mul_eq_zero.mp hgz0).resolve_left (sub_ne_zero.mpr hz1)
      rw [windingNumber_pentagon_eq_zero_of_notMem_box P hbdryK
        (fun hzK ↦ hzU (hzerosU z hzK hz1 hfz0)), zero_mul]
  let ordS : ℂ → ℕ := fun z ↦ if hs : z ∈ S₀ then ord z hs else 1
  refine ⟨S, ordS, fun z hz ↦ (Finset.mem_filter.mp hz).2,
    fun z hz ↦ by have hz' := (Finset.mem_filter.mp hz).1; simp [ordS, hz', hord_pos z hz'],
    fun z hz ↦ by
      have hz' := (Finset.mem_filter.mp hz).1
      simp only [ordS, hz', ↓reduceDIte]
      exact (hord_eq z hz').trans (by rfl),
    fun z hzU ↦ ?_, ?_⟩
  · have hz1 : z ≠ 1 := fun h1 ↦ h1_notU (h1 ▸ hzU)
    simp only [S, Finset.mem_filter, S₀, hZ_fin.mem_toFinset]
    refine ⟨fun hfz ↦ ⟨⟨hΩ'K' (hKΩ' (hUK hzU)), by rw [hg_eq z hz1, hfz, mul_zero]⟩, hzU⟩,
      fun ⟨⟨_, hgz⟩, _⟩ ↦ ?_⟩
    rw [hg_eq z hz1] at hgz
    exact (mul_eq_zero.mp hgz).resolve_left (sub_ne_zero.mpr hz1)
  · rw [Nat.cast_ofNat] at harg; rw [harg, hsum_eq]; congr 1
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzS₀ : z ∈ S₀ := (Finset.mem_filter.mp hz).1
    simp [ordS, hzS₀]

end Papers.arxiv_2505_09645
