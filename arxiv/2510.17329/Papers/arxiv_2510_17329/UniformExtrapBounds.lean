module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Quantitative Kernel and Integral Bounds for Uniform Extrapolation Asymptotics

Establishes the analytic estimates on trigonometric, logarithmic, and Dirichlet-kernel quotients
needed for the large-`K` asymptotic of `uniformExtrapLength` in Section 4.2 of
`paper.tex` (`arXiv:2510.17329v1`).

## Main declarations

* `Papers.«arxiv-2510.17329».uniformSpan`: discrete uniform span `L(K) = 2 (K + 1) + 1`.
* `Papers.«arxiv-2510.17329».uniformKernel`: Dirichlet kernel quotient
  `sin q / (L sin (q / L))`.
* `Papers.«arxiv-2510.17329».one_div_sin_sq_sub_one_div_sq_bounds`,
  `Papers.«arxiv-2510.17329».one_div_sub_cot_abs_le`,
  `Papers.«arxiv-2510.17329».abs_log_sin_div_le`,
  `Papers.«arxiv-2510.17329».intervalIntegrable_one_div_sin_sq_sub`,
  `Papers.«arxiv-2510.17329».integrableOn_one_div_sq`,
  `Papers.«arxiv-2510.17329».intervalIntegrable_two_log_sin_sub`,
  `Papers.«arxiv-2510.17329».integrableOn_two_log_div_sq`: boundary and improper integrability
  lemmas.
* `Papers.«arxiv-2510.17329».group4_tendsto`, `Papers.«arxiv-2510.17329».group5_tendsto`:
  asymptotic vanishing of the tail and Dirichlet-to-sinc error integrals.

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{uniform}`,
  Subsection 4.2 (`\ref{ellsum1}`--`\ref{ellasy}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Uniform Span and Trigonometric Kernel Estimates -/

/-- Uniform step-support width `2 (K + 1) + 1`. -/
noncomputable def uniformSpan (K : ℕ) : ℝ := 2 * ((K + 1 : ℕ) : ℝ) + 1

/-- Unfolding lemma for `uniformSpan`. -/
theorem uniformSpan_def (K : ℕ) : uniformSpan K = 2 * ((K + 1 : ℕ) : ℝ) + 1 := by rfl

/-- Positivity `0 < uniformSpan K`. -/
theorem uniformSpan_pos (K : ℕ) : 0 < uniformSpan K := by
  rw [uniformSpan_def]; positivity

/-- Divergence `uniformSpan K → ∞` as `K → ∞`. -/
theorem tendsto_uniformSpan : Tendsto uniformSpan atTop atTop :=
  ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
    zero_lt_two).atTop_add tendsto_const_nhds

/-- Sublinear logarithmic ratio `ln(uniformSpan K) / uniformSpan K → 0`. -/
theorem tendsto_log_uniformSpan_div :
    Tendsto (fun K : ℕ ↦ Real.log (uniformSpan K) / uniformSpan K) atTop (nhds 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_uniformSpan

/-- Normalized Dirichlet kernel quotient `sin q / (L sin (q / L))`. -/
noncomputable def uniformKernel (L q : ℝ) : ℝ := Real.sin q / (L * Real.sin (q / L))

/-- Unfolding lemma for `uniformKernel`. -/
theorem uniformKernel_def (L q : ℝ) :
    uniformKernel L q = Real.sin q / (L * Real.sin (q / L)) := by rfl

private lemma sin_le_sub_cube_add {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  let g1 : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hd1 : ∀ t : ℝ, HasDerivAt g1 (-t + t ^ 3 / 6 + Real.sin t) t := fun t ↦ by
    convert (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
      ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (Real.hasDerivAt_cos t) using 1; ring
  have hg1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g1 t := fun t ht ↦ by
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u _ ↦ (hd1 u).continuousAt.continuousWithinAt) (fun u _ ↦ (hd1 u).hasDerivWithinAt)
      fun u hu ↦ by linarith [Real.sin_ge_sub_cube (interior_subset hu)]
    simpa [g1] using hm (Set.mem_Ici.mpr le_rfl) ht ht
  have hd0 : ∀ t : ℝ, HasDerivAt g (g1 t) t := fun t ↦ by
    convert (((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
      ((hasDerivAt_pow 5 t).div_const 120)).fun_sub (Real.hasDerivAt_sin t) using 1
    dsimp [g1]; ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t _ ↦ (hd0 t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd0 t).hasDerivWithinAt)
    fun t ht ↦ hg1_nn t (interior_subset ht)
  have hgx : 0 ≤ g x := by simpa [g] using hm (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [g] at hgx; linarith

/-- Elementary bound `|ln(1 + x)| ≤ 2 |x|` for `|x| ≤ 1 / 2`. -/
theorem abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  have hpos : 0 < 1 + x := by linarith [neg_abs_le x]
  have hge : 1 / 2 ≤ 1 + x := by linarith [neg_abs_le x]
  have hup : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hlo : -Real.log (1 + x) ≤ 2 * |x| := by
    rw [← Real.log_inv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have h2 : (1 + x)⁻¹ - 1 = (-x) / (1 + x) := by field_simp [hpos.ne']; ring
    have h3 : (-x) / (1 + x) ≤ |x| / (1 / 2) :=
      div_le_div₀ (abs_nonneg x) (neg_le_abs x) (by norm_num) hge
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith [le_abs_self x, abs_nonneg x]⟩

private lemma abs_log_sub_log_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.log a), abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [abs_sub_comm (Real.log a), abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha0 hab)),
    abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab), ← Real.log_div hb0.ne' ha0.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have h2 : b / a - 1 = (b - a) / a := by field_simp [ha0.ne']
  have h3 := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by norm_num : (0 : ℝ) < 1 / 2) ha
  linarith

private lemma sin_div_ge_half {u : ℝ} (hu1 : 0 < u) (hu2 : u ≤ Real.pi / 2) :
    u / 2 ≤ Real.sin u := by
  have h1 := Real.mul_le_sin hu1.le hu2
  have hpi : 1 / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
  nlinarith

/-- Uniform bounds `0 ≤ (sin u)⁻² - u⁻² ≤ 2` on `(0, π / 2]`. -/
theorem one_div_sin_sq_sub_one_div_sq_bounds {u : ℝ} (hu1 : 0 < u) (hu2 : u ≤ Real.pi / 2) :
    0 ≤ 1 / Real.sin u ^ 2 - 1 / u ^ 2 ∧ 1 / Real.sin u ^ 2 - 1 / u ^ 2 ≤ 2 := by
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu1 (by linarith [Real.pi_pos])
  refine ⟨?_, ?_⟩
  · have hsq : Real.sin u ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hsin_pos.le (Real.sin_lt hu1).le 2
    linarith [one_div_le_one_div_of_le (sq_pos_of_pos hsin_pos) hsq]
  · have hdiff : 1 / Real.sin u ^ 2 - 1 / u ^ 2 =
        (u - Real.sin u) * (u + Real.sin u) / (u ^ 2 * Real.sin u ^ 2) := by
      field_simp [hu1.ne', hsin_pos.ne']; ring
    have hnum : (u - Real.sin u) * (u + Real.sin u) ≤ u ^ 4 / 3 := by
      have := mul_le_mul (show u - Real.sin u ≤ u ^ 3 / 6 by linarith [Real.sin_gt_sub_cube hu1])
        (show u + Real.sin u ≤ 2 * u by linarith [(Real.sin_lt hu1).le]) (by positivity)
        (by positivity)
      linarith
    have hden : u ^ 4 / 4 ≤ u ^ 2 * Real.sin u ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ u / 2) (sin_div_ge_half hu1 hu2) 2
      nlinarith [sq_nonneg u]
    have hu4 : 0 ≤ u ^ 4 := pow_nonneg hu1.le 4
    rw [hdiff, div_le_iff₀ (by positivity)]; linarith

/-- Bound `|u⁻¹ - cot u| ≤ u` on `(0, π / 2]`. -/
theorem one_div_sub_cot_abs_le {u : ℝ} (hu1 : 0 < u) (hu2 : u ≤ Real.pi / 2) :
    |1 / u - Real.cos u / Real.sin u| ≤ u := by
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu1 (by linarith [Real.pi_pos])
  have hsin_ge := sin_div_ge_half hu1 hu2
  have hcos_lo : 1 - Real.cos u ≤ u ^ 2 / 2 := by
    have h1 := Real.cos_two_mul (u / 2); have h2 := Real.sin_sq_add_cos_sq (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h1
    have h3 : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    nlinarith
  have hup : Real.sin u - u * Real.cos u ≤ u ^ 3 / 2 := by
    have := (Real.sin_lt hu1).le; nlinarith
  have hlo : -(u ^ 3 / 2) ≤ Real.sin u - u * Real.cos u := by
    have := Real.sin_gt_sub_cube hu1; have := Real.cos_le_one u
    have := pow_nonneg hu1.le 3; nlinarith
  have heq : 1 / u - Real.cos u / Real.sin u = (Real.sin u - u * Real.cos u) / (u * Real.sin u) :=
    by field_simp [hu1.ne', hsin_pos.ne']
  rw [heq, abs_div, abs_of_pos (mul_pos hu1 hsin_pos), div_le_iff₀ (mul_pos hu1 hsin_pos)]
  have := abs_le.mpr ⟨hlo, hup⟩; nlinarith

/-- Quadratic bound `|ln(sin u / u)| ≤ u^2 / 3` on `(0, π / 2]`. -/
theorem abs_log_sin_div_le {u : ℝ} (hu1 : 0 < u) (hu2 : u ≤ Real.pi / 2) :
    |Real.log (Real.sin u / u)| ≤ u ^ 2 / 3 := by
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu1 (by linarith [Real.pi_pos])
  have hlog_np : Real.log (Real.sin u / u) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hu1).mpr (Real.sin_lt hu1).le)
  rw [abs_of_nonpos hlog_np, ← Real.log_inv, inv_div]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu1 hsin_pos)
  have h2 : u / Real.sin u - 1 = (u - Real.sin u) / Real.sin u := by field_simp [hsin_pos.ne']
  have hdiv := div_le_div₀ (by positivity)
    (show u - Real.sin u ≤ u ^ 3 / 6 by linarith [Real.sin_gt_sub_cube hu1])
    (by positivity) (sin_div_ge_half hu1 hu2)
  have heq : (u ^ 3 / 6) / (u / 2) = u ^ 2 / 3 := by field_simp [hu1.ne']; ring
  linarith

private lemma mul_sin_div_bounds {L q : ℝ} (hL : 0 < L) (hq0 : 0 ≤ q) (hq : q ≤ L * Real.pi / 2) :
    (1 / 2 : ℝ) * q ≤ L * Real.sin (q / L) ∧ L * Real.sin (q / L) ≤ q := by
  have h1 := Real.mul_le_sin (div_nonneg hq0 hL.le) ((div_le_iff₀ hL).mpr (by linarith))
  have h2 : (2 / Real.pi) * q ≤ L * Real.sin (q / L) := by
    calc (2 / Real.pi) * q = L * ((2 / Real.pi) * (q / L)) := by field_simp [hL.ne']
      _ ≤ L * Real.sin (q / L) := mul_le_mul_of_nonneg_left h1 hL.le
  have hpi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
  have hub : L * Real.sin (q / L) ≤ q := by
    rcases eq_or_lt_of_le hq0 with rfl | hqp
    · simp
    · exact (mul_le_mul_of_nonneg_left (Real.sin_lt (div_pos hqp hL)).le hL.le).trans
        (mul_div_cancel₀ q hL.ne').le
  exact ⟨by nlinarith, hub⟩

/-- Decay bound `|uniformKernel L q| ≤ 2 / q` for `0 < q ≤ L π / 2`. -/
theorem abs_uniformKernel_le_two_div {L q : ℝ} (hL : 0 < L) (hq0 : 0 < q)
    (hq : q ≤ L * Real.pi / 2) : |uniformKernel L q| ≤ 2 / q := by
  have hden := (mul_sin_div_bounds hL hq0.le hq).1
  rw [uniformKernel_def, abs_div, abs_of_pos (show 0 < L * Real.sin (q / L) by linarith)]
  exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one q) (by positivity) hden).trans
    (by field_simp [hq0.ne']; norm_num)

private lemma abs_uniformKernel_sub_sinc_le {L q : ℝ} (hL : 0 < L) (hq0 : 0 < q)
    (hq : q ≤ L * Real.pi / 2) : |uniformKernel L q - Real.sinc q| ≤ q / (3 * L ^ 2) := by
  have hden := mul_sin_div_bounds hL hq0.le hq
  have hden_pos : 0 < L * Real.sin (q / L) := by linarith
  have hdiff : uniformKernel L q - Real.sinc q =
      Real.sin q * (q - L * Real.sin (q / L)) / (q * (L * Real.sin (q / L))) := by
    rw [uniformKernel_def, Real.sinc_of_ne_zero hq0.ne', div_sub_div _ _ hden_pos.ne' hq0.ne']; ring
  have hsin_lb : q - q ^ 3 / (6 * L ^ 2) ≤ L * Real.sin (q / L) := by
    calc q - q ^ 3 / (6 * L ^ 2) = L * (q / L - (q / L) ^ 3 / 6) := by field_simp [hL.ne']
      _ ≤ L * Real.sin (q / L) :=
          mul_le_mul_of_nonneg_left (Real.sin_gt_sub_cube (div_pos hq0 hL)).le hL.le
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hden.2), abs_of_pos hq0,
    abs_of_pos hden_pos]
  calc |Real.sin q| * (q - L * Real.sin (q / L)) / (q * (L * Real.sin (q / L)))
      ≤ (1 * (q ^ 3 / (6 * L ^ 2))) / (q * ((1 / 2 : ℝ) * q)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul (Real.abs_sin_le_one q) (by linarith) (by linarith) zero_le_one)
          (by positivity) (mul_le_mul_of_nonneg_left hden.1 hq0.le)
    _ = q / (3 * L ^ 2) := by field_simp [hq0.ne', hL.ne']; ring

/-- Improper fundamental theorem of calculus on `(0, b]` via right-hand limit at `0`. -/
theorem integral_Ioc_zero_eq_sub_of_tendsto {f H : ℝ → ℝ} {b m : ℝ} (hb : 0 < b)
    (hf_int : IntervalIntegrable f volume 0 b)
    (hf_cont : ∀ ε ∈ Set.Ioc 0 b, ContinuousOn f (Set.Icc ε b))
    (hderiv : ∀ u ∈ Set.Ioc 0 b, HasDerivAt H (f u) u)
    (hH : Tendsto H (nhdsWithin 0 (Set.Ioi 0)) (nhds m)) :
    ∫ u in (0 : ℝ)..b, f u = H b - m := by
  have hprim := (intervalIntegral.continuousOn_primitive_interval' hf_int
    Set.right_mem_uIcc).continuousWithinAt (x := 0) Set.left_mem_uIcc
  have hmem : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ Set.uIcc 0 b := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hb), self_mem_nhdsWithin] with x h2 h1
    rw [Set.uIcc_of_le hb.le]; exact ⟨h1.le, h2.le⟩
  have hlhs : Tendsto (fun ε : ℝ ↦ ∫ u in ε..b, f u) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ u in (0 : ℝ)..b, f u)) := by
    have h2 := (hprim.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) hmem)).neg
    rw [intervalIntegral.integral_symm 0 b, neg_neg] at h2
    exact h2.congr fun ε ↦ (intervalIntegral.integral_symm b ε).symm
  have hint_eps : ∀ ε ∈ Set.Ioc (0 : ℝ) b, ∫ u in ε..b, f u = H b - H ε := fun ε hε ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ hderiv u (by
      rw [Set.uIcc_of_le hε.2] at hu; exact ⟨lt_of_lt_of_le hε.1 hu.1, hu.2⟩))
      ((Set.uIcc_of_le hε.2 ▸ hf_cont ε hε).intervalIntegrable)
  exact tendsto_nhds_unique (hlhs.congr' (by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hb), self_mem_nhdsWithin] with ε h2 h1
    exact hint_eps ε ⟨h1, h2.le⟩)) (tendsto_const_nhds.sub hH)

/-- Interval integrability of `(sin u)⁻² - u⁻²` on `[0, π / 2]`. -/
theorem intervalIntegrable_one_div_sin_sq_sub :
    IntervalIntegrable (fun u : ℝ ↦ 1 / Real.sin u ^ 2 - 1 / u ^ 2) volume 0 (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  refine (integrableOn_const (C := (2 : ℝ)) (hs := by simp)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  obtain ⟨h0, h2⟩ := one_div_sin_sq_sub_one_div_sq_bounds hu.1 hu.2
  rwa [Real.norm_eq_abs, abs_of_nonneg h0]

/-- Tail integrability of `u⁻²` on `(π / 2, ∞)`. -/
theorem integrableOn_one_div_sq :
    IntegrableOn (fun u : ℝ ↦ 1 / u ^ 2) (Set.Ioi (Real.pi / 2)) := by
  have hpi2 : 0 < Real.pi / 2 := by positivity
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hpi2).congr_fun
    (fun u hu ↦ ?_) measurableSet_Ioi
  rw [one_div, ← Real.rpow_natCast u 2, ← Real.rpow_neg (lt_trans hpi2 hu).le]; norm_num

/-- Interval integrability of `2 ln(sin u) / sin² u - 2 ln u / u²` on `[0, π / 2]`. -/
theorem intervalIntegrable_two_log_sin_sub :
    IntervalIntegrable (fun u : ℝ ↦ 2 * Real.log (Real.sin u) / Real.sin u ^ 2 -
      2 * Real.log u / u ^ 2) volume 0 (Real.pi / 2) := by
  have hpi2 : 0 < Real.pi / 2 := by positivity
  have hlog : IntegrableOn (fun u : ℝ ↦ |Real.log u|) (Set.Ioc 0 (Real.pi / 2)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2.le]
    exact (intervalIntegral.intervalIntegrable_log' (a := 0) (b := Real.pi / 2)).abs
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi2.le]
  refine ((hlog.const_mul 4).add (integrableOn_const (C := (8 / 3 : ℝ)) (hs := by simp))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hsp : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [Real.pi_pos, hu.2])
  have hsplit : 2 * Real.log (Real.sin u) / Real.sin u ^ 2 - 2 * Real.log u / u ^ 2 =
      2 * (1 / Real.sin u ^ 2 - 1 / u ^ 2) * Real.log u +
        2 * Real.log (Real.sin u / u) / Real.sin u ^ 2 := by
    rw [Real.log_div hsp.ne' hu.1.ne']; ring
  obtain ⟨h0, h2⟩ := one_div_sin_sq_sub_one_div_sq_bounds hu.1 hu.2
  have ht1 : |2 * (1 / Real.sin u ^ 2 - 1 / u ^ 2) * Real.log u| ≤ 4 * |Real.log u| := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg h0]
    nlinarith [abs_nonneg (Real.log u)]
  have hsq : u ^ 2 / 4 ≤ Real.sin u ^ 2 := by
    have := pow_le_pow_left₀ (div_nonneg hu.1.le zero_le_two) (sin_div_ge_half hu.1 hu.2) 2
    linarith
  have ht2 : |2 * Real.log (Real.sin u / u) / Real.sin u ^ 2| ≤ 8 / 3 := by
    rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (sq_pos_of_pos hsp),
      div_le_iff₀ (sq_pos_of_pos hsp)]
    nlinarith [abs_log_sin_div_le hu.1 hu.2]
  rw [Real.norm_eq_abs, hsplit]; dsimp only [Pi.add_apply]
  linarith [abs_add_le (2 * (1 / Real.sin u ^ 2 - 1 / u ^ 2) * Real.log u)
    (2 * Real.log (Real.sin u / u) / Real.sin u ^ 2)]

/-- Tail integrability of `2 ln u / u²` on `(π / 2, ∞)`. -/
theorem integrableOn_two_log_div_sq :
    IntegrableOn (fun u : ℝ ↦ 2 * Real.log u / u ^ 2) (Set.Ioi (Real.pi / 2)) := by
  have hpi2 : 0 < Real.pi / 2 := by positivity
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hpi2).const_mul 4).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu_pos : 0 < u := lt_trans hpi2 hu
  have hlog_nn : 0 ≤ Real.log u :=
    Real.log_nonneg (by linarith [Real.pi_gt_three, Set.mem_Ioi.mp hu])
  have hlog_le : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by
    linarith [Real.log_le_rpow_div hu_pos.le (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two hlog_nn) (sq_nonneg u))]
  calc 2 * Real.log u / u ^ 2 ≤ 2 * (2 * u ^ (1 / 2 : ℝ)) / u ^ 2 := by gcongr
    _ = 4 * (u ^ (1 / 2 : ℝ) * u ^ (-2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast u 2, ← Real.rpow_neg hu_pos.le]; norm_num; ring
    _ = 4 * u ^ (-3 / 2 : ℝ) := by rw [← Real.rpow_add hu_pos]; norm_num

private lemma uKer_Ioc_four_num_le {L q : ℝ} (hL : 100 ≤ L) (hq0 : 0 < q) (hq4 : q ≤ 4) :
    |(1 - 1 / L ^ 2) * (1 - Real.sinc q) - (1 - uniformKernel L q)| ≤
      (2 / 15 : ℝ) * q ^ 4 / L ^ 2 := by
  have hL_pos : 0 < L := by linarith
  have hpi : q ≤ L * Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  have hden := mul_sin_div_bounds hL_pos hq0.le hpi
  have hS_pos : 0 < L * Real.sin (q / L) := by linarith
  have hsin_ne : Real.sin (q / L) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hS_pos; linarith
  have hN_id : ((1 - 1 / L ^ 2) * (1 - Real.sinc q) - (1 - uniformKernel L q)) *
      (q * L ^ 2 * (L * Real.sin (q / L))) =
      ((q ^ 3 / 6) * Real.sin q - q * (q - Real.sin q)) +
        L ^ 3 * Real.sin q * ((q / L - Real.sin (q / L)) - (q / L) ^ 3 / 6) +
        L * (q / L - Real.sin (q / L)) * (q - Real.sin q) := by
    rw [Real.sinc_of_ne_zero hq0.ne', uniformKernel_def]
    field_simp [hq0.ne', hL_pos.ne', hsin_ne]; ring
  have hsin_gt := Real.sin_gt_sub_cube hq0
  have hsin_cube := sin_le_sub_cube_add hq0.le
  have hq6 : 0 ≤ q ^ 6 := pow_nonneg hq0.le 6
  have ht1 : |(q ^ 3 / 6) * Real.sin q - q * (q - Real.sin q)| ≤ q ^ 6 / 36 := by
    have hu : (q ^ 3 / 6) * Real.sin q ≤ q ^ 4 / 6 := by
      have := (Real.sin_lt hq0).le; nlinarith [pow_nonneg hq0.le 3]
    have hl : q ^ 4 / 6 - q ^ 6 / 36 ≤ (q ^ 3 / 6) * Real.sin q := by
      nlinarith [pow_nonneg hq0.le 3]
    have hq_lo : q ^ 4 / 6 - q ^ 6 / 120 ≤ q * (q - Real.sin q) := by nlinarith
    have hq_hi : q * (q - Real.sin q) ≤ q ^ 4 / 6 := by nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hu_pos : 0 < q / L := div_pos hq0 hL_pos
  have ht2 : |L ^ 3 * Real.sin q * ((q / L - Real.sin (q / L)) - (q / L) ^ 3 / 6)| ≤
      q ^ 6 / 120 := by
    have hu5 : 0 ≤ (q / L) ^ 5 := pow_nonneg hu_pos.le 5
    have herr : |(q / L - Real.sin (q / L)) - (q / L) ^ 3 / 6| ≤ (q / L) ^ 5 / 120 :=
      abs_le.mpr ⟨by linarith [sin_le_sub_cube_add hu_pos.le],
        by linarith [Real.sin_gt_sub_cube hu_pos]⟩
    have hsin_abs : |Real.sin q| ≤ q := Real.abs_sin_le_abs.trans_eq (abs_of_pos hq0)
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hL_pos 3)]
    calc L ^ 3 * |Real.sin q| * |(q / L - Real.sin (q / L)) - (q / L) ^ 3 / 6|
        ≤ L ^ 3 * q * ((q / L) ^ 5 / 120) := by gcongr
      _ = q ^ 6 / (120 * L ^ 2) := by field_simp [hL_pos.ne']
      _ ≤ q ^ 6 / 120 := div_le_div_of_nonneg_left hq6 (by norm_num) (by nlinarith)
  have ht3 : |L * (q / L - Real.sin (q / L)) * (q - Real.sin q)| ≤ q ^ 6 / 36 := by
    have h1 : 0 ≤ q / L - Real.sin (q / L) := sub_nonneg.mpr (Real.sin_lt hu_pos).le
    have h2 : 0 ≤ q - Real.sin q := sub_nonneg.mpr (Real.sin_lt hq0).le
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hL_pos.le h1) h2)]
    calc L * (q / L - Real.sin (q / L)) * (q - Real.sin q)
        ≤ L * ((q / L) ^ 3 / 6) * (q ^ 3 / 6) := by
          gcongr <;> linarith [Real.sin_gt_sub_cube hu_pos, hsin_gt]
      _ = q ^ 6 / (36 * L ^ 2) := by field_simp [hL_pos.ne']; ring
      _ ≤ q ^ 6 / 36 := div_le_div_of_nonneg_left hq6 (by norm_num) (by nlinarith)
  have hden_pos : 0 < q * L ^ 2 * (L * Real.sin (q / L)) := by positivity
  have hnum_abs : |(1 - 1 / L ^ 2) * (1 - Real.sinc q) - (1 - uniformKernel L q)| *
      (q * L ^ 2 * (L * Real.sin (q / L))) ≤ q ^ 6 / 15 := by
    rw [← abs_of_pos hden_pos, ← abs_mul, hN_id]
    have htri1 := abs_add_le (((q ^ 3 / 6) * Real.sin q - q * (q - Real.sin q)) +
        L ^ 3 * Real.sin q * ((q / L - Real.sin (q / L)) - (q / L) ^ 3 / 6))
      (L * (q / L - Real.sin (q / L)) * (q - Real.sin q))
    have htri2 := abs_add_le ((q ^ 3 / 6) * Real.sin q - q * (q - Real.sin q))
      (L ^ 3 * Real.sin q * ((q / L - Real.sin (q / L)) - (q / L) ^ 3 / 6))
    linarith
  have hden_ge : (1 / 2 : ℝ) * q ^ 2 * L ^ 2 ≤ q * L ^ 2 * (L * Real.sin (q / L)) := by
    nlinarith [mul_pos hq0 (sq_pos_of_pos hL_pos), hden.1]
  rw [le_div_iff₀ (by positivity)]
  calc |(1 - 1 / L ^ 2) * (1 - Real.sinc q) - (1 - uniformKernel L q)| * L ^ 2
      = |(1 - 1 / L ^ 2) * (1 - Real.sinc q) - (1 - uniformKernel L q)| *
          ((1 / 2 : ℝ) * q ^ 2 * L ^ 2) / ((1 / 2 : ℝ) * q ^ 2) := by field_simp [hq0.ne']
    _ ≤ |(1 - 1 / L ^ 2) * (1 - Real.sinc q) - (1 - uniformKernel L q)| *
          (q * L ^ 2 * (L * Real.sin (q / L))) / ((1 / 2 : ℝ) * q ^ 2) := by gcongr
    _ ≤ (q ^ 6 / 15) / ((1 / 2 : ℝ) * q ^ 2) := by gcongr
    _ = 2 / 15 * q ^ 4 := by field_simp [hq0.ne']

private lemma uKer_Ioc_four_bounds {L q : ℝ} (hL : 100 ≤ L) (hq0 : 0 < q) (hq4 : q ≤ 4) :
    q ^ 2 / 200 ≤ 1 - uniformKernel L q ∧ 1 - uniformKernel L q ≤ 3 ∧
      |(1 / q ^ 2) * Real.log ((1 - 1 / L ^ 2) * (1 - Real.sinc q) / (1 - uniformKernel L q))| ≤
        60 / L ^ 2 := by
  have hL_pos : 0 < L := by linarith
  have hpi : q ≤ L * Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  have hsinc_lb : q ^ 2 / 48 ≤ 1 - Real.sinc q := by
    rw [Real.sinc_of_ne_zero hq0.ne']
    rcases le_or_gt q (3 / 2) with hq1 | hq1
    · have h5 : q ^ 5 ≤ 9 / 4 * q ^ 3 := by
        have h2 : q ^ 2 ≤ 9 / 4 := by nlinarith
        nlinarith [pow_nonneg hq0.le 3]
      have hsub : Real.sin q ≤ q - q ^ 3 / 8 := by
        linarith [sin_le_sub_cube_add hq0.le, pow_nonneg hq0.le 3]
      have hdiv : Real.sin q / q ≤ 1 - q ^ 2 / 8 := by
        rw [div_le_iff₀ hq0]; linarith
      nlinarith [sq_nonneg q]
    · have hdiv : |Real.sin q / q| ≤ 2 / 3 := by
        rw [abs_div, abs_of_pos hq0]
        exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one q) (by norm_num) hq1.le).trans
          (by norm_num)
      nlinarith [le_abs_self (Real.sin q / q), show q ^ 2 ≤ 16 by nlinarith]
  have hden := mul_sin_div_bounds hL_pos hq0.le hpi
  have hS_pos : 0 < L * Real.sin (q / L) := by linarith
  have hN_le := uKer_Ioc_four_num_le hL hq0 hq4
  have h1mL : (99 / 100 : ℝ) ≤ 1 - 1 / L ^ 2 := by
    have : 1 / L ^ 2 ≤ 1 / 10000 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have hN_q2 : |(1 - 1 / L ^ 2) * (1 - Real.sinc q) - (1 - uniformKernel L q)| ≤ q ^ 2 / 4000 := by
    have hq2 : q ^ 2 ≤ 16 := by nlinarith
    have hq4_le : q ^ 4 ≤ 16 * q ^ 2 := by nlinarith [show q ^ 4 = q ^ 2 * q ^ 2 by ring]
    have h1 : (2 / 15 : ℝ) * q ^ 4 / L ^ 2 ≤ (2 / 15 : ℝ) * (16 * q ^ 2) / 10000 :=
      div_le_div₀ (by positivity) (by nlinarith) (by norm_num) (by nlinarith)
    linarith
  have hlb : q ^ 2 / 200 ≤ 1 - uniformKernel L q := by
    have h1 := le_abs_self ((1 - 1 / L ^ 2) * (1 - Real.sinc q) - (1 - uniformKernel L q))
    have h2 : (99 / 100 : ℝ) * (q ^ 2 / 48) ≤ (1 - 1 / L ^ 2) * (1 - Real.sinc q) :=
      mul_le_mul h1mL hsinc_lb (by positivity) (by linarith)
    linarith
  have hub : 1 - uniformKernel L q ≤ 3 := by
    rcases le_or_gt q 1 with hq1 | hq1
    · have hu_nn : 0 ≤ uniformKernel L q := by
        rw [uniformKernel_def]
        exact div_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi hq0.le (by linarith [Real.pi_gt_three])) hS_pos.le
      linarith
    · have habs := abs_uniformKernel_le_two_div hL_pos hq0 hpi
      have h2q : 2 / q ≤ 2 := (div_le_iff₀ hq0).mpr (by linarith)
      linarith [neg_le_abs (uniformKernel L q)]
  have hker_pos : 0 < 1 - uniformKernel L q := lt_of_lt_of_le (by positivity) hlb
  have hrat_diff : |(1 - 1 / L ^ 2) * (1 - Real.sinc q) / (1 - uniformKernel L q) - 1| ≤
      30 * q ^ 2 / L ^ 2 := by
    rw [show (1 - 1 / L ^ 2) * (1 - Real.sinc q) / (1 - uniformKernel L q) - 1 =
        ((1 - 1 / L ^ 2) * (1 - Real.sinc q) - (1 - uniformKernel L q)) / (1 - uniformKernel L q) by
      field_simp [hker_pos.ne'], abs_div, abs_of_pos hker_pos]
    calc |(1 - 1 / L ^ 2) * (1 - Real.sinc q) - (1 - uniformKernel L q)| / (1 - uniformKernel L q)
        ≤ ((2 / 15 : ℝ) * q ^ 4 / L ^ 2) / (q ^ 2 / 200) :=
          div_le_div₀ (by positivity) hN_le (by positivity) hlb
      _ = (80 / 3 : ℝ) * q ^ 2 / L ^ 2 := by field_simp [hq0.ne']; ring
      _ ≤ 30 * q ^ 2 / L ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hhalf : |(1 - 1 / L ^ 2) * (1 - Real.sinc q) / (1 - uniformKernel L q) - 1| ≤ 1 / 2 := by
    have h1 : 30 * q ^ 2 / L ^ 2 ≤ 30 * 16 / 10000 :=
      div_le_div₀ (by positivity) (by nlinarith) (by norm_num) (by nlinarith)
    linarith
  have hlog := abs_log_one_add_le hhalf
  rw [add_sub_cancel] at hlog
  refine ⟨hlb, hub, ?_⟩
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / q ^ 2)]
  calc (1 / q ^ 2) * |Real.log ((1 - 1 / L ^ 2) * (1 - Real.sinc q) / (1 - uniformKernel L q))|
      ≤ (1 / q ^ 2) * (2 * (30 * q ^ 2 / L ^ 2)) := by
        gcongr; exact hlog.trans (mul_le_mul_of_nonneg_left hrat_diff zero_le_two)
    _ = 60 / L ^ 2 := by field_simp [hq0.ne']; ring

/-- Strict positivity `0 < 1 - uniformKernel L q` for `100 ≤ L` and `0 < q ≤ L π / 2`. -/
theorem one_sub_uniformKernel_pos {L q : ℝ} (hL : 100 ≤ L) (hq0 : 0 < q)
    (hqT : q ≤ L * Real.pi / 2) : 0 < 1 - uniformKernel L q := by
  rcases le_or_gt q 4 with hq4 | hq4
  · exact lt_of_lt_of_le (by positivity) (uKer_Ioc_four_bounds hL hq0 hq4).1
  · have habs := abs_uniformKernel_le_two_div (by linarith) hq0 hqT
    have h2q : 2 / q ≤ 1 / 2 := (div_le_iff₀ hq0).mpr (by linarith)
    linarith [le_abs_self (uniformKernel L q)]

/-- Logarithmic bound on `1 - uniformKernel L q` over `(0, 4]`. -/
theorem abs_log_one_sub_uniformKernel_Ioc_four {L q : ℝ} (hL : 100 ≤ L) (hq0 : 0 < q)
    (hq4 : q ≤ 4) :
    |Real.log (1 - uniformKernel L q)| ≤ 2 * |Real.log q| + Real.log 200 + Real.log 3 := by
  obtain ⟨hlb, hub, _⟩ := uKer_Ioc_four_bounds hL hq0 hq4
  have hge := Real.log_le_log (by positivity : 0 < q ^ 2 / 200) hlb
  rw [Real.log_div (sq_pos_of_ne_zero hq0.ne').ne' (by norm_num), Real.log_pow] at hge
  push_cast at hge
  have hle := Real.log_le_log (lt_of_lt_of_le (by positivity) hlb) hub
  have hl200 : 0 ≤ Real.log 200 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log q)], by linarith [abs_nonneg (Real.log q)]⟩

/-- Interval integrability of `ln(1 - uniformKernel L q)` on `[0, L π / 2]`. -/
theorem intervalIntegrable_log_uniformKernel {L : ℝ} (hL : 100 ≤ L) :
    IntervalIntegrable (fun q : ℝ ↦ Real.log (1 - uniformKernel L q))
      volume 0 (L * Real.pi / 2) := by
  have hT : 4 ≤ L * Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  have h04 : IntervalIntegrable (fun q : ℝ ↦ Real.log (1 - uniformKernel L q)) volume 0 4 := by
    have hdom : IntervalIntegrable (fun q : ℝ ↦ 2 * |Real.log q| + Real.log 200 + Real.log 3)
        volume 0 4 :=
      (((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 4)).abs.const_mul 2).add
        intervalIntegrable_const).add intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hdom ⊢
    refine hdom.mono' (Measurable.aestronglyMeasurable (by simp only [uniformKernel_def]; fun_prop))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    exact abs_log_one_sub_uniformKernel_Ioc_four hL hq.1 hq.2
  have h4T : IntervalIntegrable (fun q : ℝ ↦ Real.log (1 - uniformKernel L q)) volume 4
      (L * Real.pi / 2) := by
    simp only [uniformKernel_def]
    refine ContinuousOn.intervalIntegrable_of_Icc hT (Real.continuousOn_log.comp
      (continuousOn_const.sub (ContinuousOn.div Real.continuous_sin.continuousOn
        (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).continuousOn
        fun q hq ↦ (mul_sin_div_bounds (by linarith) (by linarith [hq.1]) hq.2).1 |>
          fun h ↦ by linarith [hq.1]))
      fun q hq ↦ by
        rw [← uniformKernel_def]
        exact (one_sub_uniformKernel_pos hL (by linarith [hq.1]) hq.2).ne')
  exact h04.trans h4T

/-- Vanishing of the outer tail integral `∫_{π/2}^∞ u⁻² ln(L u / (L u - sin(L u))) du → 0`. -/
theorem group4_tendsto :
    Tendsto (fun K : ℕ ↦
      ∫ u in Set.Ioi (Real.pi / 2),
        (1 / u ^ 2) *
          Real.log (uniformSpan K * u / (uniformSpan K * u - Real.sin (uniformSpan K * u))))
      atTop (nhds 0) ∧
      ∀ K : ℕ, IntegrableOn (fun u : ℝ ↦
        (1 / u ^ 2) *
          Real.log (uniformSpan K * u / (uniformSpan K * u - Real.sin (uniformSpan K * u))))
        (Set.Ioi (Real.pi / 2)) := by
  have hpi2 : 0 < Real.pi / 2 := by positivity
  have hu3_int : IntegrableOn (fun u : ℝ ↦ u ^ (-3 : ℝ)) (Set.Ioi (Real.pi / 2)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hpi2
  have hbound : ∀ K : ℕ, ∀ u ∈ Set.Ioi (Real.pi / 2),
      ‖(1 / u ^ 2) *
          Real.log (uniformSpan K * u / (uniformSpan K * u - Real.sin (uniformSpan K * u)))‖ ≤
        (2 / uniformSpan K) * u ^ (-3 : ℝ) := fun K u hu ↦ by
    have hLK : 3 ≤ uniformSpan K := by
      rw [uniformSpan_def]; exact_mod_cast (by omega : 3 ≤ 2 * (K + 1) + 1)
    have hu_pos : 0 < u := lt_trans hpi2 hu
    have hLu4 : 4 < uniformSpan K * u := by have := Set.mem_Ioi.mp hu; nlinarith [Real.pi_gt_three]
    have hLu_pos : 0 < uniformSpan K * u := by linarith
    have hsub_pos : 0 < uniformSpan K * u - Real.sin (uniformSpan K * u) := by
      linarith [Real.abs_sin_le_one (uniformSpan K * u),
        le_abs_self (Real.sin (uniformSpan K * u))]
    have hlog_eq : Real.log (uniformSpan K * u /
          (uniformSpan K * u - Real.sin (uniformSpan K * u))) =
        -Real.log (1 - Real.sin (uniformSpan K * u) / (uniformSpan K * u)) := by
      rw [show uniformSpan K * u / (uniformSpan K * u - Real.sin (uniformSpan K * u)) =
        (1 - Real.sin (uniformSpan K * u) / (uniformSpan K * u))⁻¹ by
          field_simp [hLu_pos.ne', hsub_pos.ne'],
        Real.log_inv]
    have hdiv : |Real.sin (uniformSpan K * u) / (uniformSpan K * u)| ≤
        1 / (uniformSpan K * u) := by
      rw [abs_div, abs_of_pos hLu_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hLu_pos.le
    have hlog_le := abs_log_one_add_le (x := -(Real.sin (uniformSpan K * u) / (uniformSpan K * u)))
      (by rw [abs_neg]; exact hdiv.trans ((div_le_iff₀ hLu_pos).mpr (by linarith)))
    rw [← sub_eq_add_neg, abs_neg] at hlog_le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / u ^ 2), hlog_eq, abs_neg]
    calc (1 / u ^ 2) * |Real.log (1 - Real.sin (uniformSpan K * u) / (uniformSpan K * u))|
        ≤ (1 / u ^ 2) * (2 * (1 / (uniformSpan K * u))) := by gcongr; linarith
      _ = (2 / uniformSpan K) * u ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
            Real.rpow_natCast]
          field_simp [hLu_pos.ne', hu_pos.ne']
  have hint : ∀ K : ℕ, IntegrableOn (fun u : ℝ ↦
      (1 / u ^ 2) *
        Real.log (uniformSpan K * u / (uniformSpan K * u - Real.sin (uniformSpan K * u))))
      (Set.Ioi (Real.pi / 2)) := fun K ↦
    (hu3_int.const_mul (2 / uniformSpan K)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hbound K u hu)
  have htend : Tendsto
      (fun K : ℕ ↦ (2 / uniformSpan K) * ∫ u in Set.Ioi (Real.pi / 2), u ^ (-3 : ℝ))
      atTop (nhds 0) := by
    have h0 := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_uniformSpan).mul_const
      (∫ u in Set.Ioi (Real.pi / 2), u ^ (-3 : ℝ))
    simpa only [zero_mul] using h0
  refine ⟨squeeze_zero_norm' ?_ htend, hint⟩
  filter_upwards with K
  calc ‖∫ u in Set.Ioi (Real.pi / 2),
        (1 / u ^ 2) *
          Real.log (uniformSpan K * u / (uniformSpan K * u - Real.sin (uniformSpan K * u)))‖
      ≤ ∫ u in Set.Ioi (Real.pi / 2), ‖(1 / u ^ 2) *
          Real.log (uniformSpan K * u / (uniformSpan K * u -
            Real.sin (uniformSpan K * u)))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Ioi (Real.pi / 2), (2 / uniformSpan K) * u ^ (-3 : ℝ) :=
        setIntegral_mono_on (hint K).norm (hu3_int.const_mul _) measurableSet_Ioi
          fun u hu ↦ hbound K u hu
    _ = (2 / uniformSpan K) * ∫ u in Set.Ioi (Real.pi / 2), u ^ (-3 : ℝ) := integral_const_mul _ _

/-- Asymptotic vanishing of the rescaled Dirichlet-kernel-to-sinc logarithmic error integral. -/
theorem group5_tendsto :
    Tendsto (fun K : ℕ ↦
      uniformSpan K * ∫ q in (0 : ℝ)..(uniformSpan K * Real.pi / 2), (1 / q ^ 2) *
        Real.log ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc q) /
          (1 - uniformKernel (uniformSpan K) q)))
      atTop (nhds 0) ∧
      ∀ᶠ K : ℕ in atTop, IntervalIntegrable (fun q ↦ (1 / q ^ 2) *
        Real.log ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc q) /
          (1 - uniformKernel (uniformSpan K) q)))
        volume 0 (uniformSpan K * Real.pi / 2) := by
  have hL100 : ∀ᶠ K : ℕ in atTop, 100 ≤ uniformSpan K := tendsto_uniformSpan.eventually_ge_atTop 100
  let h : ℕ → ℝ → ℝ := fun K q ↦ (1 / q ^ 2) *
    Real.log ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc q) /
      (1 - uniformKernel (uniformSpan K) q))
  have hint04 : ∀ K : ℕ, 100 ≤ uniformSpan K → IntervalIntegrable (h K) volume 0 4 :=
    fun K hLK ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      refine (integrableOn_const (C := 60 / uniformSpan K ^ 2) (hs := by simp)).mono'
        (Measurable.aestronglyMeasurable (by simp only [h, uniformKernel_def]; fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      rw [Real.norm_eq_abs]; exact (uKer_Ioc_four_bounds hLK hq.1 hq.2).2.2
  have htail_bd : ∀ K : ℕ, 100 ≤ uniformSpan K →
      ∀ q ∈ Set.Icc 4 (uniformSpan K * Real.pi / 2),
      |h K q| ≤ (2 / uniformSpan K ^ 2) * (1 / q + 2 / q ^ 2) := fun K hLK q hq ↦ by
    have hL_pos := uniformSpan_pos K
    have hq_pos : 0 < q := by linarith [hq.1]
    have hsinc_abs : |Real.sinc q| ≤ 1 / q := by
      rw [Real.sinc_of_ne_zero hq_pos.ne', abs_div, abs_of_pos hq_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one q) hq_pos.le
    have h1q : 1 / q ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq.1
    have h1ms_lo : 3 / 4 ≤ 1 - Real.sinc q := by linarith [le_abs_self (Real.sinc q)]
    have h1ms_hi : 1 - Real.sinc q ≤ 5 / 4 := by linarith [neg_abs_le (Real.sinc q)]
    have h1mL : 99 / 100 ≤ 1 - 1 / uniformSpan K ^ 2 := by
      have : 1 / uniformSpan K ^ 2 ≤ 1 / 10000 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    have ha_ge : (1 / 2 : ℝ) ≤ (1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc q) := by nlinarith
    have h2q : 2 / q ≤ 1 / 2 := (div_le_iff₀ hq_pos).mpr (by linarith [hq.1])
    have hb_ge : (1 / 2 : ℝ) ≤ 1 - uniformKernel (uniformSpan K) q := by
      linarith [le_abs_self (uniformKernel (uniformSpan K) q),
        abs_uniformKernel_le_two_div hL_pos hq_pos hq.2]
    have hlog := abs_log_sub_log_le ha_ge hb_ge
    rw [← Real.log_div (by linarith) (by linarith)] at hlog
    have hdiff : |(1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc q) -
        (1 - uniformKernel (uniformSpan K) q)| ≤
        q / (3 * uniformSpan K ^ 2) + 2 / uniformSpan K ^ 2 := by
      rw [show (1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc q) -
          (1 - uniformKernel (uniformSpan K) q) =
          (uniformKernel (uniformSpan K) q - Real.sinc q) -
          (1 / uniformSpan K ^ 2) * (1 - Real.sinc q) by ring]
      have h1 := abs_uniformKernel_sub_sinc_le hL_pos hq_pos hq.2
      have h2 : |(1 / uniformSpan K ^ 2) * (1 - Real.sinc q)| ≤ 2 / uniformSpan K ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / uniformSpan K ^ 2),
          abs_of_pos (by linarith)]
        exact (mul_le_mul_of_nonneg_left (show 1 - Real.sinc q ≤ 2 by linarith)
          (by positivity)).trans (by field_simp [hL_pos.ne']; norm_num)
      linarith [abs_sub (uniformKernel (uniformSpan K) q - Real.sinc q)
        ((1 / uniformSpan K ^ 2) * (1 - Real.sinc q))]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / q ^ 2)]
    calc (1 / q ^ 2) * |Real.log ((1 - 1 / uniformSpan K ^ 2) * (1 - Real.sinc q) /
          (1 - uniformKernel (uniformSpan K) q))|
        ≤ (1 / q ^ 2) * (2 * (q / (3 * uniformSpan K ^ 2) + 2 / uniformSpan K ^ 2)) := by
          gcongr; linarith
      _ ≤ (1 / q ^ 2) * (2 * (q / uniformSpan K ^ 2 + 2 / uniformSpan K ^ 2)) := by
          gcongr
          nlinarith [sq_nonneg (uniformSpan K)]
      _ = (2 / uniformSpan K ^ 2) * (1 / q + 2 / q ^ 2) := by
          field_simp [hq_pos.ne', hL_pos.ne']
  have hint4T : ∀ K : ℕ, 100 ≤ uniformSpan K →
      IntervalIntegrable (h K) volume 4 (uniformSpan K * Real.pi / 2) := fun K hLK ↦ by
    have hT : 4 ≤ uniformSpan K * Real.pi / 2 := by nlinarith [Real.pi_gt_three]
    dsimp only [h]
    simp_rw [uniformKernel_def]
    refine ContinuousOn.intervalIntegrable_of_Icc hT (ContinuousOn.mul
      (ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn
        fun q hq ↦ pow_ne_zero 2 (by linarith [hq.1]))
      (Real.continuousOn_log.comp (ContinuousOn.div
        (continuousOn_const.mul (continuousOn_const.sub Real.continuous_sinc.continuousOn))
        (continuousOn_const.sub (ContinuousOn.div Real.continuous_sin.continuousOn
          (continuous_const.mul (Real.continuous_sin.comp (by fun_prop))).continuousOn
          fun q hq ↦ (mul_sin_div_bounds (uniformSpan_pos K) (by linarith [hq.1]) hq.2).1 |>
            fun h ↦ by linarith [hq.1]))
        fun q hq ↦ by
          rw [← uniformKernel_def]
          exact (one_sub_uniformKernel_pos hLK (by linarith [hq.1]) hq.2).ne') fun q hq ↦ ?_))
    have hq_pos : 0 < q := by linarith [hq.1]
    have ha : |Real.sin q / q| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos hq_pos]
      exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one q) (by norm_num) hq.1).trans (by norm_num)
    have hs : 1 / 2 ≤ 1 - Real.sinc q := by
      rw [Real.sinc_of_ne_zero hq_pos.ne']; linarith [le_abs_self (Real.sin q / q)]
    have h1mL : 0 < 1 - 1 / uniformSpan K ^ 2 := by
      have : 1 / uniformSpan K ^ 2 ≤ 1 / 10000 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    rw [← uniformKernel_def]
    exact (div_pos (mul_pos h1mL (by linarith))
      (one_sub_uniformKernel_pos hLK hq_pos hq.2)).ne'
  have hdom_tend : Tendsto (fun K : ℕ ↦
      (242 + 2 * Real.log (Real.pi / 2)) / uniformSpan K +
        2 * (Real.log (uniformSpan K) / uniformSpan K))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_uniformSpan).add
      (tendsto_log_uniformSpan_div.const_mul 2)
  refine ⟨squeeze_zero_norm' ?_ hdom_tend,
    by filter_upwards [hL100] with K hLK; exact (hint04 K hLK).trans (hint4T K hLK)⟩
  filter_upwards [hL100] with K hLK
  have hL_pos := uniformSpan_pos K
  have hT : 4 ≤ uniformSpan K * Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hint04 K hLK) (hint4T K hLK)
  have h04_le : |∫ q in (0 : ℝ)..4, h K q| ≤ 240 / uniformSpan K ^ 2 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 4)
      (f := h K) (C := 60 / uniformSpan K ^ 2) fun q hq ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hq; rw [Real.norm_eq_abs]
        exact (uKer_Ioc_four_bounds hLK hq.1 hq.2).2.2
    rw [Real.norm_eq_abs, show |(4 : ℝ) - 0| = 4 by norm_num,
      show (60 : ℝ) / uniformSpan K ^ 2 * 4 = 240 / uniformSpan K ^ 2 by ring] at h1
    exact h1
  have h4T_le : |∫ q in (4 : ℝ)..(uniformSpan K * Real.pi / 2), h K q| ≤
      (2 / uniformSpan K ^ 2) * (Real.log (uniformSpan K * Real.pi / 2) + 1) := by
    have hrhs_int : IntervalIntegrable (fun q : ℝ ↦ (2 / uniformSpan K ^ 2) * (1 / q + 2 / q ^ 2))
        volume 4 (uniformSpan K * Real.pi / 2) :=
      ContinuousOn.intervalIntegrable_of_Icc hT (ContinuousOn.mul continuousOn_const
        ((ContinuousOn.div continuousOn_const
            (continuousOn_id : ContinuousOn (fun q : ℝ ↦ q) _)
            fun q hq ↦ (by linarith [hq.1] : q ≠ 0)).add
          (ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn
            fun q hq ↦ pow_ne_zero 2 (by linarith [hq.1]))))
    have hnorm := (intervalIntegral.norm_integral_le_integral_norm hT).trans
      (intervalIntegral.integral_mono_on hT (hint4T K hLK).norm hrhs_int fun q hq ↦ by
        rw [Real.norm_eq_abs]; exact htail_bd K hLK q hq)
    have hint_rhs : ∫ q in (4 : ℝ)..(uniformSpan K * Real.pi / 2),
        (2 / uniformSpan K ^ 2) * (1 / q + 2 / q ^ 2) =
        (2 / uniformSpan K ^ 2) * ((Real.log (uniformSpan K * Real.pi / 2) - Real.log 4) +
          2 * (1 / 4 - 1 / (uniformSpan K * Real.pi / 2))) := by
      have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun q : ℝ ↦ (2 / uniformSpan K ^ 2) * (Real.log q - 2 / q))
        (fun q hq ↦ by
          rw [Set.uIcc_of_le hT] at hq
          have hq0 : q ≠ 0 := by linarith [hq.1]
          convert ((hasDerivAt_const q (2 / uniformSpan K ^ 2)).fun_mul
            (((hasDerivAt_id' q).log hq0).fun_sub
              ((hasDerivAt_const q (2 : ℝ)).fun_div (hasDerivAt_id' q) hq0))) using 1
          field_simp [hq0]; ring) hrhs_int
      rw [hd]; ring
    rw [hint_rhs, Real.norm_eq_abs] at hnorm
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hinvT : 0 ≤ 1 / (uniformSpan K * Real.pi / 2) := by positivity
    exact hnorm.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hlogT : Real.log (uniformSpan K * Real.pi / 2) =
      Real.log (uniformSpan K) + Real.log (Real.pi / 2) := by
    rw [mul_div_assoc, Real.log_mul hL_pos.ne' (by positivity)]
  rw [hlogT] at h4T_le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hL_pos, ← hadj]
  have htri : |(∫ q in (0 : ℝ)..4, h K q) +
        ∫ q in (4 : ℝ)..(uniformSpan K * Real.pi / 2), h K q| ≤
      240 / uniformSpan K ^ 2 +
        (2 / uniformSpan K ^ 2) * (Real.log (uniformSpan K) + Real.log (Real.pi / 2) + 1) :=
    (abs_add_le _ _).trans (add_le_add h04_le h4T_le)
  calc uniformSpan K *
        |(∫ q in (0 : ℝ)..4, h K q) +
          ∫ q in (4 : ℝ)..(uniformSpan K * Real.pi / 2), h K q|
      ≤ uniformSpan K * (240 / uniformSpan K ^ 2 + (2 / uniformSpan K ^ 2) *
          (Real.log (uniformSpan K) + Real.log (Real.pi / 2) + 1)) :=
        mul_le_mul_of_nonneg_left htri hL_pos.le
    _ = (242 + 2 * Real.log (Real.pi / 2)) / uniformSpan K +
          2 * (Real.log (uniformSpan K) / uniformSpan K) := by
        field_simp [hL_pos.ne']; ring

end

end Papers.arxiv_2510_17329
