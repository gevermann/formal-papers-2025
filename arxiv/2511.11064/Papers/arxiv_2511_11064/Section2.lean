module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Majumder, Nabadwip Sarkar, Molla
   Basir Ahamed, "Differential Operators, Multiple Schwarz Functions, and the Bohr Radius of
   Stable Harmonic Maps", arXiv:2511.11064, https://arxiv.org/abs/2511.11064. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.Analysis.HarmonicMapping.StableCoeffBounds
public import PaperLib.Analysis.HarmonicMapping.StableMapping
public import PaperLib.Analysis.UnivalentFunctions.ConvexDistortion
public import PaperLib.Analysis.UnivalentFunctions.SchwarzOrder
public import Papers.arxiv_2511_11064.Defs

import PaperLib.Analysis.Complex.UnivalentDistortion.DeBranges
import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
import PaperLib.Analysis.HarmonicMapping.RadoCovering
import Mathlib.Analysis.Complex.Schwarz

/-!
# Auxiliary Results and Extremal Identities for `arXiv:2511.11064`

Formalizes Section 2 (Lemmas 2.1, 2.2, 2.3 and their sharpness) and shared analytic operator
bounds, Schwarz-order bridges, and extremal Koebe/half-plane identities for Majumder, Sarkar,
and Ahamed (`arXiv:2511.11064`):

* `lemma_2_1`, `lemma_2_1_sharpness`: sharp coefficient bounds for stable harmonic univalent
  maps (`Complex.IsStableHarmonicUnivalent`) using Hernández–Martín Theorem 8.1 and the
  allowlisted de Branges (1985) megatheorem.
* `lemma_2_2`, `lemma_2_2_sharpness`: sharp coefficient bounds for stable harmonic convex maps
  (`Complex.IsStableHarmonicConvex`) under standard Lean axioms.
* `lemma_2_3_i`, `lemma_2_3_ii`, `lemma_2_3_i_sharpness`, `lemma_2_3_ii_sharpness`: sharp
  growth, distortion, and $1/4$- / $1/2$-disc covering bounds under standard Lean axioms, with
  sharpness via `Complex.rotatedKoebeFun` and `rotatedHalfPlaneFun`.
* Shared norm bounds for `harmonicD`, `harmonicScriptD`, `harmonicD2`, `harmonicScriptD2`,
  `bohrMajorantPair`, and `tailMajorantPair`, together with exact evaluations on
  `Complex.koebeFun` and `Complex.convexHalfPlaneFun`.
-/

public section

namespace Papers.arxiv_2511_11064

open Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Section 2 auxiliary results (Lemmas 2.1–2.3) -/

section AuxiliaryResults

/-- Sharp coefficient bounds for a stable harmonic univalent map `f = h + \overline{g}`
(`g 0 = 0`): `||a_n| - |b_n|| ≤ max |a_n| |b_n| ≤ |a_n| + |b_n| ≤ n` for all `n : ℕ`. -/
theorem lemma_2_1 {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) (n : ℕ) :
    |‖Complex.taylorCoeff h n‖ - ‖Complex.taylorCoeff g n‖| ≤
        max ‖Complex.taylorCoeff h n‖ ‖Complex.taylorCoeff g n‖ ∧
      max ‖Complex.taylorCoeff h n‖ ‖Complex.taylorCoeff g n‖ ≤
        ‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖ ∧
      ‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖ ≤ n := by
  simpa only [taylorCoeff_eq_div] using hf.coeff_bounds hh hg hg0 hfg n

/-- Sharpness of the stable harmonic univalent coefficient bounds for the analytic Koebe
function `Complex.koebeFun` (`g = 0`). -/
theorem lemma_2_1_sharpness (n : ℕ) :
    |‖Complex.taylorCoeff Complex.koebeFun n‖ -
        ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) n‖| = n ∧
      max ‖Complex.taylorCoeff Complex.koebeFun n‖
        ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) n‖ = n ∧
      ‖Complex.taylorCoeff Complex.koebeFun n‖ +
        ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) n‖ = n := by
  simpa only [taylorCoeff_eq_div] using Complex.coeff_bounds_koebeFun n

/-- Sharp coefficient bounds for a stable harmonic convex map `f = h + \overline{g}`
(`g 0 = 0`): `||a_n| - |b_n|| ≤ max |a_n| |b_n| ≤ |a_n| + |b_n| ≤ 1` for all `n : ℕ`. -/
theorem lemma_2_2 {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) (n : ℕ) :
    |‖Complex.taylorCoeff h n‖ - ‖Complex.taylorCoeff g n‖| ≤
        max ‖Complex.taylorCoeff h n‖ ‖Complex.taylorCoeff g n‖ ∧
      max ‖Complex.taylorCoeff h n‖ ‖Complex.taylorCoeff g n‖ ≤
        ‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖ ∧
      ‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖ ≤ 1 := by
  simpa only [taylorCoeff_eq_div] using hf.coeff_bounds hh hg hg0 hfg n

/-- Sharpness of the stable harmonic convex coefficient bounds for
`Complex.convexHalfPlaneFun` (`g = 0`) at every `1 ≤ n`. -/
theorem lemma_2_2_sharpness {n : ℕ} (hn : 1 ≤ n) :
    |‖Complex.taylorCoeff Complex.convexHalfPlaneFun n‖ -
        ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) n‖| = 1 ∧
      max ‖Complex.taylorCoeff Complex.convexHalfPlaneFun n‖
        ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) n‖ = 1 ∧
      ‖Complex.taylorCoeff Complex.convexHalfPlaneFun n‖ +
        ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) n‖ = 1 := by
  have ha : ‖Complex.taylorCoeff Complex.convexHalfPlaneFun n‖ = 1 := by
    rw [taylorCoeff_eq_div,
      Complex.iteratedDeriv_convexHalfPlaneFun_zero_div_factorial hn, norm_one]
  have hb : ‖Complex.taylorCoeff (fun _ : ℂ ↦ (0 : ℂ)) n‖ = 0 := by
    simp [taylorCoeff_eq_div]
  rw [ha, hb, sub_zero, abs_one, max_eq_left zero_le_one, add_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- Growth bounds and $1/4$-disc covering for stable harmonic univalent mappings on
`Metric.ball (0 : ℂ) 1`. -/
theorem lemma_2_3_i {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f) :
    (∀ z ∈ ball (0 : ℂ) 1, ‖z‖ / (1 + ‖z‖) ^ 2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2) ∧
      ball (0 : ℂ) (1 / 4) ⊆ f '' ball (0 : ℂ) 1 :=
  ⟨fun _ hz ↦ hf.norm_bounds hz, hf.ball_quarter_subset_image⟩

/-- Growth bounds and $1/2$-disc covering for stable harmonic convex mappings on
`Metric.ball (0 : ℂ) 1`. -/
theorem lemma_2_3_ii {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f) :
    (∀ z ∈ ball (0 : ℂ) 1, ‖z‖ / (1 + ‖z‖) ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖)) ∧
      ball (0 : ℂ) (1 / 2) ⊆ f '' ball (0 : ℂ) 1 :=
  ⟨fun _ hz ↦ hf.norm_bounds hz, hf.ball_half_subset_image⟩

/-- Rotated half-plane map $\ell_\theta(z) = e^{-i\theta} \ell(e^{i\theta} z)$ for
$\theta \in \mathbb{R}$. -/
noncomputable def rotatedHalfPlaneFun (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(θ : ℂ) * Complex.I) *
    Complex.convexHalfPlaneFun (Complex.exp ((θ : ℂ) * Complex.I) * z)

/-- Definitional formula for `rotatedHalfPlaneFun` as a function `ℂ → ℂ`. -/
theorem rotatedHalfPlaneFun_def (θ : ℝ) :
    rotatedHalfPlaneFun θ = fun z : ℂ ↦
      Complex.exp (-(θ : ℂ) * Complex.I) *
        Complex.convexHalfPlaneFun (Complex.exp ((θ : ℂ) * Complex.I) * z) := by rfl

/-- Pointwise evaluation formula for `rotatedHalfPlaneFun`. -/
@[simp, grind =]
theorem rotatedHalfPlaneFun_apply (θ : ℝ) (z : ℂ) :
    rotatedHalfPlaneFun θ z =
      Complex.exp (-(θ : ℂ) * Complex.I) *
        Complex.convexHalfPlaneFun (Complex.exp ((θ : ℂ) * Complex.I) * z) := by rfl

/-- Closed-form rational formula
`rotatedHalfPlaneFun θ z = z / (1 - Complex.exp ((θ : ℂ) * Complex.I) * z)`. -/
theorem rotatedHalfPlaneFun_eq_div (θ : ℝ) (z : ℂ) :
    rotatedHalfPlaneFun θ z = z / (1 - Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  rw [rotatedHalfPlaneFun_apply, Complex.convexHalfPlaneFun_apply, mul_div_assoc', ← mul_assoc,
    ← Complex.exp_add]
  simp

/-- Every rotated half-plane map `rotatedHalfPlaneFun θ` belongs to `Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_rotatedHalfPlaneFun (θ : ℝ) :
    Complex.IsConvexAnalytic (rotatedHalfPlaneFun θ) := by
  let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, c * z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hc_norm, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hne : ∀ z ∈ ball (0 : ℂ) 1, 1 - c * z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hmem z hz))).ne_zero
  have hd : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (rotatedHalfPlaneFun θ) (((1 - c * z) ^ 2)⁻¹) z := by
    intro z hz
    have hfun : rotatedHalfPlaneFun θ = fun w : ℂ ↦ w / (1 - c * w) :=
      funext (rotatedHalfPlaneFun_eq_div θ)
    rw [hfun]
    have dsub : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id' z).const_mul c).const_sub 1
    exact ((hasDerivAt_id' z).div dsub (hne z hz)).congr_deriv
      (by field_simp [hne z hz]; ring)
  have hdiff : DifferentiableOn ℂ (rotatedHalfPlaneFun θ) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt
  have hd_ev : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (rotatedHalfPlaneFun θ) =ᶠ[𝓝 z] fun w ↦ ((1 - c * w) ^ 2)⁻¹ := fun z hz ↦ by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hd w hw).deriv
  have hd2 : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (deriv (rotatedHalfPlaneFun θ)) z = 2 * c * ((1 - c * z) ^ 3)⁻¹ := by
    intro z hz
    have hne_z := hne z hz
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id' z).const_mul c).const_sub 1
    have hpow : HasDerivAt (fun w : ℂ ↦ ((1 - c * w) ^ 2)⁻¹)
        (2 * c * ((1 - c * z) ^ 3)⁻¹) z :=
      ((hsub.fun_pow 2).fun_inv (pow_ne_zero 2 hne_z)).congr_deriv
        (by field_simp [hne_z]; ring)
    exact (hd_ev z hz).deriv_eq.trans hpow.deriv
  refine Complex.isConvexAnalytic_iff.mpr
    ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp, by
      rw [(hd_ev 0 (mem_ball_self one_pos)).self_of_nhds]; simp⟩,
      fun z hz ↦ by
        rw [(hd_ev z hz).self_of_nhds]
        exact inv_ne_zero (pow_ne_zero 2 (hne z hz)),
      fun z hz ↦ ?_⟩
  have hne_z := hne z hz
  have hne_zc : 1 - z * c ≠ 0 := by rw [mul_comm]; exact hne_z
  have hid : 1 + z * deriv (deriv (rotatedHalfPlaneFun θ)) z /
      deriv (rotatedHalfPlaneFun θ) z = Complex.cayleyCaratheodoryKernel (c * z) := by
    rw [(hd_ev z hz).self_of_nhds, hd2 z hz, Complex.cayleyCaratheodoryKernel_apply]
    dsimp only
    field_simp [hne_z, hne_zc]
    ring
  rw [hid]
  exact Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos (hmem z hz)

/-- Every rotated half-plane map `rotatedHalfPlaneFun θ` is stable harmonic convex
(`Complex.IsStableHarmonicConvex`). -/
theorem isStableHarmonicConvex_rotatedHalfPlaneFun (θ : ℝ) :
    Complex.IsStableHarmonicConvex (rotatedHalfPlaneFun θ) :=
  Complex.isStableHarmonicConvex_of_isConvexAnalytic (isConvexAnalytic_rotatedHalfPlaneFun θ)

private lemma exp_neg_arg_mul (z : ℂ) :
    Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) * z = (‖z‖ : ℂ) := by
  conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [← mul_assoc, mul_comm _ (‖z‖ : ℂ), mul_assoc, ← Complex.exp_add]
  simp

private lemma exp_pi_sub_arg_mul (z : ℂ) :
    Complex.exp (((Real.pi - Complex.arg z : ℝ) : ℂ) * Complex.I) * z = -(‖z‖ : ℂ) := by
  conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [← mul_assoc, mul_comm _ (‖z‖ : ℂ), mul_assoc, ← Complex.exp_add]
  have hexp : ((Real.pi - Complex.arg z : ℝ) : ℂ) * Complex.I +
      (Complex.arg z : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_pi_mul_I, mul_neg, mul_one]

/-- Sharpness of the stable harmonic univalent growth bounds at every point
`z ∈ Metric.ball (0 : ℂ) 1` via rotations `Complex.rotatedKoebeFun` of the Koebe function. -/
theorem lemma_2_3_i_sharpness {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ θ_lo θ_hi : ℝ,
      Complex.IsStableHarmonicUnivalent (Complex.rotatedKoebeFun θ_lo) ∧
      ‖Complex.rotatedKoebeFun θ_lo z‖ = ‖z‖ / (1 + ‖z‖) ^ 2 ∧
      Complex.IsStableHarmonicUnivalent (Complex.rotatedKoebeFun θ_hi) ∧
      ‖Complex.rotatedKoebeFun θ_hi z‖ = ‖z‖ / (1 - ‖z‖) ^ 2 := by
  refine ⟨Real.pi - Complex.arg z, -Complex.arg z,
    Complex.isStableHarmonicUnivalent_of_isSchlicht (Complex.isSchlicht_rotatedKoebeFun _), ?_,
    Complex.isStableHarmonicUnivalent_of_isSchlicht (Complex.isSchlicht_rotatedKoebeFun _), ?_⟩
  · rw [Complex.rotatedKoebeFun_apply, exp_pi_sub_arg_mul, norm_div, norm_pow, sub_neg_eq_add,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  · rw [Complex.rotatedKoebeFun_apply, exp_neg_arg_mul, norm_div, norm_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le)]

/-- Sharpness of the stable harmonic convex growth bounds at every point
`z ∈ Metric.ball (0 : ℂ) 1` via rotations `rotatedHalfPlaneFun` of the half-plane map. -/
theorem lemma_2_3_ii_sharpness {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ θ_lo θ_hi : ℝ,
      Complex.IsStableHarmonicConvex (rotatedHalfPlaneFun θ_lo) ∧
      ‖rotatedHalfPlaneFun θ_lo z‖ = ‖z‖ / (1 + ‖z‖) ∧
      Complex.IsStableHarmonicConvex (rotatedHalfPlaneFun θ_hi) ∧
      ‖rotatedHalfPlaneFun θ_hi z‖ = ‖z‖ / (1 - ‖z‖) := by
  refine ⟨Real.pi - Complex.arg z, -Complex.arg z,
    isStableHarmonicConvex_rotatedHalfPlaneFun _, ?_,
    isStableHarmonicConvex_rotatedHalfPlaneFun _, ?_⟩
  · rw [rotatedHalfPlaneFun_eq_div, exp_pi_sub_arg_mul, norm_div, sub_neg_eq_add,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  · rw [rotatedHalfPlaneFun_eq_div, exp_neg_arg_mul, norm_div,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le)]

end AuxiliaryResults

/-! ### Boundary distance, Schwarz-order equivalence, and canonical decompositions -/

section Bridges

/-- For any stable harmonic univalent map `f`, `1 / 4 ≤ boundaryDist f`. -/
theorem quarter_le_boundaryDist_of_shu {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f) :
    (1 / 4 : ℝ) ≤ boundaryDist f := by
  have hne : f '' ball (0 : ℂ) 1 ≠ Set.univ :=
    Complex.ne_univ_image_ball_of_harmonicOnNhd_injOn hf.harmonicOnNhd hf.injOn
  have hcompl : (f '' ball (0 : ℂ) 1)ᶜ.Nonempty := by
    rw [Set.nonempty_iff_ne_empty, Ne, Set.compl_empty_iff]
    exact hne
  rw [boundaryDist_eq_koebeRadius hf.isNormalizedHarmonic.map_zero hcompl]
  exact hf.quarter_le_koebeRadius

/-- For any stable harmonic convex map `f`, `1 / 2 ≤ boundaryDist f`. -/
theorem half_le_boundaryDist_of_shc {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f) :
    (1 / 2 : ℝ) ≤ boundaryDist f := by
  have hne : f '' ball (0 : ℂ) 1 ≠ Set.univ :=
    Complex.ne_univ_image_ball_of_harmonicOnNhd_injOn
      hf.isStableHarmonicUnivalent.harmonicOnNhd hf.isStableHarmonicUnivalent.injOn
  have hcompl : (f '' ball (0 : ℂ) 1)ᶜ.Nonempty := by
    rw [Set.nonempty_iff_ne_empty, Ne, Set.compl_empty_iff]
    exact hne
  rw [boundaryDist_eq_koebeRadius
    hf.isStableHarmonicUnivalent.isNormalizedHarmonic.map_zero hcompl]
  exact hf.half_le_koebeRadius

/-- Exact boundary distance `boundaryDist Complex.koebeFun = 1 / 4`. -/
theorem boundaryDist_koebeFun : boundaryDist Complex.koebeFun = 1 / 4 := by
  have hcompl : (Complex.koebeFun '' ball (0 : ℂ) 1)ᶜ.Nonempty :=
    Complex.nonempty_compl_image_ball_of_isSchlicht Complex.isSchlicht_koebeFun
  rw [boundaryDist_eq_koebeRadius Complex.koebeFun_zero hcompl]
  refine le_antisymm ?_ (Complex.quarter_le_koebeRadius_of_isSchlicht Complex.isSchlicht_koebeFun)
  rw [Complex.koebeRadius_def]
  calc
    Metric.infDist (0 : ℂ) (Complex.koebeFun '' ball (0 : ℂ) 1)ᶜ
        ≤ dist (0 : ℂ) (-(1 / 4 : ℂ)) :=
          Metric.infDist_le_dist_of_mem Complex.neg_one_fourth_notMem_image_koebeFun
    _ = 1 / 4 := by rw [dist_zero_left, norm_neg]; norm_num

/-- Exact boundary distance `boundaryDist Complex.convexHalfPlaneFun = 1 / 2`. -/
theorem boundaryDist_convexHalfPlaneFun : boundaryDist Complex.convexHalfPlaneFun = 1 / 2 := by
  have hcompl : (Complex.convexHalfPlaneFun '' ball (0 : ℂ) 1)ᶜ.Nonempty :=
    Complex.nonempty_compl_image_ball_of_isSchlicht
      Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht
  have hf0 : Complex.convexHalfPlaneFun 0 = 0 :=
    Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht.map_zero
  rw [boundaryDist_eq_koebeRadius hf0 hcompl]
  exact Complex.koebeRadius_image_convexHalfPlaneFun

/-- Equivalence confirming that allowing `|ω z| ≤ 1` in the definition of $\mathcal{B}_n$
yields the exact same class as `Complex.IsSchwarzMapOfOrder n ω` whenever `1 ≤ n`. -/
theorem isSchwarzMapOfOrder_iff_mapsTo_closedBall {n : ℕ} {ω : ℂ → ℂ} :
    Complex.IsSchwarzMapOfOrder n ω ↔
      DifferentiableOn ℂ ω (ball (0 : ℂ) 1) ∧
        Set.MapsTo ω (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
        1 ≤ n ∧ (∀ k < n, iteratedDeriv k ω 0 = 0) ∧ iteratedDeriv n ω 0 ≠ 0 := by
  constructor
  · intro hω
    exact ⟨hω.isSchwarzMap.differentiableOn,
      hω.isSchwarzMap.mapsTo.mono_right ball_subset_closedBall,
      hω.one_le, fun k hk ↦ hω.iteratedDeriv_eq_zero hk, hω.iteratedDeriv_ne_zero⟩
  · rintro ⟨hdiff, hmaps, hn, hvan, hne⟩
    have h0 : ω 0 = 0 := by
      simpa only [iteratedDeriv_zero] using hvan 0 (Nat.zero_lt_of_lt hn)
    have hball : Set.MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      exact (Complex.norm_le_norm_of_mapsTo_ball hdiff hmaps h0 hz).trans_lt hz
    exact Complex.isSchwarzMapOfOrder_iff.mpr
      ⟨Complex.isSchwarzMap_iff.mpr ⟨hdiff, hball, h0⟩, hn, hvan, hne⟩

/-- Unpacking a canonical decomposition `f = h + \overline{g}` (`g 0 = 0`) from
`IsStableHarmonicUnivalent f`. -/
theorem exists_decomp_of_shu {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f) :
    ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := by
  obtain ⟨h, g, hh, hg, h0, dh, g0, dg, hfg, _⟩ := Complex.isStableHarmonicUnivalent_iff.mp hf
  exact ⟨h, g, hh, hg, h0, dh, g0, dg, hfg⟩

/-- Unpacking a canonical decomposition `f = h + \overline{g}` (`g 0 = 0`) from
`IsStableHarmonicConvex f`. -/
theorem exists_decomp_of_shc {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f) :
    ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
      Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) :=
  exists_decomp_of_shu hf.isStableHarmonicUnivalent

end Bridges

/-! ### Monotonicity and upper bounds for differential operators and Bohr majorants -/

section BoundsAndMonotonicity

/-- Monotonicity of `bohrMajorantPair` on `[0, 1)` for analytic `h, g`. -/
theorem bohrMajorantPair_mono {h g : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr₂ : r₂ < 1) : bohrMajorantPair h g r₁ ≤ bohrMajorantPair h g r₂ := by
  simp only [bohrMajorantPair_apply]
  exact (summable_bohrMajorantPair hh hg hr₁ (hr₁₂.trans_lt hr₂)).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hr₁₂ n)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (summable_bohrMajorantPair hh hg (hr₁.trans hr₁₂) hr₂)

/-- Monotonicity of `tailMajorantPair` on `[0, 1)` for analytic `h, g`. -/
theorem tailMajorantPair_mono {h g : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (N : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1) : tailMajorantPair h g N r₁ ≤ tailMajorantPair h g N r₂ := by
  simp only [tailMajorantPair_apply]
  refine (summable_tailMajorantPair hh hg N hr₁ (hr₁₂.trans_lt hr₂)).tsum_le_tsum (fun n ↦ ?_)
    (summable_tailMajorantPair hh hg N (hr₁.trans hr₁₂) hr₂)
  split_ifs
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hr₁₂ n)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · exact le_rfl

/-- For a normalized harmonic pair `(h, g)` (`h 0 = g 0 = 0`, `h' 0 = 1`, `g' 0 = 0`),
`bohrMajorantPair h g r = r + tailMajorantPair h g 2 r`. -/
theorem bohrMajorantPair_eq_add_tail {h g : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hh0 : h 0 = 0) (dh0 : deriv h 0 = 1)
    (hg0 : g 0 = 0) (dg0 : deriv g 0 = 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bohrMajorantPair h g r = r + tailMajorantPair h g 2 r := by
  have hs := summable_bohrMajorantPair hh hg hr0 hr1
  rw [bohrMajorantPair_apply, tailMajorantPair_apply, hs.tsum_eq_zero_add]
  have hs1 : Summable (fun k : ℕ ↦
      (‖Complex.taylorCoeff h (k + 1)‖ + ‖Complex.taylorCoeff g (k + 1)‖) * r ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  rw [hs1.tsum_eq_zero_add]
  have h0_term : (‖Complex.taylorCoeff h 0‖ + ‖Complex.taylorCoeff g 0‖) * r ^ 0 = 0 := by
    rw [Complex.taylorCoeff_zero, Complex.taylorCoeff_zero]; simp [hh0, hg0]
  have h1_term : (‖Complex.taylorCoeff h 1‖ + ‖Complex.taylorCoeff g 1‖) * r ^ 1 = r := by
    rw [taylorCoeff_one, taylorCoeff_one]; simp [dh0, dg0]
  rw [h0_term, h1_term, zero_add]
  congr 1
  rw [tsum_ite_le_eq_tsum_add hs 2]

/-- Upper bound on `bohrMajorantPair` for SHU maps: `bohrMajorantPair h g r ≤ r / (1 - r)^2`. -/
theorem bohrMajorantPair_le_of_shu {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bohrMajorantPair h g r ≤ r / (1 - r) ^ 2 := by
  have hcoeff : ∀ n : ℕ, ‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖ ≤ n :=
    fun n ↦ (lemma_2_1 hf hh hg hg0 hfg n).2.2
  have hs := summable_bohrMajorantPair hh hg hr0 hr1
  have hsn : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) :=
    (hasSum_nat_mul_pow hr0 hr1).summable
  rw [bohrMajorantPair_apply, ← tsum_nat_mul_pow hr0 hr1]
  exact hs.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (hcoeff n) (pow_nonneg hr0 n)) hsn

/-- Upper bound on `bohrMajorantPair` for SHC maps: `bohrMajorantPair h g r ≤ r / (1 - r)`. -/
theorem bohrMajorantPair_le_of_shc {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bohrMajorantPair h g r ≤ r / (1 - r) := by
  have ⟨hh0, _, _, _, _⟩ := hf.isStableHarmonicUnivalent.unpack_of_add_conj hh hg hg0 hfg
  have hs := summable_bohrMajorantPair hh hg hr0 hr1
  have hgsum : Summable (fun n : ℕ ↦ if 1 ≤ n then r ^ n else 0) :=
    (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hr0 _])
  have htsum : (∑' n : ℕ, if 1 ≤ n then r ^ n else 0) = r / (1 - r) := by
    rw [tsum_tail_pow hr0 hr1 1, pow_one]
  rw [bohrMajorantPair_apply, ← htsum]
  refine hs.tsum_le_tsum (fun n ↦ ?_) hgsum
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (lemma_2_2 hf hh hg hg0 hfg n).2.2 (pow_nonneg hr0 n)
  · obtain rfl : n = 0 := by omega
    simp only [hn, ↓reduceIte, Complex.taylorCoeff_zero, hh0, hg0]
    simp

/-- Upper bound on `tailMajorantPair` for SHU maps:
`tailMajorantPair h g N r ≤ r ^ N * (N + r - N * r) / (1 - r)^2`. -/
theorem tailMajorantPair_le_of_shu {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    tailMajorantPair h g N r ≤ r ^ N * (N + r - N * r) / (1 - r) ^ 2 := by
  have hs := summable_tailMajorantPair hh hg N hr0 hr1
  have hsn : Summable (fun n : ℕ ↦ if N ≤ n then (n : ℝ) * r ^ n else 0) := by
    have h := (hasSum_nat_mul_pow hr0 hr1).summable
    exact h.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])
  rw [tailMajorantPair_apply, ← tsum_tail_mul_pow hr0 hr1 N]
  refine hs.tsum_le_tsum (fun n ↦ ?_) hsn
  split_ifs
  · exact mul_le_mul_of_nonneg_right (lemma_2_1 hf hh hg hg0 hfg n).2.2 (pow_nonneg hr0 n)
  · exact le_rfl

/-- Upper bound on `tailMajorantPair` for SHC maps:
`tailMajorantPair h g N r ≤ r ^ N / (1 - r)`. -/
theorem tailMajorantPair_le_of_shc {f h g : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (N : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    tailMajorantPair h g N r ≤ r ^ N / (1 - r) := by
  have hs := summable_tailMajorantPair hh hg N hr0 hr1
  have hsn : Summable (fun n : ℕ ↦ if N ≤ n then r ^ n else 0) :=
    (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hr0 _])
  rw [tailMajorantPair_apply, ← tsum_tail_pow hr0 hr1 N]
  refine hs.tsum_le_tsum (fun n ↦ ?_) hsn
  split_ifs
  · simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (lemma_2_2 hf hh hg hg0 hfg n).2.2 (pow_nonneg hr0 n)
  · exact le_rfl

private lemma tsum_nat_pow_mul_pair_le {h g : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (k : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    {rhs : ℕ → ℝ} {S : ℝ} (hsum : HasSum (fun n : ℕ ↦ rhs n * ‖w‖ ^ n) S)
    (hle : ∀ n : ℕ,
      (n : ℝ) ^ k * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) ≤ rhs n) :
    (∑' n : ℕ,
        (n : ℝ) ^ k * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n) ≤ S := by
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hs := summable_nat_pow_mul_pair_of_analytic hh hg k hw0 hw1
  rw [← hsum.tsum_eq]
  exact hs.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (hle n) (pow_nonneg hw0 n))
    hsum.summable

private lemma tsum_nat_mul_pair_le_shu {f h g : ℂ → ℂ}
    (hf : Complex.IsStableHarmonicUnivalent f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (∑' n : ℕ, (n : ℝ) * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n) ≤
      ‖w‖ * (1 + ‖w‖) / (1 - ‖w‖) ^ 3 := by
  have hsum := hasSum_nat_sq_mul_pow (norm_nonneg w) (mem_ball_zero_iff.mp hw)
  simpa only [pow_one] using tsum_nat_pow_mul_pair_le hh hg 1 hw hsum fun n ↦ by
    simpa only [pow_one, sq] using
      mul_le_mul_of_nonneg_left (lemma_2_1 hf hh hg hg0 hfg n).2.2 (Nat.cast_nonneg n)

private lemma tsum_nat_mul_pair_le_shc {f h g : ℂ → ℂ}
    (hf : Complex.IsStableHarmonicConvex f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (∑' n : ℕ, (n : ℝ) * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n) ≤
      ‖w‖ / (1 - ‖w‖) ^ 2 := by
  have hsum := hasSum_nat_mul_pow (norm_nonneg w) (mem_ball_zero_iff.mp hw)
  simpa only [pow_one] using tsum_nat_pow_mul_pair_le hh hg 1 hw hsum fun n ↦ by
    simpa only [pow_one, mul_one] using
      mul_le_mul_of_nonneg_left (lemma_2_2 hf hh hg hg0 hfg n).2.2 (Nat.cast_nonneg n)

private lemma tsum_sq_mul_pair_le_shu {f h g : ℂ → ℂ}
    (hf : Complex.IsStableHarmonicUnivalent f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (∑' n : ℕ,
        (n : ℝ) ^ 2 * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n) ≤
      ‖w‖ * (1 + 4 * ‖w‖ + ‖w‖ ^ 2) / (1 - ‖w‖) ^ 4 := by
  have hsum := hasSum_nat_cube_mul_pow (norm_nonneg w) (mem_ball_zero_iff.mp hw)
  exact tsum_nat_pow_mul_pair_le hh hg 2 hw hsum fun n ↦ by
    simpa only [pow_succ] using
      mul_le_mul_of_nonneg_left (lemma_2_1 hf hh hg hg0 hfg n).2.2 (sq_nonneg _)

private lemma tsum_sq_mul_pair_le_shc {f h g : ℂ → ℂ}
    (hf : Complex.IsStableHarmonicConvex f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (∑' n : ℕ,
        (n : ℝ) ^ 2 * (‖Complex.taylorCoeff h n‖ + ‖Complex.taylorCoeff g n‖) * ‖w‖ ^ n) ≤
      ‖w‖ * (1 + ‖w‖) / (1 - ‖w‖) ^ 3 := by
  have hsum := hasSum_nat_sq_mul_pow (norm_nonneg w) (mem_ball_zero_iff.mp hw)
  exact tsum_nat_pow_mul_pair_le hh hg 2 hw hsum fun n ↦ by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (lemma_2_2 hf hh hg hg0 hfg n).2.2 (sq_nonneg _)

/-- Upper bound on `‖harmonicD f w‖` for SHU maps:
`‖harmonicD f w‖ ≤ ‖w‖ * (1 + ‖w‖) / (1 - ‖w‖)^3`. -/
theorem norm_harmonicD_le_of_shu {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖harmonicD f w‖ ≤ ‖w‖ * (1 + ‖w‖) / (1 - ‖w‖) ^ 3 := by
  obtain ⟨h, g, hh, hg, _, _, hg0, _, hfg⟩ := exists_decomp_of_shu hf
  exact (norm_harmonicD_le_tsum hh hg hfg hw).trans (tsum_nat_mul_pair_le_shu hf hh hg hg0 hfg hw)

/-- Upper bound on `‖harmonicScriptD f w‖` for SHU maps:
`‖harmonicScriptD f w‖ ≤ ‖w‖ * (1 + ‖w‖) / (1 - ‖w‖)^3`. -/
theorem norm_harmonicScriptD_le_of_shu {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖harmonicScriptD f w‖ ≤ ‖w‖ * (1 + ‖w‖) / (1 - ‖w‖) ^ 3 := by
  obtain ⟨h, g, hh, hg, _, _, hg0, _, hfg⟩ := exists_decomp_of_shu hf
  exact (norm_harmonicScriptD_le_tsum hh hg hfg hw).trans
    (tsum_nat_mul_pair_le_shu hf hh hg hg0 hfg hw)

/-- Upper bound on `‖harmonicD f w‖` for SHC maps:
`‖harmonicD f w‖ ≤ ‖w‖ / (1 - ‖w‖)^2`. -/
theorem norm_harmonicD_le_of_shc {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖harmonicD f w‖ ≤ ‖w‖ / (1 - ‖w‖) ^ 2 := by
  obtain ⟨h, g, hh, hg, _, _, hg0, _, hfg⟩ := exists_decomp_of_shc hf
  exact (norm_harmonicD_le_tsum hh hg hfg hw).trans (tsum_nat_mul_pair_le_shc hf hh hg hg0 hfg hw)

/-- Upper bound on `‖harmonicScriptD f w‖` for SHC maps:
`‖harmonicScriptD f w‖ ≤ ‖w‖ / (1 - ‖w‖)^2`. -/
theorem norm_harmonicScriptD_le_of_shc {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖harmonicScriptD f w‖ ≤ ‖w‖ / (1 - ‖w‖) ^ 2 := by
  obtain ⟨h, g, hh, hg, _, _, hg0, _, hfg⟩ := exists_decomp_of_shc hf
  exact (norm_harmonicScriptD_le_tsum hh hg hfg hw).trans
    (tsum_nat_mul_pair_le_shc hf hh hg hg0 hfg hw)

/-- Upper bound on `‖harmonicD2 f w‖` for SHU maps:
`‖harmonicD2 f w‖ ≤ ‖w‖ * (1 + 4 * ‖w‖ + ‖w‖^2) / (1 - ‖w‖)^4`. -/
theorem norm_harmonicD2_le_of_shu {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖harmonicD2 f w‖ ≤ ‖w‖ * (1 + 4 * ‖w‖ + ‖w‖ ^ 2) / (1 - ‖w‖) ^ 4 := by
  obtain ⟨h, g, hh, hg, _, _, hg0, _, hfg⟩ := exists_decomp_of_shu hf
  exact (norm_harmonicD2_le_tsum hh hg hfg hw).trans (tsum_sq_mul_pair_le_shu hf hh hg hg0 hfg hw)

/-- Upper bound on `‖harmonicScriptD2 f w‖` for SHU maps:
`‖harmonicScriptD2 f w‖ ≤ ‖w‖ * (1 + 4 * ‖w‖ + ‖w‖^2) / (1 - ‖w‖)^4`. -/
theorem norm_harmonicScriptD2_le_of_shu {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicUnivalent f)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖harmonicScriptD2 f w‖ ≤ ‖w‖ * (1 + 4 * ‖w‖ + ‖w‖ ^ 2) / (1 - ‖w‖) ^ 4 := by
  obtain ⟨h, g, hh, hg, _, _, hg0, _, hfg⟩ := exists_decomp_of_shu hf
  exact (norm_harmonicScriptD2_le_tsum hh hg hfg hw).trans
    (tsum_sq_mul_pair_le_shu hf hh hg hg0 hfg hw)

/-- Upper bound on `‖harmonicD2 f w‖` for SHC maps:
`‖harmonicD2 f w‖ ≤ ‖w‖ * (1 + ‖w‖) / (1 - ‖w‖)^3`. -/
theorem norm_harmonicD2_le_of_shc {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖harmonicD2 f w‖ ≤ ‖w‖ * (1 + ‖w‖) / (1 - ‖w‖) ^ 3 := by
  obtain ⟨h, g, hh, hg, _, _, hg0, _, hfg⟩ := exists_decomp_of_shc hf
  exact (norm_harmonicD2_le_tsum hh hg hfg hw).trans (tsum_sq_mul_pair_le_shc hf hh hg hg0 hfg hw)

/-- Upper bound on `‖harmonicScriptD2 f w‖` for SHC maps:
`‖harmonicScriptD2 f w‖ ≤ ‖w‖ * (1 + ‖w‖) / (1 - ‖w‖)^3`. -/
theorem norm_harmonicScriptD2_le_of_shc {f : ℂ → ℂ} (hf : Complex.IsStableHarmonicConvex f)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖harmonicScriptD2 f w‖ ≤ ‖w‖ * (1 + ‖w‖) / (1 - ‖w‖) ^ 3 := by
  obtain ⟨h, g, hh, hg, _, _, hg0, _, hfg⟩ := exists_decomp_of_shc hf
  exact (norm_harmonicScriptD2_le_tsum hh hg hfg hw).trans
    (tsum_sq_mul_pair_le_shc hf hh hg hg0 hfg hw)

/-- Strict monotonicity of `t ↦ t / (1 - t)` on `[0, 1)`. -/
theorem div_one_sub_strictMono : StrictMonoOn (fun t : ℝ ↦ t / (1 - t)) (Ico 0 1) := by
  intro a ha b hb hab
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1b : 0 < 1 - b := by linarith [hb.2]
  calc
    a / (1 - a) ≤ a / (1 - b) := div_le_div_of_nonneg_left ha.1 h1b (by linarith)
    _ < b / (1 - b) := div_lt_div_of_pos_right hab h1b

/-- Monotonicity of `t ↦ t / (1 - t)` on `[0, 1)`. -/
theorem div_one_sub_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    a / (1 - a) ≤ b / (1 - b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (div_one_sub_strictMono ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans hab, hb⟩ hlt).le

/-- Strict monotonicity of `t ↦ t / (1 - t)^2` on `[0, 1)`. -/
theorem div_one_sub_sq_strictMono : StrictMonoOn (fun t : ℝ ↦ t / (1 - t) ^ 2) (Ico 0 1) := by
  intro a ha b hb hab
  have h1b : 0 < 1 - b := by linarith [hb.2]
  have hden : (1 - b) ^ 2 ≤ (1 - a) ^ 2 := pow_le_pow_left₀ h1b.le (by linarith) 2
  calc
    a / (1 - a) ^ 2 ≤ a / (1 - b) ^ 2 :=
      div_le_div_of_nonneg_left ha.1 (pow_pos h1b 2) hden
    _ < b / (1 - b) ^ 2 := div_lt_div_of_pos_right hab (pow_pos h1b 2)

/-- Monotonicity of `t ↦ t / (1 - t)^2` on `[0, 1)`. -/
theorem div_one_sub_sq_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    a / (1 - a) ^ 2 ≤ b / (1 - b) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (div_one_sub_sq_strictMono ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans hab, hb⟩ hlt).le

/-- Strict monotonicity of `t ↦ t * (1 + t) / (1 - t)^3` on `[0, 1)`. -/
theorem mul_one_add_div_one_sub_cube_strictMono :
    StrictMonoOn (fun t : ℝ ↦ t * (1 + t) / (1 - t) ^ 3) (Ico 0 1) := by
  intro a ha b hb hab
  have h1b : 0 < 1 - b := by linarith [hb.2]
  have ha0 : 0 ≤ a * (1 + a) := mul_nonneg ha.1 (by linarith [ha.1])
  have hnum : a * (1 + a) < b * (1 + b) := by nlinarith [ha.1, hb.1]
  have hden : (1 - b) ^ 3 ≤ (1 - a) ^ 3 := pow_le_pow_left₀ h1b.le (by linarith) 3
  calc
    a * (1 + a) / (1 - a) ^ 3 ≤ a * (1 + a) / (1 - b) ^ 3 :=
      div_le_div_of_nonneg_left ha0 (pow_pos h1b 3) hden
    _ < b * (1 + b) / (1 - b) ^ 3 := div_lt_div_of_pos_right hnum (pow_pos h1b 3)

/-- Monotonicity of `t ↦ t * (1 + t) / (1 - t)^3` on `[0, 1)`. -/
theorem mul_one_add_div_one_sub_cube_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    a * (1 + a) / (1 - a) ^ 3 ≤ b * (1 + b) / (1 - b) ^ 3 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (mul_one_add_div_one_sub_cube_strictMono
      ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans hab, hb⟩ hlt).le

/-- Strict monotonicity of `t ↦ t * (1 + 4 * t + t^2) / (1 - t)^4` on `[0, 1)`. -/
theorem mul_poly_div_one_sub_four_strictMono :
    StrictMonoOn (fun t : ℝ ↦ t * (1 + 4 * t + t ^ 2) / (1 - t) ^ 4) (Ico 0 1) := by
  intro a ha b hb hab
  have h1b : 0 < 1 - b := by linarith [hb.2]
  have hnum : a * (1 + 4 * a + a ^ 2) < b * (1 + 4 * b + b ^ 2) := by
    have hsq : a ^ 2 < b ^ 2 := sq_lt_sq' (by linarith [ha.1]) hab
    nlinarith [ha.1, hb.1, sq_nonneg a]
  have hden : (1 - b) ^ 4 ≤ (1 - a) ^ 4 := pow_le_pow_left₀ h1b.le (by linarith) 4
  have ha0 : 0 ≤ a * (1 + 4 * a + a ^ 2) := mul_nonneg ha.1 (by nlinarith [ha.1])
  calc
    a * (1 + 4 * a + a ^ 2) / (1 - a) ^ 4
        ≤ a * (1 + 4 * a + a ^ 2) / (1 - b) ^ 4 :=
          div_le_div_of_nonneg_left ha0 (pow_pos h1b 4) hden
    _ < b * (1 + 4 * b + b ^ 2) / (1 - b) ^ 4 := div_lt_div_of_pos_right hnum (pow_pos h1b 4)

/-- Monotonicity of `t ↦ t * (1 + 4 * t + t^2) / (1 - t)^4` on `[0, 1)`. -/
theorem mul_poly_div_one_sub_four_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    a * (1 + 4 * a + a ^ 2) / (1 - a) ^ 4 ≤ b * (1 + 4 * b + b ^ 2) / (1 - b) ^ 4 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (mul_poly_div_one_sub_four_strictMono ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans hab, hb⟩ hlt).le

/-- Strict monotonicity of `t ↦ t^N / (1 - t)` on `[0, 1)` for `1 ≤ N`. -/
theorem pow_div_one_sub_strictMono {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (fun t : ℝ ↦ t ^ N / (1 - t)) (Ico 0 1) := by
  intro a ha b hb hab
  have h1b : 0 < 1 - b := by linarith [hb.2]
  have hpow : a ^ N < b ^ N := pow_lt_pow_left₀ hab ha.1 (by omega)
  calc
    a ^ N / (1 - a) ≤ a ^ N / (1 - b) :=
      div_le_div_of_nonneg_left (pow_nonneg ha.1 N) h1b (by linarith)
    _ < b ^ N / (1 - b) := div_lt_div_of_pos_right hpow h1b

/-- Monotonicity of `t ↦ t^N / (1 - t)` on `[0, 1)` for `1 ≤ N`. -/
theorem pow_div_one_sub_mono {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < 1) : a ^ N / (1 - a) ≤ b ^ N / (1 - b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (pow_div_one_sub_strictMono hN ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans hab, hb⟩ hlt).le

/-- Algebraic decomposition of the SHU tail majorant formula:
`t^N * (N + t - N * t) / (1 - t)^2 = N * (t^N / (1 - t)) + t^(N+1) / (1 - t)^2`. -/
theorem tail_shu_formula_eq (N : ℕ) {t : ℝ} (ht : 1 - t ≠ 0) :
    t ^ N * (N + t - N * t) / (1 - t) ^ 2 =
      (N : ℝ) * (t ^ N / (1 - t)) + t ^ (N + 1) / (1 - t) ^ 2 := by
  rw [pow_succ]
  field_simp [ht]
  ring

/-- Strict monotonicity of `t ↦ t^N * (N + t - N * t) / (1 - t)^2` on `[0, 1)` for `1 ≤ N`. -/
theorem tail_shu_strictMono {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (fun t : ℝ ↦ t ^ N * (N + t - N * t) / (1 - t) ^ 2) (Ico 0 1) := by
  intro a ha b hb hab
  have ha_ne : 1 - a ≠ 0 := by linarith [ha.2]
  have hb_ne : 1 - b ≠ 0 := by linarith [hb.2]
  dsimp only
  rw [tail_shu_formula_eq N ha_ne, tail_shu_formula_eq N hb_ne]
  have h1 : (N : ℝ) * (a ^ N / (1 - a)) < (N : ℝ) * (b ^ N / (1 - b)) :=
    mul_lt_mul_of_pos_left (pow_div_one_sub_strictMono hN ha hb hab) (by exact_mod_cast hN)
  have h2 : a ^ (N + 1) / (1 - a) ^ 2 < b ^ (N + 1) / (1 - b) ^ 2 := by
    have h1b : 0 < (1 - b) ^ 2 := sq_pos_of_pos (by linarith [hb.2])
    have hpow : a ^ (N + 1) < b ^ (N + 1) :=
      pow_lt_pow_left₀ hab ha.1 (Nat.succ_ne_zero N)
    calc
      a ^ (N + 1) / (1 - a) ^ 2 ≤ a ^ (N + 1) / (1 - b) ^ 2 :=
        div_le_div_of_nonneg_left (pow_nonneg ha.1 _) h1b
          (pow_le_pow_left₀ (by linarith [hb.2]) (by linarith) 2)
      _ < b ^ (N + 1) / (1 - b) ^ 2 := div_lt_div_of_pos_right hpow h1b
  exact add_lt_add h1 h2

/-- Monotonicity of `t ↦ t^N * (N + t - N * t) / (1 - t)^2` on `[0, 1)` for `1 ≤ N`. -/
theorem tail_shu_mono {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    a ^ N * (N + a - N * a) / (1 - a) ^ 2 ≤ b ^ N * (N + b - N * b) / (1 - b) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (tail_shu_strictMono hN ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans hab, hb⟩ hlt).le

end BoundsAndMonotonicity

/-! ### Extremal evaluations on `Complex.koebeFun` and `Complex.convexHalfPlaneFun` -/

section ExtremalEvaluations

/-- Exact Taylor coefficients of `Complex.koebeFun`:
`Complex.taylorCoeff Complex.koebeFun n = n`. -/
theorem taylorCoeff_koebeFun (n : ℕ) :
    Complex.taylorCoeff Complex.koebeFun n = (n : ℂ) := by
  rw [taylorCoeff_eq_div]
  have hev : Complex.koebeFun =ᶠ[𝓝 (0 : ℂ)] Complex.rotatedKoebeFun 0 :=
    Filter.Eventually.of_forall fun z ↦ (Complex.rotatedKoebeFun_zero z).symm
  rw [hev.iteratedDeriv_eq n, Complex.iteratedDeriv_rotatedKoebeFun_zero_div_factorial 0 n]
  cases n <;> simp

/-- Exact Taylor coefficients of `Complex.convexHalfPlaneFun`: `0` at `n = 0` and `1` for
`1 ≤ n`. -/
theorem taylorCoeff_convexHalfPlaneFun (n : ℕ) :
    Complex.taylorCoeff Complex.convexHalfPlaneFun n = if n = 0 then 0 else 1 := by
  cases n with
  | zero => rw [Complex.taylorCoeff_zero]; simp [Complex.convexHalfPlaneFun_apply]
  | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [taylorCoeff_eq_div]
      exact Complex.iteratedDeriv_convexHalfPlaneFun_zero_div_factorial (Nat.succ_pos k)

/-- Exact Bohr majorant of `Complex.koebeFun` (`g = 0`) for `0 ≤ t < 1`. -/
theorem bohrMajorantPair_koebeFun {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    bohrMajorantPair Complex.koebeFun (fun _ ↦ 0) t = t / (1 - t) ^ 2 := by
  rw [bohrMajorantPair_apply, ← tsum_nat_mul_pow ht0 ht1]
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeff_koebeFun, taylorCoeff_eq_div]
  simp

/-- Exact tail Bohr majorant of `Complex.koebeFun` (`g = 0`) for `0 ≤ t < 1`. -/
theorem tailMajorantPair_koebeFun (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    tailMajorantPair Complex.koebeFun (fun _ ↦ 0) N t =
      t ^ N * (N + t - N * t) / (1 - t) ^ 2 := by
  rw [tailMajorantPair_apply, ← tsum_tail_mul_pow ht0 ht1 N]
  refine tsum_congr fun n ↦ ?_
  split_ifs
  · rw [taylorCoeff_koebeFun, taylorCoeff_eq_div]; simp
  · rfl

/-- Exact Bohr majorant of `Complex.convexHalfPlaneFun` (`g = 0`) for `0 ≤ t < 1`. -/
theorem bohrMajorantPair_convexHalfPlaneFun {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    bohrMajorantPair Complex.convexHalfPlaneFun (fun _ ↦ 0) t = t / (1 - t) := by
  have htail : (∑' n : ℕ, if 1 ≤ n then t ^ n else 0) = t / (1 - t) := by
    rw [tsum_tail_pow ht0 ht1 1, pow_one]
  rw [bohrMajorantPair_apply, ← htail]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | zero => rw [taylorCoeff_convexHalfPlaneFun, taylorCoeff_eq_div]; simp
  | succ k => rw [taylorCoeff_convexHalfPlaneFun, taylorCoeff_eq_div]; simp

/-- Exact tail Bohr majorant of `Complex.convexHalfPlaneFun` (`g = 0`, `1 ≤ N`) for
`0 ≤ t < 1`. -/
theorem tailMajorantPair_convexHalfPlaneFun {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    tailMajorantPair Complex.convexHalfPlaneFun (fun _ ↦ 0) N t = t ^ N / (1 - t) := by
  rw [tailMajorantPair_apply, ← tsum_tail_pow ht0 ht1 N]
  refine tsum_congr fun n ↦ ?_
  split_ifs with h
  · have hn : n ≠ 0 := by omega
    rw [taylorCoeff_convexHalfPlaneFun, taylorCoeff_eq_div]
    simp [hn]
  · rfl

/-- Action of `harmonicD` on an analytic function on `Metric.ball 0 1`. -/
theorem harmonicD_of_analytic {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : harmonicD f w = w * deriv f w := by
  have heq : Set.EqOn f (fun z ↦ f z + conj (0 : ℂ)) (ball (0 : ℂ) 1) := fun z _ ↦ by simp
  rw [harmonicD_congr_eqOn isOpen_ball heq hw,
    harmonicD_add_conj (hf w hw).differentiableAt (differentiableAt_const (0 : ℂ))]
  simp

/-- Action of `harmonicScriptD` on an analytic function on `Metric.ball 0 1`. -/
theorem harmonicScriptD_of_analytic {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : harmonicScriptD f w = w * deriv f w := by
  have heq : Set.EqOn f (fun z ↦ f z + conj (0 : ℂ)) (ball (0 : ℂ) 1) := fun z _ ↦ by simp
  rw [harmonicScriptD_congr_eqOn isOpen_ball heq hw,
    harmonicScriptD_add_conj (hf w hw).differentiableAt (differentiableAt_const (0 : ℂ))]
  simp

/-- Action of `harmonicD2` on an analytic function on `Metric.ball 0 1`. -/
theorem harmonicD2_of_analytic {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicD2 f w = w * deriv (fun u ↦ u * deriv f u) w := by
  have heq : Set.EqOn f (fun z ↦ f z + conj (0 : ℂ)) (ball (0 : ℂ) 1) := fun z _ ↦ by simp
  rw [harmonicD2_congr_eqOn isOpen_ball heq hw,
    harmonicD2_add_conj (hf w hw) analyticAt_const]
  simp

/-- Action of `harmonicScriptD2` on an analytic function on `Metric.ball 0 1`. -/
theorem harmonicScriptD2_of_analytic {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicScriptD2 f w = w * deriv (fun u ↦ u * deriv f u) w := by
  have heq : Set.EqOn f (fun z ↦ f z + conj (0 : ℂ)) (ball (0 : ℂ) 1) := fun z _ ↦ by simp
  rw [harmonicScriptD2_congr_eqOn isOpen_ball heq hw,
    harmonicScriptD2_add_conj (hf w hw) analyticAt_const]
  simp

private lemma one_sub_ne_zero_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 :=
  (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hw)).ne_zero

/-- Exact evaluation of `harmonicD` on `Complex.koebeFun` for `w ∈ Metric.ball 0 1`. -/
theorem harmonicD_koebeFun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicD Complex.koebeFun w = w * (1 + w) / (1 - w) ^ 3 := by
  have hk := Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball
  have h1w : 1 - Complex.exp ((0 : ℝ) * Complex.I) * w ≠ 0 := by
    simpa using one_sub_ne_zero_ball hw
  have hd : deriv Complex.koebeFun w = (1 + w) / (1 - w) ^ 3 := by
    have hev : Complex.koebeFun =ᶠ[𝓝 w] Complex.rotatedKoebeFun 0 :=
      Filter.Eventually.of_forall fun z ↦ (Complex.rotatedKoebeFun_zero z).symm
    rw [hev.deriv_eq, (Complex.hasDerivAt_rotatedKoebeFun 0 h1w).deriv]
    simp
  rw [harmonicD_of_analytic hk hw, hd, mul_div_assoc']

/-- Exact evaluation of `harmonicScriptD` on `Complex.koebeFun` for `w ∈ Metric.ball 0 1`. -/
theorem harmonicScriptD_koebeFun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicScriptD Complex.koebeFun w = w * (1 + w) / (1 - w) ^ 3 := by
  have hk := Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball
  rw [harmonicScriptD_of_analytic hk hw, ← harmonicD_of_analytic hk hw, harmonicD_koebeFun hw]

/-- Exact evaluation of `harmonicD2` on `Complex.koebeFun` for `w ∈ Metric.ball 0 1`. -/
theorem harmonicD2_koebeFun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicD2 Complex.koebeFun w = w * (1 + 4 * w + w ^ 2) / (1 - w) ^ 4 := by
  have hk := Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball
  have hev : (fun u ↦ u * deriv Complex.koebeFun u) =ᶠ[𝓝 w]
      fun u ↦ u * (1 + u) / (1 - u) ^ 3 := by
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    rw [← harmonicD_of_analytic hk hu, harmonicD_koebeFun hu]
  have hne := one_sub_ne_zero_ball hw
  have dnum : HasDerivAt (fun u : ℂ ↦ u * (1 + u)) (1 + 2 * w) w := by
    simpa using ((hasDerivAt_id' w).fun_mul ((hasDerivAt_id' w).const_add 1)).congr_deriv
      (by ring : 1 * (1 + w) + w * 1 = 1 + 2 * w)
  have dden : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ 3) (-3 * (1 - w) ^ 2) w := by
    have hs : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) w := by
      simpa using (hasDerivAt_id' w).const_sub 1
    exact (hs.fun_pow 3).congr_deriv (by ring)
  have hd : HasDerivAt (fun u : ℂ ↦ u * (1 + u) / (1 - u) ^ 3)
      ((1 + 4 * w + w ^ 2) / (1 - w) ^ 4) w := by
    refine (dnum.div dden (pow_ne_zero 3 hne)).congr_deriv ?_
    field_simp [hne]; ring
  rw [harmonicD2_of_analytic hk hw, hev.deriv_eq, hd.deriv, mul_div_assoc']

/-- Exact evaluation of `harmonicScriptD2` on `Complex.koebeFun` for `w ∈ Metric.ball 0 1`. -/
theorem harmonicScriptD2_koebeFun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicScriptD2 Complex.koebeFun w = w * (1 + 4 * w + w ^ 2) / (1 - w) ^ 4 := by
  have hk := Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball
  rw [harmonicScriptD2_of_analytic hk hw, ← harmonicD2_of_analytic hk hw, harmonicD2_koebeFun hw]

/-- Exact evaluation of `harmonicD` on `Complex.convexHalfPlaneFun` for `w ∈ Metric.ball 0 1`. -/
theorem harmonicD_convexHalfPlaneFun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicD Complex.convexHalfPlaneFun w = w / (1 - w) ^ 2 := by
  have hl := Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht.differentiableOn.analyticOnNhd
    isOpen_ball
  have hne := one_sub_ne_zero_ball hw
  have dsub : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) w := by
    simpa using (hasDerivAt_id' w).const_sub 1
  have hd : HasDerivAt Complex.convexHalfPlaneFun ((1 - w) ^ 2)⁻¹ w := by
    rw [Complex.convexHalfPlaneFun_def]
    exact ((hasDerivAt_id' w).div dsub hne).congr_deriv (by field_simp [hne]; ring)
  rw [harmonicD_of_analytic hl hw, hd.deriv, div_eq_mul_inv]

/-- Exact evaluation of `harmonicScriptD` on `Complex.convexHalfPlaneFun` for
`w ∈ Metric.ball 0 1`. -/
theorem harmonicScriptD_convexHalfPlaneFun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicScriptD Complex.convexHalfPlaneFun w = w / (1 - w) ^ 2 := by
  have hl := Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht.differentiableOn.analyticOnNhd
    isOpen_ball
  rw [harmonicScriptD_of_analytic hl hw, ← harmonicD_of_analytic hl hw,
    harmonicD_convexHalfPlaneFun hw]

/-- Exact evaluation of `harmonicD2` on `Complex.convexHalfPlaneFun` for `w ∈ Metric.ball 0 1`. -/
theorem harmonicD2_convexHalfPlaneFun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicD2 Complex.convexHalfPlaneFun w = w * (1 + w) / (1 - w) ^ 3 := by
  have hl := Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht.differentiableOn.analyticOnNhd
    isOpen_ball
  have hev : (fun u ↦ u * deriv Complex.convexHalfPlaneFun u) =ᶠ[𝓝 w]
      fun u ↦ u / (1 - u) ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    rw [← harmonicD_of_analytic hl hu, harmonicD_convexHalfPlaneFun hu]
  have hne := one_sub_ne_zero_ball hw
  have dsub : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) w := by
    simpa using (hasDerivAt_id' w).const_sub 1
  have dden : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ 2) (-2 * (1 - w)) w :=
    (dsub.fun_pow 2).congr_deriv (by ring)
  have hd : HasDerivAt (fun u : ℂ ↦ u / (1 - u) ^ 2) ((1 + w) / (1 - w) ^ 3) w := by
    refine ((hasDerivAt_id' w).div dden (pow_ne_zero 2 hne)).congr_deriv ?_
    field_simp [hne]; ring
  rw [harmonicD2_of_analytic hl hw, hev.deriv_eq, hd.deriv, mul_div_assoc']

/-- Exact evaluation of `harmonicScriptD2` on `Complex.convexHalfPlaneFun` for
`w ∈ Metric.ball 0 1`. -/
theorem harmonicScriptD2_convexHalfPlaneFun {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicScriptD2 Complex.convexHalfPlaneFun w = w * (1 + w) / (1 - w) ^ 3 := by
  have hl := Complex.isConvexAnalytic_convexHalfPlaneFun.isSchlicht.differentiableOn.analyticOnNhd
    isOpen_ball
  rw [harmonicScriptD2_of_analytic hl hw, ← harmonicD2_of_analytic hl hw,
    harmonicD2_convexHalfPlaneFun hw]

/-- Exact evaluation of `harmonicCombD` on `Complex.koebeFun` for `w ∈ Metric.ball 0 1`. -/
theorem harmonicCombD_koebeFun (lam : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicCombD lam Complex.koebeFun w =
      ((1 - lam : ℝ) : ℂ) * w / (1 - w) ^ 2 + (lam : ℂ) * (w * (1 + w)) / (1 - w) ^ 3 := by
  rw [harmonicCombD_apply, Complex.koebeFun_apply, harmonicD_koebeFun hw]
  ring

/-- Exact evaluation of `harmonicCombScriptD` on `Complex.koebeFun` for `w ∈ Metric.ball 0 1`. -/
theorem harmonicCombScriptD_koebeFun (lam : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicCombScriptD lam Complex.koebeFun w =
      ((1 - lam : ℝ) : ℂ) * w / (1 - w) ^ 2 + (lam : ℂ) * (w * (1 + w)) / (1 - w) ^ 3 := by
  rw [harmonicCombScriptD_apply, Complex.koebeFun_apply, harmonicScriptD_koebeFun hw]
  ring

/-- Exact evaluation of `harmonicCombD` on `Complex.convexHalfPlaneFun` for
`w ∈ Metric.ball 0 1`. -/
theorem harmonicCombD_convexHalfPlaneFun (lam : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicCombD lam Complex.convexHalfPlaneFun w =
      ((1 - lam : ℝ) : ℂ) * w / (1 - w) + (lam : ℂ) * w / (1 - w) ^ 2 := by
  rw [harmonicCombD_apply, Complex.convexHalfPlaneFun_apply, harmonicD_convexHalfPlaneFun hw]
  ring

/-- Exact evaluation of `harmonicCombScriptD` on `Complex.convexHalfPlaneFun` for
`w ∈ Metric.ball 0 1`. -/
theorem harmonicCombScriptD_convexHalfPlaneFun (lam : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    harmonicCombScriptD lam Complex.convexHalfPlaneFun w =
      ((1 - lam : ℝ) : ℂ) * w / (1 - w) + (lam : ℂ) * w / (1 - w) ^ 2 := by
  rw [harmonicCombScriptD_apply, Complex.convexHalfPlaneFun_apply,
    harmonicScriptD_convexHalfPlaneFun hw]
  ring

end ExtremalEvaluations

end Papers.arxiv_2511_11064
