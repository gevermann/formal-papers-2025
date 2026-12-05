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

public import Papers.arxiv_2509_14500.CyclicPolygons

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2509_14500.BesselAndCirculant

/-!
# Polygonal Perimeter and Sharp Small-Wavenumber Non-Toeplitz Asymptotics

Euclidean perimeter for cyclic polygons, diagonal mass-matrix identity, Taylor expansion of the
regular-polygon mass matrix $\mathtt{M}^{\mathrm{reg}}$, and the sharp small-wavenumber
non-Toeplitz theorem proving that $\mathtt{M}^{\mathrm{reg}}$ is neither Toeplitz nor circulant
for all sufficiently small $\kappa > 0$ whenever $L \ge 3$, $p \ge 3$, and $p \nmid L$ (Section 4.1,
sharp Lemma 4.1 of Joseph Coyle and Nilima Nigam, *"The whys and hows of conditioning of DG plane
wave Trefftz methods: a single element"*, `arXiv:2509.14500v1`), under standard Lean axioms.

## Main declarations

- `CyclicPolygon.perimeter`, `CyclicPolygon.perimeter_def`, `CyclicPolygon.perimeter_pos`.
- `cyclicMassMatrix_diag_eq_perimeter`.
- `regMassMatrix_not_isToeplitz_eventually`.

## Source correspondence

- `CoyleNigamArxiv_2025.tex`, Section 4.1 (`\label{eq:regular_poly_M}`, Lemma 4.1, lines
  740–801): `CyclicPolygon.perimeter`, `cyclicMassMatrix_diag_eq_perimeter`,
  `regMassMatrix_not_isToeplitz_eventually`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex Filter MeasureTheory Set
open scoped BigOperators

/-! ### 1. Cyclic-Polygon Perimeter and Diagonal Identity -/

/-- Total Euclidean perimeter $\sum_{j=0}^{L-1} \int_{\theta_j}^{\theta_{j+1}} g_j(t)\,dt$ of
a cyclic polygon `P`. -/
def CyclicPolygon.perimeter {L : ℕ} (P : CyclicPolygon L) : ℝ :=
  ∑ j : Fin L, ∫ t in P.θ j..P.nextAngle j, P.edgeArcLength j t

/-- Definitional expansion of `CyclicPolygon.perimeter`. -/
theorem CyclicPolygon.perimeter_def {L : ℕ} (P : CyclicPolygon L) :
    P.perimeter = ∑ j : Fin L, ∫ t in P.θ j..P.nextAngle j, P.edgeArcLength j t := by rfl

private lemma CyclicPolygon.cos_mid_sub_ge {L : ℕ} (P : CyclicPolygon L) (j : Fin L)
    {t : ℝ} (ht : t ∈ Set.Icc (P.θ j) (P.nextAngle j)) :
    Real.cos ((P.nextAngle j - P.θ j) / 2) ≤ Real.cos ((P.nextAngle j + P.θ j) / 2 - t) := by
  let Δ := (P.nextAngle j - P.θ j) / 2
  let μ := (P.nextAngle j + P.θ j) / 2
  have hlt : P.θ j < P.nextAngle j := P.θ_lt_nextAngle j
  have hΔ_le : Δ ≤ Real.pi := by dsimp [Δ]; linarith [P.nextAngle_sub_θ_lt_pi j]
  have habs : |μ - t| ≤ Δ := abs_le.mpr ⟨by dsimp [μ, Δ]; linarith [ht.2],
    by dsimp [μ, Δ]; linarith [ht.1]⟩
  rw [← Real.cos_abs (μ - t)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hΔ_le habs

private lemma CyclicPolygon.edgeRadius_le_h {L : ℕ} (P : CyclicPolygon L) (j : Fin L)
    {t : ℝ} (ht : t ∈ Set.Icc (P.θ j) (P.nextAngle j)) :
    P.edgeRadius j t ≤ P.h := by
  rw [CyclicPolygon.edgeRadius_def]
  have hcos_Δ : 0 < Real.cos ((P.nextAngle j - P.θ j) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [P.θ_lt_nextAngle j, Real.pi_pos],
      by linarith [P.nextAngle_sub_θ_lt_pi j]⟩
  have hcos_t : 0 < Real.cos ((P.nextAngle j + P.θ j) / 2 - t) :=
    lt_of_lt_of_le hcos_Δ (P.cos_mid_sub_ge j ht)
  rw [mul_div_assoc, mul_le_iff_le_one_right P.h_pos, div_le_one hcos_t]
  exact P.cos_mid_sub_ge j ht

private lemma CyclicPolygon.edgeArcLength_nonneg {L : ℕ} (P : CyclicPolygon L) (j : Fin L)
    (t : ℝ) : 0 ≤ P.edgeArcLength j t := by
  rw [CyclicPolygon.edgeArcLength_def]
  exact div_nonneg (mul_nonneg P.h_pos.le (abs_nonneg _)) (sq_nonneg _)

private lemma CyclicPolygon.continuousOn_edgeRadius {L : ℕ} (P : CyclicPolygon L) (j : Fin L) :
    ContinuousOn (P.edgeRadius j) (Set.Icc (P.θ j) (P.nextAngle j)) := by
  have heq : P.edgeRadius j = fun t : ℝ ↦
      P.h * Real.cos ((P.nextAngle j - P.θ j) / 2) /
        Real.cos ((P.nextAngle j + P.θ j) / 2 - t) :=
    funext (P.edgeRadius_def j)
  rw [heq]
  have hcos_Δ : 0 < Real.cos ((P.nextAngle j - P.θ j) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [P.θ_lt_nextAngle j, Real.pi_pos],
      by linarith [P.nextAngle_sub_θ_lt_pi j]⟩
  refine ContinuousOn.div continuousOn_const
    ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousOn) fun t ht ↦ ?_
  exact (lt_of_lt_of_le hcos_Δ (P.cos_mid_sub_ge j ht)).ne'

private lemma CyclicPolygon.continuousOn_edgeArcLength {L : ℕ} (P : CyclicPolygon L)
    (j : Fin L) : ContinuousOn (P.edgeArcLength j) (Set.Icc (P.θ j) (P.nextAngle j)) := by
  have heq : P.edgeArcLength j = fun t : ℝ ↦
      P.h * |Real.cos ((P.nextAngle j - P.θ j) / 2)| /
        (Real.cos ((P.nextAngle j + P.θ j) / 2 - t)) ^ 2 :=
    funext (P.edgeArcLength_def j)
  rw [heq]
  have hcos_Δ : 0 < Real.cos ((P.nextAngle j - P.θ j) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [P.θ_lt_nextAngle j, Real.pi_pos],
      by linarith [P.nextAngle_sub_θ_lt_pi j]⟩
  refine ContinuousOn.div continuousOn_const
    (((Real.continuous_cos.comp (continuous_const.sub continuous_id)).pow 2).continuousOn)
    fun t ht ↦ ?_
  exact pow_ne_zero 2 (lt_of_lt_of_le hcos_Δ (P.cos_mid_sub_ge j ht)).ne'

private lemma CyclicPolygon.intervalIntegrable_edgeArcLength {L : ℕ} (P : CyclicPolygon L)
    (j : Fin L) : IntervalIntegrable (P.edgeArcLength j) volume (P.θ j) (P.nextAngle j) :=
  (P.continuousOn_edgeArcLength j).intervalIntegrable_of_Icc (P.θ_lt_nextAngle j).le

/-- Every cyclic polygon `P` (`L ≥ 3`, `h > 0`) has strictly positive perimeter. -/
theorem CyclicPolygon.perimeter_pos {L : ℕ} (P : CyclicPolygon L) : 0 < P.perimeter := by
  let j₀ : Fin L := ⟨0, Nat.lt_of_lt_of_le (by decide) P.three_le⟩
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin L)),
      0 ≤ ∫ t in P.θ j..P.nextAngle j, P.edgeArcLength j t := fun j _ ↦
    intervalIntegral.integral_nonneg (P.θ_lt_nextAngle j).le fun t _ ↦
      P.edgeArcLength_nonneg j t
  have hlt : P.θ j₀ < P.nextAngle j₀ := P.θ_lt_nextAngle j₀
  have hcos_Δ : 0 < Real.cos ((P.nextAngle j₀ - P.θ j₀) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hlt, Real.pi_pos],
      by linarith [P.nextAngle_sub_θ_lt_pi j₀]⟩
  have hlow_on : ∀ t ∈ Set.Icc (P.θ j₀) (P.nextAngle j₀),
      P.h * Real.cos ((P.nextAngle j₀ - P.θ j₀) / 2) ≤ P.edgeArcLength j₀ t := fun t ht ↦ by
    rw [CyclicPolygon.edgeArcLength_def, abs_of_pos hcos_Δ]
    have hpos : 0 < Real.cos ((P.nextAngle j₀ + P.θ j₀) / 2 - t) :=
      lt_of_lt_of_le hcos_Δ (P.cos_mid_sub_ge j₀ ht)
    have hsq : Real.cos ((P.nextAngle j₀ + P.θ j₀) / 2 - t) ^ 2 ≤ 1 :=
      Real.cos_sq_le_one ((P.nextAngle j₀ + P.θ j₀) / 2 - t)
    exact (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
      (mul_le_of_le_one_right (mul_pos P.h_pos hcos_Δ).le hsq)
  have hj₀_pos : 0 < ∫ t in P.θ j₀..P.nextAngle j₀, P.edgeArcLength j₀ t := by
    have hconst : (∫ _ in P.θ j₀..P.nextAngle j₀,
        P.h * Real.cos ((P.nextAngle j₀ - P.θ j₀) / 2)) =
        (P.nextAngle j₀ - P.θ j₀) * (P.h * Real.cos ((P.nextAngle j₀ - P.θ j₀) / 2)) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hle_int := intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
      (P.intervalIntegrable_edgeArcLength j₀) hlow_on
    rw [hconst] at hle_int
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hlt) (mul_pos P.h_pos hcos_Δ)) hle_int
  rw [CyclicPolygon.perimeter_def]
  exact lt_of_lt_of_le hj₀_pos (Finset.single_le_sum hnonneg (Finset.mem_univ j₀))

/-- On the diagonal `m = ℓ`, `cyclicMassMatrix P κ p m m` equals `(P.perimeter : ℂ)`. -/
theorem cyclicMassMatrix_diag_eq_perimeter {L : ℕ} (P : CyclicPolygon L) (κ : ℝ) {p : ℕ}
    (m : Fin p) : cyclicMassMatrix P κ p m m = (P.perimeter : ℂ) := by
  rw [cyclicMassMatrix_apply, CyclicPolygon.perimeter_def]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [sub_self, aCoeff_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul, intervalIntegral.integral_ofReal]

/-! ### 2. Taylor Expansion and Sharp Non-Toeplitz Theorem for Regular Polygons -/

private def regRadius (h : ℝ) (L : ℕ) (u : ℝ) : ℝ :=
  h * Real.cos (Real.pi / (L : ℝ)) / Real.cos u

private def regArcLength (h : ℝ) (L : ℕ) (u : ℝ) : ℝ :=
  h * Real.cos (Real.pi / (L : ℝ)) / Real.cos u ^ 2

private lemma reg_delta_bounds {L : ℕ} (hL : 3 ≤ L) :
    0 < Real.pi / (L : ℝ) ∧ Real.pi / (L : ℝ) ≤ Real.pi / 3 ∧
      0 < Real.cos (Real.pi / (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL
  have h1 : 0 < Real.pi / (L : ℝ) := div_pos Real.pi_pos hLpos
  have h2 : Real.pi / (L : ℝ) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hL3
  have h3 : 0 < Real.cos (Real.pi / (L : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨h1, h2, h3⟩

private lemma regRadius_bounds {h : ℝ} (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L) {u : ℝ}
    (hu : u ∈ Set.Icc (-(Real.pi / (L : ℝ))) (Real.pi / (L : ℝ))) :
    0 < regRadius h L u ∧ regRadius h L u ≤ h ∧
      Real.cos (Real.pi / (L : ℝ)) ≤ Real.cos u := by
  obtain ⟨hδ_pos, hδ_le, hcos_δ⟩ := reg_delta_bounds hL
  have habs : |u| ≤ Real.pi / (L : ℝ) := abs_le.mpr hu
  have hcos_le : Real.cos (Real.pi / (L : ℝ)) ≤ Real.cos u := by
    rw [← Real.cos_abs u]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u)
      (by linarith [Real.pi_pos]) habs
  have hcos_u : 0 < Real.cos u := lt_of_lt_of_le hcos_δ hcos_le
  refine ⟨div_pos (mul_pos hh hcos_δ) hcos_u, ?_, hcos_le⟩
  rw [regRadius, mul_div_assoc, mul_le_iff_le_one_right hh, div_le_one hcos_u]
  exact hcos_le

private lemma regArcLength_nonneg {h : ℝ} (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L) (u : ℝ) :
    0 ≤ regArcLength h L u := by
  rw [regArcLength]
  exact div_nonneg (mul_nonneg hh.le (reg_delta_bounds hL).2.2.le) (sq_nonneg _)

private lemma continuousOn_regRadius (h : ℝ) {L : ℕ} (hL : 3 ≤ L) :
    ContinuousOn (regRadius h L) (Set.Icc (-(Real.pi / (L : ℝ))) (Real.pi / (L : ℝ))) := by
  have heq : regRadius h L = fun u : ℝ ↦ h * Real.cos (Real.pi / (L : ℝ)) / Real.cos u := rfl
  rw [heq]
  have hcos_δ : 0 < Real.cos (Real.pi / (L : ℝ)) := (reg_delta_bounds hL).2.2
  refine ContinuousOn.div continuousOn_const Real.continuous_cos.continuousOn fun u hu ↦ ?_
  have habs : |u| ≤ Real.pi / (L : ℝ) := abs_le.mpr hu
  have hcos_le : Real.cos (Real.pi / (L : ℝ)) ≤ Real.cos u := by
    rw [← Real.cos_abs u]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u)
      (by linarith [(reg_delta_bounds hL).2.1, Real.pi_pos]) habs
  exact (lt_of_lt_of_le hcos_δ hcos_le).ne'

private lemma continuousOn_regArcLength (h : ℝ) {L : ℕ} (hL : 3 ≤ L) :
    ContinuousOn (regArcLength h L) (Set.Icc (-(Real.pi / (L : ℝ))) (Real.pi / (L : ℝ))) := by
  have heq : regArcLength h L = fun u : ℝ ↦ h * Real.cos (Real.pi / (L : ℝ)) / Real.cos u ^ 2 :=
    rfl
  rw [heq]
  have hcos_δ : 0 < Real.cos (Real.pi / (L : ℝ)) := (reg_delta_bounds hL).2.2
  refine ContinuousOn.div continuousOn_const
    ((Real.continuous_cos.pow 2).continuousOn) fun u hu ↦ ?_
  have habs : |u| ≤ Real.pi / (L : ℝ) := abs_le.mpr hu
  have hcos_le : Real.cos (Real.pi / (L : ℝ)) ≤ Real.cos u := by
    rw [← Real.cos_abs u]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u)
      (by linarith [(reg_delta_bounds hL).2.1, Real.pi_pos]) habs
  exact pow_ne_zero 2 (lt_of_lt_of_le hcos_δ hcos_le).ne'

private lemma regMassMatrix_eq_shifted_sum (h : ℝ) (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L) (κ : ℝ)
    {p : ℕ} (m ℓ : Fin p) :
    regMassMatrix h hh L hL κ p m ℓ =
      ∑ j : Fin L, ∫ u in (-(Real.pi / (L : ℝ)))..(Real.pi / (L : ℝ)),
        Complex.exp (Complex.I * (κ : ℂ) * ((regRadius h L u : ℝ) : ℂ) *
          (aCoeff p ((m.1 : ℤ) - ℓ.1) : ℂ) *
          (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) -
            (dirAngle p ((m.1 : ℤ) + ℓ.1) / 2 - Real.pi / (L : ℝ))) : ℂ)) *
          (regArcLength h L u : ℂ) := by
  let P := regularPolygon h hh L hL
  let δ := Real.pi / (L : ℝ)
  have hcos_δ : 0 < Real.cos δ := (reg_delta_bounds hL).2.2
  rw [regMassMatrix_def, cyclicMassMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let θj := 2 * Real.pi * (j.1 : ℝ) / (L : ℝ)
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hθ0 : P.θ j = -δ + (θj + δ) := by
    simp only [P, regularPolygon_θ, θj]; ring
  have hθ1 : P.nextAngle j = δ + (θj + δ) := by
    simp only [P, regularPolygon_nextAngle, θj, δ]
    field_simp [hLne]; ring
  have hcomp := intervalIntegral.integral_comp_add_right (fun t : ℝ ↦
    Complex.exp (Complex.I * (κ : ℂ) * (P.edgeRadius j t : ℂ) *
      (aCoeff p ((m.1 : ℤ) - ℓ.1) : ℂ) * (bCoeff p ((m.1 : ℤ) + ℓ.1) t : ℂ)) *
      (P.edgeArcLength j t : ℂ)) (θj + δ) (a := -δ) (b := δ)
  rw [← hθ0, ← hθ1] at hcomp
  change (∫ t in P.θ j..P.nextAngle j, _) = _
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hhalf : (P.nextAngle j - P.θ j) / 2 = δ := by
    simp only [P, regularPolygon_nextAngle, regularPolygon_θ, δ]
    field_simp [hLne]; ring
  have hmid : (P.nextAngle j + P.θ j) / 2 = θj + δ := by
    simp only [P, regularPolygon_nextAngle, regularPolygon_θ, θj, δ]
    field_simp [hLne]; ring
  have hr : P.edgeRadius j (u + (θj + δ)) = regRadius h L u := by
    rw [CyclicPolygon.edgeRadius_def, regularPolygon_h, hhalf, hmid]
    rw [show θj + δ - (u + (θj + δ)) = -u by ring, Real.cos_neg, regRadius]
  have hg : P.edgeArcLength j (u + (θj + δ)) = regArcLength h L u := by
    rw [CyclicPolygon.edgeArcLength_def, regularPolygon_h, hhalf, hmid]
    rw [show θj + δ - (u + (θj + δ)) = -u by ring, Real.cos_neg, abs_of_pos hcos_δ,
      regArcLength]
  have hb : bCoeff p ((m.1 : ℤ) + ℓ.1) (u + (θj + δ)) =
      Real.sin (u + θj - (dirAngle p ((m.1 : ℤ) + ℓ.1) / 2 - δ)) := by
    rw [bCoeff_def]; congr 1; ring
  rw [hr, hg, hb]

private lemma sum_pow_exp_two_pi_div (L : ℕ) (hL : 0 < L) (q : ℤ) :
    (∑ j : Fin L, (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (L : ℂ))) ^ j.1) =
      if (L : ℤ) ∣ q then (L : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (L : ℂ))
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have hw : w = 1 := by
      dsimp [w]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (((L : ℤ) * k : ℤ) : ℂ) / (L : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hLne],
        Complex.exp_int_mul_two_pi_mul_I]
    change ∑ j : Fin L, w ^ j.1 = (L : ℂ)
    simp [hw]
  · have hwL : w ^ L = 1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul,
        show (L : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) / (L : ℂ)) =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by field_simp [hLne],
        Complex.exp_int_mul_two_pi_mul_I]
    have hw_ne : w ≠ 1 := fun hw1 ↦ by
      rcases Complex.exp_eq_one_iff.mp hw1 with ⟨k, hk⟩
      have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hqk : (q : ℂ) = ((L : ℤ) * k : ℤ) := by
        apply mul_left_cancel₀ h2piI
        calc 2 * (Real.pi : ℂ) * Complex.I * (q : ℂ)
            = (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ) / (L : ℂ)) * (L : ℂ) := by
                field_simp [hLne]
          _ = 2 * (Real.pi : ℂ) * Complex.I * ((L : ℂ) * (k : ℂ)) := by rw [hk]; ring
          _ = 2 * (Real.pi : ℂ) * Complex.I * (((L : ℤ) * k : ℤ) : ℂ) := by push_cast; ring
      exact hdvd ⟨k, Int.cast_injective hqk⟩
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ w ^ j), geom_sum_eq hw_ne, hwL, sub_self, zero_div]

private lemma sin_real_pow_eq_sum (k : ℕ) (x : ℝ) :
    ((Real.sin x : ℂ) ^ k) =
      (2 * Complex.I)⁻¹ ^ k * ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℂ) * (-1 : ℂ) ^ (k - r) *
          Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by
  have hsin : (Real.sin x : ℂ) =
      (2 * Complex.I)⁻¹ * (Complex.exp ((x : ℂ) * Complex.I) +
        (-Complex.exp (-((x : ℂ) * Complex.I)))) := by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  rw [hsin, mul_pow, add_pow]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp : Complex.exp ((r : ℂ) * ((x : ℂ) * Complex.I)) *
      ((-1 : ℂ) ^ (k - r) * Complex.exp ((k - r : ℕ) * -((x : ℂ) * Complex.I))) =
      (-1 : ℂ) ^ (k - r) *
        Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    rw [Nat.cast_sub hrk]
    push_cast; ring
  calc Complex.exp ((r : ℂ) * ((x : ℂ) * Complex.I)) *
        ((-1 : ℂ) ^ (k - r) * Complex.exp ((k - r : ℕ) * -((x : ℂ) * Complex.I))) *
        (k.choose r : ℂ)
      = ((-1 : ℂ) ^ (k - r) *
          Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
          (k.choose r : ℂ) := by rw [hexp]
    _ = (k.choose r : ℂ) * (-1 : ℂ) ^ (k - r) *
          Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (x : ℂ) * Complex.I) := by ring

private lemma integral_reg_edge_exp_pm (h : ℝ) {L : ℕ} (hL : 3 ≤ L) (s : ℂ)
    (hs : s = Complex.I ∨ s = -Complex.I) :
    (∫ u in (-(Real.pi / (L : ℝ)))..(Real.pi / (L : ℝ)),
      ((regRadius h L u : ℝ) : ℂ) ^ L *
        Complex.exp (s * (L : ℂ) * (u : ℂ)) * (regArcLength h L u : ℂ)) =
      -((2 * (h : ℂ) ^ (L + 1) / ((L + 1 : ℕ) : ℂ)) *
        (Real.sin (Real.pi / (L : ℝ)) : ℂ)) := by
  let δ := Real.pi / (L : ℝ)
  have hL0 : 0 < L := by omega
  have hLneR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
  have hcos_δ : 0 < Real.cos δ := (reg_delta_bounds hL).2.2
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> simp [Complex.I_ne_zero]
  have hL1_ne : ((L + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L)
  have hexp_mul_s : ∀ x : ℝ,
      Complex.exp (s * (x : ℂ)) = (Real.cos x : ℂ) + s * (Real.sin x : ℂ) := fun x ↦ by
    rcases hs with rfl | rfl
    · rw [mul_comm Complex.I (x : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    · rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
  let c : ℂ := (h : ℂ) * (Real.cos δ : ℂ)
  let F : ℝ → ℂ := fun u ↦ c ^ (L + 1) * (1 + s * (Real.tan u : ℂ)) ^ (L + 1) /
    (s * ((L + 1 : ℕ) : ℂ))
  have hcos_on : ∀ u ∈ Set.uIcc (-δ) δ, Real.cos u ≠ 0 := fun u hu ↦ by
    rw [Set.uIcc_of_le (by linarith [(reg_delta_bounds hL).1])] at hu
    have habs : |u| ≤ δ := abs_le.mpr hu
    have hle : Real.cos δ ≤ Real.cos u := by
      rw [← Real.cos_abs u]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u)
        (by linarith [(reg_delta_bounds hL).2.1, Real.pi_pos]) habs
    exact (lt_of_lt_of_le hcos_δ hle).ne'
  have hderiv : ∀ u ∈ Set.uIcc (-δ) δ, HasDerivAt F
      (((regRadius h L u : ℝ) : ℂ) ^ L *
        Complex.exp (s * (L : ℂ) * (u : ℂ)) * (regArcLength h L u : ℂ)) u := by
    intro u hu
    have hcu := hcos_on u hu
    have htan_real : HasDerivAt (fun x : ℝ ↦ (Real.tan x : ℂ))
        ((1 / Real.cos u ^ 2 : ℝ) : ℂ) u := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_tan hcu)
      simpa [Function.comp_def, Complex.ofRealCLM_apply, one_div] using h1
    have htan_d : HasDerivAt (fun x : ℝ ↦ 1 + s * (Real.tan x : ℂ))
        (s * ((1 / Real.cos u ^ 2 : ℝ) : ℂ)) u := by
      simpa [Pi.add_def] using (hasDerivAt_const u (1 : ℂ)).add (htan_real.const_mul s)
    have hF := ((htan_d.pow (L + 1)).const_mul (c ^ (L + 1))).div_const
      (s * ((L + 1 : ℕ) : ℂ))
    refine hF.congr_deriv ?_
    have hexp_cos : (1 + s * (Real.tan u : ℂ)) =
        Complex.exp (s * (u : ℂ)) / (Real.cos u : ℂ) := by
      rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, hexp_mul_s u, add_div,
        div_self (Complex.ofReal_ne_zero.mpr hcu)]
      ring
    have hnorm : ((L + 1 : ℕ) : ℂ) * (s * ((1 / Real.cos u ^ 2 : ℝ) : ℂ)) /
        (s * ((L + 1 : ℕ) : ℂ)) = ((Real.cos u : ℂ) ^ 2)⁻¹ := by
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
      field_simp [hs_ne, hL1_ne, Complex.ofReal_ne_zero.mpr hcu]
    calc c ^ (L + 1) * (((L + 1 : ℕ) : ℂ) * (1 + s * (Real.tan u : ℂ)) ^ L *
            (s * ((1 / Real.cos u ^ 2 : ℝ) : ℂ))) / (s * ((L + 1 : ℕ) : ℂ))
        = c ^ (L + 1) * (1 + s * (Real.tan u : ℂ)) ^ L *
            (((L + 1 : ℕ) : ℂ) * (s * ((1 / Real.cos u ^ 2 : ℝ) : ℂ)) /
              (s * ((L + 1 : ℕ) : ℂ))) := by ring
      _ = c ^ (L + 1) * (Complex.exp (s * (u : ℂ)) / (Real.cos u : ℂ)) ^ L *
            ((Real.cos u : ℂ) ^ 2)⁻¹ := by rw [hexp_cos, hnorm]
      _ = ((regRadius h L u : ℝ) : ℂ) ^ L *
            Complex.exp (s * (L : ℂ) * (u : ℂ)) * (regArcLength h L u : ℂ) := by
          rw [div_pow, ← Complex.exp_nat_mul]
          simp only [regRadius, regArcLength, c, Complex.ofReal_div, Complex.ofReal_mul,
            Complex.ofReal_pow, pow_succ]
          rw [show (L : ℂ) * (s * (u : ℂ)) = s * (L : ℂ) * (u : ℂ) by ring]
          ring
  have hcont : ContinuousOn (fun u : ℝ ↦ ((regRadius h L u : ℝ) : ℂ) ^ L *
      Complex.exp (s * (L : ℂ) * (u : ℂ)) * (regArcLength h L u : ℂ)) (Set.uIcc (-δ) δ) := by
    have hIcc : Set.uIcc (-δ) δ = Set.Icc (-δ) δ :=
      Set.uIcc_of_le (by linarith [(reg_delta_bounds hL).1])
    rw [hIcc]
    have hr := (Complex.continuous_ofReal.comp_continuousOn (continuousOn_regRadius h hL)).pow L
    have hg := Complex.continuous_ofReal.comp_continuousOn (continuousOn_regArcLength h hL)
    exact (hr.mul (by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (s * (L : ℂ) * (u : ℂ))).continuousOn).mul hg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hcos_δC : (Real.cos δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_δ.ne'
  have hpt_pos : c ^ (L + 1) * (1 + s * (Real.tan δ : ℂ)) ^ (L + 1) =
      (h : ℂ) ^ (L + 1) * Complex.exp (s * ((L + 1 : ℕ) : ℂ) * (δ : ℂ)) := by
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div,
      show 1 + s * ((Real.sin δ : ℂ) / (Real.cos δ : ℂ)) =
        Complex.exp (s * (δ : ℂ)) / (Real.cos δ : ℂ) by
          rw [hexp_mul_s δ]; field_simp [hcos_δC],
      div_pow, ← Complex.exp_nat_mul]
    dsimp [c]; rw [mul_pow]
    have hc : (h : ℂ) ^ (L + 1) * (Real.cos δ : ℂ) ^ (L + 1) *
        (Complex.exp (((L + 1 : ℕ) : ℂ) * (s * (δ : ℂ))) / (Real.cos δ : ℂ) ^ (L + 1)) =
        (h : ℂ) ^ (L + 1) * Complex.exp (((L + 1 : ℕ) : ℂ) * (s * (δ : ℂ))) := by
      field_simp [pow_ne_zero (L + 1) hcos_δC]
    rw [hc,
      show ((L + 1 : ℕ) : ℂ) * (s * (δ : ℂ)) = s * ((L + 1 : ℕ) : ℂ) * (δ : ℂ) by ring]
  have hpt_neg : c ^ (L + 1) * (1 + s * (Real.tan (-δ) : ℂ)) ^ (L + 1) =
      (h : ℂ) ^ (L + 1) * Complex.exp (-(s * ((L + 1 : ℕ) : ℂ) * (δ : ℂ))) := by
    rw [Real.tan_eq_sin_div_cos, Real.cos_neg, Real.sin_neg, Complex.ofReal_div,
      Complex.ofReal_neg,
      show 1 + s * (-(Real.sin δ : ℂ) / (Real.cos δ : ℂ)) =
        Complex.exp (s * ((-δ : ℝ) : ℂ)) / (Real.cos δ : ℂ) by
          rw [hexp_mul_s (-δ), Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
          field_simp [hcos_δC],
      div_pow, ← Complex.exp_nat_mul]
    dsimp [c]; rw [mul_pow]
    have hc : (h : ℂ) ^ (L + 1) * (Real.cos δ : ℂ) ^ (L + 1) *
        (Complex.exp (((L + 1 : ℕ) : ℂ) * (s * ((-δ : ℝ) : ℂ))) /
          (Real.cos δ : ℂ) ^ (L + 1)) =
        (h : ℂ) ^ (L + 1) * Complex.exp (((L + 1 : ℕ) : ℂ) * (s * ((-δ : ℝ) : ℂ))) := by
      field_simp [pow_ne_zero (L + 1) hcos_δC]
    rw [hc]
    congr 2; push_cast; ring
  have hpi_add : ((L + 1 : ℕ) : ℝ) * δ = Real.pi + δ := by
    dsimp [δ]; push_cast; field_simp [hLneR]
  have hexp_pi : Complex.exp (s * (Real.pi : ℂ)) = -1 := by
    rcases hs with rfl | rfl
    · rw [mul_comm, Complex.exp_pi_mul_I]
    · rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hdiff : Complex.exp (s * ((L + 1 : ℕ) : ℂ) * (δ : ℂ)) -
      Complex.exp (-(s * ((L + 1 : ℕ) : ℂ) * (δ : ℂ))) = -(2 * s * (Real.sin δ : ℂ)) := by
    have ha1 : s * ((L + 1 : ℕ) : ℂ) * (δ : ℂ) = s * (Real.pi : ℂ) + s * (δ : ℂ) := by
      rw [mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hpi_add, Complex.ofReal_add]
      ring
    have ha2 : -(s * ((L + 1 : ℕ) : ℂ) * (δ : ℂ)) = -(s * (Real.pi : ℂ)) + -(s * (δ : ℂ)) := by
      rw [ha1]; ring
    have hexp_neg_pi : Complex.exp (-(s * (Real.pi : ℂ))) = -1 := by
      rw [Complex.exp_neg, hexp_pi, inv_neg, inv_one]
    rw [ha2, ha1, Complex.exp_add, Complex.exp_add, hexp_pi, hexp_neg_pi]
    have hsin_s : Complex.exp (s * (δ : ℂ)) - Complex.exp (-(s * (δ : ℂ))) =
        2 * s * (Real.sin δ : ℂ) := by
      rw [hexp_mul_s δ, show -(s * (δ : ℂ)) = s * ((-δ : ℝ) : ℂ) by push_cast; ring,
        hexp_mul_s (-δ), Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    linear_combination -hsin_s
  dsimp only [F]
  rw [← sub_div, hpt_pos, hpt_neg, ← mul_sub, hdiff]
  field_simp [hs_ne]
  ring

private def regTaylorCoeff (h : ℝ) (L k : ℕ) (ψ : ℝ) : ℂ :=
  ∑ j : Fin L, ∫ u in (-(Real.pi / (L : ℝ)))..(Real.pi / (L : ℝ)),
    ((regRadius h L u : ℝ) : ℂ) ^ k *
      (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ) ^ k *
      (regArcLength h L u : ℂ)

private lemma regTaylorCoeff_eq_sum_range (h : ℝ) {L : ℕ} (hL : 3 ≤ L) (k : ℕ) (ψ : ℝ) :
    regTaylorCoeff h L k ψ =
      (2 * Complex.I)⁻¹ ^ k * ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℂ) * (-1 : ℂ) ^ (k - r) *
          (if (L : ℤ) ∣ (2 * (r : ℤ) - (k : ℤ)) then (L : ℂ) else 0) *
          Complex.exp (-(((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * Complex.I)) *
          ∫ u in (-(Real.pi / (L : ℝ)))..(Real.pi / (L : ℝ)),
            ((regRadius h L u : ℝ) : ℂ) ^ k *
              Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I) *
              (regArcLength h L u : ℂ) := by
  let δ := Real.pi / (L : ℝ)
  have hL0 : 0 < L := by omega
  have hIcc : Set.uIcc (-δ) δ = Set.Icc (-δ) δ :=
    Set.uIcc_of_le (by linarith [(reg_delta_bounds hL).1])
  have hr_cont : ContinuousOn (fun u : ℝ ↦ ((regRadius h L u : ℝ) : ℂ) ^ k *
      (regArcLength h L u : ℂ)) (Set.uIcc (-δ) δ) := by
    rw [hIcc]
    exact ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_regRadius h hL)).pow k).mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_regArcLength h hL))
  have hexpand : ∀ j : Fin L, (∫ u in (-δ)..δ, ((regRadius h L u : ℝ) : ℂ) ^ k *
      (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ) ^ k *
      (regArcLength h L u : ℂ)) =
      ∑ r ∈ Finset.range (k + 1),
        ((2 * Complex.I)⁻¹ ^ k * (k.choose r : ℂ) * (-1 : ℂ) ^ (k - r) *
          (Complex.exp (2 * Real.pi * Complex.I * ((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) /
            (L : ℂ))) ^ j.1 *
          Complex.exp (-(((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * Complex.I))) *
          ∫ u in (-δ)..δ, ((regRadius h L u : ℝ) : ℂ) ^ k *
            Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I) *
            (regArcLength h L u : ℂ) := by
    intro j
    have hsplit : ∀ u : ℝ, ((regRadius h L u : ℝ) : ℂ) ^ k *
        (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ) ^ k *
        (regArcLength h L u : ℂ) =
        ∑ r ∈ Finset.range (k + 1),
          ((2 * Complex.I)⁻¹ ^ k * (k.choose r : ℂ) * (-1 : ℂ) ^ (k - r) *
            (Complex.exp (2 * Real.pi * Complex.I * ((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) /
              (L : ℂ))) ^ j.1 *
            Complex.exp (-(((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * Complex.I))) *
            (((regRadius h L u : ℝ) : ℂ) ^ k *
              Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I) *
              (regArcLength h L u : ℂ)) := fun u ↦ by
      rw [sin_real_pow_eq_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      set q : ℤ := 2 * (r : ℤ) - (k : ℤ)
      have hexp : Complex.exp ((q : ℂ) *
          ((u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ : ℝ) : ℂ) * Complex.I) =
          (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (L : ℂ))) ^ j.1 *
            Complex.exp (-((q : ℂ) * (ψ : ℂ) * Complex.I)) *
            Complex.exp ((q : ℂ) * (u : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp]; ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun r _ ↦ intervalIntegral.integral_const_mul _ _
    · intro r _
      have hint_u : IntervalIntegrable (fun u : ℝ ↦ ((regRadius h L u : ℝ) : ℂ) ^ k *
          Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I) *
          (regArcLength h L u : ℂ)) volume (-δ) δ := by
        have hcont_u : ContinuousOn (fun u : ℝ ↦ ((regRadius h L u : ℝ) : ℂ) ^ k *
            Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I) *
            (regArcLength h L u : ℂ)) (Set.uIcc (-δ) δ) := by
          have heq : (fun u : ℝ ↦ ((regRadius h L u : ℝ) : ℂ) ^ k *
              Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I) *
              (regArcLength h L u : ℂ)) =
              fun u : ℝ ↦ (((regRadius h L u : ℝ) : ℂ) ^ k * (regArcLength h L u : ℂ)) *
                Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I) := by
            ext u; ring
          rw [heq]
          exact hr_cont.mul (by fun_prop : Continuous fun u : ℝ ↦
            Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I)).continuousOn
        exact hcont_u.intervalIntegrable
      exact hint_u.const_mul _
  dsimp only [regTaylorCoeff]
  change (∑ j : Fin L, ∫ u in (-δ)..δ, ((regRadius h L u : ℝ) : ℂ) ^ k *
      (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ) ^ k *
      (regArcLength h L u : ℂ)) = _
  simp_rw [hexpand]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let Iu := ∫ u in (-δ)..δ, ((regRadius h L u : ℝ) : ℂ) ^ k *
    Complex.exp (((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I) *
    (regArcLength h L u : ℂ)
  let c₀ : ℂ := (2 * Complex.I)⁻¹ ^ k * (k.choose r : ℂ) * (-1 : ℂ) ^ (k - r) *
    Complex.exp (-(((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * Complex.I)) * Iu
  have hterm : ∀ j : Fin L,
      ((2 * Complex.I)⁻¹ ^ k * (k.choose r : ℂ) * (-1 : ℂ) ^ (k - r) *
        (Complex.exp (2 * Real.pi * Complex.I * ((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) /
          (L : ℂ))) ^ j.1 *
        Complex.exp (-(((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * Complex.I))) * Iu =
      c₀ * (Complex.exp (2 * Real.pi * Complex.I * ((2 * (r : ℤ) - (k : ℤ) : ℤ) : ℂ) /
        (L : ℂ))) ^ j.1 := fun j ↦ by dsimp [c₀]; ring
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← Finset.mul_sum, sum_pow_exp_two_pi_div L hL0]
  dsimp [c₀]; ring

private lemma regTaylorCoeff_indep_of_lt (h : ℝ) {L k : ℕ} (hL : 3 ≤ L) (hk : k < L)
    (ψ₁ ψ₂ : ℝ) : regTaylorCoeff h L k ψ₁ = regTaylorCoeff h L k ψ₂ := by
  rw [regTaylorCoeff_eq_sum_range h hL k ψ₁, regTaylorCoeff_eq_sum_range h hL k ψ₂]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  split_ifs with hdvd
  · have hq0 : 2 * (r : ℤ) - (k : ℤ) = 0 := by
      rcases hdvd with ⟨m, hm⟩
      have hlo : -(L : ℤ) < (L : ℤ) * m := by omega
      have hhi : (L : ℤ) * m < (L : ℤ) := by omega
      have hm0 : m = 0 := by nlinarith
      simp [hm, hm0]
    simp [hq0]
  · simp

private lemma regTaylorCoeff_sub_eq (h : ℝ) {L : ℕ} (hL : 3 ≤ L) (ψ₁ ψ₂ : ℝ) :
    regTaylorCoeff h L L ψ₁ - regTaylorCoeff h L L ψ₂ =
      (2 * Complex.I)⁻¹ ^ L * (L : ℂ) *
        (-((2 * (h : ℂ) ^ (L + 1) / ((L + 1 : ℕ) : ℂ)) *
          (Real.sin (Real.pi / (L : ℝ)) : ℂ))) *
        ((Complex.exp (-((L : ℂ) * (ψ₁ : ℂ) * Complex.I)) +
            (-1 : ℂ) ^ L * Complex.exp ((L : ℂ) * (ψ₁ : ℂ) * Complex.I)) -
          (Complex.exp (-((L : ℂ) * (ψ₂ : ℂ) * Complex.I)) +
            (-1 : ℂ) ^ L * Complex.exp ((L : ℂ) * (ψ₂ : ℂ) * Complex.I))) := by
  let δ := Real.pi / (L : ℝ)
  let JL : ℂ := -((2 * (h : ℂ) ^ (L + 1) / ((L + 1 : ℕ) : ℂ)) * (Real.sin δ : ℂ))
  let term : ℝ → ℕ → ℂ := fun ψ r ↦
    (L.choose r : ℂ) * (-1 : ℂ) ^ (L - r) *
      (if (L : ℤ) ∣ (2 * (r : ℤ) - (L : ℤ)) then (L : ℂ) else 0) *
      Complex.exp (-(((2 * (r : ℤ) - (L : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * Complex.I)) *
      ∫ u in (-δ)..δ, ((regRadius h L u : ℝ) : ℂ) ^ L *
        Complex.exp (((2 * (r : ℤ) - (L : ℤ) : ℤ) : ℂ) * (u : ℂ) * Complex.I) *
        (regArcLength h L u : ℂ)
  have hmid : ∀ r ∈ ((Finset.range (L + 1)).erase 0).erase L, term ψ₁ r = term ψ₂ r := by
    intro r hr
    have hneL : r ≠ L := (Finset.mem_erase.mp hr).1
    have h0r : r ∈ (Finset.range (L + 1)).erase 0 := (Finset.mem_erase.mp hr).2
    have hne0 : r ≠ 0 := (Finset.mem_erase.mp h0r).1
    have hr_le : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp h0r).2)
    dsimp [term]
    split_ifs with hdvd
    · have hq0 : 2 * (r : ℤ) - (L : ℤ) = 0 := by
        rcases hdvd with ⟨m, hm⟩
        have hlo : -(L : ℤ) < (L : ℤ) * m := by omega
        have hhi : (L : ℤ) * m < (L : ℤ) := by omega
        have hm0 : m = 0 := by nlinarith
        simp [hm, hm0]
      simp [hq0]
    · simp
  have hsum_split (ψ : ℝ) : ∑ r ∈ Finset.range (L + 1), term ψ r =
      term ψ L + term ψ 0 +
        ∑ r ∈ ((Finset.range (L + 1)).erase 0).erase L, term ψ r := by
    have h0mem : 0 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.succ_pos L)
    have hLmem : L ∈ (Finset.range (L + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.lt_succ_self L)⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ hLmem]
    ring
  have htermL (ψ : ℝ) : term ψ L =
      (L : ℂ) * JL * Complex.exp (-((L : ℂ) * (ψ : ℂ) * Complex.I)) := by
    dsimp [term]
    have hd : (L : ℤ) ∣ (2 * (L : ℤ) - (L : ℤ)) := ⟨1, by omega⟩
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, hd, ↓reduceIte]
    have hq : ((2 * (L : ℤ) - (L : ℤ) : ℤ) : ℂ) = (L : ℂ) := by push_cast; ring
    rw [hq]
    have hint' : (∫ u in (-δ)..δ, ((regRadius h L u : ℝ) : ℂ) ^ L *
        Complex.exp (Complex.I * (L : ℂ) * (u : ℂ)) * (regArcLength h L u : ℂ)) = JL :=
      integral_reg_edge_exp_pm h hL Complex.I (Or.inl rfl)
    have hcongr : (∫ u in (-δ)..δ, ((regRadius h L u : ℝ) : ℂ) ^ L *
        Complex.exp ((L : ℂ) * (u : ℂ) * Complex.I) * (regArcLength h L u : ℂ)) =
        ∫ u in (-δ)..δ, ((regRadius h L u : ℝ) : ℂ) ^ L *
          Complex.exp (Complex.I * (L : ℂ) * (u : ℂ)) * (regArcLength h L u : ℂ) :=
      intervalIntegral.integral_congr fun u _ ↦ by ring_nf
    rw [hcongr, hint']; ring
  have hterm0 (ψ : ℝ) : term ψ 0 =
      (L : ℂ) * JL * ((-1 : ℂ) ^ L * Complex.exp ((L : ℂ) * (ψ : ℂ) * Complex.I)) := by
    dsimp [term]
    have hd : (L : ℤ) ∣ ((0 : ℤ) - (L : ℤ)) := ⟨-1, by omega⟩
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, hd, ↓reduceIte]
    have hq : (((0 : ℤ) - (L : ℤ) : ℤ) : ℂ) = -(L : ℂ) := by push_cast; ring
    rw [hq]
    have hint' : (∫ u in (-δ)..δ, ((regRadius h L u : ℝ) : ℂ) ^ L *
        Complex.exp ((-Complex.I) * (L : ℂ) * (u : ℂ)) * (regArcLength h L u : ℂ)) = JL :=
      integral_reg_edge_exp_pm h hL (-Complex.I) (Or.inr rfl)
    have hcongr : (∫ u in (-δ)..δ, ((regRadius h L u : ℝ) : ℂ) ^ L *
        Complex.exp (-(L : ℂ) * (u : ℂ) * Complex.I) * (regArcLength h L u : ℂ)) =
        ∫ u in (-δ)..δ, ((regRadius h L u : ℝ) : ℂ) ^ L *
          Complex.exp ((-Complex.I) * (L : ℂ) * (u : ℂ)) * (regArcLength h L u : ℂ) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        congr 1; congr 1; congr 1; ring
    rw [hcongr, hint']
    rw [show -(-(L : ℂ) * (ψ : ℂ) * Complex.I) = (L : ℂ) * (ψ : ℂ) * Complex.I by ring]
    ring
  rw [regTaylorCoeff_eq_sum_range h hL L ψ₁, regTaylorCoeff_eq_sum_range h hL L ψ₂]
  change (2 * Complex.I)⁻¹ ^ L * ∑ r ∈ Finset.range (L + 1), term ψ₁ r -
      (2 * Complex.I)⁻¹ ^ L * ∑ r ∈ Finset.range (L + 1), term ψ₂ r = _
  rw [hsum_split ψ₁, hsum_split ψ₂, Finset.sum_congr rfl hmid, htermL ψ₁, htermL ψ₂,
    hterm0 ψ₁, hterm0 ψ₂]
  ring

private lemma not_dvd_sin_mul_pi_div_ne_zero {L p : ℕ} (hL : 0 < L) (hp : 0 < p)
    (hndvd : ¬ (p ∣ L)) : Real.sin ((L : ℝ) * Real.pi / (p : ℝ)) ≠ 0 := by
  intro hzero
  rw [Real.sin_eq_zero_iff] at hzero
  rcases hzero with ⟨k, hk⟩
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpiR : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (L : ℝ) = (k : ℝ) * (p : ℝ) := by
    have hm := congrArg (fun x : ℝ ↦ x * (p : ℝ) / Real.pi) hk
    field_simp [hpR, hpiR] at hm
    linarith
  have h2 : (L : ℤ) = k * (p : ℤ) := by exact_mod_cast h1
  have hk0 : 0 ≤ k := by nlinarith
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  exact hndvd ⟨m, by exact_mod_cast (by linarith : (L : ℤ) = (p : ℤ) * (m : ℤ))⟩

private lemma exists_nonToeplitz_diag_pair {L p : ℕ} (hL : 3 ≤ L) (hp : 3 ≤ p)
    (hndvd : ¬ (p ∣ L)) :
    ∃ m ℓ m' ℓ' : Fin p, (m.1 : ℤ) - ℓ.1 = (m'.1 : ℤ) - ℓ'.1 ∧
      aCoeff p ((m.1 : ℤ) - ℓ.1) ≠ 0 ∧
      (Even L →
        Real.cos ((L : ℝ) * (dirAngle p ((m.1 : ℤ) + ℓ.1) / 2 - Real.pi / (L : ℝ))) ≠
        Real.cos ((L : ℝ) * (dirAngle p ((m'.1 : ℤ) + ℓ'.1) / 2 - Real.pi / (L : ℝ)))) ∧
      (Odd L →
        Real.sin ((L : ℝ) * (dirAngle p ((m.1 : ℤ) + ℓ.1) / 2 - Real.pi / (L : ℝ))) ≠
        Real.sin ((L : ℝ) * (dirAngle p ((m'.1 : ℤ) + ℓ'.1) / 2 - Real.pi / (L : ℝ)))) := by
  have hL0 : 0 < L := by omega
  have hp0 : 0 < p := by omega
  have hLneR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
  have hpneR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  let α : ℝ := (L : ℝ) * Real.pi / (p : ℝ)
  have hsin_α : Real.sin α ≠ 0 := not_dvd_sin_mul_pi_div_ne_zero hL0 hp0 hndvd
  have hangle (s : ℤ) : (L : ℝ) * (dirAngle p s / 2 - Real.pi / (L : ℝ)) =
      (s : ℝ) * α - Real.pi := by
    rw [dirAngle_def]; dsimp [α]; field_simp [hLneR, hpneR]
  have ha1 : aCoeff p 1 ≠ 0 := by
    rw [aCoeff_def, dirAngle_def]
    have h0 : 0 < 2 * Real.pi * ((1 : ℤ) : ℝ) / (p : ℝ) / 2 := by positivity
    have hpi : 2 * Real.pi * ((1 : ℤ) : ℝ) / (p : ℝ) / 2 < Real.pi := by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
      rw [show 2 * Real.pi * ((1 : ℤ) : ℝ) / (p : ℝ) / 2 = Real.pi / (p : ℝ) by norm_num; ring]
      exact div_lt_self Real.pi_pos (by linarith)
    exact mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  rcases Nat.eq_or_lt_of_le hp with rfl | hp4
  · refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩,
      by dsimp, ha1, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [show ((1 : ℕ) : ℤ) + (0 : ℕ) = 1 by decide,
        show ((2 : ℕ) : ℤ) + (1 : ℕ) = 3 by decide, hangle 1, hangle 3,
        Real.cos_sub_pi, Real.cos_sub_pi]
      simp only [Int.cast_one, one_mul, Int.cast_ofNat]
      intro hcos
      have h3 : (3 : ℝ) * α = (L : ℝ) * Real.pi := by
        dsimp [α]; ring
      rw [h3] at hcos
      have hcos_L : Real.cos ((L : ℝ) * Real.pi) = 1 := by
        rcases ‹Even L› with ⟨k, rfl⟩
        rw [show ((k + k : ℕ) : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_nat_mul_two_pi]
      rw [hcos_L, neg_inj] at hcos
      have hsq := Real.sin_sq_add_cos_sq α
      rw [hcos] at hsq
      have hsin0 : Real.sin α = 0 := by nlinarith
      exact hsin_α hsin0
    · rw [show ((1 : ℕ) : ℤ) + (0 : ℕ) = 1 by decide,
        show ((2 : ℕ) : ℤ) + (1 : ℕ) = 3 by decide, hangle 1, hangle 3,
        Real.sin_sub_pi, Real.sin_sub_pi]
      simp only [Int.cast_one, one_mul, Int.cast_ofNat]
      intro hsin
      have h3 : (3 : ℝ) * α = (L : ℝ) * Real.pi := by
        dsimp [α]; ring
      rw [h3, Real.sin_nat_mul_pi, neg_zero] at hsin
      exact hsin_α (neg_eq_zero.mp hsin)
  · have ha2 : aCoeff p 2 ≠ 0 := by
      rw [aCoeff_def, dirAngle_def]
      have hp4R : (4 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp4
      have h0 : 0 < 2 * Real.pi * ((2 : ℤ) : ℝ) / (p : ℝ) / 2 := by positivity
      have hpi : 2 * Real.pi * ((2 : ℤ) : ℝ) / (p : ℝ) / 2 < Real.pi := by
        rw [show 2 * Real.pi * ((2 : ℤ) : ℝ) / (p : ℝ) / 2 = 2 * Real.pi / (p : ℝ) by
          norm_num; ring, div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      exact mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
    by_cases hpar : Even L
    · by_cases hcos13 : Real.cos α = Real.cos (3 * α)
      · refine ⟨⟨2, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩,
          by dsimp, ha2,
          fun _ ↦ ?_, fun hodd ↦ absurd hpar (Nat.not_even_iff_odd.mpr hodd)⟩
        rw [show ((2 : ℕ) : ℤ) + (0 : ℕ) = 2 by decide,
          show ((3 : ℕ) : ℤ) + (1 : ℕ) = 4 by decide, hangle 2, hangle 4,
          Real.cos_sub_pi, Real.cos_sub_pi]
        simp only [Int.cast_ofNat]
        intro hcos24
        have hdiff : Real.cos α - Real.cos (3 * α) = 2 * Real.sin (2 * α) * Real.sin α := by
          rw [show 3 * α = 2 * α + α by ring,
            show Real.cos α = Real.cos (2 * α - α) by ring_nf, Real.cos_sub, Real.cos_add]
          ring
        rw [hcos13, sub_self] at hdiff
        have hsin2 : Real.sin (2 * α) = 0 := by
          rcases mul_eq_zero.mp hdiff.symm with h2 | h1
          · exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
          · exact absurd h1 hsin_α
        have hcos4 : Real.cos (4 * α) = 1 := by
          rw [show 4 * α = 2 * (2 * α) by ring, Real.cos_two_mul,
            show Real.cos (2 * α) ^ 2 = 1 - Real.sin (2 * α) ^ 2 by
              linarith [Real.sin_sq_add_cos_sq (2 * α)],
            hsin2]; ring
        have hcos2 : Real.cos (2 * α) = 1 := by linarith
        rw [Real.cos_two_mul] at hcos2
        have hsq := Real.sin_sq_add_cos_sq α
        have hsin_sq : Real.sin α ^ 2 = 0 := by linarith
        exact hsin_α (sq_eq_zero_iff.mp hsin_sq)
      · refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩,
          by dsimp, ha1,
          fun _ ↦ ?_, fun hodd ↦ absurd hpar (Nat.not_even_iff_odd.mpr hodd)⟩
        rw [show ((1 : ℕ) : ℤ) + (0 : ℕ) = 1 by decide,
          show ((2 : ℕ) : ℤ) + (1 : ℕ) = 3 by decide, hangle 1, hangle 3,
          Real.cos_sub_pi, Real.cos_sub_pi]
        simpa using fun heq ↦ hcos13 (neg_inj.mp heq)
    · have hodd : Odd L := Nat.not_even_iff_odd.mp hpar
      by_cases hsin13 : Real.sin α = Real.sin (3 * α)
      · refine ⟨⟨2, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩, ⟨1, by omega⟩,
          by dsimp, ha2,
          fun heven ↦ absurd heven hpar, fun _ ↦ ?_⟩
        rw [show ((2 : ℕ) : ℤ) + (0 : ℕ) = 2 by decide,
          show ((3 : ℕ) : ℤ) + (1 : ℕ) = 4 by decide, hangle 2, hangle 4,
          Real.sin_sub_pi, Real.sin_sub_pi]
        simp only [Int.cast_ofNat]
        intro hsin24
        have h13 : Real.sin (3 * α) - Real.sin α = 2 * Real.cos (2 * α) * Real.sin α := by
          have hs3 : Real.sin (3 * α) = Real.sin (2 * α + α) := by ring_nf
          have hs1 : Real.sin α = Real.sin (2 * α - α) := by ring_nf
          calc Real.sin (3 * α) - Real.sin α
              = Real.sin (2 * α + α) - Real.sin (2 * α - α) := by rw [hs3, hs1]
            _ = 2 * Real.cos (2 * α) * Real.sin α := by rw [Real.sin_add, Real.sin_sub]; ring
        rw [← hsin13, sub_self] at h13
        have hcos2 : Real.cos (2 * α) = 0 := by
          rcases mul_eq_zero.mp h13.symm with h2 | h1
          · exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
          · exact absurd h1 hsin_α
        have h24 : Real.sin (4 * α) - Real.sin (2 * α) =
            2 * Real.cos (3 * α) * Real.sin α := by
          conv_lhs =>
            rw [show 4 * α = 3 * α + α by ring, show 2 * α = 3 * α - α by ring,
              Real.sin_add, Real.sin_sub]
          ring
        rw [show Real.sin (4 * α) = Real.sin (2 * α) from neg_inj.mp hsin24.symm,
          sub_self] at h24
        have hcos3 : Real.cos (3 * α) = 0 := by
          rcases mul_eq_zero.mp h24.symm with h2 | h1
          · exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
          · exact absurd h1 hsin_α
        have h3_exp : Real.cos (3 * α) =
            Real.cos (2 * α) * Real.cos α - Real.sin (2 * α) * Real.sin α := by
          rw [show 3 * α = 2 * α + α by ring, Real.cos_add]
        rw [hcos3, hcos2, zero_mul, zero_sub] at h3_exp
        have hsin2_sq : Real.sin (2 * α) ^ 2 = 1 := by
          have hsq2 := Real.sin_sq_add_cos_sq (2 * α)
          rw [hcos2] at hsq2
          linarith
        have hsin2_ne : Real.sin (2 * α) ≠ 0 := by
          intro hz; rw [hz] at hsin2_sq; norm_num at hsin2_sq
        have hsin_prod : Real.sin (2 * α) * Real.sin α = 0 := by linarith
        exact hsin_α ((mul_eq_zero.mp hsin_prod).resolve_left hsin2_ne)
      · refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩,
          by dsimp, ha1,
          fun heven ↦ absurd heven hpar, fun _ ↦ ?_⟩
        rw [show ((1 : ℕ) : ℤ) + (0 : ℕ) = 1 by decide,
          show ((2 : ℕ) : ℤ) + (1 : ℕ) = 3 by decide, hangle 1, hangle 3,
          Real.sin_sub_pi, Real.sin_sub_pi]
        simpa using fun heq ↦ hsin13 (neg_inj.mp heq)

private lemma regMassMatrix_taylor_approx (h : ℝ) (hh : 0 < h) {L : ℕ} (hL : 3 ≤ L)
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ (2 * h)⁻¹) {p : ℕ} (m ℓ : Fin p) :
    ‖regMassMatrix h hh L hL κ p m ℓ -
        ∑ k ∈ Finset.range (L + 1),
          (Complex.I * (κ : ℂ) * (aCoeff p ((m.1 : ℤ) - ℓ.1) : ℂ)) ^ k /
            (k.factorial : ℂ) *
            regTaylorCoeff h L k (dirAngle p ((m.1 : ℤ) + ℓ.1) / 2 - Real.pi / (L : ℝ))‖ ≤
      (regularPolygon h hh L hL).perimeter * (2 * h) ^ (L + 1) *
        (((L + 1).succ : ℝ) * ((L + 1).factorial * (L + 1) : ℝ)⁻¹) * κ ^ (L + 1) := by
  let P := regularPolygon h hh L hL
  let δ := Real.pi / (L : ℝ)
  let a : ℝ := aCoeff p ((m.1 : ℤ) - ℓ.1)
  let ψ : ℝ := dirAngle p ((m.1 : ℤ) + ℓ.1) / 2 - δ
  have hL0 : 0 < L := by omega
  have hcos_δ : 0 < Real.cos δ := (reg_delta_bounds hL).2.2
  have hIcc : Set.uIcc (-δ) δ = Set.Icc (-δ) δ :=
    Set.uIcc_of_le (by linarith [(reg_delta_bounds hL).1])
  have ha_abs : |a| ≤ 2 := by
    rw [show a = aCoeff p ((m.1 : ℤ) - ℓ.1) from rfl, aCoeff_def, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num]
    exact mul_le_of_le_one_right zero_le_two (Real.abs_sin_le_one _)
  have hperim_eq : P.perimeter = ∑ j : Fin L, ∫ u in (-δ)..δ, regArcLength h L u := by
    rw [CyclicPolygon.perimeter_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let θj := 2 * Real.pi * (j.1 : ℝ) / (L : ℝ)
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
    have hθ0 : P.θ j = -δ + (θj + δ) := by simp only [P, regularPolygon_θ, θj]; ring
    have hθ1 : P.nextAngle j = δ + (θj + δ) := by
      simp only [P, regularPolygon_nextAngle, θj, δ]; field_simp [hLne]; ring
    have hcomp := intervalIntegral.integral_comp_add_right (P.edgeArcLength j) (θj + δ)
      (a := -δ) (b := δ)
    rw [← hθ0, ← hθ1] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hhalf : (P.nextAngle j - P.θ j) / 2 = δ := by
      simp only [P, regularPolygon_nextAngle, regularPolygon_θ, δ]; field_simp [hLne]; ring
    have hmid : (P.nextAngle j + P.θ j) / 2 = θj + δ := by
      simp only [P, regularPolygon_nextAngle, regularPolygon_θ, θj, δ]; field_simp [hLne]; ring
    rw [CyclicPolygon.edgeArcLength_def, regularPolygon_h, hhalf, hmid,
      show θj + δ - (u + (θj + δ)) = -u by ring, Real.cos_neg, abs_of_pos hcos_δ, regArcLength]
  have htaylor_rewrite : (∑ k ∈ Finset.range (L + 1),
      (Complex.I * (κ : ℂ) * (a : ℂ)) ^ k / (k.factorial : ℂ) * regTaylorCoeff h L k ψ) =
      ∑ j : Fin L, ∫ u in (-δ)..δ,
        (∑ k ∈ Finset.range (L + 1),
          (Complex.I * (κ : ℂ) * ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
            (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)) ^ k /
            (k.factorial : ℂ)) *
          (regArcLength h L u : ℂ) := by
    simp only [regTaylorCoeff, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint_k : ∀ k ∈ Finset.range (L + 1), IntervalIntegrable (fun u : ℝ ↦
        (Complex.I * (κ : ℂ) * (a : ℂ)) ^ k / (k.factorial : ℂ) *
          (((regRadius h L u : ℝ) : ℂ) ^ k *
            (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ) ^ k *
            (regArcLength h L u : ℂ))) volume (-δ) δ := fun k _ ↦ by
      have hc : ContinuousOn (fun u : ℝ ↦ ((regRadius h L u : ℝ) : ℂ) ^ k *
          (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ) ^ k *
          (regArcLength h L u : ℂ)) (Set.uIcc (-δ) δ) := by
        rw [hIcc]
        exact (((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_regRadius h hL)).pow k).mul
          (by fun_prop : Continuous fun u : ℝ ↦
            (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ) ^ k).continuousOn).mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_regArcLength h hL))
      exact hc.intervalIntegrable.const_mul _
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum hint_k]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
  rw [regMassMatrix_eq_shifted_sum h hh hL κ m ℓ, htaylor_rewrite, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let Cfac : ℝ := ((L + 1).succ : ℝ) * ((L + 1).factorial * (L + 1) : ℝ)⁻¹
  have hbound_j : ∀ j : Fin L, ‖(∫ u in (-δ)..δ,
        Complex.exp (Complex.I * (κ : ℂ) * ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
          (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)) *
          (regArcLength h L u : ℂ)) -
      ∫ u in (-δ)..δ, (∑ k ∈ Finset.range (L + 1),
        (Complex.I * (κ : ℂ) * ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
          (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)) ^ k /
          (k.factorial : ℂ)) * (regArcLength h L u : ℂ)‖ ≤
      (2 * h) ^ (L + 1) * Cfac * κ ^ (L + 1) * ∫ u in (-δ)..δ, regArcLength h L u := by
    intro j
    have hint1 : IntervalIntegrable (fun u : ℝ ↦
        Complex.exp (Complex.I * (κ : ℂ) * ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
          (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)) *
          (regArcLength h L u : ℂ)) volume (-δ) δ := by
      have hc : ContinuousOn (fun u : ℝ ↦
          Complex.exp (Complex.I * (κ : ℂ) * ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
            (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)) *
            (regArcLength h L u : ℂ)) (Set.uIcc (-δ) δ) := by
        rw [hIcc]
        have hr_c := Complex.continuous_ofReal.comp_continuousOn (continuousOn_regRadius h hL)
        have hg_c := Complex.continuous_ofReal.comp_continuousOn (continuousOn_regArcLength h hL)
        have harg : ContinuousOn (fun u : ℝ ↦
            Complex.I * (κ : ℂ) * (regRadius h L u : ℂ) * (a : ℂ) *
              (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ))
            (Set.Icc (-δ) δ) :=
          (((continuousOn_const.mul hr_c).mul continuousOn_const).mul
            (by fun_prop : Continuous fun u : ℝ ↦
              (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)).continuousOn)
        exact (Complex.continuous_exp.comp_continuousOn harg).mul hg_c
      exact hc.intervalIntegrable
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ (∑ k ∈ Finset.range (L + 1),
        (Complex.I * (κ : ℂ) * ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
          (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)) ^ k /
          (k.factorial : ℂ)) * (regArcLength h L u : ℂ)) volume (-δ) δ := by
      have hc : ContinuousOn (fun u : ℝ ↦ (∑ k ∈ Finset.range (L + 1),
          (Complex.I * (κ : ℂ) * ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
            (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)) ^ k /
            (k.factorial : ℂ)) * (regArcLength h L u : ℂ)) (Set.uIcc (-δ) δ) := by
        rw [hIcc]
        have hr_c := Complex.continuous_ofReal.comp_continuousOn (continuousOn_regRadius h hL)
        have hg_c := Complex.continuous_ofReal.comp_continuousOn (continuousOn_regArcLength h hL)
        have harg : ContinuousOn (fun u : ℝ ↦
            Complex.I * (κ : ℂ) * (regRadius h L u : ℂ) * (a : ℂ) *
              (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ))
            (Set.Icc (-δ) δ) :=
          (((continuousOn_const.mul hr_c).mul continuousOn_const).mul
            (by fun_prop : Continuous fun u : ℝ ↦
              (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)).continuousOn)
        refine (continuousOn_finsetSum _ fun k _ ↦
          ((harg.pow k).div_const _)).mul hg_c
      exact hc.intervalIntegrable
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine (intervalIntegral.norm_integral_le_integral_norm
      (by linarith [(reg_delta_bounds hL).1])).trans ?_
    have hint_g : IntervalIntegrable (fun u : ℝ ↦ (2 * h) ^ (L + 1) * Cfac * κ ^ (L + 1) *
        regArcLength h L u) volume (-δ) δ := by
      have hc : ContinuousOn (regArcLength h L) (Set.uIcc (-δ) δ) := by
        rw [hIcc]; exact continuousOn_regArcLength h hL
      exact hc.intervalIntegrable.const_mul _
    have hint_norm : IntervalIntegrable (fun u : ℝ ↦ ‖Complex.exp (Complex.I * (κ : ℂ) *
        ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
        (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)) *
        (regArcLength h L u : ℂ) - (∑ k ∈ Finset.range (L + 1),
          (Complex.I * (κ : ℂ) * ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
            (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)) ^ k /
            (k.factorial : ℂ)) * (regArcLength h L u : ℂ)‖) volume (-δ) δ :=
      (hint1.sub hint2).norm
    have hpt_le : ∀ u ∈ Set.Icc (-δ) δ, ‖Complex.exp (Complex.I * (κ : ℂ) *
        ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
        (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)) *
        (regArcLength h L u : ℂ) - (∑ k ∈ Finset.range (L + 1),
          (Complex.I * (κ : ℂ) * ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
            (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)) ^ k /
            (k.factorial : ℂ)) * (regArcLength h L u : ℂ)‖ ≤
        (2 * h) ^ (L + 1) * Cfac * κ ^ (L + 1) * regArcLength h L u := fun u hu ↦ by
      rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (regArcLength_nonneg hh hL u)]
      obtain ⟨hr_pos, hr_le, _⟩ := regRadius_bounds hh hL hu
      let z : ℂ := Complex.I * (κ : ℂ) * ((regRadius h L u : ℝ) : ℂ) * (a : ℂ) *
        (Real.sin (u + 2 * Real.pi * (j.1 : ℝ) / (L : ℝ) - ψ) : ℂ)
      have hz_norm : ‖z‖ ≤ 2 * h * κ := by
        dsimp [z]
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hκ_pos, abs_of_pos hr_pos]
        calc κ * regRadius h L u * |a| * |Real.sin _|
            ≤ κ * h * 2 * 1 := by
              refine mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left hr_le hκ_pos.le) ha_abs
                  (abs_nonneg _) (mul_nonneg hκ_pos.le hh.le))
                (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
          _ = 2 * h * κ := by ring
      have hz_le1 : ‖z‖ ≤ 1 := hz_norm.trans (by
        calc 2 * h * κ ≤ 2 * h * (2 * h)⁻¹ :=
              mul_le_mul_of_nonneg_left hκ_le (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity))
      have hexp_b : ‖Complex.exp z - ∑ k ∈ Finset.range (L + 1), z ^ k / (k.factorial : ℂ)‖ ≤
          ‖z‖ ^ (L + 1) * Cfac := by
        simpa [Cfac] using Complex.exp_bound hz_le1 (Nat.succ_pos L)
      have hz_pow : ‖z‖ ^ (L + 1) * Cfac ≤ (2 * h) ^ (L + 1) * Cfac * κ ^ (L + 1) := by
        calc ‖z‖ ^ (L + 1) * Cfac
            ≤ (2 * h * κ) ^ (L + 1) * Cfac :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) hz_norm _) (by positivity)
          _ = (2 * h) ^ (L + 1) * Cfac * κ ^ (L + 1) := by rw [mul_pow]; ring
      exact mul_le_mul_of_nonneg_right (hexp_b.trans hz_pow) (regArcLength_nonneg hh hL u)
    have hmono := intervalIntegral.integral_mono_on (by linarith [(reg_delta_bounds hL).1])
      hint_norm hint_g hpt_le
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono
  calc ∑ j : Fin L, ‖_‖
      ≤ ∑ j : Fin L, ((2 * h) ^ (L + 1) * Cfac * κ ^ (L + 1) *
          ∫ u in (-δ)..δ, regArcLength h L u) := Finset.sum_le_sum fun j _ ↦ hbound_j j
    _ = ((2 * h) ^ (L + 1) * Cfac * κ ^ (L + 1)) *
          ∑ j : Fin L, ∫ u in (-δ)..δ, regArcLength h L u := (Finset.mul_sum _ _ _).symm
    _ = P.perimeter * (2 * h) ^ (L + 1) * Cfac * κ ^ (L + 1) := by
        rw [← hperim_eq]; ring

/-- For every circumradius `h > 0`, side count `L ≥ 3`, and plane-wave count `p ≥ 3` with
`¬ (p ∣ L)`, `regMassMatrix h hh L hL κ p` is neither Toeplitz nor circulant for all sufficiently
small wavenumbers `κ > 0` (`\label{eq:regular_poly_M}`, sharp Lemma 4.1). -/
theorem regMassMatrix_not_isToeplitz_eventually (h : ℝ) (hh : 0 < h) {L p : ℕ}
    (hL : 3 ≤ L) (hp : 3 ≤ p) (hndvd : ¬ (p ∣ L)) :
    ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ < κ₀ →
      ¬ (regMassMatrix h hh L hL κ p).IsToeplitz ∧
        ¬ IsCirculantMatrix (regMassMatrix h hh L hL κ p) := by
  obtain ⟨m, ℓ, m', ℓ', hdiff, ha_ne, heven_ne, hodd_ne⟩ :=
    exists_nonToeplitz_diag_pair hL hp hndvd
  let δ := Real.pi / (L : ℝ)
  let ψ₁ : ℝ := dirAngle p ((m.1 : ℤ) + ℓ.1) / 2 - δ
  let ψ₂ : ℝ := dirAngle p ((m'.1 : ℤ) + ℓ'.1) / 2 - δ
  let a : ℝ := aCoeff p ((m.1 : ℤ) - ℓ.1)
  have ha' : aCoeff p ((m'.1 : ℤ) - ℓ'.1) = a := by rw [← hdiff]
  let cL : ℂ := ((Complex.I * (a : ℂ)) ^ L / (L.factorial : ℂ)) *
    (regTaylorCoeff h L L ψ₁ - regTaylorCoeff h L L ψ₂)
  have hcL_ne : cL ≠ 0 := by
    have h1 : (Complex.I * (a : ℂ)) ^ L / (L.factorial : ℂ) ≠ 0 :=
      div_ne_zero
        (pow_ne_zero L (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha_ne)))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))
    have h2 : (2 * Complex.I)⁻¹ ^ L ≠ 0 :=
      pow_ne_zero L (inv_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    have hL_neC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsin_pos : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi (reg_delta_bounds hL).1
        (by linarith [(reg_delta_bounds hL).2.1, Real.pi_pos])
    have hJL_ne : -((2 * (h : ℂ) ^ (L + 1) / ((L + 1 : ℕ) : ℂ)) * (Real.sin δ : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero
        (div_ne_zero
          (mul_ne_zero two_ne_zero (pow_ne_zero (L + 1) (Complex.ofReal_ne_zero.mpr hh.ne')))
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L)))
        (Complex.ofReal_ne_zero.mpr hsin_pos.ne'))
    have htrig_ne :
        (Complex.exp (-((L : ℂ) * (ψ₁ : ℂ) * Complex.I)) +
          (-1 : ℂ) ^ L * Complex.exp ((L : ℂ) * (ψ₁ : ℂ) * Complex.I)) -
        (Complex.exp (-((L : ℂ) * (ψ₂ : ℂ) * Complex.I)) +
          (-1 : ℂ) ^ L * Complex.exp ((L : ℂ) * (ψ₂ : ℂ) * Complex.I)) ≠ 0 := by
      by_cases heven : Even L
      · have hneg1 : (-1 : ℂ) ^ L = 1 := heven.neg_one_pow
        have hcos_eq (ψ : ℝ) : Complex.exp (-((L : ℂ) * (ψ : ℂ) * Complex.I)) +
            (1 : ℂ) * Complex.exp ((L : ℂ) * (ψ : ℂ) * Complex.I) =
            2 * (Real.cos ((L : ℝ) * ψ) : ℂ) := by
          have h1 : Complex.exp ((L : ℂ) * (ψ : ℂ) * Complex.I) =
              Complex.cos (((L : ℝ) * ψ : ℝ) : ℂ) +
                Complex.sin (((L : ℝ) * ψ : ℝ) : ℂ) * Complex.I := by
            rw [show (L : ℂ) * (ψ : ℂ) * Complex.I = (((L : ℝ) * ψ : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.exp_mul_I]
          have h2 : Complex.exp (-((L : ℂ) * (ψ : ℂ) * Complex.I)) =
              Complex.cos (((L : ℝ) * ψ : ℝ) : ℂ) -
                Complex.sin (((L : ℝ) * ψ : ℝ) : ℂ) * Complex.I := by
            rw [show -((L : ℂ) * (ψ : ℂ) * Complex.I) = (-(((L : ℝ) * ψ : ℝ) : ℂ)) * Complex.I
              by push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
            ring
          rw [h1, h2, Complex.ofReal_cos]; ring
        rw [hneg1, hcos_eq ψ₁, hcos_eq ψ₂, ← mul_sub]
        refine mul_ne_zero two_ne_zero ?_
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
        exact sub_ne_zero.mpr (heven_ne heven)
      · have hodd : Odd L := Nat.not_even_iff_odd.mp heven
        have hneg1 : (-1 : ℂ) ^ L = -1 := hodd.neg_one_pow
        have hsin_eq (ψ : ℝ) : Complex.exp (-((L : ℂ) * (ψ : ℂ) * Complex.I)) +
            (-1 : ℂ) * Complex.exp ((L : ℂ) * (ψ : ℂ) * Complex.I) =
            -2 * Complex.I * (Real.sin ((L : ℝ) * ψ) : ℂ) := by
          have h1 : Complex.exp ((L : ℂ) * (ψ : ℂ) * Complex.I) =
              Complex.cos (((L : ℝ) * ψ : ℝ) : ℂ) +
                Complex.sin (((L : ℝ) * ψ : ℝ) : ℂ) * Complex.I := by
            rw [show (L : ℂ) * (ψ : ℂ) * Complex.I = (((L : ℝ) * ψ : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.exp_mul_I]
          have h2 : Complex.exp (-((L : ℂ) * (ψ : ℂ) * Complex.I)) =
              Complex.cos (((L : ℝ) * ψ : ℝ) : ℂ) -
                Complex.sin (((L : ℝ) * ψ : ℝ) : ℂ) * Complex.I := by
            rw [show -((L : ℂ) * (ψ : ℂ) * Complex.I) = (-(((L : ℝ) * ψ : ℝ) : ℂ)) * Complex.I
              by push_cast; ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
            ring
          rw [h1, h2, Complex.ofReal_sin]; ring
        rw [hneg1, hsin_eq ψ₁, hsin_eq ψ₂, ← mul_sub]
        refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero) ?_
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
        exact sub_ne_zero.mpr (hodd_ne hodd)
    rw [show cL = ((Complex.I * (a : ℂ)) ^ L / (L.factorial : ℂ)) *
        ((2 * Complex.I)⁻¹ ^ L * (L : ℂ) *
          (-((2 * (h : ℂ) ^ (L + 1) / ((L + 1 : ℕ) : ℂ)) * (Real.sin δ : ℂ))) *
          ((Complex.exp (-((L : ℂ) * (ψ₁ : ℂ) * Complex.I)) +
              (-1 : ℂ) ^ L * Complex.exp ((L : ℂ) * (ψ₁ : ℂ) * Complex.I)) -
            (Complex.exp (-((L : ℂ) * (ψ₂ : ℂ) * Complex.I)) +
              (-1 : ℂ) ^ L * Complex.exp ((L : ℂ) * (ψ₂ : ℂ) * Complex.I)))) by
      dsimp [cL]; rw [regTaylorCoeff_sub_eq h hL ψ₁ ψ₂]]
    exact mul_ne_zero h1
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hL_neC) hJL_ne) htrig_ne)
  let Crem : ℝ := (regularPolygon h hh L hL).perimeter * (2 * h) ^ (L + 1) *
    (((L + 1).succ : ℝ) * ((L + 1).factorial * (L + 1) : ℝ)⁻¹)
  have hCrem_nonneg : 0 ≤ Crem := by
    dsimp [Crem]; have := (regularPolygon h hh L hL).perimeter_pos; positivity
  have hcL_pos : 0 < ‖cL‖ := norm_pos_iff.mpr hcL_ne
  refine ⟨min (2 * h)⁻¹ (‖cL‖ / (2 * (2 * Crem + 1))), by positivity, fun κ hκ_pos hκ_lt ↦ ?_⟩
  have hκ_le : κ ≤ (2 * h)⁻¹ := hκ_lt.le.trans (min_le_left _ _)
  have hκ_c : κ < ‖cL‖ / (2 * (2 * Crem + 1)) := lt_of_lt_of_le hκ_lt (min_le_right _ _)
  have h1 := regMassMatrix_taylor_approx h hh hL hκ_pos hκ_le m ℓ
  have h2 := regMassMatrix_taylor_approx h hh hL hκ_pos hκ_le m' ℓ'
  let S₁ := ∑ k ∈ Finset.range (L + 1),
    (Complex.I * (κ : ℂ) * (a : ℂ)) ^ k / (k.factorial : ℂ) * regTaylorCoeff h L k ψ₁
  let S₂ := ∑ k ∈ Finset.range (L + 1),
    (Complex.I * (κ : ℂ) * (a : ℂ)) ^ k / (k.factorial : ℂ) * regTaylorCoeff h L k ψ₂
  have hS_diff : S₁ - S₂ = (κ : ℂ) ^ L * cL := by
    dsimp only [S₁, S₂]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlt_eq : (∑ k ∈ Finset.range L, (Complex.I * (κ : ℂ) * (a : ℂ)) ^ k /
          (k.factorial : ℂ) * regTaylorCoeff h L k ψ₁) =
        ∑ k ∈ Finset.range L, (Complex.I * (κ : ℂ) * (a : ℂ)) ^ k /
          (k.factorial : ℂ) * regTaylorCoeff h L k ψ₂ :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [regTaylorCoeff_indep_of_lt h hL (Finset.mem_range.mp hk) ψ₁ ψ₂]
    rw [hlt_eq]
    have hpow : (Complex.I * (κ : ℂ) * (a : ℂ)) ^ L =
        (κ : ℂ) ^ L * (Complex.I * (a : ℂ)) ^ L := by
      rw [show Complex.I * (κ : ℂ) * (a : ℂ) = (κ : ℂ) * (Complex.I * (a : ℂ)) by ring, mul_pow]
    rw [add_sub_add_left_eq_sub, ← mul_sub, hpow]
    dsimp [cL]; ring
  have hS_norm : ‖S₁ - S₂‖ = κ ^ L * ‖cL‖ := by
    rw [hS_diff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ_pos]
  have h1' : ‖regMassMatrix h hh L hL κ p m ℓ - S₁‖ ≤ Crem * κ ^ (L + 1) := by
    simpa [a, ψ₁, Crem] using h1
  have h2' : ‖regMassMatrix h hh L hL κ p m' ℓ' - S₂‖ ≤ Crem * κ ^ (L + 1) := by
    simpa [ha', ψ₂, Crem] using h2
  have htri : ‖S₁ - S₂‖ ≤ ‖regMassMatrix h hh L hL κ p m ℓ - regMassMatrix h hh L hL κ p m' ℓ'‖ +
      ‖regMassMatrix h hh L hL κ p m ℓ - S₁‖ + ‖regMassMatrix h hh L hL κ p m' ℓ' - S₂‖ := by
    calc ‖S₁ - S₂‖
        = ‖((regMassMatrix h hh L hL κ p m ℓ - regMassMatrix h hh L hL κ p m' ℓ') -
            (regMassMatrix h hh L hL κ p m ℓ - S₁)) +
            (regMassMatrix h hh L hL κ p m' ℓ' - S₂)‖ := by congr 1; ring
      _ ≤ ‖(regMassMatrix h hh L hL κ p m ℓ - regMassMatrix h hh L hL κ p m' ℓ') -
            (regMassMatrix h hh L hL κ p m ℓ - S₁)‖ +
            ‖regMassMatrix h hh L hL κ p m' ℓ' - S₂‖ := norm_add_le _ _
      _ ≤ ‖regMassMatrix h hh L hL κ p m ℓ - regMassMatrix h hh L hL κ p m' ℓ'‖ +
            ‖regMassMatrix h hh L hL κ p m ℓ - S₁‖ +
            ‖regMassMatrix h hh L hL κ p m' ℓ' - S₂‖ := add_le_add (norm_sub_le _ _) le_rfl
  have hrem_lt : 2 * Crem * κ < ‖cL‖ := by
    have hlt1 : 2 * (2 * Crem + 1) * κ < ‖cL‖ := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity)).mp hκ_c
    linarith [hκ_pos]
  have hne : regMassMatrix h hh L hL κ p m ℓ ≠ regMassMatrix h hh L hL κ p m' ℓ' := by
    intro heq
    have hM0 : regMassMatrix h hh L hL κ p m ℓ - regMassMatrix h hh L hL κ p m' ℓ' = 0 :=
      sub_eq_zero.mpr heq
    rw [hM0, norm_zero, zero_add] at htri
    have hle : κ ^ L * ‖cL‖ ≤ 2 * Crem * κ ^ (L + 1) := by linarith [hS_norm]
    rw [pow_succ'] at hle
    have hle' : κ ^ L * ‖cL‖ ≤ κ ^ L * (2 * Crem * κ) := by linarith
    have hle'' := le_of_mul_le_mul_left hle' (pow_pos hκ_pos L)
    linarith
  have hnotT : ¬ (regMassMatrix h hh L hL κ p).IsToeplitz :=
    fun hT ↦ hne (hT m ℓ m' ℓ' hdiff)
  exact ⟨hnotT, fun hC ↦ hnotT hC.isToeplitz⟩

end Papers.arxiv_2509_14500
