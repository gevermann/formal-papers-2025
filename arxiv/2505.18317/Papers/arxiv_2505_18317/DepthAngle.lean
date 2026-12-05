/-
Copyright (c) 2025 Jacob Kewarth (source paper, CC BY 4.0).
Adapted from "On the Rigidity of the Roots of Power Series with Constrained Coefficients"
(https://arxiv.org/abs/2505.18317), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/).
Modifications: Formalized in Lean 4; provided without warranties of any kind;
no endorsement by the original author is implied.
-/

module

public import Papers.arxiv_2505_18317.Recursion

/-!
# Angled Escape Threshold and Ray-Depth Lower Bounds

Formalizes the angled 2-step escape threshold and ray-by-ray depth estimates in Section 4.2 of
`Sigma_Sets.tex` (`arXiv:2505.18317v1`).

## Main declarations

* `Papers.«arxiv-2505.18317».angledEscapeThreshold`,
  `Papers.«arxiv-2505.18317».angledEscapeThreshold_def`,
  `Papers.«arxiv-2505.18317».angledEscapeThreshold_polar`:
  the angled 2-step escape threshold `maxAbsCoeff S / (‖λ‖⁻¹ ^ 2 - 2 * (λ⁻¹).re - 1)`.
* `Papers.«arxiv-2505.18317».tsum_ofReal_eq_zero_iff_forall_abs_twoStepSeq_le_angledEscapeThreshold`
  and `Papers.«arxiv-2505.18317».polar_mem_sigmaSet_ofReal_iff_exists_forall_abs_twoStepSeq_le`:
  necessary and sufficient angled 2-step escape criterion along rays `θ ∈ (0, π / 2]`.
* `Papers.«arxiv-2505.18317».notMem_sigmaSet_of_angledEscapeThreshold_lt_one`,
  `Papers.«arxiv-2505.18317».inv_cos_add_sqrt_sq_le_angleRadius`,
  `Papers.«arxiv-2505.18317».inv_cos_add_sqrt_le_angleRadius`:
  angled exclusion criterion `0 < E(S, λ) < 1 → λ ∉ Σ_S` and the resulting lower bounds on
  `angleRadius S θ`.

## Source correspondence

Corresponds to Section 4.2 (`lines 649–699`) of `Sigma_Sets.tex`
(`arXiv:2505.18317v1`):
* Definition 4.5 (lines 659–661): `Papers.«arxiv-2505.18317».angledEscapeThreshold`.
* Lemma 4.6 (lines 663–684):
  `Papers.«arxiv-2505.18317».tsum_ofReal_eq_zero_iff_forall_abs_twoStepSeq_le_angledEscapeThreshold`
  (proved directly via exponential growth of `|twoStepSeq|`, so it holds for any bounded real
  set `S` without requiring `S` to be finite or symmetric).
* Corollary 4.7 (lines 686–695):
  `Papers.«arxiv-2505.18317».notMem_sigmaSet_of_angledEscapeThreshold_lt_one`,
  `Papers.«arxiv-2505.18317».inv_cos_add_sqrt_sq_le_angleRadius`, and
  `Papers.«arxiv-2505.18317».inv_cos_add_sqrt_le_angleRadius`.

For statement notes, see `Papers/arxiv-2505.18317/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_18317

open Complex Filter Metric Set Topology ConstrainedPowerSeries

section AngledEscapeThreshold

/-- The angled 2-step escape threshold `E(S, λ) = maxAbsCoeff S / (‖λ‖⁻¹ ^ 2 - 2 * (λ⁻¹).re - 1)`
for `λ = r⁻¹ * exp (i * θ)`. -/
noncomputable def angledEscapeThreshold (S : Set ℝ) (lam : ℂ) : ℝ :=
  maxAbsCoeff S / (‖lam‖⁻¹ ^ 2 - 2 * (lam⁻¹).re - 1)

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».angledEscapeThreshold`. -/
theorem angledEscapeThreshold_def (S : Set ℝ) (lam : ℂ) :
    angledEscapeThreshold S lam = maxAbsCoeff S / (‖lam‖⁻¹ ^ 2 - 2 * (lam⁻¹).re - 1) := by
  rw [angledEscapeThreshold]

private lemma polar_unit_im_ne_zero {r θ : ℝ} (hr : 0 < r) (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2) :
    ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).im ≠ 0 := by
  have him : ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)).im = r⁻¹ * Real.sin θ := by
    rw [one_div, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [him]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  exact mul_ne_zero (inv_ne_zero hr.ne') hsin.ne'

private lemma polar_unit_inv_re {r : ℝ} (θ : ℝ) :
    (((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹).re = r * Real.cos θ := by
  have hinv : (1 / (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      (r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_inv, one_div, inv_inv, ← Complex.exp_neg]
    congr 2
    push_cast
    ring
  rw [hinv, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma polar_unit_norm_inv {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖(1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹ = r := by
  rw [norm_mul, one_div, norm_inv, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    inv_inv, Real.norm_eq_abs, abs_of_pos hr]

/-- Polar evaluation of `angledEscapeThreshold` at `(1 / r) * exp (i * θ)` for `0 < r`. -/
theorem angledEscapeThreshold_polar (S : Set ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    angledEscapeThreshold S ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) =
      maxAbsCoeff S / (r ^ 2 - 2 * r * Real.cos θ - 1) := by
  rw [angledEscapeThreshold_def, polar_unit_norm_inv hr θ, polar_unit_inv_re θ]
  ring_nf

/-- Polar evaluation of `angledEscapeThreshold` at `r⁻¹ * exp (i * θ)` for `0 < r`. -/
@[simp, grind =]
theorem angledEscapeThreshold_inv_mul_exp (S : Set ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    angledEscapeThreshold S ((r : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) =
      maxAbsCoeff S / (r ^ 2 - 2 * r * Real.cos θ - 1) := by
  rw [← one_div]
  exact angledEscapeThreshold_polar S hr θ

/-- Nonnegativity of `angledEscapeThreshold S lam` when `1 < ‖lam‖⁻¹ ^ 2 - 2 * (lam⁻¹).re`. -/
theorem angledEscapeThreshold_nonneg (S : Set ℝ) {lam : ℂ}
    (hdenom : 1 < ‖lam‖⁻¹ ^ 2 - 2 * (lam⁻¹).re) :
    0 ≤ angledEscapeThreshold S lam := by
  rw [angledEscapeThreshold_def]
  exact div_nonneg (maxAbsCoeff_nonneg S) (sub_pos.mpr hdenom).le

end AngledEscapeThreshold

section AngledEscapeCriterion

private lemma isBounded_range_of_abs_le {f : ℕ → ℝ} {C : ℝ} (hC : ∀ j, |f j| ≤ C) :
    Bornology.IsBounded (Set.range f) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨C, ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  exact hC j

private lemma twoStepSeq_angled_growth {p : ℕ → ℝ} {M a b E δ : ℝ}
    (hp : ∀ k, |p k| ≤ M) (ha : 0 ≤ a) (hb : a + 1 < b) (hE : M = (b - a - 1) * E)
    (hδ : 0 < δ) {j : ℕ} (hj : E + δ ≤ |twoStepSeq p a b j|) :
    ∀ n : ℕ, ∃ m : ℕ, j ≤ m ∧ E + (b / (a + 1)) ^ n * δ ≤ |twoStepSeq p a b m| := by
  have ha1_pos : 0 < a + 1 := by linarith
  have hb_pos : 0 < b := by linarith
  intro n
  induction n with
  | zero =>
      refine ⟨j, le_rfl, ?_⟩
      simpa only [pow_zero, one_mul] using hj
  | succ n ih =>
      rcases ih with ⟨k, hjk, hk⟩
      set δ' : ℝ := (b / (a + 1)) ^ n * δ
      have hδ' : 0 < δ' := mul_pos (pow_pos (div_pos hb_pos ha1_pos) n) hδ
      have hnext : E + (b / (a + 1)) * δ' ≤ |twoStepSeq p a b (k + 1)| ∨
          E + (b / (a + 1)) * δ' ≤ |twoStepSeq p a b (k + 2)| := by
        by_contra hlt
        rw [not_or, not_le, not_le] at hlt
        rcases hlt with ⟨h1, h2⟩
        have hrec : b * twoStepSeq p a b k =
            p (k + 2) + a * twoStepSeq p a b (k + 1) - twoStepSeq p a b (k + 2) := by
          rw [twoStepSeq_succ_succ]
          ring
        have htri : b * |twoStepSeq p a b k| ≤
            |p (k + 2)| + a * |twoStepSeq p a b (k + 1)| + |twoStepSeq p a b (k + 2)| := by
          calc
            b * |twoStepSeq p a b k| = |b * twoStepSeq p a b k| := by
              rw [abs_mul, abs_of_pos hb_pos]
            _ = |p (k + 2) + a * twoStepSeq p a b (k + 1) - twoStepSeq p a b (k + 2)| := by
              rw [hrec]
            _ ≤ |p (k + 2) + a * twoStepSeq p a b (k + 1)| + |twoStepSeq p a b (k + 2)| :=
              abs_sub _ _
            _ ≤ (|p (k + 2)| + |a * twoStepSeq p a b (k + 1)|) + |twoStepSeq p a b (k + 2)| :=
              add_le_add (abs_add_le _ _) le_rfl
            _ = |p (k + 2)| + a * |twoStepSeq p a b (k + 1)| + |twoStepSeq p a b (k + 2)| := by
              rw [abs_mul, abs_of_nonneg ha, add_assoc]
        have h1' : a * |twoStepSeq p a b (k + 1)| ≤ a * (E + (b / (a + 1)) * δ') :=
          mul_le_mul_of_nonneg_left h1.le ha
        have hsum_lt : |p (k + 2)| + a * |twoStepSeq p a b (k + 1)| + |twoStepSeq p a b (k + 2)| <
            (b - a - 1) * E + a * (E + (b / (a + 1)) * δ') + (E + (b / (a + 1)) * δ') := by
          have hp_le : |p (k + 2)| ≤ (b - a - 1) * E := hE ▸ hp (k + 2)
          linarith
        have hrhs : (b - a - 1) * E + a * (E + (b / (a + 1)) * δ') +
            (E + (b / (a + 1)) * δ') = b * (E + δ') := by
          have hdiv : (a + 1) * (b / (a + 1)) = b := mul_div_cancel₀ b ha1_pos.ne'
          calc
            (b - a - 1) * E + a * (E + (b / (a + 1)) * δ') + (E + (b / (a + 1)) * δ')
                = b * E + ((a + 1) * (b / (a + 1))) * δ' := by ring
            _ = b * E + b * δ' := by rw [hdiv]
            _ = b * (E + δ') := by ring
        have hblt : b * (E + δ') < b * |twoStepSeq p a b k| := by
          have hble : b * (E + δ') ≤ b * |twoStepSeq p a b k| :=
            mul_le_mul_of_nonneg_left hk hb_pos.le
          linarith
        linarith
      rcases hnext with h1 | h2
      · refine ⟨k + 1, by omega, ?_⟩
        simpa only [δ', pow_succ', mul_assoc] using h1
      · refine ⟨k + 2, by omega, ?_⟩
        simpa only [δ', pow_succ', mul_assoc] using h2

/-- **Angled 2-step escape criterion**: for a bounded real set `S` and a complex point
`λ = r⁻¹ * exp (i * θ) ∈ ball 0 1` with `1 < r`, `θ ∈ (0, π / 2]`, and
`1 < r ^ 2 - 2 * r * cos θ`, a real power series `∑' j, (p j : ℂ) * λ ^ j` with `p j ∈ S`
vanishes at `λ` if and only if `|twoStepSeq p (2 * r * cos θ) (r ^ 2) j| ≤ E(S, λ)` for all
`j`. -/
theorem tsum_ofReal_eq_zero_iff_forall_abs_twoStepSeq_le_angledEscapeThreshold
    {S : Set ℝ} (hS : Bornology.IsBounded S) {r θ : ℝ} (hr : 1 < r)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) (hdenom : 1 < r ^ 2 - 2 * r * Real.cos θ)
    {p : ℕ → ℝ} (hp : ∀ j, p j ∈ S) :
    (∑' j, (p j : ℂ) * ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j = 0) ↔
      ∀ j, |twoStepSeq p (2 * r * Real.cos θ) (r ^ 2) j| ≤
        angledEscapeThreshold S ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let lam : ℂ := (1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hnorm_lam : ‖lam‖ = r⁻¹ := by
    dsimp only [lam]
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hr_pos]
  have hlam_ball : lam ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hnorm_lam]
    exact inv_lt_one_of_one_lt₀ hr
  have him : lam.im ≠ 0 := polar_unit_im_ne_zero hr_pos hθ0 hθpi
  have h2re : 2 * (lam⁻¹).re = 2 * r * Real.cos θ := by
    dsimp only [lam]
    rw [polar_unit_inv_re θ]
    ring
  have hsq : ‖lam‖⁻¹ ^ 2 = r ^ 2 := by
    rw [hnorm_lam, inv_inv]
  have hp_bdd : Bornology.IsBounded (Set.range p) := hS.subset (Set.range_subset_iff.mpr hp)
  rw [tsum_ofReal_eq_zero_iff_isBounded_twoStepSeq hp_bdd hlam_ball him, h2re, hsq]
  constructor
  · intro hq_bdd j
    by_contra hgt
    push Not at hgt
    let E : ℝ := angledEscapeThreshold S lam
    let δ : ℝ := |twoStepSeq p (2 * r * Real.cos θ) (r ^ 2) j| - E
    have hδ : 0 < δ := sub_pos.mpr hgt
    have hE_eq : E = maxAbsCoeff S / (r ^ 2 - 2 * r * Real.cos θ - 1) :=
      angledEscapeThreshold_polar S hr_pos θ
    have hD_pos : 0 < r ^ 2 - 2 * r * Real.cos θ - 1 := sub_pos.mpr hdenom
    have hM_eq : maxAbsCoeff S = (r ^ 2 - 2 * r * Real.cos θ - 1) * E := by
      rw [hE_eq, mul_div_cancel₀ _ hD_pos.ne']
    have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩
    have ha_nonneg : 0 ≤ 2 * r * Real.cos θ := by positivity
    have hp_abs : ∀ k, |p k| ≤ maxAbsCoeff S := fun k ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff hS (hp k)
    have hgrowth := twoStepSeq_angled_growth hp_abs ha_nonneg
      (by linarith : 2 * r * Real.cos θ + 1 < r ^ 2) hM_eq hδ
      (by dsimp only [δ]; linarith)
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hq_bdd
    have hq_le : ∀ m, |twoStepSeq p (2 * r * Real.cos θ) (r ^ 2) m| ≤ C := fun m ↦ by
      simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs] using hC ⟨m, rfl⟩
    have hratio : 1 < r ^ 2 / (2 * r * Real.cos θ + 1) :=
      (one_lt_div (by positivity)).mpr (by linarith)
    have htend : Tendsto (fun n : ℕ ↦ E + (r ^ 2 / (2 * r * Real.cos θ + 1)) ^ n * δ)
        atTop atTop :=
      tendsto_const_nhds.add_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt hratio).atTop_mul_const hδ)
    obtain ⟨n, hn⟩ := (htend.eventually (Filter.eventually_gt_atTop C)).exists
    obtain ⟨m, _, hm⟩ := hgrowth n
    linarith [hq_le m]
  · intro hle
    exact isBounded_range_of_abs_le hle

/-- Membership characterization for `sigmaSet (Complex.ofReal '' S)` along rays `θ ∈ (0, π / 2]`
in terms of the angled 2-step escape threshold. -/
theorem polar_mem_sigmaSet_ofReal_iff_exists_forall_abs_twoStepSeq_le
    {S : Set ℝ} (hS : Bornology.IsBounded S) {r θ : ℝ} (hr : 1 < r)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) (hdenom : 1 < r ^ 2 - 2 * r * Real.cos θ) :
    (1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) ∈ sigmaSet (Complex.ofReal '' S) ↔
      ∃ p : ℕ → ℝ, (∀ j, p j ∈ S) ∧ p 0 ≠ 0 ∧
        ∀ j, |twoStepSeq p (2 * r * Real.cos θ) (r ^ 2) j| ≤
          angledEscapeThreshold S ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let lam : ℂ := (1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hnorm_lam : ‖lam‖ = r⁻¹ := by
    dsimp only [lam]
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hr_pos]
  have hlam_lt : ‖lam‖ < 1 := by
    rw [hnorm_lam]
    exact inv_lt_one_of_one_lt₀ hr
  rw [mem_sigmaSet_image_ofReal_iff hS]
  constructor
  · rintro ⟨_, p, hp, hp0, hroot⟩
    refine ⟨p, hp, hp0, ?_⟩
    exact (tsum_ofReal_eq_zero_iff_forall_abs_twoStepSeq_le_angledEscapeThreshold
      hS hr hθ0 hθpi hdenom hp).mp hroot
  · rintro ⟨p, hp, hp0, hle⟩
    refine ⟨hlam_lt, p, hp, hp0, ?_⟩
    exact (tsum_ofReal_eq_zero_iff_forall_abs_twoStepSeq_le_angledEscapeThreshold
      hS hr hθ0 hθpi hdenom hp).mpr hle

end AngledEscapeCriterion

section RayDepthBounds

/-- **Angled exclusion corollary**: for a normalized real coefficient set `S` and
`λ = r⁻¹ * exp (i * θ)` (`1 < r`, `0 < θ ≤ π / 2`), if `0 < E(S, λ) < 1`, then
`λ ∉ sigmaSet (Complex.ofReal '' S)`. -/
theorem notMem_sigmaSet_of_angledEscapeThreshold_lt_one {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) {r θ : ℝ} (hr : 1 < r) (hθ0 : 0 < θ)
    (hθpi : θ ≤ Real.pi / 2)
    (hE_pos :
      0 < angledEscapeThreshold S ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)))
    (hE_lt :
      angledEscapeThreshold S ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) < 1) :
    (1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) ∉ sigmaSet (Complex.ofReal '' S) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hM1 : 1 ≤ maxAbsCoeff S := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hE_polar := angledEscapeThreshold_polar S hr_pos θ
  have hdenom : 1 < r ^ 2 - 2 * r * Real.cos θ := by
    have hdiv_pos : 0 < maxAbsCoeff S / (r ^ 2 - 2 * r * Real.cos θ - 1) := by
      rwa [← hE_polar]
    have hd_pos : 0 < r ^ 2 - 2 * r * Real.cos θ - 1 := by
      by_contra hle
      have hle' : r ^ 2 - 2 * r * Real.cos θ - 1 ≤ 0 := le_of_not_gt hle
      have hdiv_nonpos : maxAbsCoeff S / (r ^ 2 - 2 * r * Real.cos θ - 1) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by linarith) hle'
      linarith
    linarith
  rw [polar_mem_sigmaSet_ofReal_iff_exists_forall_abs_twoStepSeq_le hS.finite.isBounded hr
    hθ0 hθpi hdenom]
  rintro ⟨p, hp, hp0, hle⟩
  have h0 := hle 0
  rw [twoStepSeq_zero] at h0
  have h1p0 : 1 ≤ |p 0| := hS.one_le_abs (hp 0) hp0
  linarith

private lemma angled_bound_of_r_gt {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    {r θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (hr : Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1) < r) :
    (1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) ∉ sigmaSet (Complex.ofReal '' S) := by
  have hM1 : 1 ≤ maxAbsCoeff S := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩
  have hrad_gt_one : 1 < Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1) := by
    exact (Real.lt_sqrt zero_le_one).mpr (by nlinarith [sq_nonneg (Real.cos θ)])
  have hr1 : 1 < r := by linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hsub_pos : 0 < Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1) := by linarith
  have hdiff_gt : Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1) < r - Real.cos θ := by
    linarith
  have hsq_gt : Real.cos θ ^ 2 + maxAbsCoeff S + 1 < (r - Real.cos θ) ^ 2 := by
    have hsq := sq_lt_sq' (by linarith) hdiff_gt
    rwa [Real.sq_sqrt (by nlinarith [sq_nonneg (Real.cos θ)])] at hsq
  have hdenom_gt : maxAbsCoeff S < r ^ 2 - 2 * r * Real.cos θ - 1 := by
    nlinarith
  have hdenom_pos : 0 < r ^ 2 - 2 * r * Real.cos θ - 1 := by linarith
  have hE_eq := angledEscapeThreshold_polar S hr_pos θ
  have hE_pos :
      0 < angledEscapeThreshold S ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [hE_eq]
    exact div_pos (by linarith) hdenom_pos
  have hE_lt :
      angledEscapeThreshold S ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) < 1 := by
    rw [hE_eq]
    exact (div_lt_one hdenom_pos).mpr hdenom_gt
  exact notMem_sigmaSet_of_angledEscapeThreshold_lt_one hS hr1 hθ0 hθpi hE_pos hE_lt

/-- **Sharp ray-depth lower bound**: for a normalized real coefficient set `S` and any
`θ ∈ (0, π / 2]`,
`(Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1))⁻¹ ≤ angleRadius S θ`. -/
theorem inv_cos_add_sqrt_sq_le_angleRadius {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    (Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1))⁻¹ ≤ angleRadius S θ := by
  have hM1 : 1 ≤ maxAbsCoeff S := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩
  have hrad_gt_one : 1 < Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1) := by
    exact (Real.lt_sqrt zero_le_one).mpr (by nlinarith [sq_nonneg (Real.cos θ)])
  have hden_gt_one : 1 < Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1) := by
    linarith
  have hle_one : (Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1))⁻¹ ≤ 1 :=
    (inv_le_one_of_one_le₀ hden_gt_one.le)
  rw [le_angleRadius_iff hle_one]
  intro R hR hz
  by_contra hlt
  have hR_lt : R < (Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1))⁻¹ :=
    lt_of_not_ge hlt
  have hinv_gt : Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1) < R⁻¹ :=
    (lt_inv_comm₀ hR (by linarith)).mp hR_lt
  have hnot := angled_bound_of_r_gt hS hθ0 hθpi hinv_gt
  have heq : (1 / ((R⁻¹ : ℝ) : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) =
      (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [one_div, Complex.ofReal_inv, inv_inv]
  rw [heq] at hnot
  exact hnot hz

/-- **Printed ray-depth lower bound**: for a normalized real coefficient set `S` and any
`θ ∈ (0, π / 2]`,
`(Real.cos θ + Real.sqrt (Real.cos θ + maxAbsCoeff S + 1))⁻¹ ≤ angleRadius S θ`. -/
theorem inv_cos_add_sqrt_le_angleRadius {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    (Real.cos θ + Real.sqrt (Real.cos θ + maxAbsCoeff S + 1))⁻¹ ≤ angleRadius S θ := by
  have hM1 : 1 ≤ maxAbsCoeff S := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθpi⟩
  have hcos_le_one : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_sq_le : Real.cos θ ^ 2 ≤ Real.cos θ := by nlinarith
  have hsqrt_le : Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1) ≤
      Real.sqrt (Real.cos θ + maxAbsCoeff S + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hpos_den : 0 < Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1) := by
    have h0 : 0 < Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1) :=
      Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (Real.cos θ)])
    linarith
  have hinv_le : (Real.cos θ + Real.sqrt (Real.cos θ + maxAbsCoeff S + 1))⁻¹ ≤
      (Real.cos θ + Real.sqrt (Real.cos θ ^ 2 + maxAbsCoeff S + 1))⁻¹ :=
    (inv_le_inv₀ (by linarith) hpos_den).mpr (by linarith)
  exact hinv_le.trans (inv_cos_add_sqrt_sq_le_angleRadius hS hθ0 hθpi)

end RayDepthBounds

end Papers.arxiv_2505_18317
