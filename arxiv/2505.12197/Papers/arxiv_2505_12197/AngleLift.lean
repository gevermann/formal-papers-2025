module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Marco Marin, Emeric Roulley,
   "Filamentation near monotone zonal vortex caps", arXiv:2505.12197,
   https://arxiv.org/abs/2505.12197. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_12197/README.md.
-/

public import Papers.arxiv_2505_12197.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Angle Lifting, Homotopy Lifting, Arc-Length Bounds, and Band Extraction on `𝕊²`

Continuous and differentiable angle lifting for nonvanishing complex curves, homotopy lifting on
compact rectangles, rectifiable arc-length lower and upper bounds via `eVariationOn` for spherical
and `C¹` curves, and intermediate-value sub-arc extraction for continuous real functions.

## Main declarations

* `Papers.arxiv_2505_12197.horizComplex`: horizontal projection `(x₀, x₁) ∈ ℂ` of a point on
  `UnitSphere2`, with `horizComplex_sphereChart1` and `norm_horizComplex_eq_sin_arccos`.
* `Papers.arxiv_2505_12197.exists_continuous_angleLift`,
  `Papers.arxiv_2505_12197.angleLift_unique`,
  `Papers.arxiv_2505_12197.hasDerivWithinAt_angleLift`: existence, uniqueness, and derivative
  formula for continuous polar-angle lifts on `[a, b]`.
* `Papers.arxiv_2505_12197.exists_homotopy_angleLift`: continuous homotopy angle lifting on a
  compact rectangle `[0, T] × [a, b]`.
* `Papers.arxiv_2505_12197.eVariationOn_sphereChart1_ge`: lower bound on `eVariationOn` for a
  spherical curve whose colatitude satisfies `sin (Θ s) ≥ β`.
* `Papers.arxiv_2505_12197.eVariationOn_le_ofReal_integral_norm_deriv`: `C¹` arc-length upper
  bound `eVariationOn f (Icc a b) ≤ ENNReal.ofReal (∫ s in a..b, ‖f' s‖)`.
* `Papers.arxiv_2505_12197.exists_subinterval_in_band`: IVT extraction of a subinterval
  staying inside a band of width `|μ|`.

## Axioms

All results in this module rely solely on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12197

open Metric Set Filter
open scoped ENNReal Real Topology

/-! ### 1. Horizontal Complex Projection on `UnitSphere2` -/

/-- Horizontal complex projection `x ↦ x₀ + i x₁` of a point on `UnitSphere2`. -/
@[expose] def horizComplex (x : UnitSphere2) : ℂ :=
  ⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩

theorem horizComplex_def (x : UnitSphere2) :
    horizComplex x = ⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩ := rfl

@[simp] theorem horizComplex_re (x : UnitSphere2) :
    (horizComplex x).re = (x : EuclideanSpace ℝ (Fin 3)) 0 := rfl

@[simp] theorem horizComplex_im (x : UnitSphere2) :
    (horizComplex x).im = (x : EuclideanSpace ℝ (Fin 3)) 1 := rfl

/-- In colatitude-longitude coordinates `sphereChart1 θ φ`, the horizontal projection is
`sin θ · exp (i φ)`. -/
theorem horizComplex_sphereChart1 (θ φ : ℝ) :
    horizComplex (sphereChart1 θ φ) = ↑(Real.sin θ) * Complex.exp (↑φ * Complex.I) := by
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp only [horizComplex_re, sphereChart1_coe_zero, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      add_zero, sub_zero, mul_one]
  · simp only [horizComplex_im, sphereChart1_coe_one, Complex.mul_im, Complex.add_im,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]

/-- The modulus of the horizontal projection equals `sin (arccos x₂)`. -/
theorem norm_horizComplex_eq_sin_arccos (x : UnitSphere2) :
    ‖horizComplex x‖ = Real.sin (Real.arccos ((x : EuclideanSpace ℝ (Fin 3)) 2)) := by
  have hx_norm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hsq :
      ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 + ((x : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
        ((x : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 := by
    have h1 := congrArg (fun r : ℝ ↦ r ^ 2) hx_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  rw [Complex.norm_def, Complex.normSq_apply, horizComplex_re, horizComplex_im,
    Real.sin_arccos]
  congr 1
  linarith

/-! ### 2. Continuous and Differentiable Angle Lifting on `[a, b]` -/

private lemma slitPlane_of_norm_sub_lt_half {z w : ℂ} (hw : w ≠ 0)
    (h : ‖z - w‖ < ‖w‖ / 2) : z / w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hdiv : ‖(z - w) / w‖ < 1 / 2 := by
    rw [norm_div, div_lt_iff₀ hw_pos]
    linarith
  have hre : -‖(z - w) / w‖ ≤ ((z - w) / w).re := by
    have := Complex.abs_re_le_norm ((z - w) / w)
    linarith [neg_abs_le ((z - w) / w).re]
  have hsplit : z / w = 1 + (z - w) / w := by
    field_simp [hw]
    ring
  rw [hsplit, Complex.add_re, Complex.one_re]
  linarith

private lemma polar_mul_arg {z w : ℂ} (hw : w ≠ 0) {φ : ℝ}
    (hφ : w = ↑‖w‖ * Complex.exp (↑φ * Complex.I)) :
    z = ↑‖z‖ * Complex.exp (↑(φ + Complex.arg (z / w)) * Complex.I) := by
  have hq : z / w = ↑‖z / w‖ * Complex.exp (↑(Complex.arg (z / w)) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (z / w)).symm
  have hzw : z = (z / w) * w := by field_simp [hw]
  calc
    z = (z / w) * w := hzw
    _ = (↑‖z / w‖ * Complex.exp (↑(Complex.arg (z / w)) * Complex.I)) *
          (↑‖w‖ * Complex.exp (↑φ * Complex.I)) := by rw [← hq, ← hφ]
    _ = ↑(‖z / w‖ * ‖w‖) *
          (Complex.exp (↑(Complex.arg (z / w)) * Complex.I) *
            Complex.exp (↑φ * Complex.I)) := by push_cast; ring
    _ = ↑‖z‖ * Complex.exp (↑(φ + Complex.arg (z / w)) * Complex.I) := by
        rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw), ← Complex.exp_add]
        congr 2
        push_cast
        ring

private lemma continuousOn_union_Icc {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f : ℝ → ℝ} (h₁ : ContinuousOn f (Icc a c)) (h₂ : ContinuousOn f (Icc c b)) :
    ContinuousOn f (Icc a b) := by
  have hunion : Icc a c ∪ Icc c b = Icc a b := Icc_union_Icc_eq_Icc hac hcb
  rw [← hunion]
  exact h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc

private lemma continuousOn_arg_div_slit {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → ℂ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hg_ne : ∀ x ∈ s, g x ≠ 0) (hslit : ∀ x ∈ s, f x / g x ∈ Complex.slitPlane) :
    ContinuousOn (fun x ↦ Complex.arg (f x / g x)) s := by
  intro x hx
  have hdiv : ContinuousWithinAt (fun y ↦ f y / g y) s x := (hf x hx).div (hg x hx) (hg_ne x hx)
  exact (Complex.continuousAt_arg (hslit x hx)).comp_continuousWithinAt
    (f := fun y ↦ f y / g y) hdiv

private lemma exists_grid_slit_1d {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℂ}
    (hw_cont : ContinuousOn w (Icc a b)) (hw_ne : ∀ t ∈ Icc a b, w t ≠ 0) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (j : ℕ), j < N →
        let tj : ℝ := a + (j : ℝ) * (b - a) / (N : ℝ)
        let tj1 : ℝ := a + ((j + 1 : ℕ) : ℝ) * (b - a) / (N : ℝ)
        ∀ t ∈ Icc tj tj1, w t / w tj ∈ Complex.slitPlane := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨t₀, ht₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne hw_cont.norm
  set δ : ℝ := ‖w t₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hw_ne t₀ ht₀)
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hw_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η, hη, hη_bound⟩ := hunif (δ / 2) (half_pos hδ)
  obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / η)
  refine ⟨max 1 M, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M), ?_⟩
  set N : ℕ := max 1 M
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M))
  have hstep : (b - a) / (N : ℝ) < η := by
    rw [div_lt_iff₀ hN_pos]
    have hM' : (b - a) / η < (N : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr (le_max_right 1 M))
    have := (div_lt_iff₀ hη).mp hM'
    linarith
  intro j hj tj tj1 t ht
  have htj_mem : tj ∈ Icc a b := by
    constructor
    · have : (0 : ℝ) ≤ (j : ℝ) * (b - a) / (N : ℝ) := by
        have hba : 0 ≤ b - a := sub_nonneg.mpr hab
        positivity
      linarith
    · have hjN : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt hj)
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hle : (j : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hN_pos]
        nlinarith
      linarith
  have htj1_le : tj1 ≤ b := by
    have hjN : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hle : ((j + 1 : ℕ) : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
      rw [div_le_iff₀ hN_pos]
      nlinarith
    linarith
  have ht_mem : t ∈ Icc a b := ⟨le_trans htj_mem.1 ht.1, le_trans ht.2 htj1_le⟩
  have hdist : dist t tj < η := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hdiff : tj1 - tj = (b - a) / (N : ℝ) := by
      dsimp only [tj, tj1]
      push_cast
      ring
    linarith [ht.2]
  have hw_dist : ‖w t - w tj‖ < δ / 2 := by
    simpa [dist_eq_norm] using hη_bound t ht_mem tj htj_mem hdist
  have hwtj_ge : δ ≤ ‖w tj‖ := hmin htj_mem
  exact slitPlane_of_norm_sub_lt_half (hw_ne tj htj_mem) (by linarith)

/-- Existence of a continuous angle lift `Φ` on `[a, b]` for any nonvanishing continuous complex
curve `w : ℝ → ℂ` with prescribed initial angle `φ₀`. -/
theorem exists_continuous_angleLift {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℂ}
    (hw_cont : ContinuousOn w (Set.Icc a b)) (hw_ne : ∀ t ∈ Set.Icc a b, w t ≠ 0)
    {φ₀ : ℝ} (hφ₀ : w a = ↑‖w a‖ * Complex.exp (↑φ₀ * Complex.I)) :
    ∃ Φ : ℝ → ℝ, ContinuousOn Φ (Set.Icc a b) ∧ Φ a = φ₀ ∧
      ∀ t ∈ Set.Icc a b, w t = ↑‖w t‖ * Complex.exp (↑(Φ t) * Complex.I) := by
  obtain ⟨N, hN_pos, hslit⟩ := exists_grid_slit_1d hab hw_cont hw_ne
  let gp : ℕ → ℝ := fun k ↦ a + (k : ℝ) * (b - a) / (N : ℝ)
  have hgp_mono : ∀ k, gp k ≤ gp (k + 1) := fun k ↦ by
    dsimp only [gp]
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hstep : 0 ≤ (b - a) / (N : ℝ) := div_nonneg hba hN'
    have hdiff : a + ((k + 1 : ℕ) : ℝ) * (b - a) / (N : ℝ) -
        (a + (k : ℝ) * (b - a) / (N : ℝ)) = (b - a) / (N : ℝ) := by
      push_cast; ring
    linarith
  have hgp_zero : gp 0 = a := by simp [gp]
  have hgp_N : gp N = b := by
    dsimp only [gp]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
    field_simp [hN0]
    ring
  have hgp_le_b : ∀ k ≤ N, gp k ≤ b := fun k hk ↦ by
    dsimp only [gp]
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hle : (k : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
      rw [div_le_iff₀ hN']
      have hk' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      nlinarith
    linarith
  have hgp_ge_a : ∀ k, a ≤ gp k := fun k ↦ by
    dsimp only [gp]
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have : 0 ≤ (k : ℝ) * (b - a) / (N : ℝ) := by positivity
    linarith
  have hstep : ∀ k ≤ N,
      ∃ Φ : ℝ → ℝ, ContinuousOn Φ (Icc a (gp k)) ∧ Φ a = φ₀ ∧
        ∀ t ∈ Icc a (gp k), w t = ↑‖w t‖ * Complex.exp (↑(Φ t) * Complex.I) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ φ₀, continuousOn_const, rfl, ?_⟩
      intro t ht
      rw [hgp_zero] at ht
      have hta : t = a := le_antisymm ht.2 ht.1
      rw [hta]
      exact hφ₀
    | succ k ih =>
      intro hk
      obtain ⟨Φk, hΦk_cont, hΦk_a, hΦk_eq⟩ := ih (Nat.le_of_succ_le hk)
      let Φ : ℝ → ℝ := fun t ↦
        if t ≤ gp k then Φk t else Φk (gp k) + Complex.arg (w t / w (gp k))
      have hsub₁ : Icc a (gp k) ⊆ Icc a b :=
        Icc_subset_Icc_right (hgp_le_b k (Nat.le_of_succ_le hk))
      have hsub₂ : Icc (gp k) (gp (k + 1)) ⊆ Icc a b :=
        Icc_subset_Icc (hgp_ge_a k) (hgp_le_b (k + 1) hk)
      have hgp_mem : gp k ∈ Icc a (gp k) := ⟨hgp_ge_a k, le_rfl⟩
      have hw_gpk_ne : w (gp k) ≠ 0 := hw_ne (gp k) (hsub₁ hgp_mem)
      have hΦ_eq_left : EqOn Φ Φk (Icc a (gp k)) := fun t ht ↦ by simp [Φ, ht.2]
      have hΦ_eq_right :
          EqOn Φ (fun t ↦ Φk (gp k) + Complex.arg (w t / w (gp k))) (Icc (gp k) (gp (k + 1))) := by
        intro t ht
        dsimp only [Φ]
        split_ifs with hle
        · have hteq : t = gp k := le_antisymm hle ht.1
          rw [hteq, div_self hw_gpk_ne, Complex.arg_one, add_zero]
        · rfl
      have hcont_right :
          ContinuousOn (fun t ↦ Φk (gp k) + Complex.arg (w t / w (gp k)))
            (Icc (gp k) (gp (k + 1))) := by
        refine continuousOn_const.add ?_
        exact continuousOn_arg_div_slit (hw_cont.mono hsub₂) continuousOn_const
          (fun _ _ ↦ hw_gpk_ne) (hslit k hk)
      refine ⟨Φ, ?_, ?_, ?_⟩
      · exact continuousOn_union_Icc (hgp_ge_a k) (hgp_mono k)
          (hΦk_cont.congr hΦ_eq_left) (hcont_right.congr hΦ_eq_right)
      · rw [hΦ_eq_left ⟨le_rfl, hgp_ge_a k⟩, hΦk_a]
      · intro t ht
        by_cases hle : t ≤ gp k
        · rw [hΦ_eq_left ⟨ht.1, hle⟩]
          exact hΦk_eq t ⟨ht.1, hle⟩
        · have hmem : t ∈ Icc (gp k) (gp (k + 1)) := ⟨le_of_not_ge hle, ht.2⟩
          rw [hΦ_eq_right hmem]
          exact polar_mul_arg hw_gpk_ne (hΦk_eq (gp k) hgp_mem)
  obtain ⟨Φ, hcont, ha, heq⟩ := hstep N le_rfl
  rw [hgp_N] at hcont heq
  exact ⟨Φ, hcont, ha, heq⟩

/-- Uniqueness of a continuous angle lift on `[a, b]` with prescribed initial value at `a`. -/
theorem angleLift_unique {a b : ℝ} {w : ℝ → ℂ}
    (hw_ne : ∀ t ∈ Set.Icc a b, w t ≠ 0) {Φ₁ Φ₂ : ℝ → ℝ}
    (h₁ : ContinuousOn Φ₁ (Set.Icc a b)) (h₂ : ContinuousOn Φ₂ (Set.Icc a b))
    (h0 : Φ₁ a = Φ₂ a)
    (heq₁ : ∀ t ∈ Set.Icc a b, w t = ↑‖w t‖ * Complex.exp (↑(Φ₁ t) * Complex.I))
    (heq₂ : ∀ t ∈ Set.Icc a b, w t = ↑‖w t‖ * Complex.exp (↑(Φ₂ t) * Complex.I)) :
    ∀ t ∈ Set.Icc a b, Φ₁ t = Φ₂ t := by
  let d : ℝ → ℝ := fun t ↦ (Φ₁ t - Φ₂ t) / (2 * Real.pi)
  have hd_cont : ContinuousOn d (Icc a b) := (h₁.sub h₂).div_const (2 * Real.pi)
  have hd_int : ∀ t ∈ Icc a b, ∃ k : ℤ, d t = k := by
    intro t ht
    have hnorm_ne : (↑‖w t‖ : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_ne t ht))
    have hexp :
        Complex.exp (↑(Φ₁ t) * Complex.I) = Complex.exp (↑(Φ₂ t) * Complex.I) := by
      have hcomb := (heq₁ t ht).symm.trans (heq₂ t ht)
      exact mul_left_cancel₀ hnorm_ne hcomb
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    refine ⟨k, ?_⟩
    dsimp only [d]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]
    linarith
  have hd_a : d a = 0 := by simp [d, h0]
  intro t ht
  by_contra hne
  have hdt_ne : d t ≠ 0 := by
    intro hzero
    apply hne
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have := (div_eq_zero_iff.mp hzero).resolve_right h2pi
    linarith
  obtain ⟨k, hk⟩ := hd_int t ht
  have hk_ne : k ≠ 0 := by
    intro h0k
    apply hdt_ne
    rw [hk, h0k, Int.cast_zero]
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
  · have hle : d t ≤ -1 := by
      rw [hk]
      exact_mod_cast Int.le_sub_one_of_lt hk_neg
    have hmid : (-1 / 2 : ℝ) ∈ Icc (d t) (d a) := ⟨by linarith, by rw [hd_a]; norm_num⟩
    obtain ⟨c, hc, hcd⟩ := intermediate_value_Icc' ht.1 (hd_cont.mono hsub) hmid
    obtain ⟨m, hm⟩ := hd_int c (hsub hc)
    rw [hcd] at hm
    have hm1 : (-1 : ℤ) < m := by
      have : ((-1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hm2 : m < (0 : ℤ) := by
      have : (m : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · have hge : (1 : ℝ) ≤ d t := by
      rw [hk]
      exact_mod_cast Int.add_one_le_of_lt hk_pos
    have hmid : (1 / 2 : ℝ) ∈ Icc (d a) (d t) := ⟨by rw [hd_a]; norm_num, by linarith⟩
    obtain ⟨c, hc, hcd⟩ := intermediate_value_Icc ht.1 (hd_cont.mono hsub) hmid
    obtain ⟨m, hm⟩ := hd_int c (hsub hc)
    rw [hcd] at hm
    have hm1 : (0 : ℤ) < m := by
      have : ((0 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hm2 : m < (1 : ℤ) := by
      have : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

/-- Derivative formula for a continuous angle lift `Φ` of a complex curve `w` at a point `t`
where `w` is differentiable: `Φ'(t) = Im (w'(t) / w(t))`. -/
theorem hasDerivWithinAt_angleLift {a b : ℝ} {w : ℝ → ℂ}
    (hw_ne : ∀ t ∈ Set.Icc a b, w t ≠ 0) {Φ : ℝ → ℝ}
    (hΦ_cont : ContinuousOn Φ (Set.Icc a b))
    (hΦ_eq : ∀ t ∈ Set.Icc a b, w t = ↑‖w t‖ * Complex.exp (↑(Φ t) * Complex.I))
    {t : ℝ} (ht : t ∈ Set.Icc a b) {w' : ℂ} (hw' : HasDerivAt w w' t) :
    HasDerivWithinAt Φ ((w' / w t).im) (Set.Icc a b) t := by
  have hwt_ne : w t ≠ 0 := hw_ne t ht
  let q : ℝ → ℂ := fun s ↦ w s / w t
  let ψ : ℝ → ℝ := fun s ↦ Φ t + Complex.arg (q s)
  have hq_deriv : HasDerivAt q (w' / w t) t := hw'.div_const (w t)
  have hqt : q t = 1 := div_self hwt_ne
  have hq_slit : q t ∈ Complex.slitPlane := by
    rw [hqt]
    exact Complex.one_mem_slitPlane
  have hlog_deriv : HasDerivAt (fun s ↦ Complex.log (q s)) (w' / w t) t := by
    have h1 := hq_deriv.clog_real hq_slit
    simpa [hqt] using h1
  have harg_deriv : HasDerivAt (fun s ↦ Complex.arg (q s)) ((w' / w t).im) t := by
    have him : HasDerivAt (fun s ↦ Complex.imCLM (Complex.log (q s)))
        (Complex.imCLM (w' / w t)) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog_deriv
    simpa [Complex.log_im] using him
  have hψ_deriv : HasDerivAt ψ ((w' / w t).im) t := harg_deriv.const_add (Φ t)
  have hψ_t : ψ t = Φ t := by
    dsimp only [ψ]
    rw [hqt, Complex.arg_one, add_zero]
  have hdiff_cont : ContinuousWithinAt (fun s ↦ Φ s - ψ s) (Icc a b) t :=
    (hΦ_cont t ht).sub hψ_deriv.continuousAt.continuousWithinAt
  have hev_small : ∀ᶠ s in 𝓝[Icc a b] t, |Φ s - ψ s| < Real.pi := by
    have h0 : Φ t - ψ t = 0 := by rw [hψ_t, sub_self]
    have hmem : Iio Real.pi ∈ 𝓝 (|Φ t - ψ t|) := by
      rw [h0, abs_zero]
      exact Iio_mem_nhds Real.pi_pos
    exact hdiff_cont.abs.eventually hmem
  have hev_mem : ∀ᶠ s in 𝓝[Icc a b] t, s ∈ Icc a b := self_mem_nhdsWithin
  have hev_eq : Φ =ᶠ[𝓝[Icc a b] t] ψ := by
    filter_upwards [hev_small, hev_mem] with s hs_small hs_mem
    have hws_ne : w s ≠ 0 := hw_ne s hs_mem
    have hpol_ψ : w s = ↑‖w s‖ * Complex.exp (↑(ψ s) * Complex.I) :=
      polar_mul_arg hwt_ne (hΦ_eq t ht)
    have hpol_Φ : w s = ↑‖w s‖ * Complex.exp (↑(Φ s) * Complex.I) := hΦ_eq s hs_mem
    have hnorm_ne : (↑‖w s‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hws_ne)
    have hexp :
        Complex.exp (↑(Φ s) * Complex.I) = Complex.exp (↑(ψ s) * Complex.I) :=
      mul_left_cancel₀ hnorm_ne (hpol_Φ.symm.trans hpol_ψ)
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    have hdiff : Φ s - ψ s = (k : ℝ) * (2 * Real.pi) := by linarith
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hs_small
    have hk_abs : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      have hk_lt : (|k| : ℝ) < (1 : ℤ) := by simpa using hk_abs
      have hk_int : |k| < 1 := by exact_mod_cast hk_lt
      rcases abs_lt.mp hk_int with ⟨h1, h2⟩
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hdiff
    linarith
  exact hψ_deriv.hasDerivWithinAt.congr_of_eventuallyEq hev_eq hψ_t.symm

/-! ### 3. Homotopy Angle Lifting on a Compact Rectangle `[0, T] × [a, b]` -/

private lemma exists_grid_slit_rect {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {W : ℝ → ℝ → ℂ}
    (hW_cont : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ Icc a b))
    (hW_ne : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc a b, W t s ≠ 0) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (j : ℕ), j < N →
        let tj : ℝ := (j : ℝ) * T / (N : ℝ)
        let tj1 : ℝ := ((j + 1 : ℕ) : ℝ) * T / (N : ℝ)
        ∀ t ∈ Icc tj tj1, ∀ s ∈ Icc a b, W t s / W tj s ∈ Complex.slitPlane := by
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hK_ne : (Icc (0 : ℝ) T ×ˢ Icc a b).Nonempty :=
    ⟨(0, a), left_mem_Icc.mpr hT, left_mem_Icc.mpr hab⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hK_ne hW_cont.norm
  set δ : ℝ := ‖W p₀.1 p₀.2‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hW_ne p₀.1 hp₀.1 p₀.2 hp₀.2)
  have hunif := hK.uniformContinuousOn_of_continuous hW_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η, hη, hη_bound⟩ := hunif (δ / 2) (half_pos hδ)
  obtain ⟨M, hM⟩ := exists_nat_gt (T / η)
  refine ⟨max 1 M, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M), ?_⟩
  set N : ℕ := max 1 M
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 M))
  have hstep : T / (N : ℝ) < η := by
    rw [div_lt_iff₀ hN_pos]
    have hM' : T / η < (N : ℝ) := lt_of_lt_of_le hM (Nat.cast_le.mpr (le_max_right 1 M))
    have := (div_lt_iff₀ hη).mp hM'
    linarith
  intro j hj tj tj1 t ht s hs
  have htj_mem : tj ∈ Icc (0 : ℝ) T := by
    constructor
    · positivity
    · have hjN : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt hj)
      rw [div_le_iff₀ hN_pos]
      nlinarith
  have htj1_le : tj1 ≤ T := by
    have hjN : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
    rw [div_le_iff₀ hN_pos]
    nlinarith
  have ht_mem : t ∈ Icc (0 : ℝ) T := ⟨le_trans htj_mem.1 ht.1, le_trans ht.2 htj1_le⟩
  have hdist : dist (t, s) (tj, s) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hdiff : tj1 - tj = T / (N : ℝ) := by
      dsimp only [tj, tj1]
      push_cast
      ring
    linarith [ht.2]
  have hw_dist : ‖W t s - W tj s‖ < δ / 2 := by
    simpa [dist_eq_norm, Function.uncurry] using
      hη_bound (t, s) ⟨ht_mem, hs⟩ (tj, s) ⟨htj_mem, hs⟩ hdist
  have hwtj_ge : δ ≤ ‖W tj s‖ := by
    simpa [δ, Function.uncurry] using hmin (show (tj, s) ∈ Icc (0 : ℝ) T ×ˢ Icc a b from ⟨htj_mem,
      hs⟩)
  exact slitPlane_of_norm_sub_lt_half (hW_ne tj htj_mem s hs) (by linarith)

/-- Continuous homotopy angle lifting on the compact rectangle `[0, T] × [a, b]`: for any
nonvanishing continuous `W : ℝ → ℝ → ℂ` on `[0, T] × [a, b]`, there exists a phase `Φ` that is
continuous in `t ∈ [0, T]` for each `s ∈ [a, b]`, continuous in `s ∈ [a, b]` at `t = 0` and
`t = T`, and satisfies `W t s = ‖W t s‖ · exp (i Φ t s)`. -/
theorem exists_homotopy_angleLift {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {W : ℝ → ℝ → ℂ}
    (hW_cont : ContinuousOn (Function.uncurry W) (Set.Icc 0 T ×ˢ Set.Icc a b))
    (hW_ne : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc a b, W t s ≠ 0) :
    ∃ Φ : ℝ → ℝ → ℝ,
      (∀ s ∈ Set.Icc a b, ContinuousOn (fun t ↦ Φ t s) (Set.Icc 0 T)) ∧
      ContinuousOn (fun s ↦ Φ 0 s) (Set.Icc a b) ∧
      ContinuousOn (fun s ↦ Φ T s) (Set.Icc a b) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc a b,
        W t s = ↑‖W t s‖ * Complex.exp (↑(Φ t s) * Complex.I) := by
  have hW_slice_s : ∀ t ∈ Icc (0 : ℝ) T, ContinuousOn (fun s ↦ W t s) (Icc a b) := fun t ht ↦
    hW_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨ht, hs⟩)
  have hW_slice_t : ∀ s ∈ Icc a b, ContinuousOn (fun t ↦ W t s) (Icc 0 T) := fun s hs ↦
    hW_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht ↦ ⟨ht, hs⟩)
  obtain ⟨Φ₀, hΦ₀_cont, _, hΦ₀_eq⟩ := exists_continuous_angleLift hab
    (hW_slice_s 0 (left_mem_Icc.mpr hT)) (hW_ne 0 (left_mem_Icc.mpr hT))
    (φ₀ := Complex.arg (W 0 a)) (Complex.norm_mul_exp_arg_mul_I (W 0 a)).symm
  obtain ⟨N, hN_pos, hslit⟩ := exists_grid_slit_rect hT hab hW_cont hW_ne
  let gp : ℕ → ℝ := fun k ↦ (k : ℝ) * T / (N : ℝ)
  have hgp_zero : gp 0 = 0 := by simp [gp]
  have hgp_N : gp N = T := by
    dsimp only [gp]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
    field_simp [hN0]
  have hgp_mono : ∀ k, gp k ≤ gp (k + 1) := fun k ↦ by
    dsimp only [gp]
    have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hdiff : ((k + 1 : ℕ) : ℝ) * T / (N : ℝ) - (k : ℝ) * T / (N : ℝ) = T / (N : ℝ) := by
      push_cast; ring
    have : 0 ≤ T / (N : ℝ) := div_nonneg hT hN'
    linarith
  have hgp_nonneg : ∀ k, 0 ≤ gp k := fun k ↦ by dsimp only [gp]; positivity
  have hgp_le_T : ∀ k ≤ N, gp k ≤ T := fun k hk ↦ by
    dsimp only [gp]
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_le_iff₀ hN']
    have hk' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
    nlinarith
  have hstep : ∀ k ≤ N,
      ∃ Φ : ℝ → ℝ → ℝ,
        (∀ s ∈ Icc a b, ContinuousOn (fun t ↦ Φ t s) (Icc 0 (gp k))) ∧
        ContinuousOn (fun s ↦ Φ 0 s) (Icc a b) ∧
        ContinuousOn (fun s ↦ Φ (gp k) s) (Icc a b) ∧
        ∀ t ∈ Icc 0 (gp k), ∀ s ∈ Icc a b,
          W t s = ↑‖W t s‖ * Complex.exp (↑(Φ t s) * Complex.I) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ s ↦ Φ₀ s, fun _ _ ↦ continuousOn_const, hΦ₀_cont, hΦ₀_cont, ?_⟩
      intro t ht s hs
      rw [hgp_zero] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0]
      exact hΦ₀_eq s hs
    | succ k ih =>
      intro hk
      obtain ⟨Φk, hΦk_t, hΦk_0, hΦk_end, hΦk_eq⟩ := ih (Nat.le_of_succ_le hk)
      let Φ : ℝ → ℝ → ℝ := fun t s ↦
        if t ≤ gp k then Φk t s else Φk (gp k) s + Complex.arg (W t s / W (gp k) s)
      have hsub₁ : Icc 0 (gp k) ⊆ Icc 0 T :=
        Icc_subset_Icc_right (hgp_le_T k (Nat.le_of_succ_le hk))
      have hsub₂ : Icc (gp k) (gp (k + 1)) ⊆ Icc 0 T :=
        Icc_subset_Icc (hgp_nonneg k) (hgp_le_T (k + 1) hk)
      have hgpk_mem : gp k ∈ Icc 0 T := ⟨hgp_nonneg k, hgp_le_T k (Nat.le_of_succ_le hk)⟩
      have hgpk1_mem : gp (k + 1) ∈ Icc 0 T := ⟨hgp_nonneg (k + 1), hgp_le_T (k + 1) hk⟩
      have hΦ_end_eq :
          EqOn (fun s ↦ Φ (gp (k + 1)) s)
            (fun s ↦ Φk (gp k) s + Complex.arg (W (gp (k + 1)) s / W (gp k) s)) (Icc a b) := by
        intro s hs
        dsimp only [Φ]
        split_ifs with hle
        · have heq : gp (k + 1) = gp k := le_antisymm hle (hgp_mono k)
          rw [heq, div_self (hW_ne (gp k) hgpk_mem s hs), Complex.arg_one, add_zero]
        · rfl
      refine ⟨Φ, ?_, ?_, ?_, ?_⟩
      · intro s hs
        have hleft : EqOn (fun t ↦ Φ t s) (fun t ↦ Φk t s) (Icc 0 (gp k)) :=
          fun t ht ↦ by simp [Φ, ht.2]
        have hright :
            EqOn (fun t ↦ Φ t s)
              (fun t ↦ Φk (gp k) s + Complex.arg (W t s / W (gp k) s))
              (Icc (gp k) (gp (k + 1))) := by
          intro t ht
          dsimp only [Φ]
          split_ifs with hle
          · have hteq : t = gp k := le_antisymm hle ht.1
            rw [hteq, div_self (hW_ne (gp k) hgpk_mem s hs), Complex.arg_one, add_zero]
          · rfl
        have hcont_r :
            ContinuousOn (fun t ↦ Φk (gp k) s + Complex.arg (W t s / W (gp k) s))
              (Icc (gp k) (gp (k + 1))) := by
          refine continuousOn_const.add ?_
          exact continuousOn_arg_div_slit ((hW_slice_t s hs).mono hsub₂) continuousOn_const
            (fun _ _ ↦ hW_ne (gp k) hgpk_mem s hs) (fun t ht ↦ hslit k hk t ht s hs)
        exact continuousOn_union_Icc (hgp_nonneg k) (hgp_mono k)
          ((hΦk_t s hs).congr hleft) (hcont_r.congr hright)
      · exact hΦk_0.congr (fun s _ ↦ by simp [Φ, hgp_nonneg k])
      · refine (hΦk_end.add ?_).congr hΦ_end_eq
        exact continuousOn_arg_div_slit (hW_slice_s (gp (k + 1)) hgpk1_mem)
          (hW_slice_s (gp k) hgpk_mem) (fun s hs ↦ hW_ne (gp k) hgpk_mem s hs)
          (fun s hs ↦ hslit k hk (gp (k + 1)) ⟨hgp_mono k, le_rfl⟩ s hs)
      · intro t ht s hs
        by_cases hle : t ≤ gp k
        · have : Φ t s = Φk t s := by simp [Φ, hle]
          rw [this]
          exact hΦk_eq t ⟨ht.1, hle⟩ s hs
        · have : Φ t s = Φk (gp k) s + Complex.arg (W t s / W (gp k) s) := by simp [Φ, hle]
          rw [this]
          exact polar_mul_arg (hW_ne (gp k) hgpk_mem s hs)
            (hΦk_eq (gp k) ⟨hgp_nonneg k, le_rfl⟩ s hs)
  obtain ⟨Φ, ht, h0, hT_cont, heq⟩ := hstep N le_rfl
  rw [hgp_N] at ht hT_cont heq
  exact ⟨Φ, ht, h0, hT_cont, heq⟩

/-! ### 4. Rectifiable Arc-Length Lower Bound via `eVariationOn` -/

private lemma sphereChart1_chord_ge {θ₁ φ₁ θ₂ φ₂ β : ℝ} (hβ : 0 ≤ β)
    (h₁ : β ≤ Real.sin θ₁) (h₂ : β ≤ Real.sin θ₂) :
    2 * β * |Real.sin ((φ₂ - φ₁) / 2)| ≤
      dist (sphereChart1 θ₂ φ₂ : EuclideanSpace ℝ (Fin 3))
        (sphereChart1 θ₁ φ₁ : EuclideanSpace ℝ (Fin 3)) := by
  set r₁ : ℝ := Real.sin θ₁
  set r₂ : ℝ := Real.sin θ₂
  have hnonneg : 0 ≤ 2 * β * |Real.sin ((φ₂ - φ₁) / 2)| := by positivity
  rw [dist_eq_norm]
  rw [← Real.sqrt_sq hnonneg, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_three]
  simp only [PiLp.sub_apply, sphereChart1_coe_zero, sphereChart1_coe_one, sphereChart1_coe_two,
    Real.norm_eq_abs, sq_abs]
  have hcos_sub : Real.cos (φ₂ - φ₁) = Real.cos φ₂ * Real.cos φ₁ + Real.sin φ₂ * Real.sin φ₁ :=
    Real.cos_sub φ₂ φ₁
  have hcos_half : Real.cos (φ₂ - φ₁) = 1 - 2 * Real.sin ((φ₂ - φ₁) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((φ₂ - φ₁) / 2)
    have hsc := Real.sin_sq_add_cos_sq ((φ₂ - φ₁) / 2)
    have h2 : 2 * ((φ₂ - φ₁) / 2) = φ₂ - φ₁ := by ring
    rw [h2] at h
    linarith
  have hsc₁ := Real.sin_sq_add_cos_sq φ₁
  have hsc₂ := Real.sin_sq_add_cos_sq φ₂
  have hhoriz :
      (r₂ * Real.cos φ₂ - r₁ * Real.cos φ₁) ^ 2 + (r₂ * Real.sin φ₂ - r₁ * Real.sin φ₁) ^ 2 =
        (r₂ - r₁) ^ 2 + 4 * (r₁ * r₂) * Real.sin ((φ₂ - φ₁) / 2) ^ 2 := by
    calc
      (r₂ * Real.cos φ₂ - r₁ * Real.cos φ₁) ^ 2 + (r₂ * Real.sin φ₂ - r₁ * Real.sin φ₁) ^ 2
        = r₂ ^ 2 * (Real.sin φ₂ ^ 2 + Real.cos φ₂ ^ 2) +
            r₁ ^ 2 * (Real.sin φ₁ ^ 2 + Real.cos φ₁ ^ 2) -
            2 * r₁ * r₂ * (Real.cos φ₂ * Real.cos φ₁ + Real.sin φ₂ * Real.sin φ₁) := by ring
      _ = r₂ ^ 2 + r₁ ^ 2 - 2 * r₁ * r₂ * Real.cos (φ₂ - φ₁) := by
          rw [hsc₁, hsc₂, ← hcos_sub]; ring
      _ = (r₂ - r₁) ^ 2 + 4 * (r₁ * r₂) * Real.sin ((φ₂ - φ₁) / 2) ^ 2 := by
          rw [hcos_half]; ring
  have hprod : β ^ 2 ≤ r₁ * r₂ := by nlinarith
  have hsq_lhs : (2 * β * |Real.sin ((φ₂ - φ₁) / 2)|) ^ 2 =
      4 * β ^ 2 * Real.sin ((φ₂ - φ₁) / 2) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
    ring
  rw [hsq_lhs, hhoriz]
  nlinarith [sq_nonneg (r₂ - r₁), sq_nonneg (Real.cos θ₂ - Real.cos θ₁),
    sq_nonneg (Real.sin ((φ₂ - φ₁) / 2))]

private lemma exists_small_angle_sin_ge {c : ℝ} (hc1 : c < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| ≤ δ → c * |u| ≤ |Real.sin u| := by
  set δ : ℝ := min 1 (Real.sqrt (1 - c))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (sub_pos.mpr hc1))
  refine ⟨δ, hδ_pos, ?_⟩
  intro u hu
  have hu_le_one : |u| ≤ 1 := le_trans hu (min_le_left _ _)
  have hu_le_sqrt : |u| ≤ Real.sqrt (1 - c) := le_trans hu (min_le_right _ _)
  have hsin_abs : |Real.sin u| = Real.sin |u| := by
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (le_trans (by simpa [abs_of_nonneg h] using hu_le_one) (by linarith [Real.two_le_pi])))]
    · have hpos_neg : 0 ≤ -u := neg_nonneg.mpr h.le
      have hle_pi : -u ≤ Real.pi :=
        le_trans (by simpa [abs_of_neg h] using hu_le_one) (by linarith [Real.two_le_pi])
      have hsin_nonneg : 0 ≤ Real.sin (-u) := Real.sin_nonneg_of_nonneg_of_le_pi hpos_neg hle_pi
      rw [abs_of_neg h]
      calc |Real.sin u| = |-Real.sin (-u)| := by rw [Real.sin_neg, neg_neg]
        _ = |Real.sin (-u)| := abs_neg _
        _ = Real.sin (-u) := abs_of_nonneg hsin_nonneg
  rw [hsin_abs]
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hpos : 0 < |u| := abs_pos.mpr hu0
    have hcube := Real.sin_gt_sub_cube hpos
    have hsq : |u| ^ 2 ≤ 1 - c := by
      have h1 : |u| ^ 2 ≤ Real.sqrt (1 - c) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg u) hu_le_sqrt 2
      rwa [Real.sq_sqrt (sub_nonneg.mpr hc1.le)] at h1
    nlinarith [sq_nonneg |u|]

/-- Rectifiable arc-length lower bound on `UnitSphere2`: if a curve `η` in
`sphereChart1 (Θ s) (Φ s)` has continuous angle `Φ` on `[a, b]` and stays in the latitude band
`sin (Θ s) ≥ β ≥ 0`, then its total variation `eVariationOn` on `[a, b]` is at least
`β * |Φ b - Φ a|`. -/
theorem eVariationOn_sphereChart1_ge {a b : ℝ} (hab : a ≤ b) {η : ℝ → UnitSphere2}
    {Θ Φ : ℝ → ℝ} {β : ℝ} (hβ : 0 ≤ β) (hΦ_cont : ContinuousOn Φ (Set.Icc a b))
    (hlift : ∀ s ∈ Set.Icc a b, η s = sphereChart1 (Θ s) (Φ s))
    (hsin : ∀ s ∈ Set.Icc a b, β ≤ Real.sin (Θ s)) :
    ENNReal.ofReal (β * |Φ b - Φ a|) ≤
      eVariationOn (fun s ↦ (η s : EuclideanSpace ℝ (Fin 3))) (Set.Icc a b) := by
  set f : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (η s : EuclideanSpace ℝ (Fin 3))
  set M : ℝ := β * |Φ b - Φ a|
  have hM_nonneg : 0 ≤ M := by positivity
  by_cases hM0 : M = 0
  · simp [hM0]
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
  have hkey : ∀ c : ℝ, 0 < c → c < 1 → ENNReal.ofReal (c * M) ≤ eVariationOn f (Icc a b) := by
    intro c hc0 hc1
    obtain ⟨δ, hδ_pos, hsin_small⟩ := exists_small_angle_sin_ge hc1
    have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hΦ_cont
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨ε, hε_pos, hε_bound⟩ := hunif (2 * δ) (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_gt ((b - a) / ε)
    set N : ℕ := max 1 K
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 K)
    have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hstep : (b - a) / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hN_posR]
      have hK' : (b - a) / ε < (N : ℝ) := lt_of_lt_of_le hK (Nat.cast_le.mpr (le_max_right 1 K))
      have := (div_lt_iff₀ hε_pos).mp hK'
      linarith
    let u : ℕ → ℝ := fun i ↦ a + (i : ℝ) * (b - a) / (N : ℝ)
    have hu_mono : Monotone u := by
      intro i j hij
      dsimp only [u]
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      have : (i : ℝ) * (b - a) / (N : ℝ) ≤ (j : ℝ) * (b - a) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hij' hba) hN_posR.le
      linarith
    have hu_mem : ∀ i ≤ N, u i ∈ Icc a b := fun i hi ↦ by
      dsimp only [u]
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      constructor
      · have : 0 ≤ (i : ℝ) * (b - a) / (N : ℝ) := by positivity
        linarith
      · have hiN : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
        have : (i : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
          rw [div_le_iff₀ hN_posR]
          nlinarith
        linarith
    have hu_zero : u 0 = a := by simp [u]
    have hu_last : u N = b := by
      simp only [u]
      have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hN_posR
      field_simp [hN0]
      ring
    have htele : Φ b - Φ a = ∑ i ∈ Finset.range N, (Φ (u (i + 1)) - Φ (u i)) := by
      rw [Finset.sum_range_sub (fun i ↦ Φ (u i)) N, hu_last, hu_zero]
    have hreal_le :
        c * M ≤ ∑ i ∈ Finset.range N, dist (f (u (i + 1))) (f (u i)) := by
      calc
        c * M = c * β * |∑ i ∈ Finset.range N, (Φ (u (i + 1)) - Φ (u i))| := by
            dsimp only [M]; rw [htele]; ring
        _ ≤ c * β * ∑ i ∈ Finset.range N, |Φ (u (i + 1)) - Φ (u i)| := by
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ i ∈ Finset.range N, c * β * |Φ (u (i + 1)) - Φ (u i)| := by
            rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ Finset.range N, dist (f (u (i + 1))) (f (u i)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hiN : i < N := Finset.mem_range.mp hi
            have hdist_u : dist (u (i + 1)) (u i) < ε := by
              rw [Real.dist_eq]
              have hdiff : u (i + 1) - u i = (b - a) / (N : ℝ) := by
                dsimp only [u]
                push_cast
                ring
              rw [hdiff, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hN_posR.le)]
              exact hstep
            have hΦ_diff : |Φ (u (i + 1)) - Φ (u i)| < 2 * δ := by
              simpa [Real.dist_eq] using
                hε_bound (u (i + 1)) (hu_mem (i + 1) hiN) (u i) (hu_mem i hiN.le) hdist_u
            have hhalf : |(Φ (u (i + 1)) - Φ (u i)) / 2| ≤ δ := by
              rw [abs_div, abs_two]
              linarith
            have hsin_step := hsin_small _ hhalf
            have hchord :
                2 * β * |Real.sin ((Φ (u (i + 1)) - Φ (u i)) / 2)| ≤
                  dist (f (u (i + 1))) (f (u i)) := by
              dsimp only [f]
              rw [hlift (u (i + 1)) (hu_mem (i + 1) hiN), hlift (u i) (hu_mem i hiN.le)]
              exact sphereChart1_chord_ge hβ (hsin (u i) (hu_mem i hiN.le))
                (hsin (u (i + 1)) (hu_mem (i + 1) hiN))
            have hrewrite :
                c * β * |Φ (u (i + 1)) - Φ (u i)| =
                  2 * β * (c * |(Φ (u (i + 1)) - Φ (u i)) / 2|) := by
              rw [abs_div, abs_two]
              ring
            rw [hrewrite]
            exact le_trans (mul_le_mul_of_nonneg_left hsin_step (by positivity)) hchord
    calc
      ENNReal.ofReal (c * M)
        ≤ ENNReal.ofReal (∑ i ∈ Finset.range N, dist (f (u (i + 1))) (f (u i))) :=
          ENNReal.ofReal_le_ofReal hreal_le
      _ = ∑ i ∈ Finset.range N, edist (f (u (i + 1))) (f (u i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [edist_dist]
      _ ≤ eVariationOn f (Icc a b) :=
          eVariationOn.sum_le_of_monotoneOn_Iic (hu_mono.monotoneOn _) hu_mem
  by_cases htop : eVariationOn f (Icc a b) = ⊤
  · rw [htop]
    exact le_top
  · rw [← ENNReal.ofReal_toReal htop]
    apply ENNReal.ofReal_le_ofReal
    by_contra hlt
    push Not at hlt
    set v : ℝ := (eVariationOn f (Icc a b)).toReal
    have hv_nonneg : 0 ≤ v := ENNReal.toReal_nonneg
    set c : ℝ := (v + M) / (2 * M)
    have hc0 : 0 < c := by positivity
    have hc1 : c < 1 := by
      dsimp only [c]
      rw [div_lt_one (by positivity)]
      linarith
    have hle := hkey c hc0 hc1
    rw [← ENNReal.ofReal_toReal htop] at hle
    have hle' : c * M ≤ v := (ENNReal.ofReal_le_ofReal_iff hv_nonneg).mp hle
    have hcM : c * M = (v + M) / 2 := by
      dsimp only [c]
      field_simp [ne_of_gt hM_pos]
    linarith

/-- For a `C¹` curve `f : ℝ → EuclideanSpace ℝ (Fin 3)` on `[a, b]` with continuous derivative `f'`,
its total variation `eVariationOn` on `[a, b]` is bounded above by the arc-length integral
`∫ s in a..b, ‖f' s‖`. -/
theorem eVariationOn_le_ofReal_integral_norm_deriv {a b : ℝ} (hab : a ≤ b)
    {f f' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s)
    (hf'_cont : ContinuousOn f' (Set.Icc a b)) :
    eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (∫ s in a..b, ‖f' s‖) := by
  have hint_norm : IntervalIntegrable (fun s ↦ ‖f' s‖) MeasureTheory.volume a b :=
    (hf'_cont.norm.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  have hstep : ∀ i ∈ Finset.range n,
      dist (f (u (i + 1))) (f (u i)) ≤ ∫ s in u i..u (i + 1), ‖f' s‖ := by
    intro i _
    have hle : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
    have hsub : Set.uIcc (u i) (u (i + 1)) ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le hle]
      exact Set.Icc_subset_Icc (hu_mem i).1 (hu_mem (i + 1)).2
    have hint_f' : IntervalIntegrable f' MeasureTheory.volume (u i) (u (i + 1)) :=
      (hf'_cont.mono hsub).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hf s (hsub hs)) hint_f'
    rw [dist_eq_norm, ← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hle
  have hsum_int :
      ∑ i ∈ Finset.range n, (∫ s in u i..u (i + 1), ‖f' s‖) = ∫ s in u 0..u n, ‖f' s‖ :=
    intervalIntegral.sum_integral_adjacent_intervals fun i _ ↦
      hint_norm.mono_set (by
        rw [Set.uIcc_of_le (hu_mono (Nat.le_succ i)), Set.uIcc_of_le hab]
        exact Set.Icc_subset_Icc (hu_mem i).1 (hu_mem (i + 1)).2)
  have hle_full : ∫ s in u 0..u n, ‖f' s‖ ≤ ∫ s in a..b, ‖f' s‖ := by
    have h0n : u 0 ≤ u n := hu_mono (Nat.zero_le n)
    have h1 : 0 ≤ ∫ s in a..u 0, ‖f' s‖ :=
      intervalIntegral.integral_nonneg (hu_mem 0).1 fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∫ s in u n..b, ‖f' s‖ :=
      intervalIntegral.integral_nonneg (hu_mem n).2 fun _ _ ↦ norm_nonneg _
    have ha0 : IntervalIntegrable (fun s ↦ ‖f' s‖) MeasureTheory.volume a (u 0) :=
      hint_norm.mono_set (by
        rw [Set.uIcc_of_le (hu_mem 0).1, Set.uIcc_of_le hab]
        exact Set.Icc_subset_Icc_right (hu_mem 0).2)
    have h0n_int : IntervalIntegrable (fun s ↦ ‖f' s‖) MeasureTheory.volume (u 0) (u n) :=
      hint_norm.mono_set (by
        rw [Set.uIcc_of_le h0n, Set.uIcc_of_le hab]
        exact Set.Icc_subset_Icc (hu_mem 0).1 (hu_mem n).2)
    have hnb : IntervalIntegrable (fun s ↦ ‖f' s‖) MeasureTheory.volume (u n) b :=
      hint_norm.mono_set (by
        rw [Set.uIcc_of_le (hu_mem n).2, Set.uIcc_of_le hab]
        exact Set.Icc_subset_Icc_left (hu_mem n).1)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals ha0 h0n_int
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (ha0.trans h0n_int) hnb
    linarith
  calc
    ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      = ENNReal.ofReal (∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
        exact Finset.sum_congr rfl fun _ _ ↦ edist_dist _ _
    _ ≤ ENNReal.ofReal (∑ i ∈ Finset.range n, ∫ s in u i..u (i + 1), ‖f' s‖) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum hstep)
    _ = ENNReal.ofReal (∫ s in u 0..u n, ‖f' s‖) := by rw [hsum_int]
    _ ≤ ENNReal.ofReal (∫ s in a..b, ‖f' s‖) := ENNReal.ofReal_le_ofReal hle_full

/-! ### 5. IVT Sub-Arc Extraction in a Band -/

private lemma exists_subinterval_in_band_pos {g : ℝ → ℝ} {a μ s₀ s₁ : ℝ}
    (hs : s₀ < s₁) (hμ : 0 < μ) (hg : ContinuousOn g (Icc s₀ s₁))
    (hg₀ : g s₀ = a) (hg₁ : g s₁ = a + μ) :
    ∃ u v : ℝ, u ∈ Icc s₀ s₁ ∧ v ∈ Icc s₀ s₁ ∧ u < v ∧
      g u = a ∧ g v = a + μ ∧ ∀ s ∈ Icc u v, a ≤ g s ∧ g s ≤ a + μ := by
  let Sv : Set ℝ := Icc s₀ s₁ ∩ g ⁻¹' {a + μ}
  have hSv_ne : Sv.Nonempty := ⟨s₁, ⟨hs.le, le_rfl⟩, hg₁⟩
  have hSv_closed : IsClosed Sv :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSv_bdd : BddBelow Sv := ⟨s₀, fun _ hx ↦ hx.1.1⟩
  set v : ℝ := sInf Sv
  have hv_mem : v ∈ Sv := hSv_closed.csInf_mem hSv_ne hSv_bdd
  have hv_Icc : v ∈ Icc s₀ s₁ := hv_mem.1
  have hgv : g v = a + μ := hv_mem.2
  have hs₀_lt_v : s₀ < v := by
    refine lt_of_le_of_ne hv_Icc.1 ?_
    intro h0
    have : a = a + μ := hg₀.symm.trans (by rw [h0, hgv])
    linarith
  have hlt_top : ∀ s ∈ Ico s₀ v, g s < a + μ := by
    intro s hs_Ico
    by_contra hge
    push Not at hge
    have hsub : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc_right (le_trans hs_Ico.2.le hv_Icc.2)
    have hmid : a + μ ∈ Icc (g s₀) (g s) := ⟨by rw [hg₀]; linarith, hge⟩
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hs_Ico.1 (hg.mono hsub) hmid
    have hc_Sv : c ∈ Sv := ⟨hsub hc, hgc⟩
    have hv_le_c : v ≤ c := csInf_le hSv_bdd hc_Sv
    linarith [hc.2, hs_Ico.2]
  let Su : Set ℝ := Icc s₀ v ∩ g ⁻¹' {a}
  have hSu_ne : Su.Nonempty := ⟨s₀, ⟨le_rfl, hs₀_lt_v.le⟩, hg₀⟩
  have hsub_v : Icc s₀ v ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hv_Icc.2
  have hSu_closed : IsClosed Su :=
    (hg.mono hsub_v).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSu_bdd : BddAbove Su := ⟨v, fun _ hx ↦ hx.1.2⟩
  set u : ℝ := sSup Su
  have hu_mem : u ∈ Su := hSu_closed.csSup_mem hSu_ne hSu_bdd
  have hu_Icc_v : u ∈ Icc s₀ v := hu_mem.1
  have hgu : g u = a := hu_mem.2
  have hu_lt_v : u < v := by
    refine lt_of_le_of_ne hu_Icc_v.2 ?_
    intro huv
    have : a = a + μ := hgu.symm.trans (by rw [huv, hgv])
    linarith
  have hgt_bot : ∀ s ∈ Ioc u v, a < g s := by
    intro s hs_Ioc
    by_contra hle
    push Not at hle
    have hsub : Icc s v ⊆ Icc s₀ s₁ :=
      Icc_subset_Icc (le_trans hu_Icc_v.1 hs_Ioc.1.le) hv_Icc.2
    have hmid : a ∈ Icc (g s) (g v) := ⟨hle, by rw [hgv]; linarith⟩
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hs_Ioc.2 (hg.mono hsub) hmid
    have hc_Su : c ∈ Su := ⟨⟨le_trans hu_Icc_v.1 (le_trans hs_Ioc.1.le hc.1), hc.2⟩, hgc⟩
    have hc_le_u : c ≤ u := le_csSup hSu_bdd hc_Su
    linarith [hc.1, hs_Ioc.1]
  refine ⟨u, v, hsub_v hu_Icc_v, hv_Icc, hu_lt_v, hgu, hgv, ?_⟩
  intro s hs_uv
  constructor
  · rcases eq_or_lt_of_le hs_uv.1 with rfl | hlt
    · rw [hgu]
    · exact (hgt_bot s ⟨hlt, hs_uv.2⟩).le
  · rcases eq_or_lt_of_le hs_uv.2 with rfl | hlt
    · rw [hgv]
    · exact (hlt_top s ⟨le_trans hu_Icc_v.1 hs_uv.1, hlt⟩).le

/-- IVT sub-arc extraction: if a continuous function `g` on `[0, 1]` achieves `a` at `s₀` and
`a + μ` (`μ ≠ 0`) at `s₁`, then there exists a subinterval `[u, v] ⊆ [0, 1]` with `u < v`
connecting the values `a` and `a + μ` on which `|g s - a| ≤ |μ|`. -/
theorem exists_subinterval_in_band {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    {a μ : ℝ} (hμ : μ ≠ 0) {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) (hg₀ : g s₀ = a) (hg₁ : g s₁ = a + μ) :
    ∃ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) 1 ∧ u < v ∧
      ((g u = a ∧ g v = a + μ) ∨ (g u = a + μ ∧ g v = a)) ∧
      ∀ s ∈ Set.Icc u v, |g s - a| ≤ |μ| := by
  have hne : s₀ ≠ s₁ := by
    intro h
    rw [h] at hg₀
    apply hμ
    linarith
  rcases lt_or_gt_of_ne hne with hs | hs
  · have hsub : Icc s₀ s₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs₀.1 hs₁.2
    rcases lt_or_gt_of_ne hμ with hμ_neg | hμ_pos
    · obtain ⟨u, v, hu, hv, huv, hgu, hgv, hband⟩ :=
        exists_subinterval_in_band_pos (g := fun s ↦ -g s) (a := -a) (μ := -μ)
          hs (neg_pos.mpr hμ_neg) (hg.mono hsub).neg (by simp [hg₀]) (by simp [hg₁]; ring)
      refine ⟨u, v, hsub hu, hsub hv, huv, Or.inl ⟨by linarith, by linarith⟩, ?_⟩
      intro s hs_uv
      have ⟨h1, h2⟩ := hband s hs_uv
      rw [abs_of_neg hμ_neg, abs_le]
      constructor <;> linarith
    · obtain ⟨u, v, hu, hv, huv, hgu, hgv, hband⟩ :=
        exists_subinterval_in_band_pos hs hμ_pos (hg.mono hsub) hg₀ hg₁
      refine ⟨u, v, hsub hu, hsub hv, huv, Or.inl ⟨hgu, hgv⟩, ?_⟩
      intro s hs_uv
      have ⟨h1, h2⟩ := hband s hs_uv
      rw [abs_of_pos hμ_pos, abs_le]
      constructor <;> linarith
  · have hsub : Icc s₁ s₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs₁.1 hs₀.2
    rcases lt_or_gt_of_ne hμ with hμ_neg | hμ_pos
    · obtain ⟨u, v, hu, hv, huv, hgu, hgv, hband⟩ :=
        exists_subinterval_in_band_pos (g := g) (a := a + μ) (μ := -μ)
          hs (neg_pos.mpr hμ_neg) (hg.mono hsub) hg₁ (by linarith)
      refine ⟨u, v, hsub hu, hsub hv, huv, Or.inr ⟨hgu, by linarith⟩, ?_⟩
      intro s hs_uv
      have ⟨h1, h2⟩ := hband s hs_uv
      rw [abs_of_neg hμ_neg, abs_le]
      constructor <;> linarith
    · obtain ⟨u, v, hu, hv, huv, hgu, hgv, hband⟩ :=
        exists_subinterval_in_band_pos (g := fun s ↦ -g s) (a := -(a + μ)) (μ := μ)
          hs hμ_pos (hg.mono hsub).neg (by simp [hg₁]) (by simp [hg₀])
      refine ⟨u, v, hsub hu, hsub hv, huv, Or.inr ⟨by linarith, by linarith⟩, ?_⟩
      intro s hs_uv
      have ⟨h1, h2⟩ := hband s hs_uv
      rw [abs_of_pos hμ_pos, abs_le]
      constructor <;> linarith

end Papers.arxiv_2505_12197

end

end
