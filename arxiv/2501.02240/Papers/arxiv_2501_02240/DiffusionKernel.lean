module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhe Xue, Weiran Sun, Zhennan Zhou, Min
   Tang, "Crossover from ballistic transport to normal diffusion: a kinetic view",
   arXiv:2501.02240 (v1), https://arxiv.org/abs/2501.02240. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02240.LaplaceFourierODE
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Normal Diffusion Coefficient, Macroscopic Profile, and Root Expansions (`\gamma \le 0`, `\mu = 1`)

Defines the dimension-dependent diffusion constant `diffusionCoeff` and the macroscopic diffusion
solution `rhoDiffusion` via `TauCeti.heatCauchyPotential`, and proves the complex square-root
expansions, scaled characteristic root identities, spherical quadratic moment identities, and the
renewal numerator convergence for `\gamma \le 0`, `\mu = 1`.

## Main declarations

- `Papers.«arxiv-2501.02240».diffusionCoeff`: dimension-dependent diffusion coefficient
  `C(\gamma, d)`.
- `Papers.«arxiv-2501.02240».rhoDiffusion`, `Papers.«arxiv-2501.02240».rhoDiffusion_zero`:
  limiting diffusion profile `\rho(t, x)` solving `\partial_t \rho = C \Delta_x \rho`.
- `Papers.«arxiv-2501.02240».scaledRoots`,
  `Papers.«arxiv-2501.02240».integral_quadratic_freqParam`,
  `Papers.«arxiv-2501.02240».tendsto_numerator_of_le_zero`: scaled root identities and numerator
  limit as `\epsilon \to 0^+`.

## Source correspondence

In `main.tex`:
- `\eqref{thmdiffusion}`, `\S4.3.1`, `\S4.3.2`: `diffusionCoeff`, `rhoDiffusion`
- `\S4.3.1`, `\S4.3.2`: `scaledRoots`, `tendsto_numerator_of_le_zero`
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory Complex Real Filter Topology
open scoped RealInnerProductSpace InnerProductSpace

noncomputable section

/-! ### Section 1: Macroscopic diffusion constant and Cauchy heat potential solution -/

/-- Dimension-dependent macroscopic diffusion constant `C(\gamma, d)`:
`(15 + 7\sqrt{5}) / (10 d)` when `\gamma = 0` and `2 / d` when `\gamma \ne 0`. -/
def diffusionCoeff (gamma : ℝ) (d : ℕ) : ℝ :=
  if gamma = 0 then (15 + 7 * Real.sqrt 5) / (10 * d) else 2 / d

/-- Unfolding lemma for `diffusionCoeff`. -/
lemma diffusionCoeff_def (gamma : ℝ) (d : ℕ) :
    diffusionCoeff gamma d =
      if gamma = 0 then (15 + 7 * Real.sqrt 5) / (10 * d) else 2 / d := by
  rfl

@[simp, grind =] lemma diffusionCoeff_zero (d : ℕ) :
    diffusionCoeff 0 d = (15 + 7 * Real.sqrt 5) / (10 * d) := by simp [diffusionCoeff_def]

lemma diffusionCoeff_of_ne_zero {gamma : ℝ} (hgamma : gamma ≠ 0) (d : ℕ) :
    diffusionCoeff gamma d = 2 / d := by simp [diffusionCoeff_def, hgamma]

@[simp, grind =] lemma diffusionCoeff_neg {gamma : ℝ} (hgamma : gamma < 0) (d : ℕ) :
    diffusionCoeff gamma d = 2 / d := diffusionCoeff_of_ne_zero hgamma.ne d

lemma diffusionCoeff_pos (gamma : ℝ) (d : ℕ) [NeZero d] : 0 < diffusionCoeff gamma d := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [diffusionCoeff_def]; split_ifs <;> positivity

/-- Limiting macroscopic diffusion density `\rho(t, x)` solving `\partial_t \rho = C \Delta_x \rho`
with initial datum `\rho_{\mathrm{in}}` via `TauCeti.heatCauchyPotential`. -/
def rhoDiffusion {d : ℕ} (gamma : ℝ) (rhoIn : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.heatCauchyPotential rhoIn (diffusionCoeff gamma d * t) x

/-- Unfolding lemma for `rhoDiffusion`. -/
lemma rhoDiffusion_def {d : ℕ} (gamma : ℝ) (rhoIn : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rhoDiffusion gamma rhoIn t x =
      TauCeti.heatCauchyPotential rhoIn (diffusionCoeff gamma d * t) x := by rfl

/-- Initial condition `\rho(0, x) = \rho_{\mathrm{in}}(x)` for `rhoDiffusion`. -/
@[simp, grind =] lemma rhoDiffusion_zero {d : ℕ} (gamma : ℝ) (rhoIn : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : rhoDiffusion gamma rhoIn 0 x = rhoIn x := by
  simp [rhoDiffusion_def]

/-! ### Section 2: Complex square-root, scaling, and spherical-moment helpers -/

lemma norm_sqrt_sub_le {a : ℝ} (ha : 0 < a) (z : ℂ) :
    Complex.sqrt ((a : ℂ) + 4 * z) - (Real.sqrt a : ℂ) =
      4 * z / (Complex.sqrt ((a : ℂ) + 4 * z) + (Real.sqrt a : ℂ)) ∧
    ‖Complex.sqrt ((a : ℂ) + 4 * z) - (Real.sqrt a : ℂ)‖ ≤ 4 * ‖z‖ / Real.sqrt a ∧
    ‖Complex.sqrt ((a : ℂ) + 4 * z) - (Real.sqrt a : ℂ) - 2 * z / (Real.sqrt a : ℂ)‖ ≤
      8 * ‖z‖ ^ 2 / (Real.sqrt a) ^ 3 := by
  set r : ℝ := Real.sqrt a; have hr : 0 < r := Real.sqrt_pos.mpr ha
  set rc : ℂ := (r : ℂ); have hrc_ne : rc ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  set w : ℂ := Complex.sqrt ((a : ℂ) + 4 * z)
  have hsum_norm : r ≤ ‖w + rc‖ :=
    (by simp only [Complex.add_re, Complex.ofReal_re, rc]
        linarith [Complex.sqrt_re_nonneg ((a : ℂ) + 4 * z)] : r ≤ (w + rc).re).trans
      (Complex.re_le_norm _)
  have hsum_ne : w + rc ≠ 0 := by intro h0; rw [h0, norm_zero] at hsum_norm; linarith
  have hr_sq : rc ^ 2 = (a : ℂ) := by dsimp [rc, r]; rw [← Complex.ofReal_pow, Real.sq_sqrt ha.le]
  have h1 : w - rc = 4 * z / (w + rc) := by
    apply mul_right_cancel₀ hsum_ne; rw [div_mul_cancel₀ _ hsum_ne]
    linear_combination Complex.sq_sqrt ((a : ℂ) + 4 * z) - hr_sq
  have hlin : ‖w - rc‖ ≤ 4 * ‖z‖ / r := by
    rw [h1, norm_div, norm_mul, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left (by positivity) hr hsum_norm
  have hquad : ‖w - rc - 2 * z / rc‖ ≤ 8 * ‖z‖ ^ 2 / r ^ 3 := by
    have hid : w - rc - 2 * z / rc = -8 * z ^ 2 / (rc * (w + rc) ^ 2) := by
      have h2 : w - rc - 2 * z / rc = -2 * z * (w - rc) / (rc * (w + rc)) := by
        rw [show w - rc - 2 * z / rc = 4 * z / (w + rc) - 2 * z / rc by rw [h1]]
        field_simp [hrc_ne, hsum_ne]; ring
      rw [h2, h1]; field_simp [hrc_ne, hsum_ne]; ring
    have hden : r ^ 3 ≤ ‖rc * (w + rc) ^ 2‖ := by
      rw [norm_mul, norm_pow, show ‖rc‖ = r by simp [rc, Real.norm_eq_abs, abs_of_pos hr]]
      nlinarith [pow_le_pow_left₀ hr.le hsum_norm 2]
    rw [hid, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  exact ⟨h1, hlin, hquad⟩

private lemma tendsto_csqrt_add_four_mul {L : Filter ℝ} {f : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hf : Tendsto f L (𝓝 0)) :
    Tendsto (fun x ↦ Complex.sqrt ((a : ℂ) + 4 * f x)) L (𝓝 (Real.sqrt a : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ (norm_sqrt_sub_le ha (f x)).2.1) ?_
  simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp hf).const_mul 4).div_const (Real.sqrt a)

private lemma csqrt_ofReal_sq_mul {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : 0 < w.re) :
    Complex.sqrt (((r ^ 2 : ℝ) : ℂ) * w) = (r : ℂ) * Complex.sqrt w := by
  set a := Complex.sqrt (((r ^ 2 : ℝ) : ℂ) * w); set b := (r : ℂ) * Complex.sqrt w
  have hb_re : 0 < b.re := by
    simp only [b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hr ((Complex.sqrt_re_pos_iff w).mpr (Complex.mem_slitPlane_iff.mpr (Or.inl hw)))
  have hab_ne : a + b ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp only [Complex.add_re, Complex.zero_re] at hre
    linarith [Complex.sqrt_re_nonneg (((r ^ 2 : ℝ) : ℂ) * w)]
  have hsq : a ^ 2 = b ^ 2 := by
    dsimp [a, b]; rw [Complex.sq_sqrt, mul_pow, Complex.sq_sqrt]; push_cast; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hsq)).resolve_right hab_ne)

lemma scaledRoots {eps gamma : ℝ} (heps : 0 < eps) {z : ℂ} (hz : 0 < z.re) :
    let u : ℝ := eps ^ (-gamma)
    let s1 : ℂ := Complex.sqrt (1 + 4 * (((u ^ 2 : ℝ) : ℂ) * (1 + z)))
    let s2 : ℂ := Complex.sqrt (1 + 4 * (((u ^ 2 : ℝ) : ℂ) * z))
    let D : ℂ := 2 * ((1 + z) / (s1 + 1) + z / (s2 + 1))
    (-lambdaRoot eps gamma z *
        (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ =
      (((1 + s1) / 2) * D)⁻¹ ∧
    (nuRoot eps gamma z *
        (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ =
      (((1 + s2) / 2) * D)⁻¹ ∧
    (nuRoot eps gamma z - lambdaRoot eps gamma z) / nuRoot eps gamma z =
      (2 + s1 + s2) / (1 + s2) := by
  intro u s1 s2 D
  set p : ℝ := eps ^ gamma; have hp : 0 < p := rpow_pos_of_pos heps gamma
  have hpu_c : (p : ℂ) * (u : ℂ) = 1 := by
    exact_mod_cast (by dsimp [p, u]; rw [← Real.rpow_add heps, add_neg_cancel, Real.rpow_zero] :
      p * u = 1)
  have hpu2_c : (p : ℂ) ^ 2 * (u : ℂ) ^ 2 = 1 := by rw [← mul_pow, hpu_c, one_pow]
  have hre : ∀ w : ℂ, 0 < w.re → 0 < (1 + 4 * (((u ^ 2 : ℝ) : ℂ) * w)).re := fun w hw ↦ by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]; nlinarith [sq_nonneg u]
  have hrt : ∀ w : ℂ, 0 < w.re → Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * w) =
      (p : ℂ) * Complex.sqrt (1 + 4 * (((u ^ 2 : ℝ) : ℂ) * w)) := fun w hw ↦ by
    rw [show (((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * w =
        (((p ^ 2 : ℝ) : ℂ)) * (1 + 4 * (((u ^ 2 : ℝ) : ℂ) * w)) by
      change ((p ^ 2 : ℝ) : ℂ) + 4 * w = _; push_cast; linear_combination (-4 * w) * hpu2_c,
      csqrt_ofReal_sq_mul hp (hre w hw)]
  have hl_eq : -lambdaRoot eps gamma z = (p : ℂ) * ((1 + s1) / 2) := by
    rw [lambdaRoot_def, hrt (1 + z) (by simp; linarith)]
    change -(-((p : ℂ) + (p : ℂ) * s1) / 2) = _; ring
  have hn_eq : nuRoot eps gamma z = (p : ℂ) * ((1 + s2) / 2) := by
    rw [nuRoot_def, hrt z hz]; change ((p : ℂ) + (p : ℂ) * s2) / 2 = _; ring
  have hs1_sub : s1 - 1 = 4 * (((u ^ 2 : ℝ) : ℂ) * (1 + z)) / (s1 + 1) := by
    have h := (norm_sqrt_sub_le zero_lt_one (((u ^ 2 : ℝ) : ℂ) * (1 + z))).1
    rw [Real.sqrt_one, Complex.ofReal_one] at h
    exact h
  have hs2_sub : s2 - 1 = 4 * (((u ^ 2 : ℝ) : ℂ) * z) / (s2 + 1) := by
    have h := (norm_sqrt_sub_le zero_lt_one (((u ^ 2 : ℝ) : ℂ) * z)).1
    rw [Real.sqrt_one, Complex.ofReal_one] at h
    exact h
  have hdiff_eq : nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ) =
      (u : ℂ) * D := by
    have h1 : nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ) =
        (p : ℂ) * ((s1 - 1) + (s2 - 1)) / 2 := by
      rw [sub_eq_add_neg _ (lambdaRoot _ _ _), hl_eq, hn_eq]
      change (p : ℂ) * ((1 + s2) / 2) + (p : ℂ) * ((1 + s1) / 2) - 2 * (p : ℂ) = _; ring
    rw [h1, hs1_sub, hs2_sub]; dsimp [D]; push_cast
    linear_combination (2 * (u : ℂ) * ((1 + z) / (s1 + 1) + z / (s2 + 1))) * hpu_c
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hs2_ne : 1 + s2 ≠ 0 := by
    intro h0; have hre0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
    linarith [Complex.sqrt_re_nonneg (1 + 4 * (((u ^ 2 : ℝ) : ℂ) * z))]
  refine ⟨?_, ?_, ?_⟩
  · rw [hl_eq, hdiff_eq]; congr 1; linear_combination (((1 + s1) / 2) * D) * hpu_c
  · rw [hdiff_eq, hn_eq]; congr 1; linear_combination (((1 + s2) / 2) * D) * hpu_c
  · rw [sub_eq_add_neg, hl_eq, hn_eq]; field_simp [hp_ne, hs2_ne]; ring

lemma integral_quadratic_freqParam {d : ℕ} [NeZero d] (eps s : ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) (q₀ q₁ : ℂ) :
    ∫ v : VelocitySpace d,
      (q₀ * freqParam eps 1 s xi v - q₁ * (freqParam eps 1 s xi v) ^ 2) ∂velocityMeasure d =
      ((eps ^ (2 : ℕ) : ℝ) : ℂ) * (q₀ * (s : ℂ) + q₁ * (((‖xi‖ ^ 2 / (d : ℝ) : ℝ) : ℂ))) -
        q₁ * (((eps ^ 4 * s ^ 2 : ℝ) : ℂ)) := by
  set K₀ : ℂ := ((eps ^ (2 : ℕ) : ℝ) : ℂ) * q₀ * (s : ℂ) - q₁ * (((eps ^ 4 * s ^ 2 : ℝ) : ℂ))
  set K₂ : ℂ := ((eps ^ (2 : ℕ) : ℝ) : ℂ) * q₁
  set K₁ : ℂ := q₀ * Complex.I * (eps : ℂ) - 2 * q₁ * Complex.I * (((eps ^ 3 * s : ℝ) : ℂ))
  have hexp : ∀ v : VelocitySpace d,
      q₀ * freqParam eps 1 s xi v - q₁ * (freqParam eps 1 s xi v) ^ 2 =
        (K₀ + K₂ * (((⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 : ℝ) : ℂ))) +
          K₁ * ((⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℝ) : ℂ) := fun v ↦ by
    dsimp [K₀, K₂, K₁]
    rw [freqParam_def, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]; push_cast
    linear_combination (-q₁ * (eps : ℂ) ^ 2 *
      ((⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℝ) : ℂ) ^ 2) * Complex.I_sq
  have hlin : Integrable (fun v : VelocitySpace d ↦
      ((⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℝ) : ℂ)) (velocityMeasure d) :=
    (by fun_prop : Continuous fun v : VelocitySpace d ↦
      ((⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℝ) : ℂ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsq : Integrable (fun v : VelocitySpace d ↦
      (((⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 : ℝ) : ℂ))) (velocityMeasure d) :=
    (by fun_prop : Continuous fun v : VelocitySpace d ↦
      (((⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 : ℝ) : ℂ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hexp]
  rw [integral_add (f := fun v : VelocitySpace d ↦
        K₀ + K₂ * (((⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 : ℝ) : ℂ)))
      (g := fun v : VelocitySpace d ↦ K₁ * ((⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℝ) : ℂ))
      ((integrable_const K₀).add (hsq.const_mul K₂)) (hlin.const_mul K₁),
    integral_add (f := fun _ : VelocitySpace d ↦ K₀)
      (g := fun v : VelocitySpace d ↦ K₂ * (((⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 : ℝ) : ℂ)))
      (integrable_const K₀) (hsq.const_mul K₂),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_complex_ofReal,
    integral_inner_sq_velocityMeasure, integral_const_mul, integral_complex_ofReal,
    integral_inner_velocityMeasure, Complex.ofReal_zero, mul_zero, add_zero]
  dsimp [K₀, K₂]; ring

lemma tendsto_rpow_neg_of_le_zero {gamma : ℝ} (hgamma : gamma ≤ 0) :
    Tendsto (fun eps : ℝ ↦ eps ^ (-gamma)) (𝓝[>] 0) (𝓝 (if gamma = 0 then (1 : ℝ) else 0)) := by
  rcases eq_or_lt_of_le hgamma with rfl | hlt
  · simp
  · simp only [hlt.ne, ↓reduceIte]
    have hp : 0 < -gamma := neg_pos.mpr hlt
    simpa [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const 0 (-gamma) (Or.inr hp.le)).tendsto.mono_left nhdsWithin_le_nhds

lemma freqParam_bounds_of_lt {d : ℕ} (xi : EuclideanSpace ℝ (Fin d))
    {eps s : ℝ} (heps : 0 < eps) (heps_lt : eps < (1 + s + ‖xi‖)⁻¹) (hs : 0 < s)
    (v : VelocitySpace d) :
    ‖freqParam eps 1 s xi v‖ ≤ eps * (s + ‖xi‖) ∧ ‖freqParam eps 1 s xi v‖ ≤ 1 := by
  have heps_le : eps ≤ 1 := heps_lt.le.trans (inv_le_one_of_one_le₀ (by linarith [norm_nonneg xi]))
  have hfp := norm_freqParam_le heps.le 1 hs.le xi v
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast] at hfp
  have hzn : ‖freqParam eps 1 s xi v‖ ≤ eps * (s + ‖xi‖) := by
    nlinarith [show eps ^ 2 ≤ eps by nlinarith]
  have hpos : 0 < 1 + s + ‖xi‖ := by positivity
  have hmul : eps * (1 + s + ‖xi‖) < 1 := by
    have hlt : eps < (1 + s + ‖xi‖)⁻¹ := heps_lt; nlinarith [mul_inv_cancel₀ hpos.ne']
  exact ⟨hzn, by nlinarith [norm_nonneg xi]⟩

/-! ### Section 3: Renewal numerator limit for `\gamma \le 0`, `\mu = 1` -/

lemma tendsto_numerator_of_le_zero {d : ℕ} [NeZero d] {gamma s : ℝ} (hgamma : gamma ≤ 0)
    (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    let u₀ : ℝ := if gamma = 0 then 1 else 0
    Tendsto (fun eps : ℝ ↦ ∫ v : VelocitySpace d,
      ((-lambdaRoot eps gamma (freqParam eps 1 s xi v) *
          (nuRoot eps gamma (freqParam eps 1 s xi v) -
            lambdaRoot eps gamma (freqParam eps 1 s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ +
        (nuRoot eps gamma (freqParam eps 1 s xi v) *
          (nuRoot eps gamma (freqParam eps 1 s xi v) -
            lambdaRoot eps gamma (freqParam eps 1 s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹) ∂velocityMeasure d)
      (𝓝[>] 0) (𝓝 (((3 + Real.sqrt (1 + 4 * u₀ ^ 2) : ℝ) : ℂ) / 2)) := by
  intro u₀
  set u : ℝ → ℝ := fun eps ↦ eps ^ (-gamma)
  have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 u₀) := tendsto_rpow_neg_of_le_zero hgamma
  set r_lim : ℝ := Real.sqrt (1 + 4 * u₀ ^ 2); set L : ℂ := ((3 + r_lim : ℝ) : ℂ) / 2
  have hmeas : ∀ᶠ eps in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun v : VelocitySpace d ↦
      (-lambdaRoot eps gamma (freqParam eps 1 s xi v) *
          (nuRoot eps gamma (freqParam eps 1 s xi v) -
            lambdaRoot eps gamma (freqParam eps 1 s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ +
        (nuRoot eps gamma (freqParam eps 1 s xi v) *
          (nuRoot eps gamma (freqParam eps 1 s xi v) -
            lambdaRoot eps gamma (freqParam eps 1 s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹) (velocityMeasure d) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    exact ((continuous_inv_neg_lambdaRoot_mul_diff heps hs xi).add
      (continuous_inv_nuRoot_mul_diff heps hs xi)).aestronglyMeasurable
  have hbound : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ᵐ v ∂velocityMeasure d,
      ‖(-lambdaRoot eps gamma (freqParam eps 1 s xi v) *
          (nuRoot eps gamma (freqParam eps 1 s xi v) -
            lambdaRoot eps gamma (freqParam eps 1 s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ +
        (nuRoot eps gamma (freqParam eps 1 s xi v) *
          (nuRoot eps gamma (freqParam eps 1 s xi v) -
            lambdaRoot eps gamma (freqParam eps 1 s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹‖ ≤ (17 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < (32 * (1 + s + ‖xi‖))⁻¹)]
      with eps ⟨heps, heps_lt⟩
    refine Filter.Eventually.of_forall fun v ↦ ?_
    set z := freqParam eps 1 s xi v; have hz : 0 < z.re := freqParam_re_pos heps hs xi v
    have heps_lt1 : eps < (1 + s + ‖xi‖)⁻¹ :=
      heps_lt.trans (inv_strictAnti₀ (by positivity) (by linarith [norm_nonneg xi]))
    have heps_le1 : eps ≤ 1 :=
      heps_lt1.le.trans (inv_le_one_of_one_le₀ (by linarith [norm_nonneg xi]))
    have hu_nn : 0 ≤ u eps := rpow_nonneg heps.le _
    have hu_le : u eps ≤ 1 := Real.rpow_le_one heps.le heps_le1 (neg_nonneg.mpr hgamma)
    have hz_le : ‖z‖ ≤ 1 / 32 := by
      have hpos : 0 < 32 * (1 + s + ‖xi‖) := by positivity
      have hmul : eps * (32 * (1 + s + ‖xi‖)) < 1 := by
        have hlt : eps < (32 * (1 + s + ‖xi‖))⁻¹ := heps_lt; nlinarith [mul_inv_cancel₀ hpos.ne']
      have hzn := (freqParam_bounds_of_lt xi heps heps_lt1 hs v).1; nlinarith [norm_nonneg xi]
    obtain ⟨_, hid2, _⟩ := scaledRoots (gamma := gamma) heps hz
    set a₀ : ℝ := 1 + 4 * (u eps) ^ 2; set r₀ : ℝ := Real.sqrt a₀
    have hr₀_ge : 1 ≤ r₀ := Real.one_le_sqrt.mpr (by dsimp [a₀]; nlinarith)
    have hr₀_le : r₀ ≤ 3 := (Real.sqrt_lt' (by norm_num)).mpr (by dsimp [a₀]; nlinarith) |>.le
    set s1 := Complex.sqrt (1 + 4 * ((((u eps) ^ 2 : ℝ) : ℂ) * (1 + z)))
    set s2 := Complex.sqrt (1 + 4 * ((((u eps) ^ 2 : ℝ) : ℂ) * z))
    set D : ℂ := 2 * ((1 + z) / (s1 + 1) + z / (s2 + 1))
    have hnorm1 : ∀ w : ℂ, 1 ≤ ‖Complex.sqrt w + 1‖ := fun w ↦
      (by simp only [Complex.add_re, Complex.one_re]
          linarith [Complex.sqrt_re_nonneg w] : 1 ≤ (Complex.sqrt w + 1).re).trans
        (Complex.re_le_norm _)
    have hs1_norm : 1 ≤ ‖s1 + 1‖ := hnorm1 _
    have hs2_norm : 1 ≤ ‖s2 + 1‖ := hnorm1 _
    have hs1_ne : s1 + 1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hs1_norm; linarith
    have hr01_ne : (r₀ : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < r₀ + 1 := by linarith
      exact_mod_cast this.ne'
    have hs1_sub : ‖s1 - (r₀ : ℂ)‖ ≤ 1 / 8 := by
      have harg : (1 : ℂ) + 4 * ((((u eps) ^ 2 : ℝ) : ℂ) * (1 + z)) =
          (a₀ : ℂ) + 4 * ((((u eps) ^ 2 : ℝ) : ℂ) * z) := by dsimp [a₀]; push_cast; ring
      have h1 := (norm_sqrt_sub_le (a := a₀) (by dsimp [a₀]; positivity)
        ((((u eps) ^ 2 : ℝ) : ℂ) * z)).2.1
      rw [← harg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)] at h1
      have h1' := h1.trans (div_le_self (by positivity) hr₀_ge)
      nlinarith [sq_nonneg (u eps)]
    have hD_sub : ‖D - 2 / ((r₀ : ℂ) + 1)‖ ≤ 5 / 16 := by
      rw [show D - 2 / ((r₀ : ℂ) + 1) =
        (2 * ((r₀ : ℂ) + 1) * z - 2 * (s1 - (r₀ : ℂ))) / (((r₀ : ℂ) + 1) * (s1 + 1)) +
          2 * z / (s2 + 1) by dsimp [D]; field_simp [hs1_ne, hr01_ne]; ring]
      have hr01_norm : ‖(r₀ : ℂ) + 1‖ = r₀ + 1 := by
        rw [show (r₀ : ℂ) + 1 = ((r₀ + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hnum1 : ‖2 * ((r₀ : ℂ) + 1) * z - 2 * (s1 - (r₀ : ℂ))‖ ≤ 1 / 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hr01_norm]; nlinarith [norm_nonneg z]
      have hterm1 : ‖(2 * ((r₀ : ℂ) + 1) * z - 2 * (s1 - (r₀ : ℂ))) /
          (((r₀ : ℂ) + 1) * (s1 + 1))‖ ≤ 1 / 4 := by
        rw [norm_div, norm_mul, hr01_norm]
        exact (div_le_div₀ (by positivity) hnum1 (by norm_num)
          (by nlinarith : (2 : ℝ) ≤ (r₀ + 1) * ‖s1 + 1‖)).trans_eq (by norm_num)
      have hterm2 : ‖2 * z / (s2 + 1)‖ ≤ 1 / 16 := by
        rw [norm_div, norm_mul, Complex.norm_ofNat]
        exact (div_le_div₀ (by positivity) (by linarith : 2 * ‖z‖ ≤ 1 / 16) zero_lt_one
          hs2_norm).trans_eq (div_one _)
      exact (norm_add_le _ _).trans (by linarith)
    have hD_norm : (1 / 8 : ℝ) ≤ ‖D‖ := by
      have htri := norm_sub_norm_le (2 / ((r₀ : ℂ) + 1)) D; rw [norm_sub_rev] at htri
      have h2r : (1 / 2 : ℝ) ≤ ‖2 / ((r₀ : ℂ) + 1)‖ := by
        rw [show 2 / ((r₀ : ℂ) + 1) = ((2 / (r₀ + 1) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith : r₀ + 1 ≤ 4)
          ).trans' (by norm_num)
      linarith
    have ht1 : ‖(-lambdaRoot eps gamma z *
        (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹‖ ≤ 1 :=
      (norm_inv_neg_lambdaRoot_mul_diff_lt_one heps hz).le
    have ht2 : ‖(nuRoot eps gamma z *
        (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹‖ ≤ 16 := by
      rw [hid2, norm_inv, norm_mul]
      have hs2_half : (1 / 2 : ℝ) ≤ ‖(1 + s2) / 2‖ := by
        rw [norm_div, Complex.norm_ofNat, add_comm]; linarith
      exact (inv_anti₀ (by norm_num)
        (by nlinarith : (1 / 16 : ℝ) ≤ ‖(1 + s2) / 2‖ * ‖D‖)).trans_eq (by norm_num)
    exact (norm_add_le _ _).trans (by linarith)
  have hpt : ∀ v : VelocitySpace d, Tendsto (fun eps : ℝ ↦
      (-lambdaRoot eps gamma (freqParam eps 1 s xi v) *
          (nuRoot eps gamma (freqParam eps 1 s xi v) -
            lambdaRoot eps gamma (freqParam eps 1 s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ +
        (nuRoot eps gamma (freqParam eps 1 s xi v) *
          (nuRoot eps gamma (freqParam eps 1 s xi v) -
            lambdaRoot eps gamma (freqParam eps 1 s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹) (𝓝[>] 0) (𝓝 L) := by
    intro v
    have hfp : Tendsto (fun eps : ℝ ↦ freqParam eps 1 s xi v) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun eps : ℝ ↦ ((eps ^ (2 : ℕ) * s : ℝ) : ℂ) +
          Complex.I * ((eps * ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℝ) : ℂ)) := by fun_prop
      have ht : Tendsto (fun eps : ℝ ↦ ((eps ^ (2 : ℕ) * s : ℝ) : ℂ) +
          Complex.I * ((eps * ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      refine ht.congr' (Filter.Eventually.of_forall fun eps ↦ ?_)
      dsimp only; rw [freqParam_def, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hu2 : Tendsto (fun eps : ℝ ↦ (u eps : ℂ) ^ 2) (𝓝[>] 0) (𝓝 ((u₀ : ℂ) ^ 2)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hu_lim).pow 2
    have hs1_lim : Tendsto (fun eps : ℝ ↦
        Complex.sqrt (1 + 4 * ((u eps : ℂ) ^ 2 * (1 + freqParam eps 1 s xi v))))
        (𝓝[>] 0) (𝓝 (r_lim : ℂ)) := by
      have hf : Tendsto (fun eps : ℝ ↦
          ((u eps : ℂ) ^ 2 - (u₀ : ℂ) ^ 2) + (u eps : ℂ) ^ 2 * freqParam eps 1 s xi v)
          (𝓝[>] 0) (𝓝 0) := by
        have h := (hu2.sub (tendsto_const_nhds (x := (u₀ : ℂ) ^ 2))).add (hu2.mul hfp)
        rwa [sub_self, mul_zero, add_zero] at h
      refine (tendsto_csqrt_add_four_mul (a := 1 + 4 * u₀ ^ 2) (by positivity) hf).congr
        fun eps ↦ ?_; congr 1; push_cast; ring
    have hs2_lim : Tendsto (fun eps : ℝ ↦
        Complex.sqrt (1 + 4 * ((u eps : ℂ) ^ 2 * freqParam eps 1 s xi v)))
        (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
      simpa [Real.sqrt_one] using tendsto_csqrt_add_four_mul (a := 1) zero_lt_one
        (by simpa using hu2.mul hfp)
    have hr1_ne : (r_lim : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < r_lim + 1 := by positivity
      exact_mod_cast this.ne'
    have hD_lim : Tendsto (fun eps : ℝ ↦
        2 * ((1 + freqParam eps 1 s xi v) /
          (Complex.sqrt (1 + 4 * ((u eps : ℂ) ^ 2 * (1 + freqParam eps 1 s xi v))) + 1) +
          freqParam eps 1 s xi v /
          (Complex.sqrt (1 + 4 * ((u eps : ℂ) ^ 2 * freqParam eps 1 s xi v)) + 1)))
        (𝓝[>] 0) (𝓝 (2 / ((r_lim : ℂ) + 1))) := by
      have hd1 := (tendsto_const_nhds (x := (1 : ℂ)).add hfp).div
        (hs1_lim.add tendsto_const_nhds) hr1_ne
      have hd2 := hfp.div (hs2_lim.add tendsto_const_nhds) (by norm_num : (1 : ℂ) + 1 ≠ 0)
      have hmul := (tendsto_const_nhds (x := (2 : ℂ))).mul (hd1.add hd2)
      rw [show (2 : ℂ) / ((r_lim : ℂ) + 1) =
        2 * ((1 + 0) / ((r_lim : ℂ) + 1) + 0 / (1 + 1)) by ring]
      exact hmul
    have h1r_ne : (1 : ℂ) + (r_lim : ℂ) ≠ 0 := by rwa [add_comm]
    have hlim1 := (((tendsto_const_nhds (x := (1 : ℂ)).add hs1_lim).div_const (2 : ℂ)).mul
      hD_lim).inv₀ (mul_ne_zero (div_ne_zero h1r_ne two_ne_zero) (div_ne_zero two_ne_zero hr1_ne))
    have hlim2 := (((tendsto_const_nhds (x := (1 : ℂ)).add hs2_lim).div_const (2 : ℂ)).mul
      hD_lim).inv₀ (mul_ne_zero (by norm_num) (div_ne_zero two_ne_zero hr1_ne))
    have hsum := hlim1.add hlim2
    have hval : ((1 + (r_lim : ℂ)) / 2 * (2 / ((r_lim : ℂ) + 1)))⁻¹ +
        ((1 + (1 : ℂ)) / 2 * (2 / ((r_lim : ℂ) + 1)))⁻¹ = L := by
      dsimp [L]; push_cast; field_simp [h1r_ne, hr1_ne]; ring
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    obtain ⟨hid1, hid2, _⟩ := scaledRoots (gamma := gamma) heps (freqParam_re_pos heps hs xi v)
    rw [hid1, hid2]; push_cast; rfl
  have hint := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (17 : ℝ))
    hmeas hbound (integrable_const (17 : ℝ)) (Filter.Eventually.of_forall hpt)
  rwa [show ∫ _v : VelocitySpace d, L ∂velocityMeasure d = L by
    rw [integral_const, probReal_univ, one_smul]] at hint

end

end Papers.arxiv_2501_02240
