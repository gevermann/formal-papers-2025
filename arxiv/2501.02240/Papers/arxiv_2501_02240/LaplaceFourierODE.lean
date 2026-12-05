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

public import Papers.arxiv_2501_02240.SpectralRoots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Explicit Laplace–Fourier ODE Solution, Reality, and Uniqueness

Defines the renewal denominator `renewalDenom`, establishes its nonvanishing and reality for real
`s > 0`, defines the explicit Laplace–Fourier kernel `tildeHatKernel`, profiles `tildeHatFPlus`
and `tildeHatFMinus`, and macroscopic transform `tildeHatRhoEps`, verifies the split ODEs,
interface continuity and flux jump at `m = 0`, decay as `|m| → ∞`, and `m`-integrals, and proves
uniqueness `split_ode_solution_unique` for decaying solutions of the split ODE system.

## Main declarations

- `Papers.«arxiv-2501.02240».renewalDenom`, `Papers.«arxiv-2501.02240».renewalDenom_ne_zero`,
  `Papers.«arxiv-2501.02240».renewalDenom_im_eq_zero`: nonvanishing and reality of the renewal
  denominator.
- `Papers.«arxiv-2501.02240».tildeHatKernel`, `Papers.«arxiv-2501.02240».tildeHatKernel_im_eq_zero`:
  Laplace–Fourier transfer kernel and its reality for `s > 0`.
- `Papers.«arxiv-2501.02240».tildeHatFPlus`, `Papers.«arxiv-2501.02240».tildeHatFMinus`,
  `Papers.«arxiv-2501.02240».tildeHatRhoEps`: explicit Laplace–Fourier profiles and macroscopic
  density transform.
- `Papers.«arxiv-2501.02240».split_ode_solution_unique`: uniqueness of decaying solutions to the
  split ODE system `\eqref{m+2}`--`\eqref{limmtoinfty}`.

## Source correspondence

In `main.tex` (`\S4.1`):
- `\eqref{m+2}`, `\eqref{m-2}`, `\eqref{continue2}`, `\eqref{derivate2}`, `\eqref{limmtoinfty}`:
  `tildeHatFPlus_ode`, `tildeHatFMinus_ode`, `tildeHatF_continuous_at_zero`,
  `tildeHatF_jump_deriv`, `tildeHatF_tendsto_zero`, `split_ode_solution_unique`
- `\eqref{f+-2}`, `\eqref{expressionf+}`, `\eqref{expressionf-}`, `\eqref{f+andrho}`,
  `\eqref{f+rhoin}`, `\eqref{f-rhoin}`, `\eqref{transportrho}`, `\eqref{rhogamma<=0}`:
  `tildeHatFPlus`, `tildeHatFMinus`, `tildeHatKernel`, `tildeHatRhoEps`,
  `integral_tumblingRate_tildeHatF`, `tildeHatRhoEps_eq_integral_tildeHatF`,
  `tildeHatRhoEps_eq_transport_ratio`

## Formalization notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2501_02240

open MeasureTheory Complex Real Filter Topology
open scoped RealInnerProductSpace InnerProductSpace

noncomputable section

/-- Renewal denominator `1 - ∫_V (-λ(ν - λ - 2ε^γ))⁻¹ dv` appearing in `\eqref{f+andrho}`. -/
def renewalDenom {d : ℕ} (eps gamma mu s : ℝ) (xi : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (1 : ℂ) - ∫ v : VelocitySpace d,
    (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
      (nuRoot eps gamma (freqParam eps mu s xi v) -
        lambdaRoot eps gamma (freqParam eps mu s xi v) -
        2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ ∂velocityMeasure d

/-- Unfolding lemma for `renewalDenom`. -/
lemma renewalDenom_def {d : ℕ} (eps gamma mu s : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    renewalDenom eps gamma mu s xi =
      (1 : ℂ) - ∫ v : VelocitySpace d,
        (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
          (nuRoot eps gamma (freqParam eps mu s xi v) -
            lambdaRoot eps gamma (freqParam eps mu s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ ∂velocityMeasure d :=
  rfl

/-- Nonvanishing of `renewalDenom` for every `d ≥ 1`, `ε > 0`, `s > 0`, `ξ ∈ ℝ^d`. -/
lemma renewalDenom_ne_zero {d : ℕ} [NeZero d] {eps gamma mu s : ℝ} (heps : 0 < eps)
    (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    renewalDenom eps gamma mu s xi ≠ 0 := by
  rw [renewalDenom_def]
  intro hzero
  set g : VelocitySpace d → ℂ := fun v ↦
    (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
      (nuRoot eps gamma (freqParam eps mu s xi v) -
        lambdaRoot eps gamma (freqParam eps mu s xi v) -
        2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹
  have hg_norm : ∀ v : VelocitySpace d, ‖g v‖ < 1 := fun v ↦
    norm_inv_neg_lambdaRoot_mul_diff_lt_one heps (freqParam_re_pos heps hs xi v)
  have hg_cont : Continuous g := continuous_inv_neg_lambdaRoot_mul_diff heps hs xi
  have hg_int : Integrable g (velocityMeasure d) :=
    integrable_inv_neg_lambdaRoot_mul_diff heps hs xi
  have h1 : (1 : ℝ) = ‖∫ v : VelocitySpace d, g v ∂velocityMeasure d‖ := by
    have heq : ∫ v : VelocitySpace d, g v ∂velocityMeasure d = 1 :=
      (sub_eq_zero.mp hzero).symm
    rw [heq, norm_one]
  have hle1 : ‖∫ v : VelocitySpace d, g v ∂velocityMeasure d‖ ≤
      ∫ v : VelocitySpace d, ‖g v‖ ∂velocityMeasure d := norm_integral_le_integral_norm g
  have h_one_le : (1 : ℝ) ≤ ∫ v : VelocitySpace d, ‖g v‖ ∂velocityMeasure d := by
    simpa [← h1] using hle1
  have hlt1 : ∫ v : VelocitySpace d, ‖g v‖ ∂velocityMeasure d < 1 := by
    have hint1 : Integrable (fun _ : VelocitySpace d ↦ (1 : ℝ)) (velocityMeasure d) :=
      integrable_const 1
    have hpos : 0 < ∫ v : VelocitySpace d, (1 - ‖g v‖) ∂velocityMeasure d := by
      have hsub_int : Integrable (fun v : VelocitySpace d ↦ 1 - ‖g v‖) (velocityMeasure d) :=
        hint1.sub hg_int.norm
      have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      let v₀ : VelocitySpace d := ⟨EuclideanSpace.single ⟨0, hdpos⟩ 1, by simp⟩
      have hc : 0 < 1 - ‖g v₀‖ := sub_pos.mpr (hg_norm v₀)
      let U : Set (VelocitySpace d) := {v | (1 - ‖g v₀‖) / 2 < 1 - ‖g v‖}
      have hopen : IsOpen U := isOpen_lt continuous_const (continuous_const.sub hg_cont.norm)
      have hv₀_mem : v₀ ∈ U := by change (1 - ‖g v₀‖) / 2 < 1 - ‖g v₀‖; linarith
      have hmeas_pos : 0 < velocityMeasure d U := by
        have hsupp : (velocityMeasure d).support = Set.univ := by
          rw [velocityMeasure_def]
          exact TauCeti.Probability.support_uniformSphereMeasure
        exact (MeasureTheory.Measure.mem_support_iff_forall v₀).mp
          (by rw [hsupp]; exact Set.mem_univ v₀) U (hopen.mem_nhds hv₀_mem)
      have hU_meas : MeasurableSet U := hopen.measurableSet
      let c := (1 - ‖g v₀‖) / 2
      have hc_pos : 0 < c := by dsimp [c]; linarith
      have hlow : c * (velocityMeasure d).real U ≤
          ∫ v in U, (1 - ‖g v‖) ∂velocityMeasure d := by
        have hconst : ∫ _v in U, c ∂velocityMeasure d = c * (velocityMeasure d).real U := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          hsub_int.integrableOn hU_meas fun v hv ↦ le_of_lt hv
      have hmono : ∫ v in U, (1 - ‖g v‖) ∂velocityMeasure d ≤
          ∫ v : VelocitySpace d, (1 - ‖g v‖) ∂velocityMeasure d :=
        setIntegral_le_integral hsub_int
          (Filter.Eventually.of_forall fun v ↦ sub_nonneg.mpr (hg_norm v).le)
      have hreal_pos : 0 < (velocityMeasure d).real U :=
        ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top _ _)
      exact lt_of_lt_of_le (mul_pos hc_pos hreal_pos) (hlow.trans hmono)
    rw [integral_sub hint1 hg_int.norm, integral_const, smul_eq_mul, mul_one,
      probReal_univ] at hpos
    linarith
  linarith

/-- Transfer kernel factoring `hatRhoIn xi` out of `tildeHatRhoEps`. -/
def tildeHatKernel {d : ℕ} (eps gamma mu s : ℝ) (xi : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((eps ^ (1 + mu) : ℝ) : ℂ) *
    (∫ v : VelocitySpace d,
      (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
        (nuRoot eps gamma (freqParam eps mu s xi v) -
          lambdaRoot eps gamma (freqParam eps mu s xi v) -
          2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ +
      (nuRoot eps gamma (freqParam eps mu s xi v) *
        (nuRoot eps gamma (freqParam eps mu s xi v) -
          lambdaRoot eps gamma (freqParam eps mu s xi v) -
          2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ ∂velocityMeasure d) /
    renewalDenom eps gamma mu s xi

/-- Unfolding lemma for `tildeHatKernel`. -/
lemma tildeHatKernel_def {d : ℕ} (eps gamma mu s : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    tildeHatKernel eps gamma mu s xi =
      ((eps ^ (1 + mu) : ℝ) : ℂ) *
        (∫ v : VelocitySpace d,
          (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
            (nuRoot eps gamma (freqParam eps mu s xi v) -
              lambdaRoot eps gamma (freqParam eps mu s xi v) -
              2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ +
          (nuRoot eps gamma (freqParam eps mu s xi v) *
            (nuRoot eps gamma (freqParam eps mu s xi v) -
              lambdaRoot eps gamma (freqParam eps mu s xi v) -
              2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ ∂velocityMeasure d) /
        renewalDenom eps gamma mu s xi :=
  rfl

private lemma integral_conj_eq_self {d : ℕ} (Φ : VelocitySpace d → ℂ)
    (hconj : ∀ v : VelocitySpace d, Φ (-v) = starRingEnd ℂ (Φ v)) :
    (∫ v : VelocitySpace d, Φ v ∂velocityMeasure d).im = 0 := by
  have h1 : ∫ v : VelocitySpace d, Φ (-v) ∂velocityMeasure d =
      ∫ v : VelocitySpace d, Φ v ∂velocityMeasure d := integral_neg_velocityMeasure Φ
  have h2 : ∫ v : VelocitySpace d, Φ (-v) ∂velocityMeasure d =
      starRingEnd ℂ (∫ v : VelocitySpace d, Φ v ∂velocityMeasure d) := by
    simp_rw [hconj]
    exact integral_conj
  have hself : starRingEnd ℂ (∫ v : VelocitySpace d, Φ v ∂velocityMeasure d) =
      ∫ v : VelocitySpace d, Φ v ∂velocityMeasure d := h2.symm.trans h1
  exact Complex.conj_eq_iff_im.mp hself

/-- Reality of `renewalDenom` for real `s > 0` by antipodal symmetry `v ↦ -v`. -/
lemma renewalDenom_im_eq_zero {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps) (hs : 0 < s)
    (xi : EuclideanSpace ℝ (Fin d)) :
    (renewalDenom eps gamma mu s xi).im = 0 := by
  let Φ : VelocitySpace d → ℂ := fun v ↦
    (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
      (nuRoot eps gamma (freqParam eps mu s xi v) -
        lambdaRoot eps gamma (freqParam eps mu s xi v) -
        2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹
  have him : (∫ v : VelocitySpace d, Φ v ∂velocityMeasure d).im = 0 := by
    refine integral_conj_eq_self Φ fun v ↦ ?_
    have hz := freqParam_re_pos (mu := mu) heps hs xi v
    dsimp [Φ]
    rw [freqParam_neg, lambdaRoot_conj eps gamma hz, nuRoot_conj eps gamma hz]
    simp [map_ofNat, Complex.conj_ofReal]
  rw [renewalDenom_def]
  simp only [Complex.sub_im, Complex.one_im]
  change 0 - (∫ v : VelocitySpace d, Φ v ∂velocityMeasure d).im = 0
  rw [him, sub_zero]

/-- Reality of `tildeHatKernel` for real `s > 0` by antipodal symmetry `v ↦ -v`. -/
lemma tildeHatKernel_im_eq_zero {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps) (hs : 0 < s)
    (xi : EuclideanSpace ℝ (Fin d)) :
    (tildeHatKernel eps gamma mu s xi).im = 0 := by
  let Ψ : VelocitySpace d → ℂ := fun v ↦
    (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
      (nuRoot eps gamma (freqParam eps mu s xi v) -
        lambdaRoot eps gamma (freqParam eps mu s xi v) -
        2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ +
    (nuRoot eps gamma (freqParam eps mu s xi v) *
      (nuRoot eps gamma (freqParam eps mu s xi v) -
        lambdaRoot eps gamma (freqParam eps mu s xi v) -
        2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹
  have him_int : (∫ v : VelocitySpace d, Ψ v ∂velocityMeasure d).im = 0 := by
    refine integral_conj_eq_self Ψ fun v ↦ ?_
    have hz := freqParam_re_pos (mu := mu) heps hs xi v
    dsimp [Ψ]
    rw [freqParam_neg, lambdaRoot_conj eps gamma hz, nuRoot_conj eps gamma hz]
    simp [map_ofNat, Complex.conj_ofReal]
  have hden_im : (renewalDenom eps gamma mu s xi).im = 0 :=
    renewalDenom_im_eq_zero heps hs xi
  have him_num :
      (((eps ^ (1 + mu) : ℝ) : ℂ) * ∫ v : VelocitySpace d, Ψ v ∂velocityMeasure d).im = 0 := by
    simp [Complex.mul_im, him_int]
  rw [tildeHatKernel_def]
  change ((((eps ^ (1 + mu) : ℝ) : ℂ) * ∫ v : VelocitySpace d, Ψ v ∂velocityMeasure d) /
      renewalDenom eps gamma mu s xi).im = 0
  rw [Complex.div_im, him_num, hden_im]
  simp

/-- Explicit Laplace–Fourier ODE solution `\tilde{\hat{f}}_{\epsilon,+}(s, \xi, v, m)` on
`m ≥ 0` from `\eqref{f+rhoin}`. -/
def tildeHatFPlus {d : ℕ} (eps gamma mu s : ℝ) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ) : ℂ :=
  Complex.exp (lambdaRoot eps gamma (freqParam eps mu s xi v) * (m : ℂ)) /
    (nuRoot eps gamma (freqParam eps mu s xi v) -
      lambdaRoot eps gamma (freqParam eps mu s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)) *
    (((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi / renewalDenom eps gamma mu s xi)

/-- Explicit Laplace–Fourier ODE solution `\tilde{\hat{f}}_{\epsilon,-}(s, \xi, v, m)` on
`m ≤ 0` from `\eqref{f-rhoin}`. -/
def tildeHatFMinus {d : ℕ} (eps gamma mu s : ℝ) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ) : ℂ :=
  Complex.exp (nuRoot eps gamma (freqParam eps mu s xi v) * (m : ℂ)) /
    (nuRoot eps gamma (freqParam eps mu s xi v) -
      lambdaRoot eps gamma (freqParam eps mu s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)) *
    (((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi / renewalDenom eps gamma mu s xi)

/-- Explicit Laplace–Fourier macroscopic density `\tilde{\hat{\rho}}_\epsilon(s, \xi)`. -/
def tildeHatRhoEps {d : ℕ} (eps gamma mu s : ℝ) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) : ℂ :=
  hatRhoIn xi * tildeHatKernel eps gamma mu s xi

/-- Unfolding lemma for `tildeHatRhoEps`. -/
lemma tildeHatRhoEps_def {d : ℕ} (eps gamma mu s : ℝ)
    (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d)) :
    tildeHatRhoEps eps gamma mu s hatRhoIn xi =
      hatRhoIn xi * tildeHatKernel eps gamma mu s xi :=
  rfl

/-- Exact mass-conservation identity at zero spatial frequency `\xi = 0`:
`tildeHatKernel eps gamma mu s 0 = s⁻¹`. -/
lemma tildeHatKernel_zero_xi {d : ℕ} [NeZero d] {eps gamma mu s : ℝ} (heps : 0 < eps)
    (hs : 0 < s) : tildeHatKernel (d := d) eps gamma mu s 0 = ((s : ℂ))⁻¹ := by
  set z : ℂ := ((eps ^ (1 + mu) * s : ℝ) : ℂ)
  have hfreq : ∀ v : VelocitySpace d, freqParam eps mu s 0 v = z := fun _ ↦ by
    simp [freqParam_def, z]
  have hz_re : 0 < z.re := by simp [z, mul_pos (rpow_pos_of_pos heps _) hs]
  set l := lambdaRoot eps gamma z
  set n := nuRoot eps gamma z
  set p : ℂ := ((eps ^ gamma : ℝ) : ℂ)
  set D := n - l - 2 * p
  set T := -l * D
  have hD : D ≠ 0 := nuRoot_sub_lambdaRoot_sub_ne_zero heps hz_re
  have hl : l ≠ 0 := lambdaRoot_ne_zero heps hz_re
  have hn : n ≠ 0 := nuRoot_ne_zero heps hz_re
  have hnl : n - l ≠ 0 := nuRoot_sub_lambdaRoot_ne_zero heps hz_re
  have hT : T ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hl) hD
  have hnz : n * (n - p) = z := by linear_combination nuRoot_eq eps gamma z
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hz_re; exact lt_irrefl _ hz_re
  have hnp : n - p ≠ 0 := right_ne_zero_of_mul (by rwa [hnz])
  have hTz : T - 1 = (n - l) * (n - p) := by
    have hl2 : l ^ 2 = -p * l + (1 + z) := by linear_combination lambdaRoot_eq eps gamma z
    have hn2 : n ^ 2 = p * n + z := by linear_combination nuRoot_eq eps gamma z
    calc T - 1 = -l * n + l ^ 2 + 2 * p * l - 1 := by dsimp [T, D]; ring
      _ = -l * n + (-p * l + (1 + z)) + 2 * p * l - 1 := by rw [hl2]
      _ = -l * n + p * l + (n ^ 2 - p * n) := by linear_combination -hn2
      _ = (n - l) * (n - p) := by ring
  have hTinv_int : (∫ _v : VelocitySpace d, T⁻¹ ∂velocityMeasure d) = T⁻¹ := by
    rw [integral_const, probReal_univ, one_smul]
  have hnum_int : (∫ _v : VelocitySpace d, (T⁻¹ + (n * D)⁻¹) ∂velocityMeasure d) =
      T⁻¹ + (n * D)⁻¹ := by
    rw [integral_const, probReal_univ, one_smul]
  have hden_eq : renewalDenom (d := d) eps gamma mu s 0 = ((n - l) * (n - p)) / T := by
    rw [renewalDenom_def]
    simp_rw [hfreq]
    change 1 - ∫ _v : VelocitySpace d, T⁻¹ ∂velocityMeasure d = _
    rw [hTinv_int, ← hTz]
    field_simp [hT]
  have hnum_eq : T⁻¹ + (n * D)⁻¹ = (n - l) / (T * n) := by
    dsimp [T]; field_simp [hl, hn, hD]; ring
  have hquot : (T⁻¹ + (n * D)⁻¹) / renewalDenom (d := d) eps gamma mu s 0 = z⁻¹ := by
    rw [hnum_eq, hden_eq, ← hnz]
    field_simp [hT, hn, hnl, hnp]
  rw [tildeHatKernel_def]
  simp_rw [hfreq]
  change ((eps ^ (1 + mu) : ℝ) : ℂ) *
      (∫ _v : VelocitySpace d, (T⁻¹ + (n * D)⁻¹) ∂velocityMeasure d) /
      renewalDenom (d := d) eps gamma mu s 0 = _
  rw [hnum_int, mul_div_assoc, hquot]
  have heps_ne : ((eps ^ (1 + mu) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rpow_pos_of_pos heps _).ne'
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  dsimp [z]; push_cast; field_simp [heps_ne, hs_ne]

/-- Exact mass-conservation identity at `\xi = 0`:
`tildeHatRhoEps eps gamma mu s hatRhoIn 0 = hatRhoIn 0 * s⁻¹`. -/
lemma tildeHatRhoEps_zero_xi {d : ℕ} [NeZero d] {eps gamma mu s : ℝ} (heps : 0 < eps)
    (hs : 0 < s) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) :
    tildeHatRhoEps eps gamma mu s hatRhoIn 0 = hatRhoIn 0 * ((s : ℂ))⁻¹ := by
  rw [tildeHatRhoEps_def, tildeHatKernel_zero_xi heps hs]

private def tildeHatAmplitude {d : ℕ} (eps gamma mu s : ℝ)
    (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) : ℂ :=
  (nuRoot eps gamma (freqParam eps mu s xi v) -
    lambdaRoot eps gamma (freqParam eps mu s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ))⁻¹ *
    (((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi / renewalDenom eps gamma mu s xi)

private lemma tildeHatFPlus_eq {d : ℕ} (eps gamma mu s : ℝ)
    (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) :
    tildeHatFPlus eps gamma mu s hatRhoIn xi v =
      fun m : ℝ ↦ Complex.exp (lambdaRoot eps gamma (freqParam eps mu s xi v) * (m : ℂ)) *
        tildeHatAmplitude eps gamma mu s hatRhoIn xi v := by
  ext m
  simp only [tildeHatFPlus, tildeHatAmplitude, div_eq_mul_inv]
  ring

private lemma tildeHatFMinus_eq {d : ℕ} (eps gamma mu s : ℝ)
    (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) :
    tildeHatFMinus eps gamma mu s hatRhoIn xi v =
      fun m : ℝ ↦ Complex.exp (nuRoot eps gamma (freqParam eps mu s xi v) * (m : ℂ)) *
        tildeHatAmplitude eps gamma mu s hatRhoIn xi v := by
  ext m
  simp only [tildeHatFMinus, tildeHatAmplitude, div_eq_mul_inv]
  ring

private lemma deriv_cexp_const_mul (c C : ℂ) (m : ℝ) :
    deriv (fun m' : ℝ ↦ Complex.exp (c * (m' : ℂ)) * C) m =
      c * (Complex.exp (c * (m : ℂ)) * C) := by
  have h1 : HasDerivAt (fun m' : ℝ ↦ c * (m' : ℂ)) c m := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := m)).const_mul c
  have h2 : HasDerivAt (fun m' : ℝ ↦ Complex.exp (c * (m' : ℂ)) * C)
      (Complex.exp (c * (m : ℂ)) * c * C) m := h1.cexp.mul_const C
  rw [h2.deriv]
  ring

private lemma deriv2_cexp_const_mul (c C : ℂ) (m : ℝ) :
    deriv (fun m' ↦ deriv (fun m'' : ℝ ↦ Complex.exp (c * (m'' : ℂ)) * C) m') m =
      c ^ 2 * (Complex.exp (c * (m : ℂ)) * C) := by
  simp_rw [deriv_cexp_const_mul c C]
  have h1 : HasDerivAt (fun m' : ℝ ↦ c * (m' : ℂ)) c m := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := m)).const_mul c
  have h2 : HasDerivAt (fun m' : ℝ ↦ c * (Complex.exp (c * (m' : ℂ)) * C))
      (c * (Complex.exp (c * (m : ℂ)) * c * C)) m := (h1.cexp.mul_const C).const_mul c
  rw [h2.deriv]
  ring

/-- `tildeHatFPlus` satisfies `\eqref{m+2}` on `m > 0`. -/
lemma tildeHatFPlus_ode {d : ℕ} (eps gamma mu s : ℝ) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ) :
    let F := tildeHatFPlus eps gamma mu s hatRhoIn xi v
    let z := freqParam eps mu s xi v
    deriv (fun m' ↦ deriv F m') m + ((eps ^ gamma : ℝ) : ℂ) * deriv F m - (1 + z) * F m =
      0 := by
  intro F z
  dsimp only [F, z]
  rw [tildeHatFPlus_eq]
  rw [deriv2_cexp_const_mul, deriv_cexp_const_mul]
  linear_combination (Complex.exp (lambdaRoot eps gamma (freqParam eps mu s xi v) * (m : ℂ)) *
    tildeHatAmplitude eps gamma mu s hatRhoIn xi v) *
    lambdaRoot_eq eps gamma (freqParam eps mu s xi v)

/-- `tildeHatFMinus` satisfies `\eqref{m-2}` on `m < 0`. -/
lemma tildeHatFMinus_ode {d : ℕ} (eps gamma mu s : ℝ) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ) :
    let F := tildeHatFMinus eps gamma mu s hatRhoIn xi v
    let z := freqParam eps mu s xi v
    deriv (fun m' ↦ deriv F m') m - ((eps ^ gamma : ℝ) : ℂ) * deriv F m - z * F m = 0 := by
  intro F z
  dsimp only [F, z]
  rw [tildeHatFMinus_eq]
  rw [deriv2_cexp_const_mul, deriv_cexp_const_mul]
  linear_combination (Complex.exp (nuRoot eps gamma (freqParam eps mu s xi v) * (m : ℂ)) *
    tildeHatAmplitude eps gamma mu s hatRhoIn xi v) *
    nuRoot_eq eps gamma (freqParam eps mu s xi v)

/-- Continuity matching `\eqref{continue2}` at `m = 0`: `F_+(0) = F_-(0)`. -/
lemma tildeHatF_continuous_at_zero {d : ℕ} (eps gamma mu s : ℝ)
    (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) :
    tildeHatFPlus eps gamma mu s hatRhoIn xi v 0 =
      tildeHatFMinus eps gamma mu s hatRhoIn xi v 0 := by
  simp [tildeHatFPlus, tildeHatFMinus]

/-- Flux jump condition `\eqref{derivate2}` at `m = 0` for `tildeHatFPlus` and
`tildeHatFMinus`. -/
lemma tildeHatF_jump_deriv {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps) (hs : 0 < s)
    (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) :
    deriv (tildeHatFPlus eps gamma mu s hatRhoIn xi v) 0 -
        deriv (tildeHatFMinus eps gamma mu s hatRhoIn xi v) 0 +
        2 * ((eps ^ gamma : ℝ) : ℂ) * tildeHatFPlus eps gamma mu s hatRhoIn xi v 0 =
      -(((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi / renewalDenom eps gamma mu s xi) := by
  set z := freqParam eps mu s xi v
  have hd_ne : nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ) ≠ 0 :=
    nuRoot_sub_lambdaRoot_sub_ne_zero heps (freqParam_re_pos heps hs xi v)
  rw [tildeHatFPlus_eq, tildeHatFMinus_eq, deriv_cexp_const_mul, deriv_cexp_const_mul]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, tildeHatAmplitude]
  calc lambdaRoot eps gamma z * ((nuRoot eps gamma z - lambdaRoot eps gamma z -
          2 * ((eps ^ gamma : ℝ) : ℂ))⁻¹ *
          (((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi / renewalDenom eps gamma mu s xi)) -
        nuRoot eps gamma z * ((nuRoot eps gamma z - lambdaRoot eps gamma z -
          2 * ((eps ^ gamma : ℝ) : ℂ))⁻¹ *
          (((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi / renewalDenom eps gamma mu s xi)) +
        2 * ((eps ^ gamma : ℝ) : ℂ) * ((nuRoot eps gamma z - lambdaRoot eps gamma z -
          2 * ((eps ^ gamma : ℝ) : ℂ))⁻¹ *
          (((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi / renewalDenom eps gamma mu s xi))
      = -((nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)) *
          (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ))⁻¹) *
          (((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi / renewalDenom eps gamma mu s xi) := by ring
    _ = -(((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi / renewalDenom eps gamma mu s xi) := by
        rw [mul_inv_cancel₀ hd_ne, neg_one_mul]

/-- Decay condition `\eqref{limmtoinfty}`: `F_+(m) → 0` as `m → +∞` and `F_-(m) → 0` as
`m → -∞`. -/
lemma tildeHatF_tendsto_zero {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps) (hs : 0 < s)
    (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) :
    Tendsto (tildeHatFPlus eps gamma mu s hatRhoIn xi v) atTop (𝓝 0) ∧
      Tendsto (tildeHatFMinus eps gamma mu s hatRhoIn xi v) atBot (𝓝 0) := by
  set z := freqParam eps mu s xi v
  have hz : 0 < z.re := freqParam_re_pos heps hs xi v
  set D : ℂ := tildeHatAmplitude eps gamma mu s hatRhoIn xi v
  have hexp_lim : ∀ {c : ℂ} {L : Filter ℝ}, Tendsto (fun m : ℝ ↦ c.re * m) L atBot →
      Tendsto (fun m : ℝ ↦ Complex.exp (c * (m : ℂ)) * D) L (𝓝 0) := by
    intro c L ht
    have ht0 : Tendsto (fun m : ℝ ↦ Complex.exp (c * (m : ℂ))) L (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun m : ℝ ↦ ‖Complex.exp (c * (m : ℂ))‖) =
          fun m : ℝ ↦ Real.exp (c.re * m) := by
        ext m; simp [Complex.norm_exp]
      rw [hnorm]
      exact Real.tendsto_exp_atBot.comp ht
    simpa using ht0.mul_const D
  constructor
  · rw [tildeHatFPlus_eq]
    exact hexp_lim (tendsto_id.const_mul_atTop_of_neg (lambdaRoot_re_neg heps hz))
  · rw [tildeHatFMinus_eq]
    exact hexp_lim ((tendsto_const_mul_atBot_of_pos (nuRoot_re_pos heps hz)).mpr tendsto_id)

lemma integral_Ioi_tildeHatFPlus {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps) (hs : 0 < s)
    (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) :
    ∫ m in Set.Ioi (0 : ℝ), tildeHatFPlus eps gamma mu s hatRhoIn xi v m =
      (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
        (nuRoot eps gamma (freqParam eps mu s xi v) -
          lambdaRoot eps gamma (freqParam eps mu s xi v) -
          2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ *
        (((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi / renewalDenom eps gamma mu s xi) := by
  have hz : 0 < (freqParam eps mu s xi v).re := freqParam_re_pos heps hs xi v
  have hl_re : (lambdaRoot eps gamma (freqParam eps mu s xi v)).re < 0 :=
    lambdaRoot_re_neg heps hz
  rw [tildeHatFPlus_eq, integral_mul_const, integral_exp_mul_complex_Ioi hl_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, tildeHatAmplitude]
  rw [neg_div, div_eq_mul_inv, one_mul, mul_inv, neg_inv]
  ring

lemma integral_Iio_tildeHatFMinus {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps) (hs : 0 < s)
    (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) :
    ∫ m in Set.Iio (0 : ℝ), tildeHatFMinus eps gamma mu s hatRhoIn xi v m =
      (nuRoot eps gamma (freqParam eps mu s xi v) *
        (nuRoot eps gamma (freqParam eps mu s xi v) -
          lambdaRoot eps gamma (freqParam eps mu s xi v) -
          2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ *
        (((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi / renewalDenom eps gamma mu s xi) := by
  have hz : 0 < (freqParam eps mu s xi v).re := freqParam_re_pos heps hs xi v
  have hn_re : 0 < (nuRoot eps gamma (freqParam eps mu s xi v)).re := nuRoot_re_pos heps hz
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic, tildeHatFMinus_eq, integral_mul_const,
    integral_exp_mul_complex_Iic hn_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_eq_mul_inv, one_mul,
    tildeHatAmplitude]
  rw [← mul_assoc]
  congr 1
  rw [mul_inv, mul_comm]

/-- Consistency identity `\eqref{f+andrho}` for the total tumbling mass of `tildeHatFPlus`. -/
theorem integral_tumblingRate_tildeHatF {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps)
    (hs : 0 < s) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d)) :
    ∫ v : VelocitySpace d,
        (∫ m in Set.Ioi (0 : ℝ), tildeHatFPlus eps gamma mu s hatRhoIn xi v m)
          ∂velocityMeasure d =
      ((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi *
        (∫ v : VelocitySpace d,
          (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
            (nuRoot eps gamma (freqParam eps mu s xi v) -
              lambdaRoot eps gamma (freqParam eps mu s xi v) -
              2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ ∂velocityMeasure d) /
        renewalDenom eps gamma mu s xi := by
  simp_rw [integral_Ioi_tildeHatFPlus heps hs hatRhoIn xi, integral_mul_const]
  ring

/-- Consistency identity `\tilde{\hat{\rho}}_\epsilon = \int_V (\int_0^\infty \tilde{\hat{f}}_+`
`+ \int_{-\infty}^0 \tilde{\hat{f}}_-) dv` matching `\eqref{transportrho}` and
`\eqref{rhogamma<=0}`. -/
theorem tildeHatRhoEps_eq_integral_tildeHatF {d : ℕ} {eps gamma mu s : ℝ}
    (heps : 0 < eps) (hs : 0 < s) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    ∫ v : VelocitySpace d,
        ((∫ m in Set.Ioi (0 : ℝ), tildeHatFPlus eps gamma mu s hatRhoIn xi v m) +
          (∫ m in Set.Iio (0 : ℝ), tildeHatFMinus eps gamma mu s hatRhoIn xi v m))
          ∂velocityMeasure d =
      tildeHatRhoEps eps gamma mu s hatRhoIn xi := by
  simp_rw [integral_Ioi_tildeHatFPlus heps hs hatRhoIn xi,
    integral_Iio_tildeHatFMinus heps hs hatRhoIn xi, ← add_mul, integral_mul_const,
    tildeHatRhoEps_def, tildeHatKernel_def]
  ring

/-- Exact equivalence `\tilde{\hat{\rho}}_\epsilon = \epsilon^{1+\mu} \hat{\rho}_{in}`
`\frac{\int_V (-\lambda\nu)^{-1}(1 + 2\epsilon^\gamma/(\nu-\lambda-2\epsilon^\gamma)) dv}`
`{1 - \int_V (-\lambda(\nu-\lambda-2\epsilon^\gamma))^{-1} dv}` (`\eqref{transportrho}` and
`\eqref{rhogamma<=0}`). -/
lemma tildeHatRhoEps_eq_transport_ratio {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps)
    (hs : 0 < s) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d)) :
    tildeHatRhoEps eps gamma mu s hatRhoIn xi =
      ((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi *
        (∫ v : VelocitySpace d,
          (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
            nuRoot eps gamma (freqParam eps mu s xi v))⁻¹ *
            (1 + 2 * ((eps ^ gamma : ℝ) : ℂ) /
              (nuRoot eps gamma (freqParam eps mu s xi v) -
                lambdaRoot eps gamma (freqParam eps mu s xi v) -
                2 * ((eps ^ gamma : ℝ) : ℂ))) ∂velocityMeasure d) /
        renewalDenom eps gamma mu s xi := by
  have hid : ∀ v : VelocitySpace d,
      (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
        (nuRoot eps gamma (freqParam eps mu s xi v) -
          lambdaRoot eps gamma (freqParam eps mu s xi v) -
          2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ +
      (nuRoot eps gamma (freqParam eps mu s xi v) *
        (nuRoot eps gamma (freqParam eps mu s xi v) -
          lambdaRoot eps gamma (freqParam eps mu s xi v) -
          2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ =
      (-lambdaRoot eps gamma (freqParam eps mu s xi v) *
        nuRoot eps gamma (freqParam eps mu s xi v))⁻¹ *
        (1 + 2 * ((eps ^ gamma : ℝ) : ℂ) /
          (nuRoot eps gamma (freqParam eps mu s xi v) -
            lambdaRoot eps gamma (freqParam eps mu s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ))) := by
    intro v
    set l := lambdaRoot eps gamma (freqParam eps mu s xi v)
    set n := nuRoot eps gamma (freqParam eps mu s xi v)
    set p := ((eps ^ gamma : ℝ) : ℂ)
    have hfp := freqParam_re_pos (mu := mu) heps hs xi v
    have hl : l ≠ 0 := lambdaRoot_ne_zero heps hfp
    have hn : n ≠ 0 := nuRoot_ne_zero heps hfp
    have hd : n - l - 2 * p ≠ 0 := nuRoot_sub_lambdaRoot_sub_ne_zero heps hfp
    field_simp [hl, hn, hd]
    ring
  simp_rw [tildeHatRhoEps_def, tildeHatKernel_def, hid]
  ring

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (m : ℝ) :
    HasDerivAt (fun m' : ℝ ↦ Complex.exp (c * (m' : ℂ)))
      (c * Complex.exp (c * (m : ℂ))) m := by
  have h1 : HasDerivAt (fun m' : ℝ ↦ c * (m' : ℂ)) c m := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := m)).const_mul c
  convert h1.cexp using 1
  ring

private lemma linear_ode_second_order_decay_Ioi
    (y : ℝ → ℂ) (r₁ r₂ p q : ℂ) (hsum : r₁ + r₂ = -p) (hprod : r₁ * r₂ = -q)
    (hr₁_neg : r₁.re < 0) (hr₂_pos : 0 < r₂.re)
    (hdiff₁ : ∀ m ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ y m)
    (hdiff₂ : ∀ m ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv y) m)
    (hode : ∀ m ∈ Set.Ioi (0 : ℝ), deriv (fun m' ↦ deriv y m') m + p * deriv y m - q * y m = 0)
    (hlim : Tendsto y atTop (𝓝 0)) :
    ∃ C : ℂ, ∀ m ∈ Set.Ioi (0 : ℝ), y m = C * Complex.exp (r₁ * (m : ℂ)) := by
  have hr₂₁_ne : r₂ - r₁ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.zero_re] at hre
    linarith
  let u : ℝ → ℂ := fun m ↦ deriv y m - r₁ * y m
  have hu_deriv : ∀ m ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Complex.exp (-r₂ * (t : ℂ)) * u t) 0 m := by
    intro m hm
    have he := hasDerivAt_cexp_const_mul (-r₂) m
    have hu : HasDerivAt u (deriv (deriv y) m - r₁ * deriv y m) m :=
      (hdiff₂ m hm).hasDerivAt.sub ((hdiff₁ m hm).hasDerivAt.const_mul r₁)
    have hmul := he.mul hu
    have hzero :
        (-r₂ * Complex.exp (-r₂ * (m : ℂ))) * u m +
          Complex.exp (-r₂ * (m : ℂ)) * (deriv (deriv y) m - r₁ * deriv y m) = 0 := by
      dsimp [u]
      calc (-r₂ * Complex.exp (-r₂ * (m : ℂ))) * (deriv y m - r₁ * y m) +
            Complex.exp (-r₂ * (m : ℂ)) * (deriv (deriv y) m - r₁ * deriv y m)
          = Complex.exp (-r₂ * (m : ℂ)) *
              (deriv (deriv y) m - (r₁ + r₂) * deriv y m + (r₁ * r₂) * y m) := by ring
        _ = Complex.exp (-r₂ * (m : ℂ)) *
              (deriv (deriv y) m + p * deriv y m - q * y m) := by rw [hsum, hprod]; ring
        _ = 0 := by rw [hode m hm, mul_zero]
    exact hzero ▸ hmul
  obtain ⟨K, hK⟩ : ∃ K : ℂ, ∀ m ∈ Set.Ioi (0 : ℝ), Complex.exp (-r₂ * (m : ℂ)) * u m = K := by
    refine isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hu_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    exact (hu_deriv t ht).deriv
  have hy_deriv : ∀ m ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Complex.exp (-r₁ * (t : ℂ)) * y t -
        (K / (r₂ - r₁)) * Complex.exp ((r₂ - r₁) * (t : ℂ))) 0 m := by
    intro m hm
    have he₁ := hasDerivAt_cexp_const_mul (-r₁) m
    have hy' := he₁.mul (hdiff₁ m hm).hasDerivAt
    have he₂ := (hasDerivAt_cexp_const_mul (r₂ - r₁) m).const_mul (K / (r₂ - r₁))
    have hu_eq : u m = K * Complex.exp (r₂ * (m : ℂ)) := by
      have hmK := hK m hm
      calc u m = Complex.exp (r₂ * (m : ℂ)) * (Complex.exp (-r₂ * (m : ℂ)) * u m) := by
              rw [← mul_assoc, ← Complex.exp_add]
              simp
        _ = K * Complex.exp (r₂ * (m : ℂ)) := by rw [hmK]; ring
    have hmul_sub : deriv y m - r₁ * y m = K * Complex.exp (r₂ * (m : ℂ)) := hu_eq
    have hexp_mul :
        Complex.exp (-r₁ * (m : ℂ)) * (K * Complex.exp (r₂ * (m : ℂ))) =
          K * Complex.exp ((r₂ - r₁) * (m : ℂ)) := by
      calc Complex.exp (-r₁ * (m : ℂ)) * (K * Complex.exp (r₂ * (m : ℂ)))
          = K * (Complex.exp (-r₁ * (m : ℂ)) * Complex.exp (r₂ * (m : ℂ))) := by ring
        _ = K * Complex.exp (-r₁ * (m : ℂ) + r₂ * (m : ℂ)) := by rw [← Complex.exp_add]
        _ = K * Complex.exp ((r₂ - r₁) * (m : ℂ)) := by congr 2; ring
    have hzero :
        (-r₁ * Complex.exp (-r₁ * (m : ℂ))) * y m + Complex.exp (-r₁ * (m : ℂ)) * deriv y m -
          (K / (r₂ - r₁)) * ((r₂ - r₁) * Complex.exp ((r₂ - r₁) * (m : ℂ))) = 0 := by
      calc (-r₁ * Complex.exp (-r₁ * (m : ℂ))) * y m + Complex.exp (-r₁ * (m : ℂ)) * deriv y m -
            (K / (r₂ - r₁)) * ((r₂ - r₁) * Complex.exp ((r₂ - r₁) * (m : ℂ)))
          = Complex.exp (-r₁ * (m : ℂ)) * (deriv y m - r₁ * y m) -
              K * Complex.exp ((r₂ - r₁) * (m : ℂ)) := by field_simp [hr₂₁_ne]; ring
        _ = Complex.exp (-r₁ * (m : ℂ)) * (K * Complex.exp (r₂ * (m : ℂ))) -
              K * Complex.exp ((r₂ - r₁) * (m : ℂ)) := by rw [hmul_sub]
        _ = 0 := by rw [hexp_mul, sub_self]
    exact hzero ▸ hy'.sub he₂
  obtain ⟨C, hC⟩ : ∃ C : ℂ, ∀ m ∈ Set.Ioi (0 : ℝ),
      Complex.exp (-r₁ * (m : ℂ)) * y m -
        (K / (r₂ - r₁)) * Complex.exp ((r₂ - r₁) * (m : ℂ)) = C := by
    refine isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hy_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    exact (hy_deriv t ht).deriv
  have hy_rep : ∀ m ∈ Set.Ioi (0 : ℝ),
      y m = C * Complex.exp (r₁ * (m : ℂ)) + (K / (r₂ - r₁)) * Complex.exp (r₂ * (m : ℂ)) := by
    intro m hm
    have hmC := hC m hm
    calc y m = Complex.exp (r₁ * (m : ℂ)) * (Complex.exp (-r₁ * (m : ℂ)) * y m) := by
            rw [← mul_assoc, ← Complex.exp_add]; simp
      _ = Complex.exp (r₁ * (m : ℂ)) *
            (C + (K / (r₂ - r₁)) * Complex.exp ((r₂ - r₁) * (m : ℂ))) := by
          linear_combination Complex.exp (r₁ * (m : ℂ)) * hmC
      _ = C * Complex.exp (r₁ * (m : ℂ)) + (K / (r₂ - r₁)) *
            (Complex.exp (r₁ * (m : ℂ)) * Complex.exp ((r₂ - r₁) * (m : ℂ))) := by ring
      _ = C * Complex.exp (r₁ * (m : ℂ)) + (K / (r₂ - r₁)) * Complex.exp (r₂ * (m : ℂ)) := by
          rw [← Complex.exp_add]; congr 3; ring
  have hK0 : K = 0 := by
    by_contra hKne
    have hc_ne : K / (r₂ - r₁) ≠ 0 := div_ne_zero hKne hr₂₁_ne
    have htend₁ : Tendsto (fun m : ℝ ↦ C * Complex.exp (r₁ * (m : ℂ))) atTop (𝓝 0) := by
      have : Tendsto (fun m : ℝ ↦ Complex.exp (r₁ * (m : ℂ))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hn : (fun m : ℝ ↦ ‖Complex.exp (r₁ * (m : ℂ))‖) =
            fun m : ℝ ↦ Real.exp (r₁.re * m) := by ext m; simp [Complex.norm_exp]
        rw [hn]
        exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr₁_neg)
      simpa using this.const_mul C
    have hdiff_lim :
        Tendsto (fun m : ℝ ↦ (K / (r₂ - r₁)) * Complex.exp (r₂ * (m : ℂ))) atTop (𝓝 0) := by
      have hev : ∀ᶠ m in atTop,
          y m - C * Complex.exp (r₁ * (m : ℂ)) =
            (K / (r₂ - r₁)) * Complex.exp (r₂ * (m : ℂ)) := by
        filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun _ hx ↦ (by linarith : (0 : ℝ) < _)⟩]
          with m hm
        rw [hy_rep m hm]; ring
      exact ((hlim.sub htend₁).congr' hev).trans (by simp)
    have hnorm_lim :
        Tendsto (fun m : ℝ ↦ ‖K / (r₂ - r₁)‖ * Real.exp (r₂.re * m)) atTop (𝓝 0) := by
      have hn : (fun m : ℝ ↦ ‖(K / (r₂ - r₁)) * Complex.exp (r₂ * (m : ℂ))‖) =
          fun m : ℝ ↦ ‖K / (r₂ - r₁)‖ * Real.exp (r₂.re * m) := by
        ext m; simp [Complex.norm_exp]
      rw [← hn]
      simpa using hdiff_lim.norm
    have hbot : Tendsto (fun m : ℝ ↦ ‖K / (r₂ - r₁)‖ * Real.exp (r₂.re * m)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hr₂_pos)).const_mul_atTop
        (norm_pos_iff.mpr hc_ne)
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_lim hbot
  refine ⟨C, fun m hm ↦ ?_⟩
  rw [hy_rep m hm, hK0, zero_div, zero_mul, add_zero]

/-- Uniqueness of decaying solutions to the split ODE system `\eqref{m+2}`--`\eqref{limmtoinfty}`
on `m > 0` and `m < 0` with interface continuity and flux jump at `m = 0`. -/
theorem split_ode_solution_unique {d : ℕ} [NeZero d] {eps gamma mu s : ℝ} (heps : 0 < eps)
    (hs : 0 < s) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d))
    (FPlus FMinus : VelocitySpace d → ℝ → ℂ)
    (hdiffPlus : ∀ v m, 0 < m →
      DifferentiableAt ℝ (FPlus v) m ∧ DifferentiableAt ℝ (deriv (FPlus v)) m)
    (hdiffMinus : ∀ v m, m < 0 →
      DifferentiableAt ℝ (FMinus v) m ∧ DifferentiableAt ℝ (deriv (FMinus v)) m)
    (hodePlus : ∀ v m, 0 < m →
      deriv (fun m' ↦ deriv (FPlus v) m') m +
        ((eps ^ gamma : ℝ) : ℂ) * deriv (FPlus v) m -
        (1 + freqParam eps mu s xi v) * FPlus v m = 0)
    (hodeMinus : ∀ v m, m < 0 →
      deriv (fun m' ↦ deriv (FMinus v) m') m -
        ((eps ^ gamma : ℝ) : ℂ) * deriv (FMinus v) m -
        freqParam eps mu s xi v * FMinus v m = 0)
    (hcont0 : ∀ v, Tendsto (FPlus v) (𝓝[>] 0) (𝓝 (FPlus v 0)) ∧
      Tendsto (FMinus v) (𝓝[<] 0) (𝓝 (FPlus v 0)) ∧ FMinus v 0 = FPlus v 0)
    (hjump : ∀ v,
      Tendsto (fun δ ↦ (deriv (FPlus v) δ - deriv (FMinus v) (-δ)) +
          2 * ((eps ^ gamma : ℝ) : ℂ) * FPlus v 0) (𝓝[>] 0)
        (𝓝 (-(((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi +
          ∫ w : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), FPlus w m) ∂velocityMeasure d))))
    (hdecay : ∀ v, Tendsto (FPlus v) atTop (𝓝 0) ∧ Tendsto (FMinus v) atBot (𝓝 0)) :
    ∀ v, (∀ m ≥ 0, FPlus v m = tildeHatFPlus eps gamma mu s hatRhoIn xi v m) ∧
      (∀ m ≤ 0, FMinus v m = tildeHatFMinus eps gamma mu s hatRhoIn xi v m) := by
  have hrepPlus : ∀ v : VelocitySpace d, ∃ C : ℂ, ∀ m ≥ 0,
      FPlus v m = C * Complex.exp (lambdaRoot eps gamma (freqParam eps mu s xi v) * (m : ℂ)) := by
    intro v
    set z := freqParam eps mu s xi v
    have hz := freqParam_re_pos (mu := mu) heps hs xi v
    set r₁ := lambdaRoot eps gamma z
    set r₂ := -((eps ^ gamma : ℝ) : ℂ) - r₁
    have hsum : r₁ + r₂ = -((eps ^ gamma : ℝ) : ℂ) := by dsimp [r₂]; ring
    have hprod : r₁ * r₂ = -(1 + z) := by
      dsimp [r₂]; linear_combination -lambdaRoot_eq eps gamma z
    obtain ⟨C, hC⟩ := linear_ode_second_order_decay_Ioi (FPlus v) r₁ r₂
      ((eps ^ gamma : ℝ) : ℂ) (1 + z) hsum hprod (lambdaRoot_re_neg heps hz)
      (neg_eps_rpow_sub_lambdaRoot_re_pos heps hz)
      (fun m hm ↦ (hdiffPlus v m hm).1) (fun m hm ↦ (hdiffPlus v m hm).2)
      (fun m hm ↦ hodePlus v m hm) (hdecay v).1
    have hC_eq : C = FPlus v 0 := by
      have ht1 : Tendsto (FPlus v) (𝓝[>] 0) (𝓝 (FPlus v 0)) := (hcont0 v).1
      have ht2 : Tendsto (fun m : ℝ ↦ C * Complex.exp (r₁ * (m : ℂ))) (𝓝[>] 0) (𝓝 C) := by
        have hcont : Continuous fun m : ℝ ↦ C * Complex.exp (r₁ * (m : ℂ)) := by fun_prop
        simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
      have hev : FPlus v =ᶠ[𝓝[>] 0] fun m : ℝ ↦ C * Complex.exp (r₁ * (m : ℂ)) :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun m hm ↦ hC m hm
      exact (tendsto_nhds_unique (ht1.congr' hev) ht2).symm
    refine ⟨FPlus v 0, fun m hm ↦ ?_⟩
    rcases eq_or_lt_of_le hm with rfl | hmpos
    · simp
    · simpa [hC_eq] using hC m hmpos
  have hrepMinus : ∀ v : VelocitySpace d, ∃ D : ℂ, ∀ m ≤ 0,
      FMinus v m = D * Complex.exp (nuRoot eps gamma (freqParam eps mu s xi v) * (m : ℂ)) := by
    intro v
    set z := freqParam eps mu s xi v
    have hz := freqParam_re_pos (mu := mu) heps hs xi v
    set y : ℝ → ℂ := fun m ↦ FMinus v (-m)
    set r₁ := -nuRoot eps gamma z
    set r₂ := nuRoot eps gamma z - ((eps ^ gamma : ℝ) : ℂ)
    have hsum : r₁ + r₂ = -((eps ^ gamma : ℝ) : ℂ) := by dsimp [r₁, r₂]; ring
    have hprod : r₁ * r₂ = -z := by
      dsimp [r₁, r₂]; linear_combination -nuRoot_eq eps gamma z
    have hy_diff₁ : ∀ m ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ y m := fun m hm ↦
      (hdiffMinus v (-m) (neg_lt_zero.mpr hm)).1.comp m (differentiableAt_id.neg)
    have hy_deriv : ∀ m ∈ Set.Ioi (0 : ℝ), deriv y m = -deriv (FMinus v) (-m) := by
      intro m hm
      have hne : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) m := (hasDerivAt_id m).neg
      have hd0 : HasDerivAt (fun t : ℝ ↦ FMinus v (-t)) ((-1 : ℝ) • deriv (FMinus v) (-m)) m :=
        (hdiffMinus v (-m) (neg_lt_zero.mpr hm)).1.hasDerivAt.scomp m hne
      simpa using hd0.deriv
    have hy_diff₂ : ∀ m ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv y) m := by
      intro m hm
      have hneg :=
        ((hdiffMinus v (-m) (neg_lt_zero.mpr hm)).2.comp m differentiableAt_id.neg).neg
      refine hneg.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hm] with t ht
      exact hy_deriv t ht
    have hy_ode : ∀ m ∈ Set.Ioi (0 : ℝ),
        deriv (fun m' ↦ deriv y m') m + ((eps ^ gamma : ℝ) : ℂ) * deriv y m - z * y m = 0 := by
      intro m hm
      have hne : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) m := (hasDerivAt_id m).neg
      have hd2 : HasDerivAt (fun t : ℝ ↦ -deriv (FMinus v) (-t))
          (-((-1 : ℝ) • deriv (deriv (FMinus v)) (-m))) m :=
        ((hdiffMinus v (-m) (neg_lt_zero.mpr hm)).2.hasDerivAt.scomp m hne).neg
      have hd2_eq : deriv (fun m' ↦ deriv y m') m = deriv (deriv (FMinus v)) (-m) := by
        have heq : deriv y =ᶠ[𝓝 m] fun t : ℝ ↦ -deriv (FMinus v) (-t) := by
          filter_upwards [isOpen_Ioi.mem_nhds hm] with t ht
          exact hy_deriv t ht
        rw [heq.deriv_eq]
        simpa using hd2.deriv
      rw [hd2_eq, hy_deriv m hm]
      dsimp [y, z]
      linear_combination hodeMinus v (-m) (neg_lt_zero.mpr hm)
    have hr₁_neg : r₁.re < 0 := by
      change (-nuRoot eps gamma z).re < 0
      rw [Complex.neg_re]
      exact neg_lt_zero.mpr (nuRoot_re_pos heps hz)
    have hr₂_pos : 0 < r₂.re := by
      have h := eps_rpow_sub_nuRoot_re_neg (gamma := gamma) heps hz
      change (nuRoot eps gamma z - ((eps ^ gamma : ℝ) : ℂ)).re > 0
      rw [Complex.sub_re, Complex.ofReal_re] at h ⊢
      linarith
    obtain ⟨D, hD⟩ := linear_ode_second_order_decay_Ioi y r₁ r₂
      ((eps ^ gamma : ℝ) : ℂ) z hsum hprod hr₁_neg hr₂_pos hy_diff₁ hy_diff₂ hy_ode
      ((hdecay v).2.comp tendsto_neg_atTop_atBot)
    have hD_eq : D = FPlus v 0 := by
      have ht_neg : Tendsto (fun m : ℝ ↦ -m) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
      have hneg_w : Tendsto (fun m : ℝ ↦ -m) (𝓝[>] 0) (𝓝[<] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (ht_neg.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦ neg_lt_zero.mpr h)
      have ht1 : Tendsto y (𝓝[>] 0) (𝓝 (FPlus v 0)) := (hcont0 v).2.1.comp hneg_w
      have ht2 : Tendsto (fun m : ℝ ↦ D * Complex.exp (r₁ * (m : ℂ))) (𝓝[>] 0) (𝓝 D) := by
        have hcont : Continuous fun m : ℝ ↦ D * Complex.exp (r₁ * (m : ℂ)) := by fun_prop
        simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
      have hev : y =ᶠ[𝓝[>] 0] fun m : ℝ ↦ D * Complex.exp (r₁ * (m : ℂ)) :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun m hm ↦ hD m hm
      exact (tendsto_nhds_unique (ht1.congr' hev) ht2).symm
    refine ⟨FPlus v 0, fun m hm ↦ ?_⟩
    rcases eq_or_lt_of_le hm with rfl | hmneg
    · simp [(hcont0 v).2.2]
    · have hy_pos := hD (-m) (neg_pos.mpr hmneg)
      have h_eq : FMinus v m = y (-m) := by simp [y]
      rw [h_eq, hy_pos, hD_eq]
      congr 1; simp [r₁]
  have hc_rel : ∀ v : VelocitySpace d,
      (nuRoot eps gamma (freqParam eps mu s xi v) -
        lambdaRoot eps gamma (freqParam eps mu s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)) *
        FPlus v 0 =
        ((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi +
          ∫ w : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), FPlus w m) ∂velocityMeasure d := by
    intro v
    obtain ⟨C, hC⟩ := hrepPlus v
    obtain ⟨D, hD⟩ := hrepMinus v
    have hC0 : C = FPlus v 0 := by simpa using (hC 0 le_rfl).symm
    have hD0 : D = FPlus v 0 := by
      have := hD 0 le_rfl
      rw [(hcont0 v).2.2] at this
      simpa using this.symm
    have hderiv_p : ∀ δ > 0, deriv (FPlus v) δ =
        lambdaRoot eps gamma (freqParam eps mu s xi v) * FPlus v 0 *
          Complex.exp (lambdaRoot eps gamma (freqParam eps mu s xi v) * (δ : ℂ)) := by
      intro δ hδ
      have heq : FPlus v =ᶠ[𝓝 δ] fun m ↦ FPlus v 0 *
          Complex.exp (lambdaRoot eps gamma (freqParam eps mu s xi v) * (m : ℂ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hδ] with m hm
        simpa [hC0] using hC m hm.le
      rw [heq.deriv_eq]
      have hd := (hasDerivAt_cexp_const_mul
        (lambdaRoot eps gamma (freqParam eps mu s xi v)) δ).const_mul (FPlus v 0)
      rw [hd.deriv]; ring
    have hderiv_m : ∀ δ > 0, deriv (FMinus v) (-δ) =
        nuRoot eps gamma (freqParam eps mu s xi v) * FPlus v 0 *
          Complex.exp (nuRoot eps gamma (freqParam eps mu s xi v) * ((-δ : ℝ) : ℂ)) := by
      intro δ hδ
      have heq : FMinus v =ᶠ[𝓝 (-δ)] fun m ↦ FPlus v 0 *
          Complex.exp (nuRoot eps gamma (freqParam eps mu s xi v) * (m : ℂ)) := by
        filter_upwards [isOpen_Iio.mem_nhds (neg_lt_zero.mpr hδ)] with m hm
        simpa [hD0] using hD m hm.le
      rw [heq.deriv_eq]
      have hd := (hasDerivAt_cexp_const_mul
        (nuRoot eps gamma (freqParam eps mu s xi v)) (-δ)).const_mul (FPlus v 0)
      rw [hd.deriv]; ring
    have hlim_lhs :
        Tendsto (fun δ ↦ (deriv (FPlus v) δ - deriv (FMinus v) (-δ)) +
            2 * ((eps ^ gamma : ℝ) : ℂ) * FPlus v 0) (𝓝[>] 0)
          (𝓝 (-(nuRoot eps gamma (freqParam eps mu s xi v) -
            lambdaRoot eps gamma (freqParam eps mu s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)) *
            FPlus v 0)) := by
      have hev :
          (fun δ ↦ (deriv (FPlus v) δ - deriv (FMinus v) (-δ)) +
              2 * ((eps ^ gamma : ℝ) : ℂ) * FPlus v 0) =ᶠ[𝓝[>] 0]
            fun δ ↦ lambdaRoot eps gamma (freqParam eps mu s xi v) * FPlus v 0 *
              Complex.exp (lambdaRoot eps gamma (freqParam eps mu s xi v) * (δ : ℂ)) -
              nuRoot eps gamma (freqParam eps mu s xi v) * FPlus v 0 *
              Complex.exp (nuRoot eps gamma (freqParam eps mu s xi v) * ((-δ : ℝ) : ℂ)) +
              2 * ((eps ^ gamma : ℝ) : ℂ) * FPlus v 0 := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        rw [hderiv_p δ hδ, hderiv_m δ hδ]
      have hcont : Continuous fun δ : ℝ ↦
          lambdaRoot eps gamma (freqParam eps mu s xi v) * FPlus v 0 *
            Complex.exp (lambdaRoot eps gamma (freqParam eps mu s xi v) * (δ : ℂ)) -
            nuRoot eps gamma (freqParam eps mu s xi v) * FPlus v 0 *
            Complex.exp (nuRoot eps gamma (freqParam eps mu s xi v) * ((-δ : ℝ) : ℂ)) +
            2 * ((eps ^ gamma : ℝ) : ℂ) * FPlus v 0 := by fun_prop
      have hct := (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto.congr' hev.symm
      have heval :
          lambdaRoot eps gamma (freqParam eps mu s xi v) * FPlus v 0 *
              Complex.exp (lambdaRoot eps gamma (freqParam eps mu s xi v) * ((0 : ℝ) : ℂ)) -
              nuRoot eps gamma (freqParam eps mu s xi v) * FPlus v 0 *
              Complex.exp (nuRoot eps gamma (freqParam eps mu s xi v) * ((-0 : ℝ) : ℂ)) +
              2 * ((eps ^ gamma : ℝ) : ℂ) * FPlus v 0 =
            -(nuRoot eps gamma (freqParam eps mu s xi v) -
              lambdaRoot eps gamma (freqParam eps mu s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)) *
              FPlus v 0 := by
        simp; ring
      simpa only [heval] using hct
    have heq := tendsto_nhds_unique (hjump v) hlim_lhs
    calc (nuRoot eps gamma (freqParam eps mu s xi v) -
          lambdaRoot eps gamma (freqParam eps mu s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)) *
          FPlus v 0
        = -(-(nuRoot eps gamma (freqParam eps mu s xi v) -
            lambdaRoot eps gamma (freqParam eps mu s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)) *
            FPlus v 0) := by ring
      _ = -(-(((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi +
            ∫ w : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), FPlus w m) ∂velocityMeasure d)) := by
          rw [heq]
      _ = ((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi +
            ∫ w : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), FPlus w m) ∂velocityMeasure d := by
          ring
  have hF0_eq : ∀ v : VelocitySpace d,
      FPlus v 0 = tildeHatAmplitude eps gamma mu s hatRhoIn xi v := by
    let S := ∫ w : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), FPlus w m) ∂velocityMeasure d
    let A := ((eps ^ (1 + mu) : ℝ) : ℂ) * hatRhoIn xi
    have hF_int : ∀ w : VelocitySpace d, ∫ m in Set.Ioi (0 : ℝ), FPlus w m =
        (-lambdaRoot eps gamma (freqParam eps mu s xi w) *
          (nuRoot eps gamma (freqParam eps mu s xi w) -
            lambdaRoot eps gamma (freqParam eps mu s xi w) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ * (A + S) := by
      intro w
      obtain ⟨C, hC⟩ := hrepPlus w
      have hC0 : C = FPlus w 0 := by simpa using (hC 0 le_rfl).symm
      have heq_Ioi : Set.EqOn (FPlus w)
          (fun m ↦ FPlus w 0 *
            Complex.exp (lambdaRoot eps gamma (freqParam eps mu s xi w) * (m : ℂ)))
          (Set.Ioi 0) := fun m hm ↦ by simpa [hC0] using hC m hm.le
      rw [setIntegral_congr_fun measurableSet_Ioi heq_Ioi, integral_const_mul,
        integral_exp_mul_complex_Ioi
          (lambdaRoot_re_neg heps (freqParam_re_pos heps hs xi w)) 0]
      have hd := nuRoot_sub_lambdaRoot_sub_ne_zero (gamma := gamma) heps
        (freqParam_re_pos (mu := mu) heps hs xi w)
      have hl := lambdaRoot_ne_zero (gamma := gamma) heps
        (freqParam_re_pos (mu := mu) heps hs xi w)
      have hCw : FPlus w 0 = (nuRoot eps gamma (freqParam eps mu s xi w) -
          lambdaRoot eps gamma (freqParam eps mu s xi w) -
          2 * ((eps ^ gamma : ℝ) : ℂ))⁻¹ * (A + S) :=
        (eq_inv_mul_iff_mul_eq₀ hd).mpr (hc_rel w)
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hCw]
      field_simp [hd, hl]
    have hS_eq : renewalDenom eps gamma mu s xi * S =
        A * ∫ w : VelocitySpace d,
          (-lambdaRoot eps gamma (freqParam eps mu s xi w) *
            (nuRoot eps gamma (freqParam eps mu s xi w) -
              lambdaRoot eps gamma (freqParam eps mu s xi w) -
              2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ ∂velocityMeasure d := by
      have hS_def : S = (∫ w : VelocitySpace d,
          (-lambdaRoot eps gamma (freqParam eps mu s xi w) *
            (nuRoot eps gamma (freqParam eps mu s xi w) -
              lambdaRoot eps gamma (freqParam eps mu s xi w) -
              2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ ∂velocityMeasure d) * (A + S) := by
        calc S = ∫ w : VelocitySpace d,
              (∫ m in Set.Ioi (0 : ℝ), FPlus w m) ∂velocityMeasure d := rfl
          _ = ∫ w : VelocitySpace d,
              (-lambdaRoot eps gamma (freqParam eps mu s xi w) *
                (nuRoot eps gamma (freqParam eps mu s xi w) -
                  lambdaRoot eps gamma (freqParam eps mu s xi w) -
                  2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ * (A + S) ∂velocityMeasure d := by
              congr 1 with w; exact hF_int w
          _ = _ := integral_mul_const _ _
      rw [renewalDenom_def]
      linear_combination hS_def
    have hAS : A + S = A / renewalDenom eps gamma mu s xi := by
      have hden := renewalDenom_ne_zero (d := d) (eps := eps) (gamma := gamma) (mu := mu)
        (s := s) heps hs xi
      apply mul_left_cancel₀ hden
      rw [mul_div_cancel₀ _ hden]
      have hint_eq : ∫ w : VelocitySpace d,
          (-lambdaRoot eps gamma (freqParam eps mu s xi w) *
            (nuRoot eps gamma (freqParam eps mu s xi w) -
              lambdaRoot eps gamma (freqParam eps mu s xi w) -
              2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ ∂velocityMeasure d =
          1 - renewalDenom eps gamma mu s xi := by
        rw [renewalDenom_def]; ring
      rw [hint_eq] at hS_eq
      linear_combination hS_eq
    intro v
    have hd := nuRoot_sub_lambdaRoot_sub_ne_zero (gamma := gamma) heps
      (freqParam_re_pos (mu := mu) heps hs xi v)
    rw [tildeHatAmplitude]
    exact (eq_inv_mul_iff_mul_eq₀ hd).mpr ((hc_rel v).trans hAS)
  intro v
  obtain ⟨C, hC⟩ := hrepPlus v
  obtain ⟨D, hD⟩ := hrepMinus v
  have hC0 : C = FPlus v 0 := by simpa using (hC 0 le_rfl).symm
  have hD0 : D = FPlus v 0 := by
    have := hD 0 le_rfl
    rw [(hcont0 v).2.2] at this
    simpa using this.symm
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [tildeHatFPlus_eq, hC m hm, hC0, hF0_eq v]; ring
  · rw [tildeHatFMinus_eq, hD m hm, hD0, hF0_eq v]; ring

end

end Papers.arxiv_2501_02240
