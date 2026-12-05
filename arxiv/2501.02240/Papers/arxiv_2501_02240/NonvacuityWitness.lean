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

public import Papers.arxiv_2501_02240.ErrataCounterexamples
public import Papers.arxiv_2501_02240.FourierLaplace
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Non-Degenerate Regularity and Initial-Data Witness (`diracHeatProfile`)

Constructs the explicit non-degenerate separable profile
`diracHeatProfile d t x v m := TauCeti.heatKernel t m * gaussianDensity d x`
on `(0, \infty) \times \mathbb{R}^d \times \mathbb{V} \times \mathbb{R}` and proves all
regularity, continuity, spatial/temporal/internal-variable differentiability, decay, weak Dirac
initial-datum convergence, and full `KineticTransformRegularity` bounds under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2501.02240».diracHeatProfile`, `diracHeatProfile_def`, `diracHeatProfile_pos`,
  `diracHeatProfile_nonneg`, `gaussianDensity_ne_zero`: non-degenerate heat-kernel × Gaussian
  profile and non-vanishing properties.
- `Papers.«arxiv-2501.02240».diracHeatProfile_integrable_tumbling`,
  `diracHeatProfile_hasGrad_x`, `diracHeatProfile_hasDeriv_t`, `diracHeatProfile_hasDeriv2_m`,
  `diracHeatProfile_continuous_m_zero`, `diracHeatProfile_decay_m`,
  `diracHeatProfile_initial_data`: `KineticSolution`-style regularity, decay, and weak Dirac
  initial-datum convergence at `rhoIn = gaussianDensity d`.
- `Papers.«arxiv-2501.02240».diracHeatProfile_regularity`: full `KineticTransformRegularity`
  witness for all `d : \mathbb{N}`, `s > 0`, and `\xi \in \mathbb{R}^d`.

## Source correspondence

In `main.tex` (`arXiv:2501.02240v1`):
- `\S3.2`, `\eqref{pdemodel}`: `diracHeatProfile`, `diracHeatProfile_integrable_tumbling`,
  `diracHeatProfile_hasGrad_x`, `diracHeatProfile_hasDeriv_t`, `diracHeatProfile_hasDeriv2_m`,
  `diracHeatProfile_continuous_m_zero`, `diracHeatProfile_decay_m`, `diracHeatProfile_initial_data`
- `\S4.1`, `\eqref{fourierlaplace2}`--`\eqref{limmtoinfty}`: `diracHeatProfile_regularity`
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory Complex Real Filter Topology Set
open scoped Convolution RealInnerProductSpace InnerProductSpace

noncomputable section

/-! ### Definition, unfolding, positivity, and non-degeneracy -/

/-- Non-degenerate separable profile given by the 1D heat kernel in `m` times the normalized
`d`-dimensional Gaussian density in `x` (independent of `v`). -/
@[expose] def diracHeatProfile (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (_v : VelocitySpace d) (m : ℝ) : ℝ :=
  TauCeti.heatKernel t m * gaussianDensity d x

/-- Unfolding lemma for `diracHeatProfile`. -/
lemma diracHeatProfile_def (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) (m : ℝ) :
    diracHeatProfile d t x v m = TauCeti.heatKernel t m * gaussianDensity d x :=
  rfl

lemma diracHeatProfile_pos {d : ℕ} {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) (m : ℝ) :
    0 < diracHeatProfile d t x v m := by
  rw [diracHeatProfile_def]
  exact mul_pos (TauCeti.heatKernel_pos ht m) (gaussianDensity_pos d x)

lemma diracHeatProfile_nonneg {d : ℕ} {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) (m : ℝ) :
    0 ≤ diracHeatProfile d t x v m :=
  (diracHeatProfile_pos ht x v m).le

lemma gaussianDensity_ne_zero (d : ℕ) : gaussianDensity d ≠ 0 := by
  intro h
  exact (gaussianDensity_pos d 0).ne' (congr_fun h 0)

/-! ### Private analytic helpers for `gaussianDensity` and 1D `TauCeti.heatKernel` -/

private lemma isFiniteMeasure_velocityMeasure (d : ℕ) : IsFiniteMeasure (velocityMeasure d) := by
  rw [velocityMeasure_def]
  infer_instance

private lemma gaussianDensity_eq_heatKernel (d : ℕ) :
    gaussianDensity d = (TauCeti.heatKernel (1 / 4 : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) := by
  ext x
  rw [gaussianDensity_def, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    show 4 * Real.pi * (1 / 4 : ℝ) = Real.pi by ring,
    show -‖x‖ ^ 2 / (4 * (1 / 4 : ℝ)) = -‖x‖ ^ 2 by ring]

private lemma differentiable_gaussianDensity (d : ℕ) : Differentiable ℝ (gaussianDensity d) := by
  rw [gaussianDensity_eq_heatKernel]
  exact (TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (1 / 4 : ℝ)
    (k := ⊤)).differentiable (by simp)

private lemma integrable_fderiv_gaussianDensity (d : ℕ) :
    Integrable (fderiv ℝ (gaussianDensity d)) volume := by
  rw [gaussianDensity_eq_heatKernel]
  obtain ⟨C, _, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le
    (E := EuclideanSpace ℝ (Fin d)) (by norm_num : (0 : ℝ) < 1 / 4) 1
  have hmeas : AEStronglyMeasurable
      (fderiv ℝ (TauCeti.heatKernel (1 / 4 : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ)) volume :=
    ((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (1 / 4 : ℝ)
      (k := ⊤)).continuous_fderiv (by simp)).aestronglyMeasurable
  refine ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d))
    (by norm_num : (0 : ℝ) < 2 * (1 / 4))).const_mul C).mono' hmeas
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [← norm_iteratedFDeriv_one]
  exact hC x

private lemma norm_physFourier_gaussianDensity_le {d : ℕ} (xi : EuclideanSpace ℝ (Fin d)) :
    ‖physFourier (gaussianDensity d) xi‖ ≤ 1 := by
  refine (norm_physFourier_le (gaussianDensity d) xi).trans_eq ?_
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    Real.norm_of_nonneg (gaussianDensity_pos d x).le), integral_gaussianDensity]

private lemma heatKernel_oneDim_apply (t m : ℝ) :
    TauCeti.heatKernel t m = (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-m ^ 2 / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]

private lemma measurable_heatKernel_oneDim :
    Measurable (fun p : ℝ × ℝ ↦ TauCeti.heatKernel p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ TauCeti.heatKernel p.1 p.2) =
      fun p : ℝ × ℝ ↦ (4 * Real.pi * p.1) ^ (-(1 : ℝ) / 2) *
        Real.exp (-p.2 ^ 2 / (4 * p.1)) :=
    funext fun p ↦ heatKernel_oneDim_apply p.1 p.2
  rw [heq]
  exact ((measurable_const.mul measurable_fst).pow_const _).mul
    (((measurable_snd.pow_const 2).neg.div (measurable_const.mul measurable_fst)).exp)

private lemma measurable_heatKernel_secondFactor (m : ℝ) :
    Measurable (fun t : ℝ ↦ (m ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * TauCeti.heatKernel t m) :=
  (((measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))).sub
    (measurable_const.div (measurable_const.mul measurable_id))).mul
      (measurable_heatKernel_oneDim.comp (measurable_id.prodMk measurable_const)))

private lemma hasDerivAt_heatKernel_m (t m : ℝ) :
    HasDerivAt (fun m' : ℝ ↦ TauCeti.heatKernel t m')
      ((-m / (2 * t)) * TauCeti.heatKernel t m) m := by
  have heq : (fun m' : ℝ ↦ TauCeti.heatKernel t m') =
      fun m' : ℝ ↦ (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-m' ^ 2 / (4 * t)) :=
    funext (heatKernel_oneDim_apply t)
  rw [heq]
  have harg : HasDerivAt (fun m' : ℝ ↦ -m' ^ 2 / (4 * t)) (-m / (2 * t)) m := by
    convert (hasDerivAt_pow 2 m).neg.div_const (4 * t) using 1
    ring
  convert harg.exp.const_mul ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2)) using 1
  rw [heatKernel_oneDim_apply]
  ring

private lemma hasDerivAt_deriv_heatKernel_m (t m : ℝ) :
    HasDerivAt (fun m' : ℝ ↦ deriv (fun m'' : ℝ ↦ TauCeti.heatKernel t m'') m')
      ((m ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * TauCeti.heatKernel t m) m := by
  have heq : (fun m' : ℝ ↦ deriv (fun m'' : ℝ ↦ TauCeti.heatKernel t m'') m') =
      fun m' : ℝ ↦ (-m' / (2 * t)) * TauCeti.heatKernel t m' :=
    funext fun m' ↦ (hasDerivAt_heatKernel_m t m').deriv
  rw [heq]
  have hlin : HasDerivAt (fun m' : ℝ ↦ -m' / (2 * t)) (-1 / (2 * t)) m :=
    ((hasDerivAt_id' m).neg.div_const (2 * t)).congr_deriv (by ring)
  convert hlin.mul (hasDerivAt_heatKernel_m t m) using 1
  ring

private lemma hasDerivAt_heatKernel_t {t : ℝ} (ht : 0 < t) (m : ℝ) :
    HasDerivAt (fun u : ℝ ↦ TauCeti.heatKernel u m)
      ((m ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * TauCeti.heatKernel t m) t := by
  have h := TauCeti.hasDerivAt_heatKernel (E := ℝ) ht m
  rwa [TauCeti.laplacian_heatKernel, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs,
    sq_abs] at h

private lemma deriv_diracHeatProfile_t {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ) :
    deriv (fun u ↦ diracHeatProfile d u x v m) t =
      (m ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * TauCeti.heatKernel t m * gaussianDensity d x :=
  ((hasDerivAt_heatKernel_t ht m).mul_const (gaussianDensity d x)).deriv

private lemma deriv_diracHeatProfile_m {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) (m : ℝ) :
    deriv (fun m' ↦ diracHeatProfile d t x v m') m =
      (-m / (2 * t)) * TauCeti.heatKernel t m * gaussianDensity d x :=
  ((hasDerivAt_heatKernel_m t m).mul_const (gaussianDensity d x)).deriv

private lemma deriv2_diracHeatProfile_m {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) (m : ℝ) :
    deriv (fun m' ↦ deriv (fun m'' ↦ diracHeatProfile d t x v m'') m') m =
      (m ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * TauCeti.heatKernel t m * gaussianDensity d x := by
  have heq : (fun m' ↦ deriv (fun m'' ↦ diracHeatProfile d t x v m'') m') =
      fun m' ↦ deriv (fun m'' ↦ TauCeti.heatKernel t m'') m' * gaussianDensity d x :=
    funext fun m' ↦ by rw [deriv_diracHeatProfile_m, (hasDerivAt_heatKernel_m t m').deriv]
  rw [heq]
  exact ((hasDerivAt_deriv_heatKernel_m t m).mul_const (gaussianDensity d x)).deriv

private lemma physFourier_deriv_t {d : ℕ} {t : ℝ} (ht : 0 < t) (v : VelocitySpace d) (m : ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    physFourier (fun x ↦ deriv (fun u ↦ diracHeatProfile d u x v m) t) xi =
      (((m ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * TauCeti.heatKernel t m : ℝ) : ℂ) *
        physFourier (gaussianDensity d) xi := by
  rw [show (fun x ↦ deriv (fun u ↦ diracHeatProfile d u x v m) t) =
      fun x ↦ ((m ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * TauCeti.heatKernel t m) *
        gaussianDensity d x from funext fun x ↦ deriv_diracHeatProfile_t ht x v m,
    physFourier_const_mul]

private lemma physFourier_deriv_m {d : ℕ} (t : ℝ) (v : VelocitySpace d) (m : ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    physFourier (fun x ↦ deriv (fun m' ↦ diracHeatProfile d t x v m') m) xi =
      (((-m / (2 * t)) * TauCeti.heatKernel t m : ℝ) : ℂ) *
        physFourier (gaussianDensity d) xi := by
  rw [show (fun x ↦ deriv (fun m' ↦ diracHeatProfile d t x v m') m) =
      fun x ↦ ((-m / (2 * t)) * TauCeti.heatKernel t m) * gaussianDensity d x from
      funext fun x ↦ deriv_diracHeatProfile_m t x v m, physFourier_const_mul]

private lemma physFourier_deriv2_m {d : ℕ} (t : ℝ) (v : VelocitySpace d) (m : ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    physFourier (fun x ↦
        deriv (fun m' ↦ deriv (fun m'' ↦ diracHeatProfile d t x v m'') m') m) xi =
      (((m ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * TauCeti.heatKernel t m : ℝ) : ℂ) *
        physFourier (gaussianDensity d) xi := by
  rw [show (fun x ↦ deriv (fun m' ↦ deriv (fun m'' ↦ diracHeatProfile d t x v m'') m') m) =
      fun x ↦ ((m ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * TauCeti.heatKernel t m) *
        gaussianDensity d x from funext fun x ↦ deriv2_diracHeatProfile_m t x v m,
    physFourier_const_mul]

private lemma aesm_fourier_factor_Ioi {d : ℕ} {g : ℝ → ℝ} (hg : Measurable g)
    (xi : EuclideanSpace ℝ (Fin d)) {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      physFourier (F t) xi = (g t : ℂ) * physFourier (gaussianDensity d) xi) :
    AEStronglyMeasurable (fun t : ℝ ↦ physFourier (F t) xi) (volume.restrict (Set.Ioi 0)) :=
  ((Complex.continuous_ofReal.measurable.comp hg).mul measurable_const).aestronglyMeasurable.congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hF t ht).symm)

private lemma z_pow_mul_exp_neg_sq_le {z : ℝ} (hz : 0 ≤ z) {k n : ℕ} (hkn : k ≤ 2 * n) :
    z ^ k * Real.exp (-z ^ 2) ≤ (Nat.factorial n : ℝ) := by
  rcases le_or_gt z 1 with hz1 | hz1
  · have hexp : Real.exp (-z ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg z))
    have hfac : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    exact (mul_le_mul (pow_le_one₀ hz hz1) hexp (Real.exp_pos _).le zero_le_one).trans
      (by rwa [one_mul])
  · have hpow : z ^ k ≤ (z ^ 2) ^ n := by rw [← pow_mul]; exact pow_le_pow_right₀ hz1.le hkn
    have hmul : (z ^ 2) ^ n ≤ (Nat.factorial n : ℝ) * Real.exp (z ^ 2) := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial n)).mp
        (Real.pow_div_factorial_le_exp (z ^ 2) (sq_nonneg z) n)
    calc z ^ k * Real.exp (-z ^ 2)
        ≤ (z ^ 2) ^ n * Real.exp (-z ^ 2) := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ ≤ ((Nat.factorial n : ℝ) * Real.exp (z ^ 2)) * Real.exp (-z ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (Nat.factorial n : ℝ) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma heatKernel_scale_identities {u m : ℝ} (hu : 0 < u) (hm : m ≠ 0) :
    (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.sqrt u)⁻¹ ∧
    -m ^ 2 / (4 * u) = -(|m| / (2 * Real.sqrt u)) ^ 2 ∧
    (Real.sqrt u)⁻¹ = 2 * (|m| / (2 * Real.sqrt u)) / |m| ∧
    u⁻¹ = (2 * (|m| / (2 * Real.sqrt u)) / |m|) ^ 2 := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hm0 : 0 < |m| := abs_pos.mpr hm
  have h4pi : (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) =
      (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.sqrt u)⁻¹ := by
    rw [Real.mul_rpow (by positivity) hu.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hu.le,
      show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring]
  have hz_sq : -m ^ 2 / (4 * u) = -(|m| / (2 * Real.sqrt u)) ^ 2 := by
    rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hu.le]; ring
  have hsqrt_inv : (Real.sqrt u)⁻¹ = 2 * (|m| / (2 * Real.sqrt u)) / |m| := by field_simp
  exact ⟨h4pi, hz_sq, hsqrt_inv, by rw [← hsqrt_inv, inv_pow, Real.sq_sqrt hu.le]⟩

private lemma heatKernel_le_of_abs_ge {u m η : ℝ} (hu : 0 < u) (hη : 0 < η) (hm : η ≤ |m|) :
    TauCeti.heatKernel u m ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 / η) := by
  have hm0 : m ≠ 0 := abs_pos.mp (lt_of_lt_of_le hη hm)
  obtain ⟨h4pi, hz_sq, hsqrt_inv, _⟩ := heatKernel_scale_identities hu hm0
  set z : ℝ := |m| / (2 * Real.sqrt u)
  have hz1 : z * Real.exp (-z ^ 2) ≤ 1 := by
    simpa [Nat.factorial] using
      z_pow_mul_exp_neg_sq_le (by positivity : 0 ≤ z) (k := 1) (n := 1) (by omega)
  rw [heatKernel_oneDim_apply, h4pi, hz_sq, hsqrt_inv]
  calc (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * z / |m|) * Real.exp (-z ^ 2)
      = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 / |m|) * (z * Real.exp (-z ^ 2)) := by ring
    _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 / η) * 1 := by gcongr
    _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 / η) := mul_one _

private lemma abs_deriv_m_heatKernel_le_of_abs_ge {u m η : ℝ} (hu : 0 < u) (hη : 0 < η)
    (hm : η ≤ |m|) :
    |-m / (2 * u)| * TauCeti.heatKernel u m ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (8 / η ^ 2) := by
  have hm0 : m ≠ 0 := abs_pos.mp (lt_of_lt_of_le hη hm)
  have hma : 0 < |m| := abs_pos.mpr hm0
  obtain ⟨h4pi, hz_sq, hsqrt_inv, hu_inv⟩ := heatKernel_scale_identities hu hm0
  set z : ℝ := |m| / (2 * Real.sqrt u)
  have hcoef : (|m| / 2) * (2 * z / |m|) ^ 2 * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * z / |m|)) =
      (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 / |m| ^ 2) * z ^ 3 := by field_simp [hma.ne']; ring
  have hz3 : z ^ 3 * Real.exp (-z ^ 2) ≤ 2 := by
    simpa [Nat.factorial] using
      z_pow_mul_exp_neg_sq_le (by positivity : 0 ≤ z) (k := 3) (n := 2) (by omega)
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * u),
    show |m| / (2 * u) = (|m| / 2) * u⁻¹ by ring, heatKernel_oneDim_apply, h4pi, hz_sq, hu_inv,
    hsqrt_inv, ← mul_assoc, hcoef]
  calc (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 / |m| ^ 2) * z ^ 3 * Real.exp (-z ^ 2)
      = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 / |m| ^ 2) * (z ^ 3 * Real.exp (-z ^ 2)) := by ring
    _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 / η ^ 2) * 2 := by gcongr
    _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (8 / η ^ 2) := by ring

private lemma abs_second_heatKernel_le_of_abs_ge {u m η : ℝ} (hu : 0 < u) (hη : 0 < η)
    (hm : η ≤ |m|) :
    |m ^ 2 / (4 * u ^ 2) - 1 / (2 * u)| * TauCeti.heatKernel u m ≤
      (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (56 / η ^ 3) := by
  have hm0 : m ≠ 0 := abs_pos.mp (lt_of_lt_of_le hη hm)
  have hma : 0 < |m| := abs_pos.mpr hm0
  obtain ⟨h4pi, hz_sq, hsqrt_inv, hu_inv⟩ := heatKernel_scale_identities hu hm0
  set z : ℝ := |m| / (2 * Real.sqrt u)
  have htri : |m ^ 2 / (4 * u ^ 2) - 1 / (2 * u)| ≤ m ^ 2 / (4 * u ^ 2) + 1 / (2 * u) :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
  have hcoef : ((|m| ^ 2 / 4) * ((2 * z / |m|) ^ 2) ^ 2 + (1 / 2 : ℝ) * (2 * z / |m|) ^ 2) *
        ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * z / |m|)) =
      (4 * Real.pi) ^ (-(1 : ℝ) / 2) * ((8 / |m| ^ 3) * z ^ 5 + (4 / |m| ^ 3) * z ^ 3) := by
    field_simp [hma.ne']; ring
  have hz3 : z ^ 3 * Real.exp (-z ^ 2) ≤ 2 := by
    simpa [Nat.factorial] using
      z_pow_mul_exp_neg_sq_le (by positivity : 0 ≤ z) (k := 3) (n := 2) (by omega)
  have hz5 : z ^ 5 * Real.exp (-z ^ 2) ≤ 6 := by
    simpa [Nat.factorial] using
      z_pow_mul_exp_neg_sq_le (by positivity : 0 ≤ z) (k := 5) (n := 3) (by omega)
  calc |m ^ 2 / (4 * u ^ 2) - 1 / (2 * u)| * TauCeti.heatKernel u m
      ≤ (m ^ 2 / (4 * u ^ 2) + 1 / (2 * u)) * TauCeti.heatKernel u m :=
        mul_le_mul_of_nonneg_right htri (TauCeti.heatKernel_pos hu m).le
    _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * ((8 / |m| ^ 3) * (z ^ 5 * Real.exp (-z ^ 2)) +
          (4 / |m| ^ 3) * (z ^ 3 * Real.exp (-z ^ 2))) := by
        rw [heatKernel_oneDim_apply, h4pi, hz_sq,
          show m ^ 2 / (4 * u ^ 2) = (|m| ^ 2 / 4) * u⁻¹ ^ 2 by rw [sq_abs]; ring,
          show 1 / (2 * u) = (1 / 2 : ℝ) * u⁻¹ by ring, hu_inv, hsqrt_inv, ← mul_assoc, hcoef]
        ring
    _ ≤ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * ((8 / η ^ 3) * 6 + (4 / η ^ 3) * 2) := by gcongr
    _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (56 / η ^ 3) := by ring

private lemma abs_deriv_m_heatKernel_le_loc {u : ℝ} (hu : 0 < u) (m : ℝ) :
    |-m / (2 * u)| * TauCeti.heatKernel u m ≤
      (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) * (Real.sqrt u)⁻¹ := by
  set z : ℝ := |m| / (2 * Real.sqrt u)
  have hz_sq : -m ^ 2 / (4 * u) = -z ^ 2 := by
    dsimp [z]; rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hu.le]; ring
  have habs : |-m / (2 * u)| = z * (Real.sqrt u)⁻¹ := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * u)]
    dsimp [z]; symm; rw [← div_eq_mul_inv, div_div, mul_assoc, Real.mul_self_sqrt hu.le]
  have hz1 : z * Real.exp (-z ^ 2) ≤ 1 := by
    simpa [Nat.factorial] using
      z_pow_mul_exp_neg_sq_le (by positivity : 0 ≤ z) (k := 1) (n := 1) (by omega)
  rw [habs, heatKernel_oneDim_apply, hz_sq]
  calc z * (Real.sqrt u)⁻¹ * ((4 * Real.pi * u) ^ (-(1 : ℝ) / 2) * Real.exp (-z ^ 2))
      = (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) * (Real.sqrt u)⁻¹ * (z * Real.exp (-z ^ 2)) := by ring
    _ ≤ (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) * (Real.sqrt u)⁻¹ * 1 := by gcongr
    _ = (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) * (Real.sqrt u)⁻¹ := mul_one _

private lemma abs_second_heatKernel_le_loc {u : ℝ} (hu : 0 < u) (m : ℝ) :
    |m ^ 2 / (4 * u ^ 2) - 1 / (2 * u)| * TauCeti.heatKernel u m ≤
      (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) * (3 / (2 * u)) := by
  set r : ℝ := m ^ 2 / (4 * u)
  have hexp_mul : r * Real.exp (-r) ≤ 1 := by
    have h1 : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hexp_le : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have htri : |m ^ 2 / (4 * u ^ 2) - 1 / (2 * u)| ≤ m ^ 2 / (4 * u ^ 2) + 1 / (2 * u) :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
  calc |m ^ 2 / (4 * u ^ 2) - 1 / (2 * u)| * TauCeti.heatKernel u m
      ≤ (m ^ 2 / (4 * u ^ 2) + 1 / (2 * u)) * TauCeti.heatKernel u m :=
        mul_le_mul_of_nonneg_right htri (TauCeti.heatKernel_pos hu m).le
    _ = (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) * u⁻¹ *
          (r * Real.exp (-r) + (1 / 2) * Real.exp (-r)) := by
        rw [heatKernel_oneDim_apply, show -m ^ 2 / (4 * u) = -r from neg_div _ _,
          show m ^ 2 / (4 * u ^ 2) = r * u⁻¹ by dsimp [r]; ring,
          show 1 / (2 * u) = (1 / 2 : ℝ) * u⁻¹ by ring]
        ring
    _ ≤ (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) * u⁻¹ * (1 + (1 / 2) * 1) := by gcongr
    _ = (4 * Real.pi * u) ^ (-(1 : ℝ) / 2) * (3 / (2 * u)) := by ring

private lemma integrableOn_exp_neg_mul_const_gaussian {d : ℕ} {s : ℝ} (hs : 0 < s) (C : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) *
      ∫ x : EuclideanSpace ℝ (Fin d), C * gaussianDensity d x) (Set.Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const C)
    (fun _ _ ↦ by rw [integral_const_mul, integral_gaussianDensity, mul_one]) measurableSet_Ioi

private lemma integrableOn_exp_neg_mul_rpow_half {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ (-(1 : ℝ) / 2)) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun ht ↦ (le_or_gt t 1).imp (fun h ↦ ⟨ht, h⟩) id,
      fun h ↦ h.elim And.left fun ht1 ↦ lt_trans zero_lt_one ht1⟩
  have hm : Measurable (fun t : ℝ ↦ Real.exp (-s * t) * t ^ (-(1 : ℝ) / 2)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
      (measurable_id.pow_const _)
  have hIoc_dom : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 1) := by
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1 : ℝ) / 2) (t := 1)
      zero_lt_one).mpr (by norm_num)
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hIoc : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ (-(1 : ℝ) / 2))
      (Set.Ioc 0 1) := by
    refine hIoc_dom.mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.1.le _))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])) (Real.rpow_nonneg ht.1.le _)
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ (-(1 : ℝ) / 2))
      (Set.Ioi 1) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 1).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _))]
    have hr : t ^ (-(1 : ℝ) / 2) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one ht.le (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
  rw [hsplit]; exact hIoc.union hIoi

private lemma integrable_exp_neg_mul_heatKernel {d : ℕ} {s : ℝ} (hs : 0 < s) :
    Integrable (fun p : ℝ × (VelocitySpace d × ℝ) ↦
        Real.exp (-s * p.1) * TauCeti.heatKernel p.1 p.2.2)
      ((volume.restrict (Set.Ioi 0)).prod ((velocityMeasure d).prod volume)) := by
  have : IsFiniteMeasure (velocityMeasure d) := isFiniteMeasure_velocityMeasure d
  have hm : Measurable (fun p : ℝ × (VelocitySpace d × ℝ) ↦
      Real.exp (-s * p.1) * TauCeti.heatKernel p.1 p.2.2) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable).mul
      (measurable_heatKernel_oneDim.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      simpa using ((TauCeti.integrable_heatKernel (E := ℝ) ht).comp_snd
        (velocityMeasure d)).const_mul (Real.exp (-s * t))
  · refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const
      ((velocityMeasure d).real Set.univ)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
    simp only [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (TauCeti.heatKernel_pos ht _).le), integral_const_mul, integral_fun_snd,
      TauCeti.integral_heatKernel (E := ℝ) ht, smul_eq_mul, mul_one]

/-! ### `KineticSolution`-style regularity, decay, and weak Dirac initial data -/

theorem diracHeatProfile_integrable_tumbling {d : ℕ} :
    ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun z : VelocitySpace d × ℝ ↦
        tumblingRate z.2 * diracHeatProfile d t x z.1 z.2)
        ((velocityMeasure d).prod volume) := by
  intro t ht x
  have : IsFiniteMeasure (velocityMeasure d) := isFiniteMeasure_velocityMeasure d
  have hm : Measurable (fun m : ℝ ↦
      tumblingRate m * (TauCeti.heatKernel t m * gaussianDensity d x)) :=
    measurable_tumblingRate.mul
      ((TauCeti.contDiff_heatKernel (E := ℝ) (k := ⊤) t).continuous.measurable.mul
        measurable_const)
  have hint_m : Integrable (fun m : ℝ ↦
      tumblingRate m * (TauCeti.heatKernel t m * gaussianDensity d x)) volume := by
    refine ((TauCeti.integrable_heatKernel (E := ℝ) ht).mul_const (gaussianDensity d x)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun m ↦ ?_)
    have hkn : 0 ≤ TauCeti.heatKernel t m * gaussianDensity d x :=
      mul_nonneg (TauCeti.heatKernel_pos ht m).le (gaussianDensity_pos d x).le
    rw [Real.norm_of_nonneg (mul_nonneg (tumblingRate_nonneg m) hkn)]
    exact mul_le_of_le_one_left hkn (tumblingRate_le_one m)
  simpa [diracHeatProfile_def] using hint_m.comp_snd (velocityMeasure d)

theorem diracHeatProfile_hasGrad_x {d : ℕ} :
    ∀ {t : ℝ}, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ),
      DifferentiableAt ℝ (fun x' ↦ diracHeatProfile d t x' v m) x := by
  intro t _ x _ m
  exact (differentiable_gaussianDensity d x).const_mul (TauCeti.heatKernel t m)

theorem diracHeatProfile_hasDeriv_t {d : ℕ} :
    ∀ {t : ℝ}, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ),
      DifferentiableAt ℝ (fun t' ↦ diracHeatProfile d t' x v m) t :=
  fun ht x _ m ↦ ((hasDerivAt_heatKernel_t ht m).mul_const (gaussianDensity d x)).differentiableAt

theorem diracHeatProfile_hasDeriv2_m {d : ℕ} :
    ∀ {t : ℝ}, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ),
      DifferentiableAt ℝ (fun m' ↦ diracHeatProfile d t x v m') m ∧
      DifferentiableAt ℝ (fun m' ↦ deriv (fun m'' ↦ diracHeatProfile d t x v m'') m') m := by
  intro t _ x v m
  refine ⟨((hasDerivAt_heatKernel_m t m).mul_const (gaussianDensity d x)).differentiableAt, ?_⟩
  have heq : (fun m' ↦ deriv (fun m'' ↦ diracHeatProfile d t x v m'') m') =
      fun m' ↦ deriv (fun m'' ↦ TauCeti.heatKernel t m'') m' * gaussianDensity d x :=
    funext fun m' ↦ by rw [deriv_diracHeatProfile_m, (hasDerivAt_heatKernel_m t m').deriv]
  rw [heq]
  exact ((hasDerivAt_deriv_heatKernel_m t m).mul_const (gaussianDensity d x)).differentiableAt

theorem diracHeatProfile_continuous_m_zero {d : ℕ} :
    ∀ {t : ℝ}, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d),
      Tendsto (fun m ↦ diracHeatProfile d t x v m) (𝓝[>] 0) (𝓝 (diracHeatProfile d t x v 0)) ∧
      Tendsto (fun m ↦ diracHeatProfile d t x v m) (𝓝[<] 0) (𝓝 (diracHeatProfile d t x v 0)) := by
  intro t _ x v
  have hc : Continuous (fun m ↦ diracHeatProfile d t x v m) :=
    (TauCeti.contDiff_heatKernel (E := ℝ) (k := ⊤) t).continuous.mul continuous_const
  exact ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

theorem diracHeatProfile_decay_m {d : ℕ} :
    ∀ {t : ℝ}, 0 < t → ∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d),
      Tendsto (fun m ↦ diracHeatProfile d t x v m) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ diracHeatProfile d t x v m) atBot (𝓝 0) := by
  intro t ht x v
  have hsq_top : Tendsto (fun m : ℝ ↦ m ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hsq_bot : Tendsto (fun m : ℝ ↦ m ^ 2) atBot atTop :=
    (hsq_top.comp tendsto_neg_atBot_atTop).congr (fun m ↦ neg_sq m)
  have hneg_inv : -(4 * t)⁻¹ < 0 := neg_lt_zero.mpr (by positivity)
  have hexp_top : Tendsto (fun m : ℝ ↦ Real.exp (-m ^ 2 / (4 * t))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (hsq_top.const_mul_atTop_of_neg hneg_inv)).congr
      (fun m ↦ by dsimp; ring_nf)
  have hexp_bot : Tendsto (fun m : ℝ ↦ Real.exp (-m ^ 2 / (4 * t))) atBot (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (hsq_bot.const_mul_atTop_of_neg hneg_inv)).congr
      (fun m ↦ by dsimp; ring_nf)
  have heq : (fun m ↦ diracHeatProfile d t x v m) =
      fun m ↦ ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * gaussianDensity d x) *
        Real.exp (-m ^ 2 / (4 * t)) :=
    funext fun m ↦ by rw [diracHeatProfile_def, heatKernel_oneDim_apply]; ring
  rw [heq]
  exact ⟨by simpa using hexp_top.const_mul _, by simpa using hexp_bot.const_mul _⟩

theorem diracHeatProfile_initial_data {d : ℕ} :
    ∀ (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (phi : ℝ → ℝ),
      Continuous phi → (∃ C, ∀ m, |phi m| ≤ C) →
      Tendsto (fun t ↦ ∫ m, phi m * diracHeatProfile d t x v m)
        (𝓝[>] 0) (𝓝 (phi 0 * gaussianDensity d x)) := by
  intro x v phi hcont ⟨C, hC⟩
  have hconv := TauCeti.tendsto_heatKernel_convolution (E := ℝ) (F := ℝ)
    hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hC y)
    (hcont.continuousAt (x := 0))
  have hprod : Tendsto (fun t : ℝ ↦ (t, (0 : ℝ))) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 0) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine ((hconv.comp hprod).mul_const (gaussianDensity d x)).congr fun t ↦ ?_
  have hconv_eq : (TauCeti.heatKernel t ⋆ phi) 0 = ∫ m : ℝ, phi m * TauCeti.heatKernel t m := by
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, zero_sub]
    rw [← integral_neg_eq_self (fun y : ℝ ↦ TauCeti.heatKernel t y * phi (-y))]
    congr 1 with y
    rw [TauCeti.heatKernel_neg, neg_neg, mul_comm]
  have hint_eq : (∫ m : ℝ, phi m * diracHeatProfile d t x v m) =
      (∫ m : ℝ, phi m * TauCeti.heatKernel t m) * gaussianDensity d x := by
    rw [← integral_mul_const]
    congr 1 with m
    rw [diracHeatProfile_def, mul_assoc]
  dsimp only [Function.comp_apply]
  rw [hint_eq, hconv_eq]

/-! ### Full `KineticTransformRegularity` witness -/

theorem diracHeatProfile_regularity {d : ℕ} {s : ℝ} (hs : 0 < s)
    (xi : EuclideanSpace ℝ (Fin d)) :
    KineticTransformRegularity s xi (diracHeatProfile d) := by
  have : IsFiniteMeasure (velocityMeasure d) := isFiniteMeasure_velocityMeasure d
  set Ghat : ℂ := physFourier (gaussianDensity d) xi
  have hGhat_norm : ‖Ghat‖ ≤ 1 := norm_physFourier_gaussianDensity_le xi
  have hpf_f : ∀ (t : ℝ) (v : VelocitySpace d) (m : ℝ),
      physFourier (fun x ↦ diracHeatProfile d t x v m) xi =
        ((TauCeti.heatKernel t m : ℝ) : ℂ) * Ghat := fun t v m ↦
    physFourier_const_mul (TauCeti.heatKernel t m) (gaussianDensity d) xi
  have hfull_t : Integrable (fun p : ℝ × (VelocitySpace d × ℝ) ↦
      Complex.exp (-(s : ℂ) * (p.1 : ℂ)) *
        physFourier (fun x ↦ diracHeatProfile d p.1 x p.2.1 p.2.2) xi)
      ((volume.restrict (Set.Ioi 0)).prod ((velocityMeasure d).prod volume)) := by
    have hm : Measurable (fun p : ℝ × (VelocitySpace d × ℝ) ↦
        Complex.exp (-(s : ℂ) * (p.1 : ℂ)) *
          physFourier (fun x ↦ diracHeatProfile d p.1 x p.2.1 p.2.2) xi) := by
      simp_rw [hpf_f]
      exact ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable).mul
        ((Complex.continuous_ofReal.measurable.comp (measurable_heatKernel_oneDim.comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).mul measurable_const)
    refine (integrable_exp_neg_mul_heatKernel (d := d) hs).mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioi)] with p (ht : 0 < p.1)
    rw [hpf_f, norm_mul, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re,
      Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (TauCeti.heatKernel_pos ht p.2.2)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGhat_norm
      (TauCeti.heatKernel_pos ht p.2.2).le) (Real.exp_pos _).le).trans_eq (by ring)
  refine
    { hB0_dom := ?_
      hf_meas := fun t _ v m ↦
        (continuous_const.mul (continuous_gaussianDensity d)).aestronglyMeasurable
      hf_hat_meas := fun v m ↦ aesm_fourier_factor_Ioi
        (measurable_heatKernel_oneDim.comp (measurable_id.prodMk measurable_const))
        xi (fun t _ ↦ hpf_f t v m)
      hf_hat_int_m := fun t ht w ↦ ?_
      hBt_dom := fun η hη ↦ ?_
      hBt_loc := fun t ht ↦ ?_
      hdt_meas := fun t ht v m _ ↦ ?_
      hdt_hat_meas := fun v m _ ↦ aesm_fourier_factor_Ioi (measurable_heatKernel_secondFactor m)
        xi (fun t ht ↦ physFourier_deriv_t ht v m xi)
      hgrad_int := fun t _ v m _ ↦ ?_
      hBm1_dom := fun η hη ↦ ?_
      hBm1_loc := fun t ht ↦ ?_
      hdm1_meas := fun t _ v m _ ↦ ?_
      hdm1_hat_meas := fun v m _ ↦ aesm_fourier_factor_Ioi
        ((measurable_const.div (measurable_const.mul measurable_id)).mul
          (measurable_heatKernel_oneDim.comp (measurable_id.prodMk measurable_const)))
        xi (fun t _ ↦ physFourier_deriv_m t v m xi)
      hBm2_dom := fun η hη ↦ ?_
      hBm2_loc := fun t ht ↦ ?_
      hdm2_meas := fun t ht v m _ ↦ ?_
      hdm2_hat_meas := fun v m _ ↦ aesm_fourier_factor_Ioi (measurable_heatKernel_secondFactor m)
        xi (fun t _ ↦ physFourier_deriv2_m t v m xi)
      hinit_off := fun x v m hm ↦ ?_
      hinit_mom := fun x v ↦ ?_
      hf_int_m := fun t ht x v ↦ ?_
      hf_int_vm := fun t ht x ↦ ((TauCeti.integrable_heatKernel (E := ℝ) ht).mul_const
        (gaussianDensity d x)).comp_snd (velocityMeasure d)
      hinit_dom := ?_
      htumb_fubini_x := fun t ht ↦ ?_
      htumb_fubini_t := ?_
      hloc_fubini_x := fun t ht v δ _ ↦ ((integrable_gaussianDensity d).mul_prod
        (TauCeti.integrable_heatKernel (E := ℝ) ht).integrableOn).congr
        (Filter.Eventually.of_forall fun p ↦ by dsimp; rw [diracHeatProfile_def, mul_comm])
      hloc_meas_m := fun t ht v ↦ ?_
      hloc_meas_t := fun v δ _ ↦ ?_
      hfull_fubini_x := fun t ht ↦ ((integrable_gaussianDensity d).mul_prod
        ((TauCeti.integrable_heatKernel (E := ℝ) ht).comp_snd (velocityMeasure d))).congr
        (Filter.Eventually.of_forall fun p ↦ by dsimp; rw [diracHeatProfile_def, mul_comm])
      hfull_fubini_t := hfull_t }
  · -- `hB0_dom`
    refine ⟨fun t x ↦ (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * gaussianDensity d x,
      fun t _ ↦ (integrable_gaussianDensity d).const_mul _, ?_, ?_, fun t ht x v m ↦ ?_⟩
    · refine IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_rpow_half hs).const_mul
        ((4 * Real.pi) ^ (-(1 : ℝ) / 2))) (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      rw [integral_const_mul, integral_gaussianDensity, mul_one,
        Real.mul_rpow (by positivity) ht.le]
      ring
    · have htop : Tendsto (fun t : ℝ ↦ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-s * t))
          atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))).const_mul _
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (Filter.eventually_atTop.mpr ⟨1, fun t ht1 ↦ ?_⟩)
        (Filter.eventually_atTop.mpr ⟨1, fun t ht1 ↦ ?_⟩)
      · exact mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x ↦ mul_nonneg
          (Real.rpow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans ht1)) _)
          (gaussianDensity_pos d x).le)
      · rw [integral_const_mul, integral_gaussianDensity, mul_one,
          Real.mul_rpow (by positivity) (zero_le_one.trans ht1)]
        have hr : t ^ (-(1 : ℝ) / 2) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one ht1 (by norm_num)
        calc Real.exp (-s * t) * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2))
            ≤ Real.exp (-s * t) * ((4 * Real.pi) ^ (-(1 : ℝ) / 2) * 1) := by gcongr
          _ = (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-s * t) := by ring
    · rw [abs_of_pos (diracHeatProfile_pos ht x v m), diracHeatProfile_def]
      refine mul_le_mul_of_nonneg_right ?_ (gaussianDensity_pos d x).le
      simpa [Module.finrank_self] using TauCeti.heatKernel_le (E := ℝ) ht m
  · -- `hf_hat_int_m`
    simp_rw [hpf_f]
    exact (Complex.ofRealCLM.integrable_comp (TauCeti.integrable_heatKernel (E := ℝ) ht)).mul_const
      Ghat
  · -- `hBt_dom`
    let C : ℝ := (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (56 / η ^ 3)
    refine ⟨fun _ x ↦ C * gaussianDensity d x,
      fun _ _ ↦ (integrable_gaussianDensity d).const_mul C,
      integrableOn_exp_neg_mul_const_gaussian hs C, fun t ht t' ht' x v m hm ↦ ?_⟩
    have ht'0 : 0 < t' := lt_trans (half_pos ht) ht'.1
    rw [deriv_diracHeatProfile_t ht'0 x v m, abs_mul, abs_mul,
      abs_of_pos (TauCeti.heatKernel_pos ht'0 m), abs_of_pos (gaussianDensity_pos d x)]
    exact mul_le_mul_of_nonneg_right (abs_second_heatKernel_le_of_abs_ge ht'0 hη hm)
      (gaussianDensity_pos d x).le
  · -- `hBt_loc`
    let C : ℝ := (4 * Real.pi * (t / 2)) ^ (-(1 : ℝ) / 2) * (3 / t)
    refine ⟨fun x ↦ C * gaussianDensity d x, (integrable_gaussianDensity d).const_mul C,
      fun t' ht' x v m _ ↦ ?_⟩
    have ht'0 : 0 < t' := lt_trans (half_pos ht) ht'.1
    rw [deriv_diracHeatProfile_t ht'0 x v m, abs_mul, abs_mul,
      abs_of_pos (TauCeti.heatKernel_pos ht'0 m), abs_of_pos (gaussianDensity_pos d x)]
    have h1 : (4 * Real.pi * t') ^ (-(1 : ℝ) / 2) ≤ (4 * Real.pi * (t / 2)) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [ht'.1, Real.pi_pos]) (by norm_num)
    have h2 : 3 / (2 * t') ≤ 3 / t := by rw [div_le_div_iff₀ (by positivity) ht]; nlinarith [ht'.1]
    exact mul_le_mul_of_nonneg_right ((abs_second_heatKernel_le_loc ht'0 m).trans
      (mul_le_mul h1 h2 (by positivity) (by positivity))) (gaussianDensity_pos d x).le
  · -- `hdt_meas`
    simp_rw [deriv_diracHeatProfile_t ht]
    exact (continuous_const.mul (continuous_gaussianDensity d)).aestronglyMeasurable
  · -- `hgrad_int`
    have hfderiv : fderiv ℝ (fun x' ↦ diracHeatProfile d t x' v m) =
        fun x' ↦ TauCeti.heatKernel t m • fderiv ℝ (gaussianDensity d) x' := funext fun x' ↦ by
      rw [show (fun y ↦ diracHeatProfile d t y v m) = TauCeti.heatKernel t m • gaussianDensity d
        from rfl, fderiv_const_smul (differentiable_gaussianDensity d x')]
    rw [hfderiv]
    exact (integrable_fderiv_gaussianDensity d).smul (TauCeti.heatKernel t m)
  · -- `hBm1_dom`
    let C : ℝ := (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (8 / η ^ 2)
    refine ⟨fun _ x ↦ C * gaussianDensity d x,
      fun _ _ ↦ (integrable_gaussianDensity d).const_mul C,
      integrableOn_exp_neg_mul_const_gaussian hs C, fun t ht x v m hm ↦ ?_⟩
    rw [deriv_diracHeatProfile_m t x v m, abs_mul, abs_mul,
      abs_of_pos (TauCeti.heatKernel_pos ht m), abs_of_pos (gaussianDensity_pos d x)]
    exact mul_le_mul_of_nonneg_right (abs_deriv_m_heatKernel_le_of_abs_ge ht hη hm)
      (gaussianDensity_pos d x).le
  · -- `hBm1_loc`
    let C : ℝ := (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (Real.sqrt t)⁻¹
    refine ⟨fun x ↦ C * gaussianDensity d x, (integrable_gaussianDensity d).const_mul C,
      fun x v m _ ↦ ?_⟩
    rw [deriv_diracHeatProfile_m t x v m, abs_mul, abs_mul,
      abs_of_pos (TauCeti.heatKernel_pos ht m), abs_of_pos (gaussianDensity_pos d x)]
    exact mul_le_mul_of_nonneg_right (abs_deriv_m_heatKernel_le_loc ht m)
      (gaussianDensity_pos d x).le
  · -- `hdm1_meas`
    simp_rw [deriv_diracHeatProfile_m]
    exact (continuous_const.mul (continuous_gaussianDensity d)).aestronglyMeasurable
  · -- `hBm2_dom`
    let C : ℝ := (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (56 / η ^ 3)
    refine ⟨fun _ x ↦ C * gaussianDensity d x,
      fun _ _ ↦ (integrable_gaussianDensity d).const_mul C,
      integrableOn_exp_neg_mul_const_gaussian hs C, fun t ht x v m hm ↦ ?_⟩
    rw [deriv2_diracHeatProfile_m t x v m, abs_mul, abs_mul,
      abs_of_pos (TauCeti.heatKernel_pos ht m), abs_of_pos (gaussianDensity_pos d x)]
    exact mul_le_mul_of_nonneg_right (abs_second_heatKernel_le_of_abs_ge ht hη hm)
      (gaussianDensity_pos d x).le
  · -- `hBm2_loc`
    let C : ℝ := (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (3 / (2 * t))
    refine ⟨fun x ↦ C * gaussianDensity d x, (integrable_gaussianDensity d).const_mul C,
      fun x v m _ ↦ ?_⟩
    rw [deriv2_diracHeatProfile_m t x v m, abs_mul, abs_mul,
      abs_of_pos (TauCeti.heatKernel_pos ht m), abs_of_pos (gaussianDensity_pos d x)]
    exact mul_le_mul_of_nonneg_right (abs_second_heatKernel_le_loc ht m)
      (gaussianDensity_pos d x).le
  · -- `hdm2_meas`
    simp_rw [deriv2_diracHeatProfile_m]
    exact (continuous_const.mul (continuous_gaussianDensity d)).aestronglyMeasurable
  · -- `hinit_off`
    let C : ℝ := (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 / m ^ 2) * gaussianDensity d x
    have htop : Tendsto (fun t : ℝ ↦ C * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      have hs0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using hs0.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦
        (diracHeatProfile_pos ht x v m).le)
      (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    rw [diracHeatProfile_def, heatKernel_oneDim_apply]
    have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
    have hexp : Real.exp (-m ^ 2 / (4 * t)) ≤ 4 * t / m ^ 2 := by
      have h1 : m ^ 2 / (4 * t) ≤ Real.exp (m ^ 2 / (4 * t)) := by
        linarith [Real.add_one_le_exp (m ^ 2 / (4 * t))]
      rw [show Real.exp (-m ^ 2 / (4 * t)) = (Real.exp (m ^ 2 / (4 * t)))⁻¹ by
        rw [← Real.exp_neg, neg_div]]
      exact (inv_anti₀ (by positivity) h1).trans_eq (inv_div _ _)
    have hrt : t ^ (-(1 : ℝ) / 2) * t = Real.sqrt t := by
      conv_lhs => rhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht, show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring, Real.sqrt_eq_rpow]
    calc (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-m ^ 2 / (4 * t)) * gaussianDensity d x
        ≤ (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (4 * t / m ^ 2) * gaussianDensity d x := by
          have := (gaussianDensity_pos d x).le; gcongr
      _ = C * Real.sqrt t := by
          dsimp [C]; rw [Real.mul_rpow (by positivity) ht.le, ← hrt]; ring
  · -- `hinit_mom`
    let M1 : ℝ := ∫ u : ℝ, |u| * TauCeti.heatKernel 1 u
    have htop : Tendsto (fun t : ℝ ↦ gaussianDensity d x * (Real.sqrt t * M1)) (𝓝[>] 0) (𝓝 0) := by
      have hs0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hs0.mul_const M1).const_mul (gaussianDensity d x)
    refine htop.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    have hscale : (∫ m : ℝ, |m| * TauCeti.heatKernel t m) = Real.sqrt t * M1 := by
      have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have heq : (fun m : ℝ ↦ |m| * TauCeti.heatKernel t m) =
          fun m : ℝ ↦ |(Real.sqrt t)⁻¹ * m| * TauCeti.heatKernel 1 ((Real.sqrt t)⁻¹ * m) :=
        funext fun m ↦ by
          rw [TauCeti.heatKernel_eq_mul_heatKernel_one_smul (E := ℝ) ht.le m, Module.finrank_self,
            pow_one, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
          ring
      rw [heq, Measure.integral_comp_inv_mul_left (fun u : ℝ ↦ |u| * TauCeti.heatKernel 1 u)
        (Real.sqrt t), abs_of_nonneg (Real.sqrt_nonneg t), smul_eq_mul]
    calc gaussianDensity d x * (Real.sqrt t * M1)
        = (∫ m : ℝ, |m| * TauCeti.heatKernel t m) * gaussianDensity d x := by rw [hscale]; ring
      _ = ∫ m : ℝ, |m| * |diracHeatProfile d t x v m| := by
          rw [← integral_mul_const]
          congr 1 with m
          rw [abs_of_pos (diracHeatProfile_pos ht x v m), diracHeatProfile_def]
          ring
  · -- `hf_int_m`
    refine ⟨(TauCeti.integrable_heatKernel (E := ℝ) ht).mul_const (gaussianDensity d x), ?_⟩
    have hm1 : Integrable (fun m : ℝ ↦ |m| * TauCeti.heatKernel t m) volume :=
      (TauCeti.integrable_norm_rpow_mul_heatKernel (E := ℝ) ht zero_le_one).congr
        (Filter.Eventually.of_forall fun m ↦ by simp [Real.norm_eq_abs])
    refine (hm1.mul_const (gaussianDensity d x)).congr (Filter.Eventually.of_forall fun m ↦ ?_)
    dsimp only; rw [abs_of_pos (diracHeatProfile_pos ht x v m), diracHeatProfile_def]; ring
  · -- `hinit_dom`
    refine ⟨gaussianDensity d, integrable_gaussianDensity d, ?_, ?_⟩
    · intro η hη
      let Cη : ℝ := (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 / η)
      refine ⟨fun x ↦ Cη * gaussianDensity d x, (integrable_gaussianDensity d).const_mul Cη,
        fun t ht x v m hm ↦ ?_⟩
      rw [abs_of_pos (diracHeatProfile_pos ht.1 x v m), diracHeatProfile_def]
      exact mul_le_mul_of_nonneg_right (heatKernel_le_of_abs_ge ht.1 hη hm)
        (gaussianDensity_pos d x).le
    · intro t ht x v δ _ _
      have hk_nn : 0 ≤ ∫ m in Set.Ioo (-δ) δ, TauCeti.heatKernel t m :=
        setIntegral_nonneg measurableSet_Ioo fun m _ ↦ (TauCeti.heatKernel_pos ht.1 m).le
      have hk_le : ∫ m in Set.Ioo (-δ) δ, TauCeti.heatKernel t m ≤ 1 :=
        (setIntegral_le_integral (TauCeti.integrable_heatKernel (E := ℝ) ht.1)
          (Filter.Eventually.of_forall fun m ↦ (TauCeti.heatKernel_pos ht.1 m).le)).trans_eq
          (TauCeti.integral_heatKernel (E := ℝ) ht.1)
      have hint_eq : (∫ m in Set.Ioo (-δ) δ, diracHeatProfile d t x v m) =
          (∫ m in Set.Ioo (-δ) δ, TauCeti.heatKernel t m) * gaussianDensity d x := by
        simp_rw [diracHeatProfile_def]; exact integral_mul_const _ _
      rw [hint_eq, abs_of_nonneg (mul_nonneg hk_nn (gaussianDensity_pos d x).le)]
      exact (mul_le_mul_of_nonneg_right hk_le (gaussianDensity_pos d x).le).trans_eq (one_mul _)
  · -- `htumb_fubini_x`
    refine integrable_cexp_inner_smul_prod ?_ xi
    have htumb : Integrable (fun z : VelocitySpace d × ℝ ↦
        tumblingRate z.2 * TauCeti.heatKernel t z.2) ((velocityMeasure d).prod volume) := by
      have hm : Measurable (fun m : ℝ ↦ tumblingRate m * TauCeti.heatKernel t m) :=
        measurable_tumblingRate.mul
          (TauCeti.contDiff_heatKernel (E := ℝ) (k := ⊤) t).continuous.measurable
      have hint_m : Integrable (fun m : ℝ ↦ tumblingRate m * TauCeti.heatKernel t m) volume := by
        refine (TauCeti.integrable_heatKernel (E := ℝ) ht).mono' hm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun m ↦ ?_)
        have hk : 0 ≤ TauCeti.heatKernel t m := (TauCeti.heatKernel_pos ht m).le
        rw [Real.norm_of_nonneg (mul_nonneg (tumblingRate_nonneg m) hk)]
        exact mul_le_of_le_one_left hk (tumblingRate_le_one m)
      exact hint_m.comp_snd (velocityMeasure d)
    exact ((integrable_gaussianDensity d).mul_prod htumb).congr
      (Filter.Eventually.of_forall fun p ↦ by dsimp; rw [diracHeatProfile_def]; ring)
  · -- `htumb_fubini_t`
    have hm : Measurable (fun p : ℝ × (VelocitySpace d × ℝ) ↦
        Complex.exp (-(s : ℂ) * (p.1 : ℂ)) *
          ((tumblingRate p.2.2 : ℂ) *
            physFourier (fun x ↦ diracHeatProfile d p.1 x p.2.1 p.2.2) xi)) := by
      simp_rw [hpf_f]
      exact ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable).mul
        ((Complex.continuous_ofReal.measurable.comp
          (measurable_tumblingRate.comp (measurable_snd.comp measurable_snd))).mul
          ((Complex.continuous_ofReal.measurable.comp (measurable_heatKernel_oneDim.comp
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).mul measurable_const))
    refine (integrable_exp_neg_mul_heatKernel (d := d) hs).mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioi)] with p (ht : 0 < p.1)
    rw [hpf_f, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal,
      Complex.neg_re, Complex.ofReal_re, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tumblingRate_nonneg p.2.2),
      abs_of_pos (TauCeti.heatKernel_pos ht p.2.2)]
    have hk := (TauCeti.heatKernel_pos ht p.2.2).le
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (tumblingRate_le_one p.2.2)
      (mul_le_mul_of_nonneg_left hGhat_norm hk) (by positivity) zero_le_one)
      (Real.exp_pos _).le).trans_eq (by ring)
  · -- `hloc_meas_m`
    have hc_hk : Continuous (fun m : ℝ ↦ TauCeti.heatKernel t m) :=
      (TauCeti.contDiff_heatKernel (E := ℝ) (k := ⊤) t).continuous
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp_rw [hpf_f]
      exact ((Complex.continuous_ofReal.comp hc_hk).mul continuous_const).aestronglyMeasurable
    · simp_rw [physFourier_deriv_t ht]
      exact ((Complex.continuous_ofReal.comp ((((continuous_pow 2).div_const _).sub
        continuous_const).mul hc_hk)).mul continuous_const).aestronglyMeasurable
    · simp_rw [physFourier_deriv_m]
      exact ((Complex.continuous_ofReal.comp
        ((continuous_neg.div_const _).mul hc_hk)).mul continuous_const).aestronglyMeasurable
    · simp_rw [physFourier_deriv2_m]
      exact ((Complex.continuous_ofReal.comp ((((continuous_pow 2).div_const _).sub
        continuous_const).mul hc_hk)).mul continuous_const).aestronglyMeasurable
  · -- `hloc_meas_t`
    refine ⟨?_, ?_⟩
    · have hm1 : Measurable (fun p : ℝ × ℝ ↦ ((TauCeti.heatKernel p.1 p.2 : ℝ) : ℂ) * Ghat) :=
        (Complex.continuous_ofReal.measurable.comp measurable_heatKernel_oneDim).mul
          measurable_const
      refine (hm1.aestronglyMeasurable (μ := (volume.restrict (Set.Ioi 0)).prod
        (volume.restrict (Set.Ioo (-δ) δ)))).integral_prod_right'.congr
        (Filter.Eventually.of_forall fun t ↦ by simp_rw [hpf_f])
    · have hm2 : Measurable (fun p : ℝ × ℝ ↦
          (((p.2 ^ 2 / (4 * p.1 ^ 2) - 1 / (2 * p.1)) *
            TauCeti.heatKernel p.1 p.2 : ℝ) : ℂ) * Ghat) :=
        (Complex.continuous_ofReal.measurable.comp
          ((((measurable_snd.pow_const 2).div
            (measurable_const.mul (measurable_fst.pow_const 2))).sub
              (measurable_const.div (measurable_const.mul measurable_fst))).mul
                measurable_heatKernel_oneDim)).mul measurable_const
      exact (hm2.aestronglyMeasurable (μ := (volume.restrict (Set.Ioi 0)).prod
        (volume.restrict (Set.Ioo (-δ) δ)))).integral_prod_right'.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
          simp_rw [physFourier_deriv_t ht]; rfl)

end

end Papers.arxiv_2501_02240
