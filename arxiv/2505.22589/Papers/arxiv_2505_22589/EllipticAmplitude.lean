module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import PaperLib.Analysis.SpecialFunctions.ImaginaryEllipticIntegral
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Imaginary-Argument Jacobi Amplitude and Shared Elliptic Pullback Tools

This module formalizes the negative-parameter, imaginary-argument Jacobi amplitude function and the
shared hyperbolic, Buscher T-duality, closed-form, and elliptic inversion identities used in
Sections 3.1 and 3.2 of Bychkov and Litvinov, *On dual regime in Yang-Baxter deformed
$\mathrm{O}(2N)$ sigma models* (`arXiv:2505.22589v2`), proved under standard Lean axioms:

1. **Imaginary-argument Jacobi amplitude**: `imaginaryJacobiAm`, oddness, hyperbolic identities
   `sinh_imaginaryJacobiAm` and `cosh_imaginaryJacobiAm`, exact derivative
   `hasDerivAt_imaginaryJacobiAm`, pendulum ODE `deriv_imaginaryJacobiAm_sq`, and Legendre-F
   inversion `imaginaryJacobiAm_legendreF_eq`.
2. **Elliptic coordinate inversion and UV limit**: `ellipticInvCoordAux`,
   `ellipticInvCoordAux_eval_and_deriv`, and `tendsto_neg_coth_mul_ellipticKParam_atBot`.
3. **Shared Buscher block and fiber identities**: `buscherTDuality_ellipticBlock`,
   `sinh_cosh_of_tanh_half`, `tanFiber_identities`, and `hForm_singleWedge_indep`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

/-! ### 1. Imaginary-Argument / Negative-Parameter Jacobi Amplitude -/

/-- Real-valued imaginary-argument Jacobi amplitude $y(m, z) = i\,\mathrm{am}(i z \mid m)$ for
$m < 1$, defined via Jacobi's imaginary and reciprocal-modulus transformations with effective
modulus $k_{\mathrm{eff}} = 1 / \sqrt{1 - m}$ and rescaled argument $u = \sqrt{1 - m}\,z$. -/
def imaginaryJacobiAm (m z : ℝ) : ℝ :=
  -Real.arsinh ((1 / √(1 - m)) *
    TauCeti.Real.jacobiSn (1 / √(1 - m)) (√(1 - m) * z) /
      TauCeti.Real.jacobiDn (1 / √(1 - m)) (√(1 - m) * z))

theorem imaginaryJacobiAm_def (m z : ℝ) :
    imaginaryJacobiAm m z =
      -Real.arsinh ((1 / √(1 - m)) *
        TauCeti.Real.jacobiSn (1 / √(1 - m)) (√(1 - m) * z) /
          TauCeti.Real.jacobiDn (1 / √(1 - m)) (√(1 - m) * z)) := by rfl

theorem imaginaryJacobiAm_apply (m z : ℝ) :
    imaginaryJacobiAm m z =
      -Real.arsinh ((1 / √(1 - m)) *
        TauCeti.Real.jacobiSn (1 / √(1 - m)) (√(1 - m) * z) /
          TauCeti.Real.jacobiDn (1 / √(1 - m)) (√(1 - m) * z)) := by rfl

private lemma kEff_sq_lt_one {m : ℝ} (hm : m < 0) : (1 / √(1 - m)) ^ 2 < 1 := by
  have h1m : 1 < 1 - m := by linarith
  rw [div_pow, one_pow, Real.sq_sqrt (by linarith), div_lt_one (by linarith)]
  exact h1m

/-- At $z = 0$, the imaginary-argument Jacobi amplitude vanishes. -/
@[simp]
theorem imaginaryJacobiAm_zero (m : ℝ) : imaginaryJacobiAm m 0 = 0 := by
  simp [imaginaryJacobiAm_apply, TauCeti.Real.jacobiSn_zero, TauCeti.Real.jacobiDn_zero]

/-- Oddness of the imaginary-argument Jacobi amplitude in $z$. -/
theorem imaginaryJacobiAm_neg (m z : ℝ) :
    imaginaryJacobiAm m (-z) = -imaginaryJacobiAm m z := by
  rw [imaginaryJacobiAm_apply, imaginaryJacobiAm_apply, mul_neg,
    TauCeti.Real.jacobiSn_neg, TauCeti.Real.jacobiDn_neg]
  have hneg : (1 / √(1 - m)) *
        -TauCeti.Real.jacobiSn (1 / √(1 - m)) (√(1 - m) * z) /
          TauCeti.Real.jacobiDn (1 / √(1 - m)) (√(1 - m) * z) =
      -((1 / √(1 - m)) *
        TauCeti.Real.jacobiSn (1 / √(1 - m)) (√(1 - m) * z) /
          TauCeti.Real.jacobiDn (1 / √(1 - m)) (√(1 - m) * z)) := by ring
  rw [hneg, Real.arsinh_neg, neg_neg]

/-- Hyperbolic sine of `imaginaryJacobiAm m z`. -/
theorem sinh_imaginaryJacobiAm (m z : ℝ) :
    Real.sinh (imaginaryJacobiAm m z) =
      -((1 / √(1 - m)) *
        TauCeti.Real.jacobiSn (1 / √(1 - m)) (√(1 - m) * z) /
          TauCeti.Real.jacobiDn (1 / √(1 - m)) (√(1 - m) * z)) := by
  rw [imaginaryJacobiAm_apply, Real.sinh_neg, Real.sinh_arsinh]

/-- Hyperbolic cosine of `imaginaryJacobiAm m z` for $m < 0$. -/
theorem cosh_imaginaryJacobiAm {m : ℝ} (hm : m < 0) (z : ℝ) :
    Real.cosh (imaginaryJacobiAm m z) =
      1 / TauCeti.Real.jacobiDn (1 / √(1 - m)) (√(1 - m) * z) := by
  set k := 1 / √(1 - m)
  set u := √(1 - m) * z
  have hk : k ^ 2 < 1 := kEff_sq_lt_one hm
  have hdn_pos : 0 < TauCeti.Real.jacobiDn k u := TauCeti.Real.jacobiDn_pos hk u
  have hdn_sq := TauCeti.Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
  rw [imaginaryJacobiAm_apply, Real.cosh_neg, Real.cosh_arsinh]
  have hrad : 1 + (k * TauCeti.Real.jacobiSn k u / TauCeti.Real.jacobiDn k u) ^ 2 =
      (1 / TauCeti.Real.jacobiDn k u) ^ 2 := by
    field_simp [hdn_pos.ne']
    linarith [hdn_sq]
  rw [hrad, Real.sqrt_sq (by positivity)]

/-- Exact $z$-derivative of `imaginaryJacobiAm m` for $m < 0$. -/
theorem hasDerivAt_imaginaryJacobiAm {m : ℝ} (hm : m < 0) (z : ℝ) :
    HasDerivAt (imaginaryJacobiAm m)
      (-TauCeti.Real.jacobiCn (1 / √(1 - m)) (√(1 - m) * z) /
        TauCeti.Real.jacobiDn (1 / √(1 - m)) (√(1 - m) * z)) z := by
  set k := 1 / √(1 - m)
  set u := √(1 - m) * z
  have h1m : 0 < 1 - m := by linarith
  have hsqrt_pos : 0 < √(1 - m) := Real.sqrt_pos.mpr h1m
  have hk : k ^ 2 < 1 := kEff_sq_lt_one hm
  have hdn_pos : 0 < TauCeti.Real.jacobiDn k u := TauCeti.Real.jacobiDn_pos hk u
  have hdn_sq := TauCeti.Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
  have hu : HasDerivAt (fun s : ℝ ↦ √(1 - m) * s) (√(1 - m)) z := by
    simpa using (hasDerivAt_id z).const_mul (√(1 - m))
  have hsn : HasDerivAt (fun s : ℝ ↦ TauCeti.Real.jacobiSn k (√(1 - m) * s))
      ((TauCeti.Real.jacobiCn k u * TauCeti.Real.jacobiDn k u) * √(1 - m)) z :=
    (TauCeti.Real.hasDerivAt_jacobiSn hk u).comp z hu
  have hdn : HasDerivAt (fun s : ℝ ↦ TauCeti.Real.jacobiDn k (√(1 - m) * s))
      ((-k ^ 2 * TauCeti.Real.jacobiSn k u * TauCeti.Real.jacobiCn k u) * √(1 - m)) z :=
    (TauCeti.Real.hasDerivAt_jacobiDn hk u).comp z hu
  have hnum := hsn.const_mul k
  have hquot := hnum.div hdn hdn_pos.ne'
  have hrad : √(1 + (k * TauCeti.Real.jacobiSn k u / TauCeti.Real.jacobiDn k u) ^ 2) =
      1 / TauCeti.Real.jacobiDn k u := by
    have h1 : 1 + (k * TauCeti.Real.jacobiSn k u / TauCeti.Real.jacobiDn k u) ^ 2 =
        (1 / TauCeti.Real.jacobiDn k u) ^ 2 := by
      field_simp [hdn_pos.ne']
      linarith [hdn_sq]
    rw [h1, Real.sqrt_sq (by positivity)]
  have harsinh := hquot.arsinh.neg
  have hfun : (-fun s : ℝ ↦ Real.arsinh (((fun y ↦ k * TauCeti.Real.jacobiSn k (√(1 - m) * y)) /
      fun s ↦ TauCeti.Real.jacobiDn k (√(1 - m) * s)) s)) = imaginaryJacobiAm m := by
    ext s; rfl
  rw [hfun] at harsinh
  refine harsinh.congr_deriv ?_
  change -((√(1 + (k * TauCeti.Real.jacobiSn k u / TauCeti.Real.jacobiDn k u) ^ 2))⁻¹ •
      ((k * (TauCeti.Real.jacobiCn k u * TauCeti.Real.jacobiDn k u * √(1 - m)) *
          TauCeti.Real.jacobiDn k u -
        k * TauCeti.Real.jacobiSn k u *
          (-k ^ 2 * TauCeti.Real.jacobiSn k u * TauCeti.Real.jacobiCn k u * √(1 - m))) /
        TauCeti.Real.jacobiDn k u ^ 2)) =
    -TauCeti.Real.jacobiCn k u / TauCeti.Real.jacobiDn k u
  rw [hrad]
  simp only [smul_eq_mul, one_div, inv_inv]
  have hk_mul : k * √(1 - m) = 1 := by
    dsimp only [k]
    field_simp [hsqrt_pos.ne']
  have hne_dn : TauCeti.Real.jacobiDn k u ≠ 0 := hdn_pos.ne'
  calc
    -(TauCeti.Real.jacobiDn k u *
        ((k * (TauCeti.Real.jacobiCn k u * TauCeti.Real.jacobiDn k u * √(1 - m)) *
            TauCeti.Real.jacobiDn k u -
          k * TauCeti.Real.jacobiSn k u *
            (-k ^ 2 * TauCeti.Real.jacobiSn k u * TauCeti.Real.jacobiCn k u * √(1 - m))) /
        TauCeti.Real.jacobiDn k u ^ 2)) =
      -(TauCeti.Real.jacobiCn k u * (k * √(1 - m)) *
        (TauCeti.Real.jacobiDn k u ^ 2 + k ^ 2 * TauCeti.Real.jacobiSn k u ^ 2) /
          TauCeti.Real.jacobiDn k u) := by
      field_simp [hne_dn]; ring
    _ = -TauCeti.Real.jacobiCn k u / TauCeti.Real.jacobiDn k u := by
      rw [hk_mul, hdn_sq]; ring

/-- Inverted-pendulum differential equation $(dy / dz)^2 = 1 + m \sinh^2 y$ satisfied by
`imaginaryJacobiAm m z` for all $m < 0$. -/
theorem deriv_imaginaryJacobiAm_sq {m : ℝ} (hm : m < 0) (z : ℝ) :
    deriv (imaginaryJacobiAm m) z ^ 2 = 1 + m * Real.sinh (imaginaryJacobiAm m z) ^ 2 := by
  rw [(hasDerivAt_imaginaryJacobiAm hm z).deriv, sinh_imaginaryJacobiAm]
  generalize hk_def : 1 / √(1 - m) = k
  set u := √(1 - m) * z
  have hk : k ^ 2 < 1 := hk_def ▸ kEff_sq_lt_one hm
  have hdn_pos : 0 < TauCeti.Real.jacobiDn k u := TauCeti.Real.jacobiDn_pos hk u
  have hsc := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k u
  have hdn_sq := TauCeti.Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u
  have hm_eq : m * k ^ 2 = k ^ 2 - 1 := by
    rw [← hk_def]
    have h1m : 0 < 1 - m := by linarith
    field_simp [h1m.ne']
    rw [Real.sq_sqrt h1m.le]
    ring
  have hcn2 : TauCeti.Real.jacobiCn k u ^ 2 = 1 - TauCeti.Real.jacobiSn k u ^ 2 := by
    linarith [hsc]
  have hdn2 : TauCeti.Real.jacobiDn k u ^ 2 = 1 - k ^ 2 * TauCeti.Real.jacobiSn k u ^ 2 := by
    linarith [hdn_sq]
  field_simp [hdn_pos.ne']
  rw [hcn2, hdn2]
  linear_combination -TauCeti.Real.jacobiSn k u ^ 2 * hm_eq

/-- Inversion formula expressing $y$ as `imaginaryJacobiAm m` applied to a scaled Legendre
incomplete elliptic integral of the first kind when $|\tanh y| < 1 / \sqrt{1 - m}$. -/
theorem imaginaryJacobiAm_legendreF_eq {m y : ℝ} (hm : m < 0)
    (hy : |Real.tanh y| < 1 / √(1 - m)) :
    imaginaryJacobiAm m ((1 / √(1 - m)) *
      TauCeti.Real.legendreF (-Real.arcsin (Real.tanh y / (1 / √(1 - m)))) (1 / √(1 - m))) = y := by
  set k := 1 / √(1 - m)
  set φ := -Real.arcsin (Real.tanh y / k)
  set u := TauCeti.Real.legendreF φ k
  have hk_pos : 0 < k := div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
  have hk : k ^ 2 < 1 := kEff_sq_lt_one hm
  have h1m : 0 < 1 - m := by linarith
  have hk_mul : √(1 - m) * k = 1 := by
    dsimp only [k]
    field_simp [(Real.sqrt_pos.mpr h1m).ne']
  have harg_le : |Real.tanh y / k| ≤ 1 := by
    rw [abs_div, abs_of_pos hk_pos, div_le_one hk_pos]
    exact hy.le
  have hsin_φ : Real.sin φ = -(Real.tanh y / k) := by
    dsimp only [φ]
    rw [Real.sin_neg, Real.sin_arcsin (abs_le.mp harg_le).1 (abs_le.mp harg_le).2]
  have hu_eq : √(1 - m) * (k * u) = u := by rw [← mul_assoc, hk_mul, one_mul]
  have hsn_eq : TauCeti.Real.jacobiSn k u = -(Real.tanh y / k) := by
    rw [TauCeti.Real.jacobiSn_def, TauCeti.Real.jacobiAm_legendreF hk φ, hsin_φ]
  have hch_pos : 0 < Real.cosh y := Real.cosh_pos y
  have hdn_eq : TauCeti.Real.jacobiDn k u = (Real.cosh y)⁻¹ := by
    rw [TauCeti.Real.jacobiDn_def, hsn_eq]
    have hsq : 1 - k ^ 2 * (-(Real.tanh y / k)) ^ 2 = (Real.cosh y)⁻¹ ^ 2 := by
      have h1 : 1 - Real.tanh y ^ 2 = 1 / Real.cosh y ^ 2 := Real.one_sub_tanh_sq y
      field_simp [hk_pos.ne', hch_pos.ne'] at h1 ⊢
      linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [imaginaryJacobiAm_apply, hu_eq, hsn_eq, hdn_eq]
  have harg_eq : k * -(Real.tanh y / k) / (Real.cosh y)⁻¹ = -Real.sinh y := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hk_pos.ne', hch_pos.ne']
  rw [harg_eq, Real.arsinh_neg, Real.arsinh_sinh, neg_neg]

/-- Derivative identity for the inverse elliptic coordinate map built from
`TauCeti.Real.legendreF`. -/
theorem hasDerivAt_ellipticInvCoord {m K : ℝ} (hm : m < 0) (hK : K ≠ 0)
    {y : ℝ → ℝ} {y' s₀ : ℝ} (hy_ev : ∀ᶠ s in 𝓝 s₀, |Real.tanh (y s)| < 1 / √(1 - m))
    (hy_deriv : HasDerivAt y y' s₀)
    (hode_pos : 1 + m * Real.sinh (y s₀) ^ 2 ≠ 0) :
    let k := 1 / √(1 - m)
    let x2 := fun s ↦ Real.pi / (2 * K) *
      (k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh (y s) / k)) k)
    (∃ dx2 : ℝ, HasDerivAt x2 dx2 s₀ ∧
      (2 * K / Real.pi * dx2) ^ 2 = y' ^ 2 / (1 + m * Real.sinh (y s₀) ^ 2)) := by
  intro k x2
  set z₀ := k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh (y s₀) / k)) k
  have hk_pos : 0 < k := div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
  have hk : k ^ 2 < 1 := kEff_sq_lt_one hm
  have hy_bd : |Real.tanh (y s₀)| < k := hy_ev.self_of_nhds
  have harg_bd : |Real.tanh (y s₀) / k| < 1 := by
    rw [abs_div, abs_of_pos hk_pos, div_lt_one hk_pos]
    exact hy_bd
  have hne_neg1 : Real.tanh (y s₀) / k ≠ -1 := fun h ↦ by
    have : |(-1 : ℝ)| < 1 := h ▸ harg_bd
    norm_num at this
  have hne_pos1 : Real.tanh (y s₀) / k ≠ 1 := fun h ↦ by
    have : |(1 : ℝ)| < 1 := h ▸ harg_bd
    norm_num at this
  have h_tanh : HasDerivAt (fun s ↦ Real.tanh (y s)) ((1 / Real.cosh (y s₀) ^ 2) * y') s₀ :=
    (Real.hasDerivAt_tanh (y s₀)).comp s₀ hy_deriv
  have h_arg : HasDerivAt (fun s ↦ Real.tanh (y s) / k)
      ((1 / Real.cosh (y s₀) ^ 2) * y' / k) s₀ := h_tanh.div_const k
  have h_arcsin := ((Real.hasDerivAt_arcsin hne_neg1 hne_pos1).comp s₀ h_arg).neg
  have h_leg := (TauCeti.Real.hasDerivAt_legendreF hk _).comp s₀ h_arcsin
  have h_x2 : HasDerivAt x2 _ s₀ := (h_leg.const_mul k).const_mul (Real.pi / (2 * K))
  refine ⟨_, h_x2, ?_⟩
  set dx2 := Real.pi / (2 * K) * (k *
    ((1 - k ^ 2 * Real.sin ((-Real.arcsin ∘ fun s ↦ Real.tanh (y s) / k) s₀) ^ 2) ^ (-1 / 2 : ℝ) *
      -(1 / √(1 - (Real.tanh (y s₀) / k) ^ 2) * ((1 / Real.cosh (y s₀) ^ 2) * y' / k))))
  have hz_deriv : HasDerivAt (fun s ↦ 2 * K / Real.pi * x2 s) (2 * K / Real.pi * dx2) s₀ :=
    h_x2.const_mul (2 * K / Real.pi)
  have hz₀_eq : 2 * K / Real.pi * x2 s₀ = z₀ := by
    dsimp only [x2, z₀]
    field_simp [hK, Real.pi_ne_zero]
  have him_raw := hasDerivAt_imaginaryJacobiAm hm z₀
  have him_at : HasDerivAt (imaginaryJacobiAm m) (deriv (imaginaryJacobiAm m) z₀)
      (2 * K / Real.pi * x2 s₀) := by
    rw [hz₀_eq, him_raw.deriv]
    exact him_raw
  have hcomp_raw := HasDerivAt.comp s₀ him_at hz_deriv
  have hcomp : HasDerivAt (fun s ↦ imaginaryJacobiAm m (2 * K / Real.pi * x2 s))
      (deriv (imaginaryJacobiAm m) z₀ * (2 * K / Real.pi * dx2)) s₀ := hcomp_raw
  have hev_id : (fun s ↦ imaginaryJacobiAm m (2 * K / Real.pi * x2 s)) =ᶠ[𝓝 s₀] y := by
    filter_upwards [hy_ev] with s hs
    have hzx : 2 * K / Real.pi * x2 s =
        k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh (y s) / k)) k := by
      dsimp only [x2]
      field_simp [hK, Real.pi_ne_zero]
    rw [hzx]
    exact imaginaryJacobiAm_legendreF_eq hm hs
  have hy_eq : deriv (imaginaryJacobiAm m) z₀ * (2 * K / Real.pi * dx2) = y' :=
    (hcomp.congr_of_eventuallyEq hev_id.symm).unique hy_deriv
  have him_z₀ : imaginaryJacobiAm m z₀ = y s₀ := imaginaryJacobiAm_legendreF_eq hm hy_bd
  have hode := deriv_imaginaryJacobiAm_sq hm z₀
  rw [him_z₀] at hode
  calc
    (2 * K / Real.pi * dx2) ^ 2 =
      (deriv (imaginaryJacobiAm m) z₀ * (2 * K / Real.pi * dx2)) ^ 2 /
        deriv (imaginaryJacobiAm m) z₀ ^ 2 := by
      have hdne : deriv (imaginaryJacobiAm m) z₀ ≠ 0 := fun h ↦ by
        rw [h, sq, zero_mul] at hode
        exact hode_pos hode.symm
      field_simp [hdne]
    _ = y' ^ 2 / (1 + m * Real.sinh (y s₀) ^ 2) := by rw [hy_eq, hode]

/-! ### 2. Hyperbolic, Buscher Block, and Coordinate-Pullback Helpers -/

private lemma sinh_two_mul_arsinh (w : ℝ) :
    Real.sinh (2 * Real.arsinh w) = 2 * w * √(1 + w ^ 2) := by
  rw [Real.sinh_two_mul, Real.sinh_arsinh, Real.cosh_arsinh]

private lemma cosh_two_mul_arsinh (w : ℝ) :
    Real.cosh (2 * Real.arsinh w) = 1 + 2 * w ^ 2 := by
  rw [Real.cosh_two_mul, Real.cosh_arsinh, Real.sinh_arsinh, Real.sq_sqrt (by positivity)]
  ring

private lemma sqrt_one_sub_neg_inv_sinh_sq {τ : ℝ} (hτ : τ < 0) :
    √(1 - -1 / Real.sinh τ ^ 2) = -Real.cosh τ / Real.sinh τ := by
  have hsh : Real.sinh τ < 0 := Real.sinh_neg_iff.mpr hτ
  have h1m : 1 - (-1 / Real.sinh τ ^ 2) = (-Real.cosh τ / Real.sinh τ) ^ 2 := by
    have hsq := Real.cosh_sq_sub_sinh_sq τ
    field_simp [hsh.ne]
    linarith [hsq]
  rw [h1m, Real.sqrt_sq (div_nonneg_of_nonpos (by linarith [Real.cosh_pos τ]) hsh.le)]

private lemma kEff_neg_inv_sinh_sq {τ : ℝ} (hτ : τ < 0) :
    1 / √(1 - -1 / Real.sinh τ ^ 2) = -Real.tanh τ := by
  rw [sqrt_one_sub_neg_inv_sinh_sq hτ, Real.tanh_eq_sinh_div_cosh]
  have hsh : Real.sinh τ ≠ 0 := (Real.sinh_neg_iff.mpr hτ).ne
  have hch : Real.cosh τ ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hsh, hch]

/-- Half-angle hyperbolic parameterization: if $\tanh(F / 2) = \sigma$ with $\sigma^2 \neq 1$, then
$\sinh F = 2\sigma / (1 - \sigma^2)$ and $\cosh F = (1 + \sigma^2) / (1 - \sigma^2)$. -/
theorem sinh_cosh_of_tanh_half {F σ : ℝ} (hσ : Real.tanh (F / 2) = σ) (hσ1 : σ ^ 2 ≠ 1) :
    Real.sinh F = 2 * σ / (1 - σ ^ 2) ∧ Real.cosh F = (1 + σ ^ 2) / (1 - σ ^ 2) := by
  set u := F / 2
  have hch_ne : Real.cosh u ≠ 0 := (Real.cosh_pos _).ne'
  have hne : 1 - σ ^ 2 ≠ 0 := fun h ↦ hσ1 (by linarith)
  have h1m : 1 - σ ^ 2 = 1 / Real.cosh u ^ 2 := by
    rw [← hσ]
    exact Real.one_sub_tanh_sq u
  have hch2 : Real.cosh u ^ 2 = 1 / (1 - σ ^ 2) := by
    field_simp [hne, hch_ne] at h1m ⊢
    linarith
  have hsh_half : Real.sinh u = σ * Real.cosh u := by
    have ht : Real.tanh u = σ := hσ
    rw [Real.tanh_eq_sinh_div_cosh] at ht
    field_simp [hch_ne] at ht
    exact ht.trans (mul_comm _ _)
  have hF : F = 2 * u := by dsimp only [u]; ring
  refine ⟨?_, ?_⟩
  · rw [hF, Real.sinh_two_mul, hsh_half]
    calc
      2 * (σ * Real.cosh u) * Real.cosh u = 2 * σ * Real.cosh u ^ 2 := by ring
      _ = 2 * σ / (1 - σ ^ 2) := by rw [hch2]; ring
  · rw [hF, Real.cosh_two_mul, hsh_half, mul_pow, hch2]
    field_simp [hne]

private lemma sinh_of_artanh_diff {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    Real.sinh (2 * Real.artanh a - Real.artanh b) =
      (2 * a - (1 + a ^ 2) * b) / ((1 - a ^ 2) * √(1 - b ^ 2)) := by
  have ha' : a ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp ha
  have hb' : b ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hb
  have ha1 : 1 - a ^ 2 ≠ 0 := by nlinarith [ha'.1, ha'.2]
  have hb1 : 1 - b ^ 2 ≠ 0 := by nlinarith [hb'.1, hb'.2]
  have hsq_a : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith [ha'.1, ha'.2])
  rw [Real.sinh_sub, Real.sinh_two_mul, Real.cosh_two_mul, Real.sinh_artanh ha',
    Real.cosh_artanh ha', Real.sinh_artanh hb', Real.cosh_artanh hb']
  have hsb : √(1 - b ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by nlinarith [hb'.1, hb'.2])
  have hsa : √(1 - a ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by nlinarith [ha'.1, hb'.2, ha'.2])
  field_simp [hsa, hsb, ha1, hb1]
  rw [hsq_a]

private lemma pendulum_ode_rhs_eq {κ S : ℝ} (hκ0 : κ ≠ 0) (hκ1 : |κ| < 1)
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) :
    let y := 2 * Real.artanh (κ * S) - Real.artanh κ
    let m := -(1 - κ ^ 2) / κ ^ 2
    1 + m * Real.sinh y ^ 2 =
      4 * S * (1 - S) * (1 - κ ^ 2 * S) / (1 - κ ^ 2 * S ^ 2) ^ 2 := by
  intro y m
  have hκ_lt := abs_lt.mp hκ1
  have hκS_abs : |κ * S| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hκS_lt := abs_lt.mp hκS_abs
  have hsh := sinh_of_artanh_diff hκS_abs hκ1
  dsimp only [y, m] at hsh ⊢
  rw [hsh]
  have h1κ : 1 - κ ^ 2 ≠ 0 := by nlinarith [hκ_lt.1, hκ_lt.2]
  have h1κS : 1 - κ ^ 2 * S ^ 2 ≠ 0 := by nlinarith [hκS_lt.1, hκS_lt.2]
  have hden : (1 - κ ^ 2 * S ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1κS
  have hsq_κ : √(1 - κ ^ 2) ^ 2 = 1 - κ ^ 2 := Real.sq_sqrt (by nlinarith [hκ_lt.1, hκ_lt.2])
  rw [div_pow, mul_pow, mul_pow, hsq_κ]
  field_simp [hκ0, h1κ, hden]
  ring

private lemma y_abs_tanh_lt_of_artanh {κ S : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hS0 : 0 < S) (hS1 : S < 1) :
    |Real.tanh (2 * Real.artanh (κ * S) - Real.artanh κ)| < κ := by
  have hκ_mem : κ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hκ1⟩
  have hκS_mem : κ * S ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hpos_art : 0 < Real.artanh (κ * S) := Real.artanh_pos ⟨by nlinarith, by nlinarith⟩
  have hlt_art : Real.artanh (κ * S) < Real.artanh κ :=
    Real.artanh_lt_artanh (by linarith [hκS_mem.1]) hκ1 (by nlinarith)
  have hy_bd : |2 * Real.artanh (κ * S) - Real.artanh κ| < Real.artanh κ := by
    rw [abs_lt]
    constructor <;> linarith
  have htanh_bd : Real.tanh (-Real.artanh κ) <
        Real.tanh (2 * Real.artanh (κ * S) - Real.artanh κ) ∧
      Real.tanh (2 * Real.artanh (κ * S) - Real.artanh κ) < Real.tanh (Real.artanh κ) :=
    ⟨Real.tanh_strictMono (abs_lt.mp hy_bd).1, Real.tanh_strictMono (abs_lt.mp hy_bd).2⟩
  rw [Real.tanh_neg, Real.tanh_artanh hκ_mem] at htanh_bd
  exact abs_lt.mpr htanh_bd

/-- Auxiliary elliptic inversion coordinate $x_2(\tau, S)$ mapping $S \in (0, 1)$ to the elliptic
angle via `TauCeti.Real.legendreF`. -/
def ellipticInvCoordAux (τ S : ℝ) : ℝ :=
  let m := -1 / Real.sinh τ ^ 2
  let k := 1 / √(1 - m)
  let y := τ - 2 * Real.artanh (Real.tanh τ * S)
  Real.pi / (2 * TauCeti.Real.ellipticKParam m) *
    (k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh y / k)) k)

theorem ellipticInvCoordAux_def (τ S : ℝ) :
    ellipticInvCoordAux τ S =
      let m := -1 / Real.sinh τ ^ 2
      let k := 1 / √(1 - m)
      let y := τ - 2 * Real.artanh (Real.tanh τ * S)
      Real.pi / (2 * TauCeti.Real.ellipticKParam m) *
        (k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh y / k)) k) := by rfl

@[simp]
theorem ellipticInvCoordAux_apply (τ S : ℝ) :
    ellipticInvCoordAux τ S =
      let m := -1 / Real.sinh τ ^ 2
      let k := 1 / √(1 - m)
      let y := τ - 2 * Real.artanh (Real.tanh τ * S)
      Real.pi / (2 * TauCeti.Real.ellipticKParam m) *
        (k * TauCeti.Real.legendreF (-Real.arcsin (Real.tanh y / k)) k) := by rfl

/-- Evaluation and quadratic differential identity for `ellipticInvCoordAux τ` when $\tau < 0$
and $0 < S_0 < 1$. -/
theorem ellipticInvCoordAux_eval_and_deriv {τ S₀ : ℝ} (hτ : τ < 0)
    (hS0 : 0 < S₀) (hS1 : S₀ < 1) :
    let m := -1 / Real.sinh τ ^ 2
    let K := TauCeti.Real.ellipticKParam m
    let φ := -(2 * K / Real.pi) ^ 2 * (Real.cosh τ / Real.sinh τ)
    let κ := -Real.tanh τ
    (-τ + imaginaryJacobiAm m (2 * K * ellipticInvCoordAux τ S₀ / Real.pi) =
        2 * Real.artanh (κ * S₀) ∧
      ∃ g' : ℝ, HasDerivAt (ellipticInvCoordAux τ) g' S₀ ∧
        φ * g' ^ 2 = κ / (S₀ * (1 - S₀) * (1 - κ ^ 2 * S₀))) := by
  intro m K φ κ
  have hsh : Real.sinh τ < 0 := Real.sinh_neg_iff.mpr hτ
  have hm : m < 0 := by
    dsimp only [m]; rw [neg_div, neg_lt_zero]
    exact div_pos one_pos (sq_pos_of_ne_zero hsh.ne)
  have hK_pos : 0 < K := TauCeti.Real.ellipticKParam_pos (hm.trans zero_lt_one)
  have hk_eq : 1 / √(1 - m) = κ := kEff_neg_inv_sinh_sq hτ
  have hκ_pos : 0 < κ := by dsimp only [κ]; rw [neg_pos, Real.tanh_neg_iff]; exact hτ
  have hκ_lt : κ < 1 := by dsimp only [κ]; linarith [Real.neg_one_lt_tanh τ]
  have hκ_abs : |κ| < 1 := abs_lt.mpr ⟨by linarith, hκ_lt⟩
  have hκS_abs : |κ * S₀| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hκS_mem : κ * S₀ ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hκS_abs
  have h_art_τ : -Real.artanh κ = τ := by
    dsimp only [κ]; rw [Real.artanh_neg_eq_neg_artanh, neg_neg, Real.artanh_tanh]
  let yFun : ℝ → ℝ := fun S ↦ 2 * Real.artanh (κ * S) - Real.artanh κ
  have hyFun_eq : ∀ S, τ - 2 * Real.artanh (Real.tanh τ * S) = yFun S := fun S ↦ by
    have htanh : Real.tanh τ = -κ := by dsimp only [κ]; ring
    rw [htanh, neg_mul, Real.artanh_neg_eq_neg_artanh, ← h_art_τ]
    dsimp only [yFun]; ring
  have hS_ev : ∀ᶠ S in 𝓝 S₀, 0 < S ∧ S < 1 := isOpen_Ioo.mem_nhds ⟨hS0, hS1⟩
  have hy_ev : ∀ᶠ S in 𝓝 S₀, |Real.tanh (yFun S)| < 1 / √(1 - m) := by
    filter_upwards [hS_ev] with S hS
    rw [hk_eq]
    exact y_abs_tanh_lt_of_artanh hκ_pos hκ_lt hS.1 hS.2
  have hy_deriv : HasDerivAt yFun (2 * ((1 - (κ * S₀) ^ 2)⁻¹ * κ)) S₀ := by
    have hd_mul : HasDerivAt (fun S : ℝ ↦ κ * S) κ S₀ := by
      simpa using (hasDerivAt_id S₀).const_mul κ
    simpa [yFun] using ((hd_mul.artanh hκS_mem).const_mul 2).sub_const (Real.artanh κ)
  have hm_κ : m = -(1 - κ ^ 2) / κ ^ 2 := by
    dsimp only [m, κ]; rw [neg_sq, Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh τ ≠ 0 := (Real.cosh_pos _).ne'
    have hsq := Real.cosh_sq_sub_sinh_sq τ
    field_simp [hsh.ne, hch]; linarith [hsq]
  have hy_ode : 1 + m * Real.sinh (yFun S₀) ^ 2 =
      4 * S₀ * (1 - S₀) * (1 - κ ^ 2 * S₀) / (1 - κ ^ 2 * S₀ ^ 2) ^ 2 := by
    rw [hm_κ]
    exact pendulum_ode_rhs_eq hκ_pos.ne' hκ_abs hS0.le hS1.le
  have h1S : 0 < 1 - S₀ := by linarith
  have h1κS : 0 < 1 - κ ^ 2 * S₀ := by nlinarith
  have h1κS2 : 1 - κ ^ 2 * S₀ ^ 2 ≠ 0 := by nlinarith [hκS_mem.1, hκS_mem.2]
  have hode_pos : 1 + m * Real.sinh (yFun S₀) ^ 2 ≠ 0 := by
    rw [hy_ode]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hS0.ne') h1S.ne')
      h1κS.ne') (pow_ne_zero 2 h1κS2)
  obtain ⟨g', hg', hg'_sq⟩ :=
    hasDerivAt_ellipticInvCoord hm hK_pos.ne' hy_ev hy_deriv hode_pos
  have hfun_eq : (fun S ↦ Real.pi / (2 * K) *
      ((1 / √(1 - m)) * TauCeti.Real.legendreF
        (-Real.arcsin (Real.tanh (yFun S) / (1 / √(1 - m)))) (1 / √(1 - m)))) =
      ellipticInvCoordAux τ := by
    ext S; simp only [ellipticInvCoordAux_apply, hyFun_eq, m, K]
  refine ⟨?_, g', hfun_eq ▸ hg', ?_⟩
  · have hz_eq : 2 * K * ellipticInvCoordAux τ S₀ / Real.pi =
        (1 / √(1 - m)) * TauCeti.Real.legendreF
          (-Real.arcsin (Real.tanh (yFun S₀) / (1 / √(1 - m)))) (1 / √(1 - m)) := by
      rw [← congr_fun hfun_eq S₀]
      field_simp [hK_pos.ne', Real.pi_ne_zero]
    rw [hz_eq, imaginaryJacobiAm_legendreF_eq hm hy_ev.self_of_nhds]
    dsimp only [yFun]
    linarith [h_art_τ]
  · have hcoth : -(Real.cosh τ / Real.sinh τ) = 1 / κ := by
      dsimp only [κ]; rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hsh.ne]
    have hφ_eq : φ = (2 * K / Real.pi) ^ 2 * (1 / κ) := by
      dsimp only [φ]
      linear_combination (2 * K / Real.pi) ^ 2 * hcoth
    rw [hφ_eq, mul_assoc, mul_comm (1 / κ), ← mul_assoc, ← mul_pow, hg'_sq, hy_ode]
    field_simp [hκ_pos.ne', hS0.ne', h1S.ne', h1κS.ne', h1κS2]
    ring

/-- Closed-form Buscher T-duality evaluation on a symmetric/antisymmetric $2 \times 2$ elliptic
block `(j₀, i₀)` with vanishing $B$-field column along the dualized direction `i₀`. -/
theorem buscherTDuality_ellipticBlock {n : ℕ} {j₀ i₀ : Fin n} (hji_ne : j₀ ≠ i₀)
    {F x₁ : ℝ} {G B : Matrix (Fin n) (Fin n) ℂ}
    (hshF : Real.sinh F ≠ 0) (hden : Real.cosh F + Real.cosh x₁ ≠ 0)
    (hjj : G j₀ j₀ = (Real.cosh F / Real.sinh F : ℂ) - (Real.cosh x₁ : ℂ) / (Real.sinh F : ℂ))
    (hji : G j₀ i₀ = -(Complex.I * (Real.sinh x₁ : ℂ) / (Real.sinh F : ℂ)))
    (hii : G i₀ i₀ = (Real.cosh F / Real.sinh F : ℂ) + (Real.cosh x₁ : ℂ) / (Real.sinh F : ℂ))
    (hG_col : ∀ mu, mu ≠ j₀ → mu ≠ i₀ → G mu i₀ = 0)
    (hB_col : ∀ mu, B mu i₀ = 0) (mu nu : Fin n) :
    buscherMetric i₀ G B mu nu =
        (if (mu = j₀ ∧ nu = j₀) ∨ (mu = i₀ ∧ nu = i₀) then
          (Real.sinh F / (Real.cosh F + Real.cosh x₁) : ℂ)
        else if mu = i₀ ∨ nu = i₀ then 0
        else G mu nu) ∧
      buscherBField i₀ G B mu nu =
        (if mu = j₀ ∧ nu = i₀ then
          Complex.I * (Real.sinh x₁ / (Real.cosh F + Real.cosh x₁) : ℂ)
        else if mu = i₀ ∧ nu = j₀ then
          -(Complex.I * (Real.sinh x₁ / (Real.cosh F + Real.cosh x₁) : ℂ))
        else if mu = i₀ ∨ nu = i₀ then 0
        else B mu nu) := by
  have hshF_c : (Real.sinh F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hshF
  have hden_c : (Real.cosh F : ℂ) + (Real.cosh x₁ : ℂ) ≠ 0 := by exact_mod_cast hden
  have hsqF : (Real.cosh F : ℂ) ^ 2 - (Real.sinh F : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq F
  have hsq1 : (Real.cosh x₁ : ℂ) ^ 2 - (Real.sinh x₁ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq x₁
  have hii' : G i₀ i₀ = ((Real.cosh F : ℂ) + (Real.cosh x₁ : ℂ)) / (Real.sinh F : ℂ) := by
    rw [hii]; field_simp [hshF_c]
  have hjj' : G j₀ j₀ = ((Real.cosh F : ℂ) - (Real.cosh x₁ : ℂ)) / (Real.sinh F : ℂ) := by
    rw [hjj]; field_simp [hshF_c]
  have hrhs_g : (Real.sinh F / (Real.cosh F + Real.cosh x₁) : ℂ) =
      (Real.sinh F : ℂ) / ((Real.cosh F : ℂ) + (Real.cosh x₁ : ℂ)) := by
    push_cast; rfl
  have hrhs_b : (Real.sinh x₁ / (Real.cosh F + Real.cosh x₁) : ℂ) =
      (Real.sinh x₁ : ℂ) / ((Real.cosh F : ℂ) + (Real.cosh x₁ : ℂ)) := by
    push_cast; rfl
  refine ⟨?_, ?_⟩
  · rw [buscherMetric_apply]
    by_cases hmu : mu = i₀ <;> by_cases hnu : nu = i₀
    · subst mu nu
      simp only [and_self, or_true, ↓reduceIte, hii']
      rw [hrhs_g]; field_simp [hshF_c, hden_c]
    · subst mu
      simp only [hnu, hji_ne.symm, and_false, false_and, or_self, true_or, ↓reduceIte, hB_col]
      ring
    · subst nu
      simp only [hmu, hji_ne.symm, and_false, false_and, or_self, or_true, ↓reduceIte, hB_col]
      ring
    · simp only [hmu, hnu, and_self, or_self, or_false, ↓reduceIte, hB_col]
      by_cases hmj : mu = j₀ <;> by_cases hnj : nu = j₀
      · subst mu nu
        simp only [and_self, ↓reduceIte, hjj', hji, hii']
        rw [hrhs_g]
        field_simp [hshF_c, hden_c]
        rw [Complex.I_sq]
        linear_combination hsqF - hsq1
      · simp [hmj, hnj, hG_col nu hnj hnu]
      · simp [hmj, hnj, hG_col mu hmj hmu]
      · simp [hmj, hnj, hG_col mu hmj hmu]
  · rw [buscherBField_apply]
    by_cases hmu : mu = i₀ <;> by_cases hnu : nu = i₀
    · subst mu nu
      simp [hji_ne.symm]
    · subst mu
      simp only [hnu, hji_ne.symm, and_false, true_and, true_or, ↓reduceIte]
      by_cases hnj : nu = j₀
      · subst nu
        simp only [↓reduceIte, hji, hii']
        rw [hrhs_b]; field_simp [hshF_c, hden_c]
      · simp [hnj, hG_col nu hnj hnu]
    · subst nu
      simp only [hmu, hji_ne.symm, and_true, false_and, or_true, ↓reduceIte]
      by_cases hmj : mu = j₀
      · subst mu
        simp only [↓reduceIte, hji, hii']
        rw [hrhs_b]; field_simp [hshF_c, hden_c]
      · simp [hmj, hG_col mu hmj hmu]
    · simp [hmu, hnu, hB_col]

/-- Pullback algebraic identities along the $\sinh(x_0 / 2) = \tan\alpha$ fiber coordinate. -/
theorem tanFiber_identities {F σ α : ℝ} (hσ : Real.tanh (F / 2) = σ)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hc : Real.cos α ≠ 0) :
    let x₀ := 2 * Real.arsinh (Real.tan α)
    (Real.sinh F ≠ 0 ∧
      Real.cosh F + Real.cosh x₀ ≠ 0 ∧
      Real.sinh F / (Real.cosh F + Real.cosh x₀) =
        σ * Real.cos α ^ 2 / (1 - σ ^ 2 * Real.sin α ^ 2) ∧
      (2 / (√(1 + Real.tan α ^ 2) * Real.cos α ^ 2)) ^ 2 *
          (Real.sinh F / (Real.cosh F + Real.cosh x₀)) =
        4 * σ / (1 - σ ^ 2 * Real.sin α ^ 2) ∧
      (2 / (√(1 + Real.tan α ^ 2) * Real.cos α ^ 2)) *
          (Real.sinh x₀ / (Real.cosh F + Real.cosh x₀)) * 2 =
        -(2 * σ ^ 2 * Real.sin (2 * α) / (1 - σ ^ 2 * Real.sin α ^ 2)) + 4 * Real.tan α) := by
  intro x₀
  have h1σ2_pos : 0 < 1 - σ ^ 2 := by nlinarith
  obtain ⟨hshF, hchF⟩ := sinh_cosh_of_tanh_half hσ (by nlinarith)
  have hC2_pos : 0 < Real.cos α ^ 2 := sq_pos_of_ne_zero hc
  have h1_tan2 : 1 + Real.tan α ^ 2 = 1 / Real.cos α ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hsc := Real.sin_sq_add_cos_sq α
    field_simp [hc]; linarith [hsc]
  have hsh0 : Real.sinh x₀ = 2 * Real.tan α * √(1 + Real.tan α ^ 2) := sinh_two_mul_arsinh _
  have hch0 : Real.cosh x₀ = (2 - Real.cos α ^ 2) / Real.cos α ^ 2 := by
    dsimp only [x₀]
    rw [cosh_two_mul_arsinh,
      show 1 + 2 * Real.tan α ^ 2 = 2 * (1 + Real.tan α ^ 2) - 1 by ring, h1_tan2]
    field_simp [hC2_pos.ne']
  have hden_pos_inner : 0 < 1 - σ ^ 2 * Real.sin α ^ 2 := by
    have hS2_le : Real.sin α ^ 2 ≤ 1 := Real.sin_sq_le_one α
    nlinarith
  have hC2_eq : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
  have hden_eq : Real.cosh F + Real.cosh x₀ =
      2 * (1 - σ ^ 2 * Real.sin α ^ 2) / ((1 - σ ^ 2) * Real.cos α ^ 2) := by
    rw [hchF, hch0]
    field_simp [h1σ2_pos.ne', hC2_pos.ne']
    rw [hC2_eq]; ring
  have hshF_pos : 0 < Real.sinh F := by
    rw [hshF]; exact div_pos (mul_pos two_pos hσ0) h1σ2_pos
  have hden_pos : 0 < Real.cosh F + Real.cosh x₀ := by
    rw [hden_eq]
    exact div_pos (mul_pos two_pos hden_pos_inner) (mul_pos h1σ2_pos hC2_pos)
  have hw_eq : Real.sinh F / (Real.cosh F + Real.cosh x₀) =
      σ * Real.cos α ^ 2 / (1 - σ ^ 2 * Real.sin α ^ 2) := by
    rw [hshF, hden_eq]
    field_simp [h1σ2_pos.ne', hC2_pos.ne', hden_pos_inner.ne']
  have hJ_sq : (2 / (√(1 + Real.tan α ^ 2) * Real.cos α ^ 2)) ^ 2 = 4 / Real.cos α ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), h1_tan2]
    field_simp [hc]; ring
  refine ⟨hshF_pos.ne', hden_pos.ne', hw_eq, ?_, ?_⟩
  · rw [hJ_sq, hw_eq]
    field_simp [hC2_pos.ne', hden_pos_inner.ne']
  · have hsq_ne : √(1 + Real.tan α ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hstep1 : (2 / (√(1 + Real.tan α ^ 2) * Real.cos α ^ 2)) *
          (Real.sinh x₀ / (Real.cosh F + Real.cosh x₀)) * 2 =
        4 * Real.sin α * (1 - σ ^ 2) / (Real.cos α * (1 - σ ^ 2 * Real.sin α ^ 2)) := by
      rw [hsh0, hden_eq]
      field_simp [hsq_ne, hc, h1σ2_pos.ne', hden_pos_inner.ne']
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hc]; ring
    have hstep2 : -(2 * σ ^ 2 * Real.sin (2 * α) / (1 - σ ^ 2 * Real.sin α ^ 2)) +
          4 * Real.tan α =
        4 * Real.sin α * (1 - σ ^ 2) / (Real.cos α * (1 - σ ^ 2 * Real.sin α ^ 2)) := by
      rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos]
      field_simp [hc, hden_pos_inner.ne']
      rw [hC2_eq]; ring
    rw [hstep1, hstep2]

/-- Any 2-form supported on a single pair `(a, b)` with coefficient depending only on `y a`
is closed (`hForm = 0`). -/
theorem hForm_singleWedge_indep {n : ℕ} {a b : Fin n} (hab : a ≠ b) (f : ℝ → ℂ)
    {B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ y i j, B y i j =
      if i = a ∧ j = b then f (y a) else if i = b ∧ j = a then -f (y a) else 0)
    (t : ℝ) (θ : Fin n → ℝ) (lam mu nu : Fin n) :
    hForm (fun _ y ↦ B y) t θ lam mu nu = 0 := by
  have hdiag : ∀ k i, coordDeriv k (fun y ↦ B y i i) θ = 0 := fun k i ↦ by
    have hf0 : (fun y ↦ B y i i) = fun _ ↦ 0 := by
      ext y; rw [hB]; by_cases hia : i = a
      · subst hia; simp [hab]
      · simp [hia]
    rw [hf0, coordDeriv_const]
  have hskew : ∀ k i j, coordDeriv k (fun y ↦ B y j i) θ =
      -coordDeriv k (fun y ↦ B y i j) θ := fun k i j ↦ by
    have hfun : (fun y ↦ B y j i) = fun y ↦ (-1 : ℂ) * B y i j := by
      ext y; rw [hB y j i, hB y i j]
      by_cases h1 : j = a ∧ i = b
      · obtain ⟨rfl, rfl⟩ := h1; simp [hab.symm]
      · by_cases h2 : j = b ∧ i = a
        · obtain ⟨rfl, rfl⟩ := h2; simp [hab]
        · have h1' : ¬(i = a ∧ j = b) := fun h ↦ h2 ⟨h.2, h.1⟩
          have h2' : ¬(i = b ∧ j = a) := fun h ↦ h1 ⟨h.2, h.1⟩
          simp [h1, h2, h1', h2']
    rw [hfun, coordDeriv_const_mul]; ring
  have hindep : ∀ {c : Fin n}, c ≠ a → ∀ i j, coordDeriv c (fun y ↦ B y i j) θ = 0 :=
    fun {c} hca i j ↦ coordDeriv_of_indep c _ θ fun s ↦ by
      simp only [hB, Function.update_of_ne hca.symm]
  have hnon_a : ∀ {i j : Fin n}, i ≠ a → j ≠ a → ∀ k, coordDeriv k (fun y ↦ B y i j) θ = 0 :=
    fun {i j} hia hja k ↦ by
      have hf0 : (fun y ↦ B y i j) = fun _ ↦ 0 := by ext y; rw [hB]; simp [hia, hja]
      rw [hf0, coordDeriv_const]
  rw [hForm_apply]
  by_cases hl : lam = a
  · subst lam
    by_cases hm : mu = a
    · subst mu; rw [hskew a a nu, hdiag nu a]; ring
    · by_cases hn : nu = a
      · subst nu; rw [hdiag mu a, hskew a mu a]; ring
      · rw [hnon_a hm hn a, hindep hm nu a, hindep hn a mu]; ring
  · rw [hindep hl mu nu]
    by_cases hm : mu = a
    · subst mu
      by_cases hn : nu = a
      · subst nu; rw [hskew a a lam]; ring
      · rw [hnon_a hn hl a, hindep hn lam a]; ring
    · rw [hindep hm nu lam]
      by_cases hn : nu = a
      · subst nu; rw [hnon_a hl hm a]; ring
      · rw [hindep hn lam mu]; ring

/-- Universal ultraviolet ($t \to -\infty$) limit of the elliptic prefactor
$-(2 K(-1 / \sinh^2 t) / \pi)^2 \coth t \to 1$. -/
theorem tendsto_neg_coth_mul_ellipticKParam_atBot :
    Filter.Tendsto (fun t : ℝ ↦
      -(2 * TauCeti.Real.ellipticKParam (-1 / Real.sinh t ^ 2) / Real.pi) ^ 2 *
        (Real.cosh t / Real.sinh t)) Filter.atBot (𝓝 1) := by
  have hm_lim : Filter.Tendsto (fun t : ℝ ↦ -1 / Real.sinh t ^ 2) Filter.atBot (𝓝 0) := by
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp t) Filter.atBot (𝓝 0) := Real.tendsto_exp_atBot
    have hev : ∀ᶠ t : ℝ in Filter.atBot,
        -1 / Real.sinh t ^ 2 = -4 * Real.exp (2 * t) / (Real.exp (2 * t) - 1) ^ 2 := by
      filter_upwards [Filter.eventually_lt_atBot 0] with t ht
      have hsh : Real.sinh t = (Real.exp t - Real.exp (-t)) / 2 := Real.sinh_eq t
      have hne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      rw [hsh, Real.exp_neg]
      have h2t : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
      rw [h2t]
      have hexp1 : Real.exp t ^ 2 - 1 ≠ 0 := by
        have hlt : Real.exp t < 1 := Real.exp_lt_one_iff.mpr ht
        nlinarith [Real.exp_pos t]
      field_simp [hne, hexp1]; ring
    have hexp2 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) Filter.atBot (𝓝 0) :=
      hexp.comp (tendsto_id.const_mul_atBot zero_lt_two)
    have hlim : Filter.Tendsto (fun t : ℝ ↦ -4 * Real.exp (2 * t) / (Real.exp (2 * t) - 1) ^ 2)
        Filter.atBot (𝓝 (-4 * 0 / (0 - 1) ^ 2)) :=
      ((tendsto_const_nhds.mul hexp2).div ((hexp2.sub tendsto_const_nhds).pow 2) (by norm_num))
    rw [show (-4 * (0 : ℝ) / (0 - 1) ^ 2) = 0 by norm_num] at hlim
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  have hK_cont : ContinuousAt TauCeti.Real.ellipticKParam 0 :=
    TauCeti.Real.continuousOn_ellipticKParam.continuousAt (Iio_mem_nhds zero_lt_one)
  have hK_lim : Filter.Tendsto (fun t : ℝ ↦ TauCeti.Real.ellipticKParam (-1 / Real.sinh t ^ 2))
      Filter.atBot (𝓝 (Real.pi / 2)) := by
    rw [← TauCeti.Real.ellipticKParam_zero]
    exact hK_cont.tendsto.comp hm_lim
  have hcoth_lim : Filter.Tendsto (fun t : ℝ ↦ -(Real.cosh t / Real.sinh t))
      Filter.atBot (𝓝 1) := by
    have hth : Filter.Tendsto (fun t : ℝ ↦ -Real.tanh t) Filter.atBot (𝓝 (-(-1 : ℝ))) :=
      Real.tendsto_tanh_atBot.neg
    rw [neg_neg] at hth
    have hinv := hth.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' (Filter.eventually_lt_atBot 0 |>.mono fun t ht ↦ ?_)
    have hsh : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht.ne
    have hch : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hsh, hch]
  have hpref_lim : Filter.Tendsto (fun t : ℝ ↦
      (2 * TauCeti.Real.ellipticKParam (-1 / Real.sinh t ^ 2) / Real.pi) ^ 2) Filter.atBot
      (𝓝 ((2 * (Real.pi / 2) / Real.pi) ^ 2)) :=
    ((tendsto_const_nhds.mul hK_lim).div_const Real.pi).pow 2
  have h1 : (2 * (Real.pi / 2) / Real.pi) ^ 2 = 1 := by field_simp [Real.pi_ne_zero]
  rw [h1] at hpref_lim
  simpa [mul_neg, neg_mul] using hpref_lim.mul hcoth_lim

end Papers.arxiv_2505_22589
