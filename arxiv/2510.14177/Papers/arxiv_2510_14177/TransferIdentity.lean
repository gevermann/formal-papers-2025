module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Bobrovnikov, Madison Jones,
   Shriya Prasanna, Josiah Smith, Alexei Rybkin, Efim Pelinovsky, "Reconstruction of the
   non-linear wave at a buoy from shoreline data and applications to the tsunami inverse problem
   for piece-wise sloping bathymetry", arXiv:2510.14177, https://arxiv.org/abs/2510.14177.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselProduct
public import Papers.arxiv_2510_14177.LaplaceInversion

import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.BesselZero
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bessel Reciprocal Representation and Non-Vanishing of the Shoreline Transfer Multiplier

This module formalizes, under standard Lean axioms, the exact reciprocal Bessel representation,
right-half-plane non-vanishing, frequency-domain division identity for the shoreline Laplace
transfer multiplier
$$T_{\sigma_L}(s) = s^2 \sum_{k = 0}^\infty \frac{b_{k + 1}}{a_{k + 1} + s^2} + 1,$$
and the accompanying Fourier–Bessel Green's-function series identities from `arXiv:2510.14177`:

1. **Radial Volterra operator and Bessel eigenmode identity**: introducing the singularity-free
   radial integral operator
   $(V g)(r) = \int_r^1 t \int_0^1 u\, g(t u)\,du\,dt$,
   we evaluate $V$ on the Dirichlet Bessel eigenmodes $J_0(j_{k + 1} \rho)$ and on the normalized
   Bessel profile $F_0(-\mu^2 \rho^2) = I_0(\mu \rho)$, prove $L^2(\rho\,d\rho)$ convergence of
   the Fourier–Bessel approximation of $1$ via Rayleigh's first sum
   $\sum_{k = 0}^\infty j_{k + 1}^{-2} = 1/4$, and establish uniqueness for the radial Volterra
   eigenvalue equation $D + \mu^2 V D = 0$ by an energy monotonicity argument.
2. **Exact Bessel transfer identity and non-vanishing on $\{\mathrm{Re}(s) > 0\}$**: analytic
   continuation from $(0, \infty)$ yields
   $T_{\sigma_L}(s) = \bigl(F_0(-4 \sigma_L s^2)\bigr)^{-1}$ on $\{\mathrm{Re}(s) > 0\}$, where
   $F_0(w) = \sum_{n = 0}^\infty \frac{(-w/4)^n}{(n!)^2}$ is `Complex.besselJNormalized 0 w`. Since
   all zeros of $F_0$ lie on $(0, \infty)$ (at $j_{k + 1}^2$), $F_0(-4 \sigma_L s^2) \neq 0$ and
   hence $T_{\sigma_L}(s) \neq 0$ throughout $\{\mathrm{Re}(s) > 0\}$.
3. **Frequency-domain inversion identity**: dividing the forward shoreline Laplace equation by
   $T_{\sigma_L}(s)$ yields
   $\mathcal{L}\{\psi_b\}(s) = \mathcal{L}\{\psi_{\mathrm{sh}}\}(s)
   \bigl(T_{\sigma_L}(s)\bigr)^{-1}$
   throughout $\{\mathrm{Re}(s) > 0\}$.
4. **Fourier–Bessel Green's-function series identities**: evaluating $V$ on the constant function
   $1$ and differentiating termwise yields the exact spatial series
   $\sum_{k = 0}^\infty \frac{b_{k + 1}}{a_{k + 1}} J_0\bigl(j_{k + 1}\sqrt{\sigma/\sigma_L}\bigr)
   = \sigma - \sigma_L$ on $[0, \sigma_L]$ and its radial derivative identity
   $\frac{1}{2 \sigma_L}\sqrt{\frac{\sigma_L}{\sigma}}
   \sum_{k = 0}^\infty j_{k + 1} \frac{b_{k + 1}}{a_{k + 1}}
   J_1\bigl(j_{k + 1}\sqrt{\sigma/\sigma_L}\bigr) = -1$ on $(0, \sigma_L]$.

## Main declarations

* `Papers.arxiv_2510_14177.besselJNormalized_shoreline_ne_zero`: non-vanishing of
  `Complex.besselJNormalized 0 (-4 * σ_L * s ^ 2)` on $\{\mathrm{Re}(s) > 0\}$.
* `Papers.arxiv_2510_14177.shorelineTransfer_eq_inv_besselJNormalized`: exact reciprocal Bessel
  identity $T_{\sigma_L}(s) = \bigl(F_0(-4 \sigma_L s^2)\bigr)^{-1}$ on $\{\mathrm{Re}(s) > 0\}$.
* `Papers.arxiv_2510_14177.shorelineTransfer_ne_zero`: non-vanishing of `shorelineTransfer`
  throughout $\{\mathrm{Re}(s) > 0\}$.
* `Papers.arxiv_2510_14177.laplaceTransform_buoyPsi_eq_div_shorelineTransfer`: exact
  frequency-domain inversion identity for `laplaceTransform ψ_b s`.
* `Papers.arxiv_2510_14177.tsum_shorelineWeight_div_freq_mul_besselJ`: Fourier–Bessel
  Green's-function identity $\sum_{k = 0}^\infty (b_{k + 1} / a_{k + 1}) J_0(j_{k + 1}
  \sqrt{\sigma / \sigma_L}) = \sigma - \sigma_L$ on $[0, \sigma_L]$.
* `Papers.arxiv_2510_14177.tsum_besselRoot_mul_shorelineWeight_div_freq_mul_besselJ_one`:
  differentiated Fourier–Bessel Green's-function identity on $(0, \sigma_L]$.

## Source correspondence

* `arXiv:2510.14177`, Section 2 (`\label{eq:laplace_transform}`,
  `main.tex:296-315`): `besselJNormalized_shoreline_ne_zero`,
  `shorelineTransfer_eq_inv_besselJNormalized`, `shorelineTransfer_ne_zero`,
  `laplaceTransform_buoyPsi_eq_div_shorelineTransfer`.
* `arXiv:2510.14177`, Section 2 (`\label{eq:IBVP_psi}`,
  `main.tex:240-290`): `tsum_shorelineWeight_div_freq_mul_besselJ`,
  `tsum_besselRoot_mul_shorelineWeight_div_freq_mul_besselJ_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2510_14177

/-! ### 1. Singularity-Free Radial Volterra Operator on `[0, 1]` -/

private lemma besselRoot_eq_besselJOrderZero (k : ℕ) :
    besselRoot k = Real.besselJOrderZero 0 (k + 1) := by
  rw [besselRoot_def, ← Real.besselJNatZero_zero_eq_besselJZero,
    ← Real.besselJOrderZero_natCast 0 (k + 1), Nat.cast_zero]

private def radialVolterra (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in r..1, t * ∫ u in (0 : ℝ)..1, u * g (t * u)

private lemma radialVolterra_one_right (g : ℝ → ℝ) : radialVolterra g 1 = 0 := by
  simp [radialVolterra]

private lemma radialVolterra_inner_eq {g : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0) :
    t * (∫ u in (0 : ℝ)..1, u * g (t * u)) = (1 / t) * ∫ ρ in (0 : ℝ)..t, ρ * g ρ := by
  have h := intervalIntegral.smul_integral_comp_mul_left (f := fun ρ : ℝ ↦ ρ * g ρ) (a := 0)
    (b := 1) t
  rw [mul_zero, mul_one, smul_eq_mul] at h
  have hcongr : ∫ u in (0 : ℝ)..1, t * u * g (t * u) =
      t * ∫ u in (0 : ℝ)..1, u * g (t * u) := by
    simp_rw [mul_assoc t]
    exact intervalIntegral.integral_const_mul t _
  rw [hcongr] at h
  field_simp [ht]
  linear_combination h

private lemma hasDerivAt_radialVolterra {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) :
    HasDerivAt (radialVolterra g) (-(r * ∫ u in (0 : ℝ)..1, u * g (r * u))) r := by
  let H : ℝ → ℝ := fun t ↦ t * ∫ u in (0 : ℝ)..1, u * g (t * u)
  have hH_cont : Continuous H := by
    have hinner : Continuous (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, u * g (t * u)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t u ↦ u * g (t * u)) (by fun_prop) 0 1
    exact continuous_id.mul hinner
  have hprim : HasDerivAt (fun x : ℝ ↦ ∫ t in (1 : ℝ)..x, H t) (H r) r :=
    intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable 1 r)
      hH_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hH_cont.continuousAt
  refine hprim.neg.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ intervalIntegral.integral_symm 1 x)

private lemma continuous_radialVolterra {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (radialVolterra g) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_radialVolterra hg r).continuousAt

private lemma radialVolterra_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
    radialVolterra (fun ρ ↦ f ρ + g ρ) r = radialVolterra f r + radialVolterra g r := by
  have hF : Continuous (fun t : ℝ ↦ t * ∫ u in (0 : ℝ)..1, u * f (t * u)) :=
    continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t u ↦ u * f (t * u)) (by fun_prop) 0 1)
  have hG : Continuous (fun t : ℝ ↦ t * ∫ u in (0 : ℝ)..1, u * g (t * u)) :=
    continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t u ↦ u * g (t * u)) (by fun_prop) 0 1)
  have hinner : ∀ t : ℝ,
      t * (∫ u in (0 : ℝ)..1, u * (f (t * u) + g (t * u))) =
        (t * ∫ u in (0 : ℝ)..1, u * f (t * u)) +
          (t * ∫ u in (0 : ℝ)..1, u * g (t * u)) := fun t ↦ by
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1), mul_add]
  dsimp only [radialVolterra]
  simp_rw [hinner]
  exact intervalIntegral.integral_add (hF.intervalIntegrable r 1) (hG.intervalIntegrable r 1)

private lemma radialVolterra_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
    radialVolterra (fun ρ ↦ f ρ - g ρ) r = radialVolterra f r - radialVolterra g r := by
  have hneg : ∀ h : ℝ → ℝ, radialVolterra (fun ρ ↦ -h ρ) r = -radialVolterra h r := fun h ↦ by
    dsimp only [radialVolterra]
    simp_rw [mul_neg, intervalIntegral.integral_neg, mul_neg, intervalIntegral.integral_neg]
  have hadd := radialVolterra_add hf (by fun_prop : Continuous fun ρ ↦ -g ρ) r
  simpa only [sub_eq_add_neg, hneg] using hadd

private lemma abs_radialVolterra_le_sup {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ ρ ∈ Icc (0 : ℝ) 1, |g ρ| ≤ M) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |radialVolterra g r| ≤ M := by
  have hinner : ∀ t ∈ Icc (0 : ℝ) 1, |t * ∫ u in (0 : ℝ)..1, u * g (t * u)| ≤ M := fun t ht ↦ by
    rw [abs_mul, abs_of_nonneg ht.1]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M)
      (f := fun u ↦ u * g (t * u)) fun u hu ↦ by
        rw [uIoc_of_le zero_le_one] at hu
        have htu : t * u ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg ht.1 hu.1.le, (mul_le_mul ht.2 hu.2 hu.1.le zero_le_one).trans_eq (one_mul 1)⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1.le]
        exact (mul_le_mul hu.2 (hb _ htu) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos zero_lt_one, mul_one] at h1
    exact (mul_le_mul ht.2 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  dsimp only [radialVolterra]
  have hout := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := 1) (C := M)
    (f := fun t ↦ t * ∫ u in (0 : ℝ)..1, u * g (t * u)) fun t ht ↦ by
      rw [uIoc_of_le hr.2] at ht
      simpa only [Real.norm_eq_abs] using hinner t ⟨hr.1.trans ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)] at hout
  exact hout.trans (by nlinarith [hr.1])

private lemma abs_radialVolterra_le_sqrt_weighted_sq {g : ℝ → ℝ} (hg : Continuous g)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    |radialVolterra g r| ≤ Real.sqrt (∫ ρ in (0 : ℝ)..1, ρ * (g ρ) ^ 2) := by
  set I : ℝ := ∫ ρ in (0 : ℝ)..1, ρ * (g ρ) ^ 2
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun ρ hρ ↦
    mul_nonneg hρ.1 (sq_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set B : ℝ := Real.sqrt I + ε
  have hB : 0 < B := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg I) hε
  have hIB : I ≤ B ^ 2 := by
    have hsq : (Real.sqrt I) ^ 2 = I := Real.sq_sqrt hI_nn
    nlinarith [Real.sqrt_nonneg I]
  have hinner : ∀ t ∈ Ioc (0 : ℝ) 1, |t * ∫ u in (0 : ℝ)..1, u * g (t * u)| ≤ B := fun t ht ↦ by
    rw [radialVolterra_inner_eq ht.1.ne', abs_mul, abs_of_pos (one_div_pos.mpr ht.1)]
    set c : ℝ := B / t
    have hc : 0 < c := div_pos hB ht.1
    have hnorm : |∫ ρ in (0 : ℝ)..t, ρ * g ρ| ≤ ∫ ρ in (0 : ℝ)..t, ρ * |g ρ| := by
      have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun ρ ↦ ρ * g ρ) ht.1.le
      simpa only [Real.norm_eq_abs] using h.trans_eq (intervalIntegral.integral_congr fun ρ hρ ↦ by
        rw [uIcc_of_le ht.1.le] at hρ
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ.1])
    have hpoint : ∀ ρ ∈ Icc (0 : ℝ) t,
        ρ * |g ρ| ≤ (c / 2) * ρ + (1 / (2 * c)) * (ρ * (g ρ) ^ 2) := fun ρ hρ ↦ by
      have hsq : 0 ≤ (|g ρ| - c) ^ 2 := sq_nonneg _
      have h2c : 2 * c * |g ρ| ≤ c ^ 2 + (g ρ) ^ 2 := by nlinarith [sq_abs (g ρ)]
      have hdiv : |g ρ| ≤ c / 2 + (g ρ) ^ 2 / (2 * c) := by
        rw [← le_div_iff₀' (by positivity : 0 < 2 * c)] at h2c
        exact h2c.trans_eq (by field_simp [hc.ne'])
      exact (mul_le_mul_of_nonneg_left hdiv hρ.1).trans_eq (by ring)
    have hmono1 : ∫ ρ in (0 : ℝ)..t, ρ * |g ρ| ≤
        ∫ ρ in (0 : ℝ)..t, ((c / 2) * ρ + (1 / (2 * c)) * (ρ * (g ρ) ^ 2)) :=
      intervalIntegral.integral_mono_on ht.1.le
        ((by fun_prop : Continuous _).intervalIntegrable 0 t)
        ((by fun_prop : Continuous _).intervalIntegrable 0 t) hpoint
    have hsplit : ∫ ρ in (0 : ℝ)..t, ((c / 2) * ρ + (1 / (2 * c)) * (ρ * (g ρ) ^ 2)) =
        (c / 2) * (t ^ 2 / 2) + (1 / (2 * c)) * ∫ ρ in (0 : ℝ)..t, ρ * (g ρ) ^ 2 := by
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 t)
        ((by fun_prop : Continuous _).intervalIntegrable 0 t),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hid : ∫ ρ in (0 : ℝ)..t, ρ = t ^ 2 / 2 := by
        rw [integral_id]; ring
      rw [hid]
    have hle_I : ∫ ρ in (0 : ℝ)..t, ρ * (g ρ) ^ 2 ≤ I := by
      have ht_mem : t ∈ uIcc (0 : ℝ) 1 := Set.mem_uIcc.mpr (Or.inl ⟨ht.1.le, ht.2⟩)
      have hint_sq : IntervalIntegrable (fun ρ ↦ ρ * (g ρ) ^ 2) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      rw [show I = (∫ ρ in (0 : ℝ)..t, ρ * (g ρ) ^ 2) + ∫ ρ in t..1, ρ * (g ρ) ^ 2 from
        (intervalIntegral.integral_add_adjacent_intervals
          (hint_sq.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_mem))
          (hint_sq.mono_set (uIcc_subset_uIcc ht_mem right_mem_uIcc))).symm]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2 fun ρ hρ ↦
        mul_nonneg (ht.1.le.trans hρ.1) (sq_nonneg _))
    have htot : |∫ ρ in (0 : ℝ)..t, ρ * g ρ| ≤ B * t := by
      calc |∫ ρ in (0 : ℝ)..t, ρ * g ρ|
          ≤ (c / 2) * (t ^ 2 / 2) + (1 / (2 * c)) * I :=
            (hnorm.trans (hmono1.trans_eq hsplit)).trans
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle_I (by positivity)))
        _ ≤ (c / 2) * (t ^ 2 / 2) + (1 / (2 * c)) * B ^ 2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hIB (by positivity))
        _ = (3 / 4) * (B * t) := by dsimp only [c]; field_simp [ht.1.ne', hB.ne']; ring
        _ ≤ B * t := by nlinarith [ht.1]
    exact (mul_le_mul_of_nonneg_left htot (one_div_pos.mpr ht.1).le).trans_eq
      (by field_simp [ht.1.ne'])
  dsimp only [radialVolterra]
  have hout := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := 1) (C := B)
    (f := fun t ↦ t * ∫ u in (0 : ℝ)..1, u * g (t * u)) fun t ht ↦ by
      rw [uIoc_of_le hr.2] at ht
      simpa only [Real.norm_eq_abs] using hinner t ⟨hr.1.trans_lt ht.1, ht.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)] at hout
  exact hout.trans (by dsimp only [B]; nlinarith [hr.1])

/-! ### 2. Radial Volterra Action on Bessel Eigenmodes and Normalized Bessel Profiles -/

private lemma radialVolterra_besselMode (k : ℕ) (r : ℝ) :
    radialVolterra (fun ρ ↦ Real.besselJ 0 (besselRoot k * ρ)) r =
      Real.besselJ 0 (besselRoot k * r) / (besselRoot k) ^ 2 := by
  set a : ℝ := besselRoot k
  have ha : a ≠ 0 := besselRoot_ne_zero k
  have hcont0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have hcont1 : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_natCast 1
  have hinner : ∀ t : ℝ,
      t * (∫ u in (0 : ℝ)..1, u * Real.besselJ 0 (a * (t * u))) =
        Real.besselJ 1 (a * t) / a := fun t ↦ by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [Real.besselJ_zero]
    · have hF_deriv : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun v : ℝ ↦ (a * t * v * Real.besselJ 1 (a * t * v)) / (a ^ 2 * t))
            (t * (u * Real.besselJ 0 (a * (t * u)))) u := fun u _ ↦ by
        have hcomp := (Real.hasDerivAt_mul_besselJ_one (a * t * u)).comp u
          (by simpa using (hasDerivAt_id' u).const_mul (a * t))
        exact (hcomp.div_const (a ^ 2 * t)).congr_deriv (by
          rw [show a * t * u = a * (t * u) by ring]
          field_simp [ha, ht])
      have hint : IntervalIntegrable (fun u ↦ t * (u * Real.besselJ 0 (a * (t * u))))
          volume 0 1 := (continuous_const.mul (continuous_id.mul
            (hcont0.comp (continuous_const.mul (continuous_const.mul continuous_id)))
            )).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
      simp only [mul_one, mul_zero, zero_mul, zero_div, sub_zero]
      field_simp [ha, ht]
  dsimp only [radialVolterra]
  simp_rw [hinner]
  have hG_deriv : ∀ t ∈ uIcc r 1,
      HasDerivAt (fun y : ℝ ↦ -Real.besselJ 0 (a * y) / a ^ 2)
        (Real.besselJ 1 (a * t) / a) t := fun t _ ↦ by
    have hcomp := (Real.hasDerivAt_besselJ_zero (a * t)).comp t
      (by simpa using (hasDerivAt_id' t).const_mul a)
    exact (hcomp.neg.div_const (a ^ 2)).congr_deriv (by field_simp [ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    ((hcont1.comp (continuous_const.mul continuous_id)).div_const a |>.intervalIntegrable r 1)]
  rw [mul_one, show Real.besselJ 0 a = 0 from besselJ_zero_besselRoot k]
  ring

private lemma radialVolterra_besselJNormalized (μ r : ℝ) :
    μ ^ 2 * radialVolterra (fun ρ ↦ Real.besselJNormalized 0 (-μ ^ 2 * ρ ^ 2)) r =
      Real.besselJNormalized 0 (-μ ^ 2) - Real.besselJNormalized 0 (-μ ^ 2 * r ^ 2) := by
  let Φ : ℂ → ℂ := Complex.besselJNormalized 0
  have hΦ_diff : Differentiable ℂ Φ := Complex.differentiable_besselJNormalized 0
  have hdΦ_diff : Differentiable ℂ (deriv Φ) :=
    fun z ↦ (Complex.analyticAt_besselJNormalized 0 z).deriv.differentiableAt
  have hreal_val : ∀ x : ℝ, Real.besselJNormalized 0 x = (Φ (x : ℂ)).re := fun x ↦ by
    simpa using Real.besselJNormalized_eq_re 0 x
  have hinner : ∀ t : ℝ,
      μ ^ 2 * (t * ∫ u in (0 : ℝ)..1, u * Real.besselJNormalized 0 (-μ ^ 2 * (t * u) ^ 2)) =
        -2 * μ ^ 2 * t * (deriv Φ ((-(μ ^ 2 * t ^ 2) : ℝ) : ℂ)).re := fun t ↦ by
    let w : ℝ → ℂ := fun u ↦ (-(μ ^ 2 * t ^ 2 * u ^ 2) : ℝ)
    let P : ℝ → ℝ := fun u ↦ -2 * u ^ 2 * (deriv Φ (w u)).re
    have hP_deriv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt P (u * Real.besselJNormalized 0 (-μ ^ 2 * (t * u) ^ 2)) u := fun u _ ↦ by
      have hw : HasDerivAt w (((-2 * μ ^ 2 * t ^ 2 * u : ℝ) : ℂ)) u :=
        ((((hasDerivAt_pow 2 u).const_mul (μ ^ 2 * t ^ 2)).neg).congr_deriv (by ring)).ofReal_comp
      have hd_re : HasDerivAt (fun v : ℝ ↦ (deriv Φ (w v)).re)
          ((-2 * μ ^ 2 * t ^ 2 * u) * (deriv (deriv Φ) (w u)).re) u := by
        have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
          ((hdΦ_diff (w u)).hasDerivAt.comp u hw)
        refine hc.congr_deriv ?_
        simp only [Complex.reCLM_apply]
        rw [mul_comm (deriv (deriv Φ) (w u)), Complex.re_ofReal_mul]
      have hprod : HasDerivAt P
          (-(4 * u * (deriv Φ (w u)).re) +
            4 * μ ^ 2 * t ^ 2 * u ^ 3 * (deriv (deriv Φ) (w u)).re) u :=
        (((hasDerivAt_pow 2 u).const_mul (-2)).mul hd_re).congr_deriv (by
          simp only [Nat.cast_ofNat]; ring)
      refine hprod.congr_deriv ?_
      have hode := congrArg Complex.re (Complex.besselJNormalized_ode 0 (w u))
      have hw_re : ∀ z : ℂ, (w u * z).re = -(μ ^ 2 * t ^ 2 * u ^ 2) * z.re := fun z ↦ by
        dsimp only [w]; exact Complex.re_ofReal_mul _ z
      simp only [zero_add, one_mul, Complex.add_re, Complex.zero_re] at hode
      rw [hw_re, show ((1 / 4 : ℂ) * Φ (w u)).re = (1 / 4 : ℝ) * (Φ (w u)).re by
        rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]] at hode
      rw [hreal_val, show ((-μ ^ 2 * (t * u) ^ 2 : ℝ) : ℂ) = w u by dsimp [w]; push_cast; ring]
      linear_combination -4 * u * hode
    have hcont_int : Continuous (fun u : ℝ ↦
        u * Real.besselJNormalized 0 (-μ ^ 2 * (t * u) ^ 2)) := by
      have hbn : Continuous (Real.besselJNormalized 0) := by
        rw [funext hreal_val]; exact Complex.continuous_re.comp (hΦ_diff.continuous.comp
          Complex.continuous_ofReal)
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv (hcont_int.intervalIntegrable 0 1)]
    dsimp only [P, w]
    simp only [one_pow, mul_one, zero_pow two_ne_zero, mul_zero]
    ring
  dsimp only [radialVolterra]
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  have hQ_deriv : ∀ t ∈ uIcc r 1,
      HasDerivAt (fun y : ℝ ↦ Real.besselJNormalized 0 (-μ ^ 2 * y ^ 2))
        (-2 * μ ^ 2 * t * (deriv Φ ((-(μ ^ 2 * t ^ 2) : ℝ) : ℂ)).re) t := fun t _ ↦ by
    have hw : HasDerivAt (fun y : ℝ ↦ ((-μ ^ 2 * y ^ 2 : ℝ) : ℂ))
        (((-2 * μ ^ 2 * t : ℝ) : ℂ)) t :=
      (((hasDerivAt_pow 2 t).const_mul (-μ ^ 2)).congr_deriv (by ring)).ofReal_comp
    have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hΦ_diff _).hasDerivAt.comp t hw)
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      exact hreal_val (-μ ^ 2 * y ^ 2))).congr_deriv ?_
    simp only [Complex.reCLM_apply]
    rw [mul_comm (deriv Φ _), Complex.re_ofReal_mul]
    congr 3; push_cast; ring
  have hcont_rhs : Continuous (fun t : ℝ ↦
      -2 * μ ^ 2 * t * (deriv Φ ((-(μ ^ 2 * t ^ 2) : ℝ) : ℂ)).re) := by
    have hd_cont : Continuous (deriv Φ) := hdΦ_diff.continuous
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ_deriv (hcont_rhs.intervalIntegrable r 1),
    one_pow, mul_one]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private def oneApprox (N : ℕ) (ρ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-shorelineWeight k) * Real.besselJ 0 (besselRoot k * ρ)

private lemma weighted_sq_sub_oneApprox (N : ℕ) :
    ∫ ρ in (0 : ℝ)..1, ρ * (1 - oneApprox N ρ) ^ 2 =
      1 / 2 - 2 * ∑ k ∈ Finset.range N, ((besselRoot k) ^ 2)⁻¹ := by
  have hcont0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have hcont_approx : Continuous (oneApprox N) := by
    unfold oneApprox; fun_prop
  have hexp : (fun ρ : ℝ ↦ ρ * (1 - oneApprox N ρ) ^ 2) =
      fun ρ ↦ ρ - 2 * (ρ * oneApprox N ρ) + ρ * (oneApprox N ρ) ^ 2 :=
    funext fun _ ↦ by ring
  have hi1 : IntervalIntegrable (fun ρ : ℝ ↦ ρ) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun ρ : ℝ ↦ 2 * (ρ * oneApprox N ρ)) volume 0 1 :=
    (continuous_const.mul (continuous_id.mul hcont_approx)).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun ρ : ℝ ↦ ρ * (oneApprox N ρ) ^ 2) volume 0 1 :=
    (continuous_id.mul (hcont_approx.pow 2)).intervalIntegrable 0 1
  have hint_id : ∫ ρ in (0 : ℝ)..1, ρ = 1 / 2 := by rw [integral_id]; norm_num
  have hint_lin : ∫ ρ in (0 : ℝ)..1, ρ * oneApprox N ρ =
      2 * ∑ k ∈ Finset.range N, ((besselRoot k) ^ 2)⁻¹ := by
    have hsum : (fun ρ : ℝ ↦ ρ * oneApprox N ρ) =
        fun ρ ↦ ∑ k ∈ Finset.range N,
          (-shorelineWeight k) * (ρ * Real.besselJ 0 (besselRoot k * ρ)) :=
      funext fun ρ ↦ by unfold oneApprox; rw [Finset.mul_sum]; congr 1; ext k; ring
    rw [hsum, intervalIntegral_finset_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_mul_besselJ_zero_besselRoot,
        shorelineWeight_def]
      field_simp [besselRoot_ne_zero k, besselJ_one_besselRoot_ne_zero k]
    · intro k _
      exact (continuous_const.mul (continuous_id.mul
        (hcont0.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  have hint_sq : ∫ ρ in (0 : ℝ)..1, ρ * (oneApprox N ρ) ^ 2 =
      2 * ∑ k ∈ Finset.range N, ((besselRoot k) ^ 2)⁻¹ := by
    have hprod : (fun ρ : ℝ ↦ ρ * (oneApprox N ρ) ^ 2) = fun ρ ↦
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ((-shorelineWeight k) * (-shorelineWeight m)) *
            (ρ * Real.besselJ 0 (besselRoot k * ρ) * Real.besselJ 0 (besselRoot m * ρ)) :=
      funext fun ρ ↦ by
        unfold oneApprox
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hprod, intervalIntegral_finset_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [intervalIntegral_finset_sum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_mul_besselJ_zero_orthog]
        have hite : ∀ m ∈ Finset.range N,
            (-shorelineWeight k * -shorelineWeight m) *
              (if k = m then Real.besselJ 1 (besselRoot k) ^ 2 / 2 else 0) =
              if m = k then 2 * ((besselRoot k) ^ 2)⁻¹ else 0 := fun m _ ↦ by
          by_cases hkm : m = k
          · subst hkm
            simp only [↓reduceIte, shorelineWeight_def]
            field_simp [besselRoot_ne_zero m, besselJ_one_besselRoot_ne_zero m]
          · have hmk : k ≠ m := fun h ↦ hkm h.symm
            simp [hkm, hmk]
        rw [Finset.sum_congr rfl hite,
          Finset.sum_ite_eq' _ _ (fun _ ↦ 2 * ((besselRoot k) ^ 2)⁻¹),
          ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]
      · intro m _
        exact (continuous_const.mul ((continuous_id.mul
          (hcont0.comp (continuous_const.mul continuous_id))).mul
            (hcont0.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
    · intro k _
      exact (by fun_prop : Continuous fun ρ ↦ ∑ m ∈ Finset.range N,
        ((-shorelineWeight k) * (-shorelineWeight m)) *
          (ρ * Real.besselJ 0 (besselRoot k * ρ) *
            Real.besselJ 0 (besselRoot m * ρ))).intervalIntegrable 0 1
  rw [hexp, intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    hint_id, hint_lin, hint_sq]
  ring

private lemma hasSum_inv_sq_besselRoot :
    HasSum (fun k : ℕ ↦ ((besselRoot k) ^ 2)⁻¹) (1 / 4) := by
  have hray := Real.besselRayleighSum_one (ν := 0) (by norm_num)
  have hs := (Real.summable_inv_sq_besselJOrderZero_pow (ν := 0) (by norm_num)
    (m := 1) le_rfl).hasSum
  rw [← Real.besselRayleighSum_def 0 1, hray] at hs
  norm_num at hs
  exact hs.congr_fun fun k ↦ by simp [besselRoot_eq_besselJOrderZero]

private lemma radialVolterra_one (r : ℝ) :
    radialVolterra (fun _ ↦ 1) r = (1 - r ^ 2) / 4 := by
  dsimp only [radialVolterra]
  have hinner : ∫ u in (0 : ℝ)..1, u * (1 : ℝ) = 1 / 2 := by
    simp only [mul_one, integral_id]
    norm_num
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

private lemma radialVolterra_oneApprox_eq (N : ℕ) (r : ℝ) :
    radialVolterra (oneApprox N) r =
      ∑ k ∈ Finset.range N,
        (-shorelineWeight k) * (Real.besselJ 0 (besselRoot k * r) / (besselRoot k) ^ 2) := by
  have hcont0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  induction N with
  | zero => simp [oneApprox, radialVolterra]
  | succ m ih =>
    have hcm : Continuous (oneApprox m) := by unfold oneApprox; fun_prop
    have hterm : Continuous (fun ρ : ℝ ↦
        (-shorelineWeight m) * Real.besselJ 0 (besselRoot m * ρ)) := by fun_prop
    have hstep : oneApprox (m + 1) =
        fun ρ ↦ oneApprox m ρ + (-shorelineWeight m) * Real.besselJ 0 (besselRoot m * ρ) :=
      funext fun ρ ↦ Finset.sum_range_succ _ m
    have hV_term : radialVolterra
        (fun ρ ↦ (-shorelineWeight m) * Real.besselJ 0 (besselRoot m * ρ)) r =
        (-shorelineWeight m) *
          (Real.besselJ 0 (besselRoot m * r) / (besselRoot m) ^ 2) := by
      dsimp only [radialVolterra]
      have hin : ∀ t : ℝ, t * (∫ u in (0 : ℝ)..1,
          u * ((-shorelineWeight m) * Real.besselJ 0 (besselRoot m * (t * u)))) =
          (-shorelineWeight m) *
            (t * ∫ u in (0 : ℝ)..1, u * Real.besselJ 0 (besselRoot m * (t * u))) :=
        fun t ↦ by
          simp_rw [show ∀ u : ℝ,
            u * ((-shorelineWeight m) * Real.besselJ 0 (besselRoot m * (t * u))) =
            (-shorelineWeight m) *
              (u * Real.besselJ 0 (besselRoot m * (t * u))) from fun _ ↦ by ring,
            intervalIntegral.integral_const_mul]
          ring
      simp_rw [hin, intervalIntegral.integral_const_mul]
      exact congrArg ((-shorelineWeight m) * ·) (radialVolterra_besselMode m r)
    rw [hstep, radialVolterra_add hcm hterm, ih, hV_term, Finset.sum_range_succ]

private lemma tendsto_radialVolterra_oneApprox {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ radialVolterra (oneApprox N) r) atTop
      (𝓝 (radialVolterra (fun _ ↦ 1) r)) := by
  have hsq_lim : Tendsto (fun N : ℕ ↦ ∫ ρ in (0 : ℝ)..1, ρ * (1 - oneApprox N ρ) ^ 2)
      atTop (𝓝 0) := by
    simp_rw [weighted_sq_sub_oneApprox]
    have ht := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      (hasSum_inv_sq_besselRoot.tendsto_sum_nat.const_mul 2)
    have h0 : (1 / 2 : ℝ) - 2 * (1 / 4) = 0 := by norm_num
    rwa [h0] at ht
  have hcont0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have hdiff_lim : Tendsto
      (fun N : ℕ ↦ radialVolterra (fun ρ ↦ 1 - oneApprox N ρ) r) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using (Real.continuous_sqrt.tendsto 0).comp hsq_lim)
    rw [Real.norm_eq_abs]
    have hcontN : Continuous (fun ρ : ℝ ↦ 1 - oneApprox N ρ) := by
      unfold oneApprox
      exact continuous_const.sub (by fun_prop)
    exact abs_radialVolterra_le_sqrt_weighted_sq hcontN hr
  have heq : ∀ N : ℕ, radialVolterra (oneApprox N) r =
      radialVolterra (fun _ ↦ 1) r - radialVolterra (fun ρ ↦ 1 - oneApprox N ρ) r := fun N ↦ by
    have hcN : Continuous (oneApprox N) := by
      unfold oneApprox; fun_prop
    rw [radialVolterra_sub continuous_const hcN]; ring
  simp_rw [heq]
  simpa using (tendsto_const_nhds (x := radialVolterra (fun _ ↦ 1) r)).sub hdiff_lim

private lemma eq_zero_of_radialVolterra_eigen {D : ℝ → ℝ} (hD_cont : Continuous D) (μ : ℝ)
    (heq : ∀ r ∈ Icc (0 : ℝ) 1, D r = -μ ^ 2 * radialVolterra D r) :
    EqOn D 0 (Icc (0 : ℝ) 1) := by
  let Q : ℝ → ℝ := fun t ↦ ∫ ρ in (0 : ℝ)..t, ρ * D ρ
  let E : ℝ → ℝ := fun t ↦ (-μ ^ 2 * radialVolterra D t) * Q t
  have hQ_deriv : ∀ t : ℝ, HasDerivAt Q (t * D t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_id.mul hD_cont).intervalIntegrable 0 t)
      (continuous_id.mul hD_cont).aestronglyMeasurable.stronglyMeasurableAtFilter
      (continuous_id.mul hD_cont).continuousAt
  have hE_deriv_pos : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt E ((μ ^ 2 / t) * (Q t) ^ 2 + t * (D t) ^ 2) t := fun t ht ↦ by
    have hd1 := (hasDerivAt_radialVolterra hD_cont t).const_mul (-μ ^ 2)
    have hprod := hd1.mul (hQ_deriv t)
    refine hprod.congr_deriv ?_
    have hinner := radialVolterra_inner_eq (g := D) ht.1.ne'
    have hDr : -μ ^ 2 * radialVolterra D t = D t := (heq t ⟨ht.1.le, ht.2.le⟩).symm
    rw [show -μ ^ 2 * -(t * ∫ u in (0 : ℝ)..1, u * D (t * u)) =
      μ ^ 2 * (t * ∫ u in (0 : ℝ)..1, u * D (t * u)) by ring, hinner, hDr]
    dsimp only [Q]
    field_simp [ht.1.ne']
  have hE_cont : Continuous E :=
    (continuous_const.mul (continuous_radialVolterra hD_cont)).mul
      (continuous_iff_continuousAt.mpr fun t ↦ (hQ_deriv t).continuousAt)
  have hE0 : E 0 = 0 := by simp [E, Q]
  have hE1 : E 1 = 0 := by simp [E, radialVolterra_one_right]
  have hmono : MonotoneOn E (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hE_cont.continuousOn
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hE_deriv_pos t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hE_deriv_pos t ht).deriv]
        have ht0 : 0 < t := ht.1
        positivity
  have hE_zero : ∀ t ∈ Icc (0 : ℝ) 1, E t = 0 := fun t ht ↦
    le_antisymm (hE1 ▸ hmono ht ⟨zero_le_one, le_rfl⟩ ht.2)
      (hE0 ▸ hmono ⟨le_rfl, zero_le_one⟩ ht ht.1)
  have hD_pos_zero : ∀ t ∈ Ioo (0 : ℝ) 1, D t = 0 := fun t ht ↦ by
    have hev : E =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun y hy ↦ hE_zero y ⟨hy.1.le, hy.2.le⟩
    have hd0 : (μ ^ 2 / t) * (Q t) ^ 2 + t * (D t) ^ 2 = 0 := by
      have h := (hE_deriv_pos t ht).deriv
      rw [hev.deriv_eq, deriv_const] at h
      exact h.symm
    have hnn1 : 0 ≤ (μ ^ 2 / t) * (Q t) ^ 2 :=
      mul_nonneg (div_nonneg (sq_nonneg μ) ht.1.le) (sq_nonneg _)
    have hnn2 : 0 ≤ t * (D t) ^ 2 := mul_nonneg ht.1.le (sq_nonneg _)
    have hsq0 : (D t) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith : t * (D t) ^ 2 = 0)).resolve_left ht.1.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hD1 : D 1 = 0 := by rw [heq 1 ⟨zero_le_one, le_rfl⟩, radialVolterra_one_right, mul_zero]
  have hD0 : D 0 = 0 := by
    have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hlim1 : Tendsto (fun n : ℕ ↦ D (1 / ((n : ℝ) + 2))) atTop (𝓝 (D 0)) :=
      (hD_cont.tendsto 0).comp hseq
    have hlim2 : Tendsto (fun n : ℕ ↦ D (1 / ((n : ℝ) + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n ↦ (hD_pos_zero _ ⟨by positivity,
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩).symm
    exact tendsto_nhds_unique hlim1 hlim2
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · exact hD0
  · rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · exact hD1
    · exact hD_pos_zero r ⟨hr0, hr1⟩

/-! ### 3. Exact Bessel Reciprocal Identity and Non-Vanishing on `{Re(s) > 0}` -/

private lemma shorelineTransfer_real_eq_inv_besselJNormalized {σ_L s : ℝ}
    (hσ : 0 < σ_L) (hs : 0 < s) :
    shorelineTransfer σ_L (s : ℂ) =
      (Complex.besselJNormalized 0 (-4 * (σ_L : ℂ) * (s : ℂ) ^ 2))⁻¹ := by
  set μ : ℝ := 2 * Real.sqrt σ_L * s
  have hμ_sq : μ ^ 2 = 4 * σ_L * s ^ 2 := by
    dsimp only [μ]; rw [mul_pow, mul_pow, Real.sq_sqrt hσ.le]; ring
  have hF_ne_c : Complex.besselJNormalized 0 ((-μ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := (Complex.besselJNormalized_eq_zero_iff (ν := 0) (by norm_num) _).mp h0
    have hre := congrArg Complex.re hk
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hre
    have hpos : 0 < Real.besselJOrderZero 0 (k + 1) ^ 2 :=
      sq_pos_of_pos (Real.besselJOrderZero_pos (by norm_num) (Nat.succ_pos k))
    nlinarith [sq_nonneg μ]
  have hF_ne : Real.besselJNormalized 0 (-μ ^ 2) ≠ 0 := by
    intro hr0
    apply hF_ne_c
    have hre := Real.besselJNormalized_eq_re 0 (-μ ^ 2)
    have him := Complex.besselJNormalized_ofReal_im 0 (-μ ^ 2)
    simp only [Complex.ofReal_zero] at hre him
    exact Complex.ext (by rw [← hre, hr0, Complex.zero_re]) (by rw [him, Complex.zero_im])
  let c : ℕ → ℝ := fun k ↦ s ^ 2 * shorelineWeight k / (shorelineFreq σ_L k + s ^ 2)
  have hc_le : ∀ k : ℕ, |c k| ≤ s ^ 2 * (|shorelineWeight k| / shorelineFreq σ_L k) := fun k ↦ by
    dsimp only [c]
    have ha := shorelineFreq_pos hσ k
    have hden : 0 < shorelineFreq σ_L k + s ^ 2 := add_pos ha (sq_pos_of_pos hs)
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hs), abs_of_pos hden, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (abs_nonneg _) ha (by linarith [sq_nonneg s])) (sq_nonneg s)
  have hc_sum : Summable (fun k : ℕ ↦ |c k|) :=
    ((summable_abs_shorelineWeight_div_freq hσ).mul_left (s ^ 2)).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) hc_le
  let S_N : ℕ → ℝ → ℝ := fun N ρ ↦ ∑ k ∈ Finset.range N, c k * Real.besselJ 0 (besselRoot k * ρ)
  let S : ℝ → ℝ := fun ρ ↦ ∑' k : ℕ, c k * Real.besselJ 0 (besselRoot k * ρ)
  have hcont0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  have hS_unif : TendstoUniformly S_N S atTop := by
    rw [← tendstoUniformlyOn_univ]
    refine tendstoUniformlyOn_tsum_nat hc_sum fun k ρ _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hJ : |Real.besselJ 0 (besselRoot k * ρ)| ≤ 1 := by
      simpa using Real.abs_besselJ_natCast_le_one 0 (besselRoot k * ρ)
    exact (mul_le_mul_of_nonneg_left hJ (abs_nonneg _)).trans_eq (mul_one _)
  have hS_cont : Continuous S :=
    hS_unif.continuous (Eventually.of_forall fun N ↦ by dsimp only [S_N]; fun_prop).frequently
  have hSN_eq : ∀ (N : ℕ) (r : ℝ),
      S_N N r + μ ^ 2 * (radialVolterra (S_N N) r + radialVolterra (oneApprox N) r) = 0 :=
    fun N r ↦ by
      have hV_SN : radialVolterra (S_N N) r =
          ∑ k ∈ Finset.range N,
            c k * (Real.besselJ 0 (besselRoot k * r) / (besselRoot k) ^ 2) := by
        induction N with
        | zero => simp [S_N, radialVolterra]
        | succ m ih =>
          have hcm : Continuous (S_N m) := by dsimp only [S_N]; fun_prop
          have hterm : Continuous (fun ρ : ℝ ↦ c m * Real.besselJ 0 (besselRoot m * ρ)) := by
            fun_prop
          have hstep : S_N (m + 1) = fun ρ ↦ S_N m ρ + c m * Real.besselJ 0 (besselRoot m * ρ) :=
            funext fun ρ ↦ Finset.sum_range_succ _ m
          have hV_term : radialVolterra (fun ρ ↦ c m * Real.besselJ 0 (besselRoot m * ρ)) r =
              c m * (Real.besselJ 0 (besselRoot m * r) / (besselRoot m) ^ 2) := by
            dsimp only [radialVolterra]
            have hin : ∀ t : ℝ, t * (∫ u in (0 : ℝ)..1,
                u * (c m * Real.besselJ 0 (besselRoot m * (t * u)))) =
                c m * (t * ∫ u in (0 : ℝ)..1, u * Real.besselJ 0 (besselRoot m * (t * u))) :=
              fun t ↦ by
                simp_rw [show ∀ u : ℝ, u * (c m * Real.besselJ 0 (besselRoot m * (t * u))) =
                  c m * (u * Real.besselJ 0 (besselRoot m * (t * u))) from fun _ ↦ by ring,
                  intervalIntegral.integral_const_mul]
                ring
            simp_rw [hin, intervalIntegral.integral_const_mul]
            exact congrArg (c m * ·) (radialVolterra_besselMode m r)
          rw [hstep, radialVolterra_add hcm hterm, ih, hV_term, Finset.sum_range_succ]
      rw [hV_SN, radialVolterra_oneApprox_eq N r, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have ha_pos := shorelineFreq_pos hσ k
      have hden_pos : 0 < shorelineFreq σ_L k + s ^ 2 := by positivity
      have hrk : besselRoot k ≠ 0 := besselRoot_ne_zero k
      dsimp only [S_N, c]
      rw [hμ_sq, shorelineFreq_def]
      field_simp [hσ.ne', hrk, hden_pos.ne']
      ring
  have hS_eq : ∀ r ∈ Icc (0 : ℝ) 1,
      S r + μ ^ 2 * radialVolterra (fun ρ ↦ S ρ + 1) r = 0 := fun r hr ↦ by
    have hV_SN_lim : Tendsto (fun N : ℕ ↦ radialVolterra (S_N N) r) atTop
        (𝓝 (radialVolterra S r)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp hS_unif (ε / 2) (half_pos hε)] with N hN
      have hcontN : Continuous (S_N N) := by dsimp only [S_N]; fun_prop
      rw [Real.dist_eq, ← radialVolterra_sub hcontN hS_cont]
      have hle := abs_radialVolterra_le_sup (g := fun ρ ↦ S_N N ρ - S ρ) (half_pos hε).le
        (fun ρ _ ↦ by
          have h := hN ρ
          rw [Real.dist_eq, abs_sub_comm] at h
          exact h.le) hr
      linarith
    have hlim := (hS_unif.tendsto_at r).add
      ((hV_SN_lim.add (tendsto_radialVolterra_oneApprox hr)).const_mul (μ ^ 2))
    rw [← radialVolterra_add hS_cont continuous_const r] at hlim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N ↦ (hSN_eq N r).symm)
  let w_μ : ℝ → ℝ :=
    fun ρ ↦ Real.besselJNormalized 0 (-μ ^ 2 * ρ ^ 2) / Real.besselJNormalized 0 (-μ ^ 2) - 1
  have hw_cont : Continuous w_μ := by
    have hbn_cont : Continuous (Real.besselJNormalized 0) := by
      rw [funext fun x ↦ Real.besselJNormalized_eq_re 0 x]
      exact Complex.continuous_re.comp
        ((Complex.differentiable_besselJNormalized 0).continuous.comp Complex.continuous_ofReal)
    exact ((hbn_cont.comp (continuous_const.mul (continuous_pow 2))).div_const _).sub
      continuous_const
  have hw_eq : ∀ r : ℝ, w_μ r + μ ^ 2 * radialVolterra (fun ρ ↦ w_μ ρ + 1) r = 0 := fun r ↦ by
    have hsimp : (fun ρ : ℝ ↦ w_μ ρ + 1) =
        fun ρ ↦ (Real.besselJNormalized 0 (-μ ^ 2))⁻¹ *
          Real.besselJNormalized 0 (-μ ^ 2 * ρ ^ 2) :=
      funext fun ρ ↦ by dsimp only [w_μ]; ring
    have hscale : radialVolterra (fun ρ ↦ w_μ ρ + 1) r =
        (Real.besselJNormalized 0 (-μ ^ 2))⁻¹ *
          radialVolterra (fun ρ ↦ Real.besselJNormalized 0 (-μ ^ 2 * ρ ^ 2)) r := by
      rw [hsimp]
      dsimp only [radialVolterra]
      have hin : ∀ t : ℝ, t * (∫ u in (0 : ℝ)..1,
          u * ((Real.besselJNormalized 0 (-μ ^ 2))⁻¹ *
            Real.besselJNormalized 0 (-μ ^ 2 * (t * u) ^ 2))) =
          (Real.besselJNormalized 0 (-μ ^ 2))⁻¹ *
            (t * ∫ u in (0 : ℝ)..1, u * Real.besselJNormalized 0 (-μ ^ 2 * (t * u) ^ 2)) :=
        fun t ↦ by
          simp_rw [show ∀ u : ℝ, u * ((Real.besselJNormalized 0 (-μ ^ 2))⁻¹ *
              Real.besselJNormalized 0 (-μ ^ 2 * (t * u) ^ 2)) =
            (Real.besselJNormalized 0 (-μ ^ 2))⁻¹ *
              (u * Real.besselJNormalized 0 (-μ ^ 2 * (t * u) ^ 2)) from fun _ ↦ by ring,
            intervalIntegral.integral_const_mul]
          ring
      simp_rw [hin, intervalIntegral.integral_const_mul]
    rw [hscale]
    have hvol := radialVolterra_besselJNormalized μ r
    set A : ℝ := Real.besselJNormalized 0 (-μ ^ 2)
    set B : ℝ := Real.besselJNormalized 0 (-μ ^ 2 * r ^ 2)
    set V : ℝ := radialVolterra (fun ρ ↦ Real.besselJNormalized 0 (-μ ^ 2 * ρ ^ 2)) r
    change (B / A - 1) + μ ^ 2 * (A⁻¹ * V) = 0
    have hvol' : μ ^ 2 * V = A - B := hvol
    have hA : A ≠ 0 := hF_ne
    rw [show (B / A - 1) + μ ^ 2 * (A⁻¹ * V) = A⁻¹ * (B - A + μ ^ 2 * V) by field_simp [hA], hvol']
    ring
  have hD_zero := eq_zero_of_radialVolterra_eigen (hw_cont.sub hS_cont) μ fun r hr ↦ by
    have h1 := hw_eq r
    have h2 := hS_eq r hr
    have hlin : radialVolterra (fun ρ ↦ w_μ ρ - S ρ) r =
        radialVolterra (fun ρ ↦ w_μ ρ + 1) r - radialVolterra (fun ρ ↦ S ρ + 1) r := by
      rw [← radialVolterra_sub (by fun_prop : Continuous fun ρ ↦ w_μ ρ + 1)
        (by fun_prop : Continuous fun ρ ↦ S ρ + 1)]
      exact congrFun (congrArg radialVolterra (funext fun _ ↦ by ring)) r
    change w_μ r - S r = -μ ^ 2 * radialVolterra (fun ρ ↦ w_μ ρ - S ρ) r
    rw [hlin]
    linarith
  have h0_eq : w_μ 0 = S 0 :=
    sub_eq_zero.mp (hD_zero (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩))
  have hw0 : w_μ 0 = (Real.besselJNormalized 0 (-μ ^ 2))⁻¹ - 1 := by
    dsimp only [w_μ]
    rw [zero_pow two_ne_zero, mul_zero, Real.besselJNormalized_zero (by norm_num), one_div]
  have hS0 : S 0 = ∑' k : ℕ, c k := by
    dsimp only [S]
    refine tsum_congr fun k ↦ ?_
    rw [mul_zero, show Real.besselJ (0 : ℝ) 0 = 1 by simp, mul_one]
  have hreal_id : (∑' k : ℕ, c k) + 1 = (Real.besselJNormalized 0 (-μ ^ 2))⁻¹ := by
    linarith [h0_eq, hw0, hS0]
  have hcast_lhs : shorelineTransfer σ_L (s : ℂ) = (((∑' k : ℕ, c k) + 1 : ℝ) : ℂ) := by
    rw [shorelineTransfer_def, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_tsum]
    congr 1
    have htsum_mul : (s : ℂ) ^ 2 *
        (∑' k : ℕ, (shorelineWeight k : ℂ) / ((shorelineFreq σ_L k : ℂ) + (s : ℂ) ^ 2)) =
        ∑' k : ℕ, (s : ℂ) ^ 2 *
          ((shorelineWeight k : ℂ) / ((shorelineFreq σ_L k : ℂ) + (s : ℂ) ^ 2)) :=
      tsum_mul_left.symm
    rw [htsum_mul]
    refine tsum_congr fun k ↦ ?_
    dsimp only [c]
    push_cast; ring
  have hcast_F : Complex.besselJNormalized 0 (-4 * (σ_L : ℂ) * (s : ℂ) ^ 2) =
      (Real.besselJNormalized 0 (-μ ^ 2) : ℂ) := by
    have harg : -4 * (σ_L : ℂ) * (s : ℂ) ^ 2 = ((-(μ ^ 2) : ℝ) : ℂ) := by
      rw [hμ_sq]; push_cast; ring
    rw [harg]
    exact Complex.ext (Real.besselJNormalized_eq_re 0 (-(μ ^ 2))).symm
      (Complex.besselJNormalized_ofReal_im 0 (-(μ ^ 2)))
  rw [hcast_lhs, hreal_id, hcast_F, Complex.ofReal_inv]

/-- Non-vanishing of `Complex.besselJNormalized 0 (-4 * σ_L * s ^ 2)` throughout the open right
half-plane $\{s \in \mathbb{C} : 0 < \mathrm{Re}(s)\}$ for $\sigma_L > 0$. -/
theorem besselJNormalized_shoreline_ne_zero {σ_L : ℝ} (hσ : 0 < σ_L) {s : ℂ} (hs : 0 < s.re) :
    Complex.besselJNormalized 0 (-4 * (σ_L : ℂ) * s ^ 2) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := (Complex.besselJNormalized_eq_zero_iff (ν := 0) (by norm_num) _).mp h0
  set r : ℝ := Real.besselJOrderZero 0 (k + 1)
  have hr_pos : 0 < r := Real.besselJOrderZero_pos (by norm_num) (Nat.succ_pos k)
  have him := congrArg Complex.im hk
  have hre := congrArg Complex.re hk
  rw [← Complex.ofReal_pow, Complex.ofReal_im,
    show (-4 * (σ_L : ℂ) * s ^ 2) = ((-4 * σ_L : ℝ) : ℂ) * (s * s) by push_cast; ring,
    Complex.im_ofReal_mul, Complex.mul_im] at him
  have hsim : s.im = 0 := by
    have hmul : (-8 * σ_L * s.re) * s.im = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (show -8 * σ_L * s.re ≠ 0 by
      nlinarith [mul_pos hσ hs])
  rw [← Complex.ofReal_pow, Complex.ofReal_re,
    show (-4 * (σ_L : ℂ) * s ^ 2) = ((-4 * σ_L : ℝ) : ℂ) * (s * s) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.mul_re, hsim] at hre
  nlinarith [sq_pos_of_pos hs, sq_pos_of_pos hr_pos]

/-- Exact reciprocal Bessel representation of the shoreline transfer multiplier on
$\{s \in \mathbb{C} : 0 < \mathrm{Re}(s)\}$ for $\sigma_L > 0$:
$T_{\sigma_L}(s) = \bigl(F_0(-4 \sigma_L s^2)\bigr)^{-1}$. -/
theorem shorelineTransfer_eq_inv_besselJNormalized {σ_L : ℝ} (hσ : 0 < σ_L)
    {s : ℂ} (hs : 0 < s.re) :
    shorelineTransfer σ_L s = (Complex.besselJNormalized 0 (-4 * (σ_L : ℂ) * s ^ 2))⁻¹ := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let g : ℂ → ℂ := fun z ↦ (Complex.besselJNormalized 0 (-4 * (σ_L : ℂ) * z ^ 2))⁻¹
  have hg_diff : DifferentiableOn ℂ g U :=
    (((Complex.differentiable_besselJNormalized 0).comp
      ((differentiable_const (-4 * (σ_L : ℂ))).mul (differentiable_id.pow 2))).differentiableOn
      ).inv fun z hz ↦ besselJNormalized_shoreline_ne_zero hσ hz
  have hf_ana : AnalyticOnNhd ℂ (shorelineTransfer σ_L) U :=
    (differentiableOn_shorelineTransfer hσ).analyticOnNhd hU_open
  have hg_ana : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  let seq : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · have hr : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
        simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [seq, Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hr
    · simp only [seq, mem_compl_iff, mem_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), shorelineTransfer σ_L z = g z :=
    hseq_tend.frequently (Eventually.frequently (Eventually.of_forall fun n ↦
      shorelineTransfer_real_eq_inv_besselJNormalized hσ (by positivity)))
  exact hf_ana.eqOn_of_preconnected_of_frequently_eq hg_ana hU_conn h1_mem hfreq hs

/-- The shoreline transfer multiplier `shorelineTransfer σ_L s` never vanishes in the open right
half-plane $\{s \in \mathbb{C} : 0 < \mathrm{Re}(s)\}$ when $\sigma_L > 0$. -/
theorem shorelineTransfer_ne_zero {σ_L : ℝ} (hσ : 0 < σ_L) {s : ℂ} (hs : 0 < s.re) :
    shorelineTransfer σ_L s ≠ 0 := by
  rw [shorelineTransfer_eq_inv_besselJNormalized hσ hs]
  exact inv_ne_zero (besselJNormalized_shoreline_ne_zero hσ hs)

/-- Exact frequency-domain inversion formula for the virtual-buoy hodograph potential on
$\{s \in \mathbb{C} : 0 < \mathrm{Re}(s)\}$:
$\mathcal{L}\{\psi_b\}(s) = \mathcal{L}\{\psi_{\mathrm{sh}}\}(s)
\bigl(T_{\sigma_L}(s)\bigr)^{-1}$. -/
theorem laplaceTransform_buoyPsi_eq_div_shorelineTransfer {σ_L M : ℝ} (hσ : 0 < σ_L)
    {ψ_b : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ_b) (hψ0 : ψ_b 0 = 0) (hdψ0 : deriv ψ_b 0 = 0)
    (hbdd : ∀ τ ∈ Ici (0 : ℝ), |iteratedDeriv 2 ψ_b τ| ≤ M) {s : ℂ} (hs : 0 < s.re) :
    laplaceTransform ψ_b s =
      laplaceTransform (shorelinePsi σ_L ψ_b) s * (shorelineTransfer σ_L s)⁻¹ := by
  rw [laplaceTransform_shorelinePsi hσ hψ hψ0 hdψ0 hbdd hs,
    mul_inv_cancel_right₀ (shorelineTransfer_ne_zero hσ hs)]

/-! ### 4. Fourier–Bessel Green's-Function Series Identities -/

/-- Exact Fourier–Bessel Green's-function series identity on $[0, \sigma_L]$ for $\sigma_L > 0$:
$\sum_{k = 0}^\infty \frac{b_{k + 1}}{a_{k + 1}}
J_0\bigl(j_{k + 1} \sqrt{\sigma / \sigma_L}\bigr) = \sigma - \sigma_L$. -/
theorem tsum_shorelineWeight_div_freq_mul_besselJ {σ_L : ℝ} (hσL : 0 < σ_L) {σ : ℝ}
    (hσ : σ ∈ Icc 0 σ_L) :
    (∑' k : ℕ, (shorelineWeight k / shorelineFreq σ_L k) *
      Real.besselJ 0 (besselRoot k * Real.sqrt (σ / σ_L))) = σ - σ_L := by
  set r : ℝ := Real.sqrt (σ / σ_L)
  have hr_mem : r ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_one hσL).mpr hσ.2)⟩
  have hr_sq : r ^ 2 = σ / σ_L := Real.sq_sqrt (div_nonneg hσ.1 hσL.le)
  let g : ℕ → ℝ := fun k ↦
    (shorelineWeight k / shorelineFreq σ_L k) * Real.besselJ 0 (besselRoot k * r)
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded (summable_abs_shorelineWeight_div_freq hσL) fun k ↦ ?_
    have ha_pos := shorelineFreq_pos hσL k
    have hJ0 : |Real.besselJ 0 (besselRoot k * r)| ≤ 1 := by
      simpa using Real.abs_besselJ_natCast_le_one 0 (besselRoot k * r)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ha_pos]
    exact (mul_le_mul_of_nonneg_left hJ0 (div_nonneg (abs_nonneg _) ha_pos.le)).trans_eq
      (mul_one _)
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, g k) atTop (𝓝 (σ - σ_L)) := by
    have hV := (tendsto_radialVolterra_oneApprox hr_mem).const_mul (-4 * σ_L)
    rw [radialVolterra_one, hr_sq,
      show (-4 * σ_L) * ((1 - σ / σ_L) / 4) = σ - σ_L by field_simp [hσL.ne']; ring] at hV
    refine hV.congr fun N ↦ ?_
    rw [radialVolterra_oneApprox_eq N r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    rw [shorelineFreq_def]
    field_simp [hσL.ne', besselRoot_ne_zero k]
  exact tendsto_nhds_unique hg_sum.hasSum.tendsto_sum_nat hlim

/-- Differentiated Fourier–Bessel Green's-function series identity on $(0, \sigma_L]$ for
$\sigma_L > 0$:
$\frac{1}{2 \sigma_L} \sqrt{\frac{\sigma_L}{\sigma}}
\sum_{k = 0}^\infty j_{k + 1} \frac{b_{k + 1}}{a_{k + 1}}
J_1\bigl(j_{k + 1} \sqrt{\sigma / \sigma_L}\bigr) = -1$. -/
theorem tsum_besselRoot_mul_shorelineWeight_div_freq_mul_besselJ_one {σ_L : ℝ} (hσL : 0 < σ_L)
    {σ : ℝ} (hσ : σ ∈ Ioc 0 σ_L) :
    (1 / (2 * σ_L)) * Real.sqrt (σ_L / σ) *
      (∑' k : ℕ, besselRoot k * (shorelineWeight k / shorelineFreq σ_L k) *
        Real.besselJ 1 (besselRoot k * Real.sqrt (σ / σ_L))) = -1 := by
  rcases eq_or_lt_of_le hσ.2 with hσ_eq | hσ_lt
  · rw [hσ_eq, div_self hσL.ne', Real.sqrt_one, mul_one]
    have hterm : ∀ k : ℕ,
        besselRoot k * (shorelineWeight k / shorelineFreq σ_L k) *
          Real.besselJ 1 (besselRoot k * 1) = (-8 * σ_L) * ((besselRoot k) ^ 2)⁻¹ := fun k ↦ by
      rw [mul_one, shorelineWeight_def, shorelineFreq_def]
      field_simp [hσL.ne', besselRoot_ne_zero k, besselJ_one_besselRoot_ne_zero k]
      ring
    simp_rw [hterm, tsum_mul_left, hasSum_inv_sq_besselRoot.tsum_eq]
    field_simp [hσL.ne']
    ring
  · set σ₀ : ℝ := σ / 2
    have hσ₀_pos : 0 < σ₀ := half_pos hσ.1
    have hσ_mem : σ ∈ Ioi σ₀ := half_lt_self hσ.1
    have hσL_mem : σ_L ∈ Ioi σ₀ := hσ_mem.trans hσ_lt
    set Cσ : ℝ := 1 / (2 * σ_L * Real.sqrt (σ₀ / σ_L))
    have hCσ_pos : 0 < Cσ := by positivity
    set r : ℝ := Real.sqrt (σ / σ_L)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hσ.1 hσL)
    have htsum := hasDerivAt_tsum_of_isPreconnected
      (u := fun k : ℕ ↦ Cσ * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k))
      (g := fun k y ↦
        (shorelineWeight k / shorelineFreq σ_L k) *
          Real.besselJ 0 (besselRoot k * Real.sqrt (y / σ_L)))
      (g' := fun k y ↦
        -((shorelineWeight k / shorelineFreq σ_L k) * besselRoot k *
            Real.besselJ 1 (besselRoot k * Real.sqrt (y / σ_L))) /
          (2 * σ_L * Real.sqrt (y / σ_L)))
      ((summable_besselRoot_mul_abs_shorelineWeight_div_freq hσL).mul_left Cσ)
      isOpen_Ioi isPreconnected_Ioi
      (fun k y (hy : σ₀ < y) ↦ by
        have hy_pos : 0 < y := hσ₀_pos.trans hy
        have hq_pos : 0 < y / σ_L := div_pos hy_pos hσL
        have harg : HasDerivAt (fun x : ℝ ↦ besselRoot k * Real.sqrt (x / σ_L))
            (besselRoot k * (1 / (2 * Real.sqrt (y / σ_L)) * (1 / σ_L))) y :=
          (((Real.hasDerivAt_sqrt hq_pos.ne').comp y
            ((hasDerivAt_id' y).div_const σ_L)).const_mul (besselRoot k)).congr_deriv
            (by simp [one_div])
        refine (((Real.hasDerivAt_besselJ_zero _).comp y harg).const_mul
          (shorelineWeight k / shorelineFreq σ_L k)).congr_deriv ?_
        have hsq_ne : Real.sqrt (y / σ_L) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
        field_simp [hσL.ne', hsq_ne])
      (fun k y (hy : σ₀ < y) ↦ by
        have hy_pos : 0 < y := hσ₀_pos.trans hy
        have hsf := shorelineFreq_pos hσL k
        have hrk := besselRoot_pos k
        have hden_pos : 0 < 2 * σ_L * Real.sqrt (y / σ_L) := by positivity
        have hden_le : 2 * σ_L * Real.sqrt (σ₀ / σ_L) ≤ 2 * σ_L * Real.sqrt (y / σ_L) :=
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hy.le hσL.le)) (by positivity)
        have hinv_le : 1 / (2 * σ_L * Real.sqrt (y / σ_L)) ≤ Cσ :=
          one_div_le_one_div_of_le (by positivity) hden_le
        have hJ1 : |Real.besselJ 1 (besselRoot k * Real.sqrt (y / σ_L))| ≤ 1 := by
          simpa using Real.abs_besselJ_natCast_le_one 1 (besselRoot k * Real.sqrt (y / σ_L))
        have hupp_nn : 0 ≤ (|shorelineWeight k| / shorelineFreq σ_L k) * besselRoot k :=
          mul_nonneg (div_nonneg (abs_nonneg _) hsf.le) hrk.le
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_mul, abs_div, abs_of_pos hsf,
          abs_of_pos hrk, abs_of_pos hden_pos, div_eq_mul_inv, ← one_div]
        calc (|shorelineWeight k| / shorelineFreq σ_L k) * besselRoot k *
                |Real.besselJ 1 (besselRoot k * Real.sqrt (y / σ_L))| *
                (1 / (2 * σ_L * Real.sqrt (y / σ_L)))
            ≤ ((|shorelineWeight k| / shorelineFreq σ_L k) * besselRoot k * 1) * Cσ :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hJ1 hupp_nn)
                hinv_le (one_div_nonneg.mpr hden_pos.le) (mul_nonneg hupp_nn zero_le_one)
          _ = Cσ * (besselRoot k * |shorelineWeight k| / shorelineFreq σ_L k) := by ring)
      hσL_mem (by simp [div_self hσL.ne']) hσ_mem
    have hev : (fun y : ℝ ↦ ∑' k : ℕ, (shorelineWeight k / shorelineFreq σ_L k) *
        Real.besselJ 0 (besselRoot k * Real.sqrt (y / σ_L))) =ᶠ[𝓝 σ] fun y ↦ y - σ_L :=
      eventually_of_mem (Ioo_mem_nhds hσ.1 hσ_lt) fun y hy ↦
        tsum_shorelineWeight_div_freq_mul_besselJ hσL ⟨hy.1.le, hy.2.le⟩
    have hd_lin : HasDerivAt (fun y : ℝ ↦ y - σ_L) 1 σ := (hasDerivAt_id' σ).sub_const σ_L
    have hderiv_eq : (∑' k : ℕ,
        -((shorelineWeight k / shorelineFreq σ_L k) * besselRoot k *
            Real.besselJ 1 (besselRoot k * r)) / (2 * σ_L * r)) = 1 :=
      htsum.unique (hd_lin.congr_of_eventuallyEq hev)
    have hsqrt_inv : Real.sqrt (σ_L / σ) = 1 / r := by
      dsimp only [r]
      rw [show σ_L / σ = (σ / σ_L)⁻¹ by rw [inv_div], Real.sqrt_inv, one_div]
    have hfactor : ∀ k : ℕ,
        -((shorelineWeight k / shorelineFreq σ_L k) * besselRoot k *
            Real.besselJ 1 (besselRoot k * r)) / (2 * σ_L * r) =
          -((1 / (2 * σ_L)) * Real.sqrt (σ_L / σ)) *
            (besselRoot k * (shorelineWeight k / shorelineFreq σ_L k) *
              Real.besselJ 1 (besselRoot k * r)) := fun k ↦ by
      rw [hsqrt_inv]
      field_simp [hσL.ne', hr_pos.ne']
    simp_rw [hfactor, tsum_mul_left] at hderiv_eq
    linarith

end Papers.arxiv_2510_14177

end
