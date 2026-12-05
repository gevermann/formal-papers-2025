module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Random Allocation Model: Lee--Yang Electrostatics (Discrete and Continuum)

Formalization of Section 1 (Equations (2)--(6)) of `arXiv:2501.14953v1`, covering the
polynomial factorization thermodynamic potential, 2D harmonicity of the finite-size and
continuum electrostatic potentials away from the zeros, Gauss's radial-flux law around any
circle avoiding the zeros (confirming the `2π` normalization factor and refuting the `(2π)⁻¹`
factor in Eq. (6)), and the discrete Dirac measure specialization.

## Main declarations

- `Papers.arxiv_2501_14953.finiteThermoPotential_polyFromZeros_exp`,
  `Papers.arxiv_2501_14953.electrostaticPotential_polyFromZeros`,
  `Papers.arxiv_2501_14953.real_log_norm_sub_harmonic`,
  `Papers.arxiv_2501_14953.electrostaticPotential_polyFromZeros_harmonic`,
  `Papers.arxiv_2501_14953.electrostaticPotential_polyFromZeros_radialFlux`: discrete Lee--Yang
  electrostatics and Gauss radial-flux law (Eqs. (2)--(6)).
- `Papers.arxiv_2501_14953.continuumThermoPotential`,
  `Papers.arxiv_2501_14953.continuumThermoPotential_def`,
  `Papers.arxiv_2501_14953.continuumThermoPotential_apply`,
  `Papers.arxiv_2501_14953.continuumElectrostaticPotential_eq_integral`,
  `Papers.arxiv_2501_14953.continuumElectrostaticPotential_dirac`,
  `Papers.arxiv_2501_14953.continuumElectrostaticPotential_harmonic`: continuum Lee--Yang
  electrostatic potential, Dirac measure reduction, and 2D harmonicity off compact support
  (Eqs. (4)--(6)).

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Section 1
  (Equations (2)--(6), lines 53--76).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators NNReal ENNReal Topology
open Filter MeasureTheory

/-! ### 1. Finite-Size Lee--Yang Thermodynamic Potential and 2D Harmonicity -/

/-- Exponentiating `S * finiteThermoPotential` recovers the polynomial factorization
`polyFromZeros A zeros u` away from its zeros (Equations (2)--(3)). -/
theorem finiteThermoPotential_polyFromZeros_exp {S : ℕ} (hS : 1 ≤ S) {A : ℂ}
    {zeros : Fin S → ℂ} {u : ℂ} (hpoly : polyFromZeros A zeros u ≠ 0) :
    Complex.exp ((S : ℂ) * finiteThermoPotential (fun _ v ↦ polyFromZeros A zeros v) S u) =
      polyFromZeros A zeros u := by
  have hS_ne : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [finiteThermoPotential_apply, mul_div_cancel₀ _ hS_ne, Complex.exp_log hpoly]

/-- Real-valued electrostatic potential of `polyFromZeros A zeros` away from the zeros
(Equations (2), (4)--(5)):
`Φ(u) = (ln ‖A‖ + ∑ i, ln ‖1 - u / zeros i‖) / S`. -/
theorem electrostaticPotential_polyFromZeros {S : ℕ} (hS : 1 ≤ S) {A : ℂ} (hA : A ≠ 0)
    {zeros : Fin S → ℂ} (hzeros0 : ∀ i : Fin S, zeros i ≠ 0) {u : ℂ}
    (hzerosu : ∀ i : Fin S, zeros i ≠ u) :
    electrostaticPotential (finiteThermoPotential (fun _ v ↦ polyFromZeros A zeros v) S) u =
      (Real.log ‖A‖ + ∑ i : Fin S, Real.log ‖1 - u / zeros i‖) / (S : ℝ) := by
  have hfac_ne : ∀ i : Fin S, ‖1 - u / zeros i‖ ≠ 0 := fun i hnorm ↦
    hzerosu i
      ((div_eq_one_iff_eq (hzeros0 i)).mp (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm).symm
  have hnorm_prod : ‖polyFromZeros A zeros u‖ = ‖A‖ * ∏ i : Fin S, ‖1 - u / zeros i‖ := by
    rw [polyFromZeros_apply, norm_mul, norm_prod]
  have hlog_eq :
      (Complex.log (polyFromZeros A zeros u)).re =
        Real.log ‖A‖ + ∑ i : Fin S, Real.log ‖1 - u / zeros i‖ := by
    rw [Complex.log_re, hnorm_prod, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfac_ne i), Real.log_prod fun i _ ↦ hfac_ne i]
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [electrostaticPotential_apply, finiteThermoPotential_apply, div_eq_mul_inv,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, hlog_eq]
  exact (eq_div_iff hS_ne).mpr (by field_simp [hS_ne])

/-- First and second derivative of `t ↦ Real.log (Real.sqrt ((t - c)^2 + d))`. -/
private lemma hasDerivAt_log_sqrt_sq_add {c d t₀ : ℝ} (hpos : 0 < (t₀ - c) ^ 2 + d) :
    (∀ t : ℝ, 0 < (t - c) ^ 2 + d →
      HasDerivAt (fun x ↦ Real.log (Real.sqrt ((x - c) ^ 2 + d)))
        ((t - c) / ((t - c) ^ 2 + d)) t) ∧
    HasDerivAt (fun x ↦ (x - c) / ((x - c) ^ 2 + d))
      ((d - (t₀ - c) ^ 2) / ((t₀ - c) ^ 2 + d) ^ 2) t₀ := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hcont : Continuous (fun x : ℝ ↦ (x - c) ^ 2 + d) := by fun_prop
    have hev : ∀ᶠ x in nhds t,
        Real.log (Real.sqrt ((x - c) ^ 2 + d)) = (1 / 2 : ℝ) * Real.log ((x - c) ^ 2 + d) :=
      ((hcont.continuousAt (x := t)).eventually (isOpen_Ioi.mem_nhds ht)).mono fun x hx ↦ by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hx, mul_comm]
    have hinner : HasDerivAt (fun x ↦ (x - c) ^ 2 + d) (2 * (t - c)) t := by
      simpa using (((hasDerivAt_id t).sub_const c).pow 2).add_const d
    have hlog := ((Real.hasDerivAt_log ht.ne').comp t hinner).const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (((t - c) ^ 2 + d)⁻¹ * (2 * (t - c))) =
      (t - c) / ((t - c) ^ 2 + d) by field_simp [ht.ne']] at hlog
    exact hlog.congr_of_eventuallyEq hev
  · have hnum : HasDerivAt (fun x ↦ x - c) 1 t₀ := (hasDerivAt_id t₀).sub_const c
    have hden : HasDerivAt (fun x ↦ (x - c) ^ 2 + d) (2 * (t₀ - c)) t₀ := by
      simpa using (((hasDerivAt_id t₀).sub_const c).pow 2).add_const d
    have hdiv := hnum.div hden hpos.ne'
    rwa [show (1 * ((t₀ - c) ^ 2 + d) - (t₀ - c) * (2 * (t₀ - c))) /
      ((t₀ - c) ^ 2 + d) ^ 2 = (d - (t₀ - c) ^ 2) / ((t₀ - c) ^ 2 + d) ^ 2 by ring] at hdiv

/-- Second derivative of a linear combination of `Real.log (Real.sqrt ((t - c i)^2 + d i))`. -/
private lemma second_deriv_const_add_sum_log_sqrt {S : ℕ} (C k : ℝ) {c d : Fin S → ℝ}
    {t₀ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ᶠ t in nhds t₀,
      f t = C + k * ∑ i : Fin S, Real.log (Real.sqrt ((t - c i) ^ 2 + d i)))
    (hpos : ∀ i : Fin S, 0 < (t₀ - c i) ^ 2 + d i) :
    deriv (fun t' ↦ deriv f t') t₀ =
      k * ∑ i : Fin S, (d i - (t₀ - c i) ^ 2) / ((t₀ - c i) ^ 2 + d i) ^ 2 := by
  have hev_pos : ∀ᶠ t in nhds t₀, ∀ i : Fin S, 0 < (t - c i) ^ 2 + d i := by
    rw [Filter.eventually_all]; intro i
    exact ((by fun_prop : Continuous (fun t : ℝ ↦ (t - c i) ^ 2 + d i)).continuousAt
      (x := t₀)).eventually (isOpen_Ioi.mem_nhds (hpos i))
  rcases eventually_nhds_iff.mp (hf.and hev_pos) with ⟨U, hUsub, hUopen, ht₀U⟩
  have hd1_ev : deriv f =ᶠ[nhds t₀]
      fun t ↦ k * ∑ i : Fin S, (t - c i) / ((t - c i) ^ 2 + d i) := by
    filter_upwards [hUopen.mem_nhds ht₀U] with t ht
    have hf_t : f =ᶠ[nhds t]
        fun x ↦ C + k * ∑ i : Fin S, Real.log (Real.sqrt ((x - c i) ^ 2 + d i)) :=
      Filter.Eventually.mono (hUopen.mem_nhds ht) fun x hx ↦ (hUsub x hx).1
    have hsum : HasDerivAt
        (fun x ↦ C + k * ∑ i : Fin S, Real.log (Real.sqrt ((x - c i) ^ 2 + d i)))
        (k * ∑ i : Fin S, (t - c i) / ((t - c i) ^ 2 + d i)) t :=
      (HasDerivAt.const_mul k (HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_log_sqrt_sq_add (hpos i)).1 t ((hUsub t ht).2 i))).const_add C
    exact (hsum.congr_of_eventuallyEq hf_t).deriv
  have hsum2 : HasDerivAt (fun t ↦ k * ∑ i : Fin S, (t - c i) / ((t - c i) ^ 2 + d i))
      (k * ∑ i : Fin S, (d i - (t₀ - c i) ^ 2) / ((t₀ - c i) ^ 2 + d i) ^ 2) t₀ :=
    HasDerivAt.const_mul k (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_log_sqrt_sq_add (hpos i)).2)
  exact (hsum2.congr_of_eventuallyEq hd1_ev).deriv

/-- Strict positivity of `(u.re - z.re)^2 + (u.im - z.im)^2` when `u ≠ z`. -/
private lemma sq_add_sq_pos_of_ne {u z : ℂ} (h : u ≠ z) :
    0 < (u.re - z.re) ^ 2 + (u.im - z.im) ^ 2 := by
  by_contra hle; push Not at hle
  exact h (Complex.ext (sub_eq_zero.mp (by nlinarith [sq_nonneg (u.im - z.im)]))
    (sub_eq_zero.mp (by nlinarith [sq_nonneg (u.re - z.re)])))

/-- Eventually avoiding a finite tuple of complex points along a continuous real curve. -/
private lemma eventually_ne_of_continuous_at {S : ℕ} {zeros : Fin S → ℂ} {L : ℝ → ℂ}
    (hL : Continuous L) {t₀ : ℝ} (h0 : ∀ i : Fin S, zeros i ≠ L t₀) :
    ∀ᶠ t in nhds t₀, ∀ i : Fin S, zeros i ≠ L t := by
  rw [Filter.eventually_all]; intro i
  exact Filter.Eventually.mono ((hL.continuousAt (x := t₀)).eventually
    (isOpen_compl_singleton.mem_nhds (h0 i).symm)) fun _ h ↦ Ne.symm h

/-- Two-dimensional harmonicity of `u ↦ Real.log ‖u - z0‖` away from `z0` (Equation (6)). -/
theorem real_log_norm_sub_harmonic {z0 u : ℂ} (hu : u ≠ z0) :
    let φ : ℝ → ℝ → ℝ := fun x y ↦ Real.log ‖(x : ℂ) + (y : ℂ) * Complex.I - z0‖
    deriv (fun x' ↦ deriv (fun x ↦ φ x u.im) x') u.re +
      deriv (fun y' ↦ deriv (fun y ↦ φ u.re y) y') u.im = 0 := by
  intro φ
  have hre_im : ∀ x y : ℝ,
      φ x y = Real.log (Real.sqrt ((x - z0.re) ^ 2 + (y - z0.im) ^ 2)) := fun x y ↦ by
    dsimp only [φ]; rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  have hpos := sq_add_sq_pos_of_ne hu
  have hx := second_deriv_const_add_sum_log_sqrt (S := 1) 0 1
    (c := fun _ ↦ z0.re) (d := fun _ ↦ (u.im - z0.im) ^ 2) (t₀ := u.re)
    (f := fun x ↦ φ x u.im) (Filter.Eventually.of_forall fun x ↦ by simp [hre_im x u.im])
    (fun _ ↦ hpos)
  have hy := second_deriv_const_add_sum_log_sqrt (S := 1) 0 1
    (c := fun _ ↦ z0.im) (d := fun _ ↦ (u.re - z0.re) ^ 2) (t₀ := u.im)
    (f := fun y ↦ φ u.re y)
    (Filter.Eventually.of_forall fun y ↦ by simp [hre_im u.re y, add_comm]) (fun _ ↦ by linarith)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] at hx hy
  rw [hx, hy]; ring

/-- Away from the polynomial zeros `{zeros i}`, the electrostatic potential `Φ(u)` of
`polyFromZeros A zeros` is 2D harmonic (Equation (6)). -/
theorem electrostaticPotential_polyFromZeros_harmonic {S : ℕ} (hS : 1 ≤ S) {A : ℂ} (hA : A ≠ 0)
    {zeros : Fin S → ℂ} (hzeros0 : ∀ i : Fin S, zeros i ≠ 0) {u : ℂ}
    (hzerosu : ∀ i : Fin S, zeros i ≠ u) :
    let Φ : ℂ → ℝ :=
      electrostaticPotential (finiteThermoPotential (fun _ v ↦ polyFromZeros A zeros v) S)
    deriv (fun x' : ℝ ↦ deriv (fun x : ℝ ↦ Φ ((x : ℂ) + (u.im : ℂ) * Complex.I)) x') u.re +
      deriv (fun y' : ℝ ↦ deriv (fun y : ℝ ↦ Φ ((u.re : ℂ) + (y : ℂ) * Complex.I)) y') u.im =
      0 := by
  intro Φ
  let C : ℝ := (Real.log ‖A‖ - ∑ i : Fin S, Real.log ‖zeros i‖) / (S : ℝ)
  have hrewrite : ∀ v : ℂ, (∀ i : Fin S, zeros i ≠ v) →
      Φ v = C + (S : ℝ)⁻¹ * ∑ i : Fin S, Real.log ‖v - zeros i‖ := fun v hv ↦ by
    rw [show Φ v = _ from electrostaticPotential_polyFromZeros hS hA hzeros0 hv]
    have hlog_i : ∀ i : Fin S, Real.log ‖1 - v / zeros i‖ =
        Real.log ‖v - zeros i‖ - Real.log ‖zeros i‖ := fun i ↦ by
      rw [show 1 - v / zeros i = -(v - zeros i) / zeros i by field_simp [hzeros0 i]; ring,
        norm_div, norm_neg, Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hv i).symm))
          (norm_ne_zero_iff.mpr (hzeros0 i))]
    simp_rw [hlog_i, Finset.sum_sub_distrib, C]; ring
  have hpos : ∀ i : Fin S, 0 < (u.re - (zeros i).re) ^ 2 + (u.im - (zeros i).im) ^ 2 :=
    fun i ↦ sq_add_sq_pos_of_ne (hzerosu i).symm
  have hx_ev : ∀ᶠ x : ℝ in nhds u.re, Φ ((x : ℂ) + (u.im : ℂ) * Complex.I) = C + (S : ℝ)⁻¹ *
      ∑ i : Fin S, Real.log (Real.sqrt ((x - (zeros i).re) ^ 2 + (u.im - (zeros i).im) ^ 2)) :=
    (eventually_ne_of_continuous_at (L := fun x : ℝ ↦ (x : ℂ) + (u.im : ℂ) * Complex.I)
      (by fun_prop) (t₀ := u.re) (by simpa [Complex.re_add_im] using hzerosu)).mono
      fun x hx ↦ by
        rw [hrewrite _ hx]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  have hy_ev : ∀ᶠ y : ℝ in nhds u.im, Φ ((u.re : ℂ) + (y : ℂ) * Complex.I) = C + (S : ℝ)⁻¹ *
      ∑ i : Fin S, Real.log (Real.sqrt ((y - (zeros i).im) ^ 2 + (u.re - (zeros i).re) ^ 2)) :=
    (eventually_ne_of_continuous_at (L := fun y : ℝ ↦ (u.re : ℂ) + (y : ℂ) * Complex.I)
      (by fun_prop) (t₀ := u.im) (by simpa [Complex.re_add_im] using hzerosu)).mono
      fun y hy ↦ by
        rw [hrewrite _ hy]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, add_comm]
  have hx_d := second_deriv_const_add_sum_log_sqrt C (S : ℝ)⁻¹
    (c := fun i ↦ (zeros i).re) (d := fun i ↦ (u.im - (zeros i).im) ^ 2)
    (t₀ := u.re) (f := fun x ↦ Φ ((x : ℂ) + (u.im : ℂ) * Complex.I)) hx_ev hpos
  have hy_d := second_deriv_const_add_sum_log_sqrt C (S : ℝ)⁻¹
    (c := fun i ↦ (zeros i).im) (d := fun i ↦ (u.re - (zeros i).re) ^ 2)
    (t₀ := u.im) (f := fun y ↦ Φ ((u.re : ℂ) + (y : ℂ) * Complex.I)) hy_ev
    (fun i ↦ by linarith [hpos i])
  rw [hx_d, hy_d, ← mul_add, ← Finset.sum_add_distrib]
  have hzero : ∀ i : Fin S,
      ((u.im - (zeros i).im) ^ 2 - (u.re - (zeros i).re) ^ 2) /
          ((u.re - (zeros i).re) ^ 2 + (u.im - (zeros i).im) ^ 2) ^ 2 +
        ((u.re - (zeros i).re) ^ 2 - (u.im - (zeros i).im) ^ 2) /
          ((u.im - (zeros i).im) ^ 2 + (u.re - (zeros i).re) ^ 2) ^ 2 = 0 := fun _ ↦ by ring
  simp [hzero]

/-! ### 2. Gauss Radial-Flux Law Around Circles Avoiding Zeros -/

/-- Radial derivative `d/dρ Real.log ‖d₀ + ρ * w‖ = (w * (d₀ + r * w)⁻¹).re` at `ρ = r`. -/
private lemma hasDerivAt_log_norm_add_ofReal_mul {d₀ w : ℂ} {r : ℝ}
    (hne : d₀ + (r : ℂ) * w ≠ 0) :
    HasDerivAt (fun ρ : ℝ ↦ Real.log ‖d₀ + (ρ : ℂ) * w‖)
      ((w * (d₀ + (r : ℂ) * w)⁻¹).re) r := by
  let g : ℝ → ℝ := fun ρ ↦ (d₀.re + ρ * w.re) ^ 2 + (d₀.im + ρ * w.im) ^ 2
  let d : ℂ := d₀ + (r : ℂ) * w
  have hd_pos : 0 < g r := by
    have h := sq_add_sq_pos_of_ne hne
    simpa [g, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using h
  have hev : ∀ᶠ ρ : ℝ in nhds r,
      Real.log ‖d₀ + (ρ : ℂ) * w‖ = (1 / 2 : ℝ) * Real.log (g ρ) := by
    filter_upwards with ρ
    have hnorm : ‖d₀ + (ρ : ℂ) * w‖ = Real.sqrt (g ρ) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp [g, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    have hgnn : 0 ≤ g ρ := add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [hnorm, Real.log_sqrt hgnn, div_eq_inv_mul, one_div]
  have hg_deriv : HasDerivAt g (2 * (d.re * w.re + d.im * w.im)) r := by
    have h1 : HasDerivAt (fun ρ : ℝ ↦ (d₀.re + ρ * w.re) ^ 2)
        (2 * (d₀.re + r * w.re) * w.re) r := by
      simpa [mul_assoc] using (((hasDerivAt_id r).mul_const w.re).const_add d₀.re).fun_pow 2
    have h2 : HasDerivAt (fun ρ : ℝ ↦ (d₀.im + ρ * w.im) ^ 2)
        (2 * (d₀.im + r * w.im) * w.im) r := by
      simpa [mul_assoc] using (((hasDerivAt_id r).mul_const w.im).const_add d₀.im).fun_pow 2
    convert h1.add h2 using 1
    simp only [d, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hlog : HasDerivAt (fun ρ : ℝ ↦ (1 / 2 : ℝ) * Real.log (g ρ))
      ((1 / 2 : ℝ) * ((g r)⁻¹ * (2 * (d.re * w.re + d.im * w.im)))) r :=
    ((Real.hasDerivAt_log hd_pos.ne').comp r hg_deriv).const_mul (1 / 2 : ℝ)
  have hre_eq : (1 / 2 : ℝ) * ((g r)⁻¹ * (2 * (d.re * w.re + d.im * w.im))) =
      (w * d⁻¹).re := by
    have hg_eq : g r = Complex.normSq d := by
      simp [g, d, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, sq]
    rw [hg_eq, Complex.inv_def, mul_comm w]
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  exact (hlog.congr_of_eventuallyEq hev).congr_deriv hre_eq

/-- Circle integral evaluation of `(2π i)⁻¹ * ∮ z in C(z₀, r), (z - a)⁻¹` for `‖a - z₀‖ ≠ r`. -/
private lemma inv_two_pi_i_mul_circleIntegral_sub_inv {z₀ a : ℂ} {r : ℝ} (hr : 0 < r)
    (hcirc : ‖a - z₀‖ ≠ r) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(z₀, r), (z - a)⁻¹) =
      if ‖a - z₀‖ < r then 1 else 0 := by
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  split_ifs with hlt
  · have hmem : a ∈ Metric.ball z₀ r := by simpa [Metric.mem_ball, dist_eq_norm] using hlt
    rw [circleIntegral.integral_sub_inv_of_mem_ball hmem, inv_mul_cancel₀ h2piI]
  · have hgt : r < ‖a - z₀‖ := lt_of_le_of_ne (not_lt.mp hlt) hcirc.symm
    have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ (z - a)⁻¹) (Metric.ball z₀ r) := by
      refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
      have hcl : ‖z - z₀‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.closure_ball_subset_closedBall hz
      have hz_ne : z - a ≠ 0 := fun h0 ↦ by
        have hza : z = a := sub_eq_zero.mp h0
        linarith [hza ▸ hcl]
      exact ((differentiableAt_id.sub_const a).inv hz_ne).differentiableWithinAt
    rw [hdiff.circleIntegral_eq_zero hr.le, mul_zero]

/-- **Gauss radial-flux law for finite-size Lee--Yang polynomials** (Equation (6)):
for `S ≥ 1`, `A ≠ 0`, `zeros i ≠ 0`, and any circle `C(z₀, r)` (`r > 0`) avoiding the zeros,
the radial flux `∫₀^{2π} r ∂_r Φ(z₀ + r e^{iθ}) dθ` equals `2π * #{i | ‖zeros i - z₀‖ < r} / S`
(refuting the `(2π)⁻¹` factor printed in Eq. (6)). -/
theorem electrostaticPotential_polyFromZeros_radialFlux {S : ℕ} (hS : 1 ≤ S) {A : ℂ}
    (hA : A ≠ 0) {zeros : Fin S → ℂ} (hzeros0 : ∀ i : Fin S, zeros i ≠ 0) (z₀ : ℂ)
    {r : ℝ} (hr : 0 < r) (hcirc : ∀ i : Fin S, ‖zeros i - z₀‖ ≠ r) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      r * deriv (fun ρ : ℝ ↦
        electrostaticPotential
          (finiteThermoPotential (fun _ v ↦ polyFromZeros A zeros v) S)
          (z₀ + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) r =
      2 * Real.pi * ((Finset.univ.filter fun i : Fin S ↦ ‖zeros i - z₀‖ < r).card : ℝ) /
        (S : ℝ) := by
  have hne_pt : ∀ θ : ℝ, ∀ i : Fin S,
      zeros i ≠ z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := fun θ i heq ↦ by
    apply hcirc i
    rw [heq, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  let C : ℝ := (Real.log ‖A‖ - ∑ i : Fin S, Real.log ‖zeros i‖) / (S : ℝ)
  have hderiv_pt : ∀ θ : ℝ,
      r * deriv (fun ρ : ℝ ↦
        electrostaticPotential
          (finiteThermoPotential (fun _ v ↦ polyFromZeros A zeros v) S)
          (z₀ + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) r =
        (S : ℝ)⁻¹ * ∑ i : Fin S,
          (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            (z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - zeros i)⁻¹).re := by
    intro θ
    let w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hev : (fun ρ : ℝ ↦
        electrostaticPotential
          (finiteThermoPotential (fun _ v ↦ polyFromZeros A zeros v) S)
          (z₀ + (ρ : ℂ) * w)) =ᶠ[nhds r]
        fun ρ : ℝ ↦ C + (S : ℝ)⁻¹ * ∑ i : Fin S, Real.log ‖(z₀ - zeros i) + (ρ : ℂ) * w‖ := by
      filter_upwards [eventually_ne_of_continuous_at
        (L := fun ρ : ℝ ↦ z₀ + (ρ : ℂ) * w) (by fun_prop) (t₀ := r) (hne_pt θ)] with ρ hρ
      rw [electrostaticPotential_polyFromZeros hS hA hzeros0 hρ]
      have hlog_i : ∀ i : Fin S, Real.log ‖1 - (z₀ + (ρ : ℂ) * w) / zeros i‖ =
          Real.log ‖(z₀ - zeros i) + (ρ : ℂ) * w‖ - Real.log ‖zeros i‖ := fun i ↦ by
        rw [show 1 - (z₀ + (ρ : ℂ) * w) / zeros i =
            -((z₀ - zeros i) + (ρ : ℂ) * w) / zeros i by field_simp [hzeros0 i]; ring,
          norm_div, norm_neg, Real.log_div (norm_ne_zero_iff.mpr (by
            rw [show (z₀ - zeros i) + (ρ : ℂ) * w = z₀ + (ρ : ℂ) * w - zeros i by ring]
            exact sub_ne_zero.mpr (hρ i).symm)) (norm_ne_zero_iff.mpr (hzeros0 i))]
      simp_rw [hlog_i, Finset.sum_sub_distrib, C]; ring
    have hsum_deriv : HasDerivAt
        (fun ρ : ℝ ↦ C + (S : ℝ)⁻¹ * ∑ i : Fin S, Real.log ‖(z₀ - zeros i) + (ρ : ℂ) * w‖)
        ((S : ℝ)⁻¹ * ∑ i : Fin S, (w * ((z₀ - zeros i) + (r : ℂ) * w)⁻¹).re) r :=
      (HasDerivAt.const_mul (S : ℝ)⁻¹ (HasDerivAt.fun_sum fun i _ ↦
        hasDerivAt_log_norm_add_ofReal_mul (by
          rw [show (z₀ - zeros i) + (r : ℂ) * w = z₀ + (r : ℂ) * w - zeros i by ring]
          exact sub_ne_zero.mpr (hne_pt θ i).symm))).const_add C
    rw [(hsum_deriv.congr_of_eventuallyEq hev).deriv, mul_left_comm]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (z₀ - zeros i) + (r : ℂ) * w = z₀ + (r : ℂ) * w - zeros i by ring,
      ← Complex.re_ofReal_mul, ← mul_assoc]
  have hint_i : ∀ i : Fin S,
      IntervalIntegrable (fun θ : ℝ ↦
        (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          (z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - zeros i)⁻¹).re)
        volume 0 (2 * Real.pi) := fun i ↦ by
    refine ContinuousOn.intervalIntegrable (Continuous.continuousOn ?_)
    refine Complex.continuous_re.comp ?_
    refine (continuous_const.mul (by fun_prop)).mul (Continuous.inv₀ (by fun_prop) fun θ ↦ ?_)
    exact sub_ne_zero.mpr (hne_pt θ i).symm
  have hsingle : ∀ i : Fin S,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          (z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - zeros i)⁻¹).re) =
        if ‖zeros i - z₀‖ < r then 2 * Real.pi else 0 := fun i ↦ by
    have hintC : IntervalIntegrable (fun θ : ℝ ↦
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          (z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - zeros i)⁻¹)
        volume 0 (2 * Real.pi) := by
      refine ContinuousOn.intervalIntegrable (Continuous.continuousOn ?_)
      refine (continuous_const.mul (by fun_prop)).mul (Continuous.inv₀ (by fun_prop) fun θ ↦ ?_)
      exact sub_ne_zero.mpr (hne_pt θ i).symm
    have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hintC
    simp only [Complex.reCLM_apply] at hre_comm
    rw [hre_comm]
    have hcirc_eq :
        (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(z₀, r), (z - zeros i)⁻¹) =
          ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
              (z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - zeros i)⁻¹ := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [deriv_circleMap, smul_eq_mul]
      simp only [circleMap, zero_add, mul_comm (θ : ℂ) Complex.I,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero]
    have heval := inv_two_pi_i_mul_circleIntegral_sub_inv hr (hcirc i)
    rw [hcirc_eq] at heval
    have hre_val := congrArg Complex.re heval
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul] at hre_val
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    split_ifs at hre_val ⊢ with hlt
    · simp only [Complex.one_re] at hre_val
      exact ((inv_mul_eq_one₀ h2pi_ne).mp hre_val).symm
    · simp only [Complex.zero_re] at hre_val
      exact (mul_eq_zero.mp hre_val).resolve_left (inv_ne_zero h2pi_ne)
  simp_rw [hderiv_pt, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
  simp_rw [hsingle, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  ring

/-! ### 3. Continuum Electrostatic Potential, Dirac Reduction, and 2D Harmonicity -/

/-- Continuum complex thermodynamic potential `ψ(u) = ∫ ρ(z) ln(1 - u / z) dμ(z)` associated to a
zero-density weight `ρ` and measure `μ` (Equation (4)). -/
noncomputable def continuumThermoPotential (ρ : ℂ → ℝ) (μ : Measure ℂ) (u : ℂ) : ℂ :=
  ∫ z : ℂ, (ρ z : ℂ) * Complex.log (1 - u / z) ∂μ

/-- Unfolding formula for `continuumThermoPotential`. -/
theorem continuumThermoPotential_def (ρ : ℂ → ℝ) (μ : Measure ℂ) (u : ℂ) :
    continuumThermoPotential ρ μ u = ∫ z : ℂ, (ρ z : ℂ) * Complex.log (1 - u / z) ∂μ := by rfl

/-- Evaluation formula for `continuumThermoPotential`. -/
@[simp]
theorem continuumThermoPotential_apply (ρ : ℂ → ℝ) (μ : Measure ℂ) (u : ℂ) :
    continuumThermoPotential ρ μ u = ∫ z : ℂ, (ρ z : ℂ) * Complex.log (1 - u / z) ∂μ := by rfl

/-- Integrability of `z ↦ (ρ z : ℂ) * Complex.log (1 - u / z)` on a finite measure supported on
a compact set `K` avoiding `0` and `u`. -/
private lemma integrable_mul_complex_log_one_sub_div {K : Set ℂ} (hK : IsCompact K)
    (hK0 : (0 : ℂ) ∉ K) {u : ℂ} (hu : u ∉ K) {μ : Measure ℂ}
    (hsupp : μ Kᶜ = 0) {ρ : ℂ → ℝ} (hρ : Integrable ρ μ) :
    Integrable (fun z : ℂ ↦ (ρ z : ℂ) * Complex.log (1 - u / z)) μ := by
  have haesm : AEStronglyMeasurable (fun z : ℂ ↦ (ρ z : ℂ) * Complex.log (1 - u / z)) μ := by
    have h1 : AEStronglyMeasurable (fun z : ℂ ↦ (ρ z : ℂ)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hρ.aestronglyMeasurable
    have h2 : Measurable (fun z : ℂ ↦ Complex.log (1 - u / z)) :=
      Complex.measurable_log.comp (measurable_const.sub (measurable_const.div measurable_id))
    exact h1.mul h2.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, |Real.log ‖1 - u / z‖| ≤ B := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
    · have hcont : ContinuousOn (fun z : ℂ ↦ |Real.log ‖1 - u / z‖|) K := by
        refine ContinuousOn.abs (ContinuousOn.log ?_ fun z hz ↦ ?_)
        · exact ((continuousOn_const.sub (continuousOn_const.div continuousOn_id
            fun z hz ↦ fun h0 ↦ hK0 (h0 ▸ hz))).norm)
        · refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm fun h1 ↦ hu ?_))
          have hz0 : z ≠ 0 := fun h0 ↦ hK0 (h0 ▸ hz)
          rw [div_eq_one_iff_eq hz0] at h1
          exact h1 ▸ hz
      obtain ⟨z₀, hz₀, hz₀_max⟩ := hK.exists_isMaxOn hKne hcont
      exact ⟨|Real.log ‖1 - u / z₀‖|, abs_nonneg _, fun z hz ↦ hz₀_max hz⟩
  refine (hρ.norm.const_mul (B + Real.pi)).mono' haesm ?_
  filter_upwards [ae_iff.mpr hsupp] with z hz
  have hlog_bd : ‖Complex.log (1 - u / z)‖ ≤ B + Real.pi := by
    have hdecomp : Complex.log (1 - u / z) =
        (Real.log ‖1 - u / z‖ : ℂ) + ((1 - u / z).arg : ℂ) * Complex.I :=
      Complex.ext (by simp [Complex.log_re]) (by simp [Complex.log_im])
    calc ‖Complex.log (1 - u / z)‖
        ≤ ‖(Real.log ‖1 - u / z‖ : ℂ)‖ + ‖((1 - u / z).arg : ℂ) * Complex.I‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ = |Real.log ‖1 - u / z‖| + |(1 - u / z).arg| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ B + Real.pi := add_le_add (hB z hz) (Complex.abs_arg_le_pi _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (B + Real.pi)]
  exact mul_le_mul_of_nonneg_left hlog_bd (abs_nonneg _)

/-- Continuum electrostatic potential identity `Φ(u) = Re ψ(u) = ∫ ρ(z) ln ‖1 - u / z‖ dμ(z)`
off compact support `K` avoiding `0` (Equation (5)). -/
theorem continuumElectrostaticPotential_eq_integral {K : Set ℂ} (hK : IsCompact K)
    (hK0 : (0 : ℂ) ∉ K) {u : ℂ} (hu : u ∉ K) {μ : Measure ℂ}
    (hsupp : μ Kᶜ = 0) {ρ : ℂ → ℝ} (hρ : Integrable ρ μ) :
    (continuumThermoPotential ρ μ u).re = ∫ z : ℂ, ρ z * Real.log ‖1 - u / z‖ ∂μ := by
  have hint := integrable_mul_complex_log_one_sub_div hK hK0 hu hsupp hρ
  rw [continuumThermoPotential_apply, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [Complex.reCLM_apply, Complex.log_re]

/-- Specialization of `continuumThermoPotential` to the normalized discrete Dirac measure
`μ = S⁻¹ • ∑ i, δ_{zeros i}` matches the finite-size polynomial electrostatic potential
`electrostaticPotential (finiteThermoPotential (fun _ v ↦ polyFromZeros 1 zeros v) S) u`
(Equations (2), (4)--(5)). -/
theorem continuumElectrostaticPotential_dirac {S : ℕ} (hS : 1 ≤ S) {zeros : Fin S → ℂ}
    (hzeros0 : ∀ i : Fin S, zeros i ≠ 0) {u : ℂ} (hzerosu : ∀ i : Fin S, zeros i ≠ u) :
    let μ : Measure ℂ := (S : ℝ≥0∞)⁻¹ • ∑ i : Fin S, Measure.dirac (zeros i)
    (continuumThermoPotential (fun _ ↦ 1) μ u).re =
      electrostaticPotential
        (finiteThermoPotential (fun _ v ↦ polyFromZeros 1 zeros v) S) u := by
  intro μ
  let K : Set ℂ := ↑(Finset.univ.image zeros)
  have hK : IsCompact K := (Finset.finite_toSet _).isCompact
  have hK0 : (0 : ℂ) ∉ K := by
    simp only [K, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, not_exists]
    exact fun i ↦ hzeros0 i
  have hu : u ∉ K := by
    simp only [K, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, not_exists]
    exact fun i ↦ hzerosu i
  have hfin_sum : IsFiniteMeasure (∑ i : Fin S, Measure.dirac (zeros i)) := ⟨by simp⟩
  have hfin : IsFiniteMeasure μ := by
    constructor
    change ((S : ℝ≥0∞)⁻¹ * (∑ i : Fin S, Measure.dirac (zeros i)) Set.univ) < ⊤
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hS)) (measure_lt_top _ _)
  have hsupp : μ Kᶜ = 0 := by
    have hdir : ∀ i : Fin S, Measure.dirac (zeros i) Kᶜ = 0 := fun i ↦ by
      rw [Measure.dirac_apply' _ hK.isClosed.measurableSet.compl]
      simp [K]
    have hsumK : (∑ i : Fin S, Measure.dirac (zeros i)) Kᶜ =
        ∑ i : Fin S, Measure.dirac (zeros i) Kᶜ := by
      simp
    simp [μ, hsumK, hdir]
  have hρ : Integrable (fun _ : ℂ ↦ (1 : ℝ)) μ := integrable_const 1
  rw [continuumElectrostaticPotential_eq_integral hK hK0 hu hsupp hρ,
    electrostaticPotential_polyFromZeros hS one_ne_zero hzeros0 hzerosu]
  simp only [one_mul, norm_one, Real.log_one, zero_add]
  have hint_sum :
      (∫ z : ℂ, Real.log ‖1 - u / z‖ ∂(∑ i : Fin S, Measure.dirac (zeros i))) =
        ∑ i : Fin S, Real.log ‖1 - u / zeros i‖ := by
    rw [integral_finsetSum_measure fun i _ ↦ integrable_dirac (by simp)]
    simp
  rw [show μ = (S : ℝ≥0∞)⁻¹ • ∑ i : Fin S, Measure.dirac (zeros i) from rfl,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    div_eq_inv_mul]
  simp only [hint_sum]

/-- Directional second derivative of the continuum potential `t ↦ Φ(u + t * d)` at `t = 0`
for unit direction `‖d‖ = 1` off compact support `K`, along with integrability of the
integrand. -/
private lemma second_deriv_continuum_dir {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K)
    {u : ℂ} (hu : u ∉ K) {μ : Measure ℂ} (hsupp : μ Kᶜ = 0)
    {ρ : ℂ → ℝ} (hρ : Integrable ρ μ) {d : ℂ} (hd : ‖d‖ = 1) :
    let Φ : ℂ → ℝ := fun v ↦ (continuumThermoPotential ρ μ v).re
    let H : ℂ → ℝ := fun z ↦ ρ z *
      ((‖u - z‖ ^ 2 - 2 * ((u - z).re * d.re + (u - z).im * d.im) ^ 2) / ‖u - z‖ ^ 4)
    deriv (fun t' : ℝ ↦ deriv (fun t : ℝ ↦ Φ (u + (t : ℂ) * d)) t') 0 = ∫ z : ℂ, H z ∂μ ∧
      Integrable H μ := by
  intro Φ H
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl u hu
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hv_mem : ∀ v ∈ Metric.ball u r, v ∉ K := fun v hv ↦
    hball (Metric.ball_subset_ball (half_le_self hδ.le) hv)
  have hdist_lb : ∀ v ∈ Metric.ball u r, ∀ z ∈ K, r < ‖v - z‖ := fun v hv z hz ↦ by
    have hzu : δ ≤ ‖z - u‖ := by
      have : z ∉ Metric.ball u δ := fun hmem ↦ hball hmem hz
      rwa [Metric.mem_ball, dist_eq_norm, not_lt] at this
    have hvu : ‖v - u‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have htri : ‖z - u‖ ≤ ‖v - z‖ + ‖v - u‖ := calc
      ‖z - u‖ = ‖(z - v) + (v - u)‖ := by congr 1; ring
      _ ≤ ‖z - v‖ + ‖v - u‖ := norm_add_le _ _
      _ = ‖v - z‖ + ‖v - u‖ := by rw [norm_sub_rev]
    have hr_eq : r = δ / 2 := rfl
    linarith
  have hd_sq : d.re ^ 2 + d.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hd
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
    linarith
  let c : ℂ → ℝ := fun z ↦ -((u - z).re * d.re + (u - z).im * d.im)
  let q : ℂ → ℝ := fun z ↦ ((u - z).re * d.im - (u - z).im * d.re) ^ 2
  have hc_cont : Continuous c := by dsimp only [c]; fun_prop
  have hq_cont : Continuous q := by dsimp only [q]; fun_prop
  have hquad : ∀ (t : ℝ) (z : ℂ),
      (t - c z) ^ 2 + q z = ‖u + (t : ℂ) * d - z‖ ^ 2 := fun t z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [c, q, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]
    linear_combination ((u.re - z.re) ^ 2 + (u.im - z.im) ^ 2 - t ^ 2) * hd_sq
  let F : ℝ → ℂ → ℝ := fun t z ↦ ρ z * Real.log ‖1 - (u + (t : ℂ) * d) / z‖
  let F' : ℝ → ℂ → ℝ := fun t z ↦ ρ z * ((t - c z) / ((t - c z) ^ 2 + q z))
  let F'' : ℝ → ℂ → ℝ := fun t z ↦ ρ z * ((q z - (t - c z) ^ 2) / ((t - c z) ^ 2 + q z) ^ 2)
  have ht_mem_ball : ∀ t ∈ Metric.ball (0 : ℝ) r, u + (t : ℂ) * d ∈ Metric.ball u r := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, hd, mul_one]
    simpa [Metric.mem_ball, dist_zero_right] using ht
  have hF_eq : ∀ t ∈ Metric.ball (0 : ℝ) r, Φ (u + (t : ℂ) * d) = ∫ z : ℂ, F t z ∂μ := fun t ht ↦
    continuumElectrostaticPotential_eq_integral hK hK0 (hv_mem _ (ht_mem_ball t ht)) hsupp hρ
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) μ := fun t ↦ by
    have hm : Measurable (fun z : ℂ ↦ Real.log ‖1 - (u + (t : ℂ) * d) / z‖) :=
      Real.measurable_log.comp (continuous_norm.measurable.comp
        (measurable_const.sub (measurable_const.div measurable_id)))
    exact hρ.aestronglyMeasurable.mul hm.stronglyMeasurable.aestronglyMeasurable
  have hF'_meas : ∀ t : ℝ, AEStronglyMeasurable (F' t) μ := fun t ↦ by
    have hm : Measurable (fun z : ℂ ↦ (t - c z) / ((t - c z) ^ 2 + q z)) :=
      ((continuous_const.sub hc_cont).measurable).div
        ((((continuous_const.sub hc_cont).pow 2).add hq_cont).measurable)
    exact hρ.aestronglyMeasurable.mul hm.stronglyMeasurable.aestronglyMeasurable
  have hF''_meas : AEStronglyMeasurable (F'' 0) μ := by
    have hm : Measurable (fun z : ℂ ↦ (q z - (0 - c z) ^ 2) / ((0 - c z) ^ 2 + q z) ^ 2) :=
      ((hq_cont.sub ((continuous_const.sub hc_cont).pow 2)).measurable).div
        (((((continuous_const.sub hc_cont).pow 2).add hq_cont).pow 2).measurable)
    exact hρ.aestronglyMeasurable.mul hm.stronglyMeasurable.aestronglyMeasurable
  have hF'_bound : ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) r, ‖F' t z‖ ≤ r⁻¹ * ‖ρ z‖ := by
    filter_upwards [ae_iff.mpr hsupp] with z hz t ht
    have hnorm_gt : r < ‖u + (t : ℂ) * d - z‖ := hdist_lb _ (ht_mem_ball t ht) z hz
    have hnorm_pos : 0 < ‖u + (t : ℂ) * d - z‖ := hr.trans hnorm_gt
    have hsq_pos : 0 < (t - c z) ^ 2 + q z := by rw [hquad]; exact sq_pos_of_pos hnorm_pos
    have hratio : |t - c z| / ((t - c z) ^ 2 + q z) ≤ r⁻¹ := by
      have habs_le : |t - c z| ≤ ‖u + (t : ℂ) * d - z‖ := by
        have h1 : (t - c z) ^ 2 ≤ ‖u + (t : ℂ) * d - z‖ ^ 2 := by
          rw [← hquad]; exact le_add_of_nonneg_right (by dsimp [q]; positivity)
        rw [← sq_abs] at h1
        exact le_of_sq_le_sq h1 (norm_nonneg _)
      calc |t - c z| / ((t - c z) ^ 2 + q z)
          ≤ ‖u + (t : ℂ) * d - z‖ / ‖u + (t : ℂ) * d - z‖ ^ 2 := by
            rw [hquad]; exact div_le_div_of_nonneg_right habs_le (sq_pos_of_pos hnorm_pos).le
        _ = ‖u + (t : ℂ) * d - z‖⁻¹ := by rw [sq, div_mul_cancel_left₀ hnorm_pos.ne']
        _ ≤ r⁻¹ := inv_anti₀ hr hnorm_gt.le
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hsq_pos, mul_comm r⁻¹]
    exact mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
  have hF_diff : ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun x ↦ F x z) (F' t z) t := by
    filter_upwards [ae_iff.mpr hsupp] with z hz t ht
    have hz0 : z ≠ 0 := fun h0 ↦ hK0 (h0 ▸ hz)
    have hnorm_gt : r < ‖u + (t : ℂ) * d - z‖ := hdist_lb _ (ht_mem_ball t ht) z hz
    have hsq_pos : 0 < (t - c z) ^ 2 + q z := by
      rw [hquad]; exact sq_pos_of_pos (hr.trans hnorm_gt)
    have hev : (fun x : ℝ ↦ F x z) =ᶠ[nhds t]
        fun x : ℝ ↦ ρ z * (Real.log (Real.sqrt ((x - c z) ^ 2 + q z)) - Real.log ‖z‖) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with x hx
      have hx_ne : u + (x : ℂ) * d - z ≠ 0 :=
        norm_pos_iff.mp (hr.trans (hdist_lb _ (ht_mem_ball x hx) z hz))
      have h1 : 1 - (u + (x : ℂ) * d) / z = -(u + (x : ℂ) * d - z) / z := by
        field_simp [hz0]; ring
      rw [show F x z = ρ z * Real.log ‖1 - (u + (x : ℂ) * d) / z‖ from rfl, h1, norm_div, norm_neg,
        Real.log_div (norm_ne_zero_iff.mpr hx_ne) (norm_ne_zero_iff.mpr hz0),
        ← Real.sqrt_sq (norm_nonneg _), ← hquad x z]
    have hd1 := (((hasDerivAt_log_sqrt_sq_add hsq_pos).1 t hsq_pos).sub_const
      (Real.log ‖z‖)).const_mul (ρ z)
    exact hd1.congr_of_eventuallyEq hev
  have hderiv1 : ∀ t ∈ Metric.ball (0 : ℝ) r,
      Integrable (F' t) μ ∧
        HasDerivAt (fun x : ℝ ↦ ∫ z : ℂ, F x z ∂μ) (∫ z : ℂ, F' t z ∂μ) t := fun t ht ↦ by
    have hF_int : Integrable (F t) μ :=
      (integrable_mul_complex_log_one_sub_div hK hK0 (hv_mem _ (ht_mem_ball t ht))
        hsupp hρ).re.congr (Filter.Eventually.of_forall fun z ↦ by simp [F, Complex.log_re])
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds ht)
      (Filter.Eventually.of_forall hF_meas) hF_int (hF'_meas t) hF'_bound
      (hρ.norm.const_mul r⁻¹) hF_diff
  have hd1_ev : (fun t' : ℝ ↦ deriv (fun t : ℝ ↦ Φ (u + (t : ℂ) * d)) t') =ᶠ[nhds (0 : ℝ)]
      fun t' : ℝ ↦ ∫ z : ℂ, F' t' z ∂μ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with t' ht'
    have hev_t' : (fun t : ℝ ↦ Φ (u + (t : ℂ) * d)) =ᶠ[nhds t'] fun t : ℝ ↦ ∫ z : ℂ, F t z ∂μ :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds ht') hF_eq
    exact ((hderiv1 t' ht').2.congr_of_eventuallyEq hev_t').deriv
  have hF''_bound : ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) r, ‖F'' t z‖ ≤ r⁻¹ ^ 2 * ‖ρ z‖ := by
    filter_upwards [ae_iff.mpr hsupp] with z hz t ht
    have hnorm_gt : r < ‖u + (t : ℂ) * d - z‖ := hdist_lb _ (ht_mem_ball t ht) z hz
    have hnorm_pos : 0 < ‖u + (t : ℂ) * d - z‖ := hr.trans hnorm_gt
    have hsq_pos : 0 < (t - c z) ^ 2 + q z := by rw [hquad]; exact sq_pos_of_pos hnorm_pos
    have hratio : |q z - (t - c z) ^ 2| / ((t - c z) ^ 2 + q z) ^ 2 ≤ r⁻¹ ^ 2 := by
      have hnum_le : |q z - (t - c z) ^ 2| ≤ (t - c z) ^ 2 + q z := by
        have hqnn : 0 ≤ q z := by dsimp [q]; positivity
        rw [abs_le]; constructor <;> linarith [sq_nonneg (t - c z)]
      calc |q z - (t - c z) ^ 2| / ((t - c z) ^ 2 + q z) ^ 2
          ≤ ((t - c z) ^ 2 + q z) / ((t - c z) ^ 2 + q z) ^ 2 :=
            div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
        _ = ((t - c z) ^ 2 + q z)⁻¹ := by
            rw [pow_two ((t - c z) ^ 2 + q z), div_mul_cancel_left₀ hsq_pos.ne']
        _ = (‖u + (t : ℂ) * d - z‖ ^ 2)⁻¹ := by rw [hquad]
        _ ≤ (r ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hnorm_gt.le 2)
        _ = r⁻¹ ^ 2 := (inv_pow r 2).symm
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hsq_pos), mul_comm (r⁻¹ ^ 2)]
    exact mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
  have hF'_diff : ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun x ↦ F' x z) (F'' t z) t := by
    filter_upwards [ae_iff.mpr hsupp] with z hz t ht
    have hnorm_gt : r < ‖u + (t : ℂ) * d - z‖ := hdist_lb _ (ht_mem_ball t ht) z hz
    have hsq_pos : 0 < (t - c z) ^ 2 + q z := by
      rw [hquad]; exact sq_pos_of_pos (hr.trans hnorm_gt)
    exact ((hasDerivAt_log_sqrt_sq_add hsq_pos).2).const_mul (ρ z)
  have hderiv2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    (Filter.Eventually.of_forall hF'_meas) (hderiv1 0 (Metric.mem_ball_self hr)).1
    hF''_meas hF''_bound (hρ.norm.const_mul (r⁻¹ ^ 2)) hF'_diff
  have hae_eq : F'' 0 =ᵐ[μ] H := by
    filter_upwards with z
    have hden0 : (0 - c z) ^ 2 + q z = ‖u - z‖ ^ 2 := by simpa using hquad 0 z
    have hnum0 : q z - (0 - c z) ^ 2 =
        ‖u - z‖ ^ 2 - 2 * ((u - z).re * d.re + (u - z).im * d.im) ^ 2 := by
      have h1 := hden0
      rw [sub_eq_add_neg, zero_add] at h1
      dsimp only [c] at h1 ⊢
      linarith [show (- -((u - z).re * d.re + (u - z).im * d.im)) ^ 2 =
        ((u - z).re * d.re + (u - z).im * d.im) ^ 2 by ring]
    simp only [F'', H, hden0, hnum0, ← pow_mul]
  have hF''_int : Integrable (F'' 0) μ :=
    (hρ.norm.const_mul (r⁻¹ ^ 2)).mono' hF''_meas
      (by filter_upwards [hF''_bound] with z hz; exact hz 0 (Metric.mem_ball_self hr))
  exact ⟨(hderiv2.2.congr_of_eventuallyEq hd1_ev).deriv.trans (integral_congr_ae hae_eq),
    hF''_int.congr hae_eq⟩

/-- Away from compact support `K` with `0 ∉ K`, the continuum electrostatic potential
`Φ(u) = Re ∫ ρ(z) ln(1 - u / z) dμ(z)` is 2D harmonic (Equation (6)). -/
theorem continuumElectrostaticPotential_harmonic {K : Set ℂ} (hK : IsCompact K)
    (hK0 : (0 : ℂ) ∉ K) {u : ℂ} (hu : u ∉ K) {μ : Measure ℂ}
    (hsupp : μ Kᶜ = 0) {ρ : ℂ → ℝ} (hρ : Integrable ρ μ) :
    let Φ : ℂ → ℝ := fun v ↦ (continuumThermoPotential ρ μ v).re
    deriv (fun x' : ℝ ↦ deriv (fun x : ℝ ↦ Φ ((x : ℂ) + (u.im : ℂ) * Complex.I)) x') u.re +
      deriv (fun y' : ℝ ↦ deriv (fun y : ℝ ↦ Φ ((u.re : ℂ) + (y : ℂ) * Complex.I)) y') u.im =
      0 := by
  intro Φ
  have hshift_x :
      deriv (fun x' : ℝ ↦ deriv (fun x : ℝ ↦ Φ ((x : ℂ) + (u.im : ℂ) * Complex.I)) x') u.re =
        deriv (fun t' : ℝ ↦ deriv (fun t : ℝ ↦ Φ (u + (t : ℂ) * 1)) t') 0 := by
    let g : ℝ → ℝ := fun x ↦ Φ ((x : ℂ) + (u.im : ℂ) * Complex.I)
    have h1 : (fun t : ℝ ↦ Φ (u + (t : ℂ) * 1)) = fun t : ℝ ↦ g (t + u.re) := by
      ext t; simp only [g, mul_one]; congr 1
      apply Complex.ext <;> simp [add_comm]
    have h2 : (fun t' : ℝ ↦ deriv (fun t : ℝ ↦ g (t + u.re)) t') =
        fun t' : ℝ ↦ deriv g (t' + u.re) := by
      ext t'; exact deriv_comp_add_const g u.re t'
    rw [h1, h2, deriv_comp_add_const (fun x' ↦ deriv g x') u.re 0, zero_add]
  have hshift_y :
      deriv (fun y' : ℝ ↦ deriv (fun y : ℝ ↦ Φ ((u.re : ℂ) + (y : ℂ) * Complex.I)) y') u.im =
        deriv (fun t' : ℝ ↦ deriv (fun t : ℝ ↦ Φ (u + (t : ℂ) * Complex.I)) t') 0 := by
    let g : ℝ → ℝ := fun y ↦ Φ ((u.re : ℂ) + (y : ℂ) * Complex.I)
    have h1 : (fun t : ℝ ↦ Φ (u + (t : ℂ) * Complex.I)) = fun t : ℝ ↦ g (t + u.im) := by
      ext t; simp only [g]; congr 1
      apply Complex.ext <;> simp [add_comm]
    have h2 : (fun t' : ℝ ↦ deriv (fun t : ℝ ↦ g (t + u.im)) t') =
        fun t' : ℝ ↦ deriv g (t' + u.im) := by
      ext t'; exact deriv_comp_add_const g u.im t'
    rw [h1, h2, deriv_comp_add_const (fun y' ↦ deriv g y') u.im 0, zero_add]
  obtain ⟨hx, h_int_x⟩ := second_deriv_continuum_dir hK hK0 hu hsupp hρ (d := 1) norm_one
  obtain ⟨hy, h_int_y⟩ :=
    second_deriv_continuum_dir hK hK0 hu hsupp hρ (d := Complex.I) Complex.norm_I
  rw [hshift_x, hshift_y, hx, hy, ← integral_add h_int_x h_int_y]
  have hzero : ∀ z : ℂ,
      ρ z * ((‖u - z‖ ^ 2 - 2 * ((u - z).re * (1 : ℂ).re + (u - z).im * (1 : ℂ).im) ^ 2) /
        ‖u - z‖ ^ 4) +
      ρ z * ((‖u - z‖ ^ 2 - 2 * ((u - z).re * Complex.I.re + (u - z).im * Complex.I.im) ^ 2) /
        ‖u - z‖ ^ 4) = 0 := fun z ↦ by
    have hnorm : ‖u - z‖ ^ 2 = (u - z).re ^ 2 + (u - z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, zero_add]
    rw [← mul_add, ← add_div, hnorm]
    ring
  simp_rw [hzero]; simp

end Papers.arxiv_2501_14953
