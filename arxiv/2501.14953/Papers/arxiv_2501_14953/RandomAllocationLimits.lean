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
public import Papers.arxiv_2501_14953.RandomAllocation
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.Analysis.SpecialFunctions.RealPolylog
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2501_14953.RandomAllocationSaddle
import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
import PaperLib.Combinatorics.Analytic.SaddlePoint
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Random Allocation Model: Polylogarithm Condensation and Critical Locus Limits

Formalization of Section 3 (power-law weights, general real polylogarithms, critical condensation
density $\rho_c = \zeta(\beta - 1)/\zeta(\beta)$, and breakdown of the saddle-point equation at
$\rho \ge \rho_c$) and Section 4 (Equations (3), (32)--(35): continuity and non-differentiability
of the thermodynamic potential along the critical locus $\gamma(s) = 1 / f(\sigma e^{is})$,
uniform line density $(2\pi)^{-1}$ from `lineZeroDensityFromDeriv`, and exterior/interior
thermodynamic limits of $Z_S(u)$) of `arXiv:2501.14953v1`.

## Main declarations

- `powerLaw_boxGeneratingFun_eq_polylog`, `powerLaw_boxGeneratingFun_re_eq_realPolylog`,
  `powerLawCriticalDensity_pos`, `powerLaw_boxGeneratingFun_tendsto_riemannZeta`,
  `powerLaw_saddleDensity_tendsto_criticalDensity`,
  `powerLaw_no_saddlePoint_of_ge_criticalDensity`: power-law generating functions, critical density,
  and nonexistence of saddle points for $\rho \ge \rho_c$ (Section 3).
- `ramThermoPotential_zero`, `ramThermoPotential_of_ne_right_inv`,
  `ramThermoPotential_continuous_on_curve`, `ramThermoPotential_continuousAt_curve`,
  `ramCriticalCurve_deriv_jump`, `ramCriticalCurve_lineZeroDensity`,
  `ramCriticalCurve_lineZeroDensity_integral`, `ramThermoPotential_not_differentiableAt_curve`,
  `ramThermoPotential_tendsto_outside`, `ramThermoPotential_tendsto_inside`: continuity, derivative
  jump, line zero density, non-differentiability, and exterior/interior thermodynamic limits of
  $Z_S(u)$ (Equations (3), (32)--(35)).

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Sections 3--4
  (Equations (3), (32)--(35)).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators NNReal ENNReal Topology PowerSeries
open Filter MeasureTheory

/-! ### 1. Power-Law Polylogarithms and Condensation Breakdown (Section 3) -/

/-- For any real exponent `β : ℝ`, the power-law single-box generating function equals the
principal polylogarithm `Complex.polylog β z` on `‖z‖ < 1` (Section 3). -/
theorem powerLaw_boxGeneratingFun_eq_polylog (β : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    boxGeneratingFun (powerLawWeight β) z = Complex.polylog (β : ℂ) z := by
  rw [boxGeneratingFun_def, ← (Complex.hasSum_polylog (β : ℂ) hz).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [powerLawWeight_succ, Complex.cpow_neg]; push_cast; ring

/-- Real-part identity `(boxGeneratingFun (powerLawWeight β) x).re = Real.polylog β x` for all
`β : ℝ` and `|x| < 1` (Section 3). -/
theorem powerLaw_boxGeneratingFun_re_eq_realPolylog (β : ℝ) {x : ℝ} (hx : |x| < 1) :
    (boxGeneratingFun (powerLawWeight β) (x : ℂ)).re = Real.polylog β x := by
  rw [powerLaw_boxGeneratingFun_eq_polylog β (by simpa [Complex.norm_real] using hx),
    ← Real.polylog_eq_re_complexPolylog β hx]

/-- For real `s > 1`, `riemannZeta (s : ℂ)` has zero imaginary part and positive real part. -/
private lemma riemannZeta_im_eq_zero_and_re_pos {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).im = 0 ∧ 0 < (riemannZeta (s : ℂ)).re := by
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs : 1 < (s : ℂ).re)
  have hsum_r : Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-s)) :=
    (Real.summable_nat_rpow_inv.mpr hs).comp_injective Nat.succ_injective |>.congr fun n ↦ by
      rw [Function.comp_apply, Nat.cast_succ, Real.rpow_neg (by positivity)]
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (s : ℂ) = (((n + 1 : ℝ) ^ (-s) : ℝ) : ℂ) := fun n ↦ by
    rw [one_div, ← Complex.cpow_neg, show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_neg]
  simp_rw [hterm] at hzeta
  have htsum : riemannZeta (s : ℂ) = ((∑' n : ℕ, (n + 1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
    rw [hzeta]
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasSum hsum_r.hasSum).tsum_eq
  exact ⟨by rw [htsum, Complex.ofReal_im],
    by rw [htsum, Complex.ofReal_re]; exact hsum_r.tsum_pos (fun _ ↦ by positivity) 0 (by simp)⟩

/-- Real part of `powerLawCriticalDensity β` for `2 < β`. -/
private lemma powerLawCriticalDensity_re_eq {β : ℝ} (hβ : 2 < β) :
    (powerLawCriticalDensity β).re =
      (riemannZeta ((β - 1 : ℝ) : ℂ)).re / (riemannZeta (β : ℂ)).re := by
  rw [powerLawCriticalDensity_apply]
  have hζ1 : riemannZeta ((β : ℂ) - 1) = ((riemannZeta ((β - 1 : ℝ) : ℂ)).re : ℂ) := by
    rw [show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ext rfl (riemannZeta_im_eq_zero_and_re_pos (by linarith)).1
  have hζ2 : riemannZeta (β : ℂ) = ((riemannZeta (β : ℂ)).re : ℂ) :=
    Complex.ext rfl (riemannZeta_im_eq_zero_and_re_pos (by linarith)).1
  conv_lhs => rw [hζ1, hζ2, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Positivity of the real part of the critical condensation density `ρ_c = ζ(β - 1) / ζ(β)` for
power-law weights with `β > 2` (Section 3). -/
theorem powerLawCriticalDensity_pos {β : ℝ} (hβ : 2 < β) :
    0 < (powerLawCriticalDensity β).re := by
  rw [powerLawCriticalDensity_re_eq hβ]
  exact div_pos (riemannZeta_im_eq_zero_and_re_pos (by linarith)).2
    (riemannZeta_im_eq_zero_and_re_pos (by linarith)).2

/-- Left-hand limit `lim_{t → 1⁻} Re f(t) = Re ζ(β)` for power-law weights `w(s) = s^{-β}`
with `1 < β` (Section 3). -/
theorem powerLaw_boxGeneratingFun_tendsto_riemannZeta {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun t : ℝ ↦ (boxGeneratingFun (powerLawWeight β) (t : ℂ)).re)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (riemannZeta (β : ℂ)).re) := by
  refine (Real.tendsto_polylog_nhdsLT_one_of_one_lt hβ).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact (powerLaw_boxGeneratingFun_re_eq_realPolylog β (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)).symm

/-- Convergence of the saddle-point density `t f'(t) / f(t)` to the critical condensation density
`ρ_c = (ζ(β - 1) / ζ(β)).re` as `t → 1⁻` for power-law weights with `β > 2` (Section 3). -/
theorem powerLaw_saddleDensity_tendsto_criticalDensity {β : ℝ} (hβ : 2 < β) :
    Tendsto (fun t : ℝ ↦
        t * deriv (fun x : ℝ ↦ (boxGeneratingFun (powerLawWeight β) (x : ℂ)).re) t /
          (boxGeneratingFun (powerLawWeight β) (t : ℂ)).re)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (powerLawCriticalDensity β).re) := by
  have hlim_ratio : Tendsto (fun t : ℝ ↦ Real.polylog (β - 1) t / Real.polylog β t)
      (nhdsWithin 1 (Set.Iio 1)) (𝓝 (powerLawCriticalDensity β).re) := by
    rw [powerLawCriticalDensity_re_eq hβ]
    exact (Real.tendsto_polylog_nhdsLT_one_of_one_lt (by linarith : 1 < β - 1)).div
      (Real.tendsto_polylog_nhdsLT_one_of_one_lt (by linarith : 1 < β))
      (riemannZeta_im_eq_zero_and_re_pos (by linarith : 1 < β)).2.ne'
  refine hlim_ratio.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  have heq : (fun x : ℝ ↦ (boxGeneratingFun (powerLawWeight β) (x : ℂ)).re) =ᶠ[𝓝 t]
      Real.polylog β := by
    filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (-1 : ℝ) < t) ht.2] with x hx
    exact powerLaw_boxGeneratingFun_re_eq_realPolylog β (abs_lt.mpr hx)
  rw [heq.deriv_eq, Real.mul_deriv_polylog β ht_abs,
    powerLaw_boxGeneratingFun_re_eq_realPolylog β ht_abs]

/-- Breakdown of the saddle-point equation at or above critical density: for `β > 2`, every
`t ∈ (0, 1)` satisfies `t f'(t) / f(t) < Re ρ_c ≤ ρ`, so no saddle point `t ∈ (0, 1)` exists at
density `ρ ≥ Re ρ_c` (Section 3). -/
theorem powerLaw_no_saddlePoint_of_ge_criticalDensity {β ρ t : ℝ} (hβ : 2 < β)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hρ : (powerLawCriticalDensity β).re ≤ ρ) :
    t * deriv (fun x : ℝ ↦ (boxGeneratingFun (powerLawWeight β) (x : ℂ)).re) t /
        (boxGeneratingFun (powerLawWeight β) (t : ℂ)).re <
      (powerLawCriticalDensity β).re ∧
      t * deriv (fun x : ℝ ↦ (boxGeneratingFun (powerLawWeight β) (x : ℂ)).re) t /
        (boxGeneratingFun (powerLawWeight β) (t : ℂ)).re < ρ := by
  let f : ℝ⟦X⟧ := PowerSeries.mk fun n : ℕ ↦ if n = 0 then 0 else (n : ℝ) ^ (-β)
  have hf_disc : f.OnOpenDisc 1 := PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨1, by
    rintro _ ⟨n, rfl⟩; simp only [f, PowerSeries.coeff_mk, Real.norm_eq_abs]
    split_ifs with hn
    · norm_num
    · rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by linarith)⟩
  have hf_two : PowerSeries.HasTwoPosCoeffs f := by
    rw [PowerSeries.hasTwoPosCoeffs_iff]
    refine ⟨PowerSeries.hasNonnegCoeffs_iff.mpr fun n ↦ ?_, ⟨1, 2, by decide, ?_, ?_⟩⟩
    · simp only [f, PowerSeries.coeff_mk]; split_ifs <;> positivity
    · simp [f]
    · simp only [f, PowerSeries.coeff_mk, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
      positivity
  have heval : ∀ x : ℝ, |x| < 1 → f.evalAt x = Real.polylog β x := fun x hx ↦ by
    have hsum_x := hf_disc.hasSum_evalAt (b := x) (by rw [Real.norm_eq_abs]; exact hx)
    rw [← hasSum_nat_add_iff' 1] at hsum_x
    simp only [f, Finset.sum_range_one, PowerSeries.coeff_mk, ↓reduceIte, pow_zero, smul_eq_mul,
      zero_mul, sub_zero, Nat.succ_ne_zero, Nat.cast_add, Nat.cast_one] at hsum_x
    exact hsum_x.unique ((Real.hasSum_polylog β hx).congr_fun fun n ↦ by
      rw [Real.rpow_neg (by positivity), inv_mul_eq_div])
  have htilted : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f.tiltedMean x =
      x * deriv (fun y : ℝ ↦ (boxGeneratingFun (powerLawWeight β) (y : ℂ)).re) x /
        (boxGeneratingFun (powerLawWeight β) (x : ℂ)).re := fun x hx ↦ by
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hnhds : ∀ᶠ y in 𝓝 x, |y| < 1 := by
      filter_upwards [Ioo_mem_nhds (by linarith [hx.1] : (-1 : ℝ) < x) hx.2] with y hy
      exact abs_lt.mpr hy
    have hderiv_eval : (d⁄dX f).evalAt x = deriv (Real.polylog β) x :=
      ((hf_disc.hasDerivAt_evalAt hx_abs).congr_of_eventuallyEq
        (hnhds.mono fun y hy ↦ (heval y hy).symm)).deriv.symm
    have heq_g : (fun y : ℝ ↦ (boxGeneratingFun (powerLawWeight β) (y : ℂ)).re) =ᶠ[𝓝 x]
        Real.polylog β := hnhds.mono fun y hy ↦ powerLaw_boxGeneratingFun_re_eq_realPolylog β hy
    rw [PowerSeries.tiltedMean_def, hderiv_eval, heval x hx_abs, heq_g.deriv_eq,
      powerLaw_boxGeneratingFun_re_eq_realPolylog β hx_abs]
  have hlim_tm : Tendsto f.tiltedMean (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (powerLawCriticalDensity β).re) := by
    refine (powerLaw_saddleDensity_tendsto_criticalDensity hβ).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx; exact (htilted x hx).symm
  let t₁ : ℝ := (t + 1) / 2
  have ht₁_mem : t₁ ∈ Set.Ioo 0 1 := ⟨by dsimp [t₁]; linarith [ht.1, ht.2],
    by dsimp [t₁]; linarith [ht.2]⟩
  have hlt1 : f.tiltedMean t < f.tiltedMean t₁ :=
    @PowerSeries.strictMonoOn_tiltedMean f hf_two 1 hf_disc t ht t₁ ht₁_mem
      (by dsimp [t₁]; linarith [ht.2])
  have hle_lim : f.tiltedMean t₁ ≤ (powerLawCriticalDensity β).re := by
    refine ge_of_tendsto hlim_tm ?_
    filter_upwards [Ioo_mem_nhdsLT (by dsimp [t₁]; linarith [ht.2] : t₁ < 1)] with u hu
    exact (@PowerSeries.strictMonoOn_tiltedMean f hf_two 1 hf_disc).monotoneOn ht₁_mem
      ⟨by dsimp [t₁] at hu; linarith [ht.1, hu.1], hu.2⟩ hu.1.le
  have hstrict : f.tiltedMean t < (powerLawCriticalDensity β).re := hlt1.trans_le hle_lim
  rw [htilted t ht] at hstrict; exact ⟨hstrict, hstrict.trans_le hρ⟩

/-! ### 2. Critical Locus Continuity, Zero Density, and Exterior/Interior Limits (Section 4) -/

/-- Modulus of the circle point `σ * exp (I * s)` for `0 < σ`. -/
private lemma norm_circlePoint {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    ‖(σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))‖ = σ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le,
    mul_comm Complex.I (s : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Derivative of the critical curve `γ(s) = 1 / f(σ e^{i s})`. -/
private lemma deriv_ramCriticalCurve {f : ℂ → ℂ} {f' : ℂ} {σ s : ℝ}
    (hf : HasDerivAt f f' ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))))
    (hfz₀ : f ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ≠ 0) :
    deriv (ramCriticalCurve f σ) s =
      -(Complex.I * ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) * f' /
        f ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ^ 2) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.const_mul Complex.I)
  have h2 := (Complex.hasDerivAt_exp (Complex.I * (s : ℂ))).scomp s h1
  rw [smul_eq_mul] at h2
  have hz : HasDerivAt (fun t : ℝ ↦ (σ : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ)))) s := by
    simpa [mul_left_comm] using h2.const_mul (σ : ℂ)
  have hf_c := hf.scomp s hz; rw [smul_eq_mul] at hf_c
  rw [show ramCriticalCurve f σ =
    fun t : ℝ ↦ (f ((σ : ℂ) * Complex.exp (Complex.I * (t : ℂ))))⁻¹ from
      funext (ramCriticalCurve_apply f σ), ← neg_div]
  exact (hf_c.inv hfz₀).deriv

/-- Inverse-function derivative product `fInv'(f(z₀)) * f'(z₀) = 1` from a local left inverse. -/
private lemma deriv_inv_comp_eq_one {f fInv : ℂ → ℂ} {z₀ f' fInv' : ℂ}
    (hf : HasDerivAt f f' z₀) (hfInv : HasDerivAt fInv fInv' (f z₀))
    (hloc : ∀ᶠ z in nhds z₀, fInv (f z) = z) : fInv' * f' = 1 :=
  (((hasDerivAt_id z₀).congr_of_eventuallyEq hloc).unique (hfInv.comp z₀ hf)).symm

/-- Continuity of the modulus `‖f⁻¹(1/γ(s))‖ = σ` and electrostatic potential
`Φ(γ(s)) = Re ψ(γ(s)) = -ln σ` along the critical locus `γ(s) = 1 / f(σ e^{i s})`
(Equations (32)--(34)). -/
theorem ramThermoPotential_continuous_on_curve {f fInv : ℂ → ℂ} {σ s : ℝ} (hσ : 0 < σ)
    (hinv : fInv (f ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ)))) =
      (σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) :
    ‖fInv (ramCriticalCurve f σ s)⁻¹‖ = σ ∧
      electrostaticPotential (ramThermoPotential f fInv σ) (ramCriticalCurve f σ s) =
        -Real.log σ := by
  have hnorm : ‖fInv (ramCriticalCurve f σ s)⁻¹‖ = σ := by
    rw [ramCriticalCurve_apply, inv_inv, hinv, norm_circlePoint hσ s]
  refine ⟨hnorm, ?_⟩
  rw [electrostaticPotential_apply, ramThermoPotential_def,
    ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ (hnorm ▸ h.2.1)).elim,
    Complex.neg_re, Complex.ofReal_re]

/-- At `u = 0`, the thermodynamic potential takes the interior value `-ln σ`. -/
theorem ramThermoPotential_zero (f fInv : ℂ → ℂ) (σ : ℝ) :
    ramThermoPotential f fInv σ 0 = -(Real.log σ : ℂ) := by
  rw [ramThermoPotential_def, ite_eq_right_iff]
  exact fun h ↦ (h.1 rfl).elim

/-- Away from the right-inverse locus `f (fInv u⁻¹) = u⁻¹`, the thermodynamic potential takes the
interior value `-ln σ`. -/
theorem ramThermoPotential_of_ne_right_inv {f fInv : ℂ → ℂ} {σ : ℝ} {u : ℂ}
    (hne : f (fInv u⁻¹) ≠ u⁻¹) :
    ramThermoPotential f fInv σ u = -(Real.log σ : ℂ) := by
  rw [ramThermoPotential_def, ite_eq_right_iff]
  exact fun h ↦ (hne h.2.2).elim

/-- Full neighborhood continuity `ContinuousAt` of the electrostatic potential
`u ↦ electrostaticPotential (ramThermoPotential f fInv σ) u` at `γ(s) = 1 / f(σ e^{i s})`
(Equations (32)--(35)). -/
theorem ramThermoPotential_continuousAt_curve {f fInv : ℂ → ℂ} {σ s : ℝ} (hσ : 0 < σ)
    (hfz₀_ne : f ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ≠ 0)
    (hfInv_cont : ContinuousAt fInv (ramCriticalCurve f σ s)⁻¹)
    (hinv : fInv (f ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ)))) =
      (σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) :
    ContinuousAt (fun u ↦ electrostaticPotential (ramThermoPotential f fInv σ) u)
      (ramCriticalCurve f σ s) := by
  let u₀ : ℂ := ramCriticalCurve f σ s
  have hu₀_ne : u₀ ≠ 0 := by
    rw [show u₀ = (f _)⁻¹ from ramCriticalCurve_apply f σ s]; exact inv_ne_zero hfz₀_ne
  have hnorm_cont : ContinuousAt (fun u : ℂ ↦ ‖fInv u⁻¹‖) u₀ :=
    (hfInv_cont.comp (continuousAt_inv₀ hu₀_ne)).norm
  have hnorm_u₀ : ‖fInv u₀⁻¹‖ = σ := (ramThermoPotential_continuous_on_curve hσ hinv).1
  have hval_u₀ : electrostaticPotential (ramThermoPotential f fInv σ) u₀ = -Real.log σ :=
    (ramThermoPotential_continuous_on_curve hσ hinv).2
  have hcont_log : ContinuousAt (fun u : ℂ ↦ -Real.log ‖fInv u⁻¹‖) u₀ :=
    ((Real.continuousAt_log (hnorm_u₀ ▸ hσ.ne')).comp hnorm_cont).neg
  have hlog_dist : Tendsto (fun u : ℂ ↦ |-Real.log ‖fInv u⁻¹‖ - (-Real.log σ)|)
      (𝓝 u₀) (𝓝 0) := by
    have ht := tendsto_iff_dist_tendsto_zero.mp hcont_log.tendsto
    rw [hnorm_u₀] at ht
    simp only [Real.dist_eq] at ht
    exact ht
  change Tendsto (fun u ↦ electrostaticPotential (ramThermoPotential f fInv σ) u) (𝓝 u₀)
    (𝓝 (electrostaticPotential (ramThermoPotential f fInv σ) u₀))
  rw [hval_u₀, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlog_dist
  filter_upwards [hnorm_cont.eventually (Ioi_mem_nhds (hnorm_u₀ ▸ hσ))] with u _
  rw [electrostaticPotential_apply, ramThermoPotential_def]
  split_ifs
  · rw [Complex.neg_re, Complex.log_re, Real.dist_eq]
  · rw [Complex.neg_re, Complex.ofReal_re, dist_self]
    exact abs_nonneg _

/-- Derivative jump across the critical locus `γ(s) = 1 / f(σ e^{i s})`:
`(ψ₋'(γ(s)) - ψ₊'(γ(s))) * γ'(s) = i` and `(ψ₋'(γ(s)) - ψ₊'(γ(s))) * γ'(s) / (2π i) = (2π)⁻¹`
(Equations (32)--(35)). -/
theorem ramCriticalCurve_deriv_jump {f fInv : ℂ → ℂ} {f' fInv' : ℂ} {σ s : ℝ}
    (hσ : 0 < σ)
    (hz₀_slit : (σ : ℂ) * Complex.exp (Complex.I * (s : ℂ)) ∈ Complex.slitPlane)
    (hf : HasDerivAt f f' ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))))
    (hfz₀_ne : f ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ≠ 0)
    (hfInv : HasDerivAt fInv fInv' (ramCriticalCurve f σ s)⁻¹)
    (hloc : ∀ᶠ z in nhds ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))), fInv (f z) = z) :
    let ψPlus : ℂ → ℂ := fun u ↦ -Complex.log (fInv u⁻¹)
    let ψMinus : ℂ → ℂ := fun _ ↦ -(Real.log σ : ℂ)
    (deriv ψMinus (ramCriticalCurve f σ s) - deriv ψPlus (ramCriticalCurve f σ s)) *
        deriv (ramCriticalCurve f σ) s = Complex.I ∧
      (deriv ψMinus (ramCriticalCurve f σ s) - deriv ψPlus (ramCriticalCurve f σ s)) *
          deriv (ramCriticalCurve f σ) s / (2 * Real.pi * Complex.I) = (2 * Real.pi : ℂ)⁻¹ := by
  intro ψPlus ψMinus
  let z₀ : ℂ := (σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))
  let u₀ : ℂ := ramCriticalCurve f σ s
  have hz₀_ne : z₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne') (Complex.exp_ne_zero _)
  have hu₀_eq : u₀ = (f z₀)⁻¹ := ramCriticalCurve_apply f σ s
  have hu₀_inv : u₀⁻¹ = f z₀ := by rw [hu₀_eq, inv_inv]
  have hu₀_ne : u₀ ≠ 0 := hu₀_eq ▸ inv_ne_zero hfz₀_ne
  have hfInv_z₀ : fInv (f z₀) = z₀ :=
    Filter.Eventually.self_of_nhds (p := fun z ↦ fInv (f z) = z) hloc
  have hfinv_mul := deriv_inv_comp_eq_one hf (hu₀_inv ▸ hfInv) hloc
  have hψMinus : deriv ψMinus u₀ = 0 := deriv_const u₀ _
  have hψPlus : deriv ψPlus u₀ = fInv' * (f z₀) ^ 2 / z₀ := by
    have hlog := ((hfInv.comp u₀ (hasDerivAt_inv hu₀_ne)).clog
      (by simpa [Function.comp_apply, hu₀_inv, hfInv_z₀] using hz₀_slit)).neg
    rw [show ψPlus = -fun t : ℂ ↦ Complex.log ((fInv ∘ Inv.inv) t) from rfl, hlog.deriv,
      Function.comp_apply, hu₀_inv, hfInv_z₀, hu₀_eq, inv_pow, inv_inv]
    ring
  have hγ := deriv_ramCriticalCurve hf hfz₀_ne
  have hjump : (deriv ψMinus u₀ - deriv ψPlus u₀) * deriv (ramCriticalCurve f σ) s = Complex.I := by
    rw [hψMinus, hψPlus, hγ]
    calc (0 - fInv' * (f z₀) ^ 2 / z₀) * -(Complex.I * z₀ * f' / (f z₀) ^ 2)
        = (fInv' * f') * Complex.I * ((f z₀) ^ 2 / (f z₀) ^ 2) * (z₀ / z₀) := by ring
      _ = Complex.I := by
        rw [hfinv_mul, div_self (pow_ne_zero 2 hfz₀_ne), div_self hz₀_ne]; ring
  refine ⟨hjump, ?_⟩
  rw [hjump]; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- Exact evaluation of `lineZeroDensityFromDeriv` along `γ(s) = 1 / f(σ e^{i s})` with inward
unit normal `n(s) = i γ'(s) / ‖γ'(s)‖`: equals `(2π)⁻¹` (Equations (7), (35)). -/
theorem ramCriticalCurve_lineZeroDensity {f fInv : ℂ → ℂ} {f' : ℂ} {σ s : ℝ} (hσ : 0 < σ)
    (hz₀_slit : (σ : ℂ) * Complex.exp (Complex.I * (s : ℂ)) ∈ Complex.slitPlane)
    (hf : HasDerivAt f f' ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))))
    (hfz₀_ne : f ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ≠ 0)
    (hfInv_an : AnalyticAt ℂ fInv (ramCriticalCurve f σ s)⁻¹)
    (hloc : ∀ᶠ z in nhds ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))), fInv (f z) = z) :
    let ψPlus : ℂ → ℂ := fun u ↦ -Complex.log (fInv u⁻¹)
    let ψMinus : ℂ → ℂ := fun _ ↦ -(Real.log σ : ℂ)
    let γ : ℝ → ℂ := ramCriticalCurve f σ
    let n : ℝ → ℂ := fun t ↦ Complex.I * (deriv γ t / (‖deriv γ t‖ : ℂ))
    lineZeroDensityFromDeriv ψPlus ψMinus γ n s = (2 * Real.pi)⁻¹ := by
  intro ψPlus ψMinus γ n
  let z₀ : ℂ := (σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))
  let u₀ : ℂ := ramCriticalCurve f σ s
  have hu₀_ne : u₀ ≠ 0 := by
    rw [show u₀ = (f z₀)⁻¹ from ramCriticalCurve_apply f σ s]; exact inv_ne_zero hfz₀_ne
  have hfInv_z₀ : fInv (f z₀) = z₀ :=
    Filter.Eventually.self_of_nhds (p := fun z ↦ fInv (f z) = z) hloc
  have hfinv_eq : fInv u₀⁻¹ = z₀ := by
    rw [show u₀⁻¹ = f z₀ by rw [show u₀ = (f z₀)⁻¹ from ramCriticalCurve_apply f σ s, inv_inv],
      hfInv_z₀]
  have hjump := (ramCriticalCurve_deriv_jump hσ hz₀_slit hf hfz₀_ne
    hfInv_an.differentiableAt.hasDerivAt hloc).1
  have hγ_ne : deriv γ s ≠ 0 := fun h0 ↦ by
    rw [show ramCriticalCurve f σ = γ from rfl, h0, mul_zero] at hjump
    exact Complex.I_ne_zero hjump.symm
  have hnorm_ne : (‖deriv γ s‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hγ_ne
  have hnorm_c : (‖deriv γ s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
  have hγ_eq : deriv γ s = -Complex.I * (‖deriv γ s‖ : ℂ) * n s := by
    dsimp only [n]
    calc deriv γ s = -(Complex.I * Complex.I) * ((‖deriv γ s‖ : ℂ) / (‖deriv γ s‖ : ℂ)) *
            deriv γ s := by rw [Complex.I_mul_I, div_self hnorm_c]; ring
      _ = -Complex.I * (‖deriv γ s‖ : ℂ) * (Complex.I * (deriv γ s / (‖deriv γ s‖ : ℂ))) := by ring
  have hprod_n : (deriv ψPlus u₀ - deriv ψMinus u₀) * n s = ((‖deriv γ s‖⁻¹ : ℝ) : ℂ) := by
    have hneg : (deriv ψPlus u₀ - deriv ψMinus u₀) * (-Complex.I * (‖deriv γ s‖ : ℂ) * n s) =
        -Complex.I := by rw [← hγ_eq]; linear_combination -hjump
    push_cast
    calc (deriv ψPlus u₀ - deriv ψMinus u₀) * n s
        = ((deriv ψPlus u₀ - deriv ψMinus u₀) * (-Complex.I * (‖deriv γ s‖ : ℂ) * n s)) /
            (-Complex.I * (‖deriv γ s‖ : ℂ)) := by field_simp [Complex.I_ne_zero, hnorm_c]
      _ = (-Complex.I) / (-Complex.I * (‖deriv γ s‖ : ℂ)) := by rw [hneg]
      _ = (‖deriv γ s‖ : ℂ)⁻¹ := by field_simp [Complex.I_ne_zero, hnorm_c]
  have hψPlus_an : AnalyticAt ℂ ψPlus u₀ :=
    ((_root_.analyticAt_clog (by rw [Function.comp_apply, hfinv_eq]; exact hz₀_slit)).comp
      (hfInv_an.comp (analyticAt_id.inv hu₀_ne))).neg
  have hlim_val : Tendsto (fun δ : ℝ ↦ ((deriv ψPlus (u₀ + (δ : ℂ) * n s) -
      deriv ψMinus (u₀ - (δ : ℂ) * n s)) * n s).re) (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv γ s‖⁻¹) := by
    have hpath : ContinuousAt (fun δ : ℝ ↦ u₀ + (δ : ℂ) * n s) 0 :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hderiv_cont : ContinuousAt (deriv ψPlus) (u₀ + ((0 : ℝ) : ℂ) * n s) := by
      simpa using hψPlus_an.deriv.continuousAt
    have hlim_c : Tendsto (fun δ : ℝ ↦ deriv ψPlus (u₀ + (δ : ℂ) * n s)) (𝓝[>] (0 : ℝ))
        (𝓝 (deriv ψPlus u₀)) := by
      have hcomp : ContinuousAt (fun δ : ℝ ↦ deriv ψPlus (u₀ + (δ : ℂ) * n s)) 0 :=
        hderiv_cont.comp (f := fun δ : ℝ ↦ u₀ + (δ : ℂ) * n s) hpath
      rw [show deriv ψPlus u₀ = deriv ψPlus (u₀ + ((0 : ℝ) : ℂ) * n s) by simp]
      exact hcomp.tendsto.mono_left nhdsWithin_le_nhds
    have hzero_m : deriv ψMinus u₀ = 0 := deriv_const _ _
    have htot := Complex.continuous_re.continuousAt.tendsto.comp
      ((hlim_c.sub (tendsto_const_nhds (x := (0 : ℂ)))).mul_const (n s))
    rw [sub_zero, ← sub_zero (deriv ψPlus u₀), ← hzero_m, hprod_n, Complex.ofReal_re] at htot
    exact htot.congr fun δ ↦ by
      simp [hzero_m, show deriv ψMinus (u₀ - (δ : ℂ) * n s) = 0 from deriv_const _ _]
  rw [lineZeroDensityFromDeriv_apply]
  change (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun δ : ℝ ↦
      ((deriv ψPlus (u₀ + (δ : ℂ) * n s) -
        deriv ψMinus (u₀ - (δ : ℂ) * n s)) * n s).re) * ‖deriv γ s‖ / (2 * Real.pi) =
      (2 * Real.pi)⁻¹
  rw [hlim_val.limUnder_eq, inv_mul_cancel₀ hnorm_ne, one_div]

/-- Total normalized zero count along the critical locus: integrating `lineZeroDensityFromDeriv`
over `s ∈ [0, 2π]` yields `1` (Equations (7), (35)). -/
theorem ramCriticalCurve_lineZeroDensity_integral {f fInv : ℂ → ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hcurve : ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi),
      (∃ f' : ℂ, HasDerivAt f f' ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ)))) ∧
        f ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ≠ 0 ∧
        AnalyticAt ℂ fInv (ramCriticalCurve f σ s)⁻¹ ∧
        (∀ᶠ z in nhds ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))), fInv (f z) = z)) :
    let ψPlus : ℂ → ℂ := fun u ↦ -Complex.log (fInv u⁻¹)
    let ψMinus : ℂ → ℂ := fun _ ↦ -(Real.log σ : ℂ)
    let γ : ℝ → ℂ := ramCriticalCurve f σ
    let n : ℝ → ℂ := fun t ↦ Complex.I * (deriv γ t / (‖deriv γ t‖ : ℂ))
    ∫ s in (0 : ℝ)..(2 * Real.pi), lineZeroDensityFromDeriv ψPlus ψMinus γ n s = 1 := by
  intro ψPlus ψMinus γ n
  have hae : ∀ᵐ s : ℝ ∂volume, s ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      lineZeroDensityFromDeriv ψPlus ψMinus γ n s = (2 * Real.pi)⁻¹ := by
    have hnull : volume ({Real.pi, 2 * Real.pi} : Set ℝ) = 0 :=
      (Set.toFinite ({Real.pi, 2 * Real.pi} : Set ℝ)).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs_not hs_mem
    rw [Set.uIoc_of_le (by positivity)] at hs_mem
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs_not
    have hs_in : s ∈ Set.Ioo (0 : ℝ) Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi) := by
      rcases lt_or_gt_of_ne hs_not.1 with h1 | h2
      · exact Or.inl ⟨hs_mem.1, h1⟩
      · exact Or.inr ⟨h2, lt_of_le_of_ne hs_mem.2 hs_not.2⟩
    have hslit : (σ : ℂ) * Complex.exp (Complex.I * (s : ℂ)) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; right
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        mul_comm Complex.I (s : ℂ), Complex.exp_ofReal_mul_I_im]
      rcases hs_in with ⟨hs0, hsπ⟩ | ⟨hsπ, hs2π⟩
      · exact (mul_pos hσ (Real.sin_pos_of_pos_of_lt_pi hs0 hsπ)).ne'
      · have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hsπ) (by linarith)
        rw [show Real.sin s = -Real.sin (s - Real.pi) by rw [Real.sin_sub_pi]; ring]
        exact (mul_neg_of_pos_of_neg hσ (by linarith)).ne
    rcases hcurve s hs_in with ⟨⟨f', hf⟩, hfz₀, hfInv_an, hloc⟩
    exact ramCriticalCurve_lineZeroDensity hσ hslit hf hfz₀ hfInv_an hloc
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- Non-differentiability of the electrostatic potential `Φ(u) = Re ψ(u)` at points on the critical
locus `γ(s) = 1 / f(σ e^{i s})`: the normal directional derivative jumps from `0` in the `-` phase
to `‖γ'(s)‖⁻¹ > 0` in the `+` phase (Equations (32)--(35)). -/
theorem ramThermoPotential_not_differentiableAt_curve {f fInv : ℂ → ℂ} {f' : ℂ} {σ s : ℝ}
    (hσ : 0 < σ)
    (hz₀_slit : (σ : ℂ) * Complex.exp (Complex.I * (s : ℂ)) ∈ Complex.slitPlane)
    (hf : HasDerivAt f f' ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))))
    (hfz₀_ne : f ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ≠ 0)
    (hfInv_an : AnalyticAt ℂ fInv (ramCriticalCurve f σ s)⁻¹)
    (hloc : ∀ᶠ z in nhds ((σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))), fInv (f z) = z) :
    ¬ DifferentiableAt ℝ (fun u : ℂ ↦ electrostaticPotential (ramThermoPotential f fInv σ) u)
      (ramCriticalCurve f σ s) := by
  intro hdiff
  let z₀ : ℂ := (σ : ℂ) * Complex.exp (Complex.I * (s : ℂ))
  let u₀ : ℂ := ramCriticalCurve f σ s
  let γ : ℝ → ℂ := ramCriticalCurve f σ
  let n₀ : ℂ := Complex.I * (deriv γ s / (‖deriv γ s‖ : ℂ))
  have hjump := (ramCriticalCurve_deriv_jump hσ hz₀_slit hf hfz₀_ne
    hfInv_an.differentiableAt.hasDerivAt hloc).1
  have hγ_ne : deriv γ s ≠ 0 := fun h0 ↦ by
    rw [show ramCriticalCurve f σ = γ from rfl, h0, mul_zero] at hjump
    exact Complex.I_ne_zero hjump.symm
  have hnorm_pos : 0 < ‖deriv γ s‖ := norm_pos_iff.mpr hγ_ne
  have hu₀_eq : u₀ = (f z₀)⁻¹ := ramCriticalCurve_apply f σ s
  have hu₀_inv : u₀⁻¹ = f z₀ := by rw [hu₀_eq, inv_inv]
  have hu₀_ne : u₀ ≠ 0 := hu₀_eq ▸ inv_ne_zero hfz₀_ne
  have hfInv_z₀ : fInv (f z₀) = z₀ :=
    Filter.Eventually.self_of_nhds (p := fun z ↦ fInv (f z) = z) hloc
  have hfinv_eq : fInv u₀⁻¹ = z₀ := by rw [hu₀_inv, hfInv_z₀]
  have hz₀_ne : z₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne') (Complex.exp_ne_zero _)
  have hz₀_norm : ‖z₀‖ = σ := norm_circlePoint hσ s
  have hfinv_mul := deriv_inv_comp_eq_one hf (hu₀_inv ▸ hfInv_an.differentiableAt.hasDerivAt) hloc
  have hfInv_an' : AnalyticAt ℂ fInv (f z₀) := hu₀_inv ▸ hfInv_an
  have hfinv_deriv_ne : deriv fInv (f z₀) ≠ 0 := left_ne_zero_of_mul_eq_one hfinv_mul
  have hfInv_strict : HasStrictDerivAt fInv (deriv fInv (f z₀)) (f z₀) :=
    hfInv_an'.hasStrictDerivAt
  let e := (hfInv_strict.hasStrictFDerivAt_equiv hfinv_deriv_ne).toOpenPartialHomeomorph fInv
  have he_src : e.source ∈ 𝓝 (f z₀) :=
    e.open_source.mem_nhds
      (hfInv_strict.hasStrictFDerivAt_equiv hfinv_deriv_ne).mem_toOpenPartialHomeomorph_source
  have hfInv_tendsto : Tendsto fInv (𝓝 (f z₀)) (𝓝 z₀) := by
    simpa [hfInv_z₀] using hfInv_an'.continuousAt.tendsto
  have hf_fInv_tendsto : Tendsto (fun w ↦ f (fInv w)) (𝓝 (f z₀)) (𝓝 (f z₀)) :=
    hf.continuousAt.tendsto.comp hfInv_tendsto
  have hright_inv : ∀ᶠ w in 𝓝 (f z₀), f (fInv w) = w := by
    have hcoe : (e : ℂ → ℂ) = fInv :=
      (hfInv_strict.hasStrictFDerivAt_equiv hfinv_deriv_ne).toOpenPartialHomeomorph_coe
    filter_upwards [he_src, hf_fInv_tendsto.eventually he_src,
      hfInv_tendsto.eventually hloc] with w hw_src hfw_src hfw_eq
    refine e.injOn hfw_src hw_src ?_
    rw [congrFun hcoe _, congrFun hcoe _]
    exact hfw_eq
  have hγ_val := deriv_ramCriticalCurve hf hfz₀_ne
  let g : ℂ → ℂ := fun u ↦ fInv u⁻¹
  have hg_deriv : HasDerivAt g (deriv fInv (f z₀) * -(f z₀) ^ 2) u₀ := by
    convert hfInv_an.differentiableAt.hasDerivAt.comp u₀ (hasDerivAt_inv hu₀_ne) using 1
    · rfl
    · rw [hu₀_inv, hu₀_eq, inv_pow, inv_inv]
  let h : ℝ → ℂ := fun δ ↦ g (u₀ + (δ : ℂ) * n₀)
  have hpath : HasDerivAt (fun δ : ℝ ↦ u₀ + (δ : ℂ) * n₀) n₀ 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const n₀).const_add u₀)
  have hh_deriv : HasDerivAt h (-z₀ / (‖deriv γ s‖ : ℂ)) 0 := by
    have hn₀ : n₀ = Complex.I * (-(Complex.I * z₀ * f' / (f z₀) ^ 2) / (‖deriv γ s‖ : ℂ)) := by
      dsimp only [n₀]; rw [show deriv γ s = deriv (ramCriticalCurve f σ) s from rfl, hγ_val]
    have hval : n₀ * (deriv fInv (f z₀) * -(f z₀) ^ 2) = -z₀ / (‖deriv γ s‖ : ℂ) := by
      rw [hn₀]
      calc Complex.I * (-(Complex.I * z₀ * f' / (f z₀) ^ 2) / (‖deriv γ s‖ : ℂ)) *
              (deriv fInv (f z₀) * -(f z₀) ^ 2)
          = (Complex.I * Complex.I) * (deriv fInv (f z₀) * f') *
              ((f z₀) ^ 2 / (f z₀) ^ 2) * z₀ / (‖deriv γ s‖ : ℂ) := by ring
        _ = -z₀ / (‖deriv γ s‖ : ℂ) := by
            rw [Complex.I_mul_I, hfinv_mul, div_self (pow_ne_zero 2 hfz₀_ne)]; ring
    have hh_d := (show HasDerivAt g (deriv fInv (f z₀) * -(f z₀) ^ 2)
      (u₀ + ((0 : ℝ) : ℂ) * n₀) by simpa using hg_deriv).scomp 0 hpath
    rw [smul_eq_mul, hval] at hh_d; exact hh_d
  let sqNorm : ℝ → ℝ := fun δ ↦ (h δ).re ^ 2 + (h δ).im ^ 2
  have hsq_eq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hh0 : h 0 = z₀ := by simp [h, g, hfinv_eq]
  have hsq_deriv : HasDerivAt sqNorm (-2 * σ ^ 2 / ‖deriv γ s‖) 0 := by
    have hd := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh_deriv).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hh_deriv).pow 2)
    have hsmul : -z₀ / (‖deriv γ s‖ : ℂ) = (-‖deriv γ s‖⁻¹ : ℝ) • z₀ := by
      rw [Complex.real_smul]; push_cast; ring
    have hval : ((2 : ℕ) : ℝ) * (Complex.reCLM ∘ h) 0 ^ (2 - 1) *
          Complex.reCLM (-z₀ / (‖deriv γ s‖ : ℂ)) +
        ((2 : ℕ) : ℝ) * (Complex.imCLM ∘ h) 0 ^ (2 - 1) *
          Complex.imCLM (-z₀ / (‖deriv γ s‖ : ℂ)) = -2 * σ ^ 2 / ‖deriv γ s‖ := by
      simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, hh0, hsmul,
        Complex.smul_re, Complex.smul_im, smul_eq_mul, Nat.add_one_sub_one, pow_one,
        Nat.cast_ofNat]
      have hz0 := hsq_eq z₀; rw [hz₀_norm] at hz0
      calc 2 * z₀.re * (-‖deriv γ s‖⁻¹ * z₀.re) + 2 * z₀.im * (-‖deriv γ s‖⁻¹ * z₀.im)
          = -2 * (z₀.re ^ 2 + z₀.im ^ 2) * ‖deriv γ s‖⁻¹ := by ring
        _ = -2 * σ ^ 2 / ‖deriv γ s‖ := by rw [hz0, div_eq_mul_inv]
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun δ ↦ by
      simp [sqNorm, Complex.reCLM_apply, Complex.imCLM_apply])
  have hneg_slope : ∀ᶠ δ : ℝ in 𝓝[≠] 0, slope sqNorm 0 δ < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hsq_deriv).eventually (Iio_mem_nhds
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hσ)) hnorm_pos))
  let Φ : ℂ → ℝ := fun u ↦ electrostaticPotential (ramThermoPotential f fInv σ) u
  let α : ℝ → ℝ := fun δ ↦ Φ (u₀ + (δ : ℂ) * n₀)
  have hdiff' : DifferentiableAt ℝ Φ (u₀ + ((0 : ℝ) : ℂ) * n₀) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]; exact hdiff
  have hα_deriv : HasDerivAt α (deriv α 0) 0 :=
    (hdiff'.comp 0 hpath.differentiableAt).hasDerivAt
  have hsq0 : sqNorm 0 = σ ^ 2 := by dsimp [sqNorm]; rw [hsq_eq, hh0, hz₀_norm]
  have hΦ0 : α 0 = -Real.log σ := by
    simpa [α, Φ, u₀] using (ramThermoPotential_continuous_on_curve hσ hfInv_z₀).2
  have hpath_at0 : (fun δ : ℝ ↦ u₀ + (δ : ℂ) * n₀) 0 ≠ 0 := by simpa using hu₀_ne
  have hu_ne_ev : ∀ᶠ δ : ℝ in 𝓝 0, u₀ + (δ : ℂ) * n₀ ≠ 0 :=
    hpath.continuousAt.eventually_ne hpath_at0
  have hinv_tendsto : Tendsto (fun δ : ℝ ↦ (u₀ + (δ : ℂ) * n₀)⁻¹) (𝓝 0) (𝓝 (f z₀)) := by
    have ht := (continuousAt_inv₀ hpath_at0).tendsto.comp hpath.continuousAt.tendsto
    simpa [Function.comp_def, hu₀_inv] using ht
  have hf_h_ev : ∀ᶠ δ : ℝ in 𝓝 0, f (h δ) = (u₀ + (δ : ℂ) * n₀)⁻¹ :=
    hinv_tendsto.eventually hright_inv
  have hminus_ev : α =ᶠ[𝓝[≤] 0] fun _ ↦ -Real.log σ := by
    have hmem : {δ : ℝ | δ < 0 → slope sqNorm 0 δ < 0} ∈ 𝓝 0 :=
      (eventually_nhdsWithin_iff.mp hneg_slope).mono fun δ hδ hlt ↦ hδ hlt.ne
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with δ hδ_sl hδ_le
    dsimp only [α, Φ]; rw [electrostaticPotential_apply, ramThermoPotential_def]
    rcases eq_or_lt_of_le hδ_le with rfl | hδ_lt
    · simp only [Complex.ofReal_zero, zero_mul, add_zero, hfinv_eq, hz₀_norm]
      rw [ite_eq_right_iff.mpr fun hc ↦ (lt_irrefl σ hc.2.1).elim, Complex.neg_re,
        Complex.ofReal_re]
    · have h1 := hδ_sl hδ_lt; rw [slope_def_field, sub_zero] at h1
      have hpos_num : 0 < sqNorm δ - sqNorm 0 := by
        have := mul_pos_of_neg_of_neg h1 hδ_lt; rwa [div_mul_cancel₀ _ hδ_lt.ne] at this
      have hge : σ ≤ ‖h δ‖ := by nlinarith [hsq_eq (h δ), hsq0, norm_nonneg (h δ)]
      change (if u₀ + (δ : ℂ) * n₀ ≠ 0 ∧ ‖h δ‖ < σ ∧ f (h δ) = (u₀ + (δ : ℂ) * n₀)⁻¹ then
        -Complex.log (h δ) else -(Real.log σ : ℂ)).re = -Real.log σ
      rw [ite_eq_right_iff.mpr fun hc ↦ (not_lt_of_ge hge hc.2.1).elim, Complex.neg_re,
        Complex.ofReal_re]
  have hd_zero : deriv α 0 = 0 :=
    UniqueDiffWithinAt.eq_deriv (Set.Iic 0) (uniqueDiffWithinAt_Iic 0)
      (hα_deriv.hasDerivWithinAt.congr_of_eventuallyEq hminus_ev.symm hΦ0.symm)
      (hasDerivWithinAt_const 0 (Set.Iic 0) (-Real.log σ))
  have hplus_ev : α =ᶠ[𝓝[≥] 0] fun δ : ℝ ↦ (-Complex.log (h δ)).re := by
    have hmem : {δ : ℝ | 0 < δ → slope sqNorm 0 δ < 0} ∈ 𝓝 0 :=
      (eventually_nhdsWithin_iff.mp hneg_slope).mono fun δ hδ hgt ↦ hδ hgt.ne'
    filter_upwards [nhdsWithin_le_nhds hmem, nhdsWithin_le_nhds hu_ne_ev,
      nhdsWithin_le_nhds hf_h_ev, self_mem_nhdsWithin] with δ hδ_sl hu_ne hf_h hδ_ge
    dsimp only [α, Φ]; rw [electrostaticPotential_apply, ramThermoPotential_def]
    rcases eq_or_lt_of_le hδ_ge with rfl | hδ_gt
    · change (if u₀ + ((0 : ℝ) : ℂ) * n₀ ≠ 0 ∧ ‖h 0‖ < σ ∧
          f (h 0) = (u₀ + ((0 : ℝ) : ℂ) * n₀)⁻¹ then
        -Complex.log (h 0) else -(Real.log σ : ℂ)).re = (-Complex.log (h 0)).re
      rw [hh0, hz₀_norm, ite_eq_right_iff.mpr fun hc ↦ (lt_irrefl σ hc.2.1).elim,
        Complex.neg_re, Complex.ofReal_re, Complex.neg_re, Complex.log_re, hz₀_norm]
    · have h1 := hδ_sl hδ_gt; rw [slope_def_field, sub_zero] at h1
      have hneg_num : sqNorm δ - sqNorm 0 < 0 := by
        have := mul_neg_of_neg_of_pos h1 hδ_gt; rwa [div_mul_cancel₀ _ hδ_gt.ne'] at this
      have hlt : ‖h δ‖ < σ := by nlinarith [hsq_eq (h δ), hsq0, norm_nonneg (h δ), hσ]
      change (if u₀ + (δ : ℂ) * n₀ ≠ 0 ∧ ‖h δ‖ < σ ∧ f (h δ) = (u₀ + (δ : ℂ) * n₀)⁻¹ then
        -Complex.log (h δ) else -(Real.log σ : ℂ)).re = (-Complex.log (h δ)).re
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hu_ne, hlt, hf_h⟩).elim]
  have hlog_h : HasDerivAt (fun δ : ℝ ↦ (-Complex.log (h δ)).re) ‖deriv γ s‖⁻¹ 0 := by
    have hlog := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hh_deriv.clog_real (hh0.symm ▸ hz₀_slit)).neg
    have hval : Complex.reCLM (-(-z₀ / (‖deriv γ s‖ : ℂ) / h 0)) = ‖deriv γ s‖⁻¹ := by
      rw [hh0, show -(-z₀ / (‖deriv γ s‖ : ℂ) / z₀) = ((‖deriv γ s‖⁻¹ : ℝ) : ℂ) by
        push_cast; field_simp [hz₀_ne, hnorm_pos.ne'], Complex.reCLM_apply,
        Complex.ofReal_re]
    rw [hval] at hlog
    exact hlog.congr_of_eventuallyEq (Eventually.of_forall fun δ ↦ by
      simp [Complex.reCLM_apply])
  have hplus_val : deriv α 0 = ‖deriv γ s‖⁻¹ :=
    UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffWithinAt_Ici 0)
      (hα_deriv.hasDerivWithinAt.congr_of_eventuallyEq hplus_ev.symm (by
        rw [hΦ0, hh0, Complex.neg_re, Complex.log_re, hz₀_norm]))
      hlog_h.hasDerivWithinAt
  linarith [inv_pos.mpr hnorm_pos, hd_zero, hplus_val]

/-- Exterior thermodynamic limit (`‖z₀(u)‖ < R`): when `1 - u f(z)` has a unique simple zero
`z₀ ∈ Metric.ball 0 R` inside the disc of convergence, `Z_S(u) * z₀^S → (u z₀ f'(z₀))⁻¹ ≠ 0`,
eventually `Z_S(u) ≠ 0`, and `Re(ln Z_S(u) / S) → -ln ‖z₀‖` (Equations (32)--(34)). -/
theorem ramThermoPotential_tendsto_outside {w : ℕ → ℂ} {R : ℝ≥0} (hR : 0 < R)
    (hw : Summable (fun s : ℕ ↦ ‖w (s + 1)‖ * (R : ℝ) ^ (s + 1))) {u z₀ : ℂ} (hu : u ≠ 0)
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R) (hzero : 1 - u * boxGeneratingFun w z₀ = 0)
    (hderiv : deriv (fun z : ℂ ↦ 1 - u * boxGeneratingFun w z) z₀ ≠ 0)
    (huniq : ∀ z ∈ Metric.ball (0 : ℂ) R, 1 - u * boxGeneratingFun w z = 0 → z = z₀) :
    Tendsto (fun S : ℕ ↦ fixedParticlePartition w S u * z₀ ^ S) atTop
        (𝓝 ((u * z₀ * deriv (boxGeneratingFun w) z₀)⁻¹)) ∧
      (u * z₀ * deriv (boxGeneratingFun w) z₀)⁻¹ ≠ 0 ∧
      (∀ᶠ S : ℕ in atTop, fixedParticlePartition w S u ≠ 0) ∧
      Tendsto (fun S : ℕ ↦ (finiteThermoPotential (fixedParticlePartition w) S u).re) atTop
        (𝓝 (-Real.log ‖z₀‖)) := by
  let c_f : ℕ → ℂ := fun n ↦ if n = 0 then 0 else w n
  have hcf_sum : Summable (fun n : ℕ ↦ ‖c_f n‖ * (R : ℝ) ^ n) := by
    rw [← summable_nat_add_iff 1]; simpa [c_f] using hw
  have hfps_f := hasFPowerSeriesOnBall_ofScalars_of_summable hR hcf_sum
  have hbox_eq : (fun z : ℂ ↦ ∑' n : ℕ, c_f n * z ^ n) = boxGeneratingFun w := by
    ext z; rw [boxGeneratingFun_def]
    by_cases hz : Summable (fun n : ℕ ↦ c_f n * z ^ n)
    · rw [hz.tsum_eq_zero_add]; simp [c_f]
    · have hz' : ¬ Summable (fun k : ℕ ↦ w (k + 1) * z ^ (k + 1)) := fun hsum ↦
        hz ((summable_nat_add_iff 1).mp (by simpa [c_f] using hsum))
      rw [tsum_eq_zero_of_not_summable hz, tsum_eq_zero_of_not_summable hz']
  rw [hbox_eq] at hfps_f
  have hf_diff : DifferentiableOn ℂ (boxGeneratingFun w) (Metric.ball 0 R) := by
    simpa [Metric.eball_coe] using hfps_f.differentiableOn
  have hf_diff_z₀ := hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀)
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    have hbox0 : boxGeneratingFun w 0 = 0 := by simp [boxGeneratingFun_def]
    rw [h0, hbox0, mul_zero, sub_zero] at hzero; exact one_ne_zero hzero
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  have hz₀_lt_R : ‖z₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
  let C : ℂ → ℂ := fun z ↦ 1 - u * boxGeneratingFun w z
  have hC_diff : DifferentiableOn ℂ C (Metric.ball 0 R) :=
    (differentiableOn_const 1).sub (hf_diff.const_mul u)
  have hC_deriv : deriv C z₀ = -u * deriv (boxGeneratingFun w) z₀ := by
    dsimp only [C]; rw [((hf_diff_z₀.hasDerivAt.const_mul u).const_sub 1).deriv]; ring
  have hfd_ne : deriv (boxGeneratingFun w) z₀ ≠ 0 := fun h0 ↦ by
    rw [hC_deriv, h0, mul_zero] at hderiv; exact hderiv rfl
  let Q : ℂ → ℂ := Complex.simpleZeroQuotient C z₀
  have hQ_diff := Complex.differentiableOn_simpleZeroQuotient hC_diff hz₀ hz₀_ne hzero
  have hQ_ne : ∀ z ∈ Metric.ball (0 : ℂ) R, Q z ≠ 0 := fun z hz ↦
    Complex.simpleZeroQuotient_ne_zero hz₀_ne hderiv huniq hz
  let R₁ : ℂ → ℂ := fun z ↦ (Q z)⁻¹
  let H : ℂ → ℂ := Complex.simpleZeroQuotient (fun z ↦ R₁ z - R₁ z₀) z₀
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 R) :=
    Complex.differentiableOn_simpleZeroQuotient ((hQ_diff.inv hQ_ne).sub_const (R₁ z₀))
      hz₀ hz₀_ne (sub_self _)
  let a : ℂ := (u * z₀ * deriv (boxGeneratingFun w) z₀)⁻¹
  have ha_ne : a ≠ 0 := inv_ne_zero (mul_ne_zero (mul_ne_zero hu hz₀_ne) hfd_ne)
  have hR₁_self : R₁ z₀ = a := by
    have hQs : Q z₀ = u * z₀ * deriv (boxGeneratingFun w) z₀ := by
      dsimp only [Q]; rw [Complex.simpleZeroQuotient_self, hC_deriv]; ring
    dsimp only [R₁, a]; rw [hQs]
  have hdecomp : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, (C z)⁻¹ = a * (1 - z / z₀)⁻¹ + H z := fun z hz ↦ by
    have hz_ne : z ≠ z₀ := fun h ↦ by
      rw [Metric.mem_ball, dist_zero_right, h] at hz; exact lt_irrefl _ hz
    have h1sub_ne : 1 - z / z₀ ≠ 0 := fun h0 ↦
      hz_ne ((div_eq_one_iff_eq hz₀_ne).mp (sub_eq_zero.mp h0).symm)
    have hH_z : H z = (R₁ z - R₁ z₀) / (1 - z / z₀) := Complex.simpleZeroQuotient_of_ne hz_ne
    rw [← Complex.one_sub_div_mul_simpleZeroQuotient (C := C) hz₀_ne hzero, mul_inv,
      mul_comm (1 - z / z₀)⁻¹, hH_z, ← hR₁_self]
    change R₁ z * (1 - z / z₀)⁻¹ = R₁ z₀ * (1 - z / z₀)⁻¹ + (R₁ z - R₁ z₀) / (1 - z / z₀)
    field_simp [h1sub_ne]; ring
  obtain ⟨r', hz₀r', hr'R⟩ := exists_between hz₀_lt_R
  obtain ⟨r'', hr'r'', hr''R⟩ := exists_between hr'R
  let r'nn : ℝ≥0 := ⟨r', (hz₀_pos.trans hz₀r').le⟩
  let r''nn : ℝ≥0 := ⟨r'', (hz₀_pos.trans (hz₀r'.trans hr'r'')).le⟩
  have hr'0 : 0 < r'nn := hz₀_pos.trans hz₀r'
  have hr'r''_lt : (r'nn : ℝ≥0∞) < r''nn := ENNReal.coe_lt_coe.mpr hr'r''
  have hH_fps : HasFPowerSeriesOnBall H (cauchyPowerSeries H 0 r''nn) 0 r''nn :=
    (hH_diff.diffContOnCl_ball (Metric.closedBall_subset_ball hr''R)).hasFPowerSeriesOnBall
      (hz₀_pos.trans (hz₀r'.trans hr'r''))
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r').bddAbove_image
    ((hH_diff.continuousOn.mono (Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_ball (hr'r''.trans hr''R)))).norm)
  have hM_bound : ∀ z ∈ Metric.sphere (0 : ℂ) r'nn, ‖H z‖ ≤ M := fun z hz ↦ hM ⟨z, hz, rfl⟩
  let M_w : ℝ := ∑' s : ℕ, ‖w (s + 1)‖ * (R : ℝ) ^ (s + 1)
  let R₁_real : ℝ := min ((R : ℝ) / 2) (min (‖z₀‖ / 2) ((R : ℝ) / (2 * (‖u‖ * M_w + 1))))
  have hM_w_nn : 0 ≤ M_w := tsum_nonneg fun _ ↦ by positivity
  have hR₁_pos_r : 0 < R₁_real := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let R₁_nn : ℝ≥0 := ⟨R₁_real, hR₁_pos_r.le⟩
  let ε : ℝ≥0 := ⟨R₁_real / 2, by positivity⟩
  have hε0 : 0 < ε := NNReal.coe_pos.mp (half_pos hR₁_pos_r)
  have hεR₁ : ε < R₁_nn := by change R₁_real / 2 < R₁_real; linarith
  have hR₁_le_R : (R₁_nn : ℝ) ≤ R := (min_le_left _ _).trans (half_le_self (NNReal.coe_nonneg R))
  have hR₁_lt_R : (R₁_nn : ℝ) < R :=
    (min_le_left _ _).trans_lt (half_lt_self (NNReal.coe_pos.mpr hR))
  have hR₁_lt_z₀ : (R₁_nn : ℝ) < ‖z₀‖ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hz₀_pos)
  have hw_R₁ : Summable (fun s : ℕ ↦ ‖w (s + 1)‖ * (R₁_nn : ℝ) ^ (s + 1)) :=
    hw.of_nonneg_of_le (fun _ ↦ by positivity) fun s ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR₁_pos_r.le hR₁_le_R _) (norm_nonneg _)
  have hu_R₁ : ‖u‖ * (∑' s : ℕ, ‖w (s + 1)‖ * (R₁_nn : ℝ) ^ (s + 1)) < 1 := by
    have hle_sum : (∑' s : ℕ, ‖w (s + 1)‖ * (R₁_nn : ℝ) ^ (s + 1)) ≤ ((R₁_nn : ℝ) / R) * M_w := by
      rw [← tsum_mul_left]; refine hw_R₁.tsum_le_tsum (fun s ↦ ?_) (hw.mul_left _)
      rw [pow_succ', pow_succ']
      calc ‖w (s + 1)‖ * ((R₁_nn : ℝ) * (R₁_nn : ℝ) ^ s)
          ≤ ‖w (s + 1)‖ * ((R₁_nn : ℝ) * (R : ℝ) ^ s) := by gcongr
        _ = ((R₁_nn : ℝ) / R) * (‖w (s + 1)‖ * ((R : ℝ) * (R : ℝ) ^ s)) := by
            field_simp [(NNReal.coe_pos.mpr hR).ne']
    have hR₁_bd : (R₁_nn : ℝ) ≤ (R : ℝ) / (2 * (‖u‖ * M_w + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc ‖u‖ * (∑' s : ℕ, ‖w (s + 1)‖ * (R₁_nn : ℝ) ^ (s + 1))
        ≤ ‖u‖ * (((R₁_nn : ℝ) / R) * M_w) := mul_le_mul_of_nonneg_left hle_sum (norm_nonneg u)
      _ ≤ ‖u‖ * ((((R : ℝ) / (2 * (‖u‖ * M_w + 1))) / R) * M_w) := by gcongr
      _ = (‖u‖ * M_w) / (2 * (‖u‖ * M_w + 1)) := by field_simp [(NNReal.coe_pos.mpr hR).ne']
      _ < 1 := (div_lt_one (by positivity)).mpr (by linarith [mul_nonneg (norm_nonneg u) hM_w_nn])
  let c_geom : ℕ → ℂ := fun n ↦ a * (z₀⁻¹) ^ n
  have hgeom_sum : Summable (fun n : ℕ ↦ ‖c_geom n‖ * (R₁_nn : ℝ) ^ n) := by
    have hq : ‖z₀‖⁻¹ * (R₁_nn : ℝ) < 1 := by rw [inv_mul_lt_one₀ hz₀_pos]; exact hR₁_lt_z₀
    refine (summable_geometric_of_lt_one (by positivity) hq).mul_left ‖a‖ |>.congr fun n ↦ ?_
    simp only [c_geom, norm_mul, norm_pow, norm_inv, mul_pow, mul_assoc]
  have hgeom_fps' : HasFPowerSeriesOnBall (fun z : ℂ ↦ a * (1 - z / z₀)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ c_geom) 0 R₁_nn :=
    (hasFPowerSeriesOnBall_ofScalars_of_summable (lt_trans hε0 hεR₁) hgeom_sum).congr fun z hz ↦ by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hz
      have hzn : ‖z / z₀‖ < 1 := by
        rw [norm_div, div_lt_one hz₀_pos]
        exact (show ‖z‖ < R₁_nn from by exact_mod_cast (by simpa using hz : ‖z‖₊ < R₁_nn)).trans
          hR₁_lt_z₀
      rw [← ((hasSum_geometric_of_norm_lt_one hzn).mul_left a).tsum_eq]
      exact tsum_congr fun n ↦ by simp only [c_geom, div_eq_mul_inv, mul_pow]; ring
  have hcoeff_S : ∀ S : ℕ, 1 ≤ S → fixedParticlePartition w S u =
      a * (z₀⁻¹) ^ S + cauchyPowerSeries H 0 r''nn S (fun _ ↦ 1) := fun S hS ↦ by
    have hε_lt_z₀ : (ε : ℝ) < ‖z₀‖ := (NNReal.coe_lt_coe.mpr hεR₁).trans hR₁_lt_z₀
    have hε_lt_r'' : (ε : ℝ≥0∞) < r''nn := ENNReal.coe_lt_coe.mpr
      (hεR₁.trans (show R₁_nn < r''nn from hR₁_lt_z₀.trans (hz₀r'.trans hr'r'')))
    have hint_C := fixedParticlePartition_circleIntegral (lt_trans hε0 hεR₁) hε0 hεR₁ hw_R₁ hu_R₁ hS
    have hint_geom := cauchy_coeff_extraction hε0 (ENNReal.coe_lt_coe.mpr hεR₁) hgeom_fps' S
    rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hint_geom
    have hint_H := cauchy_coeff_extraction hε0 hε_lt_r'' hH_fps S
    have hci_geom : CircleIntegrable (fun z ↦ a * (1 - z / z₀)⁻¹ / z ^ (S + 1)) 0 (ε : ℝ) := by
      refine ContinuousOn.circleIntegrable (NNReal.coe_nonneg ε) fun z hz ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ (NNReal.coe_pos.mpr hε0).ne')
      have h1sub_ne : 1 - z / z₀ ≠ 0 := fun h0 ↦ by
        rw [(div_eq_one_iff_eq hz₀_ne).mp (sub_eq_zero.mp h0).symm] at hz; linarith
      exact (((continuousAt_const.sub (continuousAt_id.div_const z₀)).inv₀ h1sub_ne).const_mul a
        |>.div (continuousAt_id.pow (S + 1)) (pow_ne_zero _ hz_ne)).continuousWithinAt
    have hci_H : CircleIntegrable (fun z ↦ H z / z ^ (S + 1)) 0 (ε : ℝ) := by
      refine ContinuousOn.circleIntegrable (NNReal.coe_nonneg ε) fun z hz ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, hz]; exact (NNReal.coe_lt_coe.mpr hεR₁).trans hR₁_lt_R
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ (NNReal.coe_pos.mpr hε0).ne')
      exact ((hH_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz_ball)).div
        (continuousAt_id.pow (S + 1)) (pow_ne_zero _ hz_ne)).continuousWithinAt
    have hcongr : (∮ z in C(0, (ε : ℝ)), (C z)⁻¹ / z ^ (S + 1)) =
        ∮ z in C(0, (ε : ℝ)), (a * (1 - z / z₀)⁻¹ / z ^ (S + 1) + H z / z ^ (S + 1)) :=
      circleIntegral.integral_congr (NNReal.coe_nonneg ε) fun z hz ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hz
        rw [hdecomp z (by rw [Metric.mem_ball, dist_zero_right, hz]; exact hε_lt_z₀), add_div]
    have hadd : (∮ z in C(0, (ε : ℝ)), (C z)⁻¹ / z ^ (S + 1)) =
        (∮ z in C(0, (ε : ℝ)), a * (1 - z / z₀)⁻¹ / z ^ (S + 1)) +
        (∮ z in C(0, (ε : ℝ)), H z / z ^ (S + 1)) := by
      rw [hcongr]
      exact circleIntegral.integral_add hci_geom hci_H
    calc fixedParticlePartition w S u
        = (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, (ε : ℝ)), (C z)⁻¹ / z ^ (S + 1)) :=
          hint_C.symm
      _ = a * (z₀⁻¹) ^ S + cauchyPowerSeries H 0 r''nn S (fun _ ↦ 1) := by
          rw [hadd, mul_add, hint_geom, hint_H]
  have hrem_lim : Tendsto (fun S : ℕ ↦ cauchyPowerSeries H 0 r''nn S (fun _ ↦ 1) * z₀ ^ S)
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun S : ℕ ↦ M * (‖z₀‖ / r') ^ S) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (norm_nonneg z₀) (hz₀_pos.trans hz₀r').le)
        ((div_lt_one (hz₀_pos.trans hz₀r')).mpr hz₀r')).const_mul M
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun S ↦ ?_) hupper
    have hle := cauchy_coeff_norm_le hr'0 hr'r''_lt hH_fps hM_bound S
    rw [norm_mul, norm_pow]
    calc ‖cauchyPowerSeries H 0 r''nn S (fun _ ↦ 1)‖ * ‖z₀‖ ^ S
        ≤ (M * (r'nn : ℝ) ^ (-(S : ℤ))) * ‖z₀‖ ^ S :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg z₀) S)
      _ = M * (‖z₀‖ / r') ^ S := by
          rw [show (r'nn : ℝ) = r' from rfl, zpow_neg, zpow_natCast, div_pow]; ring
  have hmain_lim : Tendsto (fun S : ℕ ↦ fixedParticlePartition w S u * z₀ ^ S) atTop (𝓝 a) := by
    refine (show Tendsto (fun S : ℕ ↦ a + cauchyPowerSeries H 0 r''nn S (fun _ ↦ 1) * z₀ ^ S)
      atTop (𝓝 a) by simpa using tendsto_const_nhds.add hrem_lim).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with S hS
    rw [hcoeff_S S hS, add_mul, mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero S hz₀_ne), mul_one]
  have hev_ne : ∀ᶠ S : ℕ in atTop, fixedParticlePartition w S u ≠ 0 := by
    filter_upwards [hmain_lim.norm.eventually
      (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr ha_ne)))] with S hS h0
    rw [h0, zero_mul, norm_zero] at hS; linarith [norm_pos_iff.mpr ha_ne]
  have hthermo_lim : Tendsto
      (fun S : ℕ ↦ (finiteThermoPotential (fixedParticlePartition w) S u).re) atTop
      (𝓝 (-Real.log ‖z₀‖)) := by
    have hlog_div : Tendsto (fun S : ℕ ↦ Real.log ‖fixedParticlePartition w S u * z₀ ^ S‖ / (S : ℝ))
        atTop (𝓝 0) := by
      have hlog := (Real.continuousAt_log (norm_pos_iff.mpr ha_ne).ne').tendsto.comp hmain_lim.norm
      simpa using hlog.div_atTop tendsto_natCast_atTop_atTop
    refine (hlog_div.sub_const (Real.log ‖z₀‖)).congr' ?_ |>.trans (by rw [zero_sub])
    filter_upwards [eventually_ge_atTop 1, hev_ne] with S hS1 hZ_ne
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS1
    rw [finiteThermoPotential_apply, show (S : ℂ) = ((S : ℝ) : ℂ) by rfl, Complex.div_ofReal_re,
      Complex.log_re, norm_mul, norm_pow,
      Real.log_mul (norm_pos_iff.mpr hZ_ne).ne' (pow_pos hz₀_pos S).ne',
      Real.log_pow, add_div, mul_div_cancel_left₀ _ hS_pos.ne']; ring
  exact ⟨hmain_lim, ha_ne, hev_ne, hthermo_lim⟩

/-- Interior thermodynamic limit (`0 < u` inside the critical curve): for nonnegative weights `w`
with radius of convergence `σ > 0` satisfying `Real.log (w S) / S → -Real.log σ` and
`u * f(r) < 1` for all `r ∈ (0, σ)`, `Re(ln Z_S(u) / S) → -Real.log σ` (Equations (32)--(34)). -/
theorem ramThermoPotential_tendsto_inside {w : ℕ → ℝ} (hw : ∀ s : ℕ, 0 ≤ w s)
    (hw_pos : ∀ᶠ S : ℕ in atTop, 0 < w S) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 < u)
    (hsum : ∀ r ∈ Set.Ioo (0 : ℝ) σ,
      Summable (fun s : ℕ ↦ w (s + 1) * r ^ (s + 1)) ∧
        u * (∑' s : ℕ, w (s + 1) * r ^ (s + 1)) < 1)
    (hw_growth : Tendsto (fun S : ℕ ↦ Real.log (w S) / (S : ℝ)) atTop (𝓝 (-Real.log σ))) :
    Tendsto (fun S : ℕ ↦
        (finiteThermoPotential (fun k v ↦ fixedParticlePartition (fun s ↦ (w s : ℂ)) k v) S
          (u : ℂ)).re)
      atTop (𝓝 (-Real.log σ)) := by
  let wℂ : ℕ → ℂ := fun s ↦ (w s : ℂ)
  let r₀ : ℝ := σ / 2
  have hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) σ := ⟨half_pos hσ, half_lt_self hσ⟩
  have hre_eq : ∀ S : ℕ, (fixedParticlePartition wℂ S (u : ℂ)).re =
      ∑ N ∈ Finset.Icc 1 S, (canonicalPartition wℂ S N).re * u ^ N := fun S ↦ by
    rw [fixedParticlePartition_def, Complex.re_sum]
    exact Finset.sum_congr rfl fun N _ ↦ by
      rw [show (u : ℂ) ^ N = ((u ^ N : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have him_zero : ∀ S N : ℕ, (canonicalPartition wℂ S N).im = 0 := fun S N ↦
    (canonicalPartition_saddle_upper_bound hw hr₀.1 (hsum r₀ hr₀).1 S N).1
  have hre_nonneg : ∀ S N : ℕ, 0 ≤ (canonicalPartition wℂ S N).re := fun S N ↦
    (canonicalPartition_saddle_upper_bound hw hr₀.1 (hsum r₀ hr₀).1 S N).2.1
  have hZ_props : ∀ S : ℕ, 1 ≤ S →
      (fixedParticlePartition wℂ S (u : ℂ)).im = 0 ∧
        w S * u ≤ (fixedParticlePartition wℂ S (u : ℂ)).re := fun S hS ↦ by
    have him : (fixedParticlePartition wℂ S (u : ℂ)).im = 0 := by
      rw [fixedParticlePartition_def, Complex.im_sum]
      exact Finset.sum_eq_zero fun N _ ↦ by
        rw [show (u : ℂ) ^ N = ((u ^ N : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, him_zero S N, zero_mul]
    have hterm1 : (canonicalPartition wℂ S 1).re * u ^ 1 = w S * u := by
      rw [canonicalPartition_one_box wℂ hS, pow_one]; simp [wℂ]
    refine ⟨him, ?_⟩
    rw [hre_eq, ← hterm1]
    exact Finset.single_le_sum (fun N _ ↦ mul_nonneg (hre_nonneg S N) (pow_nonneg hu.le N))
      (Finset.mem_Icc.mpr ⟨le_rfl, hS⟩)
  have hupper_bd : ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) σ → ∀ S : ℕ, 1 ≤ S →
      (fixedParticlePartition wℂ S (u : ℂ)).re ≤
        (1 - u * ∑' s : ℕ, w (s + 1) * r ^ (s + 1))⁻¹ * r⁻¹ ^ S := fun {r} hr S hS ↦ by
    rcases hsum r hr with ⟨hsumm_r, hu_r⟩
    let M_r : ℝ := ∑' s : ℕ, w (s + 1) * r ^ (s + 1)
    have hq_nn : 0 ≤ u * M_r :=
      mul_nonneg hu.le (tsum_nonneg fun s ↦ mul_nonneg (hw (s + 1)) (pow_nonneg hr.1.le _))
    have hgeom_sum : ∑ N ∈ Finset.Icc 1 S, (u * M_r) ^ N ≤ (1 - u * M_r)⁻¹ := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun N hN ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hN).2))
        fun _ _ _ ↦ pow_nonneg hq_nn _).trans ?_
      rw [← (hasSum_geometric_of_lt_one hq_nn hu_r).tsum_eq]
      exact (hasSum_geometric_of_lt_one hq_nn hu_r).summable.sum_le_tsum _ fun _ _ ↦
        pow_nonneg hq_nn _
    rw [hre_eq]
    calc ∑ N ∈ Finset.Icc 1 S, (canonicalPartition wℂ S N).re * u ^ N
        ≤ ∑ N ∈ Finset.Icc 1 S, (M_r ^ N / r ^ S) * u ^ N :=
          Finset.sum_le_sum fun N _ ↦ mul_le_mul_of_nonneg_right
            (canonicalPartition_saddle_upper_bound hw hr.1 hsumm_r S N).2.2 (pow_nonneg hu.le N)
      _ = r⁻¹ ^ S * ∑ N ∈ Finset.Icc 1 S, (u * M_r) ^ N := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun N _ ↦ ?_
          rw [div_eq_mul_inv, inv_pow, mul_pow]; ring
      _ ≤ r⁻¹ ^ S * (1 - u * M_r)⁻¹ :=
          mul_le_mul_of_nonneg_left hgeom_sum (pow_nonneg (inv_nonneg.mpr hr.1.le) S)
      _ = (1 - u * M_r)⁻¹ * r⁻¹ ^ S := mul_comm _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr_mem, hr_bd⟩ : ∃ r ∈ Set.Ioo (0 : ℝ) σ, -Real.log r < -Real.log σ + ε / 2 := by
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((Real.continuousAt_log hσ.ne').neg.eventually
        (gt_mem_nhds (by linarith : -Real.log σ < -Real.log σ + ε / 2)))
    let r : ℝ := max (σ / 2) (σ - δ / 2)
    refine ⟨r, ⟨lt_max_of_lt_left (half_pos hσ), max_lt (half_lt_self hσ) (by linarith)⟩, hδ ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [max_le (half_lt_self hσ).le (by linarith : σ - δ / 2 ≤ σ)],
      by linarith [le_max_right (σ / 2) (σ - δ / 2)]⟩
  let M_r : ℝ := ∑' s : ℕ, w (s + 1) * r ^ (s + 1)
  have hC_pos : 0 < (1 - u * M_r)⁻¹ := inv_pos.mpr (sub_pos.mpr (hsum r hr_mem).2)
  have hupper_lim : Tendsto (fun S : ℕ ↦ Real.log (1 - u * M_r)⁻¹ / (S : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow_lim : Tendsto (fun S : ℕ ↦ (Real.log (w S) + Real.log u) / (S : ℝ)) atTop
      (𝓝 (-Real.log σ)) := by
    simpa [add_div] using hw_growth.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun S : ℕ ↦ Real.log u / (S : ℝ)) atTop (𝓝 0))
  have hev : ∀ᶠ S : ℕ in atTop,
      dist ((finiteThermoPotential (fun k v ↦ fixedParticlePartition wℂ k v) S (u : ℂ)).re)
        (-Real.log σ) < ε := by
    filter_upwards [eventually_ge_atTop 1, hw_pos,
      hlow_lim.eventually (lt_mem_nhds (by linarith : -Real.log σ - ε < -Real.log σ)),
      hupper_lim.eventually (gt_mem_nhds (half_pos hε))] with S hS1 hwS hlow_S hup_S
    obtain ⟨him_S, hre_ge⟩ := hZ_props S hS1
    have hZ_pos : 0 < (fixedParticlePartition wℂ S (u : ℂ)).re :=
      lt_of_lt_of_le (mul_pos hwS hu) hre_ge
    have hnorm_S : ‖fixedParticlePartition wℂ S (u : ℂ)‖ =
        (fixedParticlePartition wℂ S (u : ℂ)).re := by
      have hsq : ‖fixedParticlePartition wℂ S (u : ℂ)‖ ^ 2 =
          (fixedParticlePartition wℂ S (u : ℂ)).re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him_S]; ring
      nlinarith [norm_nonneg (fixedParticlePartition wℂ S (u : ℂ)), hZ_pos]
    have hpot_eq : (finiteThermoPotential (fun k v ↦ fixedParticlePartition wℂ k v) S (u : ℂ)).re =
        Real.log (fixedParticlePartition wℂ S (u : ℂ)).re / (S : ℝ) := by
      rw [finiteThermoPotential_apply, show (S : ℂ) = ((S : ℝ) : ℂ) by rfl,
        Complex.div_ofReal_re, Complex.log_re, hnorm_S]
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS1
    have hlow_ineq : -Real.log σ - ε < Real.log (fixedParticlePartition wℂ S (u : ℂ)).re / S := by
      have hlog_le : Real.log (w S) + Real.log u ≤
          Real.log (fixedParticlePartition wℂ S (u : ℂ)).re := by
        rw [← Real.log_mul hwS.ne' hu.ne']; exact Real.log_le_log (mul_pos hwS hu) hre_ge
      exact lt_of_lt_of_le hlow_S (div_le_div_of_nonneg_right hlog_le hS_pos.le)
    have hup_ineq : Real.log (fixedParticlePartition wℂ S (u : ℂ)).re / S < -Real.log σ + ε := by
      have h1 := Real.log_le_log hZ_pos (hupper_bd hr_mem S hS1)
      rw [Real.log_mul hC_pos.ne' (pow_pos (inv_pos.mpr hr_mem.1) S).ne', Real.log_pow,
        Real.log_inv r] at h1
      have hdiv_le : Real.log (fixedParticlePartition wℂ S (u : ℂ)).re / S ≤
          Real.log (1 - u * M_r)⁻¹ / S - Real.log r := by
        calc Real.log (fixedParticlePartition wℂ S (u : ℂ)).re / S
            ≤ (Real.log (1 - u * M_r)⁻¹ + (S : ℝ) * (-Real.log r)) / S :=
              div_le_div_of_nonneg_right h1 hS_pos.le
          _ = Real.log (1 - u * M_r)⁻¹ / S - Real.log r := by
              rw [add_div, mul_div_cancel_left₀ _ hS_pos.ne']; ring
      linarith
    rw [hpot_eq, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  exact eventually_atTop.mp hev

end Papers.arxiv_2501_14953
