module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import Papers.arxiv_2508_04520.OuterKeyhole
public import PaperLib.Analysis.SpecialFunctions.GaussianMoment

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Outer-Region Contour Deformation and Schläfli Reductions

Formalizes the Section 1 parameter reductions, the steepest-descent circle angle
`outerSteepestTheta`, the Schläfli integrand `outerCircleIntegrand`, the contour decomposition
`outerI1`, `outerI2`, `outerI3`, and the outer-region Schläfli contour deformation on
`x = Real.cosh γ` (`0 < γ`) under standard Lean axioms. Symmetry/reality, Remark 1, tail contour
bounds (`\label{Eq:I1}`), the steepest-descent change of variables, and
`continuousOn_outerRemainderKernel` live in `OuterBounds.lean`, and Lemma 4 (`\label{Le:epsilon}`)
and Theorem 1 (`\label{Th:C1}`) live in `OuterTheorem.lean`.

## Source correspondence
* `Jacobi-polynomials-leading-term.tex` (`arXiv:2508.04520v1`):
  Section 1 (lines 183–193), and Section 2 (`\label{Eq:Jc1}`, `\label{Eq:Ij1}`, lines 398–438).

## Formalization notes
None (see `OuterBounds.lean` and `OuterTheorem.lean` for Section 2 errata notes).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Polynomial
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 1: Parameter Reductions -/

/-- Reflection symmetry for real Jacobi polynomials:
`P_n^{(α, β)}(-x) = (-1)^n P_n^{(β, α)}(x)`. -/
theorem jacobiPoly_eval_neg (α β : ℝ) (n : ℕ) (x : ℝ) :
    (jacobiPoly ℝ α β n).eval (-x) = (-1 : ℝ) ^ n * (jacobiPoly ℝ β α n).eval x :=
  Polynomial.jacobiPoly_eval_neg ℝ α β n x

/-- Divided parameter shift raising `α` to `α + 1` (Szegő Eq. (4.5.4)). -/
theorem jacobiPoly_eval_alpha_shift (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ≠ 1) (hden : 2 * (n : ℝ) + α + β + 2 ≠ 0) :
    (jacobiPoly ℝ (α + 1) β n).eval x =
      (2 / (2 * (n : ℝ) + α + β + 2)) *
        (((n : ℝ) + α + 1) * (jacobiPoly ℝ α β n).eval x -
          ((n : ℝ) + 1) * (jacobiPoly ℝ α β (n + 1)).eval x) / (1 - x) :=
  Polynomial.jacobiPoly_eval_alpha_add_one ℝ α β n hx hden

/-- Divided parameter shift raising `β` to `β + 1` (Szegő Eq. (4.5.4)). -/
theorem jacobiPoly_eval_beta_shift (α β : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ≠ -1) (hden : 2 * (n : ℝ) + α + β + 2 ≠ 0) :
    (jacobiPoly ℝ α (β + 1) n).eval x =
      (2 / (2 * (n : ℝ) + α + β + 2)) *
        (((n : ℝ) + β + 1) * (jacobiPoly ℝ α β n).eval x +
          ((n : ℝ) + 1) * (jacobiPoly ℝ α β (n + 1)).eval x) / (1 + x) :=
  Polynomial.jacobiPoly_eval_beta_add_one ℝ α β n hx hden

/-! ### Section 2: Steepest-Descent Angle and Schläfli Contour Deformation -/

/-- Steepest-descent circle angle `θ(u) = arg (z₁(u) - cosh γ)`. -/
def outerSteepestTheta (γ u : ℝ) : ℝ :=
  Complex.arg (outerSteepestZ γ u - Real.cosh γ)

theorem outerSteepestTheta_def (γ u : ℝ) :
    outerSteepestTheta γ u = Complex.arg (outerSteepestZ γ u - Real.cosh γ) := by rfl

/-- Boundary steepest-descent angle `η(γ) = θ(δ(γ))`. -/
def outerEta (γ : ℝ) : ℝ := outerSteepestTheta γ (outerDelta γ)

theorem outerEta_def (γ : ℝ) : outerEta γ = outerSteepestTheta γ (outerDelta γ) := by rfl

/-- Parameterization `outerCircleZ γ (outerSteepestTheta γ u) = outerSteepestZ γ u`
for `0 < γ` and `u ^ 2 < 2 * γ`. -/
theorem outerCircleZ_outerSteepestTheta {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) :
    outerCircleZ γ (outerSteepestTheta γ u) = outerSteepestZ γ u := by
  rw [outerCircleZ_def, outerSteepestTheta_def,
    ← norm_outerSteepestZ_sub_cosh hγ hu, mul_comm Complex.I]
  rw [Complex.norm_mul_exp_arg_mul_I (outerSteepestZ γ u - Real.cosh γ), add_sub_cancel]

/-- Odd symmetry `outerSteepestTheta γ (-u) = -outerSteepestTheta γ u`
for `0 < γ` and `u ^ 2 < 2 * γ`. -/
theorem outerSteepestTheta_neg {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) :
    outerSteepestTheta γ (-u) = -outerSteepestTheta γ u := by
  have hslit := sub_cosh_mem_slitPlane (outerSteepestZ_mem_outerSlitDomain hγ hu)
  rw [outerSteepestTheta_def, outerSteepestTheta_def, outerSteepestZ_neg,
    show starRingEnd ℂ (outerSteepestZ γ u) - (Real.cosh γ : ℂ) =
      starRingEnd ℂ (outerSteepestZ γ u - Real.cosh γ) by rw [map_sub, Complex.conj_ofReal],
    Complex.arg_conj]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Complex.slitPlane_arg_ne_pi hslit)

/-- Bound `outerSteepestTheta γ u ∈ Set.Ioo (-Real.pi) Real.pi` for `0 < γ`, `u ^ 2 < 2 * γ`. -/
theorem outerSteepestTheta_mem_Ioo {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) :
    outerSteepestTheta γ u ∈ Set.Ioo (-Real.pi) Real.pi := by
  have hslit := sub_cosh_mem_slitPlane (outerSteepestZ_mem_outerSlitDomain hγ hu)
  exact ⟨Complex.neg_pi_lt_arg _,
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hslit)⟩

/-- Boundary angle `outerEta γ ∈ Set.Ioo 0 Real.pi` for `0 < γ`. -/
theorem outerEta_mem_Ioo {γ : ℝ} (hγ : 0 < γ) : outerEta γ ∈ Set.Ioo 0 Real.pi := by
  have hd_pos := outerDelta_pos hγ
  have hd2 := sq_lt_two_mul_of_mem_Icc_outerDelta hγ ⟨by linarith, le_rfl⟩
  set w : ℂ := outerSteepestZ γ (outerDelta γ) - Real.cosh γ
  have him : 0 < w.im := by
    simpa [w] using im_outerSteepestZ_pos hd_pos hd2
  have hlt_pi : w.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
  have hsin : 0 < Real.sin w.arg := by
    rw [Complex.sin_arg]
    exact div_pos him (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at him)
  refine ⟨?_, hlt_pi⟩
  by_contra hle
  have hnp : Real.sin w.arg ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) (Complex.neg_pi_lt_arg w).le
  linarith

private theorem differentiableOn_clog : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
  fun z hz ↦ ((hasDerivAt_id' z).clog hz).differentiableAt.differentiableWithinAt

theorem contDiffAt_outerSteepestTheta {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) :
    ContDiffAt ℝ ∞ (outerSteepestTheta γ) u := by
  have hlog : ContDiffOn ℝ ∞ Complex.log Complex.slitPlane :=
    (differentiableOn_clog.contDiffOn Complex.isOpen_slitPlane).restrict_scalars ℝ
  have hz := sub_cosh_mem_slitPlane (outerSteepestZ_mem_outerSlitDomain hγ hu)
  have hZ : ContDiffAt ℝ ∞ (fun v : ℝ ↦ outerSteepestZ γ v - Real.cosh γ) u :=
    (contDiffAt_outerSteepestZ γ hu).sub contDiffAt_const
  refine (Complex.imCLM.contDiff.contDiffAt.comp u
    ((hlog.contDiffAt (Complex.isOpen_slitPlane.mem_nhds hz)).comp u hZ)).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, Complex.imCLM_apply,
    outerSteepestTheta_def, Complex.log_im]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `outerSteepestTheta γ` on `[-outerDelta γ, outerDelta γ]`. -/
theorem contDiffOn_outerSteepestTheta {γ : ℝ} (hγ : 0 < γ) :
    ContDiffOn ℝ ∞ (outerSteepestTheta γ) (Set.Icc (-outerDelta γ) (outerDelta γ)) :=
  fun _ hu ↦ (contDiffAt_outerSteepestTheta hγ
    (sq_lt_two_mul_of_mem_Icc_outerDelta hγ hu)).contDiffWithinAt

/-- Real differentiability of `outerSteepestTheta γ` for `0 < γ`, `u ^ 2 < 2 * γ`. -/
theorem differentiableAt_outerSteepestTheta {γ u : ℝ} (hγ : 0 < γ) (hu : u ^ 2 < 2 * γ) :
    DifferentiableAt ℝ (outerSteepestTheta γ) u :=
  (contDiffAt_outerSteepestTheta hγ hu).differentiableAt (by simp)

/-- Derivative of `outerCircleZ γ` with respect to `θ`. -/
theorem hasDerivAt_outerCircleZ (γ θ : ℝ) :
    HasDerivAt (outerCircleZ γ)
      (Complex.I * (Real.sinh γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) θ := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I).cexp.const_mul
    (Real.sinh γ : ℂ)).const_add (Real.cosh γ : ℂ)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    simp only [outerCircleZ_def, Complex.ofRealCLM_apply])).congr_deriv ?_
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; ring

/-- Closed-form derivative of `outerCircleZ γ` with respect to `θ`. -/
theorem deriv_outerCircleZ (γ θ : ℝ) :
    deriv (outerCircleZ γ) θ =
      Complex.I * (Real.sinh γ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) :=
  (hasDerivAt_outerCircleZ γ θ).deriv

/-- Chain-rule derivative relation for `outerSteepestTheta γ` on `[-outerDelta γ, outerDelta γ]`:
`deriv (outerCircleZ γ) (outerSteepestTheta γ u) * (deriv (outerSteepestTheta γ) u : ℂ) =
deriv (outerSteepestZ γ) u`. -/
theorem deriv_outerCircleZ_mul_deriv_outerSteepestTheta {γ u : ℝ} (hγ : 0 < γ)
    (hu : u ^ 2 < 2 * γ) :
    deriv (outerCircleZ γ) (outerSteepestTheta γ u) *
        ((deriv (outerSteepestTheta γ) u : ℝ) : ℂ) = deriv (outerSteepestZ γ) u := by
  have hc_d := (hasDerivAt_outerCircleZ γ (outerSteepestTheta γ u)).differentiableAt.hasDerivAt
  have hθ_d := (differentiableAt_outerSteepestTheta hγ hu).hasDerivAt
  have hcomp : HasDerivAt (fun v : ℝ ↦ outerCircleZ γ (outerSteepestTheta γ v))
      (deriv (outerCircleZ γ) (outerSteepestTheta γ u) *
        ((deriv (outerSteepestTheta γ) u : ℝ) : ℂ)) u := by
    have hs := hc_d.scomp u hθ_d
    rwa [Complex.real_smul, mul_comm] at hs
  have hev : (fun v : ℝ ↦ outerSteepestZ γ v) =ᶠ[𝓝 u]
      fun v : ℝ ↦ outerCircleZ γ (outerSteepestTheta γ v) := by
    filter_upwards [(isOpen_lt (continuous_id'.pow 2) continuous_const).mem_nhds
      (show u ∈ {v : ℝ | v ^ 2 < 2 * γ} from hu)] with v hv
    exact (outerCircleZ_outerSteepestTheta hγ hv).symm
  exact ((differentiableAt_outerSteepestZ γ hu).hasDerivAt.congr_of_eventuallyEq hev.symm |>.unique
    hcomp).symm

/-! ### Section 2b: Schläfli Integrand, Slit Limits, and Contour Deformation -/

/-- Complex Schläfli integrand `((z - 1)^{n+α} (z + 1)^{n+β}) / (z - cosh γ)^{n+1}`. -/
def outerCircleIntegrand (n : ℕ) (α β γ : ℝ) (z : ℂ) : ℂ :=
  ((z - 1) ^ ((n : ℂ) + α) * (z + 1) ^ ((n : ℂ) + β)) / (z - Real.cosh γ) ^ (n + 1)

theorem outerCircleIntegrand_def (n : ℕ) (α β γ : ℝ) (z : ℂ) :
    outerCircleIntegrand n α β γ z =
      ((z - 1) ^ ((n : ℂ) + α) * (z + 1) ^ ((n : ℂ) + β)) /
        (z - Real.cosh γ) ^ (n + 1) := by rfl

/-- On `outerSlitDomain γ`, `outerCircleIntegrand` equals `exp (-n * f(z)) * g(z)`. -/
theorem outerCircleIntegrand_eq_exp_mul_outerAmplitude (n : ℕ) (α β γ : ℝ) {z : ℂ}
    (hz : z ∈ outerSlitDomain γ) :
    outerCircleIntegrand n α β γ z =
      Complex.exp (-(n : ℂ) * outerPhase γ z) * outerAmplitude α β γ z :=
  (exp_neg_mul_outerPhase_mul_outerAmplitude α β γ n hz).symm

private theorem outerCircleIntegrand_eq_mul_outerAmplitude (n : ℕ) (α β γ : ℝ) {z : ℂ}
    (hz1 : z - 1 ≠ 0) (hz2 : z + 1 ≠ 0) (hzc : z - Real.cosh γ ≠ 0) :
    outerCircleIntegrand n α β γ z =
      (((z - 1) ^ n * (z + 1) ^ n) / (z - Real.cosh γ) ^ n) *
        outerAmplitude α β γ z := by
  rw [outerCircleIntegrand_def, outerAmplitude_def,
    Complex.cpow_add _ _ hz1, Complex.cpow_add _ _ hz2,
    Complex.cpow_natCast, Complex.cpow_natCast, pow_succ]
  field_simp [hzc]

theorem outerCircleIntegrand_conj (n : ℕ) (α β γ : ℝ) {z : ℂ}
    (hz : z ∈ outerSlitDomain γ) :
    outerCircleIntegrand n α β γ (starRingEnd ℂ z) =
      starRingEnd ℂ (outerCircleIntegrand n α β γ z) := by
  have hz' := conj_mem_outerSlitDomain hz
  have h1 := Complex.cpow_conj (starRingEnd ℂ (z - 1)) ((n : ℂ) + α)
    (Complex.slitPlane_arg_ne_pi (by simpa using sub_one_mem_slitPlane hz'))
  have h2 := Complex.cpow_conj (starRingEnd ℂ (z + 1)) ((n : ℂ) + β)
    (Complex.slitPlane_arg_ne_pi (by simpa using add_one_mem_slitPlane hz'))
  have hnα : starRingEnd ℂ ((n : ℂ) + α) = (n : ℂ) + α := by
    rw [map_add, map_natCast, Complex.conj_ofReal]
  have hnβ : starRingEnd ℂ ((n : ℂ) + β) = (n : ℂ) + β := by
    rw [map_add, map_natCast, Complex.conj_ofReal]
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply] at h1 h2
  rw [hnα] at h1
  rw [hnβ] at h2
  rw [outerCircleIntegrand_def, outerCircleIntegrand_def,
    show starRingEnd ℂ z - 1 = starRingEnd ℂ (z - 1) by rw [map_sub, map_one],
    show starRingEnd ℂ z + 1 = starRingEnd ℂ (z + 1) by rw [map_add, map_one],
    show starRingEnd ℂ z - (Real.cosh γ : ℂ) = starRingEnd ℂ (z - Real.cosh γ) by
      rw [map_sub, Complex.conj_ofReal], h1, h2, map_div₀, map_mul, map_pow]

private theorem nhdsWithin_im_pos_neBot' (t : ℝ) :
    (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hε], ?_⟩
  rw [dist_eq_norm, show (t : ℂ) - ((t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I) =
      -((ε / 2 : ℝ) : ℂ) * Complex.I by ring, norm_mul, norm_neg, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε).le]
  linarith

private theorem nhdsWithin_im_neg_neBot' (t : ℝ) :
    (𝓝[{z : ℂ | z.im < 0}] (t : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(t : ℂ) - ((ε / 2 : ℝ) : ℂ) * Complex.I, by simp [half_pos hε], ?_⟩
  rw [dist_eq_norm, show (t : ℂ) - ((t : ℂ) - ((ε / 2 : ℝ) : ℂ) * Complex.I) =
      ((ε / 2 : ℝ) : ℂ) * Complex.I by ring, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε).le]
  linarith

private theorem tendsto_outerCircleIntegrand_nhdsWithin_im_pos (n : ℕ) (α β : ℝ)
    {γ t : ℝ} (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    Tendsto (outerCircleIntegrand n α β γ) (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝 ((((t - 1 : ℝ) : ℂ) ^ n * ((t + 1 : ℝ) : ℂ) ^ n /
          ((t - Real.cosh γ : ℝ) : ℂ) ^ n) * outerAmplitudeUpper α β γ t)) := by
  have htc : (t : ℂ) - Real.cosh γ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne)
  have hrat : ContinuousAt (fun z : ℂ ↦ ((z - 1) ^ n * (z + 1) ^ n) / (z - Real.cosh γ) ^ n)
      (t : ℂ) :=
    ((((continuousAt_id.sub continuousAt_const).pow n).mul
      ((continuousAt_id.add continuousAt_const).pow n)).div
      ((continuousAt_id.sub continuousAt_const).pow n) (pow_ne_zero n htc))
  have hlim : Tendsto (fun z : ℂ ↦
        (((z - 1) ^ n * (z + 1) ^ n) / (z - Real.cosh γ) ^ n) * outerAmplitude α β γ z)
      (𝓝[{z : ℂ | 0 < z.im}] (t : ℂ))
      (𝓝 ((((t - 1 : ℝ) : ℂ) ^ n * ((t + 1 : ℝ) : ℂ) ^ n /
          ((t - Real.cosh γ : ℝ) : ℂ) ^ n) * outerAmplitudeUpper α β γ t)) :=
    ((hrat.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_outerAmplitude_nhdsWithin_im_pos α β ht ht1 ht2)).trans_eq (by push_cast; rfl)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have him0 : z.im ≠ 0 := hz.ne'
  have hz1 : z - 1 ≠ 0 := fun h ↦ him0 (by simpa using congrArg Complex.im h)
  have hz2 : z + 1 ≠ 0 := fun h ↦ him0 (by simpa using congrArg Complex.im h)
  have hzc : z - Real.cosh γ ≠ 0 := fun h ↦ him0 (by simpa using congrArg Complex.im h)
  exact (outerCircleIntegrand_eq_mul_outerAmplitude n α β γ hz1 hz2 hzc).symm

private theorem tendsto_outerCircleIntegrand_nhdsWithin_im_neg (n : ℕ) (α β : ℝ)
    {γ t : ℝ} (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    Tendsto (outerCircleIntegrand n α β γ) (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
      (𝓝 ((((t - 1 : ℝ) : ℂ) ^ n * ((t + 1 : ℝ) : ℂ) ^ n /
          ((t - Real.cosh γ : ℝ) : ℂ) ^ n) * outerAmplitudeLower α β γ t)) := by
  have htc : (t : ℂ) - Real.cosh γ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne)
  have hrat : ContinuousAt (fun z : ℂ ↦ ((z - 1) ^ n * (z + 1) ^ n) / (z - Real.cosh γ) ^ n)
      (t : ℂ) :=
    ((((continuousAt_id.sub continuousAt_const).pow n).mul
      ((continuousAt_id.add continuousAt_const).pow n)).div
      ((continuousAt_id.sub continuousAt_const).pow n) (pow_ne_zero n htc))
  have hlim : Tendsto (fun z : ℂ ↦
        (((z - 1) ^ n * (z + 1) ^ n) / (z - Real.cosh γ) ^ n) * outerAmplitude α β γ z)
      (𝓝[{z : ℂ | z.im < 0}] (t : ℂ))
      (𝓝 ((((t - 1 : ℝ) : ℂ) ^ n * ((t + 1 : ℝ) : ℂ) ^ n /
          ((t - Real.cosh γ : ℝ) : ℂ) ^ n) * outerAmplitudeLower α β γ t)) :=
    ((hrat.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_outerAmplitude_nhdsWithin_im_neg α β ht ht1 ht2)).trans_eq (by push_cast; rfl)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have him0 : z.im ≠ 0 := hz.ne
  have hz1 : z - 1 ≠ 0 := fun h ↦ him0 (by simpa using congrArg Complex.im h)
  have hz2 : z + 1 ≠ 0 := fun h ↦ him0 (by simpa using congrArg Complex.im h)
  have hzc : z - Real.cosh γ ≠ 0 := fun h ↦ him0 (by simpa using congrArg Complex.im h)
  exact (outerCircleIntegrand_eq_mul_outerAmplitude n α β γ hz1 hz2 hzc).symm

private theorem outerUpperLimit_outerCircleIntegrand (n : ℕ) (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    outerUpperLimit (outerCircleIntegrand n α β γ) t =
      (((t - 1 : ℝ) : ℂ) ^ n * ((t + 1 : ℝ) : ℂ) ^ n / ((t - Real.cosh γ : ℝ) : ℂ) ^ n) *
        outerAmplitudeUpper α β γ t := by
  have _ := nhdsWithin_im_pos_neBot' t
  rw [outerUpperLimit_def]
  exact (tendsto_outerCircleIntegrand_nhdsWithin_im_pos n α β ht ht1 ht2).limUnder_eq

private theorem outerLowerLimit_outerCircleIntegrand (n : ℕ) (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    outerLowerLimit (outerCircleIntegrand n α β γ) t =
      (((t - 1 : ℝ) : ℂ) ^ n * ((t + 1 : ℝ) : ℂ) ^ n / ((t - Real.cosh γ : ℝ) : ℂ) ^ n) *
        outerAmplitudeLower α β γ t := by
  have _ := nhdsWithin_im_neg_neBot' t
  rw [outerLowerLimit_def]
  exact (tendsto_outerCircleIntegrand_nhdsWithin_im_neg n α β ht ht1 ht2).limUnder_eq

theorem outerLowerLimit_outerCircleIntegrand_eq_conj (n : ℕ) (α β : ℝ) {γ t : ℝ}
    (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    outerLowerLimit (outerCircleIntegrand n α β γ) t =
      starRingEnd ℂ (outerUpperLimit (outerCircleIntegrand n α β γ) t) := by
  rw [outerLowerLimit_outerCircleIntegrand n α β ht ht1 ht2,
    outerUpperLimit_outerCircleIntegrand n α β ht ht1 ht2,
    outerAmplitudeLower_eq_conj α β ht ht1 ht2, map_mul, map_div₀, map_mul, map_pow, map_pow,
    map_pow, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]

private theorem outerCircleIntegrand_continuousAt_of_one_lt (n : ℕ) (α β γ : ℝ) {t : ℝ}
    (ht1 : 1 < t) (htc : t < Real.cosh γ) :
    ContinuousAt (outerCircleIntegrand n α β γ) (t : ℂ) := by
  have hm1 : (t : ℂ) - 1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hm2 : (t : ℂ) + 1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hmc : ((t : ℂ) - Real.cosh γ) ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (by exact_mod_cast htc.ne))
  exact ((((differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).cpow_const hm1).mul
    ((differentiableAt_id.add (differentiableAt_const (1 : ℂ))).cpow_const hm2)).div
    ((differentiableAt_id.sub (differentiableAt_const (Real.cosh γ : ℂ))).pow (n + 1))
    hmc).continuousAt

private theorem outerUpper_eq_lower_of_one_lt (n : ℕ) (α β γ : ℝ) {t : ℝ}
    (ht1 : 1 < t) (htc : t < Real.cosh γ) :
    outerUpperLimit (outerCircleIntegrand n α β γ) t =
      outerLowerLimit (outerCircleIntegrand n α β γ) t := by
  have _ := nhdsWithin_im_pos_neBot' t
  have _ := nhdsWithin_im_neg_neBot' t
  have hc := (outerCircleIntegrand_continuousAt_of_one_lt n α β γ ht1 htc).tendsto
  rw [outerUpperLimit_def, outerLowerLimit_def,
    (hc.mono_left nhdsWithin_le_nhds).limUnder_eq,
    (hc.mono_left nhdsWithin_le_nhds).limUnder_eq]

theorem norm_outerLowerLimit_outerCircleIntegrand_of_mem_Ico (n : ℕ) (α β : ℝ)
    {γ t : ℝ} (hγ : 0 < γ) (ht : t ∈ Set.Ico (Real.exp (-γ)) 1) :
    ‖outerLowerLimit (outerCircleIntegrand n α β γ) t‖ =
      (1 - t) ^ ((n : ℝ) + α) * (1 + t) ^ ((n : ℝ) + β) / (Real.cosh γ - t) ^ (n + 1) := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have ht0 : 0 < t := (Real.exp_pos (-γ)).trans_le ht.1
  have htc : t < Real.cosh γ := by linarith [ht.2]
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have ht1 : 0 < 1 + t := by linarith
  have hct : 0 < Real.cosh γ - t := sub_pos.mpr htc
  rw [outerLowerLimit_outerCircleIntegrand n α β htc (by linarith) ht.2.ne, norm_mul, norm_div,
    norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_outerAmplitudeLower α β htc (by linarith) ht.2.ne,
    abs_of_neg (by linarith [ht.2]), neg_sub, abs_of_pos (by linarith),
    abs_of_neg (by linarith [htc]), neg_sub]
  rw [show t + 1 = 1 + t by ring, ← Real.rpow_natCast (1 - t) n,
    ← Real.rpow_natCast (1 + t) n]
  have hmul : (1 - t) ^ (n : ℝ) * (1 + t) ^ (n : ℝ) / (Real.cosh γ - t) ^ n *
      ((1 - t) ^ α * (1 + t) ^ β / (Real.cosh γ - t)) =
      ((1 - t) ^ (n : ℝ) * (1 - t) ^ α) * ((1 + t) ^ (n : ℝ) * (1 + t) ^ β) /
        (Real.cosh γ - t) ^ (n + 1) := by
    rw [pow_succ (Real.cosh γ - t) n]; field_simp [hct.ne']
  rw [hmul, ← Real.rpow_add h1t, ← Real.rpow_add ht1]

/-- First steepest-descent integral piece `I_1` (`\label{Eq:Ij1}`). -/
def outerI1 (n : ℕ) (α β γ : ℝ) : ℂ :=
  ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ((∫ θ in (-Real.pi)..(-outerEta γ),
        deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)) -
      ∫ t in (Real.exp (-γ))..(1 : ℝ),
        outerLowerLimit (outerCircleIntegrand n α β γ) t)

theorem outerI1_def (n : ℕ) (α β γ : ℝ) :
    outerI1 n α β γ =
      ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ θ in (-Real.pi)..(-outerEta γ),
            deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)) -
          ∫ t in (Real.exp (-γ))..(1 : ℝ),
            outerLowerLimit (outerCircleIntegrand n α β γ) t) := by rfl

/-- Second (saddle-point) steepest-descent integral piece `I_2` (`\label{Eq:Ij1}`). -/
def outerI2 (n : ℕ) (α β γ : ℝ) : ℂ :=
  ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ θ in (-outerEta γ)..(outerEta γ),
      deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)

theorem outerI2_def (n : ℕ) (α β γ : ℝ) :
    outerI2 n α β γ =
      ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ θ in (-outerEta γ)..(outerEta γ),
          deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ) := by rfl

/-- Third steepest-descent integral piece `I_3` (`\label{Eq:Ij1}`). -/
def outerI3 (n : ℕ) (α β γ : ℝ) : ℂ :=
  ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ((∫ θ in (outerEta γ)..Real.pi,
        deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)) +
      ∫ t in (Real.exp (-γ))..(1 : ℝ),
        outerUpperLimit (outerCircleIntegrand n α β γ) t)

theorem outerI3_def (n : ℕ) (α β γ : ℝ) :
    outerI3 n α β γ =
      ((2 : ℂ) ^ (n + 1) * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ θ in (outerEta γ)..Real.pi,
            deriv (outerCircleZ γ) θ * outerCircleIntegrand n α β γ (outerCircleZ γ θ)) +
          ∫ t in (Real.exp (-γ))..(1 : ℝ),
            outerUpperLimit (outerCircleIntegrand n α β γ) t) := by rfl

theorem differentiableAt_outerCircleIntegrand (n : ℕ) (α β γ : ℝ) {z : ℂ}
    (hz : z ∈ outerSlitDomain γ) :
    DifferentiableAt ℂ (outerCircleIntegrand n α β γ) z := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1) ^ ((n : ℂ) + α)) z :=
    (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).cpow_const
      (sub_one_mem_slitPlane hz)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (w + 1) ^ ((n : ℂ) + β)) z :=
    (differentiableAt_id.add (differentiableAt_const (1 : ℂ))).cpow_const
      (add_one_mem_slitPlane hz)
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ (w - (Real.cosh γ : ℂ)) ^ (n + 1)) z :=
    (differentiableAt_id.sub (differentiableAt_const (Real.cosh γ : ℂ))).pow (n + 1)
  have hne : (z - (Real.cosh γ : ℂ)) ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ (Complex.slitPlane_ne_zero (sub_cosh_mem_slitPlane hz))
  exact (h1.mul h2).div hd hne

theorem intervalIntegral_conj (f : ℝ → ℂ) (a b : ℝ) :
    (∫ x in a..b, starRingEnd ℂ (f x)) = starRingEnd ℂ (∫ x in a..b, f x) := by
  rcases le_total a b with h | h
  · rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h, integral_conj]
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_of_le h, integral_conj,
      ← map_neg, ← intervalIntegral.integral_of_le h, ← intervalIntegral.integral_symm b a]

private theorem norm_outerArcParam_sub_cosh {γ r θ : ℝ} (hr : 0 ≤ r) :
    ‖outerArcParam γ r θ - (Real.cosh γ : ℂ)‖ = r := by
  rw [show outerArcParam γ r θ - (Real.cosh γ : ℂ) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by simp [outerArcParam_def, mul_comm],
    norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem norm_outerArcParam_sub_ofReal_ge_abs {γ r θ c : ℝ}
    (hc : c ≤ Real.cosh γ) (hr : 0 ≤ r) :
    |Real.cosh γ - c - r| ≤ ‖outerArcParam γ r θ - (c : ℂ)‖ := by
  have hsub : outerArcParam γ r θ - (c : ℂ) =
      ((Real.cosh γ - c : ℝ) : ℂ) + (outerArcParam γ r θ - (Real.cosh γ : ℂ)) := by
    push_cast; ring
  have h1 := norm_sub_norm_le ((Real.cosh γ - c : ℝ) : ℂ)
    (-(outerArcParam γ r θ - (Real.cosh γ : ℂ)))
  have h2 := norm_sub_norm_le (outerArcParam γ r θ - (Real.cosh γ : ℂ))
    (-((Real.cosh γ - c : ℝ) : ℂ))
  rw [sub_neg_eq_add, ← hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_neg,
    norm_outerArcParam_sub_cosh hr] at h1
  rw [sub_neg_eq_add, add_comm, ← hsub, norm_outerArcParam_sub_cosh hr, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

private theorem norm_outerArcParam_le_add {γ r θ c : ℝ} (hc : c ≤ Real.cosh γ) (hr : 0 ≤ r) :
    ‖outerArcParam γ r θ - (c : ℂ)‖ ≤ Real.cosh γ - c + r := by
  have hsub : outerArcParam γ r θ - (c : ℂ) =
      ((Real.cosh γ - c : ℝ) : ℂ) + (outerArcParam γ r θ - (Real.cosh γ : ℂ)) := by
    push_cast; ring
  rw [hsub]
  exact (norm_add_le _ _).trans_eq (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_outerArcParam_sub_cosh hr])

private theorem rpow_le_max_of_mem_Icc {x m M s : ℝ} (hm : 0 < m) (hlo : m ≤ x) (hhi : x ≤ M) :
    x ^ s ≤ max (m ^ s) (M ^ s) := by
  rcases le_or_gt 0 s with hs | hs
  · exact (Real.rpow_le_rpow (hm.le.trans hlo) hhi hs).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hm hlo hs.le).trans (le_max_left _ _)

private theorem norm_outerCircleZ_sub_cosh (γ θ : ℝ) (hγ : 0 < γ) :
    ‖outerCircleZ γ θ - (Real.cosh γ : ℂ)‖ = Real.sinh γ := by
  simpa [outerCircleZ_def, outerArcParam_def] using
    norm_outerArcParam_sub_cosh (γ := γ) (r := Real.sinh γ) (θ := θ)
      (Real.sinh_pos_iff.mpr hγ).le

theorem norm_deriv_outerCircleZ {γ : ℝ} (hγ : 0 < γ) (θ : ℝ) :
    ‖deriv (outerCircleZ γ) θ‖ = Real.sinh γ := by
  rw [deriv_outerCircleZ, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sinh_pos_iff.mpr hγ).le]

private theorem norm_outerCircleZ_bounds {γ : ℝ} (hγ : 0 < γ) (θ : ℝ) :
    1 - Real.exp (-γ) ≤ ‖outerCircleZ γ θ - 1‖ ∧ ‖outerCircleZ γ θ - 1‖ ≤ Real.exp γ + 1 ∧
      1 + Real.exp (-γ) ≤ ‖outerCircleZ γ θ + 1‖ ∧ ‖outerCircleZ γ θ + 1‖ ≤ Real.exp γ + 1 := by
  have hs := Real.sinh_pos_iff.mpr hγ
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hsub : Real.cosh γ - Real.sinh γ = Real.exp (-γ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hadd : Real.cosh γ + Real.sinh γ = Real.exp γ := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hexp_lt : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hcirc : outerCircleZ γ θ = outerArcParam γ (Real.sinh γ) θ := by
    rw [outerCircleZ_def, outerArcParam_def]
  have h1 := norm_outerArcParam_sub_ofReal_ge_abs (γ := γ) (r := Real.sinh γ) (θ := θ) (c := 1)
    hc.le hs.le
  rw [← hcirc, show Real.cosh γ - 1 - Real.sinh γ = -(1 - Real.exp (-γ)) by linarith,
    abs_of_neg (by linarith)] at h1
  have h1' := norm_outerArcParam_le_add (γ := γ) (r := Real.sinh γ) (θ := θ) (c := 1) hc.le hs.le
  rw [← hcirc] at h1'
  have h2 := norm_outerArcParam_sub_ofReal_ge_abs (γ := γ) (r := Real.sinh γ) (θ := θ) (c := -1)
    (by linarith) hs.le
  rw [← hcirc, show Real.cosh γ - -1 - Real.sinh γ = 1 + Real.exp (-γ) by linarith,
    abs_of_pos (by positivity),
    show outerCircleZ γ θ - ((-1 : ℝ) : ℂ) = outerCircleZ γ θ + 1 by push_cast; ring] at h2
  have h2' := norm_outerArcParam_le_add (γ := γ) (r := Real.sinh γ) (θ := θ) (c := -1)
    (by linarith) hs.le
  rw [← hcirc, show outerCircleZ γ θ - ((-1 : ℝ) : ℂ) = outerCircleZ γ θ + 1 by push_cast; ring]
    at h2'
  simp only [Complex.ofReal_one] at h1 h1'
  exact ⟨by linarith, by linarith, h2, by linarith⟩

private theorem intervalIntegrable_outerCircleArc (n : ℕ) {α β γ : ℝ} (hγ : 0 < γ)
    {a b : ℝ} (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi) (hab : a ≤ b) :
    IntervalIntegrable (fun θ ↦ deriv (outerCircleZ γ) θ *
        outerCircleIntegrand n α β γ (outerCircleZ γ θ)) volume a b := by
  have hs := Real.sinh_pos_iff.mpr hγ
  have he1 : 0 < 1 - Real.exp (-γ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have he2 : 0 < 1 + Real.exp (-γ) := by positivity
  let M : ℝ := Real.sinh γ *
    (max ((1 - Real.exp (-γ)) ^ ((n : ℝ) + α)) ((Real.exp γ + 1) ^ ((n : ℝ) + α)) *
      max ((1 + Real.exp (-γ)) ^ ((n : ℝ) + β)) ((Real.exp γ + 1) ^ ((n : ℝ) + β)) /
        Real.sinh γ ^ (n + 1))
  have hcont : ContinuousOn (fun θ ↦ deriv (outerCircleZ γ) θ *
      outerCircleIntegrand n α β γ (outerCircleZ γ θ)) (Set.Ioo a b) := fun θ hθ ↦ by
    have hc_der : Continuous (deriv (outerCircleZ γ)) := by
      rw [funext (deriv_outerCircleZ γ)]; fun_prop
    have hc_z : Continuous (outerCircleZ γ) := by
      rw [funext (outerCircleZ_def γ)]; fun_prop
    exact ((hc_der.continuousAt (x := θ)).mul ((differentiableAt_outerCircleIntegrand n α β γ
      (outerCircleZ_mem_outerSlitDomain hγ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      ).continuousAt.comp hc_z.continuousAt)).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun θ ↦ deriv (outerCircleZ γ) θ *
      outerCircleIntegrand n α β γ (outerCircleZ γ θ)) (volume.restrict (Ι a b)) := by
    rw [Set.uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine (intervalIntegrable_const (c := M)).mono_fun' hmeas (ae_of_all _ fun θ ↦ ?_)
  obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ := norm_outerCircleZ_bounds hγ θ
  have hint : ‖outerCircleIntegrand n α β γ (outerCircleZ γ θ)‖ =
      ‖outerCircleZ γ θ - 1‖ ^ ((n : ℝ) + α) * ‖outerCircleZ γ θ + 1‖ ^ ((n : ℝ) + β) /
        Real.sinh γ ^ (n + 1) := by
    rw [outerCircleIntegrand_def, norm_div, norm_mul, norm_pow,
      show ((n : ℂ) + α) = (((n : ℝ) + α : ℝ) : ℂ) by push_cast; rfl,
      show ((n : ℂ) + β) = (((n : ℝ) + β : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_real, Complex.norm_cpow_real, norm_outerCircleZ_sub_cosh γ θ hγ]
  dsimp only
  rw [norm_mul, norm_deriv_outerCircleZ hγ θ, hint]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul (rpow_le_max_of_mem_Icc he1 h1lo h1hi) (rpow_le_max_of_mem_Icc he2 h2lo h2hi)
      (by positivity) (by positivity)) (by positivity)) hs.le

theorem continuous_outerArcParam (γ R : ℝ) : Continuous (outerArcParam γ R) :=
  (continuous_const.add
    (continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp))).congr
    fun θ ↦ (outerArcParam_def γ R θ).symm

theorem norm_deriv_outerArcParam {γ R θ : ℝ} (hR : 0 ≤ R) :
    ‖deriv (outerArcParam γ R) θ‖ = R := by
  rw [deriv_outerArcParam, mul_assoc, norm_mul, Complex.norm_I, one_mul, norm_mul,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hR]

private theorem tendsto_symm_arc_integral' {h : ℝ → ℂ} {M : ℝ}
    (h_meas : AEStronglyMeasurable h (volume.restrict (Ι (-Real.pi) Real.pi)))
    (h_bound : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, ‖h θ‖ ≤ M) :
    Tendsto (fun θ₀ : ℝ ↦ ∫ y in (-θ₀)..θ₀, h y) (𝓝[<] Real.pi)
      (𝓝 (∫ y in (-Real.pi)..Real.pi, h y)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h_bound 0 ⟨by linarith [Real.pi_pos], Real.pi_pos⟩)
  have hae_eq : ∀ᶠ θ₀ in 𝓝[<] Real.pi, (∫ y in (-θ₀)..θ₀, h y) =
      ∫ y in (-Real.pi)..Real.pi, Set.indicator (Set.Ioc (-θ₀) θ₀) h y := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
        (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)),
      self_mem_nhdsWithin] with θ₀ hθ1 (hθ2 : θ₀ < Real.pi)
    have hθ1' : Real.pi / 2 < θ₀ := Set.mem_Ioi.mp hθ1
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -θ₀ ≤ θ₀),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc,
      max_eq_left (by linarith : -Real.pi ≤ -θ₀), min_eq_left hθ2.le]
  refine Tendsto.congr' (EventuallyEq.symm hae_eq) <|
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Eventually.of_forall fun θ₀ ↦ h_meas.indicator measurableSet_Ioc) ?_
      intervalIntegrable_const ?_
  · refine Eventually.of_forall fun θ₀ ↦ ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with y hy hy_mem
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hy_mem
    by_cases hm : y ∈ Set.Ioc (-θ₀) θ₀
    · simp [Set.indicator_of_mem hm, h_bound y ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy⟩]
    · simp [Set.indicator_of_notMem hm, hM]
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with y hy hy_mem
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hy_mem
    have hy_ioo : y ∈ Set.Ioo (-Real.pi) Real.pi := ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt (neg_lt.mp hy_ioo.1) hy_ioo.2))]
      with θ₀ (hθ₀ : max (-y) y < θ₀)
    have hle : -θ₀ < y ∧ y ≤ θ₀ := ⟨by linarith [(max_lt_iff.mp hθ₀).1], (max_lt_iff.mp hθ₀).2.le⟩
    exact (Set.indicator_of_mem hle h).symm

theorem intervalIntegrable_abs_rpow' {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ s) volume a b :=
  ((intervalIntegral.intervalIntegrable_cpow' (a := a) (b := b) (r := (s : ℂ))
    (by simpa using hs)).norm).congr fun x _ ↦ by
      rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]

private theorem norm_outerCircleIntegrand_slit_maj (n : ℕ) (α β : ℝ) {γ r₀ t θ : ℝ}
    (hγ : 0 < γ) (hr₀ : 0 < r₀) (ht_lo : Real.exp (-γ) ≤ t) (ht_hi : t ≤ Real.cosh γ - r₀)
    (ht1 : t ≠ 1) :
    let M₁ := max ((Real.exp γ + 1) ^ ((n : ℝ) + α)) 1
    let M₂ := max (1 : ℝ) ((2 * (Real.cosh γ + 1)) ^ ((n : ℝ) + β))
    ‖outerCircleIntegrand n α β γ (outerArcParam γ (Real.cosh γ - t) θ)‖ ≤
      (M₁ * M₂ / r₀ ^ (n + 1)) * (1 + |t - 1| ^ α) ∧
    ‖outerUpperLimit (outerCircleIntegrand n α β γ) t‖ ≤
      (M₁ * M₂ / r₀ ^ (n + 1)) * (1 + |t - 1| ^ α) ∧
    ‖outerLowerLimit (outerCircleIntegrand n α β γ) t‖ ≤
      (M₁ * M₂ / r₀ ^ (n + 1)) * (1 + |t - 1| ^ α) := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hadd : Real.cosh γ + Real.sinh γ = Real.exp γ := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hsub : Real.cosh γ - Real.sinh γ = Real.exp (-γ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hs := Real.sinh_pos_iff.mpr hγ
  set r := Real.cosh γ - t
  have hr_ge : r₀ ≤ r := by simp only [r]; linarith
  have hr_pos : 0 < r := hr₀.trans_le hr_ge
  have ht0 : 0 < t := (Real.exp_pos (-γ)).trans_le ht_lo
  have htc : t < Real.cosh γ := by linarith
  have h1lo : |t - 1| ≤ ‖outerArcParam γ r θ - 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (γ := γ) (r := r) (θ := θ) (c := 1)
      (by linarith) hr_pos.le
    rw [show Real.cosh γ - 1 - r = t - 1 by simp only [r]; ring] at h; simpa using h
  have h1hi : ‖outerArcParam γ r θ - 1‖ ≤ Real.exp γ + 1 :=
    (norm_outerArcParam_le_add (γ := γ) (r := r) (θ := θ) (c := 1) hc.le hr_pos.le).trans
      (by linarith [Real.exp_pos (-γ)])
  have h2lo : 1 ≤ ‖outerArcParam γ r θ + 1‖ := by
    have h := norm_outerArcParam_sub_ofReal_ge_abs (γ := γ) (r := r) (θ := θ) (c := -1)
      (by linarith) hr_pos.le
    rw [show Real.cosh γ - -1 - r = t + 1 by simp only [r]; ring, abs_of_pos (by linarith),
      show outerArcParam γ r θ - ((-1 : ℝ) : ℂ) = outerArcParam γ r θ + 1 by push_cast; ring] at h
    linarith
  have h2hi : ‖outerArcParam γ r θ + 1‖ ≤ 2 * (Real.cosh γ + 1) := by
    have h := norm_outerArcParam_le_add (γ := γ) (r := r) (θ := θ) (c := -1) (by linarith) hr_pos.le
    rw [show outerArcParam γ r θ - ((-1 : ℝ) : ℂ) = outerArcParam γ r θ + 1 by push_cast; ring] at h
    linarith [Real.exp_pos (-γ)]
  have ht1_pos : 0 < |t - 1| := abs_pos.mpr (sub_ne_zero.mpr ht1)
  have ht1_hi : |t - 1| ≤ Real.exp γ + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ht2_lo : 1 ≤ |t + 1| := by rw [abs_of_pos (by linarith)]; linarith
  have ht2_hi : |t + 1| ≤ 2 * (Real.cosh γ + 1) := by rw [abs_of_pos (by linarith)]; linarith
  let M₁ := max ((Real.exp γ + 1) ^ ((n : ℝ) + α)) 1
  let M₂ := max (1 : ℝ) ((2 * (Real.cosh γ + 1)) ^ ((n : ℝ) + β))
  have hM₁_nn : 0 ≤ M₁ := le_trans zero_le_one (le_max_right _ _)
  have ha_step {x : ℝ} (hx_lo : |t - 1| ≤ x) (hx_hi : x ≤ Real.exp γ + 1) :
      x ^ ((n : ℝ) + α) ≤ M₁ * (1 + |t - 1| ^ α) := by
    have ha_nn : 0 ≤ |t - 1| ^ α := Real.rpow_nonneg (abs_nonneg _) α
    rcases le_or_gt 0 ((n : ℝ) + α) with hna | hna
    · exact ((Real.rpow_le_rpow (ht1_pos.le.trans hx_lo) hx_hi hna).trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right hM₁_nn (by linarith))
    · by_cases h1 : |t - 1| ≤ 1
      · have hx1 : |t - 1| ^ ((n : ℝ) + α) ≤ |t - 1| ^ α := Real.rpow_le_rpow_of_exponent_ge
          ht1_pos h1 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        exact ((Real.rpow_le_rpow_of_nonpos ht1_pos hx_lo hna.le).trans hx1).trans
          (by nlinarith [le_max_right ((Real.exp γ + 1) ^ ((n : ℝ) + α)) 1])
      · have hx1 : x ^ ((n : ℝ) + α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos ((not_le.mp h1).le.trans hx_lo) hna.le
        exact hx1.trans (by nlinarith [le_max_right ((Real.exp γ + 1) ^ ((n : ℝ) + α)) 1])
  have hb_step {y : ℝ} (hy_lo : 1 ≤ y) (hy_hi : y ≤ 2 * (Real.cosh γ + 1)) :
      y ^ ((n : ℝ) + β) ≤ M₂ :=
    (rpow_le_max_of_mem_Icc zero_lt_one hy_lo hy_hi).trans (by simp [M₂])
  have hc_arc : ‖outerCircleIntegrand n α β γ (outerArcParam γ r θ)‖ =
      ‖outerArcParam γ r θ - 1‖ ^ ((n : ℝ) + α) * ‖outerArcParam γ r θ + 1‖ ^ ((n : ℝ) + β) /
        r ^ (n + 1) := by
    rw [outerCircleIntegrand_def, norm_div, norm_mul, norm_pow,
      show ((n : ℂ) + α) = (((n : ℝ) + α : ℝ) : ℂ) by push_cast; rfl,
      show ((n : ℂ) + β) = (((n : ℝ) + β : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_real, Complex.norm_cpow_real, norm_outerArcParam_sub_cosh hr_pos.le]
  have hc_up : ‖outerUpperLimit (outerCircleIntegrand n α β γ) t‖ =
      |t - 1| ^ ((n : ℝ) + α) * |t + 1| ^ ((n : ℝ) + β) / |t - Real.cosh γ| ^ (n + 1) := by
    rw [outerUpperLimit_outerCircleIntegrand n α β htc (by linarith) ht1, norm_mul, norm_div,
      norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_outerAmplitudeUpper α β htc (by linarith) ht1, ← Real.rpow_natCast |t - 1| n,
      ← Real.rpow_natCast |t + 1| n, div_mul_div_comm, ← pow_succ, mul_mul_mul_comm,
      ← Real.rpow_add ht1_pos, ← Real.rpow_add (abs_pos.mpr (by linarith) : 0 < |t + 1|)]
  have hc_lo : ‖outerLowerLimit (outerCircleIntegrand n α β γ) t‖ =
      ‖outerUpperLimit (outerCircleIntegrand n α β γ) t‖ := by
    rw [outerLowerLimit_outerCircleIntegrand_eq_conj n α β htc (by linarith) ht1, Complex.norm_conj]
  have hden_slit : r₀ ≤ |t - Real.cosh γ| := by
    rw [abs_of_neg (by linarith), neg_sub]; exact hr_ge
  refine ⟨?_, ?_, ?_⟩
  · rw [hc_arc]; exact (div_le_div₀ (by positivity) (mul_le_mul (ha_step h1lo h1hi)
      (hb_step h2lo h2hi) (by positivity) (by positivity)) (pow_pos hr₀ _)
      (pow_le_pow_left₀ hr₀.le hr_ge _)).trans_eq (by ring)
  · rw [hc_up]; exact (div_le_div₀ (by positivity) (mul_le_mul (ha_step le_rfl ht1_hi)
      (hb_step ht2_lo ht2_hi) (by positivity) (by positivity)) (pow_pos hr₀ _)
      (pow_le_pow_left₀ hr₀.le hden_slit _)).trans_eq (by ring)
  · rw [hc_lo, hc_up]; exact (div_le_div₀ (by positivity) (mul_le_mul (ha_step le_rfl ht1_hi)
      (hb_step ht2_lo ht2_hi) (by positivity) (by positivity)) (pow_pos hr₀ _)
      (pow_le_pow_left₀ hr₀.le hden_slit _)).trans_eq (by ring)

private theorem continuousAt_outerUpperLimit_outerCircleIntegrand (n : ℕ) (α β : ℝ)
    {γ t : ℝ} (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ContinuousAt (outerUpperLimit (outerCircleIntegrand n α β γ)) t := by
  have htc : (t : ℂ) - Real.cosh γ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.ne)
  have hrat : ContinuousAt
      (fun s : ℝ ↦ (((s - 1 : ℝ) : ℂ) ^ n * ((s + 1 : ℝ) : ℂ) ^ n /
        ((s - Real.cosh γ : ℝ) : ℂ) ^ n) * outerAmplitudeUpper α β γ s) t :=
    ((((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt.pow n).mul
      ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).continuousAt.pow n)
      ).div ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt.pow
        n) (by simpa using pow_ne_zero n htc)).mul
      (continuousAt_outerAmplitudeUpper α β ht ht1 ht2)
  have hopen : IsOpen ({s : ℝ | s < Real.cosh γ} \ {-1, 1}) :=
    (isOpen_lt continuous_id continuous_const).sdiff (Set.Finite.isClosed (by simp))
  refine hrat.congr ?_
  filter_upwards [hopen.mem_nhds ⟨ht, by simp [ht1, ht2]⟩] with s ⟨hsc, hs12⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs12
  exact (outerUpperLimit_outerCircleIntegrand n α β hsc hs12.1 hs12.2).symm

private theorem continuousAt_outerLowerLimit_outerCircleIntegrand (n : ℕ) (α β : ℝ)
    {γ t : ℝ} (ht : t < Real.cosh γ) (ht1 : t ≠ -1) (ht2 : t ≠ 1) :
    ContinuousAt (outerLowerLimit (outerCircleIntegrand n α β γ)) t := by
  have hopen : IsOpen ({s : ℝ | s < Real.cosh γ} \ {-1, 1}) :=
    (isOpen_lt continuous_id continuous_const).sdiff (Set.Finite.isClosed (by simp))
  refine (Complex.continuous_conj.continuousAt.comp
    (continuousAt_outerUpperLimit_outerCircleIntegrand n α β ht ht1 ht2)).congr ?_
  filter_upwards [hopen.mem_nhds ⟨ht, by simp [ht1, ht2]⟩] with s ⟨hsc, hs12⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs12
  exact (outerLowerLimit_outerCircleIntegrand_eq_conj n α β hsc hs12.1 hs12.2).symm

private theorem intervalIntegrable_outerSlitLimit (n : ℕ) {α β γ : ℝ} (hα : -1 < α)
    (hγ : 0 < γ) {a b r₀ : ℝ} (hr₀ : 0 < r₀) (ha : Real.exp (-γ) ≤ a)
    (hb : b ≤ Real.cosh γ - r₀) (hab : a ≤ b) :
    IntervalIntegrable (outerUpperLimit (outerCircleIntegrand n α β γ)) volume a b ∧
    IntervalIntegrable (outerLowerLimit (outerCircleIntegrand n α β γ)) volume a b := by
  let M₁ := max ((Real.exp γ + 1) ^ ((n : ℝ) + α)) 1
  let M₂ := max (1 : ℝ) ((2 * (Real.cosh γ + 1)) ^ ((n : ℝ) + β))
  let C : ℝ := M₁ * M₂ / r₀ ^ (n + 1)
  have hmaj_int : IntervalIntegrable (fun t : ℝ ↦ C * (1 + |t - 1| ^ α)) volume a b :=
    (intervalIntegrable_const.add (by
      simpa [sub_add_cancel] using (intervalIntegrable_abs_rpow' hα (a - 1) (b - 1)).comp_sub_right
        1)).const_mul C
  have hne1 : (Set.Ioo a b \ {1} : Set ℝ) =ᵐ[volume] Set.Ioo a b := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht⟩⟩
  have hmeas_fn (F : ℝ → ℂ) (hF : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 → ContinuousAt F t) :
      AEStronglyMeasurable F (volume.restrict (Ι a b)) := by
    rw [Set.uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← Measure.restrict_congr_set hne1]
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) (measurableSet_Ioo.diff (by simp))
    have ht0 : 0 < t := (Real.exp_pos (-γ)).trans_le (ha.trans ht.1.1.le)
    exact (hF t (by linarith [ht.1.2, hb]) (by linarith) ht.2).continuousWithinAt
  have hbnd : ∀ᵐ t ∂volume.restrict (Ι a b),
      ‖outerUpperLimit (outerCircleIntegrand n α β γ) t‖ ≤ C * (1 + |t - 1| ^ α) ∧
      ‖outerLowerLimit (outerCircleIntegrand n α β γ) t‖ ≤ C * (1 + |t - 1| ^ α) := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hmem
    rw [Set.uIoc_of_le hab] at hmem
    have h := norm_outerCircleIntegrand_slit_maj n α β hγ hr₀ (ha.trans hmem.1.le)
      (hmem.2.trans hb) ht1 (θ := 0)
    exact ⟨h.2.1, h.2.2⟩
  exact ⟨hmaj_int.mono_fun'
      (hmeas_fn _ fun _ ht ht1 ht2 ↦
        continuousAt_outerUpperLimit_outerCircleIntegrand n α β ht ht1 ht2)
      (hbnd.mono fun _ h ↦ h.1),
    hmaj_int.mono_fun'
      (hmeas_fn _ fun _ ht ht1 ht2 ↦
        continuousAt_outerLowerLimit_outerCircleIntegrand n α β ht ht1 ht2)
      (hbnd.mono fun _ h ↦ h.2)⟩

private theorem tendsto_outerArc_symm (n : ℕ) {α β γ r : ℝ} (_hγ : 0 < γ) (hr : 0 < r)
    (hr1 : |Real.cosh γ - 1 - r| ≠ 0) (hr2 : |Real.cosh γ + 1 - r| ≠ 0) :
    Tendsto (fun θ₀ : ℝ ↦ ∫ y in (-θ₀)..θ₀, deriv (outerArcParam γ r) y *
        outerCircleIntegrand n α β γ (outerArcParam γ r y))
      (𝓝[<] Real.pi)
      (𝓝 (∫ y in (-Real.pi)..Real.pi, deriv (outerArcParam γ r) y *
        outerCircleIntegrand n α β γ (outerArcParam γ r y))) := by
  let h : ℝ → ℂ := fun y ↦ deriv (outerArcParam γ r) y *
    outerCircleIntegrand n α β γ (outerArcParam γ r y)
  have hh_cont : ContinuousOn h (Set.Ioo (-Real.pi) Real.pi) := fun y hy ↦ by
    have hc_der : Continuous (deriv (outerArcParam γ r)) := by
      rw [funext (deriv_outerArcParam γ r)]; fun_prop
    exact ((hc_der.continuousAt (x := y)).mul ((differentiableAt_outerCircleIntegrand n α β γ
      (outerArcParam_mem_outerSlitDomain hr hy)).continuousAt.comp
      (continuous_outerArcParam γ r).continuousAt)).continuousWithinAt
  have hmeas : AEStronglyMeasurable h (volume.restrict (Ι (-Real.pi) Real.pi)) := by
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos]), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hh_cont.aestronglyMeasurable measurableSet_Ioo
  let m1 := |Real.cosh γ - 1 - r|; let M1 := Real.cosh γ - 1 + r
  let m2 := |Real.cosh γ + 1 - r|; let M2 := Real.cosh γ + 1 + r
  let B : ℝ := r * (max (m1 ^ ((n : ℝ) + α)) (M1 ^ ((n : ℝ) + α)) *
    max (m2 ^ ((n : ℝ) + β)) (M2 ^ ((n : ℝ) + β)) / r ^ (n + 1))
  refine tendsto_symm_arc_integral' hmeas (M := B) fun y _ ↦ ?_
  have h1lo : m1 ≤ ‖outerArcParam γ r y - 1‖ := by
    simpa [m1] using norm_outerArcParam_sub_ofReal_ge_abs (γ := γ) (r := r) (θ := y) (c := 1)
      (Real.one_le_cosh γ) hr.le
  have h1hi : ‖outerArcParam γ r y - 1‖ ≤ M1 :=
    norm_outerArcParam_le_add (γ := γ) (r := r) (θ := y) (c := 1) (Real.one_le_cosh γ) hr.le
  have h2lo : m2 ≤ ‖outerArcParam γ r y + 1‖ := by
    have h0 := norm_outerArcParam_sub_ofReal_ge_abs (γ := γ) (r := r) (θ := y) (c := -1)
      (by linarith [Real.one_le_cosh γ]) hr.le
    rwa [show Real.cosh γ - -1 - r = Real.cosh γ + 1 - r by ring,
      show outerArcParam γ r y - ((-1 : ℝ) : ℂ) = outerArcParam γ r y + 1 by push_cast; ring] at h0
  have h2hi : ‖outerArcParam γ r y + 1‖ ≤ M2 := by
    have h0 := norm_outerArcParam_le_add (γ := γ) (r := r) (θ := y) (c := -1)
      (by linarith [Real.one_le_cosh γ]) hr.le
    rwa [show outerArcParam γ r y - ((-1 : ℝ) : ℂ) = outerArcParam γ r y + 1 by push_cast; ring,
      show Real.cosh γ - -1 + r = M2 by simp only [M2]; ring] at h0
  rw [norm_mul, norm_deriv_outerArcParam hr.le, outerCircleIntegrand_def, norm_div,
    norm_mul, norm_pow, show ((n : ℂ) + α) = (((n : ℝ) + α : ℝ) : ℂ) by push_cast; rfl,
    show ((n : ℂ) + β) = (((n : ℝ) + β : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, Complex.norm_cpow_real, norm_outerArcParam_sub_cosh hr.le]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul (rpow_le_max_of_mem_Icc (abs_pos.mpr (abs_ne_zero.mp hr1)) h1lo h1hi)
      (rpow_le_max_of_mem_Icc (abs_pos.mpr (abs_ne_zero.mp hr2)) h2lo h2hi)
      (by positivity) (by positivity)) (by positivity)) hr.le

private theorem tendsto_outerArcParam_slit' (γ t : ℝ) (ht : t < Real.cosh γ) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    Tendsto (fun θ : ℝ ↦ outerArcParam γ (Real.cosh γ - t) (sgn * θ))
      (𝓝[<] Real.pi) (𝓝[{z : ℂ | 0 < sgn * z.im}] (t : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · refine (((continuous_outerArcParam γ (Real.cosh γ - t)).comp
      (continuous_const.mul continuous_id)).tendsto Real.pi).mono_left nhdsWithin_le_nhds
      |>.trans_eq (congrArg 𝓝 ?_)
    dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
    rw [outerArcParam_def, Complex.ofReal_mul]
    rcases hsgn with rfl | rfl
    · simp only [Complex.ofReal_one, one_mul, mul_comm Complex.I, Complex.exp_pi_mul_I]
      push_cast; ring
    · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, mul_comm Complex.I,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      push_cast; ring
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
        (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)),
      self_mem_nhdsWithin] with θ hθ1 (hθ2 : θ < Real.pi)
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, Set.mem_Ioi.mp hθ1]) hθ2
    change 0 < sgn * (outerArcParam γ (Real.cosh γ - t) (sgn * θ)).im
    rw [outerArcParam_def, Complex.add_im, Complex.ofReal_im, zero_add,
      mul_comm Complex.I ((sgn * θ : ℝ) : ℂ), Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    rcases hsgn with rfl | rfl <;> simp [Real.sin_neg] <;> nlinarith

private theorem tendsto_outerSlit_rect (n : ℕ) {α β γ r₀ : ℝ} (hα : -1 < α) (hγ : 0 < γ)
    (hr₀ : 0 < r₀) (hlo_le : Real.exp (-γ) ≤ Real.cosh γ - r₀) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) (limF : ℝ → ℂ)
    (hlimF : ∀ t : ℝ, t < Real.cosh γ → t ≠ -1 → t ≠ 1 →
      Tendsto (outerCircleIntegrand n α β γ) (𝓝[{z : ℂ | 0 < sgn * z.im}] (t : ℂ)) (𝓝 (limF t))) :
    Tendsto (fun θ₀ : ℝ ↦ ∫ t in (Real.exp (-γ))..(Real.cosh γ - r₀),
        Complex.exp ((sgn * θ₀ : ℝ) * Complex.I) *
          outerCircleIntegrand n α β γ (outerArcParam γ (Real.cosh γ - t) (sgn * θ₀)))
      (𝓝[<] Real.pi)
      (𝓝 (∫ t in (Real.exp (-γ))..(Real.cosh γ - r₀), (-1 : ℂ) * limF t)) := by
  let a := Real.exp (-γ)
  let b := Real.cosh γ - r₀
  let M₁ := max ((Real.exp γ + 1) ^ ((n : ℝ) + α)) 1
  let M₂ := max (1 : ℝ) ((2 * (Real.cosh γ + 1)) ^ ((n : ℝ) + β))
  let maj : ℝ → ℝ := fun t ↦ (M₁ * M₂ / r₀ ^ (n + 1)) * (1 + |t - 1| ^ α)
  have hmaj_int : IntervalIntegrable maj volume a b :=
    (intervalIntegrable_const.add (by
      simpa [sub_add_cancel] using (intervalIntegrable_abs_rpow' hα (a - 1) (b - 1)).comp_sub_right
        1)).const_mul _
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence maj ?_ ?_ hmaj_int ?_
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
        (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)),
      self_mem_nhdsWithin] with θ₀ hθ1 (hθ2 : θ₀ < Real.pi)
    have hθ1' : Real.pi / 2 < θ₀ := Set.mem_Ioi.mp hθ1
    have hϑ_ioo : sgn * θ₀ ∈ Set.Ioo (-Real.pi) Real.pi := by
      rcases hsgn with rfl | rfl <;> constructor <;> linarith [Real.pi_pos]
    refine (ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_uIoc).const_mul _
    rw [Set.uIoc_of_le hlo_le] at ht
    have hr_pos : 0 < Real.cosh γ - t := lt_of_lt_of_le hr₀ (by linarith [ht.2])
    exact ((differentiableAt_outerCircleIntegrand n α β γ
      (outerArcParam_mem_outerSlitDomain hr_pos hϑ_ioo)).continuousAt.comp
      (f := fun s ↦ outerArcParam γ (Real.cosh γ - s) (sgn * θ₀))
      (((continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).mul continuous_const)).congr
        fun s ↦ (outerArcParam_def γ (Real.cosh γ - s) (sgn * θ₀)).symm).continuousAt
        (x := t))).continuousWithinAt
  · filter_upwards with θ₀
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hmem
    rw [Set.uIoc_of_le hlo_le] at hmem
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (norm_outerCircleIntegrand_slit_maj n α β hγ hr₀ hmem.1.le hmem.2 ht1).1
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hmem
    rw [Set.uIoc_of_le hlo_le] at hmem
    have ht0 : 0 < t := (Real.exp_pos (-γ)).trans_le hmem.1.le
    have htc : t < Real.cosh γ := by linarith [hmem.2]
    have hexp_lim : Tendsto (fun θ₀ : ℝ ↦ Complex.exp ((sgn * θ₀ : ℝ) * Complex.I))
        (𝓝[<] Real.pi) (𝓝 (-1 : ℂ)) := by
      have hc : Continuous (fun θ : ℝ ↦ Complex.exp ((sgn * θ : ℝ) * Complex.I)) := by fun_prop
      refine (hc.tendsto Real.pi).mono_left nhdsWithin_le_nhds |>.trans_eq ?_
      rcases hsgn with rfl | rfl
      · simp [Complex.exp_pi_mul_I]
      · simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    exact hexp_lim.mul
      ((hlimF t htc (by linarith) ht1).comp (tendsto_outerArcParam_slit' γ t htc sgn hsgn))

private theorem circleIntegral_eq_outerArc (n : ℕ) (α β γ r : ℝ) :
    (∮ z in C((Real.cosh γ : ℂ), r), outerCircleIntegrand n α β γ z) =
      ∫ y in (-Real.pi)..Real.pi, deriv (outerArcParam γ r) y *
        outerCircleIntegrand n α β γ (outerArcParam γ r y) := by
  let h : ℝ → ℂ := fun θ ↦ deriv (outerArcParam γ r) θ *
    outerCircleIntegrand n α β γ (outerArcParam γ r θ)
  have hc_eq (θ : ℝ) : circleMap (Real.cosh γ : ℂ) r θ = outerArcParam γ r θ := by
    simp [circleMap, outerArcParam_def, mul_comm]
  have hd_eq (θ : ℝ) : deriv (circleMap (Real.cosh γ : ℂ) r) θ = deriv (outerArcParam γ r) θ := by
    rw [deriv_circleMap, circleMap, zero_add, deriv_outerArcParam, mul_comm (θ : ℂ) Complex.I]
    ring
  have hper : Function.Periodic h (2 * Real.pi) := fun θ ↦ by
    have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [Complex.ofReal_add, Complex.ofReal_mul, mul_add, Complex.exp_add, Complex.ofReal_ofNat,
        show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
    have harc : outerArcParam γ r (θ + 2 * Real.pi) = outerArcParam γ r θ := by
      rw [outerArcParam_def, outerArcParam_def, hexp]
    have hder : deriv (outerArcParam γ r) (θ + 2 * Real.pi) = deriv (outerArcParam γ r) θ := by
      rw [deriv_outerArcParam, deriv_outerArcParam, hexp]
    change h (θ + 2 * Real.pi) = h θ
    dsimp only [h]; rw [hder, harc]
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [circleIntegral]
  refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans hshift
  rw [smul_eq_mul, hd_eq, hc_eq]

/-- **Schläfli steepest-descent contour deformation** (`\label{Eq:Jc1}`):
for all `n : ℕ`, `-1 < α`, `-1 < β`, and `0 < γ`,
`P_n^{(α, β)}(cosh γ) = (cosh γ - 1)^{-α} (cosh γ + 1)^{-β} (I_1 + I_2 + I_3)`. -/
theorem jacobiPoly_eval_cosh_eq_outerI_sum (n : ℕ) {α β γ : ℝ} (hα : -1 < α)
    (_hβ : -1 < β) (hγ : 0 < γ) :
    (((jacobiPoly ℝ α β n).eval (Real.cosh γ) : ℝ) : ℂ) =
      ((Real.cosh γ - 1 : ℝ) : ℂ) ^ (-(α : ℂ)) * ((Real.cosh γ + 1 : ℝ) : ℂ) ^ (-(β : ℂ)) *
        (outerI1 n α β γ + outerI2 n α β γ + outerI3 n α β γ) := by
  have hc := Real.one_lt_cosh.mpr hγ.ne'
  have hs := Real.sinh_pos_iff.mpr hγ
  let r₀ : ℝ := (Real.cosh γ - 1) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have hr₀_lt1 : r₀ < Real.cosh γ - 1 := by dsimp only [r₀]; linarith
  have hsub : Real.cosh γ - Real.sinh γ = Real.exp (-γ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hr₀_lt_sinh : r₀ < Real.sinh γ := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -γ < 0)]
  have hlo_le : Real.exp (-γ) ≤ Real.cosh γ - r₀ := by linarith
  have h1_lt_b : 1 < Real.cosh γ - r₀ := by linarith
  let F := outerCircleIntegrand n α β γ
  let G : ℂ → ℂ := fun ζ ↦ Complex.exp ζ * F ((Real.cosh γ : ℂ) + Complex.exp ζ)
  let logPolarStrip : Set ℂ := {ζ : ℂ | -Real.pi < ζ.im ∧ ζ.im < Real.pi}
  have hG_diff : DifferentiableOn ℂ G logPolarStrip := by
    intro ζ hζ
    have hz_dom : (Real.cosh γ : ℂ) + Complex.exp ζ ∈ outerSlitDomain γ := by
      rw [mem_outerSlitDomain_iff]
      by_cases him0 : ζ.im = 0
      · right; rw [Complex.add_re, Complex.ofReal_re, Complex.exp_re, him0, Real.cos_zero, mul_one]
        linarith [Real.exp_pos ζ.re]
      · left; rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.exp_im]
        exact mul_ne_zero (Real.exp_pos ζ.re).ne' ((lt_or_gt_of_ne him0).elim
          (fun h ↦ (Real.sin_neg_of_neg_of_neg_pi_lt h hζ.1).ne)
          (fun h ↦ (Real.sin_pos_of_pos_of_lt_pi h hζ.2).ne'))
    exact (Complex.differentiableAt_exp.mul
      ((differentiableAt_outerCircleIntegrand n α β γ hz_dom).comp ζ
        (differentiableAt_const _ |>.add Complex.differentiableAt_exp))).differentiableWithinAt
  let a₁ := Real.log r₀
  let a₂ := Real.log (Real.sinh γ)
  have hev_rect : ∀ᶠ θ₀ in 𝓝[<] Real.pi,
      (∫ y in (-θ₀)..θ₀, deriv (outerArcParam γ r₀) y * F (outerArcParam γ r₀ y)) =
      (∫ y in (-θ₀)..θ₀, deriv (outerCircleZ γ) y * F (outerCircleZ γ y)) +
      (∫ t in (Real.exp (-γ))..(Real.cosh γ - r₀),
        Complex.exp ((-θ₀ : ℝ) * Complex.I) * F (outerArcParam γ (Real.cosh γ - t) (-θ₀))) -
      (∫ t in (Real.exp (-γ))..(Real.cosh γ - r₀),
        Complex.exp ((θ₀ : ℝ) * Complex.I) * F (outerArcParam γ (Real.cosh γ - t) θ₀)) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds
        (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)),
      self_mem_nhdsWithin] with θ₀ hθ1 (hθ2 : θ₀ < Real.pi)
    have hθ0 : 0 < θ₀ := by linarith [Real.pi_pos, Set.mem_Ioi.mp hθ1]
    let z₁ : ℂ := (a₁ : ℂ) - Complex.I * (θ₀ : ℂ)
    let z₂ : ℂ := (a₂ : ℂ) + Complex.I * (θ₀ : ℂ)
    have hz1_re : z₁.re = a₁ := by simp [z₁]
    have hz2_re : z₂.re = a₂ := by simp [z₂]
    have hz1_im : z₁.im = -θ₀ := by simp [z₁]
    have hz2_im : z₂.im = θ₀ := by simp [z₂]
    have hz_rect : [[z₁.re, z₂.re]] ×ℂ [[z₁.im, z₂.im]] ⊆ logPolarStrip := fun ζ hζ ↦ by
      have him : ζ.im ∈ [[-θ₀, θ₀]] := by simpa [hz1_im, hz2_im] using hζ.2
      rw [Set.uIcc_of_le (by linarith : -θ₀ ≤ θ₀)] at him
      exact ⟨by linarith [him.1], by linarith [him.2]⟩
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z₁ z₂
      (hG_diff.mono hz_rect)
    rw [hz1_re, hz2_re, hz1_im, hz2_im] at hcauchy
    have hhoriz (ϑ : ℝ) : (∫ x in a₁..a₂, G ((x : ℂ) + (ϑ : ℂ) * Complex.I)) =
        ∫ t in (Real.exp (-γ))..(Real.cosh γ - r₀),
          Complex.exp ((ϑ : ℂ) * Complex.I) * F (outerArcParam γ (Real.cosh γ - t) ϑ) := by
      let g_h : ℝ → ℂ := fun t ↦
        -Complex.exp ((ϑ : ℂ) * Complex.I) * F (outerArcParam γ (Real.cosh γ - t) ϑ)
      have hcov := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
        (a := a₁) (b := a₂) (f := fun x : ℝ ↦ Real.cosh γ - Real.exp x)
        (f' := fun x : ℝ ↦ -Real.exp x) (g := g_h)
        (continuous_const.sub Real.continuous_exp).continuousOn
        (fun x _ ↦ (Real.hasDerivAt_exp x).const_sub (Real.cosh γ))
        (fun x _ ↦ by linarith [Real.exp_pos x])
      rw [show Real.cosh γ - Real.exp a₁ = Real.cosh γ - r₀ by simp [a₁, Real.exp_log hr₀_pos],
        show Real.cosh γ - Real.exp a₂ = Real.exp (-γ) by simp [a₂, Real.exp_log hs, hsub],
        intervalIntegral.integral_symm (Real.exp (-γ))] at hcov
      have hcongr : (∫ x in a₁..a₂, G ((x : ℂ) + (ϑ : ℂ) * Complex.I)) =
          ∫ x in a₁..a₂, (-Real.exp x) • (g_h ∘ fun x : ℝ ↦ Real.cosh γ - Real.exp x) x :=
        intervalIntegral.integral_congr fun x _ ↦ by
          dsimp only [g_h, G, Function.comp_apply]
          rw [Complex.real_smul, Complex.exp_add, ← Complex.ofReal_exp,
            show Real.cosh γ - (Real.cosh γ - Real.exp x) = Real.exp x by ring, outerArcParam_def,
            mul_comm (ϑ : ℂ) Complex.I]
          push_cast; ring
      rw [hcongr, hcov, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g_h]; ring
    have harc (R a : ℝ) (hR : 0 < R) (ha : a = Real.log R) :
        Complex.I • (∫ y in (-θ₀)..θ₀, G ((a : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y in (-θ₀)..θ₀, deriv (outerArcParam γ R) y * F (outerArcParam γ R y) := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        dsimp only [G]
        rw [ha, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR, mul_comm (y : ℂ) Complex.I,
          deriv_outerArcParam, outerArcParam_def]; ring
    have harc1 := harc r₀ a₁ hr₀_pos rfl
    have harc2 := harc (Real.sinh γ) a₂ hs rfl
    have hcirc : (fun y : ℝ ↦ deriv (outerArcParam γ (Real.sinh γ)) y *
        F (outerArcParam γ (Real.sinh γ) y)) =
        fun y : ℝ ↦ deriv (outerCircleZ γ) y * F (outerCircleZ γ y) := by
      funext y
      rw [show outerArcParam γ (Real.sinh γ) = outerCircleZ γ from by
        funext ϑ; rw [outerArcParam_def, outerCircleZ_def] ]
    rw [hcirc] at harc2
    rw [hhoriz (-θ₀), hhoriz θ₀, harc1, harc2] at hcauchy
    linear_combination -hcauchy
  have ht_r0 := tendsto_outerArc_symm n (α := α) (β := β) hγ hr₀_pos
    (abs_ne_zero.mpr (by dsimp only [r₀]; linarith))
    (abs_ne_zero.mpr (by dsimp only [r₀]; linarith))
  have ht_sh := tendsto_outerArc_symm n (α := α) (β := β) hγ hs
    (abs_ne_zero.mpr (by linarith [Real.exp_lt_one_iff.mpr (by linarith : -γ < 0)]))
    (abs_ne_zero.mpr (by linarith [Real.exp_pos (-γ)]))
  have ht_sh' : Tendsto (fun θ₀ : ℝ ↦ ∫ y in (-θ₀)..θ₀,
      deriv (outerCircleZ γ) y * F (outerCircleZ γ y)) (𝓝[<] Real.pi)
      (𝓝 (∫ y in (-Real.pi)..Real.pi, deriv (outerCircleZ γ) y * F (outerCircleZ γ y))) := by
    have heq : outerArcParam γ (Real.sinh γ) = outerCircleZ γ := by
      funext y; rw [outerArcParam_def, outerCircleZ_def]
    simpa only [heq] using ht_sh
  have ht_lo := tendsto_outerSlit_rect n hα hγ hr₀_pos hlo_le (-1) (Or.inr rfl)
    (outerLowerLimit F) fun t htc ht1 ht2 ↦ by
      have _ := nhdsWithin_im_neg_neBot' t
      have hlim := tendsto_outerCircleIntegrand_nhdsWithin_im_neg n α β htc ht1 ht2
      rw [← outerLowerLimit_outerCircleIntegrand n α β htc ht1 ht2] at hlim
      simpa using hlim
  have ht_up := tendsto_outerSlit_rect n hα hγ hr₀_pos hlo_le 1 (Or.inl rfl)
    (outerUpperLimit F) fun t htc ht1 ht2 ↦ by
      have hlim := tendsto_outerCircleIntegrand_nhdsWithin_im_pos n α β htc ht1 ht2
      rw [← outerUpperLimit_outerCircleIntegrand n α β htc ht1 ht2] at hlim
      simpa using hlim
  have ht_lo' : Tendsto (fun θ₀ : ℝ ↦ ∫ t in (Real.exp (-γ))..(Real.cosh γ - r₀),
        Complex.exp ((-θ₀ : ℝ) * Complex.I) * F (outerArcParam γ (Real.cosh γ - t) (-θ₀)))
      (𝓝[<] Real.pi)
      (𝓝 (-∫ t in (Real.exp (-γ))..(Real.cosh γ - r₀), outerLowerLimit F t)) := by
    simpa [one_mul, neg_one_mul, intervalIntegral.integral_neg] using ht_lo
  have ht_up' : Tendsto (fun θ₀ : ℝ ↦ ∫ t in (Real.exp (-γ))..(Real.cosh γ - r₀),
        Complex.exp ((θ₀ : ℝ) * Complex.I) * F (outerArcParam γ (Real.cosh γ - t) θ₀))
      (𝓝[<] Real.pi)
      (𝓝 (-∫ t in (Real.exp (-γ))..(Real.cosh γ - r₀), outerUpperLimit F t)) := by
    simpa [one_mul, neg_one_mul, intervalIntegral.integral_neg] using ht_up
  have hne_pi : (𝓝[<] Real.pi).NeBot := nhdsWithin_Iio_neBot le_rfl
  have heq_lim := tendsto_nhds_unique ht_r0
    (((ht_sh'.add ht_lo').sub ht_up').congr' (EventuallyEq.symm hev_rect))
  have hi_1 := intervalIntegrable_outerSlitLimit n (β := β) hα hγ hr₀_pos le_rfl
    (by linarith) (Real.exp_lt_one_iff.mpr (by linarith : -γ < 0)).le
  have hi_2 := intervalIntegrable_outerSlitLimit n (β := β) hα hγ hr₀_pos
    (Real.exp_lt_one_iff.mpr (by linarith : -γ < 0)).le le_rfl h1_lt_b.le
  have hcancel : (∫ t in (1 : ℝ)..(Real.cosh γ - r₀), outerUpperLimit F t) =
      ∫ t in (1 : ℝ)..(Real.cosh γ - r₀), outerLowerLimit F t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t hmem
    rw [Set.uIoc_of_le h1_lt_b.le] at hmem
    exact outerUpper_eq_lower_of_one_lt n α β γ hmem.1 (by linarith [hmem.2])
  have hslit_eq : (-∫ t in (Real.exp (-γ))..(Real.cosh γ - r₀), outerLowerLimit F t) -
      (-∫ t in (Real.exp (-γ))..(Real.cosh γ - r₀), outerUpperLimit F t) =
      (∫ t in (Real.exp (-γ))..(1 : ℝ), outerUpperLimit F t) -
        ∫ t in (Real.exp (-γ))..(1 : ℝ), outerLowerLimit F t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_1.2 hi_2.2,
      ← intervalIntegral.integral_add_adjacent_intervals hi_1.1 hi_2.1, hcancel]
    ring
  have hη := outerEta_mem_Ioo hγ
  have ha1 := intervalIntegrable_outerCircleArc n (α := α) (β := β) (a := -Real.pi)
    (b := -outerEta γ) hγ le_rfl (by linarith [hη.1, hη.2]) (by linarith [hη.1, hη.2])
  have ha2 := intervalIntegrable_outerCircleArc n (α := α) (β := β) (a := -outerEta γ)
    (b := outerEta γ) hγ (by linarith [hη.1, hη.2]) hη.2.le (by linarith [hη.1])
  have ha3 := intervalIntegrable_outerCircleArc n (α := α) (β := β) (a := outerEta γ)
    (b := Real.pi) hγ (by linarith [hη.1, Real.pi_pos]) le_rfl hη.2.le
  have harc_split : (∫ y in (-Real.pi)..Real.pi, deriv (outerCircleZ γ) y * F (outerCircleZ γ y)) =
      (∫ y in (-Real.pi)..(-outerEta γ), deriv (outerCircleZ γ) y * F (outerCircleZ γ y)) +
      (∫ y in (-outerEta γ)..(outerEta γ), deriv (outerCircleZ γ) y * F (outerCircleZ γ y)) +
      (∫ y in (outerEta γ)..Real.pi, deriv (outerCircleZ γ) y * F (outerCircleZ γ y)) := by
    dsimp only [F]
    rw [intervalIntegral.integral_add_adjacent_intervals ha1 ha2,
      intervalIntegral.integral_add_adjacent_intervals (ha1.trans ha2) ha3]
  have hsch := Polynomial.jacobiPoly_eval_eq_schlafli_circle_of_one_lt α β n hc hr₀_pos hr₀_lt1
  rw [show (fun z : ℂ ↦ ((z - 1) ^ ((n : ℂ) + α) * (z + 1) ^ ((n : ℂ) + β)) /
      (z - (Real.cosh γ : ℂ)) ^ (n + 1)) = F from rfl,
    circleIntegral_eq_outerArc, heq_lim, add_sub_assoc, hslit_eq, harc_split] at hsch
  rw [hsch, outerI1_def, outerI2_def, outerI3_def]
  ring

end Papers.arxiv_2508_04520
end



