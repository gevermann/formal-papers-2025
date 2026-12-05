module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Naghizadeh Ardabili, Omid Yahyayi
   Monem, Morteza Nattagh Najafi, Hosein Mohammadzadeh, "Haldane-Inspired Generalized
   Statistics", arXiv:2511.02546 (v1), https://arxiv.org/abs/2511.02546v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.HessianScalarCurvature
public import Papers.arxiv_2511_02546.ThermodynamicGeometry

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Thermodynamic Riemannian Manifold and Scalar Curvature of $\alpha$-Statistics

Constructs the 2D Fisher–Rao Hessian Riemannian manifold on the open parameter domain
$\{(\beta, \gamma) \in \mathbb{R}^2 : \beta > 0,\ \gamma \in \mathrm{inPhiDomain}(\alpha)\}$
from the grand canonical potential $\psi(\beta, \gamma) = \ln \mathcal{Z}(\beta, \gamma)$,
evaluates the Hessian metric tensor and cubic form on the coordinate basis via one-dimensional
coordinate slices, verifies Sylvester positive definiteness, proves that the intrinsic
Riemannian scalar curvature agrees with `alphaThermodynamicCurvature`, and establishes flatness of
the classical Maxwell–Boltzmann Hessian Riemannian manifold (`arXiv:2511.02546v1`,
`BPT.tex:276-383`).

## Main declarations

* `thermoParamDomain`, `thermoPotential`, `contDiffOn_thermoPotential`: open thermodynamic
  parameter domain in `EuclideanSpace ℝ (Fin 2)` and $C^\infty$ smoothness of $\ln \mathcal{Z}$.
* `hessianMetricForm_thermoPotential_e0_e0`, `hessianMetricForm_thermoPotential_e0_e1`,
  `hessianMetricForm_thermoPotential_e1_e1`, `thermoMetric_sylvester_pos`: exact identification of
  the Hessian metric tensor with `metricBB`, `metricBG`, `metricGG` and Sylvester positivity.
* `thermoRiemannianMetric`, `thermoRiemannianMetric_scalarCurvature_eq`: smooth 2D Riemannian
  metric on `thermoParamDomain alpha` and equality of its intrinsic scalar curvature with
  `alphaThermodynamicCurvature`.
* `maxwellBoltzmannDomain`, `maxwellBoltzmannPotential`, `maxwellBoltzmannRiemannianMetric`,
  `maxwellBoltzmann_scalarCurvature_eq_zero`: flatness of the classical Maxwell–Boltzmann
  thermodynamic geometry (`BPT.tex:335`).
* `paperEq36ScalarCurvature`, `paper_eq36_counterexample`: counterexample refuting the printed
  $R_{1212}/(2\det g)$ scalar curvature prefactor (`BPT.tex:313-315`).
* `thermodynamicGeometry_nonvacuity_witness`: unconditional joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2511_02546

open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ContDiff Manifold

/-! ### Open thermodynamic parameter domain and smooth potential -/

/-- Open thermodynamic parameter domain $\{(\beta, \gamma) \in \mathbb{R}^2 : \beta > 0,\
\gamma \in \mathrm{inPhiDomain}(\alpha)\}$ in `EuclideanSpace ℝ (Fin 2)` (`BPT.tex:276-282`). -/
@[expose] noncomputable def thermoParamDomain (alpha : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ inPhiDomain alpha (x 1)}
  is_open' := (isOpen_Ioi.preimage (EuclideanSpace.proj 0).continuous).inter
    ((isOpen_inPhiDomain alpha).preimage (EuclideanSpace.proj 1).continuous)

@[simp]
theorem mem_thermoParamDomain (alpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ thermoParamDomain alpha ↔ 0 < x 0 ∧ inPhiDomain alpha (x 1) :=
  Iff.rfl

/-- Grand canonical thermodynamic potential $\psi(\beta, \gamma) = \ln \mathcal{Z}(\beta, \gamma)$
(with $A = 1$) on `EuclideanSpace ℝ (Fin 2)` (`BPT.tex:276-282`). -/
@[expose] noncomputable def thermoPotential (D sigma alpha : ℝ) (x : EuclideanSpace ℝ (Fin 2))
  : ℝ :=
  logPartitionW D sigma 1 alpha (x 0) (x 1)

theorem thermoPotential_def (D sigma alpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    thermoPotential D sigma alpha x = logPartitionW D sigma 1 alpha (x 0) (x 1) :=
  rfl

/-- Smoothness ($C^\infty$) of `thermoPotential` on the open domain `thermoParamDomain alpha`
for $D / \sigma > 0$ (`BPT.tex:276-383`). -/
theorem contDiffOn_thermoPotential {D sigma alpha : ℝ} (hDs : 0 < D / sigma) :
    ContDiffOn ℝ ∞ (thermoPotential D sigma alpha) (thermoParamDomain alpha) := by
  have heq : thermoPotential D sigma alpha = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((1 : ℝ) ^ D / Real.Gamma (D / sigma + 1) * (x 0) ^ (-(D / sigma))) *
        momentIntegral alpha (D / sigma) (x 1) := by
    ext x
    rw [thermoPotential_def, logPartitionW_def]
  rw [heq]
  have hp0 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ (-(D / sigma)))
      (thermoParamDomain alpha) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffOn
      |>.rpow_const_of_ne fun x hx ↦ ((mem_thermoParamDomain alpha x).mp hx).1.ne'
  have hm : ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ momentIntegral alpha (D / sigma) (x 1))
      (thermoParamDomain alpha) :=
    (contDiffOn_momentIntegral (by linarith : -1 < D / sigma)).comp
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffOn
      fun x hx ↦ ((mem_thermoParamDomain alpha x).mp hx).2
  exact (contDiffOn_const.mul hp0).mul hm

/-! ### 1D coordinate slices and first derivatives -/

private noncomputable def slice0 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  t • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1

private noncomputable def slice1 (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  x 0 • EuclideanSpace.single 0 1 + s • EuclideanSpace.single 1 1

@[simp]
private theorem slice0_zero (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : slice0 x t 0 = t := by
  simp [slice0]

@[simp]
private theorem slice0_one (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : slice0 x t 1 = x 1 := by
  simp [slice0]

@[simp]
private theorem slice1_zero (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : slice1 x s 0 = x 0 := by
  simp [slice1]

@[simp]
private theorem slice1_one (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : slice1 x s 1 = s := by
  simp [slice1]

private theorem slice0_self (x : EuclideanSpace ℝ (Fin 2)) : slice0 x (x 0) = x := by
  ext i; fin_cases i <;> simp

private theorem slice1_self (x : EuclideanSpace ℝ (Fin 2)) : slice1 x (x 1) = x := by
  ext i; fin_cases i <;> simp

private theorem hasDerivAt_slice0 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (slice0 x) (EuclideanSpace.single 0 1) t := by
  have h := ((hasDerivAt_id' t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    (x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  exact h.congr_deriv (one_smul ℝ _)

private theorem hasDerivAt_slice1 (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    HasDerivAt (slice1 x) (EuclideanSpace.single 1 1) s := by
  have h := ((hasDerivAt_id' s).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  exact h.congr_deriv (one_smul ℝ _)

private theorem fderiv_apply_e0_eq_of_hasDerivAt {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : DifferentiableAt ℝ φ x) {g : ℝ → ℝ} {d : ℝ}
    (hev : (fun t ↦ φ (slice0 x t)) =ᶠ[𝓝 (x 0)] g) (hg : HasDerivAt g d (x 0)) :
    fderiv ℝ φ x (EuclideanSpace.single 0 1) = d := by
  have h1 := ((slice0_self x ▸ hφ).hasFDerivAt.comp_hasDerivAt (x 0)
    (hasDerivAt_slice0 x (x 0))).congr_of_eventuallyEq hev.symm
  rw [slice0_self] at h1; exact h1.unique hg

private theorem fderiv_apply_e1_eq_of_hasDerivAt {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : DifferentiableAt ℝ φ x) {g : ℝ → ℝ} {d : ℝ}
    (hev : (fun s ↦ φ (slice1 x s)) =ᶠ[𝓝 (x 1)] g) (hg : HasDerivAt g d (x 1)) :
    fderiv ℝ φ x (EuclideanSpace.single 1 1) = d := by
  have h1 := ((slice1_self x ▸ hφ).hasFDerivAt.comp_hasDerivAt (x 1)
    (hasDerivAt_slice1 x (x 1))).congr_of_eventuallyEq hev.symm
  rw [slice1_self] at h1; exact h1.unique hg

private theorem fderiv_thermoPotential_e0 {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) :
    fderiv ℝ (thermoPotential D sigma alpha) x (EuclideanSpace.single 0 1) =
      -internalEnergyW D sigma 1 alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) := by
  have hdiff : DifferentiableAt ℝ (thermoPotential D sigma alpha) x :=
    ((contDiffOn_thermoPotential hDs).differentiableOn (by simp)).differentiableAt
      ((thermoParamDomain alpha).isOpen.mem_nhds hx)
  refine fderiv_apply_e0_eq_of_hasDerivAt hdiff (Filter.Eventually.of_forall fun t ↦ ?_)
    (hasDerivAt_logPartitionW_beta hDs ((mem_thermoParamDomain alpha x).mp hx).1
      ((mem_thermoParamDomain alpha x).mp hx).2)
  dsimp only
  rw [thermoPotential_def, slice0_zero, slice0_one]

private theorem fderiv_thermoPotential_e1 {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) :
    fderiv ℝ (thermoPotential D sigma alpha) x (EuclideanSpace.single 1 1) =
      -particleNumberW D sigma 1 alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) := by
  have hdiff : DifferentiableAt ℝ (thermoPotential D sigma alpha) x :=
    ((contDiffOn_thermoPotential hDs).differentiableOn (by simp)).differentiableAt
      ((thermoParamDomain alpha).isOpen.mem_nhds hx)
  refine fderiv_apply_e1_eq_of_hasDerivAt hdiff (Filter.Eventually.of_forall fun s ↦ ?_)
    (hasDerivAt_logPartitionW_gamma hDs ((mem_thermoParamDomain alpha x).mp hx).2)
  dsimp only
  rw [thermoPotential_def, slice1_zero, slice1_one]

/-! ### Hessian metric form, Sylvester positivity, and Riemannian metric -/

private theorem hessianMetricForm_eq_fderiv_apply {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))} (hψ : ContDiffOn ℝ ∞ ψ U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (u v : EuclideanSpace ℝ (Fin 2)) :
    RiemannianGeometry.hessianMetricForm ψ x u v =
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) x u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    ((hψ.fderiv_of_isOpen (m := ∞) U.isOpen (by simp)).differentiableOn (by simp)).differentiableAt
      (U.isOpen.mem_nhds hx)
  rw [RiemannianGeometry.hessianMetricForm_def, ← TauCeti.fderiv_clm_apply_const_apply hd v u]

private theorem differentiableAt_fderiv_apply_thermoPotential {D sigma alpha : ℝ}
    (hDs : 0 < D / sigma) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha)
    (v : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ (thermoPotential D sigma alpha) y v) x :=
  (((contDiffOn_thermoPotential hDs).fderiv_of_isOpen (m := ∞)
    (thermoParamDomain alpha).isOpen (by simp)).clm_apply contDiffOn_const).differentiableOn
    (by simp) |>.differentiableAt ((thermoParamDomain alpha).isOpen.mem_nhds hx)

/-- Evaluation of the Hessian metric form of `thermoPotential` on `(e₀, e₀)` (`BPT.tex:342-346`). -/
theorem hessianMetricForm_thermoPotential_e0_e0 {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) :
    RiemannianGeometry.hessianMetricForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      metricBB D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) := by
  have hx' := (mem_thermoParamDomain alpha x).mp hx
  rw [hessianMetricForm_eq_fderiv_apply (contDiffOn_thermoPotential hDs) hx]
  refine fderiv_apply_e0_eq_of_hasDerivAt
    (differentiableAt_fderiv_apply_thermoPotential hDs hx _)
    (g := fun b ↦ -internalEnergyW D sigma 1 alpha b (Real.exp (-x 1)) (wOfPhi alpha (x 1)))
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx'.1) fun t ht ↦ by
      have hm : slice0 x t ∈ thermoParamDomain alpha :=
        (mem_thermoParamDomain alpha _).mpr ⟨by simp [mem_Ioi.mp ht], by simp [hx'.2]⟩
      dsimp only; rw [fderiv_thermoPotential_e0 hDs hm, slice0_zero, slice0_one])
    ((hasDerivAt_internalEnergyW_beta hx'.1).neg.congr_deriv (neg_neg _))

/-- Evaluation of the Hessian metric form of `thermoPotential` on `(e₀, e₁)` (`BPT.tex:347-351`). -/
theorem hessianMetricForm_thermoPotential_e0_e1 {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) :
    RiemannianGeometry.hessianMetricForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      metricBG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) := by
  have hx' := (mem_thermoParamDomain alpha x).mp hx
  rw [hessianMetricForm_eq_fderiv_apply (contDiffOn_thermoPotential hDs) hx]
  refine fderiv_apply_e0_eq_of_hasDerivAt
    (differentiableAt_fderiv_apply_thermoPotential hDs hx _)
    (g := fun b ↦ -particleNumberW D sigma 1 alpha b (Real.exp (-x 1)) (wOfPhi alpha (x 1)))
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx'.1) fun t ht ↦ by
      have hm : slice0 x t ∈ thermoParamDomain alpha :=
        (mem_thermoParamDomain alpha _).mpr ⟨by simp [mem_Ioi.mp ht], by simp [hx'.2]⟩
      dsimp only; rw [fderiv_thermoPotential_e1 hDs hm, slice0_zero, slice0_one])
    ((hasDerivAt_particleNumberW_beta hx'.1).neg.congr_deriv (neg_neg _))

/-- Evaluation of the Hessian metric form of `thermoPotential` on `(e₁, e₁)` (`BPT.tex:352-356`). -/
theorem hessianMetricForm_thermoPotential_e1_e1 {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) :
    RiemannianGeometry.hessianMetricForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      metricGG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) := by
  have hx' := (mem_thermoParamDomain alpha x).mp hx
  rw [hessianMetricForm_eq_fderiv_apply (contDiffOn_thermoPotential hDs) hx]
  refine fderiv_apply_e1_eq_of_hasDerivAt
    (differentiableAt_fderiv_apply_thermoPotential hDs hx _)
    (g := fun g ↦ -particleNumberW D sigma 1 alpha (x 0) (Real.exp (-g)) (wOfPhi alpha g))
    (Filter.eventually_of_mem ((isOpen_inPhiDomain alpha).mem_nhds hx'.2) fun s hs ↦ by
      have hm : slice1 x s ∈ thermoParamDomain alpha :=
        (mem_thermoParamDomain alpha _).mpr ⟨by simp [hx'.1], by simpa using hs⟩
      dsimp only; rw [fderiv_thermoPotential_e1 hDs hm, slice1_zero, slice1_one])
    ((hasDerivAt_particleNumberW_gamma hDs hx'.1 hx'.2).neg.congr_deriv (neg_neg _))

/-- Sylvester positive definiteness of the Fisher–Rao Hessian metric of `thermoPotential` on
`thermoParamDomain alpha` (`BPT.tex:330-356`). -/
theorem thermoMetric_sylvester_pos {D sigma : ℝ} (hDs : 0 < D / sigma) (alpha : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ thermoParamDomain alpha) :
    0 < RiemannianGeometry.hessianMetricForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ∧
      0 < RiemannianGeometry.hessianMetricForm (thermoPotential D sigma alpha) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
        RiemannianGeometry.hessianMetricForm (thermoPotential D sigma alpha) x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
        (RiemannianGeometry.hessianMetricForm (thermoPotential D sigma alpha) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) ^ 2 := by
  have hx' := (mem_thermoParamDomain alpha x).mp hx
  rw [hessianMetricForm_thermoPotential_e0_e0 hDs hx,
    hessianMetricForm_thermoPotential_e0_e1 hDs hx,
    hessianMetricForm_thermoPotential_e1_e1 hDs hx,
    metricBB_eq_momentIntegral hx'.2, metricBG_eq_momentIntegral hx'.2,
    metricGG_eq_negDerivMomentIntegral hx'.2]
  obtain ⟨hM_pos, hdet_pos⟩ := sylvester_moment_det_pos hDs hx'.2
  set s : ℝ := D / sigma
  set β : ℝ := x 0
  have hβ : 0 < β := hx'.1
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hDs
  refine ⟨mul_pos (div_pos (by linarith) (mul_pos hG (Real.rpow_pos_of_pos hβ _))) hM_pos, ?_⟩
  have hden : 0 < Real.Gamma s ^ 2 * β ^ (2 * s + 2) :=
    mul_pos (sq_pos_of_pos hG) (Real.rpow_pos_of_pos hβ _)
  have hpow1 : β ^ (s + 2) * β ^ s = β ^ (2 * s + 2) := by
    rw [← Real.rpow_add hβ]; congr 1; ring
  have hpow2 : (β ^ (s + 1)) ^ 2 = β ^ (2 * s + 2) := by
    rw [← Real.rpow_natCast (β ^ (s + 1)) 2, ← Real.rpow_mul hβ.le]; congr 1; ring
  have hid :
      ((s + 1) / (Real.Gamma s * β ^ (s + 2)) * momentIntegral alpha s (x 1)) *
          ((Real.Gamma s * β ^ s)⁻¹ * negDerivMomentIntegral alpha (s - 1) (x 1)) -
        (s / (Real.Gamma s * β ^ (s + 1)) * momentIntegral alpha (s - 1) (x 1)) ^ 2 =
      ((s + 1) * momentIntegral alpha s (x 1) * negDerivMomentIntegral alpha (s - 1) (x 1) -
        s ^ 2 * (momentIntegral alpha (s - 1) (x 1)) ^ 2) /
          (Real.Gamma s ^ 2 * β ^ (2 * s + 2)) := by
    have hΓne : Real.Gamma s ≠ 0 := hG.ne'
    have hb0 : β ^ s ≠ 0 := (Real.rpow_pos_of_pos hβ s).ne'
    have hb1 : β ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hβ (s + 1)).ne'
    have hb2 : β ^ (s + 2) ≠ 0 := (Real.rpow_pos_of_pos hβ (s + 2)).ne'
    have hbp : β ^ (2 * s + 2) ≠ 0 := (Real.rpow_pos_of_pos hβ (2 * s + 2)).ne'
    calc
      _ = ((s + 1) * momentIntegral alpha s (x 1) * negDerivMomentIntegral alpha (s - 1) (x 1)) /
            (Real.Gamma s ^ 2 * (β ^ (s + 2) * β ^ s)) -
          (s ^ 2 * (momentIntegral alpha (s - 1) (x 1)) ^ 2) /
            (Real.Gamma s ^ 2 * (β ^ (s + 1)) ^ 2) := by
          field_simp [hΓne, hb0, hb1, hb2]
      _ = _ := by rw [hpow1, hpow2, sub_div]
  rw [hid]
  exact div_pos hdet_pos hden

/-- The smooth 2D Fisher–Rao Hessian Riemannian metric on `thermoParamDomain alpha` induced by
`thermoPotential D sigma alpha` (`BPT.tex:276-356`). -/
noncomputable def thermoRiemannianMetric (D sigma : ℝ) (hDs : 0 < D / sigma) (alpha : ℝ) :
    Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : thermoParamDomain alpha ↦ TangentSpace (𝓡 2) x) :=
  RiemannianGeometry.hessianRiemannianMetric2D
    (thermoParamDomain alpha)
    (thermoPotential D sigma alpha)
    (contDiffOn_thermoPotential hDs)
    (thermoMetric_sylvester_pos hDs alpha)

/-! ### Cubic form evaluation and intrinsic Riemannian scalar curvature -/

private theorem hessianCubicForm_eq_fderiv_hessianMetricForm
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hψ : ContDiffOn ℝ ∞ ψ U) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U)
    (u v w : EuclideanSpace ℝ (Fin 2)) :
    RiemannianGeometry.hessianCubicForm ψ x u v w =
      fderiv ℝ (fun y ↦ RiemannianGeometry.hessianMetricForm ψ y v w) x u := by
  have hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y) x :=
    (((hψ.fderiv_of_isOpen (m := ∞) U.isOpen (by simp)).fderiv_of_isOpen
      (m := ∞) U.isOpen (by simp)).differentiableOn (by simp)).differentiableAt
      (U.isOpen.mem_nhds hx)
  simp only [RiemannianGeometry.hessianCubicForm_def, RiemannianGeometry.hessianMetricForm_def]
  rw [← TauCeti.fderiv_clm_apply_const_apply₂ hd v w u]

private theorem differentiableAt_hessianMetricForm_open {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))} (hψ : ContDiffOn ℝ ∞ ψ U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (v w : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y ↦ RiemannianGeometry.hessianMetricForm ψ y v w) x := by
  have hH : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y) U :=
    ((hψ.fderiv_of_isOpen (m := ∞) U.isOpen (by simp)).fderiv_of_isOpen
      (m := ∞) U.isOpen (by simp))
  have hvw : ContDiffOn ℝ ∞ (fun y ↦ RiemannianGeometry.hessianMetricForm ψ y v w) U := by
    simpa [RiemannianGeometry.hessianMetricForm_def] using
      ((hH.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  exact (hvw.differentiableOn (by simp)).differentiableAt (U.isOpen.mem_nhds hx)

private theorem hessianCubicForm_slice0_eq {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha)
    (v w : EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) {d : ℝ}
    (hev : ∀ {t : ℝ}, slice0 x t ∈ thermoParamDomain alpha →
      RiemannianGeometry.hessianMetricForm (thermoPotential D sigma alpha) (slice0 x t) v w = f t)
    (hg : HasDerivAt f d (x 0)) :
    RiemannianGeometry.hessianCubicForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 0 1) v w = d := by
  rw [hessianCubicForm_eq_fderiv_hessianMetricForm (contDiffOn_thermoPotential hDs) hx]
  refine fderiv_apply_e0_eq_of_hasDerivAt
    (differentiableAt_hessianMetricForm_open (contDiffOn_thermoPotential hDs) hx v w)
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ((mem_thermoParamDomain alpha x).mp hx).1)
      fun t ht ↦ hev ((mem_thermoParamDomain alpha _).mpr
        ⟨by simp [mem_Ioi.mp ht], by simp [((mem_thermoParamDomain alpha x).mp hx).2]⟩)) hg

private theorem hessianCubicForm_slice1_eq {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha)
    (v w : EuclideanSpace ℝ (Fin 2)) (f : ℝ → ℝ) {d : ℝ}
    (hev : ∀ {s : ℝ}, slice1 x s ∈ thermoParamDomain alpha →
      RiemannianGeometry.hessianMetricForm (thermoPotential D sigma alpha) (slice1 x s) v w = f s)
    (hg : HasDerivAt f d (x 1)) :
    RiemannianGeometry.hessianCubicForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 1 1) v w = d := by
  rw [hessianCubicForm_eq_fderiv_hessianMetricForm (contDiffOn_thermoPotential hDs) hx]
  refine fderiv_apply_e1_eq_of_hasDerivAt
    (differentiableAt_hessianMetricForm_open (contDiffOn_thermoPotential hDs) hx v w)
    (Filter.eventually_of_mem
      ((isOpen_inPhiDomain alpha).mem_nhds ((mem_thermoParamDomain alpha x).mp hx).2)
      fun s hs ↦ hev ((mem_thermoParamDomain alpha _).mpr
        ⟨by simp [((mem_thermoParamDomain alpha x).mp hx).1], by simpa using hs⟩)) hg

private theorem hessianCubicForm_thermoPotential_000 {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) :
    RiemannianGeometry.hessianCubicForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      metricBBB D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) :=
  hessianCubicForm_slice0_eq hDs hx _ _
    (fun t ↦ metricBB D sigma alpha t (Real.exp (-x 1)) (wOfPhi alpha (x 1)))
    (fun ht ↦ by rw [hessianMetricForm_thermoPotential_e0_e0 hDs ht, slice0_zero, slice0_one])
    (hasDerivAt_metricBB_beta ((mem_thermoParamDomain alpha x).mp hx).1
      (Real.Gamma_pos_of_pos hDs).ne')

private theorem hessianCubicForm_thermoPotential_001 {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) :
    RiemannianGeometry.hessianCubicForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      metricBBG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) :=
  hessianCubicForm_slice0_eq hDs hx _ _
    (fun t ↦ metricBG D sigma alpha t (Real.exp (-x 1)) (wOfPhi alpha (x 1)))
    (fun ht ↦ by rw [hessianMetricForm_thermoPotential_e0_e1 hDs ht, slice0_zero, slice0_one])
    (hasDerivAt_metricBG_beta ((mem_thermoParamDomain alpha x).mp hx).1
      (Real.Gamma_pos_of_pos hDs).ne')

private theorem hessianCubicForm_thermoPotential_011 {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) :
    RiemannianGeometry.hessianCubicForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      metricBGG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) :=
  hessianCubicForm_slice0_eq hDs hx _ _
    (fun t ↦ metricGG D sigma alpha t (Real.exp (-x 1)) (wOfPhi alpha (x 1)))
    (fun ht ↦ by rw [hessianMetricForm_thermoPotential_e1_e1 hDs ht, slice0_zero, slice0_one])
    (hasDerivAt_metricGG_beta ((mem_thermoParamDomain alpha x).mp hx).1
      (Real.Gamma_pos_of_pos hDs).ne')

private theorem hessianCubicForm_thermoPotential_100 {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) :
    RiemannianGeometry.hessianCubicForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      metricBBG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) :=
  hessianCubicForm_slice1_eq hDs hx _ _
    (fun s ↦ metricBB D sigma alpha (x 0) (Real.exp (-s)) (wOfPhi alpha s))
    (fun hs ↦ by rw [hessianMetricForm_thermoPotential_e0_e0 hDs hs, slice1_zero, slice1_one])
    (hasDerivAt_metricBB_gamma hDs ((mem_thermoParamDomain alpha x).mp hx).2)

private theorem hessianCubicForm_thermoPotential_101 {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) :
    RiemannianGeometry.hessianCubicForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      metricBGG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) :=
  hessianCubicForm_slice1_eq hDs hx _ _
    (fun s ↦ metricBG D sigma alpha (x 0) (Real.exp (-s)) (wOfPhi alpha s))
    (fun hs ↦ by rw [hessianMetricForm_thermoPotential_e0_e1 hDs hs, slice1_zero, slice1_one])
    (hasDerivAt_metricBG_gamma hDs ((mem_thermoParamDomain alpha x).mp hx).2)

private theorem hessianCubicForm_thermoPotential_111 {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) :
    RiemannianGeometry.hessianCubicForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      metricGGG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) :=
  hessianCubicForm_slice1_eq hDs hx _ _
    (fun s ↦ metricGG D sigma alpha (x 0) (Real.exp (-s)) (wOfPhi alpha s))
    (fun hs ↦ by rw [hessianMetricForm_thermoPotential_e1_e1 hDs hs, slice1_zero, slice1_one])
    (hasDerivAt_metricGG_gamma hDs ((mem_thermoParamDomain alpha x).mp hx).2)

private theorem hessianCubicForm_comm23_thermoPotential {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha)
    (u v w : EuclideanSpace ℝ (Fin 2)) :
    RiemannianGeometry.hessianCubicForm (thermoPotential D sigma alpha) x u v w =
      RiemannianGeometry.hessianCubicForm (thermoPotential D sigma alpha) x u w v := by
  rw [hessianCubicForm_eq_fderiv_hessianMetricForm (contDiffOn_thermoPotential hDs) hx,
    hessianCubicForm_eq_fderiv_hessianMetricForm (contDiffOn_thermoPotential hDs) hx]
  refine DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq ?_) u
  filter_upwards [(thermoParamDomain alpha).isOpen.mem_nhds hx] with y hy
  exact RiemannianGeometry.hessianMetricForm_comm
    (((contDiffOn_thermoPotential hDs).contDiffAt
      ((thermoParamDomain alpha).isOpen.mem_nhds hy)).of_le (by simp)) v w

/-- Complete evaluation of `hessianCubicForm (thermoPotential D sigma alpha) x` on all eight
coordinate basis triples `(eₖ, eᵢ, eⱼ)` (`BPT.tex:367-383`). -/
theorem hessianCubicForm_thermoPotential_basis {D sigma alpha : ℝ} (hDs : 0 < D / sigma)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ thermoParamDomain alpha) (k i j : Fin 2) :
    RiemannianGeometry.hessianCubicForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single k 1) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      match k, i, j with
      | 0, 0, 0 => metricBBB D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1))
      | 0, 0, 1 => metricBBG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1))
      | 0, 1, 0 => metricBBG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1))
      | 0, 1, 1 => metricBGG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1))
      | 1, 0, 0 => metricBBG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1))
      | 1, 0, 1 => metricBGG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1))
      | 1, 1, 0 => metricBGG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1))
      | 1, 1, 1 => metricGGG D sigma alpha (x 0) (Real.exp (-x 1)) (wOfPhi alpha (x 1)) := by
  fin_cases k <;> fin_cases i <;> fin_cases j
  · exact hessianCubicForm_thermoPotential_000 hDs hx
  · exact hessianCubicForm_thermoPotential_001 hDs hx
  · dsimp only
    rw [hessianCubicForm_comm23_thermoPotential hDs hx]
    exact hessianCubicForm_thermoPotential_001 hDs hx
  · exact hessianCubicForm_thermoPotential_011 hDs hx
  · exact hessianCubicForm_thermoPotential_100 hDs hx
  · exact hessianCubicForm_thermoPotential_101 hDs hx
  · dsimp only
    rw [hessianCubicForm_comm23_thermoPotential hDs hx]
    exact hessianCubicForm_thermoPotential_101 hDs hx
  · exact hessianCubicForm_thermoPotential_111 hDs hx

/-- **Main geometric curvature theorem**: the intrinsic Riemannian scalar curvature of
`thermoRiemannianMetric` at `x ∈ thermoParamDomain alpha` equals `alphaThermodynamicCurvature`
evaluated at `(β, z, w₀) = (x 0, exp (-x 1), wOfPhi alpha (x 1))` (`BPT.tex:323-383`). -/
theorem thermoRiemannianMetric_scalarCurvature_eq {D sigma : ℝ} (hDs : 0 < D / sigma)
    (alpha : ℝ) (x : thermoParamDomain alpha) :
    (thermoRiemannianMetric D sigma hDs alpha).scalarCurvature x =
      alphaThermodynamicCurvature D sigma alpha (x.1 0) (Real.exp (-x.1 1))
        (wOfPhi alpha (x.1 1)) := by
  rw [thermoRiemannianMetric,
    RiemannianGeometry.hessianRiemannianMetric2D_scalarCurvature_eq _ _ _ _ x,
    hessianMetricForm_thermoPotential_e0_e0 hDs x.2,
    hessianMetricForm_thermoPotential_e0_e1 hDs x.2,
    hessianMetricForm_thermoPotential_e1_e1 hDs x.2,
    hessianCubicForm_thermoPotential_000 hDs x.2,
    hessianCubicForm_thermoPotential_001 hDs x.2,
    hessianCubicForm_thermoPotential_011 hDs x.2,
    hessianCubicForm_thermoPotential_100 hDs x.2,
    hessianCubicForm_thermoPotential_101 hDs x.2,
    hessianCubicForm_thermoPotential_111 hDs x.2,
    alphaThermodynamicCurvature_def]

/-! ### Flatness of classical Maxwell–Boltzmann thermodynamic geometry -/

/-- Open parameter domain $\{(\beta, \gamma) \in \mathbb{R}^2 : \beta > 0\}$ for the classical
Maxwell–Boltzmann ideal gas (`BPT.tex:276,335`). -/
@[expose] noncomputable def maxwellBoltzmannDomain : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0}
  is_open' := isOpen_Ioi.preimage (EuclideanSpace.proj 0).continuous

@[simp]
theorem mem_maxwellBoltzmannDomain (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ maxwellBoltzmannDomain ↔ 0 < x 0 :=
  Iff.rfl

/-- Classical Maxwell–Boltzmann grand canonical potential $\ln \mathcal{Z}_{\mathrm{MB}}(\beta,
\gamma) = \beta^{-s} e^{-\gamma}$ (with $s = D/\sigma > 0$, $A = 1$) (`BPT.tex:335`). -/
@[expose] noncomputable def maxwellBoltzmannPotential (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ (-s) * Real.exp (-x 1)

theorem maxwellBoltzmannPotential_def (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    maxwellBoltzmannPotential s x = (x 0) ^ (-s) * Real.exp (-x 1) :=
  rfl

/-- Smoothness ($C^\infty$) of `maxwellBoltzmannPotential` on `maxwellBoltzmannDomain`. -/
theorem contDiffOn_maxwellBoltzmannPotential (s : ℝ) :
    ContDiffOn ℝ ∞ (maxwellBoltzmannPotential s) maxwellBoltzmannDomain :=
  ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffOn
    |>.rpow_const_of_ne fun x hx ↦ ((mem_maxwellBoltzmannDomain x).mp hx).ne').mul
    ((-(EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).contDiff.exp
      |>.contDiffOn)

private theorem fderiv_maxwellBoltzmannPotential_e0 (s : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ maxwellBoltzmannDomain) :
    fderiv ℝ (maxwellBoltzmannPotential s) x (EuclideanSpace.single 0 1) =
      -s * (x 0) ^ (-(s + 1)) * Real.exp (-x 1) := by
  have hx0 : 0 < x 0 := (mem_maxwellBoltzmannDomain x).mp hx
  have hd : DifferentiableAt ℝ (maxwellBoltzmannPotential s) x :=
    ((contDiffOn_maxwellBoltzmannPotential s).differentiableOn (by simp)).differentiableAt
      (maxwellBoltzmannDomain.isOpen.mem_nhds hx)
  refine fderiv_apply_e0_eq_of_hasDerivAt hd (g := fun t ↦ t ^ (-s) * Real.exp (-x 1))
    (Filter.Eventually.of_forall fun t ↦ ?_) ?_
  · dsimp only; rw [maxwellBoltzmannPotential_def, slice0_zero, slice0_one]
  · refine (((hasDerivAt_id' (x 0)).rpow_const (p := -s) (Or.inl hx0.ne')).mul_const
      (Real.exp (-x 1))).congr_deriv ?_
    rw [show -s - 1 = -(s + 1) by ring]; ring

private theorem fderiv_maxwellBoltzmannPotential_e1 (s : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ maxwellBoltzmannDomain) :
    fderiv ℝ (maxwellBoltzmannPotential s) x (EuclideanSpace.single 1 1) =
      -(x 0) ^ (-s) * Real.exp (-x 1) := by
  have hd : DifferentiableAt ℝ (maxwellBoltzmannPotential s) x :=
    ((contDiffOn_maxwellBoltzmannPotential s).differentiableOn (by simp)).differentiableAt
      (maxwellBoltzmannDomain.isOpen.mem_nhds hx)
  refine fderiv_apply_e1_eq_of_hasDerivAt hd (g := fun u ↦ (x 0) ^ (-s) * Real.exp (-u))
    (Filter.Eventually.of_forall fun u ↦ ?_) ?_
  · dsimp only; rw [maxwellBoltzmannPotential_def, slice1_zero, slice1_one]
  · exact (((hasDerivAt_neg (x 1)).exp).const_mul ((x 0) ^ (-s))).congr_deriv (by ring)

private theorem differentiableAt_fderiv_apply_open {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))} (hψ : ContDiffOn ℝ ∞ ψ U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (v : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ ψ y v) x :=
  (((hψ.fderiv_of_isOpen (m := ∞) U.isOpen (by simp)).clm_apply
    contDiffOn_const).differentiableOn (by simp)).differentiableAt (U.isOpen.mem_nhds hx)

private theorem hessianMetricForm_maxwellBoltzmann_e0_e0 (s : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ maxwellBoltzmannDomain) :
    RiemannianGeometry.hessianMetricForm (maxwellBoltzmannPotential s) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      s * (s + 1) * (x 0) ^ (-(s + 2)) * Real.exp (-x 1) := by
  have hx0 : 0 < x 0 := (mem_maxwellBoltzmannDomain x).mp hx
  rw [hessianMetricForm_eq_fderiv_apply (contDiffOn_maxwellBoltzmannPotential s) hx]
  refine fderiv_apply_e0_eq_of_hasDerivAt
    (differentiableAt_fderiv_apply_open (contDiffOn_maxwellBoltzmannPotential s) hx _)
    (g := fun t ↦ -s * t ^ (-(s + 1)) * Real.exp (-x 1))
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx0) fun t ht ↦ by
      have hm : slice0 x t ∈ maxwellBoltzmannDomain := by
        rw [mem_maxwellBoltzmannDomain, slice0_zero]; exact mem_Ioi.mp ht
      dsimp only; rw [fderiv_maxwellBoltzmannPotential_e0 s hm, slice0_zero, slice0_one]) ?_
  refine ((((hasDerivAt_id' (x 0)).rpow_const (p := -(s + 1))
    (Or.inl hx0.ne')).const_mul (-s)).mul_const (Real.exp (-x 1))).congr_deriv ?_
  rw [show -(s + 1) - 1 = -(s + 2) by ring]; ring

private theorem hessianMetricForm_maxwellBoltzmann_e0_e1 (s : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ maxwellBoltzmannDomain) :
    RiemannianGeometry.hessianMetricForm (maxwellBoltzmannPotential s) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      s * (x 0) ^ (-(s + 1)) * Real.exp (-x 1) := by
  have hx0 : 0 < x 0 := (mem_maxwellBoltzmannDomain x).mp hx
  rw [hessianMetricForm_eq_fderiv_apply (contDiffOn_maxwellBoltzmannPotential s) hx]
  refine fderiv_apply_e0_eq_of_hasDerivAt
    (differentiableAt_fderiv_apply_open (contDiffOn_maxwellBoltzmannPotential s) hx _)
    (g := fun t ↦ -t ^ (-s) * Real.exp (-x 1))
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx0) fun t ht ↦ by
      have hm : slice0 x t ∈ maxwellBoltzmannDomain := by
        rw [mem_maxwellBoltzmannDomain, slice0_zero]; exact mem_Ioi.mp ht
      dsimp only; rw [fderiv_maxwellBoltzmannPotential_e1 s hm, slice0_zero, slice0_one]) ?_
  refine ((((hasDerivAt_id' (x 0)).rpow_const (p := -s) (Or.inl hx0.ne')).neg).mul_const
    (Real.exp (-x 1))).congr_deriv ?_
  rw [show -s - 1 = -(s + 1) by ring]; ring

private theorem hessianMetricForm_maxwellBoltzmann_e1_e1 (s : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ maxwellBoltzmannDomain) :
    RiemannianGeometry.hessianMetricForm (maxwellBoltzmannPotential s) x
        (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      (x 0) ^ (-s) * Real.exp (-x 1) := by
  rw [hessianMetricForm_eq_fderiv_apply (contDiffOn_maxwellBoltzmannPotential s) hx]
  exact fderiv_apply_e1_eq_of_hasDerivAt
    (differentiableAt_fderiv_apply_open (contDiffOn_maxwellBoltzmannPotential s) hx _)
    (g := fun u ↦ -(x 0) ^ (-s) * Real.exp (-u))
    (Filter.Eventually.of_forall fun u ↦ by
      have hm : slice1 x u ∈ maxwellBoltzmannDomain := by
        rw [mem_maxwellBoltzmannDomain, slice1_zero]; exact (mem_maxwellBoltzmannDomain x).mp hx
      dsimp only; rw [fderiv_maxwellBoltzmannPotential_e1 s hm, slice1_zero, slice1_one])
    ((((hasDerivAt_neg (x 1)).exp).const_mul (-(x 0) ^ (-s))).congr_deriv (by ring))

private theorem maxwellBoltzmann_sylvester_pos {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ maxwellBoltzmannDomain) :
    0 < RiemannianGeometry.hessianMetricForm (maxwellBoltzmannPotential s) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ∧
      0 < RiemannianGeometry.hessianMetricForm (maxwellBoltzmannPotential s) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
        RiemannianGeometry.hessianMetricForm (maxwellBoltzmannPotential s) x
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
        (RiemannianGeometry.hessianMetricForm (maxwellBoltzmannPotential s) x
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) ^ 2 := by
  have hx0 : 0 < x 0 := (mem_maxwellBoltzmannDomain x).mp hx
  rw [hessianMetricForm_maxwellBoltzmann_e0_e0 s hx,
    hessianMetricForm_maxwellBoltzmann_e0_e1 s hx,
    hessianMetricForm_maxwellBoltzmann_e1_e1 s hx]
  refine ⟨mul_pos (mul_pos (mul_pos hs (by linarith)) (Real.rpow_pos_of_pos hx0 _))
    (Real.exp_pos _), ?_⟩
  have hpow : (x 0) ^ (-(s + 2)) * (x 0) ^ (-s) = ((x 0) ^ (-(s + 1))) ^ 2 := by
    rw [← Real.rpow_add hx0, ← Real.rpow_natCast ((x 0) ^ (-(s + 1))) 2, ← Real.rpow_mul hx0.le]
    congr 1; ring
  have hid :
      (s * (s + 1) * (x 0) ^ (-(s + 2)) * Real.exp (-x 1)) * ((x 0) ^ (-s) * Real.exp (-x 1)) -
        (s * (x 0) ^ (-(s + 1)) * Real.exp (-x 1)) ^ 2 =
      s * ((x 0) ^ (-(s + 1))) ^ 2 * (Real.exp (-x 1)) ^ 2 := by
    calc
      _ = s * (s + 1) * ((x 0) ^ (-(s + 2)) * (x 0) ^ (-s)) * (Real.exp (-x 1)) ^ 2 -
          s ^ 2 * ((x 0) ^ (-(s + 1))) ^ 2 * (Real.exp (-x 1)) ^ 2 := by ring
      _ = _ := by rw [hpow]; ring
  rw [hid]
  exact mul_pos (mul_pos hs (sq_pos_of_pos (Real.rpow_pos_of_pos hx0 _)))
    (sq_pos_of_pos (Real.exp_pos _))

/-- The smooth 2D Fisher–Rao Hessian Riemannian metric of the classical Maxwell–Boltzmann ideal
gas on `maxwellBoltzmannDomain` (`BPT.tex:335`). -/
noncomputable def maxwellBoltzmannRiemannianMetric (s : ℝ) (hs : 0 < s) :
    Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : maxwellBoltzmannDomain ↦ TangentSpace (𝓡 2) x) :=
  RiemannianGeometry.hessianRiemannianMetric2D
    maxwellBoltzmannDomain
    (maxwellBoltzmannPotential s)
    (contDiffOn_maxwellBoltzmannPotential s)
    (maxwellBoltzmann_sylvester_pos hs)

private theorem maxwellBoltzmann_hessianCubicForm_e1_eq {s : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ maxwellBoltzmannDomain)
    (v w : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (hev : ∀ {u : ℝ}, slice1 x u ∈ maxwellBoltzmannDomain →
      RiemannianGeometry.hessianMetricForm (maxwellBoltzmannPotential s) (slice1 x u) v w =
        c * Real.exp (-u)) :
    RiemannianGeometry.hessianCubicForm (maxwellBoltzmannPotential s) x
        (EuclideanSpace.single 1 1) v w = -(c * Real.exp (-x 1)) := by
  rw [hessianCubicForm_eq_fderiv_hessianMetricForm (contDiffOn_maxwellBoltzmannPotential s) hx]
  refine fderiv_apply_e1_eq_of_hasDerivAt
    (differentiableAt_hessianMetricForm_open (contDiffOn_maxwellBoltzmannPotential s) hx v w)
    (g := fun u ↦ c * Real.exp (-u))
    (Filter.Eventually.of_forall fun u ↦ hev (by
      rw [mem_maxwellBoltzmannDomain, slice1_zero]; exact (mem_maxwellBoltzmannDomain x).mp hx))
    ((((hasDerivAt_neg (x 1)).exp).const_mul c).congr_deriv (by ring))

/-- Flatness of the classical Maxwell–Boltzmann thermodynamic Riemannian manifold: its scalar
curvature vanishes identically (`BPT.tex:335`). -/
theorem maxwellBoltzmann_scalarCurvature_eq_zero {s : ℝ} (hs : 0 < s)
    (x : maxwellBoltzmannDomain) :
    (maxwellBoltzmannRiemannianMetric s hs).scalarCurvature x = 0 := by
  rw [maxwellBoltzmannRiemannianMetric]
  refine RiemannianGeometry.hessianRiemannianMetric2D_scalarCurvature_eq_zero_of_proportional_row
    maxwellBoltzmannDomain (maxwellBoltzmannPotential s) (contDiffOn_maxwellBoltzmannPotential s)
    (maxwellBoltzmann_sylvester_pos hs) x (-1) ?_
  have h100 := maxwellBoltzmann_hessianCubicForm_e1_eq x.2
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    (s * (s + 1) * (x.1 0) ^ (-(s + 2)))
    (fun hu ↦ by rw [hessianMetricForm_maxwellBoltzmann_e0_e0 s hu, slice1_zero, slice1_one])
  have h101 := maxwellBoltzmann_hessianCubicForm_e1_eq x.2
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    (s * (x.1 0) ^ (-(s + 1)))
    (fun hu ↦ by rw [hessianMetricForm_maxwellBoltzmann_e0_e1 s hu, slice1_zero, slice1_one])
  have h111 := maxwellBoltzmann_hessianCubicForm_e1_eq x.2
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
    ((x.1 0) ^ (-s))
    (fun hu ↦ by rw [hessianMetricForm_maxwellBoltzmann_e1_e1 s hu, slice1_zero, slice1_one])
  rw [h100, h101, h111, hessianMetricForm_maxwellBoltzmann_e0_e0 s x.2,
    hessianMetricForm_maxwellBoltzmann_e0_e1 s x.2,
    hessianMetricForm_maxwellBoltzmann_e1_e1 s x.2]
  simp only [Prod.smul_mk, smul_eq_mul, neg_one_mul]

/-! ### Counterexample to printed 2D scalar curvature prefactor (`BPT.tex:313-315`) -/

/-- Printed expression $R_{1212} / (2 \det g)$ in `BPT.tex:314` (`Eq. (36)`), which omits the
factor of $4$ relative to the exact 2D scalar curvature formula $2 R_{1212} / \det g$ proved in
`RiemannianGeometry.scalarCurvatureOfJet_fin2_eq`. -/
@[expose] noncomputable def paperEq36ScalarCurvature (R1212 detg : ℝ) : ℝ :=
  R1212 / (2 * detg)

/-- Concrete invertible symmetric 2D Hessian coordinate jet with nonzero scalar curvature
($R = 1/2$, $R_{0101} = 1/4$, $\det g = 1$), showing that the printed `BPT.tex:314` formula
`paperEq36ScalarCurvature R0101 g.det = 1 / 8` differs from
`TauCeti.Manifold.scalarCurvatureOfJet g dg ddg = 2 * R0101 / g.det = 1 / 2`. -/
theorem paper_eq36_counterexample :
    let g : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    let dg : Fin 2 → Fin 2 → Fin 2 → ℝ :=
      fun k i j ↦ if k.val + i.val + j.val = 2 then 1 else 0
    let ddg : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ ↦ 0
    let R0101 : ℝ :=
      g 0 0 * TauCeti.Manifold.riemannOfJet g dg ddg 0 1 1 0 +
        g 0 1 * TauCeti.Manifold.riemannOfJet g dg ddg 0 1 1 1
    g.det = 1 ∧
      R0101 = 1 / 4 ∧
      TauCeti.Manifold.scalarCurvatureOfJet g dg ddg = 1 / 2 ∧
      TauCeti.Manifold.scalarCurvatureOfJet g dg ddg = 2 * R0101 / g.det ∧
      paperEq36ScalarCurvature R0101 g.det = 1 / 8 ∧
      paperEq36ScalarCurvature R0101 g.det ≠
        TauCeti.Manifold.scalarCurvatureOfJet g dg ddg := by
  intro g dg ddg R0101
  have hdet_val : g.det = 1 := by
    dsimp [g]
    rw [Matrix.det_fin_two]
    norm_num
  have hdet : g.det ≠ 0 := by rw [hdet_val]; exact one_ne_zero
  have hg : g 0 1 = g 1 0 := rfl
  have hdg₁ : ∀ k i j, dg k i j = dg i k j := fun k i j ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl
  have hdg₂ : ∀ k i j, dg k i j = dg k j i := fun k i j ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl
  have hddg₁ : ∀ m k i j, ddg m k i j = ddg k m i j := fun _ _ _ _ ↦ rfl
  have hddg₂ : ∀ m k i j, ddg m k i j = ddg m i k j := fun _ _ _ _ ↦ rfl
  have hddg₃ : ∀ m k i j, ddg m k i j = ddg m k j i := fun _ _ _ _ ↦ rfl
  have hfin2 : TauCeti.Manifold.scalarCurvatureOfJet g dg ddg = 2 * R0101 / g.det :=
    RiemannianGeometry.scalarCurvatureOfJet_fin2_eq g dg ddg hdet hg hdg₂ hddg₁ hddg₃
  have hjm : TauCeti.Manifold.scalarCurvatureOfJet g dg ddg =
      RiemannianGeometry.janyszekMrugalaFormula
        (g 0 0) (g 0 1) (g 1 1)
        (dg 0 0 0) (dg 0 0 1) (dg 0 1 1)
        (dg 1 0 0) (dg 1 0 1) (dg 1 1 1) :=
    RiemannianGeometry.scalarCurvatureOfJet_fin2_hessian_eq
      g dg ddg hdet hg hdg₁ hdg₂ hddg₁ hddg₂ hddg₃
  have hR_val : TauCeti.Manifold.scalarCurvatureOfJet g dg ddg = 1 / 2 := by
    rw [hjm, RiemannianGeometry.janyszekMrugalaFormula_def]
    dsimp [g, dg]
    norm_num
  have hR0101 : R0101 = 1 / 4 := by
    have h2 : 2 * R0101 = 1 / 2 := by
      rw [← hR_val, hfin2, hdet_val, div_one]
    linarith
  have hpaper : paperEq36ScalarCurvature R0101 g.det = 1 / 8 := by
    rw [paperEq36ScalarCurvature, hR0101, hdet_val]
    norm_num
  refine ⟨hdet_val, hR0101, hR_val, hfin2, hpaper, ?_⟩
  rw [hpaper, hR_val]
  norm_num

/-! ### Unconditional joint non-vacuity witness -/

/-- Unconditional non-degenerate joint witness on `EuclideanSpace ℝ (Fin 2)` with `0 < α < 1`,
exhibiting a valid point in `thermoParamDomain α`, positive-definite Fisher–Rao Hessian metric,
scalar curvature matching `alphaThermodynamicCurvature`, and zero curvature in the classical
Maxwell–Boltzmann limit. -/
theorem thermodynamicGeometry_nonvacuity_witness :
    ∃ (D sigma alpha : ℝ) (hDs : 0 < D / sigma) (x : EuclideanSpace ℝ (Fin 2))
      (hx : x ∈ thermoParamDomain alpha) (hxMB : x ∈ maxwellBoltzmannDomain),
      0 < alpha ∧ alpha < 1 ∧
      0 < RiemannianGeometry.hessianMetricForm (thermoPotential D sigma alpha) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ∧
      (thermoRiemannianMetric D sigma hDs alpha).scalarCurvature ⟨x, hx⟩ =
        alphaThermodynamicCurvature D sigma alpha (x 0) (Real.exp (-x 1))
          (wOfPhi alpha (x 1)) ∧
      (maxwellBoltzmannRiemannianMetric (D / sigma) hDs).scalarCurvature ⟨x, hxMB⟩ = 0 := by
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx0 : x 0 = 1 := by simp [x]
  have hxPhi : inPhiDomain ((1 : ℝ) / 2) (x 1) := Or.inl ⟨by norm_num, by norm_num⟩
  have hx : x ∈ thermoParamDomain ((1 : ℝ) / 2) := ⟨by rw [hx0]; norm_num, hxPhi⟩
  have hxMB : x ∈ maxwellBoltzmannDomain := by rw [mem_maxwellBoltzmannDomain, hx0]; norm_num
  have hDs : 0 < (3 : ℝ) / 2 := by norm_num
  exact ⟨3, 2, 1 / 2, hDs, x, hx, hxMB, by norm_num, by norm_num,
    (thermoMetric_sylvester_pos hDs (1 / 2) x hx).1,
    thermoRiemannianMetric_scalarCurvature_eq hDs (1 / 2) ⟨x, hx⟩,
    maxwellBoltzmann_scalarCurvature_eq_zero hDs ⟨x, hxMB⟩⟩

end Papers.arxiv_2511_02546
