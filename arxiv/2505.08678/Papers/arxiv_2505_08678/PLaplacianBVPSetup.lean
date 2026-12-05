module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Critical point
   localization and multiplicity results in Banach spaces via Nehari manifold technique",
   arXiv:2505.08678, https://arxiv.org/abs/2505.08678, DOI:
   https://doi.org/10.1007/s00030-025-01185-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone
public import PaperLib.Analysis.IntegralEquation.HammersteinCollocation.Operators
public import Papers.arxiv_2505_08678.DualityMapping
public import Papers.arxiv_2505_08678.NehariCone
public import Papers.arxiv_2505_08678.OneDimSobolev
public import Papers.arxiv_2505_08678.OneDimPLaplacian
public import Papers.arxiv_2505_08678.OneDimHarnack

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor
import PaperLib.Analysis.NormedSpace.KadecKlee
import PaperLib.Analysis.NormedSpace.Smoothness

/-!
# Section 4 Setup for the One-Dimensional `p`-Laplacian Dirichlet Problem

This module formalizes the variational formulation, Nemytskii operator, fixed-point operator
$J^{-1} N_f$, energetic Harnack cone $K$, and conditions `(h1)`, `(h2)`, `(h2')` for Section 4 of
Radu Precup and Andrei Stan, *"Critical point localization and multiplicity results in Banach
spaces via Nehari manifold technique"* (`arXiv:2505.08678`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2505.08678».nemytskiiRep`,
  `Papers.«arxiv-2505.08678».bvpDualNemytskii`:
  continuous Nemytskii operator $N_f(u) = f \circ u$ into $C[0, 1]$ and $W_0^{-1,p'}(0, 1)$.
* `Papers.«arxiv-2505.08678».IsWeakBVPSol`: weak solution predicate $J(u) = N_f(u)$ for
  `\eqref{pa}`.
* `Papers.«arxiv-2505.08678».primitiveF`, `Papers.«arxiv-2505.08678».bvpEnergy`,
  `Papers.«arxiv-2505.08678».hasFDerivAt_bvpEnergy`, `Papers.«arxiv-2505.08678».contDiff_bvpEnergy`:
  primitive $F(\xi) = \int_0^\xi f(s)\,ds$ and `C^1` energy functional $E$.
* `Papers.«arxiv-2505.08678».bvpSolutionOp`: fixed-point operator $T = J^{-1} N_f$, identified
  with `nehariFixedPointOp` of `bvpEnergy`.
* `Papers.«arxiv-2505.08678».harnackPhi`, `Papers.«arxiv-2505.08678».harnackPhiIntegral`,
  `Papers.«arxiv-2505.08678».harnackPhiSqIntegral`, `Papers.«arxiv-2505.08678».bvpCone`:
  weight $\phi(t) = t (1 - 2t)^{1/(p-1)}$, integrals $\Phi, \Psi$, and proper closed convex cone
  $K \subseteq D_0^{1,p}(0, 1)$ with nondegenerate witness `tentD1p0`.
* `Papers.«arxiv-2505.08678».HypH1BVP`, `Papers.«arxiv-2505.08678».HypH2BVP`,
  `Papers.«arxiv-2505.08678».HypH2PrimeBVP`: hypotheses `(h1)`, `(h2)`, and `(h2')`.
* `Papers.«arxiv-2505.08678».nonvacuity_pLaplacianBVPSetup`: explicit non-vacuity witness at
  `p = 3/2`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2505.08678`, lines
  566–671, 904–915).

-/

public section

noncomputable section

namespace Papers.arxiv_2505_08678

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Topology

/-! ### Nemytskii operator, weak solutions, and fixed-point operator -/

section NemytskiiAndWeakSol

local instance instIsFiniteMeasureUnitIntervalBVPSetup :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

private lemma one_lt_toReal_bvp {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) : 1 < p.toReal := by
  simpa using ENNReal.toReal_strict_mono hp_top hp

/-- Normalization function `φ(t) = t ^ (p.toReal - 1)` for the 1D `p`-Laplacian (`1 < p < ∞`). -/
theorem d1p0_isNormalizationFn {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    IsNormalizationFn (fun t : ℝ ↦ t ^ (p.toReal - 1)) :=
  IsNormalizationFn.rpow_sub_one (one_lt_toReal_bvp hp hp_top)

/-- Single-valuedness of `dualitySetPhi (· ^ (p.toReal - 1))` on `D_0^{1,p}(0, 1)`. -/
theorem d1p0_dualitySetPhi_subsingleton {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (x : TauCeti.D1p0 volume unitIntervalOpen p) :
    (dualitySetPhi (fun t : ℝ ↦ t ^ (p.toReal - 1)) x).Subsingleton :=
  (isSmoothNorm_iff_forall_dualitySetPhi_subsingleton
    (d1p0_isNormalizationFn hp hp_top)).mp (isSmoothNorm_d1p0 hp hp_top) x

/-- Continuous Nemytskii superposition map `u ↦ (t ↦ f (u t))` from `D_0^{1,p}(0, 1)` into
`C[0, 1]`. -/
def nemytskiiRep {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℝ} (hf : Continuous f)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  IntegralEquation.nemytskiiMap hf (d1p0RepL p u)

/-- Definitional formula for `nemytskiiRep`. -/
theorem nemytskiiRep_def {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℝ} (hf : Continuous f)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    nemytskiiRep hf u = IntegralEquation.nemytskiiMap hf (d1p0RepL p u) := by
  rfl

/-- Pointwise evaluation formula for `nemytskiiRep`. -/
theorem nemytskiiRep_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℝ} (hf : Continuous f)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) (t : Set.Icc (0 : ℝ) 1) :
    nemytskiiRep hf u t = f (d1p0RepL p u t) := by
  rfl

/-- Continuity of `nemytskiiRep hf : D_0^{1,p}(0, 1) → C[0, 1]`. -/
theorem continuous_nemytskiiRep {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (nemytskiiRep (p := p) hf) :=
  (IntegralEquation.continuous_nemytskiiMap hf).comp (d1p0RepL p).continuous

/-- Nemytskii dual operator `N_f : D_0^{1,p}(0, 1) → StrongDual ℝ (D_0^{1,p}(0, 1))`
representing `v ↦ ∫_0^1 f(u(t)) v(t) dt`. -/
def bvpDualNemytskii (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℝ → ℝ} (hf : Continuous f)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    StrongDual ℝ (TauCeti.D1p0 volume unitIntervalOpen p) :=
  cIccToDualD1p0 p (nemytskiiRep hf u)

/-- Definitional formula for `bvpDualNemytskii`. -/
theorem bvpDualNemytskii_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℝ → ℝ} (hf : Continuous f)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    bvpDualNemytskii p hf u = cIccToDualD1p0 p (nemytskiiRep hf u) := by
  rfl

/-- Evaluation formula for `bvpDualNemytskii` as an integral over `(0, 1)`. -/
theorem bvpDualNemytskii_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℝ} (hf : Continuous f)
    (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    bvpDualNemytskii p hf u v =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        f (d1p0RepL p u (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) := by
  rw [bvpDualNemytskii_def, cIccToDualD1p0_apply]
  rfl

/-- Evaluation formula for `bvpDualNemytskii` as an interval integral on `[0, 1]`. -/
theorem bvpDualNemytskii_apply_eq_intervalIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℝ}
    (hf : Continuous f) (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    bvpDualNemytskii p hf u v =
      ∫ t in (0 : ℝ)..1,
        f (d1p0RepL p u (Set.projIcc 0 1 zero_le_one t)) *
          d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) := by
  rw [bvpDualNemytskii_apply, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Continuity of `bvpDualNemytskii p hf` from `D_0^{1,p}(0, 1)` to its strong dual. -/
theorem continuous_bvpDualNemytskii (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (bvpDualNemytskii p hf) :=
  (cIccToDualD1p0 p).continuous.comp (continuous_nemytskiiRep hf)

/-- Weak solution predicate for the 1D Dirichlet `p`-Laplacian problem `\eqref{pa}`:
`-(|u'|^{p-2} u')' = f(u)` in `(0, 1)`, `u(0) = u(1) = 0`. -/
def IsWeakBVPSol {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {f : ℝ → ℝ}
    (hf : Continuous f) (u : TauCeti.D1p0 volume unitIntervalOpen p) : Prop :=
  pLaplacianDual p hp hp_top u = bvpDualNemytskii p hf u

/-- Definitional formula for `IsWeakBVPSol`. -/
theorem isWeakBVPSol_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {f : ℝ → ℝ}
    (hf : Continuous f) (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    IsWeakBVPSol hp hp_top hf u = (pLaplacianDual p hp hp_top u = bvpDualNemytskii p hf u) := by
  rfl

/-- Equivalence characterizing `IsWeakBVPSol`. -/
theorem isWeakBVPSol_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {f : ℝ → ℝ}
    (hf : Continuous f) {u : TauCeti.D1p0 volume unitIntervalOpen p} :
    IsWeakBVPSol hp hp_top hf u ↔ pLaplacianDual p hp hp_top u = bvpDualNemytskii p hf u :=
  Iff.rfl

/-- Weak integral test-function characterization of `IsWeakBVPSol`. -/
theorem isWeakBVPSol_iff_forall_intervalIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {f : ℝ → ℝ} (hf : Continuous f)
    {u : TauCeti.D1p0 volume unitIntervalOpen p} :
    IsWeakBVPSol hp hp_top hf u ↔
      ∀ v : TauCeti.D1p0 volume unitIntervalOpen p,
        ∫ t in (0 : ℝ)..1,
            |(u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t| ^ (p.toReal - 2) *
              (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t *
              (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t =
          ∫ t in (0 : ℝ)..1,
            f (d1p0RepL p u (Set.projIcc 0 1 zero_le_one t)) *
              d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) := by
  rw [isWeakBVPSol_iff]
  constructor
  · intro h v
    have hv := DFunLike.congr_fun h v
    rwa [pLaplacianDual_apply_eq_intervalIntegral,
      bvpDualNemytskii_apply_eq_intervalIntegral] at hv
  · intro h
    ext v
    rw [pLaplacianDual_apply_eq_intervalIntegral, bvpDualNemytskii_apply_eq_intervalIntegral]
    exact h v

/-- Fixed-point operator `T = J⁻¹ N_f : D_0^{1,p}(0, 1) → D_0^{1,p}(0, 1)` for `\eqref{pa}`. -/
def bvpSolutionOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {f : ℝ → ℝ}
    (hf : Continuous f) (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    TauCeti.D1p0 volume unitIntervalOpen p :=
  @dualityInvPhi (TauCeti.D1p0 volume unitIntervalOpen p) _ _
    (fun t : ℝ ↦ t ^ (p.toReal - 1)) (d1p0_isNormalizationFn hp hp_top)
    (surjective_inclusionInDoubleDual_d1p0 hp hp_top)
    (uniformConvexSpace_d1p0 hp hp_top).toIsLocallyUniformlyConvex
    (d1p0_dualitySetPhi_subsingleton hp hp_top) (bvpDualNemytskii p hf u)

/-- Definitional formula for `bvpSolutionOp`. -/
theorem bvpSolutionOp_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) {f : ℝ → ℝ}
    (hf : Continuous f) (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    bvpSolutionOp hp hp_top hf u =
      @dualityInvPhi (TauCeti.D1p0 volume unitIntervalOpen p) _ _
        (fun t : ℝ ↦ t ^ (p.toReal - 1)) (d1p0_isNormalizationFn hp hp_top)
        (surjective_inclusionInDoubleDual_d1p0 hp hp_top)
        (uniformConvexSpace_d1p0 hp hp_top).toIsLocallyUniformlyConvex
        (d1p0_dualitySetPhi_subsingleton hp hp_top) (bvpDualNemytskii p hf u) := by
  rfl

/-- Applying `pLaplacianDual` to `bvpSolutionOp` recovers `bvpDualNemytskii`. -/
theorem pLaplacianDual_bvpSolutionOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf : Continuous f) (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    pLaplacianDual p hp hp_top (bvpSolutionOp hp hp_top hf u) = bvpDualNemytskii p hf u := by
  let : UniformConvexSpace (TauCeti.D1p0 volume unitIntervalOpen p) :=
    uniformConvexSpace_d1p0 hp hp_top
  exact pLaplacianDual_dualityInvPhi hp hp_top (surjective_inclusionInDoubleDual_d1p0 hp hp_top)
    (d1p0_dualitySetPhi_subsingleton hp hp_top) (bvpDualNemytskii p hf u)

/-- Fixed points of `bvpSolutionOp` are precisely weak solutions of `\eqref{pa}`. -/
theorem bvpSolutionOp_fixed_iff_isWeakBVPSol {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {f : ℝ → ℝ} (hf : Continuous f)
    {u : TauCeti.D1p0 volume unitIntervalOpen p} :
    bvpSolutionOp hp hp_top hf u = u ↔ IsWeakBVPSol hp hp_top hf u := by
  let : UniformConvexSpace (TauCeti.D1p0 volume unitIntervalOpen p) :=
    uniformConvexSpace_d1p0 hp hp_top
  rw [isWeakBVPSol_iff, bvpSolutionOp_def,
    @dualityInvPhi_eq_iff_eq_dualityMapPhi _ _ _ (fun t : ℝ ↦ t ^ (p.toReal - 1))
      (d1p0_isNormalizationFn hp hp_top) (surjective_inclusionInDoubleDual_d1p0 hp hp_top)
      inferInstance (d1p0_dualitySetPhi_subsingleton hp hp_top),
    ← pLaplacianDual_eq_dualityMapPhi hp hp_top u, eq_comm]

end NemytskiiAndWeakSol

/-! ### Energy functional `E`, `C^1` regularity, and identification with `nehariFixedPointOp` -/

section EnergyFunctional

local instance instIsFiniteMeasureUnitIntervalEnergy :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

/-- Primitive `F(ξ) = ∫_0^ξ f(s) ds` of the nonlinearity `f`. -/
def primitiveF (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ξ, f s

/-- Definitional formula for `primitiveF`. -/
theorem primitiveF_def (f : ℝ → ℝ) (ξ : ℝ) :
    primitiveF f ξ = ∫ s in (0 : ℝ)..ξ, f s := by
  rfl

/-- Fundamental theorem of calculus for `primitiveF` when `f` is continuous. -/
theorem hasDerivAt_primitiveF {f : ℝ → ℝ} (hf : Continuous f) (ξ : ℝ) :
    HasDerivAt (primitiveF f) (f ξ) ξ :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 ξ)
    (hf.stronglyMeasurableAtFilter volume (𝓝 ξ)) hf.continuousAt

/-- Continuity of `primitiveF` when `f` is continuous. -/
theorem continuous_primitiveF {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (primitiveF f) :=
  continuous_iff_continuousAt.mpr fun ξ ↦ (hasDerivAt_primitiveF hf ξ).continuousAt

/-- Potential energy term `u ↦ ∫_0^1 F(u(t)) dt` on `D_0^{1,p}(0, 1)`. -/
def bvpPotential (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℝ → ℝ)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) : ℝ :=
  ∫ t in (0 : ℝ)..1, primitiveF f (d1p0RepL p u (Set.projIcc 0 1 zero_le_one t))

/-- Definitional formula for `bvpPotential`. -/
theorem bvpPotential_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℝ → ℝ)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    bvpPotential p f u =
      ∫ t in (0 : ℝ)..1, primitiveF f (d1p0RepL p u (Set.projIcc 0 1 zero_le_one t)) := by
  rfl

/-- Energy functional `E(u) = (1 / p) |u|_{1,p}^p - ∫_0^1 F(u(t)) dt` of `\eqref{pa}`. -/
def bvpEnergy (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℝ → ℝ)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) : ℝ :=
  ‖u‖ ^ p.toReal / p.toReal - bvpPotential p f u

/-- Definitional formula for `bvpEnergy`. -/
theorem bvpEnergy_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℝ → ℝ)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    bvpEnergy p f u = ‖u‖ ^ p.toReal / p.toReal - bvpPotential p f u := by
  rfl

private def cIccPotential (f : ℝ → ℝ) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..1, primitiveF f (g (Set.projIcc 0 1 zero_le_one t))

private def cIccPairingCLM_real (w : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ t in (0 : ℝ)..1,
        w (Set.projIcc 0 1 zero_le_one t) * h (Set.projIcc 0 1 zero_le_one t)
      map_add' := fun h₁ h₂ ↦ by
        have hi₁ : IntervalIntegrable
            (fun t ↦ w (Set.projIcc 0 1 zero_le_one t) * h₁ (Set.projIcc 0 1 zero_le_one t))
            volume 0 1 :=
          ((w.continuous.comp continuous_projIcc).mul
            (h₁.continuous.comp continuous_projIcc)).intervalIntegrable 0 1 (μ := volume)
        have hi₂ : IntervalIntegrable
            (fun t ↦ w (Set.projIcc 0 1 zero_le_one t) * h₂ (Set.projIcc 0 1 zero_le_one t))
            volume 0 1 :=
          ((w.continuous.comp continuous_projIcc).mul
            (h₂.continuous.comp continuous_projIcc)).intervalIntegrable 0 1 (μ := volume)
        simp_rw [ContinuousMap.add_apply, mul_add]
        exact intervalIntegral.integral_add hi₁ hi₂
      map_smul' := fun c h ↦ by
        simp_rw [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (w _), RingHom.id_apply]
        exact intervalIntegral.integral_const_mul c _ }
    ‖w‖ fun h ↦ by
      have hi : IntervalIntegrable
          (fun t ↦ ‖w (Set.projIcc 0 1 zero_le_one t) * h (Set.projIcc 0 1 zero_le_one t)‖)
          volume 0 1 :=
        (((w.continuous.comp continuous_projIcc).mul
          (h.continuous.comp continuous_projIcc)).norm).intervalIntegrable 0 1 (μ := volume)
      have hle : ∫ t in (0 : ℝ)..1,
            ‖w (Set.projIcc 0 1 zero_le_one t) * h (Set.projIcc 0 1 zero_le_one t)‖ ≤
          ∫ _ in (0 : ℝ)..1, ‖w‖ * ‖h‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one hi
          (continuous_const.intervalIntegrable 0 1 (μ := volume)) fun t _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (w.norm_coe_le_norm _) (h.norm_coe_le_norm _) (norm_nonneg _)
          (norm_nonneg w)
      have hconst : ∫ _ in (0 : ℝ)..1, ‖w‖ * ‖h‖ = ‖w‖ * ‖h‖ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        (hle.trans_eq hconst)

private lemma hasFDerivAt_cIccPotential {f : ℝ → ℝ} (hf : Continuous f)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    HasFDerivAt (cIccPotential f)
      (cIccPairingCLM_real (IntegralEquation.nemytskiiMap hf g)) g := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := ‖g‖ + 1
  have huc : UniformContinuousOn f (Set.Icc (-M) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  let η : ℝ := min 1 δ
  have hη_pos : 0 < η := lt_min zero_lt_one hδ_pos
  filter_upwards [Metric.ball_mem_nhds (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) hη_pos] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 : ‖h‖ < 1 := hh.trans_le (min_le_left _ _)
  have hhδ : ‖h‖ < δ := hh.trans_le (min_le_right _ _)
  have hg_mem : ∀ s : Set.Icc (0 : ℝ) 1, g s ∈ Set.Icc (-M) M := fun s ↦ by
    have hs := (Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm s)
    exact abs_le.mp (hs.trans (by linarith [norm_nonneg g]))
  have hgh_mem : ∀ s : Set.Icc (0 : ℝ) 1, (g + h) s ∈ Set.Icc (-M) M := fun s ↦ by
    have h1 := (Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm s)
    have h2 := (Real.norm_eq_abs _).symm.trans_le (h.norm_coe_le_norm s)
    have htri : |g s + h s| ≤ |g s| + |h s| := abs_add_le _ _
    exact abs_le.mp (htri.trans (by linarith))
  have hpt : ∀ t : ℝ,
      |primitiveF f ((g + h) (Set.projIcc 0 1 zero_le_one t)) -
          primitiveF f (g (Set.projIcc 0 1 zero_le_one t)) -
          f (g (Set.projIcc 0 1 zero_le_one t)) * h (Set.projIcc 0 1 zero_le_one t)| ≤
        ε * ‖h‖ := by
    intro t
    let s : Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one t
    let a : ℝ := g s
    let b : ℝ := g s + h s
    have hhs_le : |h s| ≤ ‖h‖ := (Real.norm_eq_abs _).symm.trans_le (h.norm_coe_le_norm s)
    rcases lt_trichotomy a b with hab | hab | hba
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (primitiveF f) f hab
        (fun x _ ↦ (hasDerivAt_primitiveF hf x).continuousAt.continuousWithinAt)
        fun x _ ↦ hasDerivAt_primitiveF hf x
      have hba_eq : b - a = h s := by dsimp only [a, b]; ring
      have hdiff_eq : primitiveF f b - primitiveF f a = f c * h s := by
        rw [hc_eq, hba_eq, div_mul_cancel₀ _ (by linarith)]
      have hc_icc : c ∈ Set.Icc (-M) M :=
        ⟨(hg_mem s).1.trans hc_mem.1.le, hc_mem.2.le.trans (hgh_mem s).2⟩
      have hca : dist c a < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
        have h1 : c - a ≤ b - a := by linarith [hc_mem.2]
        rw [hba_eq] at h1
        exact (h1.trans (le_abs_self (h s))).trans_lt (hhs_le.trans_lt hhδ)
      have hf_lt : |f c - f a| < ε := by
        simpa [Real.dist_eq] using hδ c hc_icc a (hg_mem s) hca
      change |primitiveF f b - primitiveF f a - f a * h s| ≤ ε * ‖h‖
      rw [hdiff_eq, ← sub_mul, abs_mul]
      exact mul_le_mul hf_lt.le hhs_le (abs_nonneg _) hε.le
    · have hs0 : h s = 0 := by dsimp only [a, b] at hab; linarith
      change |primitiveF f b - primitiveF f a - f a * h s| ≤ ε * ‖h‖
      rw [← hab, hs0, sub_self, mul_zero, sub_zero, abs_zero]
      exact mul_nonneg hε.le (norm_nonneg h)
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (primitiveF f) f hba
        (fun x _ ↦ (hasDerivAt_primitiveF hf x).continuousAt.continuousWithinAt)
        fun x _ ↦ hasDerivAt_primitiveF hf x
      have hab_eq : a - b = -h s := by dsimp only [a, b]; ring
      have hdiff_eq : primitiveF f b - primitiveF f a = f c * h s := by
        have h1 : primitiveF f a - primitiveF f b = f c * (a - b) := by
          rw [hc_eq, div_mul_cancel₀ _ (by linarith)]
        rw [hab_eq] at h1
        linarith
      have hc_icc : c ∈ Set.Icc (-M) M :=
        ⟨(hgh_mem s).1.trans hc_mem.1.le, hc_mem.2.le.trans (hg_mem s).2⟩
      have hca : dist c a < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hc_mem.2)]
        have h1 : a - c ≤ a - b := by linarith [hc_mem.1]
        rw [hab_eq] at h1
        exact (h1.trans (neg_le_abs (h s))).trans_lt (hhs_le.trans_lt hhδ)
      have hf_lt : |f c - f a| < ε := by
        simpa [Real.dist_eq] using hδ c hc_icc a (hg_mem s) hca
      change |primitiveF f b - primitiveF f a - f a * h s| ≤ ε * ‖h‖
      rw [hdiff_eq, ← sub_mul, abs_mul]
      exact mul_le_mul hf_lt.le hhs_le (abs_nonneg _) hε.le
  have hF_cont : Continuous (primitiveF f) := continuous_primitiveF hf
  have hint_gh : IntervalIntegrable
      (fun t ↦ primitiveF f ((g + h) (Set.projIcc 0 1 zero_le_one t))) volume 0 1 :=
    (hF_cont.comp ((g + h).continuous.comp continuous_projIcc)).intervalIntegrable 0 1 (μ := volume)
  have hint_g : IntervalIntegrable
      (fun t ↦ primitiveF f (g (Set.projIcc 0 1 zero_le_one t))) volume 0 1 :=
    (hF_cont.comp (g.continuous.comp continuous_projIcc)).intervalIntegrable 0 1 (μ := volume)
  have hint_lin : IntervalIntegrable
      (fun t ↦ f (g (Set.projIcc 0 1 zero_le_one t)) * h (Set.projIcc 0 1 zero_le_one t))
      volume 0 1 :=
    ((hf.comp (g.continuous.comp continuous_projIcc)).mul
      (h.continuous.comp continuous_projIcc)).intervalIntegrable 0 1 (μ := volume)
  have hsub_eq : cIccPotential f (g + h) - cIccPotential f g -
      cIccPairingCLM_real (IntegralEquation.nemytskiiMap hf g) h =
      ∫ t in (0 : ℝ)..1,
        (primitiveF f ((g + h) (Set.projIcc 0 1 zero_le_one t)) -
          primitiveF f (g (Set.projIcc 0 1 zero_le_one t)) -
          f (g (Set.projIcc 0 1 zero_le_one t)) * h (Set.projIcc 0 1 zero_le_one t)) := by
    dsimp only [cIccPotential, cIccPairingCLM_real]
    change (∫ t in (0 : ℝ)..1, primitiveF f ((g + h) (Set.projIcc 0 1 zero_le_one t))) -
        (∫ t in (0 : ℝ)..1, primitiveF f (g (Set.projIcc 0 1 zero_le_one t))) -
        (∫ t in (0 : ℝ)..1,
          f (g (Set.projIcc 0 1 zero_le_one t)) * h (Set.projIcc 0 1 zero_le_one t)) = _
    rw [← intervalIntegral.integral_sub hint_gh hint_g,
      ← intervalIntegral.integral_sub (hint_gh.sub hint_g) hint_lin]
  rw [hsub_eq, Real.norm_eq_abs]
  have habs_int : IntervalIntegrable (fun t ↦
      |primitiveF f ((g + h) (Set.projIcc 0 1 zero_le_one t)) -
        primitiveF f (g (Set.projIcc 0 1 zero_le_one t)) -
        f (g (Set.projIcc 0 1 zero_le_one t)) * h (Set.projIcc 0 1 zero_le_one t)|)
      volume 0 1 :=
    ((hint_gh.sub hint_g).sub hint_lin).abs
  calc
    |∫ t in (0 : ℝ)..1,
        (primitiveF f ((g + h) (Set.projIcc 0 1 zero_le_one t)) -
          primitiveF f (g (Set.projIcc 0 1 zero_le_one t)) -
          f (g (Set.projIcc 0 1 zero_le_one t)) * h (Set.projIcc 0 1 zero_le_one t))|
        ≤ ∫ t in (0 : ℝ)..1,
            |primitiveF f ((g + h) (Set.projIcc 0 1 zero_le_one t)) -
              primitiveF f (g (Set.projIcc 0 1 zero_le_one t)) -
              f (g (Set.projIcc 0 1 zero_le_one t)) * h (Set.projIcc 0 1 zero_le_one t)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, ε * ‖h‖ :=
          intervalIntegral.integral_mono_on zero_le_one habs_int
            (continuous_const.intervalIntegrable 0 1 (μ := volume)) fun t _ ↦ hpt t
    _ = ε * ‖h‖ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]

/-- Fréchet derivative of the potential term `bvpPotential p f` equals `bvpDualNemytskii p hf u`,
under standard Lean axioms. -/
theorem hasFDerivAt_bvpPotential {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℝ} (hf : Continuous f)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    HasFDerivAt (bvpPotential p f) (bvpDualNemytskii p hf u) u := by
  have hcomp := (hasFDerivAt_cIccPotential hf (d1p0RepL p u)).comp u (d1p0RepL p).hasFDerivAt
  have hfun : cIccPotential f ∘ d1p0RepL p = bvpPotential p f := rfl
  have hlin : (cIccPairingCLM_real (IntegralEquation.nemytskiiMap hf (d1p0RepL p u))).comp
      (d1p0RepL p) = bvpDualNemytskii p hf u := by
    ext v
    change (∫ t in (0 : ℝ)..1, f (d1p0RepL p u (Set.projIcc 0 1 zero_le_one t)) *
        d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)) = bvpDualNemytskii p hf u v
    rw [bvpDualNemytskii_apply_eq_intervalIntegral hf]
  rwa [hfun, hlin] at hcomp

/-- Fréchet derivative of the BVP energy `bvpEnergy p f` at `u` equals
`pLaplacianDual p hp hp_top u - bvpDualNemytskii p hf u`, under standard Lean axioms. -/
theorem hasFDerivAt_bvpEnergy {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf : Continuous f) (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    HasFDerivAt (bvpEnergy p f) (pLaplacianDual p hp hp_top u - bvpDualNemytskii p hf u) u :=
  (hasFDerivAt_norm_rpow_div_d1p0 hp hp_top u).sub (hasFDerivAt_bvpPotential hf u)

/-- Formula `fderiv ℝ (bvpEnergy p f) u = pLaplacianDual p hp hp_top u - bvpDualNemytskii p hf u`.
-/
theorem fderiv_bvpEnergy {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf : Continuous f) (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    fderiv ℝ (bvpEnergy p f) u = pLaplacianDual p hp hp_top u - bvpDualNemytskii p hf u :=
  (hasFDerivAt_bvpEnergy hp hp_top hf u).fderiv

/-- Continuous Fréchet differentiability (`ContDiff ℝ 1`) of `bvpEnergy p f` on `D_0^{1,p}(0, 1)`
for `1 < p < ∞`, under standard Lean axioms. -/
theorem contDiff_bvpEnergy {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ 1 (bvpEnergy p f) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun u ↦ pLaplacianDual p hp hp_top u - bvpDualNemytskii p hf u,
      (continuous_pLaplacianDual hp hp_top).sub (continuous_bvpDualNemytskii p hf),
      hasFDerivAt_bvpEnergy hp hp_top hf⟩

/-- Equivalence between weak solutions of `\eqref{pa}` and critical points of `bvpEnergy p f`. -/
theorem isWeakBVPSol_iff_fderiv_bvpEnergy_eq_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {f : ℝ → ℝ} (hf : Continuous f)
    {u : TauCeti.D1p0 volume unitIntervalOpen p} :
    IsWeakBVPSol hp hp_top hf u ↔ fderiv ℝ (bvpEnergy p f) u = 0 := by
  rw [isWeakBVPSol_iff, fderiv_bvpEnergy hp hp_top hf, sub_eq_zero]

/-- Identification of the Nehari dual operator `nehariDualOp ... (bvpEnergy p f)` with
`bvpDualNemytskii p hf`. -/
theorem nehariDualOp_bvpEnergy_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf : Continuous f) (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    nehariDualOp (fun t : ℝ ↦ t ^ (p.toReal - 1)) (d1p0_isNormalizationFn hp hp_top)
        (bvpEnergy p f) u =
      bvpDualNemytskii p hf u := by
  rw [nehariDualOp_def, ← pLaplacianDual_eq_dualityMapPhi hp hp_top u,
    fderiv_bvpEnergy hp hp_top hf u]
  abel

/-- Identification of `bvpSolutionOp` with `nehariFixedPointOp` of `bvpEnergy p f`. -/
theorem bvpSolutionOp_eq_nehariFixedPointOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {f : ℝ → ℝ} (hf : Continuous f) :
    bvpSolutionOp hp hp_top hf =
      @nehariFixedPointOp (TauCeti.D1p0 volume unitIntervalOpen p) _ _
        (fun t : ℝ ↦ t ^ (p.toReal - 1)) (d1p0_isNormalizationFn hp hp_top)
        (surjective_inclusionInDoubleDual_d1p0 hp hp_top)
        (uniformConvexSpace_d1p0 hp hp_top).toIsLocallyUniformlyConvex
        (d1p0_dualitySetPhi_subsingleton hp hp_top) (bvpEnergy p f) := by
  funext u
  rw [bvpSolutionOp_def,
    @nehariFixedPointOp_def (TauCeti.D1p0 volume unitIntervalOpen p) _ _
      (fun t : ℝ ↦ t ^ (p.toReal - 1)) (d1p0_isNormalizationFn hp hp_top)
      (surjective_inclusionInDoubleDual_d1p0 hp hp_top)
      (uniformConvexSpace_d1p0 hp hp_top).toIsLocallyUniformlyConvex
      (d1p0_dualitySetPhi_subsingleton hp hp_top) (bvpEnergy p f) u,
    nehariDualOp_bvpEnergy_eq hp hp_top hf u]

end EnergyFunctional

/-! ### Energetic Harnack cone `K`, integrals `Φ` and `Ψ`, and conditions `(h1)`, `(h2)`, `(h2')` -/

section ConeAndHypotheses

local instance instIsFiniteMeasureUnitIntervalCone :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

/-- Energetic Harnack weight `ϕ(t) = t (1 - 2t)^{1/(p-1)}`. -/
def harnackPhi (p : ℝ≥0∞) (t : ℝ) : ℝ :=
  t * (1 - 2 * t) ^ (1 / (p.toReal - 1))

/-- Definitional formula for `harnackPhi`. -/
theorem harnackPhi_def (p : ℝ≥0∞) (t : ℝ) :
    harnackPhi p t = t * (1 - 2 * t) ^ (1 / (p.toReal - 1)) := by
  rfl

/-- `harnackPhi p t ≥ 0` on `[0, 1/2]`. -/
theorem harnackPhi_nonneg_of_mem_Icc (p : ℝ≥0∞) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 ≤ harnackPhi p t :=
  mul_nonneg ht.1 (Real.rpow_nonneg (by linarith [ht.2]) _)

/-- `harnackPhi p t > 0` on `(0, 1/2)`. -/
theorem harnackPhi_pos_of_mem_Ioo (p : ℝ≥0∞) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < harnackPhi p t :=
  mul_pos ht.1 (Real.rpow_pos_of_pos (by linarith [ht.2]) _)

/-- Upper bound `harnackPhi p t ≤ t` on `[0, 1/2]` for `1 < p < ∞`. -/
theorem harnackPhi_le_self {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) : harnackPhi p t ≤ t := by
  have hp_gt : 1 < p.toReal := one_lt_toReal_bvp hp hp_top
  have hexp : 0 < 1 / (p.toReal - 1) := one_div_pos.mpr (sub_pos.mpr hp_gt)
  have hpow : (1 - 2 * t) ^ (1 / (p.toReal - 1)) ≤ 1 :=
    Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) hexp.le
  calc
    harnackPhi p t = t * (1 - 2 * t) ^ (1 / (p.toReal - 1)) := rfl
    _ ≤ t * 1 := mul_le_mul_of_nonneg_left hpow ht.1
    _ = t := mul_one t

/-- Strict upper bound `harnackPhi p t < 1/2` on `(0, 1/2)` for `1 < p < ∞`. -/
theorem harnackPhi_lt_half {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) : harnackPhi p t < 1 / 2 :=
  (harnackPhi_le_self hp hp_top ⟨ht.1.le, ht.2.le⟩).trans_lt ht.2

/-- Continuity of `harnackPhi p` on `ℝ` for `1 < p < ∞`. -/
theorem continuous_harnackPhi {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    Continuous (harnackPhi p) := by
  have hp_gt : 1 < p.toReal := one_lt_toReal_bvp hp hp_top
  have hexp : 0 ≤ 1 / (p.toReal - 1) := (one_div_pos.mpr (sub_pos.mpr hp_gt)).le
  exact continuous_id.mul ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
    fun _ ↦ Or.inr hexp)

/-- Integral `Φ := ∫_β^{1/2} ϕ(t) dt`. -/
def harnackPhiIntegral (p : ℝ≥0∞) (β : ℝ) : ℝ :=
  ∫ t in β..(1 / 2 : ℝ), harnackPhi p t

/-- Definitional formula for `harnackPhiIntegral`. -/
theorem harnackPhiIntegral_def (p : ℝ≥0∞) (β : ℝ) :
    harnackPhiIntegral p β = ∫ t in β..(1 / 2 : ℝ), harnackPhi p t := by
  rfl

/-- Positivity `0 < harnackPhiIntegral p β` for `1 < p < ∞` and `0 ≤ β < 1/2`. -/
theorem harnackPhiIntegral_pos {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1 / 2) : 0 < harnackPhiIntegral p β := by
  rw [harnackPhiIntegral_def]
  exact intervalIntegral.integral_pos hβ1 (continuous_harnackPhi hp hp_top).continuousOn
    (fun t ht ↦ harnackPhi_nonneg_of_mem_Icc p ⟨hβ0.trans ht.1.le, ht.2⟩)
    ⟨(β + 1 / 2) / 2, ⟨by linarith, by linarith⟩,
      harnackPhi_pos_of_mem_Ioo p ⟨by linarith, by linarith⟩⟩

/-- Integral `Ψ := ∫_β^{1/2} ϕ(t)^2 dt`. -/
def harnackPhiSqIntegral (p : ℝ≥0∞) (β : ℝ) : ℝ :=
  ∫ t in β..(1 / 2 : ℝ), (harnackPhi p t) ^ 2

/-- Definitional formula for `harnackPhiSqIntegral`. -/
theorem harnackPhiSqIntegral_def (p : ℝ≥0∞) (β : ℝ) :
    harnackPhiSqIntegral p β = ∫ t in β..(1 / 2 : ℝ), (harnackPhi p t) ^ 2 := by
  rfl

/-- Positivity `0 < harnackPhiSqIntegral p β` for `1 < p < ∞` and `0 ≤ β < 1/2`. -/
theorem harnackPhiSqIntegral_pos {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1 / 2) : 0 < harnackPhiSqIntegral p β := by
  rw [harnackPhiSqIntegral_def]
  exact intervalIntegral.integral_pos hβ1 ((continuous_harnackPhi hp hp_top).pow 2).continuousOn
    (fun _ _ ↦ sq_nonneg _)
    ⟨(β + 1 / 2) / 2, ⟨by linarith, by linarith⟩,
      sq_pos_of_pos (harnackPhi_pos_of_mem_Ioo p ⟨by linarith, by linarith⟩)⟩

/-- Upper bound `harnackPhiSqIntegral p β ≤ 1 / 24` for `1 < p < ∞` and `0 ≤ β ≤ 1/2`. -/
theorem harnackPhiSqIntegral_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1 / 2) : harnackPhiSqIntegral p β ≤ 1 / 24 := by
  have hint_phi : IntervalIntegrable (fun t ↦ (harnackPhi p t) ^ 2) volume β (1 / 2) :=
    ((continuous_harnackPhi hp hp_top).pow 2).intervalIntegrable β (1 / 2) (μ := volume)
  have hint_sq : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume β (1 / 2) :=
    (continuous_pow 2).intervalIntegrable β (1 / 2) (μ := volume)
  have h1 : harnackPhiSqIntegral p β ≤ ∫ t in β..(1 / 2 : ℝ), t ^ 2 := by
    refine intervalIntegral.integral_mono_on hβ1 hint_phi hint_sq fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hβ0.trans ht.1, ht.2⟩
    exact pow_le_pow_left₀ (harnackPhi_nonneg_of_mem_Icc p ht_icc)
      (harnackPhi_le_self hp hp_top ht_icc) 2
  have h2 : ∫ t in β..(1 / 2 : ℝ), t ^ 2 = ((1 / 2 : ℝ) ^ 3 - β ^ 3) / 3 := by
    have hev : ∀ x ∈ Set.uIcc β (1 / 2), HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
      fun x _ ↦ by
        have h := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
        convert h using 1
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hev hint_sq]
    ring
  have hβ3 : 0 ≤ β ^ 3 := pow_nonneg hβ0 3
  nlinarith

/-- Strict upper bound `harnackPhiSqIntegral p β < 1 / 24` for `1 < p < ∞` and `0 < β ≤ 1/2`. -/
theorem harnackPhiSqIntegral_lt {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2) : harnackPhiSqIntegral p β < 1 / 24 := by
  have hint_phi : IntervalIntegrable (fun t ↦ (harnackPhi p t) ^ 2) volume β (1 / 2) :=
    ((continuous_harnackPhi hp hp_top).pow 2).intervalIntegrable β (1 / 2) (μ := volume)
  have hint_sq : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume β (1 / 2) :=
    (continuous_pow 2).intervalIntegrable β (1 / 2) (μ := volume)
  have h1 : harnackPhiSqIntegral p β ≤ ∫ t in β..(1 / 2 : ℝ), t ^ 2 := by
    refine intervalIntegral.integral_mono_on hβ1 hint_phi hint_sq fun t ht ↦ ?_
    have ht_icc : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hβ0.le.trans ht.1, ht.2⟩
    exact pow_le_pow_left₀ (harnackPhi_nonneg_of_mem_Icc p ht_icc)
      (harnackPhi_le_self hp hp_top ht_icc) 2
  have h2 : ∫ t in β..(1 / 2 : ℝ), t ^ 2 = ((1 / 2 : ℝ) ^ 3 - β ^ 3) / 3 := by
    have hev : ∀ x ∈ Set.uIcc β (1 / 2), HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
      fun x _ ↦ by
        have h := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
        convert h using 1
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hev hint_sq]
    ring
  have hβ3 : 0 < β ^ 3 := pow_pos hβ0 3
  linarith

/-- Energetic Harnack cone `K` in `D_0^{1,p}(0, 1)` (`main.tex:634–639`): nonnegative functions
that are nondecreasing on `[0, 1/2]`, symmetric about `1/2`, and satisfy the energetic Harnack
inequality `u(t) ≥ ϕ(t) |u|_{1,p}` on `[0, 1/2]`. -/
def bvpCone (p : ℝ≥0∞) [Fact (1 ≤ p)] : Set (TauCeti.D1p0 volume unitIntervalOpen p) :=
  {u |
    (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL p u t) ∧
    (∀ s t : Set.Icc (0 : ℝ) 1, s.1 ≤ 1 / 2 → t.1 ≤ 1 / 2 → s ≤ t →
      d1p0RepL p u s ≤ d1p0RepL p u t) ∧
    (∀ t : Set.Icc (0 : ℝ) 1,
      d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = d1p0RepL p u t) ∧
    (∀ t : Set.Icc (0 : ℝ) 1, t.1 ≤ 1 / 2 →
      harnackPhi p t.1 * ‖u‖ ≤ d1p0RepL p u t)}

/-- Definitional formula for `bvpCone`. -/
theorem bvpCone_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    bvpCone p =
      {u |
        (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL p u t) ∧
        (∀ s t : Set.Icc (0 : ℝ) 1, s.1 ≤ 1 / 2 → t.1 ≤ 1 / 2 → s ≤ t →
          d1p0RepL p u s ≤ d1p0RepL p u t) ∧
        (∀ t : Set.Icc (0 : ℝ) 1,
          d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = d1p0RepL p u t) ∧
        (∀ t : Set.Icc (0 : ℝ) 1, t.1 ≤ 1 / 2 →
          harnackPhi p t.1 * ‖u‖ ≤ d1p0RepL p u t)} := by
  rfl

/-- Membership characterization for `bvpCone`. -/
theorem mem_bvpCone_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : TauCeti.D1p0 volume unitIntervalOpen p} :
    u ∈ bvpCone p ↔
      (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL p u t) ∧
      (∀ s t : Set.Icc (0 : ℝ) 1, s.1 ≤ 1 / 2 → t.1 ≤ 1 / 2 → s ≤ t →
        d1p0RepL p u s ≤ d1p0RepL p u t) ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = d1p0RepL p u t) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, t.1 ≤ 1 / 2 →
        harnackPhi p t.1 * ‖u‖ ≤ d1p0RepL p u t) :=
  Iff.rfl

/-- Symmetry on `[0, 1/2]` is equivalent to symmetry on `[0, 1]` inside `bvpCone`. -/
theorem mem_bvpCone_iff_half {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : TauCeti.D1p0 volume unitIntervalOpen p} :
    u ∈ bvpCone p ↔
      (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL p u t) ∧
      (∀ s t : Set.Icc (0 : ℝ) 1, s.1 ≤ 1 / 2 → t.1 ≤ 1 / 2 → s ≤ t →
        d1p0RepL p u s ≤ d1p0RepL p u t) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, t.1 ≤ 1 / 2 →
        d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = d1p0RepL p u t) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, t.1 ≤ 1 / 2 →
        harnackPhi p t.1 * ‖u‖ ≤ d1p0RepL p u t) := by
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun t _ ↦ h3 t, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun t ↦ ?_, h4⟩⟩
  rcases le_total t.1 (1 / 2) with ht | ht
  · exact h3 t ht
  · let s : Set.Icc (0 : ℝ) 1 := ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩
    have hs_eq := h3 s (by dsimp only [s]; linarith)
    have hback : (⟨1 - s.1, sub_nonneg.mpr s.2.2, sub_le_self 1 s.2.1⟩ :
        Set.Icc (0 : ℝ) 1) = t := by
      ext; dsimp only [s]; ring
    rw [hback] at hs_eq
    exact hs_eq.symm

/-- `bvpCone p` is a proper closed convex cone in `D_0^{1,p}(0, 1)` (`1 ≤ p ≤ ∞`), under standard
Lean axioms. -/
theorem isProperConvexCone_bvpCone (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsProperConvexCone (bvpCone p) := by
  have heval : ∀ t : Set.Icc (0 : ℝ) 1,
      Continuous (fun u : TauCeti.D1p0 volume unitIntervalOpen p ↦ d1p0RepL p u t) := fun t ↦
    (ContinuousMap.evalCLM ℝ t).continuous.comp (d1p0RepL p).continuous
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : IsClosed (⋂ t : Set.Icc (0 : ℝ) 1,
        {u : TauCeti.D1p0 volume unitIntervalOpen p | 0 ≤ d1p0RepL p u t}) :=
      isClosed_iInter fun t ↦ isClosed_le continuous_const (heval t)
    have h2 : IsClosed (⋂ s : Set.Icc (0 : ℝ) 1, ⋂ t : Set.Icc (0 : ℝ) 1,
        ⋂ _ : s.1 ≤ 1 / 2, ⋂ _ : t.1 ≤ 1 / 2, ⋂ _ : s ≤ t,
        {u : TauCeti.D1p0 volume unitIntervalOpen p | d1p0RepL p u s ≤ d1p0RepL p u t}) :=
      isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le (heval s) (heval t)
    have h3 : IsClosed (⋂ t : Set.Icc (0 : ℝ) 1,
        {u : TauCeti.D1p0 volume unitIntervalOpen p |
          d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ =
            d1p0RepL p u t}) :=
      isClosed_iInter fun t ↦ isClosed_eq (heval _) (heval t)
    have h4 : IsClosed (⋂ t : Set.Icc (0 : ℝ) 1, ⋂ _ : t.1 ≤ 1 / 2,
        {u : TauCeti.D1p0 volume unitIntervalOpen p |
          harnackPhi p t.1 * ‖u‖ ≤ d1p0RepL p u t}) :=
      isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_const.mul continuous_norm) (heval t)
    have heq : bvpCone p =
        ((⋂ t : Set.Icc (0 : ℝ) 1,
            {u : TauCeti.D1p0 volume unitIntervalOpen p | 0 ≤ d1p0RepL p u t}) ∩
          (⋂ s : Set.Icc (0 : ℝ) 1, ⋂ t : Set.Icc (0 : ℝ) 1,
            ⋂ _ : s.1 ≤ 1 / 2, ⋂ _ : t.1 ≤ 1 / 2, ⋂ _ : s ≤ t,
            {u : TauCeti.D1p0 volume unitIntervalOpen p | d1p0RepL p u s ≤ d1p0RepL p u t})) ∩
        ((⋂ t : Set.Icc (0 : ℝ) 1,
            {u : TauCeti.D1p0 volume unitIntervalOpen p |
              d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ =
                d1p0RepL p u t}) ∩
          (⋂ t : Set.Icc (0 : ℝ) 1, ⋂ _ : t.1 ≤ 1 / 2,
            {u : TauCeti.D1p0 volume unitIntervalOpen p |
              harnackPhi p t.1 * ‖u‖ ≤ d1p0RepL p u t})) := by
      ext u
      simp only [bvpCone_def, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      tauto
    rw [heq]
    exact (h1.inter h2).inter (h3.inter h4)
  · intro u hu v hv a b ha hb hab
    rw [mem_bvpCone_iff]
    refine ⟨fun t ↦ ?_, fun s t hs ht hst ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hu.1 t)) (mul_nonneg hb (hv.1 t))
    · simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hu.2.1 s t hs ht hst) ha)
        (mul_le_mul_of_nonneg_left (hv.2.1 s t hs ht hst) hb)
    · simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
        hu.2.2.1 t, hv.2.2.1 t]
    · simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have hphi_nn : 0 ≤ harnackPhi p t.1 := harnackPhi_nonneg_of_mem_Icc p ⟨t.2.1, ht⟩
      have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
        calc
          ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
          _ = a * ‖u‖ + b * ‖v‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      calc
        harnackPhi p t.1 * ‖a • u + b • v‖
            ≤ harnackPhi p t.1 * (a * ‖u‖ + b * ‖v‖) := mul_le_mul_of_nonneg_left htri hphi_nn
        _ = a * (harnackPhi p t.1 * ‖u‖) + b * (harnackPhi p t.1 * ‖v‖) := by ring
        _ ≤ a * d1p0RepL p u t + b * d1p0RepL p v t :=
            add_le_add (mul_le_mul_of_nonneg_left (hu.2.2.2 t ht) ha)
              (mul_le_mul_of_nonneg_left (hv.2.2.2 t ht) hb)
  · rw [mem_bvpCone_iff]
    refine ⟨fun t ↦ by simp, fun s t _ _ _ ↦ by simp, fun t ↦ by simp, fun t _ ↦ by simp⟩
  · intro c hc u hu
    rw [mem_bvpCone_iff]
    refine ⟨fun t ↦ ?_, fun s t hs ht hst ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
      exact mul_nonneg hc (hu.1 t)
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hu.2.1 s t hs ht hst) hc
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hu.2.2.1 t]
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg hc]
      have heq : harnackPhi p t.1 * (c * ‖u‖) = c * (harnackPhi p t.1 * ‖u‖) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hu.2.2.2 t ht) hc
  · intro u hu hneg
    apply d1p0RepL_injective p
    rw [map_zero]
    ext t
    have h1 : 0 ≤ d1p0RepL p u t := hu.1 t
    have h2 : 0 ≤ d1p0RepL p (-u) t := hneg.1 t
    simp only [map_neg, ContinuousMap.neg_apply, Left.nonneg_neg_iff] at h2
    exact le_antisymm h2 h1

/-- The explicit tent function `tentD1p0 p hp_top` lies in `bvpCone p` (`1 < p < ∞`). -/
theorem tentD1p0_mem_bvpCone {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    tentD1p0 p hp_top ∈ bvpCone p :=
  ⟨d1p0RepL_tentD1p0_nonneg hp_top,
    fun _ _ hs ht hst ↦ d1p0RepL_tentD1p0_monoOn_half hp_top hs ht hst,
    d1p0RepL_tentD1p0_reflect hp_top,
    fun _ ht ↦ d1p0RepL_tentD1p0_harnack hp hp_top ht⟩

/-- `bvpCone p` is nondegenerate (`(bvpCone p \ {0}).Nonempty`) for every `1 < p < ∞`. -/
theorem bvpCone_nondegenerate {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    (bvpCone p \ {(0 : TauCeti.D1p0 volume unitIntervalOpen p)}).Nonempty :=
  ⟨tentD1p0 p hp_top, tentD1p0_mem_bvpCone hp hp_top, tentD1p0_ne_zero hp_top⟩

/-- **Condition `(h1)`** (`main.tex:658–663`):
`f r / r^(p-1) < 1 / c_p` and `f (R * ϕ(β)) / R^(p-1) > 1 / (2 * Φ)`. -/
def HypH1BVP (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℝ → ℝ) (β r R : ℝ) : Prop :=
  f r / r ^ (p.toReal - 1) < 1 / sobolevConst p ∧
    1 / (2 * harnackPhiIntegral p β) < f (R * harnackPhi p β) / R ^ (p.toReal - 1)

/-- Definitional formula for `HypH1BVP`. -/
theorem hypH1BVP_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℝ → ℝ) (β r R : ℝ) :
    HypH1BVP p f β r R =
      (f r / r ^ (p.toReal - 1) < 1 / sobolevConst p ∧
        1 / (2 * harnackPhiIntegral p β) < f (R * harnackPhi p β) / R ^ (p.toReal - 1)) := by
  rfl

/-- Equivalence characterizing `HypH1BVP`. -/
theorem hypH1BVP_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℝ → ℝ} {β r R : ℝ} :
    HypH1BVP p f β r R ↔
      f r / r ^ (p.toReal - 1) < 1 / sobolevConst p ∧
        1 / (2 * harnackPhiIntegral p β) < f (R * harnackPhi p β) / R ^ (p.toReal - 1) :=
  Iff.rfl

/-- Consequence `c_p * f r < r^(p-1)` of the first inequality in `(h1)`. -/
theorem HypH1BVP.sobolevConst_mul_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} {β r R : ℝ} (h1 : HypH1BVP p f β r R) (hr : 0 < r) :
    sobolevConst p * f r < r ^ (p.toReal - 1) := by
  have hcp : 0 < sobolevConst p := sobolevConst_pos hp_top
  have hrp : 0 < r ^ (p.toReal - 1) := Real.rpow_pos_of_pos hr _
  have hdiv := (div_lt_div_iff₀ hrp hcp).mp h1.1
  linarith

/-- Consequence `R^(p-1) < 2 * Φ * f (R * ϕ(β))` of the second inequality in `(h1)`. -/
theorem HypH1BVP.lt_two_mul_phi_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} {β r R : ℝ} (h1 : HypH1BVP p f β r R) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (hR : 0 < R) :
    R ^ (p.toReal - 1) < 2 * harnackPhiIntegral p β * f (R * harnackPhi p β) := by
  have hPhi : 0 < harnackPhiIntegral p β := harnackPhiIntegral_pos hp hp_top hβ0 hβ1
  have h2Phi : 0 < 2 * harnackPhiIntegral p β := by positivity
  have hRp : 0 < R ^ (p.toReal - 1) := Real.rpow_pos_of_pos hR _
  have hdiv := (div_lt_div_iff₀ h2Phi hRp).mp h1.2
  linarith

/-- Positivity `0 < f (R * ϕ(β))` implied by the second inequality in `(h1)`. -/
theorem HypH1BVP.pos_at_R_mul_phi {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} {β r R : ℝ} (h1 : HypH1BVP p f β r R) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (hR : 0 < R) :
    0 < f (R * harnackPhi p β) := by
  have hPhi : 0 < harnackPhiIntegral p β := harnackPhiIntegral_pos hp hp_top hβ0 hβ1
  have hRp : 0 < R ^ (p.toReal - 1) := Real.rpow_pos_of_pos hR _
  have hmul := h1.lt_two_mul_phi_mul hp hp_top hβ0 hβ1 hR
  nlinarith

/-- **Condition `(h2)`** (`main.tex:666–670`): `g(t) := f(t) / t^(p-1)` is strictly increasing on
`(0, R]`. -/
def HypH2BVP (p : ℝ≥0∞) (f : ℝ → ℝ) (R : ℝ) : Prop :=
  StrictMonoOn (fun t : ℝ ↦ f t / t ^ (p.toReal - 1)) (Set.Ioc 0 R)

/-- Definitional formula for `HypH2BVP`. -/
theorem hypH2BVP_def (p : ℝ≥0∞) (f : ℝ → ℝ) (R : ℝ) :
    HypH2BVP p f R = StrictMonoOn (fun t : ℝ ↦ f t / t ^ (p.toReal - 1)) (Set.Ioc 0 R) := by
  rfl

/-- Equivalence characterizing `HypH2BVP`. -/
theorem hypH2BVP_iff (p : ℝ≥0∞) {f : ℝ → ℝ} {R : ℝ} :
    HypH2BVP p f R ↔ StrictMonoOn (fun t : ℝ ↦ f t / t ^ (p.toReal - 1)) (Set.Ioc 0 R) :=
  Iff.rfl

/-- Strict positivity `0 < f t` on `(0, R]` under `(h2)` and `0 ≤ f` on `[0, ∞)`. -/
theorem HypH2BVP.pos_of_mem_Ioc {p : ℝ≥0∞} {f : ℝ → ℝ} {R : ℝ} (h2 : HypH2BVP p f R)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) {t : ℝ} (ht : t ∈ Set.Ioc 0 R) :
    0 < f t := by
  have ht2_mem : t / 2 ∈ Set.Ioc 0 R := ⟨half_pos ht.1, by linarith [ht.1, ht.2]⟩
  have hlt : f (t / 2) / (t / 2) ^ (p.toReal - 1) < f t / t ^ (p.toReal - 1) :=
    h2 ht2_mem ht (half_lt_self ht.1)
  have hnn : 0 ≤ f (t / 2) / (t / 2) ^ (p.toReal - 1) :=
    div_nonneg (hf_nonneg (t / 2) (half_pos ht.1).le) (Real.rpow_nonneg (half_pos ht.1).le _)
  have hpos_div : 0 < f t / t ^ (p.toReal - 1) := hnn.trans_lt hlt
  have htp_pos : 0 < t ^ (p.toReal - 1) := Real.rpow_pos_of_pos ht.1 _
  exact (div_pos_iff_of_pos_right htp_pos).mp hpos_div

/-- **Condition `(h2')`** (`main.tex:904–915`): `f` is `C^1` on `ℝ` and
`min_{t ∈ [r ϕ(β), R]} f'(t) > (p - 1) R^(p - 2) / (2 Ψ)`. -/
def HypH2PrimeBVP (p : ℝ≥0∞) (f : ℝ → ℝ) (β r R : ℝ) : Prop :=
  ContDiff ℝ 1 f ∧
    (p.toReal - 1) * R ^ (p.toReal - 2) / (2 * harnackPhiSqIntegral p β) <
      sInf (deriv f '' Set.Icc (r * harnackPhi p β) R)

/-- Definitional formula for `HypH2PrimeBVP`. -/
theorem hypH2PrimeBVP_def (p : ℝ≥0∞) (f : ℝ → ℝ) (β r R : ℝ) :
    HypH2PrimeBVP p f β r R =
      (ContDiff ℝ 1 f ∧
        (p.toReal - 1) * R ^ (p.toReal - 2) / (2 * harnackPhiSqIntegral p β) <
          sInf (deriv f '' Set.Icc (r * harnackPhi p β) R)) := by
  rfl

/-- Equivalence characterizing `HypH2PrimeBVP`. -/
theorem hypH2PrimeBVP_iff (p : ℝ≥0∞) {f : ℝ → ℝ} {β r R : ℝ} :
    HypH2PrimeBVP p f β r R ↔
      ContDiff ℝ 1 f ∧
        (p.toReal - 1) * R ^ (p.toReal - 2) / (2 * harnackPhiSqIntegral p β) <
          sInf (deriv f '' Set.Icc (r * harnackPhi p β) R) :=
  Iff.rfl

/-- Pointwise equivalence for `HypH2PrimeBVP` when `r * harnackPhi p β ≤ R`. -/
theorem hypH2PrimeBVP_iff_forall {p : ℝ≥0∞} {f : ℝ → ℝ} {β r R : ℝ}
    (hle : r * harnackPhi p β ≤ R) :
    HypH2PrimeBVP p f β r R ↔
      ContDiff ℝ 1 f ∧
        ∀ t ∈ Set.Icc (r * harnackPhi p β) R,
          (p.toReal - 1) * R ^ (p.toReal - 2) / (2 * harnackPhiSqIntegral p β) < deriv f t := by
  let a : ℝ := r * harnackPhi p β
  let c : ℝ := (p.toReal - 1) * R ^ (p.toReal - 2) / (2 * harnackPhiSqIntegral p β)
  constructor
  · rintro ⟨hf_c1, hs⟩
    refine ⟨hf_c1, fun t ht ↦ ?_⟩
    have hcont : Continuous (deriv f) :=
      (hf_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hbdd : BddBelow (deriv f '' Set.Icc a R) :=
      (isCompact_Icc.image hcont).bddBelow
    exact lt_of_lt_of_le hs (csInf_le hbdd ⟨t, ht, rfl⟩)
  · rintro ⟨hf_c1, hall⟩
    refine ⟨hf_c1, ?_⟩
    have hcont : Continuous (deriv f) :=
      (hf_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hne : (Set.Icc a R).Nonempty := ⟨a, left_mem_Icc.mpr hle⟩
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
    have hs_eq : sInf (deriv f '' Set.Icc a R) = deriv f t₀ := by
      refine le_antisymm ?_ ?_
      · exact csInf_le (isCompact_Icc.image hcont).bddBelow ⟨t₀, ht₀_mem, rfl⟩
      · refine le_csInf (hne.image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        exact ht₀_min ht
    rw [hs_eq]
    exact hall t₀ ht₀_mem

/-- Pointwise derivative lower bound on `[r * ϕ(β), R]` from `HypH2PrimeBVP`. -/
theorem HypH2PrimeBVP.lt_deriv {p : ℝ≥0∞} {f : ℝ → ℝ} {β r R : ℝ}
    (h2' : HypH2PrimeBVP p f β r R) (hle : r * harnackPhi p β ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc (r * harnackPhi p β) R) :
    (p.toReal - 1) * R ^ (p.toReal - 2) / (2 * harnackPhiSqIntegral p β) < deriv f t :=
  ((hypH2PrimeBVP_iff_forall hle).mp h2').2 t ht

/-- Positivity `0 < f (r * ϕ(β))` implied by `(h2')` and `f ≥ 0` on `[0, ∞)`
(`main.tex:927–929`). -/
theorem HypH2PrimeBVP.pos_at_r_mul_phi {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : ℝ → ℝ} (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) {β r R : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : 0 < r) (hrR : r < R)
    (h2' : HypH2PrimeBVP p f β r R) :
    0 < f (r * harnackPhi p β) := by
  have hp_gt : 1 < p.toReal := one_lt_toReal_bvp hp hp_top
  have hβ_half : β ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hβ.1, hβ.2.trans (by norm_num)⟩
  have hphi_pos : 0 < harnackPhi p β := harnackPhi_pos_of_mem_Ioo p hβ_half
  have hphi_lt : harnackPhi p β < 1 / 2 := harnackPhi_lt_half hp hp_top hβ_half
  let a : ℝ := r * harnackPhi p β
  have ha_pos : 0 < a := mul_pos hr hphi_pos
  have ha_le : a ≤ R := by
    have h1 : a ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left hphi_lt.le hr.le
    linarith
  have hPsi_pos : 0 < harnackPhiSqIntegral p β :=
    harnackPhiSqIntegral_pos hp hp_top hβ.1.le hβ_half.2
  have hbound_pos :
      0 < (p.toReal - 1) * R ^ (p.toReal - 2) / (2 * harnackPhiSqIntegral p β) := by
    have hR_pos : 0 < R := hr.trans hrR
    have h1 : 0 < p.toReal - 1 := sub_pos.mpr hp_gt
    have h2 : 0 < R ^ (p.toReal - 2) := Real.rpow_pos_of_pos hR_pos _
    positivity
  have hderiv_pos : 0 < deriv f a :=
    hbound_pos.trans (h2'.lt_deriv ha_le ⟨le_rfl, ha_le⟩)
  have hdiff : HasDerivAt f (deriv f a) a :=
    (h2'.1.differentiable one_ne_zero a).hasDerivAt
  have hslope : Filter.Tendsto (fun x : ℝ ↦ (f x - f a) / (x - a)) (𝓝[<] a) (𝓝 (deriv f a)) :=
    (hdiff.tendsto_slope.mono_left (nhdsWithin_mono a fun _ hx ↦ ne_of_lt hx)).congr fun x ↦
      slope_def_field f a x
  have hpos_ev : ∀ᶠ x in 𝓝[<] a, 0 < (f x - f a) / (x - a) :=
    hslope.eventually (Ioi_mem_nhds hderiv_pos)
  have hboth := (hpos_ev.and (Ioo_mem_nhdsLT ha_pos)).exists
  rcases hboth with ⟨x, hslope_x, hx_oo⟩
  have hx_lt : x < a := hx_oo.2
  have hnum_neg : f x - f a < 0 := by
    by_contra hge
    rw [not_lt] at hge
    have hdiv_nonpos : (f x - f a) / (x - a) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hge (sub_neg.mpr hx_lt).le
    linarith
  have hfx_nn : 0 ≤ f x := hf_nonneg x hx_oo.1.le
  linarith

end ConeAndHypotheses

/-! ### Non-vacuity witness for Section 4 setup at `p = 3/2` -/

section NonVacuity

private lemma harnackPhi_three_halves (t : ℝ) :
    harnackPhi ((3 : ℝ≥0∞) / 2) t = t * (1 - 2 * t) ^ 2 := by
  have hp : ((3 : ℝ≥0∞) / 2).toReal = 3 / 2 := by
    have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    rw [ENNReal.toReal_div]
    norm_num
  rw [harnackPhi_def, hp]
  have hexp : 1 / ((3 / 2 : ℝ) - 1) = (2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_two]

private lemma harnackPhiIntegral_three_halves :
    harnackPhiIntegral ((3 : ℝ≥0∞) / 2) (1 / 8) = 63 / 4096 := by
  rw [harnackPhiIntegral_def]
  have hfun : (fun t : ℝ ↦ harnackPhi ((3 : ℝ≥0∞) / 2) t) =
      fun t : ℝ ↦ t - 4 * t ^ 2 + 4 * t ^ 3 := by
    funext t
    rw [harnackPhi_three_halves]
    ring
  rw [hfun]
  have hint : IntervalIntegrable (fun t : ℝ ↦ t - 4 * t ^ 2 + 4 * t ^ 3) volume (1 / 8) (1 / 2) :=
    ((continuous_id.sub (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (continuous_pow 3))).intervalIntegrable _ _ (μ := volume)
  have hev : ∀ x ∈ Set.uIcc (1 / 8 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - 4 * t ^ 3 / 3 + t ^ 4) (x - 4 * x ^ 2 + 4 * x ^ 3) x :=
    fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1; ring
      have h2 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3 / 3) (4 * x ^ 2) x := by
        convert ((hasDerivAt_pow 3 x).const_mul 4).div_const (3 : ℝ) using 1; ring
      have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
        convert hasDerivAt_pow 4 x
      exact (h1.sub h2).add h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hev hint]
  norm_num

private lemma harnackPhiSqIntegral_three_halves_ge :
    1 / 8192 ≤ harnackPhiSqIntegral ((3 : ℝ≥0∞) / 2) (1 / 8) := by
  rw [harnackPhiSqIntegral_def]
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (harnackPhi ((3 : ℝ≥0∞) / 2) t) ^ 2) volume (1 / 8) (1 / 2) :=
    (((continuous_id.mul ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2)).congr
      fun t ↦ (harnackPhi_three_halves t).symm).pow 2).intervalIntegrable _ _ (μ := volume)
  have h1 : IntervalIntegrable
      (fun t : ℝ ↦ (harnackPhi ((3 : ℝ≥0∞) / 2) t) ^ 2) volume (1 / 8) (1 / 4) :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (by constructor <;> norm_num))
  have h2 : IntervalIntegrable
      (fun t : ℝ ↦ (harnackPhi ((3 : ℝ≥0∞) / 2) t) ^ 2) volume (1 / 4) (1 / 2) :=
    hint.mono_set (Set.uIcc_subset_uIcc_right (by constructor <;> norm_num))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have h2_nn : 0 ≤ ∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), (harnackPhi ((3 : ℝ≥0∞) / 2) t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have h1_ge : 1 / 8192 ≤
      ∫ t in (1 / 8 : ℝ)..(1 / 4 : ℝ), (harnackPhi ((3 : ℝ≥0∞) / 2) t) ^ 2 := by
    have hlow : ∫ _ in (1 / 8 : ℝ)..(1 / 4 : ℝ), (1 / 1024 : ℝ) ≤
        ∫ t in (1 / 8 : ℝ)..(1 / 4 : ℝ), (harnackPhi ((3 : ℝ≥0∞) / 2) t) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (continuous_const.intervalIntegrable _ _ (μ := volume)) h1 fun t ht ↦ ?_
      rw [harnackPhi_three_halves]
      have ht1 : (1 / 8 : ℝ) ≤ t := ht.1
      have ht2 : (1 / 2 : ℝ) ≤ 1 - 2 * t := by linarith [ht.2]
      have hprod : (1 / 32 : ℝ) ≤ t * (1 - 2 * t) ^ 2 := by nlinarith
      nlinarith
    have hconst : ∫ _ in (1 / 8 : ℝ)..(1 / 4 : ℝ), (1 / 1024 : ℝ) = 1 / 8192 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    linarith
  linarith

private lemma one_le_three_halves_ennreal : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
  norm_num

private lemma one_lt_three_halves_ennreal : (1 : ℝ≥0∞) < 3 / 2 := by
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
  norm_num

private lemma three_halves_ennreal_ne_top : (3 : ℝ≥0∞) / 2 ≠ ∞ :=
  ENNReal.div_ne_top (by norm_num) (by norm_num)

/-- Joint non-vacuity witness for Section 4 setup at `p = 3/2`, `f(t) = 3000 * t`, `β = 1/8`,
`r = 10⁻⁸`, `R = 1`: all standing hypotheses, `(h1)`, `(h2)`, `(h2')`, `C^1` regularity of `E`,
proper closed convex cone `bvpCone p`, and `tentD1p0 p ∈ bvpCone p \ {0}` hold simultaneously, under
standard Lean axioms. -/
theorem nonvacuity_pLaplacianBVPSetup :
    let p : ℝ≥0∞ := 3 / 2
    have : Fact (1 ≤ p) :=
      ⟨by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
        norm_num⟩
    let f : ℝ → ℝ := fun t ↦ 3000 * t
    let β : ℝ := 1 / 8
    let r : ℝ := 1 / 100000000
    let R : ℝ := 1
    1 < p ∧ p ≠ ∞ ∧ Continuous f ∧ (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧
      MonotoneOn f (Set.Ici 0) ∧ β ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧ 0 < r ∧ r < R ∧
      HypH1BVP p f β r R ∧ HypH2BVP p f R ∧ HypH2PrimeBVP p f β r R ∧
      ContDiff ℝ 1 (bvpEnergy p f) ∧ IsProperConvexCone (bvpCone p) ∧
      (bvpCone p \ {(0 : TauCeti.D1p0 volume unitIntervalOpen p)}).Nonempty := by
  let p : ℝ≥0∞ := 3 / 2
  have : Fact (1 ≤ p) := ⟨one_le_three_halves_ennreal⟩
  have hp : 1 < p := one_lt_three_halves_ennreal
  have hp_top : p ≠ ∞ := three_halves_ennreal_ne_top
  have hp_toReal : p.toReal = 3 / 2 := by
    rw [ENNReal.toReal_div]
    norm_num
  let f : ℝ → ℝ := fun t ↦ 3000 * t
  let β : ℝ := 1 / 8
  let r : ℝ := 1 / 100000000
  let R : ℝ := 1
  have hf_cont : Continuous f := continuous_const.mul continuous_id
  have hf_c1 : ContDiff ℝ 1 f := contDiff_const.mul contDiff_id
  have hf_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := fun x hx ↦ mul_nonneg (by norm_num) hx
  have hf_mono : MonotoneOn f (Set.Ici 0) := fun x _ y _ hxy ↦ by dsimp only [f]; linarith
  have hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 4) := by constructor <;> norm_num [β]
  have hr : 0 < r := by norm_num [r]
  have hrR : r < R := by norm_num [r, R]
  have h1 : HypH1BVP p f β r R := by
    rw [hypH1BVP_iff, hp_toReal]
    constructor
    · have hr_sqrt : r ^ ((3 / 2 : ℝ) - 1) = 1 / 10000 := by
        have h12 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
        rw [h12, ← Real.sqrt_eq_rpow]
        have hsq : (r : ℝ) = (1 / 10000 : ℝ) ^ 2 := by norm_num [r]
        rw [hsq, Real.sqrt_sq (by norm_num)]
      have hcp_le : sobolevConst p ≤ 1 / 2 := sobolevConst_le_half hp_top
      have hcp_pos : 0 < sobolevConst p := sobolevConst_pos hp_top
      have hcp_inv : (2 : ℝ) ≤ 1 / sobolevConst p :=
        (le_div_iff₀ hcp_pos).mpr (by linarith)
      have hfr : f r / r ^ ((3 / 2 : ℝ) - 1) = 3 / 10 := by
        rw [hr_sqrt]
        norm_num [f, r]
      linarith
    · have hphi_val : harnackPhi p β = 9 / 128 := by
        rw [harnackPhi_three_halves]
        norm_num [β]
      rw [harnackPhiIntegral_three_halves, hphi_val]
      norm_num [f, R]
  have h2 : HypH2BVP p f R := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := hx.1
    have hy_pos : 0 < y := hy.1
    have hfun : ∀ t : ℝ, 0 < t → f t / t ^ (p.toReal - 1) = 3000 * t ^ (1 / 2 : ℝ) := fun t ht ↦ by
      rw [hp_toReal]
      have h12 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
      rw [h12]
      dsimp only [f]
      have hsq : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
        rw [← Real.rpow_add ht]
        norm_num
      calc
        3000 * t / t ^ (1 / 2 : ℝ) =
            3000 * (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) / t ^ (1 / 2 : ℝ) := by
          rw [hsq]
        _ = 3000 * t ^ (1 / 2 : ℝ) := by
          have hne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
          field_simp [hne]
    dsimp only
    rw [hfun x hx_pos, hfun y hy_pos]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx_pos.le hxy (by norm_num)) (by norm_num)
  have h2' : HypH2PrimeBVP p f β r R := by
    have hle : r * harnackPhi p β ≤ R := by
      rw [harnackPhi_three_halves]
      norm_num [r, R, β]
    rw [hypH2PrimeBVP_iff_forall hle]
    refine ⟨hf_c1, fun t _ ↦ ?_⟩
    have hderiv_f : deriv f t = 3000 := by
      have hd : HasDerivAt f 3000 t := by
        simpa [f] using (hasDerivAt_id t).const_mul (3000 : ℝ)
      exact hd.deriv
    have hpsi : 1 / 8192 ≤ harnackPhiSqIntegral p β := harnackPhiSqIntegral_three_halves_ge
    have hR1 : R ^ (p.toReal - 2) = 1 := by simp [R]
    have hnum : (p.toReal - 1) * R ^ (p.toReal - 2) = 1 / 2 := by
      rw [hR1, hp_toReal]
      norm_num
    rw [hderiv_f, hnum]
    have hbound : (1 / 2 : ℝ) / (2 * harnackPhiSqIntegral p β) ≤ 2048 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  exact ⟨hp, hp_top, hf_cont, hf_nn, hf_mono, hβ, hr, hrR, h1, h2, h2',
    contDiff_bvpEnergy hp hp_top hf_cont, isProperConvexCone_bvpCone p,
    bvpCone_nondegenerate hp hp_top⟩

end NonVacuity

end Papers.arxiv_2505_08678
