module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Baptista, Panagiota Birmpa, Markos
   A. Katsoulakis, Luc Rey-Bellet, Benjamin J. Zhang, "Proximal optimal transport divergences",
   arXiv:2505.12097, https://arxiv.org/abs/2505.12097. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous

/-!
# Proximal Optimal Transport Divergences: Core Definitions and Standing Assumptions

This file defines proximal optimal transport (OT) divergences via infimal convolution of an
optimal transport cost and an information divergence, together with the dual variational
objective, the standing structural hypotheses (Assumptions A-T and A-D), and verification that
canonical optimal transport costs, `p`-Wasserstein costs, and Kullback-Leibler divergence satisfy
these hypotheses on Polish spaces.

## Main declarations

- `proxOTDiv`, `proxCostOTDiv`, `proxWassersteinDiv`, `proxKLDiv`, `proxWassersteinKLDiv`:
  Infimal-convolution definitions of proximal OT divergences.
- `dualObj`, `DualAdmissible`, `DualAdmissibleReal`, `dualSupBounded`: Variational dual objective
  and admissible pairs.
- `IsDivergence`, `AssumptionAT`, `AssumptionAD`, `HasUniformCompactSublevels`: Structural
  hypotheses for transport costs and information divergences.
- `klDiv_assumptionAD`, `klDiv_hasUniformCompactSublevels`, `transportCost_assumptionAT`,
  `wasserstein_assumptionAT`: Verification on canonical KL divergence and OT/Wasserstein costs.

## Source correspondence

- `journal.tex` (`arXiv:2505.12097`):
  - Definition 2.1 (`\label{eq:def:OTdivergence}`, `\label{eq:def:WassersteinOTdivergence}`):
    `proxOTDiv`, `proxCostOTDiv`, `proxWassersteinDiv`.
  - Section 2.2 (Assumptions A-T and A-D): `IsDivergence`, `AssumptionAT`, `AssumptionAD`.
  - Section 3.1-3.2 (`\label{eq:OTdivergence:dual}`): `dualObj`, `DualAdmissible`,
    `dualSupBounded`.
-/

public section

open scoped ENNReal NNReal BoundedContinuousFunction
open MeasureTheory InformationTheory Filter Topology

namespace Papers.arxiv_2505_12097

section Definitions

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **proximal optimal transport divergence** between measures `P` on `X` and `Q` on `Y`,
defined as the infimal convolution of a transport functional `T` and an information divergence
`D` with regularization weight `ε : ℝ≥0`. -/
noncomputable def proxOTDiv (T : Measure X → Measure Y → ℝ≥0∞) (D : Measure Y → Measure Y → ℝ≥0∞)
    (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) : ℝ≥0∞ :=
  ⨅ R : ProbabilityMeasure Y, (T P (R : Measure Y) + (ε : ℝ≥0∞) * D (R : Measure Y) Q)

theorem proxOTDiv_def (T : Measure X → Measure Y → ℝ≥0∞) (D : Measure Y → Measure Y → ℝ≥0∞)
    (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) :
    proxOTDiv T D ε P Q =
      ⨅ R : ProbabilityMeasure Y, (T P (R : Measure Y) + (ε : ℝ≥0∞) * D (R : Measure Y) Q) := by
  rfl

/-- Proximal optimal transport divergence specialized to the Kantorovich transport cost
`TauCeti.transportCost c`. -/
noncomputable def proxCostOTDiv (c : X × Y → ℝ≥0∞) (D : Measure Y → Measure Y → ℝ≥0∞)
    (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) : ℝ≥0∞ :=
  proxOTDiv (TauCeti.transportCost c) D ε P Q

theorem proxCostOTDiv_def (c : X × Y → ℝ≥0∞) (D : Measure Y → Measure Y → ℝ≥0∞)
    (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) :
    proxCostOTDiv c D ε P Q = proxOTDiv (TauCeti.transportCost c) D ε P Q := by
  rfl

/-- Proximal `p`-Wasserstein divergence with transport term `W_p(P, R)^p`. -/
noncomputable def proxWassersteinDiv [EDist X] (p : ℝ≥0∞) (D : Measure X → Measure X → ℝ≥0∞)
    (ε : ℝ≥0) (P Q : Measure X) : ℝ≥0∞ :=
  proxOTDiv (fun μ ν ↦ TauCeti.wassersteinEDist p μ ν ^ p.toReal) D ε P Q

theorem proxWassersteinDiv_def [EDist X] (p : ℝ≥0∞) (D : Measure X → Measure X → ℝ≥0∞)
    (ε : ℝ≥0) (P Q : Measure X) :
    proxWassersteinDiv p D ε P Q =
      proxOTDiv (fun μ ν ↦ TauCeti.wassersteinEDist p μ ν ^ p.toReal) D ε P Q := by
  rfl

/-- Proximal optimal transport KL divergence with ground cost `c : X × Y → ℝ≥0∞`. -/
noncomputable def proxKLDiv (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) :
    ℝ≥0∞ :=
  proxCostOTDiv c klDiv ε P Q

theorem proxKLDiv_def (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) :
    proxKLDiv c ε P Q = proxCostOTDiv c klDiv ε P Q := by
  rfl

/-- Proximal `p`-Wasserstein KL divergence. -/
noncomputable def proxWassersteinKLDiv [EDist X] (p : ℝ≥0∞) (ε : ℝ≥0) (P Q : Measure X) : ℝ≥0∞ :=
  proxWassersteinDiv p klDiv ε P Q

theorem proxWassersteinKLDiv_def [EDist X] (p : ℝ≥0∞) (ε : ℝ≥0) (P Q : Measure X) :
    proxWassersteinKLDiv p ε P Q = proxWassersteinDiv p klDiv ε P Q := by
  rfl

/-- Any intermediate probability measure `R` yields an upper bound on `proxOTDiv`. -/
theorem proxOTDiv_le {T : Measure X → Measure Y → ℝ≥0∞} {D : Measure Y → Measure Y → ℝ≥0∞}
    {ε : ℝ≥0} {P : Measure X} {Q : Measure Y} (R : ProbabilityMeasure Y) :
    proxOTDiv T D ε P Q ≤ T P (R : Measure Y) + (ε : ℝ≥0∞) * D (R : Measure Y) Q :=
  iInf_le _ R

/-- Any probability measure `R` (via `IsProbabilityMeasure`) bounds `proxOTDiv` from above. -/
theorem proxOTDiv_le_of_isProbabilityMeasure {T : Measure X → Measure Y → ℝ≥0∞}
    {D : Measure Y → Measure Y → ℝ≥0∞} {ε : ℝ≥0} {P : Measure X} {Q : Measure Y}
    (R : Measure Y) [IsProbabilityMeasure R] :
    proxOTDiv T D ε P Q ≤ T P R + (ε : ℝ≥0∞) * D R Q :=
  proxOTDiv_le ⟨R, inferInstance⟩

/-- Lower-bound characterization for `proxOTDiv`. -/
theorem le_proxOTDiv_iff {T : Measure X → Measure Y → ℝ≥0∞} {D : Measure Y → Measure Y → ℝ≥0∞}
    {ε : ℝ≥0} {P : Measure X} {Q : Measure Y} {a : ℝ≥0∞} :
    a ≤ proxOTDiv T D ε P Q ↔
      ∀ R : ProbabilityMeasure Y, a ≤ T P (R : Measure Y) + (ε : ℝ≥0∞) * D (R : Measure Y) Q :=
  le_iInf_iff

/-- Strict upper-bound characterization for `proxOTDiv`. -/
theorem proxOTDiv_lt_iff {T : Measure X → Measure Y → ℝ≥0∞} {D : Measure Y → Measure Y → ℝ≥0∞}
    {ε : ℝ≥0} {P : Measure X} {Q : Measure Y} {a : ℝ≥0∞} :
    proxOTDiv T D ε P Q < a ↔
      ∃ R : ProbabilityMeasure Y, T P (R : Measure Y) + (ε : ℝ≥0∞) * D (R : Measure Y) Q < a :=
  iInf_lt_iff

/-- Monotonicity of `proxOTDiv` in the regularization parameter `ε`. -/
theorem proxOTDiv_mono_eps (T : Measure X → Measure Y → ℝ≥0∞) (D : Measure Y → Measure Y → ℝ≥0∞)
    (P : Measure X) (Q : Measure Y) :
    Monotone (fun ε : ℝ≥0 ↦ proxOTDiv T D ε P Q) := by
  intro ε₁ ε₂ hε
  refine iInf_mono fun R ↦ ?_
  gcongr

/-- Monotonicity of `proxOTDiv` in the transport cost functional `T`. -/
theorem proxOTDiv_mono_transport {T₁ T₂ : Measure X → Measure Y → ℝ≥0∞}
    (hT : ∀ μ ν, T₁ μ ν ≤ T₂ μ ν) (D : Measure Y → Measure Y → ℝ≥0∞)
    (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) :
    proxOTDiv T₁ D ε P Q ≤ proxOTDiv T₂ D ε P Q :=
  iInf_mono fun R ↦ add_le_add_left (hT P R) _

/-- Monotonicity of `proxCostOTDiv` in the ground cost function `c`. -/
theorem proxCostOTDiv_mono_cost {c₁ c₂ : X × Y → ℝ≥0∞} (hc : ∀ z, c₁ z ≤ c₂ z)
    (D : Measure Y → Measure Y → ℝ≥0∞) (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) :
    proxCostOTDiv c₁ D ε P Q ≤ proxCostOTDiv c₂ D ε P Q :=
  proxOTDiv_mono_transport (fun _ _ ↦ TauCeti.transportCost_mono hc) D ε P Q

/-- Monotonicity of `proxKLDiv` in the ground cost function `c`. -/
theorem proxKLDiv_mono_cost {c₁ c₂ : X × Y → ℝ≥0∞} (hc : ∀ z, c₁ z ≤ c₂ z)
    (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) :
    proxKLDiv c₁ ε P Q ≤ proxKLDiv c₂ ε P Q :=
  proxCostOTDiv_mono_cost hc klDiv ε P Q

/-- Factoring out `ε⁻¹` from `proxOTDiv` for `ε > 0` when `ProbabilityMeasure Y` is nonempty. -/
theorem inv_mul_proxOTDiv [Nonempty (ProbabilityMeasure Y)]
    {T : Measure X → Measure Y → ℝ≥0∞} {D : Measure Y → Measure Y → ℝ≥0∞}
    {ε : ℝ≥0} (hε : 0 < ε) (P : Measure X) (Q : Measure Y) :
    (ε : ℝ≥0∞)⁻¹ * proxOTDiv T D ε P Q =
      ⨅ R : ProbabilityMeasure Y, ((ε : ℝ≥0∞)⁻¹ * T P (R : Measure Y) + D (R : Measure Y) Q) := by
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  have hεtop : (ε : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  rw [proxOTDiv_def, ENNReal.mul_iInf (fun h ↦ absurd h (ENNReal.inv_ne_top.mpr hε0))]
  refine iInf_congr fun R ↦ ?_
  rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel hε0 hεtop, one_mul]

/-- For `0 < p < ∞` with jointly measurable `edist`, `proxWassersteinDiv p D ε` agrees with
`proxCostOTDiv (edist ^ p) D ε`. -/
theorem proxWassersteinDiv_eq_proxCostOTDiv [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (D : Measure X → Measure X → ℝ≥0∞)
    (ε : ℝ≥0) (P Q : Measure X) :
    proxWassersteinDiv p D ε P Q =
      proxCostOTDiv (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) D ε P Q := by
  rw [proxWassersteinDiv_def, proxCostOTDiv_def, proxOTDiv_def, proxOTDiv_def]
  refine iInf_congr fun R ↦ ?_
  rw [TauCeti.wassersteinEDist_rpow_eq_transportCost hd hp0 hp]

/-- For `0 < p < ∞` with jointly measurable `edist`, `proxWassersteinKLDiv p ε` agrees with
`proxKLDiv (edist ^ p) ε`. -/
theorem proxWassersteinKLDiv_eq_proxKLDiv [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (ε : ℝ≥0) (P Q : Measure X) :
    proxWassersteinKLDiv p ε P Q =
      proxKLDiv (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) ε P Q :=
  proxWassersteinDiv_eq_proxCostOTDiv hd hp0 hp klDiv ε P Q

end Definitions

section Admissibility

variable {X Y : Type*}

/-- Admissibility condition `φ(x) + ψ(y) ≤ c(x, y)` for a pair of real-valued potentials relative
to an extended nonnegative cost `c : X × Y → ℝ≥0∞`. -/
def DualAdmissible (c : X × Y → ℝ≥0∞) (φ : X → ℝ) (ψ : Y → ℝ) : Prop :=
  ∀ x y, ((φ x + ψ y : ℝ) : EReal) ≤ (c (x, y) : EReal)

@[simp]
theorem dualAdmissible_iff (c : X × Y → ℝ≥0∞) (φ : X → ℝ) (ψ : Y → ℝ) :
    DualAdmissible c φ ψ ↔ ∀ x y, ((φ x + ψ y : ℝ) : EReal) ≤ (c (x, y) : EReal) :=
  Iff.rfl

/-- Admissibility for a real-valued cost `c : X × Y → ℝ`. -/
def DualAdmissibleReal (c : X × Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) : Prop :=
  ∀ x y, φ x + ψ y ≤ c (x, y)

@[simp]
theorem dualAdmissibleReal_iff (c : X × Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) :
    DualAdmissibleReal c φ ψ ↔ ∀ x y, φ x + ψ y ≤ c (x, y) :=
  Iff.rfl

theorem dualAdmissible_ofReal_iff {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) (φ : X → ℝ) (ψ : Y → ℝ) :
    DualAdmissible (fun z ↦ ENNReal.ofReal (c z)) φ ψ ↔ DualAdmissibleReal c φ ψ := by
  have hcoe : ∀ z, ((ENNReal.ofReal (c z) : ℝ≥0∞) : EReal) = (c z : EReal) := fun z ↦ by
    rw [ENNReal.ofReal_eq_coe_nnreal (hc z)]
    exact EReal.coe_ennreal_toReal (ENNReal.coe_ne_top) |>.symm.trans (by simp)
  constructor
  · intro h x y
    have hxy := h x y
    dsimp only at hxy
    rw [hcoe] at hxy
    exact EReal.coe_le_coe_iff.mp hxy
  · intro h x y
    dsimp only
    rw [hcoe]
    exact EReal.coe_le_coe_iff.mpr (h x y)

end Admissibility

section DualDefinitions

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The dual variational objective `E_P[φ] - ε log E_Q[exp (-ψ / ε)]` for the proximal OT KL
divergence. -/
noncomputable def dualObj (ε : ℝ≥0) (P : Measure X) (Q : Measure Y)
    (φ : X → ℝ) (ψ : Y → ℝ) : ℝ :=
  (∫ x, φ x ∂P) - (ε : ℝ) * Real.log (∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q)

theorem dualObj_def (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) (φ : X → ℝ) (ψ : Y → ℝ) :
    dualObj ε P Q φ ψ =
      (∫ x, φ x ∂P) - (ε : ℝ) * Real.log (∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q) := by
  rfl

/-- The dual variational supremum over pairs of bounded continuous potentials
`(φ, ψ) ∈ C_b(X) × C_b(Y)` satisfying `φ ⊕ ψ ≤ c`. -/
noncomputable def dualSupBounded [TopologicalSpace X] [TopologicalSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) : ℝ≥0∞ :=
  ⨆ (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ) (_ : DualAdmissible c φ ψ),
    ENNReal.ofReal (dualObj ε P Q φ ψ)

theorem dualSupBounded_def [TopologicalSpace X] [TopologicalSpace Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) :
    dualSupBounded c ε P Q =
      ⨆ (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ) (_ : DualAdmissible c φ ψ),
        ENNReal.ofReal (dualObj ε P Q φ ψ) := by
  rfl

private theorem integral_exp_pos {Q : Measure Y} [IsProbabilityMeasure Q]
    {g : Y → ℝ} (hg : Integrable (fun y ↦ Real.exp (g y)) Q) :
    0 < ∫ y, Real.exp (g y) ∂Q := by
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (Real.exp_pos _).le) hg]
  have hsupp : Function.support (fun y ↦ Real.exp (g y)) = Set.univ := by
    ext y
    simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Shift invariance of `dualObj`: replacing `(φ, ψ)` by `(φ + a, ψ - a)` preserves `dualObj`
for probability measures `P`, `Q` and `ε > 0`. -/
theorem dualObj_add_const_sub_const {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    {φ : X → ℝ} {ψ : Y → ℝ} (hφ : Integrable φ P)
    (hψ_exp : Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q) (a : ℝ) :
    dualObj ε P Q (fun x ↦ φ x + a) (fun y ↦ ψ y - a) = dualObj ε P Q φ ψ := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hpos : 0 < ∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q := integral_exp_pos hψ_exp
  rw [dualObj_def, dualObj_def]
  rw [integral_add hφ (integrable_const a), integral_const, probReal_univ, one_smul]
  have hexp : (fun y ↦ Real.exp (-((ψ y - a)) / (ε : ℝ))) =
      fun y ↦ Real.exp (a / (ε : ℝ)) * Real.exp (-(ψ y) / (ε : ℝ)) := by
    ext y
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  field_simp [hεr.ne']
  ring

/-- Monotonicity of `dualObj` in both potentials `φ` and `ψ`. -/
theorem dualObj_mono {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure Q]
    {φ₁ φ₂ : X → ℝ} {ψ₁ ψ₂ : Y → ℝ}
    (hφ₁ : Integrable φ₁ P) (hφ₂ : Integrable φ₂ P)
    (hψ₁ : Integrable (fun y ↦ Real.exp (-(ψ₁ y) / (ε : ℝ))) Q)
    (hψ₂ : Integrable (fun y ↦ Real.exp (-(ψ₂ y) / (ε : ℝ))) Q)
    (hφ : ∀ x, φ₁ x ≤ φ₂ x) (hψ : ∀ y, ψ₁ y ≤ ψ₂ y) :
    dualObj ε P Q φ₁ ψ₁ ≤ dualObj ε P Q φ₂ ψ₂ := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  rw [dualObj_def, dualObj_def]
  have hIφ : ∫ x, φ₁ x ∂P ≤ ∫ x, φ₂ x ∂P := integral_mono hφ₁ hφ₂ hφ
  have hIψ_pos : 0 < ∫ y, Real.exp (-(ψ₂ y) / (ε : ℝ)) ∂Q := integral_exp_pos hψ₂
  have hIψ : ∫ y, Real.exp (-(ψ₂ y) / (ε : ℝ)) ∂Q ≤ ∫ y, Real.exp (-(ψ₁ y) / (ε : ℝ)) ∂Q := by
    refine integral_mono hψ₂ hψ₁ fun y ↦ Real.exp_le_exp.mpr ?_
    exact div_le_div_of_nonneg_right (neg_le_neg (hψ y)) hεr.le
  have hlog : Real.log (∫ y, Real.exp (-(ψ₂ y) / (ε : ℝ)) ∂Q) ≤
      Real.log (∫ y, Real.exp (-(ψ₁ y) / (ε : ℝ)) ∂Q) :=
    Real.log_le_log hIψ_pos hIψ
  nlinarith

end DualDefinitions

section Assumptions

/-- A functional `F : Measure X → Measure X → ℝ≥0∞` is a **divergence** on probability measures
if it vanishes if and only if the two probability measures coincide (nonnegativity is automatic
in `ℝ≥0∞`). -/
def IsDivergence {X : Type*} [MeasurableSpace X] (F : Measure X → Measure X → ℝ≥0∞) : Prop :=
  ∀ P Q : ProbabilityMeasure X, F (P : Measure X) (Q : Measure X) = 0 ↔ P = Q

@[simp]
theorem isDivergence_iff {X : Type*} [MeasurableSpace X] (F : Measure X → Measure X → ℝ≥0∞) :
    IsDivergence F ↔ ∀ P Q : ProbabilityMeasure X, F (P : Measure X) (Q : Measure X) = 0 ↔ P = Q :=
  Iff.rfl

theorem IsDivergence.self {X : Type*} [MeasurableSpace X] {F : Measure X → Measure X → ℝ≥0∞}
    (hF : IsDivergence F) (P : ProbabilityMeasure X) : F (P : Measure X) (P : Measure X) = 0 :=
  (hF P P).2 rfl

/-- **Assumption A-T** (Section 2.2): the transport functional `T` is a divergence on probability
measures that is jointly convex and jointly weakly lower semicontinuous. -/
structure AssumptionAT {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (T : Measure X → Measure X → ℝ≥0∞) : Prop where
  /-- `T` is a divergence on probability measures. -/
  isDivergence : IsDivergence T
  /-- `T` is jointly convex on pairs of probability measures. -/
  convex : ∀ (P₁ P₂ Q₁ Q₂ : ProbabilityMeasure X) (a b : ℝ≥0), a + b = 1 →
    T (a • (P₁ : Measure X) + b • (P₂ : Measure X))
      (a • (Q₁ : Measure X) + b • (Q₂ : Measure X)) ≤
      (a : ℝ≥0∞) * T (P₁ : Measure X) (Q₁ : Measure X) +
        (b : ℝ≥0∞) * T (P₂ : Measure X) (Q₂ : Measure X)
  /-- `(P, Q) ↦ T(P, Q)` is jointly weakly lower semicontinuous on `ProbabilityMeasure X`. -/
  lowerSemicontinuous :
    LowerSemicontinuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      T (p.1 : Measure X) (p.2 : Measure X))

/-- **Assumption A-D** (Section 2.2): the information divergence `D` is a jointly convex, jointly
weakly lower semicontinuous divergence whose sublevel sets `{R | D(R ‖ Q) ≤ α}` are weakly
precompact for every fixed `Q` and finite `α`, and which is strictly convex in its first argument
on its finite domain. -/
structure AssumptionAD {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (D : Measure Y → Measure Y → ℝ≥0∞) : Prop where
  /-- `D` is a divergence on probability measures. -/
  isDivergence : IsDivergence D
  /-- `D` is jointly convex on pairs of probability measures. -/
  convex : ∀ (R₁ R₂ Q₁ Q₂ : ProbabilityMeasure Y) (a b : ℝ≥0), a + b = 1 →
    D (a • (R₁ : Measure Y) + b • (R₂ : Measure Y))
      (a • (Q₁ : Measure Y) + b • (Q₂ : Measure Y)) ≤
      (a : ℝ≥0∞) * D (R₁ : Measure Y) (Q₁ : Measure Y) +
        (b : ℝ≥0∞) * D (R₂ : Measure Y) (Q₂ : Measure Y)
  /-- `(R, Q) ↦ D(R ‖ Q)` is jointly weakly lower semicontinuous on `ProbabilityMeasure Y`. -/
  lowerSemicontinuous :
    LowerSemicontinuous (fun p : ProbabilityMeasure Y × ProbabilityMeasure Y ↦
      D (p.1 : Measure Y) (p.2 : Measure Y))
  /-- For every fixed `Q` and finite threshold `α`, the sublevel set `{R | D(R ‖ Q) ≤ α}` is
  weakly precompact. -/
  isCompact_closure_sublevel : ∀ (Q : ProbabilityMeasure Y) (α : ℝ≥0),
    IsCompact (closure {R : ProbabilityMeasure Y | D (R : Measure Y) (Q : Measure Y) ≤ α})
  /-- `R ↦ D(R ‖ Q)` is strictly convex on its finite domain for every fixed `Q`. -/
  strictConvex_left : ∀ (R₁ R₂ Q : ProbabilityMeasure Y) (a b : ℝ≥0),
    0 < a → 0 < b → a + b = 1 →
    D (R₁ : Measure Y) (Q : Measure Y) ≠ ∞ →
    D (R₂ : Measure Y) (Q : Measure Y) ≠ ∞ →
    R₁ ≠ R₂ →
    D (a • (R₁ : Measure Y) + b • (R₂ : Measure Y)) (Q : Measure Y) <
      (a : ℝ≥0∞) * D (R₁ : Measure Y) (Q : Measure Y) +
        (b : ℝ≥0∞) * D (R₂ : Measure Y) (Q : Measure Y)

/-- Uniform weak precompactness of sublevel sets of `D` over weakly compact families of reference
measures `Q`. This sharp strengthening of fixed-`Q` precompactness in `AssumptionAD` yields joint
weak lower semicontinuity of `proxOTDiv` in `(P, Q)` and holds unconditionally for KL divergence
on Polish spaces. -/
def HasUniformCompactSublevels {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (D : Measure Y → Measure Y → ℝ≥0∞) : Prop :=
  ∀ (K : Set (ProbabilityMeasure Y)), IsCompact K → ∀ (α : ℝ≥0),
    IsCompact (closure {R : ProbabilityMeasure Y |
      ∃ Q ∈ K, D (R : Measure Y) (Q : Measure Y) ≤ α})

@[simp]
theorem hasUniformCompactSublevels_iff {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (D : Measure Y → Measure Y → ℝ≥0∞) :
    HasUniformCompactSublevels D ↔
      ∀ (K : Set (ProbabilityMeasure Y)), IsCompact K → ∀ (α : ℝ≥0),
        IsCompact (closure {R : ProbabilityMeasure Y |
          ∃ Q ∈ K, D (R : Measure Y) (Q : Measure Y) ≤ α}) :=
  Iff.rfl

/-- Convex combinations of two probability measures with `a + b = 1` are probability measures. -/
theorem isProbabilityMeasure_smul_add_smul {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure (a • μ + b • ν) := by
  constructor
  change (a : ℝ≥0∞) * μ Set.univ + (b : ℝ≥0∞) * ν Set.univ = 1
  rw [measure_univ, measure_univ, mul_one, mul_one]
  exact_mod_cast hab

end Assumptions

section CanonicalInstances

/-- **KL divergence satisfies `HasUniformCompactSublevels`** on every Polish Borel space. -/
theorem klDiv_hasUniformCompactSublevels {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    HasUniformCompactSublevels (klDiv (α := Y)) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  intro K hK α
  have hK_cl : IsCompact (closure K) := by
    rw [hK.isClosed.closure_eq]
    exact hK
  have hK_tight : IsTightMeasureSet {((Q : ProbabilityMeasure Y) : Measure Y) | Q ∈ K} :=
    isTightMeasureSet_of_isCompact_closure hK_cl
  refine isCompact_closure_of_isTightMeasureSet ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hK_tight ⊢
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  set t := ((α : ℝ) + 1) / ε.toReal with ht_def
  have hα1 : 0 < (α : ℝ) + 1 := by positivity
  have ht : 0 < t := div_pos hα1 he
  obtain ⟨C, hC, hKC⟩ := hK_tight (ENNReal.ofReal (Real.exp (-t)))
    (ENNReal.ofReal_pos.2 (Real.exp_pos _))
  refine ⟨C, hC, ?_⟩
  rintro _ ⟨R, ⟨Q, hQK, hkl⟩, rfl⟩
  have hQs : (Q : Measure Y).real Cᶜ ≤ Real.exp (-t) :=
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hKC (Q : Measure Y) ⟨Q, hQK, rfl⟩)
  have h1 : (Real.exp t - 1) * (Q : Measure Y).real Cᶜ ≤ 1 :=
    calc (Real.exp t - 1) * (Q : Measure Y).real Cᶜ
        ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul (sub_le_self _ zero_le_one) hQs measureReal_nonneg (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : t * (R : Measure Y).real Cᶜ - (Real.exp t - 1) * (Q : Measure Y).real Cᶜ ≤ (α : ℝ) :=
    (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).1
      ((TauCeti.ofReal_mul_measureReal_sub_le_klDiv t).trans hkl)
  have h3 : (R : Measure Y).real Cᶜ ≤ ε.toReal := by
    rw [← div_div_cancel₀ (a := (α : ℝ) + 1) (b := ε.toReal) hα1.ne', ← ht_def, le_div_iff₀ ht]
    linarith
  rw [← ENNReal.ofReal_toReal hε', ← ENNReal.ofReal_toReal (measure_ne_top (R : Measure Y) Cᶜ)]
  exact ENNReal.ofReal_le_ofReal h3

/-- **KL divergence satisfies `AssumptionAD`** on every Polish Borel space. -/
theorem klDiv_assumptionAD {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] :
    AssumptionAD (klDiv (α := Y)) where
  isDivergence := fun P Q ↦ by
    rw [klDiv_eq_zero_iff, ProbabilityMeasure.toMeasure_injective.eq_iff]
  convex := fun R₁ R₂ Q₁ Q₂ a b hab ↦
    klDiv_smul_add_smul_le_add (μ₁ := (R₁ : Measure Y)) (μ₂ := (R₂ : Measure Y))
      (ν₁ := (Q₁ : Measure Y)) (ν₂ := (Q₂ : Measure Y)) hab
  lowerSemicontinuous := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure
  isCompact_closure_sublevel := fun Q α ↦ by
    have h := klDiv_hasUniformCompactSublevels (Y := Y) {Q} isCompact_singleton α
    simpa only [Set.mem_singleton_iff, exists_eq_left] using h
  strictConvex_left := fun R₁ R₂ Q a b ha hb hab h₁ h₂ hne ↦ by
    have hne' : (R₁ : Measure Y) ≠ (R₂ : Measure Y) :=
      fun h ↦ hne (ProbabilityMeasure.toMeasure_injective h)
    exact TauCeti.klDiv_smul_add_smul_lt ha hb hab h₁ h₂ hne'

/-- **Kantorovich transport cost satisfies `AssumptionAT`** on a Polish Borel space whenever the
ground cost `c : X × X → ℝ≥0∞` is lower semicontinuous and vanishes precisely on the diagonal. -/
theorem transportCost_assumptionAT {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {c : X × X → ℝ≥0∞}
    (hc_lsc : LowerSemicontinuous c) (hc_diag : ∀ x y, c (x, y) = 0 ↔ x = y) :
    AssumptionAT (TauCeti.transportCost c) where
  isDivergence := fun P Q ↦ by
    constructor
    · intro h0
      obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling (P : Measure X) (Q : Measure X) hc_lsc
      have hint : ∫⁻ z, c z ∂π = 0 := hπ.lintegral_eq.trans h0
      have hae0 : c =ᵐ[π] 0 := (lintegral_eq_zero_iff hc_lsc.measurable).1 hint
      have hae_eq : ∀ᵐ z : X × X ∂π, z.1 = z.2 :=
        hae0.mono fun z hz ↦ (hc_diag z.1 z.2).1 hz
      apply ProbabilityMeasure.toMeasure_injective
      have hfst : π.map Prod.fst = (P : Measure X) := hπ.toIsCoupling.fst_eq
      have hsnd : π.map Prod.snd = (Q : Measure X) := hπ.toIsCoupling.snd_eq
      rw [← hfst, ← hsnd]
      exact Measure.map_congr hae_eq
    · rintro rfl
      have hdiag : TauCeti.IsCoupling (TauCeti.graphPlan id (P : Measure X))
          (P : Measure X) (P : Measure X) :=
        TauCeti.isCoupling_graphPlan_id (P : Measure X)
      refine le_antisymm ?_ zero_le
      calc TauCeti.transportCost c (P : Measure X) (P : Measure X)
          ≤ ∫⁻ z, c z ∂(TauCeti.graphPlan id (P : Measure X)) :=
            TauCeti.transportCost_le_lintegral hdiag c
        _ = ∫⁻ x, c (x, x) ∂(P : Measure X) := by
            simpa using TauCeti.lintegral_graphPlan (T := id) (μ := (P : Measure X))
              measurable_id.aemeasurable hc_lsc.measurable.aemeasurable
        _ = 0 := by
            have hzero : (fun x : X ↦ c (x, x)) = fun _ ↦ 0 := funext fun x ↦ (hc_diag x x).2 rfl
            rw [hzero, lintegral_zero]
  convex := fun P₁ P₂ Q₁ Q₂ a b _ ↦ by
    have hsmul : ∀ (r : ℝ≥0) (μ : Measure X), r • μ = (r : ℝ≥0∞) • μ := fun _ _ ↦ rfl
    simp only [hsmul]
    calc TauCeti.transportCost c
            ((a : ℝ≥0∞) • (P₁ : Measure X) + (b : ℝ≥0∞) • (P₂ : Measure X))
            ((a : ℝ≥0∞) • (Q₁ : Measure X) + (b : ℝ≥0∞) • (Q₂ : Measure X))
        ≤ TauCeti.transportCost c ((a : ℝ≥0∞) • (P₁ : Measure X)) ((a : ℝ≥0∞) • (Q₁ : Measure X)) +
          TauCeti.transportCost c ((b : ℝ≥0∞) • (P₂ : Measure X)) ((b : ℝ≥0∞) • (Q₂ : Measure X)) :=
          TauCeti.transportCost_add_le c _ _ _ _
      _ = (a : ℝ≥0∞) * TauCeti.transportCost c (P₁ : Measure X) (Q₁ : Measure X) +
          (b : ℝ≥0∞) * TauCeti.transportCost c (P₂ : Measure X) (Q₂ : Measure X) := by
          rw [TauCeti.transportCost_smul ENNReal.coe_ne_top,
            TauCeti.transportCost_smul ENNReal.coe_ne_top]
  lowerSemicontinuous := TauCeti.lowerSemicontinuous_transportCost hc_lsc

/-- **The `p`-Wasserstein power cost `W_p^p` satisfies `AssumptionAT`** on a Polish metric space
for every `0 < p < ∞`. -/
theorem wasserstein_assumptionAT {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    AssumptionAT (fun μ ν : Measure X ↦ TauCeti.wassersteinEDist p μ ν ^ p.toReal) := by
  have hd : Measurable fun z : X × X ↦ edist z.1 z.2 := continuous_edist.measurable
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hc_lsc : LowerSemicontinuous fun z : X × X ↦ edist z.1 z.2 ^ p.toReal :=
    (ENNReal.continuous_rpow_const.comp continuous_edist).lowerSemicontinuous
  have hc_diag : ∀ x y : X, edist x y ^ p.toReal = 0 ↔ x = y := by
    intro x y
    rw [ENNReal.rpow_eq_zero_iff]
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, hneg⟩)
      · exact eq_of_edist_eq_zero h0
      · linarith
    · rintro rfl
      exact Or.inl ⟨edist_self x, hpos⟩
  have hAT := transportCost_assumptionAT hc_lsc hc_diag
  have heq : (fun μ ν : Measure X ↦ TauCeti.wassersteinEDist p μ ν ^ p.toReal) =
      TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) := by
    ext μ ν
    exact TauCeti.wassersteinEDist_rpow_eq_transportCost hd hp0 hp μ ν
  rw [heq]
  exact hAT

end CanonicalInstances

end Papers.arxiv_2505_12097
