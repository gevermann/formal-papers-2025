module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Bakary Junior Siriki, Adama Coulibaly,
   "Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time
   Delay", arXiv:2512.18179 (v1), https://arxiv.org/abs/2512.18179. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.DegenerateClamped
public import PaperLib.Analysis.Sobolev.DegenerateRellich
public import Papers.arxiv_2512_18179.StabilizationConstants

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted Beam Functional Spaces, Gauss–Green Formulae, and Flux Regularity

Paper-level wrappers and estimates for the degenerate Euler–Bernoulli Sobolev spaces
$V_\sigma^2(0, 1)$, $H_\sigma^2(0, 1)$, $H_{\sigma,0}^2(0, 1)$, $Q_\sigma(0, 1)$,
$Q_{\sigma,0}(0, 1)$, and the repaired axial-flux regularity space $Q_{\sigma,q,0}(0, 1)$
from `arXiv:2512.18179v1`, proved under standard Lean axioms.

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* `eq:6`–`eq:9`, `eq:15` (lines 153–184, 261–267): `BeamV2`, `BeamH2`, `BeamH2Zero`.
* Remark `2r1` (`eq:11`–`eq:12`, lines 240–247): `BeamH2.norm_valueL_sq_le_div_q0`,
  `BeamH2Zero.norm_valueL_sq_le_div_q0`, `BeamH2Zero.derivOneL_sq_le_weighted`.
* `eq:13`–`eq:16` (lines 250–274): `InQSigma`, `InQSigmaZero`, sharp Gauss–Green identities
  `gauss_green_of_isWeaklyDegenerate`, `gauss_green_of_isStronglyDegenerate`, and Case-1
  disproofs `gauss_green_eq14_disproof_sd`, `gauss_green_eq14_disproof_wd`.
* Repaired `eq:22` / Prop. 1 / Prop. 4 flux space (`Q_{σ,q,0}`): `InQSigmaQZero`,
  `qSigmaQZeroSubmodule`, `InQSigmaQZero.moment`, `InQSigmaQZero.flux`,
  `InQSigmaQZero.integral_gradient_flux_mul_valueL`, and
  `InQSigmaQZero.exists_moment_h2_subinterval`.

## Formalization Notes

* Eq. (14) (`a2.tex:255`) omits `+(σ u'')'(1) v(1)` on `Q_σ(0, 1) × H_σ^2(0, 1)` whenever
  `v(1) ≠ 0`, refuted by `gauss_green_eq14_disproof_sd` (`σ(x) = x`, `u(x) = x^2`, `v(x) = x`)
  and `gauss_green_eq14_disproof_wd` (`σ(x) = x^{1/2}`, `u(x) = x^4`, `v(x) = x`).
* When `q > 0`, weak solutions of `(σ u'')'' - (q u')' ∈ L^2` satisfy `σ u'' ∈ H^1(0, 1)` and
  `(σ u'')' - q u' ∈ H^1(0, 1)` (`InQSigmaQZero`), together with interior `σ u'' ∈ H^2(a, 1)` on
  every `(a, 1)` (`0 < a < 1`), rather than global `σ u'' ∈ H^2(0, 1)` near `x = 0`.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

local instance instFactOneLeTwoFS : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsFiniteMeasureIoo01FS :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

/-! ### 1. Weighted Sobolev Spaces `V_σ^2`, `H_σ^2`, `H_{σ,0}^2` (`eq:6`–`eq:9`, `eq:15`) -/

/-- Weighted second-order Sobolev space `V_σ^2(0, 1)` (`eq:6`–`eq:8`). -/
abbrev BeamV2 {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) : Type := DegenerateH2 hσ

/-- Pinned weighted Sobolev space `H_σ^2(0, 1) = {u ∈ V_σ^2(0, 1) : u(0) = 0}` (`eq:9`). -/
abbrev BeamH2 {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) : Type :=
  ↥(degenerateH2PinnedSubmodule hσ).toSubmodule

/-- Left-clamped weighted Sobolev space `H_{σ,0}^2(0, 1)` (`eq:15`). -/
abbrev BeamH2Zero {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) : Type := DegenerateH2Clamped hσ

/-- One-dimensional Sobolev space `H^1(0, 1) = W^{1, 2}(0, 1)`. -/
abbrev W1H1 : Type := TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2

namespace BeamH2

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

/-- Continuous linear inclusion `BeamH2 hσ →L[ℝ] BeamV2 hσ`. -/
def toDegenerateH2L : BeamH2 hσ →L[ℝ] BeamV2 hσ :=
  (degenerateH2PinnedSubmodule hσ).toSubmodule.subtypeL

/-- Construct an element of `BeamH2 hσ` from `u : BeamV2 hσ` satisfying `u(0) = 0`. -/
def ofPinned (u : BeamV2 hσ) (hu0 : DegenerateH2.evalZeroL u = 0) : BeamH2 hσ :=
  ⟨u, (mem_degenerateH2PinnedSubmodule_iff hσ u).mpr hu0⟩

@[simp] theorem toDegenerateH2L_ofPinned (u : BeamV2 hσ) (hu0 : DegenerateH2.evalZeroL u = 0) :
    toDegenerateH2L (ofPinned u hu0) = u := by
  simp [toDegenerateH2L, ofPinned]

/-- Every element of `BeamH2 hσ` vanishes at `x = 0`. -/
theorem evalZero_eq_zero (u : BeamH2 hσ) : DegenerateH2.evalZeroL (toDegenerateH2L u) = 0 :=
  (mem_degenerateH2PinnedSubmodule_iff hσ u.1).mp u.2

/-- Poincaré-type `L^2` bound and axial-weighted gradient bound (`eq:11`) on `H_σ^2(0, 1)`. -/
theorem norm_valueL_sq_le_div_q0 (u : BeamH2 hσ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    ‖DegenerateH2.valueL (toDegenerateH2L u)‖ ^ 2 ≤
        ‖DegenerateH2.derivL (toDegenerateH2L u)‖ ^ 2 ∧
      ‖DegenerateH2.derivL (toDegenerateH2L u)‖ ^ 2 ≤
        (1 / q₀) * ‖mulSqrtAxialL q hq (DegenerateH2.derivL (toDegenerateH2L u))‖ ^ 2 := by
  have hv := DegenerateH2.norm_valueL_sq_le_norm_derivL_sq_of_evalZero_eq_zero
    (toDegenerateH2L u) u.evalZero_eq_zero
  have hq' := mul_norm_sq_le_norm_mulSqrtAxialL_sq q hq (DegenerateH2.derivL (toDegenerateH2L u))
  have hdiv : ‖DegenerateH2.derivL (toDegenerateH2L u)‖ ^ 2 ≤
      (1 / q₀) * ‖mulSqrtAxialL q hq (DegenerateH2.derivL (toDegenerateH2L u))‖ ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ hq.q₀_pos, mul_comm]; exact hq'
  exact ⟨hv, hdiv⟩

/-- Right-endpoint slope bound (`eq:12`) on `H_σ^2(0, 1)`. -/
theorem derivOneL_sq_le_weighted (u : BeamH2 hσ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    (DegenerateH2.derivOneL (toDegenerateH2L u)) ^ 2 ≤
      2 * ((1 / q₀) * ‖mulSqrtAxialL q hq (DegenerateH2.derivL (toDegenerateH2L u))‖ ^ 2 +
        ‖DegenerateH2.weightedSecondDerivL (toDegenerateH2L u)‖ ^ 2 /
          (σ 1 * (2 - degeneracyConst σ))) := by
  have h1 := DegenerateH2.derivOneL_sq_le (toDegenerateH2L u)
  have h2 := (norm_valueL_sq_le_div_q0 u hq).2
  linarith

end BeamH2

namespace BeamH2Zero

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

/-- Continuous linear inclusion `BeamH2Zero hσ →L[ℝ] BeamH2 hσ`. -/
def toBeamH2L : BeamH2Zero hσ →L[ℝ] BeamH2 hσ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ BeamH2.ofPinned u.toDegenerateH2L u.evalZero_eq_zero
      map_add' := fun x y ↦ by
        apply Subtype.ext
        change (x + y).toDegenerateH2L = x.toDegenerateH2L + y.toDegenerateH2L
        exact map_add DegenerateH2Clamped.toDegenerateH2L x y
      map_smul' := fun c x ↦ by
        apply Subtype.ext
        change (c • x).toDegenerateH2L = c • x.toDegenerateH2L
        exact map_smul DegenerateH2Clamped.toDegenerateH2L c x }
    1 fun u ↦ by
      rw [one_mul]
      change ‖u.toDegenerateH2L‖ ≤ ‖u‖
      exact (DegenerateH2Clamped.norm_toDegenerateH2L u).le

@[simp] theorem toDegenerateH2L_toBeamH2L (u : BeamH2Zero hσ) :
    BeamH2.toDegenerateH2L (toBeamH2L u) = u.toDegenerateH2L := by
  simp [toBeamH2L, BeamH2.toDegenerateH2L, BeamH2.ofPinned]

/-- Poincaré bound `‖u‖_{L^2}^2 ≤ ‖u'‖_{L^2}^2 ≤ (1/q₀) ‖√q u'‖_{L^2}^2` (`eq:11`). -/
theorem norm_valueL_sq_le_div_q0 (u : BeamH2Zero hσ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    ‖u.valueL‖ ^ 2 ≤ ‖u.derivL‖ ^ 2 ∧
      ‖u.derivL‖ ^ 2 ≤ (1 / q₀) * ‖mulSqrtAxialL q hq u.derivL‖ ^ 2 := by
  simpa only [DegenerateH2Clamped.valueL_eq, DegenerateH2Clamped.derivL_eq,
    ← toDegenerateH2L_toBeamH2L u] using BeamH2.norm_valueL_sq_le_div_q0 (toBeamH2L u) hq

/-- Sharp half-constant Poincaré bound `‖u‖_{L^2}^2 ≤ (1 / (2 q₀)) ‖√q u'‖_{L^2}^2` (`eq:54`,
`eq:60b`). -/
theorem norm_valueL_sq_le_half_div_q0 (u : BeamH2Zero hσ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    ‖u.valueL‖ ^ 2 ≤ (1 / (2 * q₀)) * ‖mulSqrtAxialL q hq u.derivL‖ ^ 2 := by
  have h1 := u.norm_valueL_sq_le_half_norm_derivL_sq
  have h2 := (norm_valueL_sq_le_div_q0 u hq).2
  have hmul : (1 / 2 : ℝ) * ((1 / q₀) * ‖mulSqrtAxialL q hq u.derivL‖ ^ 2) =
      (1 / (2 * q₀)) * ‖mulSqrtAxialL q hq u.derivL‖ ^ 2 := by ring
  linarith

/-- Right-endpoint deflection bound `u(1)^2 ≤ (1 / q₀) ‖√q u'‖_{L^2}^2` (`eq:58`). -/
theorem evalOneL_sq_le_div_q0 (u : BeamH2Zero hσ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    u.evalOneL ^ 2 ≤ (1 / q₀) * ‖mulSqrtAxialL q hq u.derivL‖ ^ 2 :=
  u.evalOneL_sq_le_norm_derivL_sq.trans (norm_valueL_sq_le_div_q0 u hq).2

/-- Right-endpoint slope bound (`eq:12`) on `H_{σ,0}^2(0, 1)`. -/
theorem derivOneL_sq_le_weighted (u : BeamH2Zero hσ) {q : W1Inf} {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) :
    u.derivOneL ^ 2 ≤
      2 * ((1 / q₀) * ‖mulSqrtAxialL q hq u.derivL‖ ^ 2 +
        ‖u.weightedSecondDerivL‖ ^ 2 / (σ 1 * (2 - degeneracyConst σ))) := by
  simpa only [DegenerateH2Clamped.derivOneL_eq, DegenerateH2Clamped.derivL_eq,
    DegenerateH2Clamped.weightedSecondDerivL_eq, ← toDegenerateH2L_toBeamH2L u] using
    BeamH2.derivOneL_sq_le_weighted (toBeamH2L u) hq

end BeamH2Zero

/-! ### 2. Classical `Q_σ`, `Q_{σ,0}` (`eq:13`–`eq:16`) and Case-1 `eq:14` Disproofs -/

/-- Literal domain `Q_σ(0, 1) = {u ∈ H_σ^2(0, 1) : σ u'' ∈ H^2(0, 1)}` (`eq:13`). -/
def InQSigma {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (u : BeamH2 hσ) : Prop :=
  ∃ M M' : W1H1,
    TauCeti.W1p.value M = DegenerateH2.weightedCurvatureL (BeamH2.toDegenerateH2L u) ∧
    TauCeti.W1p.value M' = TauCeti.W1p.gradient M

theorem inQSigma_iff {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (u : BeamH2 hσ) :
    InQSigma u ↔
      ∃ M M' : W1H1,
        TauCeti.W1p.value M = DegenerateH2.weightedCurvatureL (BeamH2.toDegenerateH2L u) ∧
        TauCeti.W1p.value M' = TauCeti.W1p.gradient M := Iff.rfl

theorem InQSigma.intro {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {u : BeamH2 hσ}
    (M M' : W1H1)
    (hM : TauCeti.W1p.value M = DegenerateH2.weightedCurvatureL (BeamH2.toDegenerateH2L u))
    (hM' : TauCeti.W1p.value M' = TauCeti.W1p.gradient M) : InQSigma u :=
  ⟨M, M', hM, hM'⟩

/-- Literal domain `Q_{σ,0}(0, 1)` (`eq:16`) incorporating `u'(0) = 0` under `(WD)` and
`(σ u'')(0) = 0` under `(SD)`. -/
def InQSigmaZero {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (u : BeamH2 hσ) : Prop :=
  InQSigma u ∧
    (∀ hwd : IsWeaklyDegenerate σ,
      DegenerateH2.derivZeroWL hwd (BeamH2.toDegenerateH2L u) = 0) ∧
    (IsStronglyDegenerate σ →
      ∀ M : W1H1,
        TauCeti.W1p.value M = DegenerateH2.weightedCurvatureL (BeamH2.toDegenerateH2L u) →
        wRep0 M = 0)

theorem inQSigmaZero_iff_of_isWeaklyDegenerate {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    (hwd : IsWeaklyDegenerate σ) (u : BeamH2 hσ) :
    InQSigmaZero u ↔
      InQSigma u ∧ DegenerateH2.derivZeroWL hwd (BeamH2.toDegenerateH2L u) = 0 := by
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2 hwd⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2, fun hsd ↦ ?_⟩⟩
  exact False.elim (hsd.not_isWeaklyDegenerate hwd)

theorem inQSigmaZero_iff_of_isStronglyDegenerate {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    (hsd : IsStronglyDegenerate σ) (u : BeamH2 hσ) :
    InQSigmaZero u ↔ InQSigma u := by
  refine ⟨And.left, fun h ↦ ⟨h, fun hwd ↦ False.elim (hsd.not_isWeaklyDegenerate hwd), ?_⟩⟩
  intro _ M hM
  rw [wRep0_apply]
  exact DegenerateH2.bendingMoment_zero_of_isStronglyDegenerate hsd
    (BeamH2.toDegenerateH2L u) M hM

private lemma integral_gradient_mul_valueL_pinned {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    (M' : W1H1) (v : BeamH2 hσ) :
    ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M' x *
        DegenerateH2.valueL (BeamH2.toDegenerateH2L v) x =
      wRep1 M' * DegenerateH2.evalOneL (BeamH2.toDegenerateH2L v) -
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value M' x *
          DegenerateH2.derivL (BeamH2.toDegenerateH2L v) x := by
  let vp := BeamH2.toDegenerateH2L v
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub (p := (2 : ℝ≥0∞))
    (q := (2 : ℝ≥0∞)) zero_lt_one (DegenerateH2.toW1pL vp) M'
  simp only [TauCeti.W1p.intervalTraceL_apply, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at hibp
  have hibp_swap :
      ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M' x *
          DegenerateH2.repL vp (projIcc 0 1 zero_le_one x) =
        wRep1 M' * DegenerateH2.evalOneL vp -
          ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value M' x * DegenerateH2.derivL vp x := by
    have hL :
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M' x *
            DegenerateH2.repL vp (projIcc 0 1 zero_le_one x) =
          ∫ x in Ioo (0 : ℝ) 1, DegenerateH2.repL vp (projIcc 0 1 zero_le_one x) *
            TauCeti.W1p.gradient M' x :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hR :
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value M' x * DegenerateH2.derivL vp x =
          ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.intervalRepresentativeL zero_lt_one M'
            (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (DegenerateH2.toW1pL vp) x := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one M'] with x hx
      rw [hx, DegenerateH2.derivL_apply_eq_w1p_gradient]
    have hev0 : DegenerateH2.repL vp ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
      rw [← DegenerateH2.evalZeroL_apply]; exact v.evalZero_eq_zero
    have hev1 : DegenerateH2.repL vp ⟨1, right_mem_Icc.2 zero_le_one⟩ =
        DegenerateH2.evalOneL vp := by
      rw [← DegenerateH2.evalOneL_apply]
    have hS :
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient (DegenerateH2.toW1pL vp) x *
            TauCeti.W1p.intervalRepresentativeL zero_lt_one M' (projIcc 0 1 zero_le_one x) =
          ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.intervalRepresentativeL zero_lt_one M'
            (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (DegenerateH2.toW1pL vp) x :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [← DegenerateH2.repL_def] at hibp
    rw [hL, hR, hibp, hS, hev0, hev1, wRep1_apply]; ring
  have hcongr :
      ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M' x * DegenerateH2.valueL vp x =
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M' x *
          DegenerateH2.repL vp (projIcc 0 1 zero_le_one x) := by
    refine integral_congr_ae ?_
    filter_upwards [DegenerateH2.valueL_ae_eq_repL vp] with x hx
    rw [hx]
  exact hcongr.trans hibp_swap

/-- Sharp Gauss–Green formula on `Q_σ(0, 1) × H_σ^2(0, 1)` under weak degeneracy, including the
missing boundary shear term `+wRep1 M' * evalOneL v = +(σ u'')'(1) v(1)` from `eq:14`. -/
theorem gauss_green_of_isWeaklyDegenerate {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    (hwd : IsWeaklyDegenerate σ) (u v : BeamH2 hσ) (M M' : W1H1)
    (hM : TauCeti.W1p.value M = DegenerateH2.weightedCurvatureL (BeamH2.toDegenerateH2L u))
    (hM' : TauCeti.W1p.value M' = TauCeti.W1p.gradient M) :
    ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M' x *
        DegenerateH2.valueL (BeamH2.toDegenerateH2L v) x =
      wRep1 M' * DegenerateH2.evalOneL (BeamH2.toDegenerateH2L v) -
        (wRep1 M * DegenerateH2.derivOneL (BeamH2.toDegenerateH2L v) -
          wRep0 M * DegenerateH2.derivZeroWL hwd (BeamH2.toDegenerateH2L v)) +
        ∫ x in Ioo (0 : ℝ) 1,
          DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L u) x *
            DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L v) x := by
  have h1 := integral_gradient_mul_valueL_pinned M' v
  have h2 := DegenerateH2.integral_bendingMoment_gradient_mul_derivL_of_isWeaklyDegenerate hwd
    (BeamH2.toDegenerateH2L u) (BeamH2.toDegenerateH2L v) M hM
  rw [← hM', ← wRep1_apply, ← wRep0_apply] at h2
  linarith

/-- Sharp Gauss–Green formula on `Q_σ(0, 1) × H_σ^2(0, 1)` under strong degeneracy (`(σ u'')(0) = 0`
automatically holds and `+wRep1 M' * evalOneL v` repairs `eq:14`). -/
theorem gauss_green_of_isStronglyDegenerate {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    (hsd : IsStronglyDegenerate σ) (u v : BeamH2 hσ) (M M' : W1H1)
    (hM : TauCeti.W1p.value M = DegenerateH2.weightedCurvatureL (BeamH2.toDegenerateH2L u))
    (hM' : TauCeti.W1p.value M' = TauCeti.W1p.gradient M) :
    ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M' x *
        DegenerateH2.valueL (BeamH2.toDegenerateH2L v) x =
      wRep1 M' * DegenerateH2.evalOneL (BeamH2.toDegenerateH2L v) -
        wRep1 M * DegenerateH2.derivOneL (BeamH2.toDegenerateH2L v) +
        ∫ x in Ioo (0 : ℝ) 1,
          DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L u) x *
            DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L v) x := by
  have h1 := integral_gradient_mul_valueL_pinned M' v
  have h2 := DegenerateH2.integral_bendingMoment_gradient_mul_derivL_of_isStronglyDegenerate hsd
    (BeamH2.toDegenerateH2L u) (BeamH2.toDegenerateH2L v) M hM
  rw [← hM', ← wRep1_apply] at h2
  linarith

private lemma deriv_deriv_pow_fun (n : ℕ) (x : ℝ) :
    deriv (deriv fun y : ℝ ↦ y ^ n) x = (n : ℝ) * ((n : ℝ) - 1) * x ^ (n - 2) := by
  have hd1 : deriv (fun y : ℝ ↦ y ^ n) = fun y : ℝ ↦ (n : ℝ) * y ^ (n - 1) := by
    ext y; simp
  rw [hd1]
  have hd2 := ((hasDerivAt_pow (n - 1) x).const_mul (n : ℝ)).deriv
  rw [hd2]; cases n with
  | zero => simp
  | succ m =>
      cases m with
      | zero => simp
      | succ k =>
          rw [show (Nat.succ (Nat.succ k) - 2) = k from rfl]
          simp only [Nat.succ_sub_one, Nat.cast_succ]
          ring

private lemma exists_w1h1_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ F : W1H1,
      (∀ t : Icc (0 : ℝ) 1, TauCeti.W1p.intervalRepresentativeL zero_lt_one F t = f t.1) ∧
      TauCeti.W1p.value F =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f ∧
      TauCeti.W1p.gradient F =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv f := by
  have hac : AbsolutelyContinuousOnInterval f 0 1 := hf.contDiffOn.absolutelyContinuousOnInterval
  have hcont_d : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hmem : MemLp (deriv f) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hcont_d.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨F, hval, hgrad⟩ := hac.exists_w1p_value_gradient_ae_eq hmem
  let fCont : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.1, hf.continuous.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one F = fCont := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one F fCont).2
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hm
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)]; rfl
  exact ⟨F, fun t ↦ congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) hrep, hval, hgrad⟩

private lemma lp_eq_of_ae_eq {f g : ℝ → ℝ} {F : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (h1 : (F : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f)
    (h2 : ∀ x ∈ Ioo (0 : ℝ) 1, f x = g x)
    {G : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (h3 : (G : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) : F = G := by
  apply Lp.ext
  filter_upwards [h1, h3, ae_restrict_mem measurableSet_Ioo] with x hx1 hx3 hm
  rw [hx1, h2 x hm, hx3]

/-- **Case-1 Disproof of literal Eq. (14) (`a2.tex:255`) in the strongly degenerate regime**:
`σ(x) = x`, `u(x) = x^2`, `v(x) = x` gives `∫_0^1 (σ u'')'' v = 0 ≠ -2 = -[σ u'' v']_0^1 +
∫_0^1 σ u'' v''`. -/
theorem gauss_green_eq14_disproof_sd :
    ¬ (∀ {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) (u v : BeamH2 hσ) (M M' : W1H1),
        TauCeti.W1p.value M =
          DegenerateH2.weightedCurvatureL (BeamH2.toDegenerateH2L u) →
        TauCeti.W1p.value M' = TauCeti.W1p.gradient M →
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M' x *
            DegenerateH2.valueL (BeamH2.toDegenerateH2L v) x =
          -(wRep1 M * DegenerateH2.derivOneL (BeamH2.toDegenerateH2L v) -
              wRep0 M * DegenerateH2.derivRep (BeamH2.toDegenerateH2L v) 0) +
            ∫ x in Ioo (0 : ℝ) 1,
              DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L u) x *
                DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L v) x) := by
  intro hall
  let σ : ℝ → ℝ := degPowerWeight 1 1
  have hsd : IsStronglyDegenerate σ :=
    isStronglyDegenerate_degPowerWeight zero_lt_one le_rfl (by norm_num)
  have hσ : IsDegenerateWeight σ := hsd.isDegenerateWeight
  let u0 : DegenerateH2 hσ := DegenerateH2.ofContDiff hσ (fun x : ℝ ↦ x ^ 2)
    (contDiff_id.pow 2)
  let v0 : DegenerateH2 hσ := DegenerateH2.ofContDiff hσ (fun x : ℝ ↦ x) contDiff_id
  let u : BeamH2 hσ := BeamH2.ofPinned u0 (by rw [DegenerateH2.evalZeroL_ofContDiff]; norm_num)
  let v : BeamH2 hσ := BeamH2.ofPinned v0 (by rw [DegenerateH2.evalZeroL_ofContDiff])
  obtain ⟨M, hM_rep, hM_val, hM_grad⟩ :=
    exists_w1h1_of_contDiff (f := fun x : ℝ ↦ 2 * x) (contDiff_const.mul contDiff_id)
  obtain ⟨M', hM'_rep, hM'_val, hM'_grad⟩ :=
    exists_w1h1_of_contDiff (f := fun _ : ℝ ↦ (2 : ℝ)) contDiff_const
  have hM_eq : TauCeti.W1p.value M =
      DegenerateH2.weightedCurvatureL (BeamH2.toDegenerateH2L u) := by
    rw [BeamH2.toDegenerateH2L_ofPinned]
    refine lp_eq_of_ae_eq hM_val (fun x hx ↦ ?_)
      (DegenerateH2.weightedCurvatureL_ofContDiff_ae hσ (fun y : ℝ ↦ y ^ 2) (contDiff_id.pow 2))
    dsimp only [σ]
    rw [degPowerWeight_of_nonneg 1 1 hx.1.le, Real.rpow_one, one_mul, deriv_deriv_pow_fun 2 x]
    norm_num; ring
  have hd_2x : deriv (fun x : ℝ ↦ 2 * x) = fun _ : ℝ ↦ (2 : ℝ) := by
    ext x; simp
  have hM'_eq : TauCeti.W1p.value M' = TauCeti.W1p.gradient M :=
    lp_eq_of_ae_eq hM'_val (fun x _ ↦ by rw [hd_2x]) hM_grad
  have heq := hall hσ u v M M' hM_eq hM'_eq
  have hM_1 : wRep1 M = 2 := by rw [wRep1_apply, hM_rep]; norm_num
  have hM_0 : wRep0 M = 0 := by rw [wRep0_apply, hM_rep]; norm_num
  have hdM' : deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := by ext; simp
  have hLHS : ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M' x *
      DegenerateH2.valueL (BeamH2.toDegenerateH2L v) x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hM'_grad] with x hx
    simp [hx, hdM']
  have hv1 : DegenerateH2.derivOneL (BeamH2.toDegenerateH2L v) = 1 := by
    rw [BeamH2.toDegenerateH2L_ofPinned]; dsimp only [v0]
    rw [DegenerateH2.derivOneL_ofContDiff, deriv_id'']
  have hv0 : DegenerateH2.derivRep (BeamH2.toDegenerateH2L v) 0 = 1 := by
    rw [BeamH2.toDegenerateH2L_ofPinned]; dsimp only [v0]
    rw [DegenerateH2.derivRep_ofContDiff _ _ _ (left_mem_Icc.2 zero_le_one), deriv_id'']
  have hddv : ∫ x in Ioo (0 : ℝ) 1,
      DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L u) x *
        DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L v) x = 0 := by
    dsimp only [u, v]
    simp only [BeamH2.toDegenerateH2L_ofPinned]; dsimp only [v0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [DegenerateH2.weightedSecondDerivL_ofContDiff_ae hσ (fun y : ℝ ↦ y) contDiff_id]
      with x hx
    simp [hx, deriv_id'']
  rw [hLHS, hM_1, hM_0, hv1, hv0, hddv] at heq
  norm_num at heq

private lemma hasDerivAt_max_zero_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max y 0 ^ p) (p * max x 0 ^ (p - 1)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ max y 0 ^ p) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      (eventually_lt_nhds hx).mono fun y hy ↦ by simp [max_eq_right hy.le, Real.zero_rpow hp0.ne']
    rw [max_eq_right hx.le, Real.zero_rpow hp1.ne', mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow hp1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, Real.zero_rpow hp0.ne', sub_zero]
    have hcont : Continuous (fun y : ℝ ↦ max y 0 ^ (p - 1)) :=
      (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp1.le
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hcont.continuousAt.continuousWithinAt.tendsto.trans_eq
          (congrArg 𝓝 (by simp [Real.zero_rpow hp1.ne'])))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [zero_add, max_eq_right hlt.le, Real.zero_rpow hp0.ne', smul_zero, norm_zero]
      exact Real.rpow_nonneg le_rfl (p - 1)
    · rw [zero_add, max_eq_left hgt.le, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_pos hgt, abs_of_nonneg (Real.rpow_nonneg hgt.le _), inv_mul_eq_div]
      have hsub : t ^ p / t = t ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hgt, Real.rpow_one]
        field_simp [hgt.ne']
      rw [hsub]
  · have hev : (fun y : ℝ ↦ max y 0 ^ p) =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ p :=
      (eventually_gt_nhds hx).mono fun y (hy : 0 < y) ↦ by simp [max_eq_left hy.le]
    rw [max_eq_left hx.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq hev

private lemma contDiff_one_const_mul_max_zero_rpow (c : ℝ) {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun x : ℝ ↦ c * max x 0 ^ p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ ((hasDerivAt_max_zero_rpow hp x).const_mul c).differentiableAt, ?_⟩
  have hd : deriv (fun x : ℝ ↦ c * max x 0 ^ p) =
      fun x : ℝ ↦ c * (p * max x 0 ^ (p - 1)) :=
    funext fun x ↦ ((hasDerivAt_max_zero_rpow hp x).const_mul c).deriv
  rw [hd]
  exact continuous_const.mul (continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le))

/-- **Case-1 Disproof of literal Eq. (14) (`a2.tex:255`) in the weakly degenerate regime**:
`σ(x) = x^{1/2}`, `u(x) = x^4`, `v(x) = x` gives `0 ≤ ∫_0^1 (σ u'')'' v = -12`, contradiction.
-/
theorem gauss_green_eq14_disproof_wd :
    ¬ (∀ {σ : ℝ → ℝ} (hwd : IsWeaklyDegenerate σ) (u v : BeamH2 hwd.isDegenerateWeight)
        (M M' : W1H1),
        TauCeti.W1p.value M =
          DegenerateH2.weightedCurvatureL (BeamH2.toDegenerateH2L u) →
        TauCeti.W1p.value M' = TauCeti.W1p.gradient M →
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M' x *
            DegenerateH2.valueL (BeamH2.toDegenerateH2L v) x =
          -(wRep1 M * DegenerateH2.derivOneL (BeamH2.toDegenerateH2L v) -
              wRep0 M * DegenerateH2.derivZeroWL hwd (BeamH2.toDegenerateH2L v)) +
            ∫ x in Ioo (0 : ℝ) 1,
              DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L u) x *
                DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L v) x) := by
  intro hall
  let σ : ℝ → ℝ := degPowerWeight 1 (1 / 2)
  have hwd : IsWeaklyDegenerate σ :=
    isWeaklyDegenerate_degPowerWeight zero_lt_one (by norm_num) (by norm_num)
  have hσ : IsDegenerateWeight σ := hwd.isDegenerateWeight
  let u0 : DegenerateH2 hσ := DegenerateH2.ofContDiff hσ (fun x : ℝ ↦ x ^ 4)
    (contDiff_id.pow 4)
  let v0 : DegenerateH2 hσ := DegenerateH2.ofContDiff hσ (fun x : ℝ ↦ x) contDiff_id
  let u : BeamH2 hσ := BeamH2.ofPinned u0 (by rw [DegenerateH2.evalZeroL_ofContDiff]; norm_num)
  let v : BeamH2 hσ := BeamH2.ofPinned v0 (by rw [DegenerateH2.evalZeroL_ofContDiff])
  let fM : ℝ → ℝ := fun x ↦ 12 * max x 0 ^ ((5 : ℝ) / 2)
  let fM' : ℝ → ℝ := fun x ↦ 30 * max x 0 ^ ((3 : ℝ) / 2)
  obtain ⟨M, hM_rep, hM_val, hM_grad⟩ :=
    exists_w1h1_of_contDiff
      (contDiff_one_const_mul_max_zero_rpow 12 (by norm_num : (1 : ℝ) < 5 / 2))
  obtain ⟨M', _, hM'_val, hM'_grad⟩ :=
    exists_w1h1_of_contDiff
      (contDiff_one_const_mul_max_zero_rpow 30 (by norm_num : (1 : ℝ) < 3 / 2))
  have hM_eq : TauCeti.W1p.value M =
      DegenerateH2.weightedCurvatureL (BeamH2.toDegenerateH2L u) := by
    rw [BeamH2.toDegenerateH2L_ofPinned]
    refine lp_eq_of_ae_eq hM_val (fun x hx ↦ ?_)
      (DegenerateH2.weightedCurvatureL_ofContDiff_ae hσ (fun y : ℝ ↦ y ^ 4) (contDiff_id.pow 4))
    have hpos : 0 < x := hx.1
    dsimp only [σ]
    rw [degPowerWeight_of_nonneg 1 (1 / 2) hpos.le, deriv_deriv_pow_fun 4 x]
    simp only [max_eq_left hpos.le]
    have hpow : x ^ ((5 : ℝ) / 2) = x ^ (1 / 2 : ℝ) * x ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hpos]; norm_num
    rw [hpow]; norm_num; ring
  have hd_M : deriv fM = fM' := by
    ext x
    have h := ((hasDerivAt_max_zero_rpow (p := (5 : ℝ) / 2) (by norm_num) x).const_mul 12).deriv
    rw [h]
    norm_num [fM']; ring
  have hM'_eq : TauCeti.W1p.value M' = TauCeti.W1p.gradient M :=
    lp_eq_of_ae_eq hM'_val (fun x _ ↦ by change fM' x = deriv fM x; rw [hd_M]) hM_grad
  have heq := hall hwd u v M M' hM_eq hM'_eq
  have hd_M' : deriv fM' = fun x : ℝ ↦ 45 * max x 0 ^ ((1 : ℝ) / 2) := by
    ext x
    have h := ((hasDerivAt_max_zero_rpow (p := (3 : ℝ) / 2) (by norm_num) x).const_mul 30).deriv
    rw [h]; norm_num; ring
  have hLHS_nonneg : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M' x *
      DegenerateH2.valueL (BeamH2.toDegenerateH2L v) x := by
    rw [BeamH2.toDegenerateH2L_ofPinned]; dsimp only [v0]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hM'_grad,
      DegenerateH2.valueL_ofContDiff_ae hσ (fun y : ℝ ↦ y) contDiff_id,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hm
    rw [hx1, hx2, hd_M']
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_max_right x 0) _)) hm.1.le
  have hM_1 : wRep1 M = 12 := by rw [wRep1_apply, hM_rep]; norm_num
  have hM_0 : wRep0 M = 0 := by rw [wRep0_apply, hM_rep]; norm_num
  have hv1 : DegenerateH2.derivOneL (BeamH2.toDegenerateH2L v) = 1 := by
    rw [BeamH2.toDegenerateH2L_ofPinned]; dsimp only [v0]
    rw [DegenerateH2.derivOneL_ofContDiff, deriv_id'']
  have hddv : ∫ x in Ioo (0 : ℝ) 1,
      DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L u) x *
        DegenerateH2.weightedSecondDerivL (BeamH2.toDegenerateH2L v) x = 0 := by
    dsimp only [u, v]
    simp only [BeamH2.toDegenerateH2L_ofPinned]; dsimp only [v0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [DegenerateH2.weightedSecondDerivL_ofContDiff_ae hσ (fun y : ℝ ↦ y) contDiff_id]
      with x hx
    simp [hx, deriv_id'']
  rw [hM_1, hM_0, hv1, hddv] at heq
  linarith

/-! ### 3. Repaired Axial-Flux Space `Q_{σ,q,0}(0, 1)` (`InQSigmaQZero`, `qMoment`, `qFlux`) -/

private lemma w1h1_value_zero : TauCeti.W1p.value (0 : W1H1) = 0 := by
  rw [← TauCeti.W1p.valueL_apply, map_zero]

private lemma w1h1_gradient_zero : TauCeti.W1p.gradient (0 : W1H1) = 0 := by
  rw [← TauCeti.W1p.gradientL_apply, map_zero]

private lemma w1h1_value_add (x y : W1H1) :
    TauCeti.W1p.value (x + y) = TauCeti.W1p.value x + TauCeti.W1p.value y := by
  rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]

private lemma w1h1_gradient_add (x y : W1H1) :
    TauCeti.W1p.gradient (x + y) = TauCeti.W1p.gradient x + TauCeti.W1p.gradient y := by
  rw [← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.gradientL_apply]

private lemma w1h1_value_smul (c : ℝ) (x : W1H1) :
    TauCeti.W1p.value (c • x) = c • TauCeti.W1p.value x := by
  rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]

private lemma w1h1_gradient_smul (c : ℝ) (x : W1H1) :
    TauCeti.W1p.gradient (c • x) = c • TauCeti.W1p.gradient x := by
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]

/-- Repaired fourth-order beam domain `Q_{σ,q,0}(0, 1)` accommodating axial tension `q`:
states `u ∈ H_{σ,0}^2(0, 1)` whose bending moment `M = σ u'' ∈ H^1(0, 1)` and combined
bending-shear flux `flux = (σ u'')' - q u' ∈ H^1(0, 1)`. Under strong degeneracy `(SD)`,
`M(0) = 0` holds automatically by `DegenerateH2.bendingMoment_zero_of_isStronglyDegenerate`. -/
def InQSigmaQZero {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    (u : BeamH2Zero hσ) : Prop :=
  ∃ M flux : W1H1,
    TauCeti.W1p.value M = DegenerateH2Clamped.weightedCurvatureL u ∧
    TauCeti.W1p.value flux = TauCeti.W1p.gradient M - mulAxialL q u.derivL

theorem inQSigmaQZero_iff {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    (u : BeamH2Zero hσ) :
    InQSigmaQZero q u ↔
      ∃ M flux : W1H1,
        TauCeti.W1p.value M = DegenerateH2Clamped.weightedCurvatureL u ∧
        TauCeti.W1p.value flux = TauCeti.W1p.gradient M - mulAxialL q u.derivL := Iff.rfl

theorem InQSigmaQZero.intro {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {q : W1Inf}
    {u : BeamH2Zero hσ} (M flux : W1H1)
    (hM : TauCeti.W1p.value M = DegenerateH2Clamped.weightedCurvatureL u)
    (hF : TauCeti.W1p.value flux = TauCeti.W1p.gradient M - mulAxialL q u.derivL) :
    InQSigmaQZero q u :=
  ⟨M, flux, hM, hF⟩

/-- Submodule of `H_{σ,0}^2(0, 1)` consisting of states in `Q_{σ,q,0}(0, 1)`. -/
def qSigmaQZeroSubmodule {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) (q : W1Inf) :
    Submodule ℝ (BeamH2Zero hσ) where
  carrier := {u | InQSigmaQZero q u}
  zero_mem' := ⟨0, 0,
    by rw [w1h1_value_zero, map_zero],
    by rw [w1h1_value_zero, w1h1_gradient_zero, map_zero, map_zero, sub_zero]⟩
  add_mem' := by
    rintro u₁ u₂ ⟨M₁, F₁, hM₁, hF₁⟩ ⟨M₂, F₂, hM₂, hF₂⟩
    refine ⟨M₁ + M₂, F₁ + F₂, ?_, ?_⟩
    · rw [w1h1_value_add, hM₁, hM₂, map_add]
    · rw [w1h1_value_add, hF₁, hF₂, w1h1_gradient_add, map_add, map_add]
      abel
  smul_mem' := by
    rintro c u ⟨M, F, hM, hF⟩
    refine ⟨c • M, c • F, ?_, ?_⟩
    · rw [w1h1_value_smul, hM, map_smul]
    · rw [w1h1_value_smul, hF, w1h1_gradient_smul, map_smul, map_smul, smul_sub]

@[simp] theorem mem_qSigmaQZeroSubmodule_iff {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}
    {q : W1Inf} (u : BeamH2Zero hσ) :
    u ∈ qSigmaQZeroSubmodule hσ q ↔ InQSigmaQZero q u := Iff.rfl

namespace InQSigmaQZero

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {q : W1Inf} {u : BeamH2Zero hσ}

/-- Unique bending moment `M = σ u'' ∈ H^1(0, 1)` associated with `u ∈ Q_{σ,q,0}(0, 1)`. -/
def moment (h : InQSigmaQZero q u) : W1H1 := h.choose

/-- Unique combined flux `flux = (σ u'')' - q u' ∈ H^1(0, 1)` for `u ∈ Q_{σ,q,0}(0, 1)`. -/
def flux (h : InQSigmaQZero q u) : W1H1 := h.choose_spec.choose

@[simp] theorem value_moment (h : InQSigmaQZero q u) :
    TauCeti.W1p.value h.moment = DegenerateH2Clamped.weightedCurvatureL u :=
  h.choose_spec.choose_spec.1

@[simp] theorem value_flux (h : InQSigmaQZero q u) :
    TauCeti.W1p.value h.flux = TauCeti.W1p.gradient h.moment - mulAxialL q u.derivL :=
  h.choose_spec.choose_spec.2

theorem moment_eq {h : InQSigmaQZero q u} {M : W1H1}
    (hM : TauCeti.W1p.value M = DegenerateH2Clamped.weightedCurvatureL u) :
    h.moment = M :=
  TauCeti.W1p.ext_value (h.value_moment.trans hM.symm)

theorem flux_eq {h : InQSigmaQZero q u} {F : W1H1}
    (hF : TauCeti.W1p.value F = TauCeti.W1p.gradient h.moment - mulAxialL q u.derivL) :
    h.flux = F :=
  TauCeti.W1p.ext_value (h.value_flux.trans hF.symm)

theorem moment_zero (h0 : InQSigmaQZero q (0 : BeamH2Zero hσ)) : h0.moment = 0 :=
  h0.moment_eq (by rw [w1h1_value_zero, map_zero])

theorem flux_zero (h0 : InQSigmaQZero q (0 : BeamH2Zero hσ)) : h0.flux = 0 :=
  h0.flux_eq (by rw [h0.moment_zero, w1h1_value_zero, w1h1_gradient_zero, map_zero, map_zero,
    sub_zero])

theorem moment_add {u₁ u₂ : BeamH2Zero hσ} (h₁ : InQSigmaQZero q u₁)
    (h₂ : InQSigmaQZero q u₂) (h12 : InQSigmaQZero q (u₁ + u₂)) :
    h12.moment = h₁.moment + h₂.moment :=
  h12.moment_eq (by rw [w1h1_value_add, h₁.value_moment, h₂.value_moment, map_add])

theorem flux_add {u₁ u₂ : BeamH2Zero hσ} (h₁ : InQSigmaQZero q u₁)
    (h₂ : InQSigmaQZero q u₂) (h12 : InQSigmaQZero q (u₁ + u₂)) :
    h12.flux = h₁.flux + h₂.flux :=
  h12.flux_eq (by
    rw [moment_add h₁ h₂ h12, w1h1_value_add, h₁.value_flux, h₂.value_flux, w1h1_gradient_add,
      map_add, map_add]
    abel)

theorem moment_smul (c : ℝ) (h : InQSigmaQZero q u) (hc : InQSigmaQZero q (c • u)) :
    hc.moment = c • h.moment :=
  hc.moment_eq (by rw [w1h1_value_smul, h.value_moment, map_smul])

theorem flux_smul (c : ℝ) (h : InQSigmaQZero q u) (hc : InQSigmaQZero q (c • u)) :
    hc.flux = c • h.flux :=
  hc.flux_eq (by
    rw [moment_smul c h hc, w1h1_value_smul, h.value_flux, w1h1_gradient_smul, map_smul, map_smul,
      smul_sub])

/-- Under strong degeneracy, the left bending moment trace `(σ u'')(0)` vanishes automatically. -/
theorem wRep0_moment_eq_zero_of_isStronglyDegenerate (hsd : IsStronglyDegenerate σ)
    (h : InQSigmaQZero q u) : wRep0 h.moment = 0 := by
  rw [wRep0_apply]
  exact DegenerateH2.bendingMoment_zero_of_isStronglyDegenerate hsd u.toDegenerateH2L h.moment
    (h.value_moment.trans (DegenerateH2Clamped.weightedCurvatureL_eq u))

/-- Master integration-by-parts identity for the repaired flux space `Q_{σ,q,0}(0, 1)` against any
clamped test function `φ ∈ H_{σ,0}^2(0, 1)`:
`∫ (flux)' φ = flux(1) φ(1) - M(1) φ'(1) + ∫ σ u'' φ'' + ∫ q u' φ'`. -/
theorem integral_gradient_flux_mul_valueL (h : InQSigmaQZero q u) (φ : BeamH2Zero hσ) :
    ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient h.flux x * φ.valueL x =
      wRep1 h.flux * φ.evalOneL - wRep1 h.moment * φ.derivOneL +
        (∫ x in Ioo (0 : ℝ) 1, u.weightedSecondDerivL x * φ.weightedSecondDerivL x) +
        ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * u.derivL x * φ.derivL x := by
  have h1 := integral_gradient_mul_valueL_pinned h.flux φ.toBeamH2L
  rw [BeamH2Zero.toDegenerateH2L_toBeamH2L, ← φ.valueL_eq, ← φ.evalOneL_eq,
    ← φ.derivL_eq] at h1
  have h2 := DegenerateH2Clamped.integral_bendingMoment_gradient_mul_derivL
    u.toDegenerateH2L φ h.moment
    (h.value_moment.trans (DegenerateH2Clamped.weightedCurvatureL_eq u))
  rw [← DegenerateH2Clamped.weightedSecondDerivL_eq u, ← wRep1_apply h.moment] at h2
  have hF_split :
      ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value h.flux x * φ.derivL x =
        (∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient h.moment x * φ.derivL x) -
          ∫ x in Ioo (0 : ℝ) 1, mulAxialL q u.derivL x * φ.derivL x := by
    have hi1 : IntegrableOn (fun x ↦ TauCeti.W1p.gradient h.moment x * φ.derivL x)
        (Ioo (0 : ℝ) 1) volume :=
      (Lp.memLp (TauCeti.W1p.gradient h.moment)).integrable_mul (Lp.memLp φ.derivL)
    have hi2 : IntegrableOn (fun x ↦ mulAxialL q u.derivL x * φ.derivL x)
        (Ioo (0 : ℝ) 1) volume :=
      (Lp.memLp (mulAxialL q u.derivL)).integrable_mul (Lp.memLp φ.derivL)
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [h.value_flux ▸ Lp.coeFn_sub (TauCeti.W1p.gradient h.moment)
      (mulAxialL q u.derivL)] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  have hQ_congr :
      ∫ x in Ioo (0 : ℝ) 1, mulAxialL q u.derivL x * φ.derivL x =
        ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * u.derivL x * φ.derivL x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulAxialL q u.derivL] with x hx
    rw [hx]
  linarith

private lemma exists_restrict_w1p_subinterval (g : W1H1) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∃ g_a : TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value g_a =ᵐ[volume.restrict (Ioo a 1)] TauCeti.W1p.value g ∧
      TauCeti.W1p.gradient g_a =ᵐ[volume.restrict (Ioo a 1)] TauCeti.W1p.gradient g := by
  let rep : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one g
    (projIcc 0 1 zero_le_one x)
  have hsub_uIcc : uIcc a 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ha1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ha0
  have hac : AbsolutelyContinuousOnInterval rep a 1 :=
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one g).mono
      hsub_uIcc
  have hder : ∀ᵐ x, x ∈ Ioo a 1 → HasDerivAt rep (TauCeti.W1p.gradient g x) x := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one g] with x hx hm
    refine hx ?_
    rw [uIoc_of_le zero_le_one]
    exact ⟨lt_of_le_of_lt ha0 hm.1, hm.2.le⟩
  have hsub_Ioo : Ioo a 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left ha0
  have hmem_grad : MemLp (TauCeti.W1p.gradient g) 2 (volume.restrict (Ioo a 1)) :=
    (Lp.memLp (TauCeti.W1p.gradient g)).mono_measure
      (Measure.restrict_mono hsub_Ioo le_rfl)
  have hmem_deriv : MemLp (deriv rep) 2 (volume.restrict (Ioo a 1)) := by
    refine hmem_grad.ae_eq ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hder.mono fun x hx hm ↦ (hx hm).deriv.symm
  obtain ⟨g_a, hval, hgrad⟩ := hac.exists_w1p_value_gradient_ae_eq hmem_deriv
  have hval_rep := ae_restrict_of_ae_restrict_of_subset hsub_Ioo
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one g)
  refine ⟨g_a, hval.trans (Filter.EventuallyEq.symm hval_rep), hgrad.trans ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact hder.mono fun x hx hm ↦ (hx hm).deriv

/-- Interior second-order regularity away from the degeneracy `x = 0`: for every
`u ∈ Q_{σ,q,0}(0, 1)` and every `0 < a < 1`, the bending moment `σ u''` belongs to `H^2(a, 1)`. -/
theorem exists_moment_h2_subinterval (h : InQSigmaQZero q u) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ M_a dM_a : TauCeti.W1p volume ⟨Ioo a 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value M_a =ᵐ[volume.restrict (Ioo a 1)]
        (DegenerateH2Clamped.weightedCurvatureL u : ℝ → ℝ) ∧
      TauCeti.W1p.value dM_a =ᵐ[volume.restrict (Ioo a 1)] TauCeti.W1p.gradient M_a := by
  have hsub_Ioo : Ioo a 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left ha0.le
  obtain ⟨M_a, hMa_val, hMa_grad⟩ := exists_restrict_w1p_subinterval h.moment ha0.le ha1
  obtain ⟨F_a, hFa_val, _⟩ := exists_restrict_w1p_subinterval h.flux ha0.le ha1
  have hac_d := DegenerateH2.absolutelyContinuousOnInterval_derivRep u.toDegenerateH2L ha0 ha1.le
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.2 ha1.le⟩
    (hσ.continuousOn_Icc.mono (Icc_subset_Icc_left ha0.le))
  have hσ_min : 0 < σ x₀ := hσ.pos_of_mem_Ioc ⟨ha0.trans_le hx₀.1, hx₀.2⟩
  have hsqrt_min : 0 < Real.sqrt (σ x₀) := Real.sqrt_pos.mpr hσ_min
  have hder_d : ∀ᵐ x, x ∈ Ioo a 1 →
      HasDerivAt u.derivRep (u.weightedSecondDerivL x / Real.sqrt (σ x)) x := by
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      (DegenerateH2.ae_hasDerivAt_derivRep u.toDegenerateH2L)
    filter_upwards [hae] with x hx hm
    rw [DegenerateH2Clamped.derivRep_def, DegenerateH2Clamped.weightedSecondDerivL_eq]
    exact hx (hsub_Ioo hm)
  have hmem_xi : MemLp (u.weightedSecondDerivL : ℝ → ℝ) 2 (volume.restrict (Ioo a 1)) :=
    (Lp.memLp u.weightedSecondDerivL).mono_measure (Measure.restrict_mono hsub_Ioo le_rfl)
  have hcont_sqrt : ContinuousOn (fun x : ℝ ↦ (Real.sqrt (σ x))⁻¹) (Ioo a 1) :=
    ((hσ.continuousOn_Icc.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ha0.le))).sqrt).inv₀
      fun x hx ↦ (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc ⟨ha0.trans hx.1, hx.2.le⟩)).ne'
  have hmeas_quot : AEStronglyMeasurable
      (fun x ↦ u.weightedSecondDerivL x / Real.sqrt (σ x)) (volume.restrict (Ioo a 1)) := by
    have hmul_eq : (fun x ↦ u.weightedSecondDerivL x / Real.sqrt (σ x)) =
        fun x ↦ u.weightedSecondDerivL x * (Real.sqrt (σ x))⁻¹ := by
      ext x; rw [div_eq_mul_inv]
    rw [hmul_eq]
    exact hmem_xi.aestronglyMeasurable.mul (hcont_sqrt.aestronglyMeasurable measurableSet_Ioo)
  have hmem_quot : MemLp (fun x ↦ u.weightedSecondDerivL x / Real.sqrt (σ x)) 2
      (volume.restrict (Ioo a 1)) := by
    refine MemLp.of_le_mul (c := (Real.sqrt (σ x₀))⁻¹) hmem_xi hmeas_quot ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc
      ⟨ha0.trans hx.1, hx.2.le⟩)), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hsqrt_min (Real.sqrt_le_sqrt
      (hmin ⟨hx.1.le, hx.2.le⟩))) (abs_nonneg _)
  have hmem_d2 : MemLp (deriv u.toDegenerateH2L.derivRep) 2 (volume.restrict (Ioo a 1)) := by
    rw [← DegenerateH2Clamped.derivRep_def]
    refine hmem_quot.ae_eq ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hder_d.mono fun x hx hm ↦ (hx hm).deriv.symm
  obtain ⟨du_a, hdua_val, _⟩ := hac_d.exists_w1p_value_gradient_ae_eq hmem_d2
  let qdu_a := mulAxialOnSubinterval q ha0.le ha1 du_a
  refine ⟨M_a, F_a + qdu_a, ?_, ?_⟩
  · have hM_eq0 : (TauCeti.W1p.value h.moment : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        (DegenerateH2Clamped.weightedCurvatureL u : ℝ → ℝ) :=
      Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ)) h.value_moment)
    exact hMa_val.trans (ae_restrict_of_ae_restrict_of_subset hsub_Ioo hM_eq0)
  · have hdu_ae : (TauCeti.W1p.value du_a : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a 1)]
        (u.derivL : ℝ → ℝ) := by
      have hae1 : (u.derivL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a 1)] u.toDegenerateH2L.derivRep := by
        rw [DegenerateH2Clamped.derivL_eq]
        exact ae_restrict_of_ae_restrict_of_subset hsub_Ioo
          (DegenerateH2.derivL_ae_eq_derivRep u.toDegenerateH2L)
      exact hdua_val.trans hae1.symm
    have hqdu_ae : (TauCeti.W1p.value qdu_a : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a 1)]
        (mulAxialL q u.derivL : ℝ → ℝ) := by
      filter_upwards [value_mulAxialOnSubinterval_ae q ha0.le ha1 du_a, hdu_ae,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioo (coeFn_mulAxialL q u.derivL)]
        with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
    have hF_eq0 : (TauCeti.W1p.value h.flux : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        fun x ↦ TauCeti.W1p.gradient h.moment x - mulAxialL q u.derivL x :=
      (Filter.EventuallyEq.of_eq
        (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ)) h.value_flux)).trans
        (Lp.coeFn_sub (TauCeti.W1p.gradient h.moment) (mulAxialL q u.derivL))
    have hF_ae := ae_restrict_of_ae_restrict_of_subset hsub_Ioo hF_eq0
    have hval_add : TauCeti.W1p.value (F_a + qdu_a) =
        TauCeti.W1p.value F_a + TauCeti.W1p.value qdu_a := by
      rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    have hadd_ae : (TauCeti.W1p.value (F_a + qdu_a) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a 1)]
        fun x ↦ TauCeti.W1p.value F_a x + TauCeti.W1p.value qdu_a x :=
      (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ → ℝ)) hval_add)).trans
        (Lp.coeFn_add (TauCeti.W1p.value F_a) (TauCeti.W1p.value qdu_a))
    filter_upwards [hadd_ae, hFa_val, hqdu_ae, hF_ae, hMa_grad]
      with x hadd hF hqdu hFx hMg
    rw [hadd, hF, hqdu, hFx, hMg]; ring

end InQSigmaQZero

end Papers.arxiv_2512_18179
end
