module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hind El Baggari, Ilham Ouelddris,
   "Logarithmic Convexity and impulse Approximate Controllability for Degenerate Parabolic
   Equations with Robin Boundary Conditions", arXiv:2505.03663v1,
   https://arxiv.org/abs/2505.03663v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Foundational Spaces, Degenerate Robin Operator, and Impulsive Control Definitions

Canonical Hilbert spaces, weighted Sobolev spaces $H^1_\alpha(0, 1)$ and $H^2_\alpha(0, 1)$,
the degenerate elliptic operator $\mathcal{A} u = (x^\alpha u_x)_x$ with Robin boundary condition
at $x = 0$ and Dirichlet boundary condition at $x = 1$, semigroup well-posedness, mild impulsive
trajectories, and definitions of null approximate impulse controllability and control cost for
`arXiv:2505.03663`.

## Main declarations

* `Papers.«arxiv-2505.03663».L2Unit` and `Papers.«arxiv-2505.03663».L2Control`: canonical
  $L^2(0, 1)$ and $L^2(\omega)$ Hilbert spaces on $\omega = (0, \kappa)$.
* `Papers.«arxiv-2505.03663».extendControl` and `Papers.«arxiv-2505.03663».restrictControl`:
  zero-extension linear isometry $L^2(\omega) \to_{\mathrm{li}} L^2(0, 1)$ and adjoint restriction
  operator $L^2(0, 1) \to L^2(\omega)$.
* `Papers.«arxiv-2505.03663».IsDegeneracyRate`,
  `Papers.«arxiv-2505.03663».IsRobinControlHypothesis`, and
  `Papers.«arxiv-2505.03663».IsImpulseHorizon`: standing parameter assumptions
  (`Hypothesis 1`, `\label{hypo1}` and `\label{cond}`).
* `Papers.«arxiv-2505.03663».MemH1Alpha`, `Papers.«arxiv-2505.03663».MemH2Alpha`,
  `Papers.«arxiv-2505.03663».MemDegenerateRobinDomain`, and
  `Papers.«arxiv-2505.03663».degenerateRobinOp`: weighted Sobolev spaces and degenerate Robin
  operator $(\mathcal{A}, D(\mathcal{A}))$, with symmetry and dissipativity proved in
  `integral_degenerateRobinOp_mul_eq` and `integral_degenerateRobinOp_mul_self_nonpos`.
* `Papers.«arxiv-2505.03663».IsClassicalDegenerateRobinSol`: classical solution predicate for the
  non-impulsive system (`Section 2` and `Section 3.2`).
* `Papers.«arxiv-2505.03663».impulsiveMildState`,
  `Papers.«arxiv-2505.03663».IsNullApproxImpulseControllable`,
  `Papers.«arxiv-2505.03663».admissibleImpulseControls`, and
  `Papers.«arxiv-2505.03663».impulseControlCost`: impulsive mild solution formula, null
  approximate impulse controllability (`Definition 1.1`), admissible control set, and impulse
  control cost $\mathcal{P}(T, \epsilon)$ (`Definition 1.2`).

## Source correspondence

- `main.tex`:
  - Hypothesis 1 (`\label{hypo1}`, `\label{cond}`, lines 110–119) — `IsRobinControlHypothesis`.
  - Definition 1.1 (`\label{eqT5}`, lines 138–143) — `IsNullApproxImpulseControllable`.
  - Definition 1.2 (lines 149–155) — `admissibleImpulseControls`, `impulseControlCost`.
  - Section 2 (`\label{section2}`, lines 175–210) — `MemH1Alpha`, `MemH2Alpha`,
    `MemDegenerateRobinDomain`, `degenerateRobinOp`, `impulsiveMildState`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2505_03663

/-! ### Canonical $L^2$ Spaces and Control Extension/Restriction Operators -/

/-- The canonical Hilbert space $L^2(0, 1)$ with Lebesgue measure restricted to $(0, 1)$. -/
abbrev L2Unit : Type :=
  Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

/-- The canonical control Hilbert space $L^2(\omega)$ for $\omega = (0, \kappa)$. -/
abbrev L2Control (κ : ℝ) : Type :=
  Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) κ))

/-- Underlying $L^2(0, 1)$ element of the zero-extension of $h \in L^2(0, \kappa)$. -/
def extendControlVal (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (h : L2Control κ) : L2Unit :=
  (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet |>.mpr (by
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hκ.2.le)]
    exact Lp.memLp h)).toLp ((Ioo (0 : ℝ) κ).indicator h)

private lemma extendControlVal_ae_eq {κ : ℝ} (hκ : κ ∈ Ioo 0 1) (h : L2Control κ) :
    (extendControlVal κ hκ h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (Ioo (0 : ℝ) κ).indicator h :=
  MemLp.coeFn_toLp _

/-- Norm equality for `extendControlVal`. -/
theorem extendControlVal_norm {κ : ℝ} (hκ : κ ∈ Ioo 0 1) (h : L2Control κ) :
    ‖extendControlVal κ hκ h‖ = ‖h‖ := by
  have hsub : Ioo (0 : ℝ) κ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hκ.2.le
  rw [extendControlVal, Lp.norm_toLp]
  have heq : eLpNorm ((Ioo (0 : ℝ) κ).indicator h) 2 (volume.restrict (Ioo (0 : ℝ) 1)) =
      eLpNorm (h : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) κ)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict
        (measurableSet_Ioo (a := (0 : ℝ)) (b := κ)).nullMeasurableSet,
      Measure.restrict_restrict (measurableSet_Ioo (a := (0 : ℝ)) (b := κ)),
      inter_eq_left.mpr hsub]
  rw [heq, Lp.norm_def]

/-- Zero-extension of a control $h \in L^2(0, \kappa)$ to $1_\omega h \in L^2(0, 1)$ when
$\kappa \in (0, 1)$. -/
def extendControl (κ : ℝ) (hκ : κ ∈ Ioo 0 1) : L2Control κ →ₗᵢ[ℝ] L2Unit where
  toFun := extendControlVal κ hκ
  map_add' h₁ h₂ := by
    apply Lp.ext
    have hsub : Ioo (0 : ℝ) κ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hκ.2.le
    have hadd2 : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        x ∈ Ioo (0 : ℝ) κ → ((h₁ + h₂ : L2Control κ) : ℝ → ℝ) x =
          (h₁ : ℝ → ℝ) x + (h₂ : ℝ → ℝ) x := by
      rw [← ae_restrict_iff' measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
      exact Lp.coeFn_add h₁ h₂
    filter_upwards [extendControlVal_ae_eq hκ (h₁ + h₂),
      extendControlVal_ae_eq hκ h₁, extendControlVal_ae_eq hκ h₂,
      Lp.coeFn_add (extendControlVal κ hκ h₁) (extendControlVal κ hκ h₂), hadd2]
      with x hx12 hx1 hx2 hadd1 hadd2'
    rw [hx12, hadd1, Pi.add_apply, hx1, hx2]
    simp only [indicator]
    split_ifs with hx
    · exact hadd2' hx
    · simp
  map_smul' c h := by
    apply Lp.ext
    have hsub : Ioo (0 : ℝ) κ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hκ.2.le
    have hsmul2 : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        x ∈ Ioo (0 : ℝ) κ → ((c • h : L2Control κ) : ℝ → ℝ) x = c * (h : ℝ → ℝ) x := by
      rw [← ae_restrict_iff' measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
      exact Lp.coeFn_smul c h
    filter_upwards [extendControlVal_ae_eq hκ (c • h), extendControlVal_ae_eq hκ h,
      Lp.coeFn_smul c (extendControlVal κ hκ h), hsmul2] with x hxc hx hsmul1 hsmul2'
    rw [hxc, RingHom.id_apply, hsmul1, Pi.smul_apply, hx, smul_eq_mul]
    simp only [indicator]
    split_ifs with hx'
    · exact hsmul2' hx'
    · simp
  norm_map' h := extendControlVal_norm hκ h

/-- Pointwise application of `extendControl`. -/
theorem extendControl_apply {κ : ℝ} (hκ : κ ∈ Ioo 0 1) (h : L2Control κ) :
    extendControl κ hκ h = extendControlVal κ hκ h :=
  rfl

/-- Norm preservation `‖extendControl κ hκ h‖ = ‖h‖`. -/
theorem norm_extendControl {κ : ℝ} (hκ : κ ∈ Ioo 0 1) (h : L2Control κ) :
    ‖extendControl κ hκ h‖ = ‖h‖ :=
  (extendControl κ hκ).norm_map h

/-- Underlying $L^2(0, \kappa)$ element of the restriction of $u \in L^2(0, 1)$. -/
def restrictControlVal (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (u : L2Unit) : L2Control κ :=
  ((Lp.memLp u).mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hκ.2.le) le_rfl)).toLp u

private lemma restrictControlVal_ae_eq {κ : ℝ} (hκ : κ ∈ Ioo 0 1) (u : L2Unit) :
    (restrictControlVal κ hκ u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) κ)] u :=
  MemLp.coeFn_toLp _

private lemma restrictControlVal_norm_le {κ : ℝ} (hκ : κ ∈ Ioo 0 1) (u : L2Unit) :
    ‖restrictControlVal κ hκ u‖ ≤ ‖u‖ := by
  rw [restrictControlVal, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hκ.2.le) le_rfl))

/-- Restriction of a state $u \in L^2(0, 1)$ to the control subinterval $\omega = (0, \kappa)$. -/
def restrictControl (κ : ℝ) (hκ : κ ∈ Ioo 0 1) : L2Unit →L[ℝ] L2Control κ :=
  LinearMap.mkContinuous
    { toFun := restrictControlVal κ hκ
      map_add' := fun u v ↦ by
        apply Lp.ext
        have hsub : Ioo (0 : ℝ) κ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hκ.2.le
        filter_upwards [restrictControlVal_ae_eq hκ (u + v),
          restrictControlVal_ae_eq hκ u, restrictControlVal_ae_eq hκ v,
          Lp.coeFn_add (restrictControlVal κ hκ u) (restrictControlVal κ hκ v),
          ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add u v)]
          with x hxuv hxu hxv hadd1 hadd2
        rw [hxuv, hadd1, Pi.add_apply, hxu, hxv]
        exact hadd2
      map_smul' := fun c u ↦ by
        apply Lp.ext
        have hsub : Ioo (0 : ℝ) κ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hκ.2.le
        filter_upwards [restrictControlVal_ae_eq hκ (c • u), restrictControlVal_ae_eq hκ u,
          Lp.coeFn_smul c (restrictControlVal κ hκ u),
          ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c u)]
          with x hxcu hxu hsmul1 hsmul2
        rw [hxcu, RingHom.id_apply, hsmul1, Pi.smul_apply, hxu]
        exact hsmul2 }
    1
    (fun u ↦ by
      rw [one_mul]
      exact restrictControlVal_norm_le hκ u)

/-- Pointwise application of `restrictControl`. -/
theorem restrictControl_apply {κ : ℝ} (hκ : κ ∈ Ioo 0 1) (u : L2Unit) :
    restrictControl κ hκ u = restrictControlVal κ hκ u :=
  rfl

/-- Restriction to $(0, \kappa)$ does not increase the $L^2$ norm. -/
theorem norm_restrictControl_le {κ : ℝ} (hκ : κ ∈ Ioo 0 1) (u : L2Unit) :
    ‖restrictControl κ hκ u‖ ≤ ‖u‖ :=
  restrictControlVal_norm_le hκ u

/-- Adjointness relation between zero-extension `extendControl` and restriction
`restrictControl`: `⟪extendControl κ hκ h, u⟫_ℝ = ⟪h, restrictControl κ hκ u⟫_ℝ`. -/
theorem inner_extendControl_left {κ : ℝ} (hκ : κ ∈ Ioo 0 1) (h : L2Control κ) (u : L2Unit) :
    ⟪extendControl κ hκ h, u⟫_ℝ = ⟪h, restrictControl κ hκ u⟫_ℝ := by
  have hsub : Ioo (0 : ℝ) κ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hκ.2.le
  rw [L2.inner_def, L2.inner_def]
  have hae1 : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ⟪(extendControl κ hκ h : ℝ → ℝ) x, (u : ℝ → ℝ) x⟫_ℝ =
        (Ioo (0 : ℝ) κ).indicator (fun y ↦ (h : ℝ → ℝ) y * (u : ℝ → ℝ) y) x := by
    filter_upwards [extendControlVal_ae_eq hκ h] with x hx
    rw [RCLike.inner_apply, conj_trivial, extendControl_apply, hx]
    simp only [indicator]
    split_ifs <;> ring
  have hae2 : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) κ)),
      ⟪(h : ℝ → ℝ) x, (restrictControl κ hκ u : ℝ → ℝ) x⟫_ℝ =
        (h : ℝ → ℝ) x * (u : ℝ → ℝ) x := by
    filter_upwards [restrictControlVal_ae_eq hκ u] with x hx
    rw [RCLike.inner_apply, conj_trivial, restrictControl_apply, hx, mul_comm]
  rw [integral_congr_ae hae1, integral_congr_ae hae2,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr hsub]

/-- Pythagorean decomposition of `‖u‖ ^ 2` into `(0, κ)` and `(0, 1) \ (0, κ)`. -/
theorem norm_sq_restrictControl_add_compl {κ : ℝ} (hκ : κ ∈ Ioo 0 1) (u : L2Unit) :
    ‖restrictControl κ hκ u‖ ^ 2 +
      ∫ x in Ioo (0 : ℝ) 1 \ Ioo (0 : ℝ) κ, (u : ℝ → ℝ) x ^ 2 = ‖u‖ ^ 2 := by
  have hsub : Ioo (0 : ℝ) κ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl hκ.2.le
  have hint_u : IntegrableOn (fun x ↦ (u : ℝ → ℝ) x ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp u).integrable_sq
  have hsplit := setIntegral_union disjoint_sdiff_self_right
    (measurableSet_Ioo.diff measurableSet_Ioo)
    (hint_u.mono_set hsub) (hint_u.mono_set sdiff_subset)
  rw [union_sdiff_cancel hsub] at hsplit
  have hnorm_u : ‖u‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, (u : ℝ → ℝ) x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact (RCLike.inner_apply _ _).trans (by rw [conj_trivial]; ring)
  have hnorm_r : ‖restrictControl κ hκ u‖ ^ 2 = ∫ x in Ioo (0 : ℝ) κ, (u : ℝ → ℝ) x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [restrictControlVal_ae_eq hκ u] with x hx
    exact (RCLike.inner_apply _ _).trans (by rw [conj_trivial, restrictControl_apply, hx]; ring)
  rw [hnorm_u, hnorm_r, ← hsplit]

/-! ### Standing Parameter Assumptions (`Hypothesis 1`, `\label{hypo1}`) -/

/-- Degeneracy rate condition $\alpha \in (0, 1)$. -/
def IsDegeneracyRate (α : ℝ) : Prop :=
  α ∈ Ioo 0 1

/-- Unfolding characterization of `IsDegeneracyRate`. -/
@[simp]
theorem isDegeneracyRate_iff {α : ℝ} : IsDegeneracyRate α ↔ 0 < α ∧ α < 1 :=
  Iff.rfl

/-- Standing geometric and Robin boundary parameter condition (`Hypothesis 1`, `\label{hypo1}`):
the control interval is $\omega = (0, \kappa)$ with $\kappa \in (0, 1)$ (`\label{cond}`), and the
Robin parameters $\beta_0, \beta_1 \in \mathbb{R}$ satisfy $\beta_0 \beta_1 \ge 0$ and
$\beta_1 \ne 0$. -/
def IsRobinControlHypothesis (κ β₀ β₁ : ℝ) : Prop :=
  κ ∈ Ioo 0 1 ∧ 0 ≤ β₀ * β₁ ∧ β₁ ≠ 0

/-- Unfolding characterization of `IsRobinControlHypothesis`. -/
@[simp]
theorem isRobinControlHypothesis_iff {κ β₀ β₁ : ℝ} :
    IsRobinControlHypothesis κ β₀ β₁ ↔ (0 < κ ∧ κ < 1) ∧ 0 ≤ β₀ * β₁ ∧ β₁ ≠ 0 :=
  Iff.rfl

/-- Under `IsRobinControlHypothesis κ β₀ β₁`, the Robin ratio $\beta_0 / \beta_1$ is
nonnegative. -/
theorem IsRobinControlHypothesis.div_nonneg {κ β₀ β₁ : ℝ}
    (h : IsRobinControlHypothesis κ β₀ β₁) : 0 ≤ β₀ / β₁ := by
  have h1 : β₀ / β₁ = (β₀ * β₁) / β₁ ^ 2 := by
    field_simp [h.2.2]
  rw [h1]
  exact _root_.div_nonneg h.2.1 (sq_nonneg β₁)

/-- Impulse time horizon condition $0 < \tau < T$. -/
def IsImpulseHorizon (T τ : ℝ) : Prop :=
  0 < τ ∧ τ < T

/-- Unfolding characterization of `IsImpulseHorizon`. -/
@[simp]
theorem isImpulseHorizon_iff {T τ : ℝ} : IsImpulseHorizon T τ ↔ 0 < τ ∧ τ < T :=
  Iff.rfl

/-- Under `IsImpulseHorizon T τ`, the total horizon $T$ is strictly positive. -/
theorem IsImpulseHorizon.pos {T τ : ℝ} (h : IsImpulseHorizon T τ) : 0 < T :=
  h.1.trans h.2

/-- Under `IsImpulseHorizon T τ`, the post-impulse time $T - \tau$ is strictly positive. -/
theorem IsImpulseHorizon.sub_pos {T τ : ℝ} (h : IsImpulseHorizon T τ) : 0 < T - τ :=
  _root_.sub_pos.mpr h.2

/-! ### Weighted Sobolev Spaces $H^1_\alpha(0, 1)$, $H^2_\alpha(0, 1)$, and $\mathcal{A}$ -/

/-- Weighted Sobolev space $H^1_\alpha(0, 1)$: functions $u \in L^2(0, 1)$ that are absolutely
continuous on $[0, 1]$, satisfy $x^{\alpha/2} u_x \in L^2(0, 1)$, and vanish at $x = 1$. -/
def MemH1Alpha (α : ℝ) (u : ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    AbsolutelyContinuousOnInterval u 0 1 ∧
    MemLp (fun x ↦ x ^ (α / 2) * deriv u x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    u 1 = 0

/-- Right-hand boundary flux $(x^\alpha u_x)(0^+) = \lim_{x \to 0^+} x^\alpha u_x(x)$. -/
def robinBoundaryFlux (α : ℝ) (u : ℝ → ℝ) : ℝ :=
  limUnder (nhdsWithin 0 (Ioi 0)) (fun x ↦ x ^ α * deriv u x)

/-- Weighted Sobolev space $H^2_\alpha(0, 1)$: functions $u \in H^1_\alpha(0, 1)$ such that
$x^\alpha u_x$ agrees on $(0, 1)$ with a function $g \in H^1(0, 1)$ (absolutely continuous on
$[0, 1]$ with $g' \in L^2(0, 1)$). -/
def MemH2Alpha (α : ℝ) (u : ℝ → ℝ) : Prop :=
  MemH1Alpha α u ∧
    ∃ g : ℝ → ℝ,
      AbsolutelyContinuousOnInterval g 0 1 ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, g x = x ^ α * deriv u x) ∧
      MemLp (deriv g) 2 (volume.restrict (Ioo (0 : ℝ) 1))

/-- Domain $D(\mathcal{A})$ of the degenerate Robin operator: functions $u \in H^2_\alpha(0, 1)$
satisfying the Robin boundary condition $\beta_0 u(0) - \beta_1 (x^\alpha u_x)(0^+) = 0$. -/
def MemDegenerateRobinDomain (α β₀ β₁ : ℝ) (u : ℝ → ℝ) : Prop :=
  MemH2Alpha α u ∧ β₀ * u 0 - β₁ * robinBoundaryFlux α u = 0

/-- The degenerate elliptic operator $\mathcal{A} u(x) = (x^\alpha u_x)_x$. -/
def degenerateRobinOp (α : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y ↦ y ^ α * deriv u y) x

/-- Pointwise evaluation formula for `degenerateRobinOp`. -/
@[simp]
theorem degenerateRobinOp_apply (α : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    degenerateRobinOp α u x = deriv (fun y ↦ y ^ α * deriv u y) x :=
  rfl

/-- If $g$ is continuous at $0$ on $[0, 1]$ and agrees with $x^\alpha u_x$ on $(0, 1)$, then
`robinBoundaryFlux α u = g 0`. -/
theorem robinBoundaryFlux_eq_of_eqOn {α : ℝ} {u g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_eq : ∀ x ∈ Ioo (0 : ℝ) 1, g x = x ^ α * deriv u x) :
    robinBoundaryFlux α u = g 0 := by
  have h1 := (hg_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).tendsto
  have hlim_g : Tendsto g (nhdsWithin 0 (Ioo 0 1)) (nhds (g 0)) :=
    h1.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hnhds : nhdsWithin (0 : ℝ) (Ioo 0 1) = nhdsWithin 0 (Ioi 0) :=
    nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds one_pos) (by ext x; simp [and_comm])
  rw [hnhds] at hlim_g
  have hev : (fun x ↦ x ^ α * deriv u x) =ᶠ[nhdsWithin 0 (Ioi 0)] g := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    exact (hg_eq x hx).symm
  exact (hlim_g.congr' hev.symm).limUnder_eq

/-- On $(0, 1)$, `degenerateRobinOp α u x` agrees with `deriv g x` for any flux extension $g$. -/
theorem degenerateRobinOp_eq_deriv_of_eqOn {α : ℝ} {u g : ℝ → ℝ}
    (hg_eq : ∀ x ∈ Ioo (0 : ℝ) 1, g x = x ^ α * deriv u x) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    degenerateRobinOp α u x = deriv g x := by
  have hev : (fun y ↦ y ^ α * deriv u y) =ᶠ[nhds x] g := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hg_eq y hy).symm
  exact hev.deriv_eq

/-- Integration by parts for $\int_0^1 (x^\alpha u_x)_x v\,dx$ when $u, v \in D(\mathcal{A})$
and $\beta_1 \ne 0$: the boundary terms at $x = 1$ vanish by $u(1) = v(1) = 0$ and the Robin
boundary terms at $x = 0$ cancel symmetrically, giving
$\int_0^1 (\mathcal{A} u) v = -(\beta_0 / \beta_1) u(0) v(0) - \int_0^1 x^\alpha u_x v_x$. -/
theorem integral_degenerateRobinOp_mul_eq_neg_sub {α β₀ β₁ : ℝ} (hβ₁ : β₁ ≠ 0)
    {u v : ℝ → ℝ} (hu : MemDegenerateRobinDomain α β₀ β₁ u)
    (hv : MemDegenerateRobinDomain α β₀ β₁ v) :
    ∫ x in (0 : ℝ)..1, degenerateRobinOp α u x * v x =
      -(β₀ / β₁) * (u 0 * v 0) - ∫ x in (0 : ℝ)..1, x ^ α * deriv u x * deriv v x := by
  obtain ⟨g, hg_ac, hg_eq, _⟩ := hu.1.2
  have hibp := hg_ac.integral_mul_deriv_eq_deriv_mul hv.1.1.2.1
  have hv1 : v 1 = 0 := hv.1.1.2.2.2
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have h := hg_ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at h
  have hg0 : g 0 = (β₀ / β₁) * u 0 := by
    have hflux := robinBoundaryFlux_eq_of_eqOn hg_cont hg_eq
    have h0 : β₀ * u 0 - β₁ * g 0 = 0 := by rw [← hflux]; exact hu.2
    field_simp [hβ₁]
    linarith
  have hcomm1 : (∫ x in (0 : ℝ)..1, g x * deriv v x) =
      ∫ x in (0 : ℝ)..1, x ^ α * deriv u x * deriv v x := by
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [uIoo_of_le zero_le_one]
    intro x hx
    dsimp only
    rw [hg_eq x hx]
  have hcomm2 : (∫ x in (0 : ℝ)..1, deriv g x * v x) =
      ∫ x in (0 : ℝ)..1, degenerateRobinOp α u x * v x := by
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [uIoo_of_le zero_le_one]
    intro x hx
    dsimp only
    rw [degenerateRobinOp_eq_deriv_of_eqOn hg_eq hx]
  rw [hcomm1, hcomm2] at hibp
  rw [hv1, mul_zero, zero_sub, hg0] at hibp
  linarith

/-- Symmetry of the degenerate Robin operator $(\mathcal{A}, D(\mathcal{A}))$ on $(0, 1)$. -/
theorem integral_degenerateRobinOp_mul_eq {α β₀ β₁ : ℝ} (hβ₁ : β₁ ≠ 0)
    {u v : ℝ → ℝ} (hu : MemDegenerateRobinDomain α β₀ β₁ u)
    (hv : MemDegenerateRobinDomain α β₀ β₁ v) :
    ∫ x in (0 : ℝ)..1, degenerateRobinOp α u x * v x =
      ∫ x in (0 : ℝ)..1, u x * degenerateRobinOp α v x := by
  rw [integral_degenerateRobinOp_mul_eq_neg_sub hβ₁ hu hv]
  have hsym := integral_degenerateRobinOp_mul_eq_neg_sub hβ₁ hv hu
  have hmul : (∫ x in (0 : ℝ)..1, degenerateRobinOp α v x * u x) =
      ∫ x in (0 : ℝ)..1, u x * degenerateRobinOp α v x := by
    refine intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hmul2 : (∫ x in (0 : ℝ)..1, x ^ α * deriv v x * deriv u x) =
      ∫ x in (0 : ℝ)..1, x ^ α * deriv u x * deriv v x := by
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hmul, hmul2] at hsym
  linarith

/-- Quadratic energy identity for $\mathcal{A}$ on $D(\mathcal{A})$:
$\int_0^1 (\mathcal{A} u) u\,dx$ equals
$-(\beta_0 / \beta_1) u(0)^2 - \int_0^1 x^\alpha u_x^2\,dx$. -/
theorem integral_degenerateRobinOp_mul_self {α β₀ β₁ : ℝ} (hβ₁ : β₁ ≠ 0)
    {u : ℝ → ℝ} (hu : MemDegenerateRobinDomain α β₀ β₁ u) :
    ∫ x in (0 : ℝ)..1, degenerateRobinOp α u x * u x =
      -(β₀ / β₁) * u 0 ^ 2 - ∫ x in (0 : ℝ)..1, x ^ α * deriv u x ^ 2 := by
  have h := integral_degenerateRobinOp_mul_eq_neg_sub hβ₁ hu hu
  have hsq : (∫ x in (0 : ℝ)..1, x ^ α * deriv u x * deriv u x) =
      ∫ x in (0 : ℝ)..1, x ^ α * deriv u x ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hsq, ← sq] at h
  exact h

/-- Dissipativity of $(\mathcal{A}, D(\mathcal{A}))$ under Hypothesis 1 ($\beta_0 \beta_1 \ge 0$,
$\beta_1 \ne 0$): $\int_0^1 (\mathcal{A} u) u\,dx \le 0$ for all $u \in D(\mathcal{A})$. -/
theorem integral_degenerateRobinOp_mul_self_nonpos {α κ β₀ β₁ : ℝ}
    (hH : IsRobinControlHypothesis κ β₀ β₁)
    {u : ℝ → ℝ} (hu : MemDegenerateRobinDomain α β₀ β₁ u) :
    ∫ x in (0 : ℝ)..1, degenerateRobinOp α u x * u x ≤ 0 := by
  rw [integral_degenerateRobinOp_mul_self hH.2.2 hu]
  have h1 : 0 ≤ (β₀ / β₁) * u 0 ^ 2 := mul_nonneg hH.div_nonneg (sq_nonneg _)
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..1, x ^ α * deriv u x ^ 2 := by
    refine intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg hx.1 α) (sq_nonneg _)
  linarith

/-- Non-trivial domain witness for $(\mathcal{A}, D(\mathcal{A}))$: for every $\alpha \in (0, 1)$
and every $(\beta_0, \beta_1)$ satisfying `IsRobinControlHypothesis κ β₀ β₁`, the explicit function
$u(x) = ((1 - \alpha)\beta_1 + \beta_0)(1 - x^{2-\alpha}) - \beta_0(1 - x^{1-\alpha})$ belongs
to $D(\mathcal{A})$ and does not vanish at $x = 0$. -/
theorem exists_memDegenerateRobinDomain_ne_zero {α κ β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hH : IsRobinControlHypothesis κ β₀ β₁) :
    ∃ u : ℝ → ℝ, MemDegenerateRobinDomain α β₀ β₁ u ∧ u 0 ≠ 0 := by
  set c₁ : ℝ := (1 - α) * β₁ + β₀
  let u : ℝ → ℝ := fun x ↦ c₁ * (1 - x ^ (2 - α)) - β₀ * (1 - x ^ (1 - α))
  let g : ℝ → ℝ := fun x ↦ -c₁ * (2 - α) * x + β₀ * (1 - α)
  have h1α_pos : 0 < 1 - α := by linarith [hα.2]
  have h2α_pos : 0 < 2 - α := by linarith [hα.2]
  have hu_cont : ContinuousOn u (Icc 0 1) := by
    have hp1 : ContinuousOn (fun x : ℝ ↦ x ^ (2 - α)) (Icc 0 1) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr h2α_pos.le).continuousOn
    have hp2 : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Icc 0 1) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr h1α_pos.le).continuousOn
    exact (continuousOn_const.mul (continuousOn_const.sub hp1)).sub
      (continuousOn_const.mul (continuousOn_const.sub hp2))
  have hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt u (-c₁ * (2 - α) * x ^ (1 - α) + β₀ * (1 - α) * x ^ (-α)) x := by
    intro x hx
    have hd1 := (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := 2 - α))
    have hd2 := (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := 1 - α))
    have hd := (((hasDerivAt_const x (1 : ℝ)).sub hd1).const_mul c₁).sub
      (((hasDerivAt_const x (1 : ℝ)).sub hd2).const_mul β₀)
    refine hd.congr_deriv ?_
    have he1 : 2 - α - 1 = 1 - α := by ring
    have he2 : 1 - α - 1 = -α := by ring
    rw [he1, he2]
    ring
  have hg_eq : ∀ x ∈ Ioo (0 : ℝ) 1, g x = x ^ α * deriv u x := by
    intro x hx
    rw [(hu_deriv x hx).deriv]
    have hr1 : x ^ α * x ^ (1 - α) = x := by
      rw [← Real.rpow_add hx.1, add_sub_cancel, Real.rpow_one]
    have hr2 : x ^ α * x ^ (-α) = 1 := by
      rw [← Real.rpow_add hx.1, add_neg_cancel, Real.rpow_zero]
    dsimp only [g]
    calc -c₁ * (2 - α) * x + β₀ * (1 - α)
        = -c₁ * (2 - α) * (x ^ α * x ^ (1 - α)) + β₀ * (1 - α) * (x ^ α * x ^ (-α)) := by
          rw [hr1, hr2, mul_one]
      _ = x ^ α * (-c₁ * (2 - α) * x ^ (1 - α) + β₀ * (1 - α) * x ^ (-α)) := by ring
  have hflux_bound : ∀ x ∈ Ioo (0 : ℝ) 1,
      |deriv u x| ≤ (|c₁| * (2 - α) + |β₀| * (1 - α)) * x ^ (-α) := by
    intro x hx
    rw [(hu_deriv x hx).deriv]
    have hx1 : x ^ (1 - α) ≤ x ^ (-α) := by
      have h1 : x ^ (1 - α) = x ^ (1 : ℝ) * x ^ (-α) := by
        rw [← Real.rpow_add hx.1, sub_eq_add_neg]
      rw [h1, Real.rpow_one]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hx.1.le _) hx.2.le
    have hnn1 : 0 ≤ x ^ (1 - α) := Real.rpow_nonneg hx.1.le _
    have hnn2 : 0 ≤ x ^ (-α) := Real.rpow_nonneg hx.1.le _
    calc |-c₁ * (2 - α) * x ^ (1 - α) + β₀ * (1 - α) * x ^ (-α)|
        ≤ |-c₁ * (2 - α) * x ^ (1 - α)| + |β₀ * (1 - α) * x ^ (-α)| := abs_add_le _ _
      _ = |c₁| * (2 - α) * x ^ (1 - α) + |β₀| * (1 - α) * x ^ (-α) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos h2α_pos, abs_of_nonneg hnn1,
            abs_mul, abs_mul, abs_of_pos h1α_pos, abs_of_nonneg hnn2]
      _ ≤ |c₁| * (2 - α) * x ^ (-α) + |β₀| * (1 - α) * x ^ (-α) := by gcongr
      _ = (|c₁| * (2 - α) + |β₀| * (1 - α)) * x ^ (-α) := by ring
  have hu_int_deriv : IntervalIntegrable (deriv u) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have haesm : AEStronglyMeasurable (deriv u) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hcont : ContinuousOn (fun x ↦ -c₁ * (2 - α) * x ^ (1 - α) +
          β₀ * (1 - α) * x ^ (-α)) (Ioo 0 1) := by
        refine (continuousOn_const.mul ?_).add (continuousOn_const.mul ?_)
        · exact (continuous_id.rpow_const fun _ ↦ Or.inr h1α_pos.le).continuousOn
        · intro x hx
          exact (Real.continuousAt_rpow_const x (-α) (Or.inl (ne_of_gt hx.1))).continuousWithinAt
      exact (hcont.aestronglyMeasurable measurableSet_Ioo).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ((hu_deriv x hx).deriv).symm)
    have hint_rpow : IntegrableOn (fun x : ℝ ↦ (|c₁| * (2 - α) + |β₀| * (1 - α)) * x ^ (-α))
        (Ioo (0 : ℝ) 1) volume := by
      have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-α)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.2])
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1
      exact h1.const_mul _
    refine hint_rpow.mono' haesm (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hflux_bound x hx
  have hu_ac : AbsolutelyContinuousOnInterval u 0 1 := by
    have hac_int := hu_int_deriv.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ u 0) 0 1 :=
      ((contDiff_const (c := u 0)).contDiffOn (n := 1)).absolutelyContinuousOnInterval
    have hadd := hac_int.add hac_const
    refine hadd.congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only [Pi.add_apply]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hu_cont.mono (Icc_subset_Icc le_rfl hx.2))
      (fun y hy ↦ by
        have hd := hu_deriv y ⟨hy.1, hy.2.trans_le hx.2⟩
        rwa [hd.deriv])
      (hu_int_deriv.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le zero_le_one])))
    linarith
  have hu_lp : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
    · exact ((hu_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    · have hcont_sq : ContinuousOn (fun x ↦ ‖u x‖ ^ 2) (Icc 0 1) :=
        (hu_cont.norm).pow 2
      exact (hcont_sq.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hxu_lp : MemLp (fun x ↦ x ^ (α / 2) * deriv u x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have haesm : AEStronglyMeasurable (fun x ↦ x ^ (α / 2) * deriv u x)
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hcont : ContinuousOn (fun x ↦ x ^ (α / 2) * (-c₁ * (2 - α) * x ^ (1 - α) +
          β₀ * (1 - α) * x ^ (-α))) (Ioo 0 1) := by
        refine (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hα.1])).continuousOn.mul ?_
        refine (continuousOn_const.mul ?_).add (continuousOn_const.mul ?_)
        · exact (continuous_id.rpow_const fun _ ↦ Or.inr h1α_pos.le).continuousOn
        · intro x hx
          exact (Real.continuousAt_rpow_const x (-α) (Or.inl (ne_of_gt hx.1))).continuousWithinAt
      exact (hcont.aestronglyMeasurable measurableSet_Ioo).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
          dsimp only; rw [(hu_deriv x hx).deriv])
    have hbound_lp : MemLp (fun x : ℝ ↦ (|c₁| * (2 - α) + |β₀| * (1 - α)) * x ^ (-(α / 2)))
        2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hsq_int : IntervalIntegrable (fun x : ℝ ↦ x ^ (-α)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.2])
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hsq_int
      have haesm_b : AEStronglyMeasurable
          (fun x : ℝ ↦ (|c₁| * (2 - α) + |β₀| * (1 - α)) * x ^ (-(α / 2)))
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        have hcont : ContinuousOn
            (fun x : ℝ ↦ (|c₁| * (2 - α) + |β₀| * (1 - α)) * x ^ (-(α / 2))) (Ioo 0 1) := by
          refine continuousOn_const.mul fun x hx ↦ ?_
          exact (Real.continuousAt_rpow_const x (-(α / 2))
            (Or.inl (ne_of_gt hx.1))).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioo
      refine (memLp_two_iff_integrable_sq_norm haesm_b).mpr ?_
      have hint_mul := hsq_int.const_mul ((|c₁| * (2 - α) + |β₀| * (1 - α)) ^ 2)
      refine hint_mul.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
      dsimp only
      have hnn : 0 ≤ (|c₁| * (2 - α) + |β₀| * (1 - α)) * x ^ (-(α / 2)) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le _)
      rw [Real.norm_of_nonneg hnn, mul_pow, ← Real.rpow_mul_natCast hx.1.le]
      congr 2; push_cast; ring
    refine hbound_lp.mono' haesm (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    have h1 := mul_le_mul_of_nonneg_left (hflux_bound x hx) (Real.rpow_nonneg hx.1.le (α / 2))
    have hrpow_id : x ^ (α / 2) * x ^ (-α) = x ^ (-(α / 2)) := by
      rw [← Real.rpow_add hx.1]; congr 1; ring
    calc x ^ (α / 2) * |deriv u x|
        ≤ x ^ (α / 2) * ((|c₁| * (2 - α) + |β₀| * (1 - α)) * x ^ (-α)) := h1
      _ = (|c₁| * (2 - α) + |β₀| * (1 - α)) * (x ^ (α / 2) * x ^ (-α)) := by ring
      _ = (|c₁| * (2 - α) + |β₀| * (1 - α)) * x ^ (-(α / 2)) := by rw [hrpow_id]
  have hu1 : u 1 = 0 := by
    dsimp only [u]; rw [Real.one_rpow, Real.one_rpow]; ring
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
    (((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
      (n := 1)).absolutelyContinuousOnInterval
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have h := hg_ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at h
  have hdg_lp : MemLp (deriv g) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hd_eq : ∀ x, deriv g x = -c₁ * (2 - α) := fun x ↦ by
      dsimp only [g]
      exact (((hasDerivAt_id x).const_mul (-c₁ * (2 - α))).add_const (β₀ * (1 - α))).congr_deriv
        (by ring) |>.deriv
    have hconst : MemLp (fun _ : ℝ ↦ -c₁ * (2 - α)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      memLp_const _
    exact hconst.ae_eq (ae_of_all _ fun x ↦ (hd_eq x).symm)
  have hflux : robinBoundaryFlux α u = g 0 :=
    robinBoundaryFlux_eq_of_eqOn hg_cont hg_eq
  have hu0 : u 0 = (1 - α) * β₁ := by
    dsimp only [u, c₁]
    rw [Real.zero_rpow h2α_pos.ne', Real.zero_rpow h1α_pos.ne']
    ring
  have hg0 : g 0 = β₀ * (1 - α) := by dsimp only [g]; ring
  have hmem1 : MemH1Alpha α u := ⟨hu_lp, hu_ac, hxu_lp, hu1⟩
  have hmem2 : MemH2Alpha α u := ⟨hmem1, g, hg_ac, hg_eq, hdg_lp⟩
  refine ⟨u, ⟨hmem2, ?_⟩, ?_⟩
  · rw [hflux, hu0, hg0]; ring
  · rw [hu0]
    exact mul_ne_zero h1α_pos.ne' hH.2.2

/-! ### Non-Impulsive Classical Solutions and Contraction Semigroup Well-Posedness -/

/-- Classical solution predicate for the non-impulsive degenerate Robin parabolic equation
`\eqref{1.2}` on $(0, 1) \times (0, T]$ with initial condition $u(\cdot, 0) = u_0 \in L^2(0, 1)$,
capturing the PDE $\partial_t u - (x^\alpha u_x)_x = 0$, domain membership $u(\cdot, t) \in
D(\mathcal{A})$ and $\partial_t u(\cdot, t) \in D(\mathcal{A})$, boundary decay at $x = 0$
(`\cite{Alabau-Boussouira2006}`, line 484), and classical $C^{1,3}$ regularity with differentiation
under the integral sign on $(0, T)$ (`Section 2` and `Section 3.2`). -/
def IsClassicalDegenerateRobinSol (α β₀ β₁ T : ℝ) (u₀ : L2Unit) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ uL2 : ℝ → L2Unit,
    ContinuousOn uL2 (Icc 0 T) ∧
    uL2 0 = u₀ ∧
    (∀ t ∈ Ioc 0 T, (uL2 t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u t) ∧
    (∀ t ∈ Ioc 0 T, HasDerivAt (fun s ↦ ‖uL2 s‖ ^ 2)
      (2 * ∫ x in (0 : ℝ)..1, deriv (fun s ↦ u s x) t * u t x) t) ∧
    (∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun s ↦ u s x) t - degenerateRobinOp α (u t) x = 0) ∧
    (∀ t ∈ Ioc 0 T, MemDegenerateRobinDomain α β₀ β₁ (u t)) ∧
    (∀ t ∈ Ioc 0 T,
      Tendsto (fun x ↦ x ^ (3 - α) * u t x ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      Tendsto (fun x ↦ x ^ (1 - α) * u t x ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0)) ∧
    (∀ t ∈ Ioo 0 T,
      ContDiffOn ℝ 3 (u t) (Ioo 0 1) ∧
      (∃ m : ℝ, Tendsto (deriv (u t)) (nhdsWithin 1 (Iio 1)) (nhds m)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun r ↦ u r x) t) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (fun r ↦ deriv (u r) x) t ∧
        deriv (fun r ↦ deriv (u r) x) t = deriv (fun y ↦ deriv (fun r ↦ u r y) t) x) ∧
      MemDegenerateRobinDomain α β₀ β₁ (fun x ↦ deriv (fun r ↦ u r x) t)) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, ∀ h ∈ Ioc (0 : ℝ) 1,
      ContinuousOn (fun r ↦ ∫ x in (0 : ℝ)..1,
        Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h))) * u r x ^ 2)
        (Icc 0 T) ∧
      ContinuousOn (fun r ↦ ∫ x in (0 : ℝ)..1,
        (-(degenerateRobinOp α (fun y ↦
            Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * y ^ (2 - α) / (T - r + h)) / 2) * u r y) x +
          ((1 / 2) * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)) / (T - r + h) ^ 2) +
            (1 / 4) * x ^ α *
              (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) / (T - r + h)) ^ 2) *
          (Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h)) / 2) * u r x))) *
        (Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h)) / 2) * u r x))
        (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..1,
            Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h))) * u r x ^ 2)
          (∫ x in (0 : ℝ)..1, deriv (fun r ↦
            Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h))) * u r x ^ 2) t)
          t ∧
        HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..1,
            x ^ α * deriv (fun y ↦
              Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * y ^ (2 - α) / (T - r + h)) / 2) *
                u r y) x ^ 2)
          (∫ x in (0 : ℝ)..1, deriv (fun r ↦
            x ^ α * deriv (fun y ↦
              Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * y ^ (2 - α) / (T - r + h)) / 2) *
                u r y) x ^ 2) t) t ∧
        HasDerivAt (fun r ↦ ∫ x in (0 : ℝ)..1,
            ((1 / 2) * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)) / (T - r + h) ^ 2) +
              (1 / 4) * x ^ α *
                (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) / (T - r + h)) ^ 2) *
            (Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h)) / 2) *
              u r x) ^ 2)
          (∫ x in (0 : ℝ)..1, deriv (fun r ↦
            ((1 / 2) * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)) / (T - r + h) ^ 2) +
              (1 / 4) * x ^ α *
                (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) / (T - r + h)) ^ 2) *
            (Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h)) / 2) *
              u r x) ^ 2) t) t)

/-! ### Impulsive Mild State, Controllability, and Control Cost (`Definitions 1.1–1.2`) -/

/-- Mild solution of the impulsive Cauchy problem `\eqref{ACP}` at time $t \ge 0$ (`Section 2`,
line 208): $y(t) = e^{t\mathcal{A}} y_0 + \mathbf{1}_{\{t \ge \tau\}} e^{(t - \tau)\mathcal{A}}
(1_\omega h)$. -/
def impulsiveMildState (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (τ : ℝ) (h : L2Control κ) (t : ℝ) (y₀ : L2Unit) : L2Unit :=
  S.realOperator t y₀ +
    if τ ≤ t then S.realOperator (t - τ) (extendControl κ hκ h) else 0

/-- Terminal state at $t = T$ when $\tau \le T$:
`impulsiveMildState S κ hκ τ h T y₀` equals
`S.realOperator T y₀ + S.realOperator (T - τ) (extendControl κ hκ h)`. -/
@[simp]
theorem impulsiveMildState_of_le (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) {τ T : ℝ} (hτT : τ ≤ T) (h : L2Control κ) (y₀ : L2Unit) :
    impulsiveMildState S κ hκ τ h T y₀ =
      S.realOperator T y₀ + S.realOperator (T - τ) (extendControl κ hκ h) := by
  simp [impulsiveMildState, hτT]

/-- Null approximate impulse controllability at time $T$ (`Definition 1.1`, line 138, equation
`\eqref{eqT5}`): for every $\epsilon > 0$ and every initial state $y_0 \in L^2(0, 1)$, there exists
an impulse control $h \in L^2(\omega)$ such that $\|y(T)\|_{L^2(0, 1)} \le \epsilon
\|y_0\|_{L^2(0, 1)}$. -/
def IsNullApproxImpulseControllable (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ y₀ : L2Unit,
    ∃ h : L2Control κ, ‖impulsiveMildState S κ hκ τ h T y₀‖ ≤ ε * ‖y₀‖

/-- General approximate impulse controllability at time $T$ (`Remark 1`, line 677): for every
nonzero initial state $y_0 \ne 0$, every target $y_T \in L^2(0, 1)$, and every $\epsilon > 0$,
there exists $h \in L^2(\omega)$ such that
$\|y(T) - y_T\|_{L^2(0, 1)} \le \epsilon \|y_0\|_{L^2(0, 1)}$. -/
def IsApproxImpulseControllable (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ : ℝ) : Prop :=
  ∀ y₀ : L2Unit, y₀ ≠ 0 → ∀ yT : L2Unit, ∀ ε : ℝ, 0 < ε →
    ∃ h : L2Control κ, ‖impulsiveMildState S κ hκ τ h T y₀ - yT‖ ≤ ε * ‖y₀‖

/-- Set of admissible null-approximate impulse controls $\mathcal{R}_{T, \epsilon, y_0}$
(`Section 1`, line 146). -/
def admissibleImpulseControls (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ ε : ℝ) (y₀ : L2Unit) : Set (L2Control κ) :=
  {h : L2Control κ | ‖impulsiveMildState S κ hκ τ h T y₀‖ ≤ ε * ‖y₀‖}

/-- Membership characterization for `admissibleImpulseControls`. -/
@[simp]
theorem mem_admissibleImpulseControls_iff {S : TauCeti.Semigroups.ContractionSemigroup L2Unit}
    {κ : ℝ} {hκ : κ ∈ Ioo 0 1} {T τ ε : ℝ} {y₀ : L2Unit} {h : L2Control κ} :
    h ∈ admissibleImpulseControls S κ hκ T τ ε y₀ ↔
      ‖impulsiveMildState S κ hκ τ h T y₀‖ ≤ ε * ‖y₀‖ :=
  Iff.rfl

/-- Minimal control norm required for initial state $y_0$:
$\inf_{h \in \mathcal{R}_{T, \epsilon, y_0}} \|h\|_{L^2(\omega)}$. -/
def minImpulseControlNorm (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ ε : ℝ) (y₀ : L2Unit) : ℝ :=
  sInf ((fun h : L2Control κ ↦ ‖h‖) '' admissibleImpulseControls S κ hκ T τ ε y₀)

/-- Cost of null approximate impulse control at time $T$ (`Definition 1.2`, line 152):
$\mathcal{P}(T, \epsilon) := \sup_{\|y_0\|_{L^2(0,1)} = 1}
\inf_{h \in \mathcal{R}_{T, \epsilon, y_0}} \|h\|_{L^2(\omega)}$. -/
def impulseControlCost (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ ε : ℝ) : ℝ :=
  sSup ((fun y₀ : L2Unit ↦ minImpulseControlNorm S κ hκ T τ ε y₀) '' {y₀ : L2Unit | ‖y₀‖ = 1})

/-- Unfolding lemma for `impulseControlCost`. -/
theorem impulseControlCost_def (S : TauCeti.Semigroups.ContractionSemigroup L2Unit)
    (κ : ℝ) (hκ : κ ∈ Ioo 0 1) (T τ ε : ℝ) :
    impulseControlCost S κ hκ T τ ε =
      sSup ((fun y₀ : L2Unit ↦ minImpulseControlNorm S κ hκ T τ ε y₀) ''
        {y₀ : L2Unit | ‖y₀‖ = 1}) :=
  rfl

end Papers.arxiv_2505_03663
