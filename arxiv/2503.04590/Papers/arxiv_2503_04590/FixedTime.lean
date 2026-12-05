module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, Le Thi Thanh Hai, "Globally
   Finite time and Globally Fixed-time stable Dynamical Systems for solving Inverse
   Quasi-variational inequality problems", arXiv:2503.04590, https://arxiv.org/abs/2503.04590.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_2503_04590.Polyakov

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fixed-Time Stability Analysis for IQVIPs (`arXiv:2503.04590`, Sections 4.2–4.5)

Formalization of Sections 4.2–4.5 (`\label{sec3}`, lines 556–656) of Tran and Hai
(`arXiv:2503.04590`), building on Polyakov's Lyapunov criterion (`Polyakov.lean`):
1. **Fixed-time projection dynamical system (`\eqref{newydynamicalsystem}`, `\eqref{dnrho}`)**:
   `fixedTimeGain` and `fixedTimeField`, positivity/vanishing criteria, and norm identity.
2. **Remarks 4.1 & 4.2 (`\label{pro3}`, `\label{pro4-fixed}`)**: equivalence between IQVIP
   solutions, equilibria of the nominal projection systems, and equilibria of the fixed-time
   projection dynamical system.
3. **Lemma 4.1 (`\label{prop.1}`) & Proposition 4.1 (`\label{uunique sol for DS}`)**: global
   classical existence and uniqueness of forward trajectories for bi-power normalized flows on
   proper spaces and for the fixed-time IQVIP projection dynamical system under Assumption `(A)`.
4. **Theorem 4.2 (`\label{tr2}`) & sharper `(A)`-only corollary**: global fixed-time stability of
   the unique IQVIP solution `u*` under Assumption `(A)` + `\eqref{dk cho beta}` (and under
   Assumption `(A)` alone), in both general and trigonometric settling-time forms.
-/

@[expose] public section

open Filter Function Metric Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2503_04590

/-! ### 1. Fixed-Time Projection Dynamical System (`\eqref{newydynamicalsystem}`) -/

section FixedTimeVectorField

variable {H : Type*} [NormedAddCommGroup H]

/-- Bi-power norm-normalized scalar gain `c(u)` (`\eqref{dnrho}` / Lemma 4.1) for a general
vector field `T : H → H`. -/
noncomputable def biPowerNormGain (T : H → H) (a₁ a₂ r₁ r₂ : ℝ) (u : H) : ℝ := by
  classical
  exact if T u = 0 then 0 else a₁ / ‖T u‖ ^ (1 - r₁) + a₂ / ‖T u‖ ^ (1 - r₂)

/-- Definitional equality for `biPowerNormGain`. -/
theorem biPowerNormGain_def (T : H → H) (a₁ a₂ r₁ r₂ : ℝ) (u : H) [Decidable (T u = 0)] :
    biPowerNormGain T a₁ a₂ r₁ r₂ u =
      if T u = 0 then 0 else a₁ / ‖T u‖ ^ (1 - r₁) + a₂ / ‖T u‖ ^ (1 - r₂) := by
  dsimp [biPowerNormGain]
  congr 1

/-- Bi-power norm-normalized vector field `u ↦ -(c(u) • T(u))` (`\eqref{newydynamicalsystem}` /
`\eqref{system3}`). -/
noncomputable def biPowerNormField [NormedSpace ℝ H] (T : H → H) (a₁ a₂ r₁ r₂ : ℝ) (u : H) : H :=
  -(biPowerNormGain T a₁ a₂ r₁ r₂ u • T u)

/-- Definitional equality for `biPowerNormField`. -/
theorem biPowerNormField_def [NormedSpace ℝ H] (T : H → H) (a₁ a₂ r₁ r₂ : ℝ) (u : H) :
    biPowerNormField T a₁ a₂ r₁ r₂ u = -(biPowerNormGain T a₁ a₂ r₁ r₂ u • T u) := rfl

@[simp]
theorem biPowerNormGain_of_eq_zero {T : H → H} (a₁ a₂ r₁ r₂ : ℝ) {u : H} (hu : T u = 0) :
    biPowerNormGain T a₁ a₂ r₁ r₂ u = 0 := by
  classical
  exact ite_eq_left hu

theorem biPowerNormGain_of_ne_zero {T : H → H} (a₁ a₂ r₁ r₂ : ℝ) {u : H} (hu : T u ≠ 0) :
    biPowerNormGain T a₁ a₂ r₁ r₂ u = a₁ / ‖T u‖ ^ (1 - r₁) + a₂ / ‖T u‖ ^ (1 - r₂) := by
  classical
  exact ite_eq_right hu

theorem biPowerNormGain_nonneg (T : H → H) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (r₁ r₂ : ℝ) (u : H) : 0 ≤ biPowerNormGain T a₁ a₂ r₁ r₂ u := by
  by_cases hu : T u = 0
  · simp [hu]
  · rw [biPowerNormGain_of_ne_zero _ _ _ _ hu]
    have hnorm : 0 < ‖T u‖ := norm_pos_iff.mpr hu
    positivity

theorem biPowerNormGain_eq_zero_iff (T : H → H) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (r₁ r₂ : ℝ) (u : H) : biPowerNormGain T a₁ a₂ r₁ r₂ u = 0 ↔ T u = 0 := by
  by_cases hu : T u = 0
  · simp [hu]
  · rw [biPowerNormGain_of_ne_zero _ _ _ _ hu]
    have hnorm : 0 < ‖T u‖ := norm_pos_iff.mpr hu
    have hpos : 0 < a₁ / ‖T u‖ ^ (1 - r₁) + a₂ / ‖T u‖ ^ (1 - r₂) := by positivity
    simp [hu, hpos.ne']

theorem biPowerNormGain_pos_iff (T : H → H) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (r₁ r₂ : ℝ) (u : H) : 0 < biPowerNormGain T a₁ a₂ r₁ r₂ u ↔ T u ≠ 0 := by
  rw [ne_eq, ← biPowerNormGain_eq_zero_iff T ha₁ ha₂ r₁ r₂ u]
  exact ⟨ne_of_gt, fun h ↦
    lt_of_le_of_ne (biPowerNormGain_nonneg T ha₁.le ha₂.le r₁ r₂ u) (Ne.symm h)⟩

theorem norm_biPowerNormField_eq [NormedSpace ℝ H] (T : H → H) {a₁ a₂ r₁ r₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (u : H) :
    ‖biPowerNormField T a₁ a₂ r₁ r₂ u‖ = a₁ * ‖T u‖ ^ r₁ + a₂ * ‖T u‖ ^ r₂ := by
  by_cases hu : T u = 0
  · simp [biPowerNormField_def, hu, Real.zero_rpow hr₁.ne', Real.zero_rpow hr₂.ne']
  · have hx : 0 < ‖T u‖ := norm_pos_iff.mpr hu
    have hc_nn : 0 ≤ biPowerNormGain T a₁ a₂ r₁ r₂ u :=
      biPowerNormGain_nonneg T ha₁ ha₂ r₁ r₂ u
    rw [biPowerNormField_def, norm_neg, norm_smul, Real.norm_of_nonneg hc_nn,
      biPowerNormGain_of_ne_zero _ _ _ _ hu, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
    have hrpow : ∀ r : ℝ, ‖T u‖ / ‖T u‖ ^ (1 - r) = ‖T u‖ ^ r := fun r ↦ by
      rw [div_eq_mul_one_div, one_div, ← Real.rpow_neg hx.le]
      nth_rw 1 [← Real.rpow_one ‖T u‖]
      rw [← Real.rpow_add hx]
      congr 1; ring
    rw [mul_div_assoc, mul_div_assoc, hrpow r₁, hrpow r₂]

section IQVIFixedTime

variable [InnerProductSpace ℝ H]

/-- State-dependent gain function `ψ(u)` (`\eqref{dnrho}`, lines 561–568) for the fixed-time
IQVIP projection dynamical system `\eqref{newydynamicalsystem}`. -/
noncomputable def fixedTimeGain (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H)
    (α a₁ a₂ r₁ r₂ : ℝ) (u : H) : ℝ :=
  biPowerNormGain (iqviResidual Φ hne hcomp hconv f α) a₁ a₂ r₁ r₂ u

/-- Definitional equality for `fixedTimeGain`. -/
theorem fixedTimeGain_def (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H)
    (α a₁ a₂ r₁ r₂ : ℝ) (u : H) [Decidable (iqviResidual Φ hne hcomp hconv f α u = 0)] :
    fixedTimeGain Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ u =
      if iqviResidual Φ hne hcomp hconv f α u = 0 then 0
      else a₁ / ‖iqviResidual Φ hne hcomp hconv f α u‖ ^ (1 - r₁) +
        a₂ / ‖iqviResidual Φ hne hcomp hconv f α u‖ ^ (1 - r₂) := by
  dsimp [fixedTimeGain, biPowerNormGain]
  congr 1

/-- Vector field of the fixed-time projection dynamical system `\eqref{newydynamicalsystem}`
(line 558): `u ↦ -ψ(u) (f(u) - P_{Φ(u)}(f(u) - α u))`. -/
noncomputable def fixedTimeField (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H)
    (α a₁ a₂ r₁ r₂ : ℝ) (u : H) : H :=
  biPowerNormField (iqviResidual Φ hne hcomp hconv f α) a₁ a₂ r₁ r₂ u

/-- Definitional equality for `fixedTimeField`. -/
theorem fixedTimeField_def (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H)
    (α a₁ a₂ r₁ r₂ : ℝ) (u : H) :
    fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ u =
      -(fixedTimeGain Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ u •
        iqviResidual Φ hne hcomp hconv f α u) := rfl

@[simp]
theorem fixedTimeGain_eq_zero_iff (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H)
    {α a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (r₁ r₂ : ℝ) (u : H) :
    fixedTimeGain Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ u = 0 ↔
      iqviResidual Φ hne hcomp hconv f α u = 0 :=
  biPowerNormGain_eq_zero_iff _ ha₁ ha₂ r₁ r₂ u

theorem fixedTimeGain_pos_iff (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H)
    {α a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (r₁ r₂ : ℝ) (u : H) :
    0 < fixedTimeGain Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ u ↔
      iqviResidual Φ hne hcomp hconv f α u ≠ 0 :=
  biPowerNormGain_pos_iff _ ha₁ ha₂ r₁ r₂ u

theorem norm_fixedTimeField_eq (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u)) (f : H → H)
    {α a₁ a₂ r₁ r₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (u : H) :
    ‖fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ u‖ =
      a₁ * ‖iqviResidual Φ hne hcomp hconv f α u‖ ^ r₁ +
        a₂ * ‖iqviResidual Φ hne hcomp hconv f α u‖ ^ r₂ :=
  norm_biPowerNormField_eq _ ha₁ ha₂ hr₁ hr₂ u

end IQVIFixedTime

end FixedTimeVectorField

/-! ### 3. Equilibrium Characterizations (Remarks 4.1 & 4.2) -/

section Remarks41And42

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equivalence between equilibria of `\eqref{newydynamicalsystem}` and zeros of the projected
residual `iqviResidual`. -/
theorem isEquilibrium_fixedTimeField_iff_iqviResidual_eq_zero (Φ : H → Set H)
    (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    {f : H → H} {α a₁ a₂ r₁ r₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {uStar : H} :
    IsEquilibrium (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) uStar ↔
      iqviResidual Φ hne hcomp hconv f α uStar = 0 := by
  rw [isEquilibrium_iff, fixedTimeField_def, neg_eq_zero, smul_eq_zero,
    fixedTimeGain_eq_zero_iff Φ hne hcomp hconv f ha₁ ha₂ r₁ r₂ uStar, or_self]

/-- **Remark 4.1 (`\label{pro3}`, constant-gain case)**: `u*` is an equilibrium point of
`\eqref{newydynamicalsystem}` if and only if it is an equilibrium point of the constant-gain
nominal system `\eqref{firstdynamicalsystem1}`. -/
theorem isEquilibrium_fixedTimeField_iff_nominalField (Φ : H → Set H)
    (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    {f : H → H} {α σ a₁ a₂ r₁ r₂ : ℝ} (hσ : 0 < σ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {uStar : H} :
    IsEquilibrium (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) uStar ↔
      IsEquilibrium (nominalField Φ hne hcomp hconv f α σ) uStar := by
  rw [isEquilibrium_fixedTimeField_iff_iqviResidual_eq_zero Φ hne hcomp hconv ha₁ ha₂,
    isEquilibrium_iff, nominalField_def, neg_eq_zero, smul_eq_zero, or_iff_right hσ.ne']

/-- **Remark 4.1 (`\label{pro3}`, time-varying gain `\eqref{firstdynamicalsystem}`)**: `u*` is an
equilibrium point of `\eqref{newydynamicalsystem}` if and only if it is an equilibrium point of
`\eqref{firstdynamicalsystem}` for every `t > 0`. -/
theorem isEquilibrium_fixedTimeField_iff_nominalFieldTimeVar (Φ : H → Set H)
    (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    {f : H → H} {α a₁ a₂ r₁ r₂ : ℝ} {σ : ℝ → ℝ}
    (hσ : ∀ t > 0, 0 < σ t) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {uStar : H} :
    IsEquilibrium (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) uStar ↔
      ∀ t > 0, IsEquilibrium (nominalFieldTimeVar Φ hne hcomp hconv f α σ t) uStar := by
  rw [isEquilibrium_fixedTimeField_iff_iqviResidual_eq_zero Φ hne hcomp hconv ha₁ ha₂]
  constructor
  · intro hz t _
    simp [isEquilibrium_iff, nominalFieldTimeVar_def, hz]
  · intro h
    have h1 := h 1 one_pos
    rw [isEquilibrium_iff, nominalFieldTimeVar_def, neg_eq_zero, smul_eq_zero,
      or_iff_right (hσ 1 one_pos).ne'] at h1
    exact h1

/-- **Remark 4.2 (`\label{pro4-fixed}`)**: for `0 < α`, `u*` solves `IQVIP(Φ, f)` if and only if
it is an equilibrium point of the fixed-time dynamical system `\eqref{newydynamicalsystem}`. -/
theorem isIQVIPSol_iff_isEquilibrium_fixedTimeField (Φ : H → Set H)
    (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    {f : H → H} {α a₁ a₂ r₁ r₂ : ℝ} (hα : 0 < α) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {uStar : H} :
    IsIQVIPSol Φ f uStar ↔
      IsEquilibrium (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) uStar := by
  rw [isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hα,
    isEquilibrium_fixedTimeField_iff_iqviResidual_eq_zero Φ hne hcomp hconv ha₁ ha₂]

end Remarks41And42

/-! ### 4. Global Classical Existence and Uniqueness (Lemma 4.1 & Proposition 4.1) -/

section GlobalExistenceUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasFDerivAt_half_norm_sq_sub (uStar u : H) :
    HasFDerivAt (fun z : H ↦ (1 / 2 : ℝ) * ‖z - uStar‖ ^ 2) (innerSL ℝ (u - uStar)) u := by
  have hid : HasFDerivAt (fun z : H ↦ z - uStar) (ContinuousLinearMap.id ℝ H) u :=
    (hasFDerivAt_id u).sub_const uStar
  have hinner : HasFDerivAt (fun z : H ↦ ⟪z - uStar, z - uStar⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ (u - uStar)) u := by
    refine (hid.inner ℝ hid).congr_fderiv ?_
    ext v
    simp [two_smul, inner_sub_left, inner_sub_right, real_inner_comm]
  have hsq : (fun z : H ↦ (1 / 2 : ℝ) * ‖z - uStar‖ ^ 2) =
      fun z : H ↦ (1 / 2 : ℝ) * ⟪z - uStar, z - uStar⟫_ℝ := by
    ext z; rw [real_inner_self_eq_norm_sq]
  rw [hsq]
  simpa [smul_smul] using hinner.const_mul (1 / 2 : ℝ)

private lemma continuous_biPowerNormField {T : H → H} (hT : Continuous T)
    {a₁ a₂ r₁ r₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Continuous (biPowerNormField T a₁ a₂ r₁ r₂) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : T u = 0
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hFu : biPowerNormField T a₁ a₂ r₁ r₂ u = 0 := by simp [biPowerNormField_def, hu]
    rw [hFu]
    simp only [sub_zero, norm_biPowerNormField_eq T ha₁ ha₂ hr₁ hr₂]
    have hnorm_tendsto : Tendsto (fun w ↦ ‖T w‖) (𝓝 u) (𝓝 0) := by
      have h0 : ‖T u‖ = 0 := by simp [hu]
      rw [← h0]
      exact (continuous_norm.comp hT).continuousAt.tendsto
    have h1 : Tendsto (fun w ↦ a₁ * ‖T w‖ ^ r₁) (𝓝 u) (𝓝 0) := by
      have hr := (continuous_id.rpow_const fun _ ↦ Or.inr hr₁.le).continuousAt.tendsto.comp
        hnorm_tendsto
      simpa [Real.zero_rpow hr₁.ne'] using hr.const_mul a₁
    have h2 : Tendsto (fun w ↦ a₂ * ‖T w‖ ^ r₂) (𝓝 u) (𝓝 0) := by
      have hr := (continuous_id.rpow_const fun _ ↦ Or.inr hr₂.le).continuousAt.tendsto.comp
        hnorm_tendsto
      simpa [Real.zero_rpow hr₂.ne'] using hr.const_mul a₂
    simpa using h1.add h2
  · have hopen : {w : H | T w ≠ 0} ∈ 𝓝 u := (isOpen_ne.preimage hT).mem_nhds hu
    have hnorm_cont : ContinuousAt (fun w ↦ ‖T w‖) u := (continuous_norm.comp hT).continuousAt
    have hnorm_ne : ‖T u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hr1 : ContinuousAt (fun w ↦ a₁ / ‖T w‖ ^ (1 - r₁)) u :=
      continuousAt_const.div (hnorm_cont.rpow_const (Or.inl hnorm_ne))
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _).ne'
    have hr2 : ContinuousAt (fun w ↦ a₂ / ‖T w‖ ^ (1 - r₂)) u :=
      continuousAt_const.div (hnorm_cont.rpow_const (Or.inl hnorm_ne))
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _).ne'
    have hg_cont :
        ContinuousAt (fun w ↦ -(a₁ / ‖T w‖ ^ (1 - r₁) + a₂ / ‖T w‖ ^ (1 - r₂)) • T w) u :=
      ((hr1.add hr2).neg).smul hT.continuousAt
    refine hg_cont.congr ?_
    filter_upwards [hopen] with w hw
    rw [biPowerNormField_def, biPowerNormGain_of_ne_zero _ _ _ _ hw, neg_smul]

private lemma rpow_le_max_endpoints {m M t p : ℝ} (hm : 0 < m) (ht : t ∈ Icc m M) :
    t ^ p ≤ max (m ^ p) (M ^ p) := by
  rcases le_or_gt 0 p with hp | hn
  · exact le_max_of_le_right (Real.rpow_le_rpow (hm.le.trans ht.1) ht.2 hp)
  · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos hm ht.1 hn.le)

private lemma lipschitzOnWith_rpow_Icc {m M q : ℝ} (hm : 0 < m) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun t : ℝ ↦ t ^ q) (Icc m M) := by
  let B : ℝ := |q| * max (m ^ (q - 1)) (M ^ (q - 1))
  have hB_nn : 0 ≤ B :=
    mul_nonneg (abs_nonneg q) (le_max_of_le_left (Real.rpow_nonneg hm.le _))
  refine ⟨⟨B, hB_nn⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hderiv : ∀ t ∈ Icc m M, HasDerivWithinAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) (Icc m M) t :=
    fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (hm.trans_le ht.1).ne')).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc m M, ‖q * t ^ (q - 1)‖ ≤ B := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hm.trans_le ht.1) _)]
    exact mul_le_mul_of_nonneg_left (rpow_le_max_endpoints hm ht) (abs_nonneg q)
  have h := (convex_Icc m M).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hy hx
  change |x ^ q - y ^ q| ≤ B * |x - y|
  simpa only [Real.norm_eq_abs] using h

private lemma locallyLipschitzOn_compl_biPowerNormField {T : H → H} {uBar : H}
    (hT_lip : LocallyLipschitz T) (hT_pos : ∀ u ≠ uBar, 0 < ⟪u - uBar, T u⟫_ℝ)
    {a₁ a₂ r₁ r₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    LocallyLipschitzOn ({uBar}ᶜ) (biPowerNormField T a₁ a₂ r₁ r₂) := by
  intro u₀ hu₀
  have hTu₀_ne : T u₀ ≠ 0 := fun h0 ↦ by
    have := hT_pos u₀ hu₀; rw [h0, inner_zero_right] at this; exact lt_irrefl 0 this
  have hnorm₀_pos : 0 < ‖T u₀‖ := norm_pos_iff.mpr hTu₀_ne
  obtain ⟨K, s, hs, hlip_s⟩ := hT_lip u₀
  have hT_cont : ContinuousAt T u₀ := hlip_s.continuousOn.continuousAt hs
  let m : ℝ := ‖T u₀‖ / 2
  let M : ℝ := ‖T u₀‖ + 1
  have hm_pos : 0 < m := half_pos hnorm₀_pos
  have hnhds_m : {w : H | m < ‖T w‖} ∈ 𝓝 u₀ :=
    (continuous_norm.continuousAt.comp hT_cont).preimage_mem_nhds
      (Ioi_mem_nhds (half_lt_self hnorm₀_pos))
  have hnhds_M : {w : H | ‖T w‖ < M} ∈ 𝓝 u₀ :=
    (continuous_norm.continuousAt.comp hT_cont).preimage_mem_nhds
      (Iio_mem_nhds (by dsimp [M]; linarith))
  let U : Set H := s ∩ ({w : H | m < ‖T w‖} ∩ {w : H | ‖T w‖ < M})
  have hU_nhds : U ∈ 𝓝[{uBar}ᶜ] u₀ :=
    nhdsWithin_le_nhds (inter_mem hs (inter_mem hnhds_m hnhds_M))
  obtain ⟨C₁, hC₁⟩ := lipschitzOnWith_rpow_Icc (M := M) (q := r₁ - 1) hm_pos
  obtain ⟨C₂, hC₂⟩ := lipschitzOnWith_rpow_Icc (M := M) (q := r₂ - 1) hm_pos
  let B_c : ℝ := a₁ * max (m ^ (r₁ - 1)) (M ^ (r₁ - 1)) + a₂ * max (m ^ (r₂ - 1)) (M ^ (r₂ - 1))
  have hB_c_nn : 0 ≤ B_c := by
    have : 0 ≤ max (m ^ (r₁ - 1)) (M ^ (r₁ - 1)) :=
      le_max_of_le_left (Real.rpow_nonneg hm_pos.le _)
    have : 0 ≤ max (m ^ (r₂ - 1)) (M ^ (r₂ - 1)) :=
      le_max_of_le_left (Real.rpow_nonneg hm_pos.le _)
    positivity
  let L_tot : ℝ≥0 :=
    ⟨(a₁ * (C₁ : ℝ) + a₂ * (C₂ : ℝ)) * (K : ℝ) * M + B_c * (K : ℝ), by positivity⟩
  refine ⟨L_tot, U, hU_nhds, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hx_mem : ‖T x‖ ∈ Icc m M := ⟨hx.2.1.le, hx.2.2.le⟩
  have hy_mem : ‖T y‖ ∈ Icc m M := ⟨hy.2.1.le, hy.2.2.le⟩
  have hx_ne : T x ≠ 0 := norm_pos_iff.mp (hm_pos.trans hx.2.1)
  have hy_ne : T y ≠ 0 := norm_pos_iff.mp (hm_pos.trans hy.2.1)
  have hnorm_lip : |‖T x‖ - ‖T y‖| ≤ (K : ℝ) * ‖x - y‖ :=
    (abs_norm_sub_norm_le _ _).trans
      (by simpa [dist_eq_norm] using (hlip_s.mono inter_subset_left).dist_le_mul x hx y hy)
  have hrpow_inv : ∀ (z r : ℝ), 0 < z → 1 / z ^ (1 - r) = z ^ (r - 1) := fun z r hz ↦ by
    rw [one_div, ← Real.rpow_neg hz.le]
    congr 1; ring
  let c : H → ℝ := biPowerNormGain T a₁ a₂ r₁ r₂
  have hc_eq : ∀ w : H, T w ≠ 0 → c w = a₁ * ‖T w‖ ^ (r₁ - 1) + a₂ * ‖T w‖ ^ (r₂ - 1) :=
    fun w hw ↦ by
      dsimp [c]
      rw [biPowerNormGain_of_ne_zero _ _ _ _ hw,
        show a₁ / ‖T w‖ ^ (1 - r₁) = a₁ * (1 / ‖T w‖ ^ (1 - r₁)) by ring,
        show a₂ / ‖T w‖ ^ (1 - r₂) = a₂ * (1 / ‖T w‖ ^ (1 - r₂)) by ring,
        hrpow_inv _ r₁ (norm_pos_iff.mpr hw), hrpow_inv _ r₂ (norm_pos_iff.mpr hw)]
  have hc_diff : |c x - c y| ≤ (a₁ * (C₁ : ℝ) + a₂ * (C₂ : ℝ)) * (K : ℝ) * ‖x - y‖ := by
    rw [hc_eq x hx_ne, hc_eq y hy_ne]
    have hd1 : |‖T x‖ ^ (r₁ - 1) - ‖T y‖ ^ (r₁ - 1)| ≤ (C₁ : ℝ) * ((K : ℝ) * ‖x - y‖) :=
      (by simpa [Real.dist_eq] using hC₁.dist_le_mul ‖T x‖ hx_mem ‖T y‖ hy_mem :
        |‖T x‖ ^ (r₁ - 1) - ‖T y‖ ^ (r₁ - 1)| ≤ (C₁ : ℝ) * |‖T x‖ - ‖T y‖|).trans
        (mul_le_mul_of_nonneg_left hnorm_lip C₁.coe_nonneg)
    have hd2 : |‖T x‖ ^ (r₂ - 1) - ‖T y‖ ^ (r₂ - 1)| ≤ (C₂ : ℝ) * ((K : ℝ) * ‖x - y‖) :=
      (by simpa [Real.dist_eq] using hC₂.dist_le_mul ‖T x‖ hx_mem ‖T y‖ hy_mem :
        |‖T x‖ ^ (r₂ - 1) - ‖T y‖ ^ (r₂ - 1)| ≤ (C₂ : ℝ) * |‖T x‖ - ‖T y‖|).trans
        (mul_le_mul_of_nonneg_left hnorm_lip C₂.coe_nonneg)
    calc |(a₁ * ‖T x‖ ^ (r₁ - 1) + a₂ * ‖T x‖ ^ (r₂ - 1)) -
          (a₁ * ‖T y‖ ^ (r₁ - 1) + a₂ * ‖T y‖ ^ (r₂ - 1))|
        = |a₁ * (‖T x‖ ^ (r₁ - 1) - ‖T y‖ ^ (r₁ - 1)) +
            a₂ * (‖T x‖ ^ (r₂ - 1) - ‖T y‖ ^ (r₂ - 1))| := by ring_nf
      _ ≤ |a₁ * (‖T x‖ ^ (r₁ - 1) - ‖T y‖ ^ (r₁ - 1))| +
            |a₂ * (‖T x‖ ^ (r₂ - 1) - ‖T y‖ ^ (r₂ - 1))| := abs_add_le _ _
      _ = a₁ * |‖T x‖ ^ (r₁ - 1) - ‖T y‖ ^ (r₁ - 1)| +
            a₂ * |‖T x‖ ^ (r₂ - 1) - ‖T y‖ ^ (r₂ - 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha₁, abs_of_nonneg ha₂]
      _ ≤ a₁ * ((C₁ : ℝ) * ((K : ℝ) * ‖x - y‖)) +
            a₂ * ((C₂ : ℝ) * ((K : ℝ) * ‖x - y‖)) :=
          add_le_add (mul_le_mul_of_nonneg_left hd1 ha₁) (mul_le_mul_of_nonneg_left hd2 ha₂)
      _ = (a₁ * (C₁ : ℝ) + a₂ * (C₂ : ℝ)) * (K : ℝ) * ‖x - y‖ := by ring
  have hcy_le : |c y| ≤ B_c := by
    rw [abs_of_nonneg (biPowerNormGain_nonneg T ha₁ ha₂ r₁ r₂ y)]
    change c y ≤ B_c
    rw [hc_eq y hy_ne]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (rpow_le_max_endpoints hm_pos hy_mem) ha₁)
      (mul_le_mul_of_nonneg_left (rpow_le_max_endpoints hm_pos hy_mem) ha₂)
  rw [dist_eq_norm, dist_eq_norm, biPowerNormField_def, biPowerNormField_def]
  have hdecomp : -(c x • T x) - -(c y • T y) = -((c x - c y) • T x + c y • (T x - T y)) := by
    rw [sub_smul, smul_sub]; abel
  rw [hdecomp, norm_neg]
  have hT_diff : ‖T x - T y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using (hlip_s.mono inter_subset_left).dist_le_mul x hx y hy
  have hL_eq : ((a₁ * (C₁ : ℝ) + a₂ * (C₂ : ℝ)) * (K : ℝ) * ‖x - y‖) * M +
      B_c * ((K : ℝ) * ‖x - y‖) =
      ((a₁ * (C₁ : ℝ) + a₂ * (C₂ : ℝ)) * (K : ℝ) * M + B_c * (K : ℝ)) * ‖x - y‖ := by ring
  calc ‖(c x - c y) • T x + c y • (T x - T y)‖
      ≤ ‖(c x - c y) • T x‖ + ‖c y • (T x - T y)‖ := norm_add_le _ _
    _ = |c x - c y| * ‖T x‖ + |c y| * ‖T x - T y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ((a₁ * (C₁ : ℝ) + a₂ * (C₂ : ℝ)) * (K : ℝ) * ‖x - y‖) * M +
          B_c * ((K : ℝ) * ‖x - y‖) :=
        add_le_add
          (mul_le_mul hc_diff hx_mem.2 (norm_nonneg _) (by positivity))
          (mul_le_mul hcy_le hT_diff (norm_nonneg _) hB_c_nn)
    _ = (L_tot : ℝ) * ‖x - y‖ := hL_eq

private lemma antitoneOn_half_norm_sq_Icc {T : H → H} {uBar : H}
    (hT_pos : ∀ u ≠ uBar, 0 < ⟪u - uBar, T u⟫_ℝ) {a₁ a₂ r₁ r₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    {y₀ : H} {δ : ℝ} {x : ℝ → H}
    (hx : ODE.IsLocalForwardODESol (biPowerNormField T a₁ a₂ r₁ r₂) Set.univ y₀ δ x) :
    AntitoneOn (fun t ↦ (1 / 2 : ℝ) * ‖x t - uBar‖ ^ 2) (Icc 0 δ) := by
  let w : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖x t - uBar‖ ^ 2
  have hw_cont : ContinuousOn w (Icc 0 δ) :=
    continuousOn_const.mul
      ((continuous_norm.comp_continuousOn (hx.continuousOn.sub continuousOn_const)).pow 2)
  refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc 0 δ) hw_cont
    (countable_singleton δ) fun t ht ↦ ?_
  have ht_lt : t < δ := lt_of_le_of_ne ht.1.2 ht.2
  have hwd : HasDerivWithinAt w ⟪x t - uBar, biPowerNormField T a₁ a₂ r₁ r₂ (x t)⟫_ℝ (Ici t) t :=
    (hasFDerivAt_half_norm_sq_sub uBar (x t)).comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ⟨ht.1.1, ht_lt⟩)
  have hd_le : ⟪x t - uBar, biPowerNormField T a₁ a₂ r₁ r₂ (x t)⟫_ℝ ≤ 0 := by
    rw [biPowerNormField_def, inner_neg_right, real_inner_smul_right, neg_nonpos]
    rcases eq_or_ne (x t) uBar with heq | hne
    · simp [heq]
    · exact mul_nonneg (biPowerNormGain_nonneg T ha₁ ha₂ r₁ r₂ (x t)) (hT_pos (x t) hne).le
  rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hwd.mono Ioi_subset_Ici_self)).2]
  exact EReal.coe_le_coe_iff.mpr hd_le

private lemma antitoneOn_half_norm_sq_Ici {T : H → H} {uBar : H}
    (hT_pos : ∀ u ≠ uBar, 0 < ⟪u - uBar, T u⟫_ℝ) {a₁ a₂ r₁ r₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    {u₀ : H} {x : ℝ → H}
    (hx : ODE.IsGlobalForwardODESol (biPowerNormField T a₁ a₂ r₁ r₂) Set.univ u₀ x) :
    AntitoneOn (fun t ↦ (1 / 2 : ℝ) * ‖x t - uBar‖ ^ 2) (Ici 0) := fun _ ht₁ _ _ hle ↦
  antitoneOn_half_norm_sq_Icc hT_pos ha₁ ha₂ (hx.restrict_Icc (ht₁.trans hle))
    ⟨ht₁, hle⟩ ⟨ht₁.trans hle, le_rfl⟩ hle

/-- **Lemma 4.1 (`\label{prop.1}`, Garg et al. 2021, lines 584–599)**: on a proper real inner
product space `H`, if `T : H → H` is locally Lipschitz with `T uBar = 0` and
`⟪u - uBar, T u⟫ > 0` for all `u ≠ uBar`, and `a₁, a₂ > 0`, `r₁ ∈ (0, 1)`, `r₂ > 1`, then from
every initial condition `u₀ : H` the differential equation `\dot{u} = -c(u) T(u)` admits a unique
global forward classical solution on `[0, ∞)`. -/
theorem existsUnique_globalForwardODESol_biPowerNormField [ProperSpace H] {T : H → H} {uBar : H}
    (hT_lip : LocallyLipschitz T) (_ : T uBar = 0)
    (hT_pos : ∀ u ≠ uBar, 0 < ⟪u - uBar, T u⟫_ℝ)
    {a₁ a₂ r₁ r₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hr₁ : 0 < r₁) (_ : r₁ < 1) (hr₂ : 1 < r₂)
    (u₀ : H) :
    (∃ u : ℝ → H, ODE.IsGlobalForwardODESol (biPowerNormField T a₁ a₂ r₁ r₂) Set.univ u₀ u) ∧
      ∀ u₁ u₂ : ℝ → H,
        ODE.IsGlobalForwardODESol (biPowerNormField T a₁ a₂ r₁ r₂) Set.univ u₀ u₁ →
        ODE.IsGlobalForwardODESol (biPowerNormField T a₁ a₂ r₁ r₂) Set.univ u₀ u₂ →
          Set.EqOn u₁ u₂ (Set.Ici 0) := by
  let F : H → H := biPowerNormField T a₁ a₂ r₁ r₂
  have hF_cont : Continuous F :=
    continuous_biPowerNormField hT_lip.continuous ha₁.le ha₂.le hr₁ (zero_lt_one.trans hr₂)
  have hF_lip_compl : LocallyLipschitzOn ({uBar}ᶜ) F :=
    locallyLipschitzOn_compl_biPowerNormField hT_lip hT_pos ha₁.le ha₂.le
  -- 1. Global existence via ball trapping + Cauchy–Peano + coherent gluing
  let R : ℝ := ‖u₀ - uBar‖ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall uBar (R + 1)).exists_bound_of_continuousOn hF_cont.continuousOn
  let L : ℝ := max M 1
  have hL_pos : 0 < L := zero_lt_one.trans_le (le_max_right M 1)
  let δ : ℝ := 1 / L
  have hδ_pos : 0 < δ := div_pos zero_lt_one hL_pos
  have hex_step : ∀ y ∈ closedBall uBar R,
      ∃ α : ℝ → H, ODE.IsLocalForwardODESol F Set.univ y δ α ∧ α δ ∈ closedBall uBar R := by
    intro y hy
    have hsub_ball : closedBall y 1 ⊆ closedBall uBar (R + 1) := fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm] at hy hz ⊢
      calc ‖z - uBar‖ = ‖(z - y) + (y - uBar)‖ := by abel_nf
        _ ≤ ‖z - y‖ + ‖y - uBar‖ := norm_add_le _ _
        _ ≤ 1 + R := add_le_add hz hy
        _ = R + 1 := add_comm 1 R
    have hmul : L * max (δ - 0) (0 - 0) ≤ 1 := by
      rw [sub_zero, sub_self, max_eq_left hδ_pos.le, mul_div_cancel₀ 1 hL_pos.ne']
    obtain ⟨α, _, hα0, _, hα_deriv⟩ :=
      ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
        (f := fun _ ↦ F) (tmin := 0) (tmax := δ) (t₀ := 0) (a := 1) (L := L) (x₀ := y)
        ⟨le_rfl, hδ_pos.le⟩ zero_le_one hL_pos.le hmul
        (hF_cont.comp continuous_snd).continuousOn
        fun _ _ z hz ↦ (hM z (hsub_ball hz)).trans (le_max_left M 1)
    have hsol : ODE.IsLocalForwardODESol F Set.univ y δ α :=
      ⟨hδ_pos.le, hα0, fun _ _ ↦ mem_univ _, hα_deriv⟩
    have hanti := antitoneOn_half_norm_sq_Icc hT_pos ha₁.le ha₂.le hsol
    have hle : (1 / 2 : ℝ) * ‖α δ - uBar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖α 0 - uBar‖ ^ 2 :=
      hanti ⟨le_rfl, hδ_pos.le⟩ ⟨hδ_pos.le, le_rfl⟩ hδ_pos.le
    rw [hα0] at hle
    have hnorm_le : ‖α δ - uBar‖ ≤ ‖y - uBar‖ := by
      have hsq : ‖α δ - uBar‖ ^ 2 ≤ ‖y - uBar‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (α δ - uBar), norm_nonneg (y - uBar)]
    refine ⟨α, hsol, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    exact hnorm_le.trans hy
  choose step hstep_sol hstep_ball using hex_step
  have h0_mem : u₀ ∈ closedBall uBar R := by
    rw [mem_closedBall, dist_eq_norm]; dsimp [R]; linarith
  let buildTower : (n : ℕ) → {x : ℝ → H //
      ODE.IsLocalForwardODESol F Set.univ u₀ ((n : ℝ) * δ) x ∧
        x ((n : ℝ) * δ) ∈ closedBall uBar R} :=
    Nat.rec
      ⟨fun _ ↦ u₀,
        by
          have hz : ODE.IsLocalForwardODESol F Set.univ u₀ 0 (fun _ ↦ u₀) :=
            ODE.IsLocalForwardODESol.of_zero rfl (mem_univ u₀)
          simpa using hz,
        by simpa using h0_mem⟩
      fun n prev ↦
        have htime : (n : ℝ) * δ + δ = ((n + 1 : ℕ) : ℝ) * δ := by push_cast; ring
        ⟨ODE.glueForward (n * δ) prev.1 (step (prev.1 (n * δ)) prev.2.2),
          htime ▸ prev.2.1.glue (hstep_sol (prev.1 (n * δ)) prev.2.2),
          by
            rw [← htime, ODE.glueForward_eq_right (hstep_sol _ prev.2.2).apply_zero
              (le_add_of_nonneg_right hδ_pos.le), add_sub_cancel_left]
            exact hstep_ball _ prev.2.2⟩
  let tower : ℕ → ℝ → H := fun n ↦ (buildTower n).1
  have htower_sol : ∀ n : ℕ, ODE.IsLocalForwardODESol F Set.univ u₀ ((n : ℝ) * δ) (tower n) :=
    fun n ↦ (buildTower n).2.1
  have htower_agree : ∀ {m n : ℕ}, m ≤ n → ∀ t ≤ (m : ℝ) * δ, tower n t = tower m t := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro t ht
      have htk : t ≤ (k : ℝ) * δ :=
        ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) hδ_pos.le)
      dsimp [tower, buildTower]
      rw [ODE.glueForward_of_le _ _ htk]
      exact ih t ht
  let x : ℝ → H := fun t ↦ tower (⌈max t 0 / δ⌉₊ + 1) t
  have hlt_step : ∀ t : ℝ, 0 ≤ t → t < ((⌈max t 0 / δ⌉₊ + 1 : ℕ) : ℝ) * δ := fun t ht ↦ by
    rw [max_eq_left ht]
    have h1 : t / δ < (⌈t / δ⌉₊ + 1 : ℕ) :=
      (Nat.le_ceil (t / δ)).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    calc t = (t / δ) * δ := (div_mul_cancel₀ t hδ_pos.ne').symm
      _ < ((⌈t / δ⌉₊ + 1 : ℕ) : ℝ) * δ := mul_lt_mul_of_pos_right h1 hδ_pos
  have hx_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) ((n : ℝ) * δ) → x t = tower n t := by
    intro n t ht
    let m : ℕ := ⌈max t 0 / δ⌉₊ + 1
    have htm : t ≤ (m : ℝ) * δ := (hlt_step t ht.1).le
    exact (le_total m n).elim
      (fun h ↦ (htower_agree h t htm).symm)
      (fun h ↦ htower_agree h t ht.2)
  have hx_global : ODE.IsGlobalForwardODESol F Set.univ u₀ x := by
    refine ⟨?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · rw [hx_eq 0 ⟨le_rfl, by simp⟩, (htower_sol 0).apply_zero]
    · let n : ℕ := ⌈max t 0 / δ⌉₊ + 1
      have hlt := hlt_step t ht
      have hxt : x t = tower n t := hx_eq n ⟨ht, hlt.le⟩
      rw [hxt]
      have hsub : Icc (0 : ℝ) ((n : ℝ) * δ) ∈ 𝓝[Ici 0] t :=
        mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩
      exact (((htower_sol n).hasDerivWithinAt ⟨ht, hlt.le⟩).congr
        (fun _ hs ↦ hx_eq n hs) hxt).mono_of_mem_nhdsWithin hsub
  -- 2. Global forward uniqueness via `{uBar}ᶜ` local Lipschitz + equilibrium invariance
  have huniq : ∀ y : ℝ → H, ODE.IsGlobalForwardODESol F Set.univ u₀ y → EqOn y x (Ici 0) := by
    intro y hy
    by_contra hne_all
    simp only [Set.EqOn, Set.mem_Ici, not_forall] at hne_all
    let E_diff : Set ℝ := {t : ℝ | 0 ≤ t ∧ y t ≠ x t}
    have hE_ne : E_diff.Nonempty := by
      obtain ⟨t, ht, hne⟩ := hne_all
      exact ⟨t, ht, hne⟩
    have hE_bdd : BddBelow E_diff := ⟨0, fun _ ht ↦ ht.1⟩
    let ts : ℝ := sInf E_diff
    have hts_nn : 0 ≤ ts := le_csInf hE_ne fun _ ht ↦ ht.1
    have h_agree_lt : ∀ s ∈ Ico 0 ts, y s = x s := fun s hs ↦ by
      by_contra hne
      exact not_le_of_gt hs.2 (csInf_le hE_bdd ⟨hs.1, hne⟩)
    have hyx_ts : y ts = x ts := by
      rcases hts_nn.eq_or_lt with h0 | hts_pos
      · rw [← h0, hy.apply_zero, hx_global.apply_zero]
      · have hcont_y : ContinuousWithinAt y (Ioo 0 ts) ts :=
          (hy.continuousOn ts hts_nn).mono fun _ h ↦ h.1.le
        have hcont_x : ContinuousWithinAt x (Ioo 0 ts) ts :=
          (hx_global.continuousOn ts hts_nn).mono fun _ h ↦ h.1.le
        have hcongr : EqOn y x (Ioo 0 ts) := fun s hs ↦ h_agree_lt s (Ioo_subset_Ico_self hs)
        have : (𝓝[Ioo (0 : ℝ) ts] ts).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT hts_pos]; infer_instance
        exact tendsto_nhds_unique (hcont_y.congr' (eventuallyEq_of_mem self_mem_nhdsWithin hcongr))
          hcont_x
    rcases eq_or_ne (x ts) uBar with heq_uBar | hne_uBar
    · have hanti_x := antitoneOn_half_norm_sq_Ici hT_pos ha₁.le ha₂.le hx_global
      have hanti_y := antitoneOn_half_norm_sq_Ici hT_pos ha₁.le ha₂.le hy
      have h_all : ∀ t ≥ 0, y t = x t := by
        intro t ht
        rcases lt_or_ge t ts with hlt | hge
        · exact h_agree_lt t ⟨ht, hlt⟩
        · have hxt_uBar : x t = uBar := by
            have hle : (1 / 2 : ℝ) * ‖x t - uBar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x ts - uBar‖ ^ 2 :=
              hanti_x (mem_Ici.mpr hts_nn) (mem_Ici.mpr ht) hge
            rw [heq_uBar, sub_self, norm_zero] at hle
            have hsq : ‖x t - uBar‖ ^ 2 ≤ 0 := by linarith
            exact sub_eq_zero.mp
              (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
          have hyt_uBar : y t = uBar := by
            have hle : (1 / 2 : ℝ) * ‖y t - uBar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y ts - uBar‖ ^ 2 :=
              hanti_y (mem_Ici.mpr hts_nn) (mem_Ici.mpr ht) hge
            rw [hyx_ts, heq_uBar, sub_self, norm_zero] at hle
            have hsq : ‖y t - uBar‖ ^ 2 ≤ 0 := by linarith
            exact sub_eq_zero.mp
              (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
          rw [hyt_uBar, hxt_uBar]
      obtain ⟨t, ht, hne⟩ := hne_all
      exact hne (h_all t ht)
    · have hopen_y : {s : ℝ | y (ts + s) ≠ uBar} ∈ 𝓝[Ici 0] 0 := by
        have hcont : ContinuousWithinAt (fun s ↦ y (ts + s)) (Ici 0) 0 :=
          (hy.continuousOn.comp (continuous_const.add continuous_id).continuousOn
            fun s hs ↦ add_nonneg hts_nn hs).continuousWithinAt (mem_Ici.mpr le_rfl)
        exact hcont.preimage_mem_nhdsWithin (isOpen_ne.mem_nhds (by simpa [hyx_ts] using hne_uBar))
      have hopen_x : {s : ℝ | x (ts + s) ≠ uBar} ∈ 𝓝[Ici 0] 0 := by
        have hcont : ContinuousWithinAt (fun s ↦ x (ts + s)) (Ici 0) 0 :=
          (hx_global.continuousOn.comp (continuous_const.add continuous_id).continuousOn
            fun s hs ↦ add_nonneg hts_nn hs).continuousWithinAt (mem_Ici.mpr le_rfl)
        exact hcont.preimage_mem_nhdsWithin (isOpen_ne.mem_nhds (by simpa using hne_uBar))
      obtain ⟨ε, hε, hsub_ε⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hopen_y hopen_x)
      have hy_shift : ODE.IsForwardODESolIco F ({uBar}ᶜ) (x ts) ε (fun s ↦ y (ts + s)) := by
        refine ⟨hε, by simp [hyx_ts], fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · have hmem : s ∈ ball (0 : ℝ) ε ∩ Ici 0 :=
            ⟨by simp [abs_of_nonneg hs.1, hs.2], hs.1⟩
          exact (hsub_ε hmem).1
        · simpa [add_comm] using ((hy.shift hts_nn).restrict_Ico hε).hasDerivWithinAt hs
      have hx_shift : ODE.IsForwardODESolIco F ({uBar}ᶜ) (x ts) ε (fun s ↦ x (ts + s)) := by
        refine ⟨hε, by simp, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · have hmem : s ∈ ball (0 : ℝ) ε ∩ Ici 0 :=
            ⟨by simp [abs_of_nonneg hs.1, hs.2], hs.1⟩
          exact (hsub_ε hmem).2
        · simpa [add_comm] using ((hx_global.shift hts_nn).restrict_Ico hε).hasDerivWithinAt hs
      have hagree_shift : EqOn (fun s ↦ y (ts + s)) (fun s ↦ x (ts + s)) (Ico 0 ε) :=
        ODE.eqOn_Ico_of_locallyLipschitzOn hF_lip_compl hy_shift hx_shift
      have h_all : ∀ t ≥ 0, y t = x t := by
        intro t ht
        rcases lt_or_ge t ts with hlt | hge
        · exact h_agree_lt t ⟨ht, hlt⟩
        · rcases lt_or_ge t (ts + ε) with hlt2 | hge2
          · have hs : t - ts ∈ Ico 0 ε := ⟨sub_nonneg.mpr hge, by linarith⟩
            simpa [add_sub_cancel] using hagree_shift hs
          · exfalso
            have hle_inf : ts + ε ≤ ts := le_csInf hE_ne fun w hw ↦ by
              by_contra hltw
              rcases lt_or_ge w ts with h1 | h2
              · exact hw.2 (h_agree_lt w ⟨hw.1, h1⟩)
              · have hs : w - ts ∈ Ico 0 ε := ⟨sub_nonneg.mpr h2, by linarith⟩
                exact hw.2 (by simpa [add_sub_cancel] using hagree_shift hs)
            linarith
      obtain ⟨t, ht, hne⟩ := hne_all
      exact hne (h_all t ht)
  exact ⟨⟨x, hx_global⟩, fun u₁ u₂ hu₁ hu₂ ↦ (huniq u₁ hu₁).trans (huniq u₂ hu₂).symm⟩

/-- **Proposition 4.1 (`\label{uunique sol for DS}`, lines 601–614)**: under Assumption `(A)` on
a proper Hilbert space `H`, for every initial condition `u₀ : H`, the fixed-time projection
dynamical system `\eqref{newydynamicalsystem}` admits a unique global forward classical solution on
`[0, ∞)`. -/
theorem existsUnique_globalForwardODESol_fixedTimeField [CompleteSpace H] [ProperSpace H]
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ a₁ a₂ r₁ r₂ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hr₁ : 0 < r₁) (hr₁' : r₁ < 1) (hr₂ : 1 < r₂) (u₀ : H) :
    (∃ u : ℝ → H,
      ODE.IsGlobalForwardODESol
        (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) Set.univ u₀ u) ∧
      ∀ u₁ u₂ : ℝ → H,
        ODE.IsGlobalForwardODESol
          (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) Set.univ u₀ u₁ →
        ODE.IsGlobalForwardODESol
          (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) Set.univ u₀ u₂ →
          Set.EqOn u₁ u₂ (Set.Ici 0) := by
  obtain ⟨uStar, huStar, _⟩ := existsUnique_isIQVIPSol Φ hne hcomp hconv hA
  have hTuStar : iqviResidual Φ hne hcomp hconv f α uStar = 0 :=
    (isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hA.alpha_pos).mp huStar
  have hT_lip : LocallyLipschitz (iqviResidual Φ hne hcomp hconv f α) :=
    (lipschitzWith_iqviResidual Φ hne hcomp hconv hA).locallyLipschitz
  have hT_pos : ∀ u ≠ uStar, 0 < ⟪u - uStar, iqviResidual Φ hne hcomp hconv f α u⟫_ℝ := by
    intro u hu
    have hκ : 0 < α - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) - μ := by
      linarith [hA.contraction_lt]
    have hnorm_pos : 0 < ‖u - uStar‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hu)
    exact (mul_pos hκ hnorm_pos).trans_le
      (inner_iqviResidual_ge_of_assumptionA Φ hne hcomp hconv hA huStar u)
  exact existsUnique_globalForwardODESol_biPowerNormField hT_lip hTuStar hT_pos
    ha₁ ha₂ hr₁ hr₁' hr₂ u₀

end GlobalExistenceUniqueness

/-! ### 5. Global Fixed-Time Stability of IQVIP Solutions (Theorem 4.2 & `(A)`-Only Form) -/

section Theorem42

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma half_norm_sq_lyapunov_ineq {T : H → H} {uStar : H} {κ M_up a₁ a₂ r₁ r₂ : ℝ}
    (hκ : 0 < κ) (hM : 0 < M_up) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (_ : 0 < r₁) (hr₁' : r₁ < 1) (hr₂ : 1 < r₂)
    (h_inner : ∀ u, κ * ‖u - uStar‖ ^ 2 ≤ ⟪u - uStar, T u⟫_ℝ)
    (h_norm_le : ∀ u, ‖T u‖ ≤ M_up * ‖u - uStar‖)
    (h_norm_ge : ∀ u, κ * ‖u - uStar‖ ≤ ‖T u‖)
    {u : H} (hu : u ≠ uStar) :
    let V : H → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z - uStar‖ ^ 2
    let p₁ : ℝ := (1 + r₁) / 2
    let p₂ : ℝ := (1 + r₂) / 2
    let s₁ : ℝ := (2 : ℝ) ^ p₁ * (a₁ * κ / M_up ^ (1 - r₁))
    let s₂ : ℝ := (2 : ℝ) ^ p₂ * (a₂ * κ ^ r₂)
    HasFDerivAt V (innerSL ℝ (u - uStar)) u ∧
      (innerSL ℝ (u - uStar)) (biPowerNormField T a₁ a₂ r₁ r₂ u) ≤
        -(s₁ * (V u) ^ p₁ + s₂ * (V u) ^ p₂) ^ (1 : ℝ) := by
  intro V p₁ p₂ s₁ s₂
  let q₁ : ℝ := a₁ * κ / M_up ^ (1 - r₁)
  let q₂ : ℝ := a₂ * κ ^ r₂
  refine ⟨hasFDerivAt_half_norm_sq_sub uStar u, ?_⟩
  have hnorm_u_pos : 0 < ‖u - uStar‖ := norm_sub_pos_iff.mpr hu
  have hnorm_T_pos : 0 < ‖T u‖ := (mul_pos hκ hnorm_u_pos).trans_le (h_norm_ge u)
  have hTu_ne : T u ≠ 0 := norm_pos_iff.mp hnorm_T_pos
  have hc1_nn : 0 ≤ a₁ / ‖T u‖ ^ (1 - r₁) := by positivity
  have hc2_nn : 0 ≤ a₂ / ‖T u‖ ^ (1 - r₂) := by positivity
  have hterm1 : q₁ * ‖u - uStar‖ ^ (1 + r₁) ≤
      (a₁ / ‖T u‖ ^ (1 - r₁)) * ⟪u - uStar, T u⟫_ℝ := by
    have h1 : (a₁ / ‖T u‖ ^ (1 - r₁)) * (κ * ‖u - uStar‖ ^ 2) ≤
        (a₁ / ‖T u‖ ^ (1 - r₁)) * ⟪u - uStar, T u⟫_ℝ :=
      mul_le_mul_of_nonneg_left (h_inner u) hc1_nn
    have hpow : ‖T u‖ ^ (1 - r₁) ≤ M_up ^ (1 - r₁) * ‖u - uStar‖ ^ (1 - r₁) := by
      rw [← Real.mul_rpow hM.le hnorm_u_pos.le]
      exact Real.rpow_le_rpow hnorm_T_pos.le (h_norm_le u) (sub_nonneg.mpr hr₁'.le)
    have hdiv : a₁ * (κ * ‖u - uStar‖ ^ 2) / (M_up ^ (1 - r₁) * ‖u - uStar‖ ^ (1 - r₁)) ≤
        a₁ * (κ * ‖u - uStar‖ ^ 2) / ‖T u‖ ^ (1 - r₁) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    have hM_pow_ne : M_up ^ (1 - r₁) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
    have hu_pow_ne : ‖u - uStar‖ ^ (1 - r₁) ≠ 0 := (Real.rpow_pos_of_pos hnorm_u_pos _).ne'
    have halg : a₁ * (κ * ‖u - uStar‖ ^ 2) / (M_up ^ (1 - r₁) * ‖u - uStar‖ ^ (1 - r₁)) =
        q₁ * ‖u - uStar‖ ^ (1 + r₁) := by
      dsimp [q₁]
      field_simp [hM_pow_ne, hu_pow_ne]
      rw [← Real.rpow_two ‖u - uStar‖, ← Real.rpow_add hnorm_u_pos]
      congr 2; ring
    linarith [show (a₁ / ‖T u‖ ^ (1 - r₁)) * (κ * ‖u - uStar‖ ^ 2) =
      a₁ * (κ * ‖u - uStar‖ ^ 2) / ‖T u‖ ^ (1 - r₁) by ring]
  have hterm2 : q₂ * ‖u - uStar‖ ^ (1 + r₂) ≤
      (a₂ / ‖T u‖ ^ (1 - r₂)) * ⟪u - uStar, T u⟫_ℝ := by
    have h1 : (a₂ / ‖T u‖ ^ (1 - r₂)) * (κ * ‖u - uStar‖ ^ 2) ≤
        (a₂ / ‖T u‖ ^ (1 - r₂)) * ⟪u - uStar, T u⟫_ℝ :=
      mul_le_mul_of_nonneg_left (h_inner u) hc2_nn
    have hrew : (a₂ / ‖T u‖ ^ (1 - r₂)) * (κ * ‖u - uStar‖ ^ 2) =
        a₂ * κ * ‖T u‖ ^ (r₂ - 1) * ‖u - uStar‖ ^ 2 := by
      rw [div_eq_mul_one_div, one_div, ← Real.rpow_neg hnorm_T_pos.le,
        show -(1 - r₂) = r₂ - 1 by ring]
      ring
    have hpow : κ ^ (r₂ - 1) * ‖u - uStar‖ ^ (r₂ - 1) ≤ ‖T u‖ ^ (r₂ - 1) := by
      rw [← Real.mul_rpow hκ.le hnorm_u_pos.le]
      exact Real.rpow_le_rpow (by positivity) (h_norm_ge u) (sub_nonneg.mpr hr₂.le)
    have hmul : a₂ * κ * (κ ^ (r₂ - 1) * ‖u - uStar‖ ^ (r₂ - 1)) * ‖u - uStar‖ ^ 2 ≤
        a₂ * κ * ‖T u‖ ^ (r₂ - 1) * ‖u - uStar‖ ^ 2 := by
      gcongr
    have halg : a₂ * κ * (κ ^ (r₂ - 1) * ‖u - uStar‖ ^ (r₂ - 1)) * ‖u - uStar‖ ^ 2 =
        q₂ * ‖u - uStar‖ ^ (1 + r₂) := by
      dsimp [q₂]
      have hk_pow : κ * κ ^ (r₂ - 1) = κ ^ r₂ := by
        nth_rw 1 [← Real.rpow_one κ]
        rw [← Real.rpow_add hκ]; congr 1; ring
      have hu_pow : ‖u - uStar‖ ^ (r₂ - 1) * ‖u - uStar‖ ^ 2 = ‖u - uStar‖ ^ (1 + r₂) := by
        rw [← Real.rpow_two ‖u - uStar‖, ← Real.rpow_add hnorm_u_pos]; congr 1; ring
      calc a₂ * κ * (κ ^ (r₂ - 1) * ‖u - uStar‖ ^ (r₂ - 1)) * ‖u - uStar‖ ^ 2
          = a₂ * (κ * κ ^ (r₂ - 1)) * (‖u - uStar‖ ^ (r₂ - 1) * ‖u - uStar‖ ^ 2) := by ring
        _ = q₂ * ‖u - uStar‖ ^ (1 + r₂) := by rw [hk_pow, hu_pow]
    linarith
  have hV_pow : ∀ r : ℝ, (2 : ℝ) ^ ((1 + r) / 2) * (V u) ^ ((1 + r) / 2) =
      ‖u - uStar‖ ^ (1 + r) := fun r ↦ by
    dsimp [V]
    rw [← Real.mul_rpow two_pos.le (by positivity),
      show (2 : ℝ) * ((1 / 2 : ℝ) * ‖u - uStar‖ ^ 2) = ‖u - uStar‖ ^ (2 : ℝ) by
        rw [Real.rpow_two]; ring,
      ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * ((1 + r) / 2) = 1 + r by ring]
  have hs1 : s₁ * (V u) ^ p₁ = q₁ * ‖u - uStar‖ ^ (1 + r₁) := by
    calc s₁ * (V u) ^ p₁ = q₁ * ((2 : ℝ) ^ p₁ * (V u) ^ p₁) := by dsimp [s₁]; ring
      _ = q₁ * ‖u - uStar‖ ^ (1 + r₁) := by dsimp [p₁]; rw [hV_pow r₁]
  have hs2 : s₂ * (V u) ^ p₂ = q₂ * ‖u - uStar‖ ^ (1 + r₂) := by
    calc s₂ * (V u) ^ p₂ = q₂ * ((2 : ℝ) ^ p₂ * (V u) ^ p₂) := by dsimp [s₂]; ring
      _ = q₂ * ‖u - uStar‖ ^ (1 + r₂) := by dsimp [p₂]; rw [hV_pow r₂]
  rw [innerSL_apply_apply, biPowerNormField_def, biPowerNormGain_of_ne_zero _ _ _ _ hTu_ne,
    inner_neg_right, real_inner_smul_right, add_mul, Real.rpow_one, hs1, hs2]
  linarith

omit [InnerProductSpace ℝ H] in
private lemma half_norm_sq_radiallyUnbounded (uStar : H) :
    IsRadiallyUnbounded (fun x : H ↦ (1 / 2 : ℝ) * ‖(uStar + x) - uStar‖ ^ 2) := by
  intro R
  refine ⟨Real.sqrt (2 * max R 0) + 1, by positivity, fun x hx ↦ ?_⟩
  have hsq_ge : 2 * max R 0 ≤ ‖x‖ ^ 2 := by
    have h1 : Real.sqrt (2 * max R 0) ≤ ‖x‖ := by linarith
    calc 2 * max R 0 = Real.sqrt (2 * max R 0) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * max R 0)]) h1
  simp only [add_sub_cancel_left]
  linarith [le_max_left R 0]

private lemma isFixedTimeStable_biPowerNormField_of_kappa [ProperSpace H]
    {T : H → H} {uStar : H} {κ M_up a₁ a₂ r₁ r₂ : ℝ}
    (hκ : 0 < κ) (hM : 0 < M_up) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hr₁ : 0 < r₁) (hr₁' : r₁ < 1) (hr₂ : 1 < r₂)
    (hTuStar : T uStar = 0)
    (h_inner : ∀ u, κ * ‖u - uStar‖ ^ 2 ≤ ⟪u - uStar, T u⟫_ℝ)
    (h_norm_le : ∀ u, ‖T u‖ ≤ M_up * ‖u - uStar‖)
    (h_norm_ge : ∀ u, κ * ‖u - uStar‖ ≤ ‖T u‖)
    (hex : ∀ u₀ : H, ∃ u : ℝ → H,
      ODE.IsGlobalForwardODESol (biPowerNormField T a₁ a₂ r₁ r₂) Set.univ u₀ u) :
    let p₁ : ℝ := (1 + r₁) / 2
    let p₂ : ℝ := (1 + r₂) / 2
    let q₁ : ℝ := a₁ * κ / M_up ^ (1 - r₁)
    let q₂ : ℝ := a₂ * κ ^ r₂
    let s₁ : ℝ := (2 : ℝ) ^ p₁ * q₁
    let s₂ : ℝ := (2 : ℝ) ^ p₂ * q₂
    IsFixedTimeStable (biPowerNormField T a₁ a₂ r₁ r₂) uStar ∧
      ∀ u₀ : H, ∀ u : ℝ → H,
        ODE.IsGlobalForwardODESol (biPowerNormField T a₁ a₂ r₁ r₂) Set.univ u₀ u →
          ∀ t ≥ 1 / (s₁ * (1 - p₁)) + 1 / (s₂ * (p₂ - 1)), u t = uStar := by
  intro p₁ p₂ q₁ q₂ s₁ s₂
  have hs₁ : 0 < s₁ := by dsimp [s₁, q₁]; positivity
  have hs₂ : 0 < s₂ := by dsimp [s₂, q₂]; positivity
  have hp₁ : 0 < p₁ := by dsimp [p₁]; linarith
  have hp₂ : 0 < p₂ := by dsimp [p₂]; linarith
  have hp₁' : p₁ * (1 : ℝ) < 1 := by dsimp [p₁]; linarith
  have hp₂' : 1 < p₂ * (1 : ℝ) := by dsimp [p₂]; linarith
  have huStar : IsEquilibrium (biPowerNormField T a₁ a₂ r₁ r₂) uStar := by
    simp [isEquilibrium_iff, biPowerNormField_def, hTuStar]
  obtain ⟨hstab, hsettle⟩ := polyakov_isFixedTimeStable
    (V := fun z ↦ (1 / 2 : ℝ) * ‖z - uStar‖ ^ 2) (V' := fun z ↦ innerSL ℝ (z - uStar))
    hs₁ hs₂ hp₁ hp₂ zero_lt_one hp₁' hp₂' huStar
    (continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2))
    (by simp) (fun z hz ↦ mul_pos (by norm_num) (sq_pos_of_pos (norm_sub_pos_iff.mpr hz)))
    (half_norm_sq_radiallyUnbounded uStar)
    (fun z hz ↦
      half_norm_sq_lyapunov_ineq hκ hM ha₁ ha₂ hr₁ hr₁' hr₂ h_inner h_norm_le h_norm_ge hz)
    hex
  exact ⟨hstab, fun u₀ u hu t ht ↦ hsettle u₀ u hu t (by simpa [Real.rpow_one] using ht)⟩

private lemma isFixedTimeStable_biPowerNormField_of_kappa_trig [ProperSpace H]
    {T : H → H} {uStar : H} {κ M_up a₁ a₂ ξ : ℝ}
    (hκ : 0 < κ) (hM : 0 < M_up) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hξ : 1 < ξ)
    (hTuStar : T uStar = 0)
    (h_inner : ∀ u, κ * ‖u - uStar‖ ^ 2 ≤ ⟪u - uStar, T u⟫_ℝ)
    (h_norm_le : ∀ u, ‖T u‖ ≤ M_up * ‖u - uStar‖)
    (h_norm_ge : ∀ u, κ * ‖u - uStar‖ ≤ ‖T u‖)
    (hex : ∀ u₀ : H, ∃ u : ℝ → H,
      ODE.IsGlobalForwardODESol (biPowerNormField T a₁ a₂ (1 - 1 / ξ) (1 + 1 / ξ)) Set.univ u₀ u) :
    let r₁ : ℝ := 1 - 1 / ξ
    let r₂ : ℝ := 1 + 1 / ξ
    let p₁ : ℝ := (1 + r₁) / 2
    let p₂ : ℝ := (1 + r₂) / 2
    let q₁ : ℝ := a₁ * κ / M_up ^ (1 - r₁)
    let q₂ : ℝ := a₂ * κ ^ r₂
    let s₁ : ℝ := (2 : ℝ) ^ p₁ * q₁
    let s₂ : ℝ := (2 : ℝ) ^ p₂ * q₂
    IsFixedTimeStable (biPowerNormField T a₁ a₂ r₁ r₂) uStar ∧
      ∀ u₀ : H, ∀ u : ℝ → H,
        ODE.IsGlobalForwardODESol (biPowerNormField T a₁ a₂ r₁ r₂) Set.univ u₀ u →
          ∀ t ≥ Real.pi * ξ / Real.sqrt (s₁ * s₂), u t = uStar := by
  intro r₁ r₂ p₁ p₂ q₁ q₂ s₁ s₂
  have hξ_pos : 0 < ξ := zero_lt_one.trans hξ
  have hr₁ : 0 < r₁ := by dsimp [r₁]; rw [sub_pos, div_lt_one hξ_pos]; exact hξ
  have hr₁' : r₁ < 1 := by dsimp [r₁]; linarith [one_div_pos.mpr hξ_pos]
  have hr₂ : 1 < r₂ := by dsimp [r₂]; linarith [one_div_pos.mpr hξ_pos]
  have hp₁_eq : p₁ = 1 - 1 / (2 * ξ) := by dsimp [p₁, r₁]; field_simp [hξ_pos.ne']; ring
  have hp₂_eq : p₂ = 1 + 1 / (2 * ξ) := by dsimp [p₂, r₂]; field_simp [hξ_pos.ne']; ring
  have hs₁ : 0 < s₁ := by dsimp [s₁, q₁]; positivity
  have hs₂ : 0 < s₂ := by dsimp [s₂, q₂]; positivity
  have huStar : IsEquilibrium (biPowerNormField T a₁ a₂ r₁ r₂) uStar := by
    simp [isEquilibrium_iff, biPowerNormField_def, hTuStar]
  refine polyakov_isFixedTimeStable_trig
    (V := fun z ↦ (1 / 2 : ℝ) * ‖z - uStar‖ ^ 2) (V' := fun z ↦ innerSL ℝ (z - uStar))
    hs₁ hs₂ hξ huStar
    (continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2))
    (by simp) (fun z hz ↦ mul_pos (by norm_num) (sq_pos_of_pos (norm_sub_pos_iff.mpr hz)))
    (half_norm_sq_radiallyUnbounded uStar) (fun z hz ↦ ?_) hex
  obtain ⟨hfd, hle⟩ :=
    half_norm_sq_lyapunov_ineq hκ hM ha₁ ha₂ hr₁ hr₁' hr₂ h_inner h_norm_le h_norm_ge hz
  refine ⟨hfd, ?_⟩
  rw [← hp₁_eq, ← hp₂_eq]
  exact hle

private lemma iqviResidual_bounds_of_beta [Nontrivial H]
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (hbeta : Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ < β)
    {uStar : H} (huStar : IsIQVIPSol Φ f uStar) :
    let c : ℝ := Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)
    0 < β - μ - c ∧ 0 < L + μ + c ∧
      (∀ u, (β - μ - c) * ‖u - uStar‖ ^ 2 ≤
        ⟪u - uStar, iqviResidual Φ hne hcomp hconv f α u⟫_ℝ) ∧
      (∀ u, ‖iqviResidual Φ hne hcomp hconv f α u‖ ≤ (L + μ + c) * ‖u - uStar‖) ∧
      (∀ u, (β - μ - c) * ‖u - uStar‖ ≤ ‖iqviResidual Φ hne hcomp hconv f α u‖) := by
  intro c
  have hκ : 0 < β - μ - c := by dsimp [c]; linarith
  have hM : 0 < L + μ + c := by
    have := hA.lip_pos; have := hA.mu_pos; have := Real.sqrt_nonneg (L ^ 2 + α ^ 2 - 2 * α * β)
    dsimp [c]; linarith
  refine ⟨hκ, hM, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · rcases eq_or_ne u uStar with rfl | hu
    · simp [(isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hA.alpha_pos).mp huStar]
    · have h := (inner_iqviResidual_ge_of_beta Φ hne hcomp hconv hA.lip hA.stronglyMonotone
        hA.movingProjLip hA.alpha_pos hbeta huStar hu).2
      dsimp [c]; linarith
  · exact norm_iqviResidual_le Φ hne hcomp hconv hA.lip hA.stronglyMonotone
      hA.movingProjLip hA.alpha_pos huStar u
  · have habs : |β - μ - c| = β - μ - c := abs_of_nonneg hκ.le
    rw [← habs]
    exact norm_iqviResidual_ge_of_beta Φ hne hcomp hconv hA.lip hA.stronglyMonotone
      hA.movingProjLip hA.alpha_pos hbeta.le huStar u

private lemma iqviResidual_bounds_of_assumptionA [Nontrivial H]
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    {uStar : H} (huStar : IsIQVIPSol Φ f uStar) :
    let c : ℝ := Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)
    0 < α - μ - c ∧ 0 < L + μ + c ∧
      (∀ u, (α - μ - c) * ‖u - uStar‖ ^ 2 ≤
        ⟪u - uStar, iqviResidual Φ hne hcomp hconv f α u⟫_ℝ) ∧
      (∀ u, ‖iqviResidual Φ hne hcomp hconv f α u‖ ≤ (L + μ + c) * ‖u - uStar‖) ∧
      (∀ u, (α - μ - c) * ‖u - uStar‖ ≤ ‖iqviResidual Φ hne hcomp hconv f α u‖) := by
  intro c
  have hκ : 0 < α - μ - c := by dsimp [c]; linarith [hA.contraction_lt]
  have hM : 0 < L + μ + c := by
    have := hA.lip_pos; have := hA.mu_pos; have := Real.sqrt_nonneg (L ^ 2 + α ^ 2 - 2 * α * β)
    dsimp [c]; linarith
  refine ⟨hκ, hM, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have h := inner_iqviResidual_ge_of_assumptionA Φ hne hcomp hconv hA huStar u
    dsimp [c]; linarith
  · exact norm_iqviResidual_le Φ hne hcomp hconv hA.lip hA.stronglyMonotone
      hA.movingProjLip hA.alpha_pos huStar u
  · have h := norm_iqviResidual_ge_of_assumptionA Φ hne hcomp hconv hA huStar u
    dsimp [c]; linarith

/-- **Theorem 4.2 (`\label{tr2}`, general exponent form, lines 617–624)**: under Assumption `(A)`
and `\eqref{dk cho beta}` (`√(L^2 + α^2 - 2αβ) + μ < β`) on a proper Hilbert space `H`, for any
`a₁, a₂ > 0`, `r₁ ∈ (0, 1)`, `r₂ > 1`, the unique IQVIP solution `u*` is a globally fixed-time
stable equilibrium of `\eqref{newydynamicalsystem}` with explicit settling horizon
`1 / (s₁ * (1 - p₁)) + 1 / (s₂ * (p₂ - 1))`. -/
theorem isFixedTimeStable_fixedTimeField_of_beta [CompleteSpace H] [ProperSpace H] [Nontrivial H]
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ a₁ a₂ r₁ r₂ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (hbeta : Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ < β)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hr₁ : 0 < r₁) (hr₁' : r₁ < 1) (hr₂ : 1 < r₂)
    {uStar : H} (huStar : IsIQVIPSol Φ f uStar) :
    let c : ℝ := Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)
    let p₁ : ℝ := (1 + r₁) / 2
    let p₂ : ℝ := (1 + r₂) / 2
    let s₁ : ℝ := (2 : ℝ) ^ p₁ * (a₁ * (β - μ - c) / (L + μ + c) ^ (1 - r₁))
    let s₂ : ℝ := (2 : ℝ) ^ p₂ * (a₂ * (β - μ - c) ^ r₂)
    IsFixedTimeStable (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) uStar ∧
      ∀ u₀ : H, ∀ u : ℝ → H,
        ODE.IsGlobalForwardODESol (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂)
          Set.univ u₀ u →
          ∀ t ≥ 1 / (s₁ * (1 - p₁)) + 1 / (s₂ * (p₂ - 1)), u t = uStar := by
  obtain ⟨hκ, hM, h_in, h_le, h_ge⟩ :=
    iqviResidual_bounds_of_beta Φ hne hcomp hconv hA hbeta huStar
  exact isFixedTimeStable_biPowerNormField_of_kappa hκ hM ha₁ ha₂ hr₁ hr₁' hr₂
    ((isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hA.alpha_pos).mp huStar)
    h_in h_le h_ge
    (fun u₀ ↦ (existsUnique_globalForwardODESol_fixedTimeField Φ hne hcomp hconv hA
      ha₁ ha₂ hr₁ hr₁' hr₂ u₀).1)

/-- **Theorem 4.2 (`\label{tr2}`, trigonometric specialization, lines 625–627)**: taking
`r₁ = 1 - 1 / ξ` and `r₂ = 1 + 1 / ξ` (`1 < ξ`) yields the closed-form settling-time bound
`Tmax = Real.pi * ξ / Real.sqrt (s₁ * s₂)`. -/
theorem isFixedTimeStable_fixedTimeField_of_beta_trig [CompleteSpace H] [ProperSpace H]
    [Nontrivial H] (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ a₁ a₂ ξ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (hbeta : Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ < β)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hξ : 1 < ξ)
    {uStar : H} (huStar : IsIQVIPSol Φ f uStar) :
    let c : ℝ := Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)
    let r₁ : ℝ := 1 - 1 / ξ
    let r₂ : ℝ := 1 + 1 / ξ
    let s₁ : ℝ := (2 : ℝ) ^ ((1 + r₁) / 2) * (a₁ * (β - μ - c) / (L + μ + c) ^ (1 - r₁))
    let s₂ : ℝ := (2 : ℝ) ^ ((1 + r₂) / 2) * (a₂ * (β - μ - c) ^ r₂)
    IsFixedTimeStable (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) uStar ∧
      ∀ u₀ : H, ∀ u : ℝ → H,
        ODE.IsGlobalForwardODESol (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂)
          Set.univ u₀ u →
          ∀ t ≥ Real.pi * ξ / Real.sqrt (s₁ * s₂), u t = uStar := by
  have hξ_pos : 0 < ξ := zero_lt_one.trans hξ
  have hr₁ : 0 < 1 - 1 / ξ := by rw [sub_pos, div_lt_one hξ_pos]; exact hξ
  have hr₁' : 1 - 1 / ξ < 1 := by linarith [one_div_pos.mpr hξ_pos]
  have hr₂ : 1 < 1 + 1 / ξ := by linarith [one_div_pos.mpr hξ_pos]
  obtain ⟨hκ, hM, h_in, h_le, h_ge⟩ :=
    iqviResidual_bounds_of_beta Φ hne hcomp hconv hA hbeta huStar
  exact isFixedTimeStable_biPowerNormField_of_kappa_trig hκ hM ha₁ ha₂ hξ
    ((isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hA.alpha_pos).mp huStar)
    h_in h_le h_ge
    (fun u₀ ↦ (existsUnique_globalForwardODESol_fixedTimeField Φ hne hcomp hconv hA
      ha₁ ha₂ hr₁ hr₁' hr₂ u₀).1)

/-- **Sharper `(A)`-only fixed-time stability theorem (general exponent form)**: without
requiring `\eqref{dk cho beta}`, Assumption `(A)` alone implies global fixed-time stability of
the unique IQVIP solution `u*` for `\eqref{newydynamicalsystem}` with gain margin
`α - μ - √(L^2 + α^2 - 2αβ) > 0`. -/
theorem isFixedTimeStable_fixedTimeField_of_assumptionA [CompleteSpace H] [ProperSpace H]
    [Nontrivial H] (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ a₁ a₂ r₁ r₂ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hr₁ : 0 < r₁) (hr₁' : r₁ < 1) (hr₂ : 1 < r₂)
    {uStar : H} (huStar : IsIQVIPSol Φ f uStar) :
    let c : ℝ := Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)
    let p₁ : ℝ := (1 + r₁) / 2
    let p₂ : ℝ := (1 + r₂) / 2
    let s₁ : ℝ := (2 : ℝ) ^ p₁ * (a₁ * (α - μ - c) / (L + μ + c) ^ (1 - r₁))
    let s₂ : ℝ := (2 : ℝ) ^ p₂ * (a₂ * (α - μ - c) ^ r₂)
    IsFixedTimeStable (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) uStar ∧
      ∀ u₀ : H, ∀ u : ℝ → H,
        ODE.IsGlobalForwardODESol (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂)
          Set.univ u₀ u →
          ∀ t ≥ 1 / (s₁ * (1 - p₁)) + 1 / (s₂ * (p₂ - 1)), u t = uStar := by
  obtain ⟨hκ, hM, h_in, h_le, h_ge⟩ :=
    iqviResidual_bounds_of_assumptionA Φ hne hcomp hconv hA huStar
  exact isFixedTimeStable_biPowerNormField_of_kappa hκ hM ha₁ ha₂ hr₁ hr₁' hr₂
    ((isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hA.alpha_pos).mp huStar)
    h_in h_le h_ge
    (fun u₀ ↦ (existsUnique_globalForwardODESol_fixedTimeField Φ hne hcomp hconv hA
      ha₁ ha₂ hr₁ hr₁' hr₂ u₀).1)

/-- **Sharper `(A)`-only fixed-time stability theorem (trigonometric specialization)**:
under Assumption `(A)` alone with `r₁ = 1 - 1 / ξ` and `r₂ = 1 + 1 / ξ` (`1 < ξ`), `u*` is
globally fixed-time stable with settling horizon `Tmax = Real.pi * ξ / Real.sqrt (s₁ * s₂)`. -/
theorem isFixedTimeStable_fixedTimeField_of_assumptionA_trig [CompleteSpace H] [ProperSpace H]
    [Nontrivial H] (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ a₁ a₂ ξ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hξ : 1 < ξ)
    {uStar : H} (huStar : IsIQVIPSol Φ f uStar) :
    let c : ℝ := Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)
    let r₁ : ℝ := 1 - 1 / ξ
    let r₂ : ℝ := 1 + 1 / ξ
    let s₁ : ℝ := (2 : ℝ) ^ ((1 + r₁) / 2) * (a₁ * (α - μ - c) / (L + μ + c) ^ (1 - r₁))
    let s₂ : ℝ := (2 : ℝ) ^ ((1 + r₂) / 2) * (a₂ * (α - μ - c) ^ r₂)
    IsFixedTimeStable (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) uStar ∧
      ∀ u₀ : H, ∀ u : ℝ → H,
        ODE.IsGlobalForwardODESol (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂)
          Set.univ u₀ u →
          ∀ t ≥ Real.pi * ξ / Real.sqrt (s₁ * s₂), u t = uStar := by
  have hξ_pos : 0 < ξ := zero_lt_one.trans hξ
  have hr₁ : 0 < 1 - 1 / ξ := by rw [sub_pos, div_lt_one hξ_pos]; exact hξ
  have hr₁' : 1 - 1 / ξ < 1 := by linarith [one_div_pos.mpr hξ_pos]
  have hr₂ : 1 < 1 + 1 / ξ := by linarith [one_div_pos.mpr hξ_pos]
  obtain ⟨hκ, hM, h_in, h_le, h_ge⟩ :=
    iqviResidual_bounds_of_assumptionA Φ hne hcomp hconv hA huStar
  exact isFixedTimeStable_biPowerNormField_of_kappa_trig hκ hM ha₁ ha₂ hξ
    ((isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hA.alpha_pos).mp huStar)
    h_in h_le h_ge
    (fun u₀ ↦ (existsUnique_globalForwardODESol_fixedTimeField Φ hne hcomp hconv hA
      ha₁ ha₂ hr₁ hr₁' hr₂ u₀).1)

end Theorem42

end Papers.arxiv_2503_04590
