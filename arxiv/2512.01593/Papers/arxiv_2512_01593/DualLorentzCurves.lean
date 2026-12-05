module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın, Nursemin Çavdar,
   Mahmut Ergüt, "Constant curvature curves in dual affine and dual Lorentz-Minkowski planes",
   arXiv:2512.01593, https://arxiv.org/abs/2512.01593. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_01593.LorentzPlanePrelim

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dual Lorentz-Minkowski Plane Curves and Dual Frenet Apparatus

Formalization of curves $\gamma(t) = \alpha(t) + \varepsilon\beta(t)$ in the dual
Lorentz-Minkowski plane $\mathbb{D}_1^2$ (`Fin 2 → DualNumber ℝ`) from Section 4 of Aydın,
Çavdar, and Ergüt (`arXiv:2512.01593`), covering lightlike curves, arc-length reparametrization,
straight lines, and the dual Frenet apparatus and formulas.

## Main declarations

* `dualLorentzIso`, `IsDualLorentzRegularOn`, `IsDualSpacelikeOn`, `IsDualTimelikeOn`,
  `IsDualLightlikeOn`, `IsDualLorentzArcLengthOn`: action of real Lorentzian isometries, causal
  character, regularity, and dual arc-length parametrization.
* `lightlike_curve_structure`, `lightlike_curve_reparam`,
  `dualMinkowski_deriv_eq_zero_of_parallel_lightlike`: lightlike curves in $\mathbb{D}_1^2$.
* `prop_larc_repaired`, `prop_larc_timelike`, `erratum_larc_lightlike_counterexample`,
  `dual_causal_swap_of_arcLength`: arc-length reparametrization criterion, lightlike counterexample,
  and causal swap between real and dual velocities.
* `prop_stra`, `remark_stra_converse_iff`, `remark_stra_counterexample`: straight lines in
  $\mathbb{D}_1^2$ and non-converse characterization.
* `dualTangent`, `dualLorentzCurvature`, `dualLorentzNormal`, `remark_lrcurv_no_dual_sqrt`,
  `prop_ltnk`, `dual_lorentz_frenet`, `dual_beta_normal_coeff_of_arcLength`,
  `dualLorentzCurvature_pure_real_iff`: dual Frenet apparatus, non-existence of pure-dual square
  roots, and dual Frenet formulas.

## Source correspondence

* `dualcurves.tex`: Section 4 through
  Proposition `\label{ltnk}` and the pure-real curvature criterion.

## Formalization Notes

* Arc-length reparametrization requires non-lightlike real velocity
  `⟨α', α'⟩ ≠ 0` rather than merely `α' ≠ 0` (`erratum_larc_lightlike_counterexample`).
* See `Papers/arxiv_2512_01593/DualLorentzConstantCurvature.lean` and
  `README.md#formalization-notes` for constant-curvature classification errata.
-/

public section

open Set DualNumber TrivSqZeroExt MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_2512_01593

/-! ### 1. Dual Lorentzian Isometries, Causal Character, Regularity, and Arc-Length -/

/-- Action of a real Lorentzian isometry `L` on $\mathbb{D}_1^2$:
`α + ε β ↦ L α + ε (L.linear *ᵥ β)`. -/
def dualLorentzIso (L : LorentzIso) (v : Fin 2 → DualNumber ℝ) : Fin 2 → DualNumber ℝ :=
  dualVecMk (L (dualVecReal v)) (L.linear *ᵥ dualVecDual v)

/-- Unfolding identity for `dualLorentzIso`. -/
theorem dualLorentzIso_def (L : LorentzIso) (v : Fin 2 → DualNumber ℝ) :
    dualLorentzIso L v = dualVecMk (L (dualVecReal v)) (L.linear *ᵥ dualVecDual v) := by rfl

/-- Real part of `dualLorentzIso L v`. -/
@[simp] theorem dualVecReal_dualLorentzIso (L : LorentzIso) (v : Fin 2 → DualNumber ℝ) :
    dualVecReal (dualLorentzIso L v) = L (dualVecReal v) := by rfl

/-- Dual part of `dualLorentzIso L v`. -/
@[simp] theorem dualVecDual_dualLorentzIso (L : LorentzIso) (v : Fin 2 → DualNumber ℝ) :
    dualVecDual (dualLorentzIso L v) = L.linear *ᵥ dualVecDual v := by rfl

/-- Action of `dualLorentzIso L` on `dualVecMk u v`. -/
@[simp] theorem dualLorentzIso_dualVecMk (L : LorentzIso) (u v : Fin 2 → ℝ) :
    dualLorentzIso L (dualVecMk u v) = dualVecMk (L u) (L.linear *ᵥ v) := by rfl

/-- Composition law for `dualLorentzIso`. -/
theorem dualLorentzIso_comp (L₁ L₂ : LorentzIso) (v : Fin 2 → DualNumber ℝ) :
    dualLorentzIso (L₁.comp L₂) v = dualLorentzIso L₁ (dualLorentzIso L₂ v) := by
  ext i
  · change (L₁.comp L₂) (dualVecReal v) i = L₁ (L₂ (dualVecReal v)) i
    rw [LorentzIso.comp_apply]
  · change ((L₁.comp L₂).linear *ᵥ dualVecDual v) i =
      (L₁.linear *ᵥ (L₂.linear *ᵥ dualVecDual v)) i
    rw [LorentzIso.comp_linear, Matrix.mulVec_mulVec]

/-- Left inverse law for `dualLorentzIso`. -/
@[simp] theorem dualLorentzIso_symm_apply_apply (L : LorentzIso) (v : Fin 2 → DualNumber ℝ) :
    dualLorentzIso L.symm (dualLorentzIso L v) = v := by
  ext i
  · change L.symm (L (dualVecReal v)) i = (v i).fst
    rw [L.symm_apply_apply]; rfl
  · change (L.symm.linear *ᵥ (L.linear *ᵥ dualVecDual v)) i = (v i).snd
    rw [L.symm_linear_mulVec]; rfl

/-- Right inverse law for `dualLorentzIso`. -/
@[simp] theorem dualLorentzIso_apply_symm_apply (L : LorentzIso) (v : Fin 2 → DualNumber ℝ) :
    dualLorentzIso L (dualLorentzIso L.symm v) = v := by
  ext i
  · change L (L.symm (dualVecReal v)) i = (v i).fst
    rw [L.apply_symm_apply]; rfl
  · change (L.linear *ᵥ (L.symm.linear *ᵥ dualVecDual v)) i = (v i).snd
    rw [L.linear_mulVec_symm]; rfl

/-- Linear Lorentzian action preserves the dual Minkowski pairing `dualMinkowski`. -/
theorem dualMinkowski_linear_lorentzIso (L : LorentzIso) (u v : Fin 2 → DualNumber ℝ) :
    dualMinkowski (dualVecMk (L.linear *ᵥ dualVecReal u) (L.linear *ᵥ dualVecDual u))
      (dualVecMk (L.linear *ᵥ dualVecReal v) (L.linear *ᵥ dualVecDual v)) =
      dualMinkowski u v := by
  ext
  · rw [fst_dualMinkowski, fst_dualMinkowski, dualVecReal_dualVecMk, dualVecReal_dualVecMk]
    exact L.lorentzInner_linear_mulVec (dualVecReal u) (dualVecReal v)
  · rw [snd_dualMinkowski, snd_dualMinkowski, dualVecReal_dualVecMk, dualVecReal_dualVecMk,
      dualVecDual_dualVecMk, dualVecDual_dualVecMk]
    have h1 := L.lorentzInner_linear_mulVec (dualVecReal u) (dualVecDual v)
    have h2 := L.lorentzInner_linear_mulVec (dualVecDual u) (dualVecReal v)
    exact congrArg₂ (· + ·) h1 h2

/-- Smoothness of `dualLorentzIso L ∘ γ` at `t`. -/
theorem dualLorentzIso_contDiffAt_comp (L : LorentzIso) {n : WithTop ℕ∞}
    {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ} (hγ : ContDiffAt ℝ n γ t) :
    ContDiffAt ℝ n (dualLorentzIso L ∘ γ) t := by
  rw [contDiffAt_dualVec_iff] at hγ ⊢
  have h1 : dualVecReal ∘ (dualLorentzIso L ∘ γ) = L ∘ (dualVecReal ∘ γ) := rfl
  have h2 : dualVecDual ∘ (dualLorentzIso L ∘ γ) =
      (Matrix.toLin' L.linear).toContinuousLinearMap ∘ (dualVecDual ∘ γ) := rfl
  rw [h1, h2]
  exact ⟨L.contDiffAt_comp hγ.1,
    (Matrix.toLin' L.linear).toContinuousLinearMap.contDiff.contDiffAt.comp t hγ.2⟩

/-- First derivative of `dualLorentzIso L ∘ γ` at `t`. -/
theorem dualLorentzIso_hasDerivAt_comp (L : LorentzIso) {γ : ℝ → Fin 2 → DualNumber ℝ}
    {v : Fin 2 → DualNumber ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (dualLorentzIso L ∘ γ)
      (dualVecMk (L.linear *ᵥ dualVecReal v) (L.linear *ᵥ dualVecDual v)) t := by
  rw [hasDerivAt_dualVec_iff] at hγ ⊢
  have h1 : dualVecReal ∘ (dualLorentzIso L ∘ γ) = L ∘ (dualVecReal ∘ γ) := rfl
  have h2 : dualVecDual ∘ (dualLorentzIso L ∘ γ) =
      (Matrix.toLin' L.linear).toContinuousLinearMap ∘ (dualVecDual ∘ γ) := rfl
  rw [h1, h2, dualVecReal_dualVecMk, dualVecDual_dualVecMk]
  exact ⟨L.hasDerivAt_comp hγ.1,
    (Matrix.toLin' L.linear).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hγ.2⟩

/-- `deriv` of `dualLorentzIso L ∘ γ` at `t`. -/
theorem dualLorentzIso_deriv_comp (L : LorentzIso) {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    deriv (dualLorentzIso L ∘ γ) t =
      dualVecMk (L.linear *ᵥ dualVecReal (deriv γ t)) (L.linear *ᵥ dualVecDual (deriv γ t)) :=
  (dualLorentzIso_hasDerivAt_comp L hγ.hasDerivAt).deriv

/-- Second derivative of `dualLorentzIso L ∘ γ` at `t`. -/
theorem dualLorentzIso_deriv_deriv_comp (L : LorentzIso) {γ : ℝ → Fin 2 → DualNumber ℝ} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (deriv (dualLorentzIso L ∘ γ)) t =
      dualVecMk (L.linear *ᵥ dualVecReal (deriv (deriv γ) t))
        (L.linear *ᵥ dualVecDual (deriv (deriv γ) t)) := by
  have h1le2 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hγL := dualLorentzIso_contDiffAt_comp L hγ
  have hγ_cd := contDiffAt_dualVec_iff.mp hγ
  have hL_lin : ∀ t, (Matrix.toLin' L.linear).toContinuousLinearMap (dualVecDual (γ t)) =
      L.linear *ᵥ dualVecDual (γ t) := fun _ ↦ rfl
  have hd2_L := deriv_dualVec_comp_eq hγL
  have hd2 := deriv_dualVec_comp_eq hγ
  have hreal : dualVecReal (deriv (deriv (dualLorentzIso L ∘ γ)) t) =
      L.linear *ᵥ dualVecReal (deriv (deriv γ) t) := by
    rw [← hd2_L.1, ← hd2.1]
    exact L.deriv_deriv_comp hγ_cd.1
  have hdual : dualVecDual (deriv (deriv (dualLorentzIso L ∘ γ)) t) =
      L.linear *ᵥ dualVecDual (deriv (deriv γ) t) := by
    rw [← hd2_L.2, ← hd2.2]
    have hcomp : dualVecDual ∘ (dualLorentzIso L ∘ γ) =
        LorentzIso.ofLinear L.linear L.isLorentz ∘ (dualVecDual ∘ γ) := by
      funext s; simp
    rw [hcomp, (LorentzIso.ofLinear L.linear L.isLorentz).deriv_deriv_comp hγ_cd.2,
      LorentzIso.ofLinear_linear]
  rw [← dualVecMk_real_dual (deriv (deriv (dualLorentzIso L ∘ γ)) t), hreal, hdual]

/-- A curve `γ : ℝ → Fin 2 → DualNumber ℝ` is regular on `I` if it is `C^1` and `γ' ≠ 0` on `I`. -/
def IsDualLorentzRegularOn (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 1 γ t ∧ deriv γ t ≠ 0

/-- Characterization of `IsDualLorentzRegularOn`. -/
@[simp] theorem isDualLorentzRegularOn_iff (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) :
    IsDualLorentzRegularOn γ I ↔ ∀ t ∈ I, ContDiffAt ℝ 1 γ t ∧ deriv γ t ≠ 0 := Iff.rfl

/-- A curve `γ` in $\mathbb{D}_1^2$ is spacelike on `I` if it is `C^1` and its real part is
spacelike on `I`. -/
def IsDualSpacelikeOn (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, ContDiffAt ℝ 1 γ t) ∧ IsSpacelikeCurveOn (dualVecReal ∘ γ) I

/-- Characterization of `IsDualSpacelikeOn`. -/
@[simp] theorem isDualSpacelikeOn_iff (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) :
    IsDualSpacelikeOn γ I ↔
      (∀ t ∈ I, ContDiffAt ℝ 1 γ t) ∧ IsSpacelikeCurveOn (dualVecReal ∘ γ) I := Iff.rfl

/-- A curve `γ` in $\mathbb{D}_1^2$ is timelike on `I` if it is `C^1` and its real part is
timelike on `I`. -/
def IsDualTimelikeOn (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, ContDiffAt ℝ 1 γ t) ∧ IsTimelikeCurveOn (dualVecReal ∘ γ) I

/-- Characterization of `IsDualTimelikeOn`. -/
@[simp] theorem isDualTimelikeOn_iff (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) :
    IsDualTimelikeOn γ I ↔
      (∀ t ∈ I, ContDiffAt ℝ 1 γ t) ∧ IsTimelikeCurveOn (dualVecReal ∘ γ) I := Iff.rfl

/-- A curve `γ` in $\mathbb{D}_1^2$ is lightlike on `I` if it is `C^1` and its real velocity
`α' t` is lightlike on `I`. -/
def IsDualLightlikeOn (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 1 γ t ∧ IsLightlikeVec (deriv (dualVecReal ∘ γ) t)

/-- Characterization of `IsDualLightlikeOn`. -/
@[simp] theorem isDualLightlikeOn_iff (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) :
    IsDualLightlikeOn γ I ↔
      ∀ t ∈ I, ContDiffAt ℝ 1 γ t ∧ IsLightlikeVec (deriv (dualVecReal ∘ γ) t) := Iff.rfl

/-- A curve `γ` in $\mathbb{D}_1^2$ is parametrized by dual Lorentzian arc-length of sign
`δ ∈ {1, -1}` on `I` if it is `C^1` and `⟨γ' s, γ' s⟩ = δ` (purely real) on `I`. -/
def IsDualLorentzArcLengthOn (δ : ℝ) (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) : Prop :=
  (δ = 1 ∨ δ = -1) ∧ ∀ s ∈ I, ContDiffAt ℝ 1 γ s ∧ dualMinkowski (deriv γ s) (deriv γ s) = inl δ

/-- Characterization of `IsDualLorentzArcLengthOn`. -/
@[simp] theorem isDualLorentzArcLengthOn_iff (δ : ℝ) (γ : ℝ → Fin 2 → DualNumber ℝ) (I : Set ℝ) :
    IsDualLorentzArcLengthOn δ γ I ↔
      (δ = 1 ∨ δ = -1) ∧
        ∀ s ∈ I, ContDiffAt ℝ 1 γ s ∧ dualMinkowski (deriv γ s) (deriv γ s) = inl δ := Iff.rfl

/-- Componentwise characterization of dual Lorentzian arc-length parametrization. -/
theorem isDualLorentzArcLengthOn_iff_components (δ : ℝ) (γ : ℝ → Fin 2 → DualNumber ℝ)
    (I : Set ℝ) :
    IsDualLorentzArcLengthOn δ γ I ↔
      IsLorentzUnitSpeedOn δ (dualVecReal ∘ γ) I ∧
        ∀ s ∈ I, ContDiffAt ℝ 1 (dualVecDual ∘ γ) s ∧
          lorentzInner (deriv (dualVecReal ∘ γ) s) (deriv (dualVecDual ∘ γ) s) = 0 := by
  constructor
  · rintro ⟨hδ, h⟩
    refine ⟨⟨hδ, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
    · have hcd := contDiffAt_dualVec_iff.mp (h s hs).1
      have hd := (h s hs).1.differentiableAt one_ne_zero
      refine ⟨hcd.1, ?_⟩
      have hfst := congrArg TrivSqZeroExt.fst (h s hs).2
      rw [fst_dualMinkowski, fst_inl, ← deriv_dualVecReal hd] at hfst
      exact hfst
    · have hcd := contDiffAt_dualVec_iff.mp (h s hs).1
      have hd := (h s hs).1.differentiableAt one_ne_zero
      refine ⟨hcd.2, ?_⟩
      have hsnd := congrArg TrivSqZeroExt.snd (h s hs).2
      rw [snd_dualMinkowski, snd_inl, ← deriv_dualVecReal hd, ← deriv_dualVecDual hd] at hsnd
      have hcomm : lorentzInner (deriv (dualVecDual ∘ γ) s) (deriv (dualVecReal ∘ γ) s) =
          lorentzInner (deriv (dualVecReal ∘ γ) s) (deriv (dualVecDual ∘ γ) s) :=
        lorentzInner_comm _ _
      linarith [show lorentzInner (deriv (dualVecReal ∘ γ) s) (deriv (dualVecDual ∘ γ) s) +
        lorentzInner (deriv (dualVecDual ∘ γ) s) (deriv (dualVecReal ∘ γ) s) = 0 from hsnd]
  · rintro ⟨⟨hδ, hα⟩, hβ⟩
    refine ⟨hδ, fun s hs ↦ ?_⟩
    have hcd : ContDiffAt ℝ 1 γ s := contDiffAt_dualVec_iff.mpr ⟨(hα s hs).1, (hβ s hs).1⟩
    have hd := hcd.differentiableAt one_ne_zero
    refine ⟨hcd, ?_⟩
    ext
    · rw [fst_dualMinkowski, fst_inl, ← deriv_dualVecReal hd]
      exact (hα s hs).2
    · rw [snd_dualMinkowski, snd_inl, ← deriv_dualVecReal hd, ← deriv_dualVecDual hd]
      change lorentzInner (deriv (dualVecReal ∘ γ) s) (deriv (dualVecDual ∘ γ) s) +
        lorentzInner (deriv (dualVecDual ∘ γ) s) (deriv (dualVecReal ∘ γ) s) = 0
      rw [lorentzInner_comm (deriv (dualVecDual ∘ γ) s), (hβ s hs).2, add_zero]

/-- Dual Lorentzian arc-length parametrization is preserved by `dualLorentzIso L`. -/
theorem IsDualLorentzArcLengthOn.comp_dualLorentzIso {δ : ℝ} {γ : ℝ → Fin 2 → DualNumber ℝ}
    {I : Set ℝ} (hγ : IsDualLorentzArcLengthOn δ γ I) (L : LorentzIso) :
    IsDualLorentzArcLengthOn δ (dualLorentzIso L ∘ γ) I := by
  refine ⟨hγ.1, fun s hs ↦ ⟨dualLorentzIso_contDiffAt_comp L (hγ.2 s hs).1, ?_⟩⟩
  rw [dualLorentzIso_deriv_comp L ((hγ.2 s hs).1.differentiableAt one_ne_zero),
    dualMinkowski_linear_lorentzIso, (hγ.2 s hs).2]

/-- Invariance of `IsDualLorentzArcLengthOn` under `dualLorentzIso L`. -/
theorem isDualLorentzArcLengthOn_comp_dualLorentzIso_iff (L : LorentzIso) {δ : ℝ}
    {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ} :
    IsDualLorentzArcLengthOn δ (dualLorentzIso L ∘ γ) I ↔ IsDualLorentzArcLengthOn δ γ I := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_dualLorentzIso L⟩
  have hcomp : dualLorentzIso L.symm ∘ (dualLorentzIso L ∘ γ) = γ :=
    funext fun s ↦ dualLorentzIso_symm_apply_apply L (γ s)
  simpa only [hcomp] using h.comp_dualLorentzIso L.symm

/-! ### 2. Lightlike Curves in $\mathbb{D}_1^2$ and Inverse Reparametrization Helper -/

/-- Shared inverse-function helper: a `C^2` map `φ : ℝ → ℝ` with nowhere-vanishing derivative on a
nonempty open convex set `I` admits a `C^2` global inverse `ψ` on the nonempty open convex image
`J = φ '' I`. -/
private lemma exists_open_convex_inverse {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {φ f : ℝ → ℝ} (hφ_cd : ∀ t ∈ I, ContDiffAt ℝ 2 φ t)
    (hφ_der : ∀ t ∈ I, HasDerivAt φ (f t) t) (hf_ne : ∀ t ∈ I, f t ≠ 0) :
    ∃ (J : Set ℝ) (ψ : ℝ → ℝ),
      J.Nonempty ∧ IsOpen J ∧ Convex ℝ J ∧ Set.BijOn ψ J I ∧
        (StrictMonoOn ψ J ∨ StrictAntiOn ψ J) ∧
        (∀ s ∈ J, ContDiffAt ℝ 2 ψ s ∧ HasDerivAt ψ (f (ψ s))⁻¹ s) ∧
        (∀ s ∈ J, φ (ψ s) = s) := by
  have hf_cont : ContinuousOn f I := fun t ht ↦ by
    have hcont_d : ContinuousAt (deriv φ) t :=
      ((hφ_cd t ht).derivWithin (m := 1) (by norm_num)).continuousAt
    exact (hcont_d.congr (Filter.eventually_of_mem (hI_open.mem_nhds ht) fun u hu ↦
      (hφ_der u hu).deriv)).continuousWithinAt
  have hφ_cont : ContinuousOn φ I := fun t ht ↦ (hφ_cd t ht).continuousAt.continuousWithinAt
  obtain ⟨t₀, ht₀⟩ := hI_ne
  have hf_sign := const_sign_of_ne_zero_on_convex hI_conv hf_cont hf_ne ht₀
  have hφ_mono : StrictMonoOn φ I ∨ StrictAntiOn φ I := hf_sign.elim
    (fun h ↦ Or.inl (strictMonoOn_of_deriv_pos hI_conv hφ_cont fun t ht ↦
      (hφ_der t (interior_subset ht)).deriv ▸ h t (interior_subset ht)))
    (fun h ↦ Or.inr (strictAntiOn_of_deriv_neg hI_conv hφ_cont fun t ht ↦
      (hφ_der t (interior_subset ht)).deriv ▸ h t (interior_subset ht)))
  have hφ_inj : Set.InjOn φ I := hφ_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)
  let J : Set ℝ := φ '' I
  let ψ : ℝ → ℝ := Function.invFunOn φ I
  have hψ_bij : Set.BijOn ψ J I :=
    ⟨(surjOn_image φ I).mapsTo_invFunOn, Function.invFunOn_injOn_image φ I,
      fun x hx ↦ ⟨φ x, mem_image_of_mem φ hx, hφ_inj.leftInvOn_invFunOn hx⟩⟩
  have hlocal : ∀ s ∈ J, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ U ⊆ J ∧
      ∃ P : OpenPartialHomeomorph ℝ ℝ, (∀ y ∈ U, ψ y = P.symm y) ∧
        ContDiffAt ℝ 2 P.symm s ∧ HasDerivAt P.symm (f (ψ s))⁻¹ s := fun s hs ↦ by
    have ht := hψ_bij.mapsTo hs
    have hst : φ (ψ s) = s := Function.invFunOn_eq hs
    let hf' := (hφ_der (ψ s) ht).hasFDerivAt_equiv (hf_ne (ψ s) ht)
    let P := (hφ_cd (ψ s) ht).toOpenPartialHomeomorph φ hf' (by norm_num)
    have hPt : s ∈ P.target :=
      hst ▸ (hφ_cd (ψ s) ht).image_mem_toOpenPartialHomeomorph_target hf' (by norm_num)
    have hPs : P.symm s = ψ s := by
      have hPval : P (ψ s) = s := hst
      simpa only [hPval] using P.left_inv
        ((hφ_cd (ψ s) ht).mem_toOpenPartialHomeomorph_source hf' (by norm_num))
    refine ⟨P.target ∩ P.symm ⁻¹' I,
      P.continuousOn_symm.isOpen_inter_preimage P.open_target hI_open,
      ⟨hPt, by rw [mem_preimage, hPs]; exact ht⟩, fun y hy ↦ ⟨P.symm y, hy.2, P.right_inv hy.1⟩,
      P, fun y hy ↦ ?_, ?_, ?_⟩
    · have hyJ : y ∈ J := ⟨P.symm y, hy.2, P.right_inv hy.1⟩
      exact hφ_inj (hψ_bij.mapsTo hyJ) hy.2
        ((Function.invFunOn_eq hyJ).trans (P.right_inv hy.1).symm)
    · refine P.contDiffAt_symm_deriv (hf_ne (ψ s) ht) hPt ?_ ?_ <;>
        rw [hPs] <;> [exact hφ_der (ψ s) ht; exact hφ_cd (ψ s) ht]
    · refine P.hasDerivAt_symm hPt (hf_ne (ψ s) ht) ?_; rw [hPs]; exact hφ_der (ψ s) ht
  have hJ_open : IsOpen J := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    obtain ⟨U, hUo, hsU, hUJ, -⟩ := hlocal s hs
    exact mem_nhds_iff.mpr ⟨U, hUJ, hUo, hsU⟩
  have hψ_mono : StrictMonoOn ψ J ∨ StrictAntiOn ψ J := hφ_mono.elim
    (fun hm ↦ Or.inl fun s₁ hs₁ s₂ hs₂ hlt ↦ by_contra fun hle ↦ by
      have h' := hm.monotoneOn (hψ_bij.mapsTo hs₂) (hψ_bij.mapsTo hs₁) (not_lt.mp hle)
      rw [Function.invFunOn_eq hs₁, Function.invFunOn_eq hs₂] at h'; linarith)
    (fun ha ↦ Or.inr fun s₁ hs₁ s₂ hs₂ hlt ↦ by_contra fun hle ↦ by
      have h' := ha.antitoneOn (hψ_bij.mapsTo hs₁) (hψ_bij.mapsTo hs₂) (le_of_not_gt hle)
      rw [Function.invFunOn_eq hs₁, Function.invFunOn_eq hs₂] at h'; linarith)
  refine ⟨J, ψ, ⟨φ t₀, mem_image_of_mem φ ht₀⟩, hJ_open,
    (hI_conv.isPreconnected.image φ hφ_cont).convex, hψ_bij, hψ_mono, fun s hs ↦ ?_,
    fun s hs ↦ Function.invFunOn_eq hs⟩
  obtain ⟨U, hUo, hsU, -, P, heq, hcdP, hdP⟩ := hlocal s hs
  have hev : ψ =ᶠ[𝓝 s] P.symm := Filter.eventually_of_mem (hUo.mem_nhds hsU) heq
  exact ⟨hcdP.congr_of_eventuallyEq hev, hdP.congr_of_eventuallyEq hev⟩

/-- Structure of lightlike curves in $\mathbb{D}_1^2$: on a nonempty open convex interval `I`, the
real part traces a lightlike line `p + g t • v` with `g` `C^1` and `g' ≠ 0`. -/
theorem lightlike_curve_structure {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ} (hγ : IsDualLightlikeOn γ I) :
    ∃ (p v : Fin 2 → ℝ) (g : ℝ → ℝ),
      IsLightlikeVec v ∧ (∀ t ∈ I, ContDiffAt ℝ 1 g t ∧ deriv g t ≠ 0) ∧
        ∀ t ∈ I, (dualVecReal ∘ γ) t = p + g t • v := by
  let α := dualVecReal ∘ γ
  have hα_cd : ∀ t ∈ I, ContDiffAt ℝ 1 α t := fun t ht ↦ (contDiffAt_dualVec_iff.mp (hγ t ht).1).1
  have h0_ne : ∀ t ∈ I, deriv α t 0 ≠ 0 := fun t ht h0 ↦ by
    have hll := (hγ t ht).2
    have h1 : deriv α t 0 * deriv α t 0 - deriv α t 1 * deriv α t 1 = 0 := hll.1
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at h1
    exact hll.2 (by ext i; fin_cases i; exacts [h0, mul_self_eq_zero.mp h1])
  have h1_ne : ∀ t ∈ I, deriv α t 1 ≠ 0 := fun t ht h1 ↦ by
    have hll := (hγ t ht).2
    have h0 : deriv α t 0 * deriv α t 0 - deriv α t 1 * deriv α t 1 = 0 := hll.1
    rw [h1, zero_mul, sub_zero] at h0
    exact h0_ne t ht (mul_self_eq_zero.mp h0)
  have hratio_sq : ∀ t ∈ I, (deriv α t 1 / deriv α t 0) ^ 2 = 1 := fun t ht ↦ by
    have hll : deriv α t 0 * deriv α t 0 - deriv α t 1 * deriv α t 1 = 0 := (hγ t ht).2.1
    have h0 := h0_ne t ht
    field_simp [h0]; nlinarith
  have hratio_cont : ContinuousOn (fun t ↦ deriv α t 1 / deriv α t 0) I := fun t ht ↦ by
    have hd_cont : ContinuousAt (deriv α) t :=
      ((hα_cd t ht).derivWithin (m := 0) (by simp)).continuousAt
    exact (((continuous_apply 1).continuousAt.comp hd_cont).div
      ((continuous_apply 0).continuousAt.comp hd_cont) (h0_ne t ht)).continuousWithinAt
  obtain ⟨t₀, ht₀⟩ := hI_ne
  have hratio_sign := const_sign_of_ne_zero_on_convex hI_conv hratio_cont
    (fun t ht ↦ div_ne_zero (h1_ne t ht) (h0_ne t ht)) ht₀
  have hσ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ I, deriv α t 1 = σ * deriv α t 0 := by
    rcases hratio_sign with hpos | hneg
    · refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
      have hsq : deriv α t 1 / deriv α t 0 = 1 := by
        rcases sq_eq_one_iff.mp (hratio_sq t ht) with h | h
        · exact h
        · linarith [hpos t ht]
      rw [← div_mul_cancel₀ (deriv α t 1) (h0_ne t ht), hsq]
    · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
      have hsq : deriv α t 1 / deriv α t 0 = -1 := by
        rcases sq_eq_one_iff.mp (hratio_sq t ht) with h | h
        · linarith [hneg t ht]
        · exact h
      rw [← div_mul_cancel₀ (deriv α t 1) (h0_ne t ht), hsq]
  obtain ⟨σ, hσ_pm, hσ_eq⟩ := hσ
  let v : Fin 2 → ℝ := ![1, σ]
  let g : ℝ → ℝ := fun t ↦ α t 0 - α t₀ 0
  have hv_ll : IsLightlikeVec v := by
    refine ⟨?_, fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa [v] using congrFun h0 0)⟩
    rw [lorentzInner_apply]; rcases hσ_pm with rfl | rfl <;> simp [v]
  have hg_der : ∀ t ∈ I, HasDerivAt g (deriv α t 0) t := fun t ht ↦ by
    have hd0 : HasDerivAt (fun s ↦ α s 0) (deriv α t 0) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt
        t ((hα_cd t ht).differentiableAt one_ne_zero).hasDerivAt
    exact hd0.sub_const (α t₀ 0)
  have hdiff_zero : ∀ t ∈ I, HasDerivAt (fun s ↦ α s - (α t₀ + g s • v)) 0 t := fun t ht ↦ by
    have hdα := ((hα_cd t ht).differentiableAt one_ne_zero).hasDerivAt
    have hdgv : HasDerivAt (fun s ↦ α t₀ + g s • v) (deriv α t 0 • v) t :=
      ((hg_der t ht).smul_const v).const_add (α t₀)
    refine (hdα.sub hdgv).congr_deriv ?_
    rw [sub_eq_zero]; ext i; fin_cases i
    · simp [v]
    · simp [v, hσ_eq t ht, mul_comm]
  refine ⟨α t₀, v, g, hv_ll, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact ⟨(contDiffAt_pi.mp (hα_cd t ht) 0).sub contDiffAt_const,
      (hg_der t ht).deriv ▸ h0_ne t ht⟩
  · have hconst := eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv hdiff_zero ht ht₀
    simp only [g, sub_self, zero_smul, add_zero] at hconst
    exact sub_eq_zero.mp hconst

/-- Reparametrization of a `C^2` lightlike curve in $\mathbb{D}_1^2$ into the canonical form
`u ↦ dualVecMk (p + u • v) (β̃ u)`. -/
theorem lightlike_curve_reparam {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ2 : ∀ t ∈ I, ContDiffAt ℝ 2 γ t) (hll : IsDualLightlikeOn γ I) :
    ∃ (p v : Fin 2 → ℝ) (J : Set ℝ) (ψ : ℝ → ℝ),
      IsLightlikeVec v ∧ J.Nonempty ∧ IsOpen J ∧ Convex ℝ J ∧ Set.BijOn ψ J I ∧
        (StrictMonoOn ψ J ∨ StrictAntiOn ψ J) ∧
        (∀ u ∈ J, ContDiffAt ℝ 2 ψ u ∧ deriv ψ u ≠ 0) ∧
        ∀ u ∈ J, (γ ∘ ψ) u = dualVecMk (p + u • v) ((dualVecDual ∘ γ ∘ ψ) u) := by
  obtain ⟨p, v, g, hv_ll, hg, hα_eq⟩ := lightlike_curve_structure hI_ne hI_open hI_conv hll
  have hv0 : v 0 ≠ 0 := fun h0 ↦ by
    have h1 : v 0 * v 0 - v 1 * v 1 = 0 := hv_ll.1
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at h1
    exact hv_ll.2 (by ext i; fin_cases i; exacts [h0, mul_self_eq_zero.mp h1])
  have hg_cd2 : ∀ t ∈ I, ContDiffAt ℝ 2 g t := fun t ht ↦ by
    have hα2 : ContDiffAt ℝ 2 (fun s ↦ ((dualVecReal ∘ γ) s 0 - p 0) / v 0) t :=
      ((contDiffAt_pi.mp (contDiffAt_dualVec_iff.mp (hγ2 t ht)).1 0).sub
        contDiffAt_const).div_const (v 0)
    refine hα2.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs ↦ ?_)
    have hs0 := congrFun (hα_eq s hs) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs0
    dsimp only; rw [hs0]; field_simp [hv0]; ring
  obtain ⟨J, ψ, hJ_ne, hJ_open, hJ_conv, hψ_bij, hψ_mono, hψ_der, hψ_inv⟩ :=
    exists_open_convex_inverse hI_ne hI_open hI_conv hg_cd2
      (fun t ht ↦ ((hg t ht).1.differentiableAt one_ne_zero).hasDerivAt) (fun t ht ↦ (hg t ht).2)
  refine ⟨p, v, J, ψ, hv_ll, hJ_ne, hJ_open, hJ_conv, hψ_bij, hψ_mono,
    fun u hu ↦ ⟨(hψ_der u hu).1, by
      rw [(hψ_der u hu).2.deriv]; exact inv_ne_zero (hg (ψ u) (hψ_bij.mapsTo hu)).2⟩,
    fun u hu ↦ ?_⟩
  rw [Function.comp_apply, ← dualVecMk_real_dual (γ (ψ u))]
  have hreal : dualVecReal (γ (ψ u)) = p + u • v := by
    have h1 := hα_eq (ψ u) (hψ_bij.mapsTo hu)
    rwa [Function.comp_apply, hψ_inv u hu] at h1
  rw [hreal]; rfl

/-- If `γ(t) = dualVecMk (p + t • v) (β t)` has lightlike direction `v` and dual velocity `β'`
parallel to `v` on `I`, then `dualMinkowski (deriv γ t) (deriv γ t) = 0` on `I`. -/
theorem dualMinkowski_deriv_eq_zero_of_parallel_lightlike {I : Set ℝ} (hI_open : IsOpen I)
    {p v : Fin 2 → ℝ} (hv : IsLightlikeVec v) {β : ℝ → Fin 2 → ℝ}
    (hβ : ∀ t ∈ I, DifferentiableAt ℝ β t) (hpar : ∀ t ∈ I, ∃ c : ℝ, deriv β t = c • v)
    {γ : ℝ → Fin 2 → DualNumber ℝ} (hγ : ∀ t ∈ I, γ t = dualVecMk (p + t • v) (β t)) :
    ∀ t ∈ I, dualMinkowski (deriv γ t) (deriv γ t) = 0 := by
  intro t ht
  obtain ⟨c, hc⟩ := hpar t ht
  have hd_real : HasDerivAt (fun s ↦ p + s • v) v t := by
    rw [hasDerivAt_pi]; intro i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id t).mul_const (v i)).const_add (p i)
  have hd_γ : HasDerivAt γ (dualVecMk v (deriv β t)) t := by
    have hd_mk : HasDerivAt (fun s ↦ dualVecMk (p + s • v) (β s)) (dualVecMk v (deriv β t)) t :=
      hasDerivAt_dualVec_iff.mpr ⟨hd_real, (hβ t ht).hasDerivAt⟩
    exact hd_mk.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds ht) hγ)
  rw [hd_γ.deriv]
  ext
  · rw [fst_dualMinkowski, dualVecReal_dualVecMk, fst_zero]; exact hv.1
  · rw [snd_dualMinkowski, dualVecReal_dualVecMk, dualVecDual_dualVecMk, snd_zero, hc]
    change lorentzInner v (c • v) + lorentzInner (c • v) v = 0
    simp [hv.1]

/-! ### 3. Arc-Length Reparametrization Criterion, Counterexample, and Causal Swap -/

/-- Repaired arc-length reparametrization criterion for `C^2` curves in $\mathbb{D}_1^2$:
a `C^2` curve on a nonempty open convex `I` admits a `C^2` arc-length reparametrization if and
only if its real velocity is nowhere lightlike (`⟨α', α'⟩ ≠ 0`) and `⟨α', β'⟩ = 0` on `I`. -/
theorem prop_larc_repaired {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ2 : ∀ t ∈ I, ContDiffAt ℝ 2 γ t) :
    (∃ (δ : ℝ) (J : Set ℝ) (ψ : ℝ → ℝ),
      J.Nonempty ∧ IsOpen J ∧ Convex ℝ J ∧ Set.BijOn ψ J I ∧
        (StrictMonoOn ψ J ∨ StrictAntiOn ψ J) ∧
        (∀ s ∈ J, ContDiffAt ℝ 2 ψ s ∧ deriv ψ s ≠ 0) ∧
        IsDualLorentzArcLengthOn δ (γ ∘ ψ) J) ↔
      (∀ t ∈ I, lorentzInner (deriv (dualVecReal ∘ γ) t) (deriv (dualVecReal ∘ γ) t) ≠ 0) ∧
        (∀ t ∈ I, lorentzInner (deriv (dualVecReal ∘ γ) t) (deriv (dualVecDual ∘ γ) t) = 0) := by
  let α := dualVecReal ∘ γ
  let β := dualVecDual ∘ γ
  have h1le2 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  constructor
  · rintro ⟨δ, J, ψ, -, -, -, hψ_bij, -, hψ_cd, hδ, harc⟩
    have hcomp_der : ∀ s ∈ J,
        deriv (α ∘ ψ) s = deriv ψ s • deriv α (ψ s) ∧
        deriv (β ∘ ψ) s = deriv ψ s • deriv β (ψ s) := fun s hs ↦ by
      have ht := hψ_bij.mapsTo hs
      have hdα := ((contDiffAt_dualVec_iff.mp (hγ2 (ψ s) ht)).1.of_le h1le2).differentiableAt
        one_ne_zero
      have hdβ := ((contDiffAt_dualVec_iff.mp (hγ2 (ψ s) ht)).2.of_le h1le2).differentiableAt
        one_ne_zero
      have hdψ := ((hψ_cd s hs).1.of_le h1le2).differentiableAt one_ne_zero
      exact ⟨(hdα.hasDerivAt.scomp s hdψ.hasDerivAt).deriv,
        (hdβ.hasDerivAt.scomp s hdψ.hasDerivAt).deriv⟩
    have hcomp_arc := (isDualLorentzArcLengthOn_iff_components δ (γ ∘ ψ) J).mp ⟨hδ, harc⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨s, hs, rfl⟩ := hψ_bij.surjOn ht
      have hunit := (hcomp_arc.1.2 s hs).2
      change lorentzInner (deriv (α ∘ ψ) s) (deriv (α ∘ ψ) s) = δ at hunit
      rw [(hcomp_der s hs).1, lorentzInner_smul_left, lorentzInner_smul_right] at hunit
      intro h0; rw [h0, mul_zero, mul_zero] at hunit
      rcases hδ with rfl | rfl <;> norm_num at hunit
    · obtain ⟨s, hs, rfl⟩ := hψ_bij.surjOn ht
      have horth := (hcomp_arc.2 s hs).2
      change lorentzInner (deriv (α ∘ ψ) s) (deriv (β ∘ ψ) s) = 0 at horth
      rw [(hcomp_der s hs).1, (hcomp_der s hs).2, lorentzInner_smul_left,
        lorentzInner_smul_right] at horth
      have hψne := (hψ_cd s hs).2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp horth).resolve_left hψne)).resolve_left hψne
  · rintro ⟨hα_ne, horth⟩
    let q : ℝ → ℝ := fun t ↦ lorentzInner (deriv α t) (deriv α t)
    have hq_cd : ∀ t ∈ I, ContDiffAt ℝ 1 q t := fun t ht ↦ by
      have hα1 : ContDiffAt ℝ 1 (deriv α) t :=
        (contDiffAt_dualVec_iff.mp (hγ2 t ht)).1.derivWithin (m := 1) (by norm_num)
      exact ((contDiffAt_pi.mp hα1 0).mul (contDiffAt_pi.mp hα1 0)).sub
        ((contDiffAt_pi.mp hα1 1).mul (contDiffAt_pi.mp hα1 1))
    have hq_cont : ContinuousOn q I := fun t ht ↦ (hq_cd t ht).continuousAt.continuousWithinAt
    obtain ⟨t₀, ht₀⟩ := hI_ne
    have hq_sign := const_sign_of_ne_zero_on_convex hI_conv hq_cont hα_ne ht₀
    obtain ⟨δ, hδ, hδq_pos⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ ∀ t ∈ I, 0 < δ * q t := by
      rcases hq_sign with hpos | hneg
      · exact ⟨1, Or.inl rfl, fun t ht ↦ by simpa using hpos t ht⟩
      · exact ⟨-1, Or.inr rfl, fun t ht ↦ by simpa using neg_pos.mpr (hneg t ht)⟩
    let f : ℝ → ℝ := fun t ↦ Real.sqrt (δ * q t)
    have hf_pos : ∀ t ∈ I, 0 < f t := fun t ht ↦ Real.sqrt_pos.mpr (hδq_pos t ht)
    have hf_cd : ∀ t ∈ I, ContDiffAt ℝ 1 f t := fun t ht ↦
      (contDiffAt_const.mul (hq_cd t ht)).sqrt (hδq_pos t ht).ne'
    have hf_cont : ContinuousOn f I := fun t ht ↦ (hf_cd t ht).continuousAt.continuousWithinAt
    obtain ⟨φ, -, hφ_der⟩ := exists_antideriv_on_open_convex hI_open hI_conv ht₀ hf_cont
    have hφ_cd : ∀ t ∈ I, ContDiffAt ℝ 2 φ t := fun t ht ↦ by
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
        contDiffAt_succ_iff_hasFDerivAt]
      exact ⟨fun u ↦ f u • (1 : ℝ →L[ℝ] ℝ), ⟨I, hI_open.mem_nhds ht, fun u hu ↦
        (hφ_der u hu).hasFDerivAt.congr_fderiv (by ext; simp)⟩, (hf_cd t ht).smul contDiffAt_const⟩
    obtain ⟨J, ψ, hJ_ne, hJ_open, hJ_conv, hψ_bij, hψ_mono, hψ_der, -⟩ :=
      exists_open_convex_inverse ⟨t₀, ht₀⟩ hI_open hI_conv hφ_cd hφ_der fun t ht ↦ (hf_pos t ht).ne'
    refine ⟨δ, J, ψ, hJ_ne, hJ_open, hJ_conv, hψ_bij, hψ_mono,
      fun s hs ↦ ⟨(hψ_der s hs).1, by
        rw [(hψ_der s hs).2.deriv]; exact inv_ne_zero (hf_pos (ψ s) (hψ_bij.mapsTo hs)).ne'⟩, ?_⟩
    rw [isDualLorentzArcLengthOn_iff_components]
    refine ⟨⟨hδ, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
    · have ht := hψ_bij.mapsTo hs
      have hα1 := (contDiffAt_dualVec_iff.mp (hγ2 (ψ s) ht)).1.of_le h1le2
      have hψ1 := (hψ_der s hs).1.of_le h1le2
      refine ⟨hα1.comp s hψ1, ?_⟩
      have hd_comp : deriv (dualVecReal ∘ (γ ∘ ψ)) s = (f (ψ s))⁻¹ • deriv α (ψ s) :=
        ((hα1.differentiableAt one_ne_zero).hasDerivAt.scomp s (hψ_der s hs).2).deriv
      rw [hd_comp, lorentzInner_smul_left, lorentzInner_smul_right]
      have hsq : f (ψ s) * f (ψ s) = δ * q (ψ s) := Real.mul_self_sqrt (hδq_pos (ψ s) ht).le
      have hfne : f (ψ s) ≠ 0 := (hf_pos (ψ s) ht).ne'
      change (f (ψ s))⁻¹ * ((f (ψ s))⁻¹ * q (ψ s)) = δ
      rcases hδ with rfl | rfl
      · field_simp [hfne]; linarith [hsq]
      · field_simp [hfne]; linarith [hsq]
    · have ht := hψ_bij.mapsTo hs
      have hα1 := (contDiffAt_dualVec_iff.mp (hγ2 (ψ s) ht)).1.of_le h1le2
      have hβ1 := (contDiffAt_dualVec_iff.mp (hγ2 (ψ s) ht)).2.of_le h1le2
      have hψ1 := (hψ_der s hs).1.of_le h1le2
      refine ⟨hβ1.comp s hψ1, ?_⟩
      have hdα : deriv (dualVecReal ∘ (γ ∘ ψ)) s = (f (ψ s))⁻¹ • deriv α (ψ s) :=
        ((hα1.differentiableAt one_ne_zero).hasDerivAt.scomp s (hψ_der s hs).2).deriv
      have hdβ : deriv (dualVecDual ∘ (γ ∘ ψ)) s = (f (ψ s))⁻¹ • deriv β (ψ s) :=
        ((hβ1.differentiableAt one_ne_zero).hasDerivAt.scomp s (hψ_der s hs).2).deriv
      rw [hdα, hdβ, lorentzInner_smul_left, lorentzInner_smul_right, horth (ψ s) ht, mul_zero,
        mul_zero]

/-- For a `C^2` timelike curve in $\mathbb{D}_1^2$, the non-lightlike condition holds
automatically, so arc-length reparametrization exists if and only if `⟨α', β'⟩ = 0` on `I`. -/
theorem prop_larc_timelike {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ2 : ∀ t ∈ I, ContDiffAt ℝ 2 γ t) (htm : IsDualTimelikeOn γ I) :
    (∃ (δ : ℝ) (J : Set ℝ) (ψ : ℝ → ℝ),
      J.Nonempty ∧ IsOpen J ∧ Convex ℝ J ∧ Set.BijOn ψ J I ∧
        (StrictMonoOn ψ J ∨ StrictAntiOn ψ J) ∧
        (∀ s ∈ J, ContDiffAt ℝ 2 ψ s ∧ deriv ψ s ≠ 0) ∧
        IsDualLorentzArcLengthOn δ (γ ∘ ψ) J) ↔
      ∀ t ∈ I, lorentzInner (deriv (dualVecReal ∘ γ) t) (deriv (dualVecDual ∘ γ) t) = 0 := by
  rw [prop_larc_repaired hI_ne hI_open hI_conv hγ2]
  exact and_iff_right fun t ht ↦ (htm.2 t ht).2.ne

/-- Counterexample showing that a lightlike regular curve `γ(t) = (t, t) + ε 0` satisfies
`IsLorentzRegularOn α univ` and `⟨α', β'⟩ = 0` yet admits no arc-length reparametrization. -/
theorem erratum_larc_lightlike_counterexample :
    let γ : ℝ → Fin 2 → DualNumber ℝ := fun t ↦ dualVecMk ![t, t] 0
    (∀ n : WithTop ℕ∞, ContDiff ℝ n γ) ∧
      IsLorentzRegularOn (dualVecReal ∘ γ) univ ∧
      (∀ t : ℝ, lorentzInner (deriv (dualVecReal ∘ γ) t) (deriv (dualVecDual ∘ γ) t) = 0) ∧
      ¬ ∃ (δ : ℝ) (J : Set ℝ) (ψ : ℝ → ℝ),
        J.Nonempty ∧ (∀ s ∈ J, DifferentiableAt ℝ ψ s) ∧
          IsDualLorentzArcLengthOn δ (γ ∘ ψ) J := by
  intro γ
  have hα_fun : dualVecReal ∘ γ = fun t ↦ ![t, t] := rfl
  have hβ_fun : dualVecDual ∘ γ = fun _ ↦ (0 : Fin 2 → ℝ) := rfl
  have hα_der : ∀ t : ℝ, HasDerivAt (dualVecReal ∘ γ) ![1, 1] t := fun t ↦ by
    rw [hα_fun, hasDerivAt_pi]; intro i; fin_cases i <;> exact hasDerivAt_id t
  have hβ_der : ∀ t : ℝ, HasDerivAt (dualVecDual ∘ γ) 0 t := fun t ↦ by
    rw [hβ_fun]; exact hasDerivAt_const t 0
  refine ⟨fun n ↦ contDiff_iff_contDiffAt.mpr fun t ↦ contDiffAt_dualVec_iff.mpr ?_,
    fun t _ ↦ ⟨?_, ?_⟩, fun t ↦ ?_, ?_⟩
  · refine ⟨contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> exact contDiffAt_id, ?_⟩
    rw [hβ_fun]; exact contDiffAt_const
  · exact contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> exact contDiffAt_id
  · rw [(hα_der t).deriv]; intro h0
    exact (one_ne_zero (α := ℝ)) (by simpa using congrFun h0 0)
  · rw [(hα_der t).deriv, (hβ_der t).deriv, lorentzInner_zero_right]
  · rintro ⟨δ, J, ψ, ⟨s, hs⟩, hψ_diff, harc⟩
    have hunit := ((isDualLorentzArcLengthOn_iff_components δ (γ ∘ ψ) J).mp harc).1
    have hcomp_der : deriv (dualVecReal ∘ (γ ∘ ψ)) s = deriv ψ s • ![1, 1] :=
      ((hα_der (ψ s)).scomp s (hψ_diff s hs).hasDerivAt).deriv
    have hval := (hunit.2 s hs).2
    rw [hcomp_der, lorentzInner_smul_left, lorentzInner_smul_right] at hval
    have hll : lorentzInner ![1, 1] ![1, 1] = 0 := by simp [lorentzInner_apply]
    rw [hll, mul_zero, mul_zero] at hval
    rcases hunit.1 with rfl | rfl <;> norm_num at hval

/-- Causal swap along an arc-length parametrized curve with `β' ≠ 0`: if `α` is spacelike
(`δ = 1`), then `β` is timelike; if `α` is timelike (`δ = -1`), then `β` is spacelike. -/
theorem dual_causal_swap_of_arcLength {δ : ℝ} {γ : ℝ → Fin 2 → DualNumber ℝ} {I : Set ℝ}
    (harc : IsDualLorentzArcLengthOn δ γ I)
    (hβ' : ∀ s ∈ I, deriv (dualVecDual ∘ γ) s ≠ 0) :
    (δ = 1 → IsTimelikeCurveOn (dualVecDual ∘ γ) I) ∧
      (δ = -1 → IsSpacelikeCurveOn (dualVecDual ∘ γ) I) := by
  have hcomp := (isDualLorentzArcLengthOn_iff_components δ γ I).mp harc
  refine ⟨fun h1 s hs ↦ ⟨(hcomp.2 s hs).1, ?_⟩, fun hm1 s hs ↦ ⟨(hcomp.2 s hs).1, ?_⟩⟩
  · have hsp : IsSpacelikeVec (deriv (dualVecReal ∘ γ) s) := by
      rw [isSpacelikeVec_iff, (hcomp.1.2 s hs).2, h1]; norm_num
    exact hsp.isTimelikeVec_of_lorentzInner_eq_zero (hcomp.2 s hs).2 (hβ' s hs)
  · have htm : IsTimelikeVec (deriv (dualVecReal ∘ γ) s) := by
      rw [isTimelikeVec_iff, (hcomp.1.2 s hs).2, hm1]; norm_num
    exact htm.isSpacelikeVec_of_lorentzInner_eq_zero (hcomp.2 s hs).2 (hβ' s hs)

/-! ### 4. Straight Lines in $\mathbb{D}_1^2$ and Non-Converse Remark -/

/-- If an arc-length parametrized `C^2` curve `γ` in $\mathbb{D}_1^2$ has `β' ≠ 0` and `γ'' = 0` on
a nonempty open convex `I`, then its real and dual parts are straight lines of opposite causal
character. -/
theorem prop_stra {δ : ℝ} {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (harc : IsDualLorentzArcLengthOn δ γ I) (hγ2 : ∀ s ∈ I, ContDiffAt ℝ 2 γ s)
    (hβ' : ∀ s ∈ I, deriv (dualVecDual ∘ γ) s ≠ 0)
    (hγ'' : ∀ s ∈ I, deriv (deriv γ) s = 0) :
    ∃ p v q w : Fin 2 → ℝ,
      (∀ s ∈ I, (dualVecReal ∘ γ) s = p + s • v ∧ (dualVecDual ∘ γ) s = q + s • w) ∧
        ((δ = 1 ∧ IsSpacelikeVec v ∧ IsTimelikeVec w) ∨
          (δ = -1 ∧ IsTimelikeVec v ∧ IsSpacelikeVec w)) := by
  let α := dualVecReal ∘ γ
  let β := dualVecDual ∘ γ
  obtain ⟨s₀, hs₀⟩ := hI_ne
  let v := deriv α s₀
  let w := deriv β s₀
  have hconst_d : ∀ (f : ℝ → Fin 2 → ℝ), (∀ s ∈ I, ContDiffAt ℝ 2 f s) →
      (∀ s ∈ I, deriv (deriv f) s = 0) →
      ∀ s ∈ I, f s = (f s₀ - s₀ • deriv f s₀) + s • deriv f s₀ := fun f hf2 hf'' s hs ↦ by
    have hd_const : ∀ t ∈ I, deriv f t = deriv f s₀ := fun t ht ↦
      eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (fun r hr ↦ by
        have hdd := ((hf2 r hr).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
        exact (hf'' r hr ▸ hdd.hasDerivAt)) ht hs₀
    have hsub_zero : ∀ t ∈ I, HasDerivAt (fun r ↦ f r - r • deriv f s₀) 0 t := fun t ht ↦ by
      have hdf := ((hf2 t ht).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
        one_ne_zero |>.hasDerivAt
      have hdl : HasDerivAt (fun r : ℝ ↦ r • deriv f s₀) (deriv f s₀) t := by
        rw [hasDerivAt_pi]; intro i
        simpa [Pi.smul_apply, smul_eq_mul] using (hasDerivAt_id t).mul_const (deriv f s₀ i)
      exact (hdf.sub hdl).congr_deriv (by rw [hd_const t ht, sub_self])
    have heq := eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv hsub_zero hs hs₀
    simpa [sub_eq_iff_eq_add] using heq
  have hα_lin := hconst_d α (fun s hs ↦ (contDiffAt_dualVec_iff.mp (hγ2 s hs)).1)
    (fun s hs ↦ by rw [(deriv_dualVec_comp_eq (hγ2 s hs)).1, hγ'' s hs]; rfl)
  have hβ_lin := hconst_d β (fun s hs ↦ (contDiffAt_dualVec_iff.mp (hγ2 s hs)).2)
    (fun s hs ↦ by rw [(deriv_dualVec_comp_eq (hγ2 s hs)).2, hγ'' s hs]; rfl)
  have hswap := dual_causal_swap_of_arcLength harc hβ'
  have hcomp := (isDualLorentzArcLengthOn_iff_components δ γ I).mp harc
  refine ⟨α s₀ - s₀ • v, v, β s₀ - s₀ • w, w, fun s hs ↦ ⟨hα_lin s hs, hβ_lin s hs⟩, ?_⟩
  rcases harc.1 with rfl | rfl
  · exact Or.inl ⟨rfl, by rw [isSpacelikeVec_iff, (hcomp.1.2 s₀ hs₀).2]; norm_num,
      (hswap.1 rfl s₀ hs₀).2⟩
  · exact Or.inr ⟨rfl, by rw [isTimelikeVec_iff, (hcomp.1.2 s₀ hs₀).2]; norm_num,
      (hswap.2 rfl s₀ hs₀).2⟩

/-- Converse remark for straight lines in $\mathbb{D}_1^2$: if an arc-length parametrized `C^2`
curve has straight real part `α(s) = p + s • v`, then `β(s) = q + f(s) • w` for a unit-orthogonal
vector `w` and `C^2` function `f`, and `γ'' = 0` on `I` if and only if `f'' = 0` on `I`. -/
theorem remark_stra_converse_iff {δ : ℝ} {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (harc : IsDualLorentzArcLengthOn δ γ I) (hγ2 : ∀ s ∈ I, ContDiffAt ℝ 2 γ s)
    {p v : Fin 2 → ℝ} (hα_line : ∀ s ∈ I, (dualVecReal ∘ γ) s = p + s • v) :
    ∃ (q w : Fin 2 → ℝ) (f : ℝ → ℝ),
      lorentzInner v w = 0 ∧ lorentzInner w w = -δ ∧
        (∀ s ∈ I, ContDiffAt ℝ 2 f s ∧ (dualVecDual ∘ γ) s = q + f s • w) ∧
        ((∀ s ∈ I, deriv (deriv γ) s = 0) ↔ ∀ s ∈ I, deriv (deriv f) s = 0) := by
  let α := dualVecReal ∘ γ
  let β := dualVecDual ∘ γ
  have hcomp := (isDualLorentzArcLengthOn_iff_components δ γ I).mp harc
  have hα_der : ∀ s ∈ I, HasDerivAt α v s := fun s hs ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ p + r • v) v s := by
      rw [hasDerivAt_pi]; intro i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        ((hasDerivAt_id s).mul_const (v i)).const_add (p i)
    exact hlin.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds hs) hα_line)
  obtain ⟨s₀, hs₀⟩ := hI_ne
  have hvv : lorentzInner v v = δ := by
    have h1 := (hcomp.1.2 s₀ hs₀).2; rwa [(hα_der s₀ hs₀).deriv] at h1
  let w : Fin 2 → ℝ := lorentzOrthoUnit v
  have hvw : lorentzInner v w = 0 := lorentzInner_self_lorentzOrthoUnit v
  have hww : lorentzInner w w = -δ := by rw [lorentzInner_lorentzOrthoUnit, hvv]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0, lorentzInner_zero_left] at hww; rcases harc.1 with rfl | rfl <;> norm_num at hww
  let q : Fin 2 → ℝ := β s₀
  let f : ℝ → ℝ := fun s ↦ -δ * lorentzInner (β s - q) w
  have hf_cd2 : ∀ s ∈ I, ContDiffAt ℝ 2 f s := fun s hs ↦ by
    have hβ2 : ContDiffAt ℝ 2 (fun r ↦ β r - q) s :=
      (contDiffAt_dualVec_iff.mp (hγ2 s hs)).2.sub contDiffAt_const
    exact contDiffAt_const.mul (((contDiffAt_pi.mp hβ2 0).mul contDiffAt_const).sub
      ((contDiffAt_pi.mp hβ2 1).mul contDiffAt_const))
  have hf_der : ∀ s ∈ I, HasDerivAt f (-δ * lorentzInner (deriv β s) w) s := fun s hs ↦ by
    have hdβ := ((hcomp.2 s hs).1.differentiableAt one_ne_zero).hasDerivAt
    have hlin := hasDerivAt_lorentzInner (hdβ.sub_const q) (hasDerivAt_const s w)
    rw [lorentzInner_zero_right, add_zero] at hlin
    exact hlin.const_mul (-δ)
  have hβ_eq : ∀ s ∈ I, β s = q + f s • w := fun s hs ↦ by
    have hdiff : ∀ t ∈ I, HasDerivAt (fun r ↦ β r - (q + f r • w)) 0 t := fun t ht ↦ by
      have hdβ := ((hcomp.2 t ht).1.differentiableAt one_ne_zero).hasDerivAt
      have hdw : HasDerivAt (fun r ↦ q + f r • w) ((-δ * lorentzInner (deriv β t) w) • w) t := by
        rw [hasDerivAt_pi]; intro i
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          ((hf_der t ht).mul_const (w i)).const_add (q i)
      refine (hdβ.sub hdw).congr_deriv ?_
      rw [sub_eq_zero]
      have hexp := lorentz_orthonormal_expansion harc.1 hvv hww hvw (deriv β t)
      have hvβ : lorentzInner (deriv β t) v = 0 := by
        rw [lorentzInner_comm, ← (hα_der t ht).deriv]; exact (hcomp.2 t ht).2
      rwa [hvβ, mul_zero, zero_smul, zero_add] at hexp
    have hconst := eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv hdiff hs hs₀
    simp only [f, q, sub_self, lorentzInner_zero_left, mul_zero, zero_smul, add_zero] at hconst
    exact sub_eq_zero.mp hconst
  have hβ_d2 : ∀ s ∈ I, deriv (deriv β) s = deriv (deriv f) s • w := fun s hs ↦ by
    have hev1 : deriv β =ᶠ[𝓝 s] fun r ↦ deriv f r • w := by
      filter_upwards [hI_open.mem_nhds hs] with r hr
      have hdw : HasDerivAt (fun t ↦ q + f t • w) (deriv f r • w) r := by
        rw [hasDerivAt_pi]; intro i
        have hdf := ((hf_cd2 r hr).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt
          one_ne_zero |>.hasDerivAt
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          (hdf.mul_const (w i)).const_add (q i)
      exact (hdw.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds hr)
        fun t ht ↦ hβ_eq t ht)).deriv
    have hdf2 :=
      ((hf_cd2 s hs).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hdw2 : HasDerivAt (fun r ↦ deriv f r • w) (deriv (deriv f) s • w) s := by
      rw [hasDerivAt_pi]; intro i
      simpa [Pi.smul_apply, smul_eq_mul] using hdf2.hasDerivAt.mul_const (w i)
    exact hev1.deriv_eq.trans hdw2.deriv
  have hα_d2 : ∀ s ∈ I, deriv (deriv α) s = 0 := fun s hs ↦ by
    have hev : deriv α =ᶠ[𝓝 s] fun _ ↦ v :=
      Filter.eventually_of_mem (hI_open.mem_nhds hs) fun r hr ↦ (hα_der r hr).deriv
    exact hev.deriv_eq.trans (deriv_const s v)
  refine ⟨q, w, f, hvw, hww, fun s hs ↦ ⟨hf_cd2 s hs, hβ_eq s hs⟩,
    ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩⟩
  · have hβ0 : deriv (deriv β) s = 0 := by
      rw [(deriv_dualVec_comp_eq (hγ2 s hs)).2, h s hs]; rfl
    rw [hβ_d2 s hs, smul_eq_zero] at hβ0
    exact hβ0.resolve_right hw_ne
  · rw [← dualVecMk_real_dual (deriv (deriv γ) s), ← (deriv_dualVec_comp_eq (hγ2 s hs)).1,
      ← (deriv_dualVec_comp_eq (hγ2 s hs)).2, hα_d2 s hs, hβ_d2 s hs, h s hs, zero_smul]
    ext i <;> rfl

/-- Explicit counterexample to the converse of straight-line characterization:
`γ(s) = (s, 0) + ε (0, exp s)` is arc-length parametrized with straight real and dual traces
and `β' ≠ 0`, yet `γ''(0) ≠ 0`. -/
theorem remark_stra_counterexample :
    let γ : ℝ → Fin 2 → DualNumber ℝ := fun s ↦ dualVecMk ![s, 0] ![0, Real.exp s]
    IsDualLorentzArcLengthOn 1 γ univ ∧
      (∀ s : ℝ, ContDiffAt ℝ 2 γ s) ∧
      (∀ s : ℝ, (dualVecReal ∘ γ) s = 0 + s • ![1, 0]) ∧
      (∀ s : ℝ, (dualVecDual ∘ γ) s = 0 + Real.exp s • ![0, 1]) ∧
      (∀ s : ℝ, deriv (dualVecDual ∘ γ) s ≠ 0) ∧
      deriv (deriv γ) 0 ≠ 0 := by
  intro γ
  have hα_cd : ∀ s, ContDiffAt ℝ 2 (dualVecReal ∘ γ) s := fun s ↦
    contDiffAt_pi.mpr fun i ↦ by fin_cases i; exacts [contDiffAt_id, contDiffAt_const]
  have hβ_cd : ∀ s, ContDiffAt ℝ 2 (dualVecDual ∘ γ) s := fun s ↦
    contDiffAt_pi.mpr fun i ↦ by
      fin_cases i; exacts [contDiffAt_const, Real.contDiff_exp.contDiffAt]
  have hγ_cd : ∀ s, ContDiffAt ℝ 2 γ s := fun s ↦ contDiffAt_dualVec_iff.mpr ⟨hα_cd s, hβ_cd s⟩
  have hα_d : ∀ s, HasDerivAt (dualVecReal ∘ γ) ![1, 0] s := fun s ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i; exacts [hasDerivAt_id s, hasDerivAt_const s 0]
  have hβ_d : ∀ s, HasDerivAt (dualVecDual ∘ γ) ![0, Real.exp s] s := fun s ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i; exacts [hasDerivAt_const s 0, Real.hasDerivAt_exp s]
  refine ⟨(isDualLorentzArcLengthOn_iff_components 1 γ univ).mpr ⟨⟨Or.inl rfl, fun s _ ↦
      ⟨(hα_cd s).of_le (by norm_num), by rw [(hα_d s).deriv]; simp [lorentzInner_apply]⟩⟩,
    fun s _ ↦ ⟨(hβ_cd s).of_le (by norm_num), by
      rw [(hα_d s).deriv, (hβ_d s).deriv]; simp [lorentzInner_apply]⟩⟩,
    hγ_cd, fun s ↦ by ext i; fin_cases i <;> simp [γ],
    fun s ↦ by ext i; fin_cases i <;> simp [γ],
    fun s h0 ↦ (Real.exp_pos s).ne' (by simpa [(hβ_d s).deriv] using congrFun h0 1), ?_⟩
  intro h0
  have hβ2_eq : deriv (deriv (dualVecDual ∘ γ)) 0 = ![0, Real.exp 0] := by
    have hev : deriv (dualVecDual ∘ γ) = fun s ↦ ![0, Real.exp s] := funext fun s ↦ (hβ_d s).deriv
    rw [hev]
    have hd2 : HasDerivAt (fun s ↦ ![0, Real.exp s]) ![0, Real.exp 0] 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hasDerivAt_const 0 0
      · exact Real.hasDerivAt_exp 0
    exact hd2.deriv
  have hzero : deriv (deriv (dualVecDual ∘ γ)) 0 = 0 := by
    rw [(deriv_dualVec_comp_eq (hγ_cd 0)).2, h0]; rfl
  rw [hβ2_eq] at hzero
  exact (Real.exp_pos 0).ne' (by simpa using congrFun hzero 1)

/-! ### 5. Dual Frenet Apparatus, Remark on Non-Existent Square Roots, and Frenet Formulas -/

/-- Dual unit tangent vector `T_γ(s) = γ'(s)`. -/
noncomputable def dualTangent (γ : ℝ → Fin 2 → DualNumber ℝ) (s : ℝ) : Fin 2 → DualNumber ℝ :=
  deriv γ s

/-- Unfolding identity for `dualTangent`. -/
theorem dualTangent_def (γ : ℝ → Fin 2 → DualNumber ℝ) (s : ℝ) :
    dualTangent γ s = deriv γ s := by rfl

/-- Dual Lorentzian curvature `κ_γ(s) = √(-δ ⟨γ''(s), γ''(s)⟩)`. -/
noncomputable def dualLorentzCurvature (δ : ℝ) (γ : ℝ → Fin 2 → DualNumber ℝ) (s : ℝ) :
    DualNumber ℝ :=
  dualSqrt (inl (-δ) * dualMinkowski (deriv (deriv γ) s) (deriv (deriv γ) s))

/-- Unfolding identity for `dualLorentzCurvature`. -/
theorem dualLorentzCurvature_def (δ : ℝ) (γ : ℝ → Fin 2 → DualNumber ℝ) (s : ℝ) :
    dualLorentzCurvature δ γ s =
      dualSqrt (inl (-δ) * dualMinkowski (deriv (deriv γ) s) (deriv (deriv γ) s)) := by rfl

/-- Dual unit normal vector `N_γ(s) = κ_γ(s)⁻¹ • γ''(s)`. -/
noncomputable def dualLorentzNormal (δ : ℝ) (γ : ℝ → Fin 2 → DualNumber ℝ) (s : ℝ) :
    Fin 2 → DualNumber ℝ :=
  dualInv (dualLorentzCurvature δ γ s) • deriv (deriv γ) s

/-- Unfolding identity for `dualLorentzNormal`. -/
theorem dualLorentzNormal_def (δ : ℝ) (γ : ℝ → Fin 2 → DualNumber ℝ) (s : ℝ) :
    dualLorentzNormal δ γ s = dualInv (dualLorentzCurvature δ γ s) • deriv (deriv γ) s := by rfl

/-- Invariance of `dualLorentzCurvature` under `dualLorentzIso L`. -/
theorem dualLorentzCurvature_comp_dualLorentzIso (L : LorentzIso) (δ : ℝ)
    {γ : ℝ → Fin 2 → DualNumber ℝ} {s : ℝ} (hγ : ContDiffAt ℝ 2 γ s) :
    dualLorentzCurvature δ (dualLorentzIso L ∘ γ) s = dualLorentzCurvature δ γ s := by
  rw [dualLorentzCurvature_def, dualLorentzCurvature_def, dualLorentzIso_deriv_deriv_comp L hγ,
    dualMinkowski_linear_lorentzIso]

/-- Non-existence of square roots of nonzero pure dual numbers, together with the example
`γ(s) = (s, 0) + ε (0, s²)` where `α'' = 0`, `γ'' ≠ 0`, and `⟨γ'', γ''⟩ = 0`. -/
theorem remark_lrcurv_no_dual_sqrt :
    (∀ c : ℝ, c ≠ 0 → ¬ ∃ z : DualNumber ℝ, z ^ 2 = inr c) ∧
      let γ : ℝ → Fin 2 → DualNumber ℝ := fun s ↦ dualVecMk ![s, 0] ![0, s ^ 2]
      IsDualLorentzArcLengthOn 1 γ univ ∧
        ∀ s : ℝ, deriv (deriv (dualVecReal ∘ γ)) s = 0 ∧ deriv (deriv γ) s ≠ 0 ∧
          dualMinkowski (deriv (deriv γ) s) (deriv (deriv γ) s) = 0 := by
  refine ⟨fun c hc ⟨z, hz⟩ ↦ ?_, ?_⟩
  · have hfst := congrArg TrivSqZeroExt.fst hz
    have hsnd := congrArg TrivSqZeroExt.snd hz
    simp only [sq, fst_mul, fst_inr, DualNumber.snd_mul, snd_inr] at hfst hsnd
    have hz0 : z.fst = 0 := mul_self_eq_zero.mp hfst
    rw [hz0, zero_mul, mul_zero, add_zero] at hsnd
    exact hc hsnd.symm
  · intro γ
    have hα_cd : ∀ s, ContDiffAt ℝ 2 (dualVecReal ∘ γ) s := fun s ↦
      contDiffAt_pi.mpr fun i ↦ by fin_cases i; exacts [contDiffAt_id, contDiffAt_const]
    have hβ_cd : ∀ s, ContDiffAt ℝ 2 (dualVecDual ∘ γ) s := fun s ↦
      contDiffAt_pi.mpr fun i ↦ by fin_cases i; exacts [contDiffAt_const, contDiffAt_id.pow 2]
    have hγ_cd : ∀ s, ContDiffAt ℝ 2 γ s := fun s ↦ contDiffAt_dualVec_iff.mpr ⟨hα_cd s, hβ_cd s⟩
    have hα_d : ∀ s, HasDerivAt (dualVecReal ∘ γ) ![1, 0] s := fun s ↦ by
      rw [hasDerivAt_pi]; intro i; fin_cases i; exacts [hasDerivAt_id s, hasDerivAt_const s 0]
    have hβ_d : ∀ s, HasDerivAt (dualVecDual ∘ γ) ![0, 2 * s] s := fun s ↦ by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hasDerivAt_const s 0
      · simpa [γ] using (hasDerivAt_pow 2 s)
    have hα_d2 : ∀ s, deriv (deriv (dualVecReal ∘ γ)) s = 0 := fun s ↦ by
      have hev : deriv (dualVecReal ∘ γ) = fun _ ↦ ![1, 0] := funext fun r ↦ (hα_d r).deriv
      rw [hev]; exact deriv_const s _
    have hβ_d2 : ∀ s, deriv (deriv (dualVecDual ∘ γ)) s = ![0, 2] := fun s ↦ by
      have hev : deriv (dualVecDual ∘ γ) = fun r ↦ ![0, 2 * r] := funext fun r ↦ (hβ_d r).deriv
      rw [hev]
      have hd2 : HasDerivAt (fun r ↦ ![0, 2 * r]) ![0, 2] s := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact hasDerivAt_const s 0
        · simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      exact hd2.deriv
    refine ⟨(isDualLorentzArcLengthOn_iff_components 1 γ univ).mpr ⟨⟨Or.inl rfl, fun s _ ↦
        ⟨(hα_cd s).of_le (by norm_num), by rw [(hα_d s).deriv]; simp [lorentzInner_apply]⟩⟩,
      fun s _ ↦ ⟨(hβ_cd s).of_le (by norm_num), by
        rw [(hα_d s).deriv, (hβ_d s).deriv]; simp [lorentzInner_apply]⟩⟩, fun s ↦ ?_⟩
    have hγ_d2 : deriv (deriv γ) s = dualVecMk 0 ![0, 2] := by
      rw [← dualVecMk_real_dual (deriv (deriv γ) s), ← (deriv_dualVec_comp_eq (hγ_cd s)).1,
        ← (deriv_dualVec_comp_eq (hγ_cd s)).2, hα_d2 s, hβ_d2 s]
    refine ⟨hα_d2 s, fun h0 ↦ ?_, ?_⟩
    · rw [hγ_d2] at h0
      have h2 := congrArg (fun v : Fin 2 → DualNumber ℝ ↦ (v 1).snd) h0
      simp at h2
    · rw [hγ_d2]
      ext
      · rw [fst_dualMinkowski, dualVecReal_dualVecMk, fst_zero]; simp
      · rw [snd_dualMinkowski, dualVecReal_dualVecMk, dualVecDual_dualVecMk, snd_zero]; simp

/-- Explicit formulas expressing the dual Frenet apparatus `(T_γ, N_γ, κ_γ)` in terms of the real
Frenet apparatus `(T_α, N_α, κ_α)` and the dual part `β`. -/
theorem prop_ltnk {δ : ℝ} {I : Set ℝ} (hI_open : IsOpen I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (harc : IsDualLorentzArcLengthOn δ γ I) {s : ℝ} (hs : s ∈ I)
    (hγ2 : ContDiffAt ℝ 2 γ s) (hα'' : deriv (deriv (dualVecReal ∘ γ)) s ≠ 0) :
    dualTangent γ s = dualVecMk (deriv (dualVecReal ∘ γ) s) (deriv (dualVecDual ∘ γ) s) ∧
      dualLorentzNormal δ γ s = dualVecMk (lorentzPrincipalNormal (dualVecReal ∘ γ) s)
        ((δ * lorentzInner (deriv (deriv (dualVecDual ∘ γ)) s) (deriv (dualVecReal ∘ γ) s) /
          lorentzPrincipalCurv (dualVecReal ∘ γ) s) • deriv (dualVecReal ∘ γ) s) ∧
      dualLorentzCurvature δ γ s = (lorentzPrincipalCurv (dualVecReal ∘ γ) s,
        -δ * lorentzInner (deriv (deriv (dualVecDual ∘ γ)) s)
          (lorentzPrincipalNormal (dualVecReal ∘ γ) s)) := by
  let α := dualVecReal ∘ γ
  let β := dualVecDual ∘ γ
  have hcomp := (isDualLorentzArcLengthOn_iff_components δ γ I).mp harc
  have hα2 := (contDiffAt_dualVec_iff.mp hγ2).1
  have hγ1 := (hγ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hd2 := deriv_dualVec_comp_eq hγ2
  have hκ_pos : 0 < lorentzPrincipalCurv α s :=
    lorentzPrincipalCurv_pos hI_open hcomp.1 hs hα2 hα''
  have hκ_ne : lorentzPrincipalCurv α s ≠ 0 := hκ_pos.ne'
  have hN_props := lorentzInner_lorentzPrincipalNormal hI_open hcomp.1 hs hα2 hα''
  have hα''_eq : deriv (deriv α) s = lorentzPrincipalCurv α s • lorentzPrincipalNormal α s := by
    rw [lorentzPrincipalNormal_def, smul_smul, mul_inv_cancel₀ hκ_ne, one_smul]
  have hα''_sq : lorentzInner (deriv (deriv α) s) (deriv (deriv α) s) =
      -δ * lorentzPrincipalCurv α s ^ 2 := by
    rw [hα''_eq, lorentzInner_smul_left, lorentzInner_smul_right, hN_props.1]; ring
  have hκ_eq : dualLorentzCurvature δ γ s =
      (lorentzPrincipalCurv α s, -δ * lorentzInner (deriv (deriv β) s)
        (lorentzPrincipalNormal α s)) := by
    rw [dualLorentzCurvature_def]
    have hfst_arg : (inl (-δ) * dualMinkowski (deriv (deriv γ) s) (deriv (deriv γ) s)).fst =
        lorentzPrincipalCurv α s ^ 2 := by
      rw [fst_mul, fst_inl, fst_dualMinkowski, ← hd2.1]
      change -δ * lorentzInner (deriv (deriv α) s) (deriv (deriv α) s) = _
      rw [hα''_sq]; rcases harc.1 with rfl | rfl <;> ring
    have hsnd_arg : (inl (-δ) * dualMinkowski (deriv (deriv γ) s) (deriv (deriv γ) s)).snd =
        2 * lorentzPrincipalCurv α s *
          (-δ * lorentzInner (deriv (deriv β) s) (lorentzPrincipalNormal α s)) := by
      rw [DualNumber.snd_mul, fst_inl, snd_inl, zero_mul, add_zero, snd_dualMinkowski,
        ← hd2.1, ← hd2.2]
      change -δ * (lorentzInner (deriv (deriv α) s) (deriv (deriv β) s) +
        lorentzInner (deriv (deriv β) s) (deriv (deriv α) s)) = _
      rw [hα''_eq, lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_comm
        (lorentzPrincipalNormal α s)]
      ring
    ext
    · rw [fst_dualSqrt, hfst_arg, Real.sqrt_sq hκ_pos.le]; rfl
    · rw [snd_dualSqrt, hfst_arg, hsnd_arg, Real.sqrt_sq hκ_pos.le]
      change _ = -δ * lorentzInner (deriv (deriv β) s) (lorentzPrincipalNormal α s)
      field_simp [hκ_ne]
  refine ⟨?_, ?_, hκ_eq⟩
  · rw [dualTangent_def, ← dualVecMk_real_dual (deriv γ s), ← deriv_dualVecReal hγ1,
      ← deriv_dualVecDual hγ1]
  · rw [dualLorentzNormal_def]
    have hexp := lorentz_orthonormal_expansion harc.1 (hcomp.1.2 s hs).2 hN_props.1 hN_props.2.1
      (deriv (deriv β) s)
    have hκ_fst : (dualLorentzCurvature δ γ s).fst = lorentzPrincipalCurv α s :=
      congrArg TrivSqZeroExt.fst hκ_eq
    have hκ_snd : (dualLorentzCurvature δ γ s).snd =
        -δ * lorentzInner (deriv (deriv β) s) (lorentzPrincipalNormal α s) :=
      congrArg TrivSqZeroExt.snd hκ_eq
    ext i
    · rw [Pi.smul_apply, smul_eq_mul, fst_mul, fst_dualInv, hκ_fst, lorentzPrincipalNormal_def]
      change (lorentzPrincipalCurv α s)⁻¹ * dualVecReal (deriv (deriv γ) s) i =
        (lorentzPrincipalCurv α s)⁻¹ * deriv (deriv α) s i
      rw [← hd2.1]
    · rw [Pi.smul_apply, smul_eq_mul, DualNumber.snd_mul, fst_dualInv, snd_dualInv, hκ_fst, hκ_snd]
      change (lorentzPrincipalCurv α s)⁻¹ * dualVecDual (deriv (deriv γ) s) i +
        (-(-δ * lorentzInner (deriv (deriv β) s) (lorentzPrincipalNormal α s)) /
          lorentzPrincipalCurv α s ^ 2) * dualVecReal (deriv (deriv γ) s) i =
        (δ * lorentzInner (deriv (deriv β) s) (deriv α s) / lorentzPrincipalCurv α s) * deriv α s i
      have hβ2i := congrFun hexp i
      have hα2i := congrFun hα''_eq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hβ2i hα2i
      rw [← hd2.1, ← hd2.2, hα2i, hβ2i]
      field_simp [hκ_ne]; ring

/-- Along an arc-length parametrized `C^3` curve with `α'' ≠ 0` on open `I`, the normal component
`f s = -δ ⟨β'(s), N_α(s)⟩` is `C^1` and satisfies `β' = f • N_α`,
`β'' = (f κ_α) • T_α + f' • N_α`, `N_γ = N_α + ε (f • T_α)`, and `κ_γ = (κ_α, f')`. -/
theorem dual_beta_normal_coeff_of_arcLength {δ : ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    {γ : ℝ → Fin 2 → DualNumber ℝ} (harc : IsDualLorentzArcLengthOn δ γ I)
    (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s)
    (hα'' : ∀ s ∈ I, deriv (deriv (dualVecReal ∘ γ)) s ≠ 0) :
    let α := dualVecReal ∘ γ
    let β := dualVecDual ∘ γ
    let f : ℝ → ℝ := fun s ↦ -δ * lorentzInner (deriv β s) (lorentzPrincipalNormal α s)
    (∀ s ∈ I, ContDiffAt ℝ 1 f s) ∧
      (∀ s ∈ I, deriv β s = f s • lorentzPrincipalNormal α s) ∧
      (∀ s ∈ I, deriv (deriv β) s =
        (f s * lorentzPrincipalCurv α s) • deriv α s + deriv f s • lorentzPrincipalNormal α s) ∧
      (∀ s ∈ I, dualLorentzNormal δ γ s = dualVecMk (lorentzPrincipalNormal α s)
        (f s • deriv α s)) ∧
      (∀ s ∈ I, dualLorentzCurvature δ γ s = (lorentzPrincipalCurv α s, deriv f s)) := by
  intro α β f
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hcomp := (isDualLorentzArcLengthOn_iff_components δ γ I).mp harc
  have hα3 : ∀ s ∈ I, ContDiffAt ℝ 3 α s := fun s hs ↦ (contDiffAt_dualVec_iff.mp (hγ3 s hs)).1
  have hβ3 : ∀ s ∈ I, ContDiffAt ℝ 3 β s := fun s hs ↦ (contDiffAt_dualVec_iff.mp (hγ3 s hs)).2
  have hN_cd : ∀ s ∈ I, ContDiffAt ℝ 1 (lorentzPrincipalNormal α) s := fun s hs ↦ by
    have hd2 : ContDiffAt ℝ 1 (deriv (deriv α)) s :=
      ((hα3 s hs).derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)
    have hκ_pos := lorentzPrincipalCurv_pos hI_open hcomp.1 hs ((hα3 s hs).of_le h2le3) (hα'' s hs)
    have hsign : ContDiffAt ℝ 1
        (fun r ↦ -δ * lorentzInner (deriv (deriv α) r) (deriv (deriv α) r)) s :=
      contDiffAt_const.mul (((contDiffAt_pi.mp hd2 0).mul (contDiffAt_pi.mp hd2 0)).sub
        ((contDiffAt_pi.mp hd2 1).mul (contDiffAt_pi.mp hd2 1)))
    have hsq_eq : ∀ r ∈ I, |lorentzInner (deriv (deriv α) r) (deriv (deriv α) r)| =
        -δ * lorentzInner (deriv (deriv α) r) (deriv (deriv α) r) := fun r hr ↦ by
      have hNp := lorentzInner_lorentzPrincipalNormal hI_open hcomp.1 hr ((hα3 r hr).of_le h2le3)
        (hα'' r hr)
      have hκp := lorentzPrincipalCurv_pos hI_open hcomp.1 hr ((hα3 r hr).of_le h2le3) (hα'' r hr)
      have hae : deriv (deriv α) r = lorentzPrincipalCurv α r • lorentzPrincipalNormal α r := by
        rw [lorentzPrincipalNormal_def, smul_smul, mul_inv_cancel₀ hκp.ne', one_smul]
      have hraw : lorentzInner (deriv (deriv α) r) (deriv (deriv α) r) =
          -δ * lorentzPrincipalCurv α r ^ 2 := by
        rw [hae, lorentzInner_smul_left, lorentzInner_smul_right, hNp.1]; ring
      rw [hraw]; rcases harc.1 with rfl | rfl
      · rw [show -(1 : ℝ) * lorentzPrincipalCurv α r ^ 2 = -(lorentzPrincipalCurv α r ^ 2) by ring,
          abs_neg, abs_of_nonneg (sq_nonneg _)]; ring
      · rw [show -(-1 : ℝ) * lorentzPrincipalCurv α r ^ 2 = lorentzPrincipalCurv α r ^ 2 by ring,
          abs_of_nonneg (sq_nonneg _)]; ring
    have hκ_cd : ContDiffAt ℝ 1 (lorentzPrincipalCurv α) s := by
      have hpos_val : -δ * lorentzInner (deriv (deriv α) s) (deriv (deriv α) s) ≠ 0 := by
        rw [← hsq_eq s hs]; exact (Real.sqrt_pos.mp hκ_pos).ne'
      refine (hsign.sqrt hpos_val).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI_open.mem_nhds hs) fun r hr ↦ ?_)
      rw [lorentzPrincipalCurv_def, hsq_eq r hr]
    exact (hκ_cd.inv hκ_pos.ne').smul hd2
  have hf_cd : ∀ s ∈ I, ContDiffAt ℝ 1 f s := fun s hs ↦ by
    have hβ1 : ContDiffAt ℝ 1 (deriv β) s :=
      ((hβ3 s hs).of_le h2le3).derivWithin (m := 1) (by norm_num)
    exact contDiffAt_const.mul (((contDiffAt_pi.mp hβ1 0).mul (contDiffAt_pi.mp (hN_cd s hs) 0)).sub
      ((contDiffAt_pi.mp hβ1 1).mul (contDiffAt_pi.mp (hN_cd s hs) 1)))
  have hβ'_eq : ∀ s ∈ I, deriv β s = f s • lorentzPrincipalNormal α s := fun s hs ↦ by
    have hNp := lorentzInner_lorentzPrincipalNormal hI_open hcomp.1 hs ((hα3 s hs).of_le h2le3)
      (hα'' s hs)
    have hexp := lorentz_orthonormal_expansion harc.1 (hcomp.1.2 s hs).2 hNp.1 hNp.2.1 (deriv β s)
    have horth : lorentzInner (deriv β s) (deriv α s) = 0 :=
      (lorentzInner_comm _ _).trans (hcomp.2 s hs).2
    rwa [horth, mul_zero, zero_smul, zero_add] at hexp
  have hβ''_eq : ∀ s ∈ I, deriv (deriv β) s =
      (f s * lorentzPrincipalCurv α s) • deriv α s +
        deriv f s • lorentzPrincipalNormal α s := fun s hs ↦ by
    have hf_d := ((hf_cd s hs).differentiableAt one_ne_zero).hasDerivAt
    have hN_d := (lorentz_principal_frenet_hasDerivAt hI_open hcomp.1 hα3 hα'' hs).2
    have hprod : HasDerivAt (fun r ↦ f r • lorentzPrincipalNormal α r)
        (f s • (lorentzPrincipalCurv α s • deriv α s) +
          deriv f s • lorentzPrincipalNormal α s) s := hf_d.smul hN_d
    have hd_eq := (hprod.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds hs)
      hβ'_eq)).deriv
    rw [hd_eq, smul_smul]
  refine ⟨hf_cd, hβ'_eq, hβ''_eq, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hltnk := prop_ltnk hI_open harc hs ((hγ3 s hs).of_le h2le3) (hα'' s hs)
    have hNp := lorentzInner_lorentzPrincipalNormal hI_open hcomp.1 hs ((hα3 s hs).of_le h2le3)
      (hα'' s hs)
    have hκ_ne := (lorentzPrincipalCurv_pos hI_open hcomp.1 hs ((hα3 s hs).of_le h2le3)
      (hα'' s hs)).ne'
    rw [hltnk.2.1, hβ''_eq s hs, lorentzInner_add_left, lorentzInner_smul_left,
      lorentzInner_smul_left, (hcomp.1.2 s hs).2, lorentzInner_comm (lorentzPrincipalNormal α s),
      hNp.2.1, mul_zero, add_zero]
    congr 1; congr 1
    rcases harc.1 with rfl | rfl <;> (field_simp [hκ_ne]; rfl)
  · have hltnk := prop_ltnk hI_open harc hs ((hγ3 s hs).of_le h2le3) (hα'' s hs)
    have hNp := lorentzInner_lorentzPrincipalNormal hI_open hcomp.1 hs ((hα3 s hs).of_le h2le3)
      (hα'' s hs)
    rw [hltnk.2.2, hβ''_eq s hs, lorentzInner_add_left, lorentzInner_smul_left,
      lorentzInner_smul_left, hNp.2.1, hNp.1, mul_zero, zero_add]
    ext
    · rfl
    · change -δ * (deriv f s * -δ) = deriv f s
      rcases harc.1 with rfl | rfl <;> ring

/-- **Dual Lorentzian Frenet formulas** (`⟨N_γ, N_γ⟩ = -δ`, `T'_γ = κ_γ • N_γ`,
`N'_γ = κ_γ • T_γ`) for a `C^3` arc-length parametrized curve with `α'' ≠ 0` on open `I`. -/
theorem dual_lorentz_frenet {δ : ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    {γ : ℝ → Fin 2 → DualNumber ℝ} (harc : IsDualLorentzArcLengthOn δ γ I)
    (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s)
    (hα'' : ∀ s ∈ I, deriv (deriv (dualVecReal ∘ γ)) s ≠ 0) {s : ℝ} (hs : s ∈ I) :
    dualMinkowski (dualLorentzNormal δ γ s) (dualLorentzNormal δ γ s) = inl (-δ) ∧
      HasDerivAt (dualTangent γ) (dualLorentzCurvature δ γ s • dualLorentzNormal δ γ s) s ∧
      HasDerivAt (dualLorentzNormal δ γ) (dualLorentzCurvature δ γ s • dualTangent γ s) s := by
  let α := dualVecReal ∘ γ
  let β := dualVecDual ∘ γ
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hcomp := (isDualLorentzArcLengthOn_iff_components δ γ I).mp harc
  have hα3 : ∀ r ∈ I, ContDiffAt ℝ 3 α r := fun r hr ↦ (contDiffAt_dualVec_iff.mp (hγ3 r hr)).1
  obtain ⟨hf_cd, hβ'_eq, hβ''_eq, hN_eq, hκ_eq⟩ :=
    dual_beta_normal_coeff_of_arcLength hI_open harc hγ3 hα''
  let f : ℝ → ℝ := fun r ↦ -δ * lorentzInner (deriv β r) (lorentzPrincipalNormal α r)
  have hNp := lorentzInner_lorentzPrincipalNormal hI_open hcomp.1 hs ((hα3 s hs).of_le h2le3)
    (hα'' s hs)
  have hfr := lorentz_principal_frenet_hasDerivAt hI_open hcomp.1 hα3 hα'' hs
  have hf_d := ((hf_cd s hs).differentiableAt one_ne_zero).hasDerivAt
  refine ⟨?_, ?_, ?_⟩
  · rw [hN_eq s hs]
    ext
    · rw [fst_dualMinkowski, dualVecReal_dualVecMk, fst_inl]; exact hNp.1
    · rw [snd_dualMinkowski, dualVecReal_dualVecMk, dualVecDual_dualVecMk, snd_inl]
      change lorentzInner (lorentzPrincipalNormal α s) (f s • deriv α s) +
        lorentzInner (f s • deriv α s) (lorentzPrincipalNormal α s) = 0
      rw [lorentzInner_smul_right, lorentzInner_smul_left, lorentzInner_comm
        (lorentzPrincipalNormal α s), hNp.2.1]; ring
  · have hT_ev : dualTangent γ =ᶠ[𝓝 s] fun r ↦ dualVecMk (deriv α r) (deriv β r) :=
      Filter.eventually_of_mem (hI_open.mem_nhds hs) fun r hr ↦
        (prop_ltnk hI_open harc hr ((hγ3 r hr).of_le h2le3) (hα'' r hr)).1
    have hβ_d2 : HasDerivAt (deriv β) (deriv (deriv β) s) s :=
      (((contDiffAt_dualVec_iff.mp (hγ3 s hs)).2.of_le h2le3).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero |>.hasDerivAt
    have hT_hd : HasDerivAt (fun r ↦ dualVecMk (deriv α r) (deriv β r))
        (dualVecMk (lorentzPrincipalCurv α s • lorentzPrincipalNormal α s) (deriv (deriv β) s)) s :=
      hasDerivAt_dualVec_iff.mpr ⟨hfr.1, hβ_d2⟩
    refine (hT_hd.congr_of_eventuallyEq hT_ev).congr_deriv ?_
    have hκ_fst : (dualLorentzCurvature δ γ s).fst = lorentzPrincipalCurv α s :=
      congrArg TrivSqZeroExt.fst (hκ_eq s hs)
    have hκ_snd : (dualLorentzCurvature δ γ s).snd = deriv f s :=
      congrArg TrivSqZeroExt.snd (hκ_eq s hs)
    have hN_fst : ∀ i, (dualLorentzNormal δ γ s i).fst = lorentzPrincipalNormal α s i := fun i ↦
      congrArg (fun v ↦ (v i).fst) (hN_eq s hs)
    have hN_snd : ∀ i, (dualLorentzNormal δ γ s i).snd = f s * deriv α s i := fun i ↦
      congrArg (fun v ↦ (v i).snd) (hN_eq s hs)
    ext i
    · rw [Pi.smul_apply, smul_eq_mul, fst_mul, hκ_fst, hN_fst i]; rfl
    · rw [Pi.smul_apply, smul_eq_mul, DualNumber.snd_mul, hκ_fst, hκ_snd, hN_fst i, hN_snd i]
      have hβ2i : (deriv (deriv β) s) i =
          f s * lorentzPrincipalCurv α s * deriv α s i +
            deriv f s * lorentzPrincipalNormal α s i := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hβ''_eq s hs) i
      change deriv (deriv β) s i = _
      rw [hβ2i]; ring
  · have hN_ev : dualLorentzNormal δ γ =ᶠ[𝓝 s] fun r ↦
        dualVecMk (lorentzPrincipalNormal α r) (f r • deriv α r) :=
      Filter.eventually_of_mem (hI_open.mem_nhds hs) hN_eq
    have hN_hd : HasDerivAt (fun r ↦ dualVecMk (lorentzPrincipalNormal α r) (f r • deriv α r))
        (dualVecMk (lorentzPrincipalCurv α s • deriv α s)
          (f s • (lorentzPrincipalCurv α s • lorentzPrincipalNormal α s) +
            deriv f s • deriv α s)) s :=
      hasDerivAt_dualVec_iff.mpr ⟨hfr.2, hf_d.smul hfr.1⟩
    refine (hN_hd.congr_of_eventuallyEq hN_ev).congr_deriv ?_
    have hT_s := (prop_ltnk hI_open harc hs ((hγ3 s hs).of_le h2le3) (hα'' s hs)).1
    have hκ_fst : (dualLorentzCurvature δ γ s).fst = lorentzPrincipalCurv α s :=
      congrArg TrivSqZeroExt.fst (hκ_eq s hs)
    have hκ_snd : (dualLorentzCurvature δ γ s).snd = deriv f s :=
      congrArg TrivSqZeroExt.snd (hκ_eq s hs)
    have hT_fst : ∀ i, (dualTangent γ s i).fst = deriv α s i := fun i ↦
      congrArg (fun v ↦ (v i).fst) hT_s
    have hT_snd : ∀ i, (dualTangent γ s i).snd = f s * lorentzPrincipalNormal α s i := fun i ↦ by
      have h1 : (dualTangent γ s i).snd = deriv β s i := congrArg (fun v ↦ (v i).snd) hT_s
      have h2 := congrFun (hβ'_eq s hs) i
      simpa only [Pi.smul_apply, smul_eq_mul] using h1.trans h2
    ext i
    · rw [Pi.smul_apply, smul_eq_mul, fst_mul, hκ_fst, hT_fst i]; rfl
    · rw [Pi.smul_apply, smul_eq_mul, DualNumber.snd_mul, hκ_fst, hκ_snd, hT_fst i, hT_snd i]
      change f s * (lorentzPrincipalCurv α s * lorentzPrincipalNormal α s i) +
        deriv f s * deriv α s i = _
      ring

/-- Characterization of purely real dual curvature: `(κ_γ s).snd = 0` (equivalently
`κ_γ s = inl (κ_α s)`) if and only if `⟨β'' s, N_α s⟩ = 0`. -/
theorem dualLorentzCurvature_pure_real_iff {δ : ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    {γ : ℝ → Fin 2 → DualNumber ℝ} (harc : IsDualLorentzArcLengthOn δ γ I) {s : ℝ} (hs : s ∈ I)
    (hγ2 : ContDiffAt ℝ 2 γ s) (hα'' : deriv (deriv (dualVecReal ∘ γ)) s ≠ 0) :
    (dualLorentzCurvature δ γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ↔
      lorentzInner (deriv (deriv (dualVecDual ∘ γ)) s)
        (lorentzPrincipalNormal (dualVecReal ∘ γ) s) = 0) ∧
    ((dualLorentzCurvature δ γ s).snd = 0 ↔
      lorentzInner (deriv (deriv (dualVecDual ∘ γ)) s)
        (lorentzPrincipalNormal (dualVecReal ∘ γ) s) = 0) := by
  have hk := (prop_ltnk hI_open harc hs hγ2 hα'').2.2
  have hδne : -δ ≠ 0 := by rcases harc.1 with rfl | rfl <;> norm_num
  have hsnd : (dualLorentzCurvature δ γ s).snd = 0 ↔
      lorentzInner (deriv (deriv (dualVecDual ∘ γ)) s)
        (lorentzPrincipalNormal (dualVecReal ∘ γ) s) = 0 := by
    rw [hk]; change -δ * _ = 0 ↔ _; exact mul_eq_zero.trans (or_iff_right hδne)
  refine ⟨⟨fun h ↦ hsnd.mp (by rw [h, snd_inl]), fun h ↦ ?_⟩, hsnd⟩
  rw [hk, show -δ * lorentzInner (deriv (deriv (dualVecDual ∘ γ)) s)
    (lorentzPrincipalNormal (dualVecReal ∘ γ) s) = 0 by rw [h, mul_zero]]
  rfl

end Papers.arxiv_2512_01593
