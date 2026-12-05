/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Francesca Cavallini,
   Svetlana Dubinkina, Gabriel J. Lord, "Neural Field Equations with random data",
   arXiv:2505.16343, https://arxiv.org/abs/2505.16343. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HammersteinCollocation.Evolution
public import Papers.arxiv_2505_16343.KernelHypotheses
public import Papers.arxiv_2505_16343.SolutionBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.ODE.Gronwall

/-!
# Spatially-Projected Random Neural Field Problem (`sec:projProblem`)

Formalizes the spatial projection framework, operator estimates (`prop:kappaEst_Pn`), projected
Volterra operator (`eq:NRNFOp_Pn`), well-posedness, sharp bounds (`eq:UBound_Pn`,
`eq:UC0Bound_Pn`, `eq:UC1Bound_Pn`), and uniform bounds (`thm:existenceNF_Pn`) from Section 6 of
*Neural Field Equations with random data* (`arXiv:2505.16343`, `manuscript.tex:2534-2716` and
`2867-2974`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_16343.projC1`, `Papers.arxiv_2505_16343.projRandW`,
  `Papers.arxiv_2505_16343.κwn`, `Papers.arxiv_2505_16343.κgn`,
  `Papers.arxiv_2505_16343.κvn`.
* `Papers.arxiv_2505_16343.projVectorField`, `Papers.arxiv_2505_16343.projVolterraPhi`,
  `Papers.arxiv_2505_16343.IsNRNFProjPathSolution`,
  `Papers.arxiv_2505_16343.IsNRNFProjSolution`.
* `Papers.arxiv_2505_16343.projPicardIter`, `Papers.arxiv_2505_16343.nrnfProjSolC0`,
  `Papers.arxiv_2505_16343.nrnfProjSol`.
* `Papers.arxiv_2505_16343.solProjPointBound`, `Papers.arxiv_2505_16343.solProjC0Bound`,
  `Papers.arxiv_2505_16343.solProjC1Bound`,
  `Papers.arxiv_2505_16343.exists_unique_nrnfProjSolution`.
* `Papers.arxiv_2505_16343.unifPointBound`, `Papers.arxiv_2505_16343.unifC0Bound`,
  `Papers.arxiv_2505_16343.unifC1Bound`,
  `Papers.arxiv_2505_16343.exists_uniform_bounds_nrnfProjSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_16343

universe u

/-! ### Section 1: Spatial Projectors and Lifting to `C¹([0, T], X)` -/

section SpatialProjectorAPI

/-- Every nonzero idempotent bounded linear operator `P` satisfies `1 ≤ ‖P‖`. -/
theorem one_le_norm_of_comp_self_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E →L[ℝ] E} (hP_idem : P.comp P = P) (hP_ne : P ≠ 0) : 1 ≤ ‖P‖ := by
  obtain ⟨x, hx⟩ := not_forall.mp fun h ↦ hP_ne (ContinuousLinearMap.ext h)
  have hle : ‖P x‖ ≤ ‖P‖ * ‖P x‖ := by
    calc ‖P x‖ = ‖(P.comp P) x‖ := by rw [hP_idem]
      _ ≤ ‖P‖ * ‖P x‖ := P.le_opNorm (P x)
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) (norm_pos_iff.mpr hx)

theorem norm_compLeftContinuous_le {T : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Y →L[ℝ] Y) (u : C(Set.Icc (0 : ℝ) T, Y)) :
    ‖P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u‖ ≤ ‖P‖ * ‖u‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg P) (norm_nonneg u))).mpr fun t ↦ ?_
  change ‖P (u t)‖ ≤ ‖P‖ * ‖u‖
  exact (P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) (norm_nonneg P))

private def projC1Fun {T : ℝ} (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Y →L[ℝ] Y) (u : ContDiffOneIcc T hT Y) : ContDiffOneIcc T hT Y where
  toFun := P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.toFun
  derivFun := P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.derivFun
  hasDerivWithinAt t ht := P.hasFDerivAt.comp_hasDerivWithinAt t (u.hasDerivWithinAt t ht)

/-- Continuous linear lift of `P : Y →L[ℝ] Y` to `C¹([0, T], Y) →L[ℝ] C¹([0, T], Y)` acting by
post-composition `(u, u') ↦ (P ∘ u, P ∘ u')`. -/
def projC1 {T : ℝ} (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Y →L[ℝ] Y) : ContDiffOneIcc T hT Y →L[ℝ] ContDiffOneIcc T hT Y :=
  LinearMap.mkContinuous
    { toFun := projC1Fun hT P
      map_add' := fun u₁ u₂ ↦ by ext t; exact map_add P (u₁ t) (u₂ t)
      map_smul' := fun r u ↦ by ext t; exact map_smul P r (u t) }
    ‖P‖ fun u ↦ by
      rw [ContDiffOneIcc.norm_eq, ContDiffOneIcc.norm_eq]
      change ‖P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.toFun‖ +
          ‖P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.derivFun‖ ≤
        ‖P‖ * (‖u.toFun‖ + ‖u.derivFun‖)
      linarith [norm_compLeftContinuous_le P u.toFun, norm_compLeftContinuous_le P u.derivFun]

section ProjC1API

variable {T : ℝ} (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem projC1_def (P : Y →L[ℝ] Y) (u : ContDiffOneIcc T hT Y) (t : Set.Icc (0 : ℝ) T) :
    projC1 hT P u t = P (u t) := by dsimp [projC1, projC1Fun]; rfl
@[simp] theorem projC1_apply (P : Y →L[ℝ] Y) (u : ContDiffOneIcc T hT Y) (t : Set.Icc (0 : ℝ) T) :
    projC1 hT P u t = P (u t) := projC1_def hT P u t
@[simp] theorem toFun_projC1 (P : Y →L[ℝ] Y) (u : ContDiffOneIcc T hT Y) :
    (projC1 hT P u).toFun = P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.toFun := by
  dsimp [projC1, projC1Fun]
@[simp] theorem derivFun_projC1 (P : Y →L[ℝ] Y) (u : ContDiffOneIcc T hT Y) :
    (projC1 hT P u).derivFun = P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.derivFun := by
  dsimp [projC1, projC1Fun]
theorem norm_projC1_le (P : Y →L[ℝ] Y) : ‖projC1 (T := T) hT P‖ ≤ ‖P‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg P) _
theorem projC1_comp_self {P : Y →L[ℝ] Y} (hP : P.comp P = P) :
    (projC1 (T := T) hT P).comp (projC1 hT P) = projC1 hT P := by
  ext u t; change P (P (u t)) = P (u t); exact DFunLike.congr_fun hP (u t)

end ProjC1API

end SpatialProjectorAPI

/-! ### Section 2: Projected Random Operators and `prop:kappaEst_Pn` -/

section ProjectedKappa

/-- Spatially projected random integral operator `P_n W(ω_w) = P_n ∘ H(w(ω_w))` (`eq:PnWDef`). -/
def projRandW {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D] (c : PhaseChoice)
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {Ωw : Type*}
    (w : Ωw → KernelSpace D c) (ω : Ωw) : PhaseSpace D c →L[ℝ] PhaseSpace D c :=
  P.comp (randW D c w ω)
theorem projRandW_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (c : PhaseChoice) (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {Ωw : Type*}
    (w : Ωw → KernelSpace D c) (ω : Ωw) :
    projRandW D c P w ω = P.comp (randW D c w ω) := by dsimp [projRandW]
@[simp] theorem projRandW_apply {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (c : PhaseChoice) (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {Ωw : Type*}
    (w : Ωw → KernelSpace D c) (ω : Ωw) (x : PhaseSpace D c) :
    projRandW D c P w ω x = P (randW D c w ω x) := by dsimp [projRandW]

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ} {c : PhaseChoice}

section KappaDefs

variable (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)

/-- Projected kernel operator norm `κ_{w,n}(ω_w) = ‖P_n W(ω_w)‖_{BL(X)}` (`prop:kappaEst_Pn`). -/
def κwn {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) : ℝ := ‖P.comp (randW D c w ω)‖
theorem κwn_def {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) :
    κwn P w ω = ‖P.comp (randW D c w ω)‖ := by dsimp [κwn]
theorem nonneg_κwn {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) : 0 ≤ κwn P w ω :=
  norm_nonneg _

/-- Projected forcing norm `κ_{g,n}(ω_g) = ‖P_n g(·, ω_g)‖_{C⁰(J, X)}` (`prop:kappaEst_Pn`). -/
def κgn {Ωg : Type*} (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : Ωg) : ℝ :=
  ‖P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) (g ω)‖
theorem κgn_def {Ωg : Type*} (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : Ωg) :
    κgn P g ω = ‖P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) (g ω)‖ := by dsimp [κgn]
theorem nonneg_κgn {Ωg : Type*} (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : Ωg) :
    0 ≤ κgn P g ω := norm_nonneg _

/-- Projected initial-condition norm `κ_{v,n}(ω_v) = ‖P_n v(ω_v)‖_X` (`prop:kappaEst_Pn`). -/
def κvn {Ωv : Type*} (v : Ωv → PhaseSpace D c) (ω : Ωv) : ℝ := ‖P (v ω)‖
theorem κvn_def {Ωv : Type*} (v : Ωv → PhaseSpace D c) (ω : Ωv) : κvn P v ω = ‖P (v ω)‖ := by
  dsimp [κvn]
theorem nonneg_κvn {Ωv : Type*} (v : Ωv → PhaseSpace D c) (ω : Ωv) : 0 ≤ κvn P v ω :=
  norm_nonneg _

theorem norm_projRandW_le_κwn {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) :
    ‖projRandW D c P w ω‖ = κwn P w ω := by rw [projRandW_def, κwn_def]
theorem norm_proj_g_apply_le {Ωg : Type*} (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : Ωg) (t : Set.Icc (0 : ℝ) T) : ‖P (g ω t)‖ ≤ κgn P g ω :=
  (P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) (g ω)).norm_coe_le_norm t

/-- `prop:kappaEst_Pn`: `κ_{w,n}(ω_w) ≤ ‖P_n‖ κ_w(ω_w)`. -/
theorem κwn_le_mul_κw {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) :
    κwn P w ω ≤ ‖P‖ * κw w ω :=
  (P.opNorm_comp_le (randW D c w ω)).trans
    (mul_le_mul_of_nonneg_left (norm_randW_le c w ω) (norm_nonneg P))
/-- `prop:kappaEst_Pn`: `κ_{g,n}(ω_g) ≤ ‖P_n‖ κ_g(ω_g)`. -/
theorem κgn_le_mul_κg {Ωg : Type*} (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : Ωg) :
    κgn P g ω ≤ ‖P‖ * κg g ω := norm_compLeftContinuous_le P (g ω)
/-- `prop:kappaEst_Pn`: `κ_{v,n}(ω_v) ≤ ‖P_n‖ κ_v(ω_v)`. -/
theorem κvn_le_mul_κv {Ωv : Type*} (v : Ωv → PhaseSpace D c) (ω : Ωv) :
    κvn P v ω ≤ ‖P‖ * κv v ω := P.le_opNorm (v ω)

end KappaDefs

/-- Strong `μ_w`-measurability of `P_n W`. -/
theorem aestronglyMeasurable_projRandW (c : PhaseChoice) {Ωw : Type*} [MeasurableSpace Ωw]
    (μw : Measure Ωw) (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)
    {w : Ωw → KernelSpace D c} (hw : IsStrongRandomVariable μw w) :
    IsStrongRandomVariable μw (projRandW D c P w) :=
  ((ContinuousLinearMap.compL ℝ (PhaseSpace D c) (PhaseSpace D c)
    (PhaseSpace D c) P).continuous).comp_aestronglyMeasurable (aestronglyMeasurable_randW c μw hw)
/-- `prop:kappaEst_Pn`: `κ_{w,n}` is strongly `μ_w`-measurable. -/
theorem aestronglyMeasurable_κwn {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {w : Ωw → KernelSpace D c}
    (hw : IsStrongRandomVariable μw w) : IsStrongRandomVariable μw (κwn P w) :=
  continuous_norm.comp_aestronglyMeasurable (aestronglyMeasurable_projRandW c μw P hw)
/-- `prop:kappaEst_Pn`: `κ_{g,n}` is strongly `μ_g`-measurable. -/
theorem aestronglyMeasurable_κgn {Ωg : Type*} [MeasurableSpace Ωg] (μg : Measure Ωg)
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    (hg : IsStrongRandomVariable μg g) : IsStrongRandomVariable μg (κgn P g) :=
  (continuous_norm.comp
    (P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)).continuous).comp_aestronglyMeasurable hg
/-- `prop:kappaEst_Pn`: `κ_{v,n}` is strongly `μ_v`-measurable. -/
theorem aestronglyMeasurable_κvn {Ωv : Type*} [MeasurableSpace Ωv] (μv : Measure Ωv)
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {v : Ωv → PhaseSpace D c}
    (hv : IsStrongRandomVariable μv v) : IsStrongRandomVariable μv (κvn P v) :=
  (continuous_norm.comp P.continuous).comp_aestronglyMeasurable hv

/-- `prop:kappaEst_Pn`: `κ_{w,n} ≤ ‖P_n‖ κ_w` `μ_w`-almost surely. -/
theorem ae_κwn_le_mul_κw {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) (w : Ωw → KernelSpace D c) :
    ∀ᵐ ω ∂μw, κwn P w ω ≤ ‖P‖ * κw w ω := .of_forall (κwn_le_mul_κw P w)
/-- `prop:kappaEst_Pn`: `κ_{g,n} ≤ ‖P_n‖ κ_g` `μ_g`-almost surely. -/
theorem ae_κgn_le_mul_κg {Ωg : Type*} [MeasurableSpace Ωg] (μg : Measure Ωg)
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) :
    ∀ᵐ ω ∂μg, κgn P g ω ≤ ‖P‖ * κg g ω := .of_forall (κgn_le_mul_κg P g)
/-- `prop:kappaEst_Pn`: `κ_{v,n} ≤ ‖P_n‖ κ_v` `μ_v`-almost surely. -/
theorem ae_κvn_le_mul_κv {Ωv : Type*} [MeasurableSpace Ωv] (μv : Measure Ωv)
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) (v : Ωv → PhaseSpace D c) :
    ∀ᵐ ω ∂μv, κvn P v ω ≤ ‖P‖ * κv v ω := .of_forall (κvn_le_mul_κv P v)

end ProjectedKappa

/-! ### Section 3: Projected Vector Field, Volterra Operator, and `eq:NRNFOp_Pn` -/

section ProjectedVolterra

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
  {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}

section PathwiseVolterra

variable (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) (w : Ωw → KernelSpace D c)
  (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
  (v : Ωv → PhaseSpace D c)

/-- Projected random vector field `P_n N(t, u, ω)` (`eq:NRNFOp_Pn`). -/
def projVectorField (t : Set.Icc (0 : ℝ) T) (u : PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) : PhaseSpace D c :=
  P (randVectorField D mode c w f g t u ω)
theorem projVectorField_def (t : Set.Icc (0 : ℝ) T) (u : PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    projVectorField mode c P w f g t u ω = P (randVectorField D mode c w f g t u ω) := by
  dsimp [projVectorField]
theorem norm_projVectorField_sub_le (t : Set.Icc (0 : ℝ) T) (u₁ u₂ : PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ‖projVectorField mode c P w f g t u₁ ω - projVectorField mode c P w f g t u₂ ω‖ ≤
      (‖P‖ * κN D mode c w f ω) * ‖u₁ - u₂‖ := by
  rw [projVectorField_def, projVectorField_def, ← map_sub]
  exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    (norm_randVectorField_sub_le D mode c w f g t u₁ u₂ ω) (norm_nonneg P)).trans_eq
    (mul_assoc _ _ _).symm)
theorem norm_projVectorField_le (t : Set.Icc (0 : ℝ) T) (u : PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ‖projVectorField mode c P w f g t u ω‖ ≤ ‖P‖ * BN D mode c ‖u‖ w f g ω :=
  (P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_randVectorField_le D mode c w f g t u ω) (norm_nonneg P))

/-- Projected Volterra integral operator `φ_n(u, ω)(t) = P_n v(ω_v) + ∫₀ᵗ P_n N(s, u(s), ω) ds`
(`thm:existenceNF_Pn`). -/
def projVolterraPhi (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ContDiffOneIcc T hT (PhaseSpace D c) :=
  ContDiffOneIcc.integral (P (v (eventV mode ω)))
    (P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) (randVectorFieldTraj mode c w f g u ω))
theorem projVolterraPhi_def (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    projVolterraPhi hT mode c P w f g v u ω =
      ContDiffOneIcc.integral (P (v (eventV mode ω)))
        (P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) (randVectorFieldTraj mode c w f g u ω)) := by
  dsimp [projVolterraPhi]
theorem projVolterraPhi_apply (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (t : Set.Icc (0 : ℝ) T) :
    projVolterraPhi hT mode c P w f g v u ω t =
      P (v (eventV mode ω)) + ∫ s in (0 : ℝ)..t.1, projVectorField mode c P w f g
        (Set.projIcc 0 T hT.le s) (u (Set.projIcc 0 T hT.le s)) ω := by
  rw [projVolterraPhi_def, ContDiffOneIcc.integral_apply]; rfl
theorem derivFun_projVolterraPhi (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    (projVolterraPhi hT mode c P w f g v u ω).derivFun =
      P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) (randVectorFieldTraj mode c w f g u ω) := by
  rw [projVolterraPhi_def, ContDiffOneIcc.derivFun_integral]
@[simp] theorem derivFun_projVolterraPhi_apply (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (t : Set.Icc (0 : ℝ) T) :
    (projVolterraPhi hT mode c P w f g v u ω).derivFun t =
      projVectorField mode c P w f g t (u t) ω := by
  rw [derivFun_projVolterraPhi, projVectorField_def]; rfl
@[simp] theorem projVolterraPhi_zero (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    projVolterraPhi hT mode c P w f g v u ω ⟨0, left_mem_Icc.mpr hT.le⟩ =
      P (v (eventV mode ω)) := by
  rw [projVolterraPhi_apply, intervalIntegral.integral_same, add_zero]

/-- Commutation identity `φ_n(u, ω) = P_n ∘ φ(u, ω)` via
`ContinuousLinearMap.intervalIntegral_comp_comm`. -/
theorem projVolterraPhi_eq_projC1_volterraPhi (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    projVolterraPhi hT mode c P w f g v u ω =
      projC1 hT P (volterraPhi hT mode c w f g v u ω) := by
  ext t; rw [projVolterraPhi_apply, projC1_apply, volterraPhi_apply, map_add]; congr 1
  have hi : IntervalIntegrable (fun s ↦ randVectorField D mode c w f g
      (Set.projIcc 0 T hT.le s) (u (Set.projIcc 0 T hT.le s)) ω) volume 0 t.1 :=
    ((randVectorFieldTraj mode c w f g u ω).continuous.comp continuous_projIcc).intervalIntegrable
      0 t.1
  rw [← P.intervalIntegral_comp_comm hi]
  exact intervalIntegral.integral_congr fun s _ ↦ (projVectorField_def mode c P w f g _ _ ω).symm
theorem projVolterraPhi_apply_eq (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (t : Set.Icc (0 : ℝ) T) :
    projVolterraPhi hT mode c P w f g v u ω t = P (volterraPhi hT mode c w f g v u ω t) := by
  rw [projVolterraPhi_eq_projC1_volterraPhi, projC1_apply]
theorem projVolterraPhi_mem_range (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (t : Set.Icc (0 : ℝ) T) :
    projVolterraPhi hT mode c P w f g v u ω t ∈ Set.range P :=
  ⟨volterraPhi hT mode c w f g v u ω t, (projVolterraPhi_apply_eq hT mode c P w f g v u ω t).symm⟩
theorem norm_projVolterraPhi_sub_le (u₁ u₂ : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ‖projVolterraPhi hT mode c P w f g v u₁ ω - projVolterraPhi hT mode c P w f g v u₂ ω‖ ≤
      (1 + T) * (‖P‖ * κN D mode c w f ω) * ‖u₁ - u₂‖ := by
  rw [projVolterraPhi_eq_projC1_volterraPhi, projVolterraPhi_eq_projC1_volterraPhi, ← map_sub]
  calc ‖projC1 hT P (volterraPhi hT mode c w f g v u₁ ω - volterraPhi hT mode c w f g v u₂ ω)‖
      ≤ ‖projC1 (T := T) hT P‖ *
          ‖volterraPhi hT mode c w f g v u₁ ω - volterraPhi hT mode c w f g v u₂ ω‖ :=
        (projC1 hT P).le_opNorm _
    _ ≤ ‖P‖ * ((1 + T) * κN D mode c w f ω * ‖u₁ - u₂‖) :=
        mul_le_mul (norm_projC1_le hT P)
          (norm_volterraPhi_sub_le hT mode c w f g v u₁ u₂ ω) (norm_nonneg _) (norm_nonneg P)
    _ = (1 + T) * (‖P‖ * κN D mode c w f ω) * ‖u₁ - u₂‖ := by ring
theorem lipschitzWith_projVolterraPhi (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    LipschitzWith ⟨(1 + T) * (‖P‖ * κN D mode c w f ω),
        mul_nonneg (by positivity) (mul_nonneg (norm_nonneg P) (nonneg_κN mode c w f ω))⟩
      (fun u ↦ projVolterraPhi hT mode c P w f g v u ω) :=
  LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_projVolterraPhi_sub_le hT mode c P w f g v u₁ u₂ ω
theorem continuous_projVolterraPhi (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    Continuous (fun u ↦ projVolterraPhi hT mode c P w f g v u ω) :=
  (lipschitzWith_projVolterraPhi hT mode c P w f g v ω).continuous

/-- Pathwise solution predicate for `eq:NRNFOp_Pn` at fixed sample `ω`:
`u(0) = P v(ω_v)` and `u'(t) = P N(t, u(t), ω)` for all `t ∈ [0, T]`. -/
def IsNRNFProjPathSolution (ω : EventOmega mode Ωw Ωf Ωg Ωv)
    (u : ContDiffOneIcc T hT (PhaseSpace D c)) : Prop :=
  u ⟨0, left_mem_Icc.mpr hT.le⟩ = P (v (eventV mode ω)) ∧
    ∀ t : Set.Icc (0 : ℝ) T, u.derivFun t = projVectorField mode c P w f g t (u t) ω
theorem isNRNFProjPathSolution_def (ω : EventOmega mode Ωw Ωf Ωg Ωv)
    (u : ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFProjPathSolution hT mode c P w f g v ω u =
      (u ⟨0, left_mem_Icc.mpr hT.le⟩ = P (v (eventV mode ω)) ∧
        ∀ t : Set.Icc (0 : ℝ) T, u.derivFun t = projVectorField mode c P w f g t (u t) ω) := by
  dsimp [IsNRNFProjPathSolution]
@[simp, grind =] theorem isNRNFProjPathSolution_iff (ω : EventOmega mode Ωw Ωf Ωg Ωv)
    (u : ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFProjPathSolution hT mode c P w f g v ω u ↔
      (u ⟨0, left_mem_Icc.mpr hT.le⟩ = P (v (eventV mode ω)) ∧
        ∀ t : Set.Icc (0 : ℝ) T, u.derivFun t = projVectorField mode c P w f g t (u t) ω) := by
  rw [isNRNFProjPathSolution_def]
theorem isNRNFProjPathSolution_iff_eq_projVolterraPhi (ω : EventOmega mode Ωw Ωf Ωg Ωv)
    (u : ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFProjPathSolution hT mode c P w f g v ω u ↔
      u = projVolterraPhi hT mode c P w f g v u.toFun ω := by
  rw [isNRNFProjPathSolution_iff]
  refine ⟨fun ⟨h0, hJ⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hderiv : u.derivFun = P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)
        (randVectorFieldTraj mode c w f g u.toFun ω) := by
      ext t; rw [hJ t, projVectorField_def]; rfl
    rw [projVolterraPhi_def, ← h0, ← hderiv]; exact ContDiffOneIcc.eq_integral_self u
  · rw [heq]; refine ⟨projVolterraPhi_zero hT mode c P w f g v u.toFun ω, fun t ↦ ?_⟩
    rw [derivFun_projVolterraPhi_apply, ← DFunLike.congr_fun heq t]; rfl

end PathwiseVolterra

section MeasurableVolterra

variable [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
  (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
  (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)

theorem aestronglyMeasurable_projVolterraPhi [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv] {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (hw : IsStrongRandomVariable μw w) (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g) (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ projVolterraPhi hT mode c P w f g v u ω) :=
  ((projC1 hT P).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_volterraPhi hT mode c μw μf μg μv u hw hf hg hv)).congr
    (.of_forall fun ω ↦ (projVolterraPhi_eq_projC1_volterraPhi hT mode c P w f g v u ω).symm)
theorem aestronglyMeasurable_projVolterraPhi_comp [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u : EventOmega mode Ωw Ωf Ωg Ωv → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    (hw : IsStrongRandomVariable μw w) (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g) (hv : IsStrongRandomVariable μv v)
    (hu : IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ projVolterraPhi hT mode c P w f g v (u ω) ω) :=
  ((projC1 hT P).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_volterraPhi_comp hT mode c μw μf μg μv hw hf hg hv hu)).congr
    (.of_forall fun ω ↦ (projVolterraPhi_eq_projC1_volterraPhi hT mode c P w f g v (u ω) ω).symm)
theorem aestronglyMeasurable_projVolterraPhi_comp_contDiffOne [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hw : IsStrongRandomVariable μw w) (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g) (hv : IsStrongRandomVariable μv v)
    (hu : IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ projVolterraPhi hT mode c P w f g v (u ω).toFun ω) :=
  aestronglyMeasurable_projVolterraPhi_comp hT mode c μw μf μg μv P hw hf hg hv
    (ContDiffOneIcc.toC0CLM.continuous.comp_aestronglyMeasurable hu)

/-- Solution predicate for the spatially-projected random neural field problem `eq:NRNFOp_Pn`. -/
def IsNRNFProjSolution (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)) : Prop :=
  IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u ∧
    ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv), IsNRNFProjPathSolution hT mode c P w f g v ω (u ω)
theorem isNRNFProjSolution_def (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFProjSolution hT mode c μw μf μg μv P w f g v u =
      (IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u ∧
      ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
        IsNRNFProjPathSolution hT mode c P w f g v ω (u ω)) := by
  dsimp [IsNRNFProjSolution]
@[simp, grind =] theorem isNRNFProjSolution_iff (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c)
    (u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFProjSolution hT mode c μw μf μg μv P w f g v u ↔
      (IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u ∧
      ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
        IsNRNFProjPathSolution hT mode c P w f g v ω (u ω)) := by
  rw [isNRNFProjSolution_def]
theorem isNRNFProjSolution_iff_ae_eq_projVolterraPhi (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c)
    (u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFProjSolution hT mode c μw μf μg μv P w f g v u ↔
      IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u ∧
      ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
        u ω = projVolterraPhi hT mode c P w f g v (u ω).toFun ω := by
  rw [isNRNFProjSolution_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    filter_upwards [h] with ω hω
  · exact (isNRNFProjPathSolution_iff_eq_projVolterraPhi hT mode c P w f g v ω (u ω)).mp hω
  · exact (isNRNFProjPathSolution_iff_eq_projVolterraPhi hT mode c P w f g v ω (u ω)).mpr hω

end MeasurableVolterra

end ProjectedVolterra

/-! ### Section 4: Projected Picard Iteration, Well-Posedness, and Subspace Invariance -/

section ProjectedWellPosedness

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
  {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}

section PathwiseWellPosedness

variable (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) (w : Ωw → KernelSpace D c)
  (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
  (v : Ωv → PhaseSpace D c)

/-- Projected Picard iterates `y₀(ω) = P_n v(ω_v)` and `y_{k+1}(ω) = φ_n(y_k(ω), ω)`
(`thm:existenceNF_Pn`). -/
def projPicardIter : ℕ → EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)
  | 0 => fun ω ↦ ContDiffOneIcc.const (P (v (eventV mode ω)))
  | n + 1 => fun ω ↦ projVolterraPhi hT mode c P w f g v (projPicardIter n ω).toFun ω
@[simp] theorem projPicardIter_zero (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    projPicardIter hT mode c P w f g v 0 ω = ContDiffOneIcc.const (P (v (eventV mode ω))) := by
  dsimp [projPicardIter]
@[simp] theorem projPicardIter_succ (n : ℕ) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    projPicardIter hT mode c P w f g v (n + 1) ω =
      projVolterraPhi hT mode c P w f g v (projPicardIter hT mode c P w f g v n ω).toFun ω := by
  dsimp [projPicardIter]

theorem norm_projPicardIter_succ_sub_apply_le (n : ℕ) (ω : EventOmega mode Ωw Ωf Ωg Ωv)
    (t : Set.Icc (0 : ℝ) T) :
    ‖projPicardIter hT mode c P w f g v (n + 1) ω t -
        projPicardIter hT mode c P w f g v n ω t‖ ≤
      (‖P‖ * BN D mode c ‖P (v (eventV mode ω))‖ w f g ω) *
        (‖P‖ * κN D mode c w f ω) ^ n * t.1 ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let y := projPicardIter hT mode c P w f g v; let p := Set.projIcc 0 T hT.le
  induction n generalizing t with
  | zero =>
      rw [projPicardIter_succ, projPicardIter_zero, ContDiffOneIcc.const_apply,
        projVolterraPhi_apply, add_sub_cancel_left]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t.1)
        (f := fun s ↦ projVectorField mode c P w f g (p s)
          ((ContDiffOneIcc.const (T := T) (hT := hT) (P (v (eventV mode ω)))).toFun (p s)) ω)
        fun s _ ↦ norm_projVectorField_le mode c P w f g _ (P (v (eventV mode ω))) ω
      rw [sub_zero, abs_of_nonneg t.2.1] at hint; simpa using hint.trans_eq (by ring)
  | succ n ih =>
      have hi : ∀ k, IntervalIntegrable
          (fun s ↦ projVectorField mode c P w f g (p s) (y k ω (p s)) ω) volume 0 t.1 :=
        fun k ↦ ((P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)
          (randVectorFieldTraj mode c w f g (y k ω).toFun ω)).continuous.comp
          continuous_projIcc).intervalIntegrable 0 t.1
      have hdiff : y (n + 2) ω t - y (n + 1) ω t = ∫ s in (0 : ℝ)..t.1,
          (projVectorField mode c P w f g (p s) (y (n + 1) ω (p s)) ω -
           projVectorField mode c P w f g (p s) (y n ω (p s)) ω) := by
        dsimp only [y]; rw [projPicardIter_succ (n := n + 1)]
        conv_lhs => rhs; rw [projPicardIter_succ (n := n)]
        rw [projVolterraPhi_apply, projVolterraPhi_apply, add_sub_add_left_eq_sub]
        simp only [ContDiffOneIcc.toFun_apply]
        rw [← intervalIntegral.integral_sub (hi (n + 1)) (hi n)]
      change ‖y (n + 2) ω t - y (n + 1) ω t‖ ≤ _; rw [hdiff]
      let B : ℝ := ‖P‖ * BN D mode c ‖P (v (eventV mode ω))‖ w f g ω
      let K : ℝ := ‖P‖ * κN D mode c w f ω; let C : ℝ := B * K ^ (n + 1) / ((n + 1).factorial : ℝ)
      have hK : 0 ≤ K := mul_nonneg (norm_nonneg P) (nonneg_κN mode c w f ω)
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t.1,
          ‖projVectorField mode c P w f g (p s) (y (n + 1) ω (p s)) ω -
           projVectorField mode c P w f g (p s) (y n ω (p s)) ω‖ ≤ C * s ^ (n + 1) := by
        intro s hs; have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
        rw [show p s = ⟨s, hsT⟩ from Set.projIcc_of_mem hT.le hsT]
        calc ‖projVectorField mode c P w f g ⟨s, hsT⟩ (y (n + 1) ω ⟨s, hsT⟩) ω -
              projVectorField mode c P w f g ⟨s, hsT⟩ (y n ω ⟨s, hsT⟩) ω‖
            ≤ K * ‖y (n + 1) ω ⟨s, hsT⟩ - y n ω ⟨s, hsT⟩‖ :=
              norm_projVectorField_sub_le mode c P w f g ⟨s, hsT⟩ _ _ ω
          _ ≤ K * (B * K ^ n * s ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih ⟨s, hsT⟩) hK
          _ = C * s ^ (n + 1) := by dsimp only [C]; rw [pow_succ']; ring
      calc ‖∫ s in (0 : ℝ)..t.1, _‖
          ≤ ∫ s in (0 : ℝ)..t.1, _ := intervalIntegral.norm_integral_le_integral_norm t.2.1
        _ ≤ ∫ s in (0 : ℝ)..t.1, C * s ^ (n + 1) := intervalIntegral.integral_mono_on t.2.1
            ((hi (n + 1)).sub (hi n)).norm
            ((continuous_const.mul (continuous_pow (n + 1))).intervalIntegrable 0 t.1) hpt
        _ = C * (t.1 ^ (n + 2) / (n + 2 : ℝ)) := by
            rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
              sub_zero]; push_cast; ring_nf
        _ = B * K ^ (n + 1) * t.1 ^ (n + 2) / ((n + 2).factorial : ℝ) := by
            dsimp only [C]; rw [Nat.factorial_succ (n + 1)]; push_cast; field_simp; ring

theorem norm_projPicardIter_succ_sub_toFun_le (n : ℕ) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ‖(projPicardIter hT mode c P w f g v (n + 1) ω).toFun -
       (projPicardIter hT mode c P w f g v n ω).toFun‖ ≤
      (‖P‖ * BN D mode c ‖P (v (eventV mode ω))‖ w f g ω) *
        (‖P‖ * κN D mode c w f ω) ^ n * T ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hB : 0 ≤ ‖P‖ * BN D mode c ‖P (v (eventV mode ω))‖ w f g ω :=
    mul_nonneg (norm_nonneg P) (nonneg_BN mode c (norm_nonneg _) w f g ω)
  have hK : 0 ≤ ‖P‖ * κN D mode c w f ω := mul_nonneg (norm_nonneg P) (nonneg_κN mode c w f ω)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have ht0 := t.2.1; have htT := t.2.2
  exact (norm_projPicardIter_succ_sub_apply_le hT mode c P w f g v n ω t).trans (by gcongr)

theorem cauchySeq_projPicardIter_toFun (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    CauchySeq (fun n ↦ (projPicardIter hT mode c P w f g v n ω).toFun) := by
  refine cauchySeq_of_summable_dist ?_
  let B : ℝ := ‖P‖ * BN D mode c ‖P (v (eventV mode ω))‖ w f g ω
  let K : ℝ := ‖P‖ * κN D mode c w f ω
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg P) (nonneg_BN mode c (norm_nonneg _) w f g ω)
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg P) (nonneg_κN mode c w f ω)
  refine ((Real.summable_pow_div_factorial (K * T)).mul_left (B * T)).of_nonneg_of_le
    (fun _ ↦ dist_nonneg) fun n ↦ ?_
  rw [dist_comm, dist_eq_norm]
  have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  calc ‖(projPicardIter hT mode c P w f g v (n + 1) ω).toFun -
          (projPicardIter hT mode c P w f g v n ω).toFun‖
      ≤ B * K ^ n * T ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        norm_projPicardIter_succ_sub_toFun_le hT mode c P w f g v n ω
    _ ≤ B * K ^ n * T ^ (n + 1) / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ = (B * T) * ((K * T) ^ n / (n.factorial : ℝ)) := by rw [mul_pow, pow_succ]; ring

/-- `C⁰([0, T], X)` limit of the projected Picard sequence `projPicardIter`. -/
def nrnfProjSolC0 (ω : EventOmega mode Ωw Ωf Ωg Ωv) : C(Set.Icc (0 : ℝ) T, PhaseSpace D c) :=
  limUnder atTop (fun n ↦ (projPicardIter hT mode c P w f g v n ω).toFun)
theorem nrnfProjSolC0_def (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    nrnfProjSolC0 hT mode c P w f g v ω =
      limUnder atTop (fun n ↦ (projPicardIter hT mode c P w f g v n ω).toFun) := by
  dsimp [nrnfProjSolC0]
theorem tendsto_projPicardIter_toFun (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    Tendsto (fun n ↦ (projPicardIter hT mode c P w f g v n ω).toFun) atTop
      (𝓝 (nrnfProjSolC0 hT mode c P w f g v ω)) :=
  (cauchySeq_projPicardIter_toFun hT mode c P w f g v ω).tendsto_limUnder

/-- Canonical `C¹([0, T], X)`-valued solution `u_n(ω) = φ_n(nrnfProjSolC0(ω), ω)` to
`eq:NRNFOp_Pn` (`thm:existenceNF_Pn`). -/
def nrnfProjSol (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ContDiffOneIcc T hT (PhaseSpace D c) :=
  projVolterraPhi hT mode c P w f g v (nrnfProjSolC0 hT mode c P w f g v ω) ω
theorem nrnfProjSol_def (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    nrnfProjSol hT mode c P w f g v ω =
      projVolterraPhi hT mode c P w f g v (nrnfProjSolC0 hT mode c P w f g v ω) ω := by
  dsimp [nrnfProjSol]
theorem nrnfProjSol_toFun_eq_nrnfProjSolC0 (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    (nrnfProjSol hT mode c P w f g v ω).toFun = nrnfProjSolC0 hT mode c P w f g v ω :=
  (tendsto_nhds_unique
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_projPicardIter_toFun hT mode c P w f g v ω))
    (((ContDiffOneIcc.toC0CLM.continuous.comp
      (continuous_projVolterraPhi hT mode c P w f g v ω)).continuousAt.tendsto).comp
      (tendsto_projPicardIter_toFun hT mode c P w f g v ω))).symm
theorem tendsto_projPicardIter_succ (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    Tendsto (fun n ↦ projPicardIter hT mode c P w f g v (n + 1) ω) atTop
      (𝓝 (nrnfProjSol hT mode c P w f g v ω)) :=
  ((continuous_projVolterraPhi hT mode c P w f g v ω).continuousAt.tendsto).comp
    (tendsto_projPicardIter_toFun hT mode c P w f g v ω)
theorem nrnfProjSol_eq_projVolterraPhi (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    nrnfProjSol hT mode c P w f g v ω =
      projVolterraPhi hT mode c P w f g v (nrnfProjSol hT mode c P w f g v ω).toFun ω := by
  rw [nrnfProjSol_toFun_eq_nrnfProjSolC0, nrnfProjSol_def]
theorem isNRNFProjPathSolution_nrnfProjSol (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    IsNRNFProjPathSolution hT mode c P w f g v ω (nrnfProjSol hT mode c P w f g v ω) :=
  (isNRNFProjPathSolution_iff_eq_projVolterraPhi hT mode c P w f g v ω _).mpr
    (nrnfProjSol_eq_projVolterraPhi hT mode c P w f g v ω)

/-- Pathwise uniqueness for `eq:NRNFOp_Pn` via Grönwall's inequality
(`TauCeti.le_mul_exp_of_le_add_mul_integral`), valid for any `P : X →L[ℝ] X`. -/
theorem eq_of_isNRNFProjPathSolution {ω : EventOmega mode Ωw Ωf Ωg Ωv}
    {u₁ u₂ : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu₁ : IsNRNFProjPathSolution hT mode c P w f g v ω u₁)
    (hu₂ : IsNRNFProjPathSolution hT mode c P w f g v ω u₂) : u₁ = u₂ := by
  have heq₁ := (isNRNFProjPathSolution_iff_eq_projVolterraPhi hT mode c P w f g v ω u₁).mp hu₁
  have heq₂ := (isNRNFProjPathSolution_iff_eq_projVolterraPhi hT mode c P w f g v ω u₂).mp hu₂
  let p := Set.projIcc 0 T hT.le; let φ : ℝ → ℝ := fun s ↦ ‖u₁ (p s) - u₂ (p s)‖
  have hφ : ContinuousOn φ (Set.Icc 0 T) :=
    (((u₁.continuous.sub u₂.continuous).comp continuous_projIcc).norm).continuousOn
  let K : ℝ := ‖P‖ * κN D mode c w f ω
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg P) (nonneg_κN mode c w f ω)
  have hgron : ∀ r ∈ Set.Icc (0 : ℝ) T, φ r ≤ 0 + K * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hi : ∀ u : ContDiffOneIcc T hT (PhaseSpace D c), IntervalIntegrable
        (fun s ↦ projVectorField mode c P w f g (p s) (u.toFun (p s)) ω) volume 0 r :=
      fun u ↦ ((P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)
        (randVectorFieldTraj mode c w f g u.toFun ω)).continuous.comp
        continuous_projIcc).intervalIntegrable 0 r
    have hdiff : u₁ ⟨r, hr⟩ - u₂ ⟨r, hr⟩ = ∫ s in (0 : ℝ)..r,
        (projVectorField mode c P w f g (p s) (u₁.toFun (p s)) ω -
         projVectorField mode c P w f g (p s) (u₂.toFun (p s)) ω) := by
      conv_lhs => rw [heq₁, heq₂]
      rw [projVolterraPhi_apply, projVolterraPhi_apply, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hi u₁) (hi u₂)]
    rw [show φ r = ‖u₁ ⟨r, hr⟩ - u₂ ⟨r, hr⟩‖ by dsimp [φ, p]; rw [Set.projIcc_of_mem hT.le hr],
      hdiff]
    calc ‖∫ s in (0 : ℝ)..r, _‖
        ≤ ∫ s in (0 : ℝ)..r, ‖projVectorField mode c P w f g (p s) (u₁.toFun (p s)) ω -
            projVectorField mode c P w f g (p s) (u₂.toFun (p s)) ω‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, K * φ s := intervalIntegral.integral_mono_on hr.1
            ((hi u₁).sub (hi u₂)).norm ((continuousOn_const.mul
              (hφ.mono (Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc hr.1)
            fun s _ ↦ norm_projVectorField_sub_le mode c P w f g _ _ _ ω
      _ = 0 + K * ∫ s in (0 : ℝ)..r, φ s := by rw [zero_add, intervalIntegral.integral_const_mul]
  ext t
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hφ hK hgron t.1 t.2
  rw [zero_mul,
    show φ t.1 = ‖u₁ t - u₂ t‖ by dsimp [φ, p]; rw [Set.projIcc_of_mem hT.le t.2]] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
theorem eq_nrnfProjSol_of_isNRNFProjPathSolution {ω : EventOmega mode Ωw Ωf Ωg Ωv}
    {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFProjPathSolution hT mode c P w f g v ω u) :
    u = nrnfProjSol hT mode c P w f g v ω :=
  eq_of_isNRNFProjPathSolution hT mode c P w f g v hu
    (isNRNFProjPathSolution_nrnfProjSol hT mode c P w f g v ω)
theorem mem_range_of_isNRNFProjPathSolution {ω : EventOmega mode Ωw Ωf Ωg Ωv}
    {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFProjPathSolution hT mode c P w f g v ω u) (t : Set.Icc (0 : ℝ) T) :
    u t ∈ Set.range P := by
  rw [(isNRNFProjPathSolution_iff_eq_projVolterraPhi hT mode c P w f g v ω u).mp hu]
  exact projVolterraPhi_mem_range hT mode c P w f g v u.toFun ω t
theorem lipschitzWith_projRandKernelOp (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun x ↦ P (randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω x)) := by
  obtain ⟨L, hL⟩ := lipschitzWith_randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω
  exact ⟨‖P‖₊ * L, P.lipschitzWith.comp hL⟩

end PathwiseWellPosedness

section MeasurableWellPosedness

variable [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
  (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
  (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)

theorem aestronglyMeasurable_projPicardIter [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv] {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f) (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) (n : ℕ) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (projPicardIter hT mode c P w f g v n) := by
  induction n with
  | zero =>
      have hv' := P.continuous.comp_aestronglyMeasurable (hv.comp_quasiMeasurePreserving
        (measurePreserving_eventV mode μw μf μg μv).quasiMeasurePreserving)
      exact ((ContDiffOneIcc.constCLM (T := T) (hT := hT)
        (Y := PhaseSpace D c)).continuous.comp_aestronglyMeasurable hv').congr
        (.of_forall fun ω ↦ (projPicardIter_zero hT mode c P w f g v ω).symm)
  | succ n ih =>
      exact (aestronglyMeasurable_projVolterraPhi_comp_contDiffOne hT mode c μw μf μg μv P
        hw hf hg hv ih).congr
        (.of_forall fun ω ↦ (projPicardIter_succ hT mode c P w f g v n ω).symm)
theorem aestronglyMeasurable_nrnfProjSol [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv] {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f) (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (nrnfProjSol hT mode c P w f g v) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ aestronglyMeasurable_projPicardIter hT mode c μw μf μg μv P hw hf hg hv (n + 1))
    (.of_forall fun ω ↦ tendsto_projPicardIter_succ hT mode c P w f g v ω)
theorem aestronglyMeasurable_nrnfProjSol_toFun [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv] {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f) (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ (nrnfProjSol hT mode c P w f g v ω).toFun) :=
  ContDiffOneIcc.toC0CLM.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_nrnfProjSol hT mode c μw μf μg μv P hw hf hg hv)
theorem isNRNFProjSolution_nrnfProjSol [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv] {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f) (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsNRNFProjSolution hT mode c μw μf μg μv P w f g v (nrnfProjSol hT mode c P w f g v) := by
  rw [isNRNFProjSolution_iff]
  exact ⟨aestronglyMeasurable_nrnfProjSol hT mode c μw μf μg μv P hw hf hg hv,
    .of_forall fun ω ↦ isNRNFProjPathSolution_nrnfProjSol hT mode c P w f g v ω⟩
theorem nrnfProjSol_ae_unique {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFProjSolution hT mode c μw μf μg μv P w f g v u) :
    u =ᵐ[eventMeasure mode μw μf μg μv] nrnfProjSol hT mode c P w f g v := by
  rw [isNRNFProjSolution_iff] at hu
  filter_upwards [hu.2] with ω hω
  exact eq_nrnfProjSol_of_isNRNFProjPathSolution hT mode c P w f g v hω

end MeasurableWellPosedness

theorem mem_submodule_of_isNRNFProjPathSolution (Xn : Submodule ℝ (PhaseSpace D c))
    {P : PhaseSpace D c →L[ℝ] PhaseSpace D c} (hP_mem : ∀ x, P x ∈ Xn)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    {ω : EventOmega mode Ωw Ωf Ωg Ωv} {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFProjPathSolution hT mode c P w f g v ω u) (t : Set.Icc (0 : ℝ) T) :
    u t ∈ Xn := by
  obtain ⟨y, hy⟩ := mem_range_of_isNRNFProjPathSolution hT mode c P w f g v hu t
  rw [← hy]; exact hP_mem y
/-- Under idempotence `P ∘ P = P`, any solution of `eq:NRNFOp_Pn` satisfies `P (u(t)) = u(t)`. -/
theorem proj_apply_eq_of_isNRNFProjPathSolution {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_idem : P.comp P = P) (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    {ω : EventOmega mode Ωw Ωf Ωg Ωv} {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFProjPathSolution hT mode c P w f g v ω u) (t : Set.Icc (0 : ℝ) T) :
    P (u t) = u t := by
  obtain ⟨y, hy⟩ := mem_range_of_isNRNFProjPathSolution hT mode c P w f g v hu t
  rw [← hy]; exact DFunLike.congr_fun hP_idem y
/-- Under idempotence `P ∘ P = P`, any pathwise solution of `eq:NRNFOp_Pn` solves the semilinear
evolution equation with projected data `(P ∘ H_ω, P v(ω_v), P ∘ g(·, ω_g))`. -/
theorem isSemilinearEvolutionSolution_of_isNRNFProjPathSolution
    {P : PhaseSpace D c →L[ℝ] PhaseSpace D c} (hP_idem : P.comp P = P)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    {ω : EventOmega mode Ωw Ωf Ωg Ωv} {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFProjPathSolution hT mode c P w f g v ω u) :
    IntegralEquation.IsSemilinearEvolutionSolution T
      (fun x ↦ P (randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω x))
      (P (v (eventV mode ω)))
      (fun s ↦ P (g (eventG mode ω) (Set.projIcc 0 T hT.le s)))
      (fun s ↦ u (Set.projIcc 0 T hT.le s)) := by
  rw [IntegralEquation.isSemilinearEvolutionSolution_iff]
  refine ⟨(u.continuous.comp continuous_projIcc).continuousOn, ?_, fun t ht ↦ ?_⟩
  · rw [Set.projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)]
    exact ((isNRNFProjPathSolution_iff hT mode c P w f g v ω u).mp hu).1
  · have hfix := proj_apply_eq_of_isNRNFProjPathSolution hT mode c hP_idem w f g v hu ⟨t, ht⟩
    have hderiv : u.derivFun ⟨t, ht⟩ = -(u ⟨t, ht⟩) +
        P (randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω (u ⟨t, ht⟩)) +
        P (g (eventG mode ω) ⟨t, ht⟩) := by
      have hJ := ((isNRNFProjPathSolution_iff hT mode c P w f g v ω u).mp hu).2 ⟨t, ht⟩
      rw [hJ, projVectorField_def, randVectorField_def, vectorField_def, randKernelOp_def,
        randW_def, map_add, map_add, map_neg, hfix]
    rw [Set.projIcc_of_mem hT.le ht, ← hderiv]; exact u.hasDerivWithinAt t ht

end ProjectedWellPosedness

/-! ### Section 5: Projected Solution Bounds, `thm:existenceNF_Pn`, and Uniform Bounds -/

section ProjectedSolutionBounds

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
  {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}

private lemma aestronglyMeasurable_c0Core (D : Set (EuclideanSpace ℝ (Fin d))) (T₀ : ℝ)
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {kW : Ωw → ℝ} {f : Ωf → BoundedContDiffOne} {kG : Ωg → ℝ} {kV : Ωv → ℝ}
    (hkW : IsStrongRandomVariable μw kW) (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hkG : IsStrongRandomVariable μg kG) (hkV : IsStrongRandomVariable μv kV) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
        (fun ω' ↦ (kV (eventV .linear ω') + kG (eventG .linear ω') * T₀) *
          Real.exp (kW (eventW .linear ω') * T₀))
        (fun ω' ↦ 2 * max (kV (eventV .nonlinear ω'))
          (kG (eventG .nonlinear ω') +
            κD D * kW (eventW .nonlinear ω') * κf f (eventF ω')))) := by
  have hw' := hkW.comp_quasiMeasurePreserving
    (measurePreserving_eventW mode μw μf μg μv).quasiMeasurePreserving
  have hg' := hkG.comp_quasiMeasurePreserving
    (measurePreserving_eventG mode μw μf μg μv).quasiMeasurePreserving
  have hv' := hkV.comp_quasiMeasurePreserving
    (measurePreserving_eventV mode μw μf μg μv).quasiMeasurePreserving
  cases mode with
  | linear =>
      exact ((hv'.add (hg'.mul aestronglyMeasurable_const)).mul
        (Real.continuous_exp.comp_aestronglyMeasurable
          (hw'.mul aestronglyMeasurable_const))).congr (.of_forall fun _ ↦ rfl)
  | nonlinear =>
      have hf' := (aestronglyMeasurable_κf μf (hf rfl)).comp_quasiMeasurePreserving
        (measurePreserving_eventF μw μf μg μv).quasiMeasurePreserving
      exact (aestronglyMeasurable_const.mul (continuous_max.comp_aestronglyMeasurable
        (hv'.prodMk (hg'.add ((aestronglyMeasurable_const.mul hw').mul hf'))))).congr
        (.of_forall fun _ ↦ rfl)

private lemma aestronglyMeasurable_c1Core (D : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {kW : Ωw → ℝ} {f : Ωf → BoundedContDiffOne} {kG : Ωg → ℝ} {kV : Ωv → ℝ}
    (hkW : IsStrongRandomVariable μw kW) (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hkG : IsStrongRandomVariable μg kG) (hkV : IsStrongRandomVariable μv kV) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
        (fun ω' ↦ kG (eventG .linear ω') + (2 + kW (eventW .linear ω')) *
          ((kV (eventV .linear ω') + kG (eventG .linear ω') * T) *
            Real.exp (kW (eventW .linear ω') * T)))
        (fun ω' ↦ 2 * (2 * max (kV (eventV .nonlinear ω'))
            (kG (eventG .nonlinear ω') +
              κD D * kW (eventW .nonlinear ω') * κf f (eventF ω'))) +
          kG (eventG .nonlinear ω') +
            κD D * kW (eventW .nonlinear ω') * κf f (eventF ω'))) := by
  have hm0 := aestronglyMeasurable_c0Core mode D T μw μf μg μv hkW hf hkG hkV
  have hw' := hkW.comp_quasiMeasurePreserving
    (measurePreserving_eventW mode μw μf μg μv).quasiMeasurePreserving
  have hg' := hkG.comp_quasiMeasurePreserving
    (measurePreserving_eventG mode μw μf μg μv).quasiMeasurePreserving
  cases mode with
  | linear =>
      exact (hg'.add ((aestronglyMeasurable_const.add hw').mul hm0)).congr
        (.of_forall fun _ ↦ rfl)
  | nonlinear =>
      have hf' := (aestronglyMeasurable_κf μf (hf rfl)).comp_quasiMeasurePreserving
        (measurePreserving_eventF μw μf μg μv).quasiMeasurePreserving
      exact (((aestronglyMeasurable_const.mul hm0).add hg').add
        ((aestronglyMeasurable_const.mul hw').mul hf')).congr (.of_forall fun _ ↦ rfl)

section ProjBoundsAPI

variable (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) (w : Ωw → KernelSpace D c)
  (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
  (v : Ωv → PhaseSpace D c)

/-- Projected `C⁰`-norm bound `M_{0,n}(ω)` (`eq:UC0Bound_Pn`). -/
def solProjC0Bound (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
    (fun ω' ↦ (κvn P v (eventV .linear ω') + κgn P g (eventG .linear ω') * T) *
      Real.exp (κwn P w (eventW .linear ω') * T))
    (fun ω' ↦ 2 * max (κvn P v (eventV .nonlinear ω'))
      (κgn P g (eventG .nonlinear ω') + κD D * κwn P w (eventW .nonlinear ω') * κf f (eventF ω')))
    ω
@[simp] theorem solProjC0Bound_linear (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    solProjC0Bound .linear c P w f g v ω =
      (κvn P v (eventV .linear ω) + κgn P g (eventG .linear ω) * T) *
        Real.exp (κwn P w (eventW .linear ω) * T) := by dsimp [solProjC0Bound]
@[simp] theorem solProjC0Bound_nonlinear (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    solProjC0Bound .nonlinear c P w f g v ω =
      2 * max (κvn P v (eventV .nonlinear ω)) (κgn P g (eventG .nonlinear ω) +
        κD D * κwn P w (eventW .nonlinear ω) * κf f (eventF ω)) := by dsimp [solProjC0Bound]
theorem nonneg_solProjC0Bound (hT0 : 0 ≤ T) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    0 ≤ solProjC0Bound mode c P w f g v ω := by
  cases mode with
  | linear =>
      rw [solProjC0Bound_linear]
      have := nonneg_κvn P v (eventV .linear ω); have := nonneg_κgn P g (eventG .linear ω)
      positivity
  | nonlinear =>
      rw [solProjC0Bound_nonlinear]
      exact mul_nonneg (by norm_num) (le_max_of_le_left (nonneg_κvn P v (eventV .nonlinear ω)))

/-- Projected pointwise bound `M_n(t, ω)` (`eq:UBound_Pn`). -/
def solProjPointBound (t : Set.Icc (0 : ℝ) T) (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
    (fun ω' ↦ (κvn P v (eventV .linear ω') + κgn P g (eventG .linear ω') * t.1) *
      Real.exp (κwn P w (eventW .linear ω') * t.1))
    (fun ω' ↦ solProjC0Bound .nonlinear c P w f g v ω')
    ω
@[simp] theorem solProjPointBound_linear (t : Set.Icc (0 : ℝ) T)
    (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    solProjPointBound .linear c P w f g v t ω =
      (κvn P v (eventV .linear ω) + κgn P g (eventG .linear ω) * t.1) *
        Real.exp (κwn P w (eventW .linear ω) * t.1) := by dsimp [solProjPointBound]
@[simp] theorem solProjPointBound_nonlinear (t : Set.Icc (0 : ℝ) T)
    (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    solProjPointBound .nonlinear c P w f g v t ω = solProjC0Bound .nonlinear c P w f g v ω := by
  dsimp [solProjPointBound, solProjC0Bound]

/-- Projected `C¹`-norm bound `M_{1,n}(ω)` (`eq:UC1Bound_Pn`). -/
def solProjC1Bound (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
    (fun ω' ↦ κgn P g (eventG .linear ω') +
      (2 + κwn P w (eventW .linear ω')) * solProjC0Bound .linear c P w f g v ω')
    (fun ω' ↦ 2 * solProjC0Bound .nonlinear c P w f g v ω' + κgn P g (eventG .nonlinear ω') +
      κD D * κwn P w (eventW .nonlinear ω') * κf f (eventF ω'))
    ω
@[simp] theorem solProjC1Bound_linear (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    solProjC1Bound .linear c P w f g v ω =
      κgn P g (eventG .linear ω) +
        (2 + κwn P w (eventW .linear ω)) * solProjC0Bound .linear c P w f g v ω := by
  dsimp [solProjC1Bound, solProjC0Bound]
@[simp] theorem solProjC1Bound_nonlinear (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    solProjC1Bound .nonlinear c P w f g v ω =
      2 * solProjC0Bound .nonlinear c P w f g v ω + κgn P g (eventG .nonlinear ω) +
        κD D * κwn P w (eventW .nonlinear ω) * κf f (eventF ω) := by
  dsimp [solProjC1Bound, solProjC0Bound]

end ProjBoundsAPI

section ProjBoundsMeasurable

variable [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
  (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
  [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
  [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
  (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)

theorem aestronglyMeasurable_solProjC0Bound {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f) (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (solProjC0Bound mode c P w f g v) :=
  aestronglyMeasurable_c0Core mode D T μw μf μg μv (aestronglyMeasurable_κwn μw P hw) hf
    (aestronglyMeasurable_κgn μg P hg) (aestronglyMeasurable_κvn μv P hv)
theorem aestronglyMeasurable_solProjPointBound {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f) (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) (t : Set.Icc (0 : ℝ) T) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (solProjPointBound mode c P w f g v t) :=
  aestronglyMeasurable_c0Core mode D t.1 μw μf μg μv (aestronglyMeasurable_κwn μw P hw) hf
    (aestronglyMeasurable_κgn μg P hg) (aestronglyMeasurable_κvn μv P hv)
theorem aestronglyMeasurable_solProjC1Bound {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f) (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (solProjC1Bound mode c P w f g v) :=
  aestronglyMeasurable_c1Core mode D T μw μf μg μv (aestronglyMeasurable_κwn μw P hw) hf
    (aestronglyMeasurable_κgn μg P hg) (aestronglyMeasurable_κvn μv P hv)

end ProjBoundsMeasurable

private lemma integral_exp_neg_sub_le_one (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) ≤ 1 := by
  have hrew : (fun s : ℝ ↦ Real.exp (-(t - s))) = fun s ↦ Real.exp (-t) * Real.exp s := by
    ext s; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero, mul_sub, mul_one,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith [Real.exp_pos (-t)]

private lemma norm_projRandKernelOp_linear_le (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (ω : EventOmega .linear Ωw Ωf Ωg Ωv) (x : PhaseSpace D c) :
    ‖P (randKernelOp .linear c (Ωg := Ωg) (Ωv := Ωv) w f ω x)‖ ≤
      κwn P w (eventW .linear ω) * ‖x‖ := by
  rw [randKernelOp_def, nemytskiiOp_linear, ← projRandW_apply, ← norm_projRandW_le_κwn]
  exact (projRandW D c P w _).le_opNorm x

private lemma norm_projRandKernelOp_nonlinear_le (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) (x : PhaseSpace D c) :
    ‖P (randKernelOp .nonlinear c (Ωg := Ωg) (Ωv := Ωv) w f ω x)‖ ≤
      κD D * κwn P w (eventW .nonlinear ω) * κf f (eventF ω) := by
  rw [randKernelOp_def, eventFOrZero_nonlinear, ← projRandW_apply]
  refine ((projRandW D c P w _).le_opNorm _).trans ?_
  rw [norm_projRandW_le_κwn]
  exact (mul_le_mul_of_nonneg_left (norm_nemytskiiOp_nonlinear_rand_le f x (eventF ω))
    (nonneg_κwn P w _)).trans_eq (by ring)

section PathwiseProjBounds

variable {P : PhaseSpace D c →L[ℝ] PhaseSpace D c} (w : Ωw → KernelSpace D c)
  (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
  (v : Ωv → PhaseSpace D c)

/-- Pathwise pointwise bound `eq:UBound_Pn` under idempotence `P ∘ P = P`. -/
theorem norm_apply_le_solProjPointBound_of_isNRNFProjPathSolution (hP_idem : P.comp P = P)
    {ω : EventOmega mode Ωw Ωf Ωg Ωv} {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFProjPathSolution hT mode c P w f g v ω u) (t : Set.Icc (0 : ℝ) T) :
    ‖u t‖ ≤ solProjPointBound mode c P w f g v t ω := by
  obtain ⟨L, hL⟩ := lipschitzWith_projRandKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) P w f ω
  let p := Set.projIcc 0 T hT.le
  let H : PhaseSpace D c → PhaseSpace D c :=
    fun x ↦ P (randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω x)
  let gP : ℝ → PhaseSpace D c := fun s ↦ P (g (eventG mode ω) (p s))
  have hgP_cont : Continuous gP :=
    P.continuous.comp ((g (eventG mode ω)).continuous.comp continuous_projIcc)
  have hduh := (IntegralEquation.isSemilinearEvolutionSolution_iff_duhamel hT.le hL.continuous
    hgP_cont.continuousOn).mp (isSemilinearEvolutionSolution_of_isNRNFProjPathSolution hT mode c
      hP_idem w f g v hu)
  have hint_lh : ∀ r, IntervalIntegrable
      (fun s ↦ ‖Real.exp (-(r - s)) • (H (u (p s)) + gP s)‖) volume 0 r := fun r ↦
    ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).smul
      ((hL.continuous.comp (u.continuous.comp continuous_projIcc)).add
        hgP_cont)).norm.intervalIntegrable 0 r
  have hinit : ∀ r : ℝ, 0 ≤ r →
      ‖Real.exp (-r) • P (v (eventV mode ω))‖ ≤ κvn P v (eventV mode ω) := fun r hr ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← κvn_def]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith))
      (nonneg_κvn P v _)).trans_eq (one_mul _)
  cases mode with
  | linear =>
      rw [solProjPointBound_linear]
      let φ : ℝ → ℝ := fun s ↦ ‖u (p s)‖
      have hφ : ContinuousOn φ (Set.Icc 0 t.1) :=
        ((u.continuous.comp continuous_projIcc).norm).continuousOn
      have hgron : ∀ r ∈ Set.Icc (0 : ℝ) t.1,
          φ r ≤ (κvn P v (eventV .linear ω) + κgn P g (eventG .linear ω) * t.1) +
            κwn P w (eventW .linear ω) * ∫ s in (0 : ℝ)..r, φ s := by
        intro r hr
        have h2 : ‖∫ s in (0 : ℝ)..r, Real.exp (-(r - s)) • (H (u (p s)) + gP s)‖ ≤
            κgn P g (eventG .linear ω) * r +
              κwn P w (eventW .linear ω) * ∫ s in (0 : ℝ)..r, φ s :=
          calc ‖∫ s in (0 : ℝ)..r, _‖
              ≤ ∫ s in (0 : ℝ)..r, ‖Real.exp (-(r - s)) • (H (u (p s)) + gP s)‖ :=
                intervalIntegral.norm_integral_le_integral_norm hr.1
            _ ≤ ∫ s in (0 : ℝ)..r,
                  (κgn P g (eventG .linear ω) + κwn P w (eventW .linear ω) * φ s) := by
                refine intervalIntegral.integral_mono_on hr.1 (hint_lh r)
                  ((continuous_const.add (continuous_const.mul
                    (u.continuous.comp continuous_projIcc).norm)).intervalIntegrable 0 r)
                  fun s hs ↦ ?_
                rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
                have htri := (norm_add_le (H (u (p s))) (gP s)).trans
                  (add_le_add (norm_projRandKernelOp_linear_le c P w f ω (u (p s)))
                    (norm_proj_g_apply_le P g _ _))
                exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [hs.2]))
                  (by linarith) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
            _ = (∫ _ in (0 : ℝ)..r, κgn P g (eventG .linear ω)) +
                  ∫ s in (0 : ℝ)..r, κwn P w (eventW .linear ω) * φ s :=
                intervalIntegral.integral_add intervalIntegrable_const ((continuous_const.mul
                  (u.continuous.comp continuous_projIcc).norm).intervalIntegrable 0 r)
            _ = κgn P g (eventG .linear ω) * r +
                  κwn P w (eventW .linear ω) * ∫ s in (0 : ℝ)..r, φ s := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
                  intervalIntegral.integral_const_mul, mul_comm r]
        have hstep : φ r ≤ κvn P v (eventV .linear ω) + κgn P g (eventG .linear ω) * r +
            κwn P w (eventW .linear ω) * ∫ s in (0 : ℝ)..r, φ s := by
          dsimp only [φ]; rw [hduh.2 r ⟨hr.1, hr.2.trans t.2.2⟩]
          exact (norm_add_le _ _).trans (by linarith [hinit r hr.1, h2])
        linarith [mul_le_mul_of_nonneg_left hr.2 (nonneg_κgn P g (eventG .linear ω))]
      have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hφ (nonneg_κwn P w _) hgron t.1
        ⟨t.2.1, le_rfl⟩
      simp only [sub_zero] at hle
      rwa [show φ t.1 = ‖u t‖ by dsimp [φ, p]; rw [Set.projIcc_of_mem hT.le t.2]] at hle
  | nonlinear =>
      rw [solProjPointBound_nonlinear, solProjC0Bound_nonlinear]
      have hdt := hduh.2 t.1 t.2; simp only [Set.projIcc_of_mem hT.le t.2] at hdt
      let κ : ℝ := κgn P g (eventG .nonlinear ω) +
        κD D * κwn P w (eventW .nonlinear ω) * κf f (eventF ω)
      have hκ : 0 ≤ κ := by
        have := (pos_κD D).le; have := nonneg_κgn P g (eventG .nonlinear ω)
        have := nonneg_κwn P w (eventW .nonlinear ω); have := nonneg_κf f (eventF ω); positivity
      have h2 : ‖∫ s in (0 : ℝ)..t.1, Real.exp (-(t.1 - s)) • (H (u (p s)) + gP s)‖ ≤ κ :=
        calc ‖∫ s in (0 : ℝ)..t.1, _‖
            ≤ ∫ s in (0 : ℝ)..t.1, ‖Real.exp (-(t.1 - s)) • (H (u (p s)) + gP s)‖ :=
              intervalIntegral.norm_integral_le_integral_norm t.2.1
          _ ≤ ∫ s in (0 : ℝ)..t.1, Real.exp (-(t.1 - s)) * κ := by
              refine intervalIntegral.integral_mono_on t.2.1 (hint_lh t.1)
                (((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul
                  continuous_const).intervalIntegrable 0 t.1) fun s _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
              refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (Real.exp_pos _).le
              linarith [norm_projRandKernelOp_nonlinear_le c P w f ω (u (p s)),
                norm_proj_g_apply_le P g (eventG .nonlinear ω) (p s)]
          _ = (∫ s in (0 : ℝ)..t.1, Real.exp (-(t.1 - s))) * κ :=
              intervalIntegral.integral_mul_const _ _
          _ ≤ 1 * κ := mul_le_mul_of_nonneg_right (integral_exp_neg_sub_le_one t.1) hκ
          _ = κ := one_mul _
      have hsum : ‖u t‖ ≤ κvn P v (eventV .nonlinear ω) + κ := by
        rw [hdt]; exact (norm_add_le _ _).trans (add_le_add (hinit t.1 t.2.1) h2)
      linarith [le_max_left (κvn P v (eventV .nonlinear ω)) κ,
        le_max_right (κvn P v (eventV .nonlinear ω)) κ]

/-- Pathwise `C⁰([0, T], X)` bound `eq:UC0Bound_Pn` under idempotence `P ∘ P = P`. -/
theorem norm_toFun_le_solProjC0Bound_of_isNRNFProjPathSolution (hP_idem : P.comp P = P)
    {ω : EventOmega mode Ωw Ωf Ωg Ωv} {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFProjPathSolution hT mode c P w f g v ω u) :
    ‖u.toFun‖ ≤ solProjC0Bound mode c P w f g v ω := by
  refine (ContinuousMap.norm_le _ (nonneg_solProjC0Bound mode c P w f g v hT.le ω)).mpr fun t ↦ ?_
  have hpt := norm_apply_le_solProjPointBound_of_isNRNFProjPathSolution hT mode c w f g v hP_idem
    hu t
  cases mode with
  | linear =>
      rw [solProjC0Bound_linear]; rw [solProjPointBound_linear] at hpt
      have := t.2.2; have := nonneg_κvn P v (eventV .linear ω)
      have := nonneg_κgn P g (eventG .linear ω); have := nonneg_κwn P w (eventW .linear ω)
      exact hpt.trans (by gcongr)
  | nonlinear => simpa only [solProjPointBound_nonlinear, ContDiffOneIcc.toFun_apply] using hpt

/-- Pathwise `C¹([0, T], X)` bound `eq:UC1Bound_Pn` under idempotence `P ∘ P = P`. -/
theorem norm_le_solProjC1Bound_of_isNRNFProjPathSolution (hP_idem : P.comp P = P)
    {ω : EventOmega mode Ωw Ωf Ωg Ωv} {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFProjPathSolution hT mode c P w f g v ω u) :
    ‖u‖ ≤ solProjC1Bound mode c P w f g v ω := by
  have hm0 := norm_toFun_le_solProjC0Bound_of_isNRNFProjPathSolution hT mode c w f g v hP_idem hu
  have hm0_nn : 0 ≤ solProjC0Bound mode c P w f g v ω := (norm_nonneg u.toFun).trans hm0
  rw [ContDiffOneIcc.norm_eq]
  have hstep : ∀ t : Set.Icc (0 : ℝ) T, ‖u.derivFun t‖ ≤ solProjC0Bound mode c P w f g v ω +
      ‖P (randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω (u t))‖ + κgn P g (eventG mode ω) := by
    intro t
    have hfix := proj_apply_eq_of_isNRNFProjPathSolution hT mode c hP_idem w f g v hu t
    have hderiv := ((isNRNFProjPathSolution_iff hT mode c P w f g v ω u).mp hu).2 t
    rw [hderiv, projVectorField_def, randVectorField_def, vectorField_def, randKernelOp_def,
      randW_def, map_add, map_add, map_neg, hfix]
    have h1 : ‖-(u t)‖ ≤ solProjC0Bound mode c P w f g v ω := by
      rw [norm_neg]; exact (u.toFun.norm_coe_le_norm t).trans hm0
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
      (norm_proj_g_apply_le P g _ t))).trans (by linarith)
  cases mode with
  | linear =>
      rw [solProjC1Bound_linear]
      have hκg := nonneg_κgn P g (eventG .linear ω); have hκw := nonneg_κwn P w (eventW .linear ω)
      have hderiv : ‖u.derivFun‖ ≤ (1 + κwn P w (eventW .linear ω)) *
          solProjC0Bound .linear c P w f g v ω + κgn P g (eventG .linear ω) :=
        (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ (hstep t).trans (by
          have hW := (norm_projRandKernelOp_linear_le c P w f ω (u t)).trans
            (mul_le_mul_of_nonneg_left ((u.toFun.norm_coe_le_norm t).trans hm0) hκw)
          linarith)
      linarith
  | nonlinear =>
      rw [solProjC1Bound_nonlinear]
      have := (pos_κD D).le; have := nonneg_κwn P w (eventW .nonlinear ω)
      have := nonneg_κf f (eventF ω); have := nonneg_κgn P g (eventG .nonlinear ω)
      have hderiv : ‖u.derivFun‖ ≤ solProjC0Bound .nonlinear c P w f g v ω +
          κD D * κwn P w (eventW .nonlinear ω) * κf f (eventF ω) +
          κgn P g (eventG .nonlinear ω) :=
        (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦
          (hstep t).trans (by linarith [norm_projRandKernelOp_nonlinear_le c P w f ω (u t)])
      linarith

end PathwiseProjBounds

section AEProjBounds

variable [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
  (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
  {P : PhaseSpace D c →L[ℝ] PhaseSpace D c} {w : Ωw → KernelSpace D c}
  {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
  {v : Ωv → PhaseSpace D c}
  {u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}

/-- `ℙ`-a.s. pointwise solution bound `eq:UBound_Pn`. -/
theorem ae_norm_apply_le_solProjPointBound (hP_idem : P.comp P = P)
    (hu : IsNRNFProjSolution hT mode c μw μf μg μv P w f g v u) :
    ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
      ∀ t : Set.Icc (0 : ℝ) T, ‖u ω t‖ ≤ solProjPointBound mode c P w f g v t ω := by
  filter_upwards [hu.2] with ω hω t
  exact norm_apply_le_solProjPointBound_of_isNRNFProjPathSolution hT mode c w f g v hP_idem hω t
/-- `ℙ`-a.s. `C⁰([0, T], X)` solution bound `eq:UC0Bound_Pn`. -/
theorem ae_norm_toFun_le_solProjC0Bound (hP_idem : P.comp P = P)
    (hu : IsNRNFProjSolution hT mode c μw μf μg μv P w f g v u) :
    ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv), ‖(u ω).toFun‖ ≤ solProjC0Bound mode c P w f g v ω := by
  filter_upwards [hu.2] with ω hω
  exact norm_toFun_le_solProjC0Bound_of_isNRNFProjPathSolution hT mode c w f g v hP_idem hω
/-- `ℙ`-a.s. `C¹([0, T], X)` solution bound `eq:UC1Bound_Pn`. -/
theorem ae_norm_le_solProjC1Bound (hP_idem : P.comp P = P)
    (hu : IsNRNFProjSolution hT mode c μw μf μg μv P w f g v u) :
    ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv), ‖u ω‖ ≤ solProjC1Bound mode c P w f g v ω := by
  filter_upwards [hu.2] with ω hω
  exact norm_le_solProjC1Bound_of_isNRNFProjPathSolution hT mode c w f g v hP_idem hω

end AEProjBounds

/-- **Theorem `thm:existenceNF_Pn` (Part 1)**: for a bounded projection `P : X →L[ℝ] X` into
`X_n` (`∀ x, P x ∈ X_n`, `P ∘ P = P`), `eq:NRNFOp_Pn` admits a `ℙ`-almost surely unique strongly
measurable `C¹([0, T], X)`-valued solution lying in `X_n` and satisfying the projected bounds
`M_n`, `M_{0,n}`, `M_{1,n}` (`eq:UBound_Pn`–`eq:UC1Bound_Pn`). -/
theorem exists_unique_nrnfProjSolution [MeasurableSpace Ωw] [MeasurableSpace Ωf]
    [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw) (μf : Measure Ωf)
    (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv] (Xn : Submodule ℝ (PhaseSpace D c))
    {P : PhaseSpace D c →L[ℝ] PhaseSpace D c} (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (hw : IsStrongRandomVariable μw w) (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g) (hv : IsStrongRandomVariable μv v) :
    ∃ u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFProjSolution hT mode c μw μf μg μv P w f g v u ∧
      IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (fun ω ↦ (u ω).toFun) ∧
      (∀ ω (t : Set.Icc (0 : ℝ) T), u ω t ∈ Xn ∧ (u ω).derivFun t ∈ Xn) ∧
      (∀ u' : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFProjSolution hT mode c μw μf μg μv P w f g v u' →
        u' =ᵐ[eventMeasure mode μw μf μg μv] u) ∧
      (∀ t : Set.Icc (0 : ℝ) T, IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
        (solProjPointBound mode c P w f g v t)) ∧
      IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (solProjC0Bound mode c P w f g v) ∧
      IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (solProjC1Bound mode c P w f g v) ∧
      ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
        (∀ t : Set.Icc (0 : ℝ) T, ‖u ω t‖ ≤ solProjPointBound mode c P w f g v t ω) ∧
        ‖(u ω).toFun‖ ≤ solProjC0Bound mode c P w f g v ω ∧
        ‖u ω‖ ≤ solProjC1Bound mode c P w f g v ω := by
  have hsol := isNRNFProjSolution_nrnfProjSol hT mode c μw μf μg μv P hw hf hg hv
  refine ⟨nrnfProjSol hT mode c P w f g v, hsol,
    aestronglyMeasurable_nrnfProjSol_toFun hT mode c μw μf μg μv P hw hf hg hv,
    fun ω t ↦ ⟨mem_submodule_of_isNRNFProjPathSolution hT mode c Xn hP_mem w f g v
        (isNRNFProjPathSolution_nrnfProjSol hT mode c P w f g v ω) t, ?_⟩,
    fun u' hu' ↦ nrnfProjSol_ae_unique hT mode c μw μf μg μv P hu',
    fun t ↦ aestronglyMeasurable_solProjPointBound mode c μw μf μg μv P hw hf hg hv t,
    aestronglyMeasurable_solProjC0Bound mode c μw μf μg μv P hw hf hg hv,
    aestronglyMeasurable_solProjC1Bound mode c μw μf μg μv P hw hf hg hv, ?_⟩
  · have hderiv := ((isNRNFProjPathSolution_iff hT mode c P w f g v ω _).mp
      (isNRNFProjPathSolution_nrnfProjSol hT mode c P w f g v ω)).2 t
    rw [hderiv, projVectorField_def]; exact hP_mem _
  · filter_upwards [ae_norm_apply_le_solProjPointBound hT mode c μw μf μg μv hP_idem hsol,
      ae_norm_toFun_le_solProjC0Bound hT mode c μw μf μg μv hP_idem hsol,
      ae_norm_le_solProjC1Bound hT mode c μw μf μg μv hP_idem hsol] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩

section UnifBoundsAPI

variable (C : ℝ) (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
  (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)

/-- Uniform `n`-independent `C⁰` bound `M̄₀(ω)` built from an operator-norm bound `C`
(`thm:existenceNF_Pn`). -/
def unifC0Bound (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
    (fun ω' ↦ (C * κv v (eventV .linear ω') + C * κg g (eventG .linear ω') * T) *
      Real.exp (C * κw w (eventW .linear ω') * T))
    (fun ω' ↦ 2 * max (C * κv v (eventV .nonlinear ω'))
      (C * κg g (eventG .nonlinear ω') +
        κD D * (C * κw w (eventW .nonlinear ω')) * κf f (eventF ω')))
    ω
@[simp] theorem unifC0Bound_linear (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    unifC0Bound .linear c C w f g v ω =
      (C * κv v (eventV .linear ω) + C * κg g (eventG .linear ω) * T) *
        Real.exp (C * κw w (eventW .linear ω) * T) := by dsimp [unifC0Bound]
@[simp] theorem unifC0Bound_nonlinear (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    unifC0Bound .nonlinear c C w f g v ω =
      2 * max (C * κv v (eventV .nonlinear ω)) (C * κg g (eventG .nonlinear ω) +
        κD D * (C * κw w (eventW .nonlinear ω)) * κf f (eventF ω)) := by dsimp [unifC0Bound]

/-- Uniform `n`-independent pointwise bound `M̄(t, ω)` (`thm:existenceNF_Pn`). -/
def unifPointBound (t : Set.Icc (0 : ℝ) T) (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
    (fun ω' ↦ (C * κv v (eventV .linear ω') + C * κg g (eventG .linear ω') * t.1) *
      Real.exp (C * κw w (eventW .linear ω') * t.1))
    (fun ω' ↦ unifC0Bound .nonlinear c C w f g v ω')
    ω
@[simp] theorem unifPointBound_linear (t : Set.Icc (0 : ℝ) T)
    (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    unifPointBound .linear c C w f g v t ω =
      (C * κv v (eventV .linear ω) + C * κg g (eventG .linear ω) * t.1) *
        Real.exp (C * κw w (eventW .linear ω) * t.1) := by dsimp [unifPointBound]
@[simp] theorem unifPointBound_nonlinear (t : Set.Icc (0 : ℝ) T)
    (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    unifPointBound .nonlinear c C w f g v t ω = unifC0Bound .nonlinear c C w f g v ω := by
  dsimp [unifPointBound, unifC0Bound]

/-- Uniform `n`-independent `C¹` bound `M̄₁(ω)` (`thm:existenceNF_Pn`). -/
def unifC1Bound (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
    (fun ω' ↦ C * κg g (eventG .linear ω') +
      (2 + C * κw w (eventW .linear ω')) * unifC0Bound .linear c C w f g v ω')
    (fun ω' ↦ 2 * unifC0Bound .nonlinear c C w f g v ω' + C * κg g (eventG .nonlinear ω') +
      κD D * (C * κw w (eventW .nonlinear ω')) * κf f (eventF ω'))
    ω
@[simp] theorem unifC1Bound_linear (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    unifC1Bound .linear c C w f g v ω =
      C * κg g (eventG .linear ω) +
        (2 + C * κw w (eventW .linear ω)) * unifC0Bound .linear c C w f g v ω := by
  dsimp [unifC1Bound, unifC0Bound]
@[simp] theorem unifC1Bound_nonlinear (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    unifC1Bound .nonlinear c C w f g v ω =
      2 * unifC0Bound .nonlinear c C w f g v ω + C * κg g (eventG .nonlinear ω) +
        κD D * (C * κw w (eventW .nonlinear ω)) * κf f (eventF ω) := by
  dsimp [unifC1Bound, unifC0Bound]

end UnifBoundsAPI

theorem nonneg_unifC0Bound (hT0 : 0 ≤ T) {C : ℝ} (hC : 0 ≤ C) (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    0 ≤ unifC0Bound mode c C w f g v ω := by
  cases mode with
  | linear =>
      rw [unifC0Bound_linear]
      have := nonneg_κv v (eventV .linear ω); have := nonneg_κg g (eventG .linear ω); positivity
  | nonlinear =>
      rw [unifC0Bound_nonlinear]
      exact mul_nonneg (by norm_num)
        (le_max_of_le_left (mul_nonneg hC (nonneg_κv v (eventV .nonlinear ω))))

section UnifBoundsMeasurable

variable [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
  (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
  [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
  [IsProbabilityMeasure μg] [IsProbabilityMeasure μv] (C : ℝ)

theorem aestronglyMeasurable_unifC0Bound {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f) (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (unifC0Bound mode c C w f g v) :=
  aestronglyMeasurable_c0Core mode D T μw μf μg μv
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_κw μw hw)) hf
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_κg μg hg))
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_κv μv hv))
theorem aestronglyMeasurable_unifPointBound {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f) (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) (t : Set.Icc (0 : ℝ) T) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (unifPointBound mode c C w f g v t) :=
  aestronglyMeasurable_c0Core mode D t.1 μw μf μg μv
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_κw μw hw)) hf
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_κg μg hg))
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_κv μv hv))
theorem aestronglyMeasurable_unifC1Bound {w : Ωw → KernelSpace D c}
    {f : Ωf → BoundedContDiffOne} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f) (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (unifC1Bound mode c C w f g v) :=
  aestronglyMeasurable_c1Core mode D T μw μf μg μv
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_κw μw hw)) hf
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_κg μg hg))
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_κv μv hv))

end UnifBoundsMeasurable

private lemma c0Core_le_of_norm_le {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    {P : PhaseSpace D c →L[ℝ] PhaseSpace D c} {C : ℝ} (hPC : ‖P‖ ≤ C)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
      (fun ω' ↦ (κvn P v (eventV .linear ω') + κgn P g (eventG .linear ω') * T₀) *
        Real.exp (κwn P w (eventW .linear ω') * T₀))
      (fun ω' ↦ 2 * max (κvn P v (eventV .nonlinear ω')) (κgn P g (eventG .nonlinear ω') +
        κD D * κwn P w (eventW .nonlinear ω') * κf f (eventF ω'))) ω ≤
    ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv → ℝ) mode
      (fun ω' ↦ (C * κv v (eventV .linear ω') + C * κg g (eventG .linear ω') * T₀) *
        Real.exp (C * κw w (eventW .linear ω') * T₀))
      (fun ω' ↦ 2 * max (C * κv v (eventV .nonlinear ω')) (C * κg g (eventG .nonlinear ω') +
        κD D * (C * κw w (eventW .nonlinear ω')) * κf f (eventF ω'))) ω := by
  have hC : 0 ≤ C := (norm_nonneg P).trans hPC
  have hw := (κwn_le_mul_κw P w (eventW mode ω)).trans
    (mul_le_mul_of_nonneg_right hPC (nonneg_κw w _))
  have hg := (κgn_le_mul_κg P g (eventG mode ω)).trans
    (mul_le_mul_of_nonneg_right hPC (nonneg_κg g _))
  have hv := (κvn_le_mul_κv P v (eventV mode ω)).trans
    (mul_le_mul_of_nonneg_right hPC (nonneg_κv v _))
  cases mode with
  | linear =>
      dsimp only
      have := nonneg_κv v (eventV .linear ω); have := nonneg_κg g (eventG .linear ω); gcongr
  | nonlinear =>
      dsimp only; have := (pos_κD D).le; have := nonneg_κf f (eventF ω); gcongr

section UnifDomination

variable {P : PhaseSpace D c →L[ℝ] PhaseSpace D c} {C : ℝ} (w : Ωw → KernelSpace D c)
  (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
  (v : Ωv → PhaseSpace D c)

theorem solProjC0Bound_le_unifC0Bound (hT0 : 0 ≤ T) (hPC : ‖P‖ ≤ C)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    solProjC0Bound mode c P w f g v ω ≤ unifC0Bound mode c C w f g v ω :=
  c0Core_le_of_norm_le mode c hT0 hPC w f g v ω
theorem solProjPointBound_le_unifPointBound (hPC : ‖P‖ ≤ C) (t : Set.Icc (0 : ℝ) T)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    solProjPointBound mode c P w f g v t ω ≤ unifPointBound mode c C w f g v t ω :=
  c0Core_le_of_norm_le mode c t.2.1 hPC w f g v ω
theorem solProjC1Bound_le_unifC1Bound (hT0 : 0 ≤ T) (hPC : ‖P‖ ≤ C)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    solProjC1Bound mode c P w f g v ω ≤ unifC1Bound mode c C w f g v ω := by
  have hc0 := solProjC0Bound_le_unifC0Bound mode c w f g v hT0 hPC ω
  have hc0_nn := nonneg_solProjC0Bound mode c P w f g v hT0 ω
  have hC : 0 ≤ C := (norm_nonneg P).trans hPC
  have hw := (κwn_le_mul_κw P w (eventW mode ω)).trans
    (mul_le_mul_of_nonneg_right hPC (nonneg_κw w _))
  have hg := (κgn_le_mul_κg P g (eventG mode ω)).trans
    (mul_le_mul_of_nonneg_right hPC (nonneg_κg g _))
  cases mode with
  | linear =>
      rw [solProjC1Bound_linear, unifC1Bound_linear]
      have := nonneg_κw w (eventW .linear ω); gcongr
  | nonlinear =>
      rw [solProjC1Bound_nonlinear, unifC1Bound_nonlinear]
      have := (pos_κD D).le; have := nonneg_κf f (eventF ω); gcongr

end UnifDomination

/-- **Theorem `thm:existenceNF_Pn` (Part 2 — Uniform Bounds via Banach–Steinhaus)**: when
`P_n z → z` pointwise on `X`, the operator norms `‖P_n‖` are uniformly bounded by Banach–Steinhaus
(`IntegralEquation.exists_norm_le_of_tendsto_pointwise`), yielding strongly measurable,
`n`-independent bounds `M̄`, `M̄₀`, `M̄₁` dominating `M_n`, `M_{0,n}`, `M_{1,n}` `ℙ`-almost surely
for all `n ∈ ℕ`. -/
theorem exists_uniform_bounds_nrnfProjSolution [MeasurableSpace Ωw] [MeasurableSpace Ωf]
    [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw) (μf : Measure Ωf)
    (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv] (Xn : ℕ → Submodule ℝ (PhaseSpace D c))
    (P : ℕ → PhaseSpace D c →L[ℝ] PhaseSpace D c) (hP_mem : ∀ n x, P n x ∈ Xn n)
    (hP_idem : ∀ n, (P n).comp (P n) = P n)
    (hP_tendsto : ∀ z : PhaseSpace D c, Tendsto (fun n ↦ P n z) atTop (𝓝 z))
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (hw : IsStrongRandomVariable μw w) (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g) (hv : IsStrongRandomVariable μv v) :
    ∃ (u : ℕ → EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c))
      (Mbar : Set.Icc (0 : ℝ) T → EventOmega mode Ωw Ωf Ωg Ωv → ℝ)
      (Mbar0 Mbar1 : EventOmega mode Ωw Ωf Ωg Ωv → ℝ),
      (∀ n, IsNRNFProjSolution hT mode c μw μf μg μv (P n) w f g v (u n) ∧
        (∀ ω (t : Set.Icc (0 : ℝ) T), u n ω t ∈ Xn n ∧ (u n ω).derivFun t ∈ Xn n)) ∧
      (∀ t : Set.Icc (0 : ℝ) T,
        IsStrongRandomVariable (eventMeasure mode μw μf μg μv) (Mbar t)) ∧
      IsStrongRandomVariable (eventMeasure mode μw μf μg μv) Mbar0 ∧
      IsStrongRandomVariable (eventMeasure mode μw μf μg μv) Mbar1 ∧
      ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv), ∀ n : ℕ,
        (∀ t : Set.Icc (0 : ℝ) T,
          ‖u n ω t‖ ≤ solProjPointBound mode c (P n) w f g v t ω ∧
          solProjPointBound mode c (P n) w f g v t ω ≤ Mbar t ω) ∧
        ‖(u n ω).toFun‖ ≤ solProjC0Bound mode c (P n) w f g v ω ∧
        solProjC0Bound mode c (P n) w f g v ω ≤ Mbar0 ω ∧
        ‖u n ω‖ ≤ solProjC1Bound mode c (P n) w f g v ω ∧
        solProjC1Bound mode c (P n) w f g v ω ≤ Mbar1 ω := by
  obtain ⟨C, _, hC⟩ := IntegralEquation.exists_norm_le_of_tendsto_pointwise hP_tendsto
  refine ⟨fun n ↦ nrnfProjSol hT mode c (P n) w f g v, unifPointBound mode c C w f g v,
    unifC0Bound mode c C w f g v, unifC1Bound mode c C w f g v,
    fun n ↦ ⟨isNRNFProjSolution_nrnfProjSol hT mode c μw μf μg μv (P n) hw hf hg hv,
      fun ω t ↦ ⟨mem_submodule_of_isNRNFProjPathSolution hT mode c (Xn n) (hP_mem n) w f g v
          (isNRNFProjPathSolution_nrnfProjSol hT mode c (P n) w f g v ω) t, ?_⟩⟩,
    fun t ↦ aestronglyMeasurable_unifPointBound mode c μw μf μg μv C hw hf hg hv t,
    aestronglyMeasurable_unifC0Bound mode c μw μf μg μv C hw hf hg hv,
    aestronglyMeasurable_unifC1Bound mode c μw μf μg μv C hw hf hg hv, ?_⟩
  · have hderiv := ((isNRNFProjPathSolution_iff hT mode c (P n) w f g v ω _).mp
      (isNRNFProjPathSolution_nrnfProjSol hT mode c (P n) w f g v ω)).2 t
    rw [hderiv, projVectorField_def]; exact hP_mem n _
  · refine .of_forall fun ω n ↦ ⟨fun t ↦
      ⟨norm_apply_le_solProjPointBound_of_isNRNFProjPathSolution hT mode c w f g v (hP_idem n)
          (isNRNFProjPathSolution_nrnfProjSol hT mode c (P n) w f g v ω) t,
        solProjPointBound_le_unifPointBound mode c w f g v (hC n) t ω⟩,
      norm_toFun_le_solProjC0Bound_of_isNRNFProjPathSolution hT mode c w f g v (hP_idem n)
        (isNRNFProjPathSolution_nrnfProjSol hT mode c (P n) w f g v ω),
      solProjC0Bound_le_unifC0Bound mode c w f g v hT.le (hC n) ω,
      norm_le_solProjC1Bound_of_isNRNFProjPathSolution hT mode c w f g v (hP_idem n)
        (isNRNFProjPathSolution_nrnfProjSol hT mode c (P n) w f g v ω),
      solProjC1Bound_le_unifC1Bound mode c w f g v hT.le (hC n) ω⟩

end ProjectedSolutionBounds

end Papers.arxiv_2505_16343
