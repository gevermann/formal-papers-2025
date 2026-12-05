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

public import Papers.arxiv_2505_16343.Regularity
public import Papers.arxiv_2505_16343.SpatialProjection

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Spatially-Projected `L^p`-Regularity (§6.1)

Formalizes the subspace `C¹([0, T], X_n)` trajectory lifts, projected kernel moment estimates,
and Theorem `thm:LpRegularity_Pn` from Section 6 of *Neural Field Equations with random data*
(`arXiv:2505.16343`, `manuscript.tex:2986-3002`) under standard Lean axioms:

1. **Subspace trajectory lifts (`projC1Sub`, `inclC1Sub`) and projected moments**: continuous
   linear maps between `C¹([0, T], X)` and `C¹([0, T], X_n)`, `L^p` bounds on `κ_{w,n}`,
   `κ_{g,n}`, `κ_{v,n}`, and transfer of exponential kernel moments from `κ_w` to `κ_{w,n}`.
2. **`L^p`-regularity in the spatially-projected problem (`thm:LpRegularity_Pn`)**:
   `memLp_nrnfProjSol_linear_of_hasExponentialKernelMoments`, `lpRegularity_proj_linear`,
   `memLp_nrnfProjSol_nonlinear`, `lpRegularity_proj_nonlinear`, and
   `lpRegularity_proj_nonlinear_of_memLp`.

## Main declarations

* `Papers.arxiv_2505_16343.projC1Sub`, `Papers.arxiv_2505_16343.inclC1Sub`.
* `Papers.arxiv_2505_16343.memLp_κwn`, `Papers.arxiv_2505_16343.memLp_κgn`,
  `Papers.arxiv_2505_16343.memLp_κvn`,
  `Papers.arxiv_2505_16343.memLp_exp_κwn_mul_of_hasExponentialKernelMoments`,
  `Papers.arxiv_2505_16343.memLp_κwn_mul_exp_κwn_mul_of_hasExponentialKernelMoments`.
* `Papers.arxiv_2505_16343.lpRegularity_proj_linear`,
  `Papers.arxiv_2505_16343.lpRegularity_proj_nonlinear`,
  `Papers.arxiv_2505_16343.lpRegularity_proj_nonlinear_of_memLp`.

## Source correspondence

* `thm:LpRegularity_Pn` (`manuscript.tex:2986-3002`): `eLpNorm_exp_κwn_mul_le`,
  `eLpNorm_κwn_mul_exp_κwn_mul_le`, `lpRegularity_proj_linear`, `lpRegularity_proj_nonlinear`,
  `lpRegularity_proj_nonlinear_of_memLp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_16343

universe u

/-! ### Section 1: Subspace `C¹(J, X_n)` lifts and projected kernel moments -/

section SubspaceAndKernelMoments

private theorem norm_compLeftContinuous_le_gen {T : ℝ} {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) (u : C(Set.Icc (0 : ℝ) T, Y)) :
    ‖L.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u‖ ≤ ‖L‖ * ‖u‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg u))).mpr fun t ↦
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) (norm_nonneg L))

private def projC1SubFun {T : ℝ} (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Xn : Submodule ℝ Y) (P : Y →L[ℝ] Y) (hP_mem : ∀ x, P x ∈ Xn)
    (u : ContDiffOneIcc T hT Y) : ContDiffOneIcc T hT Xn where
  toFun := (P.codRestrict Xn hP_mem).compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.toFun
  derivFun := (P.codRestrict Xn hP_mem).compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.derivFun
  hasDerivWithinAt t ht :=
    (P.codRestrict Xn hP_mem).hasFDerivAt.comp_hasDerivWithinAt t (u.hasDerivWithinAt t ht)

/-- Continuous linear lift of `P : Y →L[ℝ] Y` (mapping into `X_n`) to
`C¹([0, T], Y) →L[ℝ] C¹([0, T], X_n)`. -/
def projC1Sub {T : ℝ} (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Xn : Submodule ℝ Y) (P : Y →L[ℝ] Y) (hP_mem : ∀ x, P x ∈ Xn) :
    ContDiffOneIcc T hT Y →L[ℝ] ContDiffOneIcc T hT Xn :=
  LinearMap.mkContinuous
    { toFun := projC1SubFun hT Xn P hP_mem
      map_add' := fun u₁ u₂ ↦ by
        ext t
        change P (u₁ t + u₂ t) = P (u₁ t) + P (u₂ t)
        exact map_add P (u₁ t) (u₂ t)
      map_smul' := fun r u ↦ by
        ext t
        change P (r • u t) = r • P (u t)
        exact map_smul P r (u t) }
    ‖P‖ fun u ↦ by
      rw [ContDiffOneIcc.norm_eq, ContDiffOneIcc.norm_eq]
      have hnorm : ‖P.codRestrict Xn hP_mem‖ ≤ ‖P‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x ↦ P.le_opNorm x
      have h0 := (norm_compLeftContinuous_le_gen (P.codRestrict Xn hP_mem) u.toFun).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u.toFun))
      have h1 := (norm_compLeftContinuous_le_gen (P.codRestrict Xn hP_mem) u.derivFun).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u.derivFun))
      change ‖(P.codRestrict Xn hP_mem).compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.toFun‖ +
          ‖(P.codRestrict Xn hP_mem).compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.derivFun‖ ≤
        ‖P‖ * (‖u.toFun‖ + ‖u.derivFun‖)
      linarith

theorem projC1Sub_def {T : ℝ} (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Xn : Submodule ℝ Y) (P : Y →L[ℝ] Y) (hP_mem : ∀ x, P x ∈ Xn)
    (u : ContDiffOneIcc T hT Y) (t : Set.Icc (0 : ℝ) T) :
    projC1Sub hT Xn P hP_mem u t = P.codRestrict Xn hP_mem (u t) := by
  dsimp [projC1Sub, projC1SubFun]; rfl

@[simp] theorem coe_projC1Sub_apply {T : ℝ} (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (Xn : Submodule ℝ Y) (P : Y →L[ℝ] Y) (hP_mem : ∀ x, P x ∈ Xn)
    (u : ContDiffOneIcc T hT Y) (t : Set.Icc (0 : ℝ) T) :
    (projC1Sub hT Xn P hP_mem u t : Y) = P (u t) := by
  rw [projC1Sub_def]; rfl

private def inclC1SubFun {T : ℝ} (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Xn : Submodule ℝ Y) (u : ContDiffOneIcc T hT Xn) : ContDiffOneIcc T hT Y where
  toFun := Xn.subtypeL.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.toFun
  derivFun := Xn.subtypeL.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.derivFun
  hasDerivWithinAt t ht :=
    Xn.subtypeL.hasFDerivAt.comp_hasDerivWithinAt t (u.hasDerivWithinAt t ht)

/-- Canonical isometric embedding `C¹([0, T], X_n) →L[ℝ] C¹([0, T], Y)` induced by `X_n ⊆ Y`. -/
def inclC1Sub {T : ℝ} (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Xn : Submodule ℝ Y) : ContDiffOneIcc T hT Xn →L[ℝ] ContDiffOneIcc T hT Y :=
  LinearMap.mkContinuous
    { toFun := inclC1SubFun hT Xn
      map_add' := fun u₁ u₂ ↦ by ext t; exact map_add Xn.subtypeL (u₁ t) (u₂ t)
      map_smul' := fun r u ↦ by ext t; exact map_smul Xn.subtypeL r (u t) }
    1 fun u ↦ by
      rw [one_mul, ContDiffOneIcc.norm_eq, ContDiffOneIcc.norm_eq]
      have hnorm : ‖Xn.subtypeL‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [one_mul, Submodule.coe_subtypeL, Submodule.subtype_apply, Submodule.norm_coe]
      have h0 := (norm_compLeftContinuous_le_gen Xn.subtypeL u.toFun).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u.toFun))
      have h1 := (norm_compLeftContinuous_le_gen Xn.subtypeL u.derivFun).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u.derivFun))
      change ‖Xn.subtypeL.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.toFun‖ +
          ‖Xn.subtypeL.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) u.derivFun‖ ≤
        ‖u.toFun‖ + ‖u.derivFun‖
      linarith

@[simp] theorem inclC1Sub_apply {T : ℝ} (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (Xn : Submodule ℝ Y) (u : ContDiffOneIcc T hT Xn) (t : Set.Icc (0 : ℝ) T) :
    inclC1Sub hT Xn u t = (u t : Y) := by
  dsimp [inclC1Sub, inclC1SubFun]; rfl

theorem inclC1Sub_projC1Sub {T : ℝ} (hT : 0 < T) {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (Xn : Submodule ℝ Y) (P : Y →L[ℝ] Y) (hP_mem : ∀ x, P x ∈ Xn)
    (u : ContDiffOneIcc T hT Y) :
    inclC1Sub hT Xn (projC1Sub hT Xn P hP_mem u) = projC1 hT P u := by
  ext t; rw [inclC1Sub_apply, coe_projC1Sub_apply, projC1_apply]

theorem projC1_nrnfProjSol_eq_self {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    {P : PhaseSpace D c →L[ℝ] PhaseSpace D c} (hP_idem : P.comp P = P)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    projC1 hT P (nrnfProjSol hT mode c P w f g v ω) = nrnfProjSol hT mode c P w f g v ω := by
  ext t
  rw [projC1_apply]
  exact proj_apply_eq_of_isNRNFProjPathSolution hT mode c hP_idem w f g v
    (isNRNFProjPathSolution_nrnfProjSol hT mode c P w f g v ω) t

/-- If `w ∈ L^p(Ω_w, W)`, then `κ_{w,n} ∈ L^p(Ω_w, ℝ)` by `prop:kappaEst_Pn`. -/
theorem memLp_κwn {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] {μw : Measure Ωw}
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {w : Ωw → KernelSpace D c} {p : ℝ≥0∞}
    (hw : MemLp w p μw) : MemLp (κwn P w) p μw := by
  refine ((memLp_κw hw).const_mul ‖P‖).mono'
    (aestronglyMeasurable_κwn μw P hw.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (nonneg_κwn P w ω)]
  exact κwn_le_mul_κw P w ω

/-- If `g ∈ L^p(Ω_g, C⁰(J, X))`, then `κ_{g,n} ∈ L^p(Ω_g, ℝ)` by `prop:kappaEst_Pn`. -/
theorem memLp_κgn {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} {c : PhaseChoice} {Ωg : Type*} [MeasurableSpace Ωg] {μg : Measure Ωg}
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {p : ℝ≥0∞} (hg : MemLp g p μg) :
    MemLp (κgn P g) p μg := by
  rw [show κgn P g = fun ω ↦ ‖P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) (g ω)‖ from
    funext (κgn_def P g)]
  exact ((P.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)).comp_memLp' hg).norm

/-- If `v ∈ L^p(Ω_v, X)`, then `κ_{v,n} ∈ L^p(Ω_v, ℝ)` by `prop:kappaEst_Pn`. -/
theorem memLp_κvn {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωv : Type*} [MeasurableSpace Ωv] {μv : Measure Ωv}
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hv : MemLp v p μv) : MemLp (κvn P v) p μv := by
  rw [show κvn P v = fun ω ↦ ‖P (v ω)‖ from funext (κvn_def P v)]
  exact (P.comp_memLp' hv).norm

/-- Exponential moments transfer from `κ_w` to `κ_{w,n}` for `exp(κ_{w,n} t)`. -/
theorem memLp_exp_κwn_mul_of_hasExponentialKernelMoments {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice}
    {Ωw : Type*} [MeasurableSpace Ωw] {μw : Measure Ωw}
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {w : Ωw → KernelSpace D c} {p : ℝ≥0∞}
    (hw_strong : IsStrongRandomVariable μw w) (hw_exp : HasExponentialKernelMoments μw w p)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (fun ω ↦ Real.exp (κwn P w ω * t)) p μw := by
  have hsm : AEStronglyMeasurable (fun ω ↦ Real.exp (κwn P w ω * t)) μw :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).comp_aestronglyMeasurable
      (aestronglyMeasurable_κwn μw P hw_strong)
  refine (hw_exp.memLp_exp (mul_nonneg (norm_nonneg P) ht)).mono' hsm (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  calc κwn P w ω * t ≤ (‖P‖ * κw w ω) * t := mul_le_mul_of_nonneg_right (κwn_le_mul_κw P w ω) ht
    _ = κw w ω * (‖P‖ * t) := by ring

/-- Exponential moments transfer from `κ_w` to `κ_{w,n}` for `κ_{w,n} exp(κ_{w,n} t)`. -/
theorem memLp_κwn_mul_exp_κwn_mul_of_hasExponentialKernelMoments {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice}
    {Ωw : Type*} [MeasurableSpace Ωw] {μw : Measure Ωw}
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {w : Ωw → KernelSpace D c} {p : ℝ≥0∞}
    (hw_strong : IsStrongRandomVariable μw w) (hw_exp : HasExponentialKernelMoments μw w p)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (fun ω ↦ κwn P w ω * Real.exp (κwn P w ω * t)) p μw := by
  have hsm : AEStronglyMeasurable (fun ω ↦ κwn P w ω * Real.exp (κwn P w ω * t)) μw :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_id.mul continuous_const))).comp_aestronglyMeasurable
      (aestronglyMeasurable_κwn μw P hw_strong)
  refine ((hw_exp.memLp_mul_exp (mul_nonneg (norm_nonneg P) ht)).const_mul ‖P‖).mono' hsm
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (nonneg_κwn P w ω) (Real.exp_pos _).le)]
  have hexp_le : Real.exp (κwn P w ω * t) ≤ Real.exp (κw w ω * (‖P‖ * t)) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (κwn_le_mul_κw P w ω) ht).trans_eq
      (by ring))
  calc κwn P w ω * Real.exp (κwn P w ω * t)
      ≤ (‖P‖ * κw w ω) * Real.exp (κw w ω * (‖P‖ * t)) :=
        mul_le_mul (κwn_le_mul_κw P w ω) hexp_le (Real.exp_pos _).le
          (mul_nonneg (norm_nonneg P) (nonneg_κw w ω))
    _ = ‖P‖ * (κw w ω * Real.exp (κw w ω * (‖P‖ * t))) := by ring

/-- Explicit `L^p`-seminorm bound `exp(‖w‖_{L^∞} ‖P_n‖ t)` from `thm:LpRegularity_Pn`. -/
theorem eLpNorm_exp_κwn_mul_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw)
    (p : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun ω ↦ Real.exp (κwn P w ω * t)) p μw ≤
      μw Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal (Real.exp ((eLpNorm w ∞ μw).toReal * ‖P‖ * t)) := by
  have hsm : AEStronglyMeasurable (fun ω ↦ Real.exp (κwn P w ω * t)) μw :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).comp_aestronglyMeasurable
      (aestronglyMeasurable_κwn μw P hw.aestronglyMeasurable)
  refine eLpNorm_le_of_ae_bound hsm ?_
  filter_upwards [ae_κw_le_eLpNorm_top μw hw] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  calc κwn P w ω * t ≤ (‖P‖ * κw w ω) * t := mul_le_mul_of_nonneg_right (κwn_le_mul_κw P w ω) ht
    _ ≤ (‖P‖ * (eLpNorm w ∞ μw).toReal) * t := by gcongr
    _ = (eLpNorm w ∞ μw).toReal * ‖P‖ * t := by ring

/-- Explicit `L^p`-seminorm bound for `κ_{w,n} exp(κ_{w,n} t)` under `w ∈ L^∞`. -/
theorem eLpNorm_κwn_mul_exp_κwn_mul_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c) {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw)
    (p : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun ω ↦ κwn P w ω * Real.exp (κwn P w ω * t)) p μw ≤
      μw Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal
        (‖P‖ * (eLpNorm w ∞ μw).toReal * Real.exp ((eLpNorm w ∞ μw).toReal * ‖P‖ * t)) := by
  have hsm : AEStronglyMeasurable (fun ω ↦ κwn P w ω * Real.exp (κwn P w ω * t)) μw :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_id.mul continuous_const))).comp_aestronglyMeasurable
      (aestronglyMeasurable_κwn μw P hw.aestronglyMeasurable)
  refine eLpNorm_le_of_ae_bound hsm ?_
  filter_upwards [ae_κw_le_eLpNorm_top μw hw] with ω hω
  rw [Real.norm_of_nonneg (mul_nonneg (nonneg_κwn P w ω) (Real.exp_pos _).le)]
  have hκ : κwn P w ω ≤ ‖P‖ * (eLpNorm w ∞ μw).toReal :=
    (κwn_le_mul_κw P w ω).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg P))
  have hexp : Real.exp (κwn P w ω * t) ≤ Real.exp ((eLpNorm w ∞ μw).toReal * ‖P‖ * t) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hκ ht).trans_eq (by ring))
  exact (mul_le_mul hκ hexp (Real.exp_pos _).le (mul_nonneg (norm_nonneg P)
    ENNReal.toReal_nonneg)).trans_eq (by ring)

end SubspaceAndKernelMoments

/-! ### Section 2: Projected bound regularity and `thm:LpRegularity_Pn` -/

section ProjectedLpRegularity

/-- Projected `C⁰` bound `M_{0,n} ∈ L^p(Ω)` in the linear case under exponential moments. -/
theorem memLp_solProjC0Bound_linear_of_hasExponentialKernelMoments
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hw_strong : IsStrongRandomVariable μw w) (hw_exp : HasExponentialKernelMoments μw w p)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (solProjC0Bound .linear c P w f g v) p (eventMeasure .linear μw μf μg μv) := by
  have hgκ : MemLp (κgn P g) p μg := memLp_κgn P hg
  have hvκ : MemLp (κvn P v) p μv := memLp_κvn P hv
  have hgv : MemLp (fun z : Ωg × Ωv ↦ κvn P v z.2 + κgn P g z.1 * T) p (μg.prod μv) :=
    (hvκ.comp_measurePreserving measurePreserving_snd).add
      ((hgκ.comp_measurePreserving measurePreserving_fst).mul_const T)
  have hprod := memLp_mul_prod_of_memLp
    (memLp_exp_κwn_mul_of_hasExponentialKernelMoments P hw_strong hw_exp hT.le) hgv
  have heq : (fun z : Ωw × (Ωg × Ωv) ↦
      Real.exp (κwn P w z.1 * T) * (κvn P v z.2.2 + κgn P g z.2.1 * T)) =
      solProjC0Bound .linear c P w f g v := by
    ext ω; rw [solProjC0Bound_linear, mul_comm]; rfl
  rwa [← heq]

/-- Projected `C¹` bound `M_{1,n} ∈ L^p(Ω)` in the linear case under exponential moments. -/
theorem memLp_solProjC1Bound_linear_of_hasExponentialKernelMoments
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hw_strong : IsStrongRandomVariable μw w) (hw_exp : HasExponentialKernelMoments μw w p)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (solProjC1Bound .linear c P w f g v) p (eventMeasure .linear μw μf μg μv) := by
  have hgκ : MemLp (κgn P g) p μg := memLp_κgn P hg
  have hvκ : MemLp (κvn P v) p μv := memLp_κvn P hv
  have hg_ev : MemLp (fun ω : EventOmega .linear Ωw Ωf Ωg Ωv ↦ κgn P g (eventG .linear ω)) p
      (eventMeasure .linear μw μf μg μv) :=
    hgκ.comp_measurePreserving (measurePreserving_eventG .linear μw μf μg μv)
  have hc0 : MemLp (fun ω : EventOmega .linear Ωw Ωf Ωg Ωv ↦
      2 * solProjC0Bound .linear c P w f g v ω) p (eventMeasure .linear μw μf μg μv) :=
    (memLp_solProjC0Bound_linear_of_hasExponentialKernelMoments hT c μw μf μg μv P f
      hw_strong hw_exp hg hv).const_mul 2
  have hgv : MemLp (fun z : Ωg × Ωv ↦ κvn P v z.2 + κgn P g z.1 * T) p (μg.prod μv) :=
    (hvκ.comp_measurePreserving measurePreserving_snd).add
      ((hgκ.comp_measurePreserving measurePreserving_fst).mul_const T)
  have hmul : MemLp (fun ω : EventOmega .linear Ωw Ωf Ωg Ωv ↦
      (κwn P w (eventW .linear ω) * Real.exp (κwn P w (eventW .linear ω) * T)) *
        (κvn P v (eventV .linear ω) + κgn P g (eventG .linear ω) * T))
      p (eventMeasure .linear μw μf μg μv) :=
    memLp_mul_prod_of_memLp
      (memLp_κwn_mul_exp_κwn_mul_of_hasExponentialKernelMoments P hw_strong hw_exp hT.le) hgv
  have hsum := hg_ev.add (hc0.add hmul)
  have heq : (fun ω : EventOmega .linear Ωw Ωf Ωg Ωv ↦
      κgn P g (eventG .linear ω) + (2 * solProjC0Bound .linear c P w f g v ω +
        (κwn P w (eventW .linear ω) * Real.exp (κwn P w (eventW .linear ω) * T)) *
          (κvn P v (eventV .linear ω) + κgn P g (eventG .linear ω) * T))) =
      solProjC1Bound .linear c P w f g v := by
    ext ω; rw [solProjC1Bound_linear, solProjC0Bound_linear]; ring
  rw [← heq]; exact hsum

/-- Projected `C⁰` bound `M_{0,n} ∈ L^p(Ω)` in the nonlinear case. -/
theorem memLp_solProjC0Bound_nonlinear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hw : MemLp w p μw) (hf : MemLp (fun ω ↦ (f ω).toBCF) p μf)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (solProjC0Bound .nonlinear c P w f g v) p (eventMeasure .nonlinear μw μf μg μv) := by
  have hwκ : MemLp (κwn P w) p μw := memLp_κwn P hw
  have hfκ : MemLp (κf f) p μf := memLp_κf_of_memLp_toBCF hf
  have hgκ : MemLp (κgn P g) p μg := memLp_κgn P hg
  have hvκ : MemLp (κvn P v) p μv := memLp_κvn P hv
  have hwf : MemLp (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
      κwn P w (eventW .nonlinear ω) * κf f (eventF ω)) p
      (eventMeasure .nonlinear μw μf μg μv) :=
    memLp_mul_prod_of_memLp hwκ (hfκ.comp_measurePreserving measurePreserving_fst)
  have hDwf : MemLp (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
      κD D * κwn P w (eventW .nonlinear ω) * κf f (eventF ω)) p
      (eventMeasure .nonlinear μw μf μg μv) := by
    have hmul := hwf.const_mul (κD D)
    rwa [show (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
        κD D * (κwn P w (eventW .nonlinear ω) * κf f (eventF ω))) =
        fun ω ↦ κD D * κwn P w (eventW .nonlinear ω) * κf f (eventF ω) by
      ext ω; rw [mul_assoc]] at hmul
  have hg_ev : MemLp (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
      κgn P g (eventG .nonlinear ω)) p (eventMeasure .nonlinear μw μf μg μv) :=
    hgκ.comp_measurePreserving (measurePreserving_eventG .nonlinear μw μf μg μv)
  have hv_ev : MemLp (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
      κvn P v (eventV .nonlinear ω)) p (eventMeasure .nonlinear μw μf μg μv) :=
    hvκ.comp_measurePreserving (measurePreserving_eventV .nonlinear μw μf μg μv)
  have hsum := (hv_ev.add (hg_ev.add hDwf)).const_mul 2
  have hmeas : AEStronglyMeasurable (solProjC0Bound .nonlinear c P w f g v)
      (eventMeasure .nonlinear μw μf μg μv) :=
    ((aestronglyMeasurable_const (b := (2 : ℝ))).mul
      (continuous_max.comp_aestronglyMeasurable
        (hv_ev.aestronglyMeasurable.prodMk (hg_ev.add hDwf).aestronglyMeasurable))).congr
      (.of_forall fun ω ↦ (solProjC0Bound_nonlinear c P w f g v ω).symm)
  refine hsum.mono' hmeas (.of_forall fun ω ↦ ?_)
  rw [solProjC0Bound_nonlinear]
  have ha := nonneg_κvn P v (eventV .nonlinear ω)
  have hb : 0 ≤ κgn P g (eventG .nonlinear ω) +
      κD D * κwn P w (eventW .nonlinear ω) * κf f (eventF ω) := by
    have := (pos_κD D).le; have := nonneg_κgn P g (eventG .nonlinear ω)
    have := nonneg_κwn P w (eventW .nonlinear ω); have := nonneg_κf f (eventF ω); positivity
  rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (le_max_of_le_left ha))]
  exact mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)) (by norm_num)

/-- Projected `C¹` bound `M_{1,n} ∈ L^p(Ω)` in the nonlinear case. -/
theorem memLp_solProjC1Bound_nonlinear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hw : MemLp w p μw) (hf : MemLp (fun ω ↦ (f ω).toBCF) p μf)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (solProjC1Bound .nonlinear c P w f g v) p (eventMeasure .nonlinear μw μf μg μv) := by
  have hm0 := memLp_solProjC0Bound_nonlinear c μw μf μg μv P hw hf hg hv
  have hg_ev : MemLp (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
      κgn P g (eventG .nonlinear ω)) p (eventMeasure .nonlinear μw μf μg μv) :=
    (memLp_κgn P hg).comp_measurePreserving (measurePreserving_eventG .nonlinear μw μf μg μv)
  have hwf : MemLp (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
      κwn P w (eventW .nonlinear ω) * κf f (eventF ω)) p
      (eventMeasure .nonlinear μw μf μg μv) :=
    memLp_mul_prod_of_memLp (memLp_κwn P hw)
      ((memLp_κf_of_memLp_toBCF hf).comp_measurePreserving measurePreserving_fst)
  have hDwf : MemLp (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
      κD D * κwn P w (eventW .nonlinear ω) * κf f (eventF ω)) p
      (eventMeasure .nonlinear μw μf μg μv) := by
    have hmul := hwf.const_mul (κD D)
    rwa [show (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
        κD D * (κwn P w (eventW .nonlinear ω) * κf f (eventF ω))) =
        fun ω ↦ κD D * κwn P w (eventW .nonlinear ω) * κf f (eventF ω) by
      ext ω; rw [mul_assoc]] at hmul
  have hsum := ((hm0.const_mul 2).add hg_ev).add hDwf
  have heq : (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
      2 * solProjC0Bound .nonlinear c P w f g v ω + κgn P g (eventG .nonlinear ω) +
        κD D * κwn P w (eventW .nonlinear ω) * κf f (eventF ω)) =
      solProjC1Bound .nonlinear c P w f g v := by
    ext ω; rw [solProjC1Bound_nonlinear]
  rw [← heq]; exact hsum

/-- Linear exponential-moment regularity in the spatially-projected problem (`L = 1`): under
`HasExponentialKernelMoments`, `g ∈ L^p`, and `v ∈ L^p`, `nrnfProjSol` and every solution to
`eq:NRNFOp_Pn` belong to `L^p(Ω, C¹(J, X))`, `L^p(Ω, C⁰(J, X))`, `L^p(Ω, C¹(J, X_n))`, and
`L^p(Ω, C⁰(J, X_n))` for every `p : ℝ≥0∞`. -/
theorem memLp_nrnfProjSol_linear_of_hasExponentialKernelMoments
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hw_strong : IsStrongRandomVariable μw w) (hw_exp : HasExponentialKernelMoments μw w p)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (nrnfProjSol hT .linear c P w f g v) p (eventMeasure .linear μw μf μg μv) ∧
    MemLp (fun ω ↦ (nrnfProjSol hT .linear c P w f g v ω).toFun) p
      (eventMeasure .linear μw μf μg μv) ∧
    MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .linear c P w f g v ω)) p
      (eventMeasure .linear μw μf μg μv) ∧
    MemLp (fun ω ↦ (projC1Sub hT Xn P hP_mem (nrnfProjSol hT .linear c P w f g v ω)).toFun) p
      (eventMeasure .linear μw μf μg μv) ∧
    ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFProjSolution hT .linear c μw μf μg μv P w f g v u →
      MemLp u p (eventMeasure .linear μw μf μg μv) ∧
      MemLp (fun ω ↦ (u ω).toFun) p (eventMeasure .linear μw μf μg μv) ∧
      MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (u ω)) p (eventMeasure .linear μw μf μg μv) := by
  have hf_vac : ModelMode.linear = .nonlinear → IsStrongRandomVariable μf f := fun h ↦ by cases h
  have hsol := isNRNFProjSolution_nrnfProjSol hT .linear c μw μf μg μv P
    hw_strong hf_vac hg.aestronglyMeasurable hv.aestronglyMeasurable
  have hc0_bdd := memLp_solProjC0Bound_linear_of_hasExponentialKernelMoments hT c μw μf μg μv P f
    hw_strong hw_exp hg hv
  have hc1_bdd := memLp_solProjC1Bound_linear_of_hasExponentialKernelMoments hT c μw μf μg μv P f
    hw_strong hw_exp hg hv
  have hc1_nrnf : MemLp (nrnfProjSol hT .linear c P w f g v) p (eventMeasure .linear μw μf μg μv) :=
    hc1_bdd.mono' (aestronglyMeasurable_nrnfProjSol hT .linear c μw μf μg μv P
      hw_strong hf_vac hg.aestronglyMeasurable hv.aestronglyMeasurable)
      (ae_norm_le_solProjC1Bound hT .linear c μw μf μg μv hP_idem hsol)
  have hc0_nrnf : MemLp (fun ω ↦ (nrnfProjSol hT .linear c P w f g v ω).toFun) p
      (eventMeasure .linear μw μf μg μv) :=
    hc0_bdd.mono' (aestronglyMeasurable_nrnfProjSol_toFun hT .linear c μw μf μg μv P
      hw_strong hf_vac hg.aestronglyMeasurable hv.aestronglyMeasurable)
      (ae_norm_toFun_le_solProjC0Bound hT .linear c μw μf μg μv hP_idem hsol)
  have hc1_sub : MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .linear c P w f g v ω)) p
      (eventMeasure .linear μw μf μg μv) :=
    (projC1Sub hT Xn P hP_mem).comp_memLp' hc1_nrnf
  have hc0_sub : MemLp
      (fun ω ↦ (projC1Sub hT Xn P hP_mem (nrnfProjSol hT .linear c P w f g v ω)).toFun) p
      (eventMeasure .linear μw μf μg μv) :=
    (ContDiffOneIcc.toC0CLM (T := T) (hT := hT) (Y := Xn)).comp_memLp' hc1_sub
  refine ⟨hc1_nrnf, hc0_nrnf, hc1_sub, hc0_sub, fun u hu ↦ ?_⟩
  have hae := nrnfProjSol_ae_unique hT .linear c μw μf μg μv P hu
  exact ⟨hc1_nrnf.ae_eq hae.symm,
    hc0_nrnf.ae_eq (hae.symm.mono fun _ hω ↦ congrArg ContDiffOneIcc.toFun hω),
    (projC1Sub hT Xn P hP_mem).comp_memLp' (hc1_nrnf.ae_eq hae.symm)⟩

/-- **Theorem `thm:LpRegularity_Pn` (part 1, linear case)**: under the linear hypotheses of
`thm:LpRegularity`, the unique solution `u_n` to `eq:NRNFOp_Pn` lies in `L^p(Ω, C¹(J, X))`,
`L^p(Ω, C⁰(J, X))`, `L^p(Ω, C¹(J, X_n))`, and `L^p(Ω, C⁰(J, X_n))`. -/
theorem lpRegularity_proj_linear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (_hp1 : 1 ≤ p) (_hptop : p ≠ ∞)
    (hw : MemLp w ∞ μw) (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (nrnfProjSol hT .linear c P w f g v) p (eventMeasure .linear μw μf μg μv) ∧
    MemLp (fun ω ↦ (nrnfProjSol hT .linear c P w f g v ω).toFun) p
      (eventMeasure .linear μw μf μg μv) ∧
    MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .linear c P w f g v ω)) p
      (eventMeasure .linear μw μf μg μv) ∧
    MemLp (fun ω ↦ (projC1Sub hT Xn P hP_mem (nrnfProjSol hT .linear c P w f g v ω)).toFun) p
      (eventMeasure .linear μw μf μg μv) ∧
    ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFProjSolution hT .linear c μw μf μg μv P w f g v u →
      MemLp u p (eventMeasure .linear μw μf μg μv) ∧
      MemLp (fun ω ↦ (u ω).toFun) p (eventMeasure .linear μw μf μg μv) ∧
      MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (u ω)) p (eventMeasure .linear μw μf μg μv) :=
  memLp_nrnfProjSol_linear_of_hasExponentialKernelMoments hT c μw μf μg μv Xn hP_mem hP_idem f
    hw.aestronglyMeasurable (hasExponentialKernelMoments_of_memLp_top μw hw p) hg hv

/-- General-exponent `L^p`-regularity of the projected nonlinear solution (`L = 0`). -/
theorem memLp_nrnfProjSol_nonlinear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hw : MemLp w p μw) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf) (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (nrnfProjSol hT .nonlinear c P w f g v) p (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ (nrnfProjSol hT .nonlinear c P w f g v ω).toFun) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω)) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ (projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω)).toFun) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFProjSolution hT .nonlinear c μw μf μg μv P w f g v u →
      MemLp u p (eventMeasure .nonlinear μw μf μg μv) ∧
      MemLp (fun ω ↦ (u ω).toFun) p (eventMeasure .nonlinear μw μf μg μv) ∧
      MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (u ω)) p (eventMeasure .nonlinear μw μf μg μv) := by
  have hsol := isNRNFProjSolution_nrnfProjSol hT .nonlinear c μw μf μg μv P
    hw.aestronglyMeasurable (fun _ ↦ hf_strong) hg.aestronglyMeasurable hv.aestronglyMeasurable
  have hc0_bdd := memLp_solProjC0Bound_nonlinear c μw μf μg μv P hw hf_bcf hg hv
  have hc1_bdd := memLp_solProjC1Bound_nonlinear c μw μf μg μv P hw hf_bcf hg hv
  have hc1_nrnf : MemLp (nrnfProjSol hT .nonlinear c P w f g v) p
      (eventMeasure .nonlinear μw μf μg μv) :=
    hc1_bdd.mono' (aestronglyMeasurable_nrnfProjSol hT .nonlinear c μw μf μg μv P
      hw.aestronglyMeasurable (fun _ ↦ hf_strong) hg.aestronglyMeasurable hv.aestronglyMeasurable)
      (ae_norm_le_solProjC1Bound hT .nonlinear c μw μf μg μv hP_idem hsol)
  have hc0_nrnf : MemLp (fun ω ↦ (nrnfProjSol hT .nonlinear c P w f g v ω).toFun) p
      (eventMeasure .nonlinear μw μf μg μv) :=
    hc0_bdd.mono' (aestronglyMeasurable_nrnfProjSol_toFun hT .nonlinear c μw μf μg μv P
      hw.aestronglyMeasurable (fun _ ↦ hf_strong) hg.aestronglyMeasurable hv.aestronglyMeasurable)
      (ae_norm_toFun_le_solProjC0Bound hT .nonlinear c μw μf μg μv hP_idem hsol)
  have hc1_sub : MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω))
      p (eventMeasure .nonlinear μw μf μg μv) :=
    (projC1Sub hT Xn P hP_mem).comp_memLp' hc1_nrnf
  have hc0_sub : MemLp
      (fun ω ↦ (projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω)).toFun) p
      (eventMeasure .nonlinear μw μf μg μv) :=
    (ContDiffOneIcc.toC0CLM (T := T) (hT := hT) (Y := Xn)).comp_memLp' hc1_sub
  refine ⟨hc1_nrnf, hc0_nrnf, hc1_sub, hc0_sub, fun u hu ↦ ?_⟩
  have hae := nrnfProjSol_ae_unique hT .nonlinear c μw μf μg μv P hu
  exact ⟨hc1_nrnf.ae_eq hae.symm,
    hc0_nrnf.ae_eq (hae.symm.mono fun _ hω ↦ congrArg ContDiffOneIcc.toFun hω),
    (projC1Sub hT Xn P hP_mem).comp_memLp' (hc1_nrnf.ae_eq hae.symm)⟩

/-- **Theorem `thm:LpRegularity_Pn` (part 2, nonlinear case)**: under the nonlinear hypotheses of
`thm:LpRegularity`, the unique solution `u_n` to `eq:NRNFOp_Pn` lies in `L^p(Ω, C¹(J, X))`,
`L^p(Ω, C⁰(J, X))`, `L^p(Ω, C¹(J, X_n))`, and `L^p(Ω, C⁰(J, X_n))`. -/
theorem lpRegularity_proj_nonlinear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (_hp1 : 1 ≤ p) (_hptop : p ≠ ∞)
    (hw : MemLp w p μw) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf) (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (nrnfProjSol hT .nonlinear c P w f g v) p (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ (nrnfProjSol hT .nonlinear c P w f g v ω).toFun) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω)) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ (projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω)).toFun) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFProjSolution hT .nonlinear c μw μf μg μv P w f g v u →
      MemLp u p (eventMeasure .nonlinear μw μf μg μv) ∧
      MemLp (fun ω ↦ (u ω).toFun) p (eventMeasure .nonlinear μw μf μg μv) ∧
      MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (u ω)) p (eventMeasure .nonlinear μw μf μg μv) :=
  memLp_nrnfProjSol_nonlinear hT c μw μf μg μv Xn hP_mem hP_idem hw hf_strong hf_bcf hg hv

/-- Corollary of `lpRegularity_proj_nonlinear` assuming `f ∈ L^p(Ω_f, BC¹(ℝ))`. -/
theorem lpRegularity_proj_nonlinear_of_memLp
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w p μw) (hf : MemLp f p μf) (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (nrnfProjSol hT .nonlinear c P w f g v) p (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ (nrnfProjSol hT .nonlinear c P w f g v ω).toFun) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω)) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ (projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω)).toFun) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFProjSolution hT .nonlinear c μw μf μg μv P w f g v u →
      MemLp u p (eventMeasure .nonlinear μw μf μg μv) ∧
      MemLp (fun ω ↦ (u ω).toFun) p (eventMeasure .nonlinear μw μf μg μv) ∧
      MemLp (fun ω ↦ projC1Sub hT Xn P hP_mem (u ω)) p (eventMeasure .nonlinear μw μf μg μv) :=
  lpRegularity_proj_nonlinear hT c μw μf μg μv Xn hP_mem hP_idem hp1 hptop hw
    hf.aestronglyMeasurable (memLp_toBCF_of_memLp hf) hg hv

end ProjectedLpRegularity

end Papers.arxiv_2505_16343
