module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, C. Yalçın Kaya,
   "Probability Density Estimation via Optimal Control", arXiv:2510.00835 (v1),
   https://arxiv.org/abs/2510.00835. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00835.Defs

import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Real

/-!
# Multistage Maximum Principle, Normality, and Control Jumps

Multistage Pontryagin maximum principle, normality lemma, and control-jump structure for Problem
`(OCP)` in Markus Hegland and C. Yalçın Kaya, *Probability Density Estimation via Optimal Control*
(`arXiv:2510.00835v1`, `densities.tex`, Section 3, lines 242–342).
Direct variational derivation and `W^{1,∞}` adjoint reconstruction reside in
`Papers.arxiv_2510_00835.VariationalAdjoint`.

## Main declarations

- **Stage concatenation & `L^∞` rescaling**: `concatStages`, `concatStages_def`,
  `concatStages_zero`, `concatStages_one`, `concatStages_eq_evalAt_of_mem_Ioc`,
  `concatStages_eq_evalAt_of_mem_Ioo`, `concatStages_samplePt`,
  `tendsto_concatStages_nhdsLT_samplePt`, `tendsto_concatStages_nhdsGT_samplePt`,
  `concatStages_stageRescaleW1Inf`, `stageRescaleLInf`, `stageRescaleLInf_ae`.
- **Adjoint systems `(8a)–(8f)` & `(9a)–(9e)`**: `IsStageAdjointSystem`,
  `IsGeneralAdjointSystem`, `hasStageContinuity_lam1_of_isStageAdjointSystem`,
  `lam1_eq_const_of_isStageAdjointSystem`,
  `isGeneralAdjointSystem_iff_isStageAdjointSystem`,
  `exists_gamma_isGeneralAdjointSystem_of_isStageAdjointSystem`,
  `ae_hasDerivAt_concatStages_of_isGeneralAdjointSystem`.
- **Multistage rescaling & gluing**: `stageRescale_isOCPAdmissible`,
  `continuousOn_concatStages_of_hasStageContinuity`,
  `exists_w1inf_of_hasStageContinuity`, `exists_isOCPAdmissible_of_stageStates`.
- **Normality & Remark 1**: `normality_of_isGeneralAdjointSystem`,
  `normality_of_isStageAdjointSystem`, `normality_of_unscaledJump_generalAdjoint`,
  `normality_of_unscaledJump_stageAdjoint`, `normality_of_unscaledJump_of_pos_samples`,
  `jump_control_of_normality`.

## Source correspondence

- `densities.tex` (`arXiv:2510.00835v1`, Section 2, lines 222–239):
  multistage rescaling and junction continuity (`stageRescale_isOCPAdmissible`,
  `continuousOn_concatStages_of_hasStageContinuity`, `exists_w1inf_of_hasStageContinuity`,
  `exists_isOCPAdmissible_of_stageStates`).
- `densities.tex` (`arXiv:2510.00835v1`, Section 3, lines 242–342):
  `(8a)–(8f)` (`IsStageAdjointSystem`, `hasStageContinuity_lam1_of_isStageAdjointSystem`),
  `(9a)–(9e)` (`concatStages`, `IsGeneralAdjointSystem`,
  `isGeneralAdjointSystem_iff_isStageAdjointSystem`,
  `ae_hasDerivAt_concatStages_of_isGeneralAdjointSystem`), `\label{lem:normal}`
  (`normality_of_*`), and Remark 1 (`jump_control_of_normality`).

## Formalization notes

Formalization notes on `densities.tex` (`arXiv:2510.00835v1`,
lines 264–335):
- Line 265 writes `\lambda^{[i]}(t) = (\lambda_0, \lambda_1^{[i]}(s), \lambda_2^{[i]}(s))`
  with `t` for the stage coordinate `s`.
- `(8b)` (`\label{adjoint2}`, lines 273–276) omits `\tau_i` and writes `w(s)` for
  `w(t_{i-1} + s \tau_i)`, matching the stage Hamiltonian in line 249.
- `(8d)` (`\label{bc}`, lines 279–280) writes `i = 1, n` for `\lambda_2^{[1]}(0) = 0` and
  `\lambda_2^{[n+1]}(1) = 0` on the `n + 1` stages.
- `(8e)` (`\label{jump}`, line 281) and `(9d)` (`\label{adjoint2b}`, line 321) write `+ 1/\alpha`
  before `\lambda_0 > 0` is proved; the general Pontryagin jump is `+\lambda_0 / \alpha`. Both
  variants still force `\lambda_0 > 0`, and coincide once normalized to `\lambda_0 = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00835

open MeasureTheory Set Filter TopologicalSpace
open scoped BigOperators ENNReal Topology

/-! ### 1. Stage Concatenation and `L^∞` Stage Rescaling -/

/-- Concatenate stagewise `W^{1,∞}(0, 1)` functions `lam i` onto `[0, 1]` using the left-limit
convention on `(t_i, t_{i+1}]` and stage `0` at `t = 0` (clamped off `[0, 1]`). -/
@[expose] def concatStages {n : ℕ} (g : SampleGrid n) (lam : Fin (n + 1) → DensityW1Inf)
    (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Ioc (0 : ℝ) 1 then
    let i := (g.isStrictIntervalSubdivision.isIntervalSubdivision.existsUnique_mem_Ioc ht).choose
    evalAt (lam i) (g.stageCoord i t)
  else if t ≤ 0 then evalAt (lam 0) 0
  else evalAt (lam (Fin.last n)) 1

theorem concatStages_def {n : ℕ} (g : SampleGrid n) (lam : Fin (n + 1) → DensityW1Inf)
    (t : ℝ) :
    concatStages g lam t = if ht : t ∈ Set.Ioc (0 : ℝ) 1 then
      let i := (g.isStrictIntervalSubdivision.isIntervalSubdivision.existsUnique_mem_Ioc ht).choose
      evalAt (lam i) (g.stageCoord i t)
    else if t ≤ 0 then evalAt (lam 0) 0 else evalAt (lam (Fin.last n)) 1 := rfl

@[simp, grind =] theorem concatStages_zero {n : ℕ} (g : SampleGrid n)
    (lam : Fin (n + 1) → DensityW1Inf) : concatStages g lam 0 = evalAt (lam 0) 0 := by
  rw [concatStages_def]; split_ifs with h0 hle
  · exact absurd h0.1 (lt_irrefl 0)
  · rfl
  · exact absurd le_rfl hle

/-- On `(t_i, t_{i+1}]`, `concatStages g lam t` equals `evalAt (lam i) (g.stageCoord i t)`. -/
theorem concatStages_eq_evalAt_of_mem_Ioc {n : ℕ} (g : SampleGrid n)
    (lam : Fin (n + 1) → DensityW1Inf) {i : Fin (n + 1)} {t : ℝ}
    (ht : t ∈ Set.Ioc (g.pts i.castSucc) (g.pts i.succ)) :
    concatStages g lam t = evalAt (lam i) (g.stageCoord i t) := by
  have ht01 : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨(g.pts_mem_Icc i.castSucc).1.trans_lt ht.1, ht.2.trans (g.pts_mem_Icc i.succ).2⟩
  rw [concatStages_def, dite_eq_left_of_eq_true (eq_true ht01)]
  have huniq := g.isStrictIntervalSubdivision.isIntervalSubdivision.existsUnique_mem_Ioc ht01
  exact congrArg (fun j ↦ evalAt (lam j) (g.stageCoord j t)) (huniq.choose_spec.2 i ht).symm

/-- On `(t_i, t_{i+1})`, `concatStages g lam t` equals `evalAt (lam i) (g.stageCoord i t)`. -/
theorem concatStages_eq_evalAt_of_mem_Ioo {n : ℕ} (g : SampleGrid n)
    (lam : Fin (n + 1) → DensityW1Inf) {i : Fin (n + 1)} {t : ℝ}
    (ht : t ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ)) :
    concatStages g lam t = evalAt (lam i) (g.stageCoord i t) :=
  concatStages_eq_evalAt_of_mem_Ioc g lam (Set.Ioo_subset_Ioc_self ht)

@[simp, grind =] theorem concatStages_one {n : ℕ} (g : SampleGrid n)
    (lam : Fin (n + 1) → DensityW1Inf) : concatStages g lam 1 = evalAt (lam (Fin.last n)) 1 := by
  have hmem : (1 : ℝ) ∈ Set.Ioc (g.pts (Fin.last n).castSucc) (g.pts (Fin.last n).succ) := by
    rw [Fin.succ_last, g.pts_last_eq]
    exact ⟨g.pts_last_eq ▸ g.strictMono (Fin.castSucc_lt_last (Fin.last n)), le_rfl⟩
  have h1 : g.stageCoord (Fin.last n) 1 = 1 := by
    nth_rw 1 [← g.pts_last_eq, ← Fin.succ_last]; exact g.stageCoord_right (Fin.last n)
  rw [concatStages_eq_evalAt_of_mem_Ioc g lam hmem, h1]

@[simp, grind =] theorem concatStages_samplePt {n : ℕ} (g : SampleGrid n)
    (lam : Fin (n + 1) → DensityW1Inf) (j : Fin n) :
    concatStages g lam (g.samplePt j) = evalAt (lam j.castSucc) 1 := by
  have hmem : g.samplePt j ∈ Set.Ioc (g.pts j.castSucc.castSucc) (g.pts j.castSucc.succ) := by
    rw [g.samplePt_eq_pts_castSucc_succ]; exact ⟨g.strictMono j.castSucc.castSucc_lt_succ, le_rfl⟩
  rw [concatStages_eq_evalAt_of_mem_Ioc g lam hmem, g.samplePt_eq_pts_castSucc_succ,
    g.stageCoord_right]

private lemma continuous_evalAt_stageCoord {n : ℕ} (g : SampleGrid n)
    (lam : Fin (n + 1) → DensityW1Inf) (i : Fin (n + 1)) :
    Continuous (fun t ↦ evalAt (lam i) (g.stageCoord i t)) := by
  refine (continuous_evalAt (lam i)).comp ?_
  rw [show g.stageCoord i = fun t ↦ (t - g.pts i.castSucc) / g.stageDuration i from
    funext (g.stageCoord_def i)]
  fun_prop

/-- Left limit of `concatStages g lam` at interior sample point `g.samplePt j`. -/
theorem tendsto_concatStages_nhdsLT_samplePt {n : ℕ} (g : SampleGrid n)
    (lam : Fin (n + 1) → DensityW1Inf) (j : Fin n) :
    Filter.Tendsto (concatStages g lam) (𝓝[<] (g.samplePt j))
      (𝓝 (evalAt (lam j.castSucc) 1)) := by
  have hpt : evalAt (lam j.castSucc) (g.stageCoord j.castSucc (g.samplePt j)) =
      evalAt (lam j.castSucc) 1 := by rw [g.samplePt_eq_pts_castSucc_succ, g.stageCoord_right]
  have htend : Filter.Tendsto (fun t ↦ evalAt (lam j.castSucc) (g.stageCoord j.castSucc t))
      (𝓝[<] (g.samplePt j)) (𝓝 (evalAt (lam j.castSucc) 1)) := by
    rw [← hpt]
    exact (continuous_evalAt_stageCoord g lam j.castSucc).continuousAt.mono_left
      nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hlt : g.pts j.castSucc.castSucc < g.samplePt j := by
    rw [g.samplePt_eq_pts_castSucc_succ]; exact g.strictMono j.castSucc.castSucc_lt_succ
  filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
  exact (concatStages_eq_evalAt_of_mem_Ioo g lam
    ⟨ht.1, (g.samplePt_eq_pts_castSucc_succ j) ▸ ht.2⟩).symm

/-- Right limit of `concatStages g lam` at interior sample point `g.samplePt j`. -/
theorem tendsto_concatStages_nhdsGT_samplePt {n : ℕ} (g : SampleGrid n)
    (lam : Fin (n + 1) → DensityW1Inf) (j : Fin n) :
    Filter.Tendsto (concatStages g lam) (𝓝[>] (g.samplePt j))
      (𝓝 (evalAt (lam j.succ) 0)) := by
  have hpt : evalAt (lam j.succ) (g.stageCoord j.succ (g.samplePt j)) =
      evalAt (lam j.succ) 0 := by rw [g.samplePt_def, g.stageCoord_left]
  have htend : Filter.Tendsto (fun t ↦ evalAt (lam j.succ) (g.stageCoord j.succ t))
      (𝓝[>] (g.samplePt j)) (𝓝 (evalAt (lam j.succ) 0)) := by
    rw [← hpt]
    exact (continuous_evalAt_stageCoord g lam j.succ).continuousAt.mono_left
      nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hgt : g.samplePt j < g.pts j.succ.succ := by
    rw [g.samplePt_def]; exact g.strictMono j.succ.castSucc_lt_succ
  filter_upwards [Ioo_mem_nhdsGT hgt] with t ht
  exact (concatStages_eq_evalAt_of_mem_Ioo g lam ⟨(g.samplePt_def j) ▸ ht.1, ht.2⟩).symm

@[simp] theorem concatStages_neg {n : ℕ} (g : SampleGrid n)
    (lam : Fin (n + 1) → DensityW1Inf) (t : ℝ) :
    concatStages g (fun i ↦ -lam i) t = -concatStages g lam t := by
  rw [concatStages_def, concatStages_def]; split_ifs <;> simp only [evalAt_neg]

@[simp] theorem concatStages_smul {n : ℕ} (g : SampleGrid n) (c : ℝ)
    (lam : Fin (n + 1) → DensityW1Inf) (t : ℝ) :
    concatStages g (fun i ↦ c • lam i) t = c * concatStages g lam t := by
  rw [concatStages_def, concatStages_def]; split_ifs <;> simp only [evalAt_smul]

/-- Concatenating the stage rescalings of a global `v : DensityW1Inf` recovers `evalAt v`. -/
@[simp] theorem concatStages_stageRescaleW1Inf {n : ℕ} (g : SampleGrid n)
    (v : DensityW1Inf) (t : ℝ) :
    concatStages g (fun i ↦ stageRescaleW1Inf g i v) t = evalAt v t := by
  rw [concatStages_def]; split_ifs with ht h0
  · set huniq := g.isStrictIntervalSubdivision.isIntervalSubdivision.existsUnique_mem_Ioc ht
    rw [evalAt_stageRescaleW1Inf g huniq.choose v ((g.stageCoord_mem_Icc_iff huniq.choose t).2
      (Set.Ioc_subset_Icc_self huniq.choose_spec.1)), g.stageTime_stageCoord]
  · rw [evalAt_stageRescaleW1Inf g 0 v (Set.left_mem_Icc.2 zero_le_one), g.stageTime_zero,
      Fin.castSucc_zero, g.pts_zero_eq, evalAt_def, evalAt_def,
      Set.projIcc_of_le_left zero_le_one h0, Set.projIcc_left]
  · rw [evalAt_stageRescaleW1Inf g (Fin.last n) v (Set.right_mem_Icc.2 zero_le_one),
      g.stageTime_one, Fin.succ_last, g.pts_last_eq, evalAt_def, evalAt_def,
      Set.projIcc_of_right_le zero_le_one (le_of_not_ge fun h1 ↦ ht ⟨not_le.1 h0, h1⟩),
      Set.projIcc_right]

private lemma qmp_affine {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    MeasureTheory.QuasiMeasurePreserving (fun x ↦ c * x + d) volume volume := by
  refine ⟨by fun_prop, ?_⟩
  rw [TauCeti.map_volume_mul_add hc d]
  exact MeasureTheory.Measure.AbsolutelyContinuous.rfl.smul_left _

private lemma ae_restrict_comp_stageTime_of_stage {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1))
    {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Set.Ioo (g.pts i.castSucc) (g.pts i.succ)), P t) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P (g.stageTime i s) := by
  have hfun : g.stageTime i = fun s ↦ g.stageDuration i * s + g.pts i.castSucc := by
    ext s; rw [SampleGrid.stageTime_def]; ring
  rw [ae_restrict_iff' measurableSet_Ioo] at hP ⊢
  filter_upwards [(hfun ▸ qmp_affine (g.stageDuration_ne_zero i) (g.pts i.castSucc)).ae hP]
    with s hs hm
  exact hs ((g.stageTime_mem_Ioo_iff i s).2 hm)

private lemma ae_restrict_comp_stageTime {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1))
    {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P t) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P (g.stageTime i s) :=
  ae_restrict_comp_stageTime_of_stage g i (ae_restrict_of_ae_restrict_of_subset
    (Set.Ioo_subset_Ioo (g.pts_mem_Icc i.castSucc).1 (g.pts_mem_Icc i.succ).2) hP)

private lemma ae_restrict_comp_stageCoord {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1))
    {P : ℝ → Prop} (hP : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P s) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (g.pts i.castSucc) (g.pts i.succ)), P (g.stageCoord i t) := by
  have hfun : g.stageCoord i =
      fun t ↦ (g.stageDuration i)⁻¹ * t + (-(g.pts i.castSucc) / g.stageDuration i) := by
    ext t; rw [SampleGrid.stageCoord_def]; ring
  rw [ae_restrict_iff' measurableSet_Ioo] at hP ⊢
  filter_upwards [(hfun ▸ qmp_affine (inv_ne_zero (g.stageDuration_ne_zero i)) _).ae hP]
    with t ht hm
  exact ht ((g.stageCoord_mem_Ioo_iff i t).2 hm)

private lemma ae_densityDomain_iff_forall_stage {n : ℕ} (g : SampleGrid n) {P : ℝ → Prop} :
    (∀ᵐ t ∂volume.restrict (densityDomain : Set ℝ), P t) ↔
      ∀ i : Fin (n + 1), ∀ᵐ t ∂volume.restrict (Set.Ioo (g.pts i.castSucc) (g.pts i.succ)),
        P t := by
  change (∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P t) ↔ _
  refine ⟨fun h i ↦ ae_restrict_of_ae_restrict_of_subset
    (Set.Ioo_subset_Ioo (g.pts_mem_Icc i.castSucc).1 (g.pts_mem_Icc i.succ).2) h, fun h ↦ ?_⟩
  have hioc : ∀ i : Fin (n + 1),
      ∀ᵐ t ∂volume.restrict (Set.Ioc (g.pts i.castSucc) (g.pts i.succ)), P t := fun i ↦ by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]; exact h i
  have hall := Filter.eventually_all.2 fun i ↦ (ae_restrict_iff' measurableSet_Ioc).1 (hioc i)
  rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hall] with t ht ht01
  rw [← g.isStrictIntervalSubdivision.isIntervalSubdivision.iUnion_Ioc_castSucc_succ,
    Set.mem_iUnion] at ht01
  obtain ⟨i, hi⟩ := ht01; exact ht i hi

private lemma memLp_stageRescaleLInf {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1))
    (u : DensityLInf) :
    MeasureTheory.MemLp (fun s ↦ u (g.stageTime i s)) ⊤
      (MeasureTheory.volume.restrict densityDomain) := by
  have hm : AEStronglyMeasurable (fun s ↦ u (g.stageTime i s))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((Lp.stronglyMeasurable u).comp_measurable
      (g.continuous_stageTime i).measurable).aestronglyMeasurable
  change MeasureTheory.MemLp (fun s ↦ u (g.stageTime i s)) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1))
  exact MeasureTheory.memLp_top_of_bound hm ‖u‖
    (ae_restrict_comp_stageTime g i (MeasureTheory.Lp.ae_norm_le_norm_top u))

/-- Rescale `u ∈ L^∞(0, 1)` onto stage `i` (`[t_i, t_{i+1}] ↦ [0, 1]`). -/
def stageRescaleLInf {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) (u : DensityLInf) :
    DensityLInf :=
  (memLp_stageRescaleLInf g i u).toLp (fun s ↦ u (g.stageTime i s))

/-- Almost everywhere on `(0, 1)`, `stageRescaleLInf g i u s = u (g.stageTime i s)`. -/
theorem stageRescaleLInf_ae {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) (u : DensityLInf) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
      stageRescaleLInf g i u s = u (g.stageTime i s) :=
  (memLp_stageRescaleLInf g i u).coeFn_toLp

/-! ### 2. Stagewise and General Adjoint Systems -/

/-- Repaired multistage adjoint system `(8a)–(8f)` on `W^{1,∞}(0, 1)` and `L^∞(0, 1)`. -/
@[expose] def IsStageAdjointSystem {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (_x₁ x₂ : Fin (n + 1) → DensityW1Inf) (u : Fin (n + 1) → DensityLInf) (lam₀ : ℝ)
    (lam₁ lam₂ : Fin (n + 1) → DensityW1Inf) : Prop :=
  0 ≤ lam₀ ∧ (∀ i : Fin (n + 1), ∀ s ∈ Set.Icc (0 : ℝ) 1,
    (lam₀, evalAt (lam₁ i) s, evalAt (lam₂ i) s) ≠ (0 : ℝ × ℝ × ℝ)) ∧
    (∀ i : Fin (n + 1), TauCeti.W1p.gradient (lam₁ i) = 0) ∧
    (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
      TauCeti.W1p.gradient (lam₂ i) s = -g.stageDuration i * (lam₀ * β ^ 2 *
        (evalAt (x₂ i) s - w (g.stageTime i s)) +
        evalAt (lam₁ i) s * Real.exp (evalAt (x₂ i) s))) ∧
    (∀ i : Fin n, evalAt (lam₁ i.castSucc) 1 = evalAt (lam₁ i.succ) 0) ∧
    (evalAt (lam₂ 0) 0 = 0 ∧ evalAt (lam₂ (Fin.last n)) 1 = 0) ∧
    (∀ i : Fin n, evalAt (lam₂ i.succ) 0 = evalAt (lam₂ i.castSucc) 1 + lam₀ / α) ∧
    (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
      lam₀ * u i s = -evalAt (lam₂ i) s)

theorem isStageAdjointSystem_def {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (x₁ x₂ : Fin (n + 1) → DensityW1Inf) (u : Fin (n + 1) → DensityLInf) (lam₀ : ℝ)
    (lam₁ lam₂ : Fin (n + 1) → DensityW1Inf) :
    IsStageAdjointSystem g α β w x₁ x₂ u lam₀ lam₁ lam₂ = (0 ≤ lam₀ ∧
      (∀ i : Fin (n + 1), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (lam₀, evalAt (lam₁ i) s, evalAt (lam₂ i) s) ≠ (0 : ℝ × ℝ × ℝ)) ∧
      (∀ i : Fin (n + 1), TauCeti.W1p.gradient (lam₁ i) = 0) ∧
      (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
        TauCeti.W1p.gradient (lam₂ i) s = -g.stageDuration i * (lam₀ * β ^ 2 *
          (evalAt (x₂ i) s - w (g.stageTime i s)) +
          evalAt (lam₁ i) s * Real.exp (evalAt (x₂ i) s))) ∧
      (∀ i : Fin n, evalAt (lam₁ i.castSucc) 1 = evalAt (lam₁ i.succ) 0) ∧
      (evalAt (lam₂ 0) 0 = 0 ∧ evalAt (lam₂ (Fin.last n)) 1 = 0) ∧
      (∀ i : Fin n, evalAt (lam₂ i.succ) 0 = evalAt (lam₂ i.castSucc) 1 + lam₀ / α) ∧
      (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
        lam₀ * u i s = -evalAt (lam₂ i) s)) := rfl

@[simp, grind =] theorem isStageAdjointSystem_iff {n : ℕ} {g : SampleGrid n} {α β : ℝ}
    {w : ℝ → ℝ} {x₁ x₂ : Fin (n + 1) → DensityW1Inf} {u : Fin (n + 1) → DensityLInf} {lam₀ : ℝ}
    {lam₁ lam₂ : Fin (n + 1) → DensityW1Inf} :
    IsStageAdjointSystem g α β w x₁ x₂ u lam₀ lam₁ lam₂ ↔ 0 ≤ lam₀ ∧
      (∀ i : Fin (n + 1), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (lam₀, evalAt (lam₁ i) s, evalAt (lam₂ i) s) ≠ (0 : ℝ × ℝ × ℝ)) ∧
      (∀ i : Fin (n + 1), TauCeti.W1p.gradient (lam₁ i) = 0) ∧
      (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
        TauCeti.W1p.gradient (lam₂ i) s = -g.stageDuration i * (lam₀ * β ^ 2 *
          (evalAt (x₂ i) s - w (g.stageTime i s)) +
          evalAt (lam₁ i) s * Real.exp (evalAt (x₂ i) s))) ∧
      (∀ i : Fin n, evalAt (lam₁ i.castSucc) 1 = evalAt (lam₁ i.succ) 0) ∧
      (evalAt (lam₂ 0) 0 = 0 ∧ evalAt (lam₂ (Fin.last n)) 1 = 0) ∧
      (∀ i : Fin n, evalAt (lam₂ i.succ) 0 = evalAt (lam₂ i.castSucc) 1 + lam₀ / α) ∧
      (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
        lam₀ * u i s = -evalAt (lam₂ i) s) := Iff.rfl

/-- General adjoint system `(9a)–(9e)` on global `(x₁, x₂, u)` with piecewise `W^{1,∞}` adjoint
`lam₂` and constant multiplier `γ`. -/
@[expose] def IsGeneralAdjointSystem {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (x₁ x₂ : DensityW1Inf) (u : DensityLInf) (lam₀ γ : ℝ)
    (lam₂ : Fin (n + 1) → DensityW1Inf) : Prop :=
  IsOCPAdmissible x₁ x₂ u ∧ 0 ≤ lam₀ ∧ (∀ i : Fin (n + 1), ∀ s ∈ Set.Icc (0 : ℝ) 1,
    (lam₀, γ, evalAt (lam₂ i) s) ≠ (0 : ℝ × ℝ × ℝ)) ∧
    (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
      TauCeti.W1p.gradient (lam₂ i) s = -g.stageDuration i * (lam₀ * β ^ 2 *
        (evalAt x₂ (g.stageTime i s) - w (g.stageTime i s)) +
        γ * Real.exp (evalAt x₂ (g.stageTime i s)))) ∧
    (evalAt (lam₂ 0) 0 = 0 ∧ evalAt (lam₂ (Fin.last n)) 1 = 0) ∧
    (∀ i : Fin n, evalAt (lam₂ i.succ) 0 = evalAt (lam₂ i.castSucc) 1 + lam₀ / α) ∧
    (∀ᵐ t ∂MeasureTheory.volume.restrict densityDomain, lam₀ * u t = -concatStages g lam₂ t)

theorem isGeneralAdjointSystem_def {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (x₁ x₂ : DensityW1Inf) (u : DensityLInf) (lam₀ γ : ℝ)
    (lam₂ : Fin (n + 1) → DensityW1Inf) :
    IsGeneralAdjointSystem g α β w x₁ x₂ u lam₀ γ lam₂ = (IsOCPAdmissible x₁ x₂ u ∧ 0 ≤ lam₀ ∧
      (∀ i : Fin (n + 1), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (lam₀, γ, evalAt (lam₂ i) s) ≠ (0 : ℝ × ℝ × ℝ)) ∧
      (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
        TauCeti.W1p.gradient (lam₂ i) s = -g.stageDuration i * (lam₀ * β ^ 2 *
          (evalAt x₂ (g.stageTime i s) - w (g.stageTime i s)) +
          γ * Real.exp (evalAt x₂ (g.stageTime i s)))) ∧
      (evalAt (lam₂ 0) 0 = 0 ∧ evalAt (lam₂ (Fin.last n)) 1 = 0) ∧
      (∀ i : Fin n, evalAt (lam₂ i.succ) 0 = evalAt (lam₂ i.castSucc) 1 + lam₀ / α) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict densityDomain,
        lam₀ * u t = -concatStages g lam₂ t)) := rfl

@[simp, grind =] theorem isGeneralAdjointSystem_iff {n : ℕ} {g : SampleGrid n} {α β : ℝ}
    {w : ℝ → ℝ} {x₁ x₂ : DensityW1Inf} {u : DensityLInf} {lam₀ γ : ℝ}
    {lam₂ : Fin (n + 1) → DensityW1Inf} :
    IsGeneralAdjointSystem g α β w x₁ x₂ u lam₀ γ lam₂ ↔ IsOCPAdmissible x₁ x₂ u ∧ 0 ≤ lam₀ ∧
      (∀ i : Fin (n + 1), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (lam₀, γ, evalAt (lam₂ i) s) ≠ (0 : ℝ × ℝ × ℝ)) ∧
      (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
        TauCeti.W1p.gradient (lam₂ i) s = -g.stageDuration i * (lam₀ * β ^ 2 *
          (evalAt x₂ (g.stageTime i s) - w (g.stageTime i s)) +
          γ * Real.exp (evalAt x₂ (g.stageTime i s)))) ∧
      (evalAt (lam₂ 0) 0 = 0 ∧ evalAt (lam₂ (Fin.last n)) 1 = 0) ∧
      (∀ i : Fin n, evalAt (lam₂ i.succ) 0 = evalAt (lam₂ i.castSucc) 1 + lam₀ / α) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict densityDomain,
        lam₀ * u t = -concatStages g lam₂ t) := Iff.rfl

private lemma evalAt_eq_const_of_gradient_eq_zero (v : DensityW1Inf)
    (hv : TauCeti.W1p.gradient v = 0) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    evalAt v s = evalAt v 0 := by
  have hftc := integral_gradient_eq_evalAt_sub v (Set.left_mem_Icc.2 zero_le_one) hs
  have hz : ∫ r in (0 : ℝ)..s, TauCeti.W1p.gradient v r = 0 := by
    rw [hv, intervalIntegral.integral_of_le hs.1]
    refine (MeasureTheory.integral_congr_ae ?_).trans
      (MeasureTheory.integral_zero (G := ℝ) (μ := volume.restrict (Set.Ioc 0 s)))
    refine ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hs.2) ?_
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    exact MeasureTheory.Lp.coeFn_zero ℝ ⊤ (volume.restrict (densityDomain : Set ℝ))
  linarith

/-- Conditions `(8a)` and `(8c)` force `lam₁` to be a single global constant `const γ`. -/
theorem lam1_eq_const_of_isStageAdjointSystem {n : ℕ} {g : SampleGrid n} {α β : ℝ} {w : ℝ → ℝ}
    {x₁ x₂ : Fin (n + 1) → DensityW1Inf} {u : Fin (n + 1) → DensityLInf}
    {lam₀ : ℝ} {lam₁ lam₂ : Fin (n + 1) → DensityW1Inf}
    (hadj : IsStageAdjointSystem g α β w x₁ x₂ u lam₀ lam₁ lam₂) :
    ∀ i : Fin (n + 1), lam₁ i = TauCeti.W1p.const (evalAt (lam₁ 0) 0) := by
  rcases (isStageAdjointSystem_iff.1 hadj) with ⟨_, _, hgrad, _, hcont, _, _, _⟩
  have hconst_stage : ∀ i : Fin (n + 1), evalAt (lam₁ i) 0 = evalAt (lam₁ 0) 0 := by
    intro i; rcases i with ⟨k, hk⟩; induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 : k < n + 1 := Nat.lt_of_succ_lt hk
      have h1 := hcont ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have h0 := evalAt_eq_const_of_gradient_eq_zero (lam₁ ⟨k, hk1⟩) (hgrad ⟨k, hk1⟩)
        (Set.right_mem_Icc.2 zero_le_one)
      change evalAt (lam₁ ⟨k, hk1⟩) 1 = evalAt (lam₁ ⟨k + 1, hk⟩) 0 at h1
      rw [← h1, h0]; exact ih hk1
  intro i; exact eq_of_evalAt_eqOn fun s hs ↦ by
    rw [evalAt_const, evalAt_eq_const_of_gradient_eq_zero (lam₁ i) (hgrad i) hs, hconst_stage i]

/-- Equivalence between `(9a)–(9e)` and rescaled `(8a)–(8f)` with `lam₁ i = const γ`. -/
theorem isGeneralAdjointSystem_iff_isStageAdjointSystem {n : ℕ} (g : SampleGrid n) (α β : ℝ)
    (w : ℝ → ℝ) (x₁ x₂ : DensityW1Inf) (u : DensityLInf) (lam₀ γ : ℝ)
    (lam₂ : Fin (n + 1) → DensityW1Inf) :
    IsGeneralAdjointSystem g α β w x₁ x₂ u lam₀ γ lam₂ ↔
      IsOCPAdmissible x₁ x₂ u ∧
        IsStageAdjointSystem g α β w (fun i ↦ stageRescaleW1Inf g i x₁)
          (fun i ↦ stageRescaleW1Inf g i x₂) (fun i ↦ stageRescaleLInf g i u)
          lam₀ (fun _ ↦ TauCeti.W1p.const γ) lam₂ := by
  have hode_iff :
      (∀ i : Fin (n + 1), ∀ᵐ s ∂volume.restrict densityDomain,
        TauCeti.W1p.gradient (lam₂ i) s = -g.stageDuration i * (lam₀ * β ^ 2 *
          (evalAt x₂ (g.stageTime i s) - w (g.stageTime i s)) +
          γ * Real.exp (evalAt x₂ (g.stageTime i s)))) ↔
        (∀ i : Fin (n + 1), ∀ᵐ s ∂volume.restrict densityDomain,
          TauCeti.W1p.gradient (lam₂ i) s = -g.stageDuration i * (lam₀ * β ^ 2 *
            (evalAt (stageRescaleW1Inf g i x₂) s - w (g.stageTime i s)) +
            evalAt (TauCeti.W1p.const γ) s *
              Real.exp (evalAt (stageRescaleW1Inf g i x₂) s))) := by
    refine forall_congr' fun i ↦ eventually_congr ?_
    change ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [evalAt_stageRescaleW1Inf g i x₂ (Set.Ioo_subset_Icc_self hs), evalAt_const]
  have hctrl_iff :
      (∀ᵐ t ∂volume.restrict densityDomain, lam₀ * u t = -concatStages g lam₂ t) ↔
        ∀ i : Fin (n + 1), ∀ᵐ s ∂volume.restrict densityDomain,
          lam₀ * stageRescaleLInf g i u s = -evalAt (lam₂ i) s := by
    rw [ae_densityDomain_iff_forall_stage g]
    refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [stageRescaleLInf_ae g i u, ae_restrict_comp_stageTime_of_stage g i h,
        ae_restrict_mem measurableSet_Ioo] with s hs_res hs_eq hs_mem
      rw [hs_res, hs_eq, concatStages_eq_evalAt_of_mem_Ioo g lam₂
        ((g.stageTime_mem_Ioo_iff i s).2 hs_mem), g.stageCoord_stageTime]
    · have hsc : ∀ᵐ t ∂volume.restrict (Set.Ioo (g.pts i.castSucc) (g.pts i.succ)),
          stageRescaleLInf g i u (g.stageCoord i t) = u t := by
        filter_upwards [ae_restrict_comp_stageCoord g i (stageRescaleLInf_ae g i u)] with t ht
        rwa [g.stageTime_stageCoord] at ht
      filter_upwards [hsc, ae_restrict_comp_stageCoord g i h,
        ae_restrict_mem measurableSet_Ioo] with t ht_res ht_eq ht_mem
      rw [← ht_res, ht_eq, concatStages_eq_evalAt_of_mem_Ioo g lam₂ ht_mem]
  rw [isGeneralAdjointSystem_iff, isStageAdjointSystem_iff]
  simp only [TauCeti.W1p.gradient_const, implies_true, true_and]
  exact ⟨fun ⟨hadm, h0, hnt, hode, hbc, hjmp, hctrl⟩ ↦
    ⟨hadm, h0, fun i s hs ↦ by simpa only [evalAt_const] using hnt i s hs,
      hode_iff.1 hode, fun _ ↦ by simp only [evalAt_const], hbc, hjmp, hctrl_iff.1 hctrl⟩,
    fun ⟨hadm, h0, hnt, hode, _, hbc, hjmp, hctrl⟩ ↦
      ⟨hadm, h0, fun i s hs ↦ by simpa only [evalAt_const] using hnt i s hs,
        hode_iff.2 hode, hbc, hjmp, hctrl_iff.2 hctrl⟩⟩

/-- Any stagewise adjoint system `(8a)–(8f)` on rescaled `(x₁, x₂, u)` yields `lam₁ i = const γ`
and satisfies `(9a)–(9e)`. -/
theorem exists_gamma_isGeneralAdjointSystem_of_isStageAdjointSystem {n : ℕ} (g : SampleGrid n)
    (α β : ℝ) (w : ℝ → ℝ) {x₁ x₂ : DensityW1Inf} {u : DensityLInf}
    (hx : IsOCPAdmissible x₁ x₂ u) {lam₀ : ℝ} {lam₁ lam₂ : Fin (n + 1) → DensityW1Inf}
    (hadj : IsStageAdjointSystem g α β w (fun i ↦ stageRescaleW1Inf g i x₁)
      (fun i ↦ stageRescaleW1Inf g i x₂) (fun i ↦ stageRescaleLInf g i u) lam₀ lam₁ lam₂) :
    ∃ γ : ℝ, (∀ i : Fin (n + 1), lam₁ i = TauCeti.W1p.const γ) ∧
      IsGeneralAdjointSystem g α β w x₁ x₂ u lam₀ γ lam₂ := by
  have hlam1 := lam1_eq_const_of_isStageAdjointSystem hadj
  refine ⟨evalAt (lam₁ 0) 0, hlam1, (isGeneralAdjointSystem_iff_isStageAdjointSystem g α β w x₁
    x₂ u lam₀ (evalAt (lam₁ 0) 0) lam₂).2 ⟨hx, ?_⟩⟩
  rwa [show (fun _ : Fin (n + 1) ↦ TauCeti.W1p.const (evalAt (lam₁ 0) 0)) = lam₁ from
    funext fun i ↦ (hlam1 i).symm]

/-- Almost everywhere on `(0, 1)`, `concatStages g lam₂` satisfies the classical ODE of `(9d)`. -/
theorem ae_hasDerivAt_concatStages_of_isGeneralAdjointSystem {n : ℕ} {g : SampleGrid n}
    {α β : ℝ} {w : ℝ → ℝ} {x₁ x₂ : DensityW1Inf} {u : DensityLInf} {lam₀ γ : ℝ}
    {lam₂ : Fin (n + 1) → DensityW1Inf}
    (hadj : IsGeneralAdjointSystem g α β w x₁ x₂ u lam₀ γ lam₂) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict densityDomain,
      HasDerivAt (concatStages g lam₂)
        (-lam₀ * β ^ 2 * (evalAt x₂ t - w t) - γ * Real.exp (evalAt x₂ t)) t := by
  rw [ae_densityDomain_iff_forall_stage g]; intro i
  filter_upwards [ae_restrict_comp_stageCoord g i (ae_restrict_hasDerivAt_evalAt (lam₂ i)),
    ae_restrict_comp_stageCoord g i ((isGeneralAdjointSystem_iff.1 hadj).2.2.2.1 i),
    ae_restrict_mem measurableSet_Ioo] with t ht_der ht_ode ht_mem
  have heq : (fun r ↦ evalAt (lam₂ i) (g.stageCoord i r)) =ᶠ[𝓝 t] concatStages g lam₂ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with r hr
    exact (concatStages_eq_evalAt_of_mem_Ioo g lam₂ hr).symm
  have hd := (ht_der.comp t (g.hasDerivAt_stageCoord i t)).congr_of_eventuallyEq heq.symm
  rw [ht_ode, g.stageTime_stageCoord] at hd
  refine hd.congr_deriv ?_
  have hτ := g.stageDuration_ne_zero i; field_simp [hτ]; ring

/-! ### 3. Normality and Jumps in Optimal Control (Remark 1) -/

private lemma ae_Ioo_eq_zero_imp_evalAt_eq_zero {v : DensityW1Inf}
    (hv : ∀ᵐ s ∂volume.restrict densityDomain, evalAt v s = 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, evalAt v s = 0 := by
  have hae : evalAt v =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ ↦ 0 := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]; exact hv
  exact fun s hs ↦ Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae
    (continuousOn_evalAt v) continuousOn_const hs

private lemma lam2_eq_zero_of_concat_zero {n : ℕ} (g : SampleGrid n) {u : DensityLInf}
    {lam₂ : Fin (n + 1) → DensityW1Inf}
    (hctrl : ∀ᵐ t ∂volume.restrict densityDomain, (0 : ℝ) * u t = -concatStages g lam₂ t) :
    ∀ i : Fin (n + 1), lam₂ i = 0 := fun i ↦ by
  have hcat : ∀ᵐ t ∂volume.restrict densityDomain, concatStages g lam₂ t = 0 := by
    filter_upwards [hctrl] with t ht; linarith
  apply eq_of_evalAt_eqOn; intro s hs; rw [evalAt_zero]
  refine ae_Ioo_eq_zero_imp_evalAt_eq_zero ?_ s hs
  filter_upwards [ae_restrict_comp_stageTime_of_stage g i
    ((ae_densityDomain_iff_forall_stage g).1 hcat i), ae_restrict_mem measurableSet_Ioo]
    with r hr hm
  rwa [concatStages_eq_evalAt_of_mem_Ioo g lam₂ ((g.stageTime_mem_Ioo_iff i r).2 hm),
    g.stageCoord_stageTime] at hr

private lemma exists_mem_Ioo_unit_of_ae {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂volume.restrict densityDomain, P s) : ∃ s ∈ Set.Ioo (0 : ℝ) 1, P s := by
  change ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P s at hP
  have : (ae (volume.restrict (Set.Ioo (0 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
  obtain ⟨s, hs1, hs2⟩ := (hP.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨s, hs2, hs1⟩

private lemma gradient_smul_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ)
    (v : TauCeti.W1p volume densityDomain p) :
    ∀ᵐ s ∂volume.restrict densityDomain,
      TauCeti.W1p.gradient (c • v) s = c * TauCeti.W1p.gradient v s := by
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  filter_upwards [MeasureTheory.Lp.coeFn_smul c (TauCeti.W1p.gradient v)] with s hs
  simpa only [Pi.smul_apply, smul_eq_mul] using hs

/-- **Normality (General Form)** (holds for all `n : ℕ` and any jump condition,
including the unscaled `1 / α` jump). -/
theorem normality_of_unscaledJump_generalAdjoint {n : ℕ} (g : SampleGrid n) (β : ℝ)
    (w : ℝ → ℝ) {x₂ : DensityW1Inf} {u : DensityLInf} {lam₀ γ : ℝ}
    {lam₂ : Fin (n + 1) → DensityW1Inf} (h0 : 0 ≤ lam₀)
    (hnt : ∀ i : Fin (n + 1), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (lam₀, γ, evalAt (lam₂ i) s) ≠ (0 : ℝ × ℝ × ℝ))
    (hode : ∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
      TauCeti.W1p.gradient (lam₂ i) s = -g.stageDuration i * (lam₀ * β ^ 2 *
        (evalAt x₂ (g.stageTime i s) - w (g.stageTime i s)) +
        γ * Real.exp (evalAt x₂ (g.stageTime i s))))
    (hctrl : ∀ᵐ t ∂MeasureTheory.volume.restrict densityDomain,
      lam₀ * u t = -concatStages g lam₂ t) :
    0 < lam₀ := by
  rcases h0.eq_or_lt with rfl | hpos
  · have hlam2_zero := lam2_eq_zero_of_concat_zero g hctrl
    have h0_ode : ∀ᵐ s ∂volume.restrict densityDomain,
        (0 : ℝ) = -g.stageDuration 0 * (γ * Real.exp (evalAt x₂ (g.stageTime 0 s))) := by
      filter_upwards [hode 0,
        MeasureTheory.Lp.coeFn_zero ℝ ⊤ (volume.restrict (densityDomain : Set ℝ))] with s hs h0s
      rw [hlam2_zero 0, ← TauCeti.W1p.gradientL_apply, map_zero, h0s, Pi.zero_apply] at hs
      simpa only [zero_mul, zero_add] using hs
    obtain ⟨s, -, hs⟩ := exists_mem_Ioo_unit_of_ae h0_ode
    have hγ : γ = 0 := by
      rcases mul_eq_zero.1 hs.symm with hτ | hexp
      · exact absurd (neg_eq_zero.1 hτ) (g.stageDuration_ne_zero 0)
      · exact (mul_eq_zero.1 hexp).resolve_right (Real.exp_ne_zero _)
    exact absurd (by simp [hlam2_zero 0, hγ]) (hnt 0 0 (Set.left_mem_Icc.2 zero_le_one))
  · exact hpos

/-- Direct normality from the unscaled `1 / α` jump condition when `1 ≤ n` and `α ≠ 0`. -/
theorem normality_of_unscaledJump_of_pos_samples {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ≠ 0)
    {u : DensityLInf} {lam₀ : ℝ} {g : SampleGrid n} {lam₂ : Fin (n + 1) → DensityW1Inf}
    (h0 : 0 ≤ lam₀)
    (hjmp : ∀ i : Fin n, evalAt (lam₂ i.succ) 0 = evalAt (lam₂ i.castSucc) 1 + 1 / α)
    (hctrl : ∀ᵐ t ∂MeasureTheory.volume.restrict densityDomain,
      lam₀ * u t = -concatStages g lam₂ t) :
    0 < lam₀ := by
  rcases h0.eq_or_lt with rfl | hpos
  · have hzero := lam2_eq_zero_of_concat_zero g hctrl
    have hj := hjmp ⟨0, hn⟩
    rw [hzero _, hzero _, evalAt_zero, evalAt_zero, zero_add] at hj
    exact absurd hj.symm (one_div_ne_zero hα)
  · exact hpos

/-- **Normality (General Form)**: any general adjoint system satisfies `0 < lam₀`,
and normalizing by `lam₀⁻¹` yields an adjoint system with `lam₀ = 1`. -/
theorem normality_of_isGeneralAdjointSystem {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    {x₁ x₂ : DensityW1Inf} {u : DensityLInf} {lam₀ γ : ℝ} {lam₂ : Fin (n + 1) → DensityW1Inf}
    (hadj : IsGeneralAdjointSystem g α β w x₁ x₂ u lam₀ γ lam₂) :
    0 < lam₀ ∧
      IsGeneralAdjointSystem g α β w x₁ x₂ u 1 (γ / lam₀) (fun i ↦ lam₀⁻¹ • lam₂ i) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict densityDomain,
        u t = -concatStages g (fun i ↦ lam₀⁻¹ • lam₂ i) t) := by
  rcases (isGeneralAdjointSystem_iff.1 hadj) with ⟨hx, h0, hnt, hode, hbc, hjmp, hctrl⟩
  have hpos := normality_of_unscaledJump_generalAdjoint g β w h0 hnt hode hctrl
  have hnorm : IsGeneralAdjointSystem g α β w x₁ x₂ u 1 (γ / lam₀) (fun i ↦ lam₀⁻¹ • lam₂ i) := by
    refine isGeneralAdjointSystem_iff.2 ⟨hx, zero_le_one,
      fun _ _ _ hzero ↦ one_ne_zero (congrArg Prod.fst hzero), ?_,
      ⟨by rw [evalAt_smul, hbc.1, mul_zero], by rw [evalAt_smul, hbc.2, mul_zero]⟩,
      fun i ↦ by simp only [evalAt_smul, hjmp i]; field_simp [hpos.ne'], ?_⟩
    · intro i; filter_upwards [gradient_smul_ae lam₀⁻¹ (lam₂ i), hode i] with s hs_sc hs_ode
      rw [hs_sc, hs_ode]; field_simp [hpos.ne']
    · filter_upwards [hctrl] with t ht
      simp only [one_mul, concatStages_smul]; rw [← mul_neg, ← ht]; field_simp [hpos.ne']
  exact ⟨hpos, hnorm, by
    simpa only [one_mul] using (isGeneralAdjointSystem_iff.1 hnorm).2.2.2.2.2.2⟩

/-- **Normality (Stagewise Form)** (holds for all `n : ℕ` and any jump condition,
including the unscaled `1 / α` jump). -/
theorem normality_of_unscaledJump_stageAdjoint {n : ℕ} (g : SampleGrid n) (β : ℝ)
    (w : ℝ → ℝ) {x₂ : Fin (n + 1) → DensityW1Inf} {u : Fin (n + 1) → DensityLInf}
    {lam₀ : ℝ} {lam₁ lam₂ : Fin (n + 1) → DensityW1Inf} (h0 : 0 ≤ lam₀)
    (hnt : ∀ i : Fin (n + 1), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (lam₀, evalAt (lam₁ i) s, evalAt (lam₂ i) s) ≠ (0 : ℝ × ℝ × ℝ))
    (hode : ∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
      TauCeti.W1p.gradient (lam₂ i) s = -g.stageDuration i * (lam₀ * β ^ 2 *
        (evalAt (x₂ i) s - w (g.stageTime i s)) +
        evalAt (lam₁ i) s * Real.exp (evalAt (x₂ i) s)))
    (hctrl : ∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
      lam₀ * u i s = -evalAt (lam₂ i) s) :
    0 < lam₀ := by
  rcases h0.eq_or_lt with rfl | hpos
  · have hlam2_zero : ∀ i : Fin (n + 1), lam₂ i = 0 := fun i ↦ by
      apply eq_of_evalAt_eqOn; intro s hs; rw [evalAt_zero]
      refine ae_Ioo_eq_zero_imp_evalAt_eq_zero ?_ s hs
      filter_upwards [hctrl i] with r hr; linarith
    have h0_ode : ∀ᵐ s ∂volume.restrict densityDomain,
        (0 : ℝ) = -g.stageDuration 0 * (evalAt (lam₁ 0) s * Real.exp (evalAt (x₂ 0) s)) := by
      filter_upwards [hode 0,
        MeasureTheory.Lp.coeFn_zero ℝ ⊤ (volume.restrict (densityDomain : Set ℝ))] with s hs h0s
      rw [hlam2_zero 0, ← TauCeti.W1p.gradientL_apply, map_zero, h0s, Pi.zero_apply] at hs
      simpa only [zero_mul, zero_add] using hs
    obtain ⟨s, hsIoo, hs⟩ := exists_mem_Ioo_unit_of_ae h0_ode
    have hlam1_s : evalAt (lam₁ 0) s = 0 := by
      rcases mul_eq_zero.1 hs.symm with hτ | hexp
      · exact absurd (neg_eq_zero.1 hτ) (g.stageDuration_ne_zero 0)
      · exact (mul_eq_zero.1 hexp).resolve_right (Real.exp_ne_zero _)
    exact absurd (by simp [hlam1_s, hlam2_zero 0]) (hnt 0 s (Set.Ioo_subset_Icc_self hsIoo))
  · exact hpos

/-- **Normality (Stagewise Form)**: any stagewise adjoint system satisfies `0 < lam₀`,
and normalizing by `lam₀⁻¹` yields a stagewise system with `lam₀ = 1`. -/
theorem normality_of_isStageAdjointSystem {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    {x₁ x₂ : Fin (n + 1) → DensityW1Inf} {u : Fin (n + 1) → DensityLInf}
    {lam₀ : ℝ} {lam₁ lam₂ : Fin (n + 1) → DensityW1Inf}
    (hadj : IsStageAdjointSystem g α β w x₁ x₂ u lam₀ lam₁ lam₂) :
    0 < lam₀ ∧
      IsStageAdjointSystem g α β w x₁ x₂ u 1
        (fun i ↦ lam₀⁻¹ • lam₁ i) (fun i ↦ lam₀⁻¹ • lam₂ i) ∧
      (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
        u i s = -evalAt (lam₀⁻¹ • lam₂ i) s) := by
  rcases (isStageAdjointSystem_iff.1 hadj) with ⟨h0, hnt, hgrad1, hode, hcont1, hbc, hjmp, hctrl⟩
  have hpos := normality_of_unscaledJump_stageAdjoint g β w h0 hnt hode hctrl
  have hnorm : IsStageAdjointSystem g α β w x₁ x₂ u 1
      (fun i ↦ lam₀⁻¹ • lam₁ i) (fun i ↦ lam₀⁻¹ • lam₂ i) := by
    refine isStageAdjointSystem_iff.2 ⟨zero_le_one,
      fun _ _ _ hzero ↦ one_ne_zero (congrArg Prod.fst hzero),
      fun i ↦ by rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
        hgrad1 i, smul_zero], ?_, fun i ↦ by simp only [evalAt_smul, hcont1 i],
      ⟨by rw [evalAt_smul, hbc.1, mul_zero], by rw [evalAt_smul, hbc.2, mul_zero]⟩,
      fun i ↦ by simp only [evalAt_smul, hjmp i]; field_simp [hpos.ne'], ?_⟩
    · intro i; filter_upwards [gradient_smul_ae lam₀⁻¹ (lam₂ i), hode i] with s hs_sc hs_ode
      rw [hs_sc, hs_ode]; simp only [evalAt_smul]; field_simp [hpos.ne']
    · intro i; filter_upwards [hctrl i] with s hs
      simp only [one_mul, evalAt_smul]; rw [← mul_neg, ← hs]; field_simp [hpos.ne']
  exact ⟨hpos, hnorm, fun i ↦ by
    simpa only [one_mul] using (isStageAdjointSystem_iff.1 hnorm).2.2.2.2.2.2.2 i⟩

/-- **Jumps in Optimal Control**: for `u_rep := -concatStages g lam₂`, at every
interior sample point `g.samplePt j`, `u_rep` jumps by `-1 / α`. -/
theorem jump_control_of_normality {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    {x₁ x₂ : DensityW1Inf} {u : DensityLInf} {γ : ℝ} {lam₂ : Fin (n + 1) → DensityW1Inf}
    (hadj : IsGeneralAdjointSystem g α β w x₁ x₂ u 1 γ lam₂) :
    (∀ᵐ t ∂MeasureTheory.volume.restrict densityDomain, u t = -concatStages g lam₂ t) ∧
      ∀ j : Fin n,
        Filter.Tendsto (fun t ↦ -concatStages g lam₂ t) (𝓝[<] (g.samplePt j))
          (𝓝 (evalAt (-lam₂ j.castSucc) 1)) ∧
        Filter.Tendsto (fun t ↦ -concatStages g lam₂ t) (𝓝[>] (g.samplePt j))
          (𝓝 (evalAt (-lam₂ j.succ) 0)) ∧
        evalAt (-lam₂ j.succ) 0 = evalAt (-lam₂ j.castSucc) 1 - 1 / α := by
  rcases (isGeneralAdjointSystem_iff.1 hadj) with ⟨_, _, _, _, _, hjmp, hctrl⟩
  refine ⟨by simpa only [one_mul] using hctrl, fun j ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa only [evalAt_neg] using (tendsto_concatStages_nhdsLT_samplePt g lam₂ j).neg
  · simpa only [evalAt_neg] using (tendsto_concatStages_nhdsGT_samplePt g lam₂ j).neg
  · have hj := hjmp j; simp only [one_div] at hj; simp only [evalAt_neg, one_div]; linarith

/-! ### 4. Stage Continuity and Multistage Admissibility Equivalence -/

/-- Any stagewise adjoint system satisfies junction continuity `HasStageContinuity lam₁`. -/
theorem hasStageContinuity_lam1_of_isStageAdjointSystem {n : ℕ} {g : SampleGrid n} {α β : ℝ}
    {w : ℝ → ℝ} {x₁ x₂ : Fin (n + 1) → DensityW1Inf} {u : Fin (n + 1) → DensityLInf} {lam₀ : ℝ}
    {lam₁ lam₂ : Fin (n + 1) → DensityW1Inf}
    (hadj : IsStageAdjointSystem g α β w x₁ x₂ u lam₀ lam₁ lam₂) : HasStageContinuity lam₁ :=
  (isStageAdjointSystem_iff.1 hadj).2.2.2.2.1

/-- Any `(OCP)`-admissible trajectory rescales to stagewise states with `HasStageContinuity`,
boundary values `0` and `1`, and the stagewise rescaled state ODEs. -/
theorem stageRescale_isOCPAdmissible {n : ℕ} (g : SampleGrid n) {x₁ x₂ : DensityW1Inf}
    {u : DensityLInf} (hadm : IsOCPAdmissible x₁ x₂ u) :
    HasStageContinuity (fun i ↦ stageRescaleW1Inf g i x₁) ∧
      HasStageContinuity (fun i ↦ stageRescaleW1Inf g i x₂) ∧
      (evalAt (stageRescaleW1Inf g 0 x₁) 0 = 0 ∧
        evalAt (stageRescaleW1Inf g (Fin.last n) x₁) 1 = 1) ∧
      (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
        TauCeti.W1p.gradient (stageRescaleW1Inf g i x₁) s =
          g.stageDuration i * Real.exp (evalAt (stageRescaleW1Inf g i x₂) s)) ∧
      (∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
        TauCeti.W1p.gradient (stageRescaleW1Inf g i x₂) s =
          g.stageDuration i * stageRescaleLInf g i u s) := by
  rcases hadm with ⟨hode1, h0, h1, hu⟩
  refine ⟨hasStageContinuity_stageRescaleW1Inf g x₁, hasStageContinuity_stageRescaleW1Inf g x₂,
    ⟨by rw [evalAt_stageRescaleW1Inf g 0 x₁ (Set.left_mem_Icc.2 zero_le_one), g.stageTime_zero,
          Fin.castSucc_zero, g.pts_zero_eq, h0],
     by rw [evalAt_stageRescaleW1Inf g (Fin.last n) x₁ (Set.right_mem_Icc.2 zero_le_one),
          g.stageTime_one, Fin.succ_last, g.pts_last_eq, h1]⟩,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · change ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _
    filter_upwards [gradient_stageRescaleW1Inf_ae g i x₁, ae_restrict_comp_stageTime g i hode1,
      ae_restrict_mem measurableSet_Ioo] with s hgrad hode hs
    rw [hgrad, hode, evalAt_stageRescaleW1Inf g i x₂ (Set.Ioo_subset_Icc_self hs)]
  · filter_upwards [gradient_stageRescaleW1Inf_ae g i x₂,
      stageRescaleLInf_ae g i u] with s hgrad hres
    rw [hgrad, hu, hres]

private def concatStageLInfFun {n : ℕ} (g : SampleGrid n) (u : Fin (n + 1) → DensityLInf)
    (t : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), Set.indicator (Set.Ioc (g.pts i.castSucc) (g.pts i.succ))
    (fun r ↦ u i (g.stageCoord i r)) t

private lemma concatStageLInfFun_eq_of_mem_Ioc {n : ℕ} (g : SampleGrid n)
    (u : Fin (n + 1) → DensityLInf) {i : Fin (n + 1)} {t : ℝ}
    (ht : t ∈ Set.Ioc (g.pts i.castSucc) (g.pts i.succ)) :
    concatStageLInfFun g u t = u i (g.stageCoord i t) := by
  have huniq := g.isStrictIntervalSubdivision.isIntervalSubdivision.existsUnique_mem_Ioc
    ⟨(g.pts_mem_Icc i.castSucc).1.trans_lt ht.1, ht.2.trans (g.pts_mem_Icc i.succ).2⟩
  rw [concatStageLInfFun, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem ht _
  · exact fun j _ hji ↦ Set.indicator_of_notMem
      (fun hj ↦ hji ((huniq.choose_spec.2 j hj).trans (huniq.choose_spec.2 i ht).symm)) _
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma memLp_concatStageLInfFun {n : ℕ} (g : SampleGrid n) (u : Fin (n + 1) → DensityLInf) :
    MeasureTheory.MemLp (concatStageLInfFun g u) ⊤ (volume.restrict densityDomain) := by
  have hsm : StronglyMeasurable (concatStageLInfFun g u) := by
    rw [show concatStageLInfFun g u = ∑ i : Fin (n + 1), Set.indicator
      (Set.Ioc (g.pts i.castSucc) (g.pts i.succ)) (fun r ↦ u i (g.stageCoord i r)) from
        funext fun _ ↦ (Finset.sum_apply _ _ _).symm]
    refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      ((Lp.stronglyMeasurable (u i)).comp_measurable
        (by simp only [SampleGrid.stageCoord_def]; fun_prop :
          Continuous (fun r ↦ g.stageCoord i r)).measurable).indicator measurableSet_Ioc
  refine MeasureTheory.memLp_top_of_bound hsm.aestronglyMeasurable (∑ i : Fin (n + 1), ‖u i‖) ?_
  rw [ae_densityDomain_iff_forall_stage g]; intro i
  filter_upwards [ae_restrict_comp_stageCoord g i (MeasureTheory.Lp.ae_norm_le_norm_top (u i)),
    ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [concatStageLInfFun_eq_of_mem_Ioc g u (Set.Ioo_subset_Ioc_self hmem)]
  exact ht.trans (Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j)) (Finset.mem_univ i))

private def concatStagesLInf {n : ℕ} (g : SampleGrid n) (u : Fin (n + 1) → DensityLInf) :
    DensityLInf := (memLp_concatStageLInfFun g u).toLp (concatStageLInfFun g u)

private lemma stageRescaleLInf_concatStagesLInf {n : ℕ} (g : SampleGrid n)
    (u : Fin (n + 1) → DensityLInf) (i : Fin (n + 1)) :
    stageRescaleLInf g i (concatStagesLInf g u) = u i := by
  rw [MeasureTheory.Lp.ext_iff]; change ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _
  filter_upwards [stageRescaleLInf_ae g i (concatStagesLInf g u),
    ae_restrict_comp_stageTime g i (memLp_concatStageLInfFun g u).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioo] with s hres hcoe hs
  rw [hres, concatStagesLInf, hcoe, concatStageLInfFun_eq_of_mem_Ioc g u
    (Set.Ioo_subset_Ioc_self ((g.stageTime_mem_Ioo_iff i s).2 hs)), g.stageCoord_stageTime]

private def concatStageGrad {n : ℕ} (g : SampleGrid n) (x : Fin (n + 1) → DensityW1Inf) : ℝ → ℝ :=
  concatStageLInfFun g (fun i ↦ (g.stageDuration i)⁻¹ • TauCeti.W1p.gradient (x i))

private lemma intervalIntegrable_concatStageGrad {n : ℕ} (g : SampleGrid n)
    (x : Fin (n + 1) → DensityW1Inf) : IntervalIntegrable (concatStageGrad g x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    ((memLp_concatStageLInfFun g _).integrable le_top)

private lemma integral_concatStageGrad_stage {n : ℕ} (g : SampleGrid n)
    (x : Fin (n + 1) → DensityW1Inf) (i : Fin (n + 1)) {a b : ℝ}
    (ha : a ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ))
    (hb : b ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ)) (hab : a ≤ b) :
    ∫ τ in a..b, concatStageGrad g x τ =
      evalAt (x i) (g.stageCoord i b) - evalAt (x i) (g.stageCoord i a) := by
  have hae : ∀ᵐ τ ∂volume.restrict (Set.Ioc (g.pts i.castSucc) (g.pts i.succ)),
      concatStageGrad g x τ =
        (g.stageDuration i)⁻¹ * TauCeti.W1p.gradient (x i) (g.stageCoord i τ) := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_comp_stageCoord g i
        (MeasureTheory.Lp.coeFn_smul (g.stageDuration i)⁻¹ (TauCeti.W1p.gradient (x i))),
      ae_restrict_mem measurableSet_Ioo] with τ hsm hmem
    rw [concatStageGrad, concatStageLInfFun_eq_of_mem_Ioc g _ (Set.Ioo_subset_Ioc_self hmem),
      hsm, Pi.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_congr_ae (f := concatStageGrad g x)
      (g := fun τ ↦ (g.stageDuration i)⁻¹ * TauCeti.W1p.gradient (x i) (g.stageCoord i τ)) (by
      filter_upwards [(MeasureTheory.ae_restrict_iff' measurableSet_Ioc).1 hae] with τ hτ hmem
      rw [Set.uIoc_of_le hab] at hmem; exact hτ ⟨ha.1.trans_lt hmem.1, hmem.2.trans hb.2⟩),
    intervalIntegral.integral_const_mul,
    show (fun τ ↦ TauCeti.W1p.gradient (x i) (g.stageCoord i τ)) =
      fun τ ↦ TauCeti.W1p.gradient (x i) ((τ - g.pts i.castSucc) / g.stageDuration i) from rfl,
    intervalIntegral.integral_comp_sub_right
      (fun r ↦ TauCeti.W1p.gradient (x i) (r / g.stageDuration i)) (g.pts i.castSucc),
    intervalIntegral.integral_comp_div (fun s ↦ TauCeti.W1p.gradient (x i) s)
      (g.stageDuration_ne_zero i), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (g.stageDuration_ne_zero i), one_mul]
  exact integral_gradient_eq_evalAt_sub (x i)
    ((g.stageCoord_mem_Icc_iff i a).2 ha) ((g.stageCoord_mem_Icc_iff i b).2 hb)

private lemma concatStages_eq_add_integral {n : ℕ} (g : SampleGrid n)
    {x : Fin (n + 1) → DensityW1Inf} (hx : HasStageContinuity x) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    concatStages g x t = evalAt (x 0) 0 + ∫ τ in (0 : ℝ)..t, concatStageGrad g x τ := by
  have hint : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      IntervalIntegrable (concatStageGrad g x) volume a b := fun ha hb hab ↦
    (intervalIntegrable_concatStageGrad g x).mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc ha.1 hb.2)
  have hpts : ∀ (k : ℕ) (hk : k < n + 1),
      ∫ τ in (0 : ℝ)..g.pts ⟨k, Nat.lt_succ_of_lt hk⟩, concatStageGrad g x τ =
        evalAt (x ⟨k, hk⟩) 0 - evalAt (x 0) 0 := by
    intro k; induction k with
    | zero => intro _; change ∫ τ in (0 : ℝ)..g.pts 0, _ = _; simp [g.pts_zero_eq]
    | succ k ih =>
      intro hk; let i : Fin (n + 1) := ⟨k, Nat.lt_of_succ_lt hk⟩
      have hle := (g.strictMono i.castSucc_lt_succ).le
      rw [show g.pts ⟨k + 1, Nat.lt_succ_of_lt hk⟩ = g.pts i.succ from rfl,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint (Set.left_mem_Icc.2 zero_le_one) (g.pts_mem_Icc i.castSucc)
            (g.pts_mem_Icc i.castSucc).1)
          (hint (g.pts_mem_Icc i.castSucc) (g.pts_mem_Icc i.succ) hle),
        integral_concatStageGrad_stage g x i (Set.left_mem_Icc.2 hle) (Set.right_mem_Icc.2 hle) hle,
        g.stageCoord_right, g.stageCoord_left,
        show ∫ τ in (0 : ℝ)..g.pts i.castSucc, concatStageGrad g x τ =
          evalAt (x i) 0 - evalAt (x 0) 0 from ih (Nat.lt_of_succ_lt hk),
        show evalAt (x i) 1 = evalAt (x ⟨k + 1, hk⟩) 0 from hx ⟨k, Nat.lt_of_succ_lt_succ hk⟩]
      ring
  rcases ht.1.eq_or_lt with rfl | hpos
  · simp only [concatStages_zero, intervalIntegral.integral_same, add_zero]
  · obtain ⟨i, hi, _⟩ :=
      g.isStrictIntervalSubdivision.isIntervalSubdivision.existsUnique_mem_Ioc ⟨hpos, ht.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint (Set.left_mem_Icc.2 zero_le_one) (g.pts_mem_Icc i.castSucc)
          (g.pts_mem_Icc i.castSucc).1) (hint (g.pts_mem_Icc i.castSucc) ht hi.1.le),
      integral_concatStageGrad_stage g x i (Set.left_mem_Icc.2 (g.strictMono i.castSucc_lt_succ).le)
        (Set.Ioc_subset_Icc_self hi) hi.1.le, g.stageCoord_left,
      show ∫ τ in (0 : ℝ)..g.pts i.castSucc, concatStageGrad g x τ =
        evalAt (x i) 0 - evalAt (x 0) 0 from hpts i.1 i.2, concatStages_eq_evalAt_of_mem_Ioc g x hi]
    ring

private lemma ac_concatStages_of_hasStageContinuity {n : ℕ} (g : SampleGrid n)
    {x : Fin (n + 1) → DensityW1Inf} (hx : HasStageContinuity x) :
    AbsolutelyContinuousOnInterval (concatStages g x) 0 1 :=
  ((absolutelyContinuousOnInterval_evalAt (TauCeti.W1p.const (evalAt (x 0) 0))).add
    ((intervalIntegrable_concatStageGrad g x).absolutelyContinuousOnInterval_intervalIntegral'
      Set.left_mem_uIcc)).congr fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [Pi.add_apply, evalAt_const, concatStages_eq_add_integral g hx ht]

/-- Stagewise `W^{1,∞}(0, 1)` functions with `HasStageContinuity` concatenate continuously on
`[0, 1]`. -/
theorem continuousOn_concatStages_of_hasStageContinuity {n : ℕ} (g : SampleGrid n)
    {x : Fin (n + 1) → DensityW1Inf} (hx : HasStageContinuity x) :
    ContinuousOn (concatStages g x) (Set.Icc 0 1) := by
  simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
    (ac_concatStages_of_hasStageContinuity g hx).continuousOn

/-- Stagewise `W^{1,∞}(0, 1)` functions satisfying `HasStageContinuity` glue to a global
`W^{1,∞}(0, 1)` function matching `concatStages g x` on `[0, 1]` and recovering `x` on stages. -/
theorem exists_w1inf_of_hasStageContinuity {n : ℕ} (g : SampleGrid n)
    {x : Fin (n + 1) → DensityW1Inf} (hx : HasStageContinuity x) :
    ∃ y : DensityW1Inf,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, evalAt y t = concatStages g x t) ∧
      ∀ i : Fin (n + 1), stageRescaleW1Inf g i y = x i := by
  have hac := ac_concatStages_of_hasStageContinuity g hx
  have hdf : MeasureTheory.MemLp (deriv (concatStages g x)) ⊤ (volume.restrict densityDomain) := by
    refine (memLp_concatStageLInfFun g
      (fun i ↦ (g.stageDuration i)⁻¹ • TauCeti.W1p.gradient (x i))).ae_eq ?_
    change ∀ᵐ t ∂volume.restrict (densityDomain : Set ℝ), _
    rw [ae_densityDomain_iff_forall_stage g]; intro i
    filter_upwards [ae_restrict_comp_stageCoord g i (ae_restrict_hasDerivAt_evalAt (x i)),
      ae_restrict_comp_stageCoord g i
        (MeasureTheory.Lp.coeFn_smul (g.stageDuration i)⁻¹ (TauCeti.W1p.gradient (x i))),
      ae_restrict_mem measurableSet_Ioo] with t ht_der hsm ht_mem
    have heq : (fun r ↦ evalAt (x i) (g.stageCoord i r)) =ᶠ[𝓝 t] concatStages g x :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun r hr ↦
        (concatStages_eq_evalAt_of_mem_Ioo g x hr).symm
    have hd := (ht_der.comp t (g.hasDerivAt_stageCoord i t)).congr_of_eventuallyEq heq.symm
    rw [hd.deriv, concatStageLInfFun_eq_of_mem_Ioc g _ (Set.Ioo_subset_Ioc_self ht_mem), hsm,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨ofAbsContLInf hac hdf, fun t ht ↦ evalAt_ofAbsContLInf hac hdf ht, fun i ↦ ?_⟩
  apply eq_of_evalAt_eqOn; intro s hs
  rw [evalAt_stageRescaleW1Inf g i _ hs,
    evalAt_ofAbsContLInf hac hdf (g.stageTime_mem_Icc_unit i hs)]
  rcases hs.1.eq_or_lt with rfl | hpos
  · rw [g.stageTime_zero]
    exact Fin.cases (by rw [Fin.castSucc_zero, g.pts_zero_eq, concatStages_zero])
      (fun j ↦ by rw [← g.samplePt_def, concatStages_samplePt, hx j]) i
  · rw [concatStages_eq_evalAt_of_mem_Ioc g x
      ⟨(by rw [← g.stageTime_zero]; exact g.strictMono_stageTime i hpos),
        ((g.stageTime_mem_Icc_iff i s).2 hs).2⟩, g.stageCoord_stageTime]

/-- Stagewise states and controls with `HasStageContinuity`, global endpoint conditions, and the
rescaled ODEs glue to an `(OCP)`-admissible triple `(gx₁, gx₂, gu)` recovering `(x₁, x₂, u)`. -/
theorem exists_isOCPAdmissible_of_stageStates {n : ℕ} (g : SampleGrid n)
    {x₁ x₂ : Fin (n + 1) → DensityW1Inf} {u : Fin (n + 1) → DensityLInf}
    (hx₁ : HasStageContinuity x₁) (hx₂ : HasStageContinuity x₂)
    (h0 : evalAt (x₁ 0) 0 = 0) (h1 : evalAt (x₁ (Fin.last n)) 1 = 1)
    (hode1 : ∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
      TauCeti.W1p.gradient (x₁ i) s = g.stageDuration i * Real.exp (evalAt (x₂ i) s))
    (hode2 : ∀ i : Fin (n + 1), ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
      TauCeti.W1p.gradient (x₂ i) s = g.stageDuration i * u i s) :
    ∃ (gx₁ gx₂ : DensityW1Inf) (gu : DensityLInf),
      IsOCPAdmissible gx₁ gx₂ gu ∧
      (∀ i : Fin (n + 1), stageRescaleW1Inf g i gx₁ = x₁ i) ∧
      (∀ i : Fin (n + 1), stageRescaleW1Inf g i gx₂ = x₂ i) ∧
      (∀ i : Fin (n + 1), stageRescaleLInf g i gu = u i) := by
  obtain ⟨gx₁, hgx1_eval, hgx1_res⟩ := exists_w1inf_of_hasStageContinuity g hx₁
  obtain ⟨gx₂, _, hgx2_res⟩ := exists_w1inf_of_hasStageContinuity g hx₂
  refine ⟨gx₁, gx₂, concatStagesLInf g u, ⟨?_,
    by rw [hgx1_eval 0 (Set.left_mem_Icc.2 zero_le_one), concatStages_zero, h0],
    by rw [hgx1_eval 1 (Set.right_mem_Icc.2 zero_le_one), concatStages_one, h1], ?_⟩,
    hgx1_res, hgx2_res, stageRescaleLInf_concatStagesLInf g u⟩
  · rw [ae_densityDomain_iff_forall_stage g]; intro i
    have hst : ∀ᵐ s ∂volume.restrict (densityDomain : Set ℝ),
        TauCeti.W1p.gradient gx₁ (g.stageTime i s) = Real.exp (evalAt (x₂ i) s) := by
      filter_upwards [hgx1_res i ▸ gradient_stageRescaleW1Inf_ae g i gx₁, hode1 i] with s hgs hs
      exact mul_left_cancel₀ (g.stageDuration_ne_zero i) (hgs.symm.trans hs)
    filter_upwards [ae_restrict_comp_stageCoord g i hst,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [g.stageTime_stageCoord] at ht
    rw [ht, ← hgx2_res i, evalAt_stageRescaleW1Inf g i gx₂
      (Set.Ioo_subset_Icc_self ((g.stageCoord_mem_Ioo_iff i t).2 hmem)), g.stageTime_stageCoord]
  · rw [MeasureTheory.Lp.ext_iff]; change ∀ᵐ t ∂volume.restrict (densityDomain : Set ℝ), _
    rw [ae_densityDomain_iff_forall_stage g]; intro i
    have hst : ∀ᵐ s ∂volume.restrict (densityDomain : Set ℝ),
        TauCeti.W1p.gradient gx₂ (g.stageTime i s) = concatStagesLInf g u (g.stageTime i s) := by
      filter_upwards [hgx2_res i ▸ gradient_stageRescaleW1Inf_ae g i gx₂, hode2 i,
        stageRescaleLInf_concatStagesLInf g u i ▸ stageRescaleLInf_ae g i (concatStagesLInf g u)]
        with s hgs hs hru
      exact (mul_left_cancel₀ (g.stageDuration_ne_zero i) (hgs.symm.trans hs)).trans hru
    filter_upwards [ae_restrict_comp_stageCoord g i hst] with t ht
    rwa [g.stageTime_stageCoord] at ht

end Papers.arxiv_2510_00835
