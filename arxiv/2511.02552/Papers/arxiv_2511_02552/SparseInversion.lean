module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mattuschka, Daniel Walter, Max von
   Danwitz, Alexander Popp, "Sparse Source Identification in Transient Advection-Diffusion
   Problems with a Primal-Dual-Active-Point Strategy", arXiv:2511.02552,
   https://arxiv.org/abs/2511.02552v2, DOI: https://doi.org/10.1016/j.cma.2026.118854. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.RadonMeasure.Representer
public import Papers.arxiv_2511_02552.ForwardAdjoint
public import Papers.arxiv_2511_02552.SourceModels
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Sparse Variational Regularization, Representer Theorem, and Active-Set Equivalence

Formalization in Lean with standard axioms of the sparse measure inversion framework
$(\mathcal{P}_{\mathcal{M}})$, lifted parameter-to-observable and pre-dual adjoint operators,
sparse optimality and Boyer–Carioni dimension bound (`thm:optimality`), non-uniqueness remark,
finite-dimensional active-set equivalence (`coroll:finiteopt`), commutative diagram
(`fig:summary_measure`), and PDE shape-kernel specializations from Marco Mattuschka, Daniel Walter,
Max von Danwitz, and Alexander Popp, *Sparse Source Identification in Transient Advection-Diffusion
Problems with a Primal-Dual-Active-Point Strategy* (`arXiv:2511.02552v2`).

## Main declarations

- **Linear source parameterization and pre-dual operators**:
  `Papers.arxiv_2511_02552.SparseInversion.paramInitial`,
  `Papers.arxiv_2511_02552.SparseInversion.paramContinuous`,
  `Papers.arxiv_2511_02552.SparseInversion.paramInitial_weightedDiracSum_of_nonneg`,
  `Papers.arxiv_2511_02552.SparseInversion.initialPredual`,
  `Papers.arxiv_2511_02552.SparseInversion.continuousPredual`,
  `Papers.arxiv_2511_02552.SparseInversion.liftedPto`,
  `Papers.arxiv_2511_02552.SparseInversion.inner_liftedPto_eq_integral`,
  `Papers.arxiv_2511_02552.SparseInversion.radonForward_initialPredual_eq`.
- **Sparse inverse problem $(\mathcal{P}_{\mathcal{M}})$, Theorem 1, Remark 1, and Corollary 1**:
  `Papers.arxiv_2511_02552.SparseInversion.sparseContaminantObjective`,
  `Papers.arxiv_2511_02552.SparseInversion.dualPotentials`,
  `Papers.arxiv_2511_02552.SparseInversion.exists_sparse_minimizer_sparseContaminantObjective`,
  `Papers.arxiv_2511_02552.SparseInversion.isMin_sparseContaminantObjective_iff_dual`,
  `Papers.arxiv_2511_02552.SparseInversion.isMin_sparseContaminantObjective_iff_sSup_dual`,
  `Papers.arxiv_2511_02552.SparseInversion.nonuniqueness_sparseContaminantObjective`,
  `Papers.arxiv_2511_02552.SparseInversion.activeIntensityObjective`,
  `Papers.arxiv_2511_02552.SparseInversion.isMinOn_activeIntensityObjective_of_isMin`,
  `Papers.arxiv_2511_02552.SparseInversion.isMin_sparseContaminantObjective_iff_dual_of_isMinOn`.
- **Advection–diffusion shape-model dual specializations**:
  `Papers.arxiv_2511_02552.SparseInversion.driftedInitialEllipticDual_eq`,
  `Papers.arxiv_2511_02552.SparseInversion.driftedInitialDiracDual_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.02552v2`):

- `\label{sec:sparseReg}`, `\label{eq:finiteSum}`–`\label{eq:adjoint_term}` (Section 2.2,
  lines 165–201) and Figure 3 (`\label{fig:summary_measure}`, lines 308–334):
  `paramInitial`, `paramContinuous`, `initialPredual`, `continuousPredual`, `liftedPto`,
  `inner_liftedPto_eq_integral`, `radonForward_initialPredual_eq`.
- Theorem 1 (`\label{thm:optimality}`, lines 202–257):
  `exists_sparse_minimizer_sparseContaminantObjective`,
  `isMin_sparseContaminantObjective_iff_dual`, `isMin_sparseContaminantObjective_iff_sSup_dual`.
- Remark 1 (lines 258–260): `nonuniqueness_sparseContaminantObjective`.
- Corollary 1 (`\label{coroll:finiteopt}`, lines 261–306):
  `activeIntensityObjective`, `sparseContaminantObjective_weightedDiracSum_eq`,
  `isMinOn_activeIntensityObjective_of_isMin`,
  `isMin_sparseContaminantObjective_iff_dual_of_isMinOn`.
- Section 5.3.2 Equation (14) (lines 761–770) and Section 5.3.3 (lines 787–789):
  `driftedInitialEllipticDual_eq`, `driftedInitialDiracDual_eq`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory PaperLib.MeasureTheory PaperLib.Optimization Set Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction PaperLib.Optimization

namespace Papers.arxiv_2511_02552
namespace SparseInversion

/-! ### 1. Linear Source Parameterization and Pre-Dual Adjoint Operators -/

section SourceParametrization

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Transpose a continuous two-variable spatial kernel `S(x, z) ↦ S(z, x)`. -/
def swapKernel (S : C(K × K, ℝ)) : C(K × K, ℝ) :=
  ⟨fun p ↦ S (p.2, p.1), S.continuous.comp (continuous_snd.prodMk continuous_fst)⟩

theorem continuous_integral_fst [CompactSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (S : C(K × K, ℝ)) : Continuous fun z : K ↦ ∫ x, S (x, z) ∂μ := by
  simpa only [swapKernel, ContinuousMap.coe_mk, ContinuousMap.one_apply, mul_one] using
    AdvectionDiffusion.continuous_ellipticGreenIntegral μ (swapKernel S) 1

/-- Linear initial-source parameterization map
`m_I(μ_I)(z) = ∫ x, S_I (x, z) ∂μ_I` mapping `FiniteMeasure K` to `C(K, ℝ)`. -/
def paramInitial [CompactSpace K] (S_I : C(K × K, ℝ)) (μ_I : FiniteMeasure K) : C(K, ℝ) :=
  ⟨fun z ↦ ∫ x, S_I (x, z) ∂(μ_I : Measure K), continuous_integral_fst (μ_I : Measure K) S_I⟩

theorem paramInitial_def [CompactSpace K] (S_I : C(K × K, ℝ)) (μ_I : FiniteMeasure K) :
    paramInitial S_I μ_I =
      ⟨fun z ↦ ∫ x, S_I (x, z) ∂(μ_I : Measure K), continuous_integral_fst (μ_I : Measure K) S_I⟩ :=
  rfl

@[simp, grind =]
theorem paramInitial_apply [CompactSpace K] (S_I : C(K × K, ℝ)) (μ_I : FiniteMeasure K) (z : K) :
    paramInitial S_I μ_I z = ∫ x, S_I (x, z) ∂(μ_I : Measure K) := rfl

/-- Linear continuous-source parameterization map
`m_C(μ_C)(z) = ∫ x, S_C (x, z) ∂μ_C` mapping `FiniteMeasure K` to `C(K, ℝ)`. -/
def paramContinuous [CompactSpace K] (S_C : C(K × K, ℝ)) (μ_C : FiniteMeasure K) : C(K, ℝ) :=
  ⟨fun z ↦ ∫ x, S_C (x, z) ∂(μ_C : Measure K), continuous_integral_fst (μ_C : Measure K) S_C⟩

theorem paramContinuous_def [CompactSpace K] (S_C : C(K × K, ℝ)) (μ_C : FiniteMeasure K) :
    paramContinuous S_C μ_C =
      ⟨fun z ↦ ∫ x, S_C (x, z) ∂(μ_C : Measure K), continuous_integral_fst (μ_C : Measure K) S_C⟩ :=
  rfl

@[simp, grind =]
theorem paramContinuous_apply [CompactSpace K] (S_C : C(K × K, ℝ)) (μ_C : FiniteMeasure K) (z : K) :
    paramContinuous S_C μ_C z = ∫ x, S_C (x, z) ∂(μ_C : Measure K) := rfl

/-- Finite conic Dirac sum representation `\eqref{eq:finiteSum}` for `paramInitial`. -/
theorem paramInitial_weightedDiracSum_of_nonneg [CompactSpace K] (S_I : C(K × K, ℝ)) {N : ℕ}
    (x : Fin N → K) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (z : K) :
    paramInitial S_I (FiniteMeasure.weightedDiracSum x w) z = ∑ i, w i * S_I (x i, z) := by
  rw [paramInitial_apply]
  have hcont : StronglyMeasurable fun u : K ↦ S_I (u, z) :=
    (S_I.continuous.comp (continuous_id.prodMk continuous_const)).stronglyMeasurable
  exact FiniteMeasure.integral_weightedDiracSum_of_nonneg' x hw hcont

/-- Finite conic Dirac sum representation `\eqref{eq:finiteSum}` for `paramContinuous`. -/
theorem paramContinuous_weightedDiracSum_of_nonneg [CompactSpace K] (S_C : C(K × K, ℝ)) {N : ℕ}
    (x : Fin N → K) {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (z : K) :
    paramContinuous S_C (FiniteMeasure.weightedDiracSum x w) z = ∑ i, w i * S_C (x i, z) := by
  rw [paramContinuous_apply]
  have hcont : StronglyMeasurable fun u : K ↦ S_C (u, z) :=
    (S_C.continuous.comp (continuous_id.prodMk continuous_const)).stronglyMeasurable
  exact FiniteMeasure.integral_weightedDiracSum_of_nonneg' x hw hcont

/-- Pre-dual initial operator `y ↦ (x ↦ ∫ z, S_I (x, z) * Q₀ y z ∂ν)` in
`\eqref{eq:adjoint_term}`. -/
def initialPredual [CompactSpace K] (ν : Measure K) [IsFiniteMeasure ν] (S_I : C(K × K, ℝ))
    {N_obs : ℕ} (Q₀ : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ)) :
    EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ) :=
  (AdvectionDiffusion.ellipticGreenInv ν S_I).comp Q₀

theorem initialPredual_def [CompactSpace K] (ν : Measure K) [IsFiniteMeasure ν] (S_I : C(K × K, ℝ))
    {N_obs : ℕ} (Q₀ : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ)) :
    initialPredual ν S_I Q₀ = (AdvectionDiffusion.ellipticGreenInv ν S_I).comp Q₀ := rfl

@[simp, grind =]
theorem initialPredual_apply [CompactSpace K] (ν : Measure K) [IsFiniteMeasure ν]
    (S_I : C(K × K, ℝ)) {N_obs : ℕ} (Q₀ : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (y : EuclideanSpace ℝ (Fin N_obs)) (x : K) :
    initialPredual ν S_I Q₀ y x = ∫ z, S_I (x, z) * Q₀ y z ∂ν := rfl

private def timeSpaceKernelCMap {T : ℝ} (S_C : C(K × K, ℝ))
    (q : C(Icc 0 T × K, ℝ)) : C((K × Icc 0 T) × K, ℝ) :=
  ⟨fun r ↦ S_C (r.1.1, r.2) * q (r.1.2, r.2),
    (S_C.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (q.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩

private def innerSpatialKernelCMap [CompactSpace K] {T : ℝ} (ν : Measure K) [IsFiniteMeasure ν]
    (S_C : C(K × K, ℝ)) (q : C(Icc 0 T × K, ℝ)) : C(K × Icc 0 T, ℝ) :=
  ⟨fun p ↦ ∫ z, S_C (p.1, z) * q (p.2, z) ∂ν,
    (TauCeti.continuous_integral_continuousMap (μ := ν)).comp
      (timeSpaceKernelCMap S_C q).curry.continuous⟩

theorem continuous_timeSpaceKernelIntegral [CompactSpace K] {T : ℝ} (hT : 0 ≤ T) (ν : Measure K)
    [IsFiniteMeasure ν] (S_C : C(K × K, ℝ)) (q : C(Icc 0 T × K, ℝ)) :
    Continuous fun x : K ↦
      ∫ t in (0 : ℝ)..T, ∫ z, S_C (x, z) * q (Set.projIcc 0 T hT t, z) ∂ν := by
  let Φ : C(K, C(Icc 0 T, ℝ)) := (innerSpatialKernelCMap ν S_C q).curry
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hΦ_cont : ContinuousAt Φ x₀ := Φ.continuous.continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds] at hΦ_cont
  have hpos : 0 < ε / (T + 1) := div_pos hε (by linarith)
  filter_upwards [hΦ_cont (ε / (T + 1)) hpos] with x hx
  rw [Real.dist_eq, ← intervalIntegral.integral_sub, ← Real.norm_eq_abs]
  · calc ‖∫ t in (0 : ℝ)..T,
            ((∫ z, S_C (x, z) * q (Set.projIcc 0 T hT t, z) ∂ν) -
             (∫ z, S_C (x₀, z) * q (Set.projIcc 0 T hT t, z) ∂ν))‖
        ≤ dist (Φ x) (Φ x₀) * |T - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
          change ‖Φ x (Set.projIcc 0 T hT t) - Φ x₀ (Set.projIcc 0 T hT t)‖ ≤ dist (Φ x) (Φ x₀)
          rw [← ContinuousMap.sub_apply, dist_eq_norm]
          exact (Φ x - Φ x₀).norm_coe_le_norm (Set.projIcc 0 T hT t)
      _ ≤ (ε / (T + 1)) * T := by
          rw [sub_zero, abs_of_nonneg hT]
          exact mul_le_mul_of_nonneg_right hx.le hT
      _ < (ε / (T + 1)) * (T + 1) := mul_lt_mul_of_pos_left (by linarith) hpos
      _ = ε := div_mul_cancel₀ _ (by linarith)
  · exact (((innerSpatialKernelCMap ν S_C q).curry x).continuous.comp
      (continuous_projIcc (h := hT))).intervalIntegrable 0 T
  · exact (((innerSpatialKernelCMap ν S_C q).curry x₀).continuous.comp
      (continuous_projIcc (h := hT))).intervalIntegrable 0 T

/-- Pre-dual continuous-source operator
`y ↦ (x ↦ ∫ t in 0..T, ∫ z, S_C (x, z) * Q_st y (projIcc t, z) ∂ν)` in `\eqref{eq:adjoint_term}`. -/
def continuousPredual [CompactSpace K] {T : ℝ} (hT : 0 ≤ T) (ν : Measure K) [IsFiniteMeasure ν]
    (S_C : C(K × K, ℝ)) {N_obs : ℕ}
    (Q_st : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(Icc 0 T × K, ℝ)) :
    EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        ⟨fun x ↦ ∫ t in (0 : ℝ)..T, ∫ z, S_C (x, z) * Q_st y (Set.projIcc 0 T hT t, z) ∂ν,
          continuous_timeSpaceKernelIntegral hT ν S_C (Q_st y)⟩
      map_add' := fun y₁ y₂ ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add, mul_add]
        have hint_z (u : EuclideanSpace ℝ (Fin N_obs)) (t : ℝ) :
            Integrable (fun z : K ↦ S_C (x, z) * Q_st u (Set.projIcc 0 T hT t, z)) ν :=
          ((timeSpaceKernelCMap S_C (Q_st u)).curry
            (x, Set.projIcc 0 T hT t)).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_t (u : EuclideanSpace ℝ (Fin N_obs)) :
            IntervalIntegrable
              (fun t : ℝ ↦ ∫ z, S_C (x, z) * Q_st u (Set.projIcc 0 T hT t, z) ∂ν) volume 0 T :=
          (((innerSpatialKernelCMap ν S_C (Q_st u)).curry x).continuous.comp
            (continuous_projIcc (h := hT))).intervalIntegrable 0 T
        simp_rw [fun t ↦ integral_add (hint_z y₁ t) (hint_z y₂ t)]
        exact intervalIntegral.integral_add (hint_t y₁) (hint_t y₂)
      map_smul' := fun c y ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, map_smul, smul_eq_mul,
          RingHom.id_apply]
        have hmul (t : ℝ) :
            (fun z : K ↦ S_C (x, z) * (c * Q_st y (Set.projIcc 0 T hT t, z))) =
              fun z ↦ c * (S_C (x, z) * Q_st y (Set.projIcc 0 T hT t, z)) := by ext; ring
        simp_rw [hmul, integral_const_mul, intervalIntegral.integral_const_mul] }
    (T * ν.real univ * ‖S_C‖ * ‖Q_st‖)
    fun y ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ by
      have hinner (t : ℝ) :
          ‖∫ z, S_C (x, z) * Q_st y (Set.projIcc 0 T hT t, z) ∂ν‖ ≤
            (‖S_C‖ * ‖Q_st y‖) * ν.real univ :=
        norm_integral_le_of_norm_le_const (ae_of_all ν fun z ↦ by
          rw [norm_mul]
          exact mul_le_mul (S_C.norm_coe_le_norm (x, z))
            ((Q_st y).norm_coe_le_norm (Set.projIcc 0 T hT t, z)) (norm_nonneg _) (norm_nonneg _))
      calc ‖∫ t in (0 : ℝ)..T, ∫ z, S_C (x, z) * Q_st y (Set.projIcc 0 T hT t, z) ∂ν‖
          ≤ ((‖S_C‖ * ‖Q_st y‖) * ν.real univ) * |T - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hinner t
        _ ≤ ((‖S_C‖ * (‖Q_st‖ * ‖y‖)) * ν.real univ) * T := by
            rw [sub_zero, abs_of_nonneg hT]
            gcongr
            exact Q_st.le_opNorm y
        _ = T * ν.real univ * ‖S_C‖ * ‖Q_st‖ * ‖y‖ := by ring

@[simp, grind =]
theorem continuousPredual_apply [CompactSpace K] {T : ℝ} (hT : 0 ≤ T) (ν : Measure K)
    [IsFiniteMeasure ν] (S_C : C(K × K, ℝ)) {N_obs : ℕ}
    (Q_st : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(Icc 0 T × K, ℝ))
    (y : EuclideanSpace ℝ (Fin N_obs)) (x : K) :
    continuousPredual hT ν S_C Q_st y x =
      ∫ t in (0 : ℝ)..T, ∫ z, S_C (x, z) * Q_st y (Set.projIcc 0 T hT t, z) ∂ν := rfl

/-- Lifted parameter-to-observable operator `F̂(μ_I, μ_C) = F_I(μ_I) + F_C(μ_C)` induced by the
component pre-dual operators `(FStar_I, FStar_C)` (`\eqref{eq:valueadj}`, Figure 3). -/
def liftedPto [CompactSpace K] {N_obs : ℕ}
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (μ_I μ_C : FiniteMeasure K) : EuclideanSpace ℝ (Fin N_obs) :=
  radonForward FStar_I μ_I + radonForward FStar_C μ_C

theorem liftedPto_def [CompactSpace K] {N_obs : ℕ}
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (μ_I μ_C : FiniteMeasure K) :
    liftedPto FStar_I FStar_C μ_I μ_C = radonForward FStar_I μ_I + radonForward FStar_C μ_C := rfl

/-- Exact lifted pre-dual pairing identity `\eqref{eq:valueadj}`:
`⟪y, F̂(μ_I, μ_C)⟫_ℝ = ∫ x, FStar_I y x ∂μ_I + ∫ x, FStar_C y x ∂μ_C`. -/
theorem inner_liftedPto_eq_integral [CompactSpace K] {N_obs : ℕ}
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (y : EuclideanSpace ℝ (Fin N_obs)) (μ_I μ_C : FiniteMeasure K) :
    ⟪y, liftedPto FStar_I FStar_C μ_I μ_C⟫_ℝ =
      (∫ x, FStar_I y x ∂(μ_I : Measure K)) + ∫ x, FStar_C y x ∂(μ_C : Measure K) := by
  rw [liftedPto_def, inner_add_right, inner_radonForward_right, inner_radonForward_right]

/-- Fubini bridge proving that when `F_I : C(K, ℝ) →L[ℝ] ℝ^{N_obs}` and
`Q₀ : ℝ^{N_obs} →L[ℝ] C(K, ℝ)` satisfy `⟪y, F_I m⟫ = ∫ z, m z * Q₀ y z ∂ν`, composing `F_I` with
`paramInitial S_I` coincides with `radonForward (initialPredual ν S_I Q₀)`. -/
theorem radonForward_initialPredual_eq [CompactSpace K] [SecondCountableTopology K]
    (ν : Measure K) [IsFiniteMeasure ν] (S_I : C(K × K, ℝ))
    {N_obs : ℕ} (F_I : C(K, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N_obs))
    (Q₀ : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (hadj : ∀ (y : EuclideanSpace ℝ (Fin N_obs)) (m : C(K, ℝ)),
      ⟪y, F_I m⟫_ℝ = ∫ z, m z * Q₀ y z ∂ν)
    (μ_I : FiniteMeasure K) :
    radonForward (initialPredual ν S_I Q₀) μ_I = F_I (paramInitial S_I μ_I) := by
  apply ext_inner_left ℝ; intro y
  rw [inner_radonForward_right, hadj y (paramInitial S_I μ_I)]
  let Φ : C(K × K, ℝ) := ⟨fun p ↦ S_I (p.1, p.2) * Q₀ y p.2,
    S_I.continuous.mul ((Q₀ y).continuous.comp continuous_snd)⟩
  have hΦ_int : Integrable Φ ((μ_I : Measure K).prod ν) :=
    Φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : (∫ x, initialPredual ν S_I Q₀ y x ∂(μ_I : Measure K)) =
      ∫ x, ∫ z, Φ (x, z) ∂ν ∂(μ_I : Measure K) := rfl
  have h2 : (∫ z, paramInitial S_I μ_I z * Q₀ y z ∂ν) =
      ∫ z, ∫ x, Φ (x, z) ∂(μ_I : Measure K) ∂ν :=
    integral_congr_ae (ae_of_all ν fun z ↦ by
      dsimp only [Φ, ContinuousMap.coe_mk]
      rw [paramInitial_apply, ← integral_mul_const])
  rw [h1, h2, integral_integral_swap hΦ_int]

end SourceParametrization

/-! ### 2. Sparse Variational Problem $(\mathcal{P}_{\mathcal{M}})$, Theorem 1, Remark 1,
and Corollary 1 -/

section SparseOptimality

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
variable {N_obs : ℕ}

/-- Two-component Tikhonov–Radon objective functional `J(μ_I, μ_C)` of Problem
$(\mathcal{P}_{\mathcal{M}})$ (`\eqref{eq:sparseObjective}`). -/
def sparseContaminantObjective [CompactSpace K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (α σ : ℝ) (μ_I μ_C : FiniteMeasure K) : ℝ :=
  (1 / (2 * σ ^ 2)) * ‖liftedPto FStar_I FStar_C μ_I μ_C - d‖ ^ 2 +
    α * ((μ_I : Measure K).real univ + (μ_C : Measure K).real univ)

theorem sparseContaminantObjective_def [CompactSpace K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (α σ : ℝ) (μ_I μ_C : FiniteMeasure K) :
    sparseContaminantObjective FStar_I FStar_C d α σ μ_I μ_C =
      (1 / (2 * σ ^ 2)) * ‖liftedPto FStar_I FStar_C μ_I μ_C - d‖ ^ 2 +
        α * ((μ_I : Measure K).real univ + (μ_C : Measure K).real univ) := rfl

theorem sparseContaminantObjective_eq_radonObjective [CompactSpace K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (α σ : ℝ) (μ_I μ_C : FiniteMeasure K) :
    sparseContaminantObjective FStar_I FStar_C d α σ μ_I μ_C =
      radonObjective (sumPredual FStar_I FStar_C) d α σ (FiniteMeasure.sumCombine μ_I μ_C) := by
  rw [sparseContaminantObjective_def, liftedPto_def, radonObjective_sumPredual_sumCombine]

/-- Coupled dual variables `(φ_I, φ_C) = -F̂⋆(y)` with `y = (1 / σ ^ 2) • (F̂(μ_I, μ_C) - d)`
(`\eqref{eq:defdual}`, `\eqref{eq:genericduals}`). -/
def dualPotentials [CompactSpace K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (σ : ℝ) (μ_I μ_C : FiniteMeasure K) :
    C(K, ℝ) × C(K, ℝ) :=
  let y := (1 / σ ^ 2) • (liftedPto FStar_I FStar_C μ_I μ_C - d)
  (-FStar_I y, -FStar_C y)

theorem dualPotentials_def [CompactSpace K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (σ : ℝ) (μ_I μ_C : FiniteMeasure K) :
    dualPotentials FStar_I FStar_C d σ μ_I μ_C =
      (-FStar_I ((1 / σ ^ 2) • (liftedPto FStar_I FStar_C μ_I μ_C - d)),
       -FStar_C ((1 / σ ^ 2) • (liftedPto FStar_I FStar_C μ_I μ_C - d))) := rfl

/-- **Theorem 1 (Dual support equivalence, `\eqref{eq:suppcondition}`)**:
for `σ ≠ 0` and strictly positive intensities `w_I, w_C > 0`, the sparse pair
`(weightedDiracSum x_I w_I, weightedDiracSum x_C w_C)` minimizes `sparseContaminantObjective` over
`FiniteMeasure K × FiniteMeasure K` if and only if the dual variables `(φ̄_I, φ̄_C)` satisfy
`φ̄_I(x) ≤ α`, `φ̄_C(x) ≤ α` everywhere on `K` and `φ̄_I(x_I i) = α`, `φ̄_C(x_C j) = α` at all
support points. -/
theorem isMin_sparseContaminantObjective_iff_dual [CompactSpace K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {N_I N_C : ℕ} (x_I : Fin N_I → K) {w_I : Fin N_I → ℝ} (hw_I : ∀ i, 0 < w_I i)
    (x_C : Fin N_C → K) {w_C : Fin N_C → ℝ} (hw_C : ∀ j, 0 < w_C j) :
    (∀ (ν_I ν_C : FiniteMeasure K),
        sparseContaminantObjective FStar_I FStar_C d α σ
          (FiniteMeasure.weightedDiracSum x_I w_I)
          (FiniteMeasure.weightedDiracSum x_C w_C) ≤
          sparseContaminantObjective FStar_I FStar_C d α σ ν_I ν_C) ↔
      let φ := dualPotentials FStar_I FStar_C d σ
        (FiniteMeasure.weightedDiracSum x_I w_I) (FiniteMeasure.weightedDiracSum x_C w_C)
      (∀ x : K, φ.1 x ≤ α) ∧ (∀ x : K, φ.2 x ≤ α) ∧
        (∀ i : Fin N_I, φ.1 (x_I i) = α) ∧ (∀ j : Fin N_C, φ.2 (x_C j) = α) := by
  simp only [sparseContaminantObjective_eq_radonObjective, dualPotentials_def, liftedPto_def]
  exact isMin_pair_iff_dual FStar_I FStar_C d α hσ x_I hw_I x_C hw_C

/-- Supremum (`max_{x ∈ K} φ̄(x) ≤ α`) form of Theorem 1 (`\eqref{eq:suppcondition}`) on nonempty
compact `K`. -/
theorem isMin_sparseContaminantObjective_iff_sSup_dual [CompactSpace K] [Nonempty K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {N_I N_C : ℕ} (x_I : Fin N_I → K) {w_I : Fin N_I → ℝ} (hw_I : ∀ i, 0 < w_I i)
    (x_C : Fin N_C → K) {w_C : Fin N_C → ℝ} (hw_C : ∀ j, 0 < w_C j) :
    (∀ (ν_I ν_C : FiniteMeasure K),
        sparseContaminantObjective FStar_I FStar_C d α σ
          (FiniteMeasure.weightedDiracSum x_I w_I)
          (FiniteMeasure.weightedDiracSum x_C w_C) ≤
          sparseContaminantObjective FStar_I FStar_C d α σ ν_I ν_C) ↔
      let φ := dualPotentials FStar_I FStar_C d σ
        (FiniteMeasure.weightedDiracSum x_I w_I) (FiniteMeasure.weightedDiracSum x_C w_C)
      sSup (range φ.1) ≤ α ∧ sSup (range φ.2) ≤ α ∧
        (∀ i : Fin N_I, φ.1 (x_I i) = α) ∧ (∀ j : Fin N_C, φ.2 (x_C j) = α) := by
  rw [isMin_sparseContaminantObjective_iff_dual FStar_I FStar_C d α hσ x_I hw_I x_C hw_C]
  dsimp only
  have h1 : (∀ x : K, (dualPotentials FStar_I FStar_C d σ (FiniteMeasure.weightedDiracSum x_I w_I)
      (FiniteMeasure.weightedDiracSum x_C w_C)).1 x ≤ α) ↔
      sSup (range (dualPotentials FStar_I FStar_C d σ (FiniteMeasure.weightedDiracSum x_I w_I)
      (FiniteMeasure.weightedDiracSum x_C w_C)).1) ≤ α :=
    ⟨fun h ↦ csSup_le (range_nonempty _) (forall_mem_range.mpr h),
     fun h x ↦ (le_csSup (isCompact_range (dualPotentials FStar_I FStar_C d σ
       (FiniteMeasure.weightedDiracSum x_I w_I)
       (FiniteMeasure.weightedDiracSum x_C w_C)).1.continuous).bddAbove (mem_range_self x)).trans h⟩
  have h2 : (∀ x : K, (dualPotentials FStar_I FStar_C d σ (FiniteMeasure.weightedDiracSum x_I w_I)
      (FiniteMeasure.weightedDiracSum x_C w_C)).2 x ≤ α) ↔
      sSup (range (dualPotentials FStar_I FStar_C d σ (FiniteMeasure.weightedDiracSum x_I w_I)
      (FiniteMeasure.weightedDiracSum x_C w_C)).2) ≤ α :=
    ⟨fun h ↦ csSup_le (range_nonempty _) (forall_mem_range.mpr h),
     fun h x ↦ (le_csSup (isCompact_range (dualPotentials FStar_I FStar_C d σ
       (FiniteMeasure.weightedDiracSum x_I w_I)
       (FiniteMeasure.weightedDiracSum x_C w_C)).2.continuous).bddAbove (mem_range_self x)).trans h⟩
  rw [h1, h2]

/-- **Remark 1 (Non-uniqueness witness, lines 258–260)**: on `K = Icc (0 : ℝ) 1` with `N_obs = 1`,
`sparseContaminantObjective` admits both a sparse Dirac minimizer `(δ₀, 0)` and a diffuse
non-sparse minimizer `(λ|_{[0, 1]}, 0)` outside `FiniteMeasure.sparseCone`. -/
theorem nonuniqueness_sparseContaminantObjective :
    let K := Set.Icc (0 : ℝ) 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let FStar_I : EuclideanSpace ℝ (Fin 1) →L[ℝ] C(K, ℝ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (1 : C(K, ℝ))
    let FStar_C : EuclideanSpace ℝ (Fin 1) →L[ℝ] C(K, ℝ) := 0
    let d : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e₀
    unitZeroDirac ∈ FiniteMeasure.sparseCone K ∧
      unitDiffuseMeasure ∉ FiniteMeasure.sparseCone K ∧
      (∀ ν_I ν_C : FiniteMeasure K,
        sparseContaminantObjective FStar_I FStar_C d 1 1 unitZeroDirac 0 ≤
          sparseContaminantObjective FStar_I FStar_C d 1 1 ν_I ν_C) ∧
      (∀ ν_I ν_C : FiniteMeasure K,
        sparseContaminantObjective FStar_I FStar_C d 1 1 unitDiffuseMeasure 0 ≤
          sparseContaminantObjective FStar_I FStar_C d 1 1 ν_I ν_C) := by
  intro K e₀ FStar_I FStar_C d
  obtain ⟨hsp_cone, _, hdiff_not_cone, hsp_min, hdiff_min, _⟩ :=
    nonuniqueness_sparse_and_diffuse_isMin_radonObjective
  have hF_eval (μ : FiniteMeasure K) :
      radonForward FStar_I μ = ((μ : Measure K).real univ) • e₀ := by
    apply ext_inner_left ℝ; intro y
    rw [inner_radonForward_right, inner_smul_right, EuclideanSpace.inner_single_right]
    have hconst : (fun x : K ↦ FStar_I y x) = fun _ ↦ y.ofLp 0 := by ext; simp [FStar_I]
    rw [hconst, integral_const, smul_eq_mul, RCLike.conj_to_real]
    ring
  have hobj (μ_I μ_C : FiniteMeasure K) :
      sparseContaminantObjective FStar_I FStar_C d 1 1 μ_I μ_C =
        (1 / 2 : ℝ) * ((μ_I : Measure K).real univ - 2) ^ 2 +
          ((μ_I : Measure K).real univ + (μ_C : Measure K).real univ) := by
    have hFC : radonForward FStar_C μ_C = 0 := by
      apply ext_inner_left ℝ; intro y
      rw [inner_radonForward_right, inner_zero_right]
      simp [FStar_C]
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    rw [sparseContaminantObjective_def, liftedPto_def, hFC, add_zero, hF_eval,
      ← sub_smul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]
    ring
  have hmin_of_one {μ_I : FiniteMeasure K} (h1 : (μ_I : Measure K).real univ = 1)
      (ν_I ν_C : FiniteMeasure K) :
      sparseContaminantObjective FStar_I FStar_C d 1 1 μ_I 0 ≤
        sparseContaminantObjective FStar_I FStar_C d 1 1 ν_I ν_C := by
    rw [hobj, hobj, h1, FiniteMeasure.toMeasure_zero]
    have hnn : 0 ≤ (ν_C : Measure K).real univ := measureReal_nonneg
    simp only [Measure.real, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero] at hnn ⊢
    nlinarith [sq_nonneg (((ν_I : Measure K) univ).toReal - 1)]
  have hdirac_mass : (unitZeroDirac : Measure K).real univ = 1 := by
    rw [unitZeroDirac_def, FiniteMeasure.toMeasure_dirac, Measure.real,
      Measure.dirac_apply_of_mem (mem_univ _), ENNReal.toReal_one]
  have hdiff_mass : (unitDiffuseMeasure : Measure K).real univ = 1 := by
    rw [toMeasure_unitDiffuseMeasure, Measure.real, measure_univ, ENNReal.toReal_one]
  exact ⟨hsp_cone, hdiff_not_cone, hmin_of_one hdirac_mass, hmin_of_one hdiff_mass⟩

/-- Finite-dimensional active-set intensity objective (`\eqref{eq:charabyfinite}`,
`\eqref{eq:finitealgo}`) for fixed candidate locations `(x_I, x_C)`. -/
def activeIntensityObjective [CompactSpace K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (α σ : ℝ) {N_I N_C : ℕ}
    (x_I : Fin N_I → K) (x_C : Fin N_C → K) (w_I : Fin N_I → ℝ) (w_C : Fin N_C → ℝ) : ℝ :=
  (1 / (2 * σ ^ 2)) *
      ‖(∑ i, w_I i • radonForward FStar_I (FiniteMeasure.dirac (x_I i))) +
        (∑ j, w_C j • radonForward FStar_C (FiniteMeasure.dirac (x_C j))) - d‖ ^ 2 +
    α * ((∑ i, w_I i) + (∑ j, w_C j))

theorem activeIntensityObjective_def [CompactSpace K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (α σ : ℝ) {N_I N_C : ℕ}
    (x_I : Fin N_I → K) (x_C : Fin N_C → K) (w_I : Fin N_I → ℝ) (w_C : Fin N_C → ℝ) :
    activeIntensityObjective FStar_I FStar_C d α σ x_I x_C w_I w_C =
      (1 / (2 * σ ^ 2)) *
        ‖(∑ i, w_I i • radonForward FStar_I (FiniteMeasure.dirac (x_I i))) +
          (∑ j, w_C j • radonForward FStar_C (FiniteMeasure.dirac (x_C j))) - d‖ ^ 2 +
      α * ((∑ i, w_I i) + (∑ j, w_C j)) := rfl

/-- Exact finite-dimensional objective decomposition (lines 263–266) on nonnegative intensities. -/
theorem activeIntensityObjective_eq_sparseContaminantObjective [CompactSpace K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (α σ : ℝ) {N_I N_C : ℕ}
    (x_I : Fin N_I → K) {w_I : Fin N_I → ℝ} (hw_I : ∀ i, 0 ≤ w_I i)
    (x_C : Fin N_C → K) {w_C : Fin N_C → ℝ} (hw_C : ∀ j, 0 ≤ w_C j) :
    activeIntensityObjective FStar_I FStar_C d α σ x_I x_C w_I w_C =
      sparseContaminantObjective FStar_I FStar_C d α σ
        (FiniteMeasure.weightedDiracSum x_I w_I)
        (FiniteMeasure.weightedDiracSum x_C w_C) := by
  rw [activeIntensityObjective_def, sparseContaminantObjective_def, liftedPto_def,
    radonForward_weightedDiracSum_of_nonneg FStar_I x_I hw_I,
    radonForward_weightedDiracSum_of_nonneg FStar_C x_C hw_C,
    FiniteMeasure.real_univ_weightedDiracSum_of_nonneg x_I hw_I,
    FiniteMeasure.real_univ_weightedDiracSum_of_nonneg x_C hw_C]

/-- **Corollary 1, Part 1 (`\label{coroll:finiteopt}`, `\eqref{eq:charabyfinite}`)**: if a sparse
pair `(weightedDiracSum x_I wBar_I, weightedDiracSum x_C wBar_C)` globally minimizes
`sparseContaminantObjective`, then `(wBar_I, wBar_C)` minimizes `activeIntensityObjective` over all
nonnegative intensity pairs. -/
theorem isMinOn_activeIntensityObjective_of_isMin [CompactSpace K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (α σ : ℝ) {N_I N_C : ℕ}
    (x_I : Fin N_I → K) {wBar_I : Fin N_I → ℝ} (hwBar_I : ∀ i, 0 ≤ wBar_I i)
    (x_C : Fin N_C → K) {wBar_C : Fin N_C → ℝ} (hwBar_C : ∀ j, 0 ≤ wBar_C j)
    (hmin : ∀ (ν_I ν_C : FiniteMeasure K),
      sparseContaminantObjective FStar_I FStar_C d α σ
        (FiniteMeasure.weightedDiracSum x_I wBar_I)
        (FiniteMeasure.weightedDiracSum x_C wBar_C) ≤
        sparseContaminantObjective FStar_I FStar_C d α σ ν_I ν_C)
    {w_I : Fin N_I → ℝ} (hw_I : ∀ i, 0 ≤ w_I i)
    {w_C : Fin N_C → ℝ} (hw_C : ∀ j, 0 ≤ w_C j) :
    activeIntensityObjective FStar_I FStar_C d α σ x_I x_C wBar_I wBar_C ≤
      activeIntensityObjective FStar_I FStar_C d α σ x_I x_C w_I w_C := by
  rw [activeIntensityObjective_eq_sparseContaminantObjective FStar_I FStar_C d α σ x_I hwBar_I
      x_C hwBar_C,
    activeIntensityObjective_eq_sparseContaminantObjective FStar_I FStar_C d α σ x_I hw_I x_C hw_C]
  exact hmin _ _

/-- **Corollary 1, Part 2 (`\label{coroll:finiteopt}`, lines 273–277)**: given nonnegative
intensities `(wBar_I, wBar_C)` minimizing `activeIntensityObjective` for fixed locations
`(x_I, x_C)`, the sparse pair `(weightedDiracSum x_I wBar_I, weightedDiracSum x_C wBar_C)` globally
minimizes `sparseContaminantObjective` if and only if both dual potentials satisfy `φ̄_I(x) ≤ α`
and `φ̄_C(x) ≤ α` for all `x ∈ K`. -/
theorem isMin_sparseContaminantObjective_iff_dual_of_isMinOn [CompactSpace K]
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {N_I N_C : ℕ}
    (x_I : Fin N_I → K) {wBar_I : Fin N_I → ℝ} (hwBar_I : ∀ i, 0 ≤ wBar_I i)
    (x_C : Fin N_C → K) {wBar_C : Fin N_C → ℝ} (hwBar_C : ∀ j, 0 ≤ wBar_C j)
    (hfin : ∀ {w_I : Fin N_I → ℝ} {w_C : Fin N_C → ℝ},
      (∀ i, 0 ≤ w_I i) → (∀ j, 0 ≤ w_C j) →
      activeIntensityObjective FStar_I FStar_C d α σ x_I x_C wBar_I wBar_C ≤
        activeIntensityObjective FStar_I FStar_C d α σ x_I x_C w_I w_C) :
    (∀ (ν_I ν_C : FiniteMeasure K),
        sparseContaminantObjective FStar_I FStar_C d α σ
          (FiniteMeasure.weightedDiracSum x_I wBar_I)
          (FiniteMeasure.weightedDiracSum x_C wBar_C) ≤
          sparseContaminantObjective FStar_I FStar_C d α σ ν_I ν_C) ↔
      let φ := dualPotentials FStar_I FStar_C d σ
        (FiniteMeasure.weightedDiracSum x_I wBar_I) (FiniteMeasure.weightedDiracSum x_C wBar_C)
      (∀ x : K, φ.1 x ≤ α) ∧ (∀ x : K, φ.2 x ≤ α) := by
  let z := Fin.append (Sum.inl ∘ x_I) (Sum.inr ∘ x_C)
  let wBar := Fin.append wBar_I wBar_C
  have hwBar : ∀ k : Fin (N_I + N_C), 0 ≤ wBar k := fun k ↦
    Fin.addCases (fun i ↦ by simpa [wBar] using hwBar_I i)
      (fun j ↦ by simpa [wBar] using hwBar_C j) k
  have hmap_sum {f : K → K ⊕ K} (hf : Measurable f) {M : ℕ} (y : Fin M → K) (c : Fin M → ℝ) :
      Measure.map f (∑ i, ENNReal.ofReal (c i) • Measure.dirac (y i)) =
        ∑ i, ENNReal.ofReal (c i) • Measure.dirac (f (y i)) := by
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add, Measure.map_smul,
        Measure.map_dirac' hf (y a), ih]
      · exact hf.aemeasurable
      · exact hf
  have hsub : IsMinOn (activeSetObjective (sumPredual FStar_I FStar_C) d α σ z)
      {w | ∀ k, 0 ≤ w k} wBar := by
    intro w hw
    let w_I : Fin N_I → ℝ := fun i ↦ w (Fin.castAdd N_C i)
    let w_C : Fin N_C → ℝ := fun j ↦ w (Fin.natAdd N_I j)
    have hw_I : ∀ i, 0 ≤ w_I i := fun i ↦ hw _
    have hw_C : ∀ j, 0 ≤ w_C j := fun j ↦ hw _
    have hw_eq : Fin.append w_I w_C = w := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [w_I, w_C]
    have heval (u_I : Fin N_I → ℝ) (hu_I : ∀ i, 0 ≤ u_I i)
        (u_C : Fin N_C → ℝ) (hu_C : ∀ j, 0 ≤ u_C j) :
        activeSetObjective (sumPredual FStar_I FStar_C) d α σ z (Fin.append u_I u_C) =
          activeIntensityObjective FStar_I FStar_C d α σ x_I x_C u_I u_C := by
      have hu : ∀ k : Fin (N_I + N_C), 0 ≤ Fin.append u_I u_C k := fun k ↦
        Fin.addCases (fun i ↦ by simpa using hu_I i) (fun j ↦ by simpa using hu_C j) k
      have hcomb : FiniteMeasure.weightedDiracSum z (Fin.append u_I u_C) =
          FiniteMeasure.sumCombine (FiniteMeasure.weightedDiracSum x_I u_I)
            (FiniteMeasure.weightedDiracSum x_C u_C) := by
        apply FiniteMeasure.toMeasure_injective
        rw [FiniteMeasure.toMeasure_weightedDiracSum,
          MeasureTheory.weightedDiracSum_eq_sum, Fin.sum_univ_add]
        simp only [z, Fin.append_left, Fin.append_right, Function.comp_apply,
          FiniteMeasure.toMeasure_sumCombine, FiniteMeasure.toMeasure_weightedDiracSum,
          MeasureTheory.weightedDiracSum_eq_sum, hmap_sum measurable_inl, hmap_sum measurable_inr]
      rw [activeSetObjective_eq_radonObjective_of_nonneg _ d α σ z hu, hcomb,
        ← sparseContaminantObjective_eq_radonObjective,
        ← activeIntensityObjective_eq_sparseContaminantObjective FStar_I FStar_C d α σ
          x_I hu_I x_C hu_C]
    change activeSetObjective (sumPredual FStar_I FStar_C) d α σ z wBar ≤
      activeSetObjective (sumPredual FStar_I FStar_C) d α σ z w
    rw [← hw_eq, heval wBar_I hwBar_I wBar_C hwBar_C, heval w_I hw_I w_C hw_C]
    exact hfin hw_I hw_C
  have hcomb : FiniteMeasure.weightedDiracSum z wBar =
      FiniteMeasure.sumCombine (FiniteMeasure.weightedDiracSum x_I wBar_I)
        (FiniteMeasure.weightedDiracSum x_C wBar_C) := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_weightedDiracSum,
      MeasureTheory.weightedDiracSum_eq_sum, Fin.sum_univ_add]
    simp only [z, wBar, Fin.append_left, Fin.append_right, Function.comp_apply,
      FiniteMeasure.toMeasure_sumCombine, FiniteMeasure.toMeasure_weightedDiracSum,
      MeasureTheory.weightedDiracSum_eq_sum, hmap_sum measurable_inl, hmap_sum measurable_inr]
  have hall_equiv :
      (∀ (ν_I ν_C : FiniteMeasure K),
          sparseContaminantObjective FStar_I FStar_C d α σ
            (FiniteMeasure.weightedDiracSum x_I wBar_I)
            (FiniteMeasure.weightedDiracSum x_C wBar_C) ≤
            sparseContaminantObjective FStar_I FStar_C d α σ ν_I ν_C) ↔
        ∀ ν : FiniteMeasure (K ⊕ K),
          radonObjective (sumPredual FStar_I FStar_C) d α σ
            (FiniteMeasure.weightedDiracSum z wBar) ≤
            radonObjective (sumPredual FStar_I FStar_C) d α σ ν := by
    simp only [sparseContaminantObjective_eq_radonObjective, hcomb]
    exact ⟨fun h ν ↦ FiniteMeasure.sumCombine_sumFst_sumSnd ν ▸
      h (FiniteMeasure.sumFst ν) (FiniteMeasure.sumSnd ν), fun h ν_I ν_C ↦ h _⟩
  rw [hall_equiv, isMin_radonObjective_iff_dual_le_of_isMinOn_activeSetObjective
    (sumPredual FStar_I FStar_C) d α hσ z hwBar hsub, hcomb]
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
    · simpa [dualPotentials_def, liftedPto_def, radonDual_sumPredual_sumCombine_inl] using
        h (Sum.inl a)
    · simpa [dualPotentials_def, liftedPto_def, radonDual_sumPredual_sumCombine_inr] using
        h (Sum.inr b)
  · rintro ⟨h1, h2⟩ (a | b)
    · simpa [dualPotentials_def, liftedPto_def, radonDual_sumPredual_sumCombine_inl] using h1 a
    · simpa [dualPotentials_def, liftedPto_def, radonDual_sumPredual_sumCombine_inr] using h2 b

end SparseOptimality

section SparseRepresenterMetric

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {N_obs : ℕ}

/-- **Theorem 1 (Existence and sparsity bound)**: when `K` is a compact
metric space, `0 < α`, and `0 < σ`, Problem $(\mathcal{P}_{\mathcal{M}})$ admits at least one
sparse minimizing pair `(μ̄_I, μ̄_C)` with strictly positive intensities, pairwise distinct
locations, and total support cardinality `N̄_I + N̄_C ≤ N_obs`. -/
theorem exists_sparse_minimizer_sparseContaminantObjective
    (FStar_I FStar_C : EuclideanSpace ℝ (Fin N_obs) →L[ℝ] C(K, ℝ))
    (d : EuclideanSpace ℝ (Fin N_obs)) {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∃ (N_I N_C : ℕ) (x_I : Fin N_I → K) (w_I : Fin N_I → ℝ)
      (x_C : Fin N_C → K) (w_C : Fin N_C → ℝ),
      N_I + N_C ≤ N_obs ∧ Function.Injective x_I ∧ Function.Injective x_C ∧
        (∀ i, 0 < w_I i) ∧ (∀ j, 0 < w_C j) ∧
        (FiniteMeasure.weightedDiracSum x_I w_I ∈ FiniteMeasure.sparseCone K) ∧
        (FiniteMeasure.weightedDiracSum x_C w_C ∈ FiniteMeasure.sparseCone K) ∧
        ∀ (ν_I ν_C : FiniteMeasure K),
          sparseContaminantObjective FStar_I FStar_C d α σ
            (FiniteMeasure.weightedDiracSum x_I w_I)
            (FiniteMeasure.weightedDiracSum x_C w_C) ≤
            sparseContaminantObjective FStar_I FStar_C d α σ ν_I ν_C := by
  obtain ⟨N_I, N_C, x_I, w_I, x_C, w_C, hN, hx_I, hx_C, hw_I, hw_C, hmin⟩ :=
    exists_sparse_pair_isMin FStar_I FStar_C d hα hσ
  rw [finrank_euclideanSpace_fin] at hN
  refine ⟨N_I, N_C, x_I, w_I, x_C, w_C, hN, hx_I, hx_C, hw_I, hw_C,
    FiniteMeasure.weightedDiracSum_mem_sparseCone_of_nonneg (fun i ↦ (hw_I i).le),
    FiniteMeasure.weightedDiracSum_mem_sparseCone_of_nonneg (fun j ↦ (hw_C j).le),
    fun ν_I ν_C ↦ ?_⟩
  simpa only [sparseContaminantObjective_eq_radonObjective] using hmin ν_I ν_C

end SparseRepresenterMetric

/-! ### 3. Advection–Diffusion Shape-Model Dual Specializations -/

section ShapeDualSpecializations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- **Section 5.3.2 Equation (14) (lines 761–770)**: for the elliptic Green kernel `S_I = G`
corresponding to Model $\mathcal{S}^2$, the initial dual potential
`initialPredual ν G (driftedAdjointZero κ v K pts) y` equals
`ellipticGreenInv ν G (driftedAdjointZero κ v K pts y)` directly via a single elliptic solve. -/
theorem driftedInitialEllipticDual_eq {K : Set E} [CompactSpace K] (ν : Measure K)
    [IsFiniteMeasure ν] (G : C(K × K, ℝ)) (κ : ℝ) (v : E) {T₀ T : ℝ} {K_o : Set E}
    {N_obs : ℕ} (pts : Fin N_obs → Icc T₀ T × K_o) (y : EuclideanSpace ℝ (Fin N_obs)) :
    initialPredual ν G (AdvectionDiffusion.driftedAdjointZero κ v K pts) y =
      AdvectionDiffusion.ellipticGreenInv ν G
        (AdvectionDiffusion.driftedAdjointZero κ v K pts y) := rfl

/-- **Section 5.3.3 (lines 787–789)**: for Dirac initial point sources
$\mathcal{S}^3(x) = \delta_x$, pairing a misfit vector `y` with the space-time observation of the
drifted heat solution `driftedInitialStateCLM` at `(diracSource x : Measure K)` evaluates
directly to `driftedAdjointZero κ v K pts y x` with no spatial convolution. -/
theorem driftedInitialDiracDual_eq {κ T₀ T : ℝ} (hκ : 0 < κ) (v : E) (hT₀ : 0 < T₀) (hT : T₀ ≤ T)
    {K : Set E} [CompactSpace K] {K_o : Set E} [CompactSpace K_o]
    {N_obs : ℕ} (pts : Fin N_obs → Icc T₀ T × K_o)
    (y : EuclideanSpace ℝ (Fin N_obs)) (x : K) :
    ⟪y, AdvectionDiffusion.spaceTimeObsCLM pts
        (AdvectionDiffusion.driftedInitialStateCLM hκ v hT₀ hT K_o
          (AdvectionDiffusion.diracSource x : Measure K) (1 : C(K, ℝ)))⟫_ℝ =
      AdvectionDiffusion.driftedAdjointZero κ v K pts y x := by
  rw [
    AdvectionDiffusion.inner_spaceTimeObsCLM_driftedInitialStateCLM_eq_integral_driftedAdjointZero]
  simp only [ContinuousMap.one_apply, one_mul]
  exact AdvectionDiffusion.integral_diracSource x
    (AdvectionDiffusion.driftedAdjointZero κ v K pts y)

end ShapeDualSpecializations

end SparseInversion
end Papers.arxiv_2511_02552
