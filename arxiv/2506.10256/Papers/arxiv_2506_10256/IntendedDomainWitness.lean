module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Gennady Samorodnitsky,
   "Clustering of large deviations events in heavy-tailed moving average processes: The
   catastrophe principle in the short-memory case", arXiv:2506.10256,
   https://arxiv.org/abs/2506.10256, DOI: https://doi.org/10.1016/j.spa.2025.104850. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2506_10256.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Concrete Non-Degenerate Intended-Domain Witness in Dimension Two

This module constructs an explicit, non-degenerate joint model in dimension $d = 2$ satisfying
simultaneously all probabilistic, operator-theoretic, and geometric hypotheses of the heavy-tailed
short-memory moving-average framework (`arXiv:2506.10256v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.10256».WitnessSpace`, `Papers.«arxiv-2506.10256».witnessMeasure`,
  `Papers.«arxiv-2506.10256».witnessNoise`: product probability space $\Omega = \mathbb{Z} \to
  \mathbb{R}$ equipped with the countable product of symmetric Pareto base laws and i.i.d.
  two-dimensional zero-mean regularly varying innovations $(Z_i)_{i \in \mathbb{Z}}$.
* `Papers.«arxiv-2506.10256».witnessMatrixCoeffs`, `Papers.«arxiv-2506.10256».witnessCoeffs`,
  `Papers.«arxiv-2506.10256».witnessTotalEquiv`: two-sided infinite-support geometric matrix
  coefficients $A_k = 2^{-|k|} I_2$ ($A_k \ne 0$ for all $k \in \mathbb{Z}$) with
  $A_{\mathrm{abs}} = \sum_{k \in \mathbb{Z}} \|A_k\| = 3$ and invertible total operator
  $\mathcal{A} = 3 I_2$.
* `Papers.«arxiv-2506.10256».witnessGamma`, `Papers.«arxiv-2506.10256».witnessPsi`: open radial
  excursion sets $\Gamma = \{y \in \mathbb{R}^2 : \|y\| > 1\}$ and
  $\Psi = \{y \in \mathbb{R}^2 : \|y\| > 2\}$ satisfying `IsFailureSet` with non-degenerate
  conditional overlap probability $\mu(\Psi) = 2^{-\alpha} \in (0, 1)$.
* `Papers.«arxiv-2506.10256».witness_joint_hypotheses`,
  `Papers.«arxiv-2506.10256».witness_joint_hypotheses_five_halves`,
  `Papers.«arxiv-2506.10256».witness_joint_hypotheses_three_halves`: joint verification across all
  $\alpha > 1$, with explicit instantiations in both the finite-variance regime ($\alpha = 5/2 > 2$)
  and the infinite-variance regime ($\alpha = 3/2 \in (1, 2]$).

## Source correspondence

Witnesses joint satisfiability of the standing short-memory moving-average assumptions
(`\label{eq:def_moving_avg}`, `\label{eq:def_coeff1}`), failure-set regularity
(`\label{ass:failure.set}`, `\label{eq:def_Gamma}`), and cluster-size overlap parameter
$\mu(\Psi) \in (0, 1)$ (`\label{thm:cluster_size}`) in
`ClusteringLDPheavy0609.tex` (`arXiv:2506.10256v1`).
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2506_10256

/-! ### 1. Product Probability Space and Heavy-Tailed Innovation Sequence -/

/-- Canonical doubly infinite coordinate sample space $\Omega = \mathbb{Z} \to \mathbb{R}$ for the
two-dimensional heavy-tailed moving-average witness. -/
abbrev WitnessSpace : Type := ℤ → ℝ

/-- Countable product probability measure $\bigotimes_{i \in \mathbb{Z}} P_0$ on `WitnessSpace`,
where each coordinate has law `symmetricParetoProbMeasure`. -/
def witnessMeasure : Measure WitnessSpace :=
  Measure.infinitePi fun _ : ℤ ↦ symmetricParetoProbMeasure

theorem witnessMeasure_def :
    witnessMeasure = Measure.infinitePi fun _ : ℤ ↦ symmetricParetoProbMeasure := by rfl

/-- `witnessMeasure` is a probability measure on `WitnessSpace`. -/
instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure := by
  rw [witnessMeasure_def]
  infer_instance

/-- Two-dimensional symmetric Pareto innovation sequence
$Z_i(\omega) \coloneqq \mathrm{symmetricParetoVec}(2, \alpha, \omega_i)$ on `WitnessSpace`. -/
def witnessNoise (α : ℝ) (i : ℤ) (ω : WitnessSpace) : EuclideanSpace ℝ (Fin 2) :=
  symmetricParetoVec 2 α (ω i)

theorem witnessNoise_def (α : ℝ) :
    witnessNoise α = fun i ω ↦ symmetricParetoVec 2 α (ω i) := by rfl

@[simp, grind =]
theorem witnessNoise_apply (α : ℝ) (i : ℤ) (ω : WitnessSpace) :
    witnessNoise α i ω = symmetricParetoVec 2 α (ω i) := by rfl

private lemma aemeasurable_symmetricParetoVec_two {α : ℝ} (hα : 1 < α) :
    AEMeasurable (symmetricParetoVec 2 α) symmetricParetoProbMeasure :=
  (integral_symmetricParetoVec_eq_zero (d := 2) hα).1.aemeasurable

private lemma witnessMeasure_map_eval (i : ℤ) :
    witnessMeasure.map (fun ω : WitnessSpace ↦ ω i) = symmetricParetoProbMeasure := by
  rw [witnessMeasure_def]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ symmetricParetoProbMeasure) i

/-- Each innovation coordinate `witnessNoise α i` is a.e.-measurable on `WitnessSpace` for
$\alpha > 1$. -/
theorem aemeasurable_witnessNoise {α : ℝ} (hα : 1 < α) (i : ℤ) :
    AEMeasurable (witnessNoise α i) witnessMeasure := by
  rw [witnessNoise_def]
  have hφ : AEMeasurable (symmetricParetoVec 2 α)
      (witnessMeasure.map fun ω : WitnessSpace ↦ ω i) := by
    rw [witnessMeasure_map_eval i]
    exact aemeasurable_symmetricParetoVec_two hα
  exact hφ.comp_aemeasurable (measurable_pi_apply i).aemeasurable

/-- Mutual independence of the doubly infinite innovation sequence `witnessNoise α` under
`witnessMeasure` for every $\alpha > 1$. -/
theorem iIndepFun_witnessNoise {α : ℝ} (hα : 1 < α) :
    iIndepFun (witnessNoise α) witnessMeasure := by
  have hcoord : iIndepFun (fun (i : ℤ) (ω : WitnessSpace) ↦ ω i) witnessMeasure := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_pi_apply i)]
    have hid : (fun (ω : WitnessSpace) (i : ℤ) ↦ ω i) = id := rfl
    rw [hid, Measure.map_id, witnessMeasure_def]
    congr 1
    ext i : 1
    exact (Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ symmetricParetoProbMeasure) i).symm
  have hφ := aemeasurable_symmetricParetoVec_two hα
  let φ_mk : ℝ → EuclideanSpace ℝ (Fin 2) := hφ.mk (symmetricParetoVec 2 α)
  have hind_mk : iIndepFun (fun (i : ℤ) (ω : WitnessSpace) ↦ φ_mk (ω i)) witnessMeasure :=
    hcoord.comp (fun _ ↦ φ_mk) (fun _ ↦ hφ.measurable_mk)
  have hae_coord : ∀ i : ℤ,
      (fun ω : WitnessSpace ↦ φ_mk (ω i)) =ᵐ[witnessMeasure] witnessNoise α i := fun i ↦ by
    have hae_map : φ_mk =ᵐ[witnessMeasure.map (fun ω : WitnessSpace ↦ ω i)]
        symmetricParetoVec 2 α := by
      rw [witnessMeasure_map_eval i]
      exact hφ.ae_eq_mk.symm
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hae_map
  have hae_tup : (fun (ω : WitnessSpace) (i : ℤ) ↦ φ_mk (ω i)) =ᵐ[witnessMeasure]
      (fun (ω : WitnessSpace) (i : ℤ) ↦ witnessNoise α i ω) := by
    filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
    exact funext hω
  have hm_mk : ∀ i : ℤ, AEMeasurable (fun ω : WitnessSpace ↦ φ_mk (ω i)) witnessMeasure :=
    fun i ↦ hφ.measurable_mk.comp_aemeasurable (measurable_pi_apply i).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hm_mk] at hind_mk
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' (aemeasurable_witnessNoise hα),
    ← Measure.map_congr hae_tup, hind_mk]
  congr 1
  ext i : 1
  exact Measure.map_congr (hae_coord i)

/-- Each coordinate `witnessNoise α i` under `witnessMeasure` has the same distribution as
`symmetricParetoVec 2 α` under `symmetricParetoProbMeasure` for $\alpha > 1$. -/
theorem identDistrib_witnessNoise_base {α : ℝ} (hα : 1 < α) (i : ℤ) :
    IdentDistrib (witnessNoise α i) (symmetricParetoVec 2 α)
      witnessMeasure symmetricParetoProbMeasure := by
  have hφ := aemeasurable_symmetricParetoVec_two hα
  let φ_mk : ℝ → EuclideanSpace ℝ (Fin 2) := hφ.mk (symmetricParetoVec 2 α)
  have hae_coord : (fun ω : WitnessSpace ↦ φ_mk (ω i)) =ᵐ[witnessMeasure] witnessNoise α i := by
    have hae_map : φ_mk =ᵐ[witnessMeasure.map (fun ω : WitnessSpace ↦ ω i)]
        symmetricParetoVec 2 α := by
      rw [witnessMeasure_map_eval i]
      exact hφ.ae_eq_mk.symm
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hae_map
  refine
    { aemeasurable_fst := aemeasurable_witnessNoise hα i
      aemeasurable_snd := hφ
      map_eq := ?_ }
  calc witnessMeasure.map (witnessNoise α i)
      = witnessMeasure.map (fun ω : WitnessSpace ↦ φ_mk (ω i)) :=
        Measure.map_congr hae_coord.symm
    _ = (witnessMeasure.map fun ω : WitnessSpace ↦ ω i).map φ_mk :=
        (Measure.map_map hφ.measurable_mk (measurable_pi_apply i)).symm
    _ = symmetricParetoProbMeasure.map φ_mk := by rw [witnessMeasure_map_eval i]
    _ = symmetricParetoProbMeasure.map (symmetricParetoVec 2 α) :=
        Measure.map_congr hφ.ae_eq_mk.symm

/-- Stationarity (identical marginal distributions) of the innovations `witnessNoise α i` for
$\alpha > 1$. -/
theorem identDistrib_witnessNoise {α : ℝ} (hα : 1 < α) (i : ℤ) :
    IdentDistrib (witnessNoise α i) (witnessNoise α 0) witnessMeasure witnessMeasure :=
  (identDistrib_witnessNoise_base hα i).trans (identDistrib_witnessNoise_base hα 0).symm

/-- Integrability of `witnessNoise α 0` under `witnessMeasure` for every $\alpha > 1$. -/
theorem integrable_witnessNoise_zero {α : ℝ} (hα : 1 < α) :
    Integrable (witnessNoise α 0) witnessMeasure :=
  (identDistrib_witnessNoise_base hα 0).integrable_iff.mpr
    (integral_symmetricParetoVec_eq_zero (d := 2) hα).1

/-- Zero-mean property $\mathbb{E}[Z_0] = 0$ of `witnessNoise α 0` for every $\alpha > 1$. -/
theorem integral_witnessNoise_zero {α : ℝ} (hα : 1 < α) :
    ∫ ω, witnessNoise α 0 ω ∂witnessMeasure = 0 := by
  rw [(identDistrib_witnessNoise_base hα 0).integral_eq]
  exact (integral_symmetricParetoVec_eq_zero (d := 2) hα).2

/-- Multivariate regular variation of `witnessNoise α 0` under `witnessMeasure` with tail measure
`symmetricParetoTailMeasure 2 α` and index $\alpha > 1$. -/
theorem isVaguelyRegularlyVarying_witnessNoise_zero {α : ℝ} (hα : 1 < α) :
    IsVaguelyRegularlyVarying (witnessNoise α 0) witnessMeasure
      (symmetricParetoTailMeasure 2 α) α := by
  have hbase := isVaguelyRegularlyVarying_symmetricParetoVec (d := 2) (zero_lt_one.trans hα)
  have hid := identDistrib_witnessNoise_base hα 0
  have htail_eq : ∀ u : ℝ,
      witnessMeasure.real {ω | u < ‖witnessNoise α 0 ω‖} =
        symmetricParetoProbMeasure.real {x | u < ‖symmetricParetoVec 2 α x‖} := fun u ↦ by
    have hm : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | u < ‖z‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have heq : witnessMeasure {ω | u < ‖witnessNoise α 0 ω‖} =
        symmetricParetoProbMeasure {x | u < ‖symmetricParetoVec 2 α x‖} :=
      hid.measure_mem_eq hm
    rw [measureReal_def, measureReal_def, heq]
  rw [isVaguelyRegularlyVarying_iff] at hbase ⊢
  refine ⟨hbase.1, ?_, ?_⟩
  · refine hbase.2.1.mono fun u hu ↦ ?_
    rwa [htail_eq u]
  · refine hbase.2.2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hbase.2.1] with u hu hpos2
    have hpos1 : 0 < witnessMeasure.real {ω | u < ‖witnessNoise α 0 ω‖} := by
      rwa [htail_eq u]
    ext Φ hΦ
    rw [rescaledTailMeasure_apply hid.aemeasurable_snd hu hpos2 hΦ,
      rescaledTailMeasure_apply hid.aemeasurable_fst hu hpos1 hΦ, htail_eq u]
    have hsmul_meas : MeasurableSet (u • preimageEuclidean Φ) :=
      (Homeomorph.smulOfNeZero u hu.ne').isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_preimageEuclidean hΦ)
    have hmem_eq : witnessMeasure {ω | witnessNoise α 0 ω ∈ u • preimageEuclidean Φ} =
        symmetricParetoProbMeasure {x | symmetricParetoVec 2 α x ∈ u • preimageEuclidean Φ} :=
      hid.measure_mem_eq hsmul_meas
    simp only [measureReal_def, hmem_eq]

/-! ### 2. Two-Sided Infinite-Support Geometric Coefficient Operators -/

/-- Two-sided geometric $2 \times 2$ scalar matrices $M_k \coloneqq 2^{-|k|} I_2$ ($k \in
\mathbb{Z}$). -/
def witnessMatrixCoeffs (k : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((2 : ℝ)⁻¹ ^ k.natAbs) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem witnessMatrixCoeffs_def :
    witnessMatrixCoeffs =
      fun k : ℤ ↦ ((2 : ℝ)⁻¹ ^ k.natAbs) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Two-sided infinite-support geometric coefficient operators
$A_k \coloneqq 2^{-|k|} \mathrm{id}_{\mathbb{R}^2}$ on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessCoeffs (k : ℤ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((2 : ℝ)⁻¹ ^ k.natAbs) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

theorem witnessCoeffs_def :
    witnessCoeffs = fun k : ℤ ↦
      ((2 : ℝ)⁻¹ ^ k.natAbs) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by rfl

@[simp, grind =]
theorem witnessCoeffs_apply (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    witnessCoeffs k x = ((2 : ℝ)⁻¹ ^ k.natAbs) • x := by
  simp [witnessCoeffs]

/-- Compatibility with `matrixCoeffs`: `witnessCoeffs` is the canonical operator lift of the
$2 \times 2$ matrix sequence `witnessMatrixCoeffs`. -/
theorem witnessCoeffs_eq_matrixCoeffs :
    witnessCoeffs = matrixCoeffs witnessMatrixCoeffs := by
  ext k x i
  rw [witnessCoeffs_apply, matrixCoeffs_def, Matrix.toEuclideanCLM_apply_apply,
    witnessMatrixCoeffs_def]
  simp [Matrix.one_apply]

/-- Operator norm $\|A_k\| = 2^{-|k|}$ of each geometric coefficient operator. -/
@[simp]
theorem norm_witnessCoeffs (k : ℤ) : ‖witnessCoeffs k‖ = (2 : ℝ)⁻¹ ^ k.natAbs := by
  rw [witnessCoeffs, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Real.norm_of_nonneg (by positivity)]

/-- Every coefficient `witnessCoeffs k` ($k \in \mathbb{Z}$) is strictly nonzero, so the moving
average genuinely has doubly infinite two-sided support. -/
theorem witnessCoeffs_ne_zero (k : ℤ) : witnessCoeffs k ≠ 0 := by
  intro h0
  have hnorm : ‖witnessCoeffs k‖ = 0 := by rw [h0, norm_zero]
  rw [norm_witnessCoeffs] at hnorm
  exact (pow_ne_zero k.natAbs (inv_ne_zero (two_ne_zero (α := ℝ)))) hnorm

private lemma hasSum_two_inv_natAbs :
    HasSum (fun k : ℤ ↦ (2 : ℝ)⁻¹ ^ k.natAbs) 3 := by
  have hgeom : HasSum (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) 2 := by
    simpa [one_div] using hasSum_geometric_two
  have hshift : HasSum (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) 1 := by
    have hmul := hgeom.mul_left (2 : ℝ)⁻¹
    refine (by norm_num : (2 : ℝ)⁻¹ * 2 = 1) ▸ hmul.congr_fun fun n ↦ ?_
    rw [pow_succ']
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun k ↦ match k with
        | Int.ofNat n => Sum.inl n
        | Int.negSucc n => Sum.inr n
      left_inv := fun s ↦ by rcases s with n | n <;> rfl
      right_inv := fun k ↦ by cases k <;> rfl }
  rw [← e.hasSum_iff]
  have hsum : HasSum (Sum.elim (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n)
      (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1))) (2 + 1) :=
    hgeom.sum hshift
  refine (by norm_num : (2 : ℝ) + 1 = 3) ▸ hsum.congr_fun fun s ↦ ?_
  rcases s with n | n <;> simp [e]

/-- Absolute operator-norm summability $\sum_{k \in \mathbb{Z}} \|A_k\| < \infty$ of
`witnessCoeffs`. -/
theorem summable_norm_witnessCoeffs : Summable fun k : ℤ ↦ ‖witnessCoeffs k‖ := by
  simp_rw [norm_witnessCoeffs]
  exact hasSum_two_inv_natAbs.summable

/-- Exact $\ell_1$ operator-norm sum $A_{\mathrm{abs}} = \sum_{k \in \mathbb{Z}} \|A_k\| = 3$. -/
@[simp]
theorem coeffAbsSum_witnessCoeffs : coeffAbsSum witnessCoeffs = 3 := by
  rw [coeffAbsSum_def]
  simp_rw [norm_witnessCoeffs]
  exact hasSum_two_inv_natAbs.tsum_eq

/-- Exact total moving-average operator $\mathcal{A} = \sum_{k \in \mathbb{Z}} A_k = 3 I_2$. -/
theorem totalCoeff_witnessCoeffs :
    totalCoeff witnessCoeffs =
      (3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [totalCoeff_def]
  have hsmul : HasSum
      (fun k : ℤ ↦ ((2 : ℝ)⁻¹ ^ k.natAbs) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      ((3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
    hasSum_two_inv_natAbs.smul_const (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
  exact hsmul.tsum_eq

/-- Invertible total coefficient equivalence
$\mathcal{A} = 3\,\mathrm{id}_{\mathbb{R}^2} : \mathbb{R}^2 \simeq_L \mathbb{R}^2$. -/
def witnessTotalEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toLinearEquiv :=
      { toFun := fun x ↦ (3 : ℝ) • x
        invFun := fun x ↦ (3 : ℝ)⁻¹ • x
        map_add' := fun x y ↦ smul_add (3 : ℝ) x y
        map_smul' := fun r x ↦ smul_comm (3 : ℝ) r x
        left_inv := fun x ↦ inv_smul_smul₀ (by norm_num : (3 : ℝ) ≠ 0) x
        right_inv := fun x ↦ smul_inv_smul₀ (by norm_num : (3 : ℝ) ≠ 0) x }
    continuous_toFun := continuous_const_smul (3 : ℝ)
    continuous_invFun := continuous_const_smul (3 : ℝ)⁻¹ }

@[simp, grind =]
theorem witnessTotalEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessTotalEquiv x = (3 : ℝ) • x := by rfl

@[simp, grind =]
theorem witnessTotalEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessTotalEquiv.symm x = (3 : ℝ)⁻¹ • x := by rfl

/-- The continuous linear map underlying `witnessTotalEquiv` equals `totalCoeff witnessCoeffs`. -/
@[simp]
theorem coe_witnessTotalEquiv :
    (witnessTotalEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      totalCoeff witnessCoeffs := by
  ext x
  rw [ContinuousLinearEquiv.coe_coe, witnessTotalEquiv_apply, totalCoeff_witnessCoeffs,
    smul_apply, ContinuousLinearMap.id_apply]

/-! ### 3. Failure Sets and Non-Degenerate Overlap Probability -/

/-- Primary failure set $\Gamma \coloneqq \{y \in \mathbb{R}^2 : \|y\| > 1\}$. -/
def witnessGamma : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | 1 < ‖y‖}

theorem witnessGamma_def :
    witnessGamma = {y : EuclideanSpace ℝ (Fin 2) | 1 < ‖y‖} := by rfl

@[simp, grind =]
theorem mem_witnessGamma_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ witnessGamma ↔ 1 < ‖y‖ := by rfl

/-- Secondary cluster-tracking failure set $\Psi \coloneqq \{y \in \mathbb{R}^2 : \|y\| > 2\}$. -/
def witnessPsi : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | 2 < ‖y‖}

theorem witnessPsi_def :
    witnessPsi = {y : EuclideanSpace ℝ (Fin 2) | 2 < ‖y‖} := by rfl

@[simp, grind =]
theorem mem_witnessPsi_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ witnessPsi ↔ 2 < ‖y‖ := by rfl

private lemma preimage_witnessTotalEquiv_norm_gt (r : ℝ) :
    witnessTotalEquiv ⁻¹' {y : EuclideanSpace ℝ (Fin 2) | r < ‖y‖} =
      {x : EuclideanSpace ℝ (Fin 2) | r / 3 < ‖x‖} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, witnessTotalEquiv_apply, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3)]
  constructor <;> intro h <;> linarith

private lemma frontier_norm_gt_subset_sphere {d : ℕ} (r : ℝ) :
    frontier {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖} ⊆
      {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r} := by
  intro x ⟨hx_cl, hx_int⟩
  have ho : IsOpen {z : EuclideanSpace ℝ (Fin d) | r < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  rw [ho.interior_eq] at hx_int
  have hsub : {z : EuclideanSpace ℝ (Fin d) | r < ‖z‖} ⊆ {z | r ≤ ‖z‖} := fun _ hz ↦ by
    simp only [Set.mem_ofPred_eq] at hz ⊢
    exact hz.le
  have hge : r ≤ ‖x‖ := closure_minimal hsub (isClosed_le continuous_const continuous_norm) hx_cl
  exact le_antisymm (not_lt.mp hx_int) hge

private lemma isFailureSet_norm_gt {α r : ℝ} (hα : 1 < α) (hr : 0 < r) :
    IsFailureSet (symmetricParetoTailMeasure 2 α) witnessTotalEquiv
      {y : EuclideanSpace ℝ (Fin 2) | r < ‖y‖} := by
  have hRV := isVaguelyRegularlyVarying_symmetricParetoVec (d := 2) (zero_lt_one.trans hα)
  have hZ_meas := aemeasurable_symmetricParetoVec_two hα
  have hr3 : 0 < r / 3 := div_pos hr (by positivity)
  rw [isFailureSet_iff]
  refine ⟨(isOpen_lt continuous_const continuous_norm).measurableSet,
    ⟨r, hr, fun y (hy : r < ‖y‖) hyb ↦ ?_⟩, ?_, ?_⟩
  · simp only [Metric.mem_closedBall, dist_zero_right] at hyb
    linarith
  · rw [preimage_witnessTotalEquiv_norm_gt, hRV.tailMeasureEuclidean_real_norm_gt hZ_meas hr3]
    exact Real.rpow_pos_of_pos hr3 (-α)
  · rw [preimage_witnessTotalEquiv_norm_gt]
    exact measure_mono_null (frontier_norm_gt_subset_sphere (r / 3))
      (hRV.1.tailMeasureEuclidean_sphere_eq_zero hr3)

/-- `witnessGamma` satisfies `IsFailureSet` for every tail index $\alpha > 1$. -/
theorem isFailureSet_witnessGamma {α : ℝ} (hα : 1 < α) :
    IsFailureSet (symmetricParetoTailMeasure 2 α) witnessTotalEquiv witnessGamma :=
  isFailureSet_norm_gt hα zero_lt_one

/-- `witnessPsi` satisfies `IsFailureSet` for every tail index $\alpha > 1$. -/
theorem isFailureSet_witnessPsi {α : ℝ} (hα : 1 < α) :
    IsFailureSet (symmetricParetoTailMeasure 2 α) witnessTotalEquiv witnessPsi :=
  isFailureSet_norm_gt hα two_pos

/-- Exact conditional failure overlap probability
$\mu(\Psi) = \nu_{\mathbb{R}^2}(\mathcal{A}^{-1}(\Psi \cap \Gamma)) /
\nu_{\mathbb{R}^2}(\mathcal{A}^{-1} \Gamma) = 2^{-\alpha}$ for every $\alpha > 1$. -/
theorem failureOverlapProb_witness {α : ℝ} (hα : 1 < α) :
    failureOverlapProb (symmetricParetoTailMeasure 2 α) witnessTotalEquiv
      witnessGamma witnessPsi = (2 : ℝ) ^ (-α) := by
  have hRV := isVaguelyRegularlyVarying_symmetricParetoVec (d := 2) (zero_lt_one.trans hα)
  have hZ_meas := aemeasurable_symmetricParetoVec_two hα
  have hinter : witnessPsi ∩ witnessGamma = witnessPsi :=
    Set.inter_eq_left.mpr fun y (hy : 2 < ‖y‖) ↦ by
      change 1 < ‖y‖
      linarith
  rw [failureOverlapProb_def, hinter, witnessPsi_def, witnessGamma_def,
    preimage_witnessTotalEquiv_norm_gt 2, preimage_witnessTotalEquiv_norm_gt 1,
    hRV.tailMeasureEuclidean_real_norm_gt hZ_meas (by positivity : (0 : ℝ) < 2 / 3),
    hRV.tailMeasureEuclidean_real_norm_gt hZ_meas (by positivity : (0 : ℝ) < 1 / 3),
    ← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  norm_num

/-- For every $\alpha > 1$, the overlap probability $\mu(\Psi) = 2^{-\alpha}$ lies strictly inside
$(0, 1)$, so both mixture components in `clusterSizeLimitMeasure` have strictly positive weight. -/
theorem failureOverlapProb_witness_mem_Ioo {α : ℝ} (hα : 1 < α) :
    failureOverlapProb (symmetricParetoTailMeasure 2 α) witnessTotalEquiv
      witnessGamma witnessPsi ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [failureOverlapProb_witness hα]
  exact ⟨Real.rpow_pos_of_pos two_pos (-α),
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (zero_lt_one.trans hα))⟩

/-! ### 4. Complete Joint Intended-Domain Instantiations Across Both Moment Regimes -/

/-- Joint intended-domain theorem for every tail index $\alpha > 1$: the concrete $d = 2$ model
(`witnessMeasure`, `witnessNoise α`, `witnessCoeffs`, `witnessTotalEquiv`, `witnessGamma`,
`witnessPsi`) simultaneously satisfies all moving-average, regular-variation, operator, and
failure-set hypotheses with non-degenerate overlap $\mu(\Psi) = 2^{-\alpha} \in (0, 1)$. -/
theorem witness_joint_hypotheses {α : ℝ} (hα : 1 < α) :
    iIndepFun (witnessNoise α) witnessMeasure ∧
      (∀ i : ℤ, IdentDistrib (witnessNoise α i) (witnessNoise α 0)
        witnessMeasure witnessMeasure) ∧
      Integrable (witnessNoise α 0) witnessMeasure ∧
      ∫ ω, witnessNoise α 0 ω ∂witnessMeasure = 0 ∧
      IsVaguelyRegularlyVarying (witnessNoise α 0) witnessMeasure
        (symmetricParetoTailMeasure 2 α) α ∧
      (∀ k : ℤ, witnessCoeffs k ≠ 0) ∧
      Summable (fun k : ℤ ↦ ‖witnessCoeffs k‖) ∧
      coeffAbsSum witnessCoeffs = 3 ∧
      (witnessTotalEquiv :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
        totalCoeff witnessCoeffs ∧
      IsFailureSet (symmetricParetoTailMeasure 2 α) witnessTotalEquiv witnessGamma ∧
      IsFailureSet (symmetricParetoTailMeasure 2 α) witnessTotalEquiv witnessPsi ∧
      failureOverlapProb (symmetricParetoTailMeasure 2 α) witnessTotalEquiv
        witnessGamma witnessPsi = (2 : ℝ) ^ (-α) ∧
      failureOverlapProb (symmetricParetoTailMeasure 2 α) witnessTotalEquiv
        witnessGamma witnessPsi ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨iIndepFun_witnessNoise hα, identDistrib_witnessNoise hα,
    integrable_witnessNoise_zero hα, integral_witnessNoise_zero hα,
    isVaguelyRegularlyVarying_witnessNoise_zero hα, witnessCoeffs_ne_zero,
    summable_norm_witnessCoeffs, coeffAbsSum_witnessCoeffs, coe_witnessTotalEquiv,
    isFailureSet_witnessGamma hα, isFailureSet_witnessPsi hα,
    failureOverlapProb_witness hα, failureOverlapProb_witness_mem_Ioo hα⟩

/-- Explicit specialization to $\alpha = 5/2 > 2$ (finite-variance regime, where $Z_0 \in L^2$). -/
theorem witness_joint_hypotheses_five_halves :
    (2 : ℝ) < 5 / 2 ∧
      MemLp (witnessNoise (5 / 2) 0) 2 witnessMeasure ∧
      iIndepFun (witnessNoise (5 / 2)) witnessMeasure ∧
      (∀ i : ℤ, IdentDistrib (witnessNoise (5 / 2) i) (witnessNoise (5 / 2) 0)
        witnessMeasure witnessMeasure) ∧
      ∫ ω, witnessNoise (5 / 2) 0 ω ∂witnessMeasure = 0 ∧
      IsVaguelyRegularlyVarying (witnessNoise (5 / 2) 0) witnessMeasure
        (symmetricParetoTailMeasure 2 (5 / 2)) (5 / 2) ∧
      IsFailureSet (symmetricParetoTailMeasure 2 (5 / 2)) witnessTotalEquiv witnessGamma ∧
      IsFailureSet (symmetricParetoTailMeasure 2 (5 / 2)) witnessTotalEquiv witnessPsi ∧
      failureOverlapProb (symmetricParetoTailMeasure 2 (5 / 2)) witnessTotalEquiv
        witnessGamma witnessPsi = (2 : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have hα2 : (2 : ℝ) < 5 / 2 := by norm_num
  have hα1 : (1 : ℝ) < 5 / 2 := by norm_num
  have hRV := isVaguelyRegularlyVarying_witnessNoise_zero hα1
  have hL2 : MemLp (witnessNoise (5 / 2) 0) 2 witnessMeasure :=
    hRV.memLp_two (aemeasurable_witnessNoise hα1 0) hα2
  have hj := witness_joint_hypotheses hα1
  exact ⟨hα2, hL2, hj.1, hj.2.1, hj.2.2.2.1, hj.2.2.2.2.1,
    hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Explicit specialization to $\alpha = 3/2 \in (1, 2]$ (infinite-variance, finite-mean regime). -/
theorem witness_joint_hypotheses_three_halves :
    ((1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) ≤ 2) ∧
      Integrable (witnessNoise (3 / 2) 0) witnessMeasure ∧
      iIndepFun (witnessNoise (3 / 2)) witnessMeasure ∧
      (∀ i : ℤ, IdentDistrib (witnessNoise (3 / 2) i) (witnessNoise (3 / 2) 0)
        witnessMeasure witnessMeasure) ∧
      ∫ ω, witnessNoise (3 / 2) 0 ω ∂witnessMeasure = 0 ∧
      IsVaguelyRegularlyVarying (witnessNoise (3 / 2) 0) witnessMeasure
        (symmetricParetoTailMeasure 2 (3 / 2)) (3 / 2) ∧
      IsFailureSet (symmetricParetoTailMeasure 2 (3 / 2)) witnessTotalEquiv witnessGamma ∧
      IsFailureSet (symmetricParetoTailMeasure 2 (3 / 2)) witnessTotalEquiv witnessPsi ∧
      failureOverlapProb (symmetricParetoTailMeasure 2 (3 / 2)) witnessTotalEquiv
        witnessGamma witnessPsi = (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hα1 : (1 : ℝ) < 3 / 2 := by norm_num
  have hα2 : (3 / 2 : ℝ) ≤ 2 := by norm_num
  have hj := witness_joint_hypotheses hα1
  exact ⟨⟨hα1, hα2⟩, hj.2.2.1, hj.1, hj.2.1, hj.2.2.2.1, hj.2.2.2.2.1,
    hj.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Papers.arxiv_2506_10256

end
