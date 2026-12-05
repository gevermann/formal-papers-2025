module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Burman, Elizabeth L. Ogburn, Abhirup
   Datta, "Robust Spatial Confounding Adjustment via Basis Voting", arXiv:2510.22464 (v2),
   https://arxiv.org/abs/2510.22464. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2510_22464.DropOneAsymptotics
public import Papers.arxiv_2510_22464.ProjectionEstimator

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Large-Sample and Finite-Sample Properties of the Drop-One Candidate Estimator

Measurability, Frisch-Waugh-Lovell reduced ratio decomposition, almost-sure and in-probability
consistency, `√n`-asymptotic normality on unconfounded exposure directions `O_X`, and conditional
and integrable unconditional finite-sample unbiasedness under finite confounder basis support for
the drop-one residual-on-residual candidate estimator.

## Main declarations

* `Papers.arxiv_2510_22464.measurable_dropOneCandidateEst`: Borel measurability of
  `dropOneCandidateEst` under measurable design, confounder, basis, location, and noise maps.
* `Papers.arxiv_2510_22464.dropOneCandidateEst_eq_of_dotProduct_ne_zero`: reduced `d × d`
  ratio representation via `dropOneWeightMatrix` whenever the projected residual denominator is
  nonzero.
* `Papers.arxiv_2510_22464.ae_tendsto_dropOneCandidateEst_measure`,
  `Papers.arxiv_2510_22464.tendstoInMeasure_dropOneCandidateEst_measure`,
  `Papers.arxiv_2510_22464.tendstoInMeasure_dropOneCandidateEst`: strong and in-probability
  consistency toward `β + r_{j,d}` on `exposureSupportIndices`.
* `Papers.arxiv_2510_22464.dropOneAsympVar_nonneg`,
  `Papers.arxiv_2510_22464.tailResidualVar_samplingMeasure`,
  `Papers.arxiv_2510_22464.tendstoInDistribution_dropOneCandidateEst_measure`,
  `Papers.arxiv_2510_22464.tendstoInDistribution_dropOneCandidateEst`: non-negativity of the
  drop-one asymptotic variance, density integral representation of `tailResidualVar`, and
  `√n`-asymptotic normality `√n (β̂_{-j,n} - β) → N(0, ((1 - λ_d) σ²_{U,j,>d} + σ²_ε) /
  (α_X^(j))²)` on `unconfoundedIndices`.
* `Papers.arxiv_2510_22464.integral_dropOneCandidateEst_fixed_locations`,
  `Papers.arxiv_2510_22464.integral_dropOneCandidateEst_of_integrable`: exact conditional and
  integrable unconditional finite-sample unbiasedness when `λ_d = 1` and `j ∈ O_X`.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{eq:drop-est}`, `\label{thm:drop-est-prop}` (a): `measurable_dropOneCandidateEst`,
  `dropOneCandidateEst_eq_of_dotProduct_ne_zero`, `ae_tendsto_dropOneCandidateEst_measure`,
  `tendstoInMeasure_dropOneCandidateEst_measure`, `tendstoInMeasure_dropOneCandidateEst`.
* `\label{thm:drop-est-prop}` (b): `dropOneAsympVar_nonneg`, `tailResidualVar_samplingMeasure`,
  `tendstoInDistribution_dropOneCandidateEst_measure`, `tendstoInDistribution_dropOneCandidateEst`.
* `\label{thm:drop-est-prop}` (c): `integral_dropOneCandidateEst_fixed_locations`,
  `integral_dropOneCandidateEst_of_integrable`.

## Formalization notes

See `Papers/arxiv_2510_22464/README.md` (`## Formalization Notes`) regarding the integrability and
nonsingularity hypotheses required for Theorem 3(c).
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Measurability and Reduced Ratio Decomposition -/

section MeasurabilityAndAlgebra

private lemma measurable_colProjMatrix_entry {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {M : Ω → Matrix ι κ ℝ}
    (hM : ∀ a b, Measurable fun ω ↦ M ω a b) (a b : ι) :
    Measurable fun ω ↦ colProjMatrix (M ω) a b := by
  have hG_meas : ∀ u v : κ, Measurable fun ω ↦ ((M ω)ᵀ * M ω) u v := fun u v ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (hM i u).mul (hM i v)
  have hGinv_meas := measurable_nonsing_inv_comp hG_meas
  have hMG_meas : ∀ u : κ, Measurable fun ω ↦ (M ω * ((M ω)ᵀ * M ω)⁻¹) a u := fun u ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun v _ ↦ (hM a v).mul (hGinv_meas v u)
  simp only [colProjMatrix_def, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum Finset.univ fun u _ ↦ (hMG_meas u).mul (hM b u)

private lemma measurable_basisProjMatrix_entry {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {h : ℕ → α → ℝ} (hh : ∀ k, Measurable (h k))
    {S : ℕ → Ω → α} (hS : ∀ i, Measurable (S i)) (n d : ℕ) (a b : Fin n) :
    Measurable fun ω ↦ basisProjMatrix h S n d ω a b := by
  simp only [basisProjMatrix_def]
  refine measurable_colProjMatrix_entry (fun i u ↦ ?_) a b
  simp only [basisEvalMatrix_apply]
  exact (hh u).comp (hS i)

private lemma measurable_dropOneProjMatrix_entry {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {h : ℕ → α → ℝ} (hh : ∀ k, Measurable (h k))
    {S : ℕ → Ω → α} (hS : ∀ i, Measurable (S i)) (n d : ℕ) (j : Fin d) (a b : Fin n) :
    Measurable fun ω ↦ dropOneProjMatrix h S n d j ω a b := by
  simp only [dropOneProjMatrix_def]
  refine measurable_colProjMatrix_entry (fun i u ↦ ?_) a b
  simp only [dropOneBasisMatrix_apply]
  exact (hh u.1).comp (hS i)

private lemma measurable_projExposureVec_coord {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {X : α → ℝ} (hX : Measurable X) {h : ℕ → α → ℝ}
    (hh : ∀ k, Measurable (h k)) {S : ℕ → Ω → α} (hS : ∀ i, Measurable (S i))
    (n d : ℕ) (a : Fin n) :
    Measurable fun ω ↦ projExposureVec X h S n d ω a := by
  simp only [projExposureVec_def, Matrix.mulVec, dotProduct, exposureVec_apply]
  exact Finset.measurable_sum Finset.univ fun b _ ↦
    (measurable_basisProjMatrix_entry hh hS n d a b).mul (hX.comp (hS b))

private lemma measurable_dropOne_denom {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {X : α → ℝ} (hX : Measurable X) {h : ℕ → α → ℝ} (hh : ∀ k, Measurable (h k))
    {S : ℕ → Ω → α} (hS : ∀ i, Measurable (S i)) (n d : ℕ) (j : Fin d) :
    Measurable fun ω ↦ dotProduct (projExposureVec X h S n d ω)
      (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
        (projExposureVec X h S n d ω)) := by
  have hXnd := measurable_projExposureVec_coord hX hh hS n d
  have hPmj := measurable_dropOneProjMatrix_entry hh hS n d j
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    (hXnd a).mul (Finset.measurable_sum Finset.univ fun b _ ↦
      (measurable_const.sub (hPmj a b)).mul (hXnd b))

/-- Borel measurability of the drop-one candidate estimator `dropOneCandidateEst`. -/
theorem measurable_dropOneCandidateEst {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {X U : α → ℝ} (hX_meas : Measurable X) (hU_meas : Measurable U)
    {h : ℕ → α → ℝ} (hh_meas : ∀ k, Measurable (h k))
    {S : ℕ → Ω → α} (hS_meas : ∀ i, Measurable (S i))
    {ε : ℕ → Ω → ℝ} (hε_meas : ∀ i, Measurable (ε i))
    (β : ℝ) (d : ℕ) (j : Fin d) (n : ℕ) :
    Measurable (dropOneCandidateEst β X U h S ε d j n) := by
  have hPd := measurable_basisProjMatrix_entry hh_meas hS_meas n d
  have hPmj := measurable_dropOneProjMatrix_entry hh_meas hS_meas n d j
  have hXnd := measurable_projExposureVec_coord hX_meas hh_meas hS_meas n d
  have hYnd : ∀ a : Fin n, Measurable fun ω ↦ projOutcomeVec β X U h S ε n d ω a := fun a ↦ by
    simp only [projOutcomeVec_def, Matrix.mulVec, dotProduct, outcomeVec_apply]
    exact Finset.measurable_sum Finset.univ fun b _ ↦ (hPd a b).mul
      (((measurable_const.mul (hX_meas.comp (hS_meas b))).add
        (hU_meas.comp (hS_meas b))).add (hε_meas b))
  have hnum : Measurable fun ω ↦ dotProduct (projExposureVec X h S n d ω)
      (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
        (projOutcomeVec β X U h S ε n d ω)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
    exact Finset.measurable_sum Finset.univ fun a _ ↦ (hXnd a).mul
      (Finset.measurable_sum Finset.univ fun b _ ↦ (measurable_const.sub (hPmj a b)).mul (hYnd b))
  have heq : dropOneCandidateEst β X U h S ε d j n = fun ω ↦
      (dotProduct (projExposureVec X h S n d ω)
        (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
          (projExposureVec X h S n d ω)))⁻¹ *
      dotProduct (projExposureVec X h S n d ω)
        (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
          (projOutcomeVec β X U h S ε n d ω)) := by
    ext ω; rw [dropOneCandidateEst_def]
  rw [heq]
  exact (measurable_dropOne_denom hX_meas hh_meas hS_meas n d j).inv.mul hnum

/-- Reduced `d × d` ratio identity for `dropOneCandidateEst` whenever `1 ≤ n` and the projected
residual denominator `X_{n,d}ᵀ (I_n - P_{-j,d}) X_{n,d}` is nonzero. -/
theorem dropOneCandidateEst_eq_of_dotProduct_ne_zero {α Ω : Type*}
    (β : ℝ) (X U : α → ℝ) (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (ε : ℕ → Ω → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (j : Fin d) (ω : Ω)
    (hX_ne : dotProduct (projExposureVec X h S n d ω)
      (((1 - dropOneProjMatrix h S n d j ω).mulVec (projExposureVec X h S n d ω))) ≠ 0) :
    dropOneCandidateEst β X U h S ε d j n ω =
      β + dotProduct ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec (exposureVec X S n ω)))
            ((dropOneWeightMatrix h S n d j ω).mulVec
              ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec
                (confounderVec U S n ω + noiseVec ε n ω)))) /
          dotProduct ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec (exposureVec X S n ω)))
            ((dropOneWeightMatrix h S n d j ω).mulVec
              ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec (exposureVec X S n ω)))) := by
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  set X_n := exposureVec X S n ω
  set Z_n := confounderVec U S n ω + noiseVec ε n ω
  set P_d := basisProjMatrix h S n d ω
  set R := (1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω
  set Xnd := projExposureVec X h S n d ω
  have hout : outcomeVec β X U S ε n ω = β • X_n + Z_n := by
    ext i
    simp [X_n, Z_n, outcomeVec_apply, exposureVec_apply, confounderVec_apply, noiseVec_apply,
      add_assoc]
  have hYnd : projOutcomeVec β X U h S ε n d ω = β • Xnd + P_d.mulVec Z_n := by
    rw [projOutcomeVec_def, hout, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [show P_d.mulVec X_n = Xnd from (projExposureVec_def X h S n d ω).symm]
  have hnum : dotProduct Xnd (R.mulVec (projOutcomeVec β X U h S ε n d ω)) =
      β * dotProduct Xnd (R.mulVec Xnd) + dotProduct Xnd (R.mulVec (P_d.mulVec Z_n)) := by
    rw [hYnd, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dropOneCandidateEst_def]
  dsimp only
  change (dotProduct Xnd (R.mulVec Xnd))⁻¹ *
      dotProduct Xnd (R.mulVec (projOutcomeVec β X U h S ε n d ω)) = _
  rw [hnum, mul_add, mul_left_comm _ β, inv_mul_cancel₀ hX_ne, mul_one,
    inv_mul_eq_div, ← mul_div_mul_left _ _ hn0]
  congr 1
  rw [show (n : ℝ)⁻¹ * dotProduct Xnd (R.mulVec (P_d.mulVec Z_n)) =
        dotProduct ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec X_n))
          ((dropOneWeightMatrix h S n d j ω).mulVec
            ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec Z_n))) by
      simpa [Xnd, projExposureVec_def, P_d, R] using
        inv_nat_mul_dotProduct_basisProj_sub_dropOneProj h S hn d j ω X_n Z_n,
    show (n : ℝ)⁻¹ * dotProduct Xnd (R.mulVec Xnd) =
        dotProduct ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec X_n))
          ((dropOneWeightMatrix h S n d j ω).mulVec
            ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec X_n))) by
      simpa [Xnd, projExposureVec_def, P_d, R] using
        inv_nat_mul_dotProduct_basisProj_sub_dropOneProj h S hn d j ω X_n X_n]

end MeasurabilityAndAlgebra

/-! ### 2. Theorem 3(a): Strong and In-Probability Consistency -/

section Consistency

private lemma measurable_dropOneWeightMatrix_entry {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω]
    {h : ℕ → α → ℝ} (hh : ∀ k, Measurable (h k)) {S : ℕ → Ω → α}
    (hS : ∀ i, Measurable (S i)) (n d : ℕ) (j u v : Fin d) :
    Measurable fun ω ↦ dropOneWeightMatrix h S n d j ω u v := by
  have hMn : ∀ a b : Fin d, Measurable fun ω ↦
      ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω)) a b :=
    fun a b ↦ by
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        basisEvalMatrix_apply, smul_eq_mul]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hh a.1).comp (hS i)).mul ((hh b.1).comp (hS i)))
  have hDn : ∀ a b : {u : Fin d // u ≠ j}, Measurable fun ω ↦
      ((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ *
        dropOneBasisMatrix h S n d j ω)) a b := fun a b ↦ by
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dropOneBasisMatrix_apply, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hh a.1.1).comp (hS i)).mul ((hh b.1.1).comp (hS i)))
  have hCn : ∀ (a : {u : Fin d // u ≠ j}) (b : Fin d), Measurable fun ω ↦
      ((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ *
        basisEvalMatrix h S n d ω)) a b := fun a b ↦ by
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dropOneBasisMatrix_apply, basisEvalMatrix_apply, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hh a.1.1).comp (hS i)).mul ((hh b.1).comp (hS i)))
  have hMinv := measurable_nonsing_inv_comp hMn
  have hDinv := measurable_nonsing_inv_comp hDn
  simp only [dropOneWeightMatrix_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum _ fun c _ ↦ ?_
  refine (Finset.measurable_sum _ fun e _ ↦ (hMinv u e).mul ?_).mul (hMinv c v)
  refine (hMn e c).sub (Finset.measurable_sum _ fun p _ ↦ ?_)
  exact (Finset.measurable_sum _ fun q _ ↦ (hCn q e).mul (hDinv q p)).mul (hCn p c)

private lemma inv_nat_smul_transpose_mulVec_apply {α Ω : Type*}
    (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (ω : Ω) (v : Fin n → ℝ) (k : Fin d) :
    ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec v)) k =
      (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n k ω) v := by
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    basisEvalMatrix_apply, basisEvalVec_apply]

private lemma dotProduct_dropOneLimitMatrix_mulVec {d : ℕ} (j : Fin d) (x y : Fin d → ℝ) :
    dotProduct x ((dropOneLimitMatrix d j).mulVec y) = x j * y j := by
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ haj
    have hsum : (∑ b : Fin d, dropOneLimitMatrix d j a b * y b) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [haj]
    rw [hsum, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma tendsto_dotProduct_matrix_mulVec_dropOneLimit {d : ℕ} (j : Fin d)
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {x y : ℕ → Fin d → ℝ} {ax ay : Fin d → ℝ}
    (hA : Tendsto A atTop (𝓝 (dropOneLimitMatrix d j)))
    (hx : ∀ k : Fin d, Tendsto (fun n ↦ x n k) atTop (𝓝 (ax k)))
    (hy : ∀ k : Fin d, Tendsto (fun n ↦ y n k) atTop (𝓝 (ay k))) :
    Tendsto (fun n ↦ dotProduct (x n) ((A n).mulVec (y n))) atTop (𝓝 (ax j * ay j)) := by
  have hA_entry : ∀ u v : Fin d, Tendsto (fun n ↦ A n u v) atTop (𝓝 (dropOneLimitMatrix d j u v)) :=
    fun u v ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA u) v
  have hlim : Tendsto (fun n ↦ ∑ u : Fin d, x n u * ∑ v : Fin d, A n u v * y n v)
      atTop (𝓝 (∑ u : Fin d, ax u * ∑ v : Fin d, dropOneLimitMatrix d j u v * ay v)) :=
    tendsto_finsetSum Finset.univ fun u _ ↦ (hx u).mul
      (tendsto_finsetSum Finset.univ fun v _ ↦ (hA_entry u v).mul (hy v))
  rw [← dotProduct_dropOneLimitMatrix_mulVec j ax ay]
  exact hlim.congr fun n ↦ by simp [dotProduct, Matrix.mulVec]

/-- General-measure almost-sure consistency `dropOneCandidateEst → β + r_{j,d}` for any
exposure-supporting basis direction `j ∈ exposureSupportIndices μ h X d`. -/
theorem ae_tendsto_dropOneCandidateEst_measure {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ] {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h)
    {X U : α → ℝ} (hX_meas : Measurable X) (hX : MemLp X 2 μ)
    (hU_meas : Measurable U) (hU : MemLp U 2 μ)
    {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {d : ℕ} {j : Fin d} (hj : j ∈ exposureSupportIndices μ h X d) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ dropOneCandidateEst β X U h S ε d j n ω)
      atTop (𝓝 (β + confounderExposureRatio μ h X U j)) := by
  have hαx_ne : basisCoeff μ h X j ≠ 0 := mem_exposureSupportIndices_iff.mp hj
  have hae_X : ∀ᵐ ω ∂P, ∀ k : Fin d, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n k ω) (exposureVec X S n ω))
      atTop (𝓝 (basisCoeff μ h X k)) :=
    ae_all_iff.mpr fun k ↦
      ae_tendsto_inv_nat_dotProduct_basisEvalVec_exposureVec hb hS hX_meas hX k
  have hae_U : ∀ᵐ ω ∂P, ∀ k : Fin d, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n k ω) (confounderVec U S n ω))
      atTop (𝓝 (basisCoeff μ h U k)) :=
    ae_all_iff.mpr fun k ↦ by
      filter_upwards [ae_tendsto_inv_nat_dotProduct_basisEvalVec_exposureVec hb hS hU_meas hU k]
        with ω hω
      exact hω.congr fun n ↦ by simp [dotProduct]
  have hae_E : ∀ᵐ ω ∂P, ∀ k : Fin d, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n k ω) (noiseVec ε n ω))
      atTop (𝓝 0) :=
    ae_all_iff.mpr fun k ↦
      ae_tendsto_inv_nat_dotProduct_basisEvalVec_noiseVec hb hS hε_indep hε_meas
        hε_ident hSε hε_L2 hε_mean k
  filter_upwards [ae_tendsto_dropOneWeightMatrix hb hS d j, hae_X, hae_U, hae_E]
    with ω hA hXω hUω hEω
  let xhat : ℕ → Fin d → ℝ :=
    fun n ↦ (n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec (exposureVec X S n ω))
  let zhat : ℕ → Fin d → ℝ :=
    fun n ↦ (n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec
      (confounderVec U S n ω + noiseVec ε n ω))
  have hxhat_lim : ∀ k : Fin d, Tendsto (fun n ↦ xhat n k) atTop (𝓝 (basisCoeff μ h X k)) :=
    fun k ↦ (hXω k).congr fun n ↦ (inv_nat_smul_transpose_mulVec_apply h S n d ω _ k).symm
  have hzhat_lim : ∀ k : Fin d, Tendsto (fun n ↦ zhat n k) atTop (𝓝 (basisCoeff μ h U k)) :=
    fun k ↦ by
      have hsum := (hUω k).add (hEω k)
      rw [add_zero] at hsum
      refine hsum.congr fun n ↦ ?_
      dsimp only [zhat]
      rw [inv_nat_smul_transpose_mulVec_apply]
      simp [dotProduct, mul_add, Finset.sum_add_distrib]
  have hD_lim : Tendsto
      (fun n : ℕ ↦ dotProduct (xhat n) ((dropOneWeightMatrix h S n d j ω).mulVec (xhat n)))
      atTop (𝓝 ((basisCoeff μ h X j) ^ 2)) := by
    simpa only [sq] using tendsto_dotProduct_matrix_mulVec_dropOneLimit j hA hxhat_lim hxhat_lim
  have hN_lim : Tendsto
      (fun n : ℕ ↦ dotProduct (xhat n) ((dropOneWeightMatrix h S n d j ω).mulVec (zhat n)))
      atTop (𝓝 (basisCoeff μ h X j * basisCoeff μ h U j)) :=
    tendsto_dotProduct_matrix_mulVec_dropOneLimit j hA hxhat_lim hzhat_lim
  have hD_lim_ne : (basisCoeff μ h X j) ^ 2 ≠ 0 := pow_ne_zero 2 hαx_ne
  have hratio_lim : Tendsto (fun n : ℕ ↦
      β + dotProduct (xhat n) ((dropOneWeightMatrix h S n d j ω).mulVec (zhat n)) /
          dotProduct (xhat n) ((dropOneWeightMatrix h S n d j ω).mulVec (xhat n)))
      atTop (𝓝 (β + confounderExposureRatio μ h X U j)) := by
    have hrat_eq : (basisCoeff μ h X j * basisCoeff μ h U j) / (basisCoeff μ h X j) ^ 2 =
        confounderExposureRatio μ h X U j := by
      rw [confounderExposureRatio_def]
      field_simp [hαx_ne]
    rw [← hrat_eq]
    exact tendsto_const_nhds.add (hN_lim.div hD_lim hD_lim_ne)
  refine hratio_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hD_lim.eventually_ne hD_lim_ne] with n hn hDn_ne
  have hdot_ne : dotProduct (projExposureVec X h S n d ω)
      (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
        (projExposureVec X h S n d ω)) ≠ 0 := by
    intro h0
    apply hDn_ne
    have hred := inv_nat_mul_dotProduct_basisProj_sub_dropOneProj h S hn d j ω
      (exposureVec X S n ω) (exposureVec X S n ω)
    rw [← projExposureVec_def] at hred
    change (n : ℝ)⁻¹ * dotProduct (projExposureVec X h S n d ω)
        (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
          (projExposureVec X h S n d ω)) =
      dotProduct (xhat n) ((dropOneWeightMatrix h S n d j ω).mulVec (xhat n)) at hred
    rw [h0, mul_zero] at hred
    exact hred.symm
  exact (dropOneCandidateEst_eq_of_dotProduct_ne_zero β X U h S ε hn d j ω hdot_ne).symm

/-- General-measure consistency in probability `dropOneCandidateEst → β + r_{j,d}` for any
exposure-supporting index `j ∈ exposureSupportIndices μ h X d`. -/
theorem tendstoInMeasure_dropOneCandidateEst_measure {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ] {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h)
    {X U : α → ℝ} (hX_meas : Measurable X) (hX : MemLp X 2 μ)
    (hU_meas : Measurable U) (hU : MemLp U 2 μ)
    {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {d : ℕ} {j : Fin d} (hj : j ∈ exposureSupportIndices μ h X d) :
    TendstoInMeasure P (dropOneCandidateEst β X U h S ε d j)
      atTop (fun _ ↦ β + confounderExposureRatio μ h X U j) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (measurable_dropOneCandidateEst hX_meas hU_meas hb.measurable hS.measurable hε_meas
      β d j n).aestronglyMeasurable)
    (ae_tendsto_dropOneCandidateEst_measure hb hX_meas hX hU_meas hU hS hε_indep hε_meas
      hε_ident hSε hε_L2 hε_mean β hj)

/-- Consistency in probability `dropOneCandidateEst → β + r_{j,d}` on `samplingMeasure D f_S` for
any candidate basis direction `j ∈ exposureSupportIndices (samplingMeasure D f_S) h X d`. -/
theorem tendstoInMeasure_dropOneCandidateEst {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hX_meas : Measurable X) (hX : MemLp X 4 (samplingMeasure D f_S))
    (hU_meas : Measurable U) (hU : MemLp U 4 (samplingMeasure D f_S))
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin dim)} (hS : IsIIDSample S (samplingMeasure D f_S) P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {d : ℕ} {j : Fin d}
    (hj : j ∈ exposureSupportIndices (samplingMeasure D f_S) h X d) :
    TendstoInMeasure P (dropOneCandidateEst β X U h S ε d j)
      atTop (fun _ ↦ β + confounderExposureRatio (samplingMeasure D f_S) h X U j) :=
  tendstoInMeasure_dropOneCandidateEst_measure hb hX_meas (hX.mono_exponent (by norm_num))
    hU_meas (hU.mono_exponent (by norm_num)) hS hε_indep hε_meas hε_ident hSε hε_L2 hε_mean β hj

end Consistency

/-! ### 3. Theorem 3(b): Asymptotic Normality on Unconfounded Directions -/

section AsymptoticNormality

private lemma one_sub_finiteSupportIndicator_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : ℕ → α → ℝ) (U : α → ℝ) (d : ℕ) :
    (1 - finiteSupportIndicator μ h U d) ^ 2 = 1 - finiteSupportIndicator μ h U d := by
  classical
  by_cases h0 : basisTail μ h U d =ᵐ[μ] 0
  · rw [finiteSupportIndicator_eq_one_iff.mpr h0]; norm_num
  · rw [finiteSupportIndicator_eq_zero_iff.mpr h0]; norm_num

private lemma one_sub_finiteSupportIndicator_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : ℕ → α → ℝ) (U : α → ℝ) (d : ℕ) :
    0 ≤ 1 - finiteSupportIndicator μ h U d := by
  classical
  by_cases h0 : basisTail μ h U d =ᵐ[μ] 0
  · rw [finiteSupportIndicator_eq_one_iff.mpr h0]; norm_num
  · rw [finiteSupportIndicator_eq_zero_iff.mpr h0]; norm_num

/-- Non-negativity `0 ≤ dropOneAsympVar μ h X U σ_ε d j` of the drop-one asymptotic variance. -/
theorem dropOneAsympVar_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : ℕ → α → ℝ) (X U : α → ℝ) (σ_ε : ℝ) (d j : ℕ) :
    0 ≤ dropOneAsympVar μ h X U σ_ε d j := by
  rw [dropOneAsympVar_def]
  refine div_nonneg (add_nonneg (mul_nonneg (one_sub_finiteSupportIndicator_nonneg μ h U d) ?_)
    (sq_nonneg σ_ε)) (sq_nonneg _)
  rw [tailResidualVar_def]
  exact integral_nonneg fun s ↦ sq_nonneg _

/-- Weighted Lebesgue integral representation of `tailResidualVar` on `samplingMeasure D f_S`
when `D` is compact and `f_S > 0` on `D`. -/
theorem tailResidualVar_samplingMeasure {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    (hD : IsCompact D) {f_S : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hf_meas : AEMeasurable f_S (volume.restrict D)) (hf_pos : ∀ s ∈ D, 0 < f_S s)
    (h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ) (U : EuclideanSpace ℝ (Fin dim) → ℝ)
    (d j : ℕ) :
    tailResidualVar (samplingMeasure D f_S) h U d j =
      ∫ s in D, (h j s * basisTail (samplingMeasure D f_S) h U d s) ^ 2 * f_S s := by
  rw [tailResidualVar_def,
    integral_samplingMeasure hD.measurableSet hf_meas fun s hs ↦ (hf_pos s hs).le]

private lemma hasFDerivAt_coord_mul (a : ℝ) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1)
      (innerSL ℝ (toLp 2 ![0, a])) (toLp 2 ![a, 0]) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  refine (p0.hasFDerivAt.mul p1.hasFDerivAt).congr_fderiv ?_
  ext v
  have hp0_v : p0 v = v 0 := rfl
  have hp1_v : p1 v = v 1 := rfl
  have hp0_θ : p0 (toLp 2 ![a, 0]) = a := rfl
  have hp1_θ : p1 (toLp 2 ![a, 0]) = 0 := rfl
  simp only [add_apply, smul_apply, hp0_v, hp1_v, hp0_θ, hp1_θ, smul_eq_mul, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma tendstoInMeasure_zero_of_isBigOInProbability_mul_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f B δ : ℕ → Ω → ℝ}
    (hle : ∀ n ω, |f n ω| ≤ |B n ω| * |δ n ω|)
    (hB : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P) B (fun _ ↦ 1))
    (hδ : TendstoInMeasure P δ atTop (fun _ ↦ 0)) :
    TendstoInMeasure P f atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε ↦ Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  obtain ⟨M, hM_pos, hB_tail⟩ := hB (η / 2) (half_pos hη)
  have hδ_lim := (tendstoInMeasure_iff_measureReal_norm.mp hδ) (ε / M) (div_pos hε hM_pos)
  filter_upwards [hδ_lim.eventually (gt_mem_nhds (half_pos hη))] with n hn
  have hsub : {ω | ε ≤ ‖f n ω - 0‖} ⊆
      {ω | M * |(1 : ℝ)| < |B n ω|} ∪ {ω | ε / M ≤ ‖δ n ω - 0‖} := fun ω hω ↦ by
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, abs_one, mul_one,
      sub_zero, Real.norm_eq_abs] at hmem hω
    have hmul : |B n ω| * |δ n ω| < M * (ε / M) := by
      rcases eq_or_lt_of_le (abs_nonneg (B n ω)) with h0 | hpos
      · rw [← h0, zero_mul]; exact mul_pos hM_pos (div_pos hε hM_pos)
      · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hmem.1 hmem.2 (abs_nonneg _) hM_pos
    rw [mul_div_cancel₀ _ hM_pos.ne'] at hmul
    linarith [hle n ω]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hlt : P.real {ω | ε ≤ ‖f n ω - 0‖} < η / 2 + η / 2 :=
    (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt
      (add_lt_add_of_le_of_lt (hB_tail n) hn))
  linarith

/-- General-measure asymptotic normality
`√n * (dropOneCandidateEst - β) → N(0, ((1 - λ_d) σ²_{U,j,>d} + σ²_ε) / (α_X^(j))²)`
via the bivariate central limit theorem, Fréchet delta method, spectral-norm `O_P(1)` remainder
vanishing, and Slutsky division for any `j ∈ unconfoundedIndices μ h X U d`. -/
theorem tendstoInDistribution_dropOneCandidateEst_measure {α Ω Ω' : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure α} [IsProbabilityMeasure μ] {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h)
    {X U : α → ℝ} (hX_meas : Measurable X) (hX : MemLp X 4 μ)
    (hU_meas : Measurable U) (hU : MemLp U 4 μ)
    {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    {σ_ε : ℝ} (hε_var : ∫ ω, (ε 0 ω) ^ 2 ∂P = σ_ε ^ 2)
    (β : ℝ) {d : ℕ} {j : Fin d} (hj : j ∈ unconfoundedIndices μ h X U d)
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 (dropOneAsympVar μ h X U σ_ε d j).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (dropOneCandidateEst β X U h S ε d j n ω - β))
      atTop W (fun _ ↦ P) P' := by
  have hαx_ne : basisCoeff μ h X j ≠ 0 := (mem_unconfoundedIndices_iff.mp hj).1
  let lam := finiteSupportIndicator μ h U d
  let g_tilde : α → ℝ := fun s ↦ (1 - lam) * basisTail μ h U d s
  have hg_meas : Measurable g_tilde :=
    measurable_const.mul (measurable_basisTail hb.measurable hU_meas d)
  have hg_L4 : MemLp g_tilde 4 μ := (hb.memLp_four_basisTail hU d).const_mul (1 - lam)
  have hg_L2 : MemLp g_tilde 2 μ := hg_L4.mono_exponent (by norm_num)
  have hg_orth : ∀ k : Fin d, ∫ s, h k s * g_tilde s ∂μ = 0 := fun k ↦ by
    have heq : (fun s ↦ h k s * g_tilde s) = fun s ↦ (1 - lam) * (h k s * basisTail μ h U d s) := by
      ext s; dsimp only [g_tilde]; ring
    rw [heq, integral_const_mul,
      hb.integral_mul_basisTail_eq_zero (hU.mono_exponent (by norm_num)) k.2, mul_zero]
  have hg_var : ∫ s, (h j s * g_tilde s) ^ 2 ∂μ = (1 - lam) * tailResidualVar μ h U d j := by
    have heq : (fun s ↦ (h j s * g_tilde s) ^ 2) =
        fun s ↦ (1 - lam) ^ 2 * (h j s * basisTail μ h U d s) ^ 2 := by
      ext s; dsimp only [g_tilde]; ring
    rw [heq, integral_const_mul, one_sub_finiteSupportIndicator_sq μ h U d, tailResidualVar_def]
  have hp_iid := isIIDSample_loc_noise hS hε_indep hε_meas hε_ident hSε
  let ν : Measure ℝ := P.map (ε 0)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hε_meas 0).aemeasurable).mpr ‹_›
  let Φ : α × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ toLp 2 ![h j p.1 * X p.1, h j p.1 * (g_tilde p.1 + p.2)]
  have hΦ_meas : Measurable Φ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ ?_)
    fin_cases k
    · exact ((hb.measurable j).comp measurable_fst).mul (hX_meas.comp measurable_fst)
    · exact ((hb.measurable j).comp measurable_fst).mul
        ((hg_meas.comp measurable_fst).add measurable_snd)
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ Φ (S i ω, ε i ω)
  have hV_iid : IsIIDSample V ((μ.prod ν).map Φ) P := hp_iid.comp_measurable hΦ_meas
  let A0 : Ω → ℝ := fun ω ↦ h j (S 0 ω) * X (S 0 ω)
  let B0 : Ω → ℝ := fun ω ↦ h j (S 0 ω) * g_tilde (S 0 ω)
  let E0 : Ω → ℝ := fun ω ↦ h j (S 0 ω) * ε 0 ω
  have hS0 : MeasurePreserving (S 0) P μ := ⟨hS.measurable 0, hS.map_eq 0⟩
  have hindep_S0_ε0 : IndepFun (S 0) (ε 0) P :=
    hSε.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have hA0_L2 : MemLp A0 2 P :=
    (memLp_two_mul_of_memLp_four (hb.memLp_four j) hX).comp_measurePreserving hS0
  have hB0_L2 : MemLp B0 2 P :=
    (memLp_two_mul_of_memLp_four (hb.memLp_four j) hg_L4).comp_measurePreserving hS0
  have hh0_sq_int : Integrable (fun ω ↦ (h j (S 0 ω)) ^ 2) P :=
    ((hb.memLp_two j).comp_measurePreserving hS0).integrable_sq
  have hh0_sq_val : ∫ ω, (h j (S 0 ω)) ^ 2 ∂P = 1 := by
    have h1 := integral_map (hS.measurable 0).aemeasurable (f := fun s ↦ (h j s) ^ 2)
      (((hb.measurable j).pow_const 2).aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    rw [← h1]
    simpa [sq] using hb.integral_mul j j
  have hE0_L2 : MemLp E0 2 P := by
    have hindep_sq : IndepFun (fun ω ↦ (h j (S 0 ω)) ^ 2) (fun ω ↦ (ε 0 ω) ^ 2) P :=
      hindep_S0_ε0.comp ((hb.measurable j).pow_const 2) (measurable_id.pow_const 2)
    have hsq : Integrable (fun ω ↦ (E0 ω) ^ 2) P :=
      (hindep_sq.integrable_mul hh0_sq_int hε_L2.integrable_sq).congr
        (ae_of_all _ fun ω ↦ by dsimp [E0]; ring)
    exact (memLp_two_iff_integrable_sq
      (((hb.measurable j).comp (hS.measurable 0)).mul (hε_meas 0)).aestronglyMeasurable).mpr hsq
  have hV0_coord0 : (fun ω ↦ V 0 ω 0) = A0 := by ext ω; simp [V, Φ, A0]
  have hV0_coord1 : (fun ω ↦ V 0 ω 1) = fun ω ↦ B0 ω + E0 ω := by
    ext ω; simp [V, Φ, B0, E0, mul_add]
  have hV0_L2 : MemLp (V 0) 2 P := by
    refine memLp_piLp_iff.mpr fun k ↦ ?_
    fin_cases k
    · change MemLp (fun ω ↦ V 0 ω 0) 2 P; rw [hV0_coord0]; exact hA0_L2
    · change MemLp (fun ω ↦ V 0 ω 1) 2 P; rw [hV0_coord1]; exact hB0_L2.add hE0_L2
  have hA0_mean : ∫ ω, A0 ω ∂P = basisCoeff μ h X j := by
    have h1 := integral_map (hS.measurable 0).aemeasurable (f := fun s ↦ h j s * X s)
      (((hb.measurable j).mul hX_meas).aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    change ∫ ω, h j (S 0 ω) * X (S 0 ω) ∂P = basisCoeff μ h X j
    rw [← h1, basisCoeff_def]
    exact integral_congr_ae (ae_of_all _ fun s ↦ mul_comm _ _)
  have hB0_mean : ∫ ω, B0 ω ∂P = 0 := by
    have h1 := integral_map (hS.measurable 0).aemeasurable (f := fun s ↦ h j s * g_tilde s)
      (((hb.measurable j).mul hg_meas).aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    change ∫ ω, h j (S 0 ω) * g_tilde (S 0 ω) ∂P = 0
    rw [← h1, hg_orth j]
  have hE0_mean : ∫ ω, E0 ω ∂P = 0 := by
    have hind := hindep_S0_ε0.comp (hb.measurable j) measurable_id
    have hmul := hind.integral_fun_mul_eq_mul_integral
      ((hb.measurable j).comp (hS.measurable 0)).aestronglyMeasurable
      (hε_meas 0).aestronglyMeasurable
    change ∫ ω, (h j ∘ S 0) ω * (id ∘ ε 0) ω ∂P = 0
    rw [hmul]
    simp [hε_mean]
  let θ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![basisCoeff μ h X j, 0]
  have hV0_mean : ∫ ω, V 0 ω ∂P = θ := by
    ext k
    have hint_coord : ∀ m : Fin 2, Integrable (fun ω ↦ V 0 ω m) P := fun m ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) m).comp_memLp' hV0_L2).integrable one_le_two
    rw [eval_integral_piLp hint_coord k]
    fin_cases k
    · change ∫ ω, V 0 ω 0 ∂P = θ 0; rw [hV0_coord0, hA0_mean]; rfl
    · change ∫ ω, V 0 ω 1 ∂P = θ 1
      rw [hV0_coord1, integral_add (hB0_L2.integrable one_le_two) (hE0_L2.integrable one_le_two),
        hB0_mean, hE0_mean, add_zero]
      rfl
  have hB0_var : Var[B0; P] = (1 - lam) * tailResidualVar μ h U d j := by
    rw [variance_of_integral_eq_zero hB0_L2.aestronglyMeasurable.aemeasurable hB0_mean]
    have h1 := integral_map (hS.measurable 0).aemeasurable (f := fun s ↦ (h j s * g_tilde s) ^ 2)
      ((((hb.measurable j).mul hg_meas).pow_const 2).aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    change ∫ ω, (h j (S 0 ω) * g_tilde (S 0 ω)) ^ 2 ∂P = _
    rw [← h1, hg_var]
  have hE0_var : Var[E0; P] = σ_ε ^ 2 := by
    rw [variance_of_integral_eq_zero hE0_L2.aestronglyMeasurable.aemeasurable hE0_mean]
    have hindep_sq := hindep_S0_ε0.comp ((hb.measurable j).pow_const 2) (measurable_id.pow_const 2)
    have hmul := hindep_sq.integral_fun_mul_eq_mul_integral
      hh0_sq_int.aestronglyMeasurable hε_L2.integrable_sq.aestronglyMeasurable
    have heq : (fun ω ↦ E0 ω ^ 2) =
        fun ω ↦ ((fun x ↦ h j x ^ 2) ∘ S 0) ω * ((fun x ↦ id x ^ 2) ∘ ε 0) ω := by
      ext ω; dsimp [E0]; ring
    change ∫ ω, E0 ω ^ 2 ∂P = σ_ε ^ 2
    rw [heq, hmul]
    have h1 : ∫ ω, ((fun x ↦ h j x ^ 2) ∘ S 0) ω ∂P = 1 := hh0_sq_val
    have h2 : ∫ ω, ((fun x ↦ id x ^ 2) ∘ ε 0) ω ∂P = σ_ε ^ 2 := hε_var
    rw [h1, h2, one_mul]
  have hcov_B0_E0 : cov[B0, E0; P] = 0 := by
    rw [covariance_eq_sub hB0_L2 hE0_L2, hB0_mean, hE0_mean, mul_zero, sub_zero]
    have hind := hindep_S0_ε0.comp (((hb.measurable j).mul hg_meas).mul (hb.measurable j))
      measurable_id
    have hmeas1 : AEStronglyMeasurable
        (fun ω ↦ h j (S 0 ω) * g_tilde (S 0 ω) * h j (S 0 ω)) P :=
      ((((hb.measurable j).comp (hS.measurable 0)).mul (hg_meas.comp (hS.measurable 0))).mul
        ((hb.measurable j).comp (hS.measurable 0))).aestronglyMeasurable
    have hmul := hind.integral_fun_mul_eq_mul_integral hmeas1 (hε_meas 0).aestronglyMeasurable
    have heq : (fun ω ↦ (B0 * E0) ω) =
        fun ω ↦ ((h j * g_tilde * h j) ∘ S 0) ω * (id ∘ ε 0) ω := by
      ext ω; dsimp [B0, E0, Pi.mul_apply]; ring
    change ∫ ω, (B0 * E0) ω ∂P = 0
    rw [heq, hmul]
    simp [hε_mean]
  let S_mat : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.covMatrix (P.map (V 0))
  have hS_psd : S_mat.PosSemidef := posSemidef_covMatrix_map hV0_L2
  have hS11 : S_mat 1 1 = (1 - lam) * tailResidualVar μ h U d j + σ_ε ^ 2 := by
    dsimp only [S_mat]
    rw [covMatrix_map_apply hV0_L2 1 1, hV0_coord1]
    change cov[B0 + E0, B0 + E0; P] = _
    rw [covariance_self (hB0_L2.add hE0_L2).aestronglyMeasurable.aemeasurable,
      variance_add hB0_L2 hE0_L2, hB0_var, hcov_B0_E0, hE0_var]
    ring
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 S_mat) (Z := id) hV_iid.iIndepFun
    (fun k ↦ hV_iid.identDistrib k 0) hV0_L2 HasLaw.id
  rw [hV0_mean] at hclt
  let V_bar : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, V k ω
  have hV_bar_meas0 : ∀ n : ℕ, AEMeasurable (V_bar n) P := fun n ↦
    (measurable_const_smul (n : ℝ)⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ (hV_iid.measurable k).aemeasurable)
  have hclt_bar : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (V_bar n ω - θ))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
      (multivariateGaussian 0 S_mat) := by
    refine hclt.congr_ae_eventually_eq (fun n ↦
      (measurable_const_smul √(n : ℝ)).comp_aemeasurable ((hV_bar_meas0 n).sub_const θ))
      (ae_of_all _ fun ω ↦ ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hscale : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
      field_simp [hn_pos.ne', hsqrt_ne]; exact hsq
    ext k
    simp only [V_bar, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, hscale, mul_sub]
    congr 1; field_simp [hsqrt_ne]; rw [hsq, mul_comm]
  let g_mul : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 * z 1
  let grad : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, basisCoeff μ h X j]
  have hg_meas_V : ∀ n : ℕ, AEMeasurable (fun ω ↦ g_mul (V_bar n ω)) P := fun n ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.comp_aemeasurable (hV_bar_meas0 n)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.comp_aemeasurable (hV_bar_meas0 n))
  have hquad_eq : grad.ofLp ⬝ᵥ S_mat.mulVec grad.ofLp =
      (basisCoeff μ h X j) ^ 2 * ((1 - lam) * tailResidualVar μ h U d j + σ_ε ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, grad, Matrix.cons_val_zero,
      Matrix.cons_val_one, hS11]
    ring
  let αx_sq : ℝ := (basisCoeff μ h X j) ^ 2
  have hαx_sq_ne : αx_sq ≠ 0 := pow_ne_zero 2 hαx_ne
  let W_R : Ω' → ℝ := fun ω' ↦ αx_sq * W ω'
  have hW_R_law : HasLaw W_R
      (gaussianReal 0 ⟨grad.ofLp ⬝ᵥ S_mat.mulVec grad.ofLp,
        hS_psd.dotProduct_mulVec_nonneg grad.ofLp⟩) P' := by
    have hscaled := gaussianReal_const_mul hW αx_sq
    have hvar_eq : NNReal.mk (αx_sq ^ 2) (sq_nonneg αx_sq) *
        (dropOneAsympVar μ h X U σ_ε d j).toNNReal =
        ⟨grad.ofLp ⬝ᵥ S_mat.mulVec grad.ofLp, hS_psd.dotProduct_mulVec_nonneg grad.ofLp⟩ := by
      apply NNReal.coe_injective
      change αx_sq ^ 2 * ((dropOneAsympVar μ h X U σ_ε d j).toNNReal : ℝ) =
        grad.ofLp ⬝ᵥ S_mat.mulVec grad.ofLp
      rw [Real.coe_toNNReal _ (dropOneAsympVar_nonneg μ h X U σ_ε d j), hquad_eq,
        dropOneAsympVar_def]
      dsimp only [αx_sq, lam]; field_simp [hαx_ne]
    rw [mul_zero, hvar_eq] at hscaled
    exact hscaled
  have hdelta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    hS_psd (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt_bar HasLaw.id
    hg_meas_V (hasFDerivAt_coord_mul (basisCoeff μ h X j)) hW_R_law
  let xhat : ℕ → Ω → Fin d → ℝ :=
    fun n ω ↦ (n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec (exposureVec X S n ω))
  let vhat : ℕ → Ω → Fin d → ℝ :=
    fun n ω ↦ (n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec
      (fun i : Fin n ↦ g_tilde (S i ω) + ε i ω))
  let R_seq : ℕ → Ω → ℝ := fun n ω ↦ √(n : ℝ) * (xhat n ω j * vhat n ω j)
  let T_seq : ℕ → Ω → ℝ := fun n ω ↦ dotProduct (xhat n ω)
    ((√(n : ℝ) • (dropOneWeightMatrix h S n d j ω - dropOneLimitMatrix d j)).mulVec (vhat n ω))
  let D_seq : ℕ → Ω → ℝ := fun n ω ↦ dotProduct (xhat n ω)
    ((dropOneWeightMatrix h S n d j ω).mulVec (xhat n ω))
  have hR_eq : ∀ n ω, R_seq n ω = √(n : ℝ) * (g_mul (V_bar n ω) - g_mul θ) := fun n ω ↦ by
    have hV_bar0 : V_bar n ω 0 = xhat n ω j := by
      have hsum_eq : (∑ k ∈ Finset.range n, V k ω) 0 = ∑ k ∈ Finset.range n, V k ω 0 :=
        map_sum (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (fun k ↦ V k ω) (Finset.range n)
      simp only [V_bar, PiLp.smul_apply, smul_eq_mul, xhat]
      rw [hsum_eq, ← Fin.sum_univ_eq_sum_range (fun k ↦ V k ω 0) n,
        inv_nat_smul_transpose_mulVec_apply]
      simp [V, Φ, dotProduct]
    have hV_bar1 : V_bar n ω 1 = vhat n ω j := by
      have hsum_eq : (∑ k ∈ Finset.range n, V k ω) 1 = ∑ k ∈ Finset.range n, V k ω 1 :=
        map_sum (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (fun k ↦ V k ω) (Finset.range n)
      simp only [V_bar, PiLp.smul_apply, smul_eq_mul, vhat]
      rw [hsum_eq, ← Fin.sum_univ_eq_sum_range (fun k ↦ V k ω 1) n,
        inv_nat_smul_transpose_mulVec_apply]
      simp [V, Φ, dotProduct]
    have hg_θ : g_mul θ = 0 := by simp [g_mul, θ]
    simp only [R_seq, g_mul, hV_bar0, hV_bar1, hg_θ, sub_zero]
  have hR_dist : TendstoInDistribution R_seq atTop W_R (fun _ ↦ P) P' := by
    have hR_eq' : R_seq = fun (n : ℕ) ω ↦ √(n : ℝ) * (g_mul (V_bar n ω) - g_mul θ) :=
      funext fun n ↦ funext (hR_eq n)
    have hdelta' : TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * (g_mul (V_bar n ω) - g_mul θ)) atTop W_R (fun _ ↦ P) P' :=
      hdelta
    rwa [hR_eq']
  have hxhat_meas : ∀ (n : ℕ) (k : Fin d), Measurable fun ω ↦ xhat n ω k := fun n k ↦ by
    simp only [xhat, inv_nat_smul_transpose_mulVec_apply, dotProduct, basisEvalVec_apply,
      exposureVec_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hb.measurable k.1).comp (hS.measurable i)).mul (hX_meas.comp (hS.measurable i)))
  have hvhat_meas : ∀ (n : ℕ) (k : Fin d), Measurable fun ω ↦ vhat n ω k := fun n k ↦ by
    simp only [vhat, inv_nat_smul_transpose_mulVec_apply, dotProduct, basisEvalVec_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hb.measurable k.1).comp (hS.measurable i)).mul
        ((hg_meas.comp (hS.measurable i)).add (hε_meas i)))
  have hA_meas := fun n u v ↦ measurable_dropOneWeightMatrix_entry hb.measurable hS.measurable
    n d j u v
  have hT_meas : ∀ n : ℕ, Measurable (T_seq n) := fun n ↦ by
    simp only [T_seq, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    exact Finset.measurable_sum Finset.univ fun u _ ↦ (hxhat_meas n u).mul
      (Finset.measurable_sum Finset.univ fun v _ ↦
        (measurable_const.mul ((hA_meas n u v).sub measurable_const)).mul (hvhat_meas n v))
  have hD_meas : ∀ n : ℕ, Measurable (D_seq n) := fun n ↦ by
    simp only [D_seq, dotProduct, Matrix.mulVec]
    exact Finset.measurable_sum Finset.univ fun u _ ↦ (hxhat_meas n u).mul
      (Finset.measurable_sum Finset.univ fun v _ ↦ (hA_meas n u v).mul (hxhat_meas n v))
  have hae_X_coord : ∀ᵐ ω ∂P, ∀ k : Fin d,
      Tendsto (fun n ↦ xhat n ω k) atTop (𝓝 (basisCoeff μ h X k)) :=
    ae_all_iff.mpr fun k ↦ by
      filter_upwards [ae_tendsto_inv_nat_dotProduct_basisEvalVec_exposureVec hb hS hX_meas
        (hX.mono_exponent (by norm_num)) k] with ω hω
      exact hω.congr fun n ↦ by dsimp only [xhat]; rw [inv_nat_smul_transpose_mulVec_apply]
  have hae_v_coord : ∀ᵐ ω ∂P, ∀ k : Fin d, Tendsto (fun n ↦ vhat n ω k) atTop (𝓝 0) :=
    ae_all_iff.mpr fun k ↦ by
      filter_upwards [ae_tendsto_inv_nat_dotProduct_basisEvalVec_exposureVec hb hS hg_meas hg_L2 k,
        ae_tendsto_inv_nat_dotProduct_basisEvalVec_noiseVec hb hS hε_indep hε_meas
          hε_ident hSε hε_L2 hε_mean k] with ω hωg hωe
      have h0 : basisCoeff μ h g_tilde k = 0 := by
        rw [basisCoeff_def]; simpa only [mul_comm] using hg_orth k
      rw [h0] at hωg
      have hsum := hωg.add hωe
      rw [add_zero] at hsum
      refine hsum.congr fun n ↦ ?_
      dsimp only [vhat]
      rw [inv_nat_smul_transpose_mulVec_apply]
      simp [dotProduct, mul_add, Finset.sum_add_distrib]
  have hB1_bigO : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun n ω ↦ ‖toLp 2 (xhat n ω)‖) (fun _ ↦ 1) := by
    refine isBigOInProbability_one_of_ae_tendsto
      (c := ‖toLp 2 (fun k : Fin d ↦ basisCoeff μ h X k)‖)
      (fun n ↦ (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.norm.comp
        (measurable_pi_iff.mpr (hxhat_meas n))) ?_
    filter_upwards [hae_X_coord] with ω hω
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hω)).norm
  have hB_bigO : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun n ω ↦ ‖toLp 2 (xhat n ω)‖ *
        ‖√(n : ℝ) • (dropOneWeightMatrix h S n d j ω - dropOneLimitMatrix d j)‖) (fun _ ↦ 1) := by
    simpa only [mul_one] using
      hB1_bigO.mul (isBigOInProbability_sqrt_dropOneWeightMatrix_sub hb hS d j)
  have hδ_inm : TendstoInMeasure P (fun n ω ↦ ‖toLp 2 (vhat n ω)‖) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.norm.comp
        (measurable_pi_iff.mpr (hvhat_meas n))).aestronglyMeasurable) ?_
    filter_upwards [hae_v_coord] with ω hω
    have h0 : toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) = 0 := by ext; rfl
    have hlim := ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hω)).norm
    rwa [h0, norm_zero] at hlim
  have hT_le : ∀ n ω, |T_seq n ω| ≤
      |(‖toLp 2 (xhat n ω)‖ *
        ‖√(n : ℝ) • (dropOneWeightMatrix h S n d j ω - dropOneLimitMatrix d j)‖)| *
      |‖toLp 2 (vhat n ω)‖| := fun n ω ↦ by
    let ΔA := √(n : ℝ) • (dropOneWeightMatrix h S n d j ω - dropOneLimitMatrix d j)
    let ux : EuclideanSpace ℝ (Fin d) := toLp 2 (xhat n ω)
    let uv : EuclideanSpace ℝ (Fin d) := toLp 2 (vhat n ω)
    have hT_inner : T_seq n ω = ⟪ux, (EuclideanSpace.equiv (Fin d) ℝ).symm (ΔA *ᵥ uv.ofLp)⟫ := by
      simp only [T_seq, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ux, uv]
      refine Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
    have hcs : |T_seq n ω| ≤ ‖ux‖ * ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (ΔA *ᵥ uv.ofLp)‖ := by
      rw [hT_inner]; exact abs_real_inner_le_norm _ _
    have hop := Matrix.l2_opNorm_mulVec ΔA uv
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), abs_of_nonneg (norm_nonneg _)]
    calc
      |T_seq n ω| ≤ ‖ux‖ * (‖ΔA‖ * ‖uv‖) :=
        hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
      _ = (‖ux‖ * ‖ΔA‖) * ‖uv‖ := by ring
  have hT_zero : TendstoInMeasure P T_seq atTop (fun _ ↦ 0) :=
    tendstoInMeasure_zero_of_isBigOInProbability_mul_tendstoInMeasure hT_le hB_bigO hδ_inm
  have hRT_dist : TendstoInDistribution (fun n ω ↦ R_seq n ω + T_seq n ω)
      atTop W_R (fun _ ↦ P) P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hR_dist
      (fun n ↦ (hR_dist.forall_aemeasurable n).add (hT_meas n).aemeasurable) fun ε hε ↦ ?_
    simpa only [Real.dist_eq, add_sub_cancel_left, sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.mp hT_zero) ε hε
  have hD_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ D_seq n ω) atTop (𝓝 αx_sq) := by
    filter_upwards [ae_tendsto_dropOneWeightMatrix hb hS d j, hae_X_coord] with ω hA hXω
    simpa only [αx_sq, sq] using tendsto_dotProduct_matrix_mulVec_dropOneLimit j hA hXω hXω
  have hD_inm : TendstoInMeasure P D_seq atTop (fun _ ↦ αx_sq) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hD_meas n).aestronglyMeasurable) hD_ae
  have hdiv_dist : TendstoInDistribution (fun n ω ↦ (R_seq n ω + T_seq n ω) / D_seq n ω)
      atTop (fun ω' ↦ W_R ω' / αx_sq) (fun _ ↦ P) P' := by
    refine hRT_dist.div_of_tendsto_measure_abs_sub_ge hαx_sq_ne
      (fun n ↦ (hD_meas n).aemeasurable) fun ε hε ↦ ?_
    simpa only [Real.norm_eq_abs] using (tendstoInMeasure_iff_measureReal_norm.mp hD_inm) ε hε
  have hW_div_eq : (fun ω' ↦ W_R ω' / αx_sq) = W := by
    ext ω'; dsimp only [W_R]; exact mul_div_cancel_left₀ (W ω') hαx_sq_ne
  rw [hW_div_eq] at hdiv_dist
  have htarget_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
      √(n : ℝ) * (dropOneCandidateEst β X U h S ε d j n ω - β)) P := fun n ↦
    (measurable_const.mul ((measurable_dropOneCandidateEst hX_meas hU_meas hb.measurable
      hS.measurable hε_meas β d j n).sub measurable_const)).aemeasurable
  refine hdiv_dist.congr_ae_eventually_eq htarget_meas ?_
  have htail_ae : ∀ᵐ ω ∂P, ∀ i : ℕ, g_tilde (S i ω) = basisTail μ h U d (S i ω) :=
    ae_all_iff.mpr fun i ↦
      (⟨hS.measurable i, hS.map_eq i⟩ : MeasurePreserving (S i) P μ).quasiMeasurePreserving
        |>.ae_eq_comp (one_sub_finiteSupportIndicator_mul_basisTail_ae μ h U d)
  filter_upwards [ae_eventually_isUnit_gram_basisMatrices hb hS d j, htail_ae, hD_ae]
    with ω hunit_ev htail_ω hDω
  filter_upwards [hunit_ev, eventually_ge_atTop 1, hDω.eventually_ne hαx_sq_ne]
    with n ⟨hHd, hHmj⟩ hn hDn_ne
  have hdot_ne : dotProduct (projExposureVec X h S n d ω)
      (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
        (projExposureVec X h S n d ω)) ≠ 0 := by
    intro h0
    apply hDn_ne
    have hred := inv_nat_mul_dotProduct_basisProj_sub_dropOneProj h S hn d j ω
      (exposureVec X S n ω) (exposureVec X S n ω)
    rw [← projExposureVec_def] at hred
    change (n : ℝ)⁻¹ * dotProduct (projExposureVec X h S n d ω)
        (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
          (projExposureVec X h S n d ω)) = D_seq n ω at hred
    rw [h0, mul_zero] at hred
    exact hred.symm
  have horth_U := one_sub_dropOneProj_mul_basisProj_confounderVec hj hHd hHmj
    (fun i : Fin n ↦ htail_ω i)
  have hnum_U : ((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
      ((basisProjMatrix h S n d ω).mulVec (confounderVec U S n ω)) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
        ((basisProjMatrix h S n d ω).mulVec (fun i : Fin n ↦ g_tilde (S i ω))) := by
    have h1 : ((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
        ((basisProjMatrix h S n d ω).mulVec (confounderVec U S n ω)) =
        (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω) *
          basisProjMatrix h S n d ω).mulVec (confounderVec U S n ω) :=
      Matrix.mulVec_mulVec _ _ _
    have h2 : (1 - finiteSupportIndicator μ h U d) •
        (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω) *
          basisProjMatrix h S n d ω).mulVec (fun i ↦ basisTail μ h U d (S i ω)) =
        ((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω).mulVec
          ((basisProjMatrix h S n d ω).mulVec (fun i : Fin n ↦ g_tilde (S i ω))) := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
      rfl
    exact h1.trans (horth_U.trans h2)
  have hnum_eq : dotProduct
      ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec (exposureVec X S n ω)))
      ((dropOneWeightMatrix h S n d j ω).mulVec
        ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ.mulVec
          (confounderVec U S n ω + noiseVec ε n ω)))) =
      dotProduct (xhat n ω) ((dropOneWeightMatrix h S n d j ω).mulVec (vhat n ω)) := by
    have hve : (fun i : Fin n ↦ g_tilde (S i ω)) + noiseVec ε n ω =
        fun i : Fin n ↦ g_tilde (S i ω) + ε i ω := by ext i; simp [noiseVec_apply]
    rw [← inv_nat_mul_dotProduct_basisProj_sub_dropOneProj h S hn d j ω,
      ← inv_nat_mul_dotProduct_basisProj_sub_dropOneProj h S hn d j ω]
    congr 2
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hnum_U, ← Matrix.mulVec_add, ← Matrix.mulVec_add,
      hve]
  rw [dropOneCandidateEst_eq_of_dotProduct_ne_zero β X U h S ε hn d j ω hdot_ne,
    add_sub_cancel_left, hnum_eq, mul_div_assoc']
  congr 1
  have hA_split : dropOneWeightMatrix h S n d j ω =
      dropOneLimitMatrix d j + (dropOneWeightMatrix h S n d j ω - dropOneLimitMatrix d j) := by
    abel
  conv_lhs => rw [hA_split]
  rw [Matrix.add_mulVec, dotProduct_add, mul_add, dotProduct_dropOneLimitMatrix_mulVec]
  congr 1
  simp only [T_seq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Asymptotic normality
`√n * (dropOneCandidateEst - β) → N(0, ((1 - λ_d) σ²_{U,j,>d} + σ²_ε) / (α_X^(j))²)` on
`samplingMeasure D f_S` for any unconfounded basis direction
`j ∈ unconfoundedIndices (samplingMeasure D f_S) h X U d`. -/
theorem tendstoInDistribution_dropOneCandidateEst {dim : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin dim))} {f_S : EuclideanSpace ℝ (Fin dim) → ℝ}
    [IsProbabilityMeasure (samplingMeasure D f_S)]
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hX_meas : Measurable X) (hX : MemLp X 4 (samplingMeasure D f_S))
    (hU_meas : Measurable U) (hU : MemLp U 4 (samplingMeasure D f_S))
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin dim)} (hS : IsIIDSample S (samplingMeasure D f_S) P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    {σ_ε : ℝ} (hε_var : ∫ ω, (ε 0 ω) ^ 2 ∂P = σ_ε ^ 2)
    (β : ℝ) {d : ℕ} {j : Fin d}
    (hj : j ∈ unconfoundedIndices (samplingMeasure D f_S) h X U d)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (gaussianReal 0 (dropOneAsympVar (samplingMeasure D f_S) h X U σ_ε d j).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (dropOneCandidateEst β X U h S ε d j n ω - β))
      atTop W (fun _ ↦ P) P' :=
  tendstoInDistribution_dropOneCandidateEst_measure hb hX_meas hX hU_meas hU hS hε_indep hε_meas
    hε_ident hSε hε_L2 hε_mean hε_var β hj hW

end AsymptoticNormality

/-! ### 4. Theorem 3(c): Conditional and Integrable Unconditional Unbiasedness -/

section FiniteSampleUnbiasedness

private lemma confounderVec_eq_dropOneBasisMatrix_mulVec {α Ω : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℕ → α → ℝ} {U : α → ℝ} {S : ℕ → Ω → α}
    {n d : ℕ} (j : Fin d) {ω : Ω}
    (hU_j : basisCoeff μ h U j = 0)
    (htail : ∀ i : Fin n, basisTail μ h U d (S i ω) = 0) :
    confounderVec U S n ω =
      (dropOneBasisMatrix h S n d j ω).mulVec (fun u ↦ basisCoeff μ h U u.1) := by
  ext i
  rw [confounderVec_apply, ← basisTrunc_add_basisTail μ h U d (S i ω), htail i, add_zero,
    basisTrunc_apply, ← Fin.sum_univ_eq_sum_range]
  have hexcl : ((dropOneBasisMatrix h S n d j ω).mulVec (fun u ↦ basisCoeff μ h U u.1)) i =
      ∑ u ∈ Finset.univ.erase j, basisCoeff μ h U u * h u (S i ω) := by
    simp only [Matrix.mulVec, dotProduct, dropOneBasisMatrix_apply]
    let e : {u : Fin d // u ≠ j} ≃ {u : Fin d // u ∈ Finset.univ.erase j} :=
      { toFun := fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
        invFun := fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.sum_coe_sort (Finset.univ.erase j)]
    exact Fintype.sum_equiv e _ _ fun u ↦ mul_comm _ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hU_j, zero_mul, add_zero, hexcl]

/-- Exact finite-sample conditional integrability and unbiasedness of `dropOneCandidateEst` given
deterministic sampled locations `s : ℕ → α` satisfying zero confounder projection on `j`, zero tail
residual at `s 0, ..., s (n - 1)`, nonsingularity of `H_dᵀ * H_d` and `H_{-j,d}ᵀ * H_{-j,d}`,
nonzero residual denominator, and integrable mean-zero errors `ε`. -/
theorem integral_dropOneCandidateEst_fixed_locations {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    (β : ℝ) (X U : α → ℝ) (h : ℕ → α → ℝ) (s : ℕ → α) {ε : ℕ → Ω → ℝ}
    {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (j : Fin d)
    (hU_j : basisCoeff μ h U j = 0)
    (htail_s : ∀ i : Fin n, basisTail μ h U d (s i) = 0)
    (hs_Hd : IsUnit ((basisEvalMatrix h (fun i (_ : Unit) ↦ s i) n d ())ᵀ *
      basisEvalMatrix h (fun i (_ : Unit) ↦ s i) n d ()))
    (hs_Hmj : IsUnit ((dropOneBasisMatrix h (fun i (_ : Unit) ↦ s i) n d j ())ᵀ *
      dropOneBasisMatrix h (fun i (_ : Unit) ↦ s i) n d j ()))
    (hs_denom : dotProduct (projExposureVec X h (fun i (_ : Unit) ↦ s i) n d ())
      (((1 : Matrix (Fin n) (Fin n) ℝ) -
        dropOneProjMatrix h (fun i (_ : Unit) ↦ s i) n d j ()) *ᵥ
        projExposureVec X h (fun i (_ : Unit) ↦ s i) n d ()) ≠ 0)
    (hε_int : ∀ i : Fin n, Integrable (ε i) P)
    (hε_mean : ∀ i : Fin n, ∫ ω, ε i ω ∂P = 0) :
    Integrable (dropOneCandidateEst β X U h (fun i _ ↦ s i) ε d j n) P ∧
      ∫ ω, dropOneCandidateEst β X U h (fun i _ ↦ s i) ε d j n ω ∂P = β := by
  let S_det : ℕ → Unit → α := fun i _ ↦ s i
  let S_ω : ℕ → Ω → α := fun i _ ↦ s i
  let Hd := basisEvalMatrix h S_det n d ()
  let A_det := dropOneWeightMatrix h S_det n d j ()
  let xhat_det : Fin d → ℝ := (n : ℝ)⁻¹ • (Hdᵀ.mulVec (exposureVec X S_det n ()))
  let denom : ℝ := dotProduct xhat_det (A_det.mulVec xhat_det)
  have hdenom_eq : denom = (n : ℝ)⁻¹ * dotProduct (projExposureVec X h S_det n d ())
      (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S_det n d j ()) *ᵥ
        projExposureVec X h S_det n d ()) := by
    have hred := inv_nat_mul_dotProduct_basisProj_sub_dropOneProj h S_det hn d j ()
      (exposureVec X S_det n ()) (exposureVec X S_det n ())
    simpa only [projExposureVec_def] using hred.symm
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hdenom_ne : denom ≠ 0 := by rw [hdenom_eq]; exact mul_ne_zero hn0 hs_denom
  let w : Fin n → ℝ := fun i ↦ (n : ℝ)⁻¹ *
    ∑ u : Fin d, xhat_det u * ∑ v : Fin d, A_det u v * h v (s i)
  have hpt : dropOneCandidateEst β X U h S_ω ε d j n =
      fun ω ↦ β + (∑ i : Fin n, w i * ε i ω) / denom := by
    ext ω
    have hHd_eq : basisEvalMatrix h S_ω n d ω = Hd := by ext; simp [Hd, S_ω, S_det]
    have hHmj_eq : dropOneBasisMatrix h S_ω n d j ω = dropOneBasisMatrix h S_det n d j () := by
      ext; simp [S_ω, S_det]
    have hX_vec : exposureVec X S_ω n ω = exposureVec X S_det n () := by
      ext i; simp [S_ω, S_det]
    have hPd_eq : basisProjMatrix h S_ω n d ω = basisProjMatrix h S_det n d () := by
      simp only [basisProjMatrix_def, hHd_eq]; rfl
    have hPmj_eq : dropOneProjMatrix h S_ω n d j ω = dropOneProjMatrix h S_det n d j () := by
      simp only [dropOneProjMatrix_def, hHmj_eq]
    have hXnd_eq : projExposureVec X h S_ω n d ω = projExposureVec X h S_det n d () := by
      simp only [projExposureVec_def, hPd_eq, hX_vec]
    have hA_eq : dropOneWeightMatrix h S_ω n d j ω = A_det := by
      dsimp only [A_det]; simp only [dropOneWeightMatrix_def, hHd_eq, hHmj_eq]; rfl
    have hdot_ne : dotProduct (projExposureVec X h S_ω n d ω)
        (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S_ω n d j ω).mulVec
          (projExposureVec X h S_ω n d ω)) ≠ 0 := by
      simpa only [hXnd_eq, hPmj_eq] using hs_denom
    have hkill : ((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S_ω n d j ω).mulVec
        ((basisProjMatrix h S_ω n d ω).mulVec (confounderVec U S_ω n ω)) = 0 := by
      have hU_vec := confounderVec_eq_dropOneBasisMatrix_mulVec (μ := μ) (h := h) (S := S_ω)
        j hU_j (fun i ↦ htail_s i) (ω := ω)
      have hHd_ω : IsUnit ((basisEvalMatrix h S_ω n d ω)ᵀ * basisEvalMatrix h S_ω n d ω) := by
        simpa only [hHd_eq] using hs_Hd
      have hHmj_ω : IsUnit ((dropOneBasisMatrix h S_ω n d j ω)ᵀ *
          dropOneBasisMatrix h S_ω n d j ω) := by
        simpa only [hHmj_eq] using hs_Hmj
      rw [hU_vec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        basisProjMatrix_mul_dropOneBasisMatrix j hHd_ω, Matrix.sub_mul, Matrix.one_mul,
        dropOneProjMatrix_def, colProjMatrix_mul_eq_self hHmj_ω, sub_self, Matrix.zero_mulVec]
    have hnum_U : dotProduct ((n : ℝ)⁻¹ • ((basisEvalMatrix h S_ω n d ω)ᵀ.mulVec
          (exposureVec X S_ω n ω)))
        ((dropOneWeightMatrix h S_ω n d j ω).mulVec
          ((n : ℝ)⁻¹ • ((basisEvalMatrix h S_ω n d ω)ᵀ.mulVec (confounderVec U S_ω n ω)))) = 0 := by
      rw [← inv_nat_mul_dotProduct_basisProj_sub_dropOneProj h S_ω hn d j ω, hkill,
        dotProduct_zero, mul_zero]
    rw [dropOneCandidateEst_eq_of_dotProduct_ne_zero β X U h S_ω ε hn d j ω hdot_ne,
      Matrix.mulVec_add, smul_add, Matrix.mulVec_add, dotProduct_add, hnum_U, zero_add]
    have hxhat_eq : (n : ℝ)⁻¹ • ((basisEvalMatrix h S_ω n d ω)ᵀ.mulVec (exposureVec X S_ω n ω)) =
        xhat_det := by
      dsimp only [xhat_det]; rw [hHd_eq, hX_vec]
    have hnum_E : dotProduct ((n : ℝ)⁻¹ • ((basisEvalMatrix h S_ω n d ω)ᵀ.mulVec
          (exposureVec X S_ω n ω)))
        ((dropOneWeightMatrix h S_ω n d j ω).mulVec
          ((n : ℝ)⁻¹ • ((basisEvalMatrix h S_ω n d ω)ᵀ.mulVec (noiseVec ε n ω)))) =
        ∑ i : Fin n, w i * ε i ω := by
      rw [hxhat_eq, hA_eq, hHd_eq]
      dsimp only [Hd, S_det, w]
      simp only [dotProduct, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply,
        basisEvalMatrix_apply, noiseVec_apply]
      have hLHS :
          (∑ u : Fin d, xhat_det u *
            ∑ v : Fin d, A_det u v * ((n : ℝ)⁻¹ * ∑ i : Fin n, h v (s i) * ε i ω)) =
          ∑ i : Fin n, ∑ u : Fin d, ∑ v : Fin d,
            xhat_det u * (A_det u v * ((n : ℝ)⁻¹ * (h v (s i) * ε i ω))) := by
        simp_rw [Finset.mul_sum,
          Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))
            (t := (Finset.univ : Finset (Fin n)))]
      have hRHS :
          (∑ i : Fin n, ((n : ℝ)⁻¹ *
            ∑ u : Fin d, xhat_det u * ∑ v : Fin d, A_det u v * h v (s i)) * ε i ω) =
          ∑ i : Fin n, ∑ u : Fin d, ∑ v : Fin d,
            (n : ℝ)⁻¹ * (xhat_det u * (A_det u v * h v (s i))) * ε i ω := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [hLHS, hRHS]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    rw [hnum_E, hxhat_eq, hA_eq]
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin n, w i * ε i ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hε_int i).const_mul (w i)
  have hdiv_int : Integrable (fun ω ↦ (∑ i : Fin n, w i * ε i ω) / denom) P :=
    hsum_int.div_const denom
  have hint : Integrable (dropOneCandidateEst β X U h S_ω ε d j n) P := by
    rw [hpt]; exact (integrable_const β).add hdiv_int
  refine ⟨hint, ?_⟩
  rw [hpt, integral_add (integrable_const β) hdiv_int, integral_const, probReal_univ, one_smul,
    integral_div, integral_finsetSum Finset.univ fun i _ ↦ (hε_int i).const_mul (w i)]
  have hzero : (∑ i : Fin n, ∫ ω, w i * ε i ω ∂P) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hε_mean i, mul_zero]
  rw [hzero, zero_div, add_zero]

private def extendFin {E : Type*} (n : ℕ) (hn : 1 ≤ n) (v : Fin n → E) (i : ℕ) : E :=
  v ⟨i % n, Nat.mod_lt i hn⟩

/-- Unconditional finite-sample unbiasedness `𝔼[β̂_{-j,n}] = β` under finite confounder basis
support `λ_d = 1`, `j ∈ O_X`, almost-sure nonsingularity of `H_dᵀ H_d`, `H_{-j,d}ᵀ H_{-j,d}`,
and `X_{n,d}ᵀ (I_n - P_{-j,d}) X_{n,d}`, and integrability of `dropOneCandidateEst`. -/
theorem integral_dropOneCandidateEst_of_integrable {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {h : ℕ → α → ℝ} (hh_meas : ∀ k, Measurable (h k))
    {X U : α → ℝ} (hX_meas : Measurable X) (hU_meas : Measurable U)
    {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_int : Integrable (ε 0) P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {d : ℕ} {j : Fin d} {n : ℕ} (hn : 1 ≤ n)
    (hlam : finiteSupportIndicator μ h U d = 1)
    (hj : j ∈ unconfoundedIndices μ h X U d)
    (hs_Hd : ∀ᵐ ω ∂P, IsUnit ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))
    (hs_Hmj : ∀ᵐ ω ∂P,
      IsUnit ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω))
    (hs_denom : ∀ᵐ ω ∂P, dotProduct (projExposureVec X h S n d ω)
      (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h S n d j ω) *ᵥ
        projExposureVec X h S n d ω) ≠ 0)
    (hint : Integrable (dropOneCandidateEst β X U h S ε d j n) P) :
    ∫ ω, dropOneCandidateEst β X U h S ε d j n ω ∂P = β := by
  let ν : Measure ℝ := P.map (ε 0)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hε_meas 0).aemeasurable).mpr ‹_›
  let μ_S : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ μ)
  let μ_ε : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ ν)
  let φ : Ω → (Fin n → α) × (Fin n → ℝ) := fun ω ↦ (fun i : Fin n ↦ S i ω, fun i : Fin n ↦ ε i ω)
  have hφ_meas : Measurable φ :=
    (measurable_pi_iff.mpr fun (i : Fin n) ↦ hS.measurable i).prodMk
      (measurable_pi_iff.mpr fun (i : Fin n) ↦ hε_meas i)
  have hmap_prod : P.map φ = μ_S.prod μ_ε :=
    map_fin_loc_noise_eq_prod_pi hS hε_indep hε_meas hε_ident hSε n
  let S_prod : ℕ → (Fin n → α) × (Fin n → ℝ) → α := fun i p ↦ extendFin n hn p.1 i
  let ε_prod : ℕ → (Fin n → α) × (Fin n → ℝ) → ℝ := fun i p ↦ extendFin n hn p.2 i
  let F : (Fin n → α) × (Fin n → ℝ) → ℝ := dropOneCandidateEst β X U h S_prod ε_prod d j n
  have hF_meas : Measurable F := measurable_dropOneCandidateEst hX_meas hU_meas hh_meas
    (fun i ↦ (measurable_pi_apply _).comp measurable_fst)
    (fun i ↦ (measurable_pi_apply _).comp measurable_snd) β d j n
  have hF_comp : F ∘ φ = dropOneCandidateEst β X U h S ε d j n := by
    ext ω
    have hS_eq : ∀ i : Fin n, S_prod i (φ ω) = S i ω := fun i ↦ by
      simp [S_prod, extendFin, φ, Nat.mod_eq_of_lt i.2]
    have hε_eq : ∀ i : Fin n, ε_prod i (φ ω) = ε i ω := fun i ↦ by
      simp [ε_prod, extendFin, φ, Nat.mod_eq_of_lt i.2]
    simp only [Function.comp_def, F, dropOneCandidateEst_def, projExposureVec_def,
      projOutcomeVec_def, basisProjMatrix_def, dropOneProjMatrix_def, colProjMatrix_def]
    have hHd : basisEvalMatrix h S_prod n d (φ ω) = basisEvalMatrix h S n d ω := by
      ext i u; simp [hS_eq i]
    have hHmj : dropOneBasisMatrix h S_prod n d j (φ ω) = dropOneBasisMatrix h S n d j ω := by
      ext i u; simp [hS_eq i]
    have hX_vec : exposureVec X S_prod n (φ ω) = exposureVec X S n ω := by
      ext i; simp [hS_eq i]
    have hY_vec : outcomeVec β X U S_prod ε_prod n (φ ω) = outcomeVec β X U S ε n ω := by
      ext i; simp [hS_eq i, hε_eq i]
    rw [hHd, hHmj, hX_vec, hY_vec]
  have hF_int : Integrable F (μ_S.prod μ_ε) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hF_meas.aestronglyMeasurable hφ_meas.aemeasurable).mpr
      (by rwa [hF_comp])
  have hint_eq : ∫ ω, dropOneCandidateEst β X U h S ε d j n ω ∂P = ∫ p, F p ∂(μ_S.prod μ_ε) := by
    rw [← hmap_prod, integral_map hφ_meas.aemeasurable hF_meas.aestronglyMeasurable]
    exact congrArg (fun g ↦ ∫ ω, g ω ∂P) hF_comp.symm
  rw [hint_eq, integral_prod F hF_int]
  have hS_map : P.map (fun ω (i : Fin n) ↦ S i ω) = μ_S := by
    have hcomp : (fun ω (i : Fin n) ↦ S i ω) = Prod.fst ∘ φ := rfl
    rw [hcomp, ← Measure.map_map measurable_fst hφ_meas, hmap_prod, Measure.map_fst_prod,
      measure_univ, one_smul]
  let S_det_x : (Fin n → α) → ℕ → Unit → α := fun x i _ ↦ extendFin n hn x i
  let P_loc : (Fin n → α) → Prop := fun x ↦
    IsUnit ((basisEvalMatrix h (S_det_x x) n d ())ᵀ * basisEvalMatrix h (S_det_x x) n d ()) ∧
      IsUnit ((dropOneBasisMatrix h (S_det_x x) n d j ())ᵀ *
        dropOneBasisMatrix h (S_det_x x) n d j ()) ∧
      dotProduct (projExposureVec X h (S_det_x x) n d ())
        (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h (S_det_x x) n d j ()) *ᵥ
          projExposureVec X h (S_det_x x) n d ()) ≠ 0
  have hS_x_meas : ∀ i : ℕ, Measurable fun x : Fin n → α ↦ S_det_x x i () :=
    fun i ↦ measurable_pi_apply _
  have hP_loc_meas : MeasurableSet {x : Fin n → α | P_loc x} := by
    have hHd_x : ∀ (i : Fin n) (u : Fin d), Measurable fun x : Fin n → α ↦
        basisEvalMatrix h (S_det_x x) n d () i u := fun i u ↦ by
      simp only [basisEvalMatrix_apply]; exact (hh_meas u).comp (hS_x_meas i)
    have hHmj_x : ∀ (i : Fin n) (u : {u : Fin d // u ≠ j}), Measurable fun x : Fin n → α ↦
        dropOneBasisMatrix h (S_det_x x) n d j () i u := fun i u ↦ by
      simp only [dropOneBasisMatrix_apply]; exact (hh_meas u.1).comp (hS_x_meas i)
    have h1_meas : MeasurableSet {x : Fin n → α | IsUnit ((basisEvalMatrix h (S_det_x x) n d ())ᵀ *
        basisEvalMatrix h (S_det_x x) n d ())} := by
      have hdet := measurable_det_comp
        (M := fun x : Fin n → α ↦
          (basisEvalMatrix h (S_det_x x) n d ())ᵀ * basisEvalMatrix h (S_det_x x) n d ())
        fun u v : Fin d ↦ by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          exact Finset.measurable_sum Finset.univ fun i _ ↦ (hHd_x i u).mul (hHd_x i v)
      have heq : {x : Fin n → α | IsUnit ((basisEvalMatrix h (S_det_x x) n d ())ᵀ *
          basisEvalMatrix h (S_det_x x) n d ())} =
          (fun x ↦ ((basisEvalMatrix h (S_det_x x) n d ())ᵀ *
            basisEvalMatrix h (S_det_x x) n d ()).det) ⁻¹' {0}ᶜ := by
        ext x; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rw [heq]; exact hdet (measurableSet_singleton 0).compl
    have h2_meas : MeasurableSet {x : Fin n → α |
        IsUnit ((dropOneBasisMatrix h (S_det_x x) n d j ())ᵀ *
          dropOneBasisMatrix h (S_det_x x) n d j ())} := by
      have hdet := measurable_det_comp
        (M := fun x : Fin n → α ↦ (dropOneBasisMatrix h (S_det_x x) n d j ())ᵀ *
          dropOneBasisMatrix h (S_det_x x) n d j ())
        fun u v : {u : Fin d // u ≠ j} ↦ by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          exact Finset.measurable_sum Finset.univ fun i _ ↦ (hHmj_x i u).mul (hHmj_x i v)
      have heq : {x : Fin n → α |
          IsUnit ((dropOneBasisMatrix h (S_det_x x) n d j ())ᵀ *
            dropOneBasisMatrix h (S_det_x x) n d j ())} =
          (fun x ↦ ((dropOneBasisMatrix h (S_det_x x) n d j ())ᵀ *
            dropOneBasisMatrix h (S_det_x x) n d j ()).det) ⁻¹' {0}ᶜ := by
        ext x; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rw [heq]; exact hdet (measurableSet_singleton 0).compl
    have h3_meas : MeasurableSet {x : Fin n → α |
        dotProduct (projExposureVec X h (S_det_x x) n d ())
          (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h (S_det_x x) n d j ()) *ᵥ
            projExposureVec X h (S_det_x x) n d ()) ≠ 0} := by
      have heq : (fun x : Fin n → α ↦ dotProduct (projExposureVec X h (S_det_x x) n d ())
          (((1 : Matrix (Fin n) (Fin n) ℝ) - dropOneProjMatrix h (S_det_x x) n d j ()) *ᵥ
            projExposureVec X h (S_det_x x) n d ())) =
          fun x ↦ dotProduct (projExposureVec X h (fun i x' ↦ S_det_x x' i ()) n d x)
            (((1 : Matrix (Fin n) (Fin n) ℝ) -
              dropOneProjMatrix h (fun i x' ↦ S_det_x x' i ()) n d j x).mulVec
              (projExposureVec X h (fun i x' ↦ S_det_x x' i ()) n d x)) := by
        ext x
        have hHd_r : basisEvalMatrix h (S_det_x x) n d () =
            basisEvalMatrix h (fun i x' ↦ S_det_x x' i ()) n d x := by
          ext i u; simp [basisEvalMatrix_apply]
        have hHmj_r : dropOneBasisMatrix h (S_det_x x) n d j () =
            dropOneBasisMatrix h (fun i x' ↦ S_det_x x' i ()) n d j x := by
          ext i u; simp [dropOneBasisMatrix_apply]
        have hX_r : exposureVec X (S_det_x x) n () =
            exposureVec X (fun i x' ↦ S_det_x x' i ()) n x := by
          ext i; simp [exposureVec_apply]
        simp only [projExposureVec_def, basisProjMatrix_def, dropOneProjMatrix_def,
          hHd_r, hHmj_r, hX_r]
      have hm := measurable_dropOne_denom hX_meas hh_meas (fun i ↦ hS_x_meas i) n d j
      rw [← heq] at hm
      exact hm (measurableSet_singleton 0).compl
    exact h1_meas.inter (h2_meas.inter h3_meas)
  have hP_loc_ae : ∀ᵐ x ∂μ_S, P_loc x := by
    rw [← hS_map, ae_map_iff (measurable_pi_iff.mpr fun (i : Fin n) ↦ hS.measurable i).aemeasurable
      hP_loc_meas]
    filter_upwards [hs_Hd, hs_Hmj, hs_denom] with ω hHd_ω hHmj_ω hdenom_ω
    have hS_eq : ∀ i : Fin n, S_det_x (fun k : Fin n ↦ S k ω) i () = S i ω := fun i ↦ by
      simp [S_det_x, extendFin, Nat.mod_eq_of_lt i.2]
    have hHd_eq : basisEvalMatrix h (S_det_x (fun k ↦ S k ω)) n d () =
        basisEvalMatrix h S n d ω := by ext i u; simp [hS_eq i]
    have hHmj_eq : dropOneBasisMatrix h (S_det_x (fun k ↦ S k ω)) n d j () =
        dropOneBasisMatrix h S n d j ω := by ext i u; simp [hS_eq i]
    have hPmj_eq : dropOneProjMatrix h (S_det_x (fun k ↦ S k ω)) n d j () =
        dropOneProjMatrix h S n d j ω := by simp only [dropOneProjMatrix_def, hHmj_eq]
    have hXnd_eq : projExposureVec X h (S_det_x (fun k ↦ S k ω)) n d () =
        projExposureVec X h S n d ω := by
      simp only [projExposureVec_def, basisProjMatrix_def, hHd_eq]
      congr 1; ext i; simp [hS_eq i]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hHd_eq] using hHd_ω
    · simpa only [hHmj_eq] using hHmj_ω
    · simpa only [hXnd_eq, hPmj_eq] using hdenom_ω
  have htail_ae_μS : ∀ᵐ x ∂μ_S, ∀ i : Fin n, basisTail μ h U d (x i) = 0 :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae_eq_comp
        (finiteSupportIndicator_eq_one_iff.mp hlam)
  have hν_int : Integrable (id : ℝ → ℝ) ν :=
    (integrable_map_measure aestronglyMeasurable_id (hε_meas 0).aemeasurable).mpr
      (by simpa using hε_int)
  have hε_pi_int : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ ↦ y i) μ_ε := fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ ν) i).integrable_comp_of_integrable hν_int
  have hε_pi_mean : ∀ i : Fin n, ∫ y : Fin n → ℝ, y i ∂μ_ε = 0 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
    have h1 : ∫ y : Fin n → ℝ, y i ∂μ_ε = ∫ t : ℝ, t ∂ν := by
      have hm := integral_map hmp.measurable.aemeasurable
        (aestronglyMeasurable_id (μ := μ_ε.map (Function.eval i)))
      rw [hmp.map_eq] at hm
      exact hm.symm
    have h2 : ∫ t : ℝ, t ∂ν = ∫ ω, ε 0 ω ∂P :=
      integral_map (hε_meas 0).aemeasurable (aestronglyMeasurable_id (μ := P.map (ε 0)))
    rw [h1, h2, hε_mean]
  have hinner_ae : (fun x : Fin n → α ↦ ∫ y : Fin n → ℝ, F (x, y) ∂μ_ε) =ᵐ[μ_S] fun _ ↦ β := by
    filter_upwards [hP_loc_ae, htail_ae_μS] with x ⟨hHd_x, hHmj_x, hdenom_x⟩ htail_x
    have hU_j : basisCoeff μ h U j = 0 := (mem_unconfoundedIndices_iff.mp hj).2
    have htail_ext : ∀ i : Fin n, basisTail μ h U d (extendFin n hn x i) = 0 := fun i ↦ by
      simpa only [extendFin, Nat.mod_eq_of_lt i.2] using htail_x i
    have hε_ext_int : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ ↦ extendFin n hn y i) μ_ε :=
      fun i ↦ by simpa only [extendFin, Nat.mod_eq_of_lt i.2] using hε_pi_int i
    have hε_ext_mean : ∀ i : Fin n, ∫ y : Fin n → ℝ, extendFin n hn y i ∂μ_ε = 0 :=
      fun i ↦ by simpa only [extendFin, Nat.mod_eq_of_lt i.2] using hε_pi_mean i
    have hfixed := integral_dropOneCandidateEst_fixed_locations (μ := μ) β X U h
      (extendFin n hn x) (ε := fun i y ↦ extendFin n hn y i) hn d j hU_j htail_ext
      hHd_x hHmj_x hdenom_x hε_ext_int hε_ext_mean
    have hF_xy : (fun y : Fin n → ℝ ↦ F (x, y)) =
        dropOneCandidateEst β X U h (fun i _ ↦ extendFin n hn x i)
          (fun i y ↦ extendFin n hn y i) d j n := by
      ext y
      simp only [F, dropOneCandidateEst_def, projExposureVec_def, projOutcomeVec_def,
        basisProjMatrix_def, dropOneProjMatrix_def, colProjMatrix_def]
      have hHd_r : basisEvalMatrix h S_prod n d (x, y) =
          basisEvalMatrix h (fun i _ ↦ extendFin n hn x i) n d y := by
        ext i u; simp [basisEvalMatrix_apply, S_prod]
      have hHmj_r : dropOneBasisMatrix h S_prod n d j (x, y) =
          dropOneBasisMatrix h (fun i _ ↦ extendFin n hn x i) n d j y := by
        ext i u; simp [dropOneBasisMatrix_apply, S_prod]
      have hX_r : exposureVec X S_prod n (x, y) =
          exposureVec X (fun i _ ↦ extendFin n hn x i) n y := by
        ext i; simp [exposureVec_apply, S_prod]
      have hY_r : outcomeVec β X U S_prod ε_prod n (x, y) =
          outcomeVec β X U (fun i _ ↦ extendFin n hn x i)
            (fun i y ↦ extendFin n hn y i) n y := by
        ext i; simp [outcomeVec_apply, S_prod, ε_prod]
      rw [hHd_r, hHmj_r, hX_r, hY_r]
    rw [hF_xy, hfixed.2]
  rw [integral_congr_ae hinner_ae, integral_const, probReal_univ, one_smul]

end FiniteSampleUnbiasedness

end Papers.arxiv_2510_22464
