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

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2510_22464.DropOneMatrix

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Probability Limit and Spectral-Norm Tightness of the Drop-One Weight Matrix

Strong-law and in-probability limits of sample Gram and cross-Gram matrices for `IsSpatialL4Basis`,
almost-sure invertibility of sample basis Gram matrices, probability convergence of
`dropOneWeightMatrix` to `dropOneLimitMatrix`, and `O_P(1)` spectral-norm rate for
`√n • (dropOneWeightMatrix - dropOneLimitMatrix)`.

## Main declarations

* `Papers.arxiv_2510_22464.dropOneCrossLimitMatrix`: cross-basis limit matrix `R_{j,d}` with
  identity `R_{j,d}ᵀ * R_{j,d} = 1 - dropOneLimitMatrix d j`.
* `Papers.arxiv_2510_22464.ae_tendsto_gram_basisEvalMatrix`,
  `Papers.arxiv_2510_22464.ae_tendsto_gram_dropOneBasisMatrix`,
  `Papers.arxiv_2510_22464.ae_tendsto_crossGram_dropOneBasisMatrix`: almost-sure Gram and
  cross-Gram convergence.
* `Papers.arxiv_2510_22464.ae_eventually_isUnit_gram_basisMatrices`: almost-sure eventual
  nonsingularity of `H_dᵀ * H_d` and `H_{-j,d}ᵀ * H_{-j,d}`.
* `Papers.arxiv_2510_22464.ae_tendsto_dropOneWeightMatrix`,
  `Papers.arxiv_2510_22464.tendstoInMeasure_dropOneWeightMatrix`: almost-sure and
  in-probability convergence `dropOneWeightMatrix → dropOneLimitMatrix`.
* `Papers.arxiv_2510_22464.isBigOInProbability_sqrt_dropOneWeightMatrix_sub`: `O_P(1)`
  spectral-norm tightness of `√n • (dropOneWeightMatrix - dropOneLimitMatrix)`.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{lem:A-lim}` (Lemma 7, Section S4.3),
  `\label{eq:drop-inner-drop}`: `dropOneCrossLimitMatrix`,
  `dropOneCrossLimitMatrix_transpose_mul_self`, `ae_tendsto_gram_basisEvalMatrix`,
  `ae_tendsto_gram_dropOneBasisMatrix`, `ae_tendsto_crossGram_dropOneBasisMatrix`,
  `ae_eventually_isUnit_gram_basisMatrices`, `ae_tendsto_dropOneWeightMatrix`,
  `tendstoInMeasure_dropOneWeightMatrix`, `isBigOInProbability_sqrt_dropOneWeightMatrix_sub`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.L2Operator Ring

section DropOneWeightAsymptotics

/-- Cross-basis limit matrix `R_{j,d}` of `(n : ℝ)⁻¹ • (H_{-j,d}ᵀ * H_d)` selecting all coordinates
`u ≠ j` in `Fin d`. -/
def dropOneCrossLimitMatrix (d : ℕ) (j : Fin d) :
    Matrix {u : Fin d // u ≠ j} (Fin d) ℝ :=
  Matrix.of fun u v ↦ if u.1 = v then 1 else 0

/-- Unfolding identity for `dropOneCrossLimitMatrix`. -/
theorem dropOneCrossLimitMatrix_def (d : ℕ) (j : Fin d) :
    dropOneCrossLimitMatrix d j =
      Matrix.of fun (u : {u : Fin d // u ≠ j}) (v : Fin d) ↦ if u.1 = v then 1 else 0 := by rfl

@[simp, grind =]
theorem dropOneCrossLimitMatrix_apply (d : ℕ) (j : Fin d) (u : {u : Fin d // u ≠ j})
    (v : Fin d) :
    dropOneCrossLimitMatrix d j u v = if u.1 = v then 1 else 0 := by rfl

/-- Gram identity `R_{j,d}ᵀ * R_{j,d} = 1 - dropOneLimitMatrix d j` with `1` on all diagonal
entries except `0` at `(j, j)`. -/
theorem dropOneCrossLimitMatrix_transpose_mul_self (d : ℕ) (j : Fin d) :
    (dropOneCrossLimitMatrix d j)ᵀ * dropOneCrossLimitMatrix d j =
      (1 : Matrix (Fin d) (Fin d) ℝ) - dropOneLimitMatrix d j := by
  ext a b
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, dropOneLimitMatrix_apply]
  by_cases hab : a = b
  · subst hab
    by_cases haj : a = j
    · subst haj
      simp only [and_self, ↓reduceIte, sub_self]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      simp [u.2]
    · simp only [true_and, haj, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_single ⟨a, haj⟩]
      · simp
      · intro u _ hua
        have hval : u.1 ≠ a := fun h ↦ hua (Subtype.ext h)
        simp [hval]
      · intro ha; exact absurd (Finset.mem_univ _) ha
  · simp only [hab, false_and, ↓reduceIte, sub_zero]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hua : u.1 = a
    · simp [hua, hab]
    · simp [hua]

private lemma tendsto_matrix_l2_of_entrywise {ι κ β : Type*} {l : Filter β}
    {F : β → Matrix ι κ ℝ} {M : Matrix ι κ ℝ}
    (h : ∀ u v, Tendsto (fun b ↦ F b u v) l (𝓝 (M u v))) :
    Tendsto F l (𝓝 M) :=
  tendsto_pi_nhds.mpr fun u ↦ tendsto_pi_nhds.mpr fun v ↦ h u v

private lemma ae_tendsto_basis_product_mean {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    (u v : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, h u (S l ω) * h v (S l ω))
      atTop (𝓝 (if u = v then (1 : ℝ) else 0)) := by
  let φ : α → ℝ := fun s ↦ h u s * h v s
  have hφ_meas : Measurable φ := (hb.measurable u).mul (hb.measurable v)
  have hφ_L2 : MemLp φ 2 μ := memLp_two_mul_of_memLp_four (hb.memLp_four u) (hb.memLp_four v)
  have hY_iid : IsIIDSample (fun l ω ↦ φ (S l ω)) (Measure.map φ μ) P :=
    hS.comp_measurable hφ_meas
  have hS0 : MeasurePreserving (S 0) P μ := ⟨hS.measurable 0, hS.map_eq 0⟩
  have hY0_L2 : MemLp (fun ω ↦ φ (S 0 ω)) 2 P := hφ_L2.comp_measurePreserving hS0
  have hY0_int : Integrable (fun ω ↦ φ (S 0 ω)) P := hY0_L2.integrable one_le_two
  have hY0_mean : ∫ ω, φ (S 0 ω) ∂P = if u = v then 1 else 0 := by
    have h1 := integral_map (hS.measurable 0).aemeasurable
      (hφ_meas.aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    rw [← h1, hb.integral_mul u v]
  have hslln := ProbabilityTheory.strong_law_ae (fun l ω ↦ φ (S l ω)) hY0_int
    (fun l₁ l₂ hne ↦ hY_iid.iIndepFun.indepFun hne) (fun l ↦ hY_iid.identDistrib l 0)
  rw [hY0_mean] at hslln
  simpa [φ, smul_eq_mul] using hslln

/-- Almost-sure convergence `(n : ℝ)⁻¹ • (H_dᵀ * H_d) → 1` of the `d × d` basis Gram matrix. -/
theorem ae_tendsto_gram_basisEvalMatrix {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    (d : ℕ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))
      atTop (𝓝 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hentry : ∀ u v : Fin d, ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ •
        ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω)) u v)
      atTop (𝓝 ((1 : Matrix (Fin d) (Fin d) ℝ) u v)) := fun u v ↦ by
    filter_upwards [ae_tendsto_basis_product_mean hb hS u.1 v.1] with ω hω
    have heq : (if (u.1 : ℕ) = v.1 then (1 : ℝ) else 0) =
        (1 : Matrix (Fin d) (Fin d) ℝ) u v := by
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [← heq]
    refine hω.congr fun n ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, basisEvalMatrix_apply]
    congr 1
    symm
    exact Fin.sum_univ_eq_sum_range (fun l ↦ h u.1 (S l ω) * h v.1 (S l ω)) n
  filter_upwards [ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ hentry u v] with ω hω
  exact tendsto_matrix_l2_of_entrywise hω

/-- Almost-sure convergence `(n : ℝ)⁻¹ • (H_{-j,d}ᵀ * H_{-j,d}) → 1` of the drop-one Gram
matrix. -/
theorem ae_tendsto_gram_dropOneBasisMatrix {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    (d : ℕ) (j : Fin d) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω))
      atTop (𝓝 (1 : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ)) := by
  have hentry : ∀ u v : {u : Fin d // u ≠ j}, ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω)) u v)
      atTop (𝓝 ((1 : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ) u v)) := fun u v ↦ by
    filter_upwards [ae_tendsto_basis_product_mean hb hS u.1.1 v.1.1] with ω hω
    have heq : (if (u.1.1 : ℕ) = v.1.1 then (1 : ℝ) else 0) =
        (1 : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ) u v := by
      simp [Matrix.one_apply, Subtype.ext_iff, Fin.ext_iff]
    rw [← heq]
    refine hω.congr fun n ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, dropOneBasisMatrix_apply]
    congr 1
    symm
    exact Fin.sum_univ_eq_sum_range (fun l ↦ h u.1.1 (S l ω) * h v.1.1 (S l ω)) n
  filter_upwards [ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ hentry u v] with ω hω
  exact tendsto_matrix_l2_of_entrywise hω

/-- Almost-sure convergence `(n : ℝ)⁻¹ • (H_{-j,d}ᵀ * H_d) → dropOneCrossLimitMatrix d j` of the
cross-basis Gram matrix. -/
theorem ae_tendsto_crossGram_dropOneBasisMatrix {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    (d : ℕ) (j : Fin d) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω))
      atTop (𝓝 (dropOneCrossLimitMatrix d j)) := by
  have hentry : ∀ (u : {u : Fin d // u ≠ j}) (v : Fin d), ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω)) u v)
      atTop (𝓝 (dropOneCrossLimitMatrix d j u v)) := fun u v ↦ by
    filter_upwards [ae_tendsto_basis_product_mean hb hS u.1.1 v.1] with ω hω
    have heq : (if (u.1.1 : ℕ) = v.1 then (1 : ℝ) else 0) =
        dropOneCrossLimitMatrix d j u v := by
      simp [dropOneCrossLimitMatrix_apply, Fin.ext_iff]
    rw [← heq]
    refine hω.congr fun n ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, dropOneBasisMatrix_apply, basisEvalMatrix_apply]
    congr 1
    symm
    exact Fin.sum_univ_eq_sum_range (fun l ↦ h u.1.1 (S l ω) * h v.1 (S l ω)) n
  filter_upwards [ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ hentry u v] with ω hω
  exact tendsto_matrix_l2_of_entrywise hω

/-- Almost surely, for all sufficiently large `n`, both `H_dᵀ * H_d` and `H_{-j,d}ᵀ * H_{-j,d}`
are invertible matrices. -/
theorem ae_eventually_isUnit_gram_basisMatrices {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    (d : ℕ) (j : Fin d) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsUnit ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω) ∧
        IsUnit ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω) := by
  have _ : CompleteSpace (Matrix (Fin d) (Fin d) ℝ) := FiniteDimensional.completeSpace ℝ _
  have _ : HasSummableGeomSeries (Matrix (Fin d) (Fin d) ℝ) := inferInstance
  have _ : CompleteSpace (Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ) :=
    FiniteDimensional.completeSpace ℝ _
  have _ : HasSummableGeomSeries (Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ) :=
    inferInstance
  have hopen1 : {M : Matrix (Fin d) (Fin d) ℝ | IsUnit M} ∈ 𝓝 (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Units.nhds 1
  have hopen2 : {M : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ | IsUnit M} ∈
      𝓝 (1 : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ) :=
    Units.nhds 1
  filter_upwards [ae_tendsto_gram_basisEvalMatrix hb hS d,
    ae_tendsto_gram_dropOneBasisMatrix hb hS d j] with ω hM hD
  filter_upwards [hM.eventually hopen1, hD.eventually hopen2, eventually_ge_atTop 1]
    with n hnM hnD hn1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : IsUnit ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω) := by
    have hsm : (n : ℝ) • ((n : ℝ)⁻¹ •
        ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω)) =
        (basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω := by
      simp [smul_smul, mul_inv_cancel₀ hn0]
    rw [← hsm]
    have hdet : IsUnit ((n : ℝ) • ((n : ℝ)⁻¹ •
        ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))).det := by
      rw [Matrix.det_smul]
      exact ((isUnit_iff_ne_zero.mpr hn0).pow _).mul
        (((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))
          |>.isUnit_iff_isUnit_det.mp hnM)
    exact ((n : ℝ) • ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω)))
      |>.isUnit_iff_isUnit_det.mpr hdet
  have h2 : IsUnit ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω) := by
    have hsm : (n : ℝ) • ((n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω)) =
        (dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω := by
      simp [smul_smul, mul_inv_cancel₀ hn0]
    rw [← hsm]
    have hdet : IsUnit ((n : ℝ) • ((n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω))).det := by
      rw [Matrix.det_smul]
      exact ((isUnit_iff_ne_zero.mpr hn0).pow _).mul
        (((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω))
          |>.isUnit_iff_isUnit_det.mp hnD)
    exact ((n : ℝ) • ((n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω)))
      |>.isUnit_iff_isUnit_det.mpr hdet
  exact ⟨h1, h2⟩

private lemma tendsto_nonsing_inv_one {κ : Type*} [Fintype κ] [DecidableEq κ] {β : Type*}
    {l : Filter β} {F : β → Matrix κ κ ℝ} (hF : Tendsto F l (𝓝 (1 : Matrix κ κ ℝ))) :
    Tendsto (fun b ↦ (F b)⁻¹) l (𝓝 (1 : Matrix κ κ ℝ)) := by
  have _ : CompleteSpace (Matrix κ κ ℝ) := FiniteDimensional.completeSpace ℝ (Matrix κ κ ℝ)
  have _ : HasSummableGeomSeries (Matrix κ κ ℝ) := inferInstance
  have hcont := NormedRing.inverse_continuousAt (1 : (Matrix κ κ ℝ)ˣ)
  have ht := hcont.tendsto.comp hF
  have h1 : Ring.inverse ((1 : (Matrix κ κ ℝ)ˣ) : Matrix κ κ ℝ) = (1 : Matrix κ κ ℝ) := by
    rw [Units.val_one, Ring.inverse_one]
  rw [h1] at ht
  exact ht.congr fun b ↦ (Matrix.nonsing_inv_eq_ringInverse (F b)).symm

private lemma continuous_transpose_l2 {ι κ : Type*} :
    Continuous (fun M : Matrix ι κ ℝ ↦ Mᵀ) :=
  continuous_pi fun j ↦ continuous_pi fun i ↦ continuous_apply_apply i j

private lemma continuous_matrix_mul_l2 {ι κ τ : Type*} [Fintype κ] :
    Continuous (fun p : Matrix ι κ ℝ × Matrix κ τ ℝ ↦ p.1 * p.2) := by
  refine continuous_pi fun u ↦ continuous_pi fun v ↦ ?_
  simp_rw [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ ↦
    ((continuous_apply_apply u k).comp continuous_fst).mul
      ((continuous_apply_apply k v).comp continuous_snd)

/-- Almost-sure convergence `dropOneWeightMatrix h S n d j ω → dropOneLimitMatrix d j` as
`n → ∞`. -/
theorem ae_tendsto_dropOneWeightMatrix {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    (d : ℕ) (j : Fin d) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ dropOneWeightMatrix h S n d j ω)
      atTop (𝓝 (dropOneLimitMatrix d j)) := by
  let I_drop : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ := 1
  filter_upwards [ae_tendsto_gram_basisEvalMatrix hb hS d,
    ae_tendsto_gram_dropOneBasisMatrix hb hS d j,
    ae_tendsto_crossGram_dropOneBasisMatrix hb hS d j] with ω hM hD hC
  have hMinv : Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))⁻¹)
      atTop (𝓝 (1 : Matrix (Fin d) (Fin d) ℝ)) := tendsto_nonsing_inv_one hM
  have hDinv : Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω))⁻¹)
      atTop (𝓝 I_drop) := tendsto_nonsing_inv_one hD
  have hCT : Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω))ᵀ)
      atTop (𝓝 (dropOneCrossLimitMatrix d j)ᵀ) :=
    continuous_transpose_l2.continuousAt.tendsto.comp hC
  have hCT_Dinv : Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω))ᵀ *
        ((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω))⁻¹)
      atTop (𝓝 ((dropOneCrossLimitMatrix d j)ᵀ * I_drop)) :=
    continuous_matrix_mul_l2.continuousAt.tendsto.comp (hCT.prodMk_nhds hDinv)
  have hquad : Tendsto
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω))ᵀ *
        ((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω))⁻¹ *
        ((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω)))
      atTop (𝓝 (((dropOneCrossLimitMatrix d j)ᵀ * I_drop) * dropOneCrossLimitMatrix d j)) :=
    continuous_matrix_mul_l2.continuousAt.tendsto.comp (hCT_Dinv.prodMk_nhds hC)
  have hmid := hM.sub hquad
  have hlim_eq : (1 : Matrix (Fin d) (Fin d) ℝ) *
      ((1 : Matrix (Fin d) (Fin d) ℝ) -
        ((dropOneCrossLimitMatrix d j)ᵀ * I_drop) * dropOneCrossLimitMatrix d j) * 1 =
      dropOneLimitMatrix d j := by
    simp only [I_drop, Matrix.mul_one, Matrix.one_mul,
      dropOneCrossLimitMatrix_transpose_mul_self, sub_sub_cancel]
  have hall := (hMinv.mul hmid).mul hMinv
  rw [hlim_eq] at hall
  exact hall.congr fun n ↦ (dropOneWeightMatrix_def h S n d j ω).symm

private lemma measurable_dropOneWeightMatrix_entry {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω]
    {h : ℕ → α → ℝ} (hh : ∀ k, Measurable (h k)) {S : ℕ → Ω → α}
    (hS : ∀ i, Measurable (S i)) (n d : ℕ) (j u v : Fin d) :
    Measurable fun ω ↦ dropOneWeightMatrix h S n d j ω u v := by
  have hMn : ∀ a b : Fin d, Measurable fun ω ↦
      ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω)) a b := fun a b ↦ by
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      basisEvalMatrix_apply, smul_eq_mul]
    exact measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ (hh a.1 |>.comp (hS i.1)).mul (hh b.1 |>.comp (hS i.1)))
  have hDn : ∀ a b : {u : Fin d // u ≠ j}, Measurable fun ω ↦
      ((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ *
        dropOneBasisMatrix h S n d j ω)) a b := fun a b ↦ by
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dropOneBasisMatrix_apply, smul_eq_mul]
    exact measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦
        (hh a.1.1 |>.comp (hS i.1)).mul (hh b.1.1 |>.comp (hS i.1)))
  have hCn : ∀ (a : {u : Fin d // u ≠ j}) (b : Fin d), Measurable fun ω ↦
      ((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ *
        basisEvalMatrix h S n d ω)) a b := fun a b ↦ by
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dropOneBasisMatrix_apply, basisEvalMatrix_apply, smul_eq_mul]
    exact measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦
        (hh a.1.1 |>.comp (hS i.1)).mul (hh b.1 |>.comp (hS i.1)))
  have hMinv := measurable_nonsing_inv_comp hMn
  have hDinv := measurable_nonsing_inv_comp hDn
  simp only [dropOneWeightMatrix_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply]
  refine Finset.measurable_sum _ fun c _ ↦ ?_
  refine (Finset.measurable_sum _ fun e _ ↦ (hMinv u e).mul ?_).mul (hMinv c v)
  refine (hMn e c).sub (Finset.measurable_sum _ fun p _ ↦ ?_)
  exact (Finset.measurable_sum _ fun q _ ↦ (hCn q e).mul (hDinv q p)).mul (hCn p c)

/-- Convergence in probability `dropOneWeightMatrix h S n d j → dropOneLimitMatrix d j` with
respect to the spectral norm. -/
theorem tendstoInMeasure_dropOneWeightMatrix {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    (d : ℕ) (j : Fin d) :
    TendstoInMeasure P (fun n ω ↦ dropOneWeightMatrix h S n d j ω)
      atTop (fun _ ↦ dropOneLimitMatrix d j) := by
  refine tendstoInMeasure_of_tendsto_ae_of_measurable_edist (fun n ↦ ?_)
    (ae_tendsto_dropOneWeightMatrix hb hS d j)
  have hnorm_meas : Measurable fun ω ↦
      ‖dropOneWeightMatrix h S n d j ω - dropOneLimitMatrix d j‖ :=
    measurable_l2_opNorm_comp fun u v ↦
      (measurable_dropOneWeightMatrix_entry hb.measurable hS.measurable n d j u v).sub
        measurable_const
  have heq : (fun ω ↦ edist (dropOneWeightMatrix h S n d j ω) (dropOneLimitMatrix d j)) =
      fun ω ↦ ENNReal.ofReal ‖dropOneWeightMatrix h S n d j ω - dropOneLimitMatrix d j‖ := by
    ext ω
    rw [edist_dist, dist_eq_norm]
  rw [heq]
  exact hnorm_meas.ennreal_ofReal.aemeasurable

private lemma gram_eq_sample_mean_basisEvalMatrix {α Ω : Type*}
    (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (ω : Ω) :
    (n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω) =
      (n : ℝ)⁻¹ • ∑ l ∈ Finset.range n,
        Matrix.of (fun (u v : Fin d) ↦ h u (S l ω) * h v (S l ω)) := by
  ext u v
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, basisEvalMatrix_apply]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l ↦ h u.1 (S l ω) * h v.1 (S l ω)) n

private lemma gram_eq_sample_mean_dropOneBasisMatrix {α Ω : Type*}
    (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (j : Fin d) (ω : Ω) :
    (n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω) =
      (n : ℝ)⁻¹ • ∑ l ∈ Finset.range n,
        Matrix.of (fun (u v : {u : Fin d // u ≠ j}) ↦ h u.1 (S l ω) * h v.1 (S l ω)) := by
  ext u v
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, dropOneBasisMatrix_apply]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l ↦ h u.1.1 (S l ω) * h v.1.1 (S l ω)) n

private lemma crossGram_eq_sample_mean_dropOneBasisMatrix {α Ω : Type*}
    (h : ℕ → α → ℝ) (S : ℕ → Ω → α) (n d : ℕ) (j : Fin d) (ω : Ω) :
    (n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω) =
      (n : ℝ)⁻¹ • ∑ l ∈ Finset.range n,
        Matrix.of (fun (u : {u : Fin d // u ≠ j}) (v : Fin d) ↦
          h u.1 (S l ω) * h v (S l ω)) := by
  ext u v
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, dropOneBasisMatrix_apply, basisEvalMatrix_apply]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l ↦ h u.1.1 (S l ω) * h v.1 (S l ω)) n

private lemma dropOneWeightMatrix_norm_diff_bound {d : ℕ} {j : Fin d}
    (Mn : Matrix (Fin d) (Fin d) ℝ)
    (Cn : Matrix {u : Fin d // u ≠ j} (Fin d) ℝ)
    (Dn : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ)
    (hMn : IsUnit Mn) (s : ℝ) :
    ‖s • (Mn⁻¹ * (Mn - Cnᵀ * Dn⁻¹ * Cn) * Mn⁻¹ - dropOneLimitMatrix d j)‖ ≤
      ‖s • (Mn⁻¹ - 1)‖ +
        ‖Mn⁻¹‖ ^ 2 *
          (‖Cn‖ ^ 2 * ‖s • (Dn⁻¹ - 1)‖ +
            ‖s • (Cnᵀ * Cn - (dropOneCrossLimitMatrix d j)ᵀ * dropOneCrossLimitMatrix d j)‖) +
        ‖s • (Mn⁻¹ - 1)‖ * ‖(dropOneCrossLimitMatrix d j)ᵀ * dropOneCrossLimitMatrix d j‖ *
          ‖Mn⁻¹ - 1‖ +
        2 * ‖(dropOneCrossLimitMatrix d j)ᵀ * dropOneCrossLimitMatrix d j‖ *
          ‖s • (Mn⁻¹ - 1)‖ := by
  set Rstar : Matrix (Fin d) (Fin d) ℝ :=
    (dropOneCrossLimitMatrix d j)ᵀ * dropOneCrossLimitMatrix d j
  set ΔM : Matrix (Fin d) (Fin d) ℝ := Mn⁻¹ - 1
  have hdet : IsUnit Mn.det := Mn.isUnit_iff_isUnit_det.mp hMn
  have hA_eq : Mn⁻¹ * (Mn - Cnᵀ * Dn⁻¹ * Cn) * Mn⁻¹ =
      Mn⁻¹ - Mn⁻¹ * (Cnᵀ * Dn⁻¹ * Cn) * Mn⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hlim_eq : dropOneLimitMatrix d j = 1 - Rstar := by
    dsimp only [Rstar]
    rw [dropOneCrossLimitMatrix_transpose_mul_self, sub_sub_cancel]
  have hMinv_eq : Mn⁻¹ = ΔM + 1 := by simp [ΔM]
  have hdecomp : s • (Mn⁻¹ * (Mn - Cnᵀ * Dn⁻¹ * Cn) * Mn⁻¹ - dropOneLimitMatrix d j) =
      s • ΔM -
        Mn⁻¹ * (Cnᵀ * (s • (Dn⁻¹ - 1)) * Cn + s • (Cnᵀ * Cn - Rstar)) * Mn⁻¹ -
        ((s • ΔM) * Rstar * ΔM + (s • ΔM) * Rstar + Rstar * (s • ΔM)) := by
    rw [hA_eq, hlim_eq]
    have hquad_split : Cnᵀ * Dn⁻¹ * Cn - Rstar =
        Cnᵀ * (Dn⁻¹ - 1) * Cn + (Cnᵀ * Cn - Rstar) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      abel
    have hR_split : Mn⁻¹ * Rstar * Mn⁻¹ - Rstar =
        ΔM * Rstar * ΔM + ΔM * Rstar + Rstar * ΔM := by
      conv_lhs => rw [hMinv_eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      abel
    have hmain : Mn⁻¹ - Mn⁻¹ * (Cnᵀ * Dn⁻¹ * Cn) * Mn⁻¹ - (1 - Rstar) =
        ΔM - Mn⁻¹ * (Cnᵀ * (Dn⁻¹ - 1) * Cn + (Cnᵀ * Cn - Rstar)) * Mn⁻¹ -
          (ΔM * Rstar * ΔM + ΔM * Rstar + Rstar * ΔM) := by
      calc
        Mn⁻¹ - Mn⁻¹ * (Cnᵀ * Dn⁻¹ * Cn) * Mn⁻¹ - (1 - Rstar)
          = ΔM - Mn⁻¹ * (Cnᵀ * Dn⁻¹ * Cn - Rstar) * Mn⁻¹ - (Mn⁻¹ * Rstar * Mn⁻¹ - Rstar) := by
              simp only [ΔM, Matrix.mul_sub, Matrix.sub_mul]
              abel
        _ = ΔM - Mn⁻¹ * (Cnᵀ * (Dn⁻¹ - 1) * Cn + (Cnᵀ * Cn - Rstar)) * Mn⁻¹ -
              (ΔM * Rstar * ΔM + ΔM * Rstar + Rstar * ΔM) := by
              rw [hquad_split, hR_split]
    rw [hmain]
    simp only [smul_sub, smul_add, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdecomp]
  have h1 : ‖Mn⁻¹ * (Cnᵀ * (s • (Dn⁻¹ - 1)) * Cn + s • (Cnᵀ * Cn - Rstar)) * Mn⁻¹‖ ≤
      ‖Mn⁻¹‖ ^ 2 * (‖Cn‖ ^ 2 * ‖s • (Dn⁻¹ - 1)‖ + ‖s • (Cnᵀ * Cn - Rstar)‖) := by
    have hCT_norm : ‖Cnᵀ‖ = ‖Cn‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose Cn
    have hinner1 : ‖Cnᵀ * (s • (Dn⁻¹ - 1)) * Cn‖ ≤ ‖Cn‖ ^ 2 * ‖s • (Dn⁻¹ - 1)‖ := by
      calc
        ‖Cnᵀ * (s • (Dn⁻¹ - 1)) * Cn‖
          ≤ ‖Cnᵀ * (s • (Dn⁻¹ - 1))‖ * ‖Cn‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Cnᵀ‖ * ‖s • (Dn⁻¹ - 1)‖ * ‖Cn‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖Cn‖ ^ 2 * ‖s • (Dn⁻¹ - 1)‖ := by rw [hCT_norm]; ring
    calc
      ‖Mn⁻¹ * (Cnᵀ * (s • (Dn⁻¹ - 1)) * Cn + s • (Cnᵀ * Cn - Rstar)) * Mn⁻¹‖
        ≤ ‖Mn⁻¹ * (Cnᵀ * (s • (Dn⁻¹ - 1)) * Cn + s • (Cnᵀ * Cn - Rstar))‖ * ‖Mn⁻¹‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ ‖Mn⁻¹‖ * ‖Cnᵀ * (s • (Dn⁻¹ - 1)) * Cn + s • (Cnᵀ * Cn - Rstar)‖ * ‖Mn⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖Mn⁻¹‖ ^ 2 * ‖Cnᵀ * (s • (Dn⁻¹ - 1)) * Cn + s • (Cnᵀ * Cn - Rstar)‖ := by ring
      _ ≤ ‖Mn⁻¹‖ ^ 2 * (‖Cnᵀ * (s • (Dn⁻¹ - 1)) * Cn‖ + ‖s • (Cnᵀ * Cn - Rstar)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)
      _ ≤ ‖Mn⁻¹‖ ^ 2 * (‖Cn‖ ^ 2 * ‖s • (Dn⁻¹ - 1)‖ + ‖s • (Cnᵀ * Cn - Rstar)‖) := by
          gcongr
  have h2 : ‖(s • ΔM) * Rstar * ΔM + (s • ΔM) * Rstar + Rstar * (s • ΔM)‖ ≤
      ‖s • ΔM‖ * ‖Rstar‖ * ‖ΔM‖ + 2 * ‖Rstar‖ * ‖s • ΔM‖ := by
    have ha : ‖(s • ΔM) * Rstar * ΔM‖ ≤ ‖s • ΔM‖ * ‖Rstar‖ * ‖ΔM‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    have hb1 : ‖(s • ΔM) * Rstar‖ ≤ ‖s • ΔM‖ * ‖Rstar‖ := Matrix.l2_opNorm_mul _ _
    have hc1 : ‖Rstar * (s • ΔM)‖ ≤ ‖Rstar‖ * ‖s • ΔM‖ := Matrix.l2_opNorm_mul _ _
    calc
      ‖(s • ΔM) * Rstar * ΔM + (s • ΔM) * Rstar + Rstar * (s • ΔM)‖
        ≤ ‖(s • ΔM) * Rstar * ΔM + (s • ΔM) * Rstar‖ + ‖Rstar * (s • ΔM)‖ := norm_add_le _ _
      _ ≤ ‖(s • ΔM) * Rstar * ΔM‖ + ‖(s • ΔM) * Rstar‖ + ‖Rstar * (s • ΔM)‖ := by
          linarith [norm_add_le ((s • ΔM) * Rstar * ΔM) ((s • ΔM) * Rstar)]
      _ ≤ ‖s • ΔM‖ * ‖Rstar‖ * ‖ΔM‖ + 2 * ‖Rstar‖ * ‖s • ΔM‖ := by linarith
  have hsub1 := norm_sub_le (s • ΔM -
      Mn⁻¹ * (Cnᵀ * (s • (Dn⁻¹ - 1)) * Cn + s • (Cnᵀ * Cn - Rstar)) * Mn⁻¹)
    ((s • ΔM) * Rstar * ΔM + (s • ΔM) * Rstar + Rstar * (s • ΔM))
  have hsub2 := norm_sub_le (s • ΔM)
    (Mn⁻¹ * (Cnᵀ * (s • (Dn⁻¹ - 1)) * Cn + s • (Cnᵀ * Cn - Rstar)) * Mn⁻¹)
  linarith

private lemma crossGram_sq_norm_diff_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (C R : Matrix ι κ ℝ) (s : ℝ) :
    ‖s • (Cᵀ * C - Rᵀ * R)‖ ≤ (‖C‖ + ‖R‖) * ‖s • (C - R)‖ := by
  classical
  have hid_ctc : s • (Cᵀ * C - Rᵀ * R) = Cᵀ * (s • (C - R)) + (s • (C - R))ᵀ * R := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul,
      Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    abel
  have hCT1 : ‖Cᵀ‖ = ‖C‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose C
  have hCT2 : ‖(s • (C - R))ᵀ‖ = ‖s • (C - R)‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (s • (C - R))
  rw [hid_ctc]
  calc
    ‖Cᵀ * (s • (C - R)) + (s • (C - R))ᵀ * R‖
      ≤ ‖Cᵀ * (s • (C - R))‖ + ‖(s • (C - R))ᵀ * R‖ := norm_add_le _ _
    _ ≤ ‖Cᵀ‖ * ‖s • (C - R)‖ + ‖(s • (C - R))ᵀ‖ * ‖R‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = (‖C‖ + ‖R‖) * ‖s • (C - R)‖ := by rw [hCT1, hCT2]; ring

private lemma isBigOInProbability_sqrt_gram_basisEvalMatrix_inv_sub {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    (d : ℕ) :
    ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦
        ‖√(n : ℝ) • (((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ *
          basisEvalMatrix h S n d ω))⁻¹ - 1)‖)
      (fun _ ↦ 1) := by
  let Φ : α → Matrix (Fin d) (Fin d) ℝ :=
    fun s ↦ Matrix.of fun (u v : Fin d) ↦ h u s * h v s
  have hΦ_meas : Measurable Φ :=
    Matrix.measurable_iff.mpr fun u v ↦ (hb.measurable u).mul (hb.measurable v)
  let M_seq : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun l ↦ Φ ∘ S l
  have hS0 : MeasurePreserving (S 0) P μ := ⟨hS.measurable 0, hS.map_eq 0⟩
  have hM_iid : IsIIDSample M_seq (Measure.map Φ μ) P := hS.comp_measurable hΦ_meas
  have hM_L2 : ∀ u v : Fin d, MemLp (fun ω ↦ M_seq 0 ω u v) 2 P := fun u v ↦
    (memLp_two_mul_of_memLp_four (hb.memLp_four u.1) (hb.memLp_four v.1)).comp_measurePreserving hS0
  have hM_mean : ∀ u v : Fin d, ∫ ω, M_seq 0 ω u v ∂P =
      (1 : Matrix (Fin d) (Fin d) ℝ) u v := fun u v ↦ by
    have hmeas_uv : Measurable fun s ↦ h u.1 s * h v.1 s :=
      (hb.measurable u.1).mul (hb.measurable v.1)
    have h1 := integral_map (hS.measurable 0).aemeasurable
      (hmeas_uv.aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    change ∫ ω, h u.1 (S 0 ω) * h v.1 (S 0 ω) ∂P = (1 : Matrix (Fin d) (Fin d) ℝ) u v
    rw [← h1, hb.integral_mul]
    simp [Matrix.one_apply, Fin.ext_iff]
  have hprop := isBigOInProbability_sqrt_mul_matrix_inv_sub P M_seq 1 hM_iid.iIndepFun
    (fun l ↦ hM_iid.identDistrib l 0)
    (fun l u v ↦ ((hb.measurable u.1).mul (hb.measurable v.1)).comp (hS.measurable l))
    hM_L2 hM_mean isUnit_one
  have hinv1 : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := by simp
  rw [hinv1] at hprop
  have heq : (fun (n : ℕ) ω ↦ ‖√(n : ℝ) • (((n : ℝ)⁻¹ • ∑ l ∈ Finset.range n, M_seq l ω)⁻¹ - 1)‖) =
      fun (n : ℕ) ω ↦ ‖√(n : ℝ) • (((n : ℝ)⁻¹ •
        ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))⁻¹ - 1)‖ := by
    ext n ω
    simp only [M_seq, Function.comp_def, Φ, ← gram_eq_sample_mean_basisEvalMatrix h S n d ω]
  rwa [heq] at hprop

private lemma isBigOInProbability_sqrt_gram_dropOneBasisMatrix_inv_sub {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    (d : ℕ) (j : Fin d) :
    ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦
        ‖√(n : ℝ) • (((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ *
          dropOneBasisMatrix h S n d j ω))⁻¹ - 1)‖)
      (fun _ ↦ 1) := by
  let Φ : α → Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ :=
    fun s ↦ Matrix.of fun (u v : {u : Fin d // u ≠ j}) ↦ h u.1 s * h v.1 s
  have hΦ_meas : Measurable Φ :=
    Matrix.measurable_iff.mpr fun u v ↦ (hb.measurable u.1).mul (hb.measurable v.1)
  let D_seq : ℕ → Ω → Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ := fun l ↦ Φ ∘ S l
  have hS0 : MeasurePreserving (S 0) P μ := ⟨hS.measurable 0, hS.map_eq 0⟩
  have hD_iid : IsIIDSample D_seq (Measure.map Φ μ) P := hS.comp_measurable hΦ_meas
  have hD_L2 : ∀ u v : {u : Fin d // u ≠ j}, MemLp (fun ω ↦ D_seq 0 ω u v) 2 P := fun u v ↦
    (memLp_two_mul_of_memLp_four (hb.memLp_four u.1.1)
      (hb.memLp_four v.1.1)).comp_measurePreserving hS0
  have hD_mean : ∀ u v : {u : Fin d // u ≠ j}, ∫ ω, D_seq 0 ω u v ∂P =
      (1 : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ) u v := fun u v ↦ by
    have hmeas_uv : Measurable fun s ↦ h u.1.1 s * h v.1.1 s :=
      (hb.measurable u.1.1).mul (hb.measurable v.1.1)
    have h1 := integral_map (hS.measurable 0).aemeasurable
      (hmeas_uv.aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    change ∫ ω, h u.1.1 (S 0 ω) * h v.1.1 (S 0 ω) ∂P =
      (1 : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ) u v
    rw [← h1, hb.integral_mul]
    simp [Matrix.one_apply, Subtype.ext_iff, Fin.ext_iff]
  have hprop := isBigOInProbability_sqrt_mul_matrix_inv_sub P D_seq 1 hD_iid.iIndepFun
    (fun l ↦ hD_iid.identDistrib l 0)
    (fun l u v ↦ ((hb.measurable u.1.1).mul (hb.measurable v.1.1)).comp (hS.measurable l))
    hD_L2 hD_mean isUnit_one
  have hinv1 : (1 : Matrix {u : Fin d // u ≠ j} {u : Fin d // u ≠ j} ℝ)⁻¹ = 1 := by simp
  rw [hinv1] at hprop
  have heq : (fun (n : ℕ) ω ↦ ‖√(n : ℝ) • (((n : ℝ)⁻¹ • ∑ l ∈ Finset.range n, D_seq l ω)⁻¹ - 1)‖) =
      fun (n : ℕ) ω ↦ ‖√(n : ℝ) • (((n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω))⁻¹ - 1)‖ := by
    ext n ω
    simp only [D_seq, Function.comp_def, Φ, ← gram_eq_sample_mean_dropOneBasisMatrix h S n d j ω]
  rwa [heq] at hprop

private lemma isBigOInProbability_sqrt_crossGram_sq_sub {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    (d : ℕ) (j : Fin d) :
    ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦
        ‖√(n : ℝ) •
          (((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω))ᵀ *
            ((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω)) -
            (dropOneCrossLimitMatrix d j)ᵀ * dropOneCrossLimitMatrix d j)‖)
      (fun _ ↦ 1) := by
  let Φ : α → Matrix {u : Fin d // u ≠ j} (Fin d) ℝ :=
    fun s ↦ Matrix.of fun (u : {u : Fin d // u ≠ j}) (v : Fin d) ↦ h u.1 s * h v s
  have hΦ_meas : Measurable Φ :=
    Matrix.measurable_iff.mpr fun u v ↦ (hb.measurable u.1).mul (hb.measurable v)
  let C_seq : ℕ → Ω → Matrix {u : Fin d // u ≠ j} (Fin d) ℝ := fun l ↦ Φ ∘ S l
  have hS0 : MeasurePreserving (S 0) P μ := ⟨hS.measurable 0, hS.map_eq 0⟩
  have hC_iid : IsIIDSample C_seq (Measure.map Φ μ) P := hS.comp_measurable hΦ_meas
  have hC_L2 : ∀ (u : {u : Fin d // u ≠ j}) (v : Fin d),
      MemLp (fun ω ↦ C_seq 0 ω u v) 2 P := fun u v ↦
    (memLp_two_mul_of_memLp_four (hb.memLp_four u.1.1)
      (hb.memLp_four v.1)).comp_measurePreserving hS0
  have hC_mean : ∀ (u : {u : Fin d // u ≠ j}) (v : Fin d), ∫ ω, C_seq 0 ω u v ∂P =
      dropOneCrossLimitMatrix d j u v := fun u v ↦ by
    have hmeas_uv : Measurable fun s ↦ h u.1.1 s * h v.1 s :=
      (hb.measurable u.1.1).mul (hb.measurable v.1)
    have h1 := integral_map (hS.measurable 0).aemeasurable
      (hmeas_uv.aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    change ∫ ω, h u.1.1 (S 0 ω) * h v.1 (S 0 ω) ∂P = dropOneCrossLimitMatrix d j u v
    rw [← h1, hb.integral_mul]
    simp [dropOneCrossLimitMatrix_apply, Fin.ext_iff]
  have hC_sqrt : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦
        ‖√(n : ℝ) • ((n : ℝ)⁻¹ •
          ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω) -
          dropOneCrossLimitMatrix d j)‖) (fun _ ↦ 1) := by
    have hprop := isBigOInProbability_sqrt_mul_rect_matrix_sub P C_seq
      (dropOneCrossLimitMatrix d j) hC_iid.iIndepFun (fun l ↦ hC_iid.identDistrib l 0)
      (fun l u v ↦ ((hb.measurable u.1.1).mul (hb.measurable v.1)).comp (hS.measurable l))
      hC_L2 hC_mean
    have heq : (fun (n : ℕ) ω ↦ ‖√(n : ℝ) •
          ((n : ℝ)⁻¹ • ∑ l ∈ Finset.range n, C_seq l ω - dropOneCrossLimitMatrix d j)‖) =
        fun (n : ℕ) ω ↦ ‖√(n : ℝ) • ((n : ℝ)⁻¹ •
          ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω) -
          dropOneCrossLimitMatrix d j)‖ := by
      ext n ω
      simp only [C_seq, Function.comp_def, Φ,
        ← crossGram_eq_sample_mean_dropOneBasisMatrix h S n d j ω]
    rwa [heq] at hprop
  have hCn_meas : ∀ (n : ℕ) (a : {u : Fin d // u ≠ j}) (b : Fin d),
      Measurable fun ω ↦ ((n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω)) a b := fun n a b ↦ by
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dropOneBasisMatrix_apply, basisEvalMatrix_apply, smul_eq_mul]
    exact measurable_const.mul
      (Finset.measurable_sum Finset.univ fun l _ ↦
        ((hb.measurable a.1.1).mul (hb.measurable b.1)).comp (hS.measurable l.1))
  have hCn_norm : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ ‖(n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω)‖) (fun _ ↦ 1) := by
    refine isBigOInProbability_one_of_ae_tendsto (c := ‖dropOneCrossLimitMatrix d j‖)
      (fun n ↦ measurable_l2_opNorm_comp (hCn_meas n)) ?_
    filter_upwards [ae_tendsto_crossGram_dropOneBasisMatrix hb hS d j] with ω hω
    exact continuous_norm.continuousAt.tendsto.comp hω
  have hR_bigO : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (_ : ℕ) (_ : Ω) ↦ ‖dropOneCrossLimitMatrix d j‖) (fun _ ↦ 1) :=
    ProbabilityTheory.isBigOInProbability_of_le_const (C := ‖dropOneCrossLimitMatrix d j‖)
      fun _ _ ↦ by simp
  have hprod : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ (‖(n : ℝ)⁻¹ •
          ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω)‖ +
        ‖dropOneCrossLimitMatrix d j‖) *
        ‖√(n : ℝ) • ((n : ℝ)⁻¹ •
          ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω) -
          dropOneCrossLimitMatrix d j)‖) (fun _ ↦ 1) := by
    simpa only [mul_one] using (hCn_norm.add hR_bigO).mul hC_sqrt
  exact isBigOInProbability_one_of_le (fun _ _ ↦ norm_nonneg _)
    (fun n ω ↦ crossGram_sq_norm_diff_le _ _ _) hprod

/-- Spectral-norm tightness `‖√n • (dropOneWeightMatrix h S n d j - dropOneLimitMatrix d j)‖
= O_P(1)`. -/
theorem isBigOInProbability_sqrt_dropOneWeightMatrix_sub {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    (d : ℕ) (j : Fin d) :
    ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ ‖√(n : ℝ) • (dropOneWeightMatrix h S n d j ω - dropOneLimitMatrix d j)‖)
      (fun _ ↦ 1) := by
  have hMinv_sqrt := isBigOInProbability_sqrt_gram_basisEvalMatrix_inv_sub hb hS d
  have hDinv_sqrt := isBigOInProbability_sqrt_gram_dropOneBasisMatrix_inv_sub hb hS d j
  have hCTC_sqrt := isBigOInProbability_sqrt_crossGram_sq_sub hb hS d j
  have hMn_meas : ∀ (n : ℕ) (a b : Fin d), Measurable fun ω ↦
      ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω)) a b := fun n a b ↦ by
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      basisEvalMatrix_apply, smul_eq_mul]
    exact measurable_const.mul
      (Finset.measurable_sum Finset.univ fun l _ ↦
        ((hb.measurable a.1).mul (hb.measurable b.1)).comp (hS.measurable l.1))
  have hCn_meas : ∀ (n : ℕ) (a : {u : Fin d // u ≠ j}) (b : Fin d), Measurable fun ω ↦
      ((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω)) a b :=
    fun n a b ↦ by
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        dropOneBasisMatrix_apply, basisEvalMatrix_apply, smul_eq_mul]
      exact measurable_const.mul
        (Finset.measurable_sum Finset.univ fun l _ ↦
          ((hb.measurable a.1.1).mul (hb.measurable b.1)).comp (hS.measurable l.1))
  have hMinv_norm : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ ‖((n : ℝ)⁻¹ •
        ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))⁻¹‖) (fun _ ↦ 1) := by
    refine isBigOInProbability_one_of_ae_tendsto (c := ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖)
      (fun n ↦ measurable_l2_opNorm_comp fun u v ↦ measurable_nonsing_inv_comp (hMn_meas n) u v) ?_
    filter_upwards [ae_tendsto_gram_basisEvalMatrix hb hS d] with ω hω
    exact continuous_norm.continuousAt.tendsto.comp (tendsto_nonsing_inv_one hω)
  have hMinv_diff : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ ‖((n : ℝ)⁻¹ •
        ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))⁻¹ - 1‖) (fun _ ↦ 1) := by
    refine isBigOInProbability_one_of_ae_tendsto (c := 0)
      (fun n ↦ measurable_l2_opNorm_comp fun u v ↦
        (measurable_nonsing_inv_comp (hMn_meas n) u v).sub measurable_const) ?_
    filter_upwards [ae_tendsto_gram_basisEvalMatrix hb hS d] with ω hω
    simpa using tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_nonsing_inv_one hω)
  have hCn_norm : ProbabilityTheory.IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ ‖(n : ℝ)⁻¹ •
        ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω)‖) (fun _ ↦ 1) := by
    refine isBigOInProbability_one_of_ae_tendsto (c := ‖dropOneCrossLimitMatrix d j‖)
      (fun n ↦ measurable_l2_opNorm_comp (hCn_meas n)) ?_
    filter_upwards [ae_tendsto_crossGram_dropOneBasisMatrix hb hS d j] with ω hω
    exact continuous_norm.continuousAt.tendsto.comp hω
  let cR : ℝ := ‖(dropOneCrossLimitMatrix d j)ᵀ * dropOneCrossLimitMatrix d j‖
  have hMinv_sq := hMinv_norm.mul hMinv_norm
  rw [show (fun _ : ℕ ↦ (1 : ℝ) * 1) = fun _ ↦ 1 by ext; ring] at hMinv_sq
  have hCn_sq := hCn_norm.mul hCn_norm
  rw [show (fun _ : ℕ ↦ (1 : ℝ) * 1) = fun _ ↦ 1 by ext; ring] at hCn_sq
  have hCD := hCn_sq.mul hDinv_sqrt
  rw [show (fun _ : ℕ ↦ (1 : ℝ) * 1) = fun _ ↦ 1 by ext; ring] at hCD
  have hterm2 := hMinv_sq.mul (hCD.add hCTC_sqrt)
  rw [show (fun _ : ℕ ↦ (1 : ℝ) * 1) = fun _ ↦ 1 by ext; ring] at hterm2
  have hterm3 := (hMinv_sqrt.smul cR).mul hMinv_diff
  rw [show (fun _ : ℕ ↦ (1 : ℝ) * 1) = fun _ ↦ 1 by ext; ring] at hterm3
  have hterm4 := hMinv_sqrt.smul (2 * cR)
  have hU_bigO := ((hMinv_sqrt.add hterm2).add hterm3).add hterm4
  have hf_meas : ∀ n : ℕ, Measurable
      fun ω ↦ ‖√(n : ℝ) • (dropOneWeightMatrix h S n d j ω - dropOneLimitMatrix d j)‖ :=
    fun n ↦ measurable_l2_opNorm_comp fun u v ↦ by
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      exact measurable_const.mul
        ((measurable_dropOneWeightMatrix_entry hb.measurable hS.measurable n d j u v).sub
          measurable_const)
  refine isBigOInProbability_one_of_eventually hf_meas fun ε hε ↦ ?_
  obtain ⟨M₁, hM₁_pos, hU_tail⟩ := hU_bigO (ε / 2) (half_pos hε)
  have hev_unit : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      IsUnit ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω)) := by
    have _ : CompleteSpace (Matrix (Fin d) (Fin d) ℝ) := FiniteDimensional.completeSpace ℝ _
    have _ : HasSummableGeomSeries (Matrix (Fin d) (Fin d) ℝ) := inferInstance
    filter_upwards [ae_tendsto_gram_basisEvalMatrix hb hS d] with ω hω
    exact hω.eventually (Units.nhds 1)
  let E_good : ℕ → Set Ω := fun N ↦
    ⋂ n ≥ N, {ω | IsUnit ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))}
  have hE_meas : ∀ N, MeasurableSet (E_good N) := fun N ↦ by
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hisunit : {ω | IsUnit ((n : ℝ)⁻¹ •
        ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))} =
        {ω | ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω)).det ≠ 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [hisunit]
    exact (measurable_det_comp (hMn_meas n)) (measurableSet_singleton 0).compl
  have hE_compl_anti : Antitone fun N : ℕ ↦ (E_good N)ᶜ := fun N₁ N₂ hN ω hω hmem1 ↦
    hω (Set.mem_iInter₂.mpr fun n hn ↦ Set.mem_iInter₂.mp hmem1 n (hN.trans hn))
  have hE_compl_inter_null : P (⋂ N : ℕ, (E_good N)ᶜ) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hev_unit)
    simp only [Set.mem_iInter, Set.mem_compl_iff, E_good, not_forall, eventually_atTop] at hω ⊢
    intro ⟨N, hN⟩
    obtain ⟨n, hn, hnot⟩ := hω N
    exact hnot (hN n hn)
  have htend_compl : Tendsto (fun N : ℕ ↦ P.real (E_good N)ᶜ) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun N ↦ (hE_meas N).compl.nullMeasurableSet)
      hE_compl_anti ⟨0, measure_ne_top P _⟩
    rw [hE_compl_inter_null] at ht
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨N, hN_compl⟩ := (htend_compl.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨M₁, hM₁_pos, N, fun n hn ↦ ?_⟩
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans
    ((measureReal_union_le _ (E_good N)ᶜ).trans
      ((add_le_add (by simpa only [abs_one, mul_one] using hU_tail n) hN_compl.le).trans_eq
        (add_halves ε)))
  by_cases hgood : ω ∈ E_good N
  · left
    have hunit := Set.mem_iInter₂.mp hgood n hn
    have hle := dropOneWeightMatrix_norm_diff_bound
      ((n : ℝ)⁻¹ • ((basisEvalMatrix h S n d ω)ᵀ * basisEvalMatrix h S n d ω))
      ((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ * basisEvalMatrix h S n d ω))
      ((n : ℝ)⁻¹ • ((dropOneBasisMatrix h S n d j ω)ᵀ * dropOneBasisMatrix h S n d j ω))
      hunit √(n : ℝ)
    simp only [Set.mem_ofPred_eq, abs_norm] at hω ⊢
    rw [dropOneWeightMatrix_def] at hω
    refine lt_of_lt_of_le hω (hle.trans ?_)
    refine (le_of_eq ?_).trans (le_abs_self _)
    dsimp only [cR]
    ring
  · exact Or.inr hgood

end DropOneWeightAsymptotics

end Papers.arxiv_2510_22464
