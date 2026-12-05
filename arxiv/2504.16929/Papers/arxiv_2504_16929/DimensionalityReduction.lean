module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaden Alshammari, John Hershey, Axel
   Feldmann, William T. Freeman, Mark Hamilton, "I-Con: A Unifying Framework for Representation
   Learning", arXiv:2504.16929 (v1), https://arxiv.org/abs/2504.16929v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Whitening.PCAOptimality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2504_16929.AnalyticBounds
public import Papers.arxiv_2504_16929.Defs
public import Papers.arxiv_2504_16929.Kernels

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dimensionality Reduction Methods as Instances of I-Con

Formalization of the dimensionality-reduction appendix (`supplment/dimensionality-reduction.tex`
of `arXiv:2504.16929v1`) in the I-Con framework under standard Lean axioms:

- **SNE**: equivalence of the Stochastic Neighbor Embedding KL loss to
  `iconDiscreteLoss` between off-diagonal Gaussian kernels, with Gibbs' inequality and exact zero
  characterization.
- **t-SNE**: equivalence of the t-SNE KL loss to `iconDiscreteLoss` using
  `cauchyKernelOffDiag` (identified with `studentTKernel (fun i ↦ Finset.univ.erase i) φ φ 1 1`).
- **Cohesion-variance wide-Gaussian limit**: non-asymptotic sandwich bounds
  and `Filter.Tendsto` convergence as `σ → ∞` for `cohesionVarianceLoss p f` (using full-support
  `gaussianKernel` and `2 * sampleVariance f`), together with the `(n - 1)`-normalized
  `gaussianKernelOffDiag` variant for zero-diagonal kernels and a `Fin 2` counterexample showing
  why the literal `- 2 * sampleVariance x` formula and off-diagonal `q` at `pointMassKernel id`
  fail.
- **PCA**: specialization to `pointMassKernel id` yielding
  `-2 * sampleVariance f`, exact variance-capture identity, and Ky Fan prefix-sum optimality
  over `Matrix.orthogonalGroup (Fin d) ℝ` via `Matrix.pcaCompVec` and
  `Matrix.IsSortedEigenDecomp`.
-/

public section

open Filter Real Set
open scoped BigOperators Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2504_16929

section SNE

variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Low-dimensional SNE conditional distribution
`q_φ(j|i) = exp(-‖φ_i - φ_j‖²) / ∑_{k ≠ i} exp(-‖φ_i - φ_k‖²)` for `j ≠ i`, and `0` at `j = i`. -/
noncomputable def sneKernel (φ : ι → F) : ι → ι → ℝ :=
  expScoreKernel (fun i ↦ Finset.univ.erase i) (fun i j ↦ -(‖φ i - φ j‖ ^ 2))

lemma sneKernel_def (φ : ι → F) :
    sneKernel φ =
      expScoreKernel (fun i ↦ Finset.univ.erase i) (fun i j ↦ -(‖φ i - φ j‖ ^ 2)) := by rfl

@[simp, grind =]
lemma sneKernel_self (φ : ι → F) (i : ι) : sneKernel φ i i = 0 := by
  rw [sneKernel_def]
  exact expScoreKernel_of_notMem _ (Finset.notMem_erase i Finset.univ)

@[simp, grind =]
lemma sneKernel_of_ne (φ : ι → F) {i j : ι} (hij : j ≠ i) :
    sneKernel φ i j =
      Real.exp (-(‖φ i - φ j‖ ^ 2)) /
        ∑ k ∈ Finset.univ.erase i, Real.exp (-(‖φ i - φ k‖ ^ 2)) := by
  rw [sneKernel_def]
  exact expScoreKernel_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)

lemma sneKernel_pos (φ : ι → F) {i j : ι} (hij : j ≠ i) : 0 < sneKernel φ i j := by
  rw [sneKernel_def]
  exact expScoreKernel_pos_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)

/-- `sneKernel φ` coincides with `gaussianKernelOffDiag φ` at bandwidth `σ = √(1 / 2)`. -/
theorem sneKernel_eq_gaussianKernelOffDiag (φ : ι → F) :
    sneKernel φ = gaussianKernelOffDiag φ (fun _ ↦ Real.sqrt (1 / 2)) := by
  ext i j
  have hden : 2 * (Real.sqrt (1 / 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  by_cases hij : j = i
  · rw [hij, sneKernel_self, gaussianKernelOffDiag_self]
  · rw [sneKernel_of_ne φ hij, gaussianKernelOffDiag_of_ne φ _ hij]
    simp_rw [hden, div_one]

theorem isRowStochasticCond_sneKernel [Nontrivial ι] (φ : ι → F) :
    IsRowStochasticCond (sneKernel φ) := by
  rw [sneKernel_eq_gaussianKernelOffDiag]
  exact isRowStochasticCond_gaussianKernelOffDiag φ _

/-- Classical SNE KL-divergence objective `∑ i, ∑ j ≠ i, p(j|i) * log (p(j|i) / q(j|i))`. -/
noncomputable def sneLoss (x : ι → E) (σ : ι → ℝ) (φ : ι → F) : ℝ :=
  ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
    gaussianKernelOffDiag x σ i j * Real.log (gaussianKernelOffDiag x σ i j / sneKernel φ i j)

lemma sneLoss_def (x : ι → E) (σ : ι → ℝ) (φ : ι → F) :
    sneLoss x σ φ = ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      gaussianKernelOffDiag x σ i j *
        Real.log (gaussianKernelOffDiag x σ i j / sneKernel φ i j) := by rfl

/-- **SNE is an instance of I-Con**: the SNE objective equals
`iconDiscreteLoss` between the high-dimensional `gaussianKernelOffDiag` and `sneKernel`. -/
theorem sne_is_icon (x : ι → E) (σ : ι → ℝ) (φ : ι → F) :
    sneLoss x σ φ = iconDiscreteLoss (gaussianKernelOffDiag x σ) (sneKernel φ) := by
  rw [sneLoss_def, iconDiscreteLoss_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), gaussianKernelOffDiag_self,
    zero_mul, zero_add]

theorem sneLoss_eq_crossEntropy_sub_entropy (x : ι → E) (σ : ι → ℝ) (φ : ι → F) :
    sneLoss x σ φ =
      iconCrossEntropy (gaussianKernelOffDiag x σ) (sneKernel φ) -
        iconEntropy (gaussianKernelOffDiag x σ) := by
  rw [sne_is_icon]
  exact iconDiscreteLoss_eq_crossEntropy_sub_entropy fun i j hq ↦
    if hij : j = i then hij ▸ gaussianKernelOffDiag_self x σ i
    else absurd hq (sneKernel_pos φ hij).ne'

theorem sneLoss_nonneg [Nontrivial ι] (x : ι → E) (σ : ι → ℝ) (φ : ι → F) :
    0 ≤ sneLoss x σ φ := by
  rw [sne_is_icon]
  exact iconDiscreteLoss_nonneg (isRowStochasticCond_gaussianKernelOffDiag x σ)
    (isRowStochasticCond_sneKernel φ) fun i j hq ↦
    if hij : j = i then hij ▸ gaussianKernelOffDiag_self x σ i
    else absurd hq (sneKernel_pos φ hij).ne'

theorem sneLoss_eq_zero_iff [Nontrivial ι] (x : ι → E) (σ : ι → ℝ) (φ : ι → F) :
    sneLoss x σ φ = 0 ↔ gaussianKernelOffDiag x σ = sneKernel φ := by
  rw [sne_is_icon]
  exact iconDiscreteLoss_eq_zero_iff (isRowStochasticCond_gaussianKernelOffDiag x σ)
    (isRowStochasticCond_sneKernel φ) fun i j hq ↦
    if hij : j = i then hij ▸ gaussianKernelOffDiag_self x σ i
    else absurd hq (sneKernel_pos φ hij).ne'

end SNE

section TSNE

variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- `cauchyKernelOffDiag φ` agrees with `studentTKernel` of 1 degree of freedom (`σ = 1, p = 1`)
over the off-diagonal candidate sets `Finset.univ.erase i`. -/
theorem cauchyKernelOffDiag_eq_studentTKernel (φ : ι → F) :
    cauchyKernelOffDiag φ = studentTKernel (fun i ↦ Finset.univ.erase i) φ φ 1 1 := by
  ext i j
  by_cases hij : j = i
  · rw [hij, cauchyKernelOffDiag_self,
      studentTKernel_of_notMem _ _ _ _ (Finset.notMem_erase i Finset.univ)]
  · rw [cauchyKernelOffDiag_of_ne φ hij,
      studentTKernel_of_mem _ _ _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)]
    simp_rw [div_one, Real.rpow_neg_one]

/-- Classical t-SNE KL-divergence objective using the off-diagonal Cauchy distribution. -/
noncomputable def tsneLoss (x : ι → E) (σ : ι → ℝ) (φ : ι → F) : ℝ :=
  ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
    gaussianKernelOffDiag x σ i j *
      Real.log (gaussianKernelOffDiag x σ i j / cauchyKernelOffDiag φ i j)

lemma tsneLoss_def (x : ι → E) (σ : ι → ℝ) (φ : ι → F) :
    tsneLoss x σ φ = ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      gaussianKernelOffDiag x σ i j *
        Real.log (gaussianKernelOffDiag x σ i j / cauchyKernelOffDiag φ i j) := by rfl

/-- **t-SNE is an instance of I-Con**: `tsneLoss` equals `iconDiscreteLoss`
between `gaussianKernelOffDiag` and `cauchyKernelOffDiag`. -/
theorem tsne_is_icon (x : ι → E) (σ : ι → ℝ) (φ : ι → F) :
    tsneLoss x σ φ = iconDiscreteLoss (gaussianKernelOffDiag x σ) (cauchyKernelOffDiag φ) := by
  rw [tsneLoss_def, iconDiscreteLoss_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), gaussianKernelOffDiag_self,
    zero_mul, zero_add]

theorem tsneLoss_eq_iconDiscreteLoss_studentTKernel (x : ι → E) (σ : ι → ℝ) (φ : ι → F) :
    tsneLoss x σ φ =
      iconDiscreteLoss (gaussianKernelOffDiag x σ)
        (studentTKernel (fun i ↦ Finset.univ.erase i) φ φ 1 1) := by
  rw [tsne_is_icon, cauchyKernelOffDiag_eq_studentTKernel]

theorem tsneLoss_eq_crossEntropy_sub_entropy (x : ι → E) (σ : ι → ℝ) (φ : ι → F) :
    tsneLoss x σ φ =
      iconCrossEntropy (gaussianKernelOffDiag x σ) (cauchyKernelOffDiag φ) -
        iconEntropy (gaussianKernelOffDiag x σ) := by
  rw [tsne_is_icon]
  exact iconDiscreteLoss_eq_crossEntropy_sub_entropy fun i j hq ↦
    if hij : j = i then hij ▸ gaussianKernelOffDiag_self x σ i
    else absurd hq (cauchyKernelOffDiag_pos φ hij).ne'

theorem tsneLoss_nonneg [Nontrivial ι] (x : ι → E) (σ : ι → ℝ) (φ : ι → F) :
    0 ≤ tsneLoss x σ φ := by
  rw [tsne_is_icon]
  exact iconDiscreteLoss_nonneg (isRowStochasticCond_gaussianKernelOffDiag x σ)
    (isRowStochasticCond_cauchyKernelOffDiag φ) fun i j hq ↦
    if hij : j = i then hij ▸ gaussianKernelOffDiag_self x σ i
    else absurd hq (cauchyKernelOffDiag_pos φ hij).ne'

theorem tsneLoss_eq_zero_iff [Nontrivial ι] (x : ι → E) (σ : ι → ℝ) (φ : ι → F) :
    tsneLoss x σ φ = 0 ↔ gaussianKernelOffDiag x σ = cauchyKernelOffDiag φ := by
  rw [tsne_is_icon]
  exact iconDiscreteLoss_eq_zero_iff (isRowStochasticCond_gaussianKernelOffDiag x σ)
    (isRowStochasticCond_cauchyKernelOffDiag φ) fun i j hq ↦
    if hij : j = i then hij ▸ gaussianKernelOffDiag_self x σ i
    else absurd hq (cauchyKernelOffDiag_pos φ hij).ne'

end TSNE

section CohesionVarianceLimit

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- Repaired cohesion-variance loss:
`(|ι|⁻¹ * ∑ i, ∑ j, w i j * ‖f i - f j‖ ^ 2) - 2 * sampleVariance f`, where the variance term is
evaluated on the embedded representations `f` rather than the raw inputs `x`. -/
noncomputable def cohesionVarianceLoss [Module ℝ E] (w : ι → ι → ℝ) (f : ι → E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, w i j * ‖f i - f j‖ ^ 2 - 2 * sampleVariance f

lemma cohesionVarianceLoss_def [Module ℝ E] (w : ι → ι → ℝ) (f : ι → E) :
    cohesionVarianceLoss w f =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, w i j * ‖f i - f j‖ ^ 2 -
        2 * sampleVariance f := by rfl

/-- Reparametrizing `gaussianKernel` at width `σ / √2` yields the unscaled `exp(-‖f i - f j‖² /
σ²)` softmax kernel. -/
theorem gaussianKernel_div_sqrt_two (f : ι → E) {σ : ℝ} :
    gaussianKernel f (fun _ ↦ σ / Real.sqrt 2) =
      expScoreKernel (fun _ ↦ Finset.univ) (fun i j ↦ -(‖f i - f j‖ ^ 2) / σ ^ 2) := by
  ext i j
  have hden : 2 * (σ / Real.sqrt 2) ^ 2 = σ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [gaussianKernel_apply,
    expScoreKernel_of_mem (S := fun _ ↦ Finset.univ) _ (Finset.mem_univ j)]
  simp_rw [hden]

private lemma gaussianExpScore_sandwich [Nonempty ι] {S : ι → Finset ι} {m : ℝ}
    (hS : ∀ i : ι, (S i).Nonempty) (hm_card : ∀ i : ι, ((S i).card : ℝ) = m)
    {p : ι → ι → ℝ} (hp : IsRowStochasticCond p) (hsupp : ∀ i j, j ∉ S i → p i j = 0)
    (f : ι → E) {σ : ℝ} (hσ : 0 < σ) :
    let n : ℝ := Fintype.card ι
    let q := expScoreKernel S (fun i j ↦ -(‖f i - f j‖ ^ 2) / (2 * σ ^ 2))
    let base : ℝ := n⁻¹ * ∑ i : ι, ∑ j : ι, p i j * ‖f i - f j‖ ^ 2 -
      n⁻¹ * m⁻¹ * ∑ i : ι, ∑ k ∈ S i, ‖f i - f k‖ ^ 2
    base ≤ 2 * σ ^ 2 * (iconAvgCrossEntropy p q - Real.log m) ∧
      2 * σ ^ 2 * (iconAvgCrossEntropy p q - Real.log m) ≤
        base + (1 / (4 * σ ^ 2)) * (n⁻¹ * m⁻¹ * ∑ i : ι, ∑ k ∈ S i, ‖f i - f k‖ ^ 4) := by
  intro n q base
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : 0 < m := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    rw [← hm_card i]
    exact Nat.cast_pos.mpr (hS i).card_pos
  have h2σ : 0 < 2 * σ ^ 2 := by positivity
  let z : ι → ι → ℝ := fun i k ↦ ‖f i - f k‖ ^ 2 / (2 * σ ^ 2)
  let Φ : ι → ℝ := fun i ↦ Real.log (∑ k ∈ S i, Real.exp (-z i k)) - Real.log m
  have hexp : iconAvgCrossEntropy p q - Real.log m =
      n⁻¹ * ∑ i : ι, ∑ j : ι, p i j * z i j + n⁻¹ * ∑ i : ι, Φ i := by
    rw [iconAvgCrossEntropy_def, iconCrossEntropy_def]
    have hsum : ∑ i : ι, ∑ j : ι, p i j * Real.log m = n * Real.log m := by
      simp [← Finset.sum_mul, hp.sum_eq, n]
    have hlog : Real.log m = n⁻¹ * ∑ i : ι, ∑ j : ι, p i j * Real.log m := by
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    conv_lhs => rw [hlog]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hpt : ∀ i j : ι, -p i j * Real.log (q i j) - p i j * Real.log m =
        p i j * z i j + p i j * Φ i := fun i j ↦ by
      by_cases hj : j ∈ S i
      · dsimp only [q]
        rw [expScoreKernel_of_mem _ hj]
        have hden_pos : 0 < ∑ k ∈ S i, Real.exp (-(‖f i - f k‖ ^ 2) / (2 * σ ^ 2)) :=
          Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (hS i)
        rw [Real.log_div (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp]
        simp_rw [neg_div]
        dsimp only [z, Φ]
        ring
      · simp [hsupp i j hj]
    have hinner : ∀ i : ι, ∑ j : ι, (-p i j * Real.log (q i j) - p i j * Real.log m) =
        ∑ j : ι, p i j * z i j + Φ i := fun i ↦ by
      simp_rw [hpt i, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq, one_mul]
    simp_rw [← Finset.sum_sub_distrib, hinner, Finset.sum_add_distrib, mul_add]
    rfl
  have hΦ_lo : ∀ i : ι, -m⁻¹ * ∑ k ∈ S i, z i k ≤ Φ i := fun i ↦ by
    have ham := neg_log_sum_exp_neg_le (hS i) (z i)
    rw [hm_card i] at ham
    dsimp only [Φ]
    linarith
  have hΦ_hi : ∀ i : ι,
      Φ i ≤ -m⁻¹ * ∑ k ∈ S i, z i k + (2 * m)⁻¹ * ∑ k ∈ S i, (z i k) ^ 2 := fun i ↦ by
    let Si : ℝ := m⁻¹ * ∑ k ∈ S i, Real.exp (-z i k)
    have hS_pos : 0 < Si :=
      mul_pos (inv_pos.mpr hm_pos) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (hS i))
    have hS_eq : Φ i = Real.log Si := by
      dsimp only [Φ, Si]
      rw [Real.log_mul (inv_ne_zero hm_pos.ne')
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (hS i)).ne',
        Real.log_inv, add_comm, sub_eq_add_neg]
    let M : ℝ := 1 - m⁻¹ * ∑ k ∈ S i, z i k + (2 * m)⁻¹ * ∑ k ∈ S i, (z i k) ^ 2
    have hsum_le : ∑ k ∈ S i, Real.exp (-z i k) ≤
        ∑ k ∈ S i, (1 - z i k + (z i k) ^ 2 / 2) :=
      Finset.sum_le_sum fun k _ ↦ exp_neg_le_one_sub_add_half_sq (div_nonneg (sq_nonneg _) h2σ.le)
    have hSM : Si ≤ M := by
      calc
        Si = m⁻¹ * ∑ k ∈ S i, Real.exp (-z i k) := rfl
        _ ≤ m⁻¹ * ∑ k ∈ S i, (1 - z i k + (z i k) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hm_pos).le
        _ = M := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            hm_card i, mul_one, mul_add, mul_sub, inv_mul_cancel₀ hm_pos.ne']
          have hhalf : (2 * m)⁻¹ * ∑ k ∈ S i, (z i k) ^ 2 =
              m⁻¹ * ∑ k ∈ S i, (z i k) ^ 2 / 2 := by
            rw [← Finset.sum_div]
            ring
          dsimp only [M]
          linarith [hhalf]
    have hlog_le : Real.log Si ≤ M - 1 :=
      (Real.log_le_log hS_pos hSM).trans (Real.log_le_sub_one_of_pos (lt_of_lt_of_le hS_pos hSM))
    rw [hS_eq]
    dsimp only [M] at hlog_le
    linarith
  have hbase : n⁻¹ * ∑ i : ι, ∑ j : ι, p i j * z i j +
      n⁻¹ * ∑ i : ι, (-m⁻¹ * ∑ k ∈ S i, z i k) = (2 * σ ^ 2)⁻¹ * base := by
    have hterm_a : n⁻¹ * ∑ i : ι, ∑ j : ι, p i j * z i j =
        (2 * σ ^ 2)⁻¹ * (n⁻¹ * ∑ i : ι, ∑ j : ι, p i j * ‖f i - f j‖ ^ 2) := by
      have hz1 : ∀ i j : ι, p i j * z i j = (2 * σ ^ 2)⁻¹ * (p i j * ‖f i - f j‖ ^ 2) :=
        fun i j ↦ by dsimp only [z]; ring
      simp_rw [hz1, ← Finset.mul_sum]
      ring
    have hterm_b : n⁻¹ * ∑ i : ι, (-m⁻¹ * ∑ k ∈ S i, z i k) =
        -((2 * σ ^ 2)⁻¹ * (n⁻¹ * m⁻¹ * ∑ i : ι, ∑ k ∈ S i, ‖f i - f k‖ ^ 2)) := by
      have hz2 : ∀ i k : ι, z i k = (2 * σ ^ 2)⁻¹ * ‖f i - f k‖ ^ 2 := fun i k ↦ by
        dsimp only [z]; ring
      simp_rw [hz2, ← Finset.mul_sum]
      ring
    dsimp only [base]
    linarith
  have hlo_ce : (2 * σ ^ 2)⁻¹ * base ≤ iconAvgCrossEntropy p q - Real.log m := by
    rw [hexp, ← hbase]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ hΦ_lo i) (inv_nonneg.mpr hn_pos.le)) _
  have hhi_ce : iconAvgCrossEntropy p q - Real.log m ≤
      (2 * σ ^ 2)⁻¹ * base +
        (8 * σ ^ 4)⁻¹ * (n⁻¹ * m⁻¹ * ∑ i : ι, ∑ k ∈ S i, ‖f i - f k‖ ^ 4) := by
    rw [hexp]
    have h1 : n⁻¹ * ∑ i : ι, Φ i ≤
        n⁻¹ * ∑ i : ι, (-m⁻¹ * ∑ k ∈ S i, z i k + (2 * m)⁻¹ * ∑ k ∈ S i, (z i k) ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hΦ_hi i) (inv_nonneg.mpr hn_pos.le)
    have hz4 : ∀ i k : ι, (z i k) ^ 2 = (4 * σ ^ 4)⁻¹ * ‖f i - f k‖ ^ 4 := fun i k ↦ by
      dsimp only [z]; ring
    have hterm2 : n⁻¹ * ∑ i : ι, (2 * m)⁻¹ * ∑ k ∈ S i, (z i k) ^ 2 =
        (8 * σ ^ 4)⁻¹ * (n⁻¹ * m⁻¹ * ∑ i : ι, ∑ k ∈ S i, ‖f i - f k‖ ^ 4) := by
      simp_rw [hz4, ← Finset.mul_sum]
      ring
    rw [Finset.sum_add_distrib, mul_add] at h1
    linarith [h1, hbase, hterm2]
  constructor
  · calc
      base = 2 * σ ^ 2 * ((2 * σ ^ 2)⁻¹ * base) := by field_simp [hσ.ne']
      _ ≤ 2 * σ ^ 2 * (iconAvgCrossEntropy p q - Real.log m) :=
        mul_le_mul_of_nonneg_left hlo_ce h2σ.le
  · calc
      2 * σ ^ 2 * (iconAvgCrossEntropy p q - Real.log m) ≤
          2 * σ ^ 2 * ((2 * σ ^ 2)⁻¹ * base +
            (8 * σ ^ 4)⁻¹ * (n⁻¹ * m⁻¹ * ∑ i : ι, ∑ k ∈ S i, ‖f i - f k‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left hhi_ce h2σ.le
      _ = base + (1 / (4 * σ ^ 2)) * (n⁻¹ * m⁻¹ * ∑ i : ι, ∑ k ∈ S i, ‖f i - f k‖ ^ 4) := by
        field_simp [hσ.ne']
        ring

/-- **Non-asymptotic sandwich for `prop:var` (full-support Gaussian)**: for any row-stochastic
`p`, `f : ι → E` into a real inner product space, and `σ > 0`,
`L_σ = 2 * σ^2 * (H(p, q_σ) - log |ι|)` satisfies
`cohesionVarianceLoss p f ≤ L_σ ≤ cohesionVarianceLoss p f + (1/(4σ^2)) (|ι|⁻¹^2 ∑ ‖f_i-f_k‖^4)`.
-/
theorem cohesionVariance_gaussian_sandwich [Nonempty ι] [InnerProductSpace ℝ E] {p : ι → ι → ℝ}
    (hp : IsRowStochasticCond p) (f : ι → E) {σ : ℝ} (hσ : 0 < σ) :
    let Lσ := 2 * σ ^ 2 *
      (iconAvgCrossEntropy p (gaussianKernel f (fun _ ↦ σ)) - Real.log (Fintype.card ι))
    cohesionVarianceLoss p f ≤ Lσ ∧
      Lσ ≤ cohesionVarianceLoss p f +
        (1 / (4 * σ ^ 2)) * ((Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ i : ι, ∑ k : ι, ‖f i - f k‖ ^ 4) := by
  have hs := gaussianExpScore_sandwich (S := fun _ : ι ↦ Finset.univ) (m := (Fintype.card ι : ℝ))
    (fun _ ↦ Finset.univ_nonempty) (fun _ ↦ by simp) hp (fun _ _ h ↦ absurd (Finset.mem_univ _) h)
    f hσ
  have hq : expScoreKernel (fun _ ↦ Finset.univ) (fun i j ↦ -(‖f i - f j‖ ^ 2) / (2 * σ ^ 2)) =
      gaussianKernel f (fun _ ↦ σ) := by
    ext i j
    rw [expScoreKernel_of_mem (S := fun _ ↦ Finset.univ) _ (Finset.mem_univ j),
      gaussianKernel_apply]
  have hbase : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, p i j * ‖f i - f j‖ ^ 2 -
      (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ k : ι, ‖f i - f k‖ ^ 2 =
      cohesionVarianceLoss p f := by
    rw [cohesionVarianceLoss_def, two_mul_sampleVariance_eq_inv_sq_sum_pairwise f]
    ring
  dsimp only at hs
  rw [hq, hbase] at hs
  have hsq : (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)⁻¹ = (Fintype.card ι : ℝ)⁻¹ ^ 2 := by
    ring
  rw [hsq] at hs
  exact hs

/-- **Asymptotic convergence**: as `σ → ∞`,
`2 * σ^2 * (iconAvgCrossEntropy p (gaussianKernel f (fun _ ↦ σ)) - log |ι|)` converges to
`cohesionVarianceLoss p f`. -/
theorem tendsto_cohesionVariance_gaussian [Nonempty ι] [InnerProductSpace ℝ E] {p : ι → ι → ℝ}
    (hp : IsRowStochasticCond p) (f : ι → E) :
    Filter.Tendsto
      (fun σ : ℝ ↦ 2 * σ ^ 2 *
        (iconAvgCrossEntropy p (gaussianKernel f (fun _ ↦ σ)) - Real.log (Fintype.card ι)))
      Filter.atTop (nhds (cohesionVarianceLoss p f)) := by
  let C : ℝ := 4⁻¹ * ((Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ i : ι, ∑ k : ι, ‖f i - f k‖ ^ 4)
  have hC : Filter.Tendsto (fun σ : ℝ ↦ cohesionVarianceLoss p f + C * (σ ^ 2)⁻¹)
      Filter.atTop (nhds (cohesionVarianceLoss p f)) := by
    have hpow : Filter.Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with σ hσ
    exact (cohesionVariance_gaussian_sandwich hp f hσ).1
  · filter_upwards [Filter.eventually_gt_atTop 0] with σ hσ
    have hhi := (cohesionVariance_gaussian_sandwich hp f hσ).2
    convert hhi using 2
    dsimp only [C]
    ring

/-- Equivalent convergence statement in terms of `iconAvgLoss` plus the constant
`iconAvgEntropy p`. -/
theorem tendsto_cohesionVariance_iconAvgLoss_gaussian [Nonempty ι] [InnerProductSpace ℝ E]
    {p : ι → ι → ℝ} (hp : IsRowStochasticCond p) (f : ι → E) :
    Filter.Tendsto
      (fun σ : ℝ ↦ 2 * σ ^ 2 *
        (iconAvgLoss p (gaussianKernel f (fun _ ↦ σ)) + iconAvgEntropy p -
          Real.log (Fintype.card ι)))
      Filter.atTop (nhds (cohesionVarianceLoss p f)) := by
  have hcongr : ∀ σ : ℝ,
      2 * σ ^ 2 * (iconAvgLoss p (gaussianKernel f (fun _ ↦ σ)) + iconAvgEntropy p -
        Real.log (Fintype.card ι)) =
      2 * σ ^ 2 * (iconAvgCrossEntropy p (gaussianKernel f (fun _ ↦ σ)) -
        Real.log (Fintype.card ι)) := fun σ ↦ by
    have hce := iconAvgLoss_eq_avgCrossEntropy_sub_avgEntropy (p := p)
      (q := gaussianKernel f (fun _ ↦ σ)) fun i j hq ↦ absurd hq (gaussianKernel_pos f _ i j).ne'
    rw [hce, sub_add_cancel]
  simp_rw [hcongr]
  exact tendsto_cohesionVariance_gaussian hp f

/-- Non-asymptotic sandwich for the paper's `exp(-‖f i - f j‖² / σ²)` Gaussian parametrization
(without the factor `2` in the denominator, where the prefactor is `σ²`). -/
theorem cohesionVariance_expSq_sandwich [Nonempty ι] [InnerProductSpace ℝ E] {p : ι → ι → ℝ}
    (hp : IsRowStochasticCond p) (f : ι → E) {σ : ℝ} (hσ : 0 < σ) :
    let qσ := expScoreKernel (fun _ ↦ Finset.univ) (fun i j ↦ -(‖f i - f j‖ ^ 2) / σ ^ 2)
    let Lσ := σ ^ 2 * (iconAvgCrossEntropy p qσ - Real.log (Fintype.card ι))
    cohesionVarianceLoss p f ≤ Lσ ∧
      Lσ ≤ cohesionVarianceLoss p f +
        (1 / (2 * σ ^ 2)) * ((Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ i : ι, ∑ k : ι, ‖f i - f k‖ ^ 4) := by
  have hτ : 0 < σ / Real.sqrt 2 := div_pos hσ (Real.sqrt_pos.mpr (by norm_num))
  have hs := cohesionVariance_gaussian_sandwich hp f hτ
  have h2τ : 2 * (σ / Real.sqrt 2) ^ 2 = σ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have h4τ : 4 * (σ / Real.sqrt 2) ^ 2 = 2 * σ ^ 2 := by linarith
  rw [gaussianKernel_div_sqrt_two, h2τ, h4τ] at hs
  exact hs

/-- Wide-Gaussian limit under the `exp(-‖f i - f j‖² / σ²)` parametrization. -/
theorem tendsto_cohesionVariance_expSq [Nonempty ι] [InnerProductSpace ℝ E] {p : ι → ι → ℝ}
    (hp : IsRowStochasticCond p) (f : ι → E) :
    Filter.Tendsto
      (fun σ : ℝ ↦ σ ^ 2 *
        (iconAvgCrossEntropy p
          (expScoreKernel (fun _ ↦ Finset.univ) (fun i j ↦ -(‖f i - f j‖ ^ 2) / σ ^ 2)) -
          Real.log (Fintype.card ι)))
      Filter.atTop (nhds (cohesionVarianceLoss p f)) := by
  have hdiv : Filter.Tendsto (fun σ : ℝ ↦ σ / Real.sqrt 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b * Real.sqrt 2, fun σ hσ ↦ by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      exact hσ⟩
  have hcomp := (tendsto_cohesionVariance_gaussian hp f).comp hdiv
  have hcongr : ∀ σ : ℝ,
      2 * (σ / Real.sqrt 2) ^ 2 *
        (iconAvgCrossEntropy p (gaussianKernel f (fun _ ↦ σ / Real.sqrt 2)) -
          Real.log (Fintype.card ι)) =
      σ ^ 2 *
        (iconAvgCrossEntropy p
          (expScoreKernel (fun _ ↦ Finset.univ) (fun i j ↦ -(‖f i - f j‖ ^ 2) / σ ^ 2)) -
          Real.log (Fintype.card ι)) := fun σ ↦ by
    have h2 : 2 * (σ / Real.sqrt 2) ^ 2 = σ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [gaussianKernel_div_sqrt_two, h2]
  simpa [Function.comp_def, hcongr] using hcomp

/-- Off-diagonal cohesion-variance target for `gaussianKernelOffDiag` (`n - 1` candidates):
`(|ι|⁻¹ * ∑ i j, w i j * ‖f i - f j‖²) - (2 * |ι| / (|ι| - 1)) * sampleVariance f`. -/
noncomputable def offDiagCohesionLoss [Module ℝ E] (w : ι → ι → ℝ) (f : ι → E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, w i j * ‖f i - f j‖ ^ 2 -
    (2 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * sampleVariance f

lemma offDiagCohesionLoss_def [Module ℝ E] (w : ι → ι → ℝ) (f : ι → E) :
    offDiagCohesionLoss w f =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, w i j * ‖f i - f j‖ ^ 2 -
        (2 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * sampleVariance f := by rfl

/-- Off-diagonal wide-Gaussian sandwich when `[Nontrivial ι]` and `∀ i, p i i = 0`: the
normalization has `(n - 1)` rather than `n` terms, so the log shift is `log (n - 1)` and the
variance coefficient is `2n / (n - 1)`. -/
theorem offDiagCohesion_gaussianOffDiag_sandwich [DecidableEq ι] [Nontrivial ι]
    [InnerProductSpace ℝ E] {p : ι → ι → ℝ} (hp : IsRowStochasticCond p)
    (hdiag : ∀ i : ι, p i i = 0) (f : ι → E) {σ : ℝ} (hσ : 0 < σ) :
    let m : ℝ := (Fintype.card ι : ℝ) - 1
    let Lσ := 2 * σ ^ 2 *
      (iconAvgCrossEntropy p (gaussianKernelOffDiag f (fun _ ↦ σ)) - Real.log m)
    offDiagCohesionLoss p f ≤ Lσ ∧
      Lσ ≤ offDiagCohesionLoss p f +
        (1 / (4 * σ ^ 2)) *
          ((Fintype.card ι : ℝ)⁻¹ * m⁻¹ * ∑ i : ι, ∑ k : ι, ‖f i - f k‖ ^ 4) := by
  have hcard2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial ι›
  have hm_pos : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard2
    linarith
  have hs := gaussianExpScore_sandwich (S := fun i : ι ↦ Finset.univ.erase i)
    (m := (Fintype.card ι : ℝ) - 1)
    (fun i ↦ let ⟨j, hj⟩ := exists_ne i; ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩)
    (fun i ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Nat.cast_sub (by omega), Nat.cast_one])
    hp (fun i j hj ↦ by
      have hij : j = i := by simpa [Finset.mem_erase] using hj
      rw [hij, hdiag i])
    f hσ
  have hq : expScoreKernel (fun i : ι ↦ Finset.univ.erase i)
      (fun i j ↦ -(‖f i - f j‖ ^ 2) / (2 * σ ^ 2)) = gaussianKernelOffDiag f (fun _ ↦ σ) := by
    ext i j
    by_cases hij : j = i
    · rw [hij, expScoreKernel_of_notMem _ (Finset.notMem_erase i Finset.univ),
        gaussianKernelOffDiag_self]
    · rw [expScoreKernel_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩),
        gaussianKernelOffDiag_of_ne f _ hij]
  have hsum_erase : ∀ (k0 : ℕ) (hk0 : k0 ≠ 0) (i : ι),
      ∑ k ∈ Finset.univ.erase i, ‖f i - f k‖ ^ k0 = ∑ k : ι, ‖f i - f k‖ ^ k0 :=
    fun k0 hk0 i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, norm_zero,
        zero_pow hk0, zero_add]
  have hbase : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ j : ι, p i j * ‖f i - f j‖ ^ 2 -
      (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) - 1)⁻¹ *
        ∑ i : ι, ∑ k ∈ Finset.univ.erase i, ‖f i - f k‖ ^ 2 = offDiagCohesionLoss p f := by
    simp_rw [hsum_erase 2 two_ne_zero]
    rw [offDiagCohesionLoss_def, show (2 * (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        sampleVariance f = ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        (2 * sampleVariance f) by ring, two_mul_sampleVariance_eq_inv_sq_sum_pairwise f]
    have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hn_ne, hm_pos.ne']
  dsimp only at hs
  simp_rw [hsum_erase 4 (by norm_num)] at hs
  rw [hq, hbase] at hs
  exact hs

/-- Asymptotic limit of the off-diagonal Gaussian cross-entropy when `∀ i, p i i = 0`. -/
theorem tendsto_offDiagCohesion_gaussianOffDiag [DecidableEq ι] [Nontrivial ι]
    [InnerProductSpace ℝ E] {p : ι → ι → ℝ} (hp : IsRowStochasticCond p)
    (hdiag : ∀ i : ι, p i i = 0) (f : ι → E) :
    Filter.Tendsto
      (fun σ : ℝ ↦ 2 * σ ^ 2 *
        (iconAvgCrossEntropy p (gaussianKernelOffDiag f (fun _ ↦ σ)) -
          Real.log ((Fintype.card ι : ℝ) - 1)))
      Filter.atTop (nhds (offDiagCohesionLoss p f)) := by
  let m : ℝ := (Fintype.card ι : ℝ) - 1
  let C : ℝ := 4⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * m⁻¹ * ∑ i : ι, ∑ k : ι, ‖f i - f k‖ ^ 4)
  have hC : Filter.Tendsto (fun σ : ℝ ↦ offDiagCohesionLoss p f + C * (σ ^ 2)⁻¹)
      Filter.atTop (nhds (offDiagCohesionLoss p f)) := by
    have hpow : Filter.Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with σ hσ
    exact (offDiagCohesion_gaussianOffDiag_sandwich hp hdiag f hσ).1
  · filter_upwards [Filter.eventually_gt_atTop 0] with σ hσ
    have hhi := (offDiagCohesion_gaussianOffDiag_sandwich hp hdiag f hσ).2
    convert hhi using 2
    dsimp only [C, m]
    ring

end CohesionVarianceLimit

section ErratumCounterexample

/-- **Erratum counterexample for `\label{prop:var}`**: on `ι = Fin 2` with `x = ![0, 1]`,
`w = pointMassKernel id`, and embeddings `f = ![0, 0]` vs `f' = ![0, 2]`:
1. The true wide-Gaussian limits of `2 * σ^2 * (H(w, q_σ) - log 2)` (and `σ^2` without factor `2`)
   equal `cohesionVarianceLoss w f = 0` and `cohesionVarianceLoss w f' = -2`.
2. The paper's literal formula `(2⁻¹ * ∑ i j, w i j * ‖f i - f j‖²) - 2 * sampleVariance x` gives
   `-(1 / 2)` for BOTH `f` and `f'`, so no `f`-independent additive constant reconciles the two.
3. With `gaussianKernelOffDiag`, `q 0 0 = 0` while `w 0 0 = 1`, so `w(· | 0)` is not absolutely
   continuous with respect to `q(· | 0)` and `InformationTheory.klDiv` equals `⊤` (`+∞`) for
   every `σ : ℝ`. -/
theorem prop_var_literal_counterexample :
    let x : Fin 2 → ℝ := ![0, 1]
    let f : Fin 2 → ℝ := ![0, 0]
    let f' : Fin 2 → ℝ := ![0, 2]
    let w : Fin 2 → Fin 2 → ℝ := pointMassKernel id
    let lit : (Fin 2 → ℝ) → ℝ := fun g ↦
      (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ i : Fin 2, ∑ j : Fin 2, w i j * ‖g i - g j‖ ^ 2 -
        2 * sampleVariance x
    Filter.Tendsto
        (fun σ : ℝ ↦ 2 * σ ^ 2 *
          (iconAvgCrossEntropy w (gaussianKernel f (fun _ ↦ σ)) - Real.log 2))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun σ : ℝ ↦ σ ^ 2 *
          (iconAvgCrossEntropy w
            (expScoreKernel (fun _ ↦ Finset.univ) (fun i j ↦ -(‖f i - f j‖ ^ 2) / σ ^ 2)) -
            Real.log 2))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun σ : ℝ ↦ 2 * σ ^ 2 *
          (iconAvgCrossEntropy w (gaussianKernel f' (fun _ ↦ σ)) - Real.log 2))
        Filter.atTop (nhds (-2)) ∧
      lit f = -(1 / 2) ∧ lit f' = -(1 / 2) ∧
      (∀ C : ℝ, ¬ (0 = lit f + C ∧ -2 = lit f' + C)) ∧
      (∀ σ : ℝ, gaussianKernelOffDiag f (fun _ ↦ σ) 0 0 = 0 ∧ w 0 0 = 1) ∧
      ∀ σ : ℝ,
        InformationTheory.klDiv
          (condProbToPMF (isRowStochasticCond_pointMassKernel (id : Fin 2 → Fin 2)) 0).toMeasure
          (condProbToPMF (isRowStochasticCond_gaussianKernelOffDiag f (fun _ ↦ σ)) 0).toMeasure =
          ⊤ := by
  intro x f f' w lit
  have hw : IsRowStochasticCond w := isRowStochasticCond_pointMassKernel id
  have hx_var : 2 * sampleVariance x = 1 / 2 := by
    rw [two_mul_sampleVariance_eq_inv_sq_sum_pairwise]; simp [x, Fin.sum_univ_two]; norm_num
  have hf_var : 2 * sampleVariance f = 0 := by
    rw [two_mul_sampleVariance_eq_inv_sq_sum_pairwise]; simp [f, Fin.sum_univ_two]
  have hf'_var : 2 * sampleVariance f' = 2 := by
    rw [two_mul_sampleVariance_eq_inv_sq_sum_pairwise]; simp [f', Fin.sum_univ_two]; norm_num
  have hw_zero : ∀ g : Fin 2 → ℝ, ∑ i : Fin 2, ∑ j : Fin 2, w i j * ‖g i - g j‖ ^ 2 = 0 :=
    fun g ↦ by simp [w, pointMassKernel_apply]
  have hf_cv : cohesionVarianceLoss w f = 0 := by
    rw [cohesionVarianceLoss_def, hw_zero, mul_zero, zero_sub, hf_var, neg_zero]
  have hf'_cv : cohesionVarianceLoss w f' = -2 := by
    rw [cohesionVarianceLoss_def, hw_zero, mul_zero, zero_sub, hf'_var]
  have hlim_f := tendsto_cohesionVariance_gaussian hw f
  have hlim_f_exp := tendsto_cohesionVariance_expSq hw f
  have hlim_f' := tendsto_cohesionVariance_gaussian hw f'
  simp only [Fintype.card_fin, Nat.cast_ofNat, hf_cv, hf'_cv] at hlim_f hlim_f_exp hlim_f'
  have hlit_f : lit f = -(1 / 2) := by dsimp only [lit]; rw [hw_zero, mul_zero, zero_sub, hx_var]
  have hlit_f' : lit f' = -(1 / 2) := by
    dsimp only [lit]; rw [hw_zero, mul_zero, zero_sub, hx_var]
  refine ⟨hlim_f, hlim_f_exp, hlim_f', hlit_f, hlit_f', ?_, ?_, ?_⟩
  · intro C ⟨h1, h2⟩; linarith
  · intro σ; exact ⟨gaussianKernelOffDiag_self f _ 0, by simp [w, pointMassKernel_apply]⟩
  · intro σ
    refine InformationTheory.klDiv_of_not_ac fun h_ac ↦ ?_
    have hq0 :
        (condProbToPMF (isRowStochasticCond_gaussianKernelOffDiag f (fun _ ↦ σ)) 0).toMeasure
          {0} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 0)]
      simp [condProbToPMF_apply, gaussianKernelOffDiag_self]
    have hp0 := h_ac hq0
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 0)] at hp0
    simp [condProbToPMF_apply, pointMassKernel_apply] at hp0

end ErratumCounterexample

section PCA

variable {ι E : Type*} [Fintype ι]

/-- Specialization of `cohesionVarianceLoss` to the point-mass supervisory kernel `p(j|i) =
1[j = i]`: `cohesionVarianceLoss (pointMassKernel id) f = -2 * sampleVariance f`. -/
theorem cohesionVarianceLoss_pointMassKernel [DecidableEq ι] [NormedAddCommGroup E]
    [Module ℝ E] (f : ι → E) :
    cohesionVarianceLoss (pointMassKernel id) f = -2 * sampleVariance f := by
  rw [cohesionVarianceLoss_def]
  have hsum : ∑ i : ι, ∑ j : ι, pointMassKernel id i j * ‖f i - f j‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [pointMassKernel_apply]
    split_ifs with hji
    · rw [hji]; simp
    · simp
  rw [hsum, mul_zero, zero_sub]
  ring

/-- Wide-Gaussian I-Con loss convergence for PCA: with
`p = pointMassKernel id`,
`2 * σ^2 * (iconAvgLoss p (gaussianKernel f _) - log |ι|) → -2 * sampleVariance f`. -/
theorem tendsto_pca_iconAvgLoss [Nonempty ι] [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : ι → E) :
    Filter.Tendsto
      (fun σ : ℝ ↦ 2 * σ ^ 2 *
        (iconAvgLoss (pointMassKernel id) (gaussianKernel f (fun _ ↦ σ)) -
          Real.log (Fintype.card ι)))
      Filter.atTop (nhds (-2 * sampleVariance f)) := by
  have h := tendsto_cohesionVariance_iconAvgLoss_gaussian
    (isRowStochasticCond_pointMassKernel (id : ι → ι)) f
  have hent : iconAvgEntropy (pointMassKernel (id : ι → ι)) = 0 := by
    rw [iconAvgEntropy_def, iconEntropy_pointMassKernel, mul_zero]
  simpa [hent, cohesionVarianceLoss_pointMassKernel] using h

/-- Centered empirical covariance matrix `S_{ab} = |ι|⁻¹ ∑ i (x_i - x̄)_a (x_i - x̄)_b`. -/
noncomputable def empiricalCov {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i - sampleMeanVec x) a *
    (x i - sampleMeanVec x) b

lemma empiricalCov_def {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) :
    empiricalCov x = Matrix.of fun a b ↦ (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, (x i - sampleMeanVec x) a * (x i - sampleMeanVec x) b := by
  rfl

@[simp, grind =]
lemma empiricalCov_apply {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    empiricalCov x a b = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, (x i - sampleMeanVec x) a * (x i - sampleMeanVec x) b := by
  rfl

theorem empiricalCov_isHermitian {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) :
    (empiricalCov x).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, empiricalCov_apply, mul_comm]

/-- When `x` is centered (`sampleMeanVec x = 0`), `empiricalCov x` is the averaged outer product
`|ι|⁻¹ • ∑ i, vecMulVec (x i) (x i)`. -/
theorem empiricalCov_eq_vecMulVec_of_centered {d : ℕ} {x : ι → EuclideanSpace ℝ (Fin d)}
    (hx : sampleMeanVec x = 0) :
    empiricalCov x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, Matrix.vecMulVec (x i) (x i) := by
  ext a b
  simp [empiricalCov_apply, hx, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Top-`m` orthogonal linear projection of `v ∈ ℝ^d` under `Q : Matrix (Fin d) (Fin d) ℝ`,
landing in `EuclideanSpace ℝ (Fin m)`. -/
def orthogonalProj {d m : ℕ} (hm : m ≤ d) (Q : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun r : Fin m ↦ (Q *ᵥ v) (Fin.castLE hm r))

lemma orthogonalProj_def {d m : ℕ} (hm : m ≤ d) (Q : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    orthogonalProj hm Q v = WithLp.toLp 2 (fun r : Fin m ↦ (Q *ᵥ v) (Fin.castLE hm r)) := by rfl

@[simp, grind =]
lemma orthogonalProj_apply {d m : ℕ} (hm : m ≤ d) (Q : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    orthogonalProj hm Q v r = (Q *ᵥ v) (Fin.castLE hm r) := by rfl

/-- Exact variance identity under orthogonal linear projection:
`sampleVariance (orthogonalProj hm Q ∘ x)` equals the prefix sum
`∑ r < m, Matrix.pcaCompVec (empiricalCov x) Q r`. -/
theorem sampleVariance_orthogonalProj {d m : ℕ} (hm : m ≤ d)
    (x : ι → EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ) :
    sampleVariance (fun i ↦ orthogonalProj hm Q (x i)) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.1 < m),
        Matrix.pcaCompVec (empiricalCov x) Q r := by
  let f : ι → EuclideanSpace ℝ (Fin m) := fun i ↦ orthogonalProj hm Q (x i)
  have hmean : ∀ r : Fin m,
      sampleMeanVec f r = (Q *ᵥ (sampleMeanVec x).ofLp) (Fin.castLE hm r) := by
    intro r
    rw [sampleMeanVec_def f, sampleMeanVec_def x]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, WithLp.ofLp_sum,
      Finset.sum_apply, f, orthogonalProj_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    ring
  have hdev : ∀ i : ι, ∀ r : Fin m,
      (f i - sampleMeanVec f) r = (Q *ᵥ (x i - sampleMeanVec x).ofLp) (Fin.castLE hm r) :=
    fun i r ↦ by
      rw [PiLp.sub_apply, orthogonalProj_apply, hmean r]
      simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_sub, Pi.sub_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hnorm : ∀ i : ι,
      ‖f i - sampleMeanVec f‖ ^ 2 =
        ∑ r : Fin m, ((Q *ᵥ (x i - sampleMeanVec x).ofLp) (Fin.castLE hm r)) ^ 2 := fun i ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, hdev i r]
  have hcomp : ∀ a : Fin d,
      Matrix.pcaCompVec (empiricalCov x) Q a =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((Q *ᵥ (x i - sampleMeanVec x).ofLp) a) ^ 2 :=
    fun a ↦ by
      rw [Matrix.pcaCompVec_apply, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, empiricalCov_apply]
      have hexp : ∀ i : ι,
          ((Q *ᵥ (x i - sampleMeanVec x).ofLp) a) ^ 2 =
            ∑ b : Fin d, ∑ c : Fin d, Q a b *
              ((x i - sampleMeanVec x) b * (x i - sampleMeanVec x) c) * Q a c := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      simp_rw [hexp]
      calc
        ∑ c : Fin d, (∑ b : Fin d, Q a b *
            ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
              (x i - sampleMeanVec x) b * (x i - sampleMeanVec x) c)) * Q a c
            = (Fintype.card ι : ℝ)⁻¹ * ∑ c : Fin d, ∑ b : Fin d, ∑ i : ι, Q a b *
                ((x i - sampleMeanVec x) b * (x i - sampleMeanVec x) c) * Q a c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          have hpull : ∀ i : ι, Q a b * ((Fintype.card ι : ℝ)⁻¹ *
              ((x i - sampleMeanVec x) b * (x i - sampleMeanVec x) c)) * Q a c =
            (Fintype.card ι : ℝ)⁻¹ * (Q a b *
              ((x i - sampleMeanVec x) b * (x i - sampleMeanVec x) c) * Q a c) :=
            fun i ↦ by ring
          simp_rw [hpull, ← Finset.mul_sum]
        _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ b : Fin d, ∑ c : Fin d, Q a b *
              ((x i - sampleMeanVec x) b * (x i - sampleMeanVec x) c) * Q a c := by
          congr 1
          calc
            ∑ c : Fin d, ∑ b : Fin d, ∑ i : ι, Q a b *
                ((x i - sampleMeanVec x) b * (x i - sampleMeanVec x) c) * Q a c
                = ∑ c : Fin d, ∑ i : ι, ∑ b : Fin d, Q a b *
                    ((x i - sampleMeanVec x) b * (x i - sampleMeanVec x) c) * Q a c :=
              Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
            _ = ∑ i : ι, ∑ c : Fin d, ∑ b : Fin d, Q a b *
                  ((x i - sampleMeanVec x) b * (x i - sampleMeanVec x) c) * Q a c :=
              Finset.sum_comm
            _ = ∑ i : ι, ∑ b : Fin d, ∑ c : Fin d, Q a b *
                  ((x i - sampleMeanVec x) b * (x i - sampleMeanVec x) c) * Q a c :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  change sampleVariance f = _
  rw [sampleVariance_def]
  simp_rw [hnorm]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hbij :
      ∑ r : Fin m, (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ((Q *ᵥ (x i - sampleMeanVec x).ofLp) (Fin.castLE hm r)) ^ 2 =
        ∑ a ∈ Finset.univ.filter (fun r : Fin d ↦ r.1 < m),
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((Q *ᵥ (x i - sampleMeanVec x).ofLp) a) ^ 2 := by
    refine Finset.sum_bij (fun r _ ↦ Fin.castLE hm r)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (@Fin.val d) h))
      (fun a ha ↦ ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  exact Finset.sum_congr rfl fun a _ ↦ (hcomp a).symm

/-- **PCA as an asymptotic instance of I-Con**:
for any sorted eigendecomposition `IsSortedEigenDecomp (empiricalCov x) lam U`,
1. Minimizing the I-Con wide-Gaussian PCA objective `cohesionVarianceLoss (pointMassKernel id)`
   over orthogonal projections `Q ∈ orthogonalGroup (Fin d) ℝ` is bounded below by
   `-2 * ∑ r < m, lam r`.
2. Equality is attained at the PCA eigenvector matrix `Q = Uᵀ`, where the wide-Gaussian I-Con
   limit converges to `-2 * ∑ r < m, lam r`. -/
theorem pca_projection_optimal [Nonempty ι] [DecidableEq ι] {d m : ℕ} (hm : m ≤ d)
    (x : ι → EuclideanSpace ℝ (Fin d)) {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (empiricalCov x) lam U) :
    (∀ Q : Matrix (Fin d) (Fin d) ℝ, Q ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      -2 * ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.1 < m), lam r ≤
        cohesionVarianceLoss (pointMassKernel id) (fun i ↦ orthogonalProj hm Q (x i))) ∧
    Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
    cohesionVarianceLoss (pointMassKernel id) (fun i ↦ orthogonalProj hm Uᵀ (x i)) =
      -2 * ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.1 < m), lam r ∧
    ∀ Q : Matrix (Fin d) (Fin d) ℝ,
      Filter.Tendsto
        (fun σ : ℝ ↦ 2 * σ ^ 2 *
          (iconAvgLoss (pointMassKernel id)
            (gaussianKernel (fun i ↦ orthogonalProj hm Q (x i)) (fun _ ↦ σ)) -
            Real.log (Fintype.card ι)))
        Filter.atTop
        (nhds (-2 * ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.1 < m),
          Matrix.pcaCompVec (empiricalCov x) Q r)) := by
  have hUt : Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    have hU := heig.1
    rw [Matrix.mem_orthogonalGroup_iff'] at hU
    rwa [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  refine ⟨fun Q hQ ↦ ?_, hUt, ?_, fun Q ↦ ?_⟩
  · rw [cohesionVarianceLoss_pointMassKernel, sampleVariance_orthogonalProj hm x Q]
    have hle := heig.pcaCompVec_prefix_sum_le hQ hm
    linarith
  · rw [cohesionVarianceLoss_pointMassKernel, sampleVariance_orthogonalProj hm x Uᵀ,
      heig.pcaCompVec_transpose]
  · simpa [sampleVariance_orthogonalProj hm x Q] using
      tendsto_pca_iconAvgLoss (fun i ↦ orthogonalProj hm Q (x i))

/-- Existence form of `pca_projection_optimal`: every finite dataset `x` in `ℝ^d` admits a sorted
eigendecomposition of `empiricalCov x` minimizing the wide-Gaussian I-Con PCA objective over all
orthogonal `m`-dimensional projections. -/
theorem exists_pca_projection_optimal [Nonempty ι] [DecidableEq ι] {d m : ℕ} (hm : m ≤ d)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    ∃ (lam : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ),
      Matrix.IsSortedEigenDecomp (empiricalCov x) lam U ∧
      Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      cohesionVarianceLoss (pointMassKernel id) (fun i ↦ orthogonalProj hm Uᵀ (x i)) =
        -2 * ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.1 < m), lam r ∧
      ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q ∈ Matrix.orthogonalGroup (Fin d) ℝ →
        cohesionVarianceLoss (pointMassKernel id) (fun i ↦ orthogonalProj hm Uᵀ (x i)) ≤
          cohesionVarianceLoss (pointMassKernel id) (fun i ↦ orthogonalProj hm Q (x i)) := by
  obtain ⟨lam, U, heig⟩ := (empiricalCov_isHermitian x).exists_isSortedEigenDecomp
  obtain ⟨hopt, hUt, heq, _⟩ := pca_projection_optimal hm x heig
  refine ⟨lam, U, heig, hUt, heq, fun Q hQ ↦ ?_⟩
  rw [heq]
  exact hopt Q hQ

end PCA

end Papers.arxiv_2504_16929
