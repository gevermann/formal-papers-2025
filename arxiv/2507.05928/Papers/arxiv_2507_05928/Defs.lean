module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Matvei Zhukov, "Sharp
   constants relating the sub-Gaussian norm and the sub-Gaussian parameter", arXiv:2507.05928,
   https://arxiv.org/abs/2507.05928, DOI: https://doi.org/10.1214/26-ecp761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SubgaussianParam

/-!
# Moment Sets, Uniform Integrability Tail Bounds, and Gradient Matrix Independence

Foundational definitions, convexity, tail/uniform-integrability estimates, and non-singularity of
the three-point gradient matrix for optimal sub-Gaussian constant bounds on centered real laws.

## Main declarations

* `Papers.arxiv_2507_05928.momentSet`, `Papers.arxiv_2507_05928.momentSet_def`,
  `Papers.arxiv_2507_05928.mem_momentSet_iff`,
  `Papers.arxiv_2507_05928.integrable_exp_sq_of_lintegral_exp_sq_le`,
  `Papers.arxiv_2507_05928.lintegral_exp_sq_le_two_iff_integral`,
  `Papers.arxiv_2507_05928.mem_momentSet_iff_integral_exp_sq_le_two`,
  `Papers.arxiv_2507_05928.mem_momentSet_iff_eOrliczPsiNorm_le_one`,
  `Papers.arxiv_2507_05928.integrable_id_of_lintegral_exp_sq_le_two`,
  `Papers.arxiv_2507_05928.integrable_id_of_mem_momentSet`,
  `Papers.arxiv_2507_05928.integrable_exp_mul_of_lintegral_exp_sq_le_two`,
  `Papers.arxiv_2507_05928.convex_coe_momentSet`: Centered $\psi_2$-unit-ball probability laws,
  integrability and Orlicz characterizations, and $\mathbb{R}_{\ge 0}$-convexity.
* `Papers.arxiv_2507_05928.finiteSupportMomentSet`,
  `Papers.arxiv_2507_05928.finiteSupportMomentSet_def`,
  `Papers.arxiv_2507_05928.mem_finiteSupportMomentSet_iff`,
  `Papers.arxiv_2507_05928.finiteSupportMomentSet_subset`,
  `Papers.arxiv_2507_05928.finiteSupportMomentSet_zero_eq`,
  `Papers.arxiv_2507_05928.diracZeroProb`, `Papers.arxiv_2507_05928.diracZeroProb_def`,
  `Papers.arxiv_2507_05928.coe_diracZeroProb`,
  `Papers.arxiv_2507_05928.diracZeroProb_mem_momentSet`,
  `Papers.arxiv_2507_05928.finiteSupportMomentSet_one_eq`,
  `Papers.arxiv_2507_05928.binaryCenteredMeasure_mem_finiteSupportMomentSet_two`,
  `Papers.arxiv_2507_05928.gaussianReal_zero_three_eighths_mem_momentSet`,
  `Papers.arxiv_2507_05928.binaryCenteredMeasure_ne_diracZeroProb`,
  `Papers.arxiv_2507_05928.gaussianReal_zero_three_eighths_ne_diracZeroProb`: Finite-support
  moment sets and non-degenerate binary/Gaussian witnesses.
* `Papers.arxiv_2507_05928.measureMGF`, `Papers.arxiv_2507_05928.measureMGF_def`,
  `Papers.arxiv_2507_05928.measureMGF_zero`, `Papers.arxiv_2507_05928.measureMGF_diracZeroProb`,
  `Papers.arxiv_2507_05928.measureMGF_pos_of_lintegral_exp_sq_le_two`,
  `Papers.arxiv_2507_05928.one_le_measureMGF_of_mem_momentSet`,
  `Papers.arxiv_2507_05928.bddAbove_image_measureMGF_momentSet`: Measure-level moment-generating
  function, Jensen lower bound, and uniform upper boundedness on `momentSet`.
* `Papers.arxiv_2507_05928.momentSubgaussianParam`,
  `Papers.arxiv_2507_05928.momentSubgaussianParam_def`,
  `Papers.arxiv_2507_05928.rmomentSubgaussianParam`,
  `Papers.arxiv_2507_05928.rmomentSubgaussianParam_def`,
  `Papers.arxiv_2507_05928.rmomentSubgaussianParam_eq_toReal`,
  `Papers.arxiv_2507_05928.rmomentSubgaussianParam_nonneg`,
  `Papers.arxiv_2507_05928.momentSubgaussianParam_le_iff`,
  `Papers.arxiv_2507_05928.momentSubgaussianParam_le_iff_forall_measureMGF`,
  `Papers.arxiv_2507_05928.measureMGF_le_exp_of_momentSubgaussianParam_le`: Sub-Gaussian parameter
  wrappers and MGF characterizations on `ProbabilityMeasure ℝ`.
* `Papers.arxiv_2507_05928.integrable_exp_abs_mul_of_lintegral_exp_sq_le_two`,
  `Papers.arxiv_2507_05928.integral_indicator_exp_abs_mul_le`,
  `Papers.arxiv_2507_05928.integral_indicator_exp_abs_mul_le_of_integrable`,
  `Papers.arxiv_2507_05928.integral_indicator_abs_le`,
  `Papers.arxiv_2507_05928.integral_indicator_abs_le_of_integrable`: Uniform tail integrability
  bounds for $\exp(|s x|)$ and $|x|$ under $\int \exp(x^2)\,d\mu \le 2$.
* `Papers.arxiv_2507_05928.gradMomentMatrix`, `Papers.arxiv_2507_05928.gradMomentMatrix_def`,
  `Papers.arxiv_2507_05928.gradMomentMatrix_apply`,
  `Papers.arxiv_2507_05928.gradMomentMatrix_apply_zero`,
  `Papers.arxiv_2507_05928.gradMomentMatrix_apply_one`,
  `Papers.arxiv_2507_05928.gradMomentMatrix_apply_two`,
  `Papers.arxiv_2507_05928.linearIndependent_rows_gradMomentMatrix`,
  `Papers.arxiv_2507_05928.isUnit_gradMomentMatrix_iff`,
  `Papers.arxiv_2507_05928.det_gradMomentMatrix_ne_zero_iff`: Invertibility and row linear
  independence of the $3 \times 3$ gradient matrix $(1, x_j, \exp(x_j^2))$.

## Source correspondence

`Paper.tex`:
* `\label{eq:MomentSet}`: `momentSet`, `momentSet_def`, `mem_momentSet_iff`,
  `integrable_exp_sq_of_lintegral_exp_sq_le`, `lintegral_exp_sq_le_two_iff_integral`,
  `mem_momentSet_iff_integral_exp_sq_le_two`, `mem_momentSet_iff_eOrliczPsiNorm_le_one`,
  `integrable_id_of_lintegral_exp_sq_le_two`, `integrable_id_of_mem_momentSet`,
  `integrable_exp_mul_of_lintegral_exp_sq_le_two`, `convex_coe_momentSet`.
* `\label{eq:MomentSetFinite}`: `finiteSupportMomentSet`, `finiteSupportMomentSet_def`,
  `mem_finiteSupportMomentSet_iff`, `finiteSupportMomentSet_subset`,
  `finiteSupportMomentSet_zero_eq`, `diracZeroProb`, `finiteSupportMomentSet_one_eq`,
  `binaryCenteredMeasure_mem_finiteSupportMomentSet_two`,
  `gaussianReal_zero_three_eighths_mem_momentSet`.
* `\label{sec:UpperBoundForBinaryDistributions}`: `measureMGF`, `measureMGF_def`,
  `measureMGF_zero`, `measureMGF_diracZeroProb`,
  `measureMGF_pos_of_lintegral_exp_sq_le_two`, `one_le_measureMGF_of_mem_momentSet`,
  `bddAbove_image_measureMGF_momentSet`, `momentSubgaussianParam`, `rmomentSubgaussianParam`,
  `momentSubgaussianParam_le_iff`, `momentSubgaussianParam_le_iff_forall_measureMGF`,
  `measureMGF_le_exp_of_momentSubgaussianParam_le`.
* `\label{the:UI}` (`\eqref{eq:ExponentialUI}`, `\eqref{eq:1stMomentUI}`):
  `integrable_exp_abs_mul_of_lintegral_exp_sq_le_two`, `integral_indicator_exp_abs_mul_le`,
  `integral_indicator_exp_abs_mul_le_of_integrable`, `integral_indicator_abs_le`,
  `integral_indicator_abs_le_of_integrable`.
* `\label{the:LinIndGradients}`: `gradMomentMatrix`, `gradMomentMatrix_def`,
  `gradMomentMatrix_apply`, `gradMomentMatrix_apply_zero`, `gradMomentMatrix_apply_one`,
  `gradMomentMatrix_apply_two`, `linearIndependent_rows_gradMomentMatrix`,
  `isUnit_gradMomentMatrix_iff`, `det_gradMomentMatrix_ne_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2507_05928

/-! ### Centered $\psi_2$-unit-ball moment set -/

section MomentSet

/-- The set of centered probability measures $\mu$ on $\mathbb{R}$ satisfying
$\int \exp(x^2)\,d\mu \le 2$ (equivalently $\| \mathrm{id} \|_{\psi_2} \le 1$). -/
def momentSet : Set (ProbabilityMeasure ℝ) :=
  {μ | ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ : Measure ℝ) ≤ 2 ∧
    ∫ x : ℝ, x ∂(μ : Measure ℝ) = 0}

/-- Definitional expansion of `momentSet`. -/
lemma momentSet_def :
    momentSet = {μ : ProbabilityMeasure ℝ |
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ : Measure ℝ) ≤ 2 ∧
        ∫ x : ℝ, x ∂(μ : Measure ℝ) = 0} := rfl

/-- Membership characterization for `momentSet`. -/
@[simp, grind =]
theorem mem_momentSet_iff {μ : ProbabilityMeasure ℝ} :
    μ ∈ momentSet ↔
      ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ : Measure ℝ) ≤ 2 ∧
        ∫ x : ℝ, x ∂(μ : Measure ℝ) = 0 := Iff.rfl

/-- Any measure whose extended integral of $\exp(x^2)$ is bounded by a finite `C < ⊤` has
Bochner-integrable `x ↦ exp (x ^ 2)`. -/
theorem integrable_exp_sq_of_lintegral_exp_sq_le {μ : Measure ℝ} {C : ℝ≥0∞}
    (h : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂μ ≤ C) (hC : C < ⊤) :
    Integrable (fun x : ℝ ↦ Real.exp (x ^ 2)) μ :=
  ⟨(Real.continuous_exp.comp (continuous_pow 2)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mpr
      (h.trans_lt hC)⟩

/-- Equivalence between the extended and Bochner integral bounds $\le 2$ for `x ↦ exp (x ^ 2)`
under Bochner integrability. -/
theorem lintegral_exp_sq_le_two_iff_integral {μ : Measure ℝ}
    (hint : Integrable (fun x : ℝ ↦ Real.exp (x ^ 2)) μ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂μ ≤ 2 ↔
      ∫ x : ℝ, Real.exp (x ^ 2) ∂μ ≤ 2 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_ofNat, ENNReal.ofReal_le_ofReal_iff zero_le_two]

/-- Bochner-integral characterization of membership in `momentSet`. -/
theorem mem_momentSet_iff_integral_exp_sq_le_two {μ : ProbabilityMeasure ℝ} :
    μ ∈ momentSet ↔
      Integrable (fun x : ℝ ↦ Real.exp (x ^ 2)) (μ : Measure ℝ) ∧
        ∫ x : ℝ, Real.exp (x ^ 2) ∂(μ : Measure ℝ) ≤ 2 ∧
        ∫ x : ℝ, x ∂(μ : Measure ℝ) = 0 := by
  rw [mem_momentSet_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hint, h1, h2⟩ ↦ ?_⟩
  · have hint := integrable_exp_sq_of_lintegral_exp_sq_le h1 ENNReal.ofNat_lt_top
    exact ⟨hint, (lintegral_exp_sq_le_two_iff_integral hint).mp h1, h2⟩
  · exact ⟨(lintegral_exp_sq_le_two_iff_integral hint).mpr h1, h2⟩

/-- Orlicz-norm characterization of membership in `momentSet`:
`eOrliczPsiNorm 2 id μ ≤ 1` and mean zero. -/
theorem mem_momentSet_iff_eOrliczPsiNorm_le_one {μ : ProbabilityMeasure ℝ} :
    μ ∈ momentSet ↔
      eOrliczPsiNorm 2 (id : ℝ → ℝ) (μ : Measure ℝ) ≤ 1 ∧
        ∫ x : ℝ, x ∂(μ : Measure ℝ) = 0 := by
  rw [mem_momentSet_iff, ← ENNReal.coe_one,
    eOrliczPsiNorm_two_le_coe_iff_lintegral aestronglyMeasurable_id zero_lt_one]
  simp

private lemma abs_le_exp_sq (x : ℝ) : |x| ≤ Real.exp (x ^ 2) := by
  have h1 : |x| ≤ 1 + x ^ 2 := by
    rcases le_total |x| 1 with h | h
    · linarith [sq_nonneg x]
    · have : |x| ≤ |x| ^ 2 := by nlinarith
      rw [sq_abs] at this
      linarith
  exact h1.trans (by linarith [Real.add_one_le_exp (x ^ 2)])

private lemma exp_abs_mul_le_exp_sq (s x : ℝ) :
    Real.exp |s * x| ≤ Real.exp (s ^ 2 / 4) * Real.exp (x ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hsq : 0 ≤ (|x| - |s| / 2) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs] at hsq
  nlinarith [sq_abs s, abs_mul s x]

/-- A measure with extended `exp (x ^ 2)` integral at most `2` has Bochner-integrable identity
function. -/
theorem integrable_id_of_lintegral_exp_sq_le_two {μ : Measure ℝ}
    (h : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂μ ≤ 2) :
    Integrable (fun x : ℝ ↦ x) μ :=
  (integrable_exp_sq_of_lintegral_exp_sq_le h ENNReal.ofNat_lt_top).mono'
    aestronglyMeasurable_id (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_le_exp_sq x)

/-- Every measure in `momentSet` has Bochner-integrable identity function. -/
theorem integrable_id_of_mem_momentSet {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ momentSet) :
    Integrable (fun x : ℝ ↦ x) (μ : Measure ℝ) :=
  integrable_id_of_lintegral_exp_sq_le_two hμ.1

/-- For any measure with extended `exp (x ^ 2)` integral at most `2` and any `s : ℝ`,
`x ↦ exp |s * x|` is Bochner integrable. -/
theorem integrable_exp_abs_mul_of_lintegral_exp_sq_le_two {μ : Measure ℝ}
    (hμ : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂μ ≤ 2) (s : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp |s * x|) μ := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp |s * x|) μ :=
    (Real.continuous_exp.comp
      (continuous_abs.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  refine ((integrable_exp_sq_of_lintegral_exp_sq_le hμ ENNReal.ofNat_lt_top).const_mul
    (Real.exp (s ^ 2 / 4))).mono' hm (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_abs_mul_le_exp_sq s x

/-- For any measure with extended `exp (x ^ 2)` integral at most `2` and any `s : ℝ`,
`x ↦ exp (s * x)` is Bochner integrable. -/
theorem integrable_exp_mul_of_lintegral_exp_sq_le_two {μ : Measure ℝ}
    (h : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂μ ≤ 2) (s : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ :=
  (integrable_exp_abs_mul_of_lintegral_exp_sq_le_two h s).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact le_abs_self _)

/-- The image of `momentSet` in `Measure ℝ` is $\mathbb{R}_{\ge 0}$-convex. -/
theorem convex_coe_momentSet :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure ℝ → Measure ℝ) '' momentSet) := by
  rw [convex_iff_add_mem]
  rintro m₁ ⟨μ₁, hμ₁, rfl⟩ m₂ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
  let m : Measure ℝ := a • (μ₁ : Measure ℝ) + b • (μ₂ : Measure ℝ)
  have hprob : IsProbabilityMeasure m := ⟨by
    simp only [m, add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one]
    rw [← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
  refine ⟨⟨m, hprob⟩, ⟨?_, ?_⟩, rfl⟩
  · change ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂m ≤ 2
    simp only [m, lintegral_add_measure, ← Measure.coe_nnreal_smul, lintegral_smul_measure]
    have h1 := mul_le_mul_of_nonneg_left hμ₁.1 (zero_le (a := (a : ℝ≥0∞)))
    have h2 := mul_le_mul_of_nonneg_left hμ₂.1 (zero_le (a := (b : ℝ≥0∞)))
    calc (a : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ₁ : Measure ℝ) +
          (b : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ₂ : Measure ℝ)
        ≤ (a : ℝ≥0∞) * 2 + (b : ℝ≥0∞) * 2 := add_le_add h1 h2
      _ = ((a + b : ℝ≥0) : ℝ≥0∞) * 2 := by rw [← add_mul, ENNReal.coe_add]
      _ = 2 := by rw [hab, ENNReal.coe_one, one_mul]
  · change ∫ x : ℝ, x ∂m = 0
    have hi₁ : Integrable (fun x : ℝ ↦ x) (a • (μ₁ : Measure ℝ)) := by
      rw [← Measure.coe_nnreal_smul]
      exact (integrable_id_of_mem_momentSet hμ₁).smul_measure ENNReal.coe_ne_top
    have hi₂ : Integrable (fun x : ℝ ↦ x) (b • (μ₂ : Measure ℝ)) := by
      rw [← Measure.coe_nnreal_smul]
      exact (integrable_id_of_mem_momentSet hμ₂).smul_measure ENNReal.coe_ne_top
    dsimp only [m]
    rw [integral_add_measure hi₁ hi₂, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
      integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal, ENNReal.coe_toReal,
      hμ₁.2, hμ₂.2, smul_zero, smul_zero, add_zero]

end MomentSet

/-! ### Finite-support moment sets and witnesses -/

section FiniteSupportMomentSet

/-- The subset of `momentSet` consisting of probability measures supported on
`m` distinct points with strictly positive weights. -/
def finiteSupportMomentSet (m : ℕ) : Set (ProbabilityMeasure ℝ) :=
  {μ ∈ momentSet | ∃ (p x : Fin m → ℝ), Function.Injective x ∧ (∀ i, 0 < p i) ∧
    (μ : Measure ℝ) = ∑ i : Fin m, ENNReal.ofReal (p i) • Measure.dirac (x i)}

/-- Definitional expansion of `finiteSupportMomentSet`. -/
lemma finiteSupportMomentSet_def (m : ℕ) :
    finiteSupportMomentSet m =
      {μ ∈ momentSet | ∃ (p x : Fin m → ℝ), Function.Injective x ∧ (∀ i, 0 < p i) ∧
        (μ : Measure ℝ) = ∑ i : Fin m, ENNReal.ofReal (p i) • Measure.dirac (x i)} := rfl

/-- Membership characterization for `finiteSupportMomentSet`. -/
theorem mem_finiteSupportMomentSet_iff {m : ℕ} {μ : ProbabilityMeasure ℝ} :
    μ ∈ finiteSupportMomentSet m ↔
      μ ∈ momentSet ∧ ∃ (p x : Fin m → ℝ), Function.Injective x ∧ (∀ i, 0 < p i) ∧
        (μ : Measure ℝ) = ∑ i : Fin m, ENNReal.ofReal (p i) • Measure.dirac (x i) := Iff.rfl

/-- Inclusion of `finiteSupportMomentSet m` in `momentSet`. -/
theorem finiteSupportMomentSet_subset (m : ℕ) : finiteSupportMomentSet m ⊆ momentSet :=
  fun _ h ↦ h.1

/-- No probability measure in `momentSet` has support of size `0`. -/
theorem finiteSupportMomentSet_zero_eq : finiteSupportMomentSet 0 = ∅ := by
  ext μ
  simp only [mem_finiteSupportMomentSet_iff, Set.mem_empty_iff_false, iff_false, not_and,
    not_exists]
  intro _ p x _ _ hsum
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  have h1 : (1 : ℝ≥0∞) = 0 := by simpa [hsum] using (measure_univ : (μ : Measure ℝ) univ = 1).symm
  exact one_ne_zero h1

/-- The Dirac probability measure at `0 : ℝ`. -/
def diracZeroProb : ProbabilityMeasure ℝ := (Measure.dirac (0 : ℝ)).toProbabilityMeasure

/-- Definitional expansion of `diracZeroProb`. -/
lemma diracZeroProb_def :
    diracZeroProb = (Measure.dirac (0 : ℝ)).toProbabilityMeasure := rfl

/-- Underlying measure coercion of `diracZeroProb`. -/
@[simp]
theorem coe_diracZeroProb : (diracZeroProb : Measure ℝ) = Measure.dirac 0 := rfl

/-- The Dirac measure at `0` belongs to `momentSet`. -/
theorem diracZeroProb_mem_momentSet : diracZeroProb ∈ momentSet := by
  rw [mem_momentSet_iff, coe_diracZeroProb, lintegral_dirac, integral_dirac]
  norm_num [one_le_two]

/-- The unique element of `finiteSupportMomentSet 1` is `diracZeroProb`. -/
theorem finiteSupportMomentSet_one_eq : finiteSupportMomentSet 1 = {diracZeroProb} := by
  ext μ
  rw [mem_finiteSupportMomentSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hμ, p, x, _, hp, hsum⟩ ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_one] at hsum
    have huniv : (1 : ℝ≥0∞) = ENNReal.ofReal (p 0) := by
      simpa [hsum] using (measure_univ : (μ : Measure ℝ) univ = 1).symm
    have hp0 : ENNReal.ofReal (p 0) = 1 := huniv.symm
    have hdirac : (μ : Measure ℝ) = Measure.dirac (x 0) := by rw [hsum, hp0, one_smul]
    have hx0 : x 0 = 0 := by
      have hm := hμ.2
      rwa [hdirac, integral_dirac] at hm
    apply ProbabilityMeasure.toMeasure_injective
    rw [hdirac, hx0, coe_diracZeroProb]
  · rintro rfl
    refine ⟨diracZeroProb_mem_momentSet, fun _ ↦ 1, fun _ ↦ 0,
      fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ zero_lt_one, ?_⟩
    simp

/-- Non-degenerate binary witness in `finiteSupportMomentSet 2`: the symmetric binary law on
`±√(log 2)`. -/
theorem binaryCenteredMeasure_mem_finiteSupportMomentSet_two :
    (⟨binaryCenteredMeasure 1 (√(Real.log 2)),
        isProbabilityMeasure_binaryCenteredMeasure zero_lt_one _⟩ :
      ProbabilityMeasure ℝ) ∈ finiteSupportMomentSet 2 := by
  set a : ℝ := √(Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hlog2
  have ha_sq : a ^ 2 = Real.log 2 := Real.sq_sqrt hlog2.le
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then a else -a
  have hsum : binaryCenteredMeasure 1 a =
      ∑ i : Fin 2, ENNReal.ofReal (p i) • Measure.dirac (x i) := by
    rw [binaryCenteredMeasure_def, Fin.sum_univ_two]
    norm_num [p, x]
  refine ⟨⟨?_, ?_⟩, p, x, ?_, fun _ ↦ by norm_num [p], hsum⟩
  · change ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (y ^ 2)) ∂(binaryCenteredMeasure 1 a) ≤ 2
    rw [hsum, lintegral_finsetSum_measure, Fin.sum_univ_two]
    simp only [lintegral_smul_measure, lintegral_dirac, p, x]
    have hexp : Real.exp (a ^ 2) = 2 := by rw [ha_sq, Real.exp_log two_pos]
    norm_num [neg_sq, hexp]
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · exact integral_id_binaryCenteredMeasure zero_lt_one a
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [x, Fin.isValue, Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero] at hij
      exfalso; linarith
    · simp only [x, Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.zero_eta] at hij
      exfalso; linarith
    · rfl

/-- Non-degenerate continuous witness in `momentSet`: the centered Gaussian law
`gaussianReal 0 (3 / 8)`. -/
theorem gaussianReal_zero_three_eighths_mem_momentSet :
    (gaussianReal 0 (3 / 8 : ℝ≥0)).toProbabilityMeasure ∈ momentSet := by
  rw [mem_momentSet_iff]
  refine ⟨?_, ?_⟩
  · change ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(gaussianReal 0 (3 / 8 : ℝ≥0)) ≤ 2
    have hnorm := eOrliczPsiNorm_two_id_gaussianReal_zero (3 / 8 : ℝ≥0)
    have hle : eOrliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 (3 / 8 : ℝ≥0)) ≤
        ((1 : ℝ≥0) : ℝ≥0∞) := by
      rw [hnorm]
      norm_num
    have hlint :=
      (eOrliczPsiNorm_two_le_coe_iff_lintegral aestronglyMeasurable_id zero_lt_one).mp hle
    simpa using hlint
  · change ∫ x : ℝ, x ∂(gaussianReal 0 (3 / 8 : ℝ≥0)) = 0
    exact integral_id_gaussianReal

/-- The symmetric binary witness on `±√(log 2)` is distinct from `diracZeroProb`. -/
theorem binaryCenteredMeasure_ne_diracZeroProb :
    (⟨binaryCenteredMeasure 1 (√(Real.log 2)),
        isProbabilityMeasure_binaryCenteredMeasure zero_lt_one _⟩ : ProbabilityMeasure ℝ) ≠
      diracZeroProb := by
  intro h
  have h0 := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) {0}) h
  have ha_pos : 0 < √(Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
  change binaryCenteredMeasure 1 (√(Real.log 2)) {0} = Measure.dirac (0 : ℝ) {0} at h0
  rw [binaryCenteredMeasure_def] at h0
  simp [ha_pos.ne', neg_eq_zero.not.mpr ha_pos.ne'] at h0

/-- The centered Gaussian witness `gaussianReal 0 (3 / 8)` is distinct from `diracZeroProb`. -/
theorem gaussianReal_zero_three_eighths_ne_diracZeroProb :
    (gaussianReal 0 (3 / 8 : ℝ≥0)).toProbabilityMeasure ≠ diracZeroProb := by
  intro h
  have hmgf := congrArg (fun ν : ProbabilityMeasure ℝ ↦ mgf (id : ℝ → ℝ) (ν : Measure ℝ) 1) h
  change mgf (id : ℝ → ℝ) (gaussianReal 0 (3 / 8 : ℝ≥0)) 1 =
      mgf (id : ℝ → ℝ) (Measure.dirac 0) 1 at hmgf
  rw [mgf_id_gaussianReal, mgf, integral_dirac] at hmgf
  norm_num at hmgf

end FiniteSupportMomentSet

/-! ### Measure-level MGF and sub-Gaussian parameter -/

section MeasureMGFAndSubgaussianParam

/-- Moment-generating function $M_\mu(s) = \int \exp(s x)\,\mu(dx)$ of a probability measure
$\mu$ on $\mathbb{R}$. -/
def measureMGF (μ : ProbabilityMeasure ℝ) (s : ℝ) : ℝ :=
  mgf (id : ℝ → ℝ) (μ : Measure ℝ) s

/-- Definitional expansion of `measureMGF`. -/
lemma measureMGF_def (μ : ProbabilityMeasure ℝ) (s : ℝ) :
    measureMGF μ s = mgf (id : ℝ → ℝ) (μ : Measure ℝ) s := rfl

/-- Evaluation of `measureMGF` at `0`. -/
@[simp]
theorem measureMGF_zero (μ : ProbabilityMeasure ℝ) : measureMGF μ 0 = 1 := by
  rw [measureMGF_def, mgf_zero]

/-- The moment-generating function of `diracZeroProb` is identically `1`. -/
@[simp]
theorem measureMGF_diracZeroProb (s : ℝ) : measureMGF diracZeroProb s = 1 := by
  rw [measureMGF_def, coe_diracZeroProb, mgf, integral_dirac]
  simp

/-- Positivity of `measureMGF μ s` whenever `∫⁻ x, ENNReal.ofReal (exp (x ^ 2)) ∂μ ≤ 2`. -/
theorem measureMGF_pos_of_lintegral_exp_sq_le_two {μ : ProbabilityMeasure ℝ}
    (hμ : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂(μ : Measure ℝ) ≤ 2) (s : ℝ) :
    0 < measureMGF μ s := by
  rw [measureMGF_def]
  exact mgf_pos (integrable_exp_mul_of_lintegral_exp_sq_le_two hμ s)

/-- Jensen lower bound $1 \le M_\mu(s)$ for every $\mu$ in `momentSet` and $s \in \mathbb{R}$,
obtained by integrating $1 + s x \le \exp(s x)$. -/
theorem one_le_measureMGF_of_mem_momentSet {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ momentSet)
    (s : ℝ) : 1 ≤ measureMGF μ s := by
  have hint_id : Integrable (fun x : ℝ ↦ s * x + 1) (μ : Measure ℝ) :=
    ((integrable_id_of_mem_momentSet hμ).const_mul s).add (integrable_const 1)
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (s * x)) (μ : Measure ℝ) :=
    integrable_exp_mul_of_lintegral_exp_sq_le_two hμ.1 s
  have hmono : ∫ x : ℝ, (s * x + 1) ∂(μ : Measure ℝ) ≤
      ∫ x : ℝ, Real.exp (s * x) ∂(μ : Measure ℝ) :=
    integral_mono hint_id hint_exp fun x ↦ Real.add_one_le_exp (s * x)
  have hlhs : ∫ x : ℝ, (s * x + 1) ∂(μ : Measure ℝ) = 1 := by
    rw [integral_add ((integrable_id_of_mem_momentSet hμ).const_mul s) (integrable_const 1),
      integral_const_mul, hμ.2, mul_zero, zero_add, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
  rw [measureMGF_def, mgf]
  exact hlhs ▸ hmono

/-- For any fixed $s \in \mathbb{R}$, the image of `momentSet` under `fun μ ↦ measureMGF μ s` is
bounded above. -/
theorem bddAbove_image_measureMGF_momentSet (s : ℝ) :
    BddAbove ((fun μ ↦ measureMGF μ s) '' momentSet) := by
  refine ⟨2 * Real.exp (s ^ 2 / 4), ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have hint_sq := integrable_exp_sq_of_lintegral_exp_sq_le hμ.1 ENNReal.ofNat_lt_top
  have hint_exp := integrable_exp_mul_of_lintegral_exp_sq_le_two hμ.1 s
  have hmono : ∫ x : ℝ, Real.exp (s * x) ∂(μ : Measure ℝ) ≤
      ∫ x : ℝ, Real.exp (s ^ 2 / 4) * Real.exp (x ^ 2) ∂(μ : Measure ℝ) :=
    integral_mono hint_exp (hint_sq.const_mul _) fun x ↦
      (Real.exp_le_exp.mpr (le_abs_self (s * x))).trans (exp_abs_mul_le_exp_sq s x)
  rw [integral_const_mul] at hmono
  have hle2 := (lintegral_exp_sq_le_two_iff_integral hint_sq).mp hμ.1
  calc measureMGF μ s = ∫ x : ℝ, Real.exp (s * x) ∂(μ : Measure ℝ) := rfl
    _ ≤ Real.exp (s ^ 2 / 4) * ∫ x : ℝ, Real.exp (x ^ 2) ∂(μ : Measure ℝ) := hmono
    _ ≤ Real.exp (s ^ 2 / 4) * 2 :=
      mul_le_mul_of_nonneg_left hle2 (Real.exp_pos _).le
    _ = 2 * Real.exp (s ^ 2 / 4) := mul_comm _ _

/-- The extended sub-Gaussian parameter $\sigma_\mu \in [0, \infty]$ of a probability measure
$\mu$ on $\mathbb{R}$. -/
def momentSubgaussianParam (μ : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  subgaussianParam (id : ℝ → ℝ) (μ : Measure ℝ)

/-- Definitional expansion of `momentSubgaussianParam`. -/
lemma momentSubgaussianParam_def (μ : ProbabilityMeasure ℝ) :
    momentSubgaussianParam μ = subgaussianParam (id : ℝ → ℝ) (μ : Measure ℝ) := rfl

/-- The real-valued sub-Gaussian parameter $\sigma_\mu.\mathrm{toReal} \in [0, \infty)$ of a
probability measure $\mu$ on $\mathbb{R}$. -/
def rmomentSubgaussianParam (μ : ProbabilityMeasure ℝ) : ℝ :=
  rsubgaussianParam (id : ℝ → ℝ) (μ : Measure ℝ)

/-- Definitional expansion of `rmomentSubgaussianParam`. -/
lemma rmomentSubgaussianParam_def (μ : ProbabilityMeasure ℝ) :
    rmomentSubgaussianParam μ = rsubgaussianParam (id : ℝ → ℝ) (μ : Measure ℝ) := rfl

/-- `rmomentSubgaussianParam μ` equals `(momentSubgaussianParam μ).toReal`. -/
theorem rmomentSubgaussianParam_eq_toReal (μ : ProbabilityMeasure ℝ) :
    rmomentSubgaussianParam μ = (momentSubgaussianParam μ).toReal := by
  rw [rmomentSubgaussianParam_def, rsubgaussianParam_def, momentSubgaussianParam_def]

/-- Nonnegativity of `rmomentSubgaussianParam`. -/
theorem rmomentSubgaussianParam_nonneg (μ : ProbabilityMeasure ℝ) :
    0 ≤ rmomentSubgaussianParam μ := by
  rw [rmomentSubgaussianParam_def]
  exact rsubgaussianParam_nonneg _ _

/-- Characterization of `momentSubgaussianParam μ ≤ σ` via Mathlib's `HasSubgaussianMGF` for the
centered identity variable. -/
theorem momentSubgaussianParam_le_iff {μ : ProbabilityMeasure ℝ} {σ : ℝ≥0} :
    momentSubgaussianParam μ ≤ (σ : ℝ≥0∞) ↔
      HasSubgaussianMGF (fun x : ℝ ↦ x - ∫ y : ℝ, y ∂(μ : Measure ℝ)) (σ ^ 2) (μ : Measure ℝ) := by
  rw [momentSubgaussianParam_def, subgaussianParam_le_iff]
  rfl

/-- On `momentSet`, `momentSubgaussianParam μ ≤ σ` holds if and only if
`measureMGF μ s ≤ exp (σ ^ 2 * s ^ 2 / 2)` for all `s : ℝ`. -/
theorem momentSubgaussianParam_le_iff_forall_measureMGF {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ momentSet) {σ : ℝ≥0} :
    momentSubgaussianParam μ ≤ (σ : ℝ≥0∞) ↔
      ∀ s : ℝ, measureMGF μ s ≤ Real.exp ((σ : ℝ) ^ 2 * s ^ 2 / 2) := by
  rw [momentSubgaussianParam_le_iff]
  have hmean : (fun x : ℝ ↦ x - ∫ y : ℝ, y ∂(μ : Measure ℝ)) = (id : ℝ → ℝ) := by
    ext x; simp [hμ.2]
  rw [hmean]
  refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · simpa [measureMGF_def, NNReal.coe_pow] using h.mgf_le s
  · refine ⟨fun s ↦ integrable_exp_mul_of_lintegral_exp_sq_le_two hμ.1 s, fun s ↦ ?_⟩
    simpa [measureMGF_def, NNReal.coe_pow] using h s

/-- If a centered probability measure `μ` has `momentSubgaussianParam μ ≤ σ`, then its MGF
satisfies `measureMGF μ s ≤ exp (σ ^ 2 * s ^ 2 / 2)` for every `s : ℝ`. -/
theorem measureMGF_le_exp_of_momentSubgaussianParam_le {μ : ProbabilityMeasure ℝ}
    (hmean : ∫ x : ℝ, x ∂(μ : Measure ℝ) = 0) {σ : ℝ≥0}
    (hσ : momentSubgaussianParam μ ≤ (σ : ℝ≥0∞)) (s : ℝ) :
    measureMGF μ s ≤ Real.exp ((σ : ℝ) ^ 2 * s ^ 2 / 2) := by
  have hsub := momentSubgaussianParam_le_iff.mp hσ
  have hcongr : (fun x : ℝ ↦ x - ∫ y : ℝ, y ∂(μ : Measure ℝ)) = (id : ℝ → ℝ) := by
    ext x; simp [hmean]
  rw [hcongr] at hsub
  simpa [measureMGF_def, NNReal.coe_pow] using hsub.mgf_le s

end MeasureMGFAndSubgaussianParam

/-! ### Uniform integrability tail bounds -/

section UniformIntegrability

private lemma indicator_exp_abs_mul_le {s K : ℝ} (hK : 2 * |s| ≤ K) (x : ℝ) :
    Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ Real.exp |s * y|) x ≤
      Real.exp (-(K ^ 2) / 2) * Real.exp (x ^ 2) := by
  by_cases hx : K ≤ |x|
  · rw [Set.indicator_of_mem hx, ← Real.exp_add, Real.exp_le_exp]
    have hK0 : 0 ≤ K := le_trans (mul_nonneg zero_le_two (abs_nonneg s)) hK
    have hK2 : K ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hK0 hx 2
    have hsx : 2 * |s * x| ≤ x ^ 2 := by
      rw [abs_mul, ← mul_assoc, ← sq_abs x]
      calc (2 * |s|) * |x| ≤ K * |x| := mul_le_mul_of_nonneg_right hK (abs_nonneg x)
        _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right hx (abs_nonneg x)
        _ = |x| ^ 2 := (sq |x|).symm
    linarith
  · rw [Set.indicator_of_notMem hx]
    positivity

private lemma integrable_indicator_exp_abs_mul_of_integrable {μ : Measure ℝ}
    (hint : Integrable (fun x : ℝ ↦ Real.exp (x ^ 2)) μ) {s K : ℝ} (hK : 2 * |s| ≤ K) :
    Integrable (Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ Real.exp |s * y|)) μ := by
  have hm : MeasurableSet {y : ℝ | K ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  refine (hint.const_mul (Real.exp (-(K ^ 2) / 2))).mono'
    ((Real.continuous_exp.comp
      (continuous_abs.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.indicator hm)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x)]
  exact indicator_exp_abs_mul_le hK x

/-- Tail bound for `exp |s * x|` on `{|x| ≥ K}` when `K ≥ 2 * |s|`, assuming Bochner
integrability and `∫ exp (x ^ 2) ∂μ ≤ 2`. -/
theorem integral_indicator_exp_abs_mul_le_of_integrable {μ : Measure ℝ}
    (hint : Integrable (fun x : ℝ ↦ Real.exp (x ^ 2)) μ)
    (hμ : ∫ x : ℝ, Real.exp (x ^ 2) ∂μ ≤ 2) {s K : ℝ} (hK : 2 * |s| ≤ K) :
    ∫ x : ℝ, Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ Real.exp |s * y|) x ∂μ ≤
      2 * Real.exp (-(K ^ 2) / 2) := by
  have hmono := integral_mono (integrable_indicator_exp_abs_mul_of_integrable hint hK)
    (hint.const_mul (Real.exp (-(K ^ 2) / 2))) (indicator_exp_abs_mul_le hK)
  rw [integral_const_mul] at hmono
  calc ∫ x : ℝ, Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ Real.exp |s * y|) x ∂μ
      ≤ Real.exp (-(K ^ 2) / 2) * ∫ x : ℝ, Real.exp (x ^ 2) ∂μ := hmono
    _ ≤ Real.exp (-(K ^ 2) / 2) * 2 :=
      mul_le_mul_of_nonneg_left hμ (Real.exp_pos _).le
    _ = 2 * Real.exp (-(K ^ 2) / 2) := mul_comm _ _

/-- Tail bound for `exp |s * x|` on `{|x| ≥ K}` when `K ≥ 2 * |s|`, under the extended integral
bound `∫⁻ x, ENNReal.ofReal (exp (x ^ 2)) ∂μ ≤ 2`. -/
theorem integral_indicator_exp_abs_mul_le {μ : Measure ℝ}
    (hμ : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂μ ≤ 2) {s K : ℝ} (hK : 2 * |s| ≤ K) :
    ∫ x : ℝ, Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ Real.exp |s * y|) x ∂μ ≤
      2 * Real.exp (-(K ^ 2) / 2) := by
  have hint := integrable_exp_sq_of_lintegral_exp_sq_le hμ ENNReal.ofNat_lt_top
  exact integral_indicator_exp_abs_mul_le_of_integrable hint
    ((lintegral_exp_sq_le_two_iff_integral hint).mp hμ) hK

/-- Tail bound for `|x|` on `{|x| ≥ K}` when `K ≥ 2`, assuming Bochner integrability and
`∫ exp (x ^ 2) ∂μ ≤ 2`. -/
theorem integral_indicator_abs_le_of_integrable {μ : Measure ℝ}
    (hint : Integrable (fun x : ℝ ↦ Real.exp (x ^ 2)) μ)
    (hμ : ∫ x : ℝ, Real.exp (x ^ 2) ∂μ ≤ 2) {K : ℝ} (hK : 2 ≤ K) :
    ∫ x : ℝ, Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ |y|) x ∂μ ≤
      2 * Real.exp (-(K ^ 2) / 2) := by
  have hK1 : 2 * |(1 : ℝ)| ≤ K := by simpa using hK
  have hm : MeasurableSet {y : ℝ | K ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hpt : ∀ x : ℝ,
      Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ |y|) x ≤
        Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ Real.exp |(1 : ℝ) * y|) x :=
    fun x ↦ Set.indicator_le_indicator' fun _ ↦ by
      rw [one_mul]; linarith [Real.add_one_le_exp |x|]
  have hint_ind : Integrable (Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ |y|)) μ :=
    (integrable_indicator_exp_abs_mul_of_integrable hint hK1).mono'
      (continuous_abs.aestronglyMeasurable.indicator hm) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) x)]
        exact hpt x)
  exact (integral_mono hint_ind (integrable_indicator_exp_abs_mul_of_integrable hint hK1)
    hpt).trans (integral_indicator_exp_abs_mul_le_of_integrable hint hμ hK1)

/-- Tail bound for `|x|` on `{|x| ≥ K}` when `K ≥ 2`, under the extended integral bound
`∫⁻ x, ENNReal.ofReal (exp (x ^ 2)) ∂μ ≤ 2`. -/
theorem integral_indicator_abs_le {μ : Measure ℝ}
    (hμ : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (x ^ 2)) ∂μ ≤ 2) {K : ℝ} (hK : 2 ≤ K) :
    ∫ x : ℝ, Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ |y|) x ∂μ ≤
      2 * Real.exp (-(K ^ 2) / 2) := by
  have hint := integrable_exp_sq_of_lintegral_exp_sq_le hμ ENNReal.ofNat_lt_top
  exact integral_indicator_abs_le_of_integrable hint
    ((lintegral_exp_sq_le_two_iff_integral hint).mp hμ) hK

end UniformIntegrability

/-! ### Linear independence of gradient columns `(1, x_j, exp(x_j^2))` -/

section GradMomentMatrix

/-- The $3 \times 3$ matrix with rows `(1, 1, 1)`, `(x 0, x 1, x 2)`, and
`(exp (x 0 ^ 2), exp (x 1 ^ 2), exp (x 2 ^ 2))`. -/
def gradMomentMatrix (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i with
    | 0 => 1
    | 1 => x j
    | 2 => Real.exp (x j ^ 2)

/-- Definitional expansion of `gradMomentMatrix`. -/
lemma gradMomentMatrix_def (x : Fin 3 → ℝ) :
    gradMomentMatrix x = Matrix.of fun i j ↦ match i with
      | 0 => 1
      | 1 => x j
      | 2 => Real.exp (x j ^ 2) := rfl

/-- Entrywise evaluation of `gradMomentMatrix`. -/
lemma gradMomentMatrix_apply (x : Fin 3 → ℝ) (i j : Fin 3) :
    gradMomentMatrix x i j = match i with
      | 0 => 1
      | 1 => x j
      | 2 => Real.exp (x j ^ 2) := rfl

/-- Zeroth row entry of `gradMomentMatrix`. -/
@[simp]
lemma gradMomentMatrix_apply_zero (x : Fin 3 → ℝ) (j : Fin 3) :
    gradMomentMatrix x 0 j = 1 := rfl

/-- First row entry of `gradMomentMatrix`. -/
@[simp]
lemma gradMomentMatrix_apply_one (x : Fin 3 → ℝ) (j : Fin 3) :
    gradMomentMatrix x 1 j = x j := rfl

/-- Second row entry of `gradMomentMatrix`. -/
@[simp]
lemma gradMomentMatrix_apply_two (x : Fin 3 → ℝ) (j : Fin 3) :
    gradMomentMatrix x 2 j = Real.exp (x j ^ 2) := rfl

private lemma exists_ordered_three_of_injective {x : Fin 3 → ℝ} (hx : Function.Injective x) :
    ∃ a b d : ℝ, a < b ∧ b < d ∧
      ({a, b, d} : Set ℝ) ⊆ Set.range x := by
  have h01 : x 0 ≠ x 1 := hx.ne (by decide)
  have h02 : x 0 ≠ x 2 := hx.ne (by decide)
  have h12 : x 1 ≠ x 2 := hx.ne (by decide)
  rcases lt_or_gt_of_ne h01 with h01' | h01' <;>
    rcases lt_or_gt_of_ne h02 with h02' | h02' <;>
    rcases lt_or_gt_of_ne h12 with h12' | h12'
  · exact ⟨x 0, x 1, x 2, h01', h12', by simp [Set.insert_subset_iff]⟩
  · exact ⟨x 0, x 2, x 1, h02', h12', by simp [Set.insert_subset_iff]⟩
  · exfalso; linarith
  · exact ⟨x 2, x 0, x 1, h02', h01', by simp [Set.insert_subset_iff]⟩
  · exact ⟨x 1, x 0, x 2, h01', h02', by simp [Set.insert_subset_iff]⟩
  · exfalso; linarith
  · exact ⟨x 1, x 2, x 0, h12', h02', by simp [Set.insert_subset_iff]⟩
  · exact ⟨x 2, x 1, x 0, h12', h01', by simp [Set.insert_subset_iff]⟩

/-- When `x : Fin 3 → ℝ` is injective, the rows of `gradMomentMatrix x` are linearly
independent over `ℝ`. -/
theorem linearIndependent_rows_gradMomentMatrix {x : Fin 3 → ℝ} (hx : Function.Injective x) :
    LinearIndependent ℝ (gradMomentMatrix x) := by
  change LinearIndependent ℝ (gradMomentMatrix x).row
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let f : ℝ → ℝ := fun t ↦ c 0 + c 1 * t + c 2 * Real.exp (t ^ 2)
  let f' : ℝ → ℝ := fun t ↦ c 1 + c 2 * (2 * t * Real.exp (t ^ 2))
  let f'' : ℝ → ℝ := fun t ↦ c 2 * (2 * (1 + 2 * t ^ 2) * Real.exp (t ^ 2))
  have hf_vanish : ∀ j : Fin 3, f (x j) = 0 := fun j ↦ by
    have hj := congr_fun hc j
    simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.row_apply, gradMomentMatrix_apply_zero, gradMomentMatrix_apply_one,
      gradMomentMatrix_apply_two, mul_one] at hj
    exact hj
  obtain ⟨a, b, d, hab, hbd, hsub⟩ := exists_ordered_three_of_injective hx
  have hfa : f a = 0 := by
    obtain ⟨j, hj⟩ := hsub (by simp : a ∈ ({a, b, d} : Set ℝ))
    rw [← hj]; exact hf_vanish j
  have hfb : f b = 0 := by
    obtain ⟨j, hj⟩ := hsub (by simp : b ∈ ({a, b, d} : Set ℝ))
    rw [← hj]; exact hf_vanish j
  have hfd : f d = 0 := by
    obtain ⟨j, hj⟩ := hsub (by simp : d ∈ ({a, b, d} : Set ℝ))
    rw [← hj]; exact hf_vanish j
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 2)) (2 * t * Real.exp (t ^ 2)) t := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (t ^ 2)).comp t hsq
    have hlin : HasDerivAt (fun y : ℝ ↦ c 0 + c 1 * y) (c 1) t :=
      ((hasDerivAt_const t (c 0)).fun_add ((hasDerivAt_id' t).const_mul (c 1))).congr_deriv
        (by ring)
    exact hlin.fun_add (hexp.const_mul (c 2))
  have hf'_deriv : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 2)) (2 * t * Real.exp (t ^ 2)) t := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (t ^ 2)).comp t hsq
    have hprod : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.exp (y ^ 2))
        (2 * Real.exp (t ^ 2) + 2 * t * (2 * t * Real.exp (t ^ 2))) t := by
      simpa using ((hasDerivAt_id' t).const_mul 2).fun_mul hexp
    have hadd := (hasDerivAt_const t (c 1)).fun_add (hprod.const_mul (c 2))
    refine hadd.congr_deriv ?_
    dsimp only [f'']
    ring
  have hf_cont : Continuous f := by fun_prop
  have hf'_cont : Continuous f' := by fun_prop
  obtain ⟨u, hu, hfu⟩ :=
    exists_hasDerivAt_eq_zero hab hf_cont.continuousOn (hfa.trans hfb.symm) fun t _ ↦ hf_deriv t
  obtain ⟨v, hv, hfv⟩ :=
    exists_hasDerivAt_eq_zero hbd hf_cont.continuousOn (hfb.trans hfd.symm) fun t _ ↦ hf_deriv t
  have huv : u < v := hu.2.trans hv.1
  obtain ⟨w, _, hfw⟩ :=
    exists_hasDerivAt_eq_zero huv hf'_cont.continuousOn (hfu.trans hfv.symm) fun t _ ↦ hf'_deriv t
  have hc2 : c 2 = 0 := by
    have hpos : 0 < 2 * (1 + 2 * w ^ 2) * Real.exp (w ^ 2) := by positivity
    exact (mul_eq_zero.mp hfw).resolve_right hpos.ne'
  have hc1 : c 1 = 0 := by
    have hdiff : c 1 * (b - a) = 0 := by
      have ha' := hfa
      have hb' := hfb
      dsimp only [f] at ha' hb'
      rw [hc2, zero_mul, add_zero] at ha' hb'
      linarith
    exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hab.ne')
  have hc0 : c 0 = 0 := by
    have ha' := hfa
    dsimp only [f] at ha'
    rw [hc1, hc2, zero_mul, zero_mul, add_zero, add_zero] at ha'
    exact ha'
  intro i
  fin_cases i <;> assumption

/-- The $3 \times 3$ gradient matrix `gradMomentMatrix x` is a unit if and only if `x` is
injective. -/
theorem isUnit_gradMomentMatrix_iff {x : Fin 3 → ℝ} :
    IsUnit (gradMomentMatrix x) ↔ Function.Injective x := by
  refine ⟨fun h i j hij ↦ ?_, fun hx ↦ ?_⟩
  · have hcol : LinearIndependent ℝ (gradMomentMatrix x).col :=
      Matrix.linearIndependent_col_iff_isUnit.mpr h
    refine hcol.injective ?_
    ext k
    fin_cases k <;> simp [hij]
  · rw [← Matrix.linearIndependent_row_iff_isUnit]
    exact linearIndependent_rows_gradMomentMatrix hx

/-- The determinant of `gradMomentMatrix x` is nonzero if and only if `x` is injective. -/
theorem det_gradMomentMatrix_ne_zero_iff {x : Fin 3 → ℝ} :
    (gradMomentMatrix x).det ≠ 0 ↔ Function.Injective x := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, isUnit_gradMomentMatrix_iff]

end GradMomentMatrix

end Papers.arxiv_2507_05928
end
