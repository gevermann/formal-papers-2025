module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debapratim Banerjee and Debabrata Jana, "Overlap distribution of spherical spin glass models with
general eigenvalue distribution of the interaction matrix", arXiv:2511.18439 (source dated
2025-11-23; September 2025 manuscript), https://arxiv.org/abs/2511.18439. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Factorization

/-!
# Dirichlet Distributions and Uniform Sphere Block Aggregation

This module formalizes Section 3 and the uniform
sphere squared-coordinate block aggregation identity of
Banerjee and Jana (`arXiv:2511.18439`).

## Main declarations

- `Papers.arxiv_2511_18439.lintegral_dirichletChart_eq`,
  `Papers.arxiv_2511_18439.integral_dirichletChart_eq`:
  chart integration against `TauCeti.Probability.dirichletChartPDFReal` over
  `TauCeti.Probability.dirichletChartRegion`.
- `Papers.arxiv_2511_18439.hasLaw_dirichletNormalize_of_indepFun_gammaMeasure`,
  `Papers.arxiv_2511_18439.hasLaw_dirichletNormalize_of_indepFun_chiSquaredMeasure`:
  Dirichlet laws as normalizations of independent Gamma or chi-squared random variables.
- `Papers.arxiv_2511_18439.map_fiberSum_sq_uniformSphereMeasure`:
  block aggregation of squared uniform sphere coordinates via `TauCeti.euclideanFiberSum`.
- `Papers.arxiv_2511_18439.finSuccSubEquiv`, `Papers.arxiv_2511_18439.dirichletChartZero`,
  `Papers.arxiv_2511_18439.lintegral_comp_fiberSum_sq_uniformSphereMeasure`,
  `Papers.arxiv_2511_18439.integral_comp_fiberSum_sq_uniformSphereMeasure`:
  zero-coordinate simplex chart and Lebesgue density integral representation for the discretized
  spherical partition function.
- `Papers.arxiv_2511_18439.spikeBlockAssign`, `Papers.arxiv_2511_18439.spikeBlockMap`:
  explicit two-spike plus `K`-block index partition of `Fin n` (`n ≥ K + 2`) with fiber-cardinality
  and block-index bounds.

## Source correspondence

`maintex.tex` (`arXiv:2511.18439`):
- Section 3 (`\label{eq:dirden}`, lines 206–211):
  `lintegral_dirichletChart_eq`, `integral_dirichletChart_eq`.
- Section 3 (`\label{lem:diruse}`, lines 213–217):
  `hasLaw_dirichletNormalize_of_indepFun_gammaMeasure`,
  `hasLaw_dirichletNormalize_of_indepFun_chiSquaredMeasure` (the paper uses shape–scale
  $\Gamma(\alpha, \tau)$ where $\chi^2(2\alpha) = \Gamma(\alpha, 2)$, matching
  `TauCeti.Probability.gammaMeasure α (1 / 2)` in rate parameterization).
- Section 4 (`\label{eq:dpart}`, lines 249–263):
  `map_fiberSum_sq_uniformSphereMeasure`, `dirichletChartZero`,
  `lintegral_comp_fiberSum_sq_uniformSphereMeasure`,
  `integral_comp_fiberSum_sq_uniformSphereMeasure`, `spikeBlockMap`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2511_18439

/-! ### 1. Dirichlet Chart Density and Gamma / Chi-Squared Construction -/

section DirichletChart

private theorem measurableEmbedding_dirichletChart
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    MeasurableEmbedding (dirichletChart (ι := ι) i₀) where
  injective := dirichletChart_injective i₀
  measurable := measurable_dirichletChart
  measurableSet_image' := by
    intro s hs
    let proj : EuclideanSpace ℝ ι → ({i // i ≠ i₀} → ℝ) := fun p j ↦ p j
    have hproj : Measurable proj := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) j.1).continuous.measurable
    have himg : dirichletChart i₀ '' s =
        (proj ⁻¹' s) ∩ {p : EuclideanSpace ℝ ι | ∑ i, p i = 1} := by
      ext p
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨?_, sum_dirichletChart i₀ x⟩
        simpa [proj] using hx
      · rintro ⟨hp, hsum⟩
        refine ⟨proj p, hp, (dirichletChart_eq_self_iff i₀ p).mpr hsum⟩
    rw [himg]
    have hclosed : IsClosed {p : EuclideanSpace ℝ ι | ∑ i, p i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact (hproj hs).inter hclosed.measurableSet

/-- Lebesgue integral of a nonnegative function against `dirichletMeasure α`, evaluated in the
simplex chart dropping coordinate `i₀`. -/
theorem lintegral_dirichletChart_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (i₀ : ι) (g : EuclideanSpace ℝ ι → ℝ≥0∞) :
    ∫⁻ y, g y ∂dirichletMeasure α =
      ∫⁻ x in dirichletChartRegion i₀,
        ENNReal.ofReal (dirichletChartPDFReal α i₀ x) * g (dirichletChart i₀ x) := by
  rw [dirichletMeasure_eq_map_withDensity_dirichletChartPDF hα i₀,
    (measurableEmbedding_dirichletChart i₀).lintegral_map]
  have hlt : ∀ᵐ x ∂(volume : Measure ({i // i ≠ i₀} → ℝ)),
      dirichletChartPDF α i₀ x < ⊤ := by
    refine ae_of_all _ fun x ↦ ?_
    rw [dirichletChartPDF_eq_ofReal]
    exact ENNReal.ofReal_lt_top
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_dirichletChartPDF α i₀) hlt]
  rw [← lintegral_indicator (measurableSet_dirichletChartRegion i₀)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ dirichletChartRegion i₀
  · simp [Set.indicator_of_mem hx, dirichletChartPDF_eq_ofReal]
  · simp [Set.indicator_of_notMem hx, dirichletChartPDF_of_notMem α hx]

/-- Bochner integral of a vector-valued function against `dirichletMeasure α`, evaluated in the
simplex chart dropping coordinate `i₀`. -/
theorem integral_dirichletChart_eq {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (i₀ : ι) (g : EuclideanSpace ℝ ι → E) :
    ∫ y, g y ∂dirichletMeasure α =
      ∫ x in dirichletChartRegion i₀,
        dirichletChartPDFReal α i₀ x • g (dirichletChart i₀ x) := by
  rw [dirichletMeasure_eq_map_withDensity_dirichletChartPDF hα i₀,
    (measurableEmbedding_dirichletChart i₀).integral_map,
    show (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dirichletChartPDF α i₀) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (dirichletChartPDFReal α i₀ x)) from
      by congr 1; funext x; exact dirichletChartPDF_eq_ofReal α i₀ x,
    integral_withDensity_ofReal (measurable_dirichletChartPDFReal α i₀).aemeasurable
      (ae_of_all _ (dirichletChartPDFReal_nonneg hα i₀))]
  rw [← integral_indicator (measurableSet_dirichletChartRegion i₀)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ dirichletChartRegion i₀
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, dirichletChartPDFReal_of_notMem α hx]

/-- Normalizing independent Gamma random variables with positive shapes `α i` and a common
positive rate `τ` yields a `dirichletMeasure α` random vector. -/
theorem hasLaw_dirichletNormalize_of_indepFun_gammaMeasure
    {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {α : ι → ℝ} {τ : ℝ} (hα : ∀ i, 0 < α i) (hτ : 0 < τ)
    (h_ind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gammaMeasure (α i) τ) P) :
    HasLaw (fun ω ↦ dirichletNormalize (fun i ↦ X i ω)) (dirichletMeasure α) P :=
  hasLaw_dirichletNormalize_gammaMeasure_of_iIndepFun hα hτ h_ind hX

/-- Normalizing independent chi-squared random variables with `2 * α i` degrees of freedom
(`α i > 0`) yields a `dirichletMeasure α` random vector. Here `chiSquaredMeasure (2 * α i)`
matches `gammaMeasure (α i) (1 / 2)` (rate `1 / 2`, i.e., scale `2`). -/
theorem hasLaw_dirichletNormalize_of_indepFun_chiSquaredMeasure
    {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (h_ind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (chiSquaredMeasure (2 * α i)) P) :
    HasLaw (fun ω ↦ dirichletNormalize (fun i ↦ X i ω)) (dirichletMeasure α) P := by
  refine hasLaw_dirichletNormalize_of_indepFun_gammaMeasure (τ := 1 / 2) hα (by norm_num)
    h_ind fun i ↦ ?_
  have h2α : 0 < 2 * α i := mul_pos two_pos (hα i)
  simpa [chiSquaredMeasure_eq_gammaMeasure h2α, mul_div_cancel_left₀ _ two_ne_zero] using hX i

end DirichletChart

/-! ### 2. Block Aggregation Law of Uniform Sphere Squared Coordinates -/

section BlockAggregation

/-- Aggregating the squared coordinates of a uniform sphere vector along a surjection `f` yields
the Dirichlet law whose parameters are half the fibre cardinalities. -/
theorem map_fiberSum_sq_uniformSphereMeasure
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {f : ι → κ} (hf : Function.Surjective f) :
    (uniformSphereMeasure (EuclideanSpace ℝ ι)).map
        (fun σ ↦ euclideanFiberSum f (WithLp.toLp 2 (fun j ↦ (σ.val j) ^ 2))) =
      dirichletMeasure fun i ↦ ((Finset.univ.filter (fun j ↦ f j = i)).card : ℝ) / 2 := by
  have hsq : Measurable (fun σ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      WithLp.toLp 2 (fun j ↦ (σ.val j) ^ 2)) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).comp
          continuous_subtype_val.measurable).pow_const 2)
  change (uniformSphereMeasure (EuclideanSpace ℝ ι)).map
      (euclideanFiberSum f ∘ fun σ ↦ WithLp.toLp 2 (fun j ↦ (σ.val j) ^ 2)) = _
  rw [← Measure.map_map (measurable_euclideanFiberSum f) hsq, map_sq_uniformSphereMeasure,
    map_euclideanFiberSum_dirichletMeasure hf (fun _ ↦ by norm_num)]
  congr 1
  funext i
  simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Identification of `Fin K` with nonzero indices `{i : Fin (K + 1) // i ≠ 0}` via `Fin.succ`.
-/
def finSuccSubEquiv (K : ℕ) : Fin K ≃ {i : Fin (K + 1) // i ≠ 0} where
  toFun j := ⟨j.succ, Fin.succ_ne_zero j⟩
  invFun i := i.1.pred i.2
  left_inv j := Fin.pred_succ j
  right_inv i := Subtype.ext (Fin.succ_pred i.1 i.2)

/-- Forward evaluation of `finSuccSubEquiv`. -/
@[simp]
theorem finSuccSubEquiv_apply (K : ℕ) (j : Fin K) :
    (finSuccSubEquiv K j : Fin (K + 1)) = j.succ := rfl

/-- Inverse evaluation of `finSuccSubEquiv`. -/
@[simp]
theorem finSuccSubEquiv_symm_apply (K : ℕ) (i : {i : Fin (K + 1) // i ≠ 0}) :
    (finSuccSubEquiv K).symm i = i.1.pred i.2 := rfl

/-- Simplex chart on `EuclideanSpace ℝ (Fin (K + 1))` dropping coordinate `0`, parameterized by
`u : Fin K → ℝ`. -/
def dirichletChartZero (K : ℕ) (u : Fin K → ℝ) : EuclideanSpace ℝ (Fin (K + 1)) :=
  dirichletChart 0 (u ∘ (finSuccSubEquiv K).symm)

/-- Unfolding identity for `dirichletChartZero`. -/
theorem dirichletChartZero_def (K : ℕ) (u : Fin K → ℝ) :
    dirichletChartZero K u = dirichletChart 0 (u ∘ (finSuccSubEquiv K).symm) := rfl

/-- The `0`-th coordinate of `dirichletChartZero K u` is `1 - ∑ i, u i`. -/
@[simp]
theorem dirichletChartZero_zero (K : ℕ) (u : Fin K → ℝ) :
    dirichletChartZero K u 0 = 1 - ∑ i, u i := by
  rw [dirichletChartZero_def, dirichletChart_apply_self]
  congr 1
  exact (finSuccSubEquiv K).symm.sum_comp u

/-- The `(i.succ)`-th coordinate of `dirichletChartZero K u` is `u i`. -/
@[simp]
theorem dirichletChartZero_succ (K : ℕ) (u : Fin K → ℝ) (i : Fin K) :
    dirichletChartZero K u i.succ = u i := by
  rw [dirichletChartZero_def, dirichletChart_apply_of_ne 0 _ (Fin.succ_ne_zero i)]
  simp [Function.comp_apply]

/-- The coordinates of `dirichletChartZero K u` sum to `1`. -/
@[simp]
theorem sum_dirichletChartZero (K : ℕ) (u : Fin K → ℝ) :
    ∑ i, dirichletChartZero K u i = 1 := by
  rw [dirichletChartZero_def, sum_dirichletChart]

/-- `dirichletChartZero K` is continuous. -/
@[fun_prop]
theorem continuous_dirichletChartZero (K : ℕ) : Continuous (dirichletChartZero K) := by
  unfold dirichletChartZero
  exact continuous_dirichletChart.comp
    (continuous_pi fun j ↦ continuous_apply ((finSuccSubEquiv K).symm j))

/-- `dirichletChartZero K` is measurable. -/
@[fun_prop]
theorem measurable_dirichletChartZero (K : ℕ) : Measurable (dirichletChartZero K) :=
  (continuous_dirichletChartZero K).measurable

private theorem fiberCard_pos_of_surjective {n K : ℕ} {f : Fin n → Fin (K + 1)}
    (hf : Function.Surjective f) (i : Fin (K + 1)) :
    0 < ((Finset.univ.filter (fun j ↦ f j = i)).card : ℝ) / 2 := by
  obtain ⟨j, hj⟩ := hf i
  have hcard : 0 < (Finset.univ.filter (fun k ↦ f k = i)).card :=
    Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  positivity

private theorem sum_fiberCard_div_two {n K : ℕ} (f : Fin n → Fin (K + 1)) :
    ∑ i : Fin (K + 1), ((Finset.univ.filter (fun j ↦ f j = i)).card : ℝ) / 2 =
      (n : ℝ) / 2 := by
  rw [← Finset.sum_div]
  congr 1
  have hcard : (∑ i : Fin (K + 1), (Finset.univ.filter (fun j ↦ f j = i)).card) = n := by
    symm
    simpa using Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  exact_mod_cast hcard

private theorem dirichletChartPDFReal_fiber_eq {n K : ℕ} {f : Fin n → Fin (K + 1)}
    (hm0 : (Finset.univ.filter (fun j ↦ f j = 0)).card = 2)
    {u : Fin K → ℝ} (hu : (∀ i, 0 < u i) ∧ ∑ i, u i < 1) :
    dirichletChartPDFReal
        (fun i ↦ ((Finset.univ.filter (fun j ↦ f j = i)).card : ℝ) / 2) 0
        (u ∘ (finSuccSubEquiv K).symm) =
      (Real.Gamma ((n : ℝ) / 2) /
          ∏ i : Fin K,
            Real.Gamma (((Finset.univ.filter (fun j ↦ f j = i.succ)).card : ℝ) / 2)) *
        ∏ i : Fin K,
          u i ^ (((Finset.univ.filter (fun j ↦ f j = i.succ)).card : ℝ) / 2 - 1) := by
  let α : Fin (K + 1) → ℝ := fun i ↦ ((Finset.univ.filter (fun j ↦ f j = i)).card : ℝ) / 2
  have hmem : (u ∘ (finSuccSubEquiv K).symm) ∈ dirichletChartRegion (0 : Fin (K + 1)) := by
    rw [mem_dirichletChartRegion_iff]
    refine ⟨fun j ↦ hu.1 ((finSuccSubEquiv K).symm j), ?_⟩
    have hsum : ∑ j, (u ∘ (finSuccSubEquiv K).symm) j = ∑ i, u i :=
      (finSuccSubEquiv K).symm.sum_comp u
    linarith [hu.2]
  rw [dirichletChartPDFReal_of_mem α hmem]
  have hα0 : α 0 = 1 := by simp [α, hm0]
  have hsumα : ∑ i, α i = (n : ℝ) / 2 := sum_fiberCard_div_two f
  have hprodΓ : ∏ i : Fin (K + 1), Real.Gamma (α i) =
      ∏ i : Fin K, Real.Gamma (α i.succ) := by
    rw [Fin.prod_univ_succ, hα0, Real.Gamma_one, one_mul]
  have hprod_pow :
      (∏ j : {i : Fin (K + 1) // i ≠ 0}, (u ∘ (finSuccSubEquiv K).symm) j ^ (α j.1 - 1)) =
        ∏ i : Fin K, u i ^ (α i.succ - 1) := by
    rw [← (finSuccSubEquiv K).prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Function.comp_apply]
  rw [hsumα, hprodΓ, hprod_pow, hα0, sub_self, Real.rpow_zero, mul_one]

private noncomputable def finSuccPiEquiv (K : ℕ) :
    (Fin K → ℝ) ≃ᵐ ({i : Fin (K + 1) // i ≠ 0} → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : {i : Fin (K + 1) // i ≠ 0} ↦ ℝ) (finSuccSubEquiv K)

private theorem finSuccPiEquiv_apply (K : ℕ) (u : Fin K → ℝ) :
    finSuccPiEquiv K u = u ∘ (finSuccSubEquiv K).symm := by
  funext j
  obtain ⟨k, rfl⟩ := (finSuccSubEquiv K).surjective j
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finSuccSubEquiv K) u)
      (finSuccSubEquiv K k) = u ((finSuccSubEquiv K).symm (finSuccSubEquiv K k))
  rw [Equiv.symm_apply_apply]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) (finSuccSubEquiv K) u k

private theorem preimage_finSuccPiEquiv_dirichletChartRegion (K : ℕ) :
    finSuccPiEquiv K ⁻¹' dirichletChartRegion (0 : Fin (K + 1)) =
      {u : Fin K → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} := by
  ext u
  simp only [Set.mem_preimage, mem_dirichletChartRegion_iff, finSuccPiEquiv_apply,
    Function.comp_apply, (finSuccSubEquiv K).symm.sum_comp u, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hpos, hsum⟩ ↦ ⟨fun i ↦ ?_, hsum⟩, fun ⟨hpos, hsum⟩ ↦ ⟨fun j ↦ hpos _, hsum⟩⟩
  simpa only [Equiv.symm_apply_apply] using hpos (finSuccSubEquiv K i)

private theorem measurable_sphereSqFiberSum {n K : ℕ} (f : Fin n → Fin (K + 1)) :
    Measurable (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      euclideanFiberSum f (WithLp.toLp 2 (fun j ↦ (σ.val j) ^ 2))) := by
  refine (measurable_euclideanFiberSum f).comp ?_
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun j ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).comp
        continuous_subtype_val.measurable).pow_const 2)

/-- Transferring a nonnegative `ℝ≥0∞`-valued functional of the block-aggregated squared coordinates
on `uniformSphereMeasure (EuclideanSpace ℝ (Fin n))` to the `Fin K` simplex chart integral. -/
theorem lintegral_comp_fiberSum_sq_uniformSphereMeasure {n K : ℕ} {f : Fin n → Fin (K + 1)}
    (hf : Function.Surjective f) (hm0 : (Finset.univ.filter (fun j ↦ f j = 0)).card = 2)
    {g : (Fin (K + 1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g (fun i ↦ ∑ j with f j = i, (σ.val j) ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫⁻ u in {u : Fin K → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1},
        ENNReal.ofReal
          ((Real.Gamma ((n : ℝ) / 2) /
              ∏ i : Fin K,
                Real.Gamma (((Finset.univ.filter (fun j ↦ f j = i.succ)).card : ℝ) / 2)) *
            ∏ i : Fin K,
              u i ^ (((Finset.univ.filter (fun j ↦ f j = i.succ)).card : ℝ) / 2 - 1)) *
          g (fun i ↦ dirichletChartZero K u i) := by
  let α : Fin (K + 1) → ℝ := fun i ↦ ((Finset.univ.filter (fun j ↦ f j = i)).card : ℝ) / 2
  have hα : ∀ i, 0 < α i := fiberCard_pos_of_surjective hf
  let G : EuclideanSpace ℝ (Fin (K + 1)) → ℝ≥0∞ := fun x ↦ g (fun i ↦ x i)
  have hG_meas : Measurable G :=
    hg.comp (measurable_pi_iff.mpr fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
  have hcomp : (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g (fun i ↦ ∑ j with f j = i, (σ.val j) ^ 2)) =
      fun σ ↦ G (euclideanFiberSum f (WithLp.toLp 2 (fun j ↦ (σ.val j) ^ 2))) := by
    funext σ
    simp only [G, euclideanFiberSum_apply]
  rw [hcomp, ← lintegral_map hG_meas (measurable_sphereSqFiberSum f),
    map_fiberSum_sq_uniformSphereMeasure hf, lintegral_dirichletChart_eq hα 0 G]
  have he : MeasurePreserving (finSuccPiEquiv K) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : {i : Fin (K + 1) // i ≠ 0} ↦ ℝ)
      (finSuccSubEquiv K)
  have hpre := preimage_finSuccPiEquiv_dirichletChartRegion K
  have hset_meas : MeasurableSet {u : Fin K → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} := by
    rw [← hpre]
    exact (finSuccPiEquiv K).measurable (measurableSet_dirichletChartRegion 0)
  rw [← lintegral_indicator (measurableSet_dirichletChartRegion 0),
    ← he.map_eq, (finSuccPiEquiv K).measurableEmbedding.lintegral_map]
  have hind : (fun u : Fin K → ℝ ↦
      (dirichletChartRegion (0 : Fin (K + 1))).indicator
        (fun x ↦ ENNReal.ofReal (dirichletChartPDFReal α 0 x) * G (dirichletChart 0 x))
        (finSuccPiEquiv K u)) =
      {u : Fin K → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}.indicator
        (fun u ↦ ENNReal.ofReal (dirichletChartPDFReal α 0 (finSuccPiEquiv K u)) *
          G (dirichletChart 0 (finSuccPiEquiv K u))) := by
    funext u
    by_cases hu : u ∈ {u : Fin K → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}
    · have hu' : finSuccPiEquiv K u ∈ dirichletChartRegion (0 : Fin (K + 1)) := by
        rwa [← hpre] at hu
      rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
    · have hu' : finSuccPiEquiv K u ∉ dirichletChartRegion (0 : Fin (K + 1)) := by
        rwa [← hpre] at hu
      rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
  rw [hind, lintegral_indicator hset_meas]
  refine setLIntegral_congr_fun hset_meas fun u hu ↦ ?_
  simp only [finSuccPiEquiv_apply]
  rw [dirichletChartPDFReal_fiber_eq hm0 hu]
  rfl

/-- Transferring a Bochner-integrable functional of the block-aggregated squared coordinates on
`uniformSphereMeasure (EuclideanSpace ℝ (Fin n))` to the `Fin K` simplex chart integral. -/
theorem integral_comp_fiberSum_sq_uniformSphereMeasure {n K : ℕ} {f : Fin n → Fin (K + 1)}
    (hf : Function.Surjective f) (hm0 : (Finset.univ.filter (fun j ↦ f j = 0)).card = 2)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin (K + 1) → ℝ) → E} (hg : StronglyMeasurable g) :
    ∫ σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g (fun i ↦ ∑ j with f j = i, (σ.val j) ^ 2)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ u in {u : Fin K → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1},
        ((Real.Gamma ((n : ℝ) / 2) /
            ∏ i : Fin K,
              Real.Gamma (((Finset.univ.filter (fun j ↦ f j = i.succ)).card : ℝ) / 2)) *
          ∏ i : Fin K,
            u i ^ (((Finset.univ.filter (fun j ↦ f j = i.succ)).card : ℝ) / 2 - 1)) •
          g (fun i ↦ dirichletChartZero K u i) := by
  let α : Fin (K + 1) → ℝ := fun i ↦ ((Finset.univ.filter (fun j ↦ f j = i)).card : ℝ) / 2
  have hα : ∀ i, 0 < α i := fiberCard_pos_of_surjective hf
  let G : EuclideanSpace ℝ (Fin (K + 1)) → E := fun x ↦ g (fun i ↦ x i)
  have hG_sm : StronglyMeasurable G :=
    hg.comp_measurable (measurable_pi_iff.mpr fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable)
  have hcomp : (fun σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g (fun i ↦ ∑ j with f j = i, (σ.val j) ^ 2)) =
      fun σ ↦ G (euclideanFiberSum f (WithLp.toLp 2 (fun j ↦ (σ.val j) ^ 2))) := by
    funext σ
    simp only [G, euclideanFiberSum_apply]
  rw [hcomp, ← integral_map_of_stronglyMeasurable (measurable_sphereSqFiberSum f) hG_sm,
    map_fiberSum_sq_uniformSphereMeasure hf, integral_dirichletChart_eq hα 0 G]
  have he : MeasurePreserving (finSuccPiEquiv K) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : {i : Fin (K + 1) // i ≠ 0} ↦ ℝ)
      (finSuccSubEquiv K)
  have hpre := preimage_finSuccPiEquiv_dirichletChartRegion K
  have hset_meas : MeasurableSet {u : Fin K → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1} := by
    rw [← hpre]
    exact (finSuccPiEquiv K).measurable (measurableSet_dirichletChartRegion 0)
  rw [← integral_indicator (measurableSet_dirichletChartRegion 0), ← he.integral_comp']
  have hind : (fun u : Fin K → ℝ ↦
      (dirichletChartRegion (0 : Fin (K + 1))).indicator
        (fun x ↦ dirichletChartPDFReal α 0 x • G (dirichletChart 0 x))
        (finSuccPiEquiv K u)) =
      {u : Fin K → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}.indicator
        (fun u ↦ dirichletChartPDFReal α 0 (finSuccPiEquiv K u) •
          G (dirichletChart 0 (finSuccPiEquiv K u))) := by
    funext u
    by_cases hu : u ∈ {u : Fin K → ℝ | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}
    · have hu' : finSuccPiEquiv K u ∈ dirichletChartRegion (0 : Fin (K + 1)) := by
        rwa [← hpre] at hu
      rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
    · have hu' : finSuccPiEquiv K u ∉ dirichletChartRegion (0 : Fin (K + 1)) := by
        rwa [← hpre] at hu
      rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
  rw [hind, integral_indicator hset_meas]
  refine setIntegral_congr_fun hset_meas fun u hu ↦ ?_
  simp only [finSuccPiEquiv_apply]
  rw [dirichletChartPDFReal_fiber_eq hm0 hu]
  rfl

/-! ### 3. Two-Spike Plus `K`-Block Partition of `Fin n` -/

/-- Quantile block assignment `r ↦ ⌊r * K / (n - 2)⌋` of a bulk index `r : Fin (n - 2)` into
`Fin K` (`0 < K`). -/
def spikeBlockAssign (n K : ℕ) (hK : 0 < K) (r : Fin (n - 2)) : Fin K :=
  ⟨(r.val * K) / (n - 2), Nat.div_lt_of_lt_mul (by
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right r.isLt hK)⟩

/-- Unfolding identity for `spikeBlockAssign`. -/
theorem spikeBlockAssign_def (n K : ℕ) (hK : 0 < K) (r : Fin (n - 2)) :
    spikeBlockAssign n K hK r =
      ⟨(r.val * K) / (n - 2), Nat.div_lt_of_lt_mul (by
        simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right r.isLt hK)⟩ := rfl

/-- Index map `Fin n → Fin (K + 1)` sending the two spike coordinates `0, 1` to `0` and bulk
coordinate `r + 2` to `(spikeBlockAssign n K hK r).succ`. -/
def spikeBlockMap (n K : ℕ) (hK : 0 < K) (j : Fin n) : Fin (K + 1) :=
  if h : j.val < 2 then 0 else (spikeBlockAssign n K hK ⟨j.val - 2, by omega⟩).succ

@[simp]
theorem spikeBlockMap_zero {n K : ℕ} (hK : 0 < K) (hn : 2 ≤ n) :
    spikeBlockMap n K hK ⟨0, by omega⟩ = 0 := by
  simp [spikeBlockMap]

@[simp]
theorem spikeBlockMap_one {n K : ℕ} (hK : 0 < K) (hn : 2 ≤ n) :
    spikeBlockMap n K hK ⟨1, by omega⟩ = 0 := by
  simp [spikeBlockMap]

@[simp]
theorem spikeBlockMap_add_two {n K : ℕ} (hK : 0 < K) (r : Fin (n - 2)) :
    spikeBlockMap n K hK ⟨r.val + 2, by omega⟩ = (spikeBlockAssign n K hK r).succ := by
  simp [spikeBlockMap]

/-- Over `0 : Fin (K + 1)`, `spikeBlockMap n K hK` has exact fiber cardinality `2` for `2 ≤ n`. -/
theorem card_fiber_zero_spikeBlockMap {n K : ℕ} (hK : 0 < K) (hn : 2 ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ spikeBlockMap n K hK j = 0)).card = 2 := by
  have hset : Finset.univ.filter (fun j : Fin n ↦ spikeBlockMap n K hK j = 0) =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext j
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, spikeBlockMap]
    split_ifs with hj
    · simp only [true_iff]
      rcases j with ⟨_ | _ | r, hlt⟩
      · left; rfl
      · right; rfl
      · simp at hj
    · simp only [Fin.succ_ne_zero, false_iff, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> subst h <;> simp at hj
  rw [hset, Finset.card_pair]
  intro h
  cases h

private theorem div_mul_sub_eq_iff {r m K k : ℕ} (hm : 0 < m) :
    (r * K) / m = k ↔ k * m ≤ r * K ∧ r * K < (k + 1) * m := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ Nat.div_eq_of_lt_le hlo hhi⟩
  · rw [← h]
    exact Nat.div_mul_le_self (r * K) m
  · rw [← h, Nat.add_mul, one_mul]
    have hlt := Nat.lt_mul_div_succ (r * K) hm
    have hcomm : m * (r * K / m + 1) = (r * K / m) * m + m := by ring
    omega

/-- For `K + 2 ≤ n`, `spikeBlockMap n K hK` is surjective onto `Fin (K + 1)`. -/
theorem surjective_spikeBlockMap {n K : ℕ} (hK : 0 < K) (hn : K + 2 ≤ n) :
    Function.Surjective (spikeBlockMap n K hK) := by
  intro i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · exact ⟨⟨0, by omega⟩, spikeBlockMap_zero hK (by omega)⟩
  · have hm : 0 < n - 2 := by omega
    let r : ℕ := (k.val * (n - 2) + K - 1) / K
    have hr_lt : r < n - 2 := by
      rw [Nat.div_lt_iff_lt_mul hK]
      have hk : k.val + 1 ≤ K := k.isLt
      have hmul : (k.val + 1) * (n - 2) ≤ K * (n - 2) := Nat.mul_le_mul_right (n - 2) hk
      have hsub : (k.val + 1) * (n - 2) = k.val * (n - 2) + (n - 2) := by ring
      have hcomm : (n - 2) * K = K * (n - 2) := by ring
      omega
    have hlo : k.val * (n - 2) ≤ r * K := by
      have h1 : k.val * (n - 2) + K - 1 < K * (r + 1) := Nat.lt_mul_div_succ _ hK
      have h2 : K * (r + 1) = r * K + K := by ring
      omega
    have hhi : r * K < (k.val + 1) * (n - 2) := by
      have h1 : r * K ≤ k.val * (n - 2) + K - 1 := Nat.div_mul_le_self _ K
      have h2 : (k.val + 1) * (n - 2) = k.val * (n - 2) + (n - 2) := by ring
      omega
    have hk_eq : (r * K) / (n - 2) = k.val := (div_mul_sub_eq_iff hm).mpr ⟨hlo, hhi⟩
    refine ⟨⟨r + 2, by omega⟩, ?_⟩
    rw [spikeBlockMap_add_two hK ⟨r, hr_lt⟩]
    simp [spikeBlockAssign, hk_eq]

/-- Block cardinality bounds `(n - 2) / K ≤ m_i ≤ (n - 2) / K + 1` for every `i : Fin K`. -/
theorem card_fiber_succ_spikeBlockMap_bounds {n K : ℕ} (hK : 0 < K) (hn : K + 2 ≤ n) (i : Fin K) :
    (n - 2) / K ≤
        (Finset.univ.filter (fun j : Fin n ↦ spikeBlockMap n K hK j = i.succ)).card ∧
      (Finset.univ.filter (fun j : Fin n ↦ spikeBlockMap n K hK j = i.succ)).card ≤
        (n - 2) / K + 1 := by
  have hm : 0 < n - 2 := by omega
  let a : ℕ := (i.val * (n - 2) + K - 1) / K
  let b : ℕ := ((i.val + 1) * (n - 2) + K - 1) / K
  have ha_lo : i.val * (n - 2) ≤ a * K := by
    have h1 : i.val * (n - 2) + K - 1 < K * (a + 1) := Nat.lt_mul_div_succ _ hK
    have h2 : K * (a + 1) = a * K + K := by ring
    omega
  have ha_hi : a * K ≤ i.val * (n - 2) + K - 1 := Nat.div_mul_le_self _ K
  have hb_lo : (i.val + 1) * (n - 2) ≤ b * K := by
    have h1 : (i.val + 1) * (n - 2) + K - 1 < K * (b + 1) := Nat.lt_mul_div_succ _ hK
    have h2 : K * (b + 1) = b * K + K := by ring
    omega
  have hb_hi : b * K ≤ (i.val + 1) * (n - 2) + K - 1 := Nat.div_mul_le_self _ K
  have hb_le_m : b ≤ n - 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred hK]
    have hi : i.val + 1 ≤ K := i.isLt
    have hmul : (i.val + 1) * (n - 2) ≤ K * (n - 2) := Nat.mul_le_mul_right (n - 2) hi
    have hcomm : (n - 2) * K = K * (n - 2) := by ring
    omega
  have hab : a ≤ b := Nat.div_le_div_right (by
    have : i.val * (n - 2) ≤ (i.val + 1) * (n - 2) := Nat.mul_le_mul_right (n - 2) (Nat.le_succ _)
    omega)
  have hcard :
      (Finset.univ.filter (fun j : Fin n ↦ spikeBlockMap n K hK j = i.succ)).card = b - a := by
    let emb : Fin (b - a) ↪ Fin n :=
      ⟨fun t ↦ ⟨a + t.val + 2, by omega⟩, fun t₁ t₂ h ↦ by
        simp only [Fin.mk.injEq] at h
        exact Fin.ext (by omega)⟩
    have hmap : Finset.univ.map emb =
        Finset.univ.filter (fun j : Fin n ↦ spikeBlockMap n K hK j = i.succ) := by
      ext j
      rw [Finset.mem_map, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, spikeBlockMap]
      split_ifs with hj
      · refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ absurd h (Fin.succ_ne_zero i).symm⟩
        have hval : a + t.val + 2 = j.val := congrArg Fin.val ht
        exact False.elim (Nat.not_lt.mpr (hval ▸ Nat.le_add_left 2 (a + t.val)) hj)
      · rw [Fin.succ_inj, Fin.ext_iff]
        dsimp [spikeBlockAssign]
        refine ⟨?_, ?_⟩
        · rintro ⟨t, ht⟩
          have hr : (emb t).val = j.val := congrArg Fin.val ht
          change a + t.val + 2 = j.val at hr
          have ht_lt : t.val < b - a := t.isLt
          have h1 : a * K ≤ (j.val - 2) * K := Nat.mul_le_mul_right K (by omega)
          have h2 : (j.val - 2 + 1) * K ≤ b * K := Nat.mul_le_mul_right K (by omega)
          have h3 : (j.val - 2 + 1) * K = (j.val - 2) * K + K := by ring
          exact (div_mul_sub_eq_iff hm).mpr ⟨by omega, by omega⟩
        · intro hdiv
          obtain ⟨hlo, hhi⟩ := (div_mul_sub_eq_iff hm).mp hdiv
          have ha_r : a ≤ j.val - 2 := by
            dsimp [a]
            rw [Nat.div_le_iff_le_mul_add_pred hK]
            have h1 : K * (j.val - 2) = (j.val - 2) * K := by ring
            omega
          have hr_b : j.val - 2 < b := by
            dsimp [b]
            rw [Nat.lt_div_iff_mul_lt hK]
            have h1 : (j.val - 2) * K = K * (j.val - 2) := by ring
            have h2 : (i.val + 1) * (n - 2) = i.val * (n - 2) + (n - 2) := by ring
            omega
          refine ⟨⟨j.val - 2 - a, by omega⟩, Fin.ext ?_⟩
          change a + (j.val - 2 - a) + 2 = j.val
          omega
    rw [← hmap, Finset.card_map, Finset.card_fin]
  rw [hcard]
  have h1 : (n - 2) / K * K ≤ n - 2 := Nat.div_mul_le_self (n - 2) K
  have h2 : n - 2 < K * ((n - 2) / K + 1) := Nat.lt_mul_div_succ (n - 2) hK
  have h2' : n - 2 < ((n - 2) / K + 1) * K := by
    linarith [show K * ((n - 2) / K + 1) = ((n - 2) / K + 1) * K by ring]
  have hsub : (b - a) * K = b * K - a * K := Nat.sub_mul b a K
  have hi_eq : (i.val + 1) * (n - 2) = i.val * (n - 2) + (n - 2) := by ring
  have hba_lo : (n - 2) < (b - a + 1) * K := by
    have hmul : (b - a + 1) * K = (b - a) * K + K := by ring
    omega
  have hba_hi : (b - a) * K < (n - 2) + K := by omega
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hltK : (b - a + 1) * K ≤ (n - 2) / K * K := Nat.mul_le_mul_right K (by omega)
    omega
  · by_contra hgt
    push Not at hgt
    have hgtK : ((n - 2) / K + 2) * K ≤ (b - a) * K := Nat.mul_le_mul_right K (by omega)
    have hmul2 : ((n - 2) / K + 2) * K = ((n - 2) / K + 1) * K + K := by ring
    omega

end BlockAggregation

end Papers.arxiv_2511_18439
