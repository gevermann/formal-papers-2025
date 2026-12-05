module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Gustavo Posta, and Imre Péter
   Tóth, "Spectral Gap for the Stochastic Exchange Model", arXiv:2504.13533 (v2),
   https://arxiv.org/abs/2504.13533, DOI: https://doi.org/10.1016/j.spa.2025.104769. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2504_13533.Simplex

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Convex.Midpoint
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Characterization of Gamma densities by simplex scaling

Formalization of Section 7 of `arXiv:2504.13533v2` (`SESGv2.tex`, L1582–1650): product measures
`ν_{f,N}` on `(0, ∞)^N` with density `F(η) = ∏ j, f (η j)`, conditional distributions `σ_{f,N,E}`
on `S_{N,E}`, exact disintegration of `ν_{f,N}` along `σ_{f,N,E}`, repaired Lemma `\label{Gamma}`
and its continuous generalization, and the Gamma characterization theorem for all `2 ≤ N` under
standard Lean axioms.

## Source correspondence and errata

* `ν_{f,N}`, `σ_{f,N,E}` (L1593–1600): `productDensity`, `productDensityMeasure`,
  `condProductNormConst`, `condProductMeasure`,
  `lintegral_productDensityMeasure_eq_disintegration`,
  `setLIntegral_meanEnergy_productDensityMeasure`.
* Scaling `S_t` (L1606–1612, **Erratum #5**): literal `t⁻¹ • η` fails to push `S_{N,E}` to
  `S_{N,tE}` (`literalScaleMap_counterexample`); repaired to `t • η`.
* Lemma `\label{Gamma}` (L1640–1647, **Erratum #6**): requires restricting to `(0, N E)` and
  `3 ≤ N` (`lemma_Gamma_counterexample_unbounded`, `lemma_Gamma_counterexample_two`); proved in
  `affine_of_sum_const_on_energySimplex_continuous` and `affine_of_sum_const_on_energySimplex`.
* Characterization Theorem (L1616–1638): `scale_invariance_iff_gammaPDF` (for all `2 ≤ N`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2504_13533

/-! ### Auxiliary chart, continuity, and measure helpers -/

section Helpers

private theorem continuousOn_finset_prod_real {X ι : Type*} [TopologicalSpace X] {s : Set X}
    (t : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ t, ContinuousOn (g i) s) :
    ContinuousOn (fun x ↦ ∏ i ∈ t, g i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have h1 := hg a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x _ ↦ by simp [Finset.prod_insert ha]

private theorem lintegral_finset_sum_aem {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ≥0∞} (hg : ∀ i ∈ s, AEMeasurable (g i) μ) :
    ∫⁻ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫⁻ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left' (hg a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private theorem measure_eq_one_of_ae_mem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) (h : ∀ᵐ x ∂μ, x ∈ s) :
    μ s = 1 := by
  have hc : μ sᶜ = 0 := ae_iff.mp h
  have hadd := measure_add_measure_compl (μ := μ) hs
  rw [hc, add_zero, measure_univ] at hadd
  exact hadd

/-- On the flat Dirichlet parameters `a ≡ 1`, the Dirichlet chart PDF equals `(N - 1)!` on
`dirichletChartRegion i₀` and `0` outside. -/
private theorem dirichletChartPDF_ones_eq {N : ℕ} (hN : 1 ≤ N) (i₀ : Fin N) :
    dirichletChartPDF (fun _ : Fin N ↦ (1 : ℝ)) i₀ =
      (dirichletChartRegion i₀).indicator
        (fun _ ↦ ENNReal.ofReal ((N - 1).factorial : ℝ)) := by
  funext x
  by_cases hx : x ∈ dirichletChartRegion i₀
  · rw [dirichletChartPDF_of_mem _ hx, Set.indicator_of_mem hx]
    have hsum : ∑ _i : Fin N, (1 : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
    rw [hsum, Real.Gamma_nat_eq_factorial]
    simp [Real.Gamma_one]
  · rw [dirichletChartPDF_of_notMem _ hx, Set.indicator_of_notMem hx]

/-- `uniformSimplexMeasure N E` expressed as the scaled chart pushforward of restricted Lebesgue
measure on `dirichletChartRegion i₀`. -/
private theorem uniformSimplexMeasure_eq_smul_map_chart {N : ℕ} (hN : 1 ≤ N) (E : ℝ)
    (i₀ : Fin N) :
    uniformSimplexMeasure N E =
      (ENNReal.ofReal ((N - 1).factorial : ℝ) •
        (volume : Measure ({i // i ≠ i₀} → ℝ)).restrict (dirichletChartRegion i₀)).map
        (fun x ↦ ((N : ℝ) * E) • dirichletChart i₀ x) := by
  rw [uniformSimplexMeasure_def,
    dirichletMeasure_eq_map_withDensity_dirichletChartPDF (fun _ ↦ one_pos) i₀,
    Measure.map_map (continuous_const_smul _).measurable measurable_dirichletChart,
    dirichletChartPDF_ones_eq hN i₀]
  congr 1; ext s hs
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    setLIntegral_indicator (measurableSet_dirichletChartRegion i₀), setLIntegral_const,
    Set.inter_comm]

/-- A 1D positive-scaling change-of-variables lemma for `lintegral` over `Ioi 0`. -/
private theorem setLIntegral_Ioi_comp_mul_left (g : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    ∫⁻ s in Set.Ioi (0 : ℝ), g (c * s) =
      ENNReal.ofReal c⁻¹ * ∫⁻ t in Set.Ioi (0 : ℝ), g t := by
  have h := TauCeti.setLIntegral_comp_mul_left_mul_rpow g hc measurableSet_Ioi
    (S := Set.Ioi (0 : ℝ)) (fun s ↦ by
      simp only [Set.mem_Ioi]
      exact ⟨fun hs ↦ mul_pos hc hs, fun hcs ↦ pos_of_mul_pos_right hcs hc.le⟩)
    Set.Ioi_subset_Ici_self (0 : ℝ)
  simpa only [Real.rpow_zero, ENNReal.ofReal_one, mul_one, zero_add, Real.rpow_neg_one] using h

/-- Configuration in `ℝ^N` (`2 ≤ N`) with first two entries `a, b` and all others equal to `r`. -/
private def pairVec {N : ℕ} (hN : 2 ≤ N) (a b r : ℝ) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun j ↦
    if j = ⟨0, by omega⟩ then a else if j = ⟨1, by omega⟩ then b else r

private theorem pairVec_pos {N : ℕ} (hN : 2 ≤ N) {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (j : Fin N) : 0 < pairVec hN a b r j := by
  change 0 < (if j = ⟨0, by omega⟩ then a else if j = ⟨1, by omega⟩ then b else r)
  split_ifs <;> assumption

private theorem sum_comp_pairVec {N : ℕ} (hN : 2 ≤ N) (g : ℝ → ℝ) (a b r : ℝ) :
    ∑ j : Fin N, g (pairVec hN a b r j) = g a + g b + ((N : ℝ) - 2) * g r := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have hcard : ((Finset.univ.erase i0).erase i1).card = N - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩), ← add_assoc]
  have h0 : pairVec hN a b r i0 = a := by simp [pairVec, i0]
  have h1 : pairVec hN a b r i1 = b := by simp [pairVec, i0, i1, h01.symm]
  rw [h0, h1]
  congr 1
  have hcongr : ∀ j ∈ (Finset.univ.erase i0).erase i1, g (pairVec hN a b r j) = g r :=
    fun j hj ↦ by
    have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
    have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [pairVec, i0, i1, hj0, hj1]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul,
    Nat.cast_sub hN, Nat.cast_ofNat]

end Helpers

/-! ### Product density and product probability measure `ν_{f,N}` -/

section ProductMeasure

/-- The `N`-fold product density `F(η) = ∏ j, f (η j)` on `EuclideanSpace ℝ (Fin N)`. -/
def productDensity (f : ℝ → ℝ) (N : ℕ) (η : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ j : Fin N, f (η j)

/-- Unfolding lemma for `productDensity`. -/
theorem productDensity_def (f : ℝ → ℝ) (N : ℕ) :
    productDensity f N = fun η ↦ ∏ j : Fin N, f (η j) := by
  funext η; rw [productDensity]

/-- Evaluation of `productDensity`. -/
@[simp]
theorem productDensity_apply (f : ℝ → ℝ) (N : ℕ) (η : EuclideanSpace ℝ (Fin N)) :
    productDensity f N η = ∏ j : Fin N, f (η j) := by
  rw [productDensity]

/-- `productDensity f N η` is strictly positive when `f` is positive on `(0, ∞)` and every
coordinate of `η` is positive. -/
theorem productDensity_pos {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x) {N : ℕ}
    {η : EuclideanSpace ℝ (Fin N)} (hη : ∀ j, 0 < η j) :
    0 < productDensity f N η := by
  rw [productDensity_apply]
  exact Finset.prod_pos fun j _ ↦ hf_pos (η j) (hη j)

/-- `productDensity f N η` is nonnegative when `f` is positive on `(0, ∞)` and every coordinate
of `η` is positive. -/
theorem productDensity_nonneg {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x) {N : ℕ}
    {η : EuclideanSpace ℝ (Fin N)} (hη : ∀ j, 0 < η j) :
    0 ≤ productDensity f N η :=
  (productDensity_pos hf_pos hη).le

private theorem continuousOn_productDensity {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (N : ℕ) :
    ContinuousOn (productDensity f N) {η : EuclideanSpace ℝ (Fin N) | ∀ j, 0 < η j} := by
  rw [productDensity_def]
  exact continuousOn_finset_prod_real Finset.univ fun j _ ↦
    hf_cont.comp (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).continuousOn fun _ hη ↦ hη j

/-- The product measure `ν_{f,N}` on `EuclideanSpace ℝ (Fin N)` with marginal density `f` on
`(0, ∞)`. -/
def productDensityMeasure (f : ℝ → ℝ) (N : ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  (Measure.pi fun _ : Fin N ↦
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f x))).map
    (EuclideanSpace.equiv (Fin N) ℝ).symm

/-- Unfolding lemma for `productDensityMeasure`. -/
theorem productDensityMeasure_def (f : ℝ → ℝ) (N : ℕ) :
    productDensityMeasure f N =
      (Measure.pi fun _ : Fin N ↦
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f x))).map
        (EuclideanSpace.equiv (Fin N) ℝ).symm := by
  rw [productDensityMeasure]

/-- When `f` is a strictly positive probability density on `(0, ∞)`, `productDensityMeasure f N`
is a probability measure on `EuclideanSpace ℝ (Fin N)`. -/
theorem isProbabilityMeasure_productDensityMeasure {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hf_prob : ∫ x in Set.Ioi (0 : ℝ), f x = 1) (N : ℕ) :
    IsProbabilityMeasure (productDensityMeasure f N) := by
  have _ : IsProbabilityMeasure
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hf_pos x hx).le),
      hf_prob, ENNReal.ofReal_one]
  rw [productDensityMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.aemeasurable).mpr inferInstance

end ProductMeasure

/-! ### Conditional measure `σ_{f,N,E}` and finiteness/positivity of `Z(f, N, E)` -/

section ConditionalMeasure

/-- The normalizing constant `Z(f, N, E) = ∫ η, ∏ j, f (η j) ∂σ_{N,E}`. -/
def condProductNormConst (f : ℝ → ℝ) (N : ℕ) (E : ℝ) : ℝ :=
  ∫ η, productDensity f N η ∂uniformSimplexMeasure N E

/-- Unfolding lemma for `condProductNormConst`. -/
theorem condProductNormConst_def (f : ℝ → ℝ) (N : ℕ) (E : ℝ) :
    condProductNormConst f N E = ∫ η, productDensity f N η ∂uniformSimplexMeasure N E := by
  rw [condProductNormConst]

private theorem aestronglyMeasurable_productDensity_uniformSimplexMeasure {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E) :
    AEStronglyMeasurable (productDensity f N) (uniformSimplexMeasure N E) := by
  have hrest : (uniformSimplexMeasure N E).restrict {η | ∀ j, 0 < η j} =
      uniformSimplexMeasure N E :=
    Measure.restrict_eq_self_of_ae_mem (ae_pos_uniformSimplexMeasure hN hE)
  rw [← hrest]
  exact (continuousOn_productDensity hf_cont N).aestronglyMeasurable
    EuclideanSpace.measurableSet_setOf_forall_pos

/-- Finiteness of the product-density integral over each sector `{η | E ≤ η k}`, using only
continuity of `f` on `[E, N * E]` without assuming `f` is bounded near `0+`. -/
private theorem setLIntegral_sector_productDensity_lt_top {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume) {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E)
    (k : Fin N) :
    ∫⁻ η in {η : EuclideanSpace ℝ (Fin N) | E ≤ η k},
        ENNReal.ofReal (productDensity f N η) ∂uniformSimplexMeasure N E < ∞ := by
  let s : ℝ := (N : ℝ) * E
  have hs : 0 < s := mul_pos (Nat.cast_pos.mpr hN) hE
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.mono fun y (hy : y ∈ Set.Icc E s) ↦ lt_of_lt_of_le hE hy.1)
  let R : Set (EuclideanSpace ℝ (Fin N)) := {η | E ≤ η k}
  have hR_meas : MeasurableSet R :=
    measurableSet_le measurable_const (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).measurable
  let ψ : ({i // i ≠ k} → ℝ) → EuclideanSpace ℝ (Fin N) := fun x ↦ s • dirichletChart k x
  have hψ_meas : Measurable ψ :=
    (continuous_const_smul s).measurable.comp measurable_dirichletChart
  have hF_aem : AEMeasurable
      (R.indicator fun η ↦ ENNReal.ofReal (productDensity f N η))
      (uniformSimplexMeasure N E) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (aestronglyMeasurable_productDensity_uniformSimplexMeasure hf_cont hN hE).aemeasurable
      ).indicator hR_meas
  have hstep1 :
      ∫⁻ η in R, ENNReal.ofReal (productDensity f N η) ∂uniformSimplexMeasure N E =
        ENNReal.ofReal ((N - 1).factorial : ℝ) *
          ∫⁻ x in dirichletChartRegion k,
            R.indicator (fun η ↦ ENNReal.ofReal (productDensity f N η)) (ψ x) := by
    rw [← lintegral_indicator hR_meas]
    rw [uniformSimplexMeasure_eq_smul_map_chart hN E k] at hF_aem ⊢
    rw [lintegral_map' hF_aem hψ_meas.aemeasurable, lintegral_smul_measure, smul_eq_mul]
  rw [hstep1]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hpw : ∀ x ∈ dirichletChartRegion k,
      R.indicator (fun η ↦ ENNReal.ofReal (productDensity f N η)) (ψ x) ≤
        ENNReal.ofReal M * ∏ j : {i // i ≠ k}, ENNReal.ofReal (f (s * x j)) := by
    intro x hx
    have hx' := mem_dirichletChartRegion_iff.mp hx
    by_cases hψR : ψ x ∈ R
    · rw [Set.indicator_of_mem hψR]
      have hψk_pos : 0 < ψ x k := mul_pos hs (dirichletChart_pos hx k)
      have hψk_le : ψ x k ≤ s := by
        have hsum_nn : 0 ≤ ∑ j : {i // i ≠ k}, x j := Finset.sum_nonneg fun j _ ↦ (hx'.1 j).le
        simp only [ψ, PiLp.smul_apply, smul_eq_mul, dirichletChart_apply_self]; nlinarith
      have hfk_le : f (ψ x k) ≤ M :=
        le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hM (ψ x k) ⟨hψR, hψk_le⟩)
      have hsplit : productDensity f N (ψ x) = f (ψ x k) * ∏ j : {i // i ≠ k}, f (s * x j) := by
        rw [productDensity_apply, Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ f (ψ x i)) k]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ by simp [ψ, dirichletChart_apply_coe]
      rw [hsplit, ENNReal.ofReal_mul (hf_pos _ hψk_pos).le,
        ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (hf_pos _ (mul_pos hs (hx'.1 j))).le)]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfk_le) bot_le
    · rw [Set.indicator_of_notMem hψR]; exact bot_le
  have hsub : dirichletChartRegion k ⊆ Set.univ.pi (fun _ : {i // i ≠ k} ↦ Set.Ioi (0 : ℝ)) :=
    fun _ hx j _ ↦ (mem_dirichletChartRegion_iff.mp hx).1 j
  calc ∫⁻ x in dirichletChartRegion k,
        R.indicator (fun η ↦ ENNReal.ofReal (productDensity f N η)) (ψ x)
      ≤ ∫⁻ x in dirichletChartRegion k,
          ENNReal.ofReal M * ∏ j : {i // i ≠ k}, ENNReal.ofReal (f (s * x j)) :=
        setLIntegral_mono_ae' (measurableSet_dirichletChartRegion k)
          (Filter.Eventually.of_forall hpw)
    _ ≤ ∫⁻ x in Set.univ.pi (fun _ : {i // i ≠ k} ↦ Set.Ioi (0 : ℝ)),
          ENNReal.ofReal M * ∏ j : {i // i ≠ k}, ENNReal.ofReal (f (s * x j)) :=
        lintegral_mono_set hsub
    _ = ENNReal.ofReal M *
          ∫⁻ x in Set.univ.pi (fun _ : {i // i ≠ k} ↦ Set.Ioi (0 : ℝ)),
            ∏ j : {i // i ≠ k}, ENNReal.ofReal (f (s * x j)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        rw [volume_pi, Measure.restrict_pi_pi]
        have hf_aem : AEMeasurable (fun y : ℝ ↦ ENNReal.ofReal (f (s * y)))
            (volume.restrict (Set.Ioi (0 : ℝ))) :=
          ENNReal.measurable_ofReal.comp_aemeasurable
            ((hf_cont.comp (continuous_const_mul s).continuousOn
              (fun y hy ↦ mul_pos hs hy)).aemeasurable measurableSet_Ioi)
        rw [TauCeti.lintegral_fintype_prod_eq_prod₀ _ (fun _ ↦ hf_aem)]
        refine ENNReal.prod_lt_top fun _ _ ↦ ?_
        rw [setLIntegral_Ioi_comp_mul_left (fun y ↦ ENNReal.ofReal (f y)) hs,
          ← ofReal_integral_eq_lintegral_ofReal hf_int
            (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hf_pos x hx).le)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- For any continuous strictly positive integrable function `f` on `(0, ∞)`, `productDensity f N`
is integrable with respect to `uniformSimplexMeasure N E` (without assuming `f` is bounded near
`0+`, covering Gamma densities with shape `0 < α < 1`). -/
theorem integrable_productDensity_uniformSimplexMeasure {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume) {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E) :
    Integrable (productDensity f N) (uniformSimplexMeasure N E) := by
  refine ⟨aestronglyMeasurable_productDensity_uniformSimplexMeasure hf_cont hN hE, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    ((ae_pos_uniformSimplexMeasure hN hE).mono fun _ hη ↦ productDensity_nonneg hf_pos hη)]
  let R : Fin N → Set (EuclideanSpace ℝ (Fin N)) := fun k ↦ {η | E ≤ η k}
  have hR_meas : ∀ k : Fin N, MeasurableSet (R k) := fun k ↦
    measurableSet_le measurable_const (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).measurable
  have hae_le :
      (fun η ↦ ENNReal.ofReal (productDensity f N η)) ≤ᵐ[uniformSimplexMeasure N E]
        fun η ↦ ∑ k : Fin N,
          (R k).indicator (fun η ↦ ENNReal.ofReal (productDensity f N η)) η := by
    filter_upwards [ae_mem_energySimplex_uniformSimplexMeasure hN hE] with η hη
    have hex : ∃ k : Fin N, E ≤ η k := by
      by_contra hall; push Not at hall
      have hlt : ∑ k : Fin N, η k < ∑ _k : Fin N, E :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun k _ ↦ hall k
      rw [sum_of_mem_energySimplex hN hη, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨k, hk⟩ := hex
    calc ENNReal.ofReal (productDensity f N η)
        = (R k).indicator (fun η ↦ ENNReal.ofReal (productDensity f N η)) η := by
          rw [Set.indicator_of_mem hk]
      _ ≤ ∑ j : Fin N, (R j).indicator (fun η ↦ ENNReal.ofReal (productDensity f N η)) η :=
          Finset.single_le_sum
            (f := fun j : Fin N ↦
              (R j).indicator (fun η ↦ ENNReal.ofReal (productDensity f N η)) η)
            (fun _ _ ↦ bot_le) (Finset.mem_univ k)
  have hsum_aem : ∀ k : Fin N, AEMeasurable
      ((R k).indicator (fun η ↦ ENNReal.ofReal (productDensity f N η)))
      (uniformSimplexMeasure N E) := fun k ↦
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (aestronglyMeasurable_productDensity_uniformSimplexMeasure hf_cont hN hE).aemeasurable
      ).indicator (hR_meas k)
  calc ∫⁻ η, ENNReal.ofReal (productDensity f N η) ∂uniformSimplexMeasure N E
      ≤ ∫⁻ η, ∑ k : Fin N,
          (R k).indicator (fun η ↦ ENNReal.ofReal (productDensity f N η)) η
            ∂uniformSimplexMeasure N E := lintegral_mono_ae hae_le
    _ = ∑ k : Fin N,
          ∫⁻ η in R k, ENNReal.ofReal (productDensity f N η) ∂uniformSimplexMeasure N E := by
        rw [lintegral_finset_sum_aem Finset.univ fun k _ ↦ hsum_aem k]
        exact Finset.sum_congr rfl fun k _ ↦ lintegral_indicator (hR_meas k) _
    _ < ∞ := ENNReal.sum_lt_top.mpr fun k _ ↦
        setLIntegral_sector_productDensity_lt_top hf_cont hf_pos hf_int hN hE k

/-- The normalizing constant `condProductNormConst f N E` is strictly positive for any continuous
strictly positive integrable `f` on `(0, ∞)`. -/
theorem condProductNormConst_pos {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ x > 0, 0 < f x) (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E) :
    0 < condProductNormConst f N E := by
  have _ := isProbabilityMeasure_uniformSimplexMeasure hN E
  rw [condProductNormConst_def,
    integral_pos_iff_support_of_nonneg_ae
      ((ae_pos_uniformSimplexMeasure hN hE).mono fun _ hη ↦ productDensity_nonneg hf_pos hη)
      (integrable_productDensity_uniformSimplexMeasure hf_cont hf_pos hf_int hN hE)]
  have hsub : {η : EuclideanSpace ℝ (Fin N) | ∀ j, 0 < η j} ⊆
      Function.support (productDensity f N) :=
    fun _ hη ↦ (productDensity_pos hf_pos hη).ne'
  have h1 := measure_eq_one_of_ae_mem EuclideanSpace.measurableSet_setOf_forall_pos
    (ae_pos_uniformSimplexMeasure hN hE)
  exact lt_of_lt_of_le (by rw [h1]; exact zero_lt_one) (measure_mono hsub)

/-- The conditional distribution `σ_{f,N,E}` of `ν_{f,N}` on the energy simplex `S_{N,E}`. -/
def condProductMeasure (f : ℝ → ℝ) (N : ℕ) (E : ℝ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  (uniformSimplexMeasure N E).withDensity
    (fun η ↦ ENNReal.ofReal (productDensity f N η / condProductNormConst f N E))

/-- Unfolding lemma for `condProductMeasure`. -/
theorem condProductMeasure_def (f : ℝ → ℝ) (N : ℕ) (E : ℝ) :
    condProductMeasure f N E =
      (uniformSimplexMeasure N E).withDensity
        (fun η ↦ ENNReal.ofReal (productDensity f N η / condProductNormConst f N E)) := by
  rw [condProductMeasure]

/-- `condProductMeasure f N E` is a genuine probability measure for any continuous strictly
positive integrable `f` on `(0, ∞)`. -/
theorem isProbabilityMeasure_condProductMeasure {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ x > 0, 0 < f x) (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E) :
    IsProbabilityMeasure (condProductMeasure f N E) := by
  have hZ := condProductNormConst_pos hf_cont hf_pos hf_int hN hE
  have hint :=
    (integrable_productDensity_uniformSimplexMeasure hf_cont hf_pos hf_int hN hE).div_const
      (condProductNormConst f N E)
  refine ⟨?_⟩
  rw [condProductMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_pos_uniformSimplexMeasure hN hE).mono fun _ hη ↦
        div_nonneg (productDensity_nonneg hf_pos hη) hZ.le),
    integral_div, ← condProductNormConst_def, div_self hZ.ne', ENNReal.ofReal_one]

/-- `condProductMeasure f N E` is concentrated on `energySimplex N E`. -/
theorem ae_mem_energySimplex_condProductMeasure (f : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N)
    {E : ℝ} (hE : 0 < E) :
    ∀ᵐ η ∂condProductMeasure f N E, η ∈ energySimplex N E := by
  rw [condProductMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_mem_energySimplex_uniformSimplexMeasure hN hE)

/-- Every coordinate is a.e. strictly positive under `condProductMeasure f N E`. -/
theorem ae_pos_condProductMeasure (f : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E) :
    ∀ᵐ η ∂condProductMeasure f N E, ∀ j, 0 < η j := by
  rw [condProductMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_pos_uniformSimplexMeasure hN hE)

end ConditionalMeasure

/-! ### Exact disintegration of `productDensityMeasure` along `condProductMeasure` -/

section Disintegration

private theorem equiv_symm_piSplitAt_symm_dirichletUnchart {N : ℕ} (i₀ : Fin N)
    (z : ℝ × ({i // i ≠ i₀} → ℝ)) :
    (EuclideanSpace.equiv (Fin N) ℝ).symm
        ((Equiv.piSplitAt i₀ (fun _ : Fin N ↦ ℝ)).symm (dirichletUnchart i₀ z)) =
      z.1 • dirichletChart i₀ z.2 := by
  ext i
  change (Equiv.piSplitAt i₀ (fun _ : Fin N ↦ ℝ)).symm (dirichletUnchart i₀ z) i =
    z.1 * dirichletChart i₀ z.2 i
  by_cases hi : i = i₀
  · subst hi; simp [Equiv.piSplitAt_symm_apply, dirichletUnchart_fst, dirichletChart_apply_self]
  · simp [Equiv.piSplitAt_symm_apply, hi, dirichletUnchart_snd_apply]

/-- Exact disintegration of `productDensityMeasure f N` into `condProductMeasure f N E`:
integrating any measurable `φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞` against `ν_{f,N}` equals
integrating `∫⁻ η, φ η ∂σ_{f,N,E}` against the marginal energy-slice weight
`Z(f, N, E) * N^N * E^(N - 1) / (N - 1)!` on `(0, ∞)`. -/
theorem lintegral_productDensityMeasure_eq_disintegration {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume) {N : ℕ} (hN : 1 ≤ N)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ η, φ η ∂productDensityMeasure f N =
      ∫⁻ E in Set.Ioi (0 : ℝ),
        (∫⁻ η, φ η ∂condProductMeasure f N E) *
          ENNReal.ofReal
            (condProductNormConst f N E * (N : ℝ) ^ N * E ^ (N - 1) /
              ((N - 1).factorial : ℝ)) := by
  let i₀ : Fin N := ⟨0, hN⟩
  let ν : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f x))
  have _ : IsFiniteMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hf_pos x hx).le)]
    exact ENNReal.ofReal_lt_top⟩
  have hf_aem : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (f x))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hf_cont.aemeasurable measurableSet_Ioi)
  let e_eucl : (Fin N → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toHomeomorph.toMeasurableEquiv
  let e_split : (Fin N → ℝ) ≃ᵐ ℝ × ({i // i ≠ i₀} → ℝ) :=
    (Homeomorph.piSplitAt i₀ (fun _ : Fin N ↦ ℝ)).toMeasurableEquiv
  let toE : ℝ × ({i // i ≠ i₀} → ℝ) → EuclideanSpace ℝ (Fin N) := fun z ↦ e_eucl (e_split.symm z)
  have htoE_meas : Measurable toE := e_eucl.measurable.comp e_split.symm.measurable
  have hsplit_mp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin N ↦ ν) i₀
  have hstep1 :
      ∫⁻ η, φ η ∂productDensityMeasure f N =
        ∫⁻ z, φ (toE z) ∂(ν.prod (Measure.pi fun _ : {i // i ≠ i₀} ↦ ν)) := by
    rw [productDensityMeasure_def,
      lintegral_map hφ (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.measurable,
      ← hsplit_mp.map_eq]
    change _ = ∫⁻ z, (φ ∘ toE) z ∂Measure.map
      (Equiv.piSplitAt i₀ fun _ ↦ ℝ) (Measure.pi fun _ ↦ ν)
    rw [lintegral_map (hφ.comp htoE_meas) hsplit_mp.measurable]
    refine lintegral_congr fun x ↦ ?_
    change φ (e_eucl x) = φ (e_eucl (e_split.symm (e_split x)))
    rw [e_split.symm_apply_apply]
  have htarget_eq :
      dirichletUnchartTarget i₀ =
        Set.Ioi (0 : ℝ) ×ˢ Set.univ.pi (fun _ : {i // i ≠ i₀} ↦ Set.Ioi (0 : ℝ)) := by
    ext z; simp [mem_dirichletUnchartTarget_iff]
  have hpi_aem : AEMeasurable (fun y : {i // i ≠ i₀} → ℝ ↦ ∏ j, ENNReal.ofReal (f (y j)))
      (Measure.pi fun _ : {i // i ≠ i₀} ↦ volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [← Measure.restrict_pi_pi, ← volume_pi]
    have hcont : ContinuousOn (fun y : {i // i ≠ i₀} → ℝ ↦ ∏ j, f (y j))
        (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ)) :=
      continuousOn_finset_prod_real Finset.univ fun j _ ↦
        hf_cont.comp (continuous_apply j).continuousOn fun _ hy ↦ hy j (Set.mem_univ j)
    have hmeas : MeasurableSet (Set.univ.pi fun _ : {i // i ≠ i₀} ↦ Set.Ioi (0 : ℝ)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    refine (ENNReal.measurable_ofReal.comp_aemeasurable (hcont.aemeasurable hmeas)).congr ?_
    exact ae_restrict_of_forall_mem hmeas fun y hy ↦
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hf_pos _ (hy j (Set.mem_univ j))).le
  have hdens_eq : ∀ z ∈ dirichletUnchartTarget i₀,
      ENNReal.ofReal (f z.1) * ∏ j : {i // i ≠ i₀}, ENNReal.ofReal (f (z.2 j)) =
        ENNReal.ofReal (productDensity f N (toE z)) := by
    intro z hz
    rw [mem_dirichletUnchartTarget_iff] at hz
    have h1 : toE z i₀ = z.1 := by
      change (Equiv.piSplitAt i₀ (fun _ : Fin N ↦ ℝ)).symm z i₀ = z.1
      simp [Equiv.piSplitAt_symm_apply]
    have h2 : ∀ j : {i // i ≠ i₀}, toE z j = z.2 j := fun j ↦ by
      change (Equiv.piSplitAt i₀ (fun _ : Fin N ↦ ℝ)).symm z j = z.2 j
      simp [Equiv.piSplitAt_symm_apply, j.2]
    rw [productDensity_apply, Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ f (toE z i)) i₀, h1,
      ENNReal.ofReal_mul (hf_pos _ hz.1).le,
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by rw [h2 j]; exact (hf_pos _ (hz.2 j)).le]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [h2 j]
  have hdens_aem : AEMeasurable
      (fun z : ℝ × ({i // i ≠ i₀} → ℝ) ↦
        ENNReal.ofReal (f z.1) * ∏ j : {i // i ≠ i₀}, ENNReal.ofReal (f (z.2 j)))
      (volume.restrict (dirichletUnchartTarget i₀)) := by
    have hcont : ContinuousOn (fun z : ℝ × ({i // i ≠ i₀} → ℝ) ↦ f z.1 * ∏ j, f (z.2 j))
        (dirichletUnchartTarget i₀) :=
      (hf_cont.comp continuous_fst.continuousOn
        fun _ hz ↦ (mem_dirichletUnchartTarget_iff.mp hz).1).mul
        (continuousOn_finset_prod_real Finset.univ fun j _ ↦
          hf_cont.comp ((continuous_apply j).comp continuous_snd).continuousOn
            fun _ hz ↦ (mem_dirichletUnchartTarget_iff.mp hz).2 j)
    refine (ENNReal.measurable_ofReal.comp_aemeasurable
      (hcont.aemeasurable (measurableSet_dirichletUnchartTarget i₀))).congr ?_
    refine ae_restrict_of_forall_mem (measurableSet_dirichletUnchartTarget i₀) fun z hz ↦ ?_
    have hz' := mem_dirichletUnchartTarget_iff.mp hz
    dsimp only [Function.comp_apply]
    rw [ENNReal.ofReal_mul (hf_pos _ hz'.1).le,
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hf_pos _ (hz'.2 j)).le]
  have hprod_eq :
      ν.prod (Measure.pi fun _ : {i // i ≠ i₀} ↦ ν) =
        ((volume : Measure (ℝ × ({i // i ≠ i₀} → ℝ))).restrict
          (dirichletUnchartTarget i₀)).withDensity
          (fun z ↦ ENNReal.ofReal (f z.1) * ∏ j : {i // i ≠ i₀}, ENNReal.ofReal (f (z.2 j))) := by
    dsimp only [ν]
    rw [TauCeti.pi_withDensity₀ _ (fun _ ↦ hf_aem),
      MeasureTheory.prod_withDensity₀ hf_aem hpi_aem,
      ← Measure.restrict_pi_pi, ← volume_pi, Measure.prod_restrict, ← htarget_eq]; rfl
  have hstep2 :
      ∫⁻ z, φ (toE z) ∂(ν.prod (Measure.pi fun _ : {i // i ≠ i₀} ↦ ν)) =
        ∫⁻ z in dirichletUnchartTarget i₀,
          φ (toE z) * ENNReal.ofReal (productDensity f N (toE z)) := by
    rw [hprod_eq]
    change ∫⁻ z, (φ ∘ toE) z ∂_ = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ hdens_aem (hφ.comp htoE_meas).aemeasurable]
    exact setLIntegral_congr_fun (measurableSet_dirichletUnchartTarget i₀) fun z hz ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, hdens_eq z hz, mul_comm]
  have hcard : Fintype.card {i : Fin N // i ≠ i₀} = N - 1 := by simp [Fintype.card_fin]
  have hsource_eq : dirichletUnchartSource i₀ = Set.Ioi (0 : ℝ) ×ˢ dirichletChartRegion i₀ := by
    ext w; simp [mem_dirichletUnchartSource_iff, mem_dirichletChartRegion_iff]
  have hF_target_aem :
      AEMeasurable (fun z ↦ φ (toE z) * ENNReal.ofReal (productDensity f N (toE z)))
        (volume.restrict (dirichletUnchartTarget i₀)) :=
    (hφ.comp htoE_meas).aemeasurable.mul
      (hdens_aem.congr (ae_restrict_of_forall_mem
        (measurableSet_dirichletUnchartTarget i₀) hdens_eq))
  have hstep3 :
      ∫⁻ z in dirichletUnchartTarget i₀,
          φ (toE z) * ENNReal.ofReal (productDensity f N (toE z)) =
        ∫⁻ s in Set.Ioi (0 : ℝ),
          (∫⁻ x in dirichletChartRegion i₀,
            φ (s • dirichletChart i₀ x) *
              ENNReal.ofReal (productDensity f N (s • dirichletChart i₀ x))) *
            ENNReal.ofReal (s ^ (N - 1)) := by
    have hcomp_aem' : AEMeasurable
        (fun w ↦ φ (toE (dirichletUnchart i₀ w)) *
          ENNReal.ofReal (productDensity f N (toE (dirichletUnchart i₀ w))))
        (volume.restrict (dirichletUnchartSource i₀)) :=
      (hF_target_aem.comp_quasiMeasurePreserving
        ⟨(measurable_dirichletUnchart i₀).aemeasurable,
          by rw [map_dirichletUnchart_withDensity i₀]⟩).mono_ac
        (absolutelyContinuous_withDensity_ofReal (measurable_fst.pow_const _).aemeasurable
          (ae_restrict_of_forall_mem (measurableSet_dirichletUnchartSource i₀)
            fun w hw ↦ pow_pos (mem_dirichletUnchartSource_iff.mp hw).1 _))
    have hjac_aem : AEMeasurable
        (fun z : ℝ × ({i // i ≠ i₀} → ℝ) ↦ ENNReal.ofReal (z.1 ^ Fintype.card {i // i ≠ i₀}))
        (volume.restrict (dirichletUnchartSource i₀)) :=
      (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).aemeasurable
    rw [← map_dirichletUnchart_withDensity i₀] at hF_target_aem ⊢
    rw [lintegral_map' hF_target_aem (measurable_dirichletUnchart i₀).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul₀ hjac_aem hcomp_aem']
    have hcongr :
        ∫⁻ w in dirichletUnchartSource i₀,
            ENNReal.ofReal (w.1 ^ Fintype.card {i // i ≠ i₀}) *
              (φ (toE (dirichletUnchart i₀ w)) *
                ENNReal.ofReal (productDensity f N (toE (dirichletUnchart i₀ w)))) =
          ∫⁻ w in Set.Ioi (0 : ℝ) ×ˢ dirichletChartRegion i₀,
            φ (w.1 • dirichletChart i₀ w.2) *
              ENNReal.ofReal (productDensity f N (w.1 • dirichletChart i₀ w.2)) *
              ENNReal.ofReal (w.1 ^ (N - 1)) := by
      rw [hsource_eq]
      refine setLIntegral_congr_fun
        (measurableSet_Ioi.prod (measurableSet_dirichletChartRegion i₀)) fun w _ ↦ ?_
      have hpt : toE (dirichletUnchart i₀ w) = w.1 • dirichletChart i₀ w.2 :=
        equiv_symm_piSplitAt_symm_dirichletUnchart i₀ w
      rw [hpt, hcard, mul_comm]
    simp only [Pi.mul_apply]; rw [hcongr]
    let μP : Measure (ℝ × ({i // i ≠ i₀} → ℝ)) :=
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (dirichletChartRegion i₀))
    have hprod_rest :
        (volume : Measure (ℝ × ({i // i ≠ i₀} → ℝ))).restrict
          (Set.Ioi (0 : ℝ) ×ˢ dirichletChartRegion i₀) = μP := by
      dsimp only [μP]; rw [Measure.prod_restrict]; rfl
    rw [hprod_rest]
    have hint_prod_aem : AEMeasurable
        (fun w : ℝ × ({i // i ≠ i₀} → ℝ) ↦
          φ (w.1 • dirichletChart i₀ w.2) *
            ENNReal.ofReal (productDensity f N (w.1 • dirichletChart i₀ w.2)) *
            ENNReal.ofReal (w.1 ^ (N - 1))) μP := by
      have h1 : AEMeasurable
          (fun w : ℝ × ({i // i ≠ i₀} → ℝ) ↦
            φ (w.1 • dirichletChart i₀ w.2) *
              ENNReal.ofReal (productDensity f N (w.1 • dirichletChart i₀ w.2))) μP := by
        rw [← hprod_rest, ← hsource_eq]
        exact hcomp_aem'.congr (Filter.Eventually.of_forall fun w ↦ by
          have hpt : toE (dirichletUnchart i₀ w) = w.1 • dirichletChart i₀ w.2 :=
            equiv_symm_piSplitAt_symm_dirichletUnchart i₀ w
          dsimp only; rw [hpt])
      exact h1.mul (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).aemeasurable
    rw [lintegral_prod _ hint_prod_aem]
    refine setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
    dsimp only; exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let inner (s : ℝ) : ℝ≥0∞ :=
    ∫⁻ x in dirichletChartRegion i₀,
      φ (s • dirichletChart i₀ x) * ENNReal.ofReal (productDensity f N (s • dirichletChart i₀ x))
  rw [hstep1, hstep2, hstep3]
  have hsubN : ∫⁻ s in Set.Ioi (0 : ℝ), inner s * ENNReal.ofReal (s ^ (N - 1)) =
      ENNReal.ofReal (N : ℝ) * ∫⁻ E in Set.Ioi (0 : ℝ),
        inner ((N : ℝ) * E) * ENNReal.ofReal (((N : ℝ) * E) ^ (N - 1)) := by
    have hch := setLIntegral_Ioi_comp_mul_left
      (fun s ↦ inner s * ENNReal.ofReal (s ^ (N - 1))) hNpos
    rw [hch, ← mul_assoc, ← ENNReal.ofReal_mul hNpos.le, mul_inv_cancel₀ hNpos.ne',
      ENNReal.ofReal_one, one_mul]
  change ∫⁻ s in Set.Ioi (0 : ℝ), inner s * ENNReal.ofReal (s ^ (N - 1)) = _
  rw [hsubN, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun E hE ↦ ?_
  have hZ := condProductNormConst_pos hf_cont hf_pos hf_int hN hE
  have hfac_pos : (0 : ℝ) < ((N - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hF_aem :=
    (aestronglyMeasurable_productDensity_uniformSimplexMeasure hf_cont hN hE).aemeasurable
  have hFaem : AEMeasurable (fun η ↦ φ η * ENNReal.ofReal (productDensity f N η))
      (uniformSimplexMeasure N E) :=
    hφ.aemeasurable.mul (ENNReal.measurable_ofReal.comp_aemeasurable hF_aem)
  have hcond_aem : AEMeasurable
      (fun η ↦ ENNReal.ofReal (productDensity f N η / condProductNormConst f N E))
      (uniformSimplexMeasure N E) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hF_aem.div_const (condProductNormConst f N E))
  have hlhs : ∫⁻ η, φ η * ENNReal.ofReal (productDensity f N η) ∂uniformSimplexMeasure N E =
      ENNReal.ofReal ((N - 1).factorial : ℝ) * inner ((N : ℝ) * E) := by
    rw [uniformSimplexMeasure_eq_smul_map_chart hN E i₀] at hFaem ⊢
    rw [lintegral_map' hFaem
      ((continuous_const_smul _).measurable.comp measurable_dirichletChart).aemeasurable,
      lintegral_smul_measure, smul_eq_mul]
  have hrhs : ∫⁻ η, φ η * ENNReal.ofReal (productDensity f N η) ∂uniformSimplexMeasure N E =
      (∫⁻ η, φ η ∂condProductMeasure f N E) * ENNReal.ofReal (condProductNormConst f N E) := by
    rw [condProductMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hcond_aem hφ.aemeasurable,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_uniformSimplexMeasure hN hE] with η hη
    have hdiv : ENNReal.ofReal (productDensity f N η / condProductNormConst f N E) *
          ENNReal.ofReal (condProductNormConst f N E) =
        ENNReal.ofReal (productDensity f N η) := by
      rw [← ENNReal.ofReal_mul (div_nonneg (productDensity_nonneg hf_pos hη) hZ.le),
        div_mul_cancel₀ _ hZ.ne']
    dsimp only [Pi.mul_apply]; rw [← hdiv]; ring
  have hfac_ne0 : ENNReal.ofReal ((N - 1).factorial : ℝ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hfac_pos).ne'
  have hinner_div : inner ((N : ℝ) * E) =
      (∫⁻ η, φ η ∂condProductMeasure f N E) * ENNReal.ofReal (condProductNormConst f N E) *
        (ENNReal.ofReal ((N - 1).factorial : ℝ))⁻¹ := by
    calc inner ((N : ℝ) * E)
        = (ENNReal.ofReal ((N - 1).factorial : ℝ))⁻¹ *
            (ENNReal.ofReal ((N - 1).factorial : ℝ) * inner ((N : ℝ) * E)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_ne0 ENNReal.ofReal_ne_top, one_mul]
      _ = _ := by rw [← hlhs, hrhs]; ring
  rw [hinner_div]
  have hpowN : (N : ℝ) * ((N : ℝ) * E) ^ (N - 1) = (N : ℝ) ^ N * E ^ (N - 1) := by
    rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hN]
  have hcoeff : ENNReal.ofReal (condProductNormConst f N E) * ENNReal.ofReal (N : ℝ) *
        ENNReal.ofReal (((N : ℝ) * E) ^ (N - 1)) * (ENNReal.ofReal ((N - 1).factorial : ℝ))⁻¹ =
      ENNReal.ofReal (condProductNormConst f N E * (N : ℝ) ^ N * E ^ (N - 1) /
        ((N - 1).factorial : ℝ)) := by
    rw [← ENNReal.ofReal_mul hZ.le, ← ENNReal.ofReal_mul (mul_nonneg hZ.le hNpos.le),
      ← ENNReal.ofReal_inv_of_pos hfac_pos,
      ← ENNReal.ofReal_mul
        (mul_nonneg (mul_nonneg hZ.le hNpos.le) (pow_nonneg (mul_pos hNpos hE).le _))]
    congr 1; rw [mul_assoc (condProductNormConst f N E), hpowN, ← mul_assoc, div_eq_mul_inv]
  rw [← hcoeff]; ring

/-- Conditional expectation identity for mean-energy events: restricting the integral of `φ` under
`productDensityMeasure f N` to configurations whose mean energy `(1 / N) * ∑ j, η j` lies in a
measurable set `A` disintegrates into `σ_{f,N,E}` over `E ∈ (0, ∞) ∩ A`. -/
theorem setLIntegral_meanEnergy_productDensityMeasure {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume) {N : ℕ} (hN : 1 ≤ N)
    {A : Set ℝ} (hA : MeasurableSet A)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ η in {η : EuclideanSpace ℝ (Fin N) | (1 / (N : ℝ)) * ∑ j, η j ∈ A},
        φ η ∂productDensityMeasure f N =
      ∫⁻ E in Set.Ioi (0 : ℝ) ∩ A,
        (∫⁻ η, φ η ∂condProductMeasure f N E) *
          ENNReal.ofReal
            (condProductNormConst f N E * (N : ℝ) ^ N * E ^ (N - 1) /
              ((N - 1).factorial : ℝ)) := by
  let S : Set (EuclideanSpace ℝ (Fin N)) := {η | (1 / (N : ℝ)) * ∑ j, η j ∈ A}
  have hS_meas : MeasurableSet S :=
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).measurable)) hA
  rw [← lintegral_indicator hS_meas,
    lintegral_productDensityMeasure_eq_disintegration hf_cont hf_pos hf_int hN
      (hφ.indicator hS_meas),
    Set.inter_comm, ← setLIntegral_indicator hA]
  refine setLIntegral_congr_fun measurableSet_Ioi fun E hE ↦ ?_
  by_cases hEA : E ∈ A
  · rw [Set.indicator_of_mem hEA]
    congr 1; refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_energySimplex_condProductMeasure f hN hE] with η hη
    have hηS : η ∈ S := by
      simp only [S, Set.mem_ofPred_eq, (mem_energySimplex_iff.mp hη).2]; exact hEA
    rw [Set.indicator_of_mem hηS]
  · rw [Set.indicator_of_notMem hEA]
    have hae : S.indicator φ =ᵐ[condProductMeasure f N E] fun _ ↦ 0 := by
      filter_upwards [ae_mem_energySimplex_condProductMeasure f hN hE] with η hη
      have hηS : η ∉ S := by
        simp only [S, Set.mem_ofPred_eq, (mem_energySimplex_iff.mp hη).2]; exact hEA
      rw [Set.indicator_of_notMem hηS]
    rw [lintegral_congr_ae hae, lintegral_zero, zero_mul]

end Disintegration

/-! ### Scaling pushforward of `condProductMeasure` and Erratum #5 counterexample -/

section ScalingAndErratum5

private theorem condProductMeasure_map_scale {f : ℝ → ℝ} {N : ℕ}
    {E t : ℝ} (hE : 0 < E) (ht : 0 < t) :
    (condProductMeasure f N E).map (fun η ↦ t • η) =
      (uniformSimplexMeasure N (t * E)).withDensity
        (fun η ↦ ENNReal.ofReal (productDensity f N (t⁻¹ • η) / condProductNormConst f N E)) := by
  let e : EuclideanSpace ℝ (Fin N) ≃ᵐ EuclideanSpace ℝ (Fin N) :=
    (Homeomorph.smulOfNeZero t ht.ne').toMeasurableEquiv
  have he_symm : (e.symm : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =
      fun η ↦ t⁻¹ • η := Homeomorph.smulOfNeZero_symm_apply ht.ne'
  have hscale_unif : (uniformSimplexMeasure N E).map e = uniformSimplexMeasure N (t * E) := by
    have htE : (t * E) / E = t := mul_div_cancel_right₀ t hE.ne'
    change (uniformSimplexMeasure N E).map (fun η : EuclideanSpace ℝ (Fin N) ↦ t • η) = _
    simpa only [htE] using uniformSimplexMeasure_scale (N := N) (E' := t * E) hE
  rw [condProductMeasure_def]
  change ((uniformSimplexMeasure N E).withDensity _).map e = _
  rw [MeasurableEquiv.map_withDensity, hscale_unif, he_symm]

/-- Counterexample showing the inverse scaling map `η ↦ t⁻¹ • η` fails to push `σ_{f,N,E}` forward
to `σ_{f,N,tE}`: for the exponential probability density `f(x) = exp(-x) = gammaPDFReal 1 1 x` at
`E = 1` and `t = 2`, the pushforward under `2⁻¹ • ·` disagrees with `σ_{f,N,2}`. -/
theorem literalScaleMap_counterexample {N : ℕ} (hN : 1 ≤ N) :
    let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
    ContDiffOn ℝ 1 f (Set.Ioi 0) ∧
      (∀ x > 0, 0 < f x) ∧
      IntegrableOn f (Set.Ioi 0) volume ∧
      (∫ x in Set.Ioi (0 : ℝ), f x = 1) ∧
      (∀ x > 0, f x = gammaPDFReal 1 1 x) ∧
      (condProductMeasure f N 1).map (fun η ↦ (2 : ℝ)⁻¹ • η) ≠
        condProductMeasure f N (2 * 1) := by
  intro f
  have hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0) := (Real.contDiff_exp.comp contDiff_neg).contDiffOn
  have hf_pos : ∀ x > 0, 0 < f x := fun x _ ↦ Real.exp_pos (-x)
  have hf_int : IntegrableOn f (Set.Ioi 0) volume := integrableOn_exp_neg_Ioi 0
  have hf_gamma : ∀ x > 0, f x = gammaPDFReal 1 1 x := fun x hx ↦ by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]; simp [f, Real.Gamma_one]
  refine ⟨hf_c1, hf_pos, hf_int, integral_exp_neg_Ioi_zero, hf_gamma, fun heq ↦ ?_⟩
  have _ : IsProbabilityMeasure (condProductMeasure f N 2) :=
    isProbabilityMeasure_condProductMeasure hf_c1.continuousOn hf_pos hf_int hN two_pos
  have hmeas2 : condProductMeasure f N (2 * 1) (energySimplex N 2) = 1 := by
    rw [mul_one]
    exact measure_eq_one_of_ae_mem (measurableSet_energySimplex N 2)
      (ae_mem_energySimplex_condProductMeasure f hN two_pos)
  have hmeas1 :
      ((condProductMeasure f N 1).map (fun η ↦ (2 : ℝ)⁻¹ • η)) (energySimplex N 2) = 0 := by
    rw [Measure.map_apply (continuous_const_smul _).measurable (measurableSet_energySimplex N 2)]
    have hdisj : ∀ᵐ η ∂condProductMeasure f N 1,
        η ∉ (fun η : EuclideanSpace ℝ (Fin N) ↦ (2 : ℝ)⁻¹ • η) ⁻¹' energySimplex N 2 := by
      filter_upwards [ae_mem_energySimplex_condProductMeasure f hN one_pos] with η hη hmem
      have h1 := sum_of_mem_energySimplex hN hη
      have h2 := sum_of_mem_energySimplex hN hmem
      simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1] at h2
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      linarith
    have hnull := ae_iff.mp hdisj
    simp only [not_not] at hnull
    exact hnull
  exact zero_ne_one (show (0 : ℝ≥0∞) = 1 by rw [← hmeas1, heq, hmeas2])

end ScalingAndErratum5

/-! ### Repaired Lemma `\label{Gamma}` and Erratum #6 counterexamples -/

section LemmaGamma

/-- Any continuous midpoint-affine real function on a convex subset `s ⊆ ℝ` containing two
distinct points is affine on `s`. -/
private theorem affine_on_convex_of_midpoint {s : Set ℝ} (hs : Convex ℝ s)
    {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u < v) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ s)
    (hmid : ∀ x ∈ s, ∀ y ∈ s, φ ((x + y) / 2) = (φ x + φ y) / 2) :
    ∃ a b : ℝ, ∀ x ∈ s, φ x = a * x + b := by
  have hconv : ConvexOn ℝ s φ :=
    TauCeti.convexOn_of_midpoint hs hcont.upperSemicontinuousOn fun x hx y hy ↦ by
      rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul, ← div_eq_inv_mul, hmid x hx y hy]
  have hneg : ConvexOn ℝ s (-φ) :=
    TauCeti.convexOn_of_midpoint hs hcont.neg.upperSemicontinuousOn fun x hx y hy ↦ by
      rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul, ← div_eq_inv_mul]
      simp only [Pi.neg_apply, hmid x hx y hy]; linarith
  have hseg : ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      φ ((1 - t) * x + t * y) = (1 - t) * φ x + t * φ y := fun x hx y hy t ht ↦ by
    have h1 := hconv.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have h2 := hneg.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [Pi.neg_apply, smul_eq_mul] at h1 h2; linarith
  let a : ℝ := (φ v - φ u) / (v - u)
  let b : ℝ := φ u - a * u
  refine ⟨a, b, fun x hx ↦ ?_⟩
  have huv_ne : v - u ≠ 0 := (sub_pos.mpr huv).ne'
  rcases le_total x u with hxu | hux
  · rcases eq_or_lt_of_le hxu with rfl | hlt
    · simp only [b]; ring
    · have hxv : 0 < v - x := by linarith
      let t : ℝ := (u - x) / (v - x)
      have hval := hseg x hx v hv t
        ⟨div_nonneg (by linarith) hxv.le, (div_le_one hxv).mpr (by linarith)⟩
      have hcomb : (1 - t) * x + t * v = u := by simp only [t]; field_simp [hxv.ne']; ring
      have h1t : 1 - t = (v - u) / (v - x) := by simp only [t]; field_simp [hxv.ne']; ring
      rw [hcomb] at hval
      have hsolve : φ x = (φ u - t * φ v) / (1 - t) := by
        have hpos : 0 < 1 - t := by rw [h1t]; exact div_pos (sub_pos.mpr huv) hxv
        field_simp [hpos.ne']; linarith
      rw [hsolve, h1t]; simp only [a, b, t]; field_simp [hxv.ne', huv_ne]; ring
  · rcases le_total x v with hxv | hvx
    · let t : ℝ := (x - u) / (v - u)
      have hval := hseg u hu v hv t
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (sub_pos.mpr huv)).mpr (by linarith)⟩
      have hcomb : (1 - t) * u + t * v = x := by simp only [t]; field_simp [huv_ne]; ring
      rw [hcomb] at hval; rw [hval]; simp only [a, b, t]; field_simp [huv_ne]; ring
    · have hux_pos : 0 < x - u := by linarith
      let t : ℝ := (v - u) / (x - u)
      have hval := hseg u hu x hx t
        ⟨div_nonneg (by linarith) hux_pos.le, (div_le_one hux_pos).mpr (by linarith)⟩
      have hcomb : (1 - t) * u + t * x = v := by simp only [t]; field_simp [hux_pos.ne']; ring
      rw [hcomb] at hval
      have hsolve : φ x = (φ v - (1 - t) * φ u) / t := by
        have ht_pos : 0 < t := div_pos (sub_pos.mpr huv) hux_pos
        field_simp [ht_pos.ne']; linarith
      rw [hsolve]; simp only [a, b, t]; field_simp [hux_pos.ne', huv_ne]; ring

/-- Continuous affine-sum characterization on the energy simplex: for `3 ≤ N` and `0 < E`, if
`φ : ℝ → ℝ` is continuous on `(0, ∞)` and `∑ j, φ (η j)` is constant on the open energy simplex
`{η ∈ S_{N,E} | ∀ j, 0 < η j}`, then `φ` is affine on `(0, N * E)`. -/
theorem affine_of_sum_const_on_energySimplex_continuous {N : ℕ} (hN : 3 ≤ N)
    {E : ℝ} (hE : 0 < E) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Ioi 0))
    (hconst : ∃ C : ℝ, ∀ η ∈ energySimplex N E, (∀ j, 0 < η j) → ∑ j, φ (η j) = C) :
    ∃ a b : ℝ, ∀ x ∈ Set.Ioo 0 ((N : ℝ) * E), φ x = a * x + b := by
  obtain ⟨C, hC⟩ := hconst
  have hN2_nat : 2 ≤ N := by omega
  let S : ℝ := (N : ℝ) * E
  have hS : 0 < S := mul_pos (Nat.cast_pos.mpr (by omega)) hE
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  have hpair : ∀ u v u' v' : ℝ,
      0 < u → 0 < v → 0 < u' → 0 < v' → u + v = u' + v' → u + v < S →
        φ u + φ v = φ u' + φ v' := by
    intro u v u' v' hu hv hu' hv' hsum_eq hlt
    let r : ℝ := (S - (u + v)) / ((N : ℝ) - 2)
    have hr : 0 < r := div_pos (sub_pos.mpr hlt) hN2
    have hmem : ∀ a b : ℝ, 0 < a → 0 < b → a + b = u + v →
        pairVec hN2_nat a b r ∈ energySimplex N E := fun a b ha hb hab ↦ by
      refine mem_energySimplex_iff.mpr ⟨fun j ↦ (pairVec_pos hN2_nat ha hb hr j).le, ?_⟩
      have hsum : ∑ j : Fin N, pairVec hN2_nat a b r j = a + b + ((N : ℝ) - 2) * r :=
        sum_comp_pairVec hN2_nat id a b r
      have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      rw [hsum, hab]; simp only [r, S]; field_simp [hN2.ne', hNne]; ring
    have h1 := hC _ (hmem u v hu hv rfl) (pairVec_pos hN2_nat hu hv hr)
    have h2 := hC _ (hmem u' v' hu' hv' hsum_eq.symm) (pairVec_pos hN2_nat hu' hv' hr)
    rw [sum_comp_pairVec] at h1 h2; linarith
  have hmid_half : ∀ x ∈ Set.Ioo 0 (S / 2), ∀ y ∈ Set.Ioo 0 (S / 2),
      φ ((x + y) / 2) = (φ x + φ y) / 2 := fun x hx y hy ↦ by
    have hm : 0 < (x + y) / 2 := by linarith [hx.1, hy.1]
    have h := hpair x y ((x + y) / 2) ((x + y) / 2) hx.1 hy.1 hm hm (by ring)
      (by linarith [hx.2, hy.2])
    linarith
  obtain ⟨a, b, hab_half⟩ := affine_on_convex_of_midpoint (convex_Ioo 0 (S / 2))
    (u := S / 6) (v := S / 3) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith) (hφ.mono fun _ hx ↦ hx.1) hmid_half
  refine ⟨a, b, fun x hx ↦ ?_⟩
  have hxS : x < S := hx.2
  by_cases hxhalf : x < S / 2
  · exact hab_half x ⟨hx.1, hxhalf⟩
  · push Not at hxhalf
    let t : ℝ := (S - x) / 2
    let m : ℝ := (x + t) / 2
    have ht_mem : t ∈ Set.Ioo 0 (S / 2) :=
      ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have hm_mem : m ∈ Set.Ioo 0 (S / 2) :=
      ⟨by dsimp only [m]; linarith [hx.1, ht_mem.1], by dsimp only [m, t]; linarith⟩
    have hxt : x + t < S := by dsimp only [t]; linarith
    have h := hpair x t m m hx.1 ht_mem.1 hm_mem.1 hm_mem.1 (by dsimp only [m]; ring) hxt
    rw [hab_half t ht_mem, hab_half m hm_mem] at h
    have hlin : φ x = a * (2 * m - t) + b := by linarith
    rw [hlin]; congr 1; congr 1; dsimp only [m]; ring

/-- Smooth affine-sum characterization on the energy simplex: for `3 ≤ N` and `0 < E`, if
`φ : ℝ → ℝ` is `C¹` on `(0, ∞)` and `∑ j, φ (η j)` is constant on the open energy simplex
`{η ∈ S_{N,E} | ∀ j, 0 < η j}`, then `φ` is affine on `(0, N * E)`. -/
theorem affine_of_sum_const_on_energySimplex {N : ℕ} (hN : 3 ≤ N) {E : ℝ} (hE : 0 < E)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Set.Ioi 0))
    (hconst : ∃ C : ℝ, ∀ η ∈ energySimplex N E, (∀ j, 0 < η j) → ∑ j, φ (η j) = C) :
    ∃ a b : ℝ, ∀ x ∈ Set.Ioo 0 ((N : ℝ) * E), φ x = a * x + b :=
  affine_of_sum_const_on_energySimplex_continuous hN hE hφ.continuousOn hconst

/-- Counterexample showing the domain restriction `(0, N * E)` is necessary in the affine-sum
characterization: `φ(x) = (max 0 (x - N * E))^2` is `C¹` on `(0, ∞)` and vanishes identically on
`energySimplex N E`, yet is not affine on `(0, ∞)`. -/
theorem lemma_Gamma_counterexample_unbounded {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E) :
    let φ : ℝ → ℝ := fun x ↦ (max 0 (x - (N : ℝ) * E)) ^ 2
    ContDiffOn ℝ 1 φ (Set.Ioi 0) ∧
      (∀ η ∈ energySimplex N E, ∑ j, φ (η j) = 0) ∧
      ¬ ∃ a b : ℝ, ∀ x > 0, φ x = a * x + b := by
  intro φ
  let S : ℝ := (N : ℝ) * E
  have hS : 0 < S := mul_pos (Nat.cast_pos.mpr hN) hE
  have hderiv : ∀ x : ℝ, HasDerivAt φ (2 * max 0 (x - S)) x := fun x ↦ by
    rcases lt_trichotomy x S with hlt | rfl | hgt
    · have hzero : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds hlt] with y hy
        simp [φ, S, max_eq_left (sub_nonpos.mpr hy.le)]
      rw [max_eq_left (sub_nonpos.mpr hlt.le), mul_zero]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero
    · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ t : ℝ, ‖t⁻¹ • (φ (S + t) - φ S)‖ ≤ ‖t‖ := fun t ↦ by
        by_cases ht : t = 0
        · simp [ht]
        · have hmax : |max 0 t| ≤ |t| := by
            rw [abs_of_nonneg (le_max_left 0 t)]; exact max_le (abs_nonneg t) (le_abs_self t)
          simp only [φ, S, add_sub_cancel_left, sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_inv, abs_pow]
          calc |t|⁻¹ * |max 0 t| ^ 2 ≤ |t|⁻¹ * |t| ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hmax 2)
                  (inv_nonneg.mpr (abs_nonneg _))
            _ = |t| := by field_simp [abs_ne_zero.mpr ht]
      refine squeeze_zero_norm hbound ?_
      have htend : Filter.Tendsto (fun t : ℝ ↦ ‖t‖) (𝓝[≠] 0) (𝓝 ‖(0 : ℝ)‖) :=
        (continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      rwa [norm_zero] at htend
    · have hsq : φ =ᶠ[𝓝 x] fun y ↦ (y - S) ^ 2 := by
        filter_upwards [eventually_gt_nhds hgt] with y hy
        simp [φ, S, max_eq_right (sub_nonneg.mpr hy.le)]
      rw [max_eq_right (sub_nonneg.mpr hgt.le)]
      simpa using (((hasDerivAt_id x).sub_const S).pow 2).congr_of_eventuallyEq hsq
  have hc1 : ContDiffOn ℝ 1 φ (Set.Ioi 0) := by
    refine (contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩).contDiffOn
    have hdeq : deriv φ = fun x ↦ 2 * max 0 (x - S) := funext fun x ↦ (hderiv x).deriv
    rw [hdeq]
    exact continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))
  refine ⟨hc1, fun η hη ↦ Finset.sum_eq_zero fun j _ ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · simp [φ, max_eq_left (sub_nonpos.mpr (coord_le_of_mem_energySimplex hη j))]
  · have h1 := hab (S / 2) (by linarith)
    have h2 := hab S hS
    have h3 := hab (S + 1) (by linarith)
    have hv1 : φ (S / 2) = 0 := by
      simp [φ, S, max_eq_left (show S / 2 - S ≤ 0 by linarith)]
    have hv2 : φ S = 0 := by simp [φ, S]
    have hv3 : φ (S + 1) = 1 := by simp [φ, S]
    rw [hv1] at h1; rw [hv2] at h2; rw [hv3] at h3; nlinarith

/-- Counterexample showing `3 ≤ N` is necessary in the affine-sum characterization: for `N = 2`
and `0 < E`, `φ(x) = (x - E)^3` is `C¹` on `(0, ∞)` and satisfies `∑ j, φ (η j) = 0` on
`energySimplex 2 E`, yet is not affine even on `(0, 2 * E)`. -/
theorem lemma_Gamma_counterexample_two {E : ℝ} (hE : 0 < E) :
    let φ : ℝ → ℝ := fun x ↦ (x - E) ^ 3
    ContDiffOn ℝ 1 φ (Set.Ioi 0) ∧
      (∀ η ∈ energySimplex 2 E, ∑ j, φ (η j) = 0) ∧
      ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ioo 0 ((2 : ℕ) * E), φ x = a * x + b := by
  intro φ
  refine ⟨((contDiff_id.sub contDiff_const).pow 3).contDiffOn,
    fun η hη ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · have hsum : η 0 + η 1 = 2 * E := by
      simpa [Fin.sum_univ_two] using sum_of_mem_energySimplex (by omega : 1 ≤ 2) hη
    rw [Fin.sum_univ_two]
    have h1 : η 1 - E = -(η 0 - E) := by linarith
    simp only [φ, h1]; ring
  · have h1 := hab E ⟨hE, by norm_num; linarith⟩
    have h2 := hab (3 * E / 2) ⟨by linarith, by norm_num; linarith⟩
    have h3 := hab (7 * E / 4) ⟨by linarith, by norm_num; linarith⟩
    simp only [φ] at h1 h2 h3; nlinarith [pow_pos hE 3]

end LemmaGamma

/-! ### Main characterization theorem of Section 7 -/

section MainTheorem

private theorem setIntegral_Ioi_gammaPDFReal {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), gammaPDFReal α r x = 1 := by
  have hint : IntegrableOn (gammaPDFReal α r) (Set.Ioi 0) volume :=
    (TauCeti.Probability.integrable_gammaPDFReal hα hr).integrableOn
  have hlin : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal α r x) = 1 := by
    have hae : (Set.Ioi (0 : ℝ)).indicator (gammaPDF α r) =ᵐ[volume] gammaPDF α r := by
      have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [h0] with x hx
      by_cases hpos : 0 < x
      · rw [Set.indicator_of_mem hpos]
      · rw [Set.indicator_of_notMem hpos,
          gammaPDF_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hx)]
    calc ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal α r x)
        = ∫⁻ x in Set.Ioi (0 : ℝ), gammaPDF α r x :=
          setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
            rw [gammaPDF_of_nonneg hx.le, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
      _ = ∫⁻ x, (Set.Ioi (0 : ℝ)).indicator (gammaPDF α r) x :=
          (lintegral_indicator measurableSet_Ioi _).symm
      _ = ∫⁻ x, gammaPDF α r x := lintegral_congr_ae hae
      _ = 1 := lintegral_gammaPDF_eq_one hα hr
  have hof : ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), gammaPDFReal α r x) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ gammaPDFReal_nonneg hα hr x),
      hlin, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    gammaPDFReal_nonneg hα hr x) zero_le_one).mp hof

private theorem scale_invariance_of_gammaPDF {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : 0 < E)
    {f : ℝ → ℝ} {α r : ℝ}
    (hf_eq : ∀ x > 0, f x = gammaPDFReal α r x) {t : ℝ} (ht : 0 < t) :
    (condProductMeasure f N E).map (fun η ↦ t • η) = condProductMeasure f N (t * E) := by
  have htE : 0 < t * E := mul_pos ht hE
  rw [condProductMeasure_map_scale hE ht, condProductMeasure_def]
  let c : ℝ := (t⁻¹ ^ (α - 1)) ^ N * Real.exp (r * (N : ℝ) * E * (t - 1))
  have hc_pos : 0 < c :=
    mul_pos (pow_pos (Real.rpow_pos_of_pos (inv_pos.mpr ht) _) N) (Real.exp_pos _)
  have hae_ratio :
      ∀ᵐ η ∂uniformSimplexMeasure N (t * E),
        productDensity f N (t⁻¹ • η) = c * productDensity f N η := by
    filter_upwards [ae_pos_uniformSimplexMeasure hN htE,
      ae_mem_energySimplex_uniformSimplexMeasure hN htE] with η hη_pos hη_mem
    have hsum : ∑ j : Fin N, η j = (N : ℝ) * (t * E) := sum_of_mem_energySimplex hN hη_mem
    have hsum_inv : ∑ j : Fin N, -(r * (t⁻¹ * η j)) = -(r * ((N : ℝ) * E)) := by
      have : ∑ j : Fin N, -(r * (t⁻¹ * η j)) = -(r * t⁻¹) * ∑ j : Fin N, η j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this, hsum]; field_simp [ht.ne']
    have hsum_orig : ∑ j : Fin N, -(r * η j) = -(r * ((N : ℝ) * (t * E))) := by
      have : ∑ j : Fin N, -(r * η j) = (-r) * ∑ j : Fin N, η j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this, hsum]; ring
    have hF : productDensity f N η =
        (r ^ α / Real.Gamma α) ^ N * (∏ j : Fin N, η j ^ (α - 1)) *
          Real.exp (-(r * ((N : ℝ) * (t * E)))) := by
      rw [productDensity_apply]
      calc ∏ j : Fin N, f (η j)
          = ∏ j : Fin N, ((r ^ α / Real.Gamma α) * η j ^ (α - 1) * Real.exp (-(r * η j))) :=
            Finset.prod_congr rfl fun j _ ↦ by
              rw [hf_eq _ (hη_pos j), TauCeti.Probability.gammaPDFReal_of_nonneg (hη_pos j).le]
        _ = _ := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, ← Real.exp_sum, hsum_orig]
    have hF_inv : productDensity f N (t⁻¹ • η) =
        (r ^ α / Real.Gamma α) ^ N * (t⁻¹ ^ (α - 1)) ^ N * (∏ j : Fin N, η j ^ (α - 1)) *
          Real.exp (-(r * ((N : ℝ) * E))) := by
      rw [productDensity_apply]
      calc ∏ j : Fin N, f ((t⁻¹ • η) j)
          = ∏ j : Fin N, ((r ^ α / Real.Gamma α) * (t⁻¹ ^ (α - 1) * η j ^ (α - 1)) *
              Real.exp (-(r * (t⁻¹ * η j)))) :=
            Finset.prod_congr rfl fun j _ ↦ by
              have hj : 0 < t⁻¹ * η j := mul_pos (inv_pos.mpr ht) (hη_pos j)
              simp only [PiLp.smul_apply, smul_eq_mul]
              rw [hf_eq _ hj, TauCeti.Probability.gammaPDFReal_of_nonneg hj.le,
                Real.mul_rpow (inv_pos.mpr ht).le (hη_pos j).le]
        _ = _ := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, ← Real.exp_sum, hsum_inv]; ring
    have hexp :
        Real.exp (r * (N : ℝ) * E * (t - 1)) * Real.exp (-(r * ((N : ℝ) * (t * E)))) =
          Real.exp (-(r * ((N : ℝ) * E))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hF, hF_inv, ← hexp]; dsimp only [c]; ring
  have hZ_rel : condProductNormConst f N E = c * condProductNormConst f N (t * E) := by
    let e : EuclideanSpace ℝ (Fin N) ≃ᵐ EuclideanSpace ℝ (Fin N) :=
      (Homeomorph.smulOfNeZero t ht.ne').toMeasurableEquiv
    have hmp : MeasurePreserving e
        (uniformSimplexMeasure N E) (uniformSimplexMeasure N (t * E)) := by
      have htE' : (t * E) / E = t := mul_div_cancel_right₀ t hE.ne'
      change MeasurePreserving (fun η : EuclideanSpace ℝ (Fin N) ↦ t • η) _ _
      simpa only [htE'] using measurePreserving_scale N (E' := t * E) hE
    calc condProductNormConst f N E
        = ∫ η, productDensity f N (t⁻¹ • e η) ∂uniformSimplexMeasure N E :=
          integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
            change productDensity f N η = productDensity f N (t⁻¹ • (t • η))
            rw [inv_smul_smul₀ ht.ne'])
      _ = ∫ η, productDensity f N (t⁻¹ • η) ∂uniformSimplexMeasure N (t * E) :=
          hmp.integral_comp' (fun η ↦ productDensity f N (t⁻¹ • η))
      _ = ∫ η, c * productDensity f N η ∂uniformSimplexMeasure N (t * E) :=
          integral_congr_ae hae_ratio
      _ = c * condProductNormConst f N (t * E) := by
          rw [integral_const_mul, condProductNormConst_def]
  refine withDensity_congr_ae ?_
  filter_upwards [hae_ratio] with η hη
  rw [hη, hZ_rel, mul_div_mul_left _ _ hc_pos.ne']

/-- Pointwise density-ratio identity on the open simplex extracted from scale invariance of
`condProductMeasure`. -/
private theorem productDensity_ratio_of_scale_invariance {N : ℕ} (hN : 1 ≤ N)
    {E t : ℝ} (hE : 0 < E) (ht : 0 < t) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_pos : ∀ x > 0, 0 < f x)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hscale : (condProductMeasure f N E).map (fun η ↦ t • η) = condProductMeasure f N (t * E)) :
    ∀ η ∈ energySimplex N E, (∀ j, 0 < η j) →
      productDensity f N (t • η) / condProductNormConst f N (t * E) =
        productDensity f N η / condProductNormConst f N E := by
  have htE : 0 < t * E := mul_pos ht hE
  have hZ1 := condProductNormConst_pos hf_cont hf_pos hf_int hN hE
  have hZ2 := condProductNormConst_pos hf_cont hf_pos hf_int hN htE
  rw [condProductMeasure_map_scale hE ht, condProductMeasure_def] at hscale
  have hscale_mp : MeasurePreserving (fun η : EuclideanSpace ℝ (Fin N) ↦ t • η)
      (uniformSimplexMeasure N E) (uniformSimplexMeasure N (t * E)) := by
    have htE' : (t * E) / E = t := mul_div_cancel_right₀ t hE.ne'
    simpa only [htE'] using measurePreserving_scale N (E' := t * E) hE
  have hinv_mp : MeasurePreserving (fun η : EuclideanSpace ℝ (Fin N) ↦ t⁻¹ • η)
      (uniformSimplexMeasure N (t * E)) (uniformSimplexMeasure N E) := by
    have hinv : E / (t * E) = t⁻¹ := by field_simp [hE.ne', ht.ne']
    simpa only [hinv] using measurePreserving_scale N (E' := E) htE
  have hF_aem1 :=
    (aestronglyMeasurable_productDensity_uniformSimplexMeasure hf_cont hN hE).aemeasurable
  have hF_aem2 :=
    (aestronglyMeasurable_productDensity_uniformSimplexMeasure hf_cont hN htE).aemeasurable
  have haem1 : AEMeasurable
      (fun η ↦ ENNReal.ofReal (productDensity f N (t⁻¹ • η) / condProductNormConst f N E))
      (uniformSimplexMeasure N (t * E)) := by
    have h0 := (ENNReal.measurable_ofReal.comp_aemeasurable
      (hF_aem1.div_const (condProductNormConst f N E))).comp_quasiMeasurePreserving
      hinv_mp.quasiMeasurePreserving
    simpa [Function.comp_def] using h0
  have haem2 : AEMeasurable
      (fun η ↦ ENNReal.ofReal (productDensity f N η / condProductNormConst f N (t * E)))
      (uniformSimplexMeasure N (t * E)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hF_aem2.div_const (condProductNormConst f N (t * E)))
  have hae_E :
      (fun η ↦ ENNReal.ofReal (productDensity f N η / condProductNormConst f N E)) =ᵐ[
        uniformSimplexMeasure N E]
        fun η ↦ ENNReal.ofReal
          (productDensity f N (t • η) / condProductNormConst f N (t * E)) := by
    have hcomp := hscale_mp.quasiMeasurePreserving.ae_eq_comp
      ((withDensity_eq_iff_of_sigmaFinite haem1 haem2).mp hscale)
    filter_upwards [hcomp] with η hη
    simpa only [Function.comp_apply, inv_smul_smul₀ ht.ne'] using hη
  have hae_real :
      (fun η ↦ productDensity f N (t • η) / condProductNormConst f N (t * E)) =ᵐ[
        uniformSimplexMeasure N E]
        fun η ↦ productDensity f N η / condProductNormConst f N E := by
    filter_upwards [hae_E, ae_pos_uniformSimplexMeasure hN hE] with η hη hpos
    exact ((ENNReal.ofReal_eq_ofReal_iff (div_nonneg (productDensity_nonneg hf_pos hpos) hZ1.le)
      (div_nonneg (productDensity_nonneg hf_pos fun j ↦ mul_pos ht (hpos j)) hZ2.le)).mp hη).symm
  let i₀ : Fin N := ⟨0, hN⟩
  let ψ : ({i // i ≠ i₀} → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ ((N : ℝ) * E) • dirichletChart i₀ x
  have hψ_cont : Continuous ψ := (continuous_const_smul _).comp continuous_dirichletChart
  have hfac_ne0 : ENNReal.ofReal ((N - 1).factorial : ℝ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  have hqmp : QuasiMeasurePreserving ψ
      ((volume : Measure ({i // i ≠ i₀} → ℝ)).restrict (dirichletChartRegion i₀))
      (uniformSimplexMeasure N E) := by
    have hmp : MeasurePreserving ψ
        (ENNReal.ofReal ((N - 1).factorial : ℝ) •
          (volume : Measure ({i // i ≠ i₀} → ℝ)).restrict (dirichletChartRegion i₀))
        (uniformSimplexMeasure N E) :=
      ⟨hψ_cont.measurable, (uniformSimplexMeasure_eq_smul_map_chart hN E i₀).symm⟩
    have hac :
        (volume : Measure ({i // i ≠ i₀} → ℝ)).restrict (dirichletChartRegion i₀) ≪
          ENNReal.ofReal ((N - 1).factorial : ℝ) •
            (volume : Measure ({i // i ≠ i₀} → ℝ)).restrict (dirichletChartRegion i₀) :=
      Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
        rw [smul_apply, smul_eq_mul, mul_eq_zero] at hs
        exact hs.resolve_left hfac_ne0
    exact ⟨hψ_cont.aemeasurable, (hac.map hψ_cont.measurable).trans hmp.quasiMeasurePreserving.2⟩
  have hNE : 0 < (N : ℝ) * E := mul_pos (Nat.cast_pos.mpr hN) hE
  have hchart_eq := Measure.eqOn_of_ae_eq (hqmp.ae_eq_comp hae_real)
    (((continuousOn_productDensity hf_cont N).comp
      ((continuous_const_smul t).comp hψ_cont).continuousOn
      fun _ hx j ↦ mul_pos ht (mul_pos hNE (dirichletChart_pos hx j))).div_const _)
    (((continuousOn_productDensity hf_cont N).comp hψ_cont.continuousOn
      fun _ hx j ↦ mul_pos hNE (dirichletChart_pos hx j)).div_const _)
    (by rw [(isOpen_dirichletChartRegion i₀).interior_eq]; exact subset_closure)
  intro η hη hpos
  let p : EuclideanSpace ℝ (Fin N) := ((N : ℝ) * E)⁻¹ • η
  have hp_mem : p ∈ dirichletChart i₀ '' dirichletChartRegion i₀ := by
    rw [dirichletChart_image_region i₀]
    refine ⟨fun j ↦ mul_pos (inv_pos.mpr hNE) (hpos j), ?_⟩
    simp only [p, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      sum_of_mem_energySimplex hN hη, inv_mul_cancel₀ hNE.ne']
  obtain ⟨x, hx, hxp⟩ := hp_mem
  have hψx : ψ x = η := by simp only [ψ, hxp, p, smul_inv_smul₀ hNE.ne']
  simpa only [Function.comp_apply, hψx] using hchart_eq hx

/-- Characterization of Gamma densities by simplex scale invariance (for all `2 ≤ N`): for a `C¹`
strictly positive probability density `f` on `(0, ∞)`, the conditional simplex distributions
`σ_{f,N,E}` satisfy scale invariance `S_t# σ_{f,N,E} = σ_{f,N,tE}` for all `t > 0` if and only if
`f` is a Gamma probability density on `(0, ∞)`. -/
theorem scale_invariance_iff_gammaPDF {N : ℕ} (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E)
    {f : ℝ → ℝ} (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_pos : ∀ x > 0, 0 < f x) (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hf_prob : ∫ x in Set.Ioi (0 : ℝ), f x = 1) :
    (∀ t > 0,
        (condProductMeasure f N E).map (fun η ↦ t • η) = condProductMeasure f N (t * E)) ↔
      ∃ α > 0, ∃ r > 0, ∀ x > 0, f x = gammaPDFReal α r x := by
  have hN1 : 1 ≤ N := by omega
  constructor
  · intro hscale
    let h : ℝ → ℝ := fun x ↦ Real.log (f x)
    have hh_c1 : ContDiffOn ℝ 1 h (Set.Ioi 0) :=
      Real.contDiffOn_log.comp hf_c1 fun x hx ↦ (hf_pos x hx).ne'
    have hh_diff : ∀ x > 0, HasDerivAt h (deriv h x) x := fun x hx ↦
      ((hh_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
    let φ : ℝ → ℝ := fun x ↦ x * deriv h x
    have hφ_cont : ContinuousOn φ (Set.Ioi 0) :=
      continuousOn_id.mul (hh_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
    -- Step 1: differentiating the log-ratio identity shows `∑ j, φ (ζ j)` is constant on each
    -- open simplex `S_{N, E'}` for all `E' > 0`.
    have hsum_eq : ∀ E' > 0, ∀ ζ₁ ∈ energySimplex N E', (∀ j, 0 < ζ₁ j) →
        ∀ ζ₂ ∈ energySimplex N E', (∀ j, 0 < ζ₂ j) →
          ∑ j : Fin N, φ (ζ₁ j) = ∑ j : Fin N, φ (ζ₂ j) := by
      intro E' hE' ζ₁ hζ₁ hpos₁ ζ₂ hζ₂ hpos₂
      let t₀ : ℝ := E' / E
      have ht₀ : 0 < t₀ := div_pos hE' hE
      let η₁ := t₀⁻¹ • ζ₁
      let η₂ := t₀⁻¹ • ζ₂
      have hη_mem : ∀ {ζ : EuclideanSpace ℝ (Fin N)}, ζ ∈ energySimplex N E' →
          (∀ j, 0 < ζ j) → t₀⁻¹ • ζ ∈ energySimplex N E ∧ ∀ j, 0 < (t₀⁻¹ • ζ) j :=
        fun {ζ} hζ hpos ↦ by
          have hp : ∀ j, 0 < (t₀⁻¹ • ζ) j := fun j ↦ mul_pos (inv_pos.mpr ht₀) (hpos j)
          refine ⟨mem_energySimplex_iff.mpr ⟨fun j ↦ (hp j).le, ?_⟩, hp⟩
          simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum,
            sum_of_mem_energySimplex hN1 hζ]
          have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN1).ne'
          simp only [t₀]; field_simp [hNne, hE.ne', hE'.ne']
      obtain ⟨hη₁_mem, hη₁_pos⟩ := hη_mem hζ₁ hpos₁
      obtain ⟨hη₂_mem, hη₂_pos⟩ := hη_mem hζ₂ hpos₂
      let g : ℝ → ℝ := fun s ↦ ∑ j : Fin N, (h (s * η₁ j) - h (s * η₂ j))
      have hg_const : ∀ s > 0, g s = g 1 := fun s hs ↦ by
        have hZ1 := condProductNormConst_pos hf_c1.continuousOn hf_pos hf_int hN1 hE
        have hZ2 := condProductNormConst_pos hf_c1.continuousOn hf_pos hf_int hN1 (mul_pos hs hE)
        have hr1 := productDensity_ratio_of_scale_invariance hN1 hE hs hf_c1.continuousOn
          hf_pos hf_int (hscale s hs) η₁ hη₁_mem hη₁_pos
        have hr2 := productDensity_ratio_of_scale_invariance hN1 hE hs hf_c1.continuousOn
          hf_pos hf_int (hscale s hs) η₂ hη₂_mem hη₂_pos
        have hratio : productDensity f N (s • η₁) / productDensity f N (s • η₂) =
            productDensity f N η₁ / productDensity f N η₂ := by
          have h1 : productDensity f N (s • η₁) * condProductNormConst f N E =
              productDensity f N η₁ * condProductNormConst f N (s * E) := by
            field_simp [hZ1.ne', hZ2.ne'] at hr1; linarith
          have h2 : productDensity f N (s • η₂) * condProductNormConst f N E =
              productDensity f N η₂ * condProductNormConst f N (s * E) := by
            field_simp [hZ1.ne', hZ2.ne'] at hr2; linarith
          rw [div_eq_div_iff (productDensity_pos hf_pos fun j ↦ mul_pos hs (hη₂_pos j)).ne'
            (productDensity_pos hf_pos hη₂_pos).ne']
          have hcross :
              productDensity f N (s • η₁) * productDensity f N η₂ *
                  condProductNormConst f N E * condProductNormConst f N (s * E) =
                productDensity f N η₁ * productDensity f N (s • η₂) *
                  condProductNormConst f N E * condProductNormConst f N (s * E) := by
            calc productDensity f N (s • η₁) * productDensity f N η₂ *
                    condProductNormConst f N E * condProductNormConst f N (s * E)
                = (productDensity f N (s • η₁) * condProductNormConst f N E) *
                    (productDensity f N η₂ * condProductNormConst f N (s * E)) := by ring
              _ = (productDensity f N η₁ * condProductNormConst f N (s * E)) *
                    (productDensity f N (s • η₂) * condProductNormConst f N E) := by rw [h1, h2]
              _ = _ := by ring
          exact mul_right_cancel₀ hZ1.ne' (mul_right_cancel₀ hZ2.ne' hcross)
        have hlog : ∀ {u v : EuclideanSpace ℝ (Fin N)}, (∀ j, 0 < u j) → (∀ j, 0 < v j) →
            Real.log (productDensity f N u / productDensity f N v) =
              ∑ j : Fin N, (h (u j) - h (v j)) := fun hu hv ↦ by
          rw [Real.log_div (productDensity_pos hf_pos hu).ne' (productDensity_pos hf_pos hv).ne',
            productDensity_apply, productDensity_apply,
            Real.log_prod (fun j _ ↦ (hf_pos _ (hu j)).ne'),
            Real.log_prod (fun j _ ↦ (hf_pos _ (hv j)).ne'), ← Finset.sum_sub_distrib]
        have heq_log := congrArg Real.log hratio
        rw [hlog (fun j ↦ mul_pos hs (hη₁_pos j)) (fun j ↦ mul_pos hs (hη₂_pos j)),
          hlog hη₁_pos hη₂_pos] at heq_log
        simpa only [g, η₁, η₂, PiLp.smul_apply, smul_eq_mul, one_mul] using heq_log
      have hdg0 : HasDerivAt g 0 t₀ :=
        (hasDerivAt_const t₀ (g 1)).congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioi.mem_nhds ht₀] with s hs; exact hg_const s hs)
      have hdg : HasDerivAt g
          (∑ j : Fin N, (deriv h (t₀ * η₁ j) * η₁ j - deriv h (t₀ * η₂ j) * η₂ j)) t₀ := by
        refine HasDerivAt.fun_sum fun j _ ↦ ?_
        have hd1 : HasDerivAt (fun s ↦ h (s * η₁ j)) (deriv h (t₀ * η₁ j) * η₁ j) t₀ := by
          have hm : HasDerivAt (fun s : ℝ ↦ s * η₁ j) (η₁ j) t₀ := by
            simpa using (hasDerivAt_id t₀).mul_const (η₁ j)
          exact (hh_diff (t₀ * η₁ j) (mul_pos ht₀ (hη₁_pos j))).comp t₀ hm
        have hd2 : HasDerivAt (fun s ↦ h (s * η₂ j)) (deriv h (t₀ * η₂ j) * η₂ j) t₀ := by
          have hm : HasDerivAt (fun s : ℝ ↦ s * η₂ j) (η₂ j) t₀ := by
            simpa using (hasDerivAt_id t₀).mul_const (η₂ j)
          exact (hh_diff (t₀ * η₂ j) (mul_pos ht₀ (hη₂_pos j))).comp t₀ hm
        exact hd1.fun_sub hd2
      have hzero := hdg.unique hdg0
      have hmul : ∑ j : Fin N, (φ (ζ₁ j) - φ (ζ₂ j)) = 0 := by
        have hre : ∀ j : Fin N, φ (ζ₁ j) - φ (ζ₂ j) =
            t₀ * (deriv h (t₀ * η₁ j) * η₁ j - deriv h (t₀ * η₂ j) * η₂ j) := fun j ↦ by
          have h1 : t₀ * η₁ j = ζ₁ j := by
            simp only [η₁, PiLp.smul_apply, smul_eq_mul]; field_simp [ht₀.ne']
          have h2 : t₀ * η₂ j = ζ₂ j := by
            simp only [η₂, PiLp.smul_apply, smul_eq_mul]; field_simp [ht₀.ne']
          simp only [φ, ← h1, ← h2]; ring
        simp only [hre, ← Finset.mul_sum, hzero, mul_zero]
      rwa [Finset.sum_sub_distrib, sub_eq_zero] at hmul
    -- Step 2: midpoint affinity of `φ` on `(0, ∞)` for all `2 ≤ N`.
    have hmid_Ioi : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ),
        φ ((x + y) / 2) = (φ x + φ y) / 2 := fun x hx y hy ↦ by
      let m : ℝ := (x + y) / 2
      have hm : 0 < m := by dsimp only [m]; linarith [Set.mem_Ioi.mp hx, Set.mem_Ioi.mp hy]
      have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN1).ne'
      have hmem1 : pairVec hN x y m ∈ energySimplex N m := by
        refine mem_energySimplex_iff.mpr ⟨fun j ↦ (pairVec_pos hN hx hy hm j).le, ?_⟩
        have hsum : ∑ i : Fin N, pairVec hN x y m i = x + y + ((N : ℝ) - 2) * m :=
          sum_comp_pairVec hN id x y m
        rw [hsum]; dsimp only [m]; field_simp [hNne]; ring
      have hmem2 : pairVec hN m m m ∈ energySimplex N m := by
        refine mem_energySimplex_iff.mpr ⟨fun j ↦ (pairVec_pos hN hm hm hm j).le, ?_⟩
        have hsum : ∑ i : Fin N, pairVec hN m m m i = m + m + ((N : ℝ) - 2) * m :=
          sum_comp_pairVec hN id m m m
        rw [hsum]; field_simp [hNne]; ring
      have heq := hsum_eq m hm _ hmem1 (pairVec_pos hN hx hy hm) _ hmem2 (pairVec_pos hN hm hm hm)
      rw [sum_comp_pairVec, sum_comp_pairVec] at heq; linarith
    obtain ⟨a, b, hφ_aff⟩ := affine_on_convex_of_midpoint (convex_Ioi (0 : ℝ))
      (u := 1) (v := 2) one_pos two_pos one_lt_two hφ_cont hmid_Ioi
    -- Step 3: integrate `deriv h x = a + b / x` on `(0, ∞)`.
    let k : ℝ → ℝ := fun x ↦ h x - (a * x + b * Real.log x)
    have hk_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt k 0 x := fun x hx ↦ by
      have hdh : deriv h x = a + b * x⁻¹ := by
        have haff := hφ_aff x hx; simp only [φ] at haff; field_simp [hx.ne'] at haff ⊢; linarith
      have hd1 : HasDerivAt h (a + b * x⁻¹) x := by rw [← hdh]; exact hh_diff x hx
      have hd2a : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      have hd2 : HasDerivAt (fun y : ℝ ↦ a * y + b * Real.log y) (a + b * x⁻¹) x :=
        hd2a.add ((Real.hasDerivAt_log hx.ne').const_mul b)
      simpa only [k, sub_self] using hd1.fun_sub hd2
    obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
      (convex_Ioi (0 : ℝ)).isPreconnected
      (fun x hx ↦ (hk_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hk_deriv x hx).deriv)
    have hf_form : ∀ x > 0, f x = Real.exp c * x ^ b * Real.exp (a * x) := fun x hx ↦ by
      have hkx : h x = a * x + b * Real.log x + c := by
        have := hc x hx; simp only [k] at this; linarith
      rw [← Real.exp_log (hf_pos x hx)]
      change Real.exp (h x) = _
      rw [hkx, Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    -- Step 4: deduce `-1 < b` and `a < 0` from integrability of `f` on `(0, ∞)`.
    have hb_gt : -1 < b := by
      by_contra hle; push Not at hle
      let K : ℝ := (Real.exp c * Real.exp (-|a|))⁻¹
      have hint_pow : IntegrableOn (fun x : ℝ ↦ x ^ b * Real.exp (-x)) (Set.Ioc 0 1) volume := by
        refine ((hf_int.mono_set Set.Ioc_subset_Ioi_self).const_mul K).mono'
          ((measurable_id.pow_const b).mul
            (Real.continuous_exp.measurable.comp measurable_neg)).aestronglyMeasurable ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le b) (Real.exp_pos _).le),
          hf_form x hx.1]
        have hax : -|a| ≤ a * x := (abs_le.mp (by
          rw [abs_mul, abs_of_pos hx.1]; exact mul_le_of_le_one_right (abs_nonneg a) hx.2)).1
        have hstep : Real.exp (-|a|) * Real.exp (-x) ≤ Real.exp (a * x) := by
          calc Real.exp (-|a|) * Real.exp (-x)
              ≤ Real.exp (-|a|) * 1 :=
                mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [hx.1]))
                  (Real.exp_pos _).le
            _ = Real.exp (-|a|) := mul_one _
            _ ≤ Real.exp (a * x) := Real.exp_le_exp.mpr hax
        have hbound := mul_le_mul_of_nonneg_left hstep
          (mul_nonneg (Real.exp_pos c).le (Real.rpow_nonneg hx.1.le b))
        have hK_pos : 0 < K := inv_pos.mpr (mul_pos (Real.exp_pos _) (Real.exp_pos _))
        have hcancel : K * (Real.exp c * Real.exp (-|a|)) = 1 :=
          inv_mul_cancel₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
        calc x ^ b * Real.exp (-x)
            = K * (Real.exp c * Real.exp (-|a|)) * (x ^ b * Real.exp (-x)) := by
              rw [hcancel, one_mul]
          _ = K * (Real.exp c * x ^ b * (Real.exp (-|a|) * Real.exp (-x))) := by ring
          _ ≤ K * (Real.exp c * x ^ b * Real.exp (a * x)) :=
              mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
      exact TauCeti.not_intervalIntegrable_rpow_mul_exp_neg hle one_pos
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_pow)
    have ha_lt : a < 0 := by
      by_contra hge; push Not at hge
      have hint_pow : IntegrableOn (fun x : ℝ ↦ x ^ b) (Set.Ioi 1) volume := by
        refine ((hf_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul
          (Real.exp c)⁻¹).mono' (measurable_id.pow_const b).aestronglyMeasurable ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := lt_trans zero_lt_one hx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le b), hf_form x hx0]
        calc x ^ b ≤ x ^ b * Real.exp (a * x) :=
              le_mul_of_one_le_right (Real.rpow_nonneg hx0.le b)
                (Real.one_le_exp (mul_nonneg hge hx0.le))
          _ = (Real.exp c)⁻¹ * (Real.exp c * x ^ b * Real.exp (a * x)) := by
              field_simp [(Real.exp_pos c).ne']
      exact not_integrableOn_Ioi_rpow_of_neg_one_le hb_gt.le hint_pow
    -- Step 5: identify `α = b + 1 > 0`, `r = -a > 0`, and match the normalizing constant.
    let α : ℝ := b + 1
    let r : ℝ := -a
    have hα : 0 < α := by linarith
    have hr : 0 < r := by linarith
    have hconst_pos : 0 < r ^ α / Real.Gamma α :=
      div_pos (Real.rpow_pos_of_pos hr α) (Real.Gamma_pos_of_pos hα)
    have hf_prop : ∀ x > 0, f x = (Real.exp c / (r ^ α / Real.Gamma α)) * gammaPDFReal α r x :=
      fun x hx ↦ by
        rw [hf_form x hx, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
        have hα1 : α - 1 = b := by simp [α]
        have hra : -(r * x) = a * x := by simp [r]
        rw [hα1, hra]; field_simp [hconst_pos.ne']
    have hint_eq : ∫ x in Set.Ioi (0 : ℝ), f x =
        (Real.exp c / (r ^ α / Real.Gamma α)) * ∫ x in Set.Ioi (0 : ℝ), gammaPDFReal α r x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hf_prop x hx
    rw [hf_prob, setIntegral_Ioi_gammaPDFReal hα hr, mul_one] at hint_eq
    exact ⟨α, hα, r, hr, fun x hx ↦ by rw [hf_prop x hx, ← hint_eq, one_mul]⟩
  · rintro ⟨α, _, r, _, hf_eq⟩ t ht
    exact scale_invariance_of_gammaPDF hN1 hE hf_eq ht

end MainTheorem

end Papers.arxiv_2504_13533
