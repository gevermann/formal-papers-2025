module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Information Theory for
   Expectation Measures", arXiv:2501.17554 (v1), https://arxiv.org/abs/2501.17554. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17554.InfoDivDecomp
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import PaperLib.Probability.PointProcess.SpecificEntropy

import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.MeasureTheory.Measure.PiWithDensity
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Poisson Point Processes and Information Divergence (Section 4.1)

Formalizes Section 4.1 ("The Poisson interpretation") of Peter Harremoës, *Information Theory
for Expectation Measures* (`arXiv:2501.17554v1`): normalized chain rule, general `s`-finite
Poisson point process law `sfinitePoissonLaw` (Last & Penrose, Thm. 3.6), filtration
approximation & infinite-product KL bound, and Theorem 11 (`eq:PoissonInter`).
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Real Set Filter Function
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17554

/-! ### 1. Normalized chain rule (Section 4.1) -/

section NormalizedChainRule

/-- Normalized chain rule for information divergence (Section 4.1):
`infoDiv ν μ = pointKL (ν univ) (μ univ) + infoDiv ν ((ν univ / μ univ) • μ)`. -/
theorem infoDiv_eq_pointKL_univ_add_normalized {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    infoDiv ν μ =
      pointKL (ν Set.univ) (μ Set.univ) + infoDiv ν (((ν Set.univ) / (μ Set.univ)) • μ) := by
  by_cases hμ0 : μ = 0
  · subst hμ0; by_cases hν0 : ν = 0
    · subst hν0; simp
    · have : NeZero ν := ⟨hν0⟩
      rw [infoDiv_eq_klDiv, klDiv_zero_right]
      simp [pointKL_zero_right (Measure.measure_univ_eq_zero.not.mpr hν0)]
  by_cases hν0 : ν = 0
  · subst hν0; simp [infoDiv_eq_klDiv]
  have hμu0 : μ Set.univ ≠ 0 := Measure.measure_univ_eq_zero.not.mpr hμ0
  have hνu0 : ν Set.univ ≠ 0 := Measure.measure_univ_eq_zero.not.mpr hν0
  have hμut : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hνut : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
  let c : ℝ≥0 := (ν Set.univ / μ Set.univ).toNNReal
  have hc0 : c ≠ 0 := (ENNReal.toNNReal_pos (ENNReal.div_ne_zero.mpr ⟨hνu0, hμut⟩)
    (ENNReal.div_ne_top hνut hμu0)).ne'
  have hc_eq : c • μ = ((ν Set.univ) / (μ Set.univ)) • μ := by
    rw [← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal (ENNReal.div_ne_top hνut hμu0)]
  let _ := μ.smul_finite (ENNReal.div_ne_top hνut hμu0)
  rw [infoDiv_eq_klDiv, infoDiv_eq_klDiv, ← hc_eq]
  by_cases hνμ : ν ≪ μ
  · have hνcμ : ν ≪ c • μ := hνμ.smul_right (ENNReal.coe_ne_zero.mpr hc0)
    by_cases hint : Integrable (llr ν μ) ν
    · have hint_c : Integrable (llr ν (c • μ)) ν :=
        (integrable_congr (llr_smul_nnreal_right hνμ c hc0)).mpr (hint.sub (integrable_const _))
      have hμpos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos hμu0 hμut
      have hpkt : pointKL (ν Set.univ) (μ Set.univ) ≠ ⊤ := by
        rw [pointKL_of_finite hμu0 hμut hνut]; exact ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_toReal (klDiv_ne_top hνμ hint),
        ← ENNReal.ofReal_toReal (klDiv_ne_top hνcμ hint_c), ← ENNReal.ofReal_toReal hpkt,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      congr 1
      rw [toReal_klDiv_smul_right hνμ hint hc0, pointKL_of_finite hμu0 hμut hνut,
        ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (klFun_nonneg (by positivity))),
        ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_div, klFun_apply]
      simp only [Measure.real]; field_simp [hμpos.ne']; ring
    · have hint_c : ¬ Integrable (llr ν (c • μ)) ν := fun h ↦ hint <|
        (h.add (integrable_const (Real.log c))).congr <|
          (llr_smul_nnreal_right hνμ c hc0).mono fun x hx ↦ by dsimp; rw [hx]; ring
      rw [klDiv_of_not_integrable hint, klDiv_of_not_integrable hint_c, add_top]
  · have hνcμ : ¬ (ν ≪ c • μ) := fun h ↦
      hνμ (h.trans (by rw [← Measure.coe_nnreal_smul]; exact Measure.smul_absolutelyContinuous))
    rw [klDiv_of_not_ac hνμ, klDiv_of_not_ac hνcμ, add_top]

/-- The normalized second term in the Section 4.1 chain rule is `‖ν‖` times the divergence
between the normalized probability measures. -/
theorem infoDiv_normalized_eq_mul_infoDiv {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    infoDiv ν (((ν Set.univ) / (μ Set.univ)) • μ) =
      ν Set.univ * infoDiv ((ν Set.univ)⁻¹ • ν) ((μ Set.univ)⁻¹ • μ) := by
  by_cases hν0 : ν = 0; · subst hν0; simp
  have hνu : ν Set.univ ≠ 0 := Measure.measure_univ_eq_zero.not.mpr hν0
  have hνut : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hν' : ((ν Set.univ)⁻¹ • ν) ≠ 0 := fun h ↦ hν0 <| by
      ext s _; simpa [ENNReal.inv_ne_zero.mpr hνut] using congrArg (fun ρ : Measure α ↦ ρ s) h
    have : NeZero ν := ⟨hν0⟩; have : NeZero ((ν Set.univ)⁻¹ • ν) := ⟨hν'⟩
    simp only [smul_zero, infoDiv_eq_klDiv, klDiv_zero_right, ENNReal.mul_top hνu]
  have hμu : μ Set.univ ≠ 0 := Measure.measure_univ_eq_zero.not.mpr hμ0
  let r : ℝ≥0 := (ν Set.univ).toNNReal
  have hr_eq : (r : ℝ≥0∞) = ν Set.univ := ENNReal.coe_toNNReal hνut
  let ν₁ := (ν Set.univ)⁻¹ • ν; let μ₁ := (μ Set.univ)⁻¹ • μ
  have hν_eq : r • ν₁ = ν := by
    rw [← Measure.coe_nnreal_smul, hr_eq, smul_smul, ENNReal.mul_inv_cancel hνu hνut, one_smul]
  have hμ_eq : r • μ₁ = ((ν Set.univ) / (μ Set.univ)) • μ := by
    rw [← Measure.coe_nnreal_smul, hr_eq, smul_smul, div_eq_mul_inv]
  let _ := ν.smul_finite (ENNReal.inv_ne_top.mpr hνu)
  let _ := μ.smul_finite (ENNReal.inv_ne_top.mpr hμu)
  let _ := μ.smul_finite (ENNReal.div_ne_top hνut hμu)
  calc infoDiv ν (((ν Set.univ) / (μ Set.univ)) • μ)
      = infoDiv (r • ν₁) (r • μ₁) := by rw [hν_eq, hμ_eq]
    _ = ν Set.univ * infoDiv ν₁ μ₁ := by
        rw [infoDiv_eq_klDiv, klDiv_smul_same r, hr_eq, infoDiv_eq_klDiv]

end NormalizedChainRule

/-! ### 2. General s-finite Poisson point process (Last & Penrose, Theorem 3.6) -/

section SFinitePoisson

/-- Canonical Poisson point process law for an arbitrary `s`-finite intensity `μ`, constructed as
the countable superposition of independent finite Poisson laws on `sfiniteSeq μ`. -/
noncomputable def sfinitePoissonLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] : Measure (Measure α) :=
  (Measure.infinitePi fun n : ℕ ↦ (sfiniteSeq μ n).finitePoissonLawOf).map Measure.sum

/-- Defining equation for `sfinitePoissonLaw`. -/
theorem sfinitePoissonLaw_def {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] :
    sfinitePoissonLaw μ =
      (Measure.infinitePi fun n : ℕ ↦ (sfiniteSeq μ n).finitePoissonLawOf).map Measure.sum := by
  rw [sfinitePoissonLaw]

/-- `sfinitePoissonLaw μ` is a probability measure for every `s`-finite measure `μ`. -/
instance isProbabilityMeasure_sfinitePoissonLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] : IsProbabilityMeasure (sfinitePoissonLaw μ) := by
  rw [sfinitePoissonLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    Measure.measurable_sum.aemeasurable).mpr inferInstance

private lemma laplaceFunctional_infinitePi_finitePoisson {α : Type*} [MeasurableSpace α]
    (Λ : ℕ → Measure α) [∀ n, IsFiniteMeasure (Λ n)] {f : α → ℝ≥0∞} (hf : Measurable f)
    (n : ℕ) :
    (Measure.infinitePi fun k ↦ (Λ k).finitePoissonLawOf).laplaceFunctional
        (fun ξ ↦ ξ n) f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ n) : ℝ≥0∞) := by
  rw [← Measure.laplaceFunctional_finitePoissonLawOf (Λ n) hf,
    Measure.laplaceFunctional_def, Measure.laplaceFunctional_def]
  exact (measurePreserving_eval_infinitePi (fun k ↦ (Λ k).finitePoissonLawOf) n).lintegral_comp
    (Measure.measurable_expNeg_lintegral measurable_id hf)

/-- The Laplace functional of `sfinitePoissonLaw μ` satisfies the Poisson exponential formula. -/
theorem laplaceFunctional_sfinitePoissonLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {f : α → ℝ≥0∞} (hf : Measurable f) :
    (sfinitePoissonLaw μ).laplaceFunctional id f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ) : ℝ≥0∞) := by
  have hsum := (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).laplaceFunctional_sum_eq_expNeg
    (fun n ↦ measurable_pi_apply n) hf
    (laplaceFunctional_infinitePi_finitePoisson (sfiniteSeq μ) hf)
  rw [sum_sfiniteSeq μ] at hsum
  rwa [sfinitePoissonLaw_def,
    Measure.laplaceFunctional_map _ Measure.measurable_sum measurable_id hf]

/-- The mean measure of `sfinitePoissonLaw μ` equals `μ`. -/
@[simp]
theorem join_sfinitePoissonLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] : (sfinitePoissonLaw μ).join = μ := by
  ext s hs
  rw [sfinitePoissonLaw_def, Measure.join_apply hs,
    lintegral_map (Measure.measurable_coe hs) Measure.measurable_sum]
  simp only [Measure.sum_apply _ hs]
  rw [lintegral_tsum (f := fun n (ξ : ℕ → Measure α) ↦ ξ n s) fun n ↦
    ((Measure.measurable_coe hs).comp (measurable_pi_apply n)).aemeasurable]
  simp_rw [(measurePreserving_eval_infinitePi (fun k ↦ (sfiniteSeq μ k).finitePoissonLawOf)
    _).lintegral_comp (Measure.measurable_coe hs), ← Measure.join_apply hs,
    Measure.join_finitePoissonLawOf]
  rw [← Measure.sum_apply _ hs, sum_sfiniteSeq μ]

/-- `sfinitePoissonLaw μ` is a Poisson random measure with intensity `μ`. -/
theorem isPoissonRandomMeasure_sfinitePoissonLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] : IsPoissonRandomMeasure (sfinitePoissonLaw μ) id μ :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ hf ↦ laplaceFunctional_sfinitePoissonLaw μ hf

private lemma sfinitePoissonLaw_eq_of_laplace {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (Q : Measure (Measure α))
    (h : ∀ f : α → ℝ≥0∞, Measurable f → Q.laplaceFunctional id f =
      (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ) : ℝ≥0∞)) :
    sfinitePoissonLaw μ = Q := by
  simpa only [Measure.map_id] using Measure.map_eq_of_laplaceFunctional_eq
    (P := sfinitePoissonLaw μ) (Q := Q) measurable_id.aemeasurable measurable_id.aemeasurable
    fun f hf ↦ (laplaceFunctional_sfinitePoissonLaw μ hf).trans (h f hf).symm

/-- `sfinitePoissonLaw μ` depends only on the measure `μ`, not on the `SFinite` instance. -/
theorem sfinitePoissonLaw_congr {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} [SFinite μ₁] [SFinite μ₂] (h : μ₁ = μ₂) :
    sfinitePoissonLaw μ₁ = sfinitePoissonLaw μ₂ :=
  sfinitePoissonLaw_eq_of_laplace μ₁ (sfinitePoissonLaw μ₂)
    fun _ hf ↦ (laplaceFunctional_sfinitePoissonLaw μ₂ hf).trans (by rw [h])

/-- Zero intensity produces `Measure.dirac 0`. -/
@[simp]
theorem sfinitePoissonLaw_zero {α : Type*} [MeasurableSpace α] :
    sfinitePoissonLaw (0 : Measure α) = Measure.dirac 0 :=
  sfinitePoissonLaw_eq_of_laplace 0 (Measure.dirac 0) fun f hf ↦ by
    rw [Measure.laplaceFunctional_def,
      lintegral_dirac' _ (Measure.measurable_expNeg_lintegral measurable_id hf)]; simp

/-- For `σ`-finite intensities, `sfinitePoissonLaw μ` coincides with `Measure.poissonLaw`. -/
theorem sfinitePoissonLaw_eq_poissonLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] : sfinitePoissonLaw μ = μ.poissonLaw :=
  sfinitePoissonLaw_eq_of_laplace μ μ.poissonLaw
    fun _ hf ↦ Measure.laplaceFunctional_poissonLaw μ hf

/-- For finite intensities, `sfinitePoissonLaw μ` coincides with `Measure.finitePoissonLawOf`. -/
theorem sfinitePoissonLaw_eq_finitePoissonLawOf {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] : sfinitePoissonLaw μ = μ.finitePoissonLawOf :=
  sfinitePoissonLaw_eq_of_laplace μ μ.finitePoissonLawOf
    fun _ hf ↦ Measure.laplaceFunctional_finitePoissonLawOf μ hf

/-- Superposition of independent `s`-finite Poisson point processes adds their intensities. -/
theorem sfinitePoissonLaw_add {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [SFinite μ₁] [SFinite μ₂] :
    sfinitePoissonLaw (μ₁ + μ₂) =
      ((sfinitePoissonLaw μ₁).prod (sfinitePoissonLaw μ₂)).map (fun p ↦ p.1 + p.2) := by
  simpa only [Measure.map_id] using Measure.map_eq_of_laplaceFunctional_eq
    (P := sfinitePoissonLaw (μ₁ + μ₂)) (Q := (sfinitePoissonLaw μ₁).prod (sfinitePoissonLaw μ₂))
    (N := id) (M := fun p : Measure α × Measure α ↦ p.1 + p.2)
    measurable_id.aemeasurable measurable_add.aemeasurable fun f hf ↦ by
      let g : Measure α → ℝ≥0∞ := fun p ↦ (ENNReal.expNeg (∫⁻ x, f x ∂p) : ℝ≥0∞)
      have hg : Measurable g := Measure.measurable_expNeg_lintegral measurable_id hf
      have hmul : (fun p : Measure α × Measure α ↦ g (p.1 + p.2)) = fun p ↦ g p.1 * g p.2 := by
        ext p; simp_rw [g, lintegral_add_measure, ENNReal.expNeg_add, ENNReal.coe_mul]
      rw [laplaceFunctional_sfinitePoissonLaw (μ₁ + μ₂) hf, lintegral_add_measure,
        ENNReal.expNeg_add, ENNReal.coe_mul, Measure.laplaceFunctional_def]
      change _ = ∫⁻ p : Measure α × Measure α, g (p.1 + p.2) ∂_
      rw [hmul, lintegral_prod_mul hg.aemeasurable hg.aemeasurable]
      have hL1 := laplaceFunctional_sfinitePoissonLaw μ₁ hf
      have hL2 := laplaceFunctional_sfinitePoissonLaw μ₂ hf
      rw [Measure.laplaceFunctional_def] at hL1 hL2
      exact congrArg₂ (· * ·) hL1.symm hL2.symm

/-- Uniqueness in distribution: every Poisson random measure with `s`-finite intensity `μ` has
law `sfinitePoissonLaw μ`. -/
theorem isPoissonRandomMeasure_map_eq_sfinitePoissonLaw {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} {N : Ω → Measure α}
    {μ : Measure α} [SFinite μ] (h : IsPoissonRandomMeasure P N μ) :
    P.map N = sfinitePoissonLaw μ := by
  simpa only [Measure.map_id] using
    (h.identDistrib (isPoissonRandomMeasure_sfinitePoissonLaw μ)).map_eq

end SFinitePoisson

/-! ### 3. Filtration approximation of `infoDiv` and infinite-product bound -/

section FiltrationApproximation

private lemma comap_le_of_comp {β : Type*} [mβ : MeasurableSpace β] {f g : β → β}
    (hf : Measurable f) (hcomp : f ∘ g = f) :
    MeasurableSpace.comap f mβ ≤ MeasurableSpace.comap g mβ := by
  rintro s ⟨t, ht, rfl⟩; refine ⟨f ⁻¹' t, hf ht, ?_⟩
  ext x; have hgx : f (g x) = f x := congr_fun hcomp x; simp only [Set.mem_preimage, hgx]

private lemma measurableSet_approx_of_iSup_comap {β : Type*} [mβ : MeasurableSpace β]
    (μ : Measure β) [IsFiniteMeasure μ] {Φ : ℕ → β → β}
    (hΦ_meas : ∀ n, Measurable (Φ n)) (hΦ_comp : ∀ ⦃n m⦄, n ≤ m → Φ n ∘ Φ m = Φ n)
    (hΦ_gen : ⨆ n, MeasurableSpace.comap (Φ n) mβ = mβ)
    {s : Set β} (hs : MeasurableSet s) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ n : ℕ, ∃ t : Set β,
      MeasurableSet[MeasurableSpace.comap (Φ n) mβ] t ∧ μ (symmDiff s t) < ε := by
  have hmono_m : Monotone (fun n ↦ MeasurableSpace.comap (Φ n) mβ) :=
    fun _ _ hnm ↦ comap_le_of_comp (hΦ_meas _) (hΦ_comp hnm)
  let C : Set (Set β) := {t | ∃ n : ℕ, MeasurableSet[MeasurableSpace.comap (Φ n) mβ] t}
  have hpi : IsPiSystem C := fun _ ⟨n₁, ht₁⟩ _ ⟨n₂, ht₂⟩ _ ↦
    ⟨max n₁ n₂, MeasurableSet.inter (m := MeasurableSpace.comap (Φ (max n₁ n₂)) mβ)
      (hmono_m (le_max_left n₁ n₂) _ ht₁) (hmono_m (le_max_right n₁ n₂) _ ht₂)⟩
  have hgen : mβ = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun t ⟨n, ht⟩ ↦
      (hΦ_meas n).comap_le _ ht)
    rw [← hΦ_gen]; exact iSup_le fun n t ht ↦ MeasurableSpace.measurableSet_generateFrom ⟨n, ht⟩
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty =>
    intro ε _; exact ⟨0, ∅, @MeasurableSet.empty _ (MeasurableSpace.comap (Φ 0) mβ), by simpa⟩
  | basic s hsC => intro ε _; obtain ⟨n, hn⟩ := hsC; exact ⟨n, s, hn, by simpa⟩
  | compl s _ ih =>
    intro ε hε; obtain ⟨n, t, ht, hlt⟩ := ih ε hε
    exact ⟨n, tᶜ, MeasurableSet.compl (m := MeasurableSpace.comap (Φ n) mβ) ht,
      by rwa [compl_symmDiff_compl]⟩
  | iUnion f _ hfm ihf =>
    intro ε hε; let δ : ℝ≥0∞ := (min ε 1) / 2
    have hδ_pos : 0 < δ := ENNReal.div_pos (lt_min hε one_pos).ne' (by norm_num)
    have hδ_top : δ ≠ ⊤ :=
      ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)) (by norm_num)
    let U : ℕ → Set β := fun N ↦ ⋃ i ∈ Finset.range N, f i
    have hU_cov : (⋃ N, U N) = ⋃ i, f i := by
      ext x; simp only [U, Set.mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨fun ⟨_, i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, h⟩⟩
    have htail : Tendsto (fun N ↦ μ (⋃ i, f i) - μ (U N)) atTop (𝓝 0) := by
      have hUt : Tendsto (fun N ↦ μ (U N)) atTop (𝓝 (μ (⋃ i, f i))) := by
        rw [← hU_cov]; exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦
          Set.biUnion_mono (Finset.range_mono hmn) fun _ _ ↦ le_rfl
      simpa only [tsub_self] using ENNReal.Tendsto.sub
        (tendsto_const_nhds (x := μ (⋃ i, f i))) hUt (Or.inl (measure_ne_top μ _))
    obtain ⟨N, hN⟩ := (htail.eventually (Iio_mem_nhds hδ_pos)).exists
    choose ni ti hti_m hti_lt using
      fun i ↦ ihf i (δ / (N + 1)) (ENNReal.div_pos hδ_pos.ne' (by simp))
    refine ⟨(Finset.range N).sup ni, ⋃ i ∈ Finset.range N, ti i,
      Finset.measurableSet_biUnion (m := MeasurableSpace.comap (Φ ((Finset.range N).sup ni)) mβ) _
        fun i hi ↦ hmono_m (Finset.le_sup hi) _ (hti_m i), ?_⟩
    have hsub_sd : symmDiff (⋃ i, f i) (⋃ i ∈ Finset.range N, ti i) ⊆
        ((⋃ i, f i) \ U N) ∪ ⋃ i ∈ Finset.range N, symmDiff (f i) (ti i) := by
      rintro x (⟨hxU, hxT⟩ | ⟨hxT, hxU⟩)
      · by_cases hxUN : x ∈ U N
        · simp only [U, Set.mem_iUnion, Finset.mem_range, exists_prop] at hxUN
          obtain ⟨i, hiN, hxi⟩ := hxUN
          exact Or.inr <| Set.mem_biUnion (Finset.mem_range.mpr hiN)
            (Or.inl ⟨hxi, fun ht ↦ hxT (Set.mem_biUnion (Finset.mem_range.mpr hiN) ht)⟩)
        · exact Or.inl ⟨hxU, hxUN⟩
      · simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hxT
        obtain ⟨i, hiN, hxti⟩ := hxT
        exact Or.inr <| Set.mem_biUnion (Finset.mem_range.mpr hiN)
          (Or.inr ⟨hxti, fun hfi ↦ hxU (Set.mem_iUnion.mpr ⟨i, hfi⟩)⟩)
    have hsum_le : (∑ i ∈ Finset.range N, μ (symmDiff (f i) (ti i))) ≤ δ :=
      (Finset.sum_le_sum fun i _ ↦ (hti_lt i).le).trans <|
        calc ∑ _i ∈ Finset.range N, δ / (N + 1) = (N : ℝ≥0∞) * (δ / (N + 1)) := by simp
          _ ≤ ((N : ℝ≥0∞) + 1) * (δ / ((N : ℝ≥0∞) + 1)) := by gcongr; exact le_self_add
          _ ≤ δ := ENNReal.mul_div_le
    calc μ (symmDiff (⋃ i, f i) (⋃ i ∈ Finset.range N, ti i))
        ≤ μ ((⋃ i, f i) \ U N) + ∑ i ∈ Finset.range N, μ (symmDiff (f i) (ti i)) :=
          (measure_mono hsub_sd).trans
            ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
      _ = (μ (⋃ i, f i) - μ (U N)) + ∑ i ∈ Finset.range N, μ (symmDiff (f i) (ti i)) := by
          rw [measure_sdiff (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i)
            (Finset.measurableSet_biUnion _ fun i _ ↦ hfm i).nullMeasurableSet
            (measure_ne_top μ _)]
      _ < δ + δ := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hδ_top hsum_le) hN hsum_le
      _ ≤ ε := by
          rw [← two_mul]; dsimp [δ]
          rw [ENNReal.mul_div_cancel' (by norm_num) (by norm_num)]; exact min_le_left ε 1

private lemma ofReal_sub_mul_le_pointKL {u v : ℝ≥0∞} (hut : u ≠ ⊤) (hvt : v ≠ ⊤) (y : ℝ) :
    ENNReal.ofReal (u.toReal * y - (Real.exp y - 1) * v.toReal) ≤ pointKL u v := by
  by_cases hv0 : v = 0
  · subst hv0; by_cases hu0 : u = 0 <;> [subst hu0; rw [pointKL_zero_right hu0]] <;> simp
  rw [pointKL_of_finite hv0 hvt hut]; refine ENNReal.ofReal_le_ofReal ?_
  have hvpos : 0 < v.toReal := ENNReal.toReal_pos hv0 hvt
  have hle := mul_le_mul_of_nonneg_left (TauCeti.mul_sub_exp_sub_one_le_klFun
    (x := u.toReal / v.toReal) (div_nonneg ENNReal.toReal_nonneg hvpos.le) y) hvpos.le
  rwa [show v.toReal * (u.toReal / v.toReal * y - (Real.exp y - 1)) =
    u.toReal * y - (Real.exp y - 1) * v.toReal by field_simp [hvpos.ne']] at hle

private lemma tendsto_pointKL_of_tendsto {u v : ℕ → ℝ≥0∞} {U V : ℝ≥0∞}
    (hUt : U ≠ ⊤) (hVt : V ≠ ⊤) (hut : ∀ m, u m ≠ ⊤) (hvt : ∀ m, v m ≠ ⊤)
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V)) (hne : pointKL U V ≠ 0) :
    Tendsto (fun m ↦ pointKL (u m) (v m)) atTop (𝓝 (pointKL U V)) := by
  by_cases hV0 : V = 0
  · subst hV0; have hU0 : U ≠ 0 := fun h ↦ by simp [h] at hne
    rw [pointKL_zero_right hU0, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M; have hUpos : 0 < U.toReal := ENNReal.toReal_pos hU0 hUt
    let y : ℝ := ((M : ℝ) + 1) / U.toReal + 1
    have htend : Tendsto (fun m ↦ (u m).toReal * y - (Real.exp y - 1) * (v m).toReal)
        atTop (𝓝 (U.toReal * y - (Real.exp y - 1) * (0 : ℝ≥0∞).toReal)) :=
      (((ENNReal.tendsto_toReal hUt).comp hu).mul_const y).sub
        (((ENNReal.tendsto_toReal hVt).comp hv).const_mul _)
    have hlim : (M : ℝ) < U.toReal * y - (Real.exp y - 1) * (0 : ℝ≥0∞).toReal := by
      simp only [ENNReal.toReal_zero, mul_zero, sub_zero, y]
      rw [mul_add, mul_div_cancel₀ _ hUpos.ne', mul_one]; linarith
    filter_upwards [htend.eventually (Ioi_mem_nhds hlim)] with m hm
    calc (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := by simp
      _ < ENNReal.ofReal ((u m).toReal * y - (Real.exp y - 1) * (v m).toReal) :=
          (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt M.coe_nonneg hm)).mpr hm
      _ ≤ pointKL (u m) (v m) := ofReal_sub_mul_le_pointKL (hut m) (hvt m) y
  · have hVpos : 0 < V.toReal := ENNReal.toReal_pos hV0 hVt
    have hreal : Tendsto (fun m ↦ ENNReal.ofReal ((v m).toReal *
        klFun ((u m).toReal / (v m).toReal))) atTop
        (𝓝 (ENNReal.ofReal (V.toReal * klFun (U.toReal / V.toReal)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((ENNReal.tendsto_toReal hVt).comp hv).mul (continuous_klFun.continuousAt.tendsto.comp
          (((ENNReal.tendsto_toReal hUt).comp hu).div
            ((ENNReal.tendsto_toReal hVt).comp hv) hVpos.ne')))
    rw [pointKL_of_finite hV0 hVt hUt]; refine hreal.congr' ?_
    filter_upwards [hv.eventually (Ioi_mem_nhds (pos_iff_ne_zero.mpr hV0))] with m hvm
    exact (pointKL_of_finite hvm.ne' (hvt m) (hut m)).symm

private lemma approx_partition_of_iSup_comap {β : Type*} [mβ : MeasurableSpace β]
    (μ : Measure β) [IsFiniteMeasure μ] {Φ : ℕ → β → β}
    (hΦ_meas : ∀ n, Measurable (Φ n)) (hΦ_comp : ∀ ⦃n m⦄, n ≤ m → Φ n ∘ Φ m = Φ n)
    (hΦ_gen : ⨆ n, MeasurableSpace.comap (Φ n) mβ = mβ)
    {k : ℕ} (hk : 0 < k) {E : Fin k → Set β} (hEm : ∀ i, MeasurableSet (E i))
    (hEd : Pairwise (Disjoint on E)) (hEc : ⋃ i, E i = Set.univ) (m : ℕ) :
    ∃ N : ℕ, ∃ F : Fin k → Set β,
      (∀ i, MeasurableSet[MeasurableSpace.comap (Φ N) mβ] (F i)) ∧
      Pairwise (Disjoint on F) ∧ (⋃ i, F i = Set.univ) ∧
      ∀ i, μ (symmDiff (E i) (F i)) ≤ 1 / ((m : ℝ≥0∞) + 1) := by
  classical
  have hmono_m : Monotone (fun n ↦ MeasurableSpace.comap (Φ n) mβ) :=
    fun _ _ hnm ↦ comap_le_of_comp (hΦ_meas _) (hΦ_comp hnm)
  let δ : ℝ≥0∞ := (1 / ((m : ℝ≥0∞) + 1)) / ((k : ℝ≥0∞) + 1)
  have hδ : 0 < δ :=
    ENNReal.div_pos (ENNReal.div_pos one_ne_zero (by finiteness)).ne' (by finiteness)
  choose ni Ti hTi_m hTi_lt using
    fun i : Fin k ↦ measurableSet_approx_of_iSup_comap μ hΦ_meas hΦ_comp hΦ_gen (hEm i) δ hδ
  let N : ℕ := Finset.univ.sup ni; let mN := MeasurableSpace.comap (Φ N) mβ
  have hTi_mN : ∀ i, MeasurableSet[mN] (Ti i) :=
    fun i ↦ hmono_m (Finset.le_sup (Finset.mem_univ i)) _ (hTi_m i)
  let G : Fin k → Set β := fun i ↦ Ti i \ ⋃ j ∈ Finset.univ.filter (· < i), Ti j
  let F : Fin k → Set β := fun i ↦ if i.1 = 0 then G i ∪ (⋃ j, Ti j)ᶜ else G i
  have hG_m (i : Fin k) : MeasurableSet[mN] (G i) := MeasurableSet.diff (m := mN) (hTi_mN i)
    (Finset.measurableSet_biUnion (m := mN) _ fun j _ ↦ hTi_mN j)
  have hF_m (i : Fin k) : MeasurableSet[mN] (F i) := by
    dsimp [F]; split_ifs
    · exact MeasurableSet.union (m := mN) (hG_m i)
        (MeasurableSet.compl (m := mN) (MeasurableSet.iUnion (m := mN) hTi_mN))
    · exact hG_m i
  have hG_disj : Pairwise (Disjoint on G) := by
    have hlt {i j : Fin k} (hij : i < j) : Disjoint (G i) (G j) := Set.disjoint_left.mpr fun
        x hxi hxj ↦ hxj.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩) hxi.1)
    intro i j hij; rcases lt_or_gt_of_ne hij with h | h <;> [exact hlt h; exact (hlt h).symm]
  have hF_disj : Pairwise (Disjoint on F) := fun i j hij ↦ by
    have hc (l : Fin k) : Disjoint (⋃ r, Ti r)ᶜ (G l) :=
      Set.disjoint_left.mpr fun _ hx hG ↦ hx (Set.mem_iUnion.mpr ⟨l, hG.1⟩)
    dsimp [Function.onFun, F]; split_ifs with hi hj hj
    · exact False.elim (hij (Fin.ext (hi.trans hj.symm)))
    · exact (hG_disj hij).union_left (hc j)
    · exact (hG_disj hij).union_right (hc i).symm
    · exact hG_disj hij
  have hF_cov : (⋃ i, F i) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : ∃ n : ℕ, ∃ h : n < k, x ∈ Ti ⟨n, h⟩
    · refine ⟨⟨Nat.find hx, (Nat.find_spec hx).1⟩, ?_⟩
      have hxG : x ∈ G ⟨Nat.find hx, (Nat.find_spec hx).1⟩ := ⟨(Nat.find_spec hx).2, fun hm ↦ by
        simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          exists_prop] at hm
        exact Nat.find_min hx hm.choose_spec.1 ⟨hm.choose.2, hm.choose_spec.2⟩⟩
      dsimp [F]; split_ifs <;> [exact Or.inl hxG; exact hxG]
    · refine ⟨⟨0, hk⟩, ?_⟩
      simp only [F, ↓reduceIte, Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact Or.inr fun j hj ↦ hx ⟨j.1, j.2, hj⟩
  refine ⟨N, F, hF_m, hF_disj, hF_cov, fun i ↦ ?_⟩
  have hsub : symmDiff (E i) (F i) ⊆ ⋃ j : Fin k, symmDiff (E j) (Ti j) := by
    intro x hx; by_contra hxS
    have heqv (j : Fin k) : x ∈ E j ↔ x ∈ Ti j := by
      by_contra hne; exact hxS (Set.mem_iUnion.mpr ⟨j, by
        by_cases hj : x ∈ E j
        · exact Or.inl ⟨hj, fun ht ↦ hne ⟨fun _ ↦ ht, fun _ ↦ hj⟩⟩
        · exact Or.inr ⟨by_contra fun ht ↦ hne ⟨(absurd · hj), (absurd · ht)⟩, hj⟩⟩)
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hEc ▸ Set.mem_univ x)
    have huniq (j : Fin k) : x ∈ E j ↔ j = j₀ :=
      ⟨fun hj ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hEd hne) hj hj₀, (· ▸ hj₀)⟩
    have hxU : ¬ ∀ r, x ∉ Ti r := fun h ↦ h j₀ ((heqv j₀).mp hj₀)
    have hxG : ∀ j, x ∈ G j ↔ j = j₀ := fun j ↦
      ⟨fun hj ↦ (huniq j).mp ((heqv j).mpr hj.1), fun hj ↦ by
        rw [hj]; refine ⟨(heqv j₀).mp hj₀, fun hm ↦ ?_⟩
        simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          exists_prop] at hm
        exact hm.choose_spec.1.ne ((huniq _).mp ((heqv _).mpr hm.choose_spec.2))⟩
    have hxFi : x ∈ F i ↔ i = j₀ := by
      dsimp [F]; split_ifs <;> simp [hxG, hxU]
    rcases hx with ⟨hE, hF⟩ | ⟨hF, hE⟩
    · exact hF (hxFi.mpr ((huniq i).mp hE))
    · exact hE ((huniq i).mpr (hxFi.mp hF))
  calc μ (symmDiff (E i) (F i))
      ≤ ∑ j : Fin k, μ (symmDiff (E j) (Ti j)) :=
        (measure_mono hsub).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))
    _ ≤ ∑ _j : Fin k, δ := Finset.sum_le_sum fun j _ ↦ (hTi_lt j).le
    _ = (k : ℝ≥0∞) * δ := by simp
    _ ≤ ((k : ℝ≥0∞) + 1) * δ := by gcongr; exact le_self_add
    _ ≤ 1 / ((m : ℝ≥0∞) + 1) := ENNReal.mul_div_le

/-- Approximation of `infoDiv` by a filtration generated by idempotent compatible maps
`Φ : ℕ → β → β`: `infoDiv P Q = ⨆ n, infoDiv (P.map (Φ n)) (Q.map (Φ n))`. -/
theorem infoDiv_eq_iSup_map_of_iSup_comap {β : Type*} [mβ : MeasurableSpace β]
    (P Q : Measure β) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {Φ : ℕ → β → β} (hΦ_meas : ∀ n, Measurable (Φ n))
    (hΦ_comp : ∀ ⦃n m⦄, n ≤ m → Φ n ∘ Φ m = Φ n)
    (hΦ_gen : ⨆ n, MeasurableSpace.comap (Φ n) mβ = mβ) :
    infoDiv P Q = ⨆ n, infoDiv (P.map (Φ n)) (Q.map (Φ n)) := by
  classical
  refine le_antisymm ?_ (iSup_le fun n ↦ infoDiv_map_le P Q (hΦ_meas n))
  rw [infoDiv_eq_iSup_partition]
  refine iSup₂_le fun k E ↦ iSup₂_le fun hEm hEd ↦ iSup_le fun hEc ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  let μ : Measure β := P + Q
  choose Nm Fm hFm_comap hFm_disj hFm_cov hFm_sd using
    approx_partition_of_iSup_comap μ hΦ_meas hΦ_comp hΦ_gen hk hEm hEd hEc
  have hpre_eq (m : ℕ) (i : Fin k) : (Φ (Nm m)) ⁻¹' Fm m i = Fm m i := by
    obtain ⟨B, _, hB⟩ := hFm_comap m i
    have hcomp : ∀ x, Φ (Nm m) (Φ (Nm m) x) = Φ (Nm m) x := congr_fun (hΦ_comp (le_refl (Nm m)))
    ext x; simp only [Set.mem_preimage, ← hB, hcomp x]
  have hFm_meas (m : ℕ) (i : Fin k) : MeasurableSet (Fm m i) :=
    (hΦ_meas (Nm m)).comap_le _ (hFm_comap m i)
  have hbound (m : ℕ) : ∑ i : Fin k, pointKL (P (Fm m i)) (Q (Fm m i)) ≤
      ⨆ n, infoDiv (P.map (Φ n)) (Q.map (Φ n)) := by
    have hsum_eq : ∑ i : Fin k, pointKL (P (Fm m i)) (Q (Fm m i)) =
        ∑ i : Fin k, pointKL ((P.map (Φ (Nm m))) (Fm m i)) ((Q.map (Φ (Nm m))) (Fm m i)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Measure.map_apply (hΦ_meas (Nm m)) (hFm_meas m i),
          Measure.map_apply (hΦ_meas (Nm m)) (hFm_meas m i), hpre_eq m i]
    rw [hsum_eq]
    exact (sum_partition_le_infoDiv (hFm_meas m) (hFm_disj m) (hFm_cov m) _ _).trans
      (le_iSup (fun n ↦ infoDiv (P.map (Φ n)) (Q.map (Φ n))) (Nm m))
  have htend_meas (ρ : Measure β) (hρμ : ρ ≤ μ) (i : Fin k) :
      Tendsto (fun m ↦ ρ (Fm m i)) atTop (𝓝 (ρ (E i))) := by
    have : IsFiniteMeasure ρ := ⟨(hρμ Set.univ).trans_lt (measure_lt_top μ Set.univ)⟩
    have hdiff : Tendsto (fun m ↦ ρ.real (symmDiff (E i) (Fm m i))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [measureReal_def, one_div, ENNReal.toReal_inv,
        ENNReal.toReal_add (ENNReal.natCast_ne_top m) ENNReal.one_ne_top] using
        ENNReal.toReal_mono (by finiteness) ((hρμ _).trans (hFm_sd m i))
    have hreal : Tendsto (fun m ↦ ρ.real (Fm m i)) atTop (𝓝 (ρ.real (E i))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdiff
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact abs_measureReal_sub_le_measureReal_symmDiff
        (hEm i).nullMeasurableSet (hFm_meas m i).nullMeasurableSet
    simpa [Function.comp_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ρ _)] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  let L : Fin k → ℕ → ℝ≥0∞ := fun i m ↦
    if pointKL (P (E i)) (Q (E i)) = 0 then 0 else pointKL (P (Fm m i)) (Q (Fm m i))
  have hL_tend (i : Fin k) : Tendsto (L i) atTop (𝓝 (pointKL (P (E i)) (Q (E i)))) := by
    by_cases h0 : pointKL (P (E i)) (Q (E i)) = 0
    · simp [L, h0]
    · simpa only [L, h0, ↓reduceIte] using tendsto_pointKL_of_tendsto
        (measure_ne_top P _) (measure_ne_top Q _)
        (fun _ ↦ measure_ne_top P _) (fun _ ↦ measure_ne_top Q _)
        (htend_meas P (Measure.le_add_right le_rfl) i)
        (htend_meas Q (Measure.le_add_left le_rfl) i) h0
  exact le_of_tendsto_of_tendsto (tendsto_finsetSum Finset.univ fun i _ ↦ hL_tend i)
    tendsto_const_nhds (Eventually.of_forall fun m ↦ (Finset.sum_le_sum fun i _ ↦
      show L i m ≤ pointKL (P (Fm m i)) (Q (Fm m i)) by dsimp [L]; split_ifs <;> simp).trans
        (hbound m))

/-- `klDiv` version of `infoDiv_eq_iSup_map_of_iSup_comap` for finite measures. -/
theorem klDiv_eq_iSup_map_of_iSup_comap {β : Type*} [mβ : MeasurableSpace β]
    (P Q : Measure β) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {Φ : ℕ → β → β} (hΦ_meas : ∀ n, Measurable (Φ n))
    (hΦ_comp : ∀ ⦃n m⦄, n ≤ m → Φ n ∘ Φ m = Φ n)
    (hΦ_gen : ⨆ n, MeasurableSpace.comap (Φ n) mβ = mβ) :
    klDiv P Q = ⨆ n, klDiv (P.map (Φ n)) (Q.map (Φ n)) := by
  have h := infoDiv_eq_iSup_map_of_iSup_comap P Q hΦ_meas hΦ_comp hΦ_gen
  rwa [infoDiv_eq_klDiv, iSup_congr fun n ↦ infoDiv_eq_klDiv (P.map (Φ n)) (Q.map (Φ n))] at h

/-- Tensorization of Kullback–Leibler divergence on finite products of probability measures. -/
theorem klDiv_pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    klDiv (Measure.pi P) (Measure.pi Q) = ∑ i, klDiv (P i) (Q i) :=
  klDiv_pi_eq_sum P Q

/-- Countable product upper bound:
`klDiv (Measure.infinitePi P) (Measure.infinitePi Q) ≤ ∑' n, klDiv (P n) (Q n)`. -/
theorem klDiv_infinitePi_le_tsum {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P Q : ∀ n : ℕ, Measure (X n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] :
    klDiv (Measure.infinitePi P) (Measure.infinitePi Q) ≤ ∑' n, klDiv (P n) (Q n) := by
  let x₀ : ∀ n, X n := fun n ↦ Classical.choice (Measure.nonempty_of_neZero (P n))
  let Φ : ℕ → (∀ k, X k) → (∀ k, X k) := fun n ξ k ↦ if k < n then ξ k else x₀ k
  have hΦ_meas : ∀ n, Measurable (Φ n) := fun n ↦ measurable_pi_iff.mpr fun k ↦ by
    dsimp [Φ]; split_ifs <;> [exact measurable_pi_apply k; exact measurable_const]
  have hΦ_comp : ∀ ⦃n m⦄, n ≤ m → Φ n ∘ Φ m = Φ n := fun n m hnm ↦ by
    ext ξ k; dsimp [Φ]
    by_cases hk : k < n
    · simp [hk, hk.trans_le hnm]
    · simp [hk]
  have hΦ_gen : ⨆ n, MeasurableSpace.comap (Φ n) inferInstance = MeasurableSpace.pi := by
    refine le_antisymm (iSup_le fun n ↦ (hΦ_meas n).comap_le) (iSup_le fun k ↦ ?_)
    have hcomp : (fun ξ : ∀ j, X j ↦ ξ k) = (fun ξ : ∀ j, X j ↦ ξ k) ∘ Φ (k + 1) := by
      ext ξ; simp [Φ]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono (g := Φ (k + 1)) (measurable_pi_apply k).comap_le).trans
      (le_iSup (fun n ↦ MeasurableSpace.comap (Φ n) inferInstance) (k + 1))
  rw [klDiv_eq_iSup_map_of_iSup_comap _ _ hΦ_meas hΦ_comp hΦ_gen]
  refine iSup_le fun n ↦ ?_
  let ψ : (∀ i : Fin n, X i.1) → (∀ k, X k) := fun y k ↦ if hk : k < n then y ⟨k, hk⟩ else x₀ k
  have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun k ↦ by
    dsimp [ψ]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
  have hmap (R : ∀ k, Measure (X k)) [∀ k, IsProbabilityMeasure (R k)] :
      (Measure.infinitePi R).map (Φ n) = (Measure.pi fun i : Fin n ↦ R i.1).map ψ := by
    rw [show Φ n = ψ ∘ (fun (ξ : ∀ k, X k) (i : Fin n) ↦ ξ i.1) from rfl,
      ← Measure.map_map hψ_meas (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1),
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [hmap P, hmap Q]
  calc klDiv ((Measure.pi fun i : Fin n ↦ P i.1).map ψ)
          ((Measure.pi fun i : Fin n ↦ Q i.1).map ψ)
      ≤ ∑ i : Fin n, klDiv (P i.1) (Q i.1) := (klDiv_map_le _ _ hψ_meas).trans_eq (klDiv_pi _ _)
    _ = ∑ k ∈ Finset.range n, klDiv (P k) (Q k) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ klDiv (P k) (Q k)) n
    _ ≤ ∑' k, klDiv (P k) (Q k) := sum_le_tsum _

end FiltrationApproximation

/-! ### 4. Poisson interpretation of information divergence (Theorem 11, `eq:PoissonInter`) -/

section Theorem11

private lemma klDiv_map_natCast (r₁ r₂ : ℝ≥0) :
    klDiv ((poissonMeasure r₁).map (Nat.cast : ℕ → ℝ≥0∞))
        ((poissonMeasure r₂).map (Nat.cast : ℕ → ℝ≥0∞)) =
      klDiv (poissonMeasure r₁) (poissonMeasure r₂) :=
  le_antisymm (klDiv_map_le _ _ Measurable.of_discrete) <| by
    have hfl : Measurable (fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊) := by fun_prop
    simpa [Function.comp_def, Measure.map_map hfl Measurable.of_discrete] using
      klDiv_map_le ((poissonMeasure r₁).map (Nat.cast : ℕ → ℝ≥0∞))
        ((poissonMeasure r₂).map (Nat.cast : ℕ → ℝ≥0∞)) hfl

private noncomputable def poisCoord (a : ℝ≥0∞) : Measure ℝ≥0∞ :=
  if a = ⊤ then Measure.dirac ⊤ else (poissonMeasure a.toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)

private instance isProbabilityMeasure_poisCoord (a : ℝ≥0∞) :
    IsProbabilityMeasure (poisCoord a) := by
  dsimp only [poisCoord]; split_ifs <;> infer_instance

private lemma klDiv_eval_coord_eq_pointKL (a b : ℝ≥0∞) :
    klDiv (poisCoord a) (poisCoord b) = pointKL a b := by
  by_cases ha : a = ⊤
  · subst ha; by_cases hb : b = ⊤
    · subst hb; simp [poisCoord]
    · simp only [poisCoord, ↓reduceIte, hb, pointKL_top_left hb]
      refine klDiv_of_not_ac fun hac ↦ ?_
      have h0 : ((poissonMeasure b.toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) {⊤} = 0 := by
        rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ⊤),
          show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {⊤} = ∅ from
            Set.eq_empty_of_forall_notMem fun n hn ↦ ENNReal.natCast_ne_top n hn, measure_empty]
      have h1 := hac h0; simp at h1
  · by_cases hb : b = ⊤
    · subst hb; simp only [poisCoord, ha, ↓reduceIte, pointKL_top_right ha]
      refine klDiv_of_not_ac fun hac ↦ ?_
      have hrng : MeasurableSet (Set.range (Nat.cast : ℕ → ℝ≥0∞)) :=
        (Set.countable_range _).measurableSet
      have h0 : (Measure.dirac (⊤ : ℝ≥0∞)) (Set.range (Nat.cast : ℕ → ℝ≥0∞)) = 0 := by
        rw [Measure.dirac_apply' _ hrng]
        simp [show (⊤ : ℝ≥0∞) ∉ Set.range (Nat.cast : ℕ → ℝ≥0∞) from
          fun ⟨n, hn⟩ ↦ ENNReal.natCast_ne_top n hn]
      have h1 := hac h0
      rw [Measure.map_apply Measurable.of_discrete hrng] at h1; simp at h1
    · simp only [poisCoord, ha, hb, ↓reduceIte, klDiv_map_natCast, klDiv_poissonMeasure]
      by_cases hb0 : b = 0
      · subst hb0; by_cases ha0 : a = 0
        · subst ha0; simp
        · simp [(ENNReal.toNNReal_pos ha0 ha).ne', ha0]
      · have hb_nn : b.toNNReal ≠ 0 := (ENNReal.toNNReal_pos hb0 hb).ne'
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb_nn, pointKL_of_finite hb0 hb ha,
          ENNReal.coe_toNNReal_eq_toReal, ENNReal.coe_toNNReal_eq_toReal]

/-- Unconditional lower bound for all `s`-finite measures:
`infoDiv μ ν ≤ klDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν)`. -/
theorem infoDiv_le_klDiv_sfinitePoissonLaw {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SFinite μ] [SFinite ν] :
    infoDiv μ ν ≤ klDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν) := by
  rw [infoDiv_eq_iSup_partition]
  refine iSup₂_le fun k E ↦ iSup₂_le fun hEm hEd ↦ iSup_le fun _ ↦ ?_
  let evalE : Measure α → (Fin k → ℝ≥0∞) := fun ξ i ↦ ξ (E i)
  have hevalE : Measurable evalE := measurable_pi_iff.mpr fun i ↦ Measure.measurable_coe (hEm i)
  have hP := ((isPoissonRandomMeasure_sfinitePoissonLaw μ).hasLaw_eval_pi hEm hEd).map_eq
  have hQ := ((isPoissonRandomMeasure_sfinitePoissonLaw ν).hasLaw_eval_pi hEm hEd).map_eq
  have hle := klDiv_map_le (sfinitePoissonLaw μ) (sfinitePoissonLaw ν) hevalE
  change klDiv ((sfinitePoissonLaw μ).map evalE) ((sfinitePoissonLaw ν).map evalE) ≤ _ at hle
  change (sfinitePoissonLaw μ).map evalE = Measure.pi (fun i ↦ poisCoord (μ (E i))) at hP
  change (sfinitePoissonLaw ν).map evalE = Measure.pi (fun i ↦ poisCoord (ν (E i))) at hQ
  rw [hP, hQ, klDiv_pi] at hle
  exact (Finset.sum_le_sum fun i _ ↦
    (klDiv_eval_coord_eq_pointKL (μ (E i)) (ν (E i))).symm.le).trans hle

private def mkS {α : Type*} (n : ℕ) (x : Fin n → α) : (k : ℕ) × (Fin k → α) := ⟨n, x⟩

private noncomputable def sigmaPoissonRep {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) : Measure ((n : ℕ) × (Fin n → α)) :=
  Measure.sum fun n : ℕ ↦
    (ENNReal.ofReal (Real.exp (-ρ.real Set.univ) / (Nat.factorial n : ℝ)) •
      Measure.pi (fun _ : Fin n ↦ ρ)).map (mkS n)

private noncomputable def sumDirac {α : Type*} [MeasurableSpace α]
    (p : (n : ℕ) × (Fin n → α)) : Measure α :=
  ∑ i : Fin p.1, Measure.dirac (p.2 i)

private noncomputable def poissonRN {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (p : (n : ℕ) × (Fin n → α)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ν.real Set.univ - μ.real Set.univ)) *
    ∏ i : Fin p.1, μ.rnDeriv ν (p.2 i)

private lemma measurable_mkS {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (mkS n : (Fin n → α) → (k : ℕ) × (Fin k → α)) :=
  fun s hs ↦ (iInf_le (fun k ↦ (inferInstance : MeasurableSpace (Fin k → α)).map (mkS k)) n) s hs

private lemma measurable_from_sigma {ι γ : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [MeasurableSpace γ] {f : (Σ i, β i) → γ}
    (hf : ∀ i, Measurable fun x ↦ f ⟨i, x⟩) : Measurable f :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun i ↦ hf i hs

private lemma measurable_sumDirac {α : Type*} [MeasurableSpace α] :
    Measurable (sumDirac : ((n : ℕ) × (Fin n → α)) → Measure α) :=
  measurable_from_sigma fun _ ↦ Finset.measurable_sum Finset.univ
    fun i _ ↦ Measure.measurable_dirac.comp (measurable_pi_apply i)

private lemma measurable_poissonRN {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    Measurable (poissonRN μ ν) :=
  measurable_from_sigma fun _ ↦ measurable_const.mul
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (Measure.measurable_rnDeriv μ ν).comp (measurable_pi_apply i))

private lemma pi_const_smul {α : Type*} [MeasurableSpace α] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (Q : Measure α) [IsFiniteMeasure Q] (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ c • Q) = c ^ n • Measure.pi (fun _ : Fin n ↦ Q) := by
  let _ : IsFiniteMeasure (c • Q) := Q.smul_finite hc
  let _ : IsFiniteMeasure (c ^ n • Measure.pi (fun _ : Fin n ↦ Q)) :=
    (Measure.pi _).smul_finite (ENNReal.pow_lt_top hc.lt_top).ne
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_fin]

private lemma sigmaPoissonRep_map_sumDirac {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsFiniteMeasure ρ] (hρ0 : ρ ≠ 0) :
    (sigmaPoissonRep ρ).map sumDirac = ρ.finitePoissonLawOf := by
  let r : ℝ≥0 := (ρ Set.univ).toNNReal; let Q : Measure α := (ρ Set.univ)⁻¹ • ρ
  have hρu0 : ρ Set.univ ≠ 0 := Measure.measure_univ_eq_zero.not.mpr hρ0
  have hρut : ρ Set.univ ≠ ⊤ := measure_ne_top ρ Set.univ
  let _ : IsProbabilityMeasure Q := ⟨by simp [Q, ENNReal.inv_mul_cancel hρu0 hρut]⟩
  have hρ_eq : (r : ℝ≥0∞) • Q = ρ := by
    simp [r, Q, ENNReal.coe_toNNReal hρut, smul_smul, ENNReal.mul_inv_cancel hρu0 hρut]
  ext s hs
  rw [Measure.map_apply measurable_sumDirac hs, sigmaPoissonRep,
    Measure.sum_apply _ (measurable_sumDirac hs), Measure.finitePoissonLawOf_def,
    finitePoissonLaw_apply r Q hs, lintegral_countable']
  refine tsum_congr fun n ↦ ?_
  rw [Measure.map_apply (measurable_mkS n) (measurable_sumDirac hs), smul_apply, smul_eq_mul]
  have hpi : Measure.pi (fun _ : Fin n ↦ ρ) =
      (r : ℝ≥0∞) ^ n • Measure.pi (fun _ : Fin n ↦ Q) := by
    conv_lhs => rw [← hρ_eq]
    exact pi_const_smul (r : ℝ≥0∞) ENNReal.coe_ne_top Q n
  have hcoeff : ENNReal.ofReal (Real.exp (-ρ.real Set.univ) / (Nat.factorial n : ℝ)) *
      (r : ℝ≥0∞) ^ n = poissonMeasure r {n} := by
    rw [poissonMeasure_singleton, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow r.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity), show (r : ℝ) = ρ.real Set.univ from rfl]
    congr 1; ring
  rw [hpi, smul_apply, smul_eq_mul, ← mul_assoc, hcoeff, mul_comm (poissonMeasure r {n})]; congr 1
  let res : (ℕ → α) → (Fin n → α) := fun y i ↦ y i.1
  have hres_meas : Measurable res := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmap_res : (Measure.infinitePi fun _ : ℕ ↦ Q).map res = Measure.pi fun _ : Fin n ↦ Q := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hpre_s : res ⁻¹' (mkS n ⁻¹' (sumDirac ⁻¹' s)) =
      {x : ℕ → α | (∑ i ∈ Finset.range n, Measure.dirac (x i)) ∈ s} := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, sumDirac, res, mkS]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (y i)) n]
  rw [← hmap_res, Measure.map_apply hres_meas (measurable_mkS n (measurable_sumDirac hs)), hpre_s]

private lemma isProbabilityMeasure_sigmaPoissonRep {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsFiniteMeasure ρ] (hρ0 : ρ ≠ 0) :
    IsProbabilityMeasure (sigmaPoissonRep ρ) := ⟨by
  have h1 := congrArg (fun M : Measure (Measure α) ↦ M Set.univ)
    (sigmaPoissonRep_map_sumDirac ρ hρ0)
  rw [Measure.map_apply measurable_sumDirac MeasurableSet.univ, Set.preimage_univ] at h1
  exact h1.trans measure_univ⟩

private lemma sigmaPoissonRep_withDensity {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    sigmaPoissonRep μ = (sigmaPoissonRep ν).withDensity (poissonRN μ ν) := by
  ext S hS
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  dsimp only [sigmaPoissonRep]
  rw [lintegral_sum_measure, Measure.sum_apply _ hS]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_map ((measurable_poissonRN μ ν).indicator hS) (measurable_mkS n),
    lintegral_smul_measure, Measure.map_apply (measurable_mkS n) hS, smul_apply, smul_eq_mul,
    smul_eq_mul]
  have hpre : (mkS n ⁻¹' S).indicator (fun x : Fin n → α ↦ poissonRN μ ν ⟨n, x⟩) =
      fun x ↦ (S.indicator (poissonRN μ ν)) (mkS n x) := by
    ext x; by_cases hx : (⟨n, x⟩ : (k : ℕ) × (Fin k → α)) ∈ S <;> simp [hx, mkS]
  rw [← hpre, lintegral_indicator (measurable_mkS n hS)]
  have hprod_meas : Measurable fun x : Fin n → α ↦ ∏ i : Fin n, μ.rnDeriv ν (x i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (Measure.measurable_rnDeriv μ ν).comp (measurable_pi_apply i)
  have hmul_int : ∫⁻ x in mkS n ⁻¹' S, poissonRN μ ν ⟨n, x⟩ ∂Measure.pi (fun _ : Fin n ↦ ν) =
      ENNReal.ofReal (Real.exp (ν.real Set.univ - μ.real Set.univ)) *
        (Measure.pi (fun _ : Fin n ↦ ν)).withDensity
          (fun x ↦ ∏ i : Fin n, μ.rnDeriv ν (x i)) (mkS n ⁻¹' S) := by
    rw [withDensity_apply _ (measurable_mkS n hS), ← lintegral_const_mul _ hprod_meas]; rfl
  have hcoeff : ENNReal.ofReal (Real.exp (-ν.real Set.univ) / (Nat.factorial n : ℝ)) *
      ENNReal.ofReal (Real.exp (ν.real Set.univ - μ.real Set.univ)) =
      ENNReal.ofReal (Real.exp (-μ.real Set.univ) / (Nat.factorial n : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
  have hpi_wd : (Measure.pi (fun _ : Fin n ↦ ν)).withDensity
      (fun x ↦ ∏ i : Fin n, μ.rnDeriv ν (x i)) = Measure.pi (fun _ : Fin n ↦ μ) := by
    have hwd : ν.withDensity (μ.rnDeriv ν) = μ := Measure.withDensity_rnDeriv_eq μ ν hμν
    let _ : ∀ _ : Fin n, SigmaFinite (ν.withDensity (μ.rnDeriv ν)) := fun _ ↦ by
      rw [hwd]; infer_instance
    rw [← TauCeti.pi_withDensity (fun _ : Fin n ↦ ν) (fun _ ↦ Measure.measurable_rnDeriv μ ν)]
    exact congrArg Measure.pi (funext fun _ ↦ hwd)
  rw [hmul_int, ← mul_assoc, hcoeff, hpi_wd]

private lemma integrable_sum_pi_succ {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (k : ℕ) {ψ : α → ℝ} (hψ : Integrable ψ μ) :
    Integrable (fun x : Fin (k + 1) → α ↦ ∑ i, ψ (x i))
        (Measure.pi fun _ : Fin (k + 1) ↦ μ) ∧
      ∫ x : Fin (k + 1) → α, (∑ i, ψ (x i)) ∂(Measure.pi fun _ : Fin (k + 1) ↦ μ) =
        ((k : ℝ) + 1) * (μ.real Set.univ) ^ k * ∫ a, ψ a ∂μ := by
  have hmap (i : Fin (k + 1)) :
      (Measure.pi (fun _ : Fin (k + 1) ↦ μ)).map (fun x : Fin (k + 1) → α ↦ x i) =
        (μ Set.univ) ^ k • μ := by
    rw [Measure.pi_map_eval, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin, Nat.add_sub_cancel]
  have hsm (i : Fin (k + 1)) : Integrable ψ
      ((Measure.pi fun _ : Fin (k + 1) ↦ μ).map (fun x : Fin (k + 1) → α ↦ x i)) := by
    rw [hmap i]; exact hψ.smul_measure (ENNReal.pow_ne_top (measure_ne_top μ _))
  have hi (i : Fin (k + 1)) :
      Integrable (fun x : Fin (k + 1) → α ↦ ψ (x i)) (Measure.pi fun _ ↦ μ) :=
    (integrable_map_measure (hsm i).aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp
      (hsm i)
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  calc ∑ i : Fin (k + 1), ∫ x, ψ (x i) ∂Measure.pi (fun _ ↦ μ)
      = ∑ _i : Fin (k + 1), (μ.real Set.univ) ^ k * ∫ a, ψ a ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← integral_map (measurable_pi_apply i).aemeasurable (hsm i).aestronglyMeasurable,
            hmap i, integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow, ← measureReal_def]
    _ = ((k : ℝ) + 1) * (μ.real Set.univ) ^ k * ∫ a, ψ a ∂μ := by simp [mul_assoc]

private lemma klDiv_finitePoissonLawOf_le_of_ac {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ0 : μ ≠ 0) (hμν : μ ≪ ν) (hint : Integrable (llr μ ν) μ) :
    klDiv μ.finitePoissonLawOf ν.finitePoissonLawOf ≤ klDiv μ ν := by
  have hν0 : ν ≠ 0 := fun h ↦ hμ0 (Measure.absolutelyContinuous_zero_iff.mp (h ▸ hμν))
  let P_rep := sigmaPoissonRep μ; let Q_rep := sigmaPoissonRep ν
  let _ := isProbabilityMeasure_sigmaPoissonRep μ hμ0
  let _ := isProbabilityMeasure_sigmaPoissonRep ν hν0
  have hP_wd : P_rep = Q_rep.withDensity (poissonRN μ ν) := sigmaPoissonRep_withDensity μ ν hμν
  have hP_ac : P_rep ≪ Q_rep := hP_wd ▸ withDensity_absolutelyContinuous Q_rep _
  have hrn_eq : P_rep.rnDeriv Q_rep =ᵐ[P_rep] poissonRN μ ν :=
    hP_ac.ae_le (hP_wd ▸ Measure.rnDeriv_withDensity Q_rep (measurable_poissonRN μ ν))
  have hf_ae : ∀ᵐ a ∂μ, 0 < μ.rnDeriv ν a ∧ μ.rnDeriv ν a < ⊤ :=
    (Measure.rnDeriv_pos hμν).and (hμν.ae_le (Measure.rnDeriv_lt_top μ ν))
  have hP_pos : ∀ᵐ p : (n : ℕ) × (Fin n → α) ∂P_rep,
      ∀ i : Fin p.1, 0 < μ.rnDeriv ν (p.2 i) ∧ μ.rnDeriv ν (p.2 i) < ⊤ := by
    dsimp only [P_rep, sigmaPoissonRep]; rw [Measure.ae_sum_iff]
    intro n; rw [ae_map_iff (measurable_mkS n).aemeasurable]
    · exact Measure.ae_smul_measure (ae_all_iff.mpr fun i ↦
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ μ) i).ae hf_ae) _
    · refine (measurable_from_sigma fun m ↦ ?_).setOf
      change Measurable (fun x : Fin m → α ↦
        ∀ i : Fin m, 0 < μ.rnDeriv ν (x i) ∧ μ.rnDeriv ν (x i) < ⊤)
      exact Measurable.forall fun i ↦ (measurableSet_lt measurable_const
        ((Measure.measurable_rnDeriv μ ν).comp (measurable_pi_apply i))).mem.and
        (measurableSet_lt ((Measure.measurable_rnDeriv μ ν).comp (measurable_pi_apply i))
          measurable_const).mem
  let h : ((n : ℕ) × (Fin n → α)) → ℝ := fun p ↦ ∑ i : Fin p.1, llr μ ν (p.2 i)
  have hllr_eq : llr P_rep Q_rep =ᵐ[P_rep] fun p ↦ (ν.real Set.univ - μ.real Set.univ) + h p := by
    filter_upwards [hrn_eq, hP_pos] with ⟨n, x⟩ hp hpos
    simp only [llr, hp, poissonRN, h]
    have hprod_pos : 0 < ∏ i : Fin n, (μ.rnDeriv ν (x i)).toReal :=
      Finset.prod_pos fun i _ ↦ ENNReal.toReal_pos (hpos i).1.ne' (hpos i).2.ne
    have htoReal : (ENNReal.ofReal (Real.exp (ν.real Set.univ - μ.real Set.univ)) *
        ∏ i : Fin n, μ.rnDeriv ν (x i)).toReal =
        Real.exp (ν.real Set.univ - μ.real Set.univ) *
          ∏ i : Fin n, (μ.rnDeriv ν (x i)).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_prod]
    rw [htoReal, Real.log_mul (Real.exp_pos _).ne' hprod_pos.ne', Real.log_exp,
      Real.log_prod fun i _ ↦ (ENNReal.toReal_pos (hpos i).1.ne' (hpos i).2.ne).ne']
  let cμ (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-μ.real Set.univ) / (Nat.factorial n : ℝ))
  let slice (n : ℕ) : Measure ((k : ℕ) × (Fin k → α)) :=
    (cμ n • Measure.pi (fun _ : Fin n ↦ μ)).map (mkS n)
  have hh_meas : Measurable h := measurable_from_sigma fun _ ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_llr μ ν).comp (measurable_pi_apply i)
  have h_slice_int (n : ℕ) : Integrable h (slice n) :=
    (integrable_map_measure hh_meas.aestronglyMeasurable (measurable_mkS n).aemeasurable).mpr <|
      Integrable.smul_measure (by
        cases n with
        | zero => dsimp only [Function.comp_def, h, mkS]; simp
        | succ k => exact (integrable_sum_pi_succ μ k hint).1) ENNReal.ofReal_ne_top
  have hfac_eq (k : ℕ) (C : ℝ) :
      (cμ (k + 1)).toReal * (((k : ℝ) + 1) * (μ.real Set.univ) ^ k * C) =
        (Real.exp (-μ.real Set.univ) * (μ.real Set.univ) ^ k / (Nat.factorial k : ℝ)) * C := by
    rw [show (cμ (k + 1)).toReal = Real.exp (-μ.real Set.univ) / (Nat.factorial (k + 1) : ℝ)
      from ENNReal.toReal_ofReal (by positivity), Nat.factorial_succ]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    field_simp [hk1, hkf]
  have h_norm_bound (k : ℕ) : ∫ p, ‖h p‖ ∂slice (k + 1) ≤
      (Real.exp (-μ.real Set.univ) * (μ.real Set.univ) ^ k / (Nat.factorial k : ℝ)) *
        ∫ a, ‖llr μ ν a‖ ∂μ := by
    rw [integral_map (measurable_mkS (k + 1)).aemeasurable hh_meas.norm.aestronglyMeasurable,
      integral_smul_measure, smul_eq_mul, ← hfac_eq k (∫ a, ‖llr μ ν a‖ ∂μ)]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hπ := integrable_sum_pi_succ μ k hint.norm
    rw [← hπ.2]
    refine integral_mono ?_ hπ.1 fun x ↦ norm_sum_le Finset.univ fun i ↦ llr μ ν (x i)
    exact hπ.1.mono' (hh_meas.comp (measurable_mkS (k + 1))).norm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simpa [h, mkS] using norm_sum_le Finset.univ fun i ↦ llr μ ν (x i))
  have hh_int : Integrable h P_rep := integrable_sum_measure h_slice_int <| by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      h_norm_bound ((hasSum_one_poissonMeasure (μ Set.univ).toNNReal).summable.mul_right _)
  have hh_val : ∫ p, h p ∂P_rep = ∫ a, llr μ ν a ∂μ := by
    have hsum := hasSum_integral_measure (μ := slice) hh_int
    have h0 : ∫ p, h p ∂slice 0 = 0 := by
      rw [integral_map (measurable_mkS 0).aemeasurable hh_meas.aestronglyMeasurable]
      simp [h, mkS]
    have h_val (k : ℕ) : ∫ p, h p ∂slice (k + 1) =
        (Real.exp (-μ.real Set.univ) * (μ.real Set.univ) ^ k / (Nat.factorial k : ℝ)) *
          ∫ a, llr μ ν a ∂μ := by
      rw [integral_map (measurable_mkS (k + 1)).aemeasurable hh_meas.aestronglyMeasurable,
        integral_smul_measure, smul_eq_mul]
      dsimp only [Function.comp_def, h, mkS]
      rw [(integrable_sum_pi_succ μ k hint).2, hfac_eq]
    have hpo := (hasSum_one_poissonMeasure (μ Set.univ).toNNReal).tsum_eq
    simp only [ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def] at hpo
    change ∫ p, h p ∂Measure.sum slice = _
    rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add, h0, zero_add]
    simp_rw [h_val, tsum_mul_right, hpo, one_mul]
  have hllr_int : Integrable (llr P_rep Q_rep) P_rep :=
    ((integrable_const _).add hh_int).congr hllr_eq.symm
  calc klDiv μ.finitePoissonLawOf ν.finitePoissonLawOf
      = klDiv (P_rep.map sumDirac) (Q_rep.map sumDirac) := by
          rw [sigmaPoissonRep_map_sumDirac μ hμ0, sigmaPoissonRep_map_sumDirac ν hν0]
    _ ≤ klDiv P_rep Q_rep := klDiv_map_le P_rep Q_rep measurable_sumDirac
    _ = klDiv μ ν := by
        rw [klDiv_of_ac_of_integrable hP_ac hllr_int, klDiv_of_ac_of_integrable hμν hint,
          integral_congr_ae hllr_eq, integral_add (integrable_const _) hh_int, integral_const,
          smul_eq_mul, hh_val]
        simp only [probReal_univ]; congr 1; ring

/-- Exact equality for finite intensity measures:
`klDiv μ.finitePoissonLawOf ν.finitePoissonLawOf = klDiv μ ν`. -/
theorem klDiv_finitePoissonLawOf_eq_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv μ.finitePoissonLawOf ν.finitePoissonLawOf = klDiv μ ν := by
  classical
  by_cases hμ0 : μ = 0
  · subst hμ0
    conv_lhs =>
      rw [show (0 : Measure α) = (0 : ℝ≥0) • ν by simp]; enter [2]; rw [← one_smul ℝ≥0 ν]
    rw [klDiv_finitePoissonLawOf 0 1 ν, zero_mul, one_mul, klDiv_poissonMeasure, klDiv_zero_left]
    by_cases hν0 : (ν Set.univ).toNNReal = 0
    · simp [((ENNReal.toNNReal_eq_zero_iff _).mp hν0).resolve_right (measure_ne_top ν _)]
    · simp [hν0, klFun_zero, ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (measure_ne_top ν _)]
  by_cases hgood : μ ≪ ν ∧ Integrable (llr μ ν) μ
  · refine le_antisymm (klDiv_finitePoissonLawOf_le_of_ac μ ν hμ0 hgood.1 hgood.2) ?_
    rw [← infoDiv_eq_klDiv, ← sfinitePoissonLaw_eq_finitePoissonLawOf μ,
      ← sfinitePoissonLaw_eq_finitePoissonLawOf ν]
    exact infoDiv_le_klDiv_sfinitePoissonLaw μ ν
  · have htop : klDiv μ ν = ⊤ :=
      if hμν : μ ≪ ν then klDiv_of_not_integrable fun hi ↦ hgood ⟨hμν, hi⟩
      else klDiv_of_not_ac hμν
    rw [htop]; refine top_le_iff.mp ?_
    calc ⊤ = infoDiv μ ν := ((infoDiv_eq_klDiv μ ν).trans htop).symm
      _ ≤ klDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν) :=
          infoDiv_le_klDiv_sfinitePoissonLaw μ ν
      _ = klDiv μ.finitePoissonLawOf ν.finitePoissonLawOf := by
          rw [sfinitePoissonLaw_eq_finitePoissonLawOf, sfinitePoissonLaw_eq_finitePoissonLawOf]

private lemma sfinitePoissonLaw_eq_map_sum_restrict {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {A : ℕ → Set α} (hAm : ∀ n, MeasurableSet (A n))
    (hAd : Pairwise (Disjoint on A)) (hAc : ⋃ n, A n = Set.univ) (hAfin : ∀ n, μ (A n) < ⊤) :
    sfinitePoissonLaw μ =
      (Measure.infinitePi fun n : ℕ ↦ (μ.restrict (A n)).finitePoissonLawOf).map Measure.sum := by
  let _ (n : ℕ) : IsFiniteMeasure (μ.restrict (A n)) := isFiniteMeasure_restrict.mpr (hAfin n).ne
  have hsum_μ : Measure.sum (fun n ↦ μ.restrict (A n)) = μ := by
    ext s hs; rw [Measure.sum_apply _ hs]; simp_rw [Measure.restrict_apply hs]
    rw [← measure_iUnion
      (fun i j hij ↦ (hAd hij).mono Set.inter_subset_right Set.inter_subset_right)
      (fun n ↦ hs.inter (hAm n)), ← Set.inter_iUnion, hAc, Set.inter_univ]
  simpa only [Measure.map_id] using Measure.map_eq_of_laplaceFunctional_eq
    (P := sfinitePoissonLaw μ)
    (Q := Measure.infinitePi fun n ↦ (μ.restrict (A n)).finitePoissonLawOf)
    (N := id) (M := Measure.sum) measurable_id.aemeasurable Measure.measurable_sum.aemeasurable
    fun f hf ↦ by
      rw [laplaceFunctional_sfinitePoissonLaw μ hf]
      have hsum :=
        (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).laplaceFunctional_sum_eq_expNeg
          (fun n ↦ measurable_pi_apply n) hf
          (laplaceFunctional_infinitePi_finitePoisson (fun n ↦ μ.restrict (A n)) hf)
      rw [hsum_μ] at hsum; exact hsum.symm

private lemma klDiv_sfinitePoissonLaw_le_of_sigmaFinite {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    klDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν) ≤ infoDiv μ ν := by
  let S : ℕ → Set α := fun n ↦ spanningSets μ n ∩ spanningSets ν n
  have hScov : ⋃ n, S n = Set.univ := by
    ext x; simp only [S, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_univ, iff_true]
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ Set.mem_univ x)
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp ((iUnion_spanningSets ν).symm ▸ Set.mem_univ x)
    exact ⟨max n₁ n₂, monotone_spanningSets μ (le_max_left n₁ n₂) hn₁,
      monotone_spanningSets ν (le_max_right n₁ n₂) hn₂⟩
  let A : ℕ → Set α := disjointed S
  have hAm : ∀ n, MeasurableSet (A n) := MeasurableSet.disjointed fun n ↦
    (measurableSet_spanningSets μ n).inter (measurableSet_spanningSets ν n)
  have hAd : Pairwise (Disjoint on A) := disjoint_disjointed S
  have hAc : ⋃ n, A n = Set.univ := (iUnion_disjointed).trans hScov
  have hμfin : ∀ n, μ (A n) < ⊤ := fun n ↦
    (measure_mono ((disjointed_subset S n).trans Set.inter_subset_left)).trans_lt
      (measure_spanningSets_lt_top μ n)
  have hνfin : ∀ n, ν (A n) < ⊤ := fun n ↦
    (measure_mono ((disjointed_subset S n).trans Set.inter_subset_right)).trans_lt
      (measure_spanningSets_lt_top ν n)
  let _ (n : ℕ) := isFiniteMeasure_restrict.mpr (hμfin n).ne
  let _ (n : ℕ) := isFiniteMeasure_restrict.mpr (hνfin n).ne
  have hsum_le (N : ℕ) : ∑ n ∈ Finset.range N, infoDiv (μ.restrict (A n)) (ν.restrict (A n)) ≤
      infoDiv μ ν := by
    have hadd (M : ℕ) : ∑ n ∈ Finset.range M, infoDiv (μ.restrict (A n)) (ν.restrict (A n)) =
        infoDiv (μ.restrict (⋃ n ∈ Finset.range M, A n))
          (ν.restrict (⋃ n ∈ Finset.range M, A n)) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.range_add_one, Finset.set_biUnion_insert,
          Set.union_comm, ih, infoDiv_eq_add_of_disjoint μ ν
            (Finset.measurableSet_biUnion _ fun i _ ↦ hAm i) (hAm M)
            (disjoint_iUnion₂_left.mpr fun i hi ↦ hAd (Finset.mem_range.mp hi).ne)]
    rw [hadd N]; exact infoDiv_restrict_le μ ν (Finset.measurableSet_biUnion _ fun i _ ↦ hAm i)
  calc klDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν)
      = klDiv ((Measure.infinitePi fun n ↦ (μ.restrict (A n)).finitePoissonLawOf).map Measure.sum)
          ((Measure.infinitePi fun n ↦ (ν.restrict (A n)).finitePoissonLawOf).map
            Measure.sum) := by
          rw [sfinitePoissonLaw_eq_map_sum_restrict μ hAm hAd hAc hμfin,
            sfinitePoissonLaw_eq_map_sum_restrict ν hAm hAd hAc hνfin]
    _ ≤ ∑' n : ℕ, klDiv (μ.restrict (A n)).finitePoissonLawOf
          (ν.restrict (A n)).finitePoissonLawOf :=
          (klDiv_map_le _ _ Measure.measurable_sum).trans (klDiv_infinitePi_le_tsum _ _)
    _ = ∑' n : ℕ, infoDiv (μ.restrict (A n)) (ν.restrict (A n)) := tsum_congr fun n ↦
          (klDiv_finitePoissonLawOf_eq_klDiv _ _).trans (infoDiv_eq_klDiv _ _).symm
    _ ≤ infoDiv μ ν := by
          rw [tsum_eq_iSup_sum]
          exact iSup_le fun s ↦ (Finset.sum_le_sum_of_subset fun n hn ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))).trans
            (hsum_le (s.sup id + 1))

/-- **Theorem 11 (`eq:PoissonInter`, `klDiv` form):** For all `s`-finite measures `μ` and `ν`,
`klDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν) = infoDiv μ ν`. -/
theorem thm11_klDiv_sfinitePoissonLaw {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SFinite μ] [SFinite ν] :
    klDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν) = infoDiv μ ν := by
  refine le_antisymm ?_ (infoDiv_le_klDiv_sfinitePoissonLaw μ ν)
  by_cases hfin : infoDiv μ ν ≠ ⊤
  · obtain ⟨B, hBm, hσμ, hσν, hBc, -⟩ := prop_decomp hfin
    have hP_eq := (sfinitePoissonLaw_congr (Measure.restrict_add_restrict_compl hBm).symm).trans
      (sfinitePoissonLaw_add (μ.restrict B) (μ.restrict Bᶜ))
    have hQ_eq := (sfinitePoissonLaw_congr (Measure.restrict_add_restrict_compl hBm).symm).trans
      (sfinitePoissonLaw_add (ν.restrict B) (ν.restrict Bᶜ))
    have hdiv_B : infoDiv (μ.restrict B) (ν.restrict B) = infoDiv μ ν := by
      rw [infoDiv_eq_add_restrict_compl μ ν hBm, show infoDiv (μ.restrict Bᶜ) (ν.restrict Bᶜ) = 0
        from hBc ▸ infoDiv_self _, add_zero]
    calc klDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν)
        ≤ klDiv ((sfinitePoissonLaw (μ.restrict B)).prod (sfinitePoissonLaw (μ.restrict Bᶜ)))
            ((sfinitePoissonLaw (ν.restrict B)).prod (sfinitePoissonLaw (ν.restrict Bᶜ))) := by
          rw [hP_eq, hQ_eq]; exact klDiv_map_le _ _ measurable_add
      _ = klDiv (sfinitePoissonLaw (μ.restrict B)) (sfinitePoissonLaw (ν.restrict B)) := by
          rw [sfinitePoissonLaw_congr hBc, Measure.klDiv_prod_left, measure_univ, one_mul]
      _ ≤ infoDiv μ ν :=
          (klDiv_sfinitePoissonLaw_le_of_sigmaFinite _ _).trans_eq hdiv_B
  · push Not at hfin; rw [hfin]; exact le_top

/-- **Theorem 11 (`eq:PoissonInter`, `infoDiv` form):** For all `s`-finite measures `μ` and `ν`,
`infoDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν) = infoDiv μ ν`. -/
theorem thm11_infoDiv_sfinitePoissonLaw {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SFinite μ] [SFinite ν] :
    infoDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν) = infoDiv μ ν :=
  (infoDiv_eq_klDiv (sfinitePoissonLaw μ) (sfinitePoissonLaw ν)).trans
    (thm11_klDiv_sfinitePoissonLaw μ ν)

/-- **Theorem 11 (`eq:PoissonInter`, arbitrary Poisson random measures):** For any Poisson
random measures `(P₁, N₁)` and `(P₂, N₂)` with `s`-finite intensities `μ` and `ν`,
`infoDiv (P₁.map N₁) (P₂.map N₂) = infoDiv μ ν`. -/
theorem thm11_infoDiv_isPoissonRandomMeasure {Ω₁ Ω₂ α : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    {P₁ : Measure Ω₁} {N₁ : Ω₁ → Measure α} {P₂ : Measure Ω₂} {N₂ : Ω₂ → Measure α}
    {μ ν : Measure α} [SFinite μ] [SFinite ν]
    (h₁ : IsPoissonRandomMeasure P₁ N₁ μ) (h₂ : IsPoissonRandomMeasure P₂ N₂ ν) :
    infoDiv (P₁.map N₁) (P₂.map N₂) = infoDiv μ ν := by
  rw [isPoissonRandomMeasure_map_eq_sfinitePoissonLaw h₁,
    isPoissonRandomMeasure_map_eq_sfinitePoissonLaw h₂, thm11_infoDiv_sfinitePoissonLaw μ ν]

/-- **Theorem 11 (`eq:PoissonInter`, `klDiv` form for arbitrary Poisson random measures):**
`klDiv (P₁.map N₁) (P₂.map N₂) = infoDiv μ ν`. -/
theorem thm11_klDiv_isPoissonRandomMeasure {Ω₁ Ω₂ α : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    {P₁ : Measure Ω₁} {N₁ : Ω₁ → Measure α} {P₂ : Measure Ω₂} {N₂ : Ω₂ → Measure α}
    {μ ν : Measure α} [SFinite μ] [SFinite ν]
    (h₁ : IsPoissonRandomMeasure P₁ N₁ μ) (h₂ : IsPoissonRandomMeasure P₂ N₂ ν) :
    klDiv (P₁.map N₁) (P₂.map N₂) = infoDiv μ ν := by
  rw [isPoissonRandomMeasure_map_eq_sfinitePoissonLaw h₁,
    isPoissonRandomMeasure_map_eq_sfinitePoissonLaw h₂, thm11_klDiv_sfinitePoissonLaw μ ν]

end Theorem11

end Papers.arxiv_2501_17554
