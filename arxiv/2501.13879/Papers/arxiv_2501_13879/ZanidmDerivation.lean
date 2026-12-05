module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André F. B. Menezes, Andrew C. Parnell,
   Keefe Murphy, "Finite mixture representations of zero-and-$N$-inflated distributions for
   count-compositional data", arXiv:2501.13879 (v2), https://arxiv.org/abs/2501.13879, DOI:
   https://doi.org/10.1016/j.jmva.2025.105492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13879.Defs
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Dirichlet.Basic
import TauCeti.Probability.Distributions.Dirichlet.Measurability
import TauCeti.Probability.Distributions.Gamma.Pi

/-!
# $\mathrm{ZANIDM}$ Marginalization, Finite Mixture, PMF, and Concentration Scaling

This module formalizes the zero-augmented Gamma latent marginalization, reduced-dimension
Dirichlet-multinomial components, the $2^d$-component finite-mixture representation and
closed-form PMF of $\mathrm{ZANIDM}$, the concentration-scaling limit to $\mathrm{ZANIM}$, and
the statement-discrepancy witness at $\mathbf{y} = \mathbf{0}_d$ from `arXiv:2501.13879v2`,
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13879.zeroAugmentedGammaMeasure`,
  `Papers.arxiv_2501_13879.bernoulli_bind_gamma_eq_zeroAugmentedGammaMeasure`,
  `Papers.arxiv_2501_13879.bernoulliLatentMeasure_bind_zanidmLatentLambdaLaw`.
* `Papers.arxiv_2501_13879.zeroExtendCount`,
  `Papers.arxiv_2501_13879.reducedDirichletMultinomialMeasure`.
* `Papers.arxiv_2501_13879.zanidmLatentLambdaLaw_bind_zanidmCountCondLaw`,
  `Papers.arxiv_2501_13879.zanidmLatentLambdaLaw_bind_zanidmCountCondLaw_of_forall_false`,
  `Papers.arxiv_2501_13879.zanidmLatentLambdaLaw_bind_zanidmCountCondLaw_of_exists_true`,
  `Papers.arxiv_2501_13879.isProbabilityMeasure_zanidmMeasure`,
  `Papers.arxiv_2501_13879.zanidmMeasure_eq_finiteMixture`.
* `Papers.arxiv_2501_13879.zanidmMeasure_support_subset`,
  `Papers.arxiv_2501_13879.zanidmMeasure_real_singleton`,
  `Papers.arxiv_2501_13879.zanidmMeasure_real_singleton_of_mem_multinomialSupport`,
  `Papers.arxiv_2501_13879.zanidmPMF_ungated_at_zero_ne_witness`.
* `Papers.arxiv_2501_13879.tendsto_dirichletMultinomial_real_singleton_of_scale`,
  `Papers.arxiv_2501_13879.tendsto_zanidmMeasure_real_singleton_of_scale`.

## Source correspondence & formalization notes

* Zero-augmented Gamma marginalization: Appendix B (`00__main_arXiv.tex` L1278–1295).
* Hierarchical representation: Definition 4
  (`00__main_arXiv.tex` L392–409, including the explicit $\delta_{\mathbf{0}_d}(\cdot)$ branch
  when $z_j = 0 \ \forall j$).
* Finite mixture: Proposition 3 `\label{prop:zanidm_finite_mixture}`,
  `\label{eq:zanidm_finite_mixture}` (`00__main_arXiv.tex` L458–469) and Appendix B (L1335–1391).
* Closed-form PMF & statement discrepancy at $\mathbf{0}_d$: Theorem 2 `\label{theo:zanidm_pmf}`
  (`00__main_arXiv.tex` L411–450); see `Papers/arxiv_2501_13879/README.md`
  (`## Formalization Notes`).
* Concentration-scaling limit: Remark 3 `\label{remark:zanim_zanidm_relationship}`
  (`00__main_arXiv.tex` L477–484).
-/

public section
noncomputable section
namespace Papers.arxiv_2501_13879

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

/-! ### Zero-augmented Gamma marginalization -/

/-- The zero-augmented Gamma law $\zeta_j\delta_0 + (1 - \zeta_j)\mathrm{Gamma}[\alpha_j, 1]$. -/
def zeroAugmentedGammaMeasure (ζ_j : I) (α_j : ℝ) : Measure ℝ :=
  ENNReal.ofReal (ζ_j : ℝ) • Measure.dirac 0 +
    ENNReal.ofReal (1 - (ζ_j : ℝ)) • gammaMeasure α_j 1

theorem zeroAugmentedGammaMeasure_def (ζ_j : I) (α_j : ℝ) :
    zeroAugmentedGammaMeasure ζ_j α_j = ENNReal.ofReal (ζ_j : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (1 - (ζ_j : ℝ)) • gammaMeasure α_j 1 := (rfl)

/-- For $\alpha_j > 0$, `zeroAugmentedGammaMeasure ζ_j α_j` is a probability measure. -/
theorem isProbabilityMeasure_zeroAugmentedGammaMeasure (ζ_j : I) {α_j : ℝ} (hα : 0 < α_j) :
    IsProbabilityMeasure (zeroAugmentedGammaMeasure ζ_j α_j) := by
  rw [isProbabilityMeasure_iff, zeroAugmentedGammaMeasure_def]
  have _ := isProbabilityMeasure_gammaMeasure hα zero_lt_one
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add ζ_j.2.1 (sub_nonneg.mpr ζ_j.2.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Marginalizing $b \sim \mathrm{Bernoulli}[1 - \zeta_j]$ yields `zeroAugmentedGammaMeasure`. -/
theorem bernoulli_bind_gamma_eq_zeroAugmentedGammaMeasure (ζ_j : I) (α_j : ℝ) :
    (bernoulliMeasure true false (unitInterval.symm ζ_j)).bind
      (fun b : Bool ↦ if b then gammaMeasure α_j 1 else Measure.dirac 0) =
      zeroAugmentedGammaMeasure ζ_j α_j := by
  ext s hs
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, bernoulliMeasure_def]
  simp only [lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ Measurable.of_discrete, zeroAugmentedGammaMeasure_def, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ENNReal.smul_def, ↓reduceIte,
    Bool.false_eq_true, unitInterval.symm_symm]
  have h1 : ((unitInterval.toNNReal (unitInterval.symm ζ_j) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (1 - (ζ_j : ℝ)) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr ζ_j.2.2)]; rfl
  have h2 : ((unitInterval.toNNReal ζ_j : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (ζ_j : ℝ) := by
    rw [ENNReal.ofReal_eq_coe_nnreal ζ_j.2.1]; rfl
  rw [h1, h2, add_comm]

private lemma isProbabilityMeasure_zanidmLatentFactor {α_j : ℝ} (hα : 0 < α_j) (b : Bool) :
    IsProbabilityMeasure (if b then gammaMeasure α_j 1 else Measure.dirac 0) := by
  cases b
  · simpa only [Bool.false_eq_true, ↓reduceIte] using
      (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  · simpa only [↓reduceIte] using isProbabilityMeasure_gammaMeasure hα zero_lt_one

private lemma isProbabilityMeasure_zanidmLatentLambdaLaw {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ j, 0 < α j) (z : Fin d → Bool) :
    IsProbabilityMeasure (zanidmLatentLambdaLaw α z) := by
  rw [zanidmLatentLambdaLaw_def]
  have _ := fun j ↦ isProbabilityMeasure_zanidmLatentFactor (hα j) (z j); infer_instance

/-- Marginalizing $\mathbf{z}$ out of `zanidmLatentLambdaLaw α` yields independent ZAG laws. -/
theorem bernoulliLatentMeasure_bind_zanidmLatentLambdaLaw {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ j, 0 < α j) (ζ : Fin d → I) :
    (bernoulliLatentMeasure ζ).bind (zanidmLatentLambdaLaw α) =
      Measure.pi fun j ↦ zeroAugmentedGammaMeasure (ζ j) (α j) := by
  have _ : IsProbabilityMeasure ((bernoulliLatentMeasure ζ).bind (zanidmLatentLambdaLaw α)) :=
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (.of_forall (isProbabilityMeasure_zanidmLatentLambdaLaw hα))
  have _ := fun j ↦ isProbabilityMeasure_zeroAugmentedGammaMeasure (ζ j) (hα j)
  apply Measure.ext_pi; intro s hs
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) Measurable.of_discrete.aemeasurable,
    lintegral_fintype, Measure.pi_pi]
  have hterm (z : Fin d → Bool) :
      zanidmLatentLambdaLaw α z (Set.univ.pi s) * bernoulliLatentMeasure ζ {z} =
        ∏ j : Fin d, ((if z j then gammaMeasure (α j) 1 else Measure.dirac 0) (s j) *
          bernoulliMeasure true false (unitInterval.symm (ζ j)) {z j}) := by
    have _ := fun j ↦ isProbabilityMeasure_zanidmLatentFactor (hα j) (z j)
    rw [zanidmLatentLambdaLaw_def, Measure.pi_pi, bernoulliLatentMeasure_def,
      Measure.pi_singleton, ← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Fintype.prod_sum (fun (j : Fin d) (b : Bool) ↦
    (if b then gammaMeasure (α j) 1 else Measure.dirac 0) (s j) *
      bernoulliMeasure true false (unitInterval.symm (ζ j)) {b})]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← lintegral_fintype, ← Measure.bind_apply (hs j) Measurable.of_discrete.aemeasurable,
    bernoulli_bind_gamma_eq_zeroAugmentedGammaMeasure]

/-! ### Reduced-dimension Dirichlet-multinomial components -/

/-- Zero-extension of a count vector on $\{j : \mathrm{Fin}\,d // j \notin \mathcal{K}\}$. -/
def zeroExtendCount {d : ℕ} (K : Finset (Fin d)) (ySub : {j : Fin d // j ∉ K} → ℕ) :
    Fin d → ℕ := fun j ↦ if hj : j ∉ K then ySub ⟨j, hj⟩ else 0

theorem zeroExtendCount_def {d : ℕ} (K : Finset (Fin d)) (ySub : {j : Fin d // j ∉ K} → ℕ) :
    zeroExtendCount K ySub = fun j ↦ if hj : j ∉ K then ySub ⟨j, hj⟩ else 0 := (rfl)

@[simp] theorem zeroExtendCount_of_mem {d : ℕ} {K : Finset (Fin d)}
    (ySub : {j : Fin d // j ∉ K} → ℕ) {j : Fin d} (hj : j ∈ K) :
    zeroExtendCount K ySub j = 0 := by simp [zeroExtendCount, hj]

@[simp] theorem zeroExtendCount_of_notMem {d : ℕ} {K : Finset (Fin d)}
    (ySub : {j : Fin d // j ∉ K} → ℕ) {j : Fin d} (hj : j ∉ K) :
    zeroExtendCount K ySub j = ySub ⟨j, hj⟩ := by simp [zeroExtendCount, hj]

/-- `zeroExtendCount K` is injective. -/
theorem zeroExtendCount_injective {d : ℕ} (K : Finset (Fin d)) :
    Function.Injective (zeroExtendCount K) := by
  intro y₁ y₂ h; ext ⟨j, hj⟩; simpa [hj] using congrFun h j

@[to_additive]
private lemma prod_compl_subtype_eq {d : ℕ} {M : Type*} [CommMonoid M] (K : Finset (Fin d))
    (g : Fin d → M) : (∏ j : {j : Fin d // j ∉ K}, g j.1) = ∏ j ∈ Kᶜ, g j :=
  Finset.prod_bij (fun j _ ↦ j.1) (fun j _ ↦ Finset.mem_compl.mpr j.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, Finset.mem_compl.mp hj⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Total count preservation under `zeroExtendCount`. -/
theorem sum_zeroExtendCount {d : ℕ} (K : Finset (Fin d)) (ySub : {j : Fin d // j ∉ K} → ℕ) :
    ∑ j : Fin d, zeroExtendCount K ySub j = ∑ j : {j : Fin d // j ∉ K}, ySub j := by
  rw [← Finset.sum_add_sum_compl K,
    Finset.sum_eq_zero (fun j hj ↦ zeroExtendCount_of_mem ySub hj), zero_add,
    ← sum_compl_subtype_eq K (zeroExtendCount K ySub)]
  exact Finset.sum_congr rfl fun j _ ↦ zeroExtendCount_of_notMem ySub j.2

private lemma preimage_zeroExtendCount_singleton {d : ℕ} (K : Finset (Fin d)) (y : Fin d → ℕ) :
    zeroExtendCount K ⁻¹' {y} =
      if ∑ i ∈ K, y i = 0 then {fun j : {j : Fin d // j ∉ K} ↦ y j.1} else ∅ := by
  ext ySub; simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.sum_eq_zero_iff]
  split_ifs with hK
  · simp only [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ funext fun ⟨j, hj⟩ ↦ by simpa [hj] using congrFun hy j, fun hy ↦ ?_⟩
    subst hy; ext j; by_cases hj : j ∉ K <;> simp_all
  · simp only [Set.mem_empty_iff_false, iff_false]
    push Not at hK; obtain ⟨i, hiK, hyi⟩ := hK; intro hy
    have hi := congrFun hy i; rw [zeroExtendCount_of_mem ySub hiK] at hi; exact hyi hi.symm

/-- Reduced-dimension Dirichlet-multinomial law $\mathrm{DM}[N, \bm{\alpha}_0^{\mathcal{K}}]$,
equal to $\delta_{\mathbf{0}_d}$ when $\mathcal{K} = \mathrm{univ}$. -/
def reducedDirichletMultinomialMeasure {d : ℕ} (N : ℕ) (α : Fin d → ℝ)
    (K : Finset (Fin d)) : Measure (Fin d → ℕ) :=
  @dite _ (Nonempty {j : Fin d // j ∉ K}) (Classical.propDecidable _)
    (fun h ↦ @dirichletMultinomialMeasure {j : Fin d // j ∉ K} _ h N (fun j ↦ α j.1) |>.map
      (zeroExtendCount K))
    (fun _ ↦ diracZeroMeasure d)

theorem reducedDirichletMultinomialMeasure_def {d : ℕ} (N : ℕ) (α : Fin d → ℝ)
    (K : Finset (Fin d)) :
    reducedDirichletMultinomialMeasure N α K =
      @dite _ (Nonempty {j : Fin d // j ∉ K}) (Classical.propDecidable _)
        (fun h ↦ @dirichletMultinomialMeasure {j : Fin d // j ∉ K} _ h N (fun j ↦ α j.1) |>.map
          (zeroExtendCount K))
        (fun _ ↦ diracZeroMeasure d) := (rfl)

@[simp] theorem reducedDirichletMultinomialMeasure_univ {d : ℕ} (N : ℕ) (α : Fin d → ℝ) :
    reducedDirichletMultinomialMeasure N α Finset.univ = diracZeroMeasure d := by
  simp [reducedDirichletMultinomialMeasure]

/-- For $\alpha_j > 0$, `reducedDirichletMultinomialMeasure N α K` is a probability measure. -/
theorem isProbabilityMeasure_reducedDirichletMultinomialMeasure {d : ℕ} (N : ℕ)
    {α : Fin d → ℝ} (hα : ∀ j, 0 < α j) (K : Finset (Fin d)) :
    IsProbabilityMeasure (reducedDirichletMultinomialMeasure N α K) := by
  rw [reducedDirichletMultinomialMeasure_def]; split_ifs with h
  · exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      (@isProbabilityMeasure_dirichletMultinomialMeasure _ _ h _ (fun j ↦ hα j.1) N)
  · infer_instance

/-- At $\mathcal{K} = \emptyset$ ($d \neq 0$), `reducedDirichletMultinomialMeasure` recovers
`dirichletMultinomialMeasure N α`. -/
@[simp] theorem reducedDirichletMultinomialMeasure_empty {d : ℕ} [NeZero d] (N : ℕ)
    (α : Fin d → ℝ) :
    reducedDirichletMultinomialMeasure N α ∅ = dirichletMultinomialMeasure N α := by
  have hne : Nonempty {j : Fin d // j ∉ (∅ : Finset (Fin d))} := ⟨⟨0, Finset.notMem_empty 0⟩⟩
  rw [reducedDirichletMultinomialMeasure_def, dite_eq_left_of_eq_true (eq_true hne)]
  by_cases hα : ∀ j, 0 < α j
  · apply Measure.ext_of_singleton; intro y
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
      preimage_zeroExtendCount_singleton]
    simp only [Finset.sum_empty, ↓reduceIte]
    rw [@dirichletMultinomialMeasure_singleton _ _ hne _ (fun j ↦ hα j.1),
      dirichletMultinomialMeasure_singleton hα, sum_compl_subtype_eq ∅ y,
      sum_compl_subtype_eq ∅ α, prod_compl_subtype_eq ∅ (fun i ↦ ((y i).factorial : ℝ)),
      prod_compl_subtype_eq ∅ (fun i ↦ Real.Gamma (α i + (y i : ℝ)) / Real.Gamma (α i))]; simp
  · rw [@dirichletMultinomialMeasure_eq_zero_of_invalid _ _ hne _
      (fun hsub ↦ hα fun j ↦ hsub ⟨j, Finset.notMem_empty j⟩),
      dirichletMultinomialMeasure_eq_zero_of_invalid hα, Measure.map_zero]

/-- At $\mathcal{K} = \{j\}^c$, `reducedDirichletMultinomialMeasure` equals
`singleCategoryMeasure N j`. -/
theorem reducedDirichletMultinomialMeasure_compl_singleton {d : ℕ} (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ k, 0 < α k) (j : Fin d) :
    reducedDirichletMultinomialMeasure N α ({j} : Finset (Fin d))ᶜ =
      singleCategoryMeasure N j := by
  let K : Finset (Fin d) := ({j} : Finset (Fin d))ᶜ
  have hjK : j ∉ K := by simp [K]
  have hne : Nonempty {k : Fin d // k ∉ K} := ⟨⟨j, hjK⟩⟩
  have hsub : Subsingleton {k : Fin d // k ∉ K} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((by simpa [K] using ha : a = j).trans
      (by simpa [K] using hb : b = j).symm)⟩
  rw [reducedDirichletMultinomialMeasure_def, dite_eq_left_of_eq_true (eq_true hne),
    @dirichletMultinomialMeasure_eq_dirac_of_subsingleton _ _ hne hsub _ (fun k ↦ hα k.1) N,
    Measure.map_dirac' Measurable.of_discrete, singleCategoryMeasure_def]
  congr 1; ext k; by_cases hkj : k = j
  · subst hkj; simp
  · rw [zeroExtendCount_of_mem _ (by simp [hkj]), Pi.single_eq_of_ne hkj]

private lemma dm_factorial_to_gamma {ι : Type*} [Fintype ι] (N : ℕ) (a : ι → ℝ) (k : ι → ℕ) :
    ((N.factorial : ℝ) / ∏ i : ι, ((k i).factorial : ℝ)) *
      (Real.Gamma (∑ i : ι, a i) / Real.Gamma ((∑ i : ι, a i) + (N : ℝ)) *
        ∏ i : ι, (Real.Gamma (a i + (k i : ℝ)) / Real.Gamma (a i))) =
    (Real.Gamma (∑ i : ι, a i) * Real.Gamma ((N : ℝ) + 1) /
        Real.Gamma ((N : ℝ) + ∑ i : ι, a i)) *
      ∏ i : ι, (Real.Gamma ((k i : ℝ) + a i) /
        (Real.Gamma (a i) * Real.Gamma ((k i : ℝ) + 1))) := by
  rw [← Real.Gamma_nat_eq_factorial N,
    Finset.prod_congr rfl fun i _ ↦ (Real.Gamma_nat_eq_factorial (k i)).symm,
    show (∏ i : ι, Real.Gamma ((k i : ℝ) + a i) /
        (Real.Gamma (a i) * Real.Gamma ((k i : ℝ) + 1))) =
      (∏ i : ι, Real.Gamma (a i + (k i : ℝ)) / Real.Gamma (a i)) /
        ∏ i : ι, Real.Gamma ((k i : ℝ) + 1) by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [div_div, add_comm],
    add_comm (N : ℝ) (∑ i : ι, a i)]; ring

/-- Singleton mass of `reducedDirichletMultinomialMeasure N α K` for
$\mathcal{K} \neq \mathrm{univ}$. -/
theorem reducedDirichletMultinomialMeasure_real_singleton {d : ℕ} (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ j, 0 < α j) {K : Finset (Fin d)} (hK : K ≠ Finset.univ) (y : Fin d → ℕ) :
    (reducedDirichletMultinomialMeasure N α K).real {y} =
      if ∑ j, y j = N then
        (if ∑ i ∈ K, y i = 0 then 1 else 0) *
          (Real.Gamma (alphaSubsetSum α K) * Real.Gamma ((N : ℝ) + 1) /
              Real.Gamma ((N : ℝ) + alphaSubsetSum α K)) *
            ∏ j ∈ Kᶜ, (Real.Gamma ((y j : ℝ) + α j) /
              (Real.Gamma (α j) * Real.Gamma ((y j : ℝ) + 1)))
      else 0 := by
  have hne : Nonempty {j : Fin d // j ∉ K} := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hK (Finset.eq_univ_iff_forall.mpr fun j ↦ by by_contra hj; exact hemp.false ⟨j, hj⟩)
  rw [reducedDirichletMultinomialMeasure_def, dite_eq_left_of_eq_true (eq_true hne),
    measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    preimage_zeroExtendCount_singleton]
  by_cases hsumK : ∑ i ∈ K, y i = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsumK h), ← measureReal_def,
      @dirichletMultinomialMeasure_real_singleton _ _ hne _ (fun j ↦ hα j.1),
      show (∑ i : {j : Fin d // j ∉ K}, y i.1) = ∑ j : Fin d, y j by
        rw [sum_compl_subtype_eq K y, ← Finset.sum_add_sum_compl K, hsumK, zero_add]]
    split_ifs with hyN
    · rw [dm_factorial_to_gamma, sum_compl_subtype_eq K α, ← alphaSubsetSum_def,
        prod_compl_subtype_eq K (fun j ↦ Real.Gamma ((y j : ℝ) + α j) /
          (Real.Gamma (α j) * Real.Gamma ((y j : ℝ) + 1))), one_mul]
    · rfl
  · simp [hsumK]

/-! ### Conditional intensity marginalization and finite-mixture representation -/

private def zeroExtendReal {d : ℕ} (K : Finset (Fin d)) (x : {j : Fin d // j ∉ K} → ℝ) :
    Fin d → ℝ := fun j ↦ if hj : j ∉ K then x ⟨j, hj⟩ else 0

private lemma measurable_zeroExtendReal {d : ℕ} (K : Finset (Fin d)) :
    Measurable (zeroExtendReal K) := by
  rw [measurable_pi_iff]; intro j; by_cases hj : j ∉ K
  · simpa [zeroExtendReal, hj] using measurable_pi_apply (⟨j, hj⟩ : {k : Fin d // k ∉ K})
  · rw [show (fun x ↦ zeroExtendReal K x j) = fun _ ↦ (0 : ℝ) from
      funext fun _ ↦ by simp [zeroExtendReal, hj]]; exact measurable_const

private lemma zanidmLatentLambdaLaw_eq_map_zeroExtendReal {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ j, 0 < α j) (z : Fin d → Bool) :
    zanidmLatentLambdaLaw α z =
      (Measure.pi fun j : {k : Fin d // k ∉ Finset.univ.filter (fun k ↦ z k = false)} ↦
        gammaMeasure (α j.1) 1).map
        (zeroExtendReal (Finset.univ.filter fun k ↦ z k = false)) := by
  let K : Finset (Fin d) := Finset.univ.filter fun k ↦ z k = false
  have _ := isProbabilityMeasure_zanidmLatentLambdaLaw hα z
  have _ : ∀ j : {k : Fin d // k ∉ K}, IsProbabilityMeasure (gammaMeasure (α j.1) 1) :=
    fun j ↦ isProbabilityMeasure_gammaMeasure (hα j.1) zero_lt_one
  apply Measure.ext_pi; intro s hs
  have _ := fun j ↦ isProbabilityMeasure_zanidmLatentFactor (hα j) (z j)
  rw [zanidmLatentLambdaLaw_def, Measure.pi_pi,
    Measure.map_apply (measurable_zeroExtendReal K) (MeasurableSet.univ_pi hs)]
  by_cases h0 : ∀ i ∈ K, (0 : ℝ) ∈ s i
  · have hpre : zeroExtendReal K ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j : {k : Fin d // k ∉ K} ↦ s j.1) := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      refine ⟨fun hx ⟨j, hj⟩ ↦ by simpa [zeroExtendReal, hj] using hx j, fun hx i ↦ ?_⟩
      by_cases hi : i ∉ K
      · simpa [zeroExtendReal, hi] using hx ⟨i, hi⟩
      · push Not at hi; simpa [zeroExtendReal, hi] using h0 i hi
    rw [hpre, Measure.pi_pi, ← Finset.prod_mul_prod_compl K, Finset.prod_eq_one (fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
      simp [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (h0 i hi)]),
      one_mul, prod_compl_subtype_eq K (fun j ↦ gammaMeasure (α j) 1 (s j))]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [show z j = true by simpa [K] using Finset.mem_compl.mp hj,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · push Not at h0; obtain ⟨i₀, hi₀K, hi₀s⟩ := h0
    have hpre : zeroExtendReal K ⁻¹' Set.univ.pi s = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_empty_iff_false, iff_false]
      exact fun hx ↦ hi₀s (by simpa [zeroExtendReal, hi₀K] using hx i₀)
    rw [hpre, measure_empty]; refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [(Finset.mem_filter.mp hi₀K).2]
    simp [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀s]

private lemma multinomialMeasure_map_zeroExtendCount_real {d : ℕ} (N : ℕ)
    (K : Finset (Fin d))
    (q : StdSimplex ℝ≥0 {j : Fin d // j ∉ K}) (p : StdSimplex ℝ≥0 (Fin d))
    (hpq : ∀ j : Fin d, (p.weights j : ℝ) =
      if hj : j ∉ K then (q.weights ⟨j, hj⟩ : ℝ) else 0) (y : Fin d → ℕ) :
    ((multinomialMeasure N q).map (zeroExtendCount K)).real {y} =
      (multinomialMeasure N p).real {y} := by
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    preimage_zeroExtendCount_singleton]
  by_cases hsumK : ∑ i ∈ K, y i = 0
  · have hy0 : ∀ i ∈ K, y i = 0 := Finset.sum_eq_zero_iff.mp hsumK
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsumK h), ← measureReal_def,
      multinomialMeasure_real_singleton, multinomialMeasure_real_singleton,
      show (∑ j : {j : Fin d // j ∉ K}, y j.1) = ∑ j : Fin d, y j by
        rw [sum_compl_subtype_eq K y, ← Finset.sum_add_sum_compl K, hsumK, zero_add]]
    split_ifs with hyN
    · rw [show (∏ j : Fin d, ((y j).factorial : ℝ)) =
          ∏ j : {j : Fin d // j ∉ K}, ((y j.1).factorial : ℝ) by
        rw [← Finset.prod_mul_prod_compl K, Finset.prod_eq_one (fun i hi ↦ by simp [hy0 i hi]),
          one_mul, prod_compl_subtype_eq K (fun j ↦ ((y j).factorial : ℝ))],
        show (∏ j : Fin d, (p.weights j : ℝ) ^ y j) =
          ∏ j : {j : Fin d // j ∉ K}, (q.weights j : ℝ) ^ y j.1 by
        rw [← Finset.prod_mul_prod_compl K, Finset.prod_eq_one (fun i hi ↦ by simp [hy0 i hi]),
          one_mul, ← prod_compl_subtype_eq K (fun j ↦ (p.weights j : ℝ) ^ y j)]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [hpq j.1, j.2]]
    · rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsumK), measure_empty, ENNReal.toReal_zero,
      multinomialMeasure_real_singleton]; symm; split_ifs with hyN
    · obtain ⟨i, hiK, hyi⟩ : ∃ i ∈ K, y i ≠ 0 := by
        by_contra hall; push Not at hall; exact hsumK (Finset.sum_eq_zero hall)
      have hprod0 : (∏ j : Fin d, (p.weights j : ℝ) ^ y j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hpq i, hiK, zero_pow hyi])
      rw [hprod0, mul_zero]
    · rfl

private lemma multinomialMeasure_map_zeroExtendCount {d : ℕ} (N : ℕ) (K : Finset (Fin d))
    (q : StdSimplex ℝ≥0 {j : Fin d // j ∉ K})
    (p : StdSimplex ℝ≥0 (Fin d)) (hpq : ∀ j : Fin d,
      (p.weights j : ℝ) = if hj : j ∉ K then (q.weights ⟨j, hj⟩ : ℝ) else 0) :
    (multinomialMeasure N q).map (zeroExtendCount K) = multinomialMeasure N p := by
  have _ : IsProbabilityMeasure ((multinomialMeasure N q).map (zeroExtendCount K)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      (isProbabilityMeasure_multinomialMeasure N q)
  have _ := isProbabilityMeasure_multinomialMeasure N p
  apply Measure.ext_of_singleton; intro y
  rw [← ofReal_measureReal (μ := (multinomialMeasure N q).map (zeroExtendCount K)),
    ← ofReal_measureReal (μ := multinomialMeasure N p),
    multinomialMeasure_map_zeroExtendCount_real N K q p hpq y]

private def mkStdSimplex {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1) :
    StdSimplex ℝ≥0 ι where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := _root_.zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa [Finsupp.equivFunOnFinite_symm_apply_apply] using hw

private lemma extendWeights_apply_of_sum_eq_one {ι : Type*} [Fintype ι]
    (q₀ : StdSimplex ℝ≥0 ι) {w : ι → ℝ≥0} (hw : ∑ i, w i = 1) (i : ι) :
    (q₀.extendWeights w).weights i = w i :=
  congrFun (StdSimplex.weights_extendWeights_of_mem_range q₀
    ⟨mkStdSimplex w hw, by ext j; simp [mkStdSimplex]⟩) i

/-- Marginalizing $\bm{\lambda} \mid \mathbf{z}$ out of `zanidmCountCondLaw N` yields
`reducedDirichletMultinomialMeasure` on $\{k : z_k = \mathrm{false}\}$. -/
theorem zanidmLatentLambdaLaw_bind_zanidmCountCondLaw {d : ℕ} (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ j, 0 < α j) (z : Fin d → Bool) :
    (zanidmLatentLambdaLaw α z).bind (zanidmCountCondLaw N) =
      reducedDirichletMultinomialMeasure N α (Finset.univ.filter fun k ↦ z k = false) := by
  let K : Finset (Fin d) := Finset.univ.filter fun k ↦ z k = false
  by_cases hall : ∀ j : Fin d, z j = false
  · have hK : K = Finset.univ := by ext j; simp [K, hall j]
    have hsub : Subsingleton ({k : Fin d // k ∉ K} → ℝ) :=
      ⟨fun _ _ ↦ funext fun ⟨k, hk⟩ ↦ absurd (hK ▸ Finset.mem_univ k) hk⟩
    have _ : ∀ j : {k : Fin d // k ∉ K}, IsProbabilityMeasure (gammaMeasure (α j.1) 1) :=
      fun j ↦ isProbabilityMeasure_gammaMeasure (hα j.1) zero_lt_one
    have hdirac : (Measure.pi fun j : {k : Fin d // k ∉ K} ↦ gammaMeasure (α j.1) 1) =
        Measure.dirac 0 := by
      ext s _; rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · rw [Subsingleton.eq_univ_of_nonempty ⟨x, hx⟩]; simp
    rw [zanidmLatentLambdaLaw_eq_map_zeroExtendReal hα z, hdirac,
      Measure.map_dirac' (measurable_zeroExtendReal K),
      show zeroExtendReal K 0 = 0 by ext j; simp [zeroExtendReal, hK],
      Measure.dirac_bind (measurable_zanidmCountCondLaw N), zanidmCountCondLaw_def,
      show (Finset.univ.filter fun k ↦ z k = false) = Finset.univ from hK,
      reducedDirichletMultinomialMeasure_univ]; simp
  · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
    have hj₀K : j₀ ∉ K := by simp [K, hj₀]
    have hne : Nonempty {j : Fin d // j ∉ K} := ⟨⟨j₀, hj₀K⟩⟩
    let S := {j : Fin d // j ∉ K}
    let pSub : EuclideanSpace ℝ S → StdSimplex ℝ≥0 S := fun u ↦
      (StdSimplex.single ⟨j₀, hj₀K⟩ : StdSimplex ℝ≥0 S).extendWeights
        (fun j : S ↦ (u j).toNNReal)
    have hg_meas : Measurable (fun u : EuclideanSpace ℝ S ↦ multinomialMeasure N (pSub u)) :=
      measurable_multinomialMeasure.comp
        (measurable_const.prodMk ((StdSimplex.measurable_extendWeights _).comp (by fun_prop)))
    let fSub : (S → ℝ) → Measure (S → ℕ) := fun x ↦
      multinomialMeasure N (pSub (dirichletNormalize x))
    have hae : (fun x : S → ℝ ↦ zanidmCountCondLaw N (zeroExtendReal K x)) =ᵐ[
        Measure.pi fun j : S ↦ gammaMeasure (α j.1) 1]
        fun x : S → ℝ ↦ (fSub x).map (zeroExtendCount K) := by
      filter_upwards [ae_pos_pi_gammaMeasure (fun j : S ↦ α j.1) (fun _ ↦ (1 : ℝ))] with x hx
      have hx_nn_pos : 0 < (zeroExtendReal K x j₀).toNNReal := by
        simpa [zeroExtendReal, hj₀K] using hx ⟨j₀, hj₀K⟩
      have hsum_ne : ∑ k : Fin d, (zeroExtendReal K x k).toNNReal ≠ 0 :=
        (Finset.sum_pos' (fun _ _ ↦ _root_.zero_le) ⟨j₀, Finset.mem_univ j₀, hx_nn_pos⟩).ne'
      have hsumS_pos : 0 < ∑ j : S, x j := Finset.sum_pos (fun j _ ↦ hx j) Finset.univ_nonempty
      have hsum_eq : ((∑ k : Fin d, (zeroExtendReal K x k).toNNReal : ℝ≥0) : ℝ) =
          ∑ j : S, x j := by
        push_cast; rw [← Finset.sum_add_sum_compl K,
          Finset.sum_eq_zero (fun k hk ↦ by simp [zeroExtendReal, hk]), zero_add,
          ← sum_compl_subtype_eq K (fun k ↦ ((zeroExtendReal K x k).toNNReal : ℝ))]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp [zeroExtendReal, j.2, Real.coe_toNNReal _ (hx j).le]
      let u := dirichletNormalize x
      have hsum_u : ∑ j : S, (u j).toNNReal = 1 := by
        rw [← NNReal.coe_inj]; push_cast
        rw [Finset.sum_congr rfl fun j _ ↦ Real.coe_toNNReal _ (by
          rw [dirichletNormalize_apply]; exact div_nonneg (hx j).le hsumS_pos.le)]
        exact sum_dirichletNormalize hsumS_pos.ne'
      rw [zanidmCountCondLaw_def]; split_ifs with h
      · exact absurd h hsum_ne
      symm; refine multinomialMeasure_map_zeroExtendCount N K (pSub u) _ fun j ↦ ?_
      rw [extendWeights_apply_of_sum_eq_one _ (by rw [← Finset.sum_div, div_self hsum_ne]) j]
      simp only [NNReal.coe_div, hsum_eq]; by_cases hj : j ∉ K
      · have hpSub_j : (pSub u).weights ⟨j, hj⟩ = (u ⟨j, hj⟩).toNNReal :=
          extendWeights_apply_of_sum_eq_one _ hsum_u ⟨j, hj⟩
        simp only [hj, hpSub_j, show zeroExtendReal K x j = x ⟨j, hj⟩ by
          simp [zeroExtendReal, hj], Real.coe_toNNReal _ (hx ⟨j, hj⟩).le, u,
          dirichletNormalize_apply]
        exact (Real.coe_toNNReal _ (div_nonneg (hx ⟨j, hj⟩).le hsumS_pos.le)).symm
      · simp [zeroExtendReal, hj]
    rw [zanidmLatentLambdaLaw_eq_map_zeroExtendReal hα z,
      Measure.bind_map (measurable_zeroExtendReal K).aemeasurable
        (measurable_zanidmCountCondLaw N).aemeasurable, Measure.bind_congr_right hae,
      ← Measure.map_bind (f := fSub) (hg_meas.comp measurable_dirichletNormalize).aemeasurable
        Measurable.of_discrete.aemeasurable,
      ← Measure.bind_map measurable_dirichletNormalize.aemeasurable hg_meas.aemeasurable,
      ← @dirichletMeasure_of_pos S _ hne _ (fun j : S ↦ hα j.1),
      ← @dirichletMultinomialMeasure_eq_bind S _ hne _ N pSub
        (ae_extendWeights_dirichletMeasure (a := fun j : S ↦ α j.1) _),
      reducedDirichletMultinomialMeasure_def, dite_eq_left_of_eq_true (eq_true hne)]

/-- In the all-inactive branch `∀ j, z j = false` of
`\label{def:zanidm_stochastic_representation}`, marginalizing $\bm{\lambda} \mid \mathbf{z}$ out
of `zanidmCountCondLaw N` yields the point-mass measure $\delta_{\mathbf{0}_d}$. -/
theorem zanidmLatentLambdaLaw_bind_zanidmCountCondLaw_of_forall_false {d : ℕ} (N : ℕ)
    {α : Fin d → ℝ} (hα : ∀ j, 0 < α j) {z : Fin d → Bool} (hz : ∀ j, z j = false) :
    (zanidmLatentLambdaLaw α z).bind (zanidmCountCondLaw N) = diracZeroMeasure d := by
  rw [zanidmLatentLambdaLaw_bind_zanidmCountCondLaw N hα z,
    show (Finset.univ.filter fun k : Fin d ↦ z k = false) = Finset.univ by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hz k,
    reducedDirichletMultinomialMeasure_univ]

/-- In the active branch `z j₀ = true` of `\label{def:zanidm_stochastic_representation}`,
marginalizing $\bm{\lambda} \mid \mathbf{z}$ out of `zanidmCountCondLaw N` yields the
reduced-dimension Dirichlet-multinomial law on the active categories
`{j : Fin d // j ∉ {k | z k = false}}`, zero-extended back to `Fin d → ℕ`. -/
theorem zanidmLatentLambdaLaw_bind_zanidmCountCondLaw_of_exists_true {d : ℕ} (N : ℕ)
    {α : Fin d → ℝ} (hα : ∀ j, 0 < α j) {z : Fin d → Bool} {j₀ : Fin d}
    (hj₀ : z j₀ = true) :
    let K : Finset (Fin d) := Finset.univ.filter fun k ↦ z k = false
    (zanidmLatentLambdaLaw α z).bind (zanidmCountCondLaw N) =
      (@dirichletMultinomialMeasure {j : Fin d // j ∉ K} _
        ⟨⟨j₀, fun hm ↦ Bool.noConfusion (hj₀.symm.trans (Finset.mem_filter.mp hm).2)⟩⟩ N
        (fun j ↦ α j.1)).map (zeroExtendCount K) := by
  intro K
  have hne : Nonempty {j : Fin d // j ∉ K} :=
    ⟨⟨j₀, fun hm ↦ Bool.noConfusion (hj₀.symm.trans (Finset.mem_filter.mp hm).2)⟩⟩
  rw [zanidmLatentLambdaLaw_bind_zanidmCountCondLaw N hα z, reducedDirichletMultinomialMeasure_def,
    dite_eq_left_of_eq_true (eq_true hne)]

private lemma bernoulliLatentMeasure_singleton_eq_subsetWeight {d : ℕ} (ζ : Fin d → I)
    (z : Fin d → Bool) :
    bernoulliLatentMeasure ζ {z} =
      ENNReal.ofReal (subsetWeight (zetaReal ζ) (Finset.univ.filter fun k ↦ z k = false)) := by
  let S : Finset (Fin d) := Finset.univ.filter fun k ↦ z k = false
  rw [bernoulliLatentMeasure_def, Measure.pi_singleton, subsetWeight_def,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ ↦ (zetaReal_mem_Icc ζ k).1),
    ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ (zetaReal_mem_Icc ζ k).1),
    ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ sub_nonneg.mpr (zetaReal_mem_Icc ζ k).2),
    ← Finset.prod_mul_prod_compl S]
  congr 1
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp hk).2, bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) (by simp), unitInterval.symm_symm,
      zetaReal_apply, ENNReal.ofReal_eq_coe_nnreal (ζ k).2.1]; rfl
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [show z k = true by simpa [S] using Finset.mem_compl.mp hk,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
        (by simp) (by simp), zetaReal_apply,
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (ζ k).2.2)]; rfl

/-- Expansion of `zanidmMeasure` over all $2^d$ zero-inflated subsets
$S \subseteq \mathrm{Fin}\,d$. -/
theorem zanidmMeasure_eq_sum_subsets {d : ℕ} (N : ℕ) {α : Fin d → ℝ} (hα : ∀ j, 0 < α j)
    (ζ : Fin d → I) :
    zanidmMeasure N α ζ = ∑ S : Finset (Fin d),
      ENNReal.ofReal (subsetWeight (zetaReal ζ) S) • reducedDirichletMultinomialMeasure N α S := by
  rw [zanidmMeasure_def, Measure.bind_bind Measurable.of_discrete.aemeasurable
    (measurable_zanidmCountCondLaw N).aemeasurable]
  simp_rw [zanidmLatentLambdaLaw_bind_zanidmCountCondLaw N hα]; ext A hA
  rw [Measure.bind_apply hA Measurable.of_discrete.aemeasurable, lintegral_fintype]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [bernoulliLatentMeasure_singleton_eq_subsetWeight, mul_comm]
  refine Finset.sum_bij (fun z _ ↦ Finset.univ.filter fun k ↦ z k = false)
    (fun _ _ ↦ Finset.mem_univ _) (fun z₁ _ z₂ _ h ↦ ?_)
    (fun S _ ↦ ⟨fun k ↦ decide (k ∉ S), Finset.mem_univ _, by ext k; simp⟩) (fun _ _ ↦ rfl)
  ext k; have hk := Finset.ext_iff.mp h k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  cases h1 : z₁ k <;> cases h2 : z₂ k <;> simp_all

/-- For $\alpha_j > 0$, `zanidmMeasure N α ζ` is a probability measure on `Fin d → ℕ`. -/
theorem isProbabilityMeasure_zanidmMeasure {d : ℕ} (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ j, 0 < α j) (ζ : Fin d → I) :
    IsProbabilityMeasure (zanidmMeasure N α ζ) := by
  rw [isProbabilityMeasure_iff, zanidmMeasure_eq_sum_subsets N hα ζ]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hprob (S : Finset (Fin d)) :
      reducedDirichletMultinomialMeasure N α S Set.univ = 1 := by
    have _ := isProbabilityMeasure_reducedDirichletMultinomialMeasure N hα S; exact measure_univ
  simp_rw [hprob, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ subsetWeight_nonneg (zetaReal_mem_Icc ζ) S),
    sum_subsetWeight_univ, ENNReal.ofReal_one]

private lemma sum_univ_subsets_eq {d : ℕ} (hd : 2 ≤ d) {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin d) → M) :
    (∑ S : Finset (Fin d), F S) = F Finset.univ + (∑ j : Fin d, F ({j} : Finset (Fin d))ᶜ) +
      F ∅ + ∑ K ∈ zeroInflationSubsets d, F K := by
  let rest := (Finset.univ.image fun j : Fin d ↦ ({j} : Finset (Fin d))ᶜ) ∪
    zeroInflationSubsets d
  have hcard (j : Fin d) : ({j} : Finset (Fin d))ᶜ.card + 1 = d := by
    have h := Finset.card_add_card_compl ({j} : Finset (Fin d))
    rw [Finset.card_singleton, Fintype.card_fin] at h; omega
  have hinj : Function.Injective (fun j : Fin d ↦ ({j} : Finset (Fin d))ᶜ) :=
    fun _ _ hij ↦ Finset.singleton_injective (by simpa using compl_inj_iff.mp hij)
  have hdisj : Disjoint (Finset.univ.image fun j : Fin d ↦ ({j} : Finset (Fin d))ᶜ)
      (zeroInflationSubsets d) := Finset.disjoint_left.mpr fun K h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
    have := (mem_zeroInflationSubsets_iff.mp h2).2; have := hcard j; omega
  have huniv : (Finset.univ : Finset (Fin d)) ∉ rest := by
    simp only [rest, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      mem_zeroInflationSubsets_iff, Finset.card_univ, Fintype.card_fin]
    rintro (⟨j, h⟩ | ⟨_, h2⟩)
    · have := hcard j; rw [h, Finset.card_univ, Fintype.card_fin] at this; omega
    · omega
  have hemp : (∅ : Finset (Fin d)) ∉ insert Finset.univ rest := by
    simp only [rest, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, mem_zeroInflationSubsets_iff, Finset.card_empty]
    rintro (h | ⟨j, h⟩ | ⟨h1, _⟩)
    · have hc := congrArg Finset.card h; simp at hc; omega
    · have := hcard j; rw [h, Finset.card_empty] at this; omega
    · omega
  have hpart : (Finset.univ : Finset (Finset (Fin d))) =
      insert ∅ (insert Finset.univ rest) := by
    symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      ← card_zeroInflationSubsets_add hd, Finset.card_insert_of_notMem hemp,
      Finset.card_insert_of_notMem huniv, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
  change ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))), F S = _
  rw [hpart, Finset.sum_insert hemp, Finset.sum_insert huniv, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]; abel

/-- Finite-mixture decomposition of $\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ into
$2^d$ components. -/
theorem zanidmMeasure_eq_finiteMixture {d : ℕ} [NeZero d] (hd : 2 ≤ d) (N : ℕ)
    {α : Fin d → ℝ} (hα : ∀ j, 0 < α j) (ζ : Fin d → I) :
    zanidmMeasure N α ζ =
      ENNReal.ofReal (etaAllZero (zetaReal ζ)) • diracZeroMeasure d +
      (∑ j : Fin d,
        ENNReal.ofReal (etaSingleActive (zetaReal ζ) j) • singleCategoryMeasure N j) +
      ENNReal.ofReal (etaAllActive (zetaReal ζ)) • dirichletMultinomialMeasure N α +
      ∑ K ∈ zeroInflationSubsets d,
        ENNReal.ofReal (etaSubset (zetaReal ζ) K) •
          reducedDirichletMultinomialMeasure N α K := by
  rw [zanidmMeasure_eq_sum_subsets N hα ζ, sum_univ_subsets_eq hd]
  simp only [subsetWeight_univ, reducedDirichletMultinomialMeasure_univ,
    subsetWeight_compl_singleton, reducedDirichletMultinomialMeasure_compl_singleton N hα,
    subsetWeight_empty, reducedDirichletMultinomialMeasure_empty]
  congr 1; refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [etaSubset_def, subsetWeight_def]

/-! ### Support concentration, closed-form PMF, and source-discrepancy witness -/

private lemma measure_compl_extendedMultinomialSupport_eq_zero_of_reduced {d : ℕ} (N : ℕ)
    {α : Fin d → ℝ} (hα : ∀ j, 0 < α j) (K : Finset (Fin d)) :
    reducedDirichletMultinomialMeasure N α K (extendedMultinomialSupport d N)ᶜ = 0 := by
  rw [reducedDirichletMultinomialMeasure_def]; split_ifs with hne
  · rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun ySub hySub ↦ ?_
    have hsum_ne : ∑ j : {j : Fin d // j ∉ K}, ySub j ≠ N := fun hsum_eq ↦ hySub <|
      multinomialSupport_subset_extendedMultinomialSupport d N <| by
        rw [mem_multinomialSupport_iff, sum_zeroExtendCount]; exact hsum_eq
    rw [@dirichletMultinomialMeasure_singleton _ _ hne _ (fun j ↦ hα j.1)]; simp [hsum_ne]
  · rw [diracZeroMeasure_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp

/-- The support of `zanidmMeasure N α ζ` is concentrated on $\bm{\Omega}_{d,N}^0$. -/
theorem zanidmMeasure_support_subset {d : ℕ} (hd : 2 ≤ d) (N : ℕ) {α : Fin d → ℝ}
    (hα : ∀ j, 0 < α j) (ζ : Fin d → I) :
    zanidmMeasure N α ζ (extendedMultinomialSupport d N)ᶜ = 0 := by
  have _ : NeZero d := ⟨by omega⟩
  rw [zanidmMeasure_eq_finiteMixture hd N hα ζ]
  simp only [FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, ← reducedDirichletMultinomialMeasure_univ N α,
    ← reducedDirichletMultinomialMeasure_compl_singleton N hα,
    ← reducedDirichletMultinomialMeasure_empty N α,
    measure_compl_extendedMultinomialSupport_eq_zero_of_reduced N hα, mul_zero,
    Finset.sum_const_zero, add_zero]

private lemma measureReal_finset_sum {X κ : Type*} [MeasurableSpace X] (s : Finset κ)
    (w : κ → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) (μ : κ → Measure X)
    (hprob : ∀ k ∈ s, IsProbabilityMeasure (μ k)) (A : Set X) :
    (∑ k ∈ s, ENNReal.ofReal (w k) • μ k).real A = ∑ k ∈ s, w k * (μ k).real A := by
  simp only [measureReal_def, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have _ := hprob k hk; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw k hk)]
  · intro k hk; have _ := hprob k hk
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (μ k) A)

private lemma singleCategoryMeasure_real_singleton_eq_ite {d : ℕ} (N : ℕ) (j : Fin d)
    (y : Fin d → ℕ) :
    (singleCategoryMeasure N j).real {y} =
      if ∑ m, y m = N then (if ∑ k ∈ Finset.univ.erase j, y k = 0 then 1 else 0) else 0 := by
  rw [singleCategoryMeasure_real_singleton]; by_cases hy : y = Pi.single j N
  · subst hy; simp
  · simp only [hy, ↓reduceIte]; symm; split_ifs with hsum herase
    · exfalso; apply hy
      have hk0 : ∀ k ∈ Finset.univ.erase j, y k = 0 := Finset.sum_eq_zero_iff.mp herase
      have hyj : y j = N := by
        have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)
        rwa [herase, add_zero, hsum] at hsplit
      ext k; by_cases hkj : k = j
      · subst hkj; simp [hyj]
      · simp [hk0 k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩), hkj]
    · rfl
    · rfl

/-- Closed-form PMF of $\mathrm{ZANIDM}_d[N, \bm{\alpha}, \bm{\zeta}]$ across $\mathbb{N}^d$ with
explicit $\sum_{j=1}^d y_j = N$ simplex gating (holds for all $N \in \mathbb{N}$). -/
theorem zanidmMeasure_real_singleton {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    {α : Fin d → ℝ} (hα : ∀ j, 0 < α j) (ζ : Fin d → I) (y : Fin d → ℕ) :
    (zanidmMeasure N α ζ).real {y} =
      (if ∑ j, y j = N then
        etaAllActive (zetaReal ζ) *
          ((Real.Gamma (alphaSum α) * Real.Gamma ((N : ℝ) + 1) /
              Real.Gamma ((N : ℝ) + alphaSum α)) *
            ∏ j : Fin d, (Real.Gamma ((y j : ℝ) + α j) /
              (Real.Gamma (α j) * Real.Gamma ((y j : ℝ) + 1)))) +
        (∑ j : Fin d, etaSingleActive (zetaReal ζ) j *
          (if ∑ k ∈ Finset.univ.erase j, y k = 0 then 1 else 0)) +
        (∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
          ((if ∑ i ∈ K, y i = 0 then 1 else 0) *
            (Real.Gamma (alphaSubsetSum α K) * Real.Gamma ((N : ℝ) + 1) /
                Real.Gamma ((N : ℝ) + alphaSubsetSum α K)) *
              ∏ j ∈ Kᶜ, (Real.Gamma ((y j : ℝ) + α j) /
                (Real.Gamma (α j) * Real.Gamma ((y j : ℝ) + 1)))))
      else 0) +
      etaAllZero (zetaReal ζ) * ∏ j : Fin d, (if y j = 0 then 1 else 0) := by
  have _ : NeZero d := ⟨by omega⟩
  rw [zanidmMeasure_eq_sum_subsets N hα ζ, measureReal_finset_sum Finset.univ _
    (fun S _ ↦ subsetWeight_nonneg (zetaReal_mem_Icc ζ) S) _
    (fun S _ ↦ isProbabilityMeasure_reducedDirichletMultinomialMeasure N hα S),
    sum_univ_subsets_eq hd]
  simp only [subsetWeight_univ, reducedDirichletMultinomialMeasure_univ,
    subsetWeight_compl_singleton, reducedDirichletMultinomialMeasure_compl_singleton N hα,
    subsetWeight_empty, reducedDirichletMultinomialMeasure_empty,
    singleCategoryMeasure_real_singleton_eq_ite, dirichletMultinomialMeasure_real_singleton hα]
  have hred_eq : (∑ K ∈ zeroInflationSubsets d,
      subsetWeight (zetaReal ζ) K * (reducedDirichletMultinomialMeasure N α K).real {y}) =
      ∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
        (if ∑ j, y j = N then (if ∑ i ∈ K, y i = 0 then 1 else 0) *
          (Real.Gamma (alphaSubsetSum α K) * Real.Gamma ((N : ℝ) + 1) /
            Real.Gamma ((N : ℝ) + alphaSubsetSum α K)) *
          ∏ j ∈ Kᶜ, (Real.Gamma ((y j : ℝ) + α j) /
            (Real.Gamma (α j) * Real.Gamma ((y j : ℝ) + 1))) else 0) :=
    Finset.sum_congr rfl fun K hK ↦ by
      rw [etaSubset_def, subsetWeight_def,
        reducedDirichletMultinomialMeasure_real_singleton N hα
          (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2]
  have hzero_term :
      (diracZeroMeasure d).real {y} = ∏ j : Fin d, (if y j = 0 then (1 : ℝ) else 0) := by
    rw [diracZeroMeasure_real_singleton]
    by_cases hy0 : y = 0
    · subst hy0; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy0)]
      obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
        by_contra hall; push Not at hall; exact hy0 (funext hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
  rw [hred_eq, hzero_term]
  by_cases hyN : ∑ j, y j = N
  · simp only [hyN, ↓reduceIte]
    rw [dm_factorial_to_gamma, ← alphaSum_def α]
    ring
  · simp only [hyN, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

/-- Specialization of the $\mathrm{ZANIDM}$ PMF to $\mathbf{y} \in \bm{\Omega}_{d,N}$. -/
theorem zanidmMeasure_real_singleton_of_mem_multinomialSupport {d : ℕ} (hd : 2 ≤ d)
    (N : ℕ) {α : Fin d → ℝ} (hα : ∀ j, 0 < α j) (ζ : Fin d → I)
    {y : Fin d → ℕ} (hy : y ∈ multinomialSupport d N) :
    (zanidmMeasure N α ζ).real {y} =
      etaAllActive (zetaReal ζ) *
        ((Real.Gamma (alphaSum α) * Real.Gamma ((N : ℝ) + 1) /
            Real.Gamma ((N : ℝ) + alphaSum α)) *
          ∏ j : Fin d, (Real.Gamma ((y j : ℝ) + α j) /
            (Real.Gamma (α j) * Real.Gamma ((y j : ℝ) + 1)))) +
      (∑ j : Fin d, etaSingleActive (zetaReal ζ) j *
        (if ∑ k ∈ Finset.univ.erase j, y k = 0 then 1 else 0)) +
      (∑ K ∈ zeroInflationSubsets d, etaSubset (zetaReal ζ) K *
        ((if ∑ i ∈ K, y i = 0 then 1 else 0) *
          (Real.Gamma (alphaSubsetSum α K) * Real.Gamma ((N : ℝ) + 1) /
              Real.Gamma ((N : ℝ) + alphaSubsetSum α K)) *
            ∏ j ∈ Kᶜ, (Real.Gamma ((y j : ℝ) + α j) /
              (Real.Gamma (α j) * Real.Gamma ((y j : ℝ) + 1))))) +
      etaAllZero (zetaReal ζ) * ∏ j : Fin d, (if y j = 0 then 1 else 0) := by
  rw [zanidmMeasure_real_singleton hd N hα ζ y, mem_multinomialSupport_iff.mp hy,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Counterexample witness at $d = 2$, $N = 1$, $\bm{\alpha} = (1, 1)$,
$\bm{\zeta} = (1/2, 1/2)$, and $\mathbf{y} = \mathbf{0}_2 \in \bm{\Omega}_{2,1}^0$: the
un-gated PMF sum equals $7/8 > 1/4$. -/
theorem zanidmPMF_ungated_at_zero_ne_witness :
    let α : Fin 2 → ℝ := fun _ ↦ 1
    let ζ : Fin 2 → I := fun _ ↦ ⟨1 / 2, by norm_num⟩
    let y : Fin 2 → ℕ := 0
    y ∈ extendedMultinomialSupport 2 1 ∧
      (∀ j : Fin 2, 0 < α j) ∧ (∀ j : Fin 2, 0 < (ζ j : ℝ) ∧ (ζ j : ℝ) < 1) ∧
      (zanidmMeasure 1 α ζ).real {y} = 1 / 4 ∧
      (zanidmMeasure 1 α ζ).real {y} <
        etaAllActive (zetaReal ζ) *
          ((Real.Gamma (alphaSum α) * Real.Gamma ((1 : ℝ) + 1) /
              Real.Gamma ((1 : ℝ) + alphaSum α)) *
            ∏ j : Fin 2, (Real.Gamma ((y j : ℝ) + α j) /
              (Real.Gamma (α j) * Real.Gamma ((y j : ℝ) + 1)))) +
        (∑ j : Fin 2, etaSingleActive (zetaReal ζ) j *
          (if ∑ k ∈ Finset.univ.erase j, y k = 0 then 1 else 0)) +
        (∑ K ∈ zeroInflationSubsets 2, etaSubset (zetaReal ζ) K *
          ((if ∑ i ∈ K, y i = 0 then 1 else 0) *
            (Real.Gamma (alphaSubsetSum α K) * Real.Gamma ((1 : ℝ) + 1) /
                Real.Gamma ((1 : ℝ) + alphaSubsetSum α K)) *
              ∏ j ∈ Kᶜ, (Real.Gamma ((y j : ℝ) + α j) /
                (Real.Gamma (α j) * Real.Gamma ((y j : ℝ) + 1))))) +
        etaAllZero (zetaReal ζ) * ∏ j : Fin 2, (if y j = 0 then 1 else 0) := by
  intro α ζ y
  have hα : ∀ j : Fin 2, 0 < α j := fun _ ↦ zero_lt_one
  have hζ : ∀ j : Fin 2, 0 < (ζ j : ℝ) ∧ (ζ j : ℝ) < 1 := fun _ ↦ by
    change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1; norm_num
  have htrue : (zanidmMeasure 1 α ζ).real {y} = 1 / 4 := by
    rw [zanidmMeasure_real_singleton (by decide : 2 ≤ 2) 1 hα ζ y]
    simp only [y, Pi.zero_apply, Finset.sum_const_zero, zero_ne_one, ↓reduceIte, zero_add,
      mul_one, Finset.prod_const_one, etaAllZero_def, Fin.prod_univ_two, zetaReal_apply, ζ]
    norm_num
  refine ⟨zero_mem_extendedMultinomialSupport 2 1, hα, hζ, htrue, ?_⟩
  rw [htrue, zeroInflationSubsets_eq_empty_of_le_two (le_refl 2)]
  have hg3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  simp only [show alphaSum α = 2 by simp [alphaSum_def, α], Finset.sum_empty, add_zero, y,
    Pi.zero_apply, Nat.cast_zero, zero_add, Finset.sum_const_zero, ↓reduceIte, mul_one,
    Finset.prod_const_one, etaAllActive_def, etaSingleActive_def, etaAllZero_def,
    Fin.prod_univ_two, Fin.sum_univ_two, zetaReal_apply]
  rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    show Finset.univ.erase (1 : Fin 2) = {0} by decide]
  simp only [Finset.prod_singleton, α, ζ, Real.Gamma_one]; norm_num [Real.Gamma_two, hg3]

/-! ### Concentration-scaling limit from $\mathrm{ZANIDM}$ to $\mathrm{ZANIM}$ -/

private lemma tendsto_finset_prod_real {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
    (g : κ → ℝ) (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun c ↦ ∏ i ∈ s, f i c) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_real {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
    (g : κ → ℝ) (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun c ↦ ∑ i ∈ s, f i c) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma gamma_add_nat_div_gamma_scale {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (M : ℕ) :
    Real.Gamma (c * a + (M : ℝ)) / Real.Gamma (c * a) =
      c ^ M * ∏ m ∈ Finset.range M, (a + (m : ℝ) / c) := by
  have hca : 0 < c * a := mul_pos hc ha
  have hfac : ∀ m ∈ Finset.range M, c * a + (m : ℝ) = c * (a + (m : ℝ) / c) :=
    fun m _ ↦ by field_simp [hc.ne']
  rw [← Real.prod_range_add_mul_Gamma hca M,
    mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hca).ne', Finset.prod_congr rfl hfac,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

private lemma tendsto_prod_range_add_div (a : ℝ) (M : ℕ) :
    Tendsto (fun c : ℝ ↦ ∏ m ∈ Finset.range M, (a + (m : ℝ) / c)) atTop (𝓝 (a ^ M)) := by
  have hprod := tendsto_finset_prod_real (Finset.range M) (fun m c ↦ a + (m : ℝ) / c)
    (fun _ ↦ a) fun m _ ↦ by
      simpa using (tendsto_const_nhds (x := a)).add
        ((tendsto_const_nhds (x := (m : ℝ))).div_atTop tendsto_id)
  rwa [Finset.prod_const, Finset.card_range] at hprod

/-- As $c \to \infty$, the Dirichlet-multinomial singleton mass converges to the multinomial
singleton mass. -/
theorem tendsto_dirichletMultinomial_real_singleton_of_scale {ι : Type*} [Fintype ι]
    [Nonempty ι] (N : ℕ) (p : StdSimplex ℝ≥0 ι) (hp : ∀ i, 0 < p.weights i) (k : ι → ℕ) :
    Tendsto (fun c : ℝ ↦ (dirichletMultinomialMeasure N
      (fun i ↦ c * (p.weights i : ℝ))).real {k}) atTop (𝓝 ((multinomialMeasure N p).real {k})) := by
  rw [multinomialMeasure_real_singleton]
  have hp_real : ∀ i : ι, 0 < (p.weights i : ℝ) := fun i ↦ NNReal.coe_pos.mpr (hp i)
  have hp_sum : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  by_cases hk : ∑ i, k i = N
  · simp only [hk, ↓reduceIte]
    have hev : (fun c : ℝ ↦
        (dirichletMultinomialMeasure N (fun i ↦ c * (p.weights i : ℝ))).real {k}) =ᶠ[atTop]
      fun c : ℝ ↦ ((N.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
        ((∏ i : ι, ∏ m ∈ Finset.range (k i), ((p.weights i : ℝ) + (m : ℝ) / c)) /
          (∏ m ∈ Finset.range N, (1 + (m : ℝ) / c))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      rw [dirichletMultinomialMeasure_real_singleton (fun i ↦ mul_pos hc (hp_real i)) N k,
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      congr 1
      rw [show (∑ i : ι, c * (p.weights i : ℝ)) = c by rw [← Finset.mul_sum, hp_sum, mul_one]]
      have hden := gamma_add_nat_div_gamma_scale hc zero_lt_one N; simp only [mul_one] at hden
      have hnum : (∏ i : ι, Real.Gamma (c * (p.weights i : ℝ) + (k i : ℝ)) /
            Real.Gamma (c * (p.weights i : ℝ))) =
          c ^ N * ∏ i : ι, ∏ m ∈ Finset.range (k i), ((p.weights i : ℝ) + (m : ℝ) / c) := by
        rw [Finset.prod_congr rfl fun i _ ↦ gamma_add_nat_div_gamma_scale hc (hp_real i) (k i),
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
      rw [← inv_div (Real.Gamma (c + (N : ℝ))) (Real.Gamma c), hden, hnum]
      field_simp [pow_ne_zero N hc.ne']
    refine Tendsto.congr' hev.symm (Tendsto.const_mul _ ?_)
    have hnum_lim := tendsto_finset_prod_real Finset.univ _ _ fun i _ ↦
      tendsto_prod_range_add_div (p.weights i : ℝ) (k i)
    have hden_lim : Tendsto (fun c : ℝ ↦ ∏ m ∈ Finset.range N, (1 + (m : ℝ) / c))
        atTop (𝓝 (1 : ℝ)) := by simpa using tendsto_prod_range_add_div 1 N
    have hdiv := hnum_lim.div hden_lim one_ne_zero; rwa [div_one] at hdiv
  · simp only [hk, ↓reduceIte]
    have hev : (fun c : ℝ ↦ (dirichletMultinomialMeasure N
        (fun i ↦ c * (p.weights i : ℝ))).real {k}) =ᶠ[atTop] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      rw [dirichletMultinomialMeasure_real_singleton (fun i ↦ mul_pos hc (hp_real i)) N k,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    exact tendsto_const_nhds.congr' hev.symm

private lemma tendsto_reducedDM_real_singleton_of_scale {d : ℕ} (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ j, 0 < θ.weights j)
    {K : Finset (Fin d)} (hK : K ≠ Finset.univ) (y : Fin d → ℕ) :
    Tendsto (fun c : ℝ ↦ (reducedDirichletMultinomialMeasure N
      (fun j ↦ c * (θ.weights j : ℝ)) K).real {y})
      atTop (𝓝 ((zanimSubsetComponent N θ K).real {y})) := by
  have hne : Nonempty {j : Fin d // j ∉ K} := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hK (Finset.eq_univ_iff_forall.mpr fun j ↦ by by_contra hj; exact hemp.false ⟨j, hj⟩)
  have hpos : 0 < ∑ j ∈ Kᶜ, θ.weights j := sum_compl_weights_pos_of_ne_univ θ hθ hK
  rw [zanimSubsetComponent_def, dite_eq_left_of_eq_true (eq_true hpos)]
  let S := {j : Fin d // j ∉ K}
  let wS : S → ℝ≥0 := fun j ↦ θ.weights j.1 / ∑ m ∈ Kᶜ, θ.weights m
  let pSub : StdSimplex ℝ≥0 S := mkStdSimplex wS (by
    rw [← Finset.sum_div, sum_compl_subtype_eq K θ.weights, div_self hpos.ne'])
  have hpSub_pos : ∀ j : S, 0 < pSub.weights j := fun j ↦ by
    simpa [pSub, mkStdSimplex, wS] using div_pos (hθ j.1) hpos
  have hpq : ∀ j : Fin d, ((reducedSimplexOfPos θ K hpos).weights j : ℝ) =
      if hj : j ∉ K then (pSub.weights ⟨j, hj⟩ : ℝ) else 0 := fun j ↦ by
    rw [reducedSimplexOfPos_weights_apply, reducedThetaZero_def]; by_cases hj : j ∉ K
    · simp [hj, reducedTheta_def, one_sub_sum_weights_eq_sum_compl, pSub, mkStdSimplex,
        Finsupp.equivFunOnFinite_symm_apply_apply, wS, NNReal.coe_div, NNReal.coe_sum]
    · push Not at hj; simp [hj]
  rw [← multinomialMeasure_map_zeroExtendCount_real N K pSub
    (reducedSimplexOfPos θ K hpos) hpq y]
  simp only [reducedDirichletMultinomialMeasure_def, dite_eq_left_of_eq_true (eq_true hne),
    measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    preimage_zeroExtendCount_singleton]
  by_cases hsumK : ∑ i ∈ K, y i = 0
  · simp only [hsumK, ↓reduceIte, ← measureReal_def]
    let m : ℝ := ((∑ j ∈ Kᶜ, θ.weights j : ℝ≥0) : ℝ)
    have hm_pos : 0 < m := NNReal.coe_pos.mpr hpos
    have hscale_eq (c : ℝ) (j : S) :
        c * (θ.weights j.1 : ℝ) = (c * m) * (pSub.weights j : ℝ) := by
      simp only [pSub, mkStdSimplex, Finsupp.equivFunOnFinite_symm_apply_apply, wS,
        NNReal.coe_div, m]; field_simp [hm_pos.ne']
    simp_rw [hscale_eq]
    exact (@tendsto_dirichletMultinomial_real_singleton_of_scale S _ hne N pSub hpSub_pos
      (fun j : S ↦ y j.1)).comp (tendsto_id.atTop_mul_const hm_pos)
  · simp [hsumK]

/-- Concentration-scaling limit: as $c \to \infty$ with $\theta_j > 0$, the singleton mass of
$\mathrm{ZANIDM}_d[N, c\bm{\theta}, \bm{\zeta}]$ converges to that of
$\mathrm{ZANIM}_d[N, \bm{\theta}, \bm{\zeta}]$. -/
theorem tendsto_zanidmMeasure_real_singleton_of_scale {d : ℕ} (hd : 2 ≤ d) (N : ℕ)
    (θ : StdSimplex ℝ≥0 (Fin d)) (hθ : ∀ j, 0 < θ.weights j) (ζ : Fin d → I)
    (y : Fin d → ℕ) :
    Tendsto (fun c : ℝ ↦ (zanidmMeasure N (fun j ↦ c * (θ.weights j : ℝ)) ζ).real {y})
      atTop (𝓝 ((zanimMeasure N θ ζ).real {y})) := by
  have hempty_ne_univ : (∅ : Finset (Fin d)) ≠ Finset.univ := by
    intro h; have hc := congrArg Finset.card h; simp at hc; omega
  let g (c : ℝ) (S : Finset (Fin d)) : ℝ := subsetWeight (zetaReal ζ) S *
    (reducedDirichletMultinomialMeasure N (fun j ↦ c * (θ.weights j : ℝ)) S).real {y}
  rw [zanimMeasure_def, measureReal_finset_sum Finset.univ _
    (fun S _ ↦ subsetWeight_nonneg (zetaReal_mem_Icc ζ) S) _
    (fun S _ ↦ isProbabilityMeasure_zanimSubsetComponent N θ S), sum_univ_subsets_eq hd]
  have hev : (fun c : ℝ ↦
      (zanidmMeasure N (fun j ↦ c * (θ.weights j : ℝ)) ζ).real {y}) =ᶠ[atTop]
      fun c : ℝ ↦ g c Finset.univ + (∑ j : Fin d, g c ({j} : Finset (Fin d))ᶜ) + g c ∅ +
        ∑ K ∈ zeroInflationSubsets d, g c K := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    have hcθ : ∀ j : Fin d, 0 < c * (θ.weights j : ℝ) :=
      fun j ↦ mul_pos hc (NNReal.coe_pos.mpr (hθ j))
    rw [zanidmMeasure_eq_sum_subsets N hcθ ζ, measureReal_finset_sum Finset.univ _
      (fun S _ ↦ subsetWeight_nonneg (zetaReal_mem_Icc ζ) S) _
      (fun S _ ↦ isProbabilityMeasure_reducedDirichletMultinomialMeasure N hcθ S),
      sum_univ_subsets_eq hd]
  refine Tendsto.congr' hev.symm ?_
  simp only [g, reducedDirichletMultinomialMeasure_univ, zanimSubsetComponent_univ]
  refine ((tendsto_const_nhds.add ?_).add ?_).add ?_
  · refine tendsto_finset_sum_real (Finset.univ : Finset (Fin d)) _ _ fun j _ ↦ ?_
    have hj_ne : ({j} : Finset (Fin d))ᶜ ≠ Finset.univ := by
      intro h; have hj : j ∈ ({j} : Finset (Fin d))ᶜ := h ▸ Finset.mem_univ j; simp at hj
    exact (tendsto_reducedDM_real_singleton_of_scale N θ hθ hj_ne y).const_mul _
  · exact (tendsto_reducedDM_real_singleton_of_scale N θ hθ hempty_ne_univ y).const_mul _
  · refine tendsto_finset_sum_real (zeroInflationSubsets d) _ _ fun K hK ↦ ?_
    exact (tendsto_reducedDM_real_singleton_of_scale N θ hθ
      (nonempty_and_ne_univ_of_mem_zeroInflationSubsets hK).2 y).const_mul _

end Papers.arxiv_2501_13879
