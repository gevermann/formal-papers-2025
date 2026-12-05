module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, J. T. Alcalá, C.
   Sangüesa, "Random positive linear operators and their applications to nonparametric
   statistics", arXiv:2508.13931 (v1), https://arxiv.org/abs/2508.13931, DOI:
   https://doi.org/10.1007/s11749-025-00984-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13931.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Deterministic and Random Positive Linear Operators (`arXiv:2508.13931v1`, Section 2)

Section 2 of José A. Adell, J. T. Alcalá, and C. Sangüesa,
*"Random positive linear operators and their applications to nonparametric statistics"*,
`arXiv:2508.13931v1` (*Test* 34, 981–1011, 2025), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2508_13931`:

* **Canonical product space independence**: marginal law
  preservation, exact product preimage factorization, and `IndepFun` on
  $(\Omega \times \widetilde{\Omega}, P \otimes \widetilde{P})$.
* **Deterministic random-argument positive linear operators**:
  `randomArgOperator` and pointwise convergence $L_m(f; x) \to f(x)$ under weak convergence
  $\widetilde{Z}_m(x) \xrightarrow{\mathcal{L}} x$.
* **Example 1 — Bernstein polynomials via the uniform empirical process**: exact identity
  $\widetilde{\mathbb{E}} f(\widetilde{S}_m(x) / m) = B_m(f; x)$ for i.i.d. $\mathrm{Uniform}[0, 1]$
  variables and arbitrary $f : \mathbb{R} \to \mathbb{R}$.
* **Example 2 — Weierstrass-type operators, Rodrigues' formula, Hermite derivatives, and Wiener
  expansion**: `weierstrassTypeOperator`,
  `weierstrassOperator`, Rodrigues' formula for `TauCeti.hermiteℝ`, $C^k$ derivative commutation,
  the Hermite derivative identity $W_m^{(k)}(f; x) = h_m^{-k} \widetilde{\mathbb{E}}[f(x + h_m
  \widetilde{W}) H_k(\widetilde{W})]$, and the $L^2(\gamma)$ Wiener–Hermite series expansion.
* **Random positive linear operators, quantile coupling, kernel CDF, and monotonicity**:
  bias–variance decompositions for operators and derivatives, quantile equality
  in law for empirical CDFs and random Bernstein polynomials on $C([0, 1], \mathbb{R})$, the random
  Weierstrass kernel CDF estimator identity, and pathwise monotonicity preservation.

## Main declarations

* `Papers.arxiv_2508_13931.prod_preimage_inter_eq_prod_mul`,
  `Papers.arxiv_2508_13931.indepFun_fst_snd_prod`
* `Papers.arxiv_2508_13931.randomArgOperator`,
  `Papers.arxiv_2508_13931.tendsto_integral_continuousMap_of_tendsto_dirac`
* `Papers.arxiv_2508_13931.uniformEmpiricalSum`,
  `Papers.arxiv_2508_13931.integral_uniformEmpiricalSum_eq_bernsteinPosLinearMap`
* `Papers.arxiv_2508_13931.weierstrassTypeOperator`,
  `Papers.arxiv_2508_13931.weierstrassOperator`,
  `Papers.arxiv_2508_13931.rodrigues_hermite`,
  `Papers.arxiv_2508_13931.iteratedDeriv_weierstrassTypeOperator_eq_hermite`,
  `Papers.arxiv_2508_13931.hasSum_weierstrassTypeOperator_hermite_of_abs_lt`
* `Papers.arxiv_2508_13931.empiricalBernstein_sub_eq_add_bernsteinPosLinearMap`,
  `Papers.arxiv_2508_13931.empiricalBernsteinDeriv_sub_eq_add_bernsteinDerivMap`,
  `Papers.arxiv_2508_13931.map_empiricalCdfOfFintype_eq_map_uniform`,
  `Papers.arxiv_2508_13931.map_empiricalBernstein_eq_map_uniform`,
  `Papers.arxiv_2508_13931.integral_empiricalCdfOfFintype_sub_mul_eq`,
  `Papers.arxiv_2508_13931.monotone_empiricalBernstein`,
  `Papers.arxiv_2508_13931.empiricalBernsteinDeriv_one_nonneg`

## Source correspondence

* `randlindArxiv.tex`:
  `\label{sedete}`, `\label{ranwei}`.

## Formalization Notes

None in this module (note a harmless intermediate sign typo `- \int (\mu(\theta) - \mu(x))` on
line 194 of `randlindArxiv.tex` preceding equation `(\ref{decomp})`, whose final right-hand side
`L_m(Y_n - \mu; x) + L_m(\mu; x) - \mu(x)` is exact).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2508_13931

/-! ### 1. Canonical Product Space Independence -/

section ProductIndependence

variable {Ω Ωtilde E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωtilde]

/-- Marginal law preservation on $(\Omega \times \widetilde{\Omega}, P \otimes \widetilde{P})$ for
the first-coordinate lift $Y_1(\omega, \widetilde{\omega}) = Y(\omega)$ under standard Lean
axioms. -/
theorem map_fst_comp_prod [MeasurableSpace E] (P : Measure Ω) (Ptilde : Measure Ωtilde)
    [IsProbabilityMeasure Ptilde] {Y : Ω → E} (hY : Measurable Y) :
    (P.prod Ptilde).map (fun p : Ω × Ωtilde ↦ Y p.1) = P.map Y := by
  rw [show (fun p : Ω × Ωtilde ↦ Y p.1) = Y ∘ Prod.fst from rfl,
    ← Measure.map_map hY measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- Marginal law preservation on $(\Omega \times \widetilde{\Omega}, P \otimes \widetilde{P})$ for
the second-coordinate lift $\widetilde{Z}_1(\omega, \widetilde{\omega}) =
\widetilde{Z}(\widetilde{\omega})$ under standard Lean axioms. -/
theorem map_snd_comp_prod [MeasurableSpace F] (P : Measure Ω) (Ptilde : Measure Ωtilde)
    [IsProbabilityMeasure P] [SFinite Ptilde] {Ztilde : Ωtilde → F} (hZ : Measurable Ztilde) :
    (P.prod Ptilde).map (fun p : Ω × Ωtilde ↦ Ztilde p.2) = Ptilde.map Ztilde := by
  rw [show (fun p : Ω × Ωtilde ↦ Ztilde p.2) = Ztilde ∘ Prod.snd from rfl,
    ← Measure.map_map hZ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

/-- Exact product preimage factorization $(P \otimes \widetilde{P})(Y_1^{-1}(A) \cap
\widetilde{Z}_1^{-1}(B)) = P(Y^{-1}(A)) \widetilde{P}(\widetilde{Z}^{-1}(B))$ under standard Lean
axioms (`\label{indpro}`, equation (2)). -/
theorem prod_preimage_inter_eq_mul (P : Measure Ω) (Ptilde : Measure Ωtilde)
    [SFinite Ptilde] (Y : Ω → E) (Ztilde : Ωtilde → F) (A : Set E) (B : Set F) :
    (P.prod Ptilde) (((fun p : Ω × Ωtilde ↦ Y p.1) ⁻¹' A) ∩
      ((fun p : Ω × Ωtilde ↦ Ztilde p.2) ⁻¹' B)) =
      P (Y ⁻¹' A) * Ptilde (Ztilde ⁻¹' B) := by
  have hrect : ((fun p : Ω × Ωtilde ↦ Y p.1) ⁻¹' A) ∩
      ((fun p : Ω × Ωtilde ↦ Ztilde p.2) ⁻¹' B) = (Y ⁻¹' A) ×ˢ (Ztilde ⁻¹' B) := rfl
  rw [hrect, Measure.prod_prod]

/-- Product-measure marginal factorization $(P \otimes \widetilde{P})(Y_1^{-1}(A) \cap
\widetilde{Z}_1^{-1}(B)) = (P \otimes \widetilde{P})(Y_1^{-1}(A)) \cdot
(P \otimes \widetilde{P})(\widetilde{Z}_1^{-1}(B))$ under standard Lean axioms. -/
theorem prod_preimage_inter_eq_prod_mul (P : Measure Ω) (Ptilde : Measure Ωtilde)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Ptilde]
    (Y : Ω → E) (Ztilde : Ωtilde → F) (A : Set E) (B : Set F) :
    (P.prod Ptilde) (((fun p : Ω × Ωtilde ↦ Y p.1) ⁻¹' A) ∩
      ((fun p : Ω × Ωtilde ↦ Ztilde p.2) ⁻¹' B)) =
      (P.prod Ptilde) ((fun p : Ω × Ωtilde ↦ Y p.1) ⁻¹' A) *
        (P.prod Ptilde) ((fun p : Ω × Ωtilde ↦ Ztilde p.2) ⁻¹' B) := by
  have hfst : (fun p : Ω × Ωtilde ↦ Y p.1) ⁻¹' A = (Y ⁻¹' A) ×ˢ Set.univ := by
    ext ⟨ω, ω'⟩; simp
  have hsnd : (fun p : Ω × Ωtilde ↦ Ztilde p.2) ⁻¹' B = Set.univ ×ˢ (Ztilde ⁻¹' B) := by
    ext ⟨ω, ω'⟩; simp
  rw [prod_preimage_inter_eq_mul, hfst, hsnd, Measure.prod_prod, Measure.prod_prod]
  simp

/-- Stochastic independence $Y_1 \perp\!\!\!\perp \widetilde{Z}_1$ under the product probability
measure $P \otimes \widetilde{P}$ under standard Lean axioms. -/
theorem indepFun_fst_snd_prod [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) (Ptilde : Measure Ωtilde)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Ptilde]
    (Y : Ω → E) (Ztilde : Ωtilde → F) :
    IndepFun (fun p : Ω × Ωtilde ↦ Y p.1) (fun p : Ω × Ωtilde ↦ Ztilde p.2)
      (P.prod Ptilde) := by
  rw [IndepFun_iff]
  rintro _ _ ⟨A, _, rfl⟩ ⟨B, _, rfl⟩
  exact prod_preimage_inter_eq_prod_mul P Ptilde Y Ztilde A B

end ProductIndependence

/-! ### 2. Deterministic Random-Argument Operator -/

section DeterministicOperator

/-- Deterministic positive linear operator $L(f; x) = \int_X f(\theta)\,d\nu_x(\theta)$ associated
with a family of laws $\nu : X \to \mathrm{Measure}\,X$. -/
noncomputable def randomArgOperator {X : Type*} [MeasurableSpace X]
    (ν : X → Measure X) (f : X → ℝ) (x : X) : ℝ :=
  ∫ θ, f θ ∂(ν x)

/-- Explicit unfolding of `randomArgOperator`. -/
lemma randomArgOperator_def {X : Type*} [MeasurableSpace X]
    (ν : X → Measure X) (f : X → ℝ) (x : X) :
    randomArgOperator ν f x = ∫ θ, f θ ∂(ν x) := by rfl

@[simp, grind =]
theorem randomArgOperator_apply {X : Type*} [MeasurableSpace X]
    (ν : X → Measure X) (f : X → ℝ) (x : X) :
    randomArgOperator ν f x = ∫ θ, f θ ∂(ν x) := by rfl

/-- Expectation-to-distribution identity $\widetilde{\mathbb{E}} f(\widetilde{Z}(x)) =
\int_X f(\theta)\,d(\widetilde{P}_{\widetilde{Z}(x)})(\theta)$ under standard Lean axioms
(`\label{dflino}`, equation (4)). -/
theorem integral_comp_eq_randomArgOperator {X Ωtilde : Type*} [MeasurableSpace X]
    [MeasurableSpace Ωtilde] (Ptilde : Measure Ωtilde) (Z : X → Ωtilde → X)
    (hZ : ∀ x, Measurable (Z x)) {f : X → ℝ} (x : X)
    (hf : AEStronglyMeasurable f (Ptilde.map (Z x))) :
    ∫ ω, f (Z x ω) ∂Ptilde = randomArgOperator (fun y ↦ Ptilde.map (Z y)) f x := by
  rw [randomArgOperator_apply, integral_map (hZ x).aemeasurable hf]

/-- Pointwise convergence $\int_X f(\theta)\,d\nu_{m, x}(\theta) \to f(x)$ as $m \to \infty$ for
every bounded continuous function $f : X \to_b \mathbb{R}$ whenever $\nu_{m, x} \to \delta_x$
weakly (`\label{convez}`, Continuous Mapping Theorem under standard Lean
axioms). -/
theorem tendsto_integral_of_tendsto_dirac {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : ℕ → X → ProbabilityMeasure X) {x : X}
    (hconv : Filter.Tendsto (fun m ↦ ν m x) Filter.atTop
      (𝓝 ((Measure.dirac x).toProbabilityMeasure)))
    (f : X →ᵇ ℝ) :
    Filter.Tendsto (fun m ↦ ∫ θ, f θ ∂(ν m x : Measure X)) Filter.atTop (𝓝 (f x)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) f
  have hdirac : ∫ θ, f θ ∂((Measure.dirac x).toProbabilityMeasure : Measure X) = f x :=
    integral_dirac' (⇑f) x f.continuous.stronglyMeasurable
  rwa [hdirac] at h

/-- Compact-domain specialization of `tendsto_integral_of_tendsto_dirac`: on a compact space $X$,
$\int_X f(\theta)\,d\nu_{m, x}(\theta) \to f(x)$ for every $f \in C(X, \mathbb{R})$ under standard
Lean axioms. -/
theorem tendsto_integral_continuousMap_of_tendsto_dirac {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : ℕ → X → ProbabilityMeasure X) {x : X}
    (hconv : Filter.Tendsto (fun m ↦ ν m x) Filter.atTop
      (𝓝 ((Measure.dirac x).toProbabilityMeasure)))
    (f : C(X, ℝ)) :
    Filter.Tendsto (fun m ↦ ∫ θ, f θ ∂(ν m x : Measure X)) Filter.atTop (𝓝 (f x)) :=
  tendsto_integral_of_tendsto_dirac ν hconv (BoundedContinuousFunction.mkOfCompact f)

end DeterministicOperator

/-! ### 3. Example 1 — Bernstein Polynomials via Uniform Empirical Process -/

section Example1Bernstein

/-- Unnormalized uniform empirical count $S_\kappa(x) = \sum_{j \in \kappa}
\mathbf{1}_{[0, x]}(u_j)$ on $[0, 1]$ (`\label{empin}`, eq. (5), and `\label{empiri}`, eq. (8)). -/
noncomputable def uniformEmpiricalSum {κ : Type*} [Fintype κ] (u : κ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : κ, (Set.Icc (0 : ℝ) x).indicator (1 : ℝ → ℝ) (u j)

/-- Explicit unfolding of `uniformEmpiricalSum`. -/
lemma uniformEmpiricalSum_def {κ : Type*} [Fintype κ] (u : κ → ℝ) (x : ℝ) :
    uniformEmpiricalSum u x =
      ∑ j : κ, (Set.Icc (0 : ℝ) x).indicator (1 : ℝ → ℝ) (u j) := by rfl

@[simp, grind =]
theorem uniformEmpiricalSum_apply {κ : Type*} [Fintype κ] (u : κ → ℝ) (x : ℝ) :
    uniformEmpiricalSum u x =
      ∑ j : κ, (Set.Icc (0 : ℝ) x).indicator (1 : ℝ → ℝ) (u j) := by rfl

/-- Sample paths $x \mapsto S_\kappa(x)$ of `uniformEmpiricalSum` are nondecreasing on
$\mathbb{R}$ under standard Lean axioms. -/
theorem monotone_uniformEmpiricalSum {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    Monotone (uniformEmpiricalSum u) := by
  intro x y hxy
  rw [uniformEmpiricalSum_apply, uniformEmpiricalSum_apply]
  exact Finset.sum_le_sum fun j _ ↦
    Set.indicator_le_indicator_of_subset (Set.Icc_subset_Icc_right hxy) (fun _ ↦ zero_le_one) _

private lemma volume_restrict_unitInterval_Icc (x : unitInterval) :
    (volume.restrict unitInterval) (Set.Icc (0 : ℝ) x) = ENNReal.ofReal (x : ℝ) := by
  rw [Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right x.2.2), Real.volume_Icc, sub_zero]

private lemma volume_restrict_unitInterval_compl_Icc (x : unitInterval) :
    (volume.restrict unitInterval) (Set.Icc (0 : ℝ) x)ᶜ = ENNReal.ofReal (1 - (x : ℝ)) := by
  have huniv : (volume.restrict unitInterval) Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have : IsProbabilityMeasure (volume.restrict unitInterval) := ⟨huniv⟩
  rw [prob_compl_eq_one_sub measurableSet_Icc, volume_restrict_unitInterval_Icc x,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ x.2.1]

private def bernoulliCell {m : ℕ} {Ωtilde : Type*} (U : Fin m → Ωtilde → ℝ)
    (x : ℝ) (s : Finset (Fin m)) : Set Ωtilde :=
  (fun ω j ↦ U j ω) ⁻¹'
    Set.pi Set.univ (fun j : Fin m ↦ if j ∈ s then Set.Icc (0 : ℝ) x else (Set.Icc (0 : ℝ) x)ᶜ)

private lemma measurableSet_bernoulliCell {m : ℕ} {Ωtilde : Type*} [MeasurableSpace Ωtilde]
    {U : Fin m → Ωtilde → ℝ} (h_meas : ∀ j, Measurable (U j)) (x : ℝ) (s : Finset (Fin m)) :
    MeasurableSet (bernoulliCell U x s) := by
  refine (Measurable.of_eval h_meas) (MeasurableSet.univ_pi fun j ↦ ?_)
  split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Icc.compl]

private lemma measureReal_bernoulliCell {m : ℕ} {Ωtilde : Type*} [MeasurableSpace Ωtilde]
    {Ptilde : Measure Ωtilde} [IsProbabilityMeasure Ptilde] {U : Fin m → Ωtilde → ℝ}
    (h_indep : iIndepFun U Ptilde) (h_meas : ∀ j, Measurable (U j))
    (h_law : ∀ j, Ptilde.map (U j) = volume.restrict unitInterval)
    (x : unitInterval) (s : Finset (Fin m)) :
    Ptilde.real (bernoulliCell U x s) =
      (x : ℝ) ^ s.card * (1 - (x : ℝ)) ^ (m - s.card) := by
  have hpi_meas : MeasurableSet
      (Set.pi Set.univ fun j : Fin m ↦
        if j ∈ s then Set.Icc (0 : ℝ) x else (Set.Icc (0 : ℝ) x)ᶜ) := by
    refine MeasurableSet.univ_pi fun j ↦ ?_
    split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Icc.compl]
  have hmap : Ptilde.map (fun ω j ↦ U j ω) =
      Measure.pi (fun _ : Fin m ↦ volume.restrict unitInterval) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (h_meas j).aemeasurable).mp h_indep
    simpa [h_law] using h1
  have hprob : Ptilde (bernoulliCell U x s) =
      ∏ j : Fin m, (volume.restrict unitInterval)
        (if j ∈ s then Set.Icc (0 : ℝ) x else (Set.Icc (0 : ℝ) x)ᶜ) := by
    rw [bernoulliCell, ← Measure.map_apply (Measurable.of_eval h_meas) hpi_meas, hmap,
      Measure.pi_pi]
  rw [Measure.real, hprob, ENNReal.toReal_prod]
  have hfactor : ∀ j : Fin m,
      ((volume.restrict unitInterval)
        (if j ∈ s then Set.Icc (0 : ℝ) x else (Set.Icc (0 : ℝ) x)ᶜ)).toReal =
        if j ∈ s then (x : ℝ) else 1 - (x : ℝ) := by
    intro j; split_ifs
    · rw [volume_restrict_unitInterval_Icc x, ENNReal.toReal_ofReal x.2.1]
    · rw [volume_restrict_unitInterval_compl_Icc x, ENNReal.toReal_ofReal (sub_nonneg.mpr x.2.2)]
  simp_rw [hfactor]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ s)]
  have hs1 : Finset.univ.filter (fun j : Fin m ↦ j ∈ s) = s := by ext j; simp
  have hs2 : (Finset.univ.filter (fun j : Fin m ↦ j ∉ s)).card = m - s.card := by
    have hcard := Finset.card_sdiff_add_card_eq_card (s := s) (t := Finset.univ)
      (Finset.subset_univ s)
    have heq : Finset.univ.filter (fun j : Fin m ↦ j ∉ s) = Finset.univ \ s := by ext j; simp
    rw [heq]; simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega
  have hin : ∏ j ∈ s, (if j ∈ s then (x : ℝ) else 1 - (x : ℝ)) = (x : ℝ) ^ s.card := by
    rw [Finset.prod_congr (g := fun _ ↦ (x : ℝ)) rfl fun j hj ↦ by simp [hj], Finset.prod_const]
  have hnot : ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j ∉ s),
      (if j ∈ s then (x : ℝ) else 1 - (x : ℝ)) = (1 - (x : ℝ)) ^ (m - s.card) := by
    rw [Finset.prod_congr (g := fun _ ↦ 1 - (x : ℝ)) rfl fun j hj ↦ by
      simp [(Finset.mem_filter.mp hj).2], Finset.prod_const, hs2]
  rw [hs1, hin, hnot]

/-- **Example 1**: for $m \in \mathbb{N}$ and
i.i.d. $\mathrm{Uniform}[0, 1]$ random variables $\widetilde{U}_1, \dots, \widetilde{U}_m$, the
expectation $\widetilde{\mathbb{E}} f(\widetilde{S}_m(x) / m)$ coincides with the degree-$m$
Bernstein polynomial `unitInterval.bernsteinPoly m f x` for every $x \in [0, 1]$ and every function
$f : \mathbb{R} \to \mathbb{R}$ under standard Lean axioms. -/
theorem integral_uniformEmpiricalSum_eq_bernsteinPoly {m : ℕ} {Ωtilde : Type*}
    [MeasurableSpace Ωtilde] {Ptilde : Measure Ωtilde} [IsProbabilityMeasure Ptilde]
    {U : Fin m → Ωtilde → ℝ} (h_indep : iIndepFun U Ptilde)
    (h_meas : ∀ j, Measurable (U j))
    (h_law : ∀ j, Ptilde.map (U j) = volume.restrict unitInterval)
    (f : ℝ → ℝ) (x : unitInterval) :
    ∫ ω, f ((∑ j : Fin m, (Set.Icc (0 : ℝ) x).indicator (1 : ℝ → ℝ) (U j ω)) / m) ∂Ptilde =
      unitInterval.bernsteinPoly m f x := by
  classical
  have hdecomp : (fun ω : Ωtilde ↦
      f ((∑ j : Fin m, (Set.Icc (0 : ℝ) x).indicator (1 : ℝ → ℝ) (U j ω)) / m)) =
      fun ω ↦ ∑ s : Finset (Fin m),
        (bernoulliCell U x s).indicator (fun _ ↦ f ((s.card : ℝ) / m)) ω := by
    ext ω
    let s₀ : Finset (Fin m) := Finset.univ.filter fun j ↦ U j ω ∈ Set.Icc (0 : ℝ) x
    have hmem : ∀ s : Finset (Fin m), ω ∈ bernoulliCell U x s ↔ s = s₀ := by
      intro s
      simp only [bernoulliCell, Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h; ext j
        simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and]
        specialize h j
        by_cases hj : j ∈ s <;> simp_all
      · rintro rfl j
        by_cases hj : U j ω ∈ Set.Icc (0 : ℝ) x
        · have hjs : j ∈ s₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          simp [hjs, hj]
        · have hjs : j ∉ s₀ := fun h ↦ hj (Finset.mem_filter.mp h).2
          simp [hjs, hj]
    have hsum_ind : ∑ j : Fin m, (Set.Icc (0 : ℝ) x).indicator (1 : ℝ → ℝ) (U j ω) =
        (s₀.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ U j ω ∈ Set.Icc (0 : ℝ) x)]
      have h1 : ∑ j ∈ s₀, (Set.Icc (0 : ℝ) x).indicator (1 : ℝ → ℝ) (U j ω) = (s₀.card : ℝ) := by
        rw [Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_mem (Finset.mem_filter.mp hj).2 _]
        simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
      have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ U j ω ∉ Set.Icc (0 : ℝ) x),
          (Set.Icc (0 : ℝ) x).indicator (1 : ℝ → ℝ) (U j ω) = 0 := by
        rw [Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hj).2 _]
        simp
      change ∑ j ∈ s₀, _ + _ = _
      rw [h1, h2, add_zero]
    rw [hsum_ind, Finset.sum_eq_single s₀]
    · exact (Set.indicator_of_mem ((hmem s₀).mpr rfl) (fun _ ↦ f ((s₀.card : ℝ) / m))).symm
    · intro s _ hs
      exact Set.indicator_of_notMem (mt (hmem s).mp hs) (fun _ ↦ f ((s.card : ℝ) / m))
    · intro hs₀; exact absurd (Finset.mem_univ s₀) hs₀
  rw [hdecomp, integral_finsetSum _ fun s _ ↦
    (integrable_const _).indicator (measurableSet_bernoulliCell h_meas x s)]
  have hterm : ∀ s : Finset (Fin m),
      ∫ ω, (bernoulliCell U x s).indicator (fun _ ↦ f ((s.card : ℝ) / m)) ω ∂Ptilde =
        f ((s.card : ℝ) / m) * (x : ℝ) ^ s.card * (1 - (x : ℝ)) ^ (m - s.card) := by
    intro s
    rw [integral_indicator_const _ (measurableSet_bernoulliCell h_meas x s), smul_eq_mul,
      measureReal_bernoulliCell h_indep h_meas h_law x s]; ring
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))
    (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (s.card_le_univ.trans_eq
      (Fintype.card_fin m)))), unitInterval.bernsteinPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin m) ↦ s.card = k),
      f ((s.card : ℝ) / m) * (x : ℝ) ^ s.card * (1 - (x : ℝ)) ^ (m - s.card) =
      ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
        f ((k : ℝ) / m) * (x : ℝ) ^ k * (1 - (x : ℝ)) ^ (m - k) := by
    refine Finset.sum_bij (fun s _ ↦ s) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
    · intro s hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, (Finset.mem_filter.mp hs).2⟩
    · intro s hs
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_powersetCard.mp hs).2⟩, rfl⟩
    · intro s hs; rw [(Finset.mem_filter.mp hs).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

/-- Continuous-function specialization of Example 1: for
$f \in C([0, 1], \mathbb{R})$ and any extension $g : \mathbb{R} \to \mathbb{R}$ agreeing with $f$
on `[0, 1]`, $\widetilde{\mathbb{E}} g(\widetilde{S}_m(x) / m) = B_m(f; x)$ (`bernsteinPosLinearMap
m f x`) under standard Lean axioms. -/
theorem integral_uniformEmpiricalSum_eq_bernsteinPosLinearMap {m : ℕ} {Ωtilde : Type*}
    [MeasurableSpace Ωtilde] {Ptilde : Measure Ωtilde} [IsProbabilityMeasure Ptilde]
    {U : Fin m → Ωtilde → ℝ} (h_indep : iIndepFun U Ptilde)
    (h_meas : ∀ j, Measurable (U j))
    (h_law : ∀ j, Ptilde.map (U j) = volume.restrict unitInterval)
    (f : C(unitInterval, ℝ)) {g : ℝ → ℝ} (hg : ∀ t : unitInterval, g t = f t)
    (x : unitInterval) :
    ∫ ω, g ((uniformEmpiricalSum (fun j ↦ U j ω) x) / m) ∂Ptilde =
      bernsteinPosLinearMap m f x := by
  simp_rw [uniformEmpiricalSum_apply]
  rw [integral_uniformEmpiricalSum_eq_bernsteinPoly h_indep h_meas h_law,
    unitInterval.bernsteinPoly_eq_bernsteinPosLinearMap m f hg x]

end Example1Bernstein

/-! ### 4. Example 2 — Weierstrass-Type Operators, Hermite Derivatives & Wiener Expansion -/

section Example2Weierstrass

/-- Weierstrass-type smoothing operator $W_{\nu, h}(f; x) = \int_{\mathbb{R}} f(x + h \theta)\,
d\nu(\theta)$ associated with a kernel measure $\nu$ and bandwidth $h \in \mathbb{R}$. -/
noncomputable def weierstrassTypeOperator (ν : Measure ℝ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ θ, f (x + h * θ) ∂ν

/-- Explicit unfolding of `weierstrassTypeOperator`. -/
lemma weierstrassTypeOperator_def (ν : Measure ℝ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    weierstrassTypeOperator ν h f x = ∫ θ, f (x + h * θ) ∂ν := by rfl

@[simp, grind =]
theorem weierstrassTypeOperator_apply (ν : Measure ℝ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    weierstrassTypeOperator ν h f x = ∫ θ, f (x + h * θ) ∂ν := by rfl

/-- The $m$-th Gaussian Weierstrass operator $W_m(f; x) = \widetilde{\mathbb{E}} f(x + m^{-1 / 2}
\widetilde{W})$ for $\widetilde{W} \sim \mathcal{N}(0, 1)$. -/
noncomputable def weierstrassOperator (m : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  weierstrassTypeOperator (gaussianReal 0 1) (1 / Real.sqrt m) f x

/-- Explicit unfolding of `weierstrassOperator`. -/
lemma weierstrassOperator_def (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    weierstrassOperator m f x =
      weierstrassTypeOperator (gaussianReal 0 1) (1 / Real.sqrt m) f x := by rfl

@[simp, grind =]
theorem weierstrassOperator_apply (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    weierstrassOperator m f x = ∫ θ, f (x + (1 / Real.sqrt m) * θ) ∂(gaussianReal 0 1) := by rfl

/-- Pointwise convergence $W_{\nu, h_m}(f; x) \to f(x)$ as $h_m \to 0$ for any probability measure
$\nu$ and bounded continuous function $f : \mathbb{R} \to_b \mathbb{R}$ under standard Lean
axioms. -/
theorem tendsto_weierstrassTypeOperator (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {hm : ℕ → ℝ} (hhm : Filter.Tendsto hm Filter.atTop (𝓝 0)) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    Filter.Tendsto (fun m ↦ weierstrassTypeOperator ν (hm m) f x) Filter.atTop (𝓝 (f x)) := by
  have hlim : ∫ _θ : ℝ, f x ∂ν = f x := by simp
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun m ↦ (f.continuous.comp (by fun_prop)).aestronglyMeasurable) (integrable_const ‖f‖)
    (fun m ↦ ae_of_all _ fun θ ↦ f.norm_coe_le_norm _) (ae_of_all _ fun θ ↦ ?_)
  have harg : Filter.Tendsto (fun m ↦ x + hm m * θ) Filter.atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (hhm.mul_const θ)
  exact f.continuous.continuousAt.tendsto.comp harg

private lemma deriv_iterate_const_mul (k : ℕ) (c : ℝ) (g : ℝ → ℝ) :
    deriv^[k] (fun y ↦ c * g y) = fun y ↦ c * deriv^[k] g y := by
  induction k with
  | zero => rfl
  | succ k ih => ext y; simp only [Function.iterate_succ_apply', ih, deriv_const_mul_field]

/-- **Rodrigues' formula** for the probabilists' Hermite polynomials `TauCeti.hermiteℝ k` against
the standard Gaussian density $\eta = \mathrm{gaussianPDFReal}\,0\,1$ under standard Lean
axioms: $(-1)^k \eta^{(k)}(\theta) = H_k(\theta) \eta(\theta)$. -/
theorem rodrigues_hermiteℝ_gaussianPDFReal (k : ℕ) (θ : ℝ) :
    (-1 : ℝ) ^ k * iteratedDeriv k (gaussianPDFReal 0 1) θ =
      (TauCeti.hermiteℝ k).eval θ * gaussianPDFReal 0 1 θ := by
  have hfun : gaussianPDFReal 0 1 =
      fun y : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) :=
    funext TauCeti.Probability.gaussianPDFReal_zero_one
  rw [iteratedDeriv_eq_iterate, hfun, deriv_iterate_const_mul]
  dsimp only
  rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian, TauCeti.eval_hermiteℝ]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ *
        ((-1 : ℝ) ^ k * Polynomial.aeval θ (Polynomial.hermite k) * Real.exp (-(θ ^ 2 / 2))))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * Polynomial.aeval θ (Polynomial.hermite k) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(θ ^ 2 / 2))) := by ring
    _ = Polynomial.aeval θ (Polynomial.hermite k) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(θ ^ 2 / 2))) := by rw [hsign, one_mul]

/-- Quotient form of Rodrigues' formula $H_k(\theta) = (-1)^k \eta^{(k)}(\theta) / \eta(\theta)$
under standard Lean axioms. -/
theorem eval_hermiteℝ_eq_div_gaussianPDFReal (k : ℕ) (θ : ℝ) :
    (TauCeti.hermiteℝ k).eval θ =
      (-1 : ℝ) ^ k * iteratedDeriv k (gaussianPDFReal 0 1) θ / gaussianPDFReal 0 1 θ := by
  have hpos : gaussianPDFReal 0 1 θ ≠ 0 := (gaussianPDFReal_pos 0 1 θ one_ne_zero).ne'
  rw [rodrigues_hermiteℝ_gaussianPDFReal, mul_div_cancel_right₀ _ hpos]

private lemma deriv_weierstrassTypeOperator_step {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {C₀ C₁ : ℝ}
    (h0 : ∀ y, ‖g y‖ ≤ C₀) (h1 : ∀ y, ‖deriv g y‖ ≤ C₁) (x₀ : ℝ) :
    deriv (weierstrassTypeOperator ν h g) x₀ = weierstrassTypeOperator ν h (deriv g) x₀ := by
  have hmeas : ∀ x : ℝ, AEStronglyMeasurable (fun θ ↦ g (x + h * θ)) ν :=
    fun x ↦ (hg.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hint : Integrable (fun θ ↦ g (x₀ + h * θ)) ν :=
    Integrable.of_bound (hmeas x₀) C₀ (ae_of_all _ fun θ ↦ h0 _)
  have hd_meas : AEStronglyMeasurable (fun θ ↦ deriv g (x₀ + h * θ)) ν :=
    ((hg.continuous_deriv le_rfl).comp (by fun_prop)).aestronglyMeasurable
  have hhas : HasDerivAt (weierstrassTypeOperator ν h g)
      (∫ θ, deriv g (x₀ + h * θ) ∂ν) x₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall hmeas) hint hd_meas
      (ae_of_all _ fun θ x _ ↦ h1 (x + h * θ)) (integrable_const C₁)
      (ae_of_all _ fun θ x _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ y + h * θ) 1 x := by
          simpa using (hasDerivAt_id x).add_const (h * θ)
        have hc := (hg.differentiable one_ne_zero (x + h * θ)).hasDerivAt.comp x hlin
        rw [mul_one] at hc
        exact hc)).2
  exact hhas.deriv

/-- Commutation of $k$-th iterated differentiation with `weierstrassTypeOperator` for $f \in
C^k(\mathbb{R})$ with bounded derivatives up to order $k$ under standard Lean axioms. -/
theorem iteratedDeriv_weierstrassTypeOperator (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ℝ) (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (hbdd : ∀ j ≤ k, ∃ C, ∀ y, ‖iteratedDeriv j f y‖ ≤ C) (x : ℝ) :
    iteratedDeriv k (weierstrassTypeOperator ν h f) x =
      ∫ θ, iteratedDeriv k f (x + h * θ) ∂ν := by
  induction k generalizing f with
  | zero => simp [weierstrassTypeOperator_apply]
  | succ k ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos k)
    have hcd_deriv : ContDiff ℝ k (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    obtain ⟨C₀, h0⟩ := hbdd 0 (Nat.zero_le _)
    obtain ⟨C₁, h1⟩ := hbdd 1 (Nat.succ_le_succ (Nat.zero_le k))
    simp only [iteratedDeriv_zero] at h0
    simp only [iteratedDeriv_one] at h1
    have hstep : deriv (weierstrassTypeOperator ν h f) = weierstrassTypeOperator ν h (deriv f) :=
      funext (deriv_weierstrassTypeOperator_step h hf1 h0 h1)
    have hbdd' : ∀ j ≤ k, ∃ C, ∀ y, ‖iteratedDeriv j (deriv f) y‖ ≤ C := fun j hj ↦ by
      obtain ⟨C, hC⟩ := hbdd (j + 1) (Nat.succ_le_succ hj)
      exact ⟨C, fun y ↦ by simpa only [← iteratedDeriv_succ'] using hC y⟩
    rw [iteratedDeriv_succ', hstep, ih hcd_deriv hbdd']
    simp_rw [← iteratedDeriv_succ']

/-- Gaussian specialization of `iteratedDeriv_weierstrassTypeOperator`:
$W^{(k)}(f; x) = \widetilde{\mathbb{E}}[f^{(k)}(x + h \widetilde{W})]$ for $f \in C^k(\mathbb{R})$
with bounded derivatives up to order $k$ under standard Lean axioms. -/
theorem iteratedDeriv_weierstrassTypeOperator_gaussianReal (h : ℝ) (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hbdd : ∀ j ≤ k, ∃ C, ∀ y, ‖iteratedDeriv j f y‖ ≤ C) (x : ℝ) :
    iteratedDeriv k (weierstrassTypeOperator (gaussianReal 0 1) h f) x =
      ∫ θ, iteratedDeriv k f (x + h * θ) ∂(gaussianReal 0 1) :=
  iteratedDeriv_weierstrassTypeOperator (gaussianReal 0 1) h k hf hbdd x

private noncomputable def gaussianPolyConv (h : ℝ) (f : ℝ → ℝ) (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∫ u, f u * (p.eval ((u - x) / h) * gaussianPDFReal 0 1 ((u - x) / h))

private lemma gaussianPolyConv_eq_integral_gaussianReal {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ)
    (p : Polynomial ℝ) (x : ℝ) :
    h⁻¹ * gaussianPolyConv h f p x =
      ∫ θ, f (x + h * θ) * p.eval θ ∂(gaussianReal 0 1) := by
  have hne : h ≠ 0 := hh.ne'
  have hshift : gaussianPolyConv h f p x =
      ∫ v, f (x + v) * (p.eval (v / h) * gaussianPDFReal 0 1 (v / h)) := by
    have h1 := integral_add_left_eq_self (μ := volume)
      (fun u : ℝ ↦ f u * (p.eval ((u - x) / h) * gaussianPDFReal 0 1 ((u - x) / h))) x
    simpa [gaussianPolyConv, add_sub_cancel_left] using h1.symm
  have hscale : ∫ v : ℝ, f (x + v) * (p.eval (v / h) * gaussianPDFReal 0 1 (v / h)) =
      h * ∫ θ : ℝ, f (x + h * θ) * (p.eval θ * gaussianPDFReal 0 1 θ) := by
    let g : ℝ → ℝ := fun θ ↦ f (x + h * θ) * (p.eval θ * gaussianPDFReal 0 1 θ)
    have hcomp : (fun v : ℝ ↦ f (x + v) * (p.eval (v / h) * gaussianPDFReal 0 1 (v / h))) =
        fun v ↦ g (h⁻¹ * v) := by
      ext v; dsimp [g]
      have hv : h * (h⁻¹ * v) = v := mul_inv_cancel_left₀ hne v
      have hdiv : v / h = h⁻¹ * v := div_eq_inv_mul v h
      rw [hv, hdiv]
    rw [hcomp, Measure.integral_comp_mul_left g h⁻¹, inv_inv, abs_of_pos hh, smul_eq_mul]
  rw [hshift, hscale, ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (ae_of_all _ fun θ ↦ by simp only [smul_eq_mul]; ring)

private lemma poly_mul_gaussianPDFReal_le_exp_sq (p : Polynomial ℝ) :
    ∃ K ≥ 0, ∀ θ : ℝ, |p.eval θ| * gaussianPDFReal 0 1 θ ≤ K * Real.exp (-(θ ^ 2 / 4)) := by
  let M : ℝ := ∑ i ∈ p.support, |p.coeff i| * (i.factorial : ℝ)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  refine ⟨M * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1, by positivity, fun θ ↦ ?_⟩
  have hpoly : |p.eval θ| ≤ M * Real.exp |θ| := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    calc |∑ i ∈ p.support, p.coeff i * θ ^ i|
        ≤ ∑ i ∈ p.support, |p.coeff i * θ ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ p.support, |p.coeff i| * ((i.factorial : ℝ) * Real.exp |θ|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_pow]
          have hfac : (0 : ℝ) < i.factorial := Nat.cast_pos.mpr i.factorial_pos
          have hp := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp |θ| (abs_nonneg θ) i)
          exact mul_le_mul_of_nonneg_left (hp.trans_eq (mul_comm _ _)) (abs_nonneg _)
      _ = M * Real.exp |θ| := by
          dsimp [M]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp_bound : Real.exp |θ| * Real.exp (-(θ ^ 2 / 2)) ≤
      Real.exp 1 * Real.exp (-(θ ^ 2 / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
    have hnonneg : 0 ≤ (|θ| - 2) ^ 2 := sq_nonneg _
    nlinarith
  calc |p.eval θ| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(θ ^ 2 / 2)))
      ≤ (M * Real.exp |θ|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(θ ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = M * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp |θ| * Real.exp (-(θ ^ 2 / 2))) := by ring
    _ ≤ M * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp 1 * Real.exp (-(θ ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    _ = M * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp 1 * Real.exp (-(θ ^ 2 / 4)) := by ring

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop

private lemma gaussianPDFReal_shift_bound {h : ℝ} (hh : 0 < h) {x₀ x : ℝ}
    (hx : x ∈ Metric.ball x₀ 1) (u : ℝ) :
    Real.exp (-(((u - x) / h) ^ 2 / 4)) ≤
      Real.exp ((h⁻¹) ^ 2 / 4) * Real.exp (-(1 / (8 * h ^ 2)) * (u - x₀) ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hdist : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
  have hsq_lt : (x - x₀) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (x - x₀)]
  have hdiff_sq : ((x - x₀) / h) ^ 2 ≤ (h⁻¹) ^ 2 := by
    rw [div_pow, inv_pow, div_le_iff₀ (pow_pos hh 2),
      inv_mul_cancel₀ (pow_ne_zero 2 hh.ne')]
    exact hsq_lt
  have hsplit : (u - x₀) / h = (u - x) / h + (x - x₀) / h := by ring
  have hsq2 : ((u - x₀) / h) ^ 2 ≤ 2 * ((u - x) / h) ^ 2 + 2 * ((x - x₀) / h) ^ 2 := by
    rw [hsplit]; nlinarith [sq_nonneg ((u - x) / h - (x - x₀) / h)]
  have hrewrite : (1 / (8 * h ^ 2)) * (u - x₀) ^ 2 = ((u - x₀) / h) ^ 2 / 8 := by
    rw [div_pow]; ring
  linarith

private lemma hasDerivAt_gaussianPolyConv {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ y, |f y| ≤ C) (p : Polynomial ℝ) (x₀ : ℝ) :
    HasDerivAt (gaussianPolyConv h f p)
      (h⁻¹ * gaussianPolyConv h f (Polynomial.X * p - Polynomial.derivative p) x₀) x₀ := by
  have hC0 : 0 ≤ C := (abs_nonneg (f 0)).trans (hf_bdd 0)
  let q : Polynomial ℝ := Polynomial.X * p - Polynomial.derivative p
  obtain ⟨K₀, hK₀, hb₀⟩ := poly_mul_gaussianPDFReal_le_exp_sq p
  obtain ⟨K₁, hK₁, hb₁⟩ := poly_mul_gaussianPDFReal_le_exp_sq q
  have hK₀' : 0 ≤ K₀ := hK₀
  have hK₁' : 0 ≤ K₁ := hK₁
  have hgauss_int : Integrable (fun u : ℝ ↦ Real.exp (-(1 / (8 * h ^ 2)) * (u - x₀) ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right x₀
  have hpoly_meas : ∀ r : Polynomial ℝ, ∀ x : ℝ, AEStronglyMeasurable
      (fun u ↦ f u * (r.eval ((u - x) / h) * gaussianPDFReal 0 1 ((u - x) / h))) volume := by
    intro r x
    have hcont : Continuous
        (fun u : ℝ ↦ r.eval ((u - x) / h) * gaussianPDFReal 0 1 ((u - x) / h)) :=
      (r.continuous.comp (by fun_prop)).mul
        (continuous_gaussianPDFReal_zero_one.comp (by fun_prop))
    exact (hf_meas.mul hcont.measurable).aestronglyMeasurable
  have hF_int : Integrable
      (fun u ↦ f u * (p.eval ((u - x₀) / h) * gaussianPDFReal 0 1 ((u - x₀) / h))) volume := by
    refine ((integrable_exp_neg_mul_sq (b := 1 / (4 * h ^ 2)) (by positivity)).comp_sub_right
      x₀ |>.const_mul (C * K₀)).mono' (hpoly_meas p x₀) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
    calc |f u| * (|p.eval ((u - x₀) / h)| * gaussianPDFReal 0 1 ((u - x₀) / h))
        ≤ C * (K₀ * Real.exp (-(((u - x₀) / h) ^ 2 / 4))) :=
          mul_le_mul (hf_bdd u) (hb₀ _)
            (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 _)) hC0
      _ = C * K₀ * Real.exp (-(1 / (4 * h ^ 2)) * (u - x₀) ^ 2) := by
          have heq : -(((u - x₀) / h) ^ 2 / 4) = -(1 / (4 * h ^ 2)) * (u - x₀) ^ 2 := by
            rw [div_pow]; ring
          rw [heq, mul_assoc]
  let B : ℝ := h⁻¹ * C * K₁ * Real.exp ((h⁻¹) ^ 2 / 4)
  have hhas := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball x₀ 1)
    (F := fun x u ↦ f u * (p.eval ((u - x) / h) * gaussianPDFReal 0 1 ((u - x) / h)))
    (F' := fun x u ↦
      h⁻¹ * (f u * (q.eval ((u - x) / h) * gaussianPDFReal 0 1 ((u - x) / h))))
    (bound := fun u ↦ B * Real.exp (-(1 / (8 * h ^ 2)) * (u - x₀) ^ 2))
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Filter.Eventually.of_forall (hpoly_meas p)) hF_int ((hpoly_meas q x₀).const_mul h⁻¹)
    (ae_of_all _ fun u x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh),
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
      calc h⁻¹ * (|f u| * (|q.eval ((u - x) / h)| * gaussianPDFReal 0 1 ((u - x) / h)))
          ≤ h⁻¹ * (C * (K₁ * Real.exp (-(((u - x) / h) ^ 2 / 4)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hf_bdd u) (hb₁ _)
                (mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 _)) hC0)
              (inv_nonneg.mpr hh.le)
        _ ≤ h⁻¹ * (C * (K₁ *
              (Real.exp ((h⁻¹) ^ 2 / 4) * Real.exp (-(1 / (8 * h ^ 2)) * (u - x₀) ^ 2)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (gaussianPDFReal_shift_bound hh hx u) hK₁') hC0)
              (inv_nonneg.mpr hh.le)
        _ = B * Real.exp (-(1 / (8 * h ^ 2)) * (u - x₀) ^ 2) := by dsimp [B]; ring)
    (hgauss_int.const_mul B)
    (ae_of_all _ fun u x _ ↦ by
      let θ : ℝ := (u - x) / h
      have hθ : HasDerivAt (fun y : ℝ ↦ (u - y) / h) (-h⁻¹) x := by
        simpa [neg_div, one_div] using ((hasDerivAt_id x).const_sub u).div_const h
      have hprod : HasDerivAt (fun y : ℝ ↦ p.eval y * gaussianPDFReal 0 1 y)
          ((Polynomial.derivative p).eval θ * gaussianPDFReal 0 1 θ +
            p.eval θ * (-(θ - 0) / (1 : ℝ) * gaussianPDFReal 0 1 θ)) θ :=
        (p.hasDerivAt θ).mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 θ)
      have hc := (hprod.comp x hθ).const_mul (f u)
      have hval : f u *
          (((Polynomial.derivative p).eval θ * gaussianPDFReal 0 1 θ +
            p.eval θ * (-(θ - 0) / (1 : ℝ) * gaussianPDFReal 0 1 θ)) * -h⁻¹) =
          h⁻¹ * (f u * (q.eval θ * gaussianPDFReal 0 1 θ)) := by
        dsimp only [q, θ]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
        ring
      rwa [hval] at hc)).2
  rw [integral_const_mul] at hhas
  exact hhas

private lemma hermiteℝ_zero : TauCeti.hermiteℝ 0 = 1 :=
  Polynomial.funext fun x ↦ by simp [TauCeti.eval_hermiteℝ]

private lemma hermiteℝ_succ (k : ℕ) :
    TauCeti.hermiteℝ (k + 1) =
      Polynomial.X * TauCeti.hermiteℝ k - Polynomial.derivative (TauCeti.hermiteℝ k) := by
  refine Polynomial.funext fun x ↦ ?_
  have hderiv : (Polynomial.derivative (TauCeti.hermiteℝ k)).eval x =
      Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite k)) := by
    have h1 : HasDerivAt (fun y ↦ (TauCeti.hermiteℝ k).eval y)
        ((Polynomial.derivative (TauCeti.hermiteℝ k)).eval x) x :=
      (TauCeti.hermiteℝ k).hasDerivAt x
    have h2 : HasDerivAt (fun y ↦ (TauCeti.hermiteℝ k).eval y)
        (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite k))) x := by
      rw [funext (TauCeti.eval_hermiteℝ k)]
      exact (Polynomial.hermite k).hasDerivAt_aeval x
    exact h1.unique h2
  simp [TauCeti.eval_hermiteℝ, Polynomial.hermite_succ, hderiv]

/-- **Hermite derivative formula** (`\label{dewedi}`, equation (6) of Example 2): for bandwidth
$h > 0$, order $k \in \mathbb{N}$, and bounded Borel measurable $f : \mathbb{R} \to \mathbb{R}$,
$W_{\gamma, h}^{(k)}(f; x) = h^{-k} \widetilde{\mathbb{E}}[f(x + h \widetilde{W})
H_k(\widetilde{W})]$ under standard Lean axioms. -/
theorem iteratedDeriv_weierstrassTypeOperator_eq_hermite {h : ℝ} (hh : 0 < h) (k : ℕ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ y, |f y| ≤ C) (x : ℝ) :
    iteratedDeriv k (weierstrassTypeOperator (gaussianReal 0 1) h f) x =
      (1 / h ^ k) *
        ∫ θ, f (x + h * θ) * (TauCeti.hermiteℝ k).eval θ ∂(gaussianReal 0 1) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hconv : ∀ j : ℕ, iteratedDeriv j (weierstrassTypeOperator (gaussianReal 0 1) h f) =
      fun y ↦ (1 / h ^ j) * (h⁻¹ * gaussianPolyConv h f (TauCeti.hermiteℝ j) y) := by
    intro j; induction j with
    | zero =>
      ext y
      rw [iteratedDeriv_zero, pow_zero, div_one, one_mul, hermiteℝ_zero,
        gaussianPolyConv_eq_integral_gaussianReal hh]
      simp [weierstrassTypeOperator_apply]
    | succ j ih =>
      ext y; rw [iteratedDeriv_succ, ih]
      have hd := ((hasDerivAt_gaussianPolyConv hh hf_meas hC (TauCeti.hermiteℝ j) y).const_mul
        h⁻¹).const_mul (1 / h ^ j)
      rw [← hermiteℝ_succ] at hd; rw [hd.deriv]; ring
  rw [hconv k]
  dsimp only
  rw [gaussianPolyConv_eq_integral_gaussianReal hh]

/-- Specialization of `iteratedDeriv_weierstrassTypeOperator_eq_hermite` to `weierstrassOperator m`
($h_m = 1 / \sqrt{m}$, $m \ge 1$) under standard Lean axioms. -/
theorem iteratedDeriv_weierstrassOperator_eq_hermite {m : ℕ} (hm : 0 < m) (k : ℕ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ y, |f y| ≤ C) (x : ℝ) :
    iteratedDeriv k (weierstrassOperator m f) x =
      (1 / (1 / Real.sqrt m) ^ k) *
        ∫ θ, f (x + (1 / Real.sqrt m) * θ) *
          (TauCeti.hermiteℝ k).eval θ ∂(gaussianReal 0 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact iteratedDeriv_weierstrassTypeOperator_eq_hermite (by positivity) k hf_meas hf_bdd x

private lemma gaussianPDFReal_mul_cameronMartin (t θ : ℝ) :
    gaussianPDFReal 0 1 θ * Real.exp (t * θ - t ^ 2 / 2) = gaussianPDFReal 0 1 (θ - t) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
    mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma integrable_poly_mul_cameronMartin (p : Polynomial ℝ) (t : ℝ) :
    Integrable (fun θ : ℝ ↦ p.eval θ * Real.exp (t * θ - t ^ 2 / 2)) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  let r : Polynomial ℝ := p.comp (Polynomial.X + Polynomial.C t)
  obtain ⟨K, _, hb⟩ := poly_mul_gaussianPDFReal_le_exp_sq r
  have hdom : Integrable (fun θ : ℝ ↦ K * Real.exp (-((θ - t) ^ 2 / 4))) := by
    have h1 := ((integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).comp_sub_right t).const_mul K
    exact h1.congr (ae_of_all _ fun θ ↦ by dsimp; congr 2; ring)
  refine hdom.mono' ((continuous_gaussianPDFReal_zero_one.smul
    (p.continuous.mul (by fun_prop))).aestronglyMeasurable) (ae_of_all _ fun θ ↦ ?_)
  have hval : gaussianPDFReal 0 1 θ • (p.eval θ * Real.exp (t * θ - t ^ 2 / 2)) =
      r.eval (θ - t) * gaussianPDFReal 0 1 (θ - t) := by
    have hr : r.eval (θ - t) = p.eval θ := by simp [r, Polynomial.eval_comp, sub_add_cancel]
    rw [smul_eq_mul, hr, ← gaussianPDFReal_mul_cameronMartin]; ring
  rw [hval, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
  exact hb (θ - t)

private lemma integral_hermite_mul_cameronMartin (k : ℕ) (t : ℝ) :
    ∫ θ, Polynomial.aeval θ (Polynomial.hermite k) * Real.exp (t * θ - t ^ 2 / 2)
      ∂(gaussianReal 0 1) = t ^ k := by
  induction k with
  | zero =>
    simp only [Polynomial.hermite_zero, map_one, one_mul, pow_zero]
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hcongr : (fun θ : ℝ ↦ gaussianPDFReal 0 1 θ • Real.exp (t * θ - t ^ 2 / 2)) =
        fun θ ↦ gaussianPDFReal 0 1 (θ - t) := by
      ext θ; simp [smul_eq_mul, gaussianPDFReal_mul_cameronMartin]
    rw [hcongr, ← integral_add_right_eq_self (μ := volume)
      (fun θ : ℝ ↦ gaussianPDFReal 0 1 (θ - t)) t]
    simp only [add_sub_cancel_right]
    have h1 : ∫ x : ℝ, gaussianPDFReal 0 1 x = ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) := by
      simpa [smul_eq_mul] using
        (integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
          (f := fun _ : ℝ ↦ (1 : ℝ)) one_ne_zero).symm
    rw [h1]; simp
  | succ k ih =>
    let E : ℝ → ℝ := fun θ ↦ Real.exp (t * θ - t ^ 2 / 2)
    let g : ℝ → ℝ := fun θ ↦ (TauCeti.hermiteℝ k).eval θ * E θ
    have hg_diff : Differentiable ℝ g := fun θ ↦
      ((TauCeti.hermiteℝ k).differentiableAt).mul
        (Real.differentiable_exp.differentiableAt.comp θ (by fun_prop))
    have hg_deriv : deriv g = fun θ ↦
        (Polynomial.derivative (TauCeti.hermiteℝ k)).eval θ * E θ +
          (Polynomial.C t * TauCeti.hermiteℝ k).eval θ * E θ := by
      ext θ
      have hlin : HasDerivAt (fun y : ℝ ↦ t * y - t ^ 2 / 2) t θ := by
        simpa using ((hasDerivAt_id θ).const_mul t).sub_const (t ^ 2 / 2)
      have hE : HasDerivAt E (E θ * t) θ := hlin.exp
      have hprod := (((TauCeti.hermiteℝ k).hasDerivAt θ).mul hE).deriv
      change deriv ((fun y ↦ (TauCeti.hermiteℝ k).eval y) * E) θ = _
      rw [hprod, Polynomial.eval_mul, Polynomial.eval_C]; ring
    have hxg_int : Integrable (fun θ ↦ θ * g θ) (gaussianReal 0 1) := by
      have heq : (fun θ ↦ θ * g θ) =
          fun θ ↦ (Polynomial.X * TauCeti.hermiteℝ k).eval θ * E θ := by ext θ; simp [g, mul_assoc]
      rw [heq]; exact integrable_poly_mul_cameronMartin _ t
    have hd1_int := integrable_poly_mul_cameronMartin (Polynomial.derivative (TauCeti.hermiteℝ k)) t
    have hd2_int := integrable_poly_mul_cameronMartin (Polynomial.C t * TauCeti.hermiteℝ k) t
    have hdg_int : Integrable (deriv g) (gaussianReal 0 1) := by
      rw [hg_deriv]; exact hd1_int.add hd2_int
    have hstein := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g
      hg_diff hxg_int hdg_int
    have hrec : (fun θ ↦ Polynomial.aeval θ (Polynomial.hermite (k + 1)) * E θ) =
        fun θ ↦ θ * g θ - (Polynomial.derivative (TauCeti.hermiteℝ k)).eval θ * E θ := by
      ext θ
      rw [← TauCeti.eval_hermiteℝ, hermiteℝ_succ, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X]; dsimp [g]; ring
    have hterm2 : ∫ θ, (Polynomial.C t * TauCeti.hermiteℝ k).eval θ * E θ ∂(gaussianReal 0 1) =
        t * ∫ θ, Polynomial.aeval θ (Polynomial.hermite k) * E θ ∂(gaussianReal 0 1) := by
      have heq : (fun θ ↦ (Polynomial.C t * TauCeti.hermiteℝ k).eval θ * E θ) =
          fun θ ↦ t * (Polynomial.aeval θ (Polynomial.hermite k) * E θ) := by
        ext θ; rw [Polynomial.eval_mul, Polynomial.eval_C, TauCeti.eval_hermiteℝ, mul_assoc]
      rw [heq, integral_const_mul]
    change ∫ θ, Polynomial.aeval θ (Polynomial.hermite (k + 1)) * E θ ∂(gaussianReal 0 1) = _
    rw [hrec, integral_sub hxg_int hd1_int, hstein, hg_deriv, integral_add hd1_int hd2_int,
      add_sub_cancel_left, hterm2, ih, pow_succ']

/-- **Wiener–Hermite series expansion**: for $h > 0$, $x \in \mathbb{R}$, and any
$f : \mathbb{R} \to \mathbb{R}$ with $\theta \mapsto f(h \theta)$ in $L^2(\gamma)$ ($\gamma =
\mathcal{N}(0, 1)$), the Hermite power series
$\sum_{k = 0}^\infty \frac{1}{k!} \bigl(\int f(h \theta) H_k(\theta)\,d\gamma(\theta)\bigr)
(x / h)^k$ converges to `weierstrassTypeOperator (gaussianReal 0 1) h f x` under standard Lean
axioms. -/
theorem hasSum_weierstrassTypeOperator_hermite {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hg : MemLp (fun θ ↦ f (h * θ)) 2 (gaussianReal 0 1)) (x : ℝ) :
    HasSum (fun k : ℕ ↦
      ((k.factorial : ℝ)⁻¹ *
        ∫ θ, f (h * θ) * (TauCeti.hermiteℝ k).eval θ ∂(gaussianReal 0 1)) * (x / h) ^ k)
      (weierstrassTypeOperator (gaussianReal 0 1) h f x) := by
  let t : ℝ := x / h
  let E : ℝ → ℝ := fun θ ↦ Real.exp (t * θ - t ^ 2 / 2)
  have hE_cont : Continuous E := by unfold E; fun_prop
  have hE_lp : MemLp E 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq hE_cont.aestronglyMeasurable]
    have hsq : (fun θ ↦ E θ ^ 2) = fun θ ↦ Real.exp (-(t ^ 2)) * Real.exp ((2 * t) * θ) := by
      ext θ; dsimp [E]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hsq]; exact (integrable_exp_mul_gaussianReal (2 * t)).const_mul _
  let b := TauCeti.gaussianHermiteHilbertBasis ℝ
  let u := hg.toLp (fun θ ↦ f (h * θ))
  let v := hE_lp.toLp E
  have hparseval := b.hasSum_inner_mul_inner u v
  have hterm : ∀ k : ℕ, @inner ℝ _ _ u (b k) * @inner ℝ _ _ (b k) v =
      ((k.factorial : ℝ)⁻¹ *
        ∫ θ, f (h * θ) * (TauCeti.hermiteℝ k).eval θ ∂(gaussianReal 0 1)) * (x / h) ^ k := by
    intro k
    have hu_k : @inner ℝ _ _ u (b k) =
        (Real.sqrt (k.factorial : ℝ))⁻¹ *
          ∫ θ, f (h * θ) * (TauCeti.hermiteℝ k).eval θ ∂(gaussianReal 0 1) := by
      rw [real_inner_comm, ← b.repr_apply_apply, TauCeti.gaussianHermiteHilbertBasis_repr_apply]
      have hcongr : ∫ θ : ℝ, (algebraMap ℝ ℝ)
          (Polynomial.aeval θ (Polynomial.hermite k) / Real.sqrt (k.factorial : ℝ)) *
            (u : ℝ → ℝ) θ ∂(gaussianReal 0 1) =
          ∫ θ : ℝ, (Real.sqrt (k.factorial : ℝ))⁻¹ *
            (f (h * θ) * (TauCeti.hermiteℝ k).eval θ) ∂(gaussianReal 0 1) := by
        refine integral_congr_ae ?_
        filter_upwards [hg.coeFn_toLp] with θ hθ
        rw [hθ, TauCeti.eval_hermiteℝ, Algebra.algebraMap_self_apply, div_eq_inv_mul]; ring
      rw [hcongr, integral_const_mul]
    have hv_k : @inner ℝ _ _ (b k) v = (Real.sqrt (k.factorial : ℝ))⁻¹ * t ^ k := by
      rw [← b.repr_apply_apply, TauCeti.gaussianHermiteHilbertBasis_repr_apply]
      have hcongr : ∫ θ : ℝ, (algebraMap ℝ ℝ)
          (Polynomial.aeval θ (Polynomial.hermite k) / Real.sqrt (k.factorial : ℝ)) *
            (v : ℝ → ℝ) θ ∂(gaussianReal 0 1) =
          ∫ θ : ℝ, (Real.sqrt (k.factorial : ℝ))⁻¹ *
            (Polynomial.aeval θ (Polynomial.hermite k) * E θ) ∂(gaussianReal 0 1) := by
        refine integral_congr_ae ?_
        filter_upwards [hE_lp.coeFn_toLp] with θ hθ
        rw [hθ, Algebra.algebraMap_self_apply, div_eq_inv_mul]; ring
      rw [hcongr, integral_const_mul, integral_hermite_mul_cameronMartin k t]
    have hsqrt_inv : (Real.sqrt (k.factorial : ℝ))⁻¹ * (Real.sqrt (k.factorial : ℝ))⁻¹ =
        (k.factorial : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [hu_k, hv_k]
    calc ((Real.sqrt (k.factorial : ℝ))⁻¹ *
            ∫ θ, f (h * θ) * (TauCeti.hermiteℝ k).eval θ ∂(gaussianReal 0 1)) *
          ((Real.sqrt (k.factorial : ℝ))⁻¹ * t ^ k)
        = ((Real.sqrt (k.factorial : ℝ))⁻¹ * (Real.sqrt (k.factorial : ℝ))⁻¹) *
            (∫ θ, f (h * θ) * (TauCeti.hermiteℝ k).eval θ ∂(gaussianReal 0 1)) * t ^ k := by ring
      _ = ((k.factorial : ℝ)⁻¹ *
            ∫ θ, f (h * θ) * (TauCeti.hermiteℝ k).eval θ ∂(gaussianReal 0 1)) * (x / h) ^ k := by
            rw [hsqrt_inv, mul_assoc]
  have hrhs : @inner ℝ _ _ u v = weierstrassTypeOperator (gaussianReal 0 1) h f x := by
    have hcongr : @inner ℝ _ _ u v = ∫ θ, f (h * θ) * E θ ∂(gaussianReal 0 1) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp, hE_lp.coeFn_toLp] with θ huθ hvθ
      dsimp only [u, v]
      simp [huθ, hvθ, mul_comm]
    rw [hcongr, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hcm : (fun θ : ℝ ↦ gaussianPDFReal 0 1 θ • (f (h * θ) * E θ)) =
        fun θ ↦ gaussianPDFReal 0 1 (θ - t) * f (h * θ) := by
      ext θ; simp only [smul_eq_mul, E]
      rw [← gaussianPDFReal_mul_cameronMartin t θ]; ring
    rw [hcm, ← integral_add_right_eq_self (μ := volume)
      (fun θ : ℝ ↦ gaussianPDFReal 0 1 (θ - t) * f (h * θ)) t]
    have hshift : (fun θ : ℝ ↦ gaussianPDFReal 0 1 (θ + t - t) * f (h * (θ + t))) =
        fun θ ↦ gaussianPDFReal 0 1 θ • f (x + h * θ) := by
      ext θ; simp only [add_sub_cancel_right, smul_eq_mul, t]
      rw [mul_add, mul_div_cancel₀ x hh.ne', add_comm (h * θ) x]
    rw [hshift, ← integral_gaussianReal_eq_integral_smul one_ne_zero,
      weierstrassTypeOperator_apply]
  simpa [hterm, hrhs] using hparseval

/-- Interior-disk specialization (`|x| < h`) of `hasSum_weierstrassTypeOperator_hermite` with
geometric summability of `(|x| / h) ^ k` under standard Lean axioms. -/
theorem hasSum_weierstrassTypeOperator_hermite_of_abs_lt {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hg : MemLp (fun θ ↦ f (h * θ)) 2 (gaussianReal 0 1)) {x : ℝ} (hx : |x| < h) :
    HasSum (fun k : ℕ ↦
        ((k.factorial : ℝ)⁻¹ *
          ∫ θ, f (h * θ) * (TauCeti.hermiteℝ k).eval θ ∂(gaussianReal 0 1)) * (x / h) ^ k)
      (weierstrassTypeOperator (gaussianReal 0 1) h f x) ∧
      Summable (fun k : ℕ ↦ (|x| / h) ^ k) :=
  ⟨hasSum_weierstrassTypeOperator_hermite hh hg x,
    summable_geometric_of_lt_one (div_nonneg (abs_nonneg x) hh.le) ((div_lt_one hh).mpr hx)⟩

end Example2Weierstrass

/-! ### 5. Random Operator Decomposition, Quantile Coupling, Kernel CDF & Monotonicity -/

section RandomOperatorsAndApplications

/-- Bias–variance decomposition (`\label{decomp}`, equation (6)) for `randomArgOperator`:
$L(Y; x) - \mu(x) = L(Y - \mu; x) + (L(\mu; x) - \mu(x))$ under standard Lean axioms. -/
theorem randomArgOperator_sub_eq {X : Type*} [MeasurableSpace X] (ν : X → Measure X)
    {Y μ : X → ℝ} (x : X) (hY : Integrable Y (ν x)) (hμ : Integrable μ (ν x)) :
    randomArgOperator ν Y x - μ x =
      randomArgOperator ν (Y - μ) x + (randomArgOperator ν μ x - μ x) := by
  rw [randomArgOperator_apply, randomArgOperator_apply, randomArgOperator_apply,
    Pi.sub_def, integral_sub hY hμ]; ring

/-- General $k$-th derivative Bernstein bias–variance decomposition (`\label{decomd}`, eq. (7)) on
$C([0, 1], \mathbb{R})$ under standard Lean axioms. -/
theorem bernsteinDerivMap_sub_eq (m k : ℕ) (Y μ : ℝ → ℝ) (fk : C(unitInterval, ℝ)) :
    unitInterval.bernsteinDerivMap m k Y - fk =
      unitInterval.bernsteinDerivMap m k (Y - μ) +
        (unitInterval.bernsteinDerivMap m k μ - fk) := by
  rw [unitInterval.bernsteinDerivMap_sub]; abel

section EmpiricalDecompositions

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- Bias–variance decomposition $B_m(Y_n) - F = B_m(Y_n - F) + (B_m(F) - F)$ on
$C([0, 1], \mathbb{R})$ for `empiricalBernstein` under standard Lean axioms. -/
theorem empiricalBernstein_sub_eq_add_bernsteinPosLinearMap (m : ℕ) (x_sample : κ → ℝ)
    (Q : Measure ℝ) (hQ : ContinuousOn (cdf Q) unitInterval) :
    empiricalBernstein m x_sample - cdfUnitInterval Q hQ =
      unitInterval.bernsteinDerivMap m 0 (empiricalCdfOfFintype x_sample - cdf Q) +
        (bernsteinPosLinearMap m (cdfUnitInterval Q hQ) - cdfUnitInterval Q hQ) := by
  have hpoly : unitInterval.bernsteinDerivMap m 0 (cdf Q) =
      bernsteinPosLinearMap m (cdfUnitInterval Q hQ) := by
    ext t
    rw [unitInterval.bernsteinDerivMap_apply, iteratedDeriv_zero,
      unitInterval.bernsteinPoly_eq_bernsteinPosLinearMap m (cdfUnitInterval Q hQ)
        (fun s ↦ (cdfUnitInterval_apply Q hQ s).symm) t]
  rw [empiricalBernstein_def, bernsteinDerivMap_sub_eq m 0 _ (cdf Q), hpoly]

/-- $k$-th derivative bias–variance decomposition $B_m^{(k)}(Y_n) - F^{(k)} = B_m^{(k)}(Y_n - F) +
(B_m^{(k)}(F) - F^{(k)})$ on $C([0, 1], \mathbb{R})$ for `empiricalBernsteinDeriv` under
standard Lean axioms. -/
theorem empiricalBernsteinDeriv_sub_eq_add_bernsteinDerivMap (m k : ℕ) (x_sample : κ → ℝ)
    (Q : Measure ℝ) (hf : ContDiffOn ℝ k (cdf Q) unitInterval) :
    empiricalBernsteinDeriv m k x_sample - iteratedDerivUnitInterval k (cdf Q) hf =
      unitInterval.bernsteinDerivMap m k (empiricalCdfOfFintype x_sample - cdf Q) +
        (unitInterval.bernsteinDerivMap m k (cdf Q) -
          iteratedDerivUnitInterval k (cdf Q) hf) := by
  rw [empiricalBernsteinDeriv_def, bernsteinDerivMap_sub_eq m k _ (cdf Q)]

/-- Borel measurability of `empiricalBernsteinDeriv m k` as a $C([0, 1], \mathbb{R})$-valued
estimator on $\kappa \to \mathbb{R}$ under standard Lean axioms. -/
theorem measurable_empiricalBernsteinDeriv (m k : ℕ) :
    Measurable (empiricalBernsteinDeriv m k : (κ → ℝ) → C(unitInterval, ℝ)) :=
  ContinuousMap.measurable_iff_eval.mpr (measurable_empiricalBernsteinDeriv_apply m k)

/-- Borel measurability of `empiricalBernstein m` as a $C([0, 1], \mathbb{R})$-valued estimator on
$\kappa \to \mathbb{R}$ under standard Lean axioms. -/
theorem measurable_empiricalBernstein (m : ℕ) :
    Measurable (empiricalBernstein m : (κ → ℝ) → C(unitInterval, ℝ)) :=
  ContinuousMap.measurable_iff_eval.mpr (measurable_empiricalBernstein_apply m)

end EmpiricalDecompositions

section QuantileCoupling

variable {κ Ω Ω' : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace Ω] [MeasurableSpace Ω']

omit [Fintype κ] [Nonempty κ] in
private lemma map_quantile_comp_sample [Finite κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX_indep : iIndepFun X P) (hX_meas : ∀ r, Measurable (X r))
    (hX_law : ∀ r, P.map (X r) = Q)
    {U : κ → Ω' → ℝ} (hU_indep : iIndepFun U P') (hU_meas : ∀ r, Measurable (U r))
    (hU_law : ∀ r, P'.map (U r) = volume.restrict unitInterval) :
    P.map (fun ω r ↦ X r ω) = P'.map (fun ω' r ↦ Q.quantile (U r ω')) := by
  cases nonempty_fintype κ
  have hpi_X : P.map (fun ω r ↦ X r ω) = Measure.pi (fun _ : κ ↦ Q) := by
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun r ↦ (hX_meas r).aemeasurable).mp hX_indep
    simpa [hX_law] using h1
  let Y : κ → Ω' → ℝ := fun r ω' ↦ Q.quantile (U r ω')
  have hY_meas : ∀ r, Measurable (Y r) := fun r ↦ Q.measurable_quantile.comp (hU_meas r)
  have hY_indep : iIndepFun Y P' :=
    hU_indep.comp (fun _ ↦ Q.quantile) (fun _ ↦ Q.measurable_quantile)
  have hY_law : ∀ r, P'.map (Y r) = Q := by
    intro r
    rw [show Y r = Q.quantile ∘ U r from rfl, ← Measure.map_map Q.measurable_quantile (hU_meas r),
      hU_law r, show unitInterval = Set.Icc (0 : ℝ) 1 from rfl, ← restrict_Ioo_eq_restrict_Icc,
      Q.map_quantile_volume_Ioo]
  have hpi_Y : P'.map (fun ω' r ↦ Y r ω') = Measure.pi (fun _ : κ ↦ Q) := by
    have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun r ↦ (hY_meas r).aemeasurable).mp hY_indep
    simpa [hY_law] using h2
  exact hpi_X.trans hpi_Y.symm

private lemma ae_empiricalCdfOfFintype_quantile_eq {P' : Measure Ω'}
    {Q : Measure ℝ} {U : κ → Ω' → ℝ} (hU_meas : ∀ r, Measurable (U r))
    (hU_law : ∀ r, P'.map (U r) = volume.restrict unitInterval) :
    (fun ω' x ↦ empiricalCdfOfFintype (fun r ↦ Q.quantile (U r ω')) x) =ᵐ[P']
      (fun ω' x ↦
        (Fintype.card κ : ℝ)⁻¹ * ∑ r : κ, (Set.Icc (0 : ℝ) (cdf Q x)).indicator 1 (U r ω')) := by
  have hae_single : ∀ r : κ, ∀ᵐ ω' ∂P', U r ω' ∈ Set.Ioo (0 : ℝ) 1 := by
    intro r
    have hnull : P' ((U r) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 := by
      rw [← Measure.map_apply (hU_meas r) measurableSet_Ioo.compl, hU_law r,
        show unitInterval = Set.Icc (0 : ℝ) 1 from rfl, ← restrict_Ioo_eq_restrict_Icc,
        Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty]
    exact hnull
  filter_upwards [ae_all_iff.mpr hae_single] with ω' hω'
  ext x
  rw [empiricalCdfOfFintype_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr := hω' r
  have hiff : Q.quantile (U r ω') ∈ Set.Iic x ↔ U r ω' ∈ Set.Icc (0 : ℝ) (cdf Q x) := by
    simp only [Set.mem_Iic, Set.mem_Icc]
    rw [Q.quantile_le_iff hr.1 hr.2]
    exact ⟨fun h ↦ ⟨hr.1.le, h⟩, fun h ↦ h.2⟩
  by_cases hx : U r ω' ∈ Set.Icc (0 : ℝ) (cdf Q x)
  · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]; rfl
  · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]

/-- **Quantile equality in law for empirical processes** (`\label{eqlaym}`, equation (9)): for any
probability measure $Q$ on $\mathbb{R}$, i.i.d. sample $X_r \sim Q$, and i.i.d. uniform sample
$U_r \sim \mathrm{Uniform}[0, 1]$, the empirical process $x \mapsto Y_n(x)$ has the same law on
$\mathbb{R} \to \mathbb{R}$ as $x \mapsto \frac{1}{n} \sum_r \mathbf{1}_{[0, F(x)]}(U_r)$ under
standard Lean axioms. -/
theorem map_empiricalCdfOfFintype_eq_map_uniform {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX_indep : iIndepFun X P) (hX_meas : ∀ r, Measurable (X r))
    (hX_law : ∀ r, P.map (X r) = Q)
    {U : κ → Ω' → ℝ} (hU_indep : iIndepFun U P') (hU_meas : ∀ r, Measurable (U r))
    (hU_law : ∀ r, P'.map (U r) = volume.restrict unitInterval) :
    P.map (fun ω x ↦ empiricalCdfOfFintype (fun r ↦ X r ω) x) =
      P'.map (fun ω' x ↦
        (Fintype.card κ : ℝ)⁻¹ *
          ∑ r : κ, (Set.Icc (0 : ℝ) (cdf Q x)).indicator 1 (U r ω')) := by
  let Φ : (κ → ℝ) → (ℝ → ℝ) := fun v x ↦ empiricalCdfOfFintype v x
  have hΦ_meas : Measurable Φ :=
    Measurable.of_eval fun x ↦ measurable_empiricalCdfOfFintype_apply x
  have h1 : P.map (fun ω x ↦ empiricalCdfOfFintype (fun r ↦ X r ω) x) =
      (P.map (fun ω r ↦ X r ω)).map Φ :=
    (Measure.map_map hΦ_meas (Measurable.of_eval hX_meas)).symm
  have h2 : (P'.map (fun ω' r ↦ Q.quantile (U r ω'))).map Φ =
      P'.map (fun ω' x ↦ empiricalCdfOfFintype (fun r ↦ Q.quantile (U r ω')) x) :=
    Measure.map_map hΦ_meas
      (Measurable.of_eval fun r ↦ Q.measurable_quantile.comp (hU_meas r))
  rw [h1, map_quantile_comp_sample hX_indep hX_meas hX_law hU_indep hU_meas hU_law, h2]
  exact Measure.map_congr (ae_empiricalCdfOfFintype_quantile_eq hU_meas hU_law)

/-- **Equality in law on $C([0, 1], \mathbb{R})$ for random Bernstein polynomials**
(`\label{rabern}`, equation (10)): under the hypotheses of
`map_empiricalCdfOfFintype_eq_map_uniform`, $B_m(Y_n; \cdot)$ has the same Borel distribution on
$C([0, 1], \mathbb{R})$ as $B_m(n^{-1} S_n \circ F; \cdot)$ under standard Lean axioms. -/
theorem map_empiricalBernstein_eq_map_uniform (m : ℕ) {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX_indep : iIndepFun X P) (hX_meas : ∀ r, Measurable (X r))
    (hX_law : ∀ r, P.map (X r) = Q)
    {U : κ → Ω' → ℝ} (hU_indep : iIndepFun U P') (hU_meas : ∀ r, Measurable (U r))
    (hU_law : ∀ r, P'.map (U r) = volume.restrict unitInterval) :
    P.map (fun ω ↦ empiricalBernstein m (fun r ↦ X r ω)) =
      P'.map (fun ω' ↦ unitInterval.bernsteinDerivMap m 0
        (fun x ↦ (Fintype.card κ : ℝ)⁻¹ *
          ∑ r : κ, (Set.Icc (0 : ℝ) (cdf Q x)).indicator 1 (U r ω'))) := by
  have h1 : P.map (fun ω ↦ empiricalBernstein m (fun r ↦ X r ω)) =
      (P.map (fun ω r ↦ X r ω)).map (empiricalBernstein m) :=
    (Measure.map_map (measurable_empiricalBernstein m) (Measurable.of_eval hX_meas)).symm
  have h2 : (P'.map (fun ω' r ↦ Q.quantile (U r ω'))).map (empiricalBernstein m) =
      P'.map (fun ω' ↦ empiricalBernstein m (fun r ↦ Q.quantile (U r ω'))) :=
    Measure.map_map (measurable_empiricalBernstein m)
      (Measurable.of_eval fun r ↦ Q.measurable_quantile.comp (hU_meas r))
  rw [h1, map_quantile_comp_sample hX_indep hX_meas hX_law hU_indep hU_meas hU_law, h2]
  refine Measure.map_congr ?_
  filter_upwards [ae_empiricalCdfOfFintype_quantile_eq (Q := Q) hU_meas hU_law] with ω' hω'
  rw [empiricalBernstein_def]
  exact unitInterval.bernsteinDerivMap_congr_unitInterval m 0 fun t _ ↦ congrFun hω' t

end QuantileCoupling

/-- **Random Weierstrass kernel CDF estimator identity** (`\label{ranwei}`, equation (11)): for any
probability measure $\nu$ on $\mathbb{R}$, bandwidth $h > 0$, finite sample $x_{\mathrm{sample}} :
\kappa \to \mathbb{R}$, and $t \in \mathbb{R}$,
$\int_{\mathbb{R}} Y_n(t - h \theta)\,d\nu(\theta) = \frac{1}{n} \sum_{r \in \kappa}
\widetilde{F}\bigl(\frac{t - X_r}{h}\bigr)$ under standard Lean axioms. -/
theorem integral_empiricalCdfOfFintype_sub_mul_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {h : ℝ} (hh : 0 < h)
    (x_sample : κ → ℝ) (t : ℝ) :
    ∫ θ, empiricalCdfOfFintype x_sample (t - h * θ) ∂ν =
      (Fintype.card κ : ℝ)⁻¹ * ∑ r : κ, cdf ν ((t - x_sample r) / h) := by
  have hind : ∀ r : κ, ∀ θ : ℝ,
      (Set.Iic (t - h * θ)).indicator (1 : ℝ → ℝ) (x_sample r) =
        (Set.Iic ((t - x_sample r) / h)).indicator (fun _ ↦ (1 : ℝ)) θ := by
    intro r θ
    have hiff : x_sample r ∈ Set.Iic (t - h * θ) ↔ θ ∈ Set.Iic ((t - x_sample r) / h) := by
      simp only [Set.mem_Iic]
      rw [le_div_iff₀' hh]
      constructor <;> intro hle <;> linarith
    by_cases hθ : θ ∈ Set.Iic ((t - x_sample r) / h)
    · rw [Set.indicator_of_mem (hiff.mpr hθ), Set.indicator_of_mem hθ]; rfl
    · rw [Set.indicator_of_notMem (mt hiff.mp hθ), Set.indicator_of_notMem hθ]
  have hfun : (fun θ : ℝ ↦ empiricalCdfOfFintype x_sample (t - h * θ)) =
      fun θ ↦ (Fintype.card κ : ℝ)⁻¹ *
        ∑ r : κ, (Set.Iic ((t - x_sample r) / h)).indicator (fun _ ↦ (1 : ℝ)) θ := by
    ext θ; rw [empiricalCdfOfFintype_apply]; simp_rw [hind _ θ]
  rw [hfun, integral_const_mul,
    integral_finsetSum Finset.univ fun r _ ↦
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one, ← cdf_eq_real]

/-- **Monotonicity preservation for random-argument operators** (Section 2, final paragraph): if a
stochastic process $Z : \alpha \to \widetilde{\Omega} \to \beta$ has almost surely nondecreasing
sample paths and $f : \beta \to \mathbb{R}$ is nondecreasing, then $x \mapsto
\int f(Z_x(\omega))\,d\widetilde{P}(\omega)$ is `Monotone` under standard Lean axioms. -/
theorem monotone_integral_comp_of_ae_mono {α β Ωtilde : Type*} [Preorder α] [Preorder β]
    [MeasurableSpace Ωtilde] (Ptilde : Measure Ωtilde) (Z : α → Ωtilde → β)
    (hZ : ∀ ⦃x y : α⦄, x ≤ y → ∀ᵐ ω ∂Ptilde, Z x ω ≤ Z y ω)
    {f : β → ℝ} (hf : Monotone f)
    (hint : ∀ x, Integrable (fun ω ↦ f (Z x ω)) Ptilde) :
    Monotone (fun x : α ↦ ∫ ω, f (Z x ω) ∂Ptilde) := by
  intro x y hxy
  refine integral_mono_ae (hint x) (hint y) ?_
  filter_upwards [hZ hxy] with ω hω using hf hω

/-- First derivative $B_m^{(1)}(g; t)$ of a nondecreasing function $g : \mathbb{R} \to \mathbb{R}$
is nonnegative on `[0, 1]` under standard Lean axioms. -/
theorem bernsteinDerivMap_one_nonneg_of_monotone (m : ℕ) {g : ℝ → ℝ} (hg : Monotone g)
    (t : unitInterval) :
    0 ≤ unitInterval.bernsteinDerivMap m 1 g t := by
  rw [unitInterval.bernsteinDerivMap_apply, iteratedDeriv_one, unitInterval.deriv_bernsteinPoly]
  refine mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun j _ ↦ ?_)
  have hstep : 0 ≤ fwdDiff (1 / (m : ℝ)) g ((j : ℝ) / m) := by
    simp only [fwdDiff]
    refine sub_nonneg.mpr (hg ?_)
    have hm : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith
  have h0 : (0 : ℝ) ≤ t := t.2.1
  have h1 : (0 : ℝ) ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  positivity

/-- Monotonicity preservation for Bernstein polynomials on `[0, 1]`: if $g : \mathbb{R} \to
\mathbb{R}$ is `Monotone`, then `unitInterval.bernsteinDerivMap m 0 g` is `Monotone` on
`unitInterval` under standard Lean axioms. -/
theorem monotone_bernsteinDerivMap_zero (m : ℕ) {g : ℝ → ℝ} (hg : Monotone g) :
    Monotone (unitInterval.bernsteinDerivMap m 0 g) := by
  have hdiff : Differentiable ℝ (unitInterval.bernsteinPoly m g) :=
    (unitInterval.contDiff_bernsteinPoly m g).differentiable one_ne_zero
  have hmono_on : MonotoneOn (unitInterval.bernsteinPoly m g) unitInterval := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun x hx ↦ ?_
    have hx_mem : x ∈ unitInterval := interior_subset hx
    simpa [unitInterval.bernsteinDerivMap_apply, iteratedDeriv_one] using
      bernsteinDerivMap_one_nonneg_of_monotone m hg ⟨x, hx_mem⟩
  intro x y hxy
  simpa [unitInterval.bernsteinDerivMap_apply] using hmono_on x.2 y.2 hxy

/-- Every sample path $t \mapsto B_m(Y_n; t)$ of `empiricalBernstein` is `Monotone` on `[0, 1]`
under standard Lean axioms (Section 2, final paragraph). -/
theorem monotone_empiricalBernstein {κ : Type*} [Fintype κ] [Nonempty κ] (m : ℕ)
    (x_sample : κ → ℝ) :
    Monotone (empiricalBernstein m x_sample) := by
  rw [empiricalBernstein_def]
  exact monotone_bernsteinDerivMap_zero m (monotone_empiricalCdfOfFintype x_sample)

/-- Every first-derivative sample path $t \mapsto B_m^{(1)}(Y_n; t)$ of `empiricalBernsteinDeriv`
is nonnegative on `[0, 1]` (a smooth random density approximant; Section 2, final paragraph) under
standard Lean axioms. -/
theorem empiricalBernsteinDeriv_one_nonneg {κ : Type*} [Fintype κ] [Nonempty κ] (m : ℕ)
    (x_sample : κ → ℝ) (t : unitInterval) :
    0 ≤ empiricalBernsteinDeriv m 1 x_sample t := by
  rw [empiricalBernsteinDeriv_def]
  exact bernsteinDerivMap_one_nonneg_of_monotone m (monotone_empiricalCdfOfFintype x_sample) t

end RandomOperatorsAndApplications

end Papers.arxiv_2508_13931
