module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Oprea, Alex Townsend, Yunan Yang,
   "The Distributional Koopman Operator for Random Dynamical Systems", arXiv:2504.11643,
   https://arxiv.org/abs/2504.11643, DOI: https://doi.org/10.1007/s00498-025-00423-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2504_11643.RandomDynamicalSystem
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import TauCeti.MeasureTheory.Measure.Support
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Random Measures and Hilbert Structure on Distributional Observables

This module formalizes under standard Lean axioms the random-measure sampling framework and the
probabilistic inner-product structure on Distributional Koopman Operator (DKO) observables in
Oprea, Townsend, and Yang (`arXiv:2504.11643`).

We establish the identification of the weak-$*$ Borel $\sigma$-algebra and the Giry $\sigma$-algebra
on `ProbabilityMeasure M` for Polish Borel spaces `M`, define random measures and their pushforward
laws $\mathbf{P} = \Lambda_\# \mathbb{P}$, construct set-theoretic bijections between $[0, 1]^d$
and $(\mathbb{Q}^d)^{\mathbb{N}}$, construct an explicit full-support continuous dense random
measure on any nonempty Polish Borel space, prove the Monte Carlo strong law of large numbers for
empirical averages of DKO observables, and construct the pre-Hilbert carrier `DKOHilbertObs P`
with its isometric linear embedding into $L^2(\mathbf{P})$.

## Main declarations

* `Papers.arxiv_2504_11643.borel_eq_measurableSpace_probabilityMeasure`, `RandomMeasure`,
  `RandomMeasure.law`, `IsPaperDenseRandomMeasure`, `IsContinuousDenseRandomMeasure`,
  `IsContinuousDenseRandomMeasure.isOpenPosMeasure_law`, `support_eq_univ_iff_isOpenPosMeasure`.
* `Papers.arxiv_2504_11643.exists_bijection_real_seq_rat`,
  `Papers.arxiv_2504_11643.exists_bijection_Icc_real`,
  `Papers.arxiv_2504_11643.exists_bijection_Icc_seq_rat`, `geometricNatProba`,
  `denseDiscreteRandomMeasure`, `isContinuousDenseRandomMeasure_denseDiscreteRandomMeasure`.
* `Papers.arxiv_2504_11643.empiricalLaw`, `integral_empiricalLaw`, `integral_sq_abs_empiricalLaw`,
  `not_tendsto_empiricalLaw_natCast`, `exists_mem_Icc_not_tendsto_empiricalLaw_of_surjective`,
  `tendsto_empirical_average_ae_of_isBoundedMeasurable`,
  `tendsto_empirical_average_dkoObservable_ae`, `tendsto_empirical_sq_dkoObservable_ae`.
* `Papers.arxiv_2504_11643.dkoInner`, `exists_paperDenseRandomMeasure_dkoInner_degenerate`,
  `dkoInner_self_eq_zero_iff`, `forall_dkoInner_self_eq_zero_imp_iff_isOpenPosMeasure`,
  `DKOHilbertObs`, and `DKOHilbertObs.toLp2`.

## Source correspondence

* Section 4.1: `borel_eq_measurableSpace_probabilityMeasure`,
  `RandomMeasure`, `RandomMeasure.law`.
* Section 4.2: `IsPaperDenseRandomMeasure`,
  `IsContinuousDenseRandomMeasure`, `IsContinuousDenseRandomMeasure.isOpenPosMeasure_law`,
  `support_eq_univ_iff_isOpenPosMeasure`, `exists_bijection_real_seq_rat`,
  `exists_bijection_Icc_real`, `exists_bijection_Icc_seq_rat`, `denseDiscreteRandomMeasure`,
  `not_tendsto_empiricalLaw_natCast`.
* Section 4.3 (`\eqref{eq:inner_product}`): `empiricalLaw`,
  `integral_sq_abs_empiricalLaw`, `tendsto_empirical_average_dkoObservable_ae`,
  `tendsto_empirical_sq_dkoObservable_ae`, `dkoInner`, `dkoInner_self_eq_zero_iff`,
  `forall_dkoInner_self_eq_zero_imp_iff_isOpenPosMeasure`, `DKOHilbertObs`,
  `DKOHilbertObs.toLp2`.

## Formalization Notes

* Section 4.2 (`\label{ex:empirical}`, line 548) of `arXiv:2504.11643` defines
  $\Lambda(x) = \lim_{m \to \infty} \frac{1}{m} \sum_{j=1}^m \delta_{y_j}$ for $y = f^{(d)}(x)$
  ranging over all sequences in $(\mathbb{Q}^d)^{\mathbb{N}}$ via a bijection $f^{(d)}$. Because
  $f^{(1)}$ is surjective onto $\mathbb{Q}^{\mathbb{N}}$, its range contains the unbounded sequence
  $y_j = j$, whose empirical averages have no weak-$*$ limit in $\mathcal{P}(\mathbb{R})$
  (`not_tendsto_empiricalLaw_natCast`, `exists_mem_Icc_not_tendsto_empiricalLaw_of_surjective`). An
  unconditional full-support dense random measure is constructed via a countable dense enumeration
  in `denseDiscreteRandomMeasure`.
* Section 4.2–4.3 (`\label{prop:inner_product}`, lines 529–532 and 593–605) of `arXiv:2504.11643`
  omits continuity of $\Lambda$ in the definition of a dense random measure; a measurable but
  discontinuous $\Lambda$ on $[0, 1]$ with uniform Lebesgue measure can have dense range on a null
  set while $\Lambda_\# \mathbb{P}$ collapses to a Dirac mass, making
  $\langle \cdot, \cdot \rangle_{\mathbf{P}}$ vanish on nonzero observables
  (`exists_paperDenseRandomMeasure_dkoInner_degenerate`). Adding continuity of $\Lambda$
  (`IsContinuousDenseRandomMeasure`) ensures open-positivity of $\mathbf{P}$, which characterizes
  definiteness of $\langle \cdot, \cdot \rangle_{\mathbf{P}}$
  (`forall_dkoInner_self_eq_zero_imp_iff_isOpenPosMeasure`).
-/

public section

open Filter MeasureTheory Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal Topology InnerProductSpace BoundedContinuousFunction Cardinal

namespace Papers.arxiv_2504_11643

/-! ### 1. Random Measures, Dense Random Measures, Bijections, and Full-Support Construction -/

section RandomMeasures

/-- On Polish Borel `M`, the weak-$*$ Borel and Giry $\sigma$-algebras on `ProbabilityMeasure M`
coincide. -/
theorem borel_eq_measurableSpace_probabilityMeasure (M : Type*) [TopologicalSpace M]
    [PolishSpace M] [MeasurableSpace M] [BorelSpace M] :
    borel (ProbabilityMeasure M) = (inferInstance : MeasurableSpace (ProbabilityMeasure M)) :=
  BorelSpace.measurable_eq.symm

/-- A random measure $\Lambda \colon (\Theta, \mathcal{F}, \mathbb{P}) \to \mathcal{P}(M)$. -/
structure RandomMeasure (Θ M : Type*) [MeasurableSpace Θ] [MeasurableSpace M] where
  /-- Parameter-space probability distribution $\mathbb{P}$ on `Θ`. -/
  ℙ : ProbabilityMeasure Θ
  /-- Measurable family of probability measures $\Lambda \colon \Theta \to \mathcal{P}(M)$. -/
  Λ : Θ → ProbabilityMeasure M
  /-- Giry measurability of `Λ`. -/
  measurable_Λ : Measurable Λ

attribute [fun_prop] RandomMeasure.measurable_Λ

namespace RandomMeasure

variable {Θ M : Type*} [MeasurableSpace Θ] [MeasurableSpace M] (rm : RandomMeasure Θ M)

/-- Pushforward probability law $\mathbf{P} = \Lambda_\# \mathbb{P}$ on `ProbabilityMeasure M`. -/
noncomputable def law : ProbabilityMeasure (ProbabilityMeasure M) := rm.ℙ.map rm.Λ

/-- Definitional unfolding of `RandomMeasure.law`. -/
theorem law_def : rm.law = rm.ℙ.map rm.Λ := by rfl

/-- Coercion of `rm.law` to `Measure (ProbabilityMeasure M)` is the measure pushforward of `rm.ℙ`
along `rm.Λ`. -/
@[simp, grind =]
theorem toMeasure_law :
    (rm.law : Measure (ProbabilityMeasure M)) = (rm.ℙ : Measure Θ).map rm.Λ := by rfl

/-- Evaluation of `rm.law` on a measurable subset `S` of `ProbabilityMeasure M`. -/
theorem law_apply {S : Set (ProbabilityMeasure M)} (hS : MeasurableSet S) :
    (rm.law : Measure (ProbabilityMeasure M)) S = (rm.ℙ : Measure Θ) (rm.Λ ⁻¹' S) := by
  rw [toMeasure_law, Measure.map_apply rm.measurable_Λ hS]

end RandomMeasure

section DensePredicates

variable {Θ M : Type*} [MeasurableSpace Θ] [MeasurableSpace M]
  [TopologicalSpace Θ] [TopologicalSpace M] [OpensMeasurableSpace M]

/-- Literal dense random measure condition: dense range of `rm.Λ` and full support of `rm.ℙ`. -/
def IsPaperDenseRandomMeasure (rm : RandomMeasure Θ M) : Prop :=
  DenseRange rm.Λ ∧ (rm.ℙ : Measure Θ).support = Set.univ

/-- Definitional unfolding of `IsPaperDenseRandomMeasure`. -/
theorem isPaperDenseRandomMeasure_def (rm : RandomMeasure Θ M) :
    IsPaperDenseRandomMeasure rm = (DenseRange rm.Λ ∧ (rm.ℙ : Measure Θ).support = Set.univ) := by
  rfl

/-- Logical equivalence unfolding `IsPaperDenseRandomMeasure`. -/
theorem isPaperDenseRandomMeasure_iff (rm : RandomMeasure Θ M) :
    IsPaperDenseRandomMeasure rm ↔ DenseRange rm.Λ ∧ (rm.ℙ : Measure Θ).support = Set.univ := by
  rfl

/-- Continuous dense random measure condition adding continuity of `rm.Λ`. -/
def IsContinuousDenseRandomMeasure (rm : RandomMeasure Θ M) : Prop :=
  DenseRange rm.Λ ∧ (rm.ℙ : Measure Θ).support = Set.univ ∧ Continuous rm.Λ

/-- Definitional unfolding of `IsContinuousDenseRandomMeasure`. -/
theorem isContinuousDenseRandomMeasure_def (rm : RandomMeasure Θ M) :
    IsContinuousDenseRandomMeasure rm =
      (DenseRange rm.Λ ∧ (rm.ℙ : Measure Θ).support = Set.univ ∧ Continuous rm.Λ) := by
  rfl

/-- Logical equivalence unfolding `IsContinuousDenseRandomMeasure`. -/
theorem isContinuousDenseRandomMeasure_iff (rm : RandomMeasure Θ M) :
    IsContinuousDenseRandomMeasure rm ↔
      DenseRange rm.Λ ∧ (rm.ℙ : Measure Θ).support = Set.univ ∧ Continuous rm.Λ := by
  rfl

/-- Every continuous dense random measure satisfies `IsPaperDenseRandomMeasure`. -/
theorem IsContinuousDenseRandomMeasure.isPaperDenseRandomMeasure {rm : RandomMeasure Θ M}
    (h : IsContinuousDenseRandomMeasure rm) : IsPaperDenseRandomMeasure rm :=
  ⟨h.1, h.2.1⟩

/-- If `rm` is a continuous dense random measure and open sets in `ProbabilityMeasure M` are
measurable, then `rm.law` is strictly positive on nonempty open sets. -/
theorem IsContinuousDenseRandomMeasure.isOpenPosMeasure_law
    [OpensMeasurableSpace (ProbabilityMeasure M)] {rm : RandomMeasure Θ M}
    (h : IsContinuousDenseRandomMeasure rm) :
    (rm.law : Measure (ProbabilityMeasure M)).IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := h.1.exists_mem_open hU hne
  rw [rm.law_apply hU.measurableSet]
  have hθ_supp : θ ∈ (rm.ℙ : Measure Θ).support := by simp [h.2.1]
  rw [Measure.support_eq_forall_isOpen] at hθ_supp
  exact (hθ_supp (rm.Λ ⁻¹' U) hθ (hU.preimage h.2.2)).ne'

/-- Under `IsContinuousDenseRandomMeasure`, the pushforward law `rm.law` has full topological
support `Set.univ`. -/
theorem IsContinuousDenseRandomMeasure.support_law_eq_univ
    [OpensMeasurableSpace (ProbabilityMeasure M)] {rm : RandomMeasure Θ M}
    (h : IsContinuousDenseRandomMeasure rm) :
    (rm.law : Measure (ProbabilityMeasure M)).support = Set.univ := by
  have := h.isOpenPosMeasure_law
  exact Measure.support_eq_univ

end DensePredicates

/-- A measure has full topological support `Set.univ` if and only if it is open-positive. -/
theorem support_eq_univ_iff_isOpenPosMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : μ.support = Set.univ ↔ μ.IsOpenPosMeasure := by
  refine ⟨fun hsupp ↦ ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩, fun _ ↦ Measure.support_eq_univ⟩
  have hx_supp : x ∈ μ.support := by simp [hsupp]
  rw [Measure.support_eq_forall_isOpen] at hx_supp
  exact (hx_supp U hx hU).ne'

/-- Existence of a set-theoretic bijection $\phi \colon \mathbb{R} \to \mathbb{Q}^{\mathbb{N}}$ via
$\aleph_0^{\aleph_0} = \mathfrak{c}$. -/
theorem exists_bijection_real_seq_rat :
    ∃ φ : ℝ → (ℕ → ℚ), Function.Bijective φ := by
  have hcard : #ℝ = #(ℕ → ℚ) := by
    rw [Cardinal.mk_real, ← Cardinal.power_def, Cardinal.mk_nat, Cardinal.mkRat,
      Cardinal.aleph0_power_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  exact ⟨e, e.bijective⟩

/-- Existence of a bijection $\alpha \colon [0, 1] \to \mathbb{R}$ via
$\#[0, 1] = \mathfrak{c} = \#\mathbb{R}$. -/
theorem exists_bijection_Icc_real :
    ∃ α : Set.Icc (0 : ℝ) 1 → ℝ, Function.Bijective α := by
  have hcard : #(Set.Icc (0 : ℝ) 1) = #ℝ :=
    (Cardinal.mk_Icc_real zero_lt_one).trans Cardinal.mk_real.symm
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  exact ⟨e, e.bijective⟩

/-- Coordinatewise composition yields a bijection $f^{(d)} \colon [0, 1]^d \to
(\mathbb{Q}^d)^{\mathbb{N}}$ from `(Fin d → Set.Icc (0 : ℝ) 1)` onto `(ℕ → Fin d → ℚ)`. -/
theorem exists_bijection_Icc_seq_rat (d : ℕ) :
    ∃ f : (Fin d → Set.Icc (0 : ℝ) 1) → (ℕ → Fin d → ℚ), Function.Bijective f := by
  obtain ⟨φ, hφ⟩ := exists_bijection_real_seq_rat
  obtain ⟨α, hα⟩ := exists_bijection_Icc_real
  let e1 : Set.Icc (0 : ℝ) 1 ≃ (ℕ → ℚ) :=
    (Equiv.ofBijective α hα).trans (Equiv.ofBijective φ hφ)
  let ed : (Fin d → Set.Icc (0 : ℝ) 1) ≃ (ℕ → Fin d → ℚ) :=
    (Equiv.arrowCongr (Equiv.refl (Fin d)) e1).trans (Equiv.piComm fun _ _ ↦ ℚ)
  exact ⟨ed, ed.bijective⟩

private theorem tsum_geometric_inv_two_succ : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Geometric probability distribution on `ℕ` assigning weight `2^{-(k + 1)}` to `k : ℕ`. -/
noncomputable def geometricNatProba : ProbabilityMeasure ℕ :=
  ⟨Measure.sum fun k : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac k, ⟨by
    simp [Measure.sum_apply _ MeasurableSet.univ, tsum_geometric_inv_two_succ]⟩⟩

private theorem geometricNatProba_singleton_ne_zero (k : ℕ) :
    (geometricNatProba : Measure ℕ) {k} ≠ 0 := by
  change (Measure.sum fun n : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n) {k} ≠ 0
  rw [Measure.sum_apply _ (measurableSet_singleton k)]
  exact mt tsum_eq_zero_iff.mp (not_forall.mpr ⟨k, by simp⟩)

/-- Concrete full-support discrete random measure on `Θ = ℕ` for any nonempty Polish Borel `M`. -/
noncomputable def denseDiscreteRandomMeasure (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] : RandomMeasure ℕ M :=
  let _ : Nonempty (ProbabilityMeasure M) := Nonempty.map diracProba ‹Nonempty M›
  { ℙ := geometricNatProba
    Λ := TopologicalSpace.denseSeq (ProbabilityMeasure M)
    measurable_Λ := measurable_of_countable _ }

/-- `denseDiscreteRandomMeasure M` satisfies `IsContinuousDenseRandomMeasure` on any nonempty
Polish Borel space `M`. -/
theorem isContinuousDenseRandomMeasure_denseDiscreteRandomMeasure (M : Type*)
    [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] :
    IsContinuousDenseRandomMeasure (denseDiscreteRandomMeasure M) := by
  let _ : Nonempty (ProbabilityMeasure M) := Nonempty.map diracProba ‹Nonempty M›
  refine ⟨TopologicalSpace.denseRange_denseSeq (ProbabilityMeasure M), ?_,
    continuous_of_discreteTopology⟩
  rw [Measure.support_eq_setOf_singleton_ne_zero]
  ext k
  simp [denseDiscreteRandomMeasure, geometricNatProba_singleton_ne_zero k]

/-- `denseDiscreteRandomMeasure M` satisfies `IsPaperDenseRandomMeasure` on any nonempty Polish
Borel space `M`. -/
theorem isPaperDenseRandomMeasure_denseDiscreteRandomMeasure (M : Type*)
    [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] :
    IsPaperDenseRandomMeasure (denseDiscreteRandomMeasure M) :=
  (isContinuousDenseRandomMeasure_denseDiscreteRandomMeasure M).isPaperDenseRandomMeasure

/-- The pushforward law `(denseDiscreteRandomMeasure M).law` is open-positive on
`ProbabilityMeasure M`. -/
instance isOpenPosMeasure_law_denseDiscreteRandomMeasure (M : Type*)
    [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] :
    ((denseDiscreteRandomMeasure M).law : Measure (ProbabilityMeasure M)).IsOpenPosMeasure :=
  (isContinuousDenseRandomMeasure_denseDiscreteRandomMeasure M).isOpenPosMeasure_law

end RandomMeasures

/-! ### 2. Empirical Measures, Monte Carlo SLLN, Inner Product on $H$, and Counterexamples -/

section InnerProductAndSLLN

private theorem isBoundedMeasurable_mul_real {X : Type*} [MeasurableSpace X] {f g : X → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun x ↦ f x * g x) := by
  obtain ⟨C₁, hC₁₀, hC₁⟩ := hf.exists_nonneg_bound
  obtain ⟨C₂, _, hC₂⟩ := hg.exists_nonneg_bound
  exact (isBoundedMeasurable_iff _).mpr ⟨hf.measurable.mul hg.measurable,
    ⟨C₁ * C₂, fun x ↦ (norm_mul _ _).trans_le
      (mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) hC₁₀)⟩⟩

/-- Empirical probability measure $\mathbf{P}_m = \frac{1}{m} \sum_{j < m} \delta_{\pi_j}$. -/
noncomputable def empiricalLaw {X : Type*} [MeasurableSpace X] {m : ℕ} (hm : 0 < m)
    (π : Fin m → X) : ProbabilityMeasure X :=
  ⟨(m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, Measure.dirac (π j), ⟨by
    simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)]⟩⟩

/-- Underlying measure of `empiricalLaw hm π`. -/
@[simp, grind =]
theorem toMeasure_empiricalLaw {X : Type*} [MeasurableSpace X] {m : ℕ}
    (hm : 0 < m) (π : Fin m → X) :
    (empiricalLaw hm π : Measure X) = (m : ℝ≥0∞)⁻¹ • ∑ j : Fin m, Measure.dirac (π j) := by
  rfl

/-- Integrating a measurable real function against `diracProba π₀` evaluates at `π₀`. -/
theorem integral_diracProba_of_measurable {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) (π₀ : X) : ∫ π, f π ∂(diracProba π₀ : Measure X) = f π₀ :=
  integral_dirac' f π₀ hf.stronglyMeasurable

/-- Integrating a bounded measurable function `f` against `empiricalLaw hm π` yields the sample
mean `(m : ℝ)⁻¹ * ∑ j, f (π j)`. -/
theorem integral_empiricalLaw {X : Type*} [MeasurableSpace X] {m : ℕ} (hm : 0 < m)
    (π : Fin m → X) {f : X → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ μ, f μ ∂(empiricalLaw hm π : Measure X) = (m : ℝ)⁻¹ * ∑ j : Fin m, f (π j) := by
  rw [toMeasure_empiricalLaw, integral_smul_measure,
    integral_finsetSum_measure (fun j _ ↦ hf.integrable _)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ integral_dirac' f (π j) hf.measurable.stronglyMeasurable

/-- Empirical second-moment identity $\frac{1}{m} \sum_j |h(\pi_j)|^2 = \int |h|^2\,d\mathbf{P}_m$
for a DKO observable `h`. -/
theorem integral_sq_abs_empiricalLaw {M : Type*} [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] {m : ℕ} (hm : 0 < m)
    (π : Fin m → ProbabilityMeasure M) (h : DKOObservable M) :
    (m : ℝ)⁻¹ * ∑ j : Fin m, |h (π j)| ^ 2 =
      ∫ μ, |h μ| ^ 2 ∂(empiricalLaw hm π : Measure (ProbabilityMeasure M)) := by
  have hb : IsBoundedMeasurable (fun μ : ProbabilityMeasure M ↦ |h μ| ^ 2) := by
    simpa [sq_abs, sq] using
      isBoundedMeasurable_mul_real (isBoundedMeasurable_bcf h) (isBoundedMeasurable_bcf h)
  exact (integral_empiricalLaw hm π hb).symm

/-- For the unbounded rational sequence `y_j = j`, the empirical probability measures
`empiricalLaw (Nat.succ_pos m) (fun j : Fin (m + 1) ↦ (((j : ℕ) : ℚ) : ℝ))` have no weak-$*$ limit
in `ProbabilityMeasure ℝ`. -/
theorem not_tendsto_empiricalLaw_natCast :
    ¬ ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (fun m : ℕ ↦
        empiricalLaw (Nat.succ_pos m) (fun j : Fin (m + 1) ↦ (((j : ℕ) : ℚ) : ℝ)))
        atTop (𝓝 μ) := by
  rintro ⟨μ, hμ⟩
  have hIic : Tendsto (fun N : ℕ ↦ (μ : Measure ℝ) (Set.Iic (N : ℝ))) atTop
      (𝓝 ((μ : Measure ℝ) Set.univ)) :=
    (MeasureTheory.tendsto_measure_Iic_atTop (μ : Measure ℝ)).comp tendsto_natCast_atTop_atTop
  rw [measure_univ] at hIic
  have hgt : ∀ᶠ N : ℕ in atTop, (2⁻¹ : ℝ≥0∞) < (μ : Measure ℝ) (Set.Iic (N : ℝ)) :=
    hIic.eventually (Ioi_mem_nhds (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
  obtain ⟨N, hN⟩ := hgt.exists
  let g : ℝ → ℝ := fun x ↦ max 0 (min 1 ((N : ℝ) + 1 - x))
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
  have hg_nn (x : ℝ) : 0 ≤ g x := le_max_left 0 _
  have hg_le (x : ℝ) : g x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hg_cont⟩ 2 fun x y ↦ by
    change dist (g x) (g y) ≤ 2
    rw [Real.dist_eq]
    calc
      |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ = g x + g y := by rw [abs_of_nonneg (hg_nn x), abs_of_nonneg (hg_nn y)]
      _ ≤ 1 + 1 := add_le_add (hg_le x) (hg_le y)
      _ = 2 := by norm_num
  have hf_pos : 0 < ∫ x, f x ∂(μ : Measure ℝ) := by
    have hind_int : Integrable ((Set.Iic (N : ℝ)).indicator fun _ : ℝ ↦ (1 : ℝ)) (μ : Measure ℝ) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    have hind_le (x : ℝ) : (Set.Iic (N : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) x ≤ f x := by
      by_cases hx : x ∈ Set.Iic (N : ℝ)
      · rw [Set.indicator_of_mem hx]
        have hxN : x ≤ N := hx
        have hmin : min (1 : ℝ) ((N : ℝ) + 1 - x) = 1 := min_eq_left (by linarith)
        change 1 ≤ max (0 : ℝ) (min 1 ((N : ℝ) + 1 - x))
        rw [hmin]
        exact le_max_right 0 1
      · rw [Set.indicator_of_notMem hx]
        exact hg_nn x
    have hpos_meas : 0 < ((μ : Measure ℝ) (Set.Iic (N : ℝ))).toReal :=
      ENNReal.toReal_pos (pos_of_gt hN).ne' (measure_ne_top _ _)
    have hmono := integral_mono hind_int ((isBoundedMeasurable_bcf f).integrable _) hind_le
    rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
      Measure.real_def] at hmono
    exact hpos_meas.trans_le hmono
  let emp : ℕ → ProbabilityMeasure ℝ := fun m ↦
    empiricalLaw (Nat.succ_pos m) (fun j : Fin (m + 1) ↦ (((j : ℕ) : ℚ) : ℝ))
  have hsum_le (m : ℕ) : ∑ k ∈ Finset.range (m + 1), f (k : ℝ) ≤ (N : ℝ) + 1 := by
    calc
      ∑ k ∈ Finset.range (m + 1), f (k : ℝ)
        = ∑ k ∈ (Finset.range (m + 1)).filter (· < N + 1), f (k : ℝ) +
            ∑ k ∈ (Finset.range (m + 1)).filter (¬ · < N + 1), f (k : ℝ) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ = ∑ k ∈ (Finset.range (m + 1)).filter (· < N + 1), f (k : ℝ) := by
          have hzero : ∑ k ∈ (Finset.range (m + 1)).filter (¬ · < N + 1), f (k : ℝ) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hge : (N : ℝ) + 1 ≤ k := by
                exact_mod_cast Nat.not_lt.mp (Finset.mem_filter.mp hk).2
              exact max_eq_left (min_le_of_right_le (by linarith))
          rw [hzero, add_zero]
      _ ≤ ∑ _k ∈ (Finset.range (m + 1)).filter (· < N + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ hg_le k
      _ ≤ ∑ _k ∈ Finset.range (N + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ zero_le_one)
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      _ = (N : ℝ) + 1 := by simp
  have hemp_zero : Tendsto (fun m : ℕ ↦ ∫ x, f x ∂(emp m : Measure ℝ)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ * ((N : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const ((N : ℝ) + 1)
    refine squeeze_zero (fun m ↦ integral_nonneg hg_nn) (fun m ↦ ?_) hupper
    rw [integral_empiricalLaw (Nat.succ_pos m) _ (isBoundedMeasurable_bcf f)]
    have hcast : (∑ j : Fin (m + 1), f (((j : ℕ) : ℚ) : ℝ)) =
        ∑ k ∈ Finset.range (m + 1), f (k : ℝ) := by
      simpa using Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (k : ℝ)) (m + 1)
    rw [hcast]
    exact mul_le_mul_of_nonneg_left (hsum_le m) (by positivity)
  have hemp_lim : Tendsto (fun m : ℕ ↦ ∫ x, f x ∂(emp m : Measure ℝ)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f
  exact hf_pos.ne' (tendsto_nhds_unique hemp_lim hemp_zero)

/-- For any surjection `f : Set.Icc (0 : ℝ) 1 → (ℕ → ℚ)`, there exists a parameter
`x ∈ [0, 1]` whose rational sequence `f x` has non-convergent empirical probability measures. -/
theorem exists_mem_Icc_not_tendsto_empiricalLaw_of_surjective
    {f : Set.Icc (0 : ℝ) 1 → (ℕ → ℚ)} (hf : Function.Surjective f) :
    ∃ x : Set.Icc (0 : ℝ) 1, ¬ ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (fun m : ℕ ↦
        empiricalLaw (Nat.succ_pos m) (fun j : Fin (m + 1) ↦ (f x j : ℝ))) atTop (𝓝 μ) := by
  obtain ⟨x, hx⟩ := hf (fun j : ℕ ↦ (j : ℚ))
  exact ⟨x, hx ▸ not_tendsto_empiricalLaw_natCast⟩

/-- Strong law of large numbers for bounded measurable real functionals along pairwise independent
identically distributed random variables `π` with law `P`. -/
theorem tendsto_empirical_average_ae_of_isBoundedMeasurable {X Ω_s : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω_s] (ℙ_s : ProbabilityMeasure Ω_s)
    (P : ProbabilityMeasure X) {π : ℕ → Ω_s → X}
    (hmeas : ∀ k, AEMeasurable (π k) (ℙ_s : Measure Ω_s))
    (hindep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (π i) (π j) (ℙ_s : Measure Ω_s))
    (hlaw : ∀ k, Measure.map (π k) (ℙ_s : Measure Ω_s) = (P : Measure X))
    {g : X → ℝ} (hg : IsBoundedMeasurable g) :
    ∀ᵐ ω ∂(ℙ_s : Measure Ω_s),
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, g (π j ω)) atTop
        (𝓝 (∫ μ, g μ ∂(P : Measure X))) := by
  let Z : ℕ → Ω_s → ℝ := fun k ω ↦ g (π k ω)
  have hident_π (k : ℕ) :
      ProbabilityTheory.IdentDistrib (π k) (π 0) (ℙ_s : Measure Ω_s) (ℙ_s : Measure Ω_s) :=
    ⟨hmeas k, hmeas 0, (hlaw k).trans (hlaw 0).symm⟩
  have hint_Z : Integrable (Z 0) (ℙ_s : Measure Ω_s) :=
    (integrable_map_measure hg.measurable.aestronglyMeasurable (hmeas 0)).mp
      ((hlaw 0).symm ▸ hg.integrable (P : Measure X))
  have hmean : ∫ ω, Z 0 ω ∂(ℙ_s : Measure Ω_s) = ∫ μ, g μ ∂(P : Measure X) := by
    rw [← hlaw 0, integral_map (hmeas 0) hg.measurable.aestronglyMeasurable]
  simpa only [Z, smul_eq_mul, hmean] using ProbabilityTheory.strong_law_ae Z hint_Z
    (fun _ _ hij ↦ (hindep hij).comp hg.measurable hg.measurable)
    (fun k ↦ (hident_π k).comp hg.measurable)

/-- Almost-sure convergence of empirical averages $\frac{1}{m} \sum_{j < m} f(\pi_j)$ of a DKO
observable `f` along pairwise independent samples with law `P`. -/
theorem tendsto_empirical_average_dkoObservable_ae {M Ω_s : Type*} [TopologicalSpace M]
    [PolishSpace M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace Ω_s]
    (ℙ_s : ProbabilityMeasure Ω_s) (P : ProbabilityMeasure (ProbabilityMeasure M))
    {π : ℕ → Ω_s → ProbabilityMeasure M}
    (hmeas : ∀ k, AEMeasurable (π k) (ℙ_s : Measure Ω_s))
    (hindep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (π i) (π j) (ℙ_s : Measure Ω_s))
    (hlaw : ∀ k, Measure.map (π k) (ℙ_s : Measure Ω_s) = (P : Measure (ProbabilityMeasure M)))
    (f : DKOObservable M) :
    ∀ᵐ ω ∂(ℙ_s : Measure Ω_s),
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, f (π j ω)) atTop
        (𝓝 (∫ μ, f μ ∂(P : Measure (ProbabilityMeasure M)))) :=
  tendsto_empirical_average_ae_of_isBoundedMeasurable ℙ_s P hmeas hindep hlaw
    (isBoundedMeasurable_bcf f)

/-- Almost-sure convergence of empirical squared norms $\frac{1}{m} \sum_{j < m} |h(\pi_j)|^2$ of
a DKO observable `h` to $\int |h(\mu)|^2\,d\mathbf{P}(\mu)$. -/
theorem tendsto_empirical_sq_dkoObservable_ae {M Ω_s : Type*} [TopologicalSpace M]
    [PolishSpace M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace Ω_s]
    (ℙ_s : ProbabilityMeasure Ω_s) (P : ProbabilityMeasure (ProbabilityMeasure M))
    {π : ℕ → Ω_s → ProbabilityMeasure M}
    (hmeas : ∀ k, AEMeasurable (π k) (ℙ_s : Measure Ω_s))
    (hindep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (π i) (π j) (ℙ_s : Measure Ω_s))
    (hlaw : ∀ k, Measure.map (π k) (ℙ_s : Measure Ω_s) = (P : Measure (ProbabilityMeasure M)))
    (h : DKOObservable M) :
    ∀ᵐ ω ∂(ℙ_s : Measure Ω_s),
      Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, |h (π j ω)| ^ 2) atTop
        (𝓝 (∫ μ, |h μ| ^ 2 ∂(P : Measure (ProbabilityMeasure M)))) := by
  have hb : IsBoundedMeasurable (fun μ : ProbabilityMeasure M ↦ |h μ| ^ 2) := by
    simpa [sq_abs, sq] using
      isBoundedMeasurable_mul_real (isBoundedMeasurable_bcf h) (isBoundedMeasurable_bcf h)
  exact tendsto_empirical_average_ae_of_isBoundedMeasurable ℙ_s P hmeas hindep hlaw hb

section DKOInnerBasic

variable {M : Type*} [MeasurableSpace M] [TopologicalSpace M] [OpensMeasurableSpace M]
  (P : ProbabilityMeasure (ProbabilityMeasure M))

/-- Bilinear pairing $\langle h_1, h_2 \rangle_{\mathbf{P}}$ on `DKOObservable M`. -/
noncomputable def dkoInner (h₁ h₂ : DKOObservable M) : ℝ :=
  ∫ π, h₁ π * h₂ π ∂(P : Measure (ProbabilityMeasure M))

/-- Definitional unfolding of `dkoInner`. -/
theorem dkoInner_def (h₁ h₂ : DKOObservable M) :
    dkoInner P h₁ h₂ = ∫ π, h₁ π * h₂ π ∂(P : Measure (ProbabilityMeasure M)) := by
  rfl

/-- Symmetry of `dkoInner P`. -/
theorem dkoInner_comm (h₁ h₂ : DKOObservable M) : dkoInner P h₁ h₂ = dkoInner P h₂ h₁ := by
  simp only [dkoInner_def, mul_comm]

/-- Left zero-annihilation of `dkoInner P`. -/
@[simp]
theorem dkoInner_zero_left (h : DKOObservable M) : dkoInner P 0 h = 0 := by
  simp [dkoInner_def]

/-- Right zero-annihilation of `dkoInner P`. -/
@[simp]
theorem dkoInner_zero_right (h : DKOObservable M) : dkoInner P h 0 = 0 := by
  simp [dkoInner_def]

/-- Additivity of `dkoInner P` in its first argument. -/
theorem dkoInner_add_left [OpensMeasurableSpace (ProbabilityMeasure M)]
    (h₁ h₂ h₃ : DKOObservable M) :
    dkoInner P (h₁ + h₂) h₃ = dkoInner P h₁ h₃ + dkoInner P h₂ h₃ := by
  simp only [dkoInner_def, add_apply, add_mul]
  exact integral_add
    ((isBoundedMeasurable_mul_real (isBoundedMeasurable_bcf h₁)
      (isBoundedMeasurable_bcf h₃)).integrable _)
    ((isBoundedMeasurable_mul_real (isBoundedMeasurable_bcf h₂)
      (isBoundedMeasurable_bcf h₃)).integrable _)

/-- Additivity of `dkoInner P` in its second argument. -/
theorem dkoInner_add_right [OpensMeasurableSpace (ProbabilityMeasure M)]
    (h₁ h₂ h₃ : DKOObservable M) :
    dkoInner P h₁ (h₂ + h₃) = dkoInner P h₁ h₂ + dkoInner P h₁ h₃ := by
  rw [dkoInner_comm P h₁, dkoInner_add_left, dkoInner_comm P h₂, dkoInner_comm P h₃]

/-- Real scalar homogeneity of `dkoInner P` in its first argument. -/
theorem dkoInner_smul_left (c : ℝ) (h₁ h₂ : DKOObservable M) :
    dkoInner P (c • h₁) h₂ = c * dkoInner P h₁ h₂ := by
  simp only [dkoInner_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul]

/-- Real scalar homogeneity of `dkoInner P` in its second argument. -/
theorem dkoInner_smul_right (c : ℝ) (h₁ h₂ : DKOObservable M) :
    dkoInner P h₁ (c • h₂) = c * dkoInner P h₁ h₂ := by
  rw [dkoInner_comm, dkoInner_smul_left, dkoInner_comm]

/-- Self-pairing formula $\langle h, h \rangle_{\mathbf{P}} = \int |h(\pi)|^2\,d\mathbf{P}(\pi)$. -/
theorem dkoInner_self_eq_integral_sq (h : DKOObservable M) :
    dkoInner P h h = ∫ π, |h π| ^ 2 ∂(P : Measure (ProbabilityMeasure M)) := by
  simp only [dkoInner_def, sq_abs, ← sq]

/-- Nonnegativity $\langle h, h \rangle_{\mathbf{P}} \ge 0$ of `dkoInner P`. -/
theorem dkoInner_self_nonneg (h : DKOObservable M) : 0 ≤ dkoInner P h h :=
  integral_nonneg fun π ↦ mul_self_nonneg (h π)

end DKOInnerBasic

/-! #### Counterexample to the literal discontinuous dense random measure statement -/

private noncomputable def linearDKOObs {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (ĥ : M →ᵇ ℝ) : DKOObservable M :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun π : ProbabilityMeasure M ↦ ∫ x, ĥ x ∂(π : Measure M),
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction ĥ⟩
    (2 * ‖ĥ‖) fun π₁ π₂ ↦ by
      have hle (π : ProbabilityMeasure M) : ‖∫ x, ĥ x ∂(π : Measure M)‖ ≤ ‖ĥ‖ := by
        simpa using norm_integral_le_of_norm_le_const (μ := (π : Measure M))
          (C := ‖ĥ‖) (ae_of_all _ ĥ.norm_coe_le_norm)
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (hle π₁) (hle π₂)).trans_eq (by ring))

private theorem linearDKOObs_dirac {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (ĥ : M →ᵇ ℝ) (x : M) :
    linearDKOObs ĥ (diracProba x) = ĥ x :=
  integral_diracProba_of_measurable ĥ.continuous.measurable x

private noncomputable def uniformSubtypeIcc01 : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨Measure.comap Subtype.val volume, ⟨by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Subtype.coe_image_univ, Real.volume_Icc]
    norm_num⟩⟩

private theorem support_uniformSubtypeIcc01 :
    (uniformSubtypeIcc01 : Measure (Set.Icc (0 : ℝ) 1)).support = Set.univ := by
  ext x
  simp only [mem_univ, iff_true]
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
  rw [isOpen_induced_iff] at hVo
  obtain ⟨W, hWo, rfl⟩ := hVo
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo x.1 hxV
  let a : ℝ := max 0 (x.1 - δ / 2)
  let b : ℝ := min 1 (x.1 + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [x.2.2]⟩, ⟨by linarith [x.2.1], by linarith⟩⟩
  have hsubIcc : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc (le_max_left 0 _) (min_le_left 1 _)
  have hsubW : Set.Icc a b ⊆ W := fun y hy ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right 0 (x.1 - δ / 2)).trans hy.1],
      by linarith [hy.2.trans (min_le_right 1 (x.1 + δ / 2))]⟩
  let S : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Icc a b
  have hSpos : 0 < (uniformSubtypeIcc01 : Measure (Set.Icc (0 : ℝ) 1)) S := by
    change 0 < Measure.comap Subtype.val volume S
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    have himg : Subtype.val '' S = Set.Icc a b := by
      ext y
      exact ⟨fun ⟨z, hz, heq⟩ ↦ heq ▸ hz, fun hy ↦ ⟨⟨y, hsubIcc hy⟩, hy, rfl⟩⟩
    rw [himg, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hSpos.trans_le (measure_mono fun z hz ↦ hVU (hsubW hz))

private def ratIcc01Set : Set (Set.Icc (0 : ℝ) 1) :=
  {x : Set.Icc (0 : ℝ) 1 | x.1 ∈ Set.range ((↑) : ℚ → ℝ)}

private noncomputable def unitFracIcc01 (k : ℕ) : ratIcc01Set :=
  ⟨⟨((k + 1 : ℕ) : ℝ)⁻¹, ⟨by positivity,
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 k)⟩⟩,
    ⟨((k + 1 : ℕ) : ℚ)⁻¹, by push_cast; rfl⟩⟩

private theorem unitFracIcc01_injective : Function.Injective unitFracIcc01 := fun _ _ hij ↦
  Nat.succ_injective (Nat.cast_injective
    (inv_injective (congrArg (fun z : ratIcc01Set ↦ z.1.1) hij)))

/-- Counterexample on `M = ℝ` and `Θ = [0, 1]` with uniform Lebesgue probability measure showing
that `IsPaperDenseRandomMeasure` without continuity of `Λ` allows `rm.law` to collapse to a point
mass, making `dkoInner rm.law` vanish on a nonzero observable in `DKOObservable ℝ`. -/
theorem exists_paperDenseRandomMeasure_dkoInner_degenerate :
    ∃ (rm : RandomMeasure (Set.Icc (0 : ℝ) 1) ℝ) (h : DKOObservable ℝ),
      IsPaperDenseRandomMeasure rm ∧
      rm.law = diracProba (diracProba (0 : ℝ)) ∧
      h ≠ 0 ∧ h (diracProba (Real.pi / 2)) = 1 ∧ dkoInner rm.law h h = 0 := by
  classical
  have hcnt : ratIcc01Set.Countable :=
    (Set.countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective
  let seq : ℕ → ProbabilityMeasure ℝ := TopologicalSpace.denseSeq (ProbabilityMeasure ℝ)
  let Λ : Set.Icc (0 : ℝ) 1 → ProbabilityMeasure ℝ := fun x ↦
    if hx : x ∈ ratIcc01Set then seq (Function.invFun unitFracIcc01 ⟨x, hx⟩)
    else diracProba (0 : ℝ)
  have hΛ_meas : Measurable Λ := by
    intro S _
    have hsplit : Λ ⁻¹' S = (ratIcc01Set ∩ Λ ⁻¹' S) ∪ (ratIcc01Setᶜ ∩ Λ ⁻¹' S) := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
      tauto
    rw [hsplit]
    refine MeasurableSet.union (hcnt.mono inter_subset_left).measurableSet ?_
    by_cases h0 : diracProba (0 : ℝ) ∈ S
    · rw [show ratIcc01Setᶜ ∩ Λ ⁻¹' S = ratIcc01Setᶜ by
        ext x
        simp only [mem_inter_iff, mem_compl_iff, mem_preimage, and_iff_left_iff_imp]
        intro hx
        simp [Λ, hx, h0]]
      exact hcnt.measurableSet.compl
    · rw [show ratIcc01Setᶜ ∩ Λ ⁻¹' S = ∅ by
        ext x
        simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_empty_iff_false,
          iff_false, not_and]
        intro hx
        simp [Λ, hx, h0]]
      exact MeasurableSet.empty
  let rm : RandomMeasure (Set.Icc (0 : ℝ) 1) ℝ := ⟨uniformSubtypeIcc01, Λ, hΛ_meas⟩
  have hDense : DenseRange Λ := by
    refine (TopologicalSpace.denseRange_denseSeq (ProbabilityMeasure ℝ)).mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨(unitFracIcc01 k).1, ?_⟩
    have hmem : (unitFracIcc01 k).1 ∈ ratIcc01Set := (unitFracIcc01 k).2
    simp only [Λ, hmem, ↓reduceDIte, Subtype.coe_eta]
    rw [Function.leftInverse_invFun unitFracIcc01_injective k]
  have hNull : (uniformSubtypeIcc01 : Measure (Set.Icc (0 : ℝ) 1)) ratIcc01Set = 0 := by
    change Measure.comap Subtype.val volume ratIcc01Set = 0
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    exact measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      ((Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume)
  have hΛ_ae : Λ =ᵐ[(uniformSubtypeIcc01 : Measure (Set.Icc (0 : ℝ) 1))]
      fun _ ↦ diracProba (0 : ℝ) := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hNull
    by_contra hxnot
    exact hx (by simp [Λ, hxnot])
  have hLaw : rm.law = diracProba (diracProba (0 : ℝ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [rm.toMeasure_law, Measure.map_congr hΛ_ae]
    ext S hS
    rw [Measure.map_apply measurable_const hS, diracProba_toMeasure_apply' _ hS]
    by_cases hmem : diracProba (0 : ℝ) ∈ S <;> simp [hmem]
  let sinBCF : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨Real.sin, Real.continuous_sin⟩ 2
    fun x y ↦ (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans
      ((add_le_add (Real.abs_sin_le_one x) (Real.abs_sin_le_one y)).trans_eq (by norm_num)))
  let h : DKOObservable ℝ := linearDKOObs sinBCF
  have hval_pi : h (diracProba (Real.pi / 2)) = 1 := by
    simpa [h, sinBCF] using (linearDKOObs_dirac sinBCF (Real.pi / 2)).trans Real.sin_pi_div_two
  have hval_zero : h (diracProba (0 : ℝ)) = 0 := by
    simpa [h, sinBCF] using (linearDKOObs_dirac sinBCF 0).trans Real.sin_zero
  have hne : h ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : DKOObservable ℝ ↦ f (diracProba (Real.pi / 2))) h0
    simp [hval_pi] at this
  have hInner : dkoInner rm.law h h = 0 := by
    rw [dkoInner_def, hLaw, integral_diracProba_of_measurable (f := fun π ↦ h π * h π)
      (h.continuous.mul h.continuous).measurable, hval_zero, mul_zero]
  exact ⟨rm, h, ⟨hDense, support_uniformSubtypeIcc01⟩, hLaw, hne, hval_pi, hInner⟩

/-! #### Repaired inner-product definiteness and isometric $L^2(\mathbf{P})$ embedding -/

/-- Under open-positivity of `P`, `dkoInner P h h = 0` holds if and only if `h = 0`. -/
theorem dkoInner_self_eq_zero_iff {M : Type*} [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] [OpensMeasurableSpace (ProbabilityMeasure M)]
    (P : ProbabilityMeasure (ProbabilityMeasure M))
    [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure] (h : DKOObservable M) :
    dkoInner P h h = 0 ↔ h = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hint := (isBoundedMeasurable_mul_real (isBoundedMeasurable_bcf h)
    (isBoundedMeasurable_bcf h)).integrable (P : Measure (ProbabilityMeasure M))
  have hae := (integral_eq_zero_iff_of_nonneg (fun π ↦ mul_self_nonneg (h π)) hint).mp h0
  have hfun := Measure.eq_of_ae_eq hae (h.continuous.mul h.continuous) continuous_const
  ext π
  exact mul_self_eq_zero.mp (congrFun hfun π)

/-- Exact characterization on Polish Borel `M`: `dkoInner P` is anisotropic on `DKOObservable M`
if and only if `P` is open-positive on `ProbabilityMeasure M`. -/
theorem forall_dkoInner_self_eq_zero_imp_iff_isOpenPosMeasure {M : Type*}
    [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    (P : ProbabilityMeasure (ProbabilityMeasure M)) :
    (∀ h : DKOObservable M, dkoInner P h h = 0 → h = 0) ↔
      (P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure := by
  refine ⟨fun hdef ↦ ⟨fun U hU ⟨π₀, hπ₀⟩ ↦ ?_⟩, fun _ h hh ↦ (dkoInner_self_eq_zero_iff P h).mp hh⟩
  intro hPU
  let _ : MetricSpace (ProbabilityMeasure M) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure M)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU π₀ hπ₀
  let f : ProbabilityMeasure M → ℝ := fun π ↦ max 0 (1 - dist π π₀ / r)
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
  have hf_nn (π : ProbabilityMeasure M) : 0 ≤ f π := le_max_left 0 _
  have hf_le (π : ProbabilityMeasure M) : f π ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg (dist_nonneg (x := π) (y := π₀)) hr.le])
  let bump : DKOObservable M := BoundedContinuousFunction.mkOfBound ⟨f, hf_cont⟩ 2 fun x y ↦ by
    change dist (f x) (f y) ≤ 2
    rw [Real.dist_eq]
    calc
      |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ = f x + f y := by rw [abs_of_nonneg (hf_nn x), abs_of_nonneg (hf_nn y)]
      _ ≤ 1 + 1 := add_le_add (hf_le x) (hf_le y)
      _ = 2 := by norm_num
  have hbump_π₀ : bump π₀ = 1 := by change max 0 (1 - dist π₀ π₀ / r) = 1; simp
  have hbump_ae : (fun π : ProbabilityMeasure M ↦ bump π * bump π) =ᵐ[(P : Measure _)] 0 := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun π hπ ↦ ?_) hPU
    by_contra hnotU
    have hge : r ≤ dist π π₀ := le_of_not_gt fun hlt ↦ hnotU (hball (Metric.mem_ball.mpr hlt))
    have hval : bump π = 0 := max_eq_left (by linarith [(one_le_div hr).mpr hge])
    exact hπ (by simp [hval])
  have hzero := hdef bump (by rw [dkoInner_def]; exact integral_eq_zero_of_ae hbump_ae)
  have := congrArg (fun g : DKOObservable M ↦ g π₀) hzero
  simp [hbump_π₀] at this

/-- Type wrapper around `DKOObservable M` carrying the pre-Hilbert norm and inner product of `P`. -/
structure DKOHilbertObs {M : Type*} [MeasurableSpace M] [TopologicalSpace M]
    [OpensMeasurableSpace M] (P : ProbabilityMeasure (ProbabilityMeasure M)) where
  /-- Wrap a bounded continuous observable into `DKOHilbertObs P`. -/
  ofObs ::
  /-- Underlying bounded continuous observable on `ProbabilityMeasure M`. -/
  toObs : DKOObservable M

namespace DKOHilbertObs

section Algebraic

variable {M : Type*} [MeasurableSpace M] [TopologicalSpace M] [OpensMeasurableSpace M]
  {P : ProbabilityMeasure (ProbabilityMeasure M)}

instance : FunLike (DKOHilbertObs P) (ProbabilityMeasure M) ℝ where
  coe h := h.toObs
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Pointwise extensionality for `DKOHilbertObs P`. -/
@[ext]
theorem ext {f g : DKOHilbertObs P} (h : ∀ π, f π = g π) : f = g :=
  DFunLike.ext f g h

/-- Equality of `DKOHilbertObs P` values from equality of underlying `DKOObservable M` fields. -/
theorem ext_toObs {f g : DKOHilbertObs P} (h : f.toObs = g.toObs) : f = g := by
  cases f
  cases g
  congr

/-- Unwrapping `ofObs h` recovers `h`. -/
@[simp]
theorem toObs_ofObs (h : DKOObservable M) : (ofObs (P := P) h).toObs = h := by rfl

/-- Rewrapping `h.toObs` recovers `h`. -/
theorem ofObs_toObs (h : DKOHilbertObs P) : ofObs (P := P) h.toObs = h := by
  cases h
  rfl

noncomputable instance : Zero (DKOHilbertObs P) := ⟨⟨0⟩⟩
noncomputable instance : Add (DKOHilbertObs P) := ⟨fun f g ↦ ⟨f.toObs + g.toObs⟩⟩
noncomputable instance : Neg (DKOHilbertObs P) := ⟨fun f ↦ ⟨-f.toObs⟩⟩
noncomputable instance : Sub (DKOHilbertObs P) := ⟨fun f g ↦ ⟨f.toObs - g.toObs⟩⟩
noncomputable instance : SMul ℕ (DKOHilbertObs P) := ⟨fun n f ↦ ⟨n • f.toObs⟩⟩
noncomputable instance : SMul ℤ (DKOHilbertObs P) := ⟨fun z f ↦ ⟨z • f.toObs⟩⟩
noncomputable instance : SMul ℝ (DKOHilbertObs P) := ⟨fun c f ↦ ⟨c • f.toObs⟩⟩

noncomputable instance : AddCommGroup (DKOHilbertObs P) where
  add_assoc a b c := ext_toObs (add_assoc a.toObs b.toObs c.toObs)
  zero_add a := ext_toObs (zero_add a.toObs)
  add_zero a := ext_toObs (add_zero a.toObs)
  nsmul n a := n • a
  nsmul_zero a := ext_toObs (zero_nsmul a.toObs)
  nsmul_succ n a := ext_toObs (succ_nsmul a.toObs n)
  neg_add_cancel a := ext_toObs (neg_add_cancel a.toObs)
  sub_eq_add_neg a b := ext_toObs (sub_eq_add_neg a.toObs b.toObs)
  zsmul z a := z • a
  zsmul_zero' a := ext_toObs (zero_zsmul a.toObs)
  zsmul_succ' n a := ext_toObs (SubNegMonoid.zsmul_succ' n a.toObs)
  zsmul_neg' n a := ext_toObs (SubNegMonoid.zsmul_neg' n a.toObs)
  add_comm a b := ext_toObs (add_comm a.toObs b.toObs)

noncomputable instance : Module ℝ (DKOHilbertObs P) where
  one_smul a := ext_toObs (one_smul ℝ a.toObs)
  mul_smul c d a := ext_toObs (mul_smul c d a.toObs)
  smul_zero c := ext_toObs (smul_zero c)
  smul_add c a b := ext_toObs (smul_add c a.toObs b.toObs)
  add_smul c d a := ext_toObs (add_smul c d a.toObs)
  zero_smul a := ext_toObs (zero_smul ℝ a.toObs)

/-- Linear equivalence identifying `DKOObservable M` with `DKOHilbertObs P`. -/
@[expose] noncomputable def ofObsLinearEquiv (P : ProbabilityMeasure (ProbabilityMeasure M)) :
    DKOObservable M ≃ₗ[ℝ] DKOHilbertObs P :=
  { toFun := ofObs, invFun := toObs, left_inv := fun _ ↦ rfl, right_inv := ofObs_toObs,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

noncomputable instance : Inner ℝ (DKOHilbertObs P) := ⟨fun h₁ h₂ ↦ dkoInner P h₁.toObs h₂.toObs⟩

/-- Inner-product unfolding on `DKOHilbertObs P` via `dkoInner P`. -/
@[simp, grind =]
theorem inner_def (h₁ h₂ : DKOHilbertObs P) :
    ⟪h₁, h₂⟫_ℝ = dkoInner P h₁.toObs h₂.toObs := by rfl

end Algebraic

section InnerProduct

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  [BorelSpace (ProbabilityMeasure M)] (P : ProbabilityMeasure (ProbabilityMeasure M))

/-- Linear map sending `DKOHilbertObs P` into `Lp ℝ 2 (P : Measure (ProbabilityMeasure M))`. -/
@[expose] noncomputable def toLpLinear :
    DKOHilbertObs P →ₗ[ℝ] Lp ℝ 2 (P : Measure (ProbabilityMeasure M)) :=
  (BoundedContinuousFunction.toLp 2 (P : Measure (ProbabilityMeasure M)) ℝ).toLinearMap.comp
    (ofObsLinearEquiv P).symm.toLinearMap

/-- `toLpLinear P` intertwines `dkoInner P` with the $L^2(\mathbf{P})$ inner product. -/
theorem inner_toLpLinear (h₁ h₂ : DKOHilbertObs P) :
    ⟪toLpLinear P h₁, toLpLinear P h₂⟫_ℝ = dkoInner P h₁.toObs h₂.toObs := by
  change ⟪BoundedContinuousFunction.toLp 2 (P : Measure _) ℝ h₁.toObs,
      BoundedContinuousFunction.toLp 2 (P : Measure _) ℝ h₂.toObs⟫_ℝ = _
  simpa [dkoInner_def, mul_comm] using
    BoundedContinuousFunction.inner_toLp (P : Measure (ProbabilityMeasure M)) h₁.toObs h₂.toObs

/-- Under open-positivity of `P`, `toLpLinear P` is injective on `DKOHilbertObs P`. -/
theorem toLpLinear_injective [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure] :
    Function.Injective (toLpLinear P) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro h hh
  have h0 : ⟪toLpLinear P h, toLpLinear P h⟫_ℝ = 0 := by
    rw [LinearMap.mem_ker.mp hh, inner_zero_left]
  rw [inner_toLpLinear, dkoInner_self_eq_zero_iff P h.toObs] at h0
  exact ext_toObs h0

/-- Induced `L^2(P)` norm structure on `DKOHilbertObs P` when `P` is open-positive. -/
noncomputable instance instNormedAddCommGroup
    [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure] :
    NormedAddCommGroup (DKOHilbertObs P) :=
  NormedAddCommGroup.induced (DKOHilbertObs P) (Lp ℝ 2 (P : Measure (ProbabilityMeasure M)))
    (toLpLinear P) (toLpLinear_injective P)

/-- Real pre-Hilbert `InnerProductSpace` structure on `DKOHilbertObs P` when `P` is open-positive.
-/
noncomputable instance instInnerProductSpace
    [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure] :
    InnerProductSpace ℝ (DKOHilbertObs P) where
  norm_smul_le c h := by
    change ‖toLpLinear P (c • h)‖ ≤ ‖c‖ * ‖toLpLinear P h‖
    rw [LinearMap.map_smul, norm_smul]
  norm_sq_eq_re_inner h := by
    change ‖toLpLinear P h‖ ^ 2 = dkoInner P h.toObs h.toObs
    rw [← real_inner_self_eq_norm_sq, inner_toLpLinear]
  conj_inner_symm h₁ h₂ := dkoInner_comm P h₂.toObs h₁.toObs
  add_left h₁ h₂ h₃ := dkoInner_add_left P h₁.toObs h₂.toObs h₃.toObs
  smul_left h₁ h₂ c := dkoInner_smul_left P c h₁.toObs h₂.toObs

/-- Explicit formula `‖h‖ = √(dkoInner P h.toObs h.toObs)` on `DKOHilbertObs P`. -/
theorem norm_eq_sqrt_dkoInner [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure]
    (h : DKOHilbertObs P) : ‖h‖ = √(dkoInner P h.toObs h.toObs) := by
  rw [← Real.sqrt_sq (norm_nonneg h), ← real_inner_self_eq_norm_sq, inner_def]

/-- Isometric linear embedding of `DKOHilbertObs P` into `Lp ℝ 2 (P : Measure _)`. -/
noncomputable def toLp2 [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure] :
    DKOHilbertObs P →ₗᵢ[ℝ] Lp ℝ 2 (P : Measure (ProbabilityMeasure M)) :=
  { toLinearMap := toLpLinear P, norm_map' := fun _ ↦ rfl }

/-- `toLp2 P` preserves inner products with `dkoInner P`. -/
theorem inner_toLp2 [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure]
    (h₁ h₂ : DKOHilbertObs P) : ⟪toLp2 P h₁, toLp2 P h₂⟫_ℝ = dkoInner P h₁.toObs h₂.toObs :=
  inner_toLpLinear P h₁ h₂

end InnerProduct

end DKOHilbertObs
end InnerProductAndSLLN

end Papers.arxiv_2504_11643
