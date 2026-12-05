module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.Mixing
public import PaperLib.Statistics.TimeSeries.MixingCovariance
public import PaperLib.Statistics.TimeSeries.MixingMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Volkonskii–Rozanov $\beta$-Mixing, Conditional Discrepancies, and Davydov Inequalities

This module formalizes the absolute regularity ($\beta$-mixing) coefficient and triangular-array
mixing framework for locally stationary functional time series, together with its conditional
probability discrepancy representation, quantitative hierarchy with $\alpha$- and $\phi$-mixing,
and Davydov $L^p$–$L^q$ covariance inequalities under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2504.06453».IsFiniteMeasurablePartition`: finite measurable partitions of a
  sample space with respect to a sub-$\sigma$-algebra.
- `Papers.«arxiv-2504.06453».betaMixing`: Volkonskii–Rozanov absolute regularity ($\beta$-mixing)
  coefficient between two sub-$\sigma$-algebras on an arbitrary measurable space.
- `Papers.«arxiv-2504.06453».two_mul_alphaMixing_le_betaMixing`,
  `Papers.«arxiv-2504.06453».betaMixing_le_phiMixing`,
  `Papers.«arxiv-2504.06453».betaMixing_le_one`,
  `Papers.«arxiv-2504.06453».betaMixing_eq_zero_iff_indep`: mixing hierarchy
  $2\alpha \le \beta \le \phi \le 1$ and characterization of independence.
- `Papers.«arxiv-2504.06453».integral_abs_sub_condExp_indicator_le_betaMixing`,
  `Papers.«arxiv-2504.06453».betaMixing_generateFrom_partition_left`,
  `Papers.«arxiv-2504.06453».betaMixing_generateFrom_partitions`: conditional-probability
  discrepancy bound and exact equivalence with $\mathbb{E}[\sup_{C \in \mathcal{C}}
  |\mathbb{P}(C) - \mathbb{P}(C \mid \mathcal{B})|]$ on finite-partition sub-$\sigma$-algebras.
- `Papers.«arxiv-2504.06453».abs_covariance_le_two_mul_betaMixing`,
  `Papers.«arxiv-2504.06453».abs_covariance_le_eight_mul_betaMixing_rpow`,
  `Papers.«arxiv-2504.06453».abs_covariance_le_eight_mul_betaMixing_rpow_self`: bounded and
  Davydov $L^p$–$L^q$ covariance inequalities with sharp constant $2$ and Davydov constant $8$.
- `Papers.«arxiv-2504.06453».rowPastSigma`, `Papers.«arxiv-2504.06453».rowFutureSigma`,
  `Papers.«arxiv-2504.06453».rowBetaMixing`, `Papers.«arxiv-2504.06453».arrayBetaMixing`,
  `Papers.«arxiv-2504.06453».IsBetaMixingArray`: finite-horizon and triangular-array
  $\beta$-mixing coefficients, coordinate projection monotonicity, and independence vanishing.

## Source correspondence

Corresponds to `wasslsfts.tex` (`arXiv:2504.06453v1`):

- Section 2.4, Definition 2 (`\label{def: mixing}`, lines 278–285): `betaMixing`,
  `integral_abs_sub_condExp_indicator_le_betaMixing`, `betaMixing_generateFrom_partition_left`,
  `rowPastSigma`, `rowFutureSigma`, `rowBetaMixing`, `arrayBetaMixing`, `IsBetaMixingArray`.
- Appendix C.3, Proof of Proposition 5 (`\label{eqn: cov within blocks}`, lines 1161–1167):
  `betaMixing_comap_comp_le_rowBetaMixing`, `abs_covariance_le_eight_mul_betaMixing_rpow_self`,
  `abs_covariance_comp_le_eight_mul_rowBetaMixing_rpow_self`.

## Formalization notes

None in this module (note that in general non-atomic probability spaces the uncountable pointwise
supremum $\sup_{C \in \mathcal{C}} |\mathbb{P}(C) - \mathbb{P}(C \mid \mathcal{B})(\omega)|$ need
not be measurable across arbitrary conditional-probability versions; formalizing $\beta(\mathcal{B},
\mathcal{C})$ via the standard Volkonskii–Rozanov finite-partition supremum avoids all topological
or countability restrictions while agreeing identically on finite-partition $\sigma$-algebras and
dominating $\mathbb{E}[|\mathbb{P}(C) - \mathbb{P}(C \mid \mathcal{B})|]$ for every $C \in
\mathcal{C}$).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_06453

/-! ### 1. Finite measurable partitions -/

section FinitePartitions

variable {Ω : Type*}

/-- A finite family `P : Fin n → Set Ω` is a measurable partition of `Ω` with respect to a
measurable space structure `m` if its cells are `m`-measurable, pairwise disjoint, and cover
`Set.univ`. -/
def IsFiniteMeasurablePartition (m : MeasurableSpace Ω) {n : ℕ} (P : Fin n → Set Ω) : Prop :=
  (∀ i, MeasurableSet[m] (P i)) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    (⋃ i, P i) = Set.univ

/-- Definitional unfolding of `IsFiniteMeasurablePartition`. -/
lemma isFiniteMeasurablePartition_def (m : MeasurableSpace Ω) {n : ℕ} (P : Fin n → Set Ω) :
    IsFiniteMeasurablePartition m P = ((∀ i, MeasurableSet[m] (P i)) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ) := rfl

/-- Characterization of `IsFiniteMeasurablePartition`. -/
@[simp, grind =]
lemma isFiniteMeasurablePartition_iff {m : MeasurableSpace Ω} {n : ℕ} {P : Fin n → Set Ω} :
    IsFiniteMeasurablePartition m P ↔ (∀ i, MeasurableSet[m] (P i)) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ := Iff.rfl

/-- Coarsening/refining monotonicity: a `m₁`-measurable partition is `m₂`-measurable whenever
`m₁ ≤ m₂`. -/
lemma IsFiniteMeasurablePartition.mono {m₁ m₂ : MeasurableSpace Ω} {n : ℕ} {P : Fin n → Set Ω}
    (hP : IsFiniteMeasurablePartition m₁ P) (hm : m₁ ≤ m₂) : IsFiniteMeasurablePartition m₂ P :=
  ⟨fun i ↦ hm (P i) (hP.1 i), hP.2.1, hP.2.2⟩

/-- On an empty sample space, the empty family `Fin 0 → Set Ω` is a measurable partition. -/
lemma isFiniteMeasurablePartition_fin_zero [IsEmpty Ω] (m : MeasurableSpace Ω) :
    IsFiniteMeasurablePartition m (Fin.elim0 : Fin 0 → Set Ω) :=
  ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, Set.eq_univ_of_forall isEmptyElim⟩

/-- Any measurable partition of a nonempty space has at least one cell. -/
lemma IsFiniteMeasurablePartition.pos [Nonempty Ω] {m : MeasurableSpace Ω} {n : ℕ}
    {P : Fin n → Set Ω} (hP : IsFiniteMeasurablePartition m P) : 0 < n := by
  by_contra h0
  have hn : n = 0 := Nat.eq_zero_of_not_pos h0; subst hn
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  have hmem : ω ∈ ⋃ i : Fin 0, P i := by rw [hP.2.2]; trivial
  simp at hmem

/-- The trivial one-cell partition `fun _ : Fin 1 ↦ Set.univ` is a measurable partition. -/
lemma isFiniteMeasurablePartition_univ (m : MeasurableSpace Ω) :
    IsFiniteMeasurablePartition m (fun _ : Fin 1 ↦ (Set.univ : Set Ω)) :=
  ⟨fun _ ↦ @MeasurableSet.univ Ω m, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    by ext ω; simp⟩

/-- Binary measurable partition `![A, Aᶜ]` associated with a measurable event `A`. -/
lemma isFiniteMeasurablePartition_pair {m : MeasurableSpace Ω} {A : Set Ω}
    (hA : MeasurableSet[m] A) : IsFiniteMeasurablePartition m ![A, Aᶜ] := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [hA, hA.compl], fun i j hij ↦ ?_, Set.ext fun ω ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [disjoint_compl_right, disjoint_compl_left]
  · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hω : ω ∈ A <;> [exact ⟨0, by simpa using hω⟩; exact ⟨1, by simpa using hω⟩]

/-- Common refinement of two finite measurable partitions `P : Fin m → Set Ω` and
`Q : Fin n → Set Ω`, indexed by `Fin (m * n)` via `finProdFinEquiv`. -/
lemma isFiniteMeasurablePartition_inter {mΩ : MeasurableSpace Ω} {m n : ℕ}
    {P : Fin m → Set Ω} {Q : Fin n → Set Ω}
    (hP : IsFiniteMeasurablePartition mΩ P) (hQ : IsFiniteMeasurablePartition mΩ Q) :
    IsFiniteMeasurablePartition mΩ
      (fun k : Fin (m * n) ↦ P (finProdFinEquiv.symm k).1 ∩ Q (finProdFinEquiv.symm k).2) := by
  refine ⟨fun k ↦ @MeasurableSet.inter Ω mΩ _ _ (hP.1 _) (hQ.1 _), ?_, ?_⟩
  · intro k₁ k₂ hk
    have hp : finProdFinEquiv.symm k₁ ≠ finProdFinEquiv.symm k₂ :=
      fun h ↦ hk (finProdFinEquiv.symm.injective h)
    rcases ne_or_eq (finProdFinEquiv.symm k₁).1 (finProdFinEquiv.symm k₂).1 with h1 | h1
    · exact (hP.2.1 h1).mono Set.inter_subset_left Set.inter_subset_left
    · have h2 : (finProdFinEquiv.symm k₁).2 ≠ (finProdFinEquiv.symm k₂).2 :=
        fun h2 ↦ hp (Prod.ext h1 h2)
      exact (hQ.2.1 h2).mono Set.inter_subset_right Set.inter_subset_right
  · ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_univ, iff_true]
    have hωP : ω ∈ ⋃ i, P i := by rw [hP.2.2]; trivial
    have hωQ : ω ∈ ⋃ j, Q j := by rw [hQ.2.2]; trivial
    rw [Set.mem_iUnion] at hωP hωQ
    rcases hωP with ⟨i, hi⟩
    rcases hωQ with ⟨j, hj⟩
    exact ⟨finProdFinEquiv (i, j), by simp [hi, hj]⟩

/-- Finite additivity of `μ.real` along a finite measurable partition intersected with a
measurable event `A`. -/
lemma IsFiniteMeasurablePartition.sum_measureReal_inter {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {P : Fin n → Set Ω} (hP : IsFiniteMeasurablePartition m P) (hm : m ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet A) :
    (∑ i : Fin n, μ.real (A ∩ P i)) = μ.real A := by
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (A ∩ P i) :=
    fun i _ ↦ hA.inter (hm (P i) (hP.1 i))
  have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i ↦ A ∩ P i) :=
    fun i _ j _ hij ↦ (hP.2.1 hij).mono Set.inter_subset_right Set.inter_subset_right
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin n)), A ∩ P i) = A := by
    ext ω
    simp only [Finset.mem_univ, Set.iUnion_true, ← Set.inter_iUnion, hP.2.2, Set.inter_univ]
  rw [← measureReal_biUnion_finset hdisj hmeas, hunion]

/-- Symmetric form `∑ i, μ.real (P i ∩ A) = μ.real A` of finite partition additivity. -/
lemma IsFiniteMeasurablePartition.sum_measureReal_inter_left {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {P : Fin n → Set Ω} (hP : IsFiniteMeasurablePartition m P) (hm : m ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet A) :
    (∑ i : Fin n, μ.real (P i ∩ A)) = μ.real A := by
  simp_rw [Set.inter_comm _ A]
  exact hP.sum_measureReal_inter hm hA

/-- Total real mass of a finite measurable partition equals `μ.real Set.univ`. -/
lemma IsFiniteMeasurablePartition.sum_measureReal {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {P : Fin n → Set Ω} (hP : IsFiniteMeasurablePartition m P) (hm : m ≤ mΩ) :
    (∑ i : Fin n, μ.real (P i)) = μ.real Set.univ := by
  simpa using hP.sum_measureReal_inter hm MeasurableSet.univ

private lemma IsFiniteMeasurablePartition.sum_sub_mul_biUnion {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {P : Fin n → Set Ω} (hP : IsFiniteMeasurablePartition m P) (hm : m ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet A) (J : Finset (Fin n)) :
    (∑ j ∈ J, (μ.real (A ∩ P j) - μ.real A * μ.real (P j))) =
      μ.real (A ∩ ⋃ j ∈ J, P j) - μ.real A * μ.real (⋃ j ∈ J, P j) := by
  have hdisjP : (J : Set (Fin n)).PairwiseDisjoint P := fun _ _ _ _ hj ↦ hP.2.1 hj
  have hdisjAP : (J : Set (Fin n)).PairwiseDisjoint (fun j ↦ A ∩ P j) :=
    fun _ _ _ _ hj ↦ (hP.2.1 hj).mono Set.inter_subset_right Set.inter_subset_right
  have hmeasP : ∀ j ∈ J, MeasurableSet (P j) := fun j _ ↦ hm (P j) (hP.1 j)
  have hmeasAP : ∀ j ∈ J, MeasurableSet (A ∩ P j) := fun j hj ↦ hA.inter (hmeasP j hj)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← measureReal_biUnion_finset hdisjP hmeasP,
    Set.inter_iUnion₂, measureReal_biUnion_finset hdisjAP hmeasAP]

private lemma IsFiniteMeasurablePartition.sum_sub_mul_eq_zero {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {P : Fin n → Set Ω} (hP : IsFiniteMeasurablePartition m P) (hm : m ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet A) :
    (∑ j : Fin n, (μ.real (A ∩ P j) - μ.real A * μ.real (P j))) = 0 := by
  rw [Finset.sum_sub_distrib, hP.sum_measureReal_inter hm hA, ← Finset.mul_sum,
    hP.sum_measureReal hm, probReal_univ, mul_one, sub_self]

end FinitePartitions

/-! ### 2. Volkonskii–Rozanov $\beta$-mixing coefficient and mixing hierarchy -/

section BetaMixing

variable {Ω : Type*}

/-- Volkonskii–Rozanov absolute regularity ($\beta$-mixing) coefficient between `mB` and `mC`
with respect to `μ`: $\sup \frac{1}{2} \sum_{i, j} |\mu(B_i \cap C_j) - \mu(B_i)\mu(C_j)|$
over finite `mB`- and `mC`-measurable partitions `{B_i}` and `{C_j}`. -/
noncomputable def betaMixing (mB mC : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ (m n : ℕ) (B : Fin m → Set Ω) (C : Fin n → Set Ω),
    IsFiniteMeasurablePartition mB B ∧ IsFiniteMeasurablePartition mC C ∧
    r = (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin n,
      |μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)|}

/-- Definitional equality for `betaMixing`. -/
lemma betaMixing_def (mB mC : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    betaMixing mB mC μ =
      sSup {r : ℝ | ∃ (m n : ℕ) (B : Fin m → Set Ω) (C : Fin n → Set Ω),
        IsFiniteMeasurablePartition mB B ∧ IsFiniteMeasurablePartition mC C ∧
        r = (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin n,
          |μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)|} :=
  rfl

/-- The defining set of `betaMixing mB mC μ` is always nonempty. -/
lemma nonempty_betaMixing_set (mB mC : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    {r : ℝ | ∃ (m n : ℕ) (B : Fin m → Set Ω) (C : Fin n → Set Ω),
      IsFiniteMeasurablePartition mB B ∧ IsFiniteMeasurablePartition mC C ∧
      r = (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin n,
        |μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)|}.Nonempty := by
  by_cases hΩ : Nonempty Ω
  · exact ⟨_, 1, 1, fun _ ↦ Set.univ, fun _ ↦ Set.univ,
      isFiniteMeasurablePartition_univ mB, isFiniteMeasurablePartition_univ mC, rfl⟩
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    exact ⟨0, 0, 0, Fin.elim0, Fin.elim0,
      isFiniteMeasurablePartition_fin_zero mB, isFiniteMeasurablePartition_fin_zero mC, by simp⟩

private lemma half_sum_abs_inter_sub_mul_le {mB mC : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ) {m n : ℕ}
    {B : Fin m → Set Ω} {C : Fin n → Set Ω}
    (hB : IsFiniteMeasurablePartition mB B) (hC : IsFiniteMeasurablePartition mC C) :
    (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin n,
        |μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)|) ≤
      (1 / 2 : ℝ) * (μ.real Set.univ + μ.real Set.univ * μ.real Set.univ) := by
  have hterm : ∀ i j, |μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)| ≤
      μ.real (B i ∩ C j) + μ.real (B i) * μ.real (C j) := fun i j ↦
    (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg measureReal_nonneg,
        abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)])
  have hsum_le : (∑ i : Fin m, ∑ j : Fin n,
      |μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)|) ≤
      (∑ i : Fin m, ∑ j : Fin n, μ.real (B i ∩ C j)) +
        ∑ i : Fin m, ∑ j : Fin n, μ.real (B i) * μ.real (C j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun j _ ↦ hterm i j).trans_eq
      Finset.sum_add_distrib
  have hsum1 : (∑ i : Fin m, ∑ j : Fin n, μ.real (B i ∩ C j)) = μ.real Set.univ :=
    (Finset.sum_congr rfl fun i _ ↦ hC.sum_measureReal_inter hmC (hmB (B i) (hB.1 i))).trans
      (hB.sum_measureReal hmB)
  have hsum2 : (∑ i : Fin m, ∑ j : Fin n, μ.real (B i) * μ.real (C j)) =
      μ.real Set.univ * μ.real Set.univ := by
    simp_rw [← Finset.mul_sum, hC.sum_measureReal hmC, ← Finset.sum_mul, hB.sum_measureReal hmB]
  linarith

/-- Under a finite measure `μ` and sub-$\sigma$-algebras `mB ≤ mΩ`, `mC ≤ mΩ`, the defining set
of `betaMixing mB mC μ` is bounded above. -/
lemma bddAbove_betaMixing_set {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ) :
    BddAbove {r : ℝ | ∃ (m n : ℕ) (B : Fin m → Set Ω) (C : Fin n → Set Ω),
      IsFiniteMeasurablePartition mB B ∧ IsFiniteMeasurablePartition mC C ∧
      r = (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin n,
        |μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)|} :=
  ⟨(1 / 2 : ℝ) * (μ.real Set.univ + μ.real Set.univ * μ.real Set.univ),
    fun _ ⟨_, _, _, _, hB, hC, hr⟩ ↦ hr ▸ half_sum_abs_inter_sub_mul_le hmB hmC hB hC⟩

/-- Any pair of finite measurable partitions of `mB` and `mC` gives a lower bound on
`betaMixing mB mC μ`. -/
lemma le_betaMixing {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ)
    {m n : ℕ} {B : Fin m → Set Ω} {C : Fin n → Set Ω}
    (hB : IsFiniteMeasurablePartition mB B) (hC : IsFiniteMeasurablePartition mC C) :
    (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin n,
      |μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)|) ≤ betaMixing mB mC μ :=
  le_csSup (bddAbove_betaMixing_set hmB hmC) ⟨m, n, B, C, hB, hC, rfl⟩

/-- Least-upper-bound characterization of `betaMixing mB mC μ ≤ c` for sub-$\sigma$-algebras of a
finite measure space. -/
lemma betaMixing_le_iff {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ) {c : ℝ} :
    betaMixing mB mC μ ≤ c ↔
      ∀ (m n : ℕ) (B : Fin m → Set Ω) (C : Fin n → Set Ω),
        IsFiniteMeasurablePartition mB B → IsFiniteMeasurablePartition mC C →
          (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin n,
            |μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)|) ≤ c := by
  rw [betaMixing_def, csSup_le_iff (bddAbove_betaMixing_set hmB hmC)
    (nonempty_betaMixing_set mB mC μ)]
  exact ⟨fun h m n B C hB hC ↦ h _ ⟨m, n, B, C, hB, hC, rfl⟩,
    fun h _ ⟨m, n, B, C, hB, hC, hr⟩ ↦ hr ▸ h m n B C hB hC⟩

/-- Nonnegativity of `betaMixing mB mC μ`. -/
theorem betaMixing_nonneg (mB mC : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    0 ≤ betaMixing mB mC μ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦
    hr ▸ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Symmetry of the Volkonskii–Rozanov $\beta$-mixing coefficient in its two $\sigma$-algebra
arguments. -/
theorem betaMixing_comm (mB mC : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω) :
    betaMixing mB mC μ = betaMixing mC mB μ := by
  rw [betaMixing_def, betaMixing_def]
  congr 1; ext r
  constructor <;> rintro ⟨m, n, B, C, hB, hC, rfl⟩ <;>
    refine ⟨n, m, C, B, hC, hB, ?_⟩ <;>
    (rw [Finset.sum_comm]; congr 1;
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_;
      rw [Set.inter_comm, mul_comm])

/-- Monotonicity of `betaMixing` with respect to coarsening/refining sub-$\sigma$-algebras. -/
theorem betaMixing_mono {mB₁ mB₂ mC₁ mC₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmB₂ : mB₂ ≤ mΩ) (hmC₂ : mC₂ ≤ mΩ) (hB : mB₁ ≤ mB₂) (hC : mC₁ ≤ mC₂) :
    betaMixing mB₁ mC₁ μ ≤ betaMixing mB₂ mC₂ μ :=
  (betaMixing_le_iff (hB.trans hmB₂) (hC.trans hmC₂)).mpr fun _ _ _ _ hpB hpC ↦
    le_betaMixing hmB₂ hmC₂ (hpB.mono hB) (hpC.mono hC)

/-- The $\beta$-mixing coefficient with respect to the zero measure vanishes. -/
@[simp, grind =]
lemma betaMixing_zero_measure (mB mC : MeasurableSpace Ω) [MeasurableSpace Ω] :
    betaMixing mB mC (0 : Measure Ω) = 0 := by
  refine le_antisymm ?_ (betaMixing_nonneg mB mC 0)
  rw [betaMixing_def]
  exact csSup_le (nonempty_betaMixing_set mB mC 0) fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ by
    subst hr; simp

/-- Quantitative lower bound `2 * alphaMixing mB mC μ ≤ betaMixing mB mC μ` on a probability
space when `mB ≤ mΩ` and `mC ≤ mΩ`. -/
theorem two_mul_alphaMixing_le_betaMixing {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ) :
    2 * alphaMixing mB mC μ ≤ betaMixing mB mC μ := by
  suffices h : alphaMixing mB mC μ ≤ betaMixing mB mC μ / 2 by linarith
  rw [alphaMixing_le_iff]
  intro A B hA hB
  have hAm : MeasurableSet A := hmB A hA; have hBm : MeasurableSet B := hmC B hB
  have hle := le_betaMixing (μ := μ) hmB hmC (isFiniteMeasurablePartition_pair hA)
    (isFiniteMeasurablePartition_pair hB)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
  set d := μ.real (A ∩ B) - μ.real A * μ.real B
  have hAc : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hAm
  have hBc : μ.real Bᶜ = 1 - μ.real B := probReal_compl_eq_one_sub hBm
  have hpABc : μ.real (A ∩ B) + μ.real (A ∩ Bᶜ) = μ.real A := by
    simpa [show A \ B = A ∩ Bᶜ by ext; simp] using measureReal_inter_add_sdiff (μ := μ) (s := A) hBm
  have hpAcB : μ.real (A ∩ B) + μ.real (Aᶜ ∩ B) = μ.real B := by
    simpa [Set.inter_comm, show B \ A = Aᶜ ∩ B by ext; simp [and_comm]] using
      measureReal_inter_add_sdiff (μ := μ) (s := B) hAm
  have hpAcBc : μ.real (Aᶜ ∩ B) + μ.real (Aᶜ ∩ Bᶜ) = μ.real Aᶜ := by
    simpa [show Aᶜ \ B = Aᶜ ∩ Bᶜ by ext; simp] using
      measureReal_inter_add_sdiff (μ := μ) (s := Aᶜ) hBm
  rw [show |μ.real (A ∩ Bᶜ) - μ.real A * μ.real Bᶜ| = |d| by
        rw [show μ.real (A ∩ Bᶜ) - μ.real A * μ.real Bᶜ = -d by rw [hBc]; linarith, abs_neg],
      show |μ.real (Aᶜ ∩ B) - μ.real Aᶜ * μ.real B| = |d| by
        rw [show μ.real (Aᶜ ∩ B) - μ.real Aᶜ * μ.real B = -d by rw [hAc]; linarith, abs_neg],
      show |μ.real (Aᶜ ∩ Bᶜ) - μ.real Aᶜ * μ.real Bᶜ| = |d| by
        congr 1; rw [hAc, hBc] at *; nlinarith] at hle
  linarith

private lemma half_sum_abs_eq_sum_filter_nonneg {n : ℕ} (δ : Fin n → ℝ)
    (hsum : (∑ j : Fin n, δ j) = 0) :
    (1 / 2 : ℝ) * (∑ j : Fin n, |δ j|) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ 0 ≤ δ j), δ j := by
  set J := Finset.univ.filter (fun j : Fin n ↦ 0 ≤ δ j)
  have hval : (∑ j ∈ J, δ j) + ∑ j ∈ Jᶜ, δ j = 0 := by rw [Finset.sum_add_sum_compl, hsum]
  have habs : (∑ j : Fin n, |δ j|) = (∑ j ∈ J, |δ j|) + ∑ j ∈ Jᶜ, |δ j| := by
    rw [Finset.sum_add_sum_compl]
  have hpos : (∑ j ∈ J, |δ j|) = ∑ j ∈ J, δ j :=
    Finset.sum_congr rfl fun _ hj ↦ abs_of_nonneg (Finset.mem_filter.mp hj).2
  have hneg : (∑ j ∈ Jᶜ, |δ j|) = -(∑ j ∈ Jᶜ, δ j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ abs_of_neg (not_le.mp fun h0 ↦
      Finset.mem_compl.mp hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩))
  linarith

private lemma abs_sum_subset_le_half_sum_abs {n : ℕ} (δ : Fin n → ℝ)
    (hsum : (∑ j : Fin n, δ j) = 0) (J : Finset (Fin n)) :
    |∑ j ∈ J, δ j| ≤ (1 / 2 : ℝ) * ∑ j : Fin n, |δ j| := by
  have hval : (∑ j ∈ J, δ j) + ∑ j ∈ Jᶜ, δ j = 0 := by rw [Finset.sum_add_sum_compl, hsum]
  have habs : (∑ j ∈ J, |δ j|) + ∑ j ∈ Jᶜ, |δ j| = ∑ j : Fin n, |δ j| :=
    Finset.sum_add_sum_compl _ _
  have h1 : |∑ j ∈ J, δ j| ≤ ∑ j ∈ J, |δ j| := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ j ∈ J, δ j| ≤ ∑ j ∈ Jᶜ, |δ j| := by
    rw [show ∑ j ∈ J, δ j = -(∑ j ∈ Jᶜ, δ j) by linarith, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  linarith

/-- Quantitative upper bound `betaMixing mB mC μ ≤ phiMixing mB mC μ` on a probability space
when `mB ≤ mΩ` and `mC ≤ mΩ`. -/
theorem betaMixing_le_phiMixing {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ) :
    betaMixing mB mC μ ≤ phiMixing mB mC μ := by
  rw [betaMixing_le_iff hmB hmC]
  intro m n B C hB hC
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [← Finset.mul_sum, hB.sum_measureReal (μ := μ) hmB, probReal_univ, mul_one])
  have hBi : MeasurableSet (B i) := hmB (B i) (hB.1 i)
  let δ : Fin n → ℝ := fun j ↦ μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)
  let J := Finset.univ.filter (fun j : Fin n ↦ 0 ≤ δ j)
  rw [half_sum_abs_eq_sum_filter_nonneg δ (hC.sum_sub_mul_eq_zero hmC hBi),
    hC.sum_sub_mul_biUnion hmC hBi J]
  exact (le_abs_self _).trans
    (mul_le_phiMixing_mul (hB.1 i) (J.measurableSet_biUnion (m := mC) fun j _ ↦ hC.1 j))

/-- Universal upper bound `betaMixing mB mC μ ≤ 1` on a probability space when `mB ≤ mΩ` and
`mC ≤ mΩ`. -/
theorem betaMixing_le_one {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ) :
    betaMixing mB mC μ ≤ 1 :=
  (betaMixing_le_phiMixing hmB hmC).trans (phiMixing_le_one mB mC μ)

private lemma measureReal_inter_eq_mul_of_indep {mB mC : MeasurableSpace Ω}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hind : Indep mB mC μ) {B C : Set Ω}
    (hB : MeasurableSet[mB] B) (hC : MeasurableSet[mC] C) :
    μ.real (B ∩ C) = μ.real B * μ.real C := by
  rw [Indep_iff] at hind
  refine (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg
    (mul_nonneg measureReal_nonneg measureReal_nonneg)).mp ?_
  rw [ofReal_measureReal, hind B C hB hC, ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal, ofReal_measureReal]

/-- The $\beta$-mixing coefficient vanishes if and only if `mB` and `mC` are independent under `μ`.
-/
theorem betaMixing_eq_zero_iff_indep {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ) :
    betaMixing mB mC μ = 0 ↔ Indep mB mC μ :=
  ⟨fun h0 ↦ alphaMixing_eq_zero_iff_indep.mp (le_antisymm
      (by linarith [two_mul_alphaMixing_le_betaMixing (μ := μ) hmB hmC])
      (alphaMixing_nonneg mB mC μ)),
    fun hind ↦ le_antisymm ((betaMixing_le_iff hmB hmC).mpr fun _ _ B C hB hC ↦ by
        simp [fun i j ↦ measureReal_inter_eq_mul_of_indep hind (hB.1 i) (hC.1 j)])
      (betaMixing_nonneg mB mC μ)⟩

/-- `betaMixing ⊥ mC μ` vanishes on a probability space when `mC ≤ mΩ`. -/
@[simp, grind =]
lemma betaMixing_bot_left {mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmC : mC ≤ mΩ) :
    betaMixing ⊥ mC μ = 0 :=
  (betaMixing_eq_zero_iff_indep bot_le hmC).mpr (indep_bot_left mC)

/-- `betaMixing mB ⊥ μ` vanishes on a probability space when `mB ≤ mΩ`. -/
@[simp, grind =]
lemma betaMixing_bot_right {mB : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) :
    betaMixing mB ⊥ μ = 0 :=
  (betaMixing_eq_zero_iff_indep hmB bot_le).mpr (indep_bot_right mB)

end BetaMixing

/-! ### 3. Conditional-probability discrepancy bridge and finite-partition $\sigma$-algebras -/

section ConditionalProbabilityBridge

variable {Ω : Type*}

/-- Pointwise-in-$C$ conditional-probability discrepancy bound: for every event `C` measurable
with respect to `mC`, the $L^1(\mu)$ discrepancy between its unconditional probability `μ.real C`
and its conditional probability `μ[1_C | mB]` is bounded by `betaMixing mB mC μ`. -/
theorem integral_abs_sub_condExp_indicator_le_betaMixing
    {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ)
    {C : Set Ω} (hC : MeasurableSet[mC] C) :
    ∫ ω, |μ.real C - (μ[C.indicator (fun _ ↦ (1 : ℝ)) | mB]) ω| ∂μ ≤
      betaMixing mB mC μ := by
  have hCm : MeasurableSet C := hmC C hC
  let g : Ω → ℝ := C.indicator (fun _ ↦ (1 : ℝ))
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).indicator hCm
  set Z : Ω → ℝ := μ[g | mB]
  have hZm : StronglyMeasurable[mB] Z := stronglyMeasurable_condExp
  have hZint : Integrable Z μ := integrable_condExp
  let Bpos : Set Ω := {ω | μ.real C ≤ Z ω}
  have hBpos_mB : MeasurableSet[mB] Bpos := measurableSet_le measurable_const hZm.measurable
  have hBpos_m : MeasurableSet Bpos := hmB Bpos hBpos_mB
  let D : Ω → ℝ := fun ω ↦ Z ω - μ.real C
  have hDint : Integrable D μ := hZint.sub (integrable_const _)
  have hsplit_D : (∫ ω in Bpos, D ω ∂μ) + ∫ ω in Bposᶜ, D ω ∂μ = 0 := by
    rw [integral_add_compl hBpos_m hDint]; simp only [D]
    rw [integral_sub hZint (integrable_const _), integral_condExp hmB]; simp only [g]
    rw [integral_indicator hCm, setIntegral_const, smul_eq_mul, mul_one,
      integral_const, probReal_univ, one_smul, sub_self]
  have hpos_part : ∫ ω in Bpos, |D ω| ∂μ = ∫ ω in Bpos, D ω ∂μ :=
    setIntegral_congr_fun hBpos_m fun _ hω ↦ abs_of_nonneg (sub_nonneg.mpr hω)
  have hneg_part : ∫ ω in Bposᶜ, |D ω| ∂μ = -(∫ ω in Bposᶜ, D ω ∂μ) :=
    (setIntegral_congr_fun hBpos_m.compl fun _ hω ↦
      abs_of_neg (sub_neg.mpr (not_le.mp hω))).trans (integral_neg _)
  have habs_eq : ∫ ω, |μ.real C - Z ω| ∂μ = 2 * ∫ ω in Bpos, D ω ∂μ := by
    rw [integral_congr_ae (.of_forall fun ω ↦ abs_sub_comm (μ.real C) (Z ω)),
      ← integral_add_compl hBpos_m hDint.abs, hpos_part, hneg_part]; linarith
  have hsetB : ∫ ω in Bpos, D ω ∂μ = μ.real (Bpos ∩ C) - μ.real Bpos * μ.real C := by
    simp only [D]; rw [integral_sub hZint.integrableOn (integrable_const _),
      setIntegral_condExp hmB hg_int hBpos_mB]; simp only [g]
    rw [setIntegral_indicator hCm, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm,
      setIntegral_const, smul_eq_mul]
  rw [habs_eq, hsetB]
  linarith [le_abs_self (μ.real (Bpos ∩ C) - μ.real Bpos * μ.real C),
    le_alphaMixing (μ := μ) hBpos_mB hC, two_mul_alphaMixing_le_betaMixing (μ := μ) hmB hmC]

private noncomputable def vennPartition {m : ℕ} (E : Fin m → Set Ω) :
    Fin (Fintype.card (Fin m → Bool)) → Set Ω :=
  fun k ↦ ⋂ i : Fin m, if (Fintype.equivFin (Fin m → Bool)).symm k i then E i else (E i)ᶜ

private lemma isFiniteMeasurablePartition_vennPartition {mC : MeasurableSpace Ω} {m : ℕ}
    {E : Fin m → Set Ω} (hE : ∀ i, MeasurableSet[mC] (E i)) :
    IsFiniteMeasurablePartition mC (vennPartition E) := by
  classical
  refine ⟨fun k ↦ @MeasurableSet.iInter Ω (Fin m) mC _ _ fun i ↦ by
      split_ifs; exacts [hE i, (hE i).compl], ?_, ?_⟩
  · intro k₁ k₂ hk
    obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h ↦
      hk ((Fintype.equivFin (Fin m → Bool)).symm.injective h)
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    have hm1 := Set.mem_iInter.mp h1 i; have hm2 := Set.mem_iInter.mp h2 i
    cases hb1 : (Fintype.equivFin (Fin m → Bool)).symm k₁ i <;>
      cases hb2 : (Fintype.equivFin (Fin m → Bool)).symm k₂ i <;> simp_all
  · ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Fintype.equivFin (Fin m → Bool) (fun i ↦ decide (ω ∈ E i)), ?_⟩
    simp only [vennPartition, Equiv.symm_apply_apply, Set.mem_iInter]
    intro i; by_cases hω : ω ∈ E i <;> simp [hω]

private lemma event_eq_biUnion_vennPartition {m : ℕ} (E : Fin m → Set Ω) (i₀ : Fin m) :
    E i₀ = ⋃ k ∈ Finset.univ.filter
      (fun k : Fin (Fintype.card (Fin m → Bool)) ↦
        (Fintype.equivFin (Fin m → Bool)).symm k i₀ = true), vennPartition E k := by
  classical
  ext ω; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hω ↦ ⟨Fintype.equivFin (Fin m → Bool) (fun i ↦ decide (ω ∈ E i)), by simp [hω], ?_⟩,
    fun ⟨k, hk, hω⟩ ↦ by simpa [hk] using Set.mem_iInter.mp hω i₀⟩
  simp only [vennPartition, Equiv.symm_apply_apply, Set.mem_iInter]
  intro i; by_cases hi : ω ∈ E i <;> simp [hi]

/-- For any finite `mB`-measurable partition `B : Fin m → Set Ω` and any cellwise choice of
`mC`-measurable events `E : Fin m → Set Ω`, the sum of discrepancies
`∑ i, |μ.real (B i ∩ E i) - μ.real (B i) * μ.real (E i)|` is bounded by `betaMixing mB mC μ`. -/
theorem sum_abs_inter_sub_mul_le_betaMixing
    {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ)
    {m : ℕ} {B : Fin m → Set Ω} {E : Fin m → Set Ω}
    (hB : IsFiniteMeasurablePartition mB B) (hE : ∀ i, MeasurableSet[mC] (E i)) :
    (∑ i : Fin m, |μ.real (B i ∩ E i) - μ.real (B i) * μ.real (E i)|) ≤
      betaMixing mB mC μ := by
  let C := vennPartition E
  have hC : IsFiniteMeasurablePartition mC C := isFiniteMeasurablePartition_vennPartition hE
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    ((Finset.mul_sum _ _ _).symm.trans_le (le_betaMixing hmB hmC hB hC))
  have hBi : MeasurableSet (B i) := hmB (B i) (hB.1 i)
  let J := Finset.univ.filter (fun k : Fin (Fintype.card (Fin m → Bool)) ↦
    (Fintype.equivFin (Fin m → Bool)).symm k i = true)
  rw [event_eq_biUnion_vennPartition E i, ← hC.sum_sub_mul_biUnion hmC hBi J]
  exact abs_sum_subset_le_half_sum_abs _ (hC.sum_sub_mul_eq_zero hmC hBi) J

/-- Variational characterization of `betaMixing mB mC μ` over finite `mB`-measurable partitions
`B` and arbitrary `mC`-measurable event families `E`. -/
theorem betaMixing_eq_sSup_partition_events
    {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ) :
    betaMixing mB mC μ =
      sSup {r : ℝ | ∃ (m : ℕ) (B : Fin m → Set Ω) (E : Fin m → Set Ω),
        IsFiniteMeasurablePartition mB B ∧ (∀ i, MeasurableSet[mC] (E i)) ∧
        r = ∑ i : Fin m, |μ.real (B i ∩ E i) - μ.real (B i) * μ.real (E i)|} := by
  set S := {r : ℝ | ∃ (m : ℕ) (B : Fin m → Set Ω) (E : Fin m → Set Ω),
    IsFiniteMeasurablePartition mB B ∧ (∀ i, MeasurableSet[mC] (E i)) ∧
    r = ∑ i : Fin m, |μ.real (B i ∩ E i) - μ.real (B i) * μ.real (E i)|}
  have hS_ne : S.Nonempty := ⟨_, 1, fun _ ↦ Set.univ, fun _ ↦ Set.univ,
    isFiniteMeasurablePartition_univ mB, fun _ ↦ @MeasurableSet.univ Ω mC, rfl⟩
  have hS_bdd : BddAbove S := ⟨betaMixing mB mC μ,
    fun _ ⟨_, _, _, hB, hE, hr⟩ ↦ hr ▸ sum_abs_inter_sub_mul_le_betaMixing hmB hmC hB hE⟩
  refine le_antisymm ((betaMixing_le_iff hmB hmC).mpr fun m n B C hB hC ↦ ?_)
    (csSup_le hS_ne fun _ ⟨_, _, _, hB, hE, hr⟩ ↦
      hr ▸ sum_abs_inter_sub_mul_le_betaMixing hmB hmC hB hE)
  let J : Fin m → Finset (Fin n) := fun i ↦
    Finset.univ.filter (fun j ↦ 0 ≤ μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j))
  let E : Fin m → Set Ω := fun i ↦ ⋃ j ∈ J i, C j
  have hEmC : ∀ i, MeasurableSet[mC] (E i) := fun i ↦
    (J i).measurableSet_biUnion (m := mC) fun j _ ↦ hC.1 j
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ ?_]
  · exact le_csSup hS_bdd ⟨m, B, E, hB, hEmC, rfl⟩
  · have hBi : MeasurableSet (B i) := hmB (B i) (hB.1 i)
    have hnn : 0 ≤ ∑ j ∈ J i, (μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)) :=
      Finset.sum_nonneg fun _ hj ↦ (Finset.mem_filter.mp hj).2
    rw [half_sum_abs_eq_sum_filter_nonneg _ (hC.sum_sub_mul_eq_zero hmC hBi),
      ← abs_of_nonneg hnn, hC.sum_sub_mul_biUnion hmC hBi (J i)]

private lemma mem_biUnion_iff_of_pairwiseDisjoint {m : ℕ} {B : Fin m → Set Ω}
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j))) {ω : Ω} {i₀ : Fin m}
    (hω : ω ∈ B i₀) (I : Finset (Fin m)) :
    (ω ∈ ⋃ i ∈ I, B i) ↔ i₀ ∈ I := by
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨i, hiI, hωi⟩ ↦ by
    by_cases h : i = i₀; · exact h ▸ hiI
    · exact False.elim (Set.disjoint_left.mp (hdisj h) hωi hω), fun hi₀ ↦ ⟨i₀, hi₀, hω⟩⟩

/-- Characterization of sets measurable with respect to the $\sigma$-algebra generated by a finite
partition `B : Fin m → Set Ω`: every measurable set is a union of cells `⋃ i ∈ I, B i`. -/
lemma measurableSet_generateFrom_partition_iff {m : ℕ} {B : Fin m → Set Ω}
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hcov : (⋃ i, B i) = Set.univ) (A : Set Ω) :
    MeasurableSet[MeasurableSpace.generateFrom (Set.range B)] A ↔
      ∃ I : Finset (Fin m), A = ⋃ i ∈ I, B i := by
  classical
  let mPart : MeasurableSpace Ω :=
    { MeasurableSet' := fun S ↦ ∃ I : Finset (Fin m), S = ⋃ i ∈ I, B i
      measurableSet_empty := ⟨∅, by simp⟩
      measurableSet_compl := by
        rintro S ⟨I, rfl⟩; refine ⟨Iᶜ, Set.ext fun ω ↦ ?_⟩
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ ω)
        rw [Set.mem_compl_iff, mem_biUnion_iff_of_pairwiseDisjoint hdisj hi₀ I,
          mem_biUnion_iff_of_pairwiseDisjoint hdisj hi₀ Iᶜ, Finset.mem_compl]
      measurableSet_iUnion := by
        intro f hf; choose I hI using hf
        refine ⟨Finset.univ.filter (fun i ↦ ∃ k : ℕ, i ∈ I k), Set.ext fun ω ↦ ?_⟩
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ ω)
        rw [Set.mem_iUnion, mem_biUnion_iff_of_pairwiseDisjoint hdisj hi₀]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hI]
        exact exists_congr fun k ↦ mem_biUnion_iff_of_pairwiseDisjoint hdisj hi₀ (I k) }
  have hle1 : MeasurableSpace.generateFrom (Set.range B) ≤ mPart := by
    refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨i, rfl⟩; exact ⟨{i}, by simp⟩
  have hle2 : mPart ≤ MeasurableSpace.generateFrom (Set.range B) := by
    rintro S ⟨I, rfl⟩
    exact I.measurableSet_biUnion (m := MeasurableSpace.generateFrom (Set.range B))
      fun i _ ↦ MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩
  rw [le_antisymm hle1 hle2]; rfl

/-- Exact conditional-probability discrepancy formula when the conditioning $\sigma$-algebra is
generated by a finite measurable partition `B : Fin m → Set Ω`: `betaMixing` equals
$\sum_{i=1}^m \sup_{E \in \mathcal{C}} |\mu(B_i \cap E) - \mu(B_i)\mu(E)| =
\mathbb{E}[\sup_{E \in \mathcal{C}} |\mathbb{P}(E) - \mathbb{P}(E \mid \mathcal{B})|]$. -/
theorem betaMixing_generateFrom_partition_left
    {mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {B : Fin m → Set Ω}
    (hB : IsFiniteMeasurablePartition mΩ B) (hmC : mC ≤ mΩ) :
    betaMixing (MeasurableSpace.generateFrom (Set.range B)) mC μ =
      ∑ i : Fin m, sSup {r : ℝ | ∃ E : Set Ω, MeasurableSet[mC] E ∧
        r = |μ.real (B i ∩ E) - μ.real (B i) * μ.real E|} := by
  classical
  have hmB : MeasurableSpace.generateFrom (Set.range B) ≤ mΩ :=
    MeasurableSpace.generateFrom_le fun _ ⟨i, hi⟩ ↦ hi ▸ hB.1 i
  have hBmB : IsFiniteMeasurablePartition (MeasurableSpace.generateFrom (Set.range B)) B :=
    ⟨fun i ↦ MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩, hB.2.1, hB.2.2⟩
  let S : Fin m → Set ℝ := fun i ↦
    {r : ℝ | ∃ E : Set Ω, MeasurableSet[mC] E ∧
      r = |μ.real (B i ∩ E) - μ.real (B i) * μ.real E|}
  have hS_ne : ∀ i, (S i).Nonempty := fun _ ↦ ⟨0, ∅, @MeasurableSet.empty Ω mC, by simp⟩
  have hS_bdd : ∀ i, BddAbove (S i) := fun i ↦
    ⟨2, fun _ ⟨E, _, hr⟩ ↦ hr ▸ (abs_sub _ _).trans (by
      rw [abs_of_nonneg measureReal_nonneg,
        abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
      have h1 : μ.real (B i ∩ E) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
      have h2 : μ.real (B i) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
      have h3 : μ.real E ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
      nlinarith [mul_le_mul h2 h3 (@measureReal_nonneg Ω _ μ E) zero_le_one])⟩
  have hS_nn : ∀ i, 0 ≤ sSup (S i) :=
    fun _ ↦ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  rw [betaMixing_eq_sSup_partition_events (mΩ := mΩ) hmB hmC]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, 1, fun _ ↦ Set.univ, fun _ ↦ Set.univ,
      isFiniteMeasurablePartition_univ _, fun _ ↦ @MeasurableSet.univ Ω mC, rfl⟩ ?_
    rintro _ ⟨k, P, E, hP, hE, rfl⟩
    let J : Fin k → Finset (Fin m) := fun a ↦
      Finset.univ.filter (fun i ↦ (B i).Nonempty ∧ B i ⊆ P a)
    have hPa_eq : ∀ a : Fin k, P a = ⋃ i ∈ J a, B i := fun a ↦ by
      obtain ⟨Ia, hIa⟩ :=
        (measurableSet_generateFrom_partition_iff hB.2.1 hB.2.2 (P a)).mp (hP.1 a)
      ext ω; constructor
      · intro hω
        obtain ⟨i, hiIa, hωBi⟩ := Set.mem_iUnion₂.mp (hIa ▸ hω)
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨ω, hωBi⟩,
          hIa ▸ fun _ hx ↦ Set.mem_biUnion hiIa hx⟩) hωBi
      · intro hω
        obtain ⟨i, hiJ, hωBi⟩ := Set.mem_iUnion₂.mp hω
        exact (Finset.mem_filter.mp hiJ).2.2 hωBi
    have hJ_disj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint J :=
      fun _ _ _ _ ha ↦ Finset.disjoint_left.mpr fun _ hi1 hi2 ↦ by
        obtain ⟨⟨ω, hω⟩, hsub1⟩ := (Finset.mem_filter.mp hi1).2
        exact Set.disjoint_left.mp (hP.2.1 ha) (hsub1 hω) ((Finset.mem_filter.mp hi2).2.2 hω)
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans
      ((Finset.sum_biUnion hJ_disj).symm.trans_le (Finset.sum_le_univ_sum_of_nonneg hS_nn))
    have hsub : μ.real (P a ∩ E a) - μ.real (P a) * μ.real (E a) =
        ∑ i ∈ J a, (μ.real (B i ∩ E a) - μ.real (B i) * μ.real (E a)) := by
      have h := hB.sum_sub_mul_biUnion (μ := μ) le_rfl (hmC (E a) (hE a)) (J a)
      simp_rw [Set.inter_comm (E a), mul_comm (μ.real (E a))] at h
      rw [← hPa_eq a] at h
      exact h.symm
    rw [hsub]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ le_csSup (hS_bdd i) ⟨E a, hE a, rfl⟩)
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦
        hr ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hex : ∀ i : Fin m, ∃ E : Set Ω, MeasurableSet[mC] E ∧
          sSup (S i) - ε / (m : ℝ) < |μ.real (B i ∩ E) - μ.real (B i) * μ.real E| := fun i ↦ by
        obtain ⟨_, ⟨E, hEm, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (hS_ne i)
          (sub_lt_self (sSup (S i)) (div_pos hε (Nat.cast_pos.mpr hm_pos)))
        exact ⟨E, hEm, hr⟩
      choose E hEm hElt using hex
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hElt i).le
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm_pos.ne')] at h1
      have hmem_le : (∑ i : Fin m, |μ.real (B i ∩ E i) - μ.real (B i) * μ.real (E i)|) ≤
          sSup {r : ℝ | ∃ (m' : ℕ) (B' : Fin m' → Set Ω) (E' : Fin m' → Set Ω),
            IsFiniteMeasurablePartition (MeasurableSpace.generateFrom (Set.range B)) B' ∧
              (∀ i, MeasurableSet[mC] (E' i)) ∧
              r = ∑ i : Fin m', |μ.real (B' i ∩ E' i) - μ.real (B' i) * μ.real (E' i)|} :=
        le_csSup ⟨betaMixing (MeasurableSpace.generateFrom (Set.range B)) mC μ,
          fun _ ⟨_, _, _, hpB, hpE, hr⟩ ↦
            hr ▸ sum_abs_inter_sub_mul_le_betaMixing (mΩ := mΩ) hmB hmC hpB hpE⟩
          ⟨m, B, E, hBmB, hEm, rfl⟩
      linarith

/-- Exact evaluation of `betaMixing` when both sub-$\sigma$-algebras are generated by finite
measurable partitions `B` and `C`. -/
theorem betaMixing_generateFrom_partitions
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n : ℕ} {B : Fin m → Set Ω} {C : Fin n → Set Ω}
    (hB : IsFiniteMeasurablePartition mΩ B) (hC : IsFiniteMeasurablePartition mΩ C) :
    betaMixing (MeasurableSpace.generateFrom (Set.range B))
        (MeasurableSpace.generateFrom (Set.range C)) μ =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin n,
        |μ.real (B i ∩ C j) - μ.real (B i) * μ.real (C j)| := by
  have hmB : MeasurableSpace.generateFrom (Set.range B) ≤ mΩ :=
    MeasurableSpace.generateFrom_le fun _ ⟨i, hi⟩ ↦ hi ▸ hB.1 i
  have hmC : MeasurableSpace.generateFrom (Set.range C) ≤ mΩ :=
    MeasurableSpace.generateFrom_le fun _ ⟨j, hj⟩ ↦ hj ▸ hC.1 j
  have hBmB : IsFiniteMeasurablePartition (MeasurableSpace.generateFrom (Set.range B)) B :=
    ⟨fun i ↦ MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩, hB.2.1, hB.2.2⟩
  have hCmC : IsFiniteMeasurablePartition (MeasurableSpace.generateFrom (Set.range C)) C :=
    ⟨fun j ↦ MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩, hC.2.1, hC.2.2⟩
  refine le_antisymm ?_ (le_betaMixing (mΩ := mΩ) hmB hmC hBmB hCmC)
  rw [betaMixing_generateFrom_partition_left (mΩ := mΩ) hB hmC, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ csSup_le ⟨0, ∅,
    @MeasurableSet.empty Ω (MeasurableSpace.generateFrom (Set.range C)), by simp⟩ ?_
  rintro _ ⟨E, hEmC, rfl⟩
  obtain ⟨J, rfl⟩ := (measurableSet_generateFrom_partition_iff hC.2.1 hC.2.2 E).mp hEmC
  rw [← hC.sum_sub_mul_biUnion (μ := μ) le_rfl (hB.1 i) J]
  exact abs_sum_subset_le_half_sum_abs _ (hC.sum_sub_mul_eq_zero (μ := μ) le_rfl (hB.1 i)) J

/-- Exact evaluation of `betaMixing ⊤ ⊤ μ` for any probability measure `μ` on `Bool`:
$\beta(\top, \top; \mu) = 2p(1 - p)$ with $p = \mu(\{\mathrm{true}\})$. -/
theorem betaMixing_top_bool (μ : Measure Bool) [IsProbabilityMeasure μ] :
    betaMixing (⊤ : MeasurableSpace Bool) ⊤ μ = 2 * μ.real {true} * (1 - μ.real {true}) := by
  let P : Fin 2 → Set Bool := ![{true}, ({true} : Set Bool)ᶜ]
  have hP : IsFiniteMeasurablePartition (⊤ : MeasurableSpace Bool) P :=
    isFiniteMeasurablePartition_pair trivial
  have htop : (⊤ : MeasurableSpace Bool) = MeasurableSpace.generateFrom (Set.range P) := by
    refine le_antisymm (fun S _ ↦ ?_) le_top
    rw [measurableSet_generateFrom_partition_iff hP.2.1 hP.2.2]
    by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
    · exact ⟨Finset.univ, by ext b; cases b <;> simp [P, ht, hf]⟩
    · exact ⟨{0}, by ext b; cases b <;> simp [P, ht, hf]⟩
    · exact ⟨{1}, by ext b; cases b <;> simp [P, ht, hf]⟩
    · exact ⟨∅, by ext b; cases b <;> simp [P, ht, hf]⟩
  have hgen := betaMixing_generateFrom_partitions (μ := μ) hP hP
  rw [← htop, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hgen
  simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hgen
  set p := μ.real {true}
  have hp1p : 0 ≤ p * (1 - p) := mul_nonneg measureReal_nonneg
    (sub_nonneg.mpr ((measureReal_mono (Set.subset_univ {true})).trans probReal_univ.le))
  rw [hgen, Set.inter_self, Set.inter_self, Set.inter_compl_self, Set.compl_inter_self,
    measureReal_empty, probReal_compl_eq_one_sub (MeasurableSet.singleton true),
    show p - p * p = p * (1 - p) by ring, show 0 - p * (1 - p) = -(p * (1 - p)) by ring,
    show 0 - (1 - p) * p = -(p * (1 - p)) by ring,
    show 1 - p - (1 - p) * (1 - p) = p * (1 - p) by ring, abs_neg, abs_of_nonneg hp1p]
  ring

end ConditionalProbabilityBridge

/-! ### 4. Bounded and Davydov $L^p$–$L^q$ $\beta$-mixing covariance inequalities -/

section BetaMixingCovariance

variable {Ω : Type*}

/-- Sharp bounded $\beta$-mixing covariance inequality: for `mB`-strongly measurable `U` and
`mC`-strongly measurable `V` on a probability space with `|U| ≤ MU` and `|V| ≤ MV` almost
everywhere, `|cov[U, V; μ]| ≤ 2 * betaMixing mB mC μ * MU * MV`. -/
theorem abs_covariance_le_two_mul_betaMixing
    {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ)
    {U V : Ω → ℝ} {MU MV : ℝ}
    (hU : StronglyMeasurable[mB] U) (hV : StronglyMeasurable[mC] V)
    (hbU : ∀ᵐ ω ∂μ, |U ω| ≤ MU) (hbV : ∀ᵐ ω ∂μ, |V ω| ≤ MV) :
    |cov[U, V; μ]| ≤ 2 * betaMixing mB mC μ * MU * MV := by
  have hne : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨_, hω₁⟩ := hbU.exists; obtain ⟨_, hω₂⟩ := hbV.exists
  have h4 := abs_covariance_le_four_mul_alphaMixing hmB hmC hU hV hbU hbV
  have hβ := two_mul_alphaMixing_le_betaMixing (μ := μ) hmB hmC
  nlinarith [mul_nonneg ((abs_nonneg _).trans hω₁) ((abs_nonneg _).trans hω₂)]

private lemma integrable_abs_rpow_of_memLp_beta [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ |f ω| ^ p) μ := by
  have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at hlt
  refine ⟨(hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable.congr
    (.of_forall fun _ ↦ by simp [Real.norm_eq_abs]),
    hasFiniteIntegral_iff_eNorm.mpr (lt_of_eq_of_lt (lintegral_congr fun _ ↦ ?_) hlt)⟩
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _), Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private lemma integral_abs_rpow_eq_one_of_norm_one [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hnorm : (eLpNorm f (ENNReal.ofReal p) μ).toReal = 1) :
    ∫ ω, |f ω| ^ p ∂μ = 1 := by
  have heq : (eLpNorm f (ENNReal.ofReal p) μ).toReal = (∫ ω, |f ω| ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
      ← ENNReal.toReal_rpow]
    congr 1; rw [lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le],
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        ((hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable.congr
          (.of_forall fun _ ↦ by simp [Real.norm_eq_abs]))]
  have hpow := congrArg (· ^ p) (heq.symm.trans hnorm)
  rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp.ne', Real.rpow_one, Real.one_rpow] at hpow

private lemma tail_integral_abs_le_beta [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {p M : ℝ} (hp : 1 < p) (hM : 0 < M)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hnorm : (eLpNorm f (ENNReal.ofReal p) μ).toReal = 1) :
    ∫ ω, |{ω | M < |f ω|}.indicator f ω| ∂μ ≤ M ^ (1 - p) := by
  have hs : NullMeasurableSet {ω | M < |f ω|} μ :=
    (continuous_abs.measurable.comp_aemeasurable hf.aemeasurable).nullMeasurable measurableSet_Ioi
  have hf1 : Integrable ({ω | M < |f ω|}.indicator f) μ :=
    (hf.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)).indicator₀
      hs
  refine (integral_mono hf1.abs ((integrable_abs_rpow_of_memLp_beta (by linarith) hf).const_mul _)
    fun ω ↦ ?_).trans
    (by rw [integral_const_mul, integral_abs_rpow_eq_one_of_norm_one (by linarith) hf hnorm,
      mul_one])
  by_cases hω : M < |f ω|
  · rw [Set.indicator_of_mem hω]
    have hpos : 0 < |f ω| := hM.trans hω
    calc |f ω| = M ^ (1 - p) * (M ^ (p - 1) * |f ω|) := by
          rw [← mul_assoc, ← Real.rpow_add hM, show (1 - p) + (p - 1) = 0 by ring,
            Real.rpow_zero, one_mul]
      _ ≤ M ^ (1 - p) * (|f ω| ^ (p - 1) * |f ω|) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hM.le hω.le (by linarith)) hpos.le)
          (Real.rpow_nonneg hM.le _)
      _ = M ^ (1 - p) * |f ω| ^ p := by
          congr 1; conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  · rw [Set.indicator_of_notMem hω, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma holderTriple_ofReal_inv_add_beta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q)
      (ENNReal.ofReal (1 / p + 1 / q)⁻¹) :=
  ⟨by rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
        ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr (by positivity)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; simp [one_div]⟩

private lemma integral_mul_indicator_gt_le_beta [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Ω → ℝ} {p q M1 M2 : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q < 1) (hM1 : 0 < M1)
    (hU : MemLp U (ENNReal.ofReal p) μ) (hV : MemLp V (ENNReal.ofReal q) μ)
    (hUnorm : (eLpNorm U (ENNReal.ofReal p) μ).toReal = 1)
    (hVnorm : (eLpNorm V (ENNReal.ofReal q) μ).toReal = 1) :
    ∫ ω, |{ω | M1 < |U ω|}.indicator U ω * {ω | M2 < |V ω|}.indicator V ω| ∂μ ≤
      (M1 ^ (-p)) ^ (1 - 1 / p - 1 / q) := by
  set r : ℝ := (1 - 1 / p - 1 / q)⁻¹; set s : ℝ := (1 / p + 1 / q)⁻¹
  have h1pq : 0 < 1 - 1 / p - 1 / q := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1pq
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hs_pos : 0 < s := inv_pos.mpr (by positivity)
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal s) :=
    holderTriple_ofReal_inv_add_beta hp_pos hq_pos
  have : ENNReal.HolderTriple (ENNReal.ofReal s) (ENNReal.ofReal r) 1 :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos hs_pos, ← ENNReal.ofReal_inv_of_pos hr_pos,
          ← ENNReal.ofReal_add (by positivity) (by positivity), inv_one,
          show s⁻¹ + r⁻¹ = 1 by simp [s, r], ENNReal.ofReal_one]⟩
  set E1 : Set Ω := {ω | M1 < |U ω|}; set E2 : Set Ω := {ω | M2 < |V ω|}
  have hE1 : NullMeasurableSet E1 μ :=
    (continuous_abs.measurable.comp_aemeasurable hU.aemeasurable).nullMeasurable measurableSet_Ioi
  have hE2 : NullMeasurableSet E2 μ :=
    (continuous_abs.measurable.comp_aemeasurable hV.aemeasurable).nullMeasurable measurableSet_Ioi
  have hUVs : MemLp (fun ω ↦ U ω * V ω) (ENNReal.ofReal s) μ := hU.fun_mul hV
  have hUV_eLp : eLpNorm (fun ω ↦ U ω * V ω) (ENNReal.ofReal s) μ ≤ 1 := by
    have h1 := eLpNorm_smul_le_mul_eLpNorm (φ := U) (f := V) (p := ENNReal.ofReal p)
      (q := ENNReal.ofReal q) (r := ENNReal.ofReal s) hU.aestronglyMeasurable
      hV.aestronglyMeasurable
    rwa [← ENNReal.ofReal_toReal hU.eLpNorm_ne_top, hUnorm, ENNReal.ofReal_one,
      ← ENNReal.ofReal_toReal hV.eLpNorm_ne_top, hVnorm, ENNReal.ofReal_one, mul_one] at h1
  have hmeas_ind : AEStronglyMeasurable (fun ω ↦ E1.indicator U ω * E2.indicator V ω) μ :=
    (hU.aestronglyMeasurable.indicator₀ hE1).mul (hV.aestronglyMeasurable.indicator₀ hE2)
  have hprod_eLp :
      eLpNorm (fun ω ↦ E1.indicator U ω * E2.indicator V ω) 1 μ ≤ (μ E1) ^ (1 / r) := by
    refine (eLpNorm_mono (p := 1) hmeas_ind fun ω ↦ ?_).trans
      ((eLpNorm_smul_le_mul_eLpNorm (φ := fun ω ↦ U ω * V ω)
        (f := E1.indicator (fun _ ↦ (1 : ℝ))) (p := ENNReal.ofReal s) (q := ENNReal.ofReal r)
        (r := 1) hUVs.aestronglyMeasurable (aestronglyMeasurable_const.indicator₀ hE1)).trans ?_)
    · by_cases h1 : ω ∈ E1 <;> by_cases h2 : ω ∈ E2 <;>
        simp only [Pi.mul_apply, h1, h2, not_false_eq_true, Set.indicator_of_mem,
          Set.indicator_of_notMem, mul_zero, zero_mul, smul_eq_mul, mul_one, norm_zero,
          norm_nonneg, le_rfl]
    · rw [eLpNorm_indicator_const₀ hE1 (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hr_pos.le, eNorm_one, one_mul]
      exact mul_le_of_le_one_left zero_le hUV_eLp
  have hint_eq : ∫ ω, |E1.indicator U ω * E2.indicator V ω| ∂μ =
      (eLpNorm (fun ω ↦ E1.indicator U ω * E2.indicator V ω) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas_ind,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
        (hmeas_ind.norm.congr (.of_forall fun _ ↦ by simp [Real.norm_eq_abs]))]
    congr 1; exact lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal_abs _).symm
  have hmarkov : μ.real E1 ≤ M1 ^ (-p) := by
    have h1 : M1 ^ p * μ.real E1 ≤ ∫ ω, |U ω| ^ p ∂μ := by
      rw [show M1 ^ p * μ.real E1 = ∫ ω, E1.indicator (fun _ ↦ M1 ^ p) ω ∂μ by
        rw [integral_indicator₀ hE1, setIntegral_const, smul_eq_mul, mul_comm]]
      refine integral_mono ((integrable_const (M1 ^ p)).indicator₀ hE1)
        (integrable_abs_rpow_of_memLp_beta hp_pos hU) fun ω ↦ ?_
      by_cases hω : ω ∈ E1
      · rw [Set.indicator_of_mem hω]; exact Real.rpow_le_rpow hM1.le (le_of_lt hω) hp_pos.le
      · rw [Set.indicator_of_notMem hω]; exact Real.rpow_nonneg (abs_nonneg _) _
    rw [integral_abs_rpow_eq_one_of_norm_one hp_pos hU hUnorm] at h1
    rw [Real.rpow_neg hM1.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hM1 p)]; linarith
  rw [hint_eq]
  have hreal_le := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ E1)) hprod_eLp
  rw [← ENNReal.toReal_rpow, show 1 / r = 1 - 1 / p - 1 / q by simp [r]] at hreal_le
  exact hreal_le.trans (Real.rpow_le_rpow measureReal_nonneg hmarkov h1pq.le)

private lemma cov_eq_integral_mul_sub_beta [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    cov[f, g; μ] = (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
  calc cov[f, g; μ]
      = ∫ ω, ((f ω * g ω - f ω * μ[g]) - (μ[f] * g ω - μ[f] * μ[g])) ∂μ := by
        rw [covariance]; congr 1 with ω; ring
    _ = (∫ ω, (f ω * g ω - f ω * μ[g]) ∂μ) - ∫ ω, (μ[f] * g ω - μ[f] * μ[g]) ∂μ :=
        integral_sub (hfg.sub (hf.mul_const _)) ((hg.const_mul _).sub (integrable_const _))
    _ = (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) := by
        rw [integral_sub hfg (hf.mul_const _), integral_mul_const,
          integral_sub (hg.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]; ring

private lemma abs_cov_le_two_mul_bound_beta [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) (hbg : ∀ᵐ ω ∂μ, |g ω| ≤ M) :
    |cov[f, g; μ]| ≤ 2 * M * ∫ ω, |f ω| ∂μ := by
  have habs_int : ∀ h : Ω → ℝ, |∫ ω, h ω ∂μ| ≤ ∫ ω, |h ω| ∂μ := fun h ↦ by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h
  rw [cov_eq_integral_mul_sub_beta hf hg hfg]
  have h1 : |∫ ω, f ω * g ω ∂μ| ≤ M * ∫ ω, |f ω| ∂μ := (habs_int _).trans
    ((integral_mono_ae hfg.abs (hf.abs.const_mul M) (hbg.mono fun _ hω ↦ by
      dsimp only; rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hω (abs_nonneg _))).trans_eq (integral_const_mul _ _))
  have h2 : |∫ ω, g ω ∂μ| ≤ M := (habs_int _).trans ((integral_mono_ae hg.abs (integrable_const M)
    hbg).trans_eq (by rw [integral_const, probReal_univ, one_smul]))
  linarith [abs_sub (∫ ω, f ω * g ω ∂μ) ((∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ)),
    show |(∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ)| ≤ M * ∫ ω, |f ω| ∂μ by
      rw [abs_mul, mul_comm]; exact mul_le_mul h2 (habs_int _) (abs_nonneg _) hM]

private lemma abs_covariance_le_eight_mul_of_norm_one
    {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ)
    {U V : Ω → ℝ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q < 1)
    (hU_meas : StronglyMeasurable[mB] U) (hV_meas : StronglyMeasurable[mC] V)
    (hU : MemLp U (ENNReal.ofReal p) μ) (hV : MemLp V (ENNReal.ofReal q) μ)
    (hUnorm : (eLpNorm U (ENNReal.ofReal p) μ).toReal = 1)
    (hVnorm : (eLpNorm V (ENNReal.ofReal q) μ).toReal = 1) :
    |cov[U, V; μ]| ≤ 8 * (betaMixing mB mC μ) ^ (1 - 1 / p - 1 / q) := by
  set β := betaMixing mB mC μ
  have hβ_nn : 0 ≤ β := betaMixing_nonneg mB mC μ
  have hβ_le1 : β ≤ 1 := betaMixing_le_one hmB hmC
  have h1pq : 0 < 1 - 1 / p - 1 / q := by linarith
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have htrunc : ∀ M1 M2 : ℝ, 0 < M1 → 0 < M2 →
      |cov[U, V; μ]| ≤ 2 * β * M1 * M2 + 2 * M2 * M1 ^ (1 - p) + 2 * M1 * M2 ^ (1 - q) +
        (M1 ^ (-p)) ^ (1 - 1 / p - 1 / q) + M1 ^ (1 - p) * M2 ^ (1 - q) := by
    intro M1 M2 hM1 hM2
    set E1 : Set Ω := {ω | M1 < |U ω|}; set E2 : Set Ω := {ω | M2 < |V ω|}
    have hE1_mB : MeasurableSet[mB] E1 :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hU_meas.measurable)
    have hE2_mC : MeasurableSet[mC] E2 :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hV_meas.measurable)
    have hE1 : MeasurableSet E1 := hmB E1 hE1_mB; have hE2 : MeasurableSet E2 := hmC E2 hE2_mC
    set U1 : Ω → ℝ := E1ᶜ.indicator U; set U2 : Ω → ℝ := E1.indicator U
    set V1 : Ω → ℝ := E2ᶜ.indicator V; set V2 : Ω → ℝ := E2.indicator V
    have hU_split : U = U1 + U2 := by ext ω; by_cases h : ω ∈ E1 <;> simp [U1, U2, h]
    have hV_split : V = V1 + V2 := by ext ω; by_cases h : ω ∈ E2 <;> simp [V1, V2, h]
    have hU1_bdd : ∀ᵐ ω ∂μ, |U1 ω| ≤ M1 := .of_forall fun ω ↦ by
      dsimp only [U1]; by_cases h : ω ∈ E1; · simp [h, hM1.le]
      · simp only [Set.mem_compl_iff, h, not_false_eq_true, Set.indicator_of_mem]; exact not_lt.mp h
    have hV1_bdd : ∀ᵐ ω ∂μ, |V1 ω| ≤ M2 := .of_forall fun ω ↦ by
      dsimp only [V1]; by_cases h : ω ∈ E2; · simp [h, hM2.le]
      · simp only [Set.mem_compl_iff, h, not_false_eq_true, Set.indicator_of_mem]; exact not_lt.mp h
    set s : ℝ := (1 / p + 1 / q)⁻¹
    have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal s) :=
      holderTriple_ofReal_inv_add_beta hp_pos hq_pos
    have hmul_int : ∀ {f g : Ω → ℝ}, MemLp f (ENNReal.ofReal p) μ →
        MemLp g (ENNReal.ofReal q) μ → Integrable (fun ω ↦ f ω * g ω) μ := fun hf hg ↦
      (hf.fun_mul hg (r := ENNReal.ofReal s)).integrable (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ (by positivity)).mpr hpq.le))
    have hp1 : 1 ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
    have hq1 : 1 ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
    have hU1_p := hU.indicator hE1.compl.nullMeasurableSet
    have hU2_p := hU.indicator hE1.nullMeasurableSet
    have hV1_q := hV.indicator hE2.compl.nullMeasurableSet
    have hV2_q := hV.indicator hE2.nullMeasurableSet
    have hU1_int := hU1_p.integrable hp1; have hU2_int := hU2_p.integrable hp1
    have hV1_int := hV1_q.integrable hq1; have hV2_int := hV2_q.integrable hq1
    have hcov_decomp : cov[U, V; μ] =
        cov[U1, V1; μ] + cov[U2, V1; μ] + cov[U1, V2; μ] + cov[U2, V2; μ] := by
      rw [cov_eq_integral_mul_sub_beta (hU_split ▸ hU1_int.add hU2_int)
          (hV_split ▸ hV1_int.add hV2_int) (hmul_int hU hV),
        cov_eq_integral_mul_sub_beta hU1_int hV1_int (hmul_int hU1_p hV1_q),
        cov_eq_integral_mul_sub_beta hU2_int hV1_int (hmul_int hU2_p hV1_q),
        cov_eq_integral_mul_sub_beta hU1_int hV2_int (hmul_int hU1_p hV2_q),
        cov_eq_integral_mul_sub_beta hU2_int hV2_int (hmul_int hU2_p hV2_q)]
      simp_rw [show ∀ ω, U ω * V ω =
          (U1 ω * V1 ω + U2 ω * V1 ω) + (U1 ω * V2 ω + U2 ω * V2 ω) from fun ω ↦ by
        have hu := congrFun hU_split ω; have hv := congrFun hV_split ω
        simp only [Pi.add_apply] at hu hv; rw [hu, hv]; ring]
      rw [integral_add ((hmul_int hU1_p hV1_q).fun_add (hmul_int hU2_p hV1_q))
            ((hmul_int hU1_p hV2_q).fun_add (hmul_int hU2_p hV2_q)),
        integral_add (hmul_int hU1_p hV1_q) (hmul_int hU2_p hV1_q),
        integral_add (hmul_int hU1_p hV2_q) (hmul_int hU2_p hV2_q),
        show ∫ ω, U ω ∂μ = (∫ ω, U1 ω ∂μ) + ∫ ω, U2 ω ∂μ from
          hU_split ▸ integral_add hU1_int hU2_int,
        show ∫ ω, V ω ∂μ = (∫ ω, V1 ω ∂μ) + ∫ ω, V2 ω ∂μ from
          hV_split ▸ integral_add hV1_int hV2_int]
      ring
    have hT1 := abs_covariance_le_two_mul_betaMixing hmB hmC
      (hU_meas.indicator hE1_mB.compl) (hV_meas.indicator hE2_mC.compl) hU1_bdd hV1_bdd
    have hU2_abs := tail_integral_abs_le_beta hp hM1 hU hUnorm
    have hV2_abs := tail_integral_abs_le_beta hq hM2 hV hVnorm
    have hT2 : |cov[U2, V1; μ]| ≤ 2 * M2 * M1 ^ (1 - p) :=
      (abs_cov_le_two_mul_bound_beta hM2.le hU2_int hV1_int
        (hmul_int hU2_p hV1_q) hV1_bdd).trans (mul_le_mul_of_nonneg_left hU2_abs (by positivity))
    have hT3 : |cov[U1, V2; μ]| ≤ 2 * M1 * M2 ^ (1 - q) := by
      rw [covariance_comm]
      exact (abs_cov_le_two_mul_bound_beta hM1.le hV2_int hU1_int
        ((hmul_int hU1_p hV2_q).congr (.of_forall fun _ ↦ mul_comm _ _)) hU1_bdd).trans
        (mul_le_mul_of_nonneg_left hV2_abs (by positivity))
    have habs_int : ∀ h : Ω → ℝ, |∫ ω, h ω ∂μ| ≤ ∫ ω, |h ω| ∂μ := fun h ↦ by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h
    have hT4 : |cov[U2, V2; μ]| ≤
        (M1 ^ (-p)) ^ (1 - 1 / p - 1 / q) + M1 ^ (1 - p) * M2 ^ (1 - q) := by
      rw [cov_eq_integral_mul_sub_beta hU2_int hV2_int (hmul_int hU2_p hV2_q)]
      refine (abs_sub _ _).trans (add_le_add ((habs_int _).trans
        (integral_mul_indicator_gt_le_beta hp hq hpq hM1 hU hV hUnorm hVnorm)) ?_)
      rw [abs_mul]; exact mul_le_mul ((habs_int _).trans hU2_abs)
        ((habs_int _).trans hV2_abs) (abs_nonneg _) (Real.rpow_nonneg hM1.le _)
    rw [hcov_decomp]
    linarith [abs_add_le (cov[U1, V1; μ] + cov[U2, V1; μ] + cov[U1, V2; μ]) cov[U2, V2; μ],
      abs_add_le (cov[U1, V1; μ] + cov[U2, V1; μ]) cov[U1, V2; μ],
      abs_add_le cov[U1, V1; μ] cov[U2, V1; μ]]
  have hrpow_pair : ∀ {x a b : ℝ}, 0 < x → 0 < a →
      x ^ (1 / b) * (x ^ (1 / a)) ^ (1 - a) = x ^ (-(1 - 1 / a - 1 / b)) ∧
      x ^ (-(1 / b)) * (x ^ (-(1 / a))) ^ (1 - a) = x ^ (1 - 1 / a - 1 / b) := fun hx ha ↦ by
    refine ⟨?_, ?_⟩ <;> rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx] <;> congr 1 <;>
      field_simp [ha.ne'] <;> ring
  rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
  · rw [← hβ0, Real.zero_rpow h1pq.ne', mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have htend : Tendsto (fun t : ℝ ↦
        2 * t ^ (1 / q) * (t ^ (1 / p)) ^ (1 - p) + 2 * t ^ (1 / p) * (t ^ (1 / q)) ^ (1 - q) +
          ((t ^ (1 / p)) ^ (-p)) ^ (1 - 1 / p - 1 / q) +
          (t ^ (1 / p)) ^ (1 - p) * (t ^ (1 / q)) ^ (1 - q)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun t : ℝ ↦
          5 * t ^ (-(1 - 1 / p - 1 / q)) + t ^ (-(2 - 1 / p - 1 / q))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop h1pq).const_mul 5).add
          (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - 1 / p - 1 / q))
      refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
      have ht0 : 0 < t := by linarith
      have hc : ((t ^ (1 / p)) ^ (-p)) ^ (1 - 1 / p - 1 / q) = t ^ (-(1 - 1 / p - 1 / q)) := by
        rw [← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]; congr 1; field_simp [hp_pos.ne']
      have hd : (t ^ (1 / p)) ^ (1 - p) * (t ^ (1 / q)) ^ (1 - q) = t ^ (-(2 - 1 / p - 1 / q)) := by
        rw [← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; congr 1
        field_simp [hp_pos.ne', hq_pos.ne']; ring
      have hb : t ^ (1 / p) * (t ^ (1 / q)) ^ (1 - q) = t ^ (-(1 - 1 / p - 1 / q)) := by
        simpa only [show 1 - 1 / q - 1 / p = 1 - 1 / p - 1 / q by ring] using
          (hrpow_pair (b := p) ht0 hq_pos).1
      dsimp only; rw [mul_assoc 2, (hrpow_pair (b := q) ht0 hp_pos).1, mul_assoc 2, hb, hc, hd]
      ring
    obtain ⟨t, ht1, htε⟩ :=
      ((eventually_gt_atTop (1 : ℝ)).and (htend.eventually (gt_mem_nhds hε))).exists
    have ht0 : 0 < t := by linarith
    have htr := htrunc (t ^ (1 / p)) (t ^ (1 / q))
      (Real.rpow_pos_of_pos ht0 _) (Real.rpow_pos_of_pos ht0 _)
    rw [← hβ0] at htr; linarith
  · set M1 : ℝ := β ^ (-(1 / p)); set M2 : ℝ := β ^ (-(1 / q))
    have htr := htrunc M1 M2 (Real.rpow_pos_of_pos hβ_pos _) (Real.rpow_pos_of_pos hβ_pos _)
    have h1 : β * M1 * M2 = β ^ (1 - 1 / p - 1 / q) := by
      dsimp only [M1, M2]
      calc β * β ^ (-(1 / p)) * β ^ (-(1 / q))
          = β ^ (1 : ℝ) * β ^ (-(1 / p)) * β ^ (-(1 / q)) := by rw [Real.rpow_one]
        _ = β ^ (1 - 1 / p - 1 / q) := by
            rw [← Real.rpow_add hβ_pos, ← Real.rpow_add hβ_pos]; congr 1
    have h2 : M2 * M1 ^ (1 - p) = β ^ (1 - 1 / p - 1 / q) := (hrpow_pair (b := q) hβ_pos hp_pos).2
    have h3 : M1 * M2 ^ (1 - q) = β ^ (1 - 1 / p - 1 / q) := by
      simpa only [show 1 - 1 / q - 1 / p = 1 - 1 / p - 1 / q by ring] using
        (hrpow_pair (b := p) hβ_pos hq_pos).2
    have h4 : (M1 ^ (-p)) ^ (1 - 1 / p - 1 / q) = β ^ (1 - 1 / p - 1 / q) := by
      dsimp only [M1]; rw [← Real.rpow_mul hβ_pos.le, show -(1 / p) * (-p) = 1 by
        field_simp [hp_pos.ne'], Real.rpow_one]
    have h5 : M1 ^ (1 - p) * M2 ^ (1 - q) ≤ β ^ (1 - 1 / p - 1 / q) := by
      dsimp only [M1, M2]
      rw [← Real.rpow_mul hβ_pos.le, ← Real.rpow_mul hβ_pos.le, ← Real.rpow_add hβ_pos,
        show -(1 / p) * (1 - p) + -(1 / q) * (1 - q) = 2 - 1 / p - 1 / q by
          field_simp [hp_pos.ne', hq_pos.ne']; ring]
      exact Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_le1 (by linarith)
    linarith

private lemma cov_eq_zero_of_norm_eq_zero [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ} (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) μ)
    (ha0 : (eLpNorm f (ENNReal.ofReal p) μ).toReal = 0) : cov[f, g; μ] = 0 := by
  have hf0 : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (by linarith)).ne').mp
    ((ENNReal.toReal_eq_zero_iff _).mp ha0 |>.resolve_right hf.eLpNorm_ne_top)
  rw [covariance, (integral_congr_ae hf0).trans (integral_zero Ω ℝ)]
  refine (integral_congr_ae (hf0.mono fun ω hω ↦ ?_)).trans (integral_zero Ω ℝ)
  change (f ω - 0) * (g ω - μ[g]) = 0; change f ω = 0 at hω; rw [hω]; simp

private lemma eLpNorm_inv_smul_eq_one_beta [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (ha : 0 < (eLpNorm f (ENNReal.ofReal p) μ).toReal) :
    (eLpNorm (((eLpNorm f (ENNReal.ofReal p) μ).toReal)⁻¹ • f)
      (ENNReal.ofReal p) μ).toReal = 1 := by
  simpa [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr ha),
    inv_mul_cancel₀ ha.ne'] using
    congrArg ENNReal.toReal (eLpNorm_const_smul ((eLpNorm f (ENNReal.ofReal p) μ).toReal)⁻¹ f
      (ENNReal.ofReal p) μ)

/-- **Davydov's asymmetric $L^p$–$L^q$ $\beta$-mixing covariance inequality**: for
sub-$\sigma$-algebras `mB ≤ mΩ`, `mC ≤ mΩ` on a probability space `(Ω, μ)`, real exponents
`p > 1`, `q > 1` with `1 / p + 1 / q < 1`, `mB`-strongly measurable `U ∈ L^p(μ)`, and
`mC`-strongly measurable `V ∈ L^q(μ)`,
`|cov[U, V; μ]| ≤ 8 * (betaMixing mB mC μ) ^ (1 - 1 / p - 1 / q) * ‖U‖_p * ‖V‖_q`. -/
theorem abs_covariance_le_eight_mul_betaMixing_rpow
    {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ)
    {U V : Ω → ℝ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q < 1)
    (hU_meas : StronglyMeasurable[mB] U) (hV_meas : StronglyMeasurable[mC] V)
    (hU : MemLp U (ENNReal.ofReal p) μ) (hV : MemLp V (ENNReal.ofReal q) μ) :
    |cov[U, V; μ]| ≤ 8 * (betaMixing mB mC μ) ^ (1 - 1 / p - 1 / q) *
      (eLpNorm U (ENNReal.ofReal p) μ).toReal * (eLpNorm V (ENNReal.ofReal q) μ).toReal := by
  set a : ℝ := (eLpNorm U (ENNReal.ofReal p) μ).toReal
  set b : ℝ := (eLpNorm V (ENNReal.ofReal q) μ).toReal
  have hnn : 0 ≤ 8 * (betaMixing mB mC μ) ^ (1 - 1 / p - 1 / q) * a * b :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (betaMixing_nonneg mB mC μ) _)) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ a) with ha0 | ha_pos
  · rwa [cov_eq_zero_of_norm_eq_zero hp hU ha0.symm, abs_zero]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ b) with hb0 | hb_pos
  · rwa [covariance_comm, cov_eq_zero_of_norm_eq_zero hq hV hb0.symm, abs_zero]
  have hunit := abs_covariance_le_eight_mul_of_norm_one hmB hmC hp hq hpq
    (hU_meas.const_smul a⁻¹) (hV_meas.const_smul b⁻¹)
    (hU.const_smul a⁻¹) (hV.const_smul b⁻¹)
    (eLpNorm_inv_smul_eq_one_beta ha_pos) (eLpNorm_inv_smul_eq_one_beta hb_pos)
  rw [covariance_smul_left, covariance_smul_right, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr ha_pos), abs_of_pos (inv_pos.mpr hb_pos)] at hunit
  have hmul := mul_le_mul_of_nonneg_right hunit (mul_nonneg ha_pos.le hb_pos.le)
  have hcancel : a⁻¹ * (b⁻¹ * |cov[U, V; μ]|) * (a * b) = |cov[U, V; μ]| := by
    rw [show a⁻¹ * (b⁻¹ * |cov[U, V; μ]|) * (a * b) =
        (a * a⁻¹) * (b * b⁻¹) * |cov[U, V; μ]| by ring,
      mul_inv_cancel₀ ha_pos.ne', mul_inv_cancel₀ hb_pos.ne', one_mul, one_mul]
  linarith

/-- **Davydov's symmetric $L^p$ $\beta$-mixing covariance inequality**: for `2 < p`,
`mB`-strongly measurable `U ∈ L^p(μ)`, and `mC`-strongly measurable `V ∈ L^p(μ)`,
`|cov[U, V; μ]| ≤ 8 * (betaMixing mB mC μ) ^ (1 - 2 / p) * ‖U‖_p * ‖V‖_p`. -/
theorem abs_covariance_le_eight_mul_betaMixing_rpow_self
    {mB mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) (hmC : mC ≤ mΩ)
    {U V : Ω → ℝ} {p : ℝ} (hp : 2 < p)
    (hU_meas : StronglyMeasurable[mB] U) (hV_meas : StronglyMeasurable[mC] V)
    (hU : MemLp U (ENNReal.ofReal p) μ) (hV : MemLp V (ENNReal.ofReal p) μ) :
    |cov[U, V; μ]| ≤ 8 * (betaMixing mB mC μ) ^ (1 - 2 / p) *
      (eLpNorm U (ENNReal.ofReal p) μ).toReal * (eLpNorm V (ENNReal.ofReal p) μ).toReal := by
  have hpq : 1 / p + 1 / p < 1 := by
    rw [show 1 / p + 1 / p = 2 / p by ring]; exact (div_lt_one (by linarith)).mpr hp
  simpa only [show 1 - 1 / p - 1 / p = 1 - 2 / p by ring] using
    abs_covariance_le_eight_mul_betaMixing_rpow hmB hmC (by linarith) (by linarith) hpq
      hU_meas hV_meas hU hV

end BetaMixingCovariance

/-! ### 5. Finite-horizon row and triangular-array $\beta$-mixing -/

section RowMixing

variable {Ω E : Type*} [MeasurableSpace E] {T : ℕ}

/-- Past block sub-$\sigma$-algebra $\sigma(Z_s : s \le t)$ of a finite-horizon row `Z`. -/
@[instance_reducible]
def rowPastSigma (Z : Fin T → Ω → E) (t : ℕ) : MeasurableSpace Ω :=
  sSup {m | ∃ s : Fin T, s.1 ≤ t ∧ m = MeasurableSpace.comap (Z s) inferInstance}

/-- Definitional equality for `rowPastSigma`. -/
lemma rowPastSigma_def (Z : Fin T → Ω → E) (t : ℕ) : rowPastSigma Z t =
    sSup {m | ∃ s : Fin T, s.1 ≤ t ∧ m = MeasurableSpace.comap (Z s) inferInstance} := rfl

/-- Future block sub-$\sigma$-algebra $\sigma(Z_s : t \le s)$ of a finite-horizon row `Z`. -/
@[instance_reducible]
def rowFutureSigma (Z : Fin T → Ω → E) (t : ℕ) : MeasurableSpace Ω :=
  sSup {m | ∃ s : Fin T, t ≤ s.1 ∧ m = MeasurableSpace.comap (Z s) inferInstance}

/-- Definitional equality for `rowFutureSigma`. -/
lemma rowFutureSigma_def (Z : Fin T → Ω → E) (t : ℕ) : rowFutureSigma Z t =
    sSup {m | ∃ s : Fin T, t ≤ s.1 ∧ m = MeasurableSpace.comap (Z s) inferInstance} := rfl

/-- Coordinate `Z s` is measurable with respect to `rowPastSigma Z t` whenever `s.1 ≤ t`. -/
lemma measurable_rowPastSigma_of_le (Z : Fin T → Ω → E) {s : Fin T} {t : ℕ} (hst : s.1 ≤ t) :
    Measurable[rowPastSigma Z t] (Z s) :=
  (comap_measurable (Z s)).mono (le_sSup ⟨s, hst, rfl⟩) le_rfl

/-- Coordinate `Z s` is measurable with respect to `rowFutureSigma Z t` whenever `t ≤ s.1`. -/
lemma measurable_rowFutureSigma_of_le (Z : Fin T → Ω → E) {s : Fin T} {t : ℕ} (hts : t ≤ s.1) :
    Measurable[rowFutureSigma Z t] (Z s) :=
  (comap_measurable (Z s)).mono (le_sSup ⟨s, hts, rfl⟩) le_rfl

/-- `rowPastSigma Z` is monotone in `t`. -/
lemma rowPastSigma_mono (Z : Fin T → Ω → E) : Monotone (rowPastSigma Z) :=
  fun _ _ ht ↦ sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ le_sSup ⟨s, hs.trans ht, rfl⟩

/-- `rowFutureSigma Z` is antitone in `t`. -/
lemma rowFutureSigma_anti (Z : Fin T → Ω → E) : Antitone (rowFutureSigma Z) :=
  fun _ _ ht ↦ sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ le_sSup ⟨s, ht.trans hs, rfl⟩

/-- If every coordinate `Z s` is measurable, then `rowPastSigma Z t ≤ mΩ`. -/
lemma rowPastSigma_le [mΩ : MeasurableSpace Ω] {Z : Fin T → Ω → E}
    (hZ : ∀ s : Fin T, Measurable (Z s)) (t : ℕ) : rowPastSigma Z t ≤ mΩ :=
  sSup_le fun _ ⟨s, _, hm⟩ ↦ hm ▸ (hZ s).comap_le

/-- If every coordinate `Z s` is measurable, then `rowFutureSigma Z t ≤ mΩ`. -/
lemma rowFutureSigma_le [mΩ : MeasurableSpace Ω] {Z : Fin T → Ω → E}
    (hZ : ∀ s : Fin T, Measurable (Z s)) (t : ℕ) : rowFutureSigma Z t ≤ mΩ :=
  sSup_le fun _ ⟨s, _, hm⟩ ↦ hm ▸ (hZ s).comap_le

/-- Finite-horizon lag-$k$ $\beta$-mixing coefficient of `Z : Fin T → Ω → E`, defined as
$\sup_{0 \le t < T - k} \beta(\sigma(Z_s : s \le t), \sigma(Z_s : t + k \le s))$. -/
noncomputable def rowBetaMixing [MeasurableSpace Ω] (Z : Fin T → Ω → E) (μ : Measure Ω)
    (k : ℕ) : ℝ :=
  sSup {r | ∃ t : ℕ, t + k < T ∧ r = betaMixing (rowPastSigma Z t) (rowFutureSigma Z (t + k)) μ}

/-- Definitional equality for `rowBetaMixing`. -/
lemma rowBetaMixing_def [MeasurableSpace Ω] (Z : Fin T → Ω → E) (μ : Measure Ω) (k : ℕ) :
    rowBetaMixing Z μ k = sSup {r | ∃ t : ℕ, t + k < T ∧
      r = betaMixing (rowPastSigma Z t) (rowFutureSigma Z (t + k)) μ} := rfl

/-- When the lag `k` is at least the row length `T`, `rowBetaMixing Z μ k = 0`. -/
lemma rowBetaMixing_eq_zero_of_le [MeasurableSpace Ω] (Z : Fin T → Ω → E) (μ : Measure Ω)
    {k : ℕ} (hk : T ≤ k) : rowBetaMixing Z μ k = 0 := by
  have hempty : {r | ∃ t : ℕ, t + k < T ∧
      r = betaMixing (rowPastSigma Z t) (rowFutureSigma Z (t + k)) μ} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro t ⟨ht, _⟩; omega
  rw [rowBetaMixing_def, hempty, Real.sSup_empty]

/-- Nonnegativity of `rowBetaMixing Z μ k`. -/
lemma rowBetaMixing_nonneg [MeasurableSpace Ω] (Z : Fin T → Ω → E) (μ : Measure Ω) (k : ℕ) :
    0 ≤ rowBetaMixing Z μ k := Real.sSup_nonneg fun _ ⟨t, _, hr⟩ ↦
  hr ▸ betaMixing_nonneg (rowPastSigma Z t) (rowFutureSigma Z (t + k)) μ

/-- Upper bound criterion for `rowBetaMixing Z μ k` by a nonnegative constant `c`. -/
lemma rowBetaMixing_le_of_forall [MeasurableSpace Ω] {Z : Fin T → Ω → E} {μ : Measure Ω}
    {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℕ, t + k < T → betaMixing (rowPastSigma Z t) (rowFutureSigma Z (t + k)) μ ≤ c) :
    rowBetaMixing Z μ k ≤ c := Real.sSup_le (fun _ ⟨t, ht, hr⟩ ↦ hr ▸ h t ht) hc

/-- Universal upper bound `rowBetaMixing Z μ k ≤ 1` for a measurable row on a probability space. -/
lemma rowBetaMixing_le_one [MeasurableSpace Ω] {Z : Fin T → Ω → E} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hZ : ∀ s : Fin T, Measurable (Z s)) (k : ℕ) :
    rowBetaMixing Z μ k ≤ 1 := rowBetaMixing_le_of_forall zero_le_one fun t _ ↦
  betaMixing_le_one (rowPastSigma_le hZ t) (rowFutureSigma_le hZ (t + k))

/-- Every valid split `t + k < T` is bounded by `rowBetaMixing Z μ k`. -/
lemma betaMixing_rowPastSigma_rowFutureSigma_le [MeasurableSpace Ω] {Z : Fin T → Ω → E}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hZ : ∀ s : Fin T, Measurable (Z s))
    {t k : ℕ} (htk : t + k < T) :
    betaMixing (rowPastSigma Z t) (rowFutureSigma Z (t + k)) μ ≤ rowBetaMixing Z μ k :=
  le_csSup ⟨1, fun _ ⟨s, _, hr⟩ ↦
    hr ▸ betaMixing_le_one (rowPastSigma_le hZ s) (rowFutureSigma_le hZ (s + k))⟩ ⟨t, htk, rfl⟩

/-- `rowBetaMixing Z μ` is antitone in the lag `k`. -/
theorem rowBetaMixing_anti [MeasurableSpace Ω] {Z : Fin T → Ω → E} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hZ : ∀ s : Fin T, Measurable (Z s)) :
    Antitone (rowBetaMixing Z μ) := fun k₁ _ hk ↦
  rowBetaMixing_le_of_forall (rowBetaMixing_nonneg Z μ k₁) fun t _ ↦
    (betaMixing_mono (rowPastSigma_le hZ t) (rowFutureSigma_le hZ (t + k₁))
      le_rfl (rowFutureSigma_anti Z (Nat.add_le_add_left hk t))).trans
      (betaMixing_rowPastSigma_rowFutureSigma_le hZ (by omega))

/-- Two-time coordinate $\beta$-mixing bound for any `a b : Fin T` and `k ≤ |(a : ℤ) - (b : ℤ)|`. -/
theorem betaMixing_comap_le_rowBetaMixing [MeasurableSpace Ω] {Z : Fin T → Ω → E}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hZ : ∀ s : Fin T, Measurable (Z s))
    {a b : Fin T} {k : ℕ} (hk : k ≤ Int.natAbs ((a : ℤ) - (b : ℤ))) :
    betaMixing (MeasurableSpace.comap (Z a) inferInstance)
      (MeasurableSpace.comap (Z b) inferInstance) μ ≤ rowBetaMixing Z μ k := by
  rcases le_or_gt a.1 b.1 with hab | hba
  · have htk : a.1 + k ≤ b.1 := by omega
    exact (betaMixing_mono (rowPastSigma_le hZ a.1) (rowFutureSigma_le hZ (a.1 + k))
      (le_sSup ⟨a, le_rfl, rfl⟩) (le_sSup ⟨b, htk, rfl⟩)).trans
      (betaMixing_rowPastSigma_rowFutureSigma_le hZ (lt_of_le_of_lt htk b.2))
  · have htk : b.1 + k ≤ a.1 := by omega
    rw [betaMixing_comm]
    exact (betaMixing_mono (rowPastSigma_le hZ b.1) (rowFutureSigma_le hZ (b.1 + k))
      (le_sSup ⟨b, le_rfl, rfl⟩) (le_sSup ⟨a, htk, rfl⟩)).trans
      (betaMixing_rowPastSigma_rowFutureSigma_le hZ (lt_of_le_of_lt htk a.2))

/-- Measurable-transform $\beta$-mixing bound $\beta(\sigma(f(Z_a)), \sigma(g(Z_b))) \le \beta(k)$
whenever `k ≤ |(a : ℤ) - (b : ℤ)|`. -/
theorem betaMixing_comap_comp_le_rowBetaMixing {F₁ F₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace F₁] [MeasurableSpace F₂] {Z : Fin T → Ω → E} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hZ : ∀ s : Fin T, Measurable (Z s))
    {f : E → F₁} {g : E → F₂} (hf : Measurable f) (hg : Measurable g)
    {a b : Fin T} {k : ℕ} (hk : k ≤ Int.natAbs ((a : ℤ) - (b : ℤ))) :
    betaMixing (MeasurableSpace.comap (f ∘ Z a) inferInstance)
      (MeasurableSpace.comap (g ∘ Z b) inferInstance) μ ≤ rowBetaMixing Z μ k := by
  refine (betaMixing_mono (hZ a).comap_le (hZ b).comap_le ?_ ?_).trans
    (betaMixing_comap_le_rowBetaMixing hZ hk)
  · rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hf.comap_le
  · rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hg.comap_le

/-- Within-block and cross-block Davydov $L^p$ covariance bound for measurable functionals of a
row `Z : Fin T → Ω → E` separated by lag `k ≤ |(a : ℤ) - (b : ℤ)|` with `2 < p`. -/
theorem abs_covariance_comp_le_eight_mul_rowBetaMixing_rpow_self
    [mΩ : MeasurableSpace Ω] {Z : Fin T → Ω → E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hZ : ∀ s : Fin T, Measurable (Z s)) {f g : E → ℝ}
    (hf : Measurable f) (hg : Measurable g) {a b : Fin T} {k : ℕ}
    (hk : k ≤ Int.natAbs ((a : ℤ) - (b : ℤ))) {p : ℝ} (hp : 2 < p)
    (hU : MemLp (f ∘ Z a) (ENNReal.ofReal p) μ) (hV : MemLp (g ∘ Z b) (ENNReal.ofReal p) μ) :
    |cov[f ∘ Z a, g ∘ Z b; μ]| ≤ 8 * (rowBetaMixing Z μ k) ^ (1 - 2 / p) *
      (eLpNorm (f ∘ Z a) (ENNReal.ofReal p) μ).toReal *
      (eLpNorm (g ∘ Z b) (ENNReal.ofReal p) μ).toReal := by
  have hdav := abs_covariance_le_eight_mul_betaMixing_rpow_self
    ((hf.comp (hZ a)).comap_le : MeasurableSpace.comap (f ∘ Z a) inferInstance ≤ mΩ)
    ((hg.comp (hZ b)).comap_le : MeasurableSpace.comap (g ∘ Z b) inferInstance ≤ mΩ) hp
    (comap_measurable (f ∘ Z a)).stronglyMeasurable
    (comap_measurable (g ∘ Z b)).stronglyMeasurable hU hV
  have hexp : 0 ≤ 1 - 2 / p := by have : 2 / p < 1 := (div_lt_one (by linarith)).mpr hp; linarith
  have hrpow := Real.rpow_le_rpow (betaMixing_nonneg _ _ μ)
    (betaMixing_comap_comp_le_rowBetaMixing hZ hf hg hk) hexp
  have hprod : 0 ≤ (eLpNorm (f ∘ Z a) (ENNReal.ofReal p) μ).toReal *
      (eLpNorm (g ∘ Z b) (ENNReal.ofReal p) μ).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  nlinarith

private lemma rowPastSigma_eq_biSup (Z : Fin T → Ω → E) (t : ℕ) :
    rowPastSigma Z t = ⨆ s ∈ {s : Fin T | s.1 ≤ t}, MeasurableSpace.comap (Z s) inferInstance :=
  le_antisymm (sSup_le fun _ ⟨_, hs, hm⟩ ↦ hm ▸ le_biSup
      (f := fun s : Fin T ↦ MeasurableSpace.comap (Z s) inferInstance) hs)
    (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)

private lemma rowFutureSigma_eq_biSup (Z : Fin T → Ω → E) (t : ℕ) :
    rowFutureSigma Z t = ⨆ s ∈ {s : Fin T | t ≤ s.1}, MeasurableSpace.comap (Z s) inferInstance :=
  le_antisymm (sSup_le fun _ ⟨_, hs, hm⟩ ↦ hm ▸ le_biSup
      (f := fun s : Fin T ↦ MeasurableSpace.comap (Z s) inferInstance) hs)
    (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)

/-- Positive-lag row $\beta$-mixing coefficients vanish for mutually independent coordinates. -/
theorem rowBetaMixing_eq_zero_of_iIndepFun [MeasurableSpace Ω] {Z : Fin T → Ω → E}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hZ : ∀ s : Fin T, Measurable (Z s)) (hindep : iIndepFun Z μ) {k : ℕ} (hk : 1 ≤ k) :
    rowBetaMixing Z μ k = 0 := by
  refine le_antisymm (rowBetaMixing_le_of_forall le_rfl fun t _ ↦ ?_) (rowBetaMixing_nonneg Z μ k)
  have hdisj : Disjoint {s : Fin T | s.1 ≤ t} {s : Fin T | t + k ≤ s.1} :=
    Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ by simp only [Set.mem_ofPred_eq] at hs₁ hs₂; omega
  have hind : Indep (rowPastSigma Z t) (rowFutureSigma Z (t + k)) μ := by
    rw [rowPastSigma_eq_biSup, rowFutureSigma_eq_biSup]
    exact indep_iSup_of_disjoint (fun s ↦ (hZ s).comap_le) hindep hdisj
  rw [(betaMixing_eq_zero_iff_indep (rowPastSigma_le hZ t) (rowFutureSigma_le hZ (t + k))).mpr hind]

end RowMixing

section ArrayMixing

variable {ι : Type*} {T : ι → ℕ} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {E : Type*} [MeasurableSpace E]

/-- Triangular-array lag-$k$ $\beta$-mixing coefficient `arrayBetaMixing Z μ k`. -/
noncomputable def arrayBetaMixing (Z : ∀ i, Fin (T i) → Ω i → E)
    (μ : ∀ i, Measure (Ω i)) (k : ℕ) : ℝ :=
  sSup (Set.range fun i ↦ rowBetaMixing (Z i) (μ i) k)

/-- Definitional equality for `arrayBetaMixing`. -/
lemma arrayBetaMixing_def (Z : ∀ i, Fin (T i) → Ω i → E) (μ : ∀ i, Measure (Ω i)) (k : ℕ) :
    arrayBetaMixing Z μ k = sSup (Set.range fun i ↦ rowBetaMixing (Z i) (μ i) k) := rfl

/-- A triangular array `Z` is $\beta$-mixing if `arrayBetaMixing Z μ k → 0` as `k → ∞`. -/
def IsBetaMixingArray (Z : ∀ i, Fin (T i) → Ω i → E) (μ : ∀ i, Measure (Ω i)) : Prop :=
  Tendsto (arrayBetaMixing Z μ) atTop (𝓝 0)

/-- Definitional unfolding of `IsBetaMixingArray`. -/
lemma isBetaMixingArray_def (Z : ∀ i, Fin (T i) → Ω i → E) (μ : ∀ i, Measure (Ω i)) :
    IsBetaMixingArray Z μ = Tendsto (arrayBetaMixing Z μ) atTop (𝓝 0) := rfl

/-- Characterization of `IsBetaMixingArray`. -/
@[simp, grind =]
lemma isBetaMixingArray_iff {Z : ∀ i, Fin (T i) → Ω i → E} {μ : ∀ i, Measure (Ω i)} :
    IsBetaMixingArray Z μ ↔ Tendsto (arrayBetaMixing Z μ) atTop (𝓝 0) := Iff.rfl

/-- Nonnegativity of `arrayBetaMixing Z μ k`. -/
lemma arrayBetaMixing_nonneg (Z : ∀ i, Fin (T i) → Ω i → E) (μ : ∀ i, Measure (Ω i)) (k : ℕ) :
    0 ≤ arrayBetaMixing Z μ k :=
  Real.sSup_nonneg fun _ ⟨i, hr⟩ ↦ hr ▸ rowBetaMixing_nonneg (Z i) (μ i) k

/-- Every row's lag-$k$ $\beta$-mixing coefficient is bounded by `arrayBetaMixing Z μ k`. -/
lemma rowBetaMixing_le_arrayBetaMixing {Z : ∀ i, Fin (T i) → Ω i → E} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] (hZ : ∀ i s, Measurable (Z i s)) (i : ι) (k : ℕ) :
    rowBetaMixing (Z i) (μ i) k ≤ arrayBetaMixing Z μ k :=
  le_csSup ⟨1, fun _ ⟨j, hr⟩ ↦ hr ▸ rowBetaMixing_le_one (hZ j) k⟩ ⟨i, rfl⟩

/-- Universal upper bound `arrayBetaMixing Z μ k ≤ 1` for a measurable array on probability
spaces. -/
lemma arrayBetaMixing_le_one {Z : ∀ i, Fin (T i) → Ω i → E} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] (hZ : ∀ i s, Measurable (Z i s)) (k : ℕ) :
    arrayBetaMixing Z μ k ≤ 1 :=
  Real.sSup_le (fun _ ⟨i, hr⟩ ↦ hr ▸ rowBetaMixing_le_one (hZ i) k) zero_le_one

/-- `arrayBetaMixing Z μ` is antitone in the lag `k`. -/
theorem arrayBetaMixing_anti {Z : ∀ i, Fin (T i) → Ω i → E} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] (hZ : ∀ i s, Measurable (Z i s)) :
    Antitone (arrayBetaMixing Z μ) := fun k₁ _ hk ↦
  Real.sSup_le (fun _ ⟨i, hr⟩ ↦ hr ▸ (rowBetaMixing_anti (hZ i) hk).trans
    (rowBetaMixing_le_arrayBetaMixing hZ i k₁)) (arrayBetaMixing_nonneg Z μ k₁)

/-- Positive-lag triangular-array $\beta$-mixing coefficients vanish when every row has mutually
independent measurable coordinates. -/
theorem arrayBetaMixing_eq_zero_of_iIndepFun {Z : ∀ i, Fin (T i) → Ω i → E}
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hZ : ∀ i s, Measurable (Z i s)) (hindep : ∀ i, iIndepFun (Z i) (μ i)) {k : ℕ} (hk : 1 ≤ k) :
    arrayBetaMixing Z μ k = 0 := by
  refine le_antisymm (Real.sSup_le (fun _ ⟨i, hr⟩ ↦ ?_) le_rfl) (arrayBetaMixing_nonneg Z μ k)
  dsimp only at hr
  rw [← hr, rowBetaMixing_eq_zero_of_iIndepFun (hZ i) (hindep i) hk]

/-- Any measurable triangular array with mutually independent coordinates in each row satisfies
`IsBetaMixingArray`. -/
theorem isBetaMixingArray_of_iIndepFun {Z : ∀ i, Fin (T i) → Ω i → E} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] (hZ : ∀ i s, Measurable (Z i s))
    (hindep : ∀ i, iIndepFun (Z i) (μ i)) : IsBetaMixingArray Z μ := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (arrayBetaMixing_eq_zero_of_iIndepFun hZ hindep hk).symm

end ArrayMixing

end Papers.arxiv_2504_06453
