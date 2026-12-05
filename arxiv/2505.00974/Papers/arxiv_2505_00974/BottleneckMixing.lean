module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xuzhe Xia, Nicholas Kwan, and Lele Wang,
"On the Worst-Case Complexity of Gibbs Decoding for Reed--Muller Codes", arXiv:2505.00974 (v1),
https://arxiv.org/abs/2505.00974. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv-2505.00974/README.md.
-/

public import PaperLib.Probability.MarkovChain.Conductance
public import Papers.arxiv_2505_00974.MarkovErgodicity

/-!
# Bottleneck Ratio (Conductance) and Theorem 2 (Mixing-Time Lower Bound)

This module formalizes the second half of Section II-B (`\label{sec:MCMT}`, lines 252–267) of
`arXiv:2505.00974v1`: subset stationary mass $\mu(\mathcal{S})$, conditioned distribution
$\mu_{\mathcal{S}}$, subset bottleneck ratio $\Phi(\mathcal{S})$ (bridged directly to
`ProbabilityTheory.Kernel.conductanceRatio`), chain bottleneck ratio $\Phi(P)$, automatic
nonemptiness and positivity of $\Phi(P)$ for ergodic chains on nontrivial state spaces, and
**Theorem 2** (`\label{7.4}`, Levin–Peres Theorem 7.4: $T_{\mathrm{mix}} \ge \frac{1}{4\Phi(P)}$).

## Main declarations

* `Papers.«arxiv-2505.00974».subsetMass`, `Papers.«arxiv-2505.00974».condProbDist`,
  `Papers.«arxiv-2505.00974».isProbDist_condProbDist`.
* `Papers.«arxiv-2505.00974».subsetBottleneckRatio`,
  `Papers.«arxiv-2505.00974».subsetBottleneckRatio_singleton`,
  `Papers.«arxiv-2505.00974».subsetBottleneckRatio_eq_conductanceRatio`,
  `Papers.«arxiv-2505.00974».chainBottleneckRatio`,
  `Papers.«arxiv-2505.00974».chainBottleneckRatio_singleton_le`.
* `Papers.«arxiv-2505.00974».IsErgodicChain.exists_subsetMass_le_half`,
  `Papers.«arxiv-2505.00974».IsErgodicChain.chainBottleneckRatio_pos`,
  `Papers.«arxiv-2505.00974».one_div_four_mul_chainBottleneckRatio_le_tvMixingTime`,
  `Papers.«arxiv-2505.00974».IsErgodicChain.tvMixingTime_ge_inv_four_mul_chainBottleneckRatio`,
  `Papers.«arxiv-2505.00974».IsErgodicChain.tvMixingTime_ge_inv_four_mul_one_sub_self`:
  **Theorem 2** ($T_{\mathrm{mix}} \ge \frac{1}{4\Phi(P)}$) and its singleton specialization.

## Source correspondence

* `main.tex` (Section II-B `\label{sec:MCMT}`, lines 252–267,
  Theorem 2 `\label{7.4}`; Section IV, lines 352–359).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00974

open Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix NNReal ENNReal

/-! ### 1. Subset Stationary Mass and Conditioned Subset Distribution -/

section SubsetMass

variable {Ω : Type*}

/-- Stationary mass $\mu(\mathcal{S}) = \sum_{s \in \mathcal{S}} \mu(s)$ of a finite subset
$\mathcal{S} \subseteq \Omega$. -/
def subsetMass (μ : Ω → ℝ) (S : Finset Ω) : ℝ :=
  ∑ s ∈ S, μ s

/-- Definitional unfolding of `subsetMass`. -/
theorem subsetMass_def (μ : Ω → ℝ) (S : Finset Ω) :
    subsetMass μ S = ∑ s ∈ S, μ s := by rfl

/-- The subset mass of the empty set is zero. -/
@[simp, grind =]
theorem subsetMass_empty (μ : Ω → ℝ) : subsetMass μ ∅ = 0 := by
  simp [subsetMass_def]

/-- The subset mass of a singleton $\{s\}$ is $\mu(s)$. -/
@[simp, grind =]
theorem subsetMass_singleton (μ : Ω → ℝ) (s : Ω) : subsetMass μ {s} = μ s := by
  simp [subsetMass_def]

/-- For a nonnegative weight function $\mu$, `subsetMass μ S` is nonnegative. -/
theorem subsetMass_nonneg {μ : Ω → ℝ} (hμ : ∀ s, 0 ≤ μ s) (S : Finset Ω) :
    0 ≤ subsetMass μ S :=
  Finset.sum_nonneg fun s _ ↦ hμ s

/-- The subset mass of the full state space under a probability distribution is $1$. -/
theorem subsetMass_univ_of_isProbDist [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ) :
    subsetMass μ Finset.univ = 1 :=
  hμ.sum_eq_one

/-- For a probability distribution $\mu$, $\mu(\mathcal{S}) + \mu(\mathcal{S}^c) = 1$. -/
theorem subsetMass_add_compl_of_isProbDist [Fintype Ω] [DecidableEq Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) (S : Finset Ω) :
    subsetMass μ S + subsetMass μ Sᶜ = 1 := by
  rw [subsetMass_def, subsetMass_def, Finset.sum_add_sum_compl, hμ.sum_eq_one]

variable [DecidableEq Ω]

/-- Probability distribution $\mu_{\mathcal{S}}$ obtained by conditioning $\mu$ on a subset
$\mathcal{S} \subseteq \Omega$: $\mu_{\mathcal{S}}(x) = \mu(x) / \mu(\mathcal{S})$ for
$x \in \mathcal{S}$ and $0$ otherwise. -/
def condProbDist (μ : Ω → ℝ) (S : Finset Ω) (x : Ω) : ℝ :=
  if x ∈ S then μ x / subsetMass μ S else 0

/-- Definitional unfolding of `condProbDist`. -/
theorem condProbDist_def (μ : Ω → ℝ) (S : Finset Ω) :
    condProbDist μ S = fun x ↦ if x ∈ S then μ x / subsetMass μ S else 0 := by rfl

/-- Pointwise evaluation of `condProbDist`. -/
theorem condProbDist_apply (μ : Ω → ℝ) (S : Finset Ω) (x : Ω) :
    condProbDist μ S x = if x ∈ S then μ x / subsetMass μ S else 0 := by rfl

/-- Evaluation of `condProbDist μ S` inside `S`. -/
@[simp, grind =]
theorem condProbDist_of_mem (μ : Ω → ℝ) {S : Finset Ω} {x : Ω} (hx : x ∈ S) :
    condProbDist μ S x = μ x / subsetMass μ S := by
  simp [condProbDist_apply, hx]

/-- Evaluation of `condProbDist μ S` outside `S`. -/
@[simp, grind =]
theorem condProbDist_of_notMem (μ : Ω → ℝ) {S : Finset Ω} {x : Ω} (hx : x ∉ S) :
    condProbDist μ S x = 0 := by
  simp [condProbDist_apply, hx]

/-- Whenever $\mu \ge 0$ and $\mu(\mathcal{S}) > 0$, the conditioned distribution
`condProbDist μ S` is a probability distribution on $\Omega$. -/
theorem isProbDist_condProbDist [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) {S : Finset Ω}
    (hS : 0 < subsetMass μ S) : IsProbDist (condProbDist μ S) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [condProbDist_apply]
    split_ifs
    · exact div_nonneg (hμ x) hS.le
    · exact le_rfl
  · simp only [condProbDist_apply]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
      ← subsetMass_def, div_self hS.ne']

end SubsetMass

/-! ### 2. Bottleneck Ratio, Kernel Conductance Bridge, and Theorem 2 -/

section BottleneckRatio

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Bottleneck ratio (conductance) of a subset $\mathcal{S} \subseteq \Omega$:
$\Phi(\mathcal{S}) = \frac{\sum_{s_1 \in \mathcal{S},\, s_2 \in \Omega \setminus \mathcal{S}}
\mu(s_1) P(s_1, s_2)}{\sum_{s_1 \in \mathcal{S}} \mu(s_1)}$. -/
def subsetBottleneckRatio (P : Matrix Ω Ω ℝ) (μ : Ω → ℝ) (S : Finset Ω) : ℝ :=
  (∑ s₁ ∈ S, ∑ s₂ ∈ Sᶜ, μ s₁ * P s₁ s₂) / subsetMass μ S

/-- Definitional unfolding of `subsetBottleneckRatio`. -/
theorem subsetBottleneckRatio_def (P : Matrix Ω Ω ℝ) (μ : Ω → ℝ) (S : Finset Ω) :
    subsetBottleneckRatio P μ S =
      (∑ s₁ ∈ S, ∑ s₂ ∈ Sᶜ, μ s₁ * P s₁ s₂) / subsetMass μ S := by rfl

/-- For $\mu \ge 0$ and $P \ge 0$, `subsetBottleneckRatio P μ S` is nonnegative. -/
theorem subsetBottleneckRatio_nonneg {P : Matrix Ω Ω ℝ} (hP : ∀ s₁ s₂, 0 ≤ P s₁ s₂)
    {μ : Ω → ℝ} (hμ : ∀ s, 0 ≤ μ s) (S : Finset Ω) :
    0 ≤ subsetBottleneckRatio P μ S :=
  div_nonneg (Finset.sum_nonneg fun s₁ _ ↦ Finset.sum_nonneg fun s₂ _ ↦
    mul_nonneg (hμ s₁) (hP s₁ s₂)) (subsetMass_nonneg hμ S)

/-- For a row-stochastic matrix $P$, the complement sum $\sum_{s_2 \in \mathcal{S}^c} P(s_1, s_2)$
equals $1 - \sum_{s_2 \in \mathcal{S}} P(s_1, s_2)$. -/
private lemma sum_compl_eq_one_sub_of_isStochasticMatrix {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (S : Finset Ω) (s₁ : Ω) :
    ∑ s₂ ∈ Sᶜ, P s₁ s₂ = 1 - ∑ s₂ ∈ S, P s₁ s₂ := by
  have h := Finset.sum_add_sum_compl S (fun s₂ ↦ P s₁ s₂)
  rw [hP.row_sum s₁] at h
  linarith

/-- For a row-stochastic matrix $P$, the bottleneck ratio of any subset $\mathcal{S}$ can be
written as $\Phi(\mathcal{S}) = \frac{\sum_{s_1 \in \mathcal{S}} \mu(s_1)
(1 - \sum_{s_2 \in \mathcal{S}} P(s_1, s_2))}{\mu(\mathcal{S})}$. -/
theorem subsetBottleneckRatio_eq_sum_one_sub {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (μ : Ω → ℝ) (S : Finset Ω) :
    subsetBottleneckRatio P μ S =
      (∑ s₁ ∈ S, μ s₁ * (1 - ∑ s₂ ∈ S, P s₁ s₂)) / subsetMass μ S := by
  rw [subsetBottleneckRatio_def]
  congr 1
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [← Finset.mul_sum, sum_compl_eq_one_sub_of_isStochasticMatrix hP S s₁]

/-- For a row-stochastic matrix $P$ and a state $s \in \Omega$ with $\mu(s) \ne 0$, the bottleneck
ratio of the singleton subset $\{s\}$ simplifies to $\Phi(\{s\}) = 1 - P(s, s)$. -/
theorem subsetBottleneckRatio_singleton {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    {μ : Ω → ℝ} {s : Ω} (hμs : μ s ≠ 0) :
    subsetBottleneckRatio P μ {s} = 1 - P s s := by
  rw [subsetBottleneckRatio_eq_sum_one_sub hP, Finset.sum_singleton, Finset.sum_singleton,
    subsetMass_singleton, mul_div_cancel_left₀ _ hμs]

/-- Bottleneck ratio of a Markov chain $P$ with respect to stationary distribution $\mu$:
$\Phi(P) = \inf_{\mathcal{S} \subseteq \Omega,\, 0 < \mu(\mathcal{S}) \le 1/2} \Phi(\mathcal{S})$
(defaulting to $1$ if no subset has $0 < \mu(\mathcal{S}) \le 1/2$). -/
def chainBottleneckRatio (P : Matrix Ω Ω ℝ) (μ : Ω → ℝ) : ℝ :=
  @ite ℝ {S : Finset Ω | 0 < subsetMass μ S ∧ subsetMass μ S ≤ 1 / 2}.Nonempty
    (Classical.propDecidable _)
    (sInf (subsetBottleneckRatio P μ ''
      {S : Finset Ω | 0 < subsetMass μ S ∧ subsetMass μ S ≤ 1 / 2}))
    1

/-- Definitional unfolding of `chainBottleneckRatio`. -/
theorem chainBottleneckRatio_def (P : Matrix Ω Ω ℝ) (μ : Ω → ℝ) :
    chainBottleneckRatio P μ =
      @ite ℝ {S : Finset Ω | 0 < subsetMass μ S ∧ subsetMass μ S ≤ 1 / 2}.Nonempty
        (Classical.propDecidable _)
        (sInf (subsetBottleneckRatio P μ ''
          {S : Finset Ω | 0 < subsetMass μ S ∧ subsetMass μ S ≤ 1 / 2}))
        1 := by rfl

/-- When there exists a subset $\mathcal{S} \subseteq \Omega$ with $0 < \mu(\mathcal{S}) \le 1/2$,
the infimum in `chainBottleneckRatio P μ` is attained at some such subset $\mathcal{S}$. -/
theorem exists_subsetBottleneckRatio_eq_chainBottleneckRatio (P : Matrix Ω Ω ℝ) (μ : Ω → ℝ)
    (hne : {S : Finset Ω | 0 < subsetMass μ S ∧ subsetMass μ S ≤ 1 / 2}.Nonempty) :
    ∃ S : Finset Ω, (0 < subsetMass μ S ∧ subsetMass μ S ≤ 1 / 2) ∧
      subsetBottleneckRatio P μ S = chainBottleneckRatio P μ := by
  classical
  obtain ⟨S, hS, hEq⟩ := (hne.image (subsetBottleneckRatio P μ)).csInf_mem (Set.toFinite _)
  exact ⟨S, hS, by rw [chainBottleneckRatio_def, ite_eq_left hne, hEq]⟩

/-- For every subset $\mathcal{S} \subseteq \Omega$ with $0 < \mu(\mathcal{S}) \le 1/2$,
`chainBottleneckRatio P μ ≤ subsetBottleneckRatio P μ S`. -/
theorem chainBottleneckRatio_le_subsetBottleneckRatio (P : Matrix Ω Ω ℝ) (μ : Ω → ℝ)
    {S : Finset Ω} (hS0 : 0 < subsetMass μ S) (hS1 : subsetMass μ S ≤ 1 / 2) :
    chainBottleneckRatio P μ ≤ subsetBottleneckRatio P μ S := by
  classical
  have hne : {S : Finset Ω | 0 < subsetMass μ S ∧ subsetMass μ S ≤ 1 / 2}.Nonempty :=
    ⟨S, hS0, hS1⟩
  rw [chainBottleneckRatio_def, ite_eq_left hne]
  exact csInf_le (Set.toFinite _).bddBelow ⟨S, ⟨hS0, hS1⟩, rfl⟩

/-- For a row-stochastic matrix $P$ and any state $s \in \Omega$ with $0 < \mu(s) \le 1/2$,
the chain bottleneck ratio satisfies $\Phi(P) \le 1 - P(s, s)$. -/
theorem chainBottleneckRatio_singleton_le {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    {μ : Ω → ℝ} {s : Ω} (hs0 : 0 < μ s) (hs1 : μ s ≤ 1 / 2) :
    chainBottleneckRatio P μ ≤ 1 - P s s := by
  have hle := chainBottleneckRatio_le_subsetBottleneckRatio P μ (S := {s})
    (by simpa using hs0) (by simpa using hs1)
  rwa [subsetBottleneckRatio_singleton hP hs0.ne'] at hle

/-- For $\mu \ge 0$ and $P \ge 0$, `0 ≤ chainBottleneckRatio P μ`. -/
theorem chainBottleneckRatio_nonneg {P : Matrix Ω Ω ℝ} (hP : ∀ s₁ s₂, 0 ≤ P s₁ s₂)
    {μ : Ω → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    0 ≤ chainBottleneckRatio P μ := by
  classical
  by_cases hne : {S : Finset Ω | 0 < subsetMass μ S ∧ subsetMass μ S ≤ 1 / 2}.Nonempty
  · obtain ⟨S, _, hEq⟩ := exists_subsetBottleneckRatio_eq_chainBottleneckRatio P μ hne
    rw [← hEq]
    exact subsetBottleneckRatio_nonneg hP hμ S
  · rw [chainBottleneckRatio_def, ite_eq_right hne]
    exact zero_le_one

/-- Bridge between `subsetBottleneckRatio` and `ProbabilityTheory.Kernel.conductanceRatio` on a
discrete measurable state space. -/
theorem subsetBottleneckRatio_eq_conductanceRatio [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    {μ : Ω → ℝ} (hμ : IsProbDist μ) (S : Finset Ω) :
    subsetBottleneckRatio P μ S =
      (rowStochastic.toKernel
        ⟨Matrix.of fun x y ↦ ⟨P x y, hP.nonneg x y⟩, by
          rw [mem_rowStochastic_iff_sum]
          refine ⟨fun _ _ ↦ bot_le, fun x ↦ ?_⟩
          ext; push_cast; exact hP.row_sum x⟩).conductanceRatio
        hμ.toPMF.toMeasure (S : Set Ω) := by
  set M : rowStochastic ℝ≥0 Ω :=
    ⟨Matrix.of fun x y ↦ ⟨P x y, hP.nonneg x y⟩, by
      rw [mem_rowStochastic_iff_sum]
      refine ⟨fun _ _ ↦ bot_le, fun x ↦ ?_⟩
      ext; push_cast; exact hP.row_sum x⟩
  set κ := rowStochastic.toKernel M
  set π := hμ.toPMF.toMeasure
  have hπ_single (x : Ω) : π.real {x} = μ x := by
    rw [MeasureTheory.Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ.nonneg x)]
  have hκ_single (x y : Ω) : (κ x).real {y} = P x y := by
    rw [MeasureTheory.Measure.real, rowStochastic.toKernel_apply_singleton]; rfl
  have hπ_set : π.real (S : Set Ω) = subsetMass μ S := by
    rw [← MeasureTheory.sum_measureReal_singleton (s := S), subsetMass_def]
    exact Finset.sum_congr rfl fun x _ ↦ hπ_single x
  rw [Kernel.conductanceRatio_def, hπ_set, subsetBottleneckRatio_def]
  congr 1
  rw [Kernel.edgeFlow_def, ← Finset.sum_add_sum_compl S]
  have hcompl0 : ∑ x ∈ Sᶜ, ∑ y : Ω,
      (S : Set Ω).indicator (fun x ↦ (S : Set Ω)ᶜ.indicator
        (fun y ↦ π.real {x} * (κ x).real {y}) y) x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦
      Set.indicator_of_notMem (by simpa using Finset.mem_compl.mp hx) _
  rw [hcompl0, add_zero]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← Finset.sum_add_sum_compl S]
  have hin0 : ∑ y ∈ S,
      (S : Set Ω).indicator (fun x ↦ (S : Set Ω)ᶜ.indicator
        (fun y ↦ π.real {x} * (κ x).real {y}) y) x = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hx),
        Set.indicator_of_notMem (by simpa using hy)]
  rw [hin0, zero_add]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Set.indicator_of_mem (Finset.mem_coe.mpr hx),
    Set.indicator_of_mem (by simpa using Finset.mem_compl.mp hy), hπ_single x, hκ_single x y]

/-- One-step pushforward of the conditioned distribution `condProbDist μ S` by $P$. -/
theorem condProbDist_vecMul_apply (P : Matrix Ω Ω ℝ) (μ : Ω → ℝ) (S : Finset Ω) (x : Ω) :
    (condProbDist μ S ᵥ* P) x = (∑ y ∈ S, μ y * P y x) / subsetMass μ S := by
  simp only [vecMul, dotProduct, condProbDist_apply, ite_mul, zero_mul, div_mul_eq_mul_div]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]

/-- One-step total-variation displacement of the conditioned distribution $\mu_{\mathcal{S}}$
equals the subset bottleneck ratio $\Phi(\mathcal{S})$:
$\|\mu_{\mathcal{S}} P - \mu_{\mathcal{S}}\|_{\mathrm{TV}} = \Phi(\mathcal{S})$. -/
theorem tvDistVec_condProbDist_vecMul_self {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    {μ : Ω → ℝ} (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_stat : IsStationaryMeasure P μ)
    {S : Finset Ω} (hS : 0 < subsetMass μ S) :
    tvDistVec (condProbDist μ S ᵥ* P) (condProbDist μ S) = subsetBottleneckRatio P μ S := by
  rw [tvDistVec_apply, ← Finset.sum_add_sum_compl S]
  have hstat_eq (x : Ω) : (∑ y ∈ S, μ y * P y x) + (∑ y ∈ Sᶜ, μ y * P y x) = μ x := by
    rw [Finset.sum_add_sum_compl]
    exact congrFun ((isStationaryMeasure_iff P μ).mp hμ_stat) x
  have hsum_in :
      ∑ x ∈ S, |(condProbDist μ S ᵥ* P) x - condProbDist μ S x| =
        subsetBottleneckRatio P μ S := by
    have hterm (x : Ω) (hx : x ∈ S) :
        |(condProbDist μ S ᵥ* P) x - condProbDist μ S x| =
          (μ x - ∑ y ∈ S, μ y * P y x) / subsetMass μ S := by
      rw [condProbDist_vecMul_apply, condProbDist_of_mem μ hx, ← sub_div,
        abs_div, abs_of_pos hS]
      congr 1
      have hcompl_nn : 0 ≤ ∑ y ∈ Sᶜ, μ y * P y x :=
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (hμ_nn y) (hP.nonneg y x)
      have hle : ∑ y ∈ S, μ y * P y x ≤ μ x := by linarith [hstat_eq x]
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_sub_distrib]
    have hdouble :
        ∑ x ∈ S, μ x - ∑ x ∈ S, ∑ y ∈ S, μ y * P y x =
          ∑ y ∈ S, ∑ x ∈ Sᶜ, μ y * P y x := by
      rw [Finset.sum_comm (s := S) (t := S)]
      have hsplit :
          ∑ y ∈ S, μ y =
            (∑ y ∈ S, ∑ x ∈ S, μ y * P y x) + (∑ y ∈ S, ∑ x ∈ Sᶜ, μ y * P y x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_add_sum_compl, ← Finset.mul_sum, hP.row_sum y, mul_one]
      linarith
    rw [hdouble, ← subsetBottleneckRatio_def]
  have hsum_out :
      ∑ x ∈ Sᶜ, |(condProbDist μ S ᵥ* P) x - condProbDist μ S x| =
        subsetBottleneckRatio P μ S := by
    have hterm (x : Ω) (hx : x ∈ Sᶜ) :
        |(condProbDist μ S ᵥ* P) x - condProbDist μ S x| =
          (∑ y ∈ S, μ y * P y x) / subsetMass μ S := by
      rw [condProbDist_vecMul_apply, condProbDist_of_notMem μ (Finset.mem_compl.mp hx), sub_zero]
      exact abs_of_nonneg (div_nonneg
        (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hμ_nn y) (hP.nonneg y x)) hS.le)
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_comm, ← subsetBottleneckRatio_def]
  rw [hsum_in, hsum_out]; ring

/-- Multi-step total-variation displacement bound for the conditioned distribution
$\mu_{\mathcal{S}}$:
$\|\mu_{\mathcal{S}} P^t - \mu_{\mathcal{S}}\|_{\mathrm{TV}} \le t \cdot \Phi(\mathcal{S})$
for every $t \in \mathbb{N}$. -/
theorem tvDistVec_condProbDist_vecMul_pow_le {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    {μ : Ω → ℝ} (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_stat : IsStationaryMeasure P μ)
    {S : Finset Ω} (hS : 0 < subsetMass μ S) (t : ℕ) :
    tvDistVec (condProbDist μ S ᵥ* P ^ t) (condProbDist μ S) ≤
      (t : ℝ) * subsetBottleneckRatio P μ S := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc tvDistVec (condProbDist μ S ᵥ* P ^ (t + 1)) (condProbDist μ S)
        ≤ tvDistVec (condProbDist μ S ᵥ* P ^ (t + 1)) (condProbDist μ S ᵥ* P ^ t) +
            tvDistVec (condProbDist μ S ᵥ* P ^ t) (condProbDist μ S) :=
          tvDistVec_triangle _ _ _
      _ = tvDistVec ((condProbDist μ S ᵥ* P) ᵥ* P ^ t) (condProbDist μ S ᵥ* P ^ t) +
            tvDistVec (condProbDist μ S ᵥ* P ^ t) (condProbDist μ S) := by
          rw [pow_succ', ← vecMul_vecMul]
      _ ≤ tvDistVec (condProbDist μ S ᵥ* P) (condProbDist μ S) +
            (t : ℝ) * subsetBottleneckRatio P μ S :=
          add_le_add ((hP.pow t).tvDistVec_vecMul_le _ _) ih
      _ = ((t + 1 : ℕ) : ℝ) * subsetBottleneckRatio P μ S := by
          rw [tvDistVec_condProbDist_vecMul_self hP hμ_nn hμ_stat hS]; push_cast; ring

/-- The total-variation distance between the conditioned distribution $\mu_{\mathcal{S}}$ and $\mu$
is at least $1 - \mu(\mathcal{S})$. -/
theorem one_sub_subsetMass_le_tvDistVec_condProbDist {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {S : Finset Ω} (hS : 0 < subsetMass μ S) :
    1 - subsetMass μ S ≤ tvDistVec (condProbDist μ S) μ := by
  have hcond : IsProbDist (condProbDist μ S) := isProbDist_condProbDist hμ.nonneg hS
  have heq : ∑ x : Ω, condProbDist μ S x = ∑ x : Ω, μ x := by
    rw [hcond.sum_eq_one, hμ.sum_eq_one]
  have hbd := abs_sum_sub_le_tvDistVec heq S
  have hsum : ∑ x ∈ S, (condProbDist μ S x - μ x) = 1 - subsetMass μ S := by
    rw [Finset.sum_sub_distrib, ← subsetMass_def]
    congr 1
    calc ∑ x ∈ S, condProbDist μ S x
        = ∑ x ∈ S, (μ x / subsetMass μ S) :=
          Finset.sum_congr rfl fun x hx ↦ condProbDist_of_mem μ hx
      _ = 1 := by rw [← Finset.sum_div, ← subsetMass_def, div_self hS.ne']
  exact (le_abs_self _).trans (hsum ▸ hbd)

/-- When $0 < \mu(\mathcal{S}) \le 1/2$, the total-variation distance between $\mu_{\mathcal{S}}$
and $\mu$ is at least $1/2$. -/
theorem half_le_tvDistVec_condProbDist {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {S : Finset Ω} (hS0 : 0 < subsetMass μ S) (hS1 : subsetMass μ S ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ tvDistVec (condProbDist μ S) μ :=
  (by linarith : (1 / 2 : ℝ) ≤ 1 - subsetMass μ S).trans
    (one_sub_subsetMass_le_tvDistVec_condProbDist hμ hS0)

/-- At any step $t$ for which $\|\mu_{\mathcal{S}} P^t - \mu\|_{\mathrm{TV}} \le 1/4$ (where
$0 < \mu(\mathcal{S}) \le 1/2$), we have $1/4 \le t \cdot \Phi(\mathcal{S})$. -/
theorem quarter_le_mul_subsetBottleneckRatio_of_tvDistVec_le {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) {μ : Ω → ℝ} (hμ_prob : IsProbDist μ)
    (hμ_stat : IsStationaryMeasure P μ) {S : Finset Ω}
    (hS0 : 0 < subsetMass μ S) (hS1 : subsetMass μ S ≤ 1 / 2) {t : ℕ}
    (ht : tvDistVec (condProbDist μ S ᵥ* P ^ t) μ ≤ 1 / 4) :
    (1 / 4 : ℝ) ≤ (t : ℝ) * subsetBottleneckRatio P μ S := by
  have h1 : (1 / 2 : ℝ) ≤ tvDistVec (condProbDist μ S) μ :=
    half_le_tvDistVec_condProbDist hμ_prob hS0 hS1
  have h2 : tvDistVec (condProbDist μ S) μ ≤
      tvDistVec (condProbDist μ S ᵥ* P ^ t) (condProbDist μ S) +
        tvDistVec (condProbDist μ S ᵥ* P ^ t) μ := by
    rw [tvDistVec_comm (condProbDist μ S ᵥ* P ^ t) (condProbDist μ S)]
    exact tvDistVec_triangle _ _ _
  have h3 := tvDistVec_condProbDist_vecMul_pow_le hP hμ_prob.nonneg hμ_stat hS0 t
  linarith

/-- For any subset $\mathcal{S} \subseteq \Omega$ with $0 < \mu(\mathcal{S}) \le 1/2$, if the chain
mixes to total-variation distance $1/4$, then
$1/4 \le T_{\mathrm{mix}} \cdot \Phi(\mathcal{S})$. -/
theorem quarter_le_tvMixingTime_mul_subsetBottleneckRatio {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) {μ : Ω → ℝ} (hμ_prob : IsProbDist μ)
    (hμ_stat : IsStationaryMeasure P μ) {S : Finset Ω}
    (hS0 : 0 < subsetMass μ S) (hS1 : subsetMass μ S ≤ 1 / 2)
    (hex : ∃ t : ℕ, P.maxTvDist μ t ≤ 1 / 4) :
    (1 / 4 : ℝ) ≤ (tvMixingTime P μ : ℝ) * subsetBottleneckRatio P μ S := by
  have hcond : IsProbDist (condProbDist μ S) := isProbDist_condProbDist hμ_prob.nonneg hS0
  have ht : tvDistVec (condProbDist μ S ᵥ* P ^ (tvMixingTime P μ)) μ ≤ 1 / 4 := by
    refine (tvDistVec_vecMul_pow_le_maxTvDist P μ (tvMixingTime P μ) hcond).trans ?_
    rw [tvMixingTime_def]
    exact maxTvDist_mixingTime_le hex
  exact quarter_le_mul_subsetBottleneckRatio_of_tvDistVec_le hP hμ_prob hμ_stat hS0 hS1 ht

/-- Whenever $\{S \subseteq \Omega : 0 < \mu(S) \le 1/2\}$ is nonempty and the chain mixes to
total-variation distance $1/4$, we have $1/4 \le T_{\mathrm{mix}} \cdot \Phi(P)$. -/
theorem quarter_le_tvMixingTime_mul_chainBottleneckRatio {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) {μ : Ω → ℝ} (hμ_prob : IsProbDist μ)
    (hμ_stat : IsStationaryMeasure P μ)
    (hne : {S : Finset Ω | 0 < subsetMass μ S ∧ subsetMass μ S ≤ 1 / 2}.Nonempty)
    (hex : ∃ t : ℕ, P.maxTvDist μ t ≤ 1 / 4) :
    (1 / 4 : ℝ) ≤ (tvMixingTime P μ : ℝ) * chainBottleneckRatio P μ := by
  obtain ⟨S, ⟨hS0, hS1⟩, hEq⟩ := exists_subsetBottleneckRatio_eq_chainBottleneckRatio P μ hne
  rw [← hEq]
  exact quarter_le_tvMixingTime_mul_subsetBottleneckRatio hP hμ_prob hμ_stat hS0 hS1 hex

/-- Bottleneck lower bound on mixing time (general form): $T_{\mathrm{mix}} \ge \frac{1}{4\Phi(P)}$
whenever $\{S : 0 < \mu(S) \le 1/2\}$ is nonempty, $\Phi(P) > 0$, and $1/4$-mixing is achieved. -/
theorem one_div_four_mul_chainBottleneckRatio_le_tvMixingTime {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) {μ : Ω → ℝ} (hμ_prob : IsProbDist μ)
    (hμ_stat : IsStationaryMeasure P μ)
    (hne : {S : Finset Ω | 0 < subsetMass μ S ∧ subsetMass μ S ≤ 1 / 2}.Nonempty)
    (hΦ : 0 < chainBottleneckRatio P μ)
    (hex : ∃ t : ℕ, P.maxTvDist μ t ≤ 1 / 4) :
    1 / (4 * chainBottleneckRatio P μ) ≤ (tvMixingTime P μ : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have h := quarter_le_tvMixingTime_mul_chainBottleneckRatio hP hμ_prob hμ_stat hne hex
  linarith

/-- On a nontrivial finite state space, an ergodic chain's stationary distribution $\mu$ always
admits a subset $\mathcal{S}$ (in fact, a singleton) with $0 < \mu(\mathcal{S}) \le 1/2$. -/
theorem IsErgodicChain.exists_subsetMass_le_half [Nontrivial Ω] {P : Matrix Ω Ω ℝ}
    (hErg : IsErgodicChain P) {μ : Ω → ℝ} (hμ_prob : IsProbDist μ)
    (hμ_stat : IsStationaryMeasure P μ) :
    {S : Finset Ω | 0 < subsetMass μ S ∧ subsetMass μ S ≤ 1 / 2}.Nonempty := by
  obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne Ω
  have hpos : ∀ s : Ω, 0 < μ s := stationary_pos_of_isIrreducible hErg.isIrreducible hμ_prob hμ_stat
  have hsum_le : μ s₁ + μ s₂ ≤ 1 := by
    have hpair : μ s₁ + μ s₂ = ∑ s ∈ ({s₁, s₂} : Finset Ω), μ s := (Finset.sum_pair hne).symm
    rw [hpair, ← hμ_prob.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg hμ_prob.nonneg
  by_cases h1 : μ s₁ ≤ 1 / 2
  · exact ⟨{s₁}, by simpa using hpos s₁, by simpa using h1⟩
  · exact ⟨{s₂}, by simpa using hpos s₂, by simp; linarith⟩

/-- For an ergodic chain on a nontrivial finite state space, every admissible subset
$0 < \mu(\mathcal{S}) \le 1/2$ has strictly positive bottleneck ratio $\Phi(\mathcal{S}) > 0$. -/
theorem IsErgodicChain.subsetBottleneckRatio_pos {P : Matrix Ω Ω ℝ}
    (hErg : IsErgodicChain P) {μ : Ω → ℝ} (hμ_prob : IsProbDist μ)
    (hμ_stat : IsStationaryMeasure P μ) {S : Finset Ω}
    (hS0 : 0 < subsetMass μ S) (hS1 : subsetMass μ S ≤ 1 / 2) :
    0 < subsetBottleneckRatio P μ S := by
  have hpos : ∀ s : Ω, 0 < μ s := stationary_pos_of_isIrreducible hErg.isIrreducible hμ_prob hμ_stat
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, subsetMass_empty] at hS0
    exact lt_irrefl 0 hS0
  have hScne : Sᶜ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
    rw [hemp, subsetMass_univ_of_isProbDist hμ_prob] at hS1
    linarith
  have hex_edge : ∃ s₁ ∈ S, ∃ s₂ ∈ Sᶜ, 0 < P s₁ s₂ := by
    by_contra hno
    push Not at hno
    have hzero_step : ∀ s₁ ∈ S, ∀ s₂ ∈ Sᶜ, P s₁ s₂ = 0 := fun s₁ h1 s₂ h2 ↦
      le_antisymm (hno s₁ h1 s₂ h2) (hErg.nonneg s₁ s₂)
    have hzero_pow : ∀ t : ℕ, ∀ s₁ ∈ S, ∀ s₂ ∈ Sᶜ, (P ^ t) s₁ s₂ = 0 := by
      intro t
      induction t with
      | zero =>
        intro s₁ h1 s₂ h2
        have hne : s₁ ≠ s₂ := fun h ↦ (Finset.mem_compl.mp h2) (h ▸ h1)
        simp [Matrix.one_apply_ne hne]
      | succ t ih =>
        intro s₁ h1 s₂ h2
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx : x ∈ S
        · rw [hzero_step x hx s₂ h2, mul_zero]
        · rw [ih s₁ h1 x (Finset.mem_compl.mpr hx), zero_mul]
    obtain ⟨s₁, hs₁⟩ := hSne
    obtain ⟨s₂, hs₂⟩ := hScne
    obtain ⟨t, ht⟩ := hErg.exists_pow_nonneg_pos s₁ s₂
    linarith [hzero_pow t s₁ hs₁ s₂ hs₂]
  obtain ⟨s₁, hs₁, s₂, hs₂, hPpos⟩ := hex_edge
  rw [subsetBottleneckRatio_def]
  refine div_pos ?_ hS0
  have hterm_pos : 0 < μ s₁ * P s₁ s₂ := mul_pos (hpos s₁) hPpos
  have hinner : μ s₁ * P s₁ s₂ ≤ ∑ y ∈ Sᶜ, μ s₁ * P s₁ y :=
    Finset.single_le_sum (fun y _ ↦ mul_nonneg (hpos s₁).le (hErg.nonneg s₁ y)) hs₂
  have houter : ∑ y ∈ Sᶜ, μ s₁ * P s₁ y ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, μ x * P x y :=
    Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hpos x).le (hErg.nonneg x y)) hs₁
  linarith

/-- For an ergodic chain on a nontrivial finite state space, the chain bottleneck ratio is strictly
positive: $0 < \Phi(P)$. -/
theorem IsErgodicChain.chainBottleneckRatio_pos [Nontrivial Ω] {P : Matrix Ω Ω ℝ}
    (hErg : IsErgodicChain P) {μ : Ω → ℝ} (hμ_prob : IsProbDist μ)
    (hμ_stat : IsStationaryMeasure P μ) :
    0 < chainBottleneckRatio P μ := by
  have hne := hErg.exists_subsetMass_le_half hμ_prob hμ_stat
  obtain ⟨S, ⟨hS0, hS1⟩, hEq⟩ := exists_subsetBottleneckRatio_eq_chainBottleneckRatio P μ hne
  rw [← hEq]
  exact hErg.subsetBottleneckRatio_pos hμ_prob hμ_stat hS0 hS1

/-- **Theorem 2 (`\label{7.4}`, Levin–Peres Theorem 7.4)**: for any ergodic row-stochastic Markov
chain $P$ on a nontrivial finite state space $\Omega$ with stationary probability distribution
$\mu$, the total variation mixing time satisfies $T_{\mathrm{mix}} \ge \frac{1}{4 \Phi(P)}$. -/
theorem IsErgodicChain.tvMixingTime_ge_inv_four_mul_chainBottleneckRatio [Nontrivial Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hErg : IsErgodicChain P) {μ : Ω → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_stat : IsStationaryMeasure P μ) :
    1 / (4 * chainBottleneckRatio P μ) ≤ (tvMixingTime P μ : ℝ) := by
  have hne := hErg.exists_subsetMass_le_half hμ_prob hμ_stat
  have hΦ := hErg.chainBottleneckRatio_pos hμ_prob hμ_stat
  obtain ⟨t, ht⟩ :=
    hErg.isPrimitive.exists_forall_tvDistVec_vecMul_pow_le hP hμ_stat hμ_prob
      (by norm_num : (0 : ℝ) < 1 / 4)
  exact one_div_four_mul_chainBottleneckRatio_le_tvMixingTime hP hμ_prob hμ_stat hne hΦ
    ⟨t, maxTvDist_le_of_forall (by norm_num) ht⟩

/-- Singleton bottleneck lower bound on mixing time for an ergodic row-stochastic Markov chain $P$:
for any state $s \in \Omega$ with $0 < \mu(s) \le 1/2$ and $P(s, s) < 1$,
$T_{\mathrm{mix}} \ge \frac{1}{4(1 - P(s, s))}$. -/
theorem IsErgodicChain.tvMixingTime_ge_inv_four_mul_one_sub_self {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hErg : IsErgodicChain P) {μ : Ω → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_stat : IsStationaryMeasure P μ)
    {s : Ω} (hs0 : 0 < μ s) (hs1 : μ s ≤ 1 / 2) (hPss : P s s < 1) :
    1 / (4 * (1 - P s s)) ≤ (tvMixingTime P μ : ℝ) := by
  have : Nonempty Ω := hμ_prob.nonempty
  obtain ⟨t, ht⟩ :=
    hErg.isPrimitive.exists_forall_tvDistVec_vecMul_pow_le hP hμ_stat hμ_prob
      (by norm_num : (0 : ℝ) < 1 / 4)
  have hq := quarter_le_tvMixingTime_mul_subsetBottleneckRatio hP hμ_prob hμ_stat
    (S := {s}) (by simpa using hs0) (by simpa using hs1)
    ⟨t, maxTvDist_le_of_forall (by norm_num) ht⟩
  rw [subsetBottleneckRatio_singleton hP hs0.ne'] at hq
  rw [div_le_iff₀ (by linarith)]
  linarith

end BottleneckRatio

end Papers.arxiv_2505_00974
