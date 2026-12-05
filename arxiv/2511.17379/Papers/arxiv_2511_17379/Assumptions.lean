module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Wen, Aaron L. Sarvet, Jessica G. Young,
   "On treating right-censoring events like treatments", arXiv:2511.17379 (v1),
   https://arxiv.org/abs/2511.17379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2511_17379.CovHist

/-!
# Identifying Assumptions and Causal Classes $\mathcal{M}_1$, $\mathcal{M}_2$, $\mathcal{M}_2'$

Formalizes the longitudinal conditioning strata, stratum-relative conditional independence
`CondIndepOn`, and causal model classes $\mathcal{M}_1$, $\mathcal{M}_2$, and $\mathcal{M}_2'$ in
Sections 5 and 6 of Lan Wen, Aaron L. Sarvet, and Jessica G. Young, *"On treating right-censoring
events like treatments"* (`arXiv:2511.17379v1`).

## Main declarations

- `Papers.arxiv_2511_17379.stratumSurvUncens`, `Papers.arxiv_2511_17379.stratumActUncens`,
  `Papers.arxiv_2511_17379.stratumPreOutcome`, `Papers.arxiv_2511_17379.stratumSurvAdherent`
- `Papers.arxiv_2511_17379.CondIndepOn`, `Papers.arxiv_2511_17379.condIndepOn_iff_condIndepFun`
- `Papers.arxiv_2511_17379.CondCensoringExchangeable`,
  `Papers.arxiv_2511_17379.CondTreatmentExchangeableElim`,
  `Papers.arxiv_2511_17379.IsConsistentElim`,
  `Papers.arxiv_2511_17379.HasSequentialPositivity`,
  `Papers.arxiv_2511_17379.hasSequentialPositivity_iff_pointwise`,
  `Papers.arxiv_2511_17379.IsInClassM1`
- `Papers.arxiv_2511_17379.CondIndepNonObsNat`,
  `Papers.arxiv_2511_17379.CondTreatmentExchangeableNat`,
  `Papers.arxiv_2511_17379.IsConsistentNat`,
  `Papers.arxiv_2511_17379.IsInClassM2`
- `Papers.arxiv_2511_17379.CondIndepNonObsFactual`,
  `Papers.arxiv_2511_17379.CondTreatmentExchangeableUncensFree`,
  `Papers.arxiv_2511_17379.IsInClassM2Prime`,
  `Papers.arxiv_2511_17379.IsInClassM2PrimeWithIrrelevance`

## Source correspondence

- `newmain.tex:600-610` (`\label{eq:cenoutE}`, Assumptions 1.1--1.4, Definition 3):
  `CondCensoringExchangeable`, `CondTreatmentExchangeableElim`,
  `LiteralCondTreatmentExchangeableElim`, `IsConsistentElim`, `HasSequentialPositivity`,
  `hasSequentialPositivity_iff_pointwise`, `IsInClassM1`, `IsInLiteralClassM1`.
- `newmain.tex:644-656` (`\label{eq:condIC}`, Assumptions 2.1a, 2.2a, 2.3, Definition 4):
  `CondIndepNonObsNat`, `CondTreatmentExchangeableNat`, `LiteralCondTreatmentExchangeableNat`,
  `IsConsistentNat`, `IsInClassM2`, `IsInLiteralClassM2`.
- `newmain.tex:715-734` (`\label{eq:condIC2}`, Assumptions 2.1b, 2.2b, $\mathcal{M}_2'$):
  `CondIndepNonObsFactual`, `CondTreatmentExchangeableUncensFree`,
  `LiteralCondTreatmentExchangeableUncensFree`, `IsInClassM2Prime`,
  `IsInClassM2PrimeWithIrrelevance`, `IsInLiteralClassM2Prime`.

## Formalization Notes

- `newmain.tex:603,650,730`: Assumptions 1.2, 2.2a, and 2.2b write treatment index $A_k$ (for
  $k = 1, \dots, K$, leaving baseline treatment $A_0$ unconstrained and conditioning prior to
  $(Y_k, \mathbf{L}_k)$) rather than $A_{k-1}$ given $(\overline{\mathbf{L}}_{k-1},
  \overline{A}_{k-2} = \overline{g}_{k-2}, \overline{Y}_{k-1} = 1, \dots)$ matching Assumption 1.4
  (`newmain.tex:605`). Both the repaired predicates (`CondTreatmentExchangeable*`) and the literal
  $A_k$ predicates (`LiteralCondTreatmentExchangeable*`) are defined here; see
  `README.md#formalization-notes` and
  `ErrataCounterexamples.lean`.
- `newmain.tex:733`: $\mathcal{M}_2'$ is stated from Assumptions 1.4, 2.1b, 2.2b, and 2.3 without
  repeating right-censoring event irrelevance; `IsInClassM2Prime` suffices to identify $\Psi_2^g$,
  whereas `IsInClassM2PrimeWithIrrelevance` is needed for the $\Psi_1^g$ half of Proposition 3.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2511_17379

public section

/-! ### 1. Conditioning strata and stratum-relative conditional independence `CondIndepOn` -/

section StrataDefs

variable {Ω J : Type*} {𝒜 : ℕ → Type*}

/-- Post-`m` alive, uncensored, and regime-adherent stratum
$\{\overline{Y}_m = 1,\; \overline{A}_{m-1} = \overline{g}_{m-1},\; \overline{\Delta}_m = 0\}$. -/
def stratumSurvUncens (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (m : ℕ) : Set Ω :=
  {ω | (∀ i ≤ m, Y i ω = true) ∧ (∀ i < m, A i ω = g i) ∧
    (∀ i ≤ m, nonObsIndicator C i ω = false)}

/-- Post-$A_{k-1}$ alive, uncensored, and adherent stratum
$\{\overline{Y}_{k-1} = 1,\; \overline{A}_{k-1} = \overline{g}_{k-1},\;
\overline{\Delta}_{k-1} = 0\}$. -/
def stratumActUncens (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (k : ℕ) : Set Ω :=
  stratumSurvUncens A C Y g (k - 1) ∩ {ω | A (k - 1) ω = g (k - 1)}

/-- Pre-$Y_k$ alive, uncensored through `k`, and adherent stratum
$\{\overline{Y}_{k-1} = 1,\; \overline{A}_{k-1} = \overline{g}_{k-1},\; \overline{\Delta}_k = 0\}$.
-/
def stratumPreOutcome (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (k : ℕ) : Set Ω :=
  stratumActUncens A C Y g k ∩ {ω | nonObsIndicator C k ω = false}

/-- Uncensored-free adherent survival stratum
$\{\overline{Y}_m = 1,\; \overline{A}_{m-1} = \overline{g}_{m-1}\}$ used in Section 6. -/
def stratumSurvAdherent (A : (m : ℕ) → Ω → 𝒜 m) (Y : ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (m : ℕ) : Set Ω :=
  {ω | (∀ i ≤ m, Y i ω = true) ∧ ∀ i < m, A i ω = g i}

theorem stratumSurvUncens_def (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (m : ℕ) :
    stratumSurvUncens A C Y g m =
      {ω | (∀ i ≤ m, Y i ω = true) ∧ (∀ i < m, A i ω = g i) ∧
        (∀ i ≤ m, nonObsIndicator C i ω = false)} := by rfl

theorem mem_stratumSurvUncens_iff {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {m : ℕ} {ω : Ω} :
    ω ∈ stratumSurvUncens A C Y g m ↔
      (∀ i ≤ m, Y i ω = true) ∧ (∀ i < m, A i ω = g i) ∧
        (∀ i ≤ m, nonObsIndicator C i ω = false) := by rfl

theorem stratumActUncens_def (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (k : ℕ) :
    stratumActUncens A C Y g k =
      stratumSurvUncens A C Y g (k - 1) ∩ {ω | A (k - 1) ω = g (k - 1)} := by rfl

theorem mem_stratumActUncens_iff {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {k : ℕ} {ω : Ω} :
    ω ∈ stratumActUncens A C Y g k ↔
      ω ∈ stratumSurvUncens A C Y g (k - 1) ∧ A (k - 1) ω = g (k - 1) := by rfl

theorem stratumPreOutcome_def (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (k : ℕ) :
    stratumPreOutcome A C Y g k =
      stratumActUncens A C Y g k ∩ {ω | nonObsIndicator C k ω = false} := by rfl

theorem mem_stratumPreOutcome_iff {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {k : ℕ} {ω : Ω} :
    ω ∈ stratumPreOutcome A C Y g k ↔
      ω ∈ stratumActUncens A C Y g k ∧ nonObsIndicator C k ω = false := by rfl

theorem stratumSurvAdherent_def (A : (m : ℕ) → Ω → 𝒜 m) (Y : ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (m : ℕ) :
    stratumSurvAdherent A Y g m =
      {ω | (∀ i ≤ m, Y i ω = true) ∧ ∀ i < m, A i ω = g i} := by rfl

theorem mem_stratumSurvAdherent_iff {A : (m : ℕ) → Ω → 𝒜 m} {Y : ℕ → Ω → Bool}
    {g : (m : ℕ) → 𝒜 m} {m : ℕ} {ω : Ω} :
    ω ∈ stratumSurvAdherent A Y g m ↔
      (∀ i ≤ m, Y i ω = true) ∧ ∀ i < m, A i ω = g i := by rfl

/-- At `m = 0`, under `IsSurvivalProcess Y` and `IsMonotoneCensoring C`, `stratumSurvUncens` is the
entire sample space `univ`. -/
theorem stratumSurvUncens_zero_eq_univ {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} (hY : IsSurvivalProcess Y) (hC : IsMonotoneCensoring C)
    (g : (m : ℕ) → 𝒜 m) : stratumSurvUncens A C Y g 0 = univ := by
  ext ω
  simp only [stratumSurvUncens, mem_ofPred_eq, mem_univ, iff_true]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i hi ↦ ?_⟩
  · obtain rfl : i = 0 := by omega
    exact (isSurvivalProcess_iff.mp hY).1 ω
  · obtain rfl : i = 0 := by omega
    exact hC.nonObsIndicator_zero ω

/-- Recursive step `stratumSurvUncens A C Y g k = stratumPreOutcome A C Y g k ∩ {Y k = true}` for
`k ≥ 1`. -/
theorem stratumSurvUncens_eq_preOutcome_inter {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {k : ℕ} (hk : 1 ≤ k) :
    stratumSurvUncens A C Y g k = stratumPreOutcome A C Y g k ∩ {ω | Y k ω = true} := by
  ext ω
  simp only [stratumSurvUncens, stratumPreOutcome, stratumActUncens, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hY, hA, hC⟩
    exact ⟨⟨⟨⟨fun i hi ↦ hY i (by omega), fun i hi ↦ hA i (by omega),
      fun i hi ↦ hC i (by omega)⟩, hA (k - 1) (by omega)⟩, hC k le_rfl⟩, hY k le_rfl⟩
  · rintro ⟨⟨⟨⟨hY, hA, hC⟩, hAk⟩, hCk⟩, hYk⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hik : i = k
      · exact hik ▸ hYk
      · exact hY i (by omega)
    · by_cases hik : i = k - 1
      · exact hik ▸ hAk
      · exact hA i (by omega)
    · by_cases hik : i = k
      · exact hik ▸ hCk
      · exact hC i (by omega)

end StrataDefs

section StrataMeasurability

variable {Ω J : Type*} [MeasurableSpace Ω] {ℒ 𝒜 : ℕ → Type*}

/-- Measurability of `stratumSurvUncens A C Y g m`. -/
theorem measurableSet_stratumSurvUncens [Countable J] [∀ m, MeasurableSpace (𝒜 m)]
    [∀ m, MeasurableSingletonClass (𝒜 m)] {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} (hA : ∀ m, Measurable (A m)) (hC : ∀ m j, Measurable (C m j))
    (hY : ∀ m, Measurable (Y m)) (g : (m : ℕ) → 𝒜 m) (m : ℕ) :
    MeasurableSet (stratumSurvUncens A C Y g m) := by
  have h1 : stratumSurvUncens A C Y g m =
      (⋂ i : Fin (m + 1), Y i.1 ⁻¹' {true}) ∩
      (⋂ i : Fin m, A i.1 ⁻¹' {g i.1}) ∩
      (⋂ i : Fin (m + 1), nonObsIndicator C i.1 ⁻¹' {false}) := by
    ext ω
    simp only [stratumSurvUncens, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
      mem_singleton_iff, Fin.forall_iff, Nat.lt_succ_iff]
    tauto
  rw [h1]
  refine ((MeasurableSet.iInter fun (i : Fin (m + 1)) ↦
      hY i.1 (measurableSet_singleton true)).inter
    (MeasurableSet.iInter fun (i : Fin m) ↦
      hA i.1 (measurableSet_singleton (g i.1)))).inter
    (MeasurableSet.iInter fun (i : Fin (m + 1)) ↦
      measurable_nonObsIndicator (hC i.1) (measurableSet_singleton false))

/-- Measurability of `stratumActUncens A C Y g k`. -/
theorem measurableSet_stratumActUncens [Countable J] [∀ m, MeasurableSpace (𝒜 m)]
    [∀ m, MeasurableSingletonClass (𝒜 m)] {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} (hA : ∀ m, Measurable (A m)) (hC : ∀ m j, Measurable (C m j))
    (hY : ∀ m, Measurable (Y m)) (g : (m : ℕ) → 𝒜 m) (k : ℕ) :
    MeasurableSet (stratumActUncens A C Y g k) :=
  (measurableSet_stratumSurvUncens hA hC hY g (k - 1)).inter
    (hA (k - 1) (measurableSet_singleton (g (k - 1))))

/-- Measurability of `stratumPreOutcome A C Y g k`. -/
theorem measurableSet_stratumPreOutcome [Countable J] [∀ m, MeasurableSpace (𝒜 m)]
    [∀ m, MeasurableSingletonClass (𝒜 m)] {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} (hA : ∀ m, Measurable (A m)) (hC : ∀ m j, Measurable (C m j))
    (hY : ∀ m, Measurable (Y m)) (g : (m : ℕ) → 𝒜 m) (k : ℕ) :
    MeasurableSet (stratumPreOutcome A C Y g k) :=
  (measurableSet_stratumActUncens hA hC hY g k).inter
    (measurable_nonObsIndicator (hC k) (measurableSet_singleton false))

/-- Measurability of `stratumSurvAdherent A Y g m`. -/
theorem measurableSet_stratumSurvAdherent [∀ m, MeasurableSpace (𝒜 m)]
    [∀ m, MeasurableSingletonClass (𝒜 m)] {A : (m : ℕ) → Ω → 𝒜 m} {Y : ℕ → Ω → Bool}
    (hA : ∀ m, Measurable (A m)) (hY : ∀ m, Measurable (Y m)) (g : (m : ℕ) → 𝒜 m) (m : ℕ) :
    MeasurableSet (stratumSurvAdherent A Y g m) := by
  have h1 : stratumSurvAdherent A Y g m =
      (⋂ i : Fin (m + 1), Y i.1 ⁻¹' {true}) ∩ (⋂ i : Fin m, A i.1 ⁻¹' {g i.1}) := by
    ext ω
    simp only [stratumSurvAdherent, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage,
      mem_singleton_iff, Fin.forall_iff, Nat.lt_succ_iff]
  rw [h1]
  exact (MeasurableSet.iInter fun (i : Fin (m + 1)) ↦
      hY i.1 (measurableSet_singleton true)).inter
    (MeasurableSet.iInter fun (i : Fin m) ↦ hA i.1 (measurableSet_singleton (g i.1)))

private lemma condIndepFun_congr_measurableSpace {Ω₀ 𝒳 𝒵 : Type*} {mΩ : MeasurableSpace Ω₀}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [StandardBorelSpace Ω₀] {μ : Measure Ω₀}
    (hfin : IsFiniteMeasure μ) {m₁ m₂ : MeasurableSpace Ω₀} (heq : m₁ = m₂) (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) (X : Ω₀ → 𝒳) (Z : Ω₀ → 𝒵) :
    @CondIndepFun Ω₀ m₁ mΩ _ h₁ 𝒳 𝒵 _ _ X Z μ hfin ↔
      @CondIndepFun Ω₀ m₂ mΩ _ h₂ 𝒳 𝒵 _ _ X Z μ hfin := by
  subst heq; rfl

/-- Conditional independence $X \independent Z \mid (W, \omega \in S)$: conditional independence of
`X` and `Z` given the pullback $\sigma$-algebra of `W` under the conditional measure `P[|S]`. -/
def CondIndepOn {𝒳 𝒵 𝒲 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒲] [StandardBorelSpace Ω] (P : Measure Ω)
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (W : Ω → 𝒲) (S : Set Ω) : Prop :=
  CondIndepFun (MeasurableSpace.comap W inferInstance ⊓ ‹MeasurableSpace Ω›)
    inf_le_right X Z (P[|S])

theorem condIndepOn_def {𝒳 𝒵 𝒲 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒲] [StandardBorelSpace Ω] (P : Measure Ω)
    (X : Ω → 𝒳) (Z : Ω → 𝒵) (W : Ω → 𝒲) (S : Set Ω) :
    CondIndepOn P X Z W S =
      CondIndepFun (MeasurableSpace.comap W inferInstance ⊓ ‹MeasurableSpace Ω›)
        inf_le_right X Z (P[|S]) := by rfl

/-- For measurable `W`, `CondIndepOn P X Z W S` is equivalent to `CondIndepFun` with respect to
`MeasurableSpace.comap W inferInstance` under `P[|S]`. -/
theorem condIndepOn_iff_condIndepFun {𝒳 𝒵 𝒲 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒲] [StandardBorelSpace Ω] {P : Measure Ω}
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {W : Ω → 𝒲} (hW : Measurable W) {S : Set Ω} :
    CondIndepOn P X Z W S ↔
      CondIndepFun (MeasurableSpace.comap W inferInstance) hW.comap_le X Z (P[|S]) := by
  rw [condIndepOn_def]
  exact condIndepFun_congr_measurableSpace inferInstance (inf_eq_left.mpr hW.comap_le)
    inf_le_right hW.comap_le X Z

/-- Conditioning on `covHist L m` in `CondIndepOn` is equivalent to conditioning on
`histUpTo L m`. -/
theorem condIndepOn_covHist_iff_histUpTo {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [∀ m, MeasurableSpace (ℒ m)] [StandardBorelSpace Ω] {P : Measure Ω}
    {X : Ω → 𝒳} {Z : Ω → 𝒵} (L : (m : ℕ) → Ω → ℒ m) (m : ℕ) {S : Set Ω} :
    CondIndepOn P X Z (covHist L m) S ↔ CondIndepOn P X Z (histUpTo L m) S := by
  rw [condIndepOn_def, condIndepOn_def, comap_covHist_eq_comap_histUpTo L m]

/-- Post-composition of both factors preserves `CondIndepOn`. -/
theorem CondIndepOn.comp {𝒳 𝒳' 𝒵 𝒵' 𝒲 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳']
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒵'] [MeasurableSpace 𝒲] [StandardBorelSpace Ω]
    {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵} {W : Ω → 𝒲} {S : Set Ω}
    {φ : 𝒳 → 𝒳'} {ψ : 𝒵 → 𝒵'} (h : CondIndepOn P X Z W S)
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    CondIndepOn P (φ ∘ X) (ψ ∘ Z) W S :=
  CondIndepFun.comp h hφ hψ

end StrataMeasurability

/-! ### 2. Positivity, consistency, and causal classes $\mathcal{M}_1$, $\mathcal{M}_2$,
$\mathcal{M}_2'$ -/

section PositivityAndConsistency

variable {Ω J : Type*} {ℒ 𝒜 : ℕ → Type*}

/-- Counterfactual consistency for $(g, \overline{\mathbf{c}} = 0)$ (Assumption 1.3): if
$\overline{A}_{k-1} = \overline{g}_{k-1}$ and $\overline{\mathbf{C}}_k = 0$, then
$(\overline{\mathbf{L}}_k^{g,\overline{\mathbf{c}}=0},
\overline{Y}_k^{g,\overline{\mathbf{c}}=0}) = (\overline{\mathbf{L}}_k, \overline{Y}_k)$. -/
def IsConsistentElim (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m)
    (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (L_elim : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m)
    (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K → ∀ ω, (∀ m < k, A m ω = g m) → (∀ m ≤ k, ∀ j, C m j ω = false) →
    histUpTo (L_elim g) k ω = histUpTo L k ω ∧ histUpTo (Y_elim g) k ω = histUpTo Y k ω

/-- Counterfactual consistency for regime `g` without censoring elimination (Assumption 2.3): if
$\overline{A}_{k-1} = \overline{g}_{k-1}$, then $(\overline{\mathbf{L}}_k^g,
\overline{\mathbf{C}}_k^g, \overline{Y}_k^g) = (\overline{\mathbf{L}}_k, \overline{\mathbf{C}}_k,
\overline{Y}_k)$. -/
def IsConsistentNat (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m)
    (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m)
    (C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool)
    (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K → ∀ ω, (∀ m < k, A m ω = g m) →
    histUpTo (L_nat g) k ω = histUpTo L k ω ∧
    (∀ m ≤ k, ∀ j, C_nat g m j ω = C m j ω) ∧
    histUpTo (Y_nat g) k ω = histUpTo Y k ω

/-- Measure-theoretic sequential positivity (Assumption 1.4): on every measurable covariate-history
event `D` with positive probability in `stratumSurvUncens A C Y g (k - 1)`, the joint adherence and
continued-observation event $\{A_{k-1} = g_{k-1},\; \Delta_k = 0\}$ has positive conditional
probability. -/
def HasSequentialPositivity [MeasurableSpace Ω] [∀ m, MeasurableSpace (ℒ m)]
    (P : Measure Ω) (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m)
    (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K → ∀ D : Set ((i : Fin (k - 1 + 1)) → ℒ i.1), MeasurableSet D →
    0 < P (stratumSurvUncens A C Y g (k - 1) ∩ histUpTo L (k - 1) ⁻¹' D) →
    0 < (P[|stratumSurvUncens A C Y g (k - 1) ∩ histUpTo L (k - 1) ⁻¹' D])
      {ω | A (k - 1) ω = g (k - 1) ∧ nonObsIndicator C k ω = false}

theorem isConsistentElim_iff {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_elim : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m}
    {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    IsConsistentElim L A C Y L_elim Y_elim g K ↔
      ∀ k, 1 ≤ k → k ≤ K → ∀ ω, (∀ m < k, A m ω = g m) → (∀ m ≤ k, ∀ j, C m j ω = false) →
        histUpTo (L_elim g) k ω = histUpTo L k ω ∧
          histUpTo (Y_elim g) k ω = histUpTo Y k ω := by rfl

theorem isConsistentNat_iff {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m}
    {C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool}
    {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    IsConsistentNat L A C Y L_nat C_nat Y_nat g K ↔
      ∀ k, 1 ≤ k → k ≤ K → ∀ ω, (∀ m < k, A m ω = g m) →
        histUpTo (L_nat g) k ω = histUpTo L k ω ∧
        (∀ m ≤ k, ∀ j, C_nat g m j ω = C m j ω) ∧
        histUpTo (Y_nat g) k ω = histUpTo Y k ω := by rfl

theorem hasSequentialPositivity_iff [MeasurableSpace Ω] [∀ m, MeasurableSpace (ℒ m)]
    {P : Measure Ω} {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    HasSequentialPositivity P L A C Y g K ↔
      ∀ k, 1 ≤ k → k ≤ K → ∀ D : Set ((i : Fin (k - 1 + 1)) → ℒ i.1), MeasurableSet D →
        0 < P (stratumSurvUncens A C Y g (k - 1) ∩ histUpTo L (k - 1) ⁻¹' D) →
        0 < (P[|stratumSurvUncens A C Y g (k - 1) ∩ histUpTo L (k - 1) ⁻¹' D])
          {ω | A (k - 1) ω = g (k - 1) ∧ nonObsIndicator C k ω = false} := by rfl

/-- Equivalence of `HasSequentialPositivity` with the `covHist` parameterization. -/
theorem hasSequentialPositivity_iff_covHist [MeasurableSpace Ω] [∀ m, MeasurableSpace (ℒ m)]
    {P : Measure Ω} {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m}
    {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    HasSequentialPositivity P L A C Y g K ↔
      ∀ k, 1 ≤ k → k ≤ K → ∀ D : Set (CovHist ℒ (k - 1)), MeasurableSet D →
        0 < P (stratumSurvUncens A C Y g (k - 1) ∩ covHist L (k - 1) ⁻¹' D) →
        0 < (P[|stratumSurvUncens A C Y g (k - 1) ∩ covHist L (k - 1) ⁻¹' D])
          {ω | A (k - 1) ω = g (k - 1) ∧ nonObsIndicator C k ω = false} := by
  constructor
  · intro hpos k hk1 hkK D hD hPD
    obtain ⟨D', hD', hpre⟩ := exists_measurableSet_histUpTo_preimage_eq L (k - 1) hD
    rw [hpre] at hPD ⊢
    exact hpos k hk1 hkK D' hD' hPD
  · intro hpos k hk1 hkK D' hD' hPD'
    obtain ⟨D, hD, hpre⟩ := exists_measurableSet_covHist_preimage_eq L (k - 1) hD'
    rw [hpre] at hPD' ⊢
    exact hpos k hk1 hkK D hD hPD'

/-- On countable measurable-singleton covariate spaces, `HasSequentialPositivity` is equivalent to
the pointwise cylinder condition $P(\overline{A}_{k-2} = \overline{g}_{k-2},
\overline{\mathbf{L}}_{k-1} = \overline{\mathbf{l}}_{k-1}, \overline{Y}_{k-1} = 1,
\overline{\Delta}_{k-1} = 0) > 0 \implies P(A_{k-1} = g_{k-1}, \Delta_k = 0 \mid \dots) > 0$. -/
theorem hasSequentialPositivity_iff_pointwise [MeasurableSpace Ω] [∀ m, MeasurableSpace (ℒ m)]
    [∀ m, MeasurableSpace (𝒜 m)] {P : Measure Ω} [IsFiniteMeasure P] [Countable J]
    [∀ m, Countable (ℒ m)] [∀ m, MeasurableSingletonClass (ℒ m)]
    [∀ m, MeasurableSingletonClass (𝒜 m)]
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    (g : (m : ℕ) → 𝒜 m) (K : ℕ) :
    HasSequentialPositivity P L A C Y g K ↔
      ∀ k, 1 ≤ k → k ≤ K → ∀ lbar : (i : Fin (k - 1 + 1)) → ℒ i.1,
        0 < P (stratumSurvUncens A C Y g (k - 1) ∩ {ω | histUpTo L (k - 1) ω = lbar}) →
        0 < (P[|stratumSurvUncens A C Y g (k - 1) ∩ {ω | histUpTo L (k - 1) ω = lbar}])
          {ω | A (k - 1) ω = g (k - 1) ∧ nonObsIndicator C k ω = false} := by
  constructor
  · intro hpos k hk1 hkK lbar hlbar
    exact hpos k hk1 hkK {lbar} (measurableSet_singleton lbar) hlbar
  · intro hpt k hk1 hkK D hD hPD
    let S := stratumSurvUncens A C Y g (k - 1)
    let W := histUpTo L (k - 1)
    let E := {ω | A (k - 1) ω = g (k - 1) ∧ nonObsIndicator C k ω = false}
    have hS : MeasurableSet S := measurableSet_stratumSurvUncens hA hC hY g (k - 1)
    have hW : Measurable W := measurable_histUpTo hL (k - 1)
    have hex : ∃ lbar ∈ D, 0 < P (S ∩ {ω | W ω = lbar}) := by
      by_contra hno
      push Not at hno
      have hcov : S ∩ W ⁻¹' D = ⋃ lbar : D, S ∩ {ω | W ω = lbar.1} := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_ofPred_eq, Subtype.exists]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨W ω, h2, h1, rfl⟩, fun ⟨_, hl, h1, hw⟩ ↦ ⟨h1, hw ▸ hl⟩⟩
      have hzero : P (S ∩ W ⁻¹' D) = 0 := by
        rw [hcov]
        exact measure_iUnion_null fun lbar ↦ nonpos_iff_eq_zero.mp (hno lbar.1 lbar.2)
      exact hPD.ne' hzero
    obtain ⟨lbar, hlbarD, hlbarPos⟩ := hex
    have hpt_k := hpt k hk1 hkK lbar hlbarPos
    have hSl : MeasurableSet (S ∩ {ω | W ω = lbar}) :=
      hS.inter (hW (measurableSet_singleton lbar))
    have hinter_pos : 0 < P ((S ∩ {ω | W ω = lbar}) ∩ E) :=
      inter_pos_of_cond_ne_zero hSl hpt_k.ne'
    have hsub : (S ∩ {ω | W ω = lbar}) ∩ E ⊆ (S ∩ W ⁻¹' D) ∩ E := by
      rintro ω ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      change W ω ∈ D
      rwa [h2]
    exact cond_pos_of_inter_ne_zero (hS.inter (hW hD))
      (lt_of_lt_of_le hinter_pos (measure_mono hsub)).ne'

end PositivityAndConsistency

section CausalClasses

variable {Ω J : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ℒ 𝒜 : ℕ → Type*} [∀ m, MeasurableSpace (ℒ m)] [∀ m, MeasurableSpace (𝒜 m)]

/-- Conditional $\mathbf{C}_k$-exchangeability (Assumption 1.1):
$\underline{Y}_k^{g,\overline{\mathbf{c}}=0} \independent \mathbf{C}_k \mid
(\overline{\mathbf{L}}_{k-1}, \overline{A}_{k-1} = \overline{g}_{k-1}, \overline{Y}_{k-1} = 1,
\overline{\mathbf{C}}_{k-1} = 0)$ for $k = 1, \dots, K$. -/
def CondCensoringExchangeable (P : Measure Ω)
    (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K →
    CondIndepOn P (futureFrom (Y_elim g) k K) (fun ω j ↦ C k j ω)
      (histUpTo L (k - 1)) (stratumActUncens A C Y g k)

/-- Repaired conditional treatment exchangeability for $\Psi_1^g$ (Assumption 1.2):
$\underline{Y}_k^{g,\overline{\mathbf{c}}=0} \independent A_{k-1} \mid
(\overline{\mathbf{L}}_{k-1}, \overline{A}_{k-2} = \overline{g}_{k-2}, \overline{Y}_{k-1} = 1,
\overline{\Delta}_{k-1} = 0)$ for $k = 1, \dots, K$. -/
def CondTreatmentExchangeableElim (P : Measure Ω)
    (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K →
    CondIndepOn P (futureFrom (Y_elim g) k K) (A (k - 1))
      (histUpTo L (k - 1)) (stratumSurvUncens A C Y g (k - 1))

/-- Literal $A_k$-indexed conditional treatment exchangeability from `newmain.tex:603` (disproved
for identification in `ErrataCounterexamples.lean`). -/
def LiteralCondTreatmentExchangeableElim (P : Measure Ω)
    (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K →
    CondIndepOn P (futureFrom (Y_elim g) k K) (A k)
      (histUpTo L (k - 1)) (stratumPreOutcome A C Y g k)

/-- Causal class $\mathcal{M}_1$ (Definition 3, with repaired $A_{k-1}$ exchangeability):
satisfaction of Assumptions 1.1--1.4. -/
def IsInClassM1 (P : Measure Ω) (L : (m : ℕ) → Ω → ℒ m)
    (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (L_elim : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m)
    (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  CondCensoringExchangeable P L A C Y Y_elim g K ∧
    CondTreatmentExchangeableElim P L A C Y Y_elim g K ∧
    IsConsistentElim L A C Y L_elim Y_elim g K ∧
    HasSequentialPositivity P L A C Y g K

/-- Literal $A_k$-indexed variant of $\mathcal{M}_1$ matching printed `newmain.tex:603`. -/
def IsInLiteralClassM1 (P : Measure Ω) (L : (m : ℕ) → Ω → ℒ m)
    (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (L_elim : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m)
    (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  CondCensoringExchangeable P L A C Y Y_elim g K ∧
    LiteralCondTreatmentExchangeableElim P L A C Y Y_elim g K ∧
    IsConsistentElim L A C Y L_elim Y_elim g K ∧
    HasSequentialPositivity P L A C Y g K

/-- Counterfactual conditional independence of $\Delta_k$ (Assumption 2.1a):
$\underline{Y}_k^g \independent \Delta_k \mid (\overline{\mathbf{L}}_{k-1},
\overline{A}_{k-1} = \overline{g}_{k-1}, \overline{Y}_{k-1} = 1, \overline{\Delta}_{k-1} = 0)$
for $k = 1, \dots, K$. -/
def CondIndepNonObsNat (P : Measure Ω) (L : (m : ℕ) → Ω → ℒ m)
    (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K →
    CondIndepOn P (futureFrom (Y_nat g) k K) (nonObsIndicator C k)
      (histUpTo L (k - 1)) (stratumActUncens A C Y g k)

/-- Repaired conditional treatment exchangeability for $\Psi_2^g$ (Assumption 2.2a):
$\underline{Y}_k^g \independent A_{k-1} \mid (\overline{\mathbf{L}}_{k-1},
\overline{A}_{k-2} = \overline{g}_{k-2}, \overline{Y}_{k-1} = 1, \overline{\Delta}_{k-1} = 0)$
for $k = 1, \dots, K$. -/
def CondTreatmentExchangeableNat (P : Measure Ω)
    (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K →
    CondIndepOn P (futureFrom (Y_nat g) k K) (A (k - 1))
      (histUpTo L (k - 1)) (stratumSurvUncens A C Y g (k - 1))

/-- Literal $A_k$-indexed conditional treatment exchangeability from `newmain.tex:650`. -/
def LiteralCondTreatmentExchangeableNat (P : Measure Ω)
    (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K →
    CondIndepOn P (futureFrom (Y_nat g) k K) (A k)
      (histUpTo L (k - 1)) (stratumPreOutcome A C Y g k)

/-- Causal class $\mathcal{M}_2$ (Definition 4, with repaired $A_{k-1}$ exchangeability):
right-censoring event irrelevance together with Assumptions 1.4, 2.1a, 2.2a, and 2.3. -/
def IsInClassM2 (P : Measure Ω) (L : (m : ℕ) → Ω → ℒ m)
    (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m)
    (C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool)
    (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ K → RightCensoringIrrelevance P Y_elim Y_nat g k) ∧
    HasSequentialPositivity P L A C Y g K ∧
    CondIndepNonObsNat P L A C Y Y_nat g K ∧
    CondTreatmentExchangeableNat P L A C Y Y_nat g K ∧
    IsConsistentNat L A C Y L_nat C_nat Y_nat g K

/-- Literal $A_k$-indexed variant of $\mathcal{M}_2$ matching printed `newmain.tex:650`. -/
def IsInLiteralClassM2 (P : Measure Ω) (L : (m : ℕ) → Ω → ℒ m)
    (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m)
    (C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool)
    (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ K → RightCensoringIrrelevance P Y_elim Y_nat g k) ∧
    HasSequentialPositivity P L A C Y g K ∧
    CondIndepNonObsNat P L A C Y Y_nat g K ∧
    LiteralCondTreatmentExchangeableNat P L A C Y Y_nat g K ∧
    IsConsistentNat L A C Y L_nat C_nat Y_nat g K

/-- Factual conditional independence of $\Delta_k$ (Assumption 2.1b):
$(\underline{Y}_k, \underline{\mathbf{L}}_k, \underline{A}_k) \independent \Delta_k \mid
(\overline{\mathbf{L}}_{k-1}, \overline{A}_{k-1}, \overline{Y}_{k-1}, \overline{\Delta}_{k-1} = 0)$
for $k = 1, \dots, K$. -/
def CondIndepNonObsFactual (P : Measure Ω) (L : (m : ℕ) → Ω → ℒ m)
    (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K →
    CondIndepOn P
      (fun ω ↦ (futureFrom Y k K ω, futureFrom L k K ω, futureFrom A k K ω))
      (nonObsIndicator C k)
      (fun ω ↦ (histUpTo L (k - 1) ω, histUpTo A (k - 1) ω, histUpTo Y (k - 1) ω))
      {ω | ∀ m < k, nonObsIndicator C m ω = false}

/-- Repaired uncensored-free conditional treatment exchangeability (Assumption 2.2b):
$\underline{Y}_k^g \independent A_{k-1} \mid (\overline{\mathbf{L}}_{k-1},
\overline{A}_{k-2} = \overline{g}_{k-2}, \overline{Y}_{k-1} = 1)$ for $k = 1, \dots, K$. -/
def CondTreatmentExchangeableUncensFree (P : Measure Ω)
    (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m) (Y : ℕ → Ω → Bool)
    (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K →
    CondIndepOn P (futureFrom (Y_nat g) k K) (A (k - 1))
      (histUpTo L (k - 1)) (stratumSurvAdherent A Y g (k - 1))

/-- Literal $A_k$-indexed uncensored-free treatment exchangeability from `newmain.tex:730`. -/
def LiteralCondTreatmentExchangeableUncensFree (P : Measure Ω)
    (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m) (Y : ℕ → Ω → Bool)
    (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ K →
    CondIndepOn P (futureFrom (Y_nat g) k K) (A k)
      (histUpTo L (k - 1)) (stratumSurvAdherent A Y g (k - 1) ∩ {ω | A (k - 1) ω = g (k - 1)})

/-- Causal class $\mathcal{M}_2'$ (Section 6, with repaired $A_{k-1}$ exchangeability):
Assumptions 1.4, 2.1b, 2.2b, and 2.3 (sufficient to identify $\Psi_2^g$). -/
def IsInClassM2Prime (P : Measure Ω) (L : (m : ℕ) → Ω → ℒ m)
    (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool) (Y : ℕ → Ω → Bool)
    (L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m)
    (C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool)
    (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  HasSequentialPositivity P L A C Y g K ∧
    CondIndepNonObsFactual P L A C Y K ∧
    CondTreatmentExchangeableUncensFree P L A Y Y_nat g K ∧
    IsConsistentNat L A C Y L_nat C_nat Y_nat g K

/-- Causal class $\mathcal{M}_2'$ augmented with right-censoring event irrelevance (matching
Definition 4's structure for $\mathcal{M}_2$ so both $\Psi_1^g$ and $\Psi_2^g$ are identified). -/
def IsInClassM2PrimeWithIrrelevance (P : Measure Ω)
    (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m)
    (C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool)
    (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ K → RightCensoringIrrelevance P Y_elim Y_nat g k) ∧
    IsInClassM2Prime P L A C Y L_nat C_nat Y_nat g K

/-- Literal $A_k$-indexed variant of $\mathcal{M}_2'$ matching printed `newmain.tex:730,733`. -/
def IsInLiteralClassM2Prime (P : Measure Ω)
    (L : (m : ℕ) → Ω → ℒ m) (A : (m : ℕ) → Ω → 𝒜 m) (C : ℕ → J → Ω → Bool)
    (Y : ℕ → Ω → Bool) (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m)
    (C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool)
    (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (K : ℕ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ K → RightCensoringIrrelevance P Y_elim Y_nat g k) ∧
    HasSequentialPositivity P L A C Y g K ∧
    CondIndepNonObsFactual P L A C Y K ∧
    LiteralCondTreatmentExchangeableUncensFree P L A Y Y_nat g K ∧
    IsConsistentNat L A C Y L_nat C_nat Y_nat g K

omit [∀ m, MeasurableSpace (𝒜 m)] in
theorem condCensoringExchangeable_iff {P : Measure Ω}
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    CondCensoringExchangeable P L A C Y Y_elim g K ↔
      ∀ k, 1 ≤ k → k ≤ K →
        CondIndepOn P (futureFrom (Y_elim g) k K) (fun ω j ↦ C k j ω)
          (histUpTo L (k - 1)) (stratumActUncens A C Y g k) := by rfl

theorem condTreatmentExchangeableElim_iff {P : Measure Ω}
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    CondTreatmentExchangeableElim P L A C Y Y_elim g K ↔
      ∀ k, 1 ≤ k → k ≤ K →
        CondIndepOn P (futureFrom (Y_elim g) k K) (A (k - 1))
          (histUpTo L (k - 1)) (stratumSurvUncens A C Y g (k - 1)) := by rfl

theorem literalCondTreatmentExchangeableElim_iff {P : Measure Ω}
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    LiteralCondTreatmentExchangeableElim P L A C Y Y_elim g K ↔
      ∀ k, 1 ≤ k → k ≤ K →
        CondIndepOn P (futureFrom (Y_elim g) k K) (A k)
          (histUpTo L (k - 1)) (stratumPreOutcome A C Y g k) := by rfl

theorem isInClassM1_iff {P : Measure Ω} {L : (m : ℕ) → Ω → ℒ m}
    {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_elim : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m}
    {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    IsInClassM1 P L A C Y L_elim Y_elim g K ↔
      CondCensoringExchangeable P L A C Y Y_elim g K ∧
        CondTreatmentExchangeableElim P L A C Y Y_elim g K ∧
        IsConsistentElim L A C Y L_elim Y_elim g K ∧
        HasSequentialPositivity P L A C Y g K := by rfl

theorem isInLiteralClassM1_iff {P : Measure Ω} {L : (m : ℕ) → Ω → ℒ m}
    {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_elim : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m}
    {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    IsInLiteralClassM1 P L A C Y L_elim Y_elim g K ↔
      CondCensoringExchangeable P L A C Y Y_elim g K ∧
        LiteralCondTreatmentExchangeableElim P L A C Y Y_elim g K ∧
        IsConsistentElim L A C Y L_elim Y_elim g K ∧
        HasSequentialPositivity P L A C Y g K := by rfl

omit [∀ m, MeasurableSpace (𝒜 m)] in
theorem condIndepNonObsNat_iff {P : Measure Ω} {L : (m : ℕ) → Ω → ℒ m}
    {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    CondIndepNonObsNat P L A C Y Y_nat g K ↔
      ∀ k, 1 ≤ k → k ≤ K →
        CondIndepOn P (futureFrom (Y_nat g) k K) (nonObsIndicator C k)
          (histUpTo L (k - 1)) (stratumActUncens A C Y g k) := by rfl

theorem condTreatmentExchangeableNat_iff {P : Measure Ω}
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    CondTreatmentExchangeableNat P L A C Y Y_nat g K ↔
      ∀ k, 1 ≤ k → k ≤ K →
        CondIndepOn P (futureFrom (Y_nat g) k K) (A (k - 1))
          (histUpTo L (k - 1)) (stratumSurvUncens A C Y g (k - 1)) := by rfl

theorem literalCondTreatmentExchangeableNat_iff {P : Measure Ω}
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    LiteralCondTreatmentExchangeableNat P L A C Y Y_nat g K ↔
      ∀ k, 1 ≤ k → k ≤ K →
        CondIndepOn P (futureFrom (Y_nat g) k K) (A k)
          (histUpTo L (k - 1)) (stratumPreOutcome A C Y g k) := by rfl

theorem isInClassM2_iff {P : Measure Ω} {L : (m : ℕ) → Ω → ℒ m}
    {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m}
    {C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool}
    {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    IsInClassM2 P L A C Y Y_elim L_nat C_nat Y_nat g K ↔
      (∀ k, 1 ≤ k → k ≤ K → RightCensoringIrrelevance P Y_elim Y_nat g k) ∧
        HasSequentialPositivity P L A C Y g K ∧
        CondIndepNonObsNat P L A C Y Y_nat g K ∧
        CondTreatmentExchangeableNat P L A C Y Y_nat g K ∧
        IsConsistentNat L A C Y L_nat C_nat Y_nat g K := by rfl

theorem isInLiteralClassM2_iff {P : Measure Ω} {L : (m : ℕ) → Ω → ℒ m}
    {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m}
    {C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool}
    {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    IsInLiteralClassM2 P L A C Y Y_elim L_nat C_nat Y_nat g K ↔
      (∀ k, 1 ≤ k → k ≤ K → RightCensoringIrrelevance P Y_elim Y_nat g k) ∧
        HasSequentialPositivity P L A C Y g K ∧
        CondIndepNonObsNat P L A C Y Y_nat g K ∧
        LiteralCondTreatmentExchangeableNat P L A C Y Y_nat g K ∧
        IsConsistentNat L A C Y L_nat C_nat Y_nat g K := by rfl

theorem condIndepNonObsFactual_iff {P : Measure Ω} {L : (m : ℕ) → Ω → ℒ m}
    {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool} {K : ℕ} :
    CondIndepNonObsFactual P L A C Y K ↔
      ∀ k, 1 ≤ k → k ≤ K →
        CondIndepOn P
          (fun ω ↦ (futureFrom Y k K ω, futureFrom L k K ω, futureFrom A k K ω))
          (nonObsIndicator C k)
          (fun ω ↦ (histUpTo L (k - 1) ω, histUpTo A (k - 1) ω, histUpTo Y (k - 1) ω))
          {ω | ∀ m < k, nonObsIndicator C m ω = false} := by rfl

theorem condTreatmentExchangeableUncensFree_iff {P : Measure Ω}
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {Y : ℕ → Ω → Bool}
    {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    CondTreatmentExchangeableUncensFree P L A Y Y_nat g K ↔
      ∀ k, 1 ≤ k → k ≤ K →
        CondIndepOn P (futureFrom (Y_nat g) k K) (A (k - 1))
          (histUpTo L (k - 1)) (stratumSurvAdherent A Y g (k - 1)) := by rfl

theorem literalCondTreatmentExchangeableUncensFree_iff {P : Measure Ω}
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {Y : ℕ → Ω → Bool}
    {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    LiteralCondTreatmentExchangeableUncensFree P L A Y Y_nat g K ↔
      ∀ k, 1 ≤ k → k ≤ K →
        CondIndepOn P (futureFrom (Y_nat g) k K) (A k)
          (histUpTo L (k - 1))
          (stratumSurvAdherent A Y g (k - 1) ∩ {ω | A (k - 1) ω = g (k - 1)}) := by rfl

theorem isInClassM2Prime_iff {P : Measure Ω} {L : (m : ℕ) → Ω → ℒ m}
    {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool} {Y : ℕ → Ω → Bool}
    {L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m}
    {C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool}
    {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    IsInClassM2Prime P L A C Y L_nat C_nat Y_nat g K ↔
      HasSequentialPositivity P L A C Y g K ∧
        CondIndepNonObsFactual P L A C Y K ∧
        CondTreatmentExchangeableUncensFree P L A Y Y_nat g K ∧
        IsConsistentNat L A C Y L_nat C_nat Y_nat g K := by rfl

theorem isInClassM2PrimeWithIrrelevance_iff {P : Measure Ω}
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m}
    {C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool}
    {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    IsInClassM2PrimeWithIrrelevance P L A C Y Y_elim L_nat C_nat Y_nat g K ↔
      (∀ k, 1 ≤ k → k ≤ K → RightCensoringIrrelevance P Y_elim Y_nat g k) ∧
        IsInClassM2Prime P L A C Y L_nat C_nat Y_nat g K := by rfl

theorem isInLiteralClassM2Prime_iff {P : Measure Ω}
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {L_nat : ((m : ℕ) → 𝒜 m) → (m : ℕ) → Ω → ℒ m}
    {C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool}
    {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {K : ℕ} :
    IsInLiteralClassM2Prime P L A C Y Y_elim L_nat C_nat Y_nat g K ↔
      (∀ k, 1 ≤ k → k ≤ K → RightCensoringIrrelevance P Y_elim Y_nat g k) ∧
        HasSequentialPositivity P L A C Y g K ∧
        CondIndepNonObsFactual P L A C Y K ∧
        LiteralCondTreatmentExchangeableUncensFree P L A Y Y_nat g K ∧
        IsConsistentNat L A C Y L_nat C_nat Y_nat g K := by rfl

end CausalClasses

end

end Papers.arxiv_2511_17379
