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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Longitudinal Survival Processes, Causal Estimands, and Right-Censoring Classification

Formalizes Sections 2--4 of Lan Wen, Aaron L. Sarvet, and Jessica G. Young,
*"On treating right-censoring events like treatments"* (`arXiv:2511.17379v1`):

1. Longitudinal factual variables $(\mathbf{L}_k, A_k, \mathbf{C}_k, Y_k)$ across discrete
   follow-up intervals $k = 0, \dots, K$, history ($\overline{X}_k$) and future ($\underline{X}_k$)
   projections, survival and observation-termination monotonicity, the non-observation indicator
   $\Delta_k = \max(\mathbf{C}_k)$, and the exhaustive three-way observed-trajectory partition.
2. Potential survival processes $Y_k^{g,\overline{\mathbf{c}}=0}$ (under joint treatment regime $g$
   and elimination of all observation-terminating events) and $Y_k^g$ (under treatment regime $g$
   alone), cumulative survival estimands $\Psi_1^g(k)$ and $\Psi_2^g(k)$, average causal contrasts,
   and coincidence of $\Psi_1^g(k)$ and $\Psi_2^g(k)$ under zero censoring or right-censoring event
   irrelevance.
3. Generalized right-censoring events, nuisance versus non-nuisance right-censoring events, the
   inclusion of all nuisance right-censoring events inside the observation-terminating events
   $\mathbf{C}_k$, and the classification of adherence and observation-terminating mechanisms for
   $\Psi_1^g$, $\Psi_2^g$, and partial censoring interventions.

## Main declarations

- `Papers.arxiv_2511_17379.histUpTo`, `Papers.arxiv_2511_17379.futureFrom`
- `Papers.arxiv_2511_17379.IsSurvivalProcess`, `Papers.arxiv_2511_17379.IsMonotoneCensoring`
- `Papers.arxiv_2511_17379.nonObsIndicator`,
  `Papers.arxiv_2511_17379.nonObsIndicator_eq_sup`
- `Papers.arxiv_2511_17379.trichotomy_observed_trajectory`
- `Papers.arxiv_2511_17379.psi1`, `Papers.arxiv_2511_17379.psi2`,
  `Papers.arxiv_2511_17379.causalContrast1`, `Papers.arxiv_2511_17379.causalContrast2`
- `Papers.arxiv_2511_17379.RightCensoringIrrelevance`,
  `Papers.arxiv_2511_17379.psi1_eq_psi2_of_no_censoring`,
  `Papers.arxiv_2511_17379.psi1_eq_psi2_of_irrelevance`
- `Papers.arxiv_2511_17379.IsRightCensoringEvent`,
  `Papers.arxiv_2511_17379.IsNuisanceRightCensoringEvent`,
  `Papers.arxiv_2511_17379.IsNonNuisanceRightCensoringEvent`
- `Papers.arxiv_2511_17379.nuisanceRightCensoring_subset_obsTerminating`,
  `Papers.arxiv_2511_17379.nuisanceMechanisms_subset_obsTerminating`

## Source correspondence

- `newmain.tex:139-161` (Section 2): `histUpTo`, `futureFrom`, `IsSurvivalProcess`,
  `IsMonotoneCensoring`, `trichotomy_observed_trajectory`.
- `newmain.tex:233-256`: `psi1`, `psi2`, `causalContrast1`, `causalContrast2`,
  `RightCensoringIrrelevance`, `psi1_eq_psi2_of_no_censoring`, `psi1_eq_psi2_of_irrelevance`.
- `newmain.tex:422-424` (Definition 1): `IsOutcomeUnobservable`, `IsRightCensoringEvent`.
- `newmain.tex:427-435` (Definition 2 and $\Delta_k = \max(\mathbf{C}_k)$):
  `nonObsIndicator`, `nonObsIndicator_eq_sup`, `IsNuisanceRightCensoringEvent`,
  `IsNonNuisanceRightCensoringEvent`.
- `newmain.tex:517-586`: `nuisanceRightCensoring_subset_obsTerminating`,
  `StudyMechanism`, `nuisanceMechanisms_subset_obsTerminating`,
  `nuisanceMechanisms_psi1_eq_empty`, `nuisanceMechanisms_psi2_eq_obsTerminating`.

## Formalization Notes

None in Sections 2--4 (baseline survival is formalized as `Y 0 ω = true` matching the prose
definition in `newmain.tex:146,157,159` that $Y_k = 1$ indicates remaining alive at interval $k$
and the study population is restricted to subjects alive at baseline).
-/

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2511_17379

public section

/-! ### 1. History, future, survival monotonicity, and non-observation indicator $\Delta_k$ -/

section LongitudinalStructure

variable {Ω J : Type*} {𝒳 : ℕ → Type*}

/-- History projection $\overline{X}_k(\omega) = (X_0(\omega), \dots, X_k(\omega))$ indexed by
`Fin (k + 1)`. -/
def histUpTo (X : (m : ℕ) → Ω → 𝒳 m) (k : ℕ) (ω : Ω) : (i : Fin (k + 1)) → 𝒳 i.1 :=
  fun i ↦ X i.1 ω

theorem histUpTo_def (X : (m : ℕ) → Ω → 𝒳 m) (k : ℕ) :
    histUpTo X k = fun ω (i : Fin (k + 1)) ↦ X i.1 ω := by rfl

@[simp, grind =]
theorem histUpTo_apply (X : (m : ℕ) → Ω → 𝒳 m) (k : ℕ) (ω : Ω) (i : Fin (k + 1)) :
    histUpTo X k ω i = X i.1 ω := by rfl

/-- Measurability of `histUpTo X k` from coordinatewise measurability. -/
theorem measurable_histUpTo [MeasurableSpace Ω] [∀ m, MeasurableSpace (𝒳 m)]
    {X : (m : ℕ) → Ω → 𝒳 m} (hX : ∀ m, Measurable (X m)) (k : ℕ) :
    Measurable (histUpTo X k) :=
  Measurable.of_eval fun i ↦ hX i.1

/-- Future projection $\underline{X}_k(\omega) = (X_k(\omega), \dots, X_K(\omega))$ from interval
`k` through study horizon `K`, indexed by `{m : Fin (K + 1) // k ≤ m.1}`. -/
def futureFrom (X : (m : ℕ) → Ω → 𝒳 m) (k K : ℕ) (ω : Ω) :
    (m : {i : Fin (K + 1) // k ≤ i.1}) → 𝒳 m.1.1 :=
  fun m ↦ X m.1.1 ω

theorem futureFrom_def (X : (m : ℕ) → Ω → 𝒳 m) (k K : ℕ) :
    futureFrom X k K = fun ω (m : {i : Fin (K + 1) // k ≤ i.1}) ↦ X m.1.1 ω := by rfl

@[simp, grind =]
theorem futureFrom_apply (X : (m : ℕ) → Ω → 𝒳 m) (k K : ℕ) (ω : Ω)
    (m : {i : Fin (K + 1) // k ≤ i.1}) :
    futureFrom X k K ω m = X m.1.1 ω := by rfl

/-- Measurability of `futureFrom X k K` from coordinatewise measurability. -/
theorem measurable_futureFrom [MeasurableSpace Ω] [∀ m, MeasurableSpace (𝒳 m)]
    {X : (m : ℕ) → Ω → 𝒳 m} (hX : ∀ m, Measurable (X m)) (k K : ℕ) :
    Measurable (futureFrom X k K) :=
  Measurable.of_eval fun m ↦ hX m.1.1

/-- Numeric $\{0, 1\}$-valued indicator attached to a Boolean indicator random variable. -/
def boolIndReal (b : Bool) : ℝ := if b then 1 else 0

theorem boolIndReal_def (b : Bool) : boolIndReal b = if b then 1 else 0 := by rfl

@[simp, grind =] theorem boolIndReal_true : boolIndReal true = 1 := by rfl

@[simp, grind =] theorem boolIndReal_false : boolIndReal false = 0 := by rfl

/-- `boolIndReal` is non-negative everywhere. -/
theorem boolIndReal_nonneg (b : Bool) : 0 ≤ boolIndReal b := by
  cases b <;> norm_num [boolIndReal]

/-- `boolIndReal` is bounded above by `1`. -/
theorem boolIndReal_le_one (b : Bool) : boolIndReal b ≤ 1 := by
  cases b <;> norm_num [boolIndReal]

/-- `boolIndReal` is idempotent under multiplication (`b * b = b` in `{0, 1}`). -/
@[simp]
theorem boolIndReal_mul_self (b : Bool) : boolIndReal b * boolIndReal b = boolIndReal b := by
  cases b <;> norm_num [boolIndReal]

/-- Measurability of `boolIndReal ∘ Z` for a measurable Boolean random variable `Z`. -/
theorem measurable_boolIndReal_comp [MeasurableSpace Ω] {Z : Ω → Bool} (hZ : Measurable Z) :
    Measurable (fun ω ↦ boolIndReal (Z ω)) :=
  (measurable_of_countable (boolIndReal : Bool → ℝ)).comp hZ

/-- Integrability of `boolIndReal ∘ Z` with respect to any finite measure. -/
theorem integrable_boolIndReal_comp [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → Bool} (hZ : Measurable Z) : Integrable (fun ω ↦ boolIndReal (Z ω)) P := by
  have h1 : (fun ω ↦ boolIndReal (Z ω)) = (Z ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; cases h : Z ω <;> simp [h]
  rw [h1]
  exact (integrable_const (1 : ℝ)).indicator (hZ (measurableSet_singleton true))

/-- Integral of `boolIndReal ∘ Z` equals the real measure `P.real {ω | Z ω = true}`. -/
theorem integral_boolIndReal_eq_measureReal [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Bool} (hZ : Measurable Z) :
    (∫ ω, boolIndReal (Z ω) ∂P) = P.real {ω | Z ω = true} := by
  have h1 : (fun ω ↦ boolIndReal (Z ω)) = (Z ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; cases h : Z ω <;> simp [h]
  rw [h1, integral_indicator (hZ (measurableSet_singleton true)), setIntegral_const, smul_eq_mul,
    mul_one]
  rfl

/-- A Boolean survival indicator process `Y : ℕ → Ω → Bool`: every individual in the baseline study
population is alive at `k = 0` (`Y 0 ω = true`), and death is absorbing (`m ≤ n` and `Y n ω = true`
imply `Y m ω = true`, equivalently `Y m ω = false → Y n ω = false`). -/
def IsSurvivalProcess (Y : ℕ → Ω → Bool) : Prop :=
  (∀ ω, Y 0 ω = true) ∧ ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ ω, Y n ω = true → Y m ω = true

theorem isSurvivalProcess_def (Y : ℕ → Ω → Bool) :
    IsSurvivalProcess Y =
      ((∀ ω, Y 0 ω = true) ∧ ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ ω, Y n ω = true → Y m ω = true) := by rfl

@[simp, grind =]
theorem isSurvivalProcess_iff {Y : ℕ → Ω → Bool} :
    IsSurvivalProcess Y ↔
      (∀ ω, Y 0 ω = true) ∧ ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ ω, Y n ω = true → Y m ω = true := by rfl

/-- Under `IsSurvivalProcess Y`, death at step `m` persists at all `n ≥ m`. -/
theorem IsSurvivalProcess.eq_false_of_le {Y : ℕ → Ω → Bool} (hY : IsSurvivalProcess Y)
    {m n : ℕ} (hmn : m ≤ n) {ω : Ω} (hm : Y m ω = false) : Y n ω = false := by
  cases hn : Y n ω
  · rfl
  · have := hY.2 hmn ω hn
    rw [hm] at this
    exact absurd this Bool.false_ne_true

/-- Under `IsSurvivalProcess Y`, surviving at step `k` is equivalent to surviving at all steps
`0, …, k` (`Y k ω = true ↔ ∀ m ≤ k, Y m ω = true`). -/
theorem IsSurvivalProcess.true_iff_forall_le {Y : ℕ → Ω → Bool} (hY : IsSurvivalProcess Y)
    (k : ℕ) (ω : Ω) : Y k ω = true ↔ ∀ m ≤ k, Y m ω = true :=
  ⟨fun hk _ hmk ↦ hY.2 hmk ω hk, fun hall ↦ hall k le_rfl⟩

/-- Monotone observation-terminating event family `C : ℕ → J → Ω → Bool`: no event has occurred at
baseline `k = 0`, and once an event has occurred by interval `m` it remains recorded at all `n ≥ m`.
-/
def IsMonotoneCensoring (C : ℕ → J → Ω → Bool) : Prop :=
  (∀ j ω, C 0 j ω = false) ∧ ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ j ω, C m j ω = true → C n j ω = true

theorem isMonotoneCensoring_def (C : ℕ → J → Ω → Bool) :
    IsMonotoneCensoring C =
      ((∀ j ω, C 0 j ω = false) ∧
        ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ j ω, C m j ω = true → C n j ω = true) := by rfl

@[simp, grind =]
theorem isMonotoneCensoring_iff {C : ℕ → J → Ω → Bool} :
    IsMonotoneCensoring C ↔
      (∀ j ω, C 0 j ω = false) ∧
        ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ j ω, C m j ω = true → C n j ω = true := by rfl

/-- Non-observation indicator $\Delta_k(\omega) = \max(\mathbf{C}_k(\omega))$ (`true` when at least
one observation-terminating event in $\mathbf{C}_k$ has occurred by interval `k`, and `false`
otherwise). -/
noncomputable def nonObsIndicator (C : ℕ → J → Ω → Bool) (k : ℕ) (ω : Ω) : Bool :=
  by classical exact decide (∃ j : J, C k j ω = true)

theorem nonObsIndicator_def (C : ℕ → J → Ω → Bool) (k : ℕ) :
    nonObsIndicator C k = fun ω ↦ by classical exact decide (∃ j : J, C k j ω = true) := by rfl

@[simp, grind =]
theorem nonObsIndicator_eq_true_iff {C : ℕ → J → Ω → Bool} {k : ℕ} {ω : Ω} :
    nonObsIndicator C k ω = true ↔ ∃ j : J, C k j ω = true := by
  classical simp [nonObsIndicator]

@[simp, grind =]
theorem nonObsIndicator_eq_false_iff {C : ℕ → J → Ω → Bool} {k : ℕ} {ω : Ω} :
    nonObsIndicator C k ω = false ↔ ∀ j : J, C k j ω = false := by
  classical simp [nonObsIndicator]

/-- For a nonempty finite index set `J`, `nonObsIndicator C k ω` equals the lattice maximum
$\max_{j \in J} C_{k,j}(\omega)$ (`Finset.univ.sup'`). -/
theorem nonObsIndicator_eq_sup [Fintype J] [Nonempty J] (C : ℕ → J → Ω → Bool) (k : ℕ) (ω : Ω) :
    nonObsIndicator C k ω = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ C k j ω) := by
  apply le_antisymm
  · cases h : nonObsIndicator C k ω
    · exact Bool.false_le _
    · obtain ⟨j, hj⟩ := nonObsIndicator_eq_true_iff.mp h
      calc true = C k j ω := hj.symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ C k i ω) :=
          Finset.le_sup' (fun i ↦ C k i ω) (Finset.mem_univ j)
  · rw [Finset.sup'_le_iff]
    intro j _
    cases hj : C k j ω
    · exact Bool.false_le _
    · have : nonObsIndicator C k ω = true := nonObsIndicator_eq_true_iff.mpr ⟨j, hj⟩
      rw [this]

/-- Measurability of `nonObsIndicator C k` for a countable mechanism index set `J`. -/
theorem measurable_nonObsIndicator [MeasurableSpace Ω] [Countable J]
    {C : ℕ → J → Ω → Bool} {k : ℕ} (hC : ∀ j, Measurable (C k j)) :
    Measurable (nonObsIndicator C k) := by
  classical
  have hset : MeasurableSet {ω | nonObsIndicator C k ω = true} := by
    have : {ω | nonObsIndicator C k ω = true} = ⋃ j : J, {ω | C k j ω = true} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun j ↦ hC j (measurableSet_singleton true)
  have hite : nonObsIndicator C k =
      fun ω ↦ if ω ∈ {ω' | nonObsIndicator C k ω' = true} then true else false := by
    ext ω
    rcases Bool.eq_false_or_eq_true (nonObsIndicator C k ω) with h | h <;> simp_all
  rw [hite]
  exact Measurable.ite hset measurable_const measurable_const

/-- Under `IsMonotoneCensoring C`, $\Delta_0(\omega) = 0$ (`false`) everywhere. -/
theorem IsMonotoneCensoring.nonObsIndicator_zero {C : ℕ → J → Ω → Bool}
    (hC : IsMonotoneCensoring C) (ω : Ω) : nonObsIndicator C 0 ω = false :=
  nonObsIndicator_eq_false_iff.mpr fun j ↦ hC.1 j ω

/-- Under `IsMonotoneCensoring C`, $\Delta_k$ is monotone non-decreasing in `k`. -/
theorem IsMonotoneCensoring.nonObsIndicator_mono {C : ℕ → J → Ω → Bool}
    (hC : IsMonotoneCensoring C) {m n : ℕ} (hmn : m ≤ n) {ω : Ω}
    (hm : nonObsIndicator C m ω = true) : nonObsIndicator C n ω = true := by
  obtain ⟨j, hj⟩ := nonObsIndicator_eq_true_iff.mp hm
  exact nonObsIndicator_eq_true_iff.mpr ⟨j, hC.2 hmn j ω hj⟩

/-- Under `IsMonotoneCensoring C`, remaining uncensored at step `k` ($\Delta_k = 0$) is equivalent
to remaining uncensored across the entire history $\overline{\Delta}_k = 0$ and equivalent to
$\overline{\mathbf{C}}_k = 0$. -/
theorem IsMonotoneCensoring.nonObsIndicator_eq_false_iff_forall_le {C : ℕ → J → Ω → Bool}
    (hC : IsMonotoneCensoring C) (k : ℕ) (ω : Ω) :
    nonObsIndicator C k ω = false ↔ ∀ m ≤ k, nonObsIndicator C m ω = false := by
  constructor
  · intro hk m hmk
    cases hm : nonObsIndicator C m ω
    · rfl
    · have := hC.nonObsIndicator_mono hmk hm
      rw [hk] at this
      exact absurd this Bool.false_ne_true
  · exact fun hall ↦ hall k le_rfl

/-- Three-way partition of any realized longitudinal trajectory over `0, …, K`:
either (1) the subject remains alive and under observation through interval `K`,
or (2) the subject dies at a unique interval `k ∈ {1, …, K}` with no observation-terminating event
having occurred through `k`,
or (3) an observation-terminating event first occurs at a unique interval `k ∈ {1, …, K}` while the
subject was still alive through `k - 1`; and these three regimes are pairwise disjoint. -/
theorem trichotomy_observed_trajectory {Y : ℕ → Ω → Bool} {C : ℕ → J → Ω → Bool}
    (hY : IsSurvivalProcess Y) (hC : IsMonotoneCensoring C) (K : ℕ) (ω : Ω) :
    let aliveUncens := (∀ m ≤ K, nonObsIndicator C m ω = false) ∧ (∀ m ≤ K, Y m ω = true)
    let diedAt (k : ℕ) := 1 ≤ k ∧ k ≤ K ∧ (∀ m ≤ k, nonObsIndicator C m ω = false) ∧
      (∀ m < k, Y m ω = true) ∧ (∀ m, k ≤ m → m ≤ K → Y m ω = false)
    let termAt (k : ℕ) := 1 ≤ k ∧ k ≤ K ∧ (∀ m < k, Y m ω = true) ∧
      (∀ m < k, nonObsIndicator C m ω = false) ∧ nonObsIndicator C k ω = true
    (aliveUncens ∨ (∃! k, diedAt k) ∨ (∃! k, termAt k)) ∧
      ¬(aliveUncens ∧ ∃ k, diedAt k) ∧
      ¬(aliveUncens ∧ ∃ k, termAt k) ∧
      ¬((∃ k, diedAt k) ∧ ∃ k, termAt k) := by
  classical
  dsimp only
  have hdisj12 : ¬(((∀ m ≤ K, nonObsIndicator C m ω = false) ∧ ∀ m ≤ K, Y m ω = true) ∧
      ∃ k, 1 ≤ k ∧ k ≤ K ∧ (∀ m ≤ k, nonObsIndicator C m ω = false) ∧
        (∀ m < k, Y m ω = true) ∧ ∀ m, k ≤ m → m ≤ K → Y m ω = false) := by
    rintro ⟨⟨_, hYK⟩, ⟨k, _, hkK, _, _, hdead⟩⟩
    have h1 := hYK k hkK
    rw [hdead k le_rfl hkK] at h1
    exact Bool.false_ne_true h1
  have hdisj13 : ¬(((∀ m ≤ K, nonObsIndicator C m ω = false) ∧ ∀ m ≤ K, Y m ω = true) ∧
      ∃ k, 1 ≤ k ∧ k ≤ K ∧ (∀ m < k, Y m ω = true) ∧
        (∀ m < k, nonObsIndicator C m ω = false) ∧ nonObsIndicator C k ω = true) := by
    rintro ⟨⟨hCK, _⟩, ⟨k, _, hkK, _, _, hterm⟩⟩
    have h1 := hCK k hkK
    rw [hterm] at h1
    exact Bool.false_ne_true h1.symm
  have hdisj23 : ¬((∃ k, 1 ≤ k ∧ k ≤ K ∧ (∀ m ≤ k, nonObsIndicator C m ω = false) ∧
        (∀ m < k, Y m ω = true) ∧ ∀ m, k ≤ m → m ≤ K → Y m ω = false) ∧
      ∃ k, 1 ≤ k ∧ k ≤ K ∧ (∀ m < k, Y m ω = true) ∧
        (∀ m < k, nonObsIndicator C m ω = false) ∧ nonObsIndicator C k ω = true) := by
    rintro ⟨⟨k₁, _, hk₁K, hCk₁, _, hdead₁⟩, ⟨k₂, _, hk₂K, hYk₂, _, hterm₂⟩⟩
    rcases le_or_gt k₂ k₁ with hle | hlt
    · have h1 := hCk₁ k₂ hle
      rw [hterm₂] at h1
      exact Bool.false_ne_true h1.symm
    · have h1 := hYk₂ k₁ hlt
      have h2 := hY.eq_false_of_le le_rfl (hdead₁ k₁ le_rfl hk₁K)
      rw [h2] at h1
      exact Bool.false_ne_true h1
  refine ⟨?_, hdisj12, hdisj13, hdisj23⟩
  by_cases hall : (∀ m ≤ K, nonObsIndicator C m ω = false) ∧ ∀ m ≤ K, Y m ω = true
  · exact Or.inl hall
  · right
    have hex : ∃ m, m ≤ K ∧ ¬(nonObsIndicator C m ω = false ∧ Y m ω = true) := by
      by_contra hno
      push Not at hno
      exact hall ⟨fun m hm ↦ (hno m hm).1, fun m hm ↦ (hno m hm).2⟩
    let k := Nat.find hex
    have hk_spec : k ≤ K ∧ ¬(nonObsIndicator C k ω = false ∧ Y k ω = true) := Nat.find_spec hex
    have hk_min : ∀ m < k, nonObsIndicator C m ω = false ∧ Y m ω = true := by
      intro m hmk
      have hnot := Nat.find_min hex hmk
      push Not at hnot
      exact hnot (le_trans (le_of_lt hmk) hk_spec.1)
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have h0 : k = 0 := by omega
      have hnot0 := hk_spec.2
      rw [h0] at hnot0
      exact hnot0 ⟨hC.nonObsIndicator_zero ω, hY.1 ω⟩
    cases hCk : nonObsIndicator C k ω
    · left
      have hYk : Y k ω = false := by
        cases hy : Y k ω
        · rfl
        · exact absurd ⟨hCk, hy⟩ hk_spec.2
      refine ⟨k, ⟨hk_pos, hk_spec.1, ?_, fun m hm ↦ (hk_min m hm).2,
        fun m hkm _ ↦ hY.eq_false_of_le hkm hYk⟩, ?_⟩
      · intro m hmk
        rcases eq_or_lt_of_le hmk with rfl | hlt
        · exact hCk
        · exact (hk_min m hlt).1
      · rintro k' ⟨_, hk'K, _, hYk', hdead'⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := (hk_min k' hlt).2
          rw [hdead' k' le_rfl hk'K] at this
          exact Bool.false_ne_true this
        · have := hYk' k hgt
          rw [hYk] at this
          exact Bool.false_ne_true this
    · right
      refine ⟨k, ⟨hk_pos, hk_spec.1, fun m hm ↦ (hk_min m hm).2,
        fun m hm ↦ (hk_min m hm).1, hCk⟩, ?_⟩
      rintro k' ⟨_, _, _, hCk', hterm'⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (hk_min k' hlt).1
        rw [hterm'] at this
        exact Bool.false_ne_true this.symm
      · have := hCk' k hgt
        rw [hCk] at this
        exact Bool.false_ne_true this.symm

end LongitudinalStructure

/-! ### 2. Potential survival processes, estimands $\Psi_1^g$ and $\Psi_2^g$, and coincidence -/

section Estimands

variable {Ω J : Type*} [MeasurableSpace Ω] {𝒜 : ℕ → Type*}

/-- Cumulative survival probability estimand
$\Psi_1^g(k) \coloneqq E(Y_k^{g,\overline{\mathbf{c}}=0})$ under joint treatment regime `g` and
hypothetical elimination of all observation-terminating events through interval `k`. -/
noncomputable def psi1 (P : Measure Ω) (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (k : ℕ) : ℝ :=
  ∫ ω, boolIndReal (Y_elim g k ω) ∂P

theorem psi1_def (P : Measure Ω) (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (k : ℕ) :
    psi1 P Y_elim g k = ∫ ω, boolIndReal (Y_elim g k ω) ∂P := by rfl

/-- Cumulative survival probability estimand $\Psi_2^g(k) \coloneqq E(Y_k^g)$ under treatment
regime `g` with no intervention on observation-terminating events. -/
noncomputable def psi2 (P : Measure Ω) (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (k : ℕ) : ℝ :=
  ∫ ω, boolIndReal (Y_nat g k ω) ∂P

theorem psi2_def (P : Measure Ω) (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g : (m : ℕ) → 𝒜 m) (k : ℕ) :
    psi2 P Y_nat g k = ∫ ω, boolIndReal (Y_nat g k ω) ∂P := by rfl

/-- Average causal contrast $\Psi_1^{g'}(k) - \Psi_1^{g''}(k)$ under elimination of all
observation-terminating events. -/
noncomputable def causalContrast1 (P : Measure Ω) (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g₁ g₂ : (m : ℕ) → 𝒜 m) (k : ℕ) : ℝ :=
  psi1 P Y_elim g₁ k - psi1 P Y_elim g₂ k

theorem causalContrast1_def (P : Measure Ω) (Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g₁ g₂ : (m : ℕ) → 𝒜 m) (k : ℕ) :
    causalContrast1 P Y_elim g₁ g₂ k = psi1 P Y_elim g₁ k - psi1 P Y_elim g₂ k := by rfl

/-- Average causal contrast $\Psi_2^{g'}(k) - \Psi_2^{g''}(k)$ without intervening on
observation-terminating events. -/
noncomputable def causalContrast2 (P : Measure Ω) (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g₁ g₂ : (m : ℕ) → 𝒜 m) (k : ℕ) : ℝ :=
  psi2 P Y_nat g₁ k - psi2 P Y_nat g₂ k

theorem causalContrast2_def (P : Measure Ω) (Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool)
    (g₁ g₂ : (m : ℕ) → 𝒜 m) (k : ℕ) :
    causalContrast2 P Y_nat g₁ g₂ k = psi2 P Y_nat g₁ k - psi2 P Y_nat g₂ k := by rfl

/-- Probability-form representation $\Psi_1^g(k) = P(Y_k^{g,\overline{\mathbf{c}}=0} = 1)$. -/
theorem psi1_eq_measureReal {P : Measure Ω} {Y_elim : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {g : (m : ℕ) → 𝒜 m} {k : ℕ} (hY : Measurable (Y_elim g k)) :
    psi1 P Y_elim g k = P.real {ω | Y_elim g k ω = true} :=
  integral_boolIndReal_eq_measureReal hY

/-- Probability-form representation $\Psi_2^g(k) = P(Y_k^g = 1)$. -/
theorem psi2_eq_measureReal {P : Measure Ω} {Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {g : (m : ℕ) → 𝒜 m} {k : ℕ} (hY : Measurable (Y_nat g k)) :
    psi2 P Y_nat g k = P.real {ω | Y_nat g k ω = true} :=
  integral_boolIndReal_eq_measureReal hY

/-- Right-censoring event irrelevance for regime `g` at interval `k`: intervening to eliminate
observation-terminating events leaves the potential survival outcome almost surely unchanged
($Y_k^{g,\overline{\mathbf{c}}=0} = Y_k^g$ $P$-almost everywhere). -/
def RightCensoringIrrelevance (P : Measure Ω)
    (Y_elim Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (k : ℕ) : Prop :=
  Y_elim g k =ᵐ[P] Y_nat g k

theorem rightCensoringIrrelevance_def (P : Measure Ω)
    (Y_elim Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool) (g : (m : ℕ) → 𝒜 m) (k : ℕ) :
    RightCensoringIrrelevance P Y_elim Y_nat g k = (Y_elim g k =ᵐ[P] Y_nat g k) := by rfl

@[simp, grind =]
theorem rightCensoringIrrelevance_iff {P : Measure Ω}
    {Y_elim Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {k : ℕ} :
    RightCensoringIrrelevance P Y_elim Y_nat g k ↔ Y_elim g k =ᵐ[P] Y_nat g k := by rfl

/-- Coincidence under right-censoring event irrelevance: if observation-terminating events have no
causal effect on $Y_k$ under regime `g`, then $\Psi_1^g(k) = \Psi_2^g(k)$. -/
theorem psi1_eq_psi2_of_irrelevance {P : Measure Ω}
    {Y_elim Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {k : ℕ}
    (hirr : RightCensoringIrrelevance P Y_elim Y_nat g k) :
    psi1 P Y_elim g k = psi2 P Y_nat g k :=
  integral_congr_ae (hirr.mono fun _ hω ↦ congrArg boolIndReal hω)

/-- Coincidence in the absence of observation termination: if no subject's natural observation
process under `g` is terminated through `k` ($\overline{\mathbf{C}}_k^g = 0$ $P$-a.e.) and
counterfactual consistency links $Y_k^{g,\overline{\mathbf{c}}=0}$ to $Y_k^g$ whenever
$\overline{\mathbf{C}}_k^g = 0$, then $\Psi_1^g(k) = \Psi_2^g(k)$. -/
theorem psi1_eq_psi2_of_no_censoring {P : Measure Ω}
    {Y_elim Y_nat : ((m : ℕ) → 𝒜 m) → ℕ → Ω → Bool}
    {C_nat : ((m : ℕ) → 𝒜 m) → ℕ → J → Ω → Bool} {g : (m : ℕ) → 𝒜 m} {k : ℕ}
    (hcons : ∀ ω, (∀ m ≤ k, ∀ j, C_nat g m j ω = false) → Y_elim g k ω = Y_nat g k ω)
    (hnoCens : ∀ᵐ ω ∂P, ∀ m ≤ k, ∀ j, C_nat g m j ω = false) :
    psi1 P Y_elim g k = psi2 P Y_nat g k :=
  psi1_eq_psi2_of_irrelevance (hnoCens.mono fun ω hω ↦ hcons ω hω)

end Estimands

/-! ### 3. Generalized, nuisance, and non-nuisance right-censoring events (Section 4) -/

section RightCensoringClassification

variable {Ω J : Type*}

/-- Future counterfactual outcomes of interest at step `k` are unobservable for subject `ω` when
either factual observation has been terminated ($\Delta_k(\omega) = 1$) or an event eliminated by
the estimand's ideal-trial intervention (`elim ω = true`) has occurred, breaking consistency with
the realized factual trajectory. -/
def IsOutcomeUnobservable (C : ℕ → J → Ω → Bool) (elim : Ω → Bool) (k : ℕ) (ω : Ω) : Prop :=
  nonObsIndicator C k ω = true ∨ elim ω = true

theorem isOutcomeUnobservable_def (C : ℕ → J → Ω → Bool) (elim : Ω → Bool) (k : ℕ) (ω : Ω) :
    IsOutcomeUnobservable C elim k ω = (nonObsIndicator C k ω = true ∨ elim ω = true) := by rfl

@[simp, grind =]
theorem isOutcomeUnobservable_iff {C : ℕ → J → Ω → Bool} {elim : Ω → Bool} {k : ℕ} {ω : Ω} :
    IsOutcomeUnobservable C elim k ω ↔ nonObsIndicator C k ω = true ∨ elim ω = true := by rfl

/-- Generalized definition of a right-censoring event at interval `k`: an event `E : Set Ω` whose
occurrence renders the subject's future outcomes of interest unobservable. -/
def IsRightCensoringEvent (C : ℕ → J → Ω → Bool) (elim : Ω → Bool) (k : ℕ) (E : Set Ω) : Prop :=
  ∀ ω ∈ E, IsOutcomeUnobservable C elim k ω

theorem isRightCensoringEvent_def (C : ℕ → J → Ω → Bool) (elim : Ω → Bool) (k : ℕ) (E : Set Ω) :
    IsRightCensoringEvent C elim k E = ∀ ω ∈ E, IsOutcomeUnobservable C elim k ω := by rfl

@[simp, grind =]
theorem isRightCensoringEvent_iff {C : ℕ → J → Ω → Bool} {elim : Ω → Bool} {k : ℕ} {E : Set Ω} :
    IsRightCensoringEvent C elim k E ↔ ∀ ω ∈ E, IsOutcomeUnobservable C elim k ω := by rfl

/-- Every individual observation-terminating event $\{ \omega \mid C_{k,j}(\omega) = 1 \}$ is a
right-censoring event regardless of the target estimand. -/
theorem isRightCensoringEvent_obsTermComponent (C : ℕ → J → Ω → Bool) (elim : Ω → Bool)
    (k : ℕ) (j : J) : IsRightCensoringEvent C elim k {ω | C k j ω = true} :=
  fun _ hω ↦ Or.inl (nonObsIndicator_eq_true_iff.mpr ⟨j, hω⟩)

/-- A right-censoring event `E` is *non-nuisance* relative to `elim` when the estimand's ideal trial
invokes its elimination/prevention (`E ⊆ {ω | elim ω = true}`). -/
def IsNonNuisanceRightCensoringEvent (C : ℕ → J → Ω → Bool) (elim : Ω → Bool) (k : ℕ)
    (E : Set Ω) : Prop :=
  IsRightCensoringEvent C elim k E ∧ E ⊆ {ω | elim ω = true}

theorem isNonNuisanceRightCensoringEvent_def (C : ℕ → J → Ω → Bool) (elim : Ω → Bool) (k : ℕ)
    (E : Set Ω) :
    IsNonNuisanceRightCensoringEvent C elim k E =
      (IsRightCensoringEvent C elim k E ∧ E ⊆ {ω | elim ω = true}) := by rfl

@[simp, grind =]
theorem isNonNuisanceRightCensoringEvent_iff {C : ℕ → J → Ω → Bool} {elim : Ω → Bool} {k : ℕ}
    {E : Set Ω} :
    IsNonNuisanceRightCensoringEvent C elim k E ↔
      IsRightCensoringEvent C elim k E ∧ E ⊆ {ω | elim ω = true} := by rfl

/-- A right-censoring event `E` is *nuisance* relative to `elim` when it renders future outcomes of
interest unobservable without the estimand's ideal trial invoking its elimination (`Disjoint E
{ω | elim ω = true}`, or for an elementary mechanism, occurring outside the eliminated intervention
events). -/
def IsNuisanceRightCensoringEvent (C : ℕ → J → Ω → Bool) (elim : Ω → Bool) (k : ℕ)
    (E : Set Ω) : Prop :=
  IsRightCensoringEvent C elim k E ∧ Disjoint E {ω | elim ω = true}

theorem isNuisanceRightCensoringEvent_def (C : ℕ → J → Ω → Bool) (elim : Ω → Bool) (k : ℕ)
    (E : Set Ω) :
    IsNuisanceRightCensoringEvent C elim k E =
      (IsRightCensoringEvent C elim k E ∧ Disjoint E {ω | elim ω = true}) := by rfl

@[simp, grind =]
theorem isNuisanceRightCensoringEvent_iff {C : ℕ → J → Ω → Bool} {elim : Ω → Bool} {k : ℕ}
    {E : Set Ω} :
    IsNuisanceRightCensoringEvent C elim k E ↔
      IsRightCensoringEvent C elim k E ∧ Disjoint E {ω | elim ω = true} := by rfl

/-- Every nuisance right-censoring event is a subset of the observation-terminating event locus
$\bigcup_{j \in J} \{ \omega \mid C_{k,j}(\omega) = 1 \} = \{ \omega \mid \Delta_k(\omega) = 1 \}$,
and more generally for *any* right-censoring event `E`, its part `E \ {ω | elim ω = true}` not
eliminated by the ideal trial lies inside $\mathbf{C}_k$. -/
theorem nuisanceRightCensoring_subset_obsTerminating {C : ℕ → J → Ω → Bool} {elim : Ω → Bool}
    {k : ℕ} {E : Set Ω} :
    (IsRightCensoringEvent C elim k E →
      E \ {ω | elim ω = true} ⊆ ⋃ j : J, {ω | C k j ω = true}) ∧
    (IsNuisanceRightCensoringEvent C elim k E →
      E ⊆ ⋃ j : J, {ω | C k j ω = true}) := by
  refine ⟨fun hRC ω ⟨hωE, hnot⟩ ↦ ?_, fun ⟨hRC, hdisj⟩ ω hωE ↦ ?_⟩
  · rcases hRC ω hωE with hΔ | helim
    · obtain ⟨j, hj⟩ := nonObsIndicator_eq_true_iff.mp hΔ
      exact mem_iUnion.mpr ⟨j, hj⟩
    · exact absurd helim hnot
  · rcases hRC ω hωE with hΔ | helim
    · obtain ⟨j, hj⟩ := nonObsIndicator_eq_true_iff.mp hΔ
      exact mem_iUnion.mpr ⟨j, hj⟩
    · exact absurd helim (disjoint_left.mp hdisj hωE)

/-- Elementary right-censoring mechanisms at interval `k` in a longitudinal treatment study: either
treatment non-adherence ($A_m \neq g_m$ for some $m < k$) or one of the observation-terminating
mechanisms $C_{k,j}$ ($j \in J$). -/
inductive StudyMechanism (J : Type*) : Type _
  /-- Deviation from the target treatment regime `g` prior to interval `k`. -/
  | nonAdherence : StudyMechanism J
  /-- Observation-terminating mechanism indexed by `j : J` in $\mathbf{C}_k$. -/
  | obsTerm (j : J) : StudyMechanism J

/-- Set of observation-terminating mechanisms `{obsTerm j | j : J}` inside `StudyMechanism J`. -/
def obsTerminatingMechanisms (J : Type*) : Set (StudyMechanism J) :=
  range StudyMechanism.obsTerm

theorem obsTerminatingMechanisms_def (J : Type*) :
    obsTerminatingMechanisms J = range StudyMechanism.obsTerm := by rfl

@[simp, grind =]
theorem mem_obsTerminatingMechanisms_iff {m : StudyMechanism J} :
    m ∈ obsTerminatingMechanisms J ↔ ∃ j : J, m = StudyMechanism.obsTerm j := by
  simp [obsTerminatingMechanisms, eq_comm]

/-- For an estimand that intervenes to prevent treatment non-adherence and a subset `I : Set J` of
observation-terminating mechanisms (`I = univ` for $\Psi_1^g$; `I = ∅` for $\Psi_2^g$), the
eliminated mechanisms are `{nonAdherence} ∪ (obsTerm '' I)` and the nuisance right-censoring
mechanisms are the remaining right-censoring mechanisms not eliminated by the estimand. -/
def nuisanceMechanismsFor (I : Set J) : Set (StudyMechanism J) :=
  univ \ (insert StudyMechanism.nonAdherence (StudyMechanism.obsTerm '' I))

theorem nuisanceMechanismsFor_def (I : Set J) :
    nuisanceMechanismsFor I =
      univ \ (insert StudyMechanism.nonAdherence (StudyMechanism.obsTerm '' I)) := by rfl

/-- For every subset `I : Set J` of intervened observation-terminating mechanisms, all nuisance
right-censoring mechanisms belong to the observation-terminating family $\mathbf{C}_k$. -/
theorem nuisanceMechanisms_subset_obsTerminating (I : Set J) :
    nuisanceMechanismsFor I ⊆ obsTerminatingMechanisms J := by
  rintro (_ | j) hm
  · exact absurd (Or.inl rfl) hm.2
  · exact ⟨j, rfl⟩

/-- Under joint elimination of treatment non-adherence and all observation-terminating mechanisms
(`I = univ`), all right-censoring mechanisms are non-nuisance and the set of nuisance
right-censoring mechanisms is empty. -/
@[simp]
theorem nuisanceMechanisms_psi1_eq_empty :
    nuisanceMechanismsFor (univ : Set J) = ∅ := by
  ext m
  cases m with
  | nonAdherence => simp [nuisanceMechanismsFor]
  | obsTerm j => simp [nuisanceMechanismsFor]

/-- Under treatment intervention alone (`I = ∅`), the nuisance right-censoring mechanisms coincide
with the full observation-terminating set $\mathbf{C}_k$, while `nonAdherence` is non-nuisance. -/
@[simp]
theorem nuisanceMechanisms_psi2_eq_obsTerminating :
    nuisanceMechanismsFor (∅ : Set J) = obsTerminatingMechanisms J := by
  ext m
  cases m with
  | nonAdherence => simp [nuisanceMechanismsFor]
  | obsTerm j => simp [nuisanceMechanismsFor]

end RightCensoringClassification

end

end Papers.arxiv_2511_17379
