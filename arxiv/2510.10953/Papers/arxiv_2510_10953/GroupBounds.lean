module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu, Xian Yu, and Yu-Li Huang, "Distributionally Robust Optimization for Chemotherapy
Scheduling under Asymmetric and Multi-Modal Uncertainty", arXiv:2510.10953 (2025),
https://arxiv.org/abs/2510.10953. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2510.10953/README.md. -/

public import Papers.arxiv_2510_10953.Formulation

/-!
# Span-Based Lower and Upper Bounds on Group Worst-Case Costs (`arXiv:2510.10953`)

Group-level extreme statistics ($m_{\min}(g), m_{\max}(g), \sigma_{\max}(g)$), worst-case boundary
weights ($\overline{p}_{\min}(g), \overline{p}_{\max}(g)$), the harmonic-mean span lower bound on
each group's worst-case cost $\Omega_g(t_g)$, the midpoint-attained span upper bound (with an
explicit boundary counterexample when $(m_{\min}(g) + m_{\max}(g)) / 2 \notin [0, T]$), and
verification on the Mayo Clinic 3-group benchmark for Zhu, Yu, and Huang (`arXiv:2510.10953`).

## Main declarations

- **Group extreme statistics & boundary weights**: `groupMinMean`, `groupMaxMean`, `groupMaxStd`,
  `groupMaxMinWeight`, `groupMaxMaxWeight`, `groupMinMean_le`, `le_groupMaxMean`,
  `exists_eq_groupMinMean`, `exists_eq_groupMaxMean`, `le_groupMaxStd`,
  `groupMaxMinWeight_nonneg`, `groupMaxMaxWeight_nonneg`, `groupMaxMinWeight_le_sum`,
  `groupMaxMaxWeight_le_sum`.
- **Span-based lower bounds**: `groupWorstCaseCost_ge_minWeight_mul`,
  `groupWorstCaseCost_ge_maxWeight_mul`, `groupWorstCaseCost_ge_span_lowerBound`,
  `sInf_groupWorstCaseCost_ge_span_lowerBound`.
- **Span-based upper bounds & two-sided sandwich**: `groupWorstCaseCost_eq_zero_of_inactive`,
  `groupWorstCaseCost_le_max_mul_abs_span`, `groupWorstCaseCost_midpoint_le_span_upperBound`,
  `sInf_groupWorstCaseCost_le_span_upperBound`,
  `sInf_groupWorstCaseCost_le_span_upperBound_of_mem_Icc`, `groupWorstCaseCost_bounds_of_bool`,
  `not_sInf_le_span_upperBound_of_T_lt_midpoint_witness`.
- **Mayo Clinic verification**: `mayoClinic_groupBounds_verification`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.3 (`\label{sec:insight}`, `\label{prop:lb}`, `\label{prop:upper bound}`,
  lines 1179–1310).
- Appendices A.7–A.8 (`\label{app: lower bound pf}`, `\label{app:ub proof}`, lines 4374–4464).

## Formalization notes

In Section 3.3 and Appendix A.8 (lines 1272 and 4457), taking the minimum over
$t_g \in \mathcal{T} = [0, T]$ at the midpoint $t_g = (m_{\min}(g) + m_{\max}(g)) / 2$ implicitly
requires $(m_{\min}(g) + m_{\max}(g)) / 2 \in [0, T]$ (which holds automatically whenever
$m_l \in [0, T]$ for all assigned types $l$ with $x_{lg} = 1$); we include this midpoint
membership condition explicitly and exhibit `not_sInf_le_span_upperBound_of_T_lt_midpoint_witness`
when $T < (m_{\min}(g) + m_{\max}(g)) / 2$.
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_10953

/-! ### 1. Group Extreme Statistics and Boundary Probability Weights -/

section GroupExtremeStatistics

/-- Minimum mean duration $m_{\min}(g) = \min_{l : x_l = \mathrm{true}} m_l$ (`0` if empty). -/
noncomputable def groupMinMean {L : ℕ} (m : Fin L → ℝ) (x : Fin L → Bool) : ℝ :=
  sInf (m '' {l : Fin L | x l = true})

lemma groupMinMean_def {L : ℕ} (m : Fin L → ℝ) (x : Fin L → Bool) :
    groupMinMean m x = sInf (m '' {l : Fin L | x l = true}) := by
  unfold groupMinMean; rfl

@[simp, grind =] lemma groupMinMean_apply {L : ℕ} (m : Fin L → ℝ) (x : Fin L → Bool) :
    groupMinMean m x = sInf (m '' {l : Fin L | x l = true}) := groupMinMean_def m x

/-- Maximum mean duration $m_{\max}(g) = \max_{l : x_l = \mathrm{true}} m_l$ (`0` if empty). -/
noncomputable def groupMaxMean {L : ℕ} (m : Fin L → ℝ) (x : Fin L → Bool) : ℝ :=
  sSup (m '' {l : Fin L | x l = true})

lemma groupMaxMean_def {L : ℕ} (m : Fin L → ℝ) (x : Fin L → Bool) :
    groupMaxMean m x = sSup (m '' {l : Fin L | x l = true}) := by
  unfold groupMaxMean; rfl

@[simp, grind =] lemma groupMaxMean_apply {L : ℕ} (m : Fin L → ℝ) (x : Fin L → Bool) :
    groupMaxMean m x = sSup (m '' {l : Fin L | x l = true}) := groupMaxMean_def m x

/-- Maximum standard deviation $\sigma_{\max}(g) = \max_{l : x_l = \mathrm{true}} \sigma_l$
(`0` if empty). -/
noncomputable def groupMaxStd {L : ℕ} (σ : Fin L → ℝ) (x : Fin L → Bool) : ℝ :=
  sSup (σ '' {l : Fin L | x l = true})

lemma groupMaxStd_def {L : ℕ} (σ : Fin L → ℝ) (x : Fin L → Bool) :
    groupMaxStd σ x = sSup (σ '' {l : Fin L | x l = true}) := by
  unfold groupMaxStd; rfl

@[simp, grind =] lemma groupMaxStd_apply {L : ℕ} (σ : Fin L → ℝ) (x : Fin L → Bool) :
    groupMaxStd σ x = sSup (σ '' {l : Fin L | x l = true}) := groupMaxStd_def σ x

/-- Maximum worst-case probability mass $\overline{p}_{\min}(g)$ on minimum-mean modes. -/
noncomputable def groupMaxMinWeight {L : ℕ} (pHat m : Fin L → ℝ) (x : Fin L → Bool)
    (y ρ : ℝ) : ℝ :=
  sSup ((fun p : Fin L → ℝ ↦
      ∑ l : Fin L, if x l = true ∧ m l = groupMinMean m x then p l else 0) ''
    modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ)

lemma groupMaxMinWeight_def {L : ℕ} (pHat m : Fin L → ℝ) (x : Fin L → Bool) (y ρ : ℝ) :
    groupMaxMinWeight pHat m x y ρ =
      sSup ((fun p : Fin L → ℝ ↦
          ∑ l : Fin L, if x l = true ∧ m l = groupMinMean m x then p l else 0) ''
        modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ) := by
  unfold groupMaxMinWeight; rfl

@[simp, grind =] lemma groupMaxMinWeight_apply {L : ℕ} (pHat m : Fin L → ℝ) (x : Fin L → Bool)
    (y ρ : ℝ) :
    groupMaxMinWeight pHat m x y ρ =
      sSup ((fun p : Fin L → ℝ ↦
          ∑ l : Fin L, if x l = true ∧ m l = groupMinMean m x then p l else 0) ''
        modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ) :=
  groupMaxMinWeight_def pHat m x y ρ

/-- Maximum worst-case probability mass $\overline{p}_{\max}(g)$ on maximum-mean modes. -/
noncomputable def groupMaxMaxWeight {L : ℕ} (pHat m : Fin L → ℝ) (x : Fin L → Bool)
    (y ρ : ℝ) : ℝ :=
  sSup ((fun p : Fin L → ℝ ↦
      ∑ l : Fin L, if x l = true ∧ m l = groupMaxMean m x then p l else 0) ''
    modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ)

lemma groupMaxMaxWeight_def {L : ℕ} (pHat m : Fin L → ℝ) (x : Fin L → Bool) (y ρ : ℝ) :
    groupMaxMaxWeight pHat m x y ρ =
      sSup ((fun p : Fin L → ℝ ↦
          ∑ l : Fin L, if x l = true ∧ m l = groupMaxMean m x then p l else 0) ''
        modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ) := by
  unfold groupMaxMaxWeight; rfl

@[simp, grind =] lemma groupMaxMaxWeight_apply {L : ℕ} (pHat m : Fin L → ℝ) (x : Fin L → Bool)
    (y ρ : ℝ) :
    groupMaxMaxWeight pHat m x y ρ =
      sSup ((fun p : Fin L → ℝ ↦
          ∑ l : Fin L, if x l = true ∧ m l = groupMaxMean m x then p l else 0) ''
        modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ) :=
  groupMaxMaxWeight_def pHat m x y ρ

private lemma continuous_ite_sum {L : ℕ} (P : Fin L → Prop) [DecidablePred P] :
    Continuous (fun p : Fin L → ℝ ↦ ∑ l : Fin L, if P l then p l else 0) := by
  have hterm : ∀ l : Fin L, Continuous (fun p : Fin L → ℝ ↦ if P l then p l else 0) := fun l ↦ by
    by_cases hl : P l <;> [simp only [hl, ↓reduceIte]; simp only [hl, ↓reduceIte]] <;> fun_prop
  fun_prop

/-- Totalized value `groupMinMean m x = 0` when no mode is assigned to the group. -/
theorem groupMinMean_eq_zero_of_inactive {L : ℕ} (m : Fin L → ℝ) {x : Fin L → Bool}
    (hx : ∀ l, x l = false) : groupMinMean m x = 0 := by
  simp [show {l : Fin L | x l = true} = ∅ by ext l; simp [hx l]]

/-- Totalized value `groupMaxMean m x = 0` when no mode is assigned to the group. -/
theorem groupMaxMean_eq_zero_of_inactive {L : ℕ} (m : Fin L → ℝ) {x : Fin L → Bool}
    (hx : ∀ l, x l = false) : groupMaxMean m x = 0 := by
  simp [show {l : Fin L | x l = true} = ∅ by ext l; simp [hx l]]

/-- Totalized value `groupMaxStd σ x = 0` when no mode is assigned to the group. -/
theorem groupMaxStd_eq_zero_of_inactive {L : ℕ} (σ : Fin L → ℝ) {x : Fin L → Bool}
    (hx : ∀ l, x l = false) : groupMaxStd σ x = 0 := by
  simp [show {l : Fin L | x l = true} = ∅ by ext l; simp [hx l]]

/-- Every active mode `l` satisfies `groupMinMean m x ≤ m l`. -/
theorem groupMinMean_le {L : ℕ} (m : Fin L → ℝ) {x : Fin L → Bool} {l : Fin L}
    (hl : x l = true) : groupMinMean m x ≤ m l := by
  rw [groupMinMean_def]; exact csInf_le (Set.toFinite _).bddBelow (Set.mem_image_of_mem m hl)

/-- Every active mode `l` satisfies `m l ≤ groupMaxMean m x`. -/
theorem le_groupMaxMean {L : ℕ} (m : Fin L → ℝ) {x : Fin L → Bool} {l : Fin L}
    (hl : x l = true) : m l ≤ groupMaxMean m x := by
  rw [groupMaxMean_def]; exact le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem m hl)

/-- Every active mode `l` satisfies `σ l ≤ groupMaxStd σ x`. -/
theorem le_groupMaxStd {L : ℕ} (σ : Fin L → ℝ) {x : Fin L → Bool} {l : Fin L}
    (hl : x l = true) : σ l ≤ groupMaxStd σ x := by
  rw [groupMaxStd_def]; exact le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem σ hl)

/-- Lower bound characterization of `groupMinMean` on a nonempty active group. -/
theorem le_groupMinMean {L : ℕ} {m : Fin L → ℝ} {x : Fin L → Bool} (hx : ∃ l, x l = true)
    {c : ℝ} (hc : ∀ l, x l = true → c ≤ m l) : c ≤ groupMinMean m x := by
  rw [groupMinMean_def]; obtain ⟨l₀, hl₀⟩ := hx
  exact le_csInf ⟨m l₀, Set.mem_image_of_mem m hl₀⟩ fun _ ⟨l, hl, h_eq⟩ ↦ h_eq ▸ hc l hl

/-- Upper bound characterization of `groupMaxMean` on a nonempty active group. -/
theorem groupMaxMean_le {L : ℕ} {m : Fin L → ℝ} {x : Fin L → Bool} (hx : ∃ l, x l = true)
    {c : ℝ} (hc : ∀ l, x l = true → m l ≤ c) : groupMaxMean m x ≤ c := by
  rw [groupMaxMean_def]; obtain ⟨l₀, hl₀⟩ := hx
  exact csSup_le ⟨m l₀, Set.mem_image_of_mem m hl₀⟩ fun _ ⟨l, hl, h_eq⟩ ↦ h_eq ▸ hc l hl

/-- Upper bound characterization of `groupMaxStd` on a nonempty active group. -/
theorem groupMaxStd_le {L : ℕ} {σ : Fin L → ℝ} {x : Fin L → Bool} (hx : ∃ l, x l = true)
    {c : ℝ} (hc : ∀ l, x l = true → σ l ≤ c) : groupMaxStd σ x ≤ c := by
  rw [groupMaxStd_def]; obtain ⟨l₀, hl₀⟩ := hx
  exact csSup_le ⟨σ l₀, Set.mem_image_of_mem σ hl₀⟩ fun _ ⟨l, hl, h_eq⟩ ↦ h_eq ▸ hc l hl

/-- Attainment of `groupMinMean` at an active mode when `{l | x l = true}` is nonempty. -/
theorem exists_eq_groupMinMean {L : ℕ} (m : Fin L → ℝ) {x : Fin L → Bool} (hx : ∃ l, x l = true) :
    ∃ l, x l = true ∧ m l = groupMinMean m x := by
  rw [groupMinMean_def]; obtain ⟨l₀, hl₀⟩ := hx
  have hS : (m '' {l : Fin L | x l = true}).Finite := Set.toFinite _
  obtain ⟨l, hl, h_eq⟩ := hS.isClosed.csInf_mem ⟨m l₀, Set.mem_image_of_mem m hl₀⟩ hS.bddBelow
  exact ⟨l, hl, h_eq⟩

/-- Attainment of `groupMaxMean` at an active mode when `{l | x l = true}` is nonempty. -/
theorem exists_eq_groupMaxMean {L : ℕ} (m : Fin L → ℝ) {x : Fin L → Bool} (hx : ∃ l, x l = true) :
    ∃ l, x l = true ∧ m l = groupMaxMean m x := by
  rw [groupMaxMean_def]; obtain ⟨l₀, hl₀⟩ := hx
  have hS : (m '' {l : Fin L | x l = true}).Finite := Set.toFinite _
  obtain ⟨l, hl, h_eq⟩ := Set.Nonempty.csSup_mem ⟨m l₀, Set.mem_image_of_mem m hl₀⟩ hS
  exact ⟨l, hl, h_eq⟩

/-- Attainment of `groupMaxStd` at an active mode when `{l | x l = true}` is nonempty. -/
theorem exists_eq_groupMaxStd {L : ℕ} (σ : Fin L → ℝ) {x : Fin L → Bool} (hx : ∃ l, x l = true) :
    ∃ l, x l = true ∧ σ l = groupMaxStd σ x := by
  rw [groupMaxStd_def]; obtain ⟨l₀, hl₀⟩ := hx
  have hS : (σ '' {l : Fin L | x l = true}).Finite := Set.toFinite _
  obtain ⟨l, hl, h_eq⟩ := Set.Nonempty.csSup_mem ⟨σ l₀, Set.mem_image_of_mem σ hl₀⟩ hS
  exact ⟨l, hl, h_eq⟩

/-- Ordering `groupMinMean m x ≤ groupMaxMean m x` on any nonempty active group. -/
theorem groupMinMean_le_groupMaxMean {L : ℕ} (m : Fin L → ℝ) {x : Fin L → Bool}
    (hx : ∃ l, x l = true) : groupMinMean m x ≤ groupMaxMean m x := by
  obtain ⟨l₀, hl₀⟩ := hx; exact (groupMinMean_le m hl₀).trans (le_groupMaxMean m hl₀)

/-- Nonnegativity of `groupMaxStd σ x` whenever `σ l ≥ 0` for all `l`. -/
theorem groupMaxStd_nonneg {L : ℕ} {σ : Fin L → ℝ} (hσ : ∀ l, 0 ≤ σ l) (x : Fin L → Bool) :
    0 ≤ groupMaxStd σ x := by
  by_cases hx : ∃ l, x l = true
  · obtain ⟨l₀, hl₀⟩ := hx; exact (hσ l₀).trans (le_groupMaxStd σ hl₀)
  · push Not at hx; rw [groupMaxStd_eq_zero_of_inactive σ fun l ↦ Bool.eq_false_iff.mpr (hx l)]

/-- Nonnegativity of `groupMaxMinWeight`. -/
theorem groupMaxMinWeight_nonneg {L : ℕ} (pHat m : Fin L → ℝ) (x : Fin L → Bool) (y ρ : ℝ) :
    0 ≤ groupMaxMinWeight pHat m x y ρ := by
  classical
  rw [groupMaxMinWeight_def]
  rcases (modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ).eq_empty_or_nonempty
    with hemp | ⟨p, hp⟩
  · rw [hemp, Set.image_empty, Real.sSup_empty]
  · exact (Finset.sum_nonneg fun l _ ↦ by split_ifs <;> [exact hp.1 l; exact le_rfl]).trans
      (le_csSup ((isCompact_modeVariationSet pHat _ y ρ).image (continuous_ite_sum _)).bddAbove
        (Set.mem_image_of_mem _ hp))

/-- Nonnegativity of `groupMaxMaxWeight`. -/
theorem groupMaxMaxWeight_nonneg {L : ℕ} (pHat m : Fin L → ℝ) (x : Fin L → Bool) (y ρ : ℝ) :
    0 ≤ groupMaxMaxWeight pHat m x y ρ := by
  classical
  rw [groupMaxMaxWeight_def]
  rcases (modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ).eq_empty_or_nonempty
    with hemp | ⟨p, hp⟩
  · rw [hemp, Set.image_empty, Real.sSup_empty]
  · exact (Finset.sum_nonneg fun l _ ↦ by split_ifs <;> [exact hp.1 l; exact le_rfl]).trans
      (le_csSup ((isCompact_modeVariationSet pHat _ y ρ).image (continuous_ite_sum _)).bddAbove
        (Set.mem_image_of_mem _ hp))

/-- Upper bound `groupMaxMinWeight pHat m x y ρ ≤ y` (in particular `≤ 1` when `y = 1`). -/
theorem groupMaxMinWeight_le_sum {L : ℕ} (pHat m : Fin L → ℝ) (x : Fin L → Bool) {y : ℝ}
    (hy : 0 ≤ y) (ρ : ℝ) : groupMaxMinWeight pHat m x y ρ ≤ y := by
  rw [groupMaxMinWeight_def]
  rcases (modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ).eq_empty_or_nonempty
    with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]; exact hy
  · refine csSup_le (hne.image _) fun _ ⟨p, hp, h_eq⟩ ↦ h_eq ▸ ?_
    exact (Finset.sum_le_sum fun l _ ↦ by split_ifs <;> [exact le_rfl; exact hp.1 l]).trans_eq
      hp.2.2.1

/-- Upper bound `groupMaxMaxWeight pHat m x y ρ ≤ y` (in particular `≤ 1` when `y = 1`). -/
theorem groupMaxMaxWeight_le_sum {L : ℕ} (pHat m : Fin L → ℝ) (x : Fin L → Bool) {y : ℝ}
    (hy : 0 ≤ y) (ρ : ℝ) : groupMaxMaxWeight pHat m x y ρ ≤ y := by
  rw [groupMaxMaxWeight_def]
  rcases (modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ).eq_empty_or_nonempty
    with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]; exact hy
  · refine csSup_le (hne.image _) fun _ ⟨p, hp, h_eq⟩ ↦ h_eq ▸ ?_
    exact (Finset.sum_le_sum fun l _ ↦ by split_ifs <;> [exact le_rfl; exact hp.1 l]).trans_eq
      hp.2.2.1

/-- Compactness attainment of `groupMaxMinWeight` on a nonempty `modeVariationSet`. -/
theorem exists_mem_modeVariationSet_eq_groupMaxMinWeight {L : ℕ} (pHat m : Fin L → ℝ)
    (x : Fin L → Bool) (y ρ : ℝ)
    (hne : (modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ).Nonempty) :
    ∃ p ∈ modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ,
      (∑ l : Fin L, if x l = true ∧ m l = groupMinMean m x then p l else 0) =
        groupMaxMinWeight pHat m x y ρ := by
  classical
  rw [groupMaxMinWeight_def]
  have hcont := continuous_ite_sum (fun l : Fin L ↦ x l = true ∧ m l = groupMinMean m x)
  have hK := isCompact_modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  exact ⟨p, hp, le_antisymm (le_csSup (hK.image hcont).bddAbove (Set.mem_image_of_mem _ hp))
    (csSup_le (hne.image _) fun _ ⟨p', hp', h_eq⟩ ↦ h_eq ▸ hmax hp')⟩

/-- Compactness attainment of `groupMaxMaxWeight` on a nonempty `modeVariationSet`. -/
theorem exists_mem_modeVariationSet_eq_groupMaxMaxWeight {L : ℕ} (pHat m : Fin L → ℝ)
    (x : Fin L → Bool) (y ρ : ℝ)
    (hne : (modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ).Nonempty) :
    ∃ p ∈ modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ,
      (∑ l : Fin L, if x l = true ∧ m l = groupMaxMean m x then p l else 0) =
        groupMaxMaxWeight pHat m x y ρ := by
  classical
  rw [groupMaxMaxWeight_def]
  have hcont := continuous_ite_sum (fun l : Fin L ↦ x l = true ∧ m l = groupMaxMean m x)
  have hK := isCompact_modeVariationSet pHat (fun l ↦ boolIndicator (x l)) y ρ
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  exact ⟨p, hp, le_antisymm (le_csSup (hK.image hcont).bddAbove (Set.mem_image_of_mem _ hp))
    (csSup_le (hne.image _) fun _ ⟨p', hp', h_eq⟩ ↦ h_eq ▸ hmax hp')⟩

end GroupExtremeStatistics

/-! ### 2. Span-Based Lower Bound on Group Worst-Case Cost -/

section GroupSpanLowerBound

private lemma innerModeCost_nonneg {Ξ : Set ℝ} {m σ s b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q)
    (t : ℝ) : 0 ≤ innerModeCost Ξ m σ s b q t := by
  rw [innerModeCost_def]
  rcases (modeAmbiguitySet Ξ m σ s).eq_empty_or_nonempty with hemp | ⟨μ, hμ⟩
  · rw [hemp, Set.image_empty, Real.sSup_empty]
  · exact (integral_nonneg fun ξ ↦ newsvendorCost_nonneg hb hq t ξ).trans
      (le_csSup (bddAbove_innerModeCost m σ s hb hq t) (Set.mem_image_of_mem _ hμ))

private lemma groupWorstCaseCost_nonneg {L : ℕ} (Ξ : Set ℝ) (m σ s pHat x : Fin L → ℝ)
    (y ρ : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (t : ℝ) :
    0 ≤ groupWorstCaseCost Ξ m σ s pHat x y ρ b q t := by
  rw [groupWorstCaseCost_def]
  rcases (modeVariationSet pHat x y ρ).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
  · rw [hemp, Set.image_empty, Real.sSup_empty]
  · have hcont : Continuous (fun p' : Fin L → ℝ ↦
        ∑ l, p' l * innerModeCost Ξ (m l) (σ l) (s l) b q t) := by fun_prop
    exact (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp.1 l) (innerModeCost_nonneg hb hq t)).trans
      (le_csSup ((isCompact_modeVariationSet pHat x y ρ).image hcont).bddAbove
        (Set.mem_image_of_mem _ hp))

private lemma nonempty_modeVariationSet_active {L : ℕ} {pHat : Fin L → ℝ}
    (hpHat : ∀ l, 0 ≤ pHat l) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : Fin L → Bool} (hx : ∃ l, x l = true) :
    (modeVariationSet pHat (fun l ↦ boolIndicator (x l)) (boolIndicator true) ρ).Nonempty := by
  obtain ⟨l₀, hl₀⟩ := hx
  exact nonempty_modeVariationSet_of_binary hpHat hρ (fun _ ↦ boolIndicator_eq_zero_or_one _)
    (Or.inr ⟨by simp, l₀, by simp [hl₀]⟩)

/-- Intermediate idle-time lower bound
$b \overline{p}_{\min}(g) (t - m_{\min}(g))^+ \le \Omega_g(t)$ (Appendix A.7). -/
theorem groupWorstCaseCost_ge_minWeight_mul {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (x : Fin L → Bool) {ρ b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hρ : 0 ≤ ρ)
    (hpHat : ∀ l, 0 ≤ pHat l) (hx : ∃ l, x l = true)
    (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty) (t : ℝ) :
    b * groupMaxMinWeight pHat m x (boolIndicator true) ρ * max (t - groupMinMean m x) 0 ≤
      groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
        (boolIndicator true) ρ b q t := by
  obtain ⟨p, hp, hp_eq⟩ := exists_mem_modeVariationSet_eq_groupMaxMinWeight pHat m x
    (boolIndicator true) ρ (nonempty_modeVariationSet_active hpHat hρ hx)
  let φ : (Fin L → ℝ) → ℝ := fun p' ↦ ∑ l, p' l * innerModeCost Ξ (m l) (σ l) (s l) b q t
  have hcont : Continuous φ := by fun_prop
  have hterm : ∀ l : Fin L,
      p l * (b * max (t - m l) 0) ≤ p l * innerModeCost Ξ (m l) (σ l) (s l) b q t := fun l ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hp.1 l)
    have hj := innerModeCost_ge_newsvendorCost_mean (Ξ := Ξ) (σ := σ l) (s := s l) hb hq (hU l) t
    rw [newsvendorCost_apply] at hj; linarith [mul_nonneg hq (le_max_right (m l - t) 0)]
  calc b * groupMaxMinWeight pHat m x (boolIndicator true) ρ * max (t - groupMinMean m x) 0
      = (∑ l : Fin L, if x l = true ∧ m l = groupMinMean m x then p l else 0) *
          (b * max (t - groupMinMean m x) 0) := by rw [← hp_eq]; ring
    _ = ∑ l : Fin L, (if x l = true ∧ m l = groupMinMean m x then p l else 0) *
          (b * max (t - m l) 0) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs with hl <;> [rw [hl.2]; simp]
    _ ≤ ∑ l : Fin L, p l * (b * max (t - m l) 0) :=
        Finset.sum_le_sum fun l _ ↦ by
          split_ifs <;> [exact le_rfl; (rw [zero_mul]; exact mul_nonneg (hp.1 l) (by positivity))]
    _ ≤ φ p := Finset.sum_le_sum fun l _ ↦ hterm l
    _ ≤ groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
          (boolIndicator true) ρ b q t := by
        rw [groupWorstCaseCost_def]
        exact le_csSup ((isCompact_modeVariationSet pHat _ (boolIndicator true) ρ).image
          hcont).bddAbove (Set.mem_image_of_mem _ hp)

/-- Intermediate overtime lower bound
$q \overline{p}_{\max}(g) (m_{\max}(g) - t)^+ \le \Omega_g(t)$ (Appendix A.7). -/
theorem groupWorstCaseCost_ge_maxWeight_mul {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (x : Fin L → Bool) {ρ b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hρ : 0 ≤ ρ)
    (hpHat : ∀ l, 0 ≤ pHat l) (hx : ∃ l, x l = true)
    (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty) (t : ℝ) :
    q * groupMaxMaxWeight pHat m x (boolIndicator true) ρ * max (groupMaxMean m x - t) 0 ≤
      groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
        (boolIndicator true) ρ b q t := by
  obtain ⟨p, hp, hp_eq⟩ := exists_mem_modeVariationSet_eq_groupMaxMaxWeight pHat m x
    (boolIndicator true) ρ (nonempty_modeVariationSet_active hpHat hρ hx)
  let φ : (Fin L → ℝ) → ℝ := fun p' ↦ ∑ l, p' l * innerModeCost Ξ (m l) (σ l) (s l) b q t
  have hcont : Continuous φ := by fun_prop
  have hterm : ∀ l : Fin L,
      p l * (q * max (m l - t) 0) ≤ p l * innerModeCost Ξ (m l) (σ l) (s l) b q t := fun l ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hp.1 l)
    have hj := innerModeCost_ge_newsvendorCost_mean (Ξ := Ξ) (σ := σ l) (s := s l) hb hq (hU l) t
    rw [newsvendorCost_apply] at hj; linarith [mul_nonneg hb (le_max_right (t - m l) 0)]
  calc q * groupMaxMaxWeight pHat m x (boolIndicator true) ρ * max (groupMaxMean m x - t) 0
      = (∑ l : Fin L, if x l = true ∧ m l = groupMaxMean m x then p l else 0) *
          (q * max (groupMaxMean m x - t) 0) := by rw [← hp_eq]; ring
    _ = ∑ l : Fin L, (if x l = true ∧ m l = groupMaxMean m x then p l else 0) *
          (q * max (m l - t) 0) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs with hl <;> [rw [hl.2]; simp]
    _ ≤ ∑ l : Fin L, p l * (q * max (m l - t) 0) :=
        Finset.sum_le_sum fun l _ ↦ by
          split_ifs <;> [exact le_rfl; (rw [zero_mul]; exact mul_nonneg (hp.1 l) (by positivity))]
    _ ≤ φ p := Finset.sum_le_sum fun l _ ↦ hterm l
    _ ≤ groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
          (boolIndicator true) ρ b q t := by
        rw [groupWorstCaseCost_def]
        exact le_csSup ((isCompact_modeVariationSet pHat _ (boolIndicator true) ρ).image
          hcont).bddAbove (Set.mem_image_of_mem _ hp)

/-- Pointwise harmonic-mean span lower bound on $\Omega_g(t)$ for every `t : ℝ` (covering both
$b \overline{p}_{\min} + q \overline{p}_{\max} > 0$ and $= 0$). -/
theorem groupWorstCaseCost_ge_span_lowerBound {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (x : Fin L → Bool) {ρ b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hρ : 0 ≤ ρ)
    (hpHat : ∀ l, 0 ≤ pHat l) (hx : ∃ l, x l = true)
    (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty) (t : ℝ) :
    (b * groupMaxMinWeight pHat m x (boolIndicator true) ρ *
        (q * groupMaxMaxWeight pHat m x (boolIndicator true) ρ)) /
      (b * groupMaxMinWeight pHat m x (boolIndicator true) ρ +
        q * groupMaxMaxWeight pHat m x (boolIndicator true) ρ) *
      (groupMaxMean m x - groupMinMean m x) ≤
      groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
        (boolIndicator true) ρ b q t := by
  set A : ℝ := b * groupMaxMinWeight pHat m x (boolIndicator true) ρ
  set B : ℝ := q * groupMaxMaxWeight pHat m x (boolIndicator true) ρ
  set Ω : ℝ := groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
    (boolIndicator true) ρ b q t
  have hA : 0 ≤ A := mul_nonneg hb (groupMaxMinWeight_nonneg _ _ _ _ _)
  have hB : 0 ≤ B := mul_nonneg hq (groupMaxMaxWeight_nonneg _ _ _ _ _)
  have hΩ1 : A * max (t - groupMinMean m x) 0 ≤ Ω :=
    groupWorstCaseCost_ge_minWeight_mul Ξ m σ s pHat x hb hq hρ hpHat hx hU t
  have hΩ2 : B * max (groupMaxMean m x - t) 0 ≤ Ω :=
    groupWorstCaseCost_ge_maxWeight_mul Ξ m σ s pHat x hb hq hρ hpHat hx hU t
  rcases eq_or_lt_of_le (add_nonneg hA hB) with hAB0 | hAB_pos
  · rw [← hAB0, div_zero, zero_mul]; exact (mul_nonneg hA (le_max_right _ _)).trans hΩ1
  · have h1 : A * B * (t - groupMinMean m x) ≤ B * Ω := by
      nlinarith [le_max_left (t - groupMinMean m x) 0, mul_nonneg hA hB]
    have h2 : A * B * (groupMaxMean m x - t) ≤ A * Ω := by
      nlinarith [le_max_left (groupMaxMean m x - t) 0, mul_nonneg hA hB]
    rw [div_mul_eq_mul_div, div_le_iff₀ hAB_pos]; linarith

/-- Infimum span lower bound over $t \in [0, T]$ when `0 ≤ T` (Section 3.3). -/
theorem sInf_groupWorstCaseCost_ge_span_lowerBound {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (x : Fin L → Bool) {ρ b q T : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) (hq : 0 ≤ q) (hρ : 0 ≤ ρ)
    (hpHat : ∀ l, 0 ≤ pHat l) (hx : ∃ l, x l = true)
    (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty) :
    (b * groupMaxMinWeight pHat m x (boolIndicator true) ρ *
        (q * groupMaxMaxWeight pHat m x (boolIndicator true) ρ)) /
      (b * groupMaxMinWeight pHat m x (boolIndicator true) ρ +
        q * groupMaxMaxWeight pHat m x (boolIndicator true) ρ) *
      (groupMaxMean m x - groupMinMean m x) ≤
      sInf ((fun t ↦ groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
        (boolIndicator true) ρ b q t) '' Set.Icc 0 T) :=
  le_csInf ⟨_, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hT)⟩ fun _ ⟨t, _, h_eq⟩ ↦
    h_eq ▸ groupWorstCaseCost_ge_span_lowerBound Ξ m σ s pHat x hb hq hρ hpHat hx hU t

end GroupSpanLowerBound

/-! ### 3. Span-Based Upper Bound, Midpoint Guard, and Two-Sided Sandwich -/

section GroupSpanUpperBound

/-- For an inactive group (`y = false` and `∀ l, x l = false`), `groupWorstCaseCost = 0`. -/
theorem groupWorstCaseCost_eq_zero_of_inactive {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    {x : Fin L → Bool} (hx : ∀ l, x l = false) (ρ b q t : ℝ) :
    groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
      (boolIndicator false) ρ b q t = 0 := by
  rw [groupWorstCaseCost_def, show (fun l ↦ boolIndicator (x l)) = 0 from funext fun l ↦ by
      simp [hx l], show boolIndicator false = 0 by simp, modeVariationSet_eq_singleton_zero,
    Set.image_singleton, csSup_singleton]
  simp

/-- Pointwise span upper bound on $\Omega_g(t)$ for any `t : ℝ` (Appendix A.8, Eq. 27). -/
theorem groupWorstCaseCost_le_max_mul_abs_span {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    {x : Fin L → Bool} (hx : ∃ l, x l = true) (y : Bool) (ρ : ℝ) {b q : ℝ} (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hσ : ∀ l, 0 ≤ σ l) (t : ℝ) :
    groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l)) (boolIndicator y) ρ b q t ≤
      boolIndicator y * max b q *
        (groupMaxStd σ x + max (groupMaxMean m x - t) (t - groupMinMean m x)) := by
  rw [groupWorstCaseCost_def]
  have hmax_bq : 0 ≤ max b q := hb.trans (le_max_left b q)
  have hspan_nn : 0 ≤ max (groupMaxMean m x - t) (t - groupMinMean m x) := by
    have hle := groupMinMean_le_groupMaxMean m hx
    rcases le_total ((groupMinMean m x + groupMaxMean m x) / 2) t with ht | ht <;>
      [exact le_trans (by linarith) (le_max_right _ _);
       exact le_trans (by linarith) (le_max_left _ _)]
  rcases (modeVariationSet pHat (fun l ↦ boolIndicator (x l))
      (boolIndicator y) ρ).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]
    exact mul_nonneg (mul_nonneg (boolIndicator_nonneg y) hmax_bq)
      (add_nonneg (groupMaxStd_nonneg hσ x) hspan_nn)
  · refine csSup_le (hne.image _) fun _ ⟨p, hp, h_eq⟩ ↦ h_eq ▸ ?_
    let M : ℝ := max b q * (groupMaxStd σ x + max (groupMaxMean m x - t) (t - groupMinMean m x))
    have hterm : ∀ l : Fin L,
        p l * innerModeCost Ξ (m l) (σ l) (s l) b q t ≤ p l * M := fun l ↦ by
      cases hxl : x l
      · simp [le_antisymm (by simpa [hxl] using hp.2.1 l : p l ≤ 0) (hp.1 l)]
      · refine mul_le_mul_of_nonneg_left ((innerModeCost_le_max_mul hb hq (hσ l) t).trans ?_)
          (hp.1 l)
        refine mul_le_mul_of_nonneg_left (add_le_add (le_groupMaxStd σ hxl) (abs_le.mpr ⟨?_, ?_⟩))
          hmax_bq
        · linarith [groupMinMean_le m hxl, le_max_right (groupMaxMean m x - t)
            (t - groupMinMean m x)]
        · linarith [le_groupMaxMean m hxl, le_max_left (groupMaxMean m x - t)
            (t - groupMinMean m x)]
    calc ∑ l, p l * innerModeCost Ξ (m l) (σ l) (s l) b q t
        ≤ ∑ l, p l * M := Finset.sum_le_sum fun l _ ↦ hterm l
      _ = boolIndicator y * max b q *
            (groupMaxStd σ x + max (groupMaxMean m x - t) (t - groupMinMean m x)) := by
          rw [← Finset.sum_mul, hp.2.2.1]; dsimp [M]; ring

/-- Midpoint evaluation $\Omega_g((m_{\min}(g) + m_{\max}(g)) / 2) \le
y_g \max\{b, q\} (\sigma_{\max}(g) + (m_{\max}(g) - m_{\min}(g)) / 2)$ (Appendix A.8). -/
theorem groupWorstCaseCost_midpoint_le_span_upperBound {L : ℕ} (Ξ : Set ℝ)
    (m σ s pHat : Fin L → ℝ) {x : Fin L → Bool} (hx : ∃ l, x l = true) (y : Bool)
    (ρ : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hσ : ∀ l, 0 ≤ σ l) :
    groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l)) (boolIndicator y) ρ b q
        ((groupMinMean m x + groupMaxMean m x) / 2) ≤
      boolIndicator y * max b q *
        (groupMaxStd σ x + (groupMaxMean m x - groupMinMean m x) / 2) := by
  have hmid_max :
      max (groupMaxMean m x - (groupMinMean m x + groupMaxMean m x) / 2)
        ((groupMinMean m x + groupMaxMean m x) / 2 - groupMinMean m x) =
      (groupMaxMean m x - groupMinMean m x) / 2 := by
    rw [show groupMaxMean m x - (groupMinMean m x + groupMaxMean m x) / 2 =
        (groupMaxMean m x - groupMinMean m x) / 2 by ring,
      show (groupMinMean m x + groupMaxMean m x) / 2 - groupMinMean m x =
        (groupMaxMean m x - groupMinMean m x) / 2 by ring, max_self]
  exact (groupWorstCaseCost_le_max_mul_abs_span Ξ m σ s pHat hx y ρ hb hq hσ
    ((groupMinMean m x + groupMaxMean m x) / 2)).trans_eq (by rw [hmid_max])

/-- Span upper bound on $\inf_{t \in [0, T]} \Omega_g(t)$ for both inactive groups and active
groups whose mean midpoint lies in `[0, T]` (Section 3.3). -/
theorem sInf_groupWorstCaseCost_le_span_upperBound {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (x : Fin L → Bool) (y : Bool) (ρ : ℝ) {b q T : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hσ : ∀ l, 0 ≤ σ l)
    (hxy : (y = false ∧ ∀ l, x l = false) ∨
      (y = true ∧ (∃ l, x l = true) ∧
        (groupMinMean m x + groupMaxMean m x) / 2 ∈ Set.Icc 0 T)) :
    sInf ((fun t ↦ groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
      (boolIndicator y) ρ b q t) '' Set.Icc 0 T) ≤
      boolIndicator y * max b q *
        (groupMaxStd σ x + (groupMaxMean m x - groupMinMean m x) / 2) := by
  have hbdd : BddBelow ((fun t ↦ groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
      (boolIndicator y) ρ b q t) '' Set.Icc 0 T) :=
    ⟨0, fun _ ⟨t, _, h_eq⟩ ↦ h_eq ▸ groupWorstCaseCost_nonneg Ξ m σ s pHat _ _ ρ hb hq t⟩
  rcases hxy with ⟨rfl, hx0⟩ | ⟨rfl, hx1, hmid⟩
  · exact (csInf_le hbdd (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hT))).trans_eq
      ((groupWorstCaseCost_eq_zero_of_inactive Ξ m σ s pHat hx0 ρ b q 0).trans (by simp))
  · exact (csInf_le hbdd (Set.mem_image_of_mem _ hmid)).trans
      (groupWorstCaseCost_midpoint_le_span_upperBound Ξ m σ s pHat hx1 true ρ hb hq hσ)

/-- Corollary of `sInf_groupWorstCaseCost_le_span_upperBound` when every active mode mean lies in
`[0, T]` (so the midpoint automatically lies in `[0, T]`). -/
theorem sInf_groupWorstCaseCost_le_span_upperBound_of_mem_Icc {L : ℕ} (Ξ : Set ℝ)
    (m σ s pHat : Fin L → ℝ) {x : Fin L → Bool} (hx : ∃ l, x l = true) (y : Bool)
    (ρ T : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hσ : ∀ l, 0 ≤ σ l)
    (hm : ∀ l, x l = true → m l ∈ Set.Icc 0 T) :
    sInf ((fun t ↦ groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
      (boolIndicator y) ρ b q t) '' Set.Icc 0 T) ≤
      boolIndicator y * max b q *
        (groupMaxStd σ x + (groupMaxMean m x - groupMinMean m x) / 2) := by
  have hbdd : BddBelow ((fun t ↦ groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
      (boolIndicator y) ρ b q t) '' Set.Icc 0 T) :=
    ⟨0, fun _ ⟨t, _, h_eq⟩ ↦ h_eq ▸ groupWorstCaseCost_nonneg Ξ m σ s pHat _ _ ρ hb hq t⟩
  obtain ⟨lmin, hlmin, hmin_eq⟩ := exists_eq_groupMinMean m hx
  obtain ⟨lmax, hlmax, hmax_eq⟩ := exists_eq_groupMaxMean m hx
  have hmin_mem : groupMinMean m x ∈ Set.Icc 0 T := hmin_eq ▸ hm lmin hlmin
  have hmax_mem : groupMaxMean m x ∈ Set.Icc 0 T := hmax_eq ▸ hm lmax hlmax
  have hmid : (groupMinMean m x + groupMaxMean m x) / 2 ∈ Set.Icc 0 T :=
    ⟨by linarith [hmin_mem.1, hmax_mem.1], by linarith [hmin_mem.2, hmax_mem.2]⟩
  exact (csInf_le hbdd (Set.mem_image_of_mem _ hmid)).trans
    (groupWorstCaseCost_midpoint_le_span_upperBound Ξ m σ s pHat hx y ρ hb hq hσ)

/-- Unified two-sided span sandwich combining the lower and upper bounds on
$\inf_{t \in [0, T]} \Omega_g(t)$ for active (`y = true`) and inactive (`y = false`) groups. -/
theorem groupWorstCaseCost_bounds_of_bool {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (x : Fin L → Bool) (y : Bool) {ρ b q T : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hσ : ∀ l, 0 ≤ σ l) (hρ : 0 ≤ ρ) (hpHat : ∀ l, 0 ≤ pHat l)
    (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty)
    (hxy : (y = false ∧ ∀ l, x l = false) ∨
      (y = true ∧ (∃ l, x l = true) ∧
        (groupMinMean m x + groupMaxMean m x) / 2 ∈ Set.Icc 0 T)) :
    boolIndicator y *
      ((b * groupMaxMinWeight pHat m x (boolIndicator y) ρ *
          (q * groupMaxMaxWeight pHat m x (boolIndicator y) ρ)) /
        (b * groupMaxMinWeight pHat m x (boolIndicator y) ρ +
          q * groupMaxMaxWeight pHat m x (boolIndicator y) ρ) *
        (groupMaxMean m x - groupMinMean m x)) ≤
      sInf ((fun t ↦ groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
        (boolIndicator y) ρ b q t) '' Set.Icc 0 T) ∧
    sInf ((fun t ↦ groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x l))
      (boolIndicator y) ρ b q t) '' Set.Icc 0 T) ≤
      boolIndicator y * max b q *
        (groupMaxStd σ x + (groupMaxMean m x - groupMinMean m x) / 2) := by
  refine ⟨?_, sInf_groupWorstCaseCost_le_span_upperBound Ξ m σ s pHat x y ρ hT hb hq hσ hxy⟩
  rcases hxy with ⟨rfl, _⟩ | ⟨rfl, hx1, _⟩
  · simp only [boolIndicator_apply, Bool.false_eq_true, ↓reduceIte, zero_mul]
    exact le_csInf ⟨_, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hT)⟩
      fun _ ⟨t, _, h_eq⟩ ↦ h_eq ▸ groupWorstCaseCost_nonneg Ξ m σ s pHat _ _ ρ hb hq t
  · simpa using sInf_groupWorstCaseCost_ge_span_lowerBound Ξ m σ s pHat x hT hb hq hρ hpHat hx1 hU

/-- Boundary witness showing that `(groupMinMean m x + groupMaxMean m x) / 2 ∈ Set.Icc 0 T` is
necessary for the span upper bound on `[0, T]`: for a single active mode (`L = 1`) with `m = 100`,
`σ_0 = 1`, `s_0 = 0`, `pHat_0 = 1`, `T = 10`, `b = 0`, `q = 10`, `ρ = 0`, every `t ∈ [0, 10]`
incurs worst-case overtime cost `≥ 900`, whereas the midpoint formula evaluates to `10`. -/
theorem not_sInf_le_span_upperBound_of_T_lt_midpoint_witness :
    let m : Fin 1 → ℝ := ![100]
    let σ : Fin 1 → ℝ := ![1]
    let s : Fin 1 → ℝ := ![0]
    let pHat : Fin 1 → ℝ := ![1]
    let x : Fin 1 → Bool := ![true]
    (∀ l, IsAsymmetricMomentFeasible (m l) (σ l) (s l)) ∧
      (∀ l, (modeAmbiguitySet (Set.Ici 0) (m l) (σ l) (s l)).Nonempty) ∧
      (groupMinMean m x + groupMaxMean m x) / 2 ∉ Set.Icc (0 : ℝ) 10 ∧
      ¬ (sInf ((fun t ↦ groupWorstCaseCost (Set.Ici 0) m σ s pHat
          (fun l ↦ boolIndicator (x l)) (boolIndicator true) 0 0 10 t) '' Set.Icc 0 10) ≤
        boolIndicator true * max (0 : ℝ) 10 *
          (groupMaxStd σ x + (groupMaxMean m x - groupMinMean m x) / 2)) := by
  intro m σ s pHat x
  have hfeas : ∀ l, IsAsymmetricMomentFeasible (m l) (σ l) (s l) := fun l ↦ by
    fin_cases l; rw [isAsymmetricMomentFeasible_iff]; norm_num [m, σ, s]
  have hU : ∀ l, (modeAmbiguitySet (Set.Ici 0) (m l) (σ l) (s l)).Nonempty := fun l ↦
    (nonempty_modeAmbiguitySet_Ici_iff (hfeas l).1 (hfeas l).2.1).mpr (hfeas l)
  have hmin : groupMinMean m x = 100 :=
    le_antisymm ((groupMinMean_le m (l := 0) rfl).trans_eq rfl)
      (le_groupMinMean ⟨0, rfl⟩ fun l _ ↦ by fin_cases l; exact le_rfl)
  have hmax : groupMaxMean m x = 100 :=
    le_antisymm (groupMaxMean_le ⟨0, rfl⟩ fun l _ ↦ by fin_cases l; exact le_rfl)
      (le_groupMaxMean m (l := 0) rfl)
  have hstd : groupMaxStd σ x = 1 :=
    le_antisymm (groupMaxStd_le ⟨0, rfl⟩ fun l _ ↦ by fin_cases l; exact le_rfl)
      (le_groupMaxStd σ (l := 0) rfl)
  have hp_mem : pHat ∈ modeVariationSet pHat (fun l ↦ boolIndicator (x l))
      (boolIndicator true) 0 := by
    rw [mem_modeVariationSet_iff]
    exact ⟨fun l ↦ by fin_cases l; norm_num [pHat], fun l ↦ by fin_cases l; simp [pHat, x],
      by simp [pHat], by simp [pHat, x]⟩
  have h900 : (900 : ℝ) ≤ sInf ((fun t ↦ groupWorstCaseCost (Set.Ici 0) m σ s pHat
      (fun l ↦ boolIndicator (x l)) (boolIndicator true) 0 0 10 t) '' Set.Icc 0 10) := by
    refine le_csInf ⟨_, Set.mem_image_of_mem _ ⟨le_rfl, by norm_num⟩⟩ ?_
    rintro _ ⟨t, ⟨_, ht10⟩, rfl⟩
    have hφ : Continuous (fun p : Fin 1 → ℝ ↦
        ∑ l, p l * innerModeCost (Set.Ici 0) (m l) (σ l) (s l) 0 10 t) := by fun_prop
    have hj := innerModeCost_ge_newsvendorCost_mean (Ξ := Set.Ici 0) (m := m 0) (σ := σ 0)
      (s := s 0) (b := 0) (q := 10) le_rfl (by norm_num) (hU 0) t
    rw [newsvendorCost_of_le (by dsimp [m]; linarith)] at hj
    have hm0 : m 0 = 100 := rfl; have hp0 : pHat 0 = 1 := rfl
    calc (900 : ℝ) ≤ 10 * (m 0 - t) := by rw [hm0]; linarith
      _ ≤ pHat 0 * innerModeCost (Set.Ici 0) (m 0) (σ 0) (s 0) 0 10 t := by
          rw [hp0, one_mul]; exact hj
      _ = ∑ l : Fin 1, pHat l * innerModeCost (Set.Ici 0) (m l) (σ l) (s l) 0 10 t := by simp
      _ ≤ groupWorstCaseCost (Set.Ici 0) m σ s pHat (fun l ↦ boolIndicator (x l))
            (boolIndicator true) 0 0 10 t := by
          rw [groupWorstCaseCost_def]
          exact le_csSup ((isCompact_modeVariationSet pHat _ _ 0).image hφ).bddAbove
            (Set.mem_image_of_mem _ hp_mem)
  refine ⟨hfeas, hU, by rw [hmin, hmax]; simp; norm_num, fun hcontra ↦ ?_⟩
  have hrhs : boolIndicator true * max (0 : ℝ) 10 *
      (groupMaxStd σ x + (groupMaxMean m x - groupMinMean m x) / 2) = 10 := by
    rw [hmin, hmax, hstd, boolIndicator_apply, max_eq_right (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  linarith [h900, hcontra, hrhs]

end GroupSpanUpperBound

/-! ### 4. Mayo Clinic 3-Group Span Bounds Verification -/

section MayoClinicGroupBounds

/-- **Mayo Clinic 3-group span bounds verification**: on the 3-group clustering
`{0, 1} | {2, 3} | {4, 5, 6}` (`mayoAssign3`) with horizon `T = 360` minutes, each group's extreme
means `(m_min, m_max)` and maximum standard deviation `σ_max` match Table 1, every group midpoint
lies in `[0, 360]`, and `0 ≤ lowerBound ≤ sInf_{t ∈ [0, 360]} Ω_g(t) ≤ upperBound` holds across
all `b, q, ρ ≥ 0`. -/
theorem mayoClinic_groupBounds_verification :
    groupMinMean mayoMean (fun l ↦ mayoAssign3 l 0) = 48.70 ∧
    groupMaxMean mayoMean (fun l ↦ mayoAssign3 l 0) = 73.24 ∧
    groupMaxStd mayoStd (fun l ↦ mayoAssign3 l 0) = 39.65 ∧
    groupMinMean mayoMean (fun l ↦ mayoAssign3 l 1) = 133.88 ∧
    groupMaxMean mayoMean (fun l ↦ mayoAssign3 l 1) = 182.87 ∧
    groupMaxStd mayoStd (fun l ↦ mayoAssign3 l 1) = 47.20 ∧
    groupMinMean mayoMean (fun l ↦ mayoAssign3 l 2) = 223.34 ∧
    groupMaxMean mayoMean (fun l ↦ mayoAssign3 l 2) = 336.29 ∧
    groupMaxStd mayoStd (fun l ↦ mayoAssign3 l 2) = 66.66 ∧
    ∀ (g : Fin 3) {b q ρ : ℝ}, 0 ≤ b → 0 ≤ q → 0 ≤ ρ →
      let xg : Fin 7 → Bool := fun l ↦ mayoAssign3 l g
      let yg : Bool := mayoActive3 g
      let lb : ℝ :=
        (b * groupMaxMinWeight mayoProportion mayoMean xg (boolIndicator yg) ρ *
            (q * groupMaxMaxWeight mayoProportion mayoMean xg (boolIndicator yg) ρ)) /
          (b * groupMaxMinWeight mayoProportion mayoMean xg (boolIndicator yg) ρ +
            q * groupMaxMaxWeight mayoProportion mayoMean xg (boolIndicator yg) ρ) *
          (groupMaxMean mayoMean xg - groupMinMean mayoMean xg)
      let ub : ℝ := boolIndicator yg * max b q *
        (groupMaxStd mayoStd xg + (groupMaxMean mayoMean xg - groupMinMean mayoMean xg) / 2)
      (groupMinMean mayoMean xg + groupMaxMean mayoMean xg) / 2 ∈ Set.Icc (0 : ℝ) 360 ∧
        0 ≤ lb ∧
        lb ≤ sInf ((fun t ↦ groupWorstCaseCost (Set.Ici 0) mayoMean mayoStd mayoSemivar
          mayoProportion (fun l ↦ boolIndicator (xg l)) (boolIndicator yg) ρ b q t) ''
          Set.Icc 0 360) ∧
        sInf ((fun t ↦ groupWorstCaseCost (Set.Ici 0) mayoMean mayoStd mayoSemivar
          mayoProportion (fun l ↦ boolIndicator (xg l)) (boolIndicator yg) ρ b q t) ''
          Set.Icc 0 360) ≤ ub ∧
        lb ≤ ub := by
  have hm0_min : groupMinMean mayoMean (fun l ↦ mayoAssign3 l 0) = 48.70 :=
    le_antisymm ((groupMinMean_le mayoMean (l := 0) (by decide)).trans_eq
        (by norm_num [mayoMean_apply]))
      (le_groupMinMean ⟨0, by decide⟩ fun l hl ↦ by
        fin_cases l <;> simp_all [mayoAssign3_apply, mayoMean_apply]; norm_num)
  have hm0_max : groupMaxMean mayoMean (fun l ↦ mayoAssign3 l 0) = 73.24 :=
    le_antisymm (groupMaxMean_le ⟨1, by decide⟩ fun l hl ↦ by
        fin_cases l <;> simp_all [mayoAssign3_apply, mayoMean_apply]; norm_num)
      ((by norm_num [mayoMean_apply] : (73.24 : ℝ) = mayoMean 1).trans_le
        (le_groupMaxMean mayoMean (l := 1) (by decide)))
  have hs0_max : groupMaxStd mayoStd (fun l ↦ mayoAssign3 l 0) = 39.65 :=
    le_antisymm (groupMaxStd_le ⟨1, by decide⟩ fun l hl ↦ by
        fin_cases l <;> simp_all [mayoAssign3_apply, mayoStd_apply]; norm_num)
      ((by norm_num [mayoStd_apply] : (39.65 : ℝ) = mayoStd 1).trans_le
        (le_groupMaxStd mayoStd (l := 1) (by decide)))
  have hm1_min : groupMinMean mayoMean (fun l ↦ mayoAssign3 l 1) = 133.88 :=
    le_antisymm ((groupMinMean_le mayoMean (l := 2) (by decide)).trans_eq
        (by norm_num [mayoMean_apply]))
      (le_groupMinMean ⟨2, by decide⟩ fun l hl ↦ by
        fin_cases l <;> simp_all [mayoAssign3_apply, mayoMean_apply]; norm_num)
  have hm1_max : groupMaxMean mayoMean (fun l ↦ mayoAssign3 l 1) = 182.87 :=
    le_antisymm (groupMaxMean_le ⟨3, by decide⟩ fun l hl ↦ by
        fin_cases l <;> simp_all [mayoAssign3_apply, mayoMean_apply]; norm_num)
      ((by norm_num [mayoMean_apply] : (182.87 : ℝ) = mayoMean 3).trans_le
        (le_groupMaxMean mayoMean (l := 3) (by decide)))
  have hs1_max : groupMaxStd mayoStd (fun l ↦ mayoAssign3 l 1) = 47.20 :=
    le_antisymm (groupMaxStd_le ⟨3, by decide⟩ fun l hl ↦ by
        fin_cases l <;> simp_all [mayoAssign3_apply, mayoStd_apply]; norm_num)
      ((by norm_num [mayoStd_apply] : (47.20 : ℝ) = mayoStd 3).trans_le
        (le_groupMaxStd mayoStd (l := 3) (by decide)))
  have hm2_min : groupMinMean mayoMean (fun l ↦ mayoAssign3 l 2) = 223.34 :=
    le_antisymm ((groupMinMean_le mayoMean (l := 4) (by decide)).trans_eq
        (by norm_num [mayoMean_apply]))
      (le_groupMinMean ⟨4, by decide⟩ fun l hl ↦ by
        fin_cases l <;> simp_all [mayoAssign3_apply, mayoMean_apply] <;> norm_num)
  have hm2_max : groupMaxMean mayoMean (fun l ↦ mayoAssign3 l 2) = 336.29 :=
    le_antisymm (groupMaxMean_le ⟨6, by decide⟩ fun l hl ↦ by
        fin_cases l <;> simp_all [mayoAssign3_apply, mayoMean_apply] <;> norm_num)
      ((by norm_num [mayoMean_apply] : (336.29 : ℝ) = mayoMean 6).trans_le
        (le_groupMaxMean mayoMean (l := 6) (by decide)))
  have hs2_max : groupMaxStd mayoStd (fun l ↦ mayoAssign3 l 2) = 66.66 :=
    le_antisymm (groupMaxStd_le ⟨6, by decide⟩ fun l hl ↦ by
        fin_cases l <;> simp_all [mayoAssign3_apply, mayoStd_apply] <;> norm_num)
      ((by norm_num [mayoStd_apply] : (66.66 : ℝ) = mayoStd 6).trans_le
        (le_groupMaxStd mayoStd (l := 6) (by decide)))
  refine ⟨hm0_min, hm0_max, hs0_max, hm1_min, hm1_max, hs1_max, hm2_min, hm2_max, hs2_max, ?_⟩
  obtain ⟨hp_pos, _, _, hU, _, _⟩ := mayoClinic_table1_feasible
  have hσ_nn : ∀ l : Fin 7, 0 ≤ mayoStd l := fun l ↦ by fin_cases l <;> norm_num [mayoStd_apply]
  intro g b q ρ hb hq hρ; dsimp only
  have hx_ne : ∃ l, mayoAssign3 l g = true := by
    fin_cases g <;> [exact ⟨0, by decide⟩; exact ⟨2, by decide⟩; exact ⟨4, by decide⟩]
  have hmid : (groupMinMean mayoMean (fun l ↦ mayoAssign3 l g) +
      groupMaxMean mayoMean (fun l ↦ mayoAssign3 l g)) / 2 ∈ Set.Icc (0 : ℝ) 360 := by
    fin_cases g
    · change (groupMinMean mayoMean (fun l ↦ mayoAssign3 l 0) +
          groupMaxMean mayoMean (fun l ↦ mayoAssign3 l 0)) / 2 ∈ Set.Icc (0 : ℝ) 360
      rw [hm0_min, hm0_max]; constructor <;> norm_num
    · change (groupMinMean mayoMean (fun l ↦ mayoAssign3 l 1) +
          groupMaxMean mayoMean (fun l ↦ mayoAssign3 l 1)) / 2 ∈ Set.Icc (0 : ℝ) 360
      rw [hm1_min, hm1_max]; constructor <;> norm_num
    · change (groupMinMean mayoMean (fun l ↦ mayoAssign3 l 2) +
          groupMaxMean mayoMean (fun l ↦ mayoAssign3 l 2)) / 2 ∈ Set.Icc (0 : ℝ) 360
      rw [hm2_min, hm2_max]; constructor <;> norm_num
  have hsand := groupWorstCaseCost_bounds_of_bool (Set.Ici 0) mayoMean mayoStd mayoSemivar
    mayoProportion (fun l ↦ mayoAssign3 l g) (mayoActive3 g) (by norm_num : (0 : ℝ) ≤ 360)
    hb hq hσ_nn hρ (fun l ↦ (hp_pos l).le) hU (Or.inr ⟨rfl, hx_ne, hmid⟩)
  simp only [mayoActive3_apply, boolIndicator_apply, ↓reduceIte, one_mul] at hsand ⊢
  have hlb_nn : 0 ≤ (b * groupMaxMinWeight mayoProportion mayoMean (fun l ↦ mayoAssign3 l g) 1 ρ *
      (q * groupMaxMaxWeight mayoProportion mayoMean (fun l ↦ mayoAssign3 l g) 1 ρ)) /
    (b * groupMaxMinWeight mayoProportion mayoMean (fun l ↦ mayoAssign3 l g) 1 ρ +
      q * groupMaxMaxWeight mayoProportion mayoMean (fun l ↦ mayoAssign3 l g) 1 ρ) *
    (groupMaxMean mayoMean (fun l ↦ mayoAssign3 l g) -
      groupMinMean mayoMean (fun l ↦ mayoAssign3 l g)) := by
    refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hb (groupMaxMinWeight_nonneg _ _ _ _ _))
      (mul_nonneg hq (groupMaxMaxWeight_nonneg _ _ _ _ _)))
      (add_nonneg (mul_nonneg hb (groupMaxMinWeight_nonneg _ _ _ _ _))
        (mul_nonneg hq (groupMaxMaxWeight_nonneg _ _ _ _ _)))) ?_
    linarith [groupMinMean_le_groupMaxMean mayoMean hx_ne]
  exact ⟨hmid, hlb_nn, hsand.1, hsand.2, hsand.1.trans hsand.2⟩

end MayoClinicGroupBounds

end Papers.arxiv_2510_10953
