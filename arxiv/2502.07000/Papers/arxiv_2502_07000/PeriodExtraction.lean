module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales Ponce, "Multimodal Search on a Line",
   arXiv:2502.07000, https://arxiv.org/abs/2502.07000. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07000.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Island and Period Extraction `X(A)`

Formalization of Section 3.1 of Coleman–Ivanov–Kranakis–Krizanc–Morales Ponce
(`arXiv:2502.07000`): locality of exploration for limit-approximable `SearchAlgorithm p`
trajectories, the central island `I^σ_A(t)`, and the period-extraction map `X(A)` producing
periods `(t_i)_{i ≥ 0}` and island radii `(r_i)_{i ≥ 0}` (`r_0 = r_1 = 1`, `r_{i+2} = |x_i|`).

## Main definitions

- `centralIslandRadius`, `centralIslandEndpoint`: magnitude and signed endpoint `I^σ_A(t)` of the
  maximal contiguous explored interval around the origin in direction `(-1)^σ` at time `t`.
- `firstGrowthTime`, `normalizeSide`: first time the central island expands beyond `(-1, 1)` and
  reflection normalization so side `+1` expands first.
- `periodTime`, `periodRadius`, `periodCoord`: the extracted period boundary times `t_i`,
  magnitudes `r_i`, and signed endpoints `x_i = (-1)^i r_{i+2}`.

## Main results

- `SearchAlgorithm.exists_pos_eq_of_explored_diff`: locality of exploration — any point newly
  explored between `t₁` and `t₂` must be visited by `A.pos` during `[t₁, t₂]`.
- `period_invariants`: complete invariant package for `X(normalizeSide A)` under finite
  competitive ratio `CR_A ≤ c`, including strict growth `r_i < r_{i+2}`, minimum period length
  `t_i + r_i + r_{i+1} ≤ t_{i+1}`, boundary positions `B.pos (t_i) = (-1)^i r_i`, and the
  `CR_1` bound `t_i ≤ c * r_i`.
-/

public section

namespace Papers.arxiv_2502_07000

open scoped ENNReal

/-! ### Locality of Exploration for General `SearchAlgorithm p` -/

/-- Any coordinate `x` with `|x| ≥ 1` explored by time `t ≥ 0` satisfies `|x| ≤ t`. -/
lemma SearchAlgorithm.abs_le_of_explored {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) {x t : ℝ}
    (ht : 0 ≤ t) (hx : 1 ≤ |x|) (hexp : A.explored x t) :
    |x| ≤ t := by
  by_contra hgt
  push Not at hgt
  set ε : ℝ := (|x| - t) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨D, _, hup, _⟩ := A.approximable (t + 1) ε (by linarith) hε
  have hDexp : D.explored x (t + ε) := hup t x ht (by linarith) hexp
  have hDnot : ¬ D.explored x 0 := D.not_explored_zero hp hx
  obtain ⟨s, hs0, hst, hpos⟩ := D.exists_pos_eq_of_explored_diff hx hDnot hDexp
  have hlip := D.lipschitz_pos hs0 le_rfl
  rw [hpos, D.pos_zero, sub_zero, sub_zero, abs_of_nonneg hs0] at hlip
  dsimp only [ε] at hst
  linarith

/-- No coordinate `x` with `|x| ≥ 1` is explored at time `t = 0`. -/
lemma SearchAlgorithm.not_explored_zero {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) {x : ℝ}
    (hx : 1 ≤ |x|) :
    ¬ A.explored x 0 := by
  intro hexp
  have := A.abs_le_of_explored hp le_rfl hx hexp
  linarith

/-- Continuity of `s ↦ |A.pos s - x|` on `[t₁, t₂]` (for `0 ≤ t₁`). -/
private lemma SearchAlgorithm.continuousOn_abs_pos_sub {p : ℕ} (A : SearchAlgorithm p)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (x : ℝ) :
    ContinuousOn (fun s ↦ |A.pos s - x|) (Set.Icc t₁ t₂) := by
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  refine ⟨ε, hε, fun s' hs' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlip := A.lipschitz_pos s' s (le_trans ht₁ hs'.1) (le_trans ht₁ hs.1)
  have htri : |(|A.pos s' - x| - |A.pos s - x|)| ≤ |A.pos s' - A.pos s| := by
    have h := abs_abs_sub_abs_le_abs_sub (A.pos s' - x) (A.pos s - x)
    rwa [show A.pos s' - x - (A.pos s - x) = A.pos s' - A.pos s by ring] at h
  linarith

/-- **Locality of exploration**: if `x` is not explored at `t₁ ≥ 0` but is explored by
`t₂ ≥ t₁`, then the searcher must occupy coordinate `x` at some time `s ∈ [t₁, t₂]`. -/
lemma SearchAlgorithm.exists_pos_eq_of_explored_diff {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p)
    {x t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht12 : t₁ ≤ t₂)
    (hnot : ¬ A.explored x t₁) (hexp : A.explored x t₂) :
    ∃ s ∈ Set.Icc t₁ t₂, A.pos s = x := by
  have hx1 : 1 ≤ |x| := by
    by_contra hlt
    exact hnot (A.explored_unit x t₁ (not_le.mp hlt))
  have hclose : ∀ δ : ℝ, 0 < δ → ∃ s ∈ Set.Icc t₁ t₂, |A.pos s - x| ≤ 2 * δ := by
    intro δ hδ
    set T : ℝ := t₂ + δ + 1
    have hT : 0 < T := by dsimp only [T]; linarith
    obtain ⟨D, hposD, hup, hdn⟩ := A.approximable T δ hT hδ
    have hDexp : D.explored x (t₂ + δ) :=
      hup t₂ x (by linarith) (by dsimp only [T]; linarith) hexp
    set t₁' : ℝ := max 0 (t₁ - δ)
    have ht₁'_nn : 0 ≤ t₁' := le_max_left _ _
    have hDnot' : ¬ D.explored x t₁' := by
      by_cases h0 : t₁ - δ ≤ 0
      · have heq : t₁' = 0 := max_eq_left h0
        rw [heq]
        exact D.not_explored_zero hp hx1
      · have hδ_le : δ ≤ t₁ := by linarith [not_le.mp h0]
        have heq : t₁' = t₁ - δ := max_eq_right (not_le.mp h0).le
        rw [heq]
        exact fun h ↦ hnot (hdn t₁ x hδ_le (by dsimp only [T]; linarith) h)
    obtain ⟨s', hs'1, hs'2, hDpos⟩ :=
      D.exists_pos_eq_of_explored_diff hx1 hDnot' hDexp
    set s : ℝ := min t₂ (max t₁ s')
    have hs_mem : s ∈ Set.Icc t₁ t₂ := by
      dsimp only [s]
      exact ⟨le_min ht12 (le_max_left _ _), min_le_left _ _⟩
    have hs_T : s ≤ T := by dsimp only [T]; linarith [hs_mem.2]
    have hss' : |s - s'| ≤ δ := by
      have ht₁_sub : t₁ - δ ≤ s' := le_trans (le_max_right 0 (t₁ - δ)) hs'1
      rw [abs_le]
      dsimp only [s]
      by_cases h1 : s' < t₁
      · rw [max_eq_left h1.le, min_eq_right ht12]
        constructor <;> linarith
      · rw [max_eq_right (not_lt.mp h1)]
        by_cases h2 : s' ≤ t₂
        · rw [min_eq_right h2]; constructor <;> linarith
        · rw [min_eq_left (not_le.mp h2).le]; constructor <;> linarith
    have hDlip : |D.pos s - D.pos s'| ≤ |s - s'| :=
      D.lipschitz_pos (le_trans ht₁ hs_mem.1) (le_trans ht₁'_nn hs'1)
    have hAD : |D.pos s - A.pos s| ≤ δ := hposD s (le_trans ht₁ hs_mem.1) hs_T
    refine ⟨s, hs_mem, ?_⟩
    have htri : |A.pos s - x| ≤ |D.pos s - A.pos s| + |D.pos s - D.pos s'| := by
      rw [← hDpos]
      have hEq : A.pos s - D.pos s' = -(D.pos s - A.pos s) + (D.pos s - D.pos s') := by ring
      rw [hEq]
      calc
        |-(D.pos s - A.pos s) + (D.pos s - D.pos s')|
            ≤ |-(D.pos s - A.pos s)| + |D.pos s - D.pos s'| := abs_add_le _ _
        _ = |D.pos s - A.pos s| + |D.pos s - D.pos s'| := by rw [abs_neg]
    linarith
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ht12)
      (A.continuousOn_abs_pos_sub ht₁ x)
  refine ⟨s₀, hs₀_mem, ?_⟩
  by_contra hne
  have hpos : 0 < |A.pos s₀ - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨s, hs_mem, hs_close⟩ := hclose (|A.pos s₀ - x| / 3) (by linarith)
  have hle : |A.pos s₀ - x| ≤ |A.pos s - x| := hs₀_min hs_mem
  linarith

/-! ### Central Island `I^σ_A(t)` -/

/-- The set of radii `r > 0` whose closed segment `[0, r]` in direction `(-1)^σ` is completely
explored by `A` at time `t` (`main.tex:567`). -/
def centralIslandSet {p : ℕ} (A : SearchAlgorithm p) (σ : ℕ) (t : ℝ) : Set ℝ :=
  {r : ℝ | 0 < r ∧ ∀ x' : ℝ, 0 ≤ x' → x' ≤ r → A.explored ((-1 : ℝ) ^ σ * x') t}

/-- Magnitude `|I^σ_A(t)|` of the central island endpoint in direction `(-1)^σ` at time `t`. -/
noncomputable def centralIslandRadius {p : ℕ} (A : SearchAlgorithm p) (σ : ℕ) (t : ℝ) : ℝ :=
  sSup (centralIslandSet A σ t)

/-- Signed central island endpoint `I^σ_A(t) = (-1)^σ |I^σ_A(t)|` (`main.tex:567`). -/
noncomputable def centralIslandEndpoint {p : ℕ} (A : SearchAlgorithm p) (σ : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ σ * centralIslandRadius A σ t

/-- `centralIslandSet A σ t` is nonempty (contains every `r ∈ (0, 1)`). -/
lemma centralIslandSet_nonempty {p : ℕ} (A : SearchAlgorithm p) (σ : ℕ) (t : ℝ) :
    (centralIslandSet A σ t).Nonempty := by
  refine ⟨1 / 2, by norm_num, fun x' hx0 hx1 ↦ A.explored_unit _ t ?_⟩
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hx0]
  linarith

/-- For `t ≥ 0`, every radius in `centralIslandSet A σ t` is bounded above by `max 1 t`. -/
lemma centralIslandSet_bddAbove {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) (σ : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    BddAbove (centralIslandSet A σ t) := by
  refine ⟨max 1 t, fun r hr ↦ ?_⟩
  by_cases hr1 : r ≤ 1
  · exact le_trans hr1 (le_max_left 1 t)
  · have hge : 1 ≤ r := (not_le.mp hr1).le
    have hexp : A.explored ((-1 : ℝ) ^ σ * r) t := hr.2 r (by linarith) le_rfl
    have habs : |(-1 : ℝ) ^ σ * r| = r := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hr.1]
    have hle : |(-1 : ℝ) ^ σ * r| ≤ t := A.abs_le_of_explored hp ht (by rwa [habs]) hexp
    rw [habs] at hle
    exact le_trans hle (le_max_right 1 t)

/-- `1 ≤ centralIslandRadius A σ t` for all `t ≥ 0`. -/
lemma one_le_centralIslandRadius {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) (σ : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    1 ≤ centralIslandRadius A σ t := by
  by_contra hlt
  push Not at hlt
  set r : ℝ := (centralIslandRadius A σ t + 1) / 2
  have hr_mem : r ∈ centralIslandSet A σ t := by
    have hpos : 0 < centralIslandRadius A σ t := by
      have h12 : (1 / 2 : ℝ) ∈ centralIslandSet A σ t := by
        refine ⟨by norm_num, fun x' hx0 hx1 ↦ A.explored_unit _ t ?_⟩
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hx0]
        linarith
      have hle : (1 / 2 : ℝ) ≤ centralIslandRadius A σ t :=
        le_csSup (centralIslandSet_bddAbove hp A σ ht) h12
      linarith
    refine ⟨by dsimp only [r]; linarith, fun x' hx0 hx1 ↦ A.explored_unit _ t ?_⟩
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hx0]
    dsimp only [r] at hx1
    linarith
  have hle : r ≤ centralIslandRadius A σ t := le_csSup (centralIslandSet_bddAbove hp A σ ht) hr_mem
  dsimp only [r] at hle
  linarith

/-- `centralIslandRadius A σ t ≤ max 1 t` for all `t ≥ 0`. -/
lemma centralIslandRadius_le_max {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) (σ : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    centralIslandRadius A σ t ≤ max 1 t := by
  refine csSup_le (centralIslandSet_nonempty A σ t) fun r hr ↦ ?_
  by_cases hr1 : r ≤ 1
  · exact le_trans hr1 (le_max_left 1 t)
  · have hge : 1 ≤ r := (not_le.mp hr1).le
    have hexp : A.explored ((-1 : ℝ) ^ σ * r) t := hr.2 r (by linarith) le_rfl
    have habs : |(-1 : ℝ) ^ σ * r| = r := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hr.1]
    have hle : |(-1 : ℝ) ^ σ * r| ≤ t := A.abs_le_of_explored hp ht (by rwa [habs]) hexp
    rw [habs] at hle
    exact le_trans hle (le_max_right 1 t)

/-- Parity invariance: `centralIslandRadius A (σ + 2) t = centralIslandRadius A σ t`. -/
@[simp]
lemma centralIslandRadius_add_two {p : ℕ} (A : SearchAlgorithm p) (σ : ℕ) (t : ℝ) :
    centralIslandRadius A (σ + 2) t = centralIslandRadius A σ t := by
  unfold centralIslandRadius centralIslandSet
  congr 1
  ext r
  have hpow : (-1 : ℝ) ^ (σ + 2) = (-1 : ℝ) ^ σ := by rw [pow_add]; norm_num
  simp [hpow]

/-- Monotonicity of `centralIslandRadius` in time `t`. -/
lemma centralIslandRadius_mono {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) (σ : ℕ) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) :
    centralIslandRadius A σ t₁ ≤ centralIslandRadius A σ t₂ := by
  refine csSup_le_csSup (centralIslandSet_bddAbove hp A σ (le_trans ht₁ ht12))
    (centralIslandSet_nonempty A σ t₁) ?_
  intro r hr
  exact ⟨hr.1, fun x' hx0 hxr ↦ A.explored_mono _ t₁ t₂ ht₁ ht12 (hr.2 x' hx0 hxr)⟩

/-- Every `x' ∈ [0, centralIslandRadius A σ t)` is explored in direction `(-1)^σ` by time `t`. -/
lemma explored_of_lt_centralIslandRadius {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) (σ : ℕ)
    {t x' : ℝ} (ht : 0 ≤ t) (hx0 : 0 ≤ x') (hxlt : x' < centralIslandRadius A σ t) :
    A.explored ((-1 : ℝ) ^ σ * x') t := by
  obtain ⟨r, hr_mem, hxr⟩ :=
    (lt_csSup_iff (centralIslandSet_bddAbove hp A σ ht) (centralIslandSet_nonempty A σ t)).mp hxlt
  exact hr_mem.2 x' hx0 hxr.le

/-- For every `δ > 0`, there is an unexplored point in `[centralIslandRadius A σ t,
centralIslandRadius A σ t + δ]` in direction `(-1)^σ` at time `t`. -/
lemma exists_not_explored_of_gt_centralIslandRadius {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p)
    (σ : ℕ) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    ∃ x' : ℝ, centralIslandRadius A σ t ≤ x' ∧ x' ≤ centralIslandRadius A σ t + δ ∧
      ¬ A.explored ((-1 : ℝ) ^ σ * x') t := by
  set R := centralIslandRadius A σ t
  have hR1 : 1 ≤ R := one_le_centralIslandRadius hp A σ ht
  have hnot_mem : R + δ ∉ centralIslandSet A σ t := by
    intro hmem
    have hle : R + δ ≤ R := le_csSup (centralIslandSet_bddAbove hp A σ ht) hmem
    linarith
  unfold centralIslandSet at hnot_mem
  simp only [Set.mem_ofPred_eq, not_and, not_forall] at hnot_mem
  obtain ⟨x', hx0, hxr, hnot⟩ := hnot_mem (by linarith)
  have hx_ge : R ≤ x' := by
    by_contra hlt
    exact hnot (explored_of_lt_centralIslandRadius hp A σ ht hx0 (not_le.mp hlt))
  exact ⟨x', hx_ge, hxr, hnot⟩

/-- Reflection swaps the two sides of the central island. -/
lemma centralIslandRadius_reflect {p : ℕ} (A : SearchAlgorithm p) (σ : ℕ) (t : ℝ) :
    centralIslandRadius A.reflect σ t = centralIslandRadius A (σ + 1) t := by
  unfold centralIslandRadius centralIslandSet
  congr 1
  ext r
  constructor <;> rintro ⟨hr, h⟩ <;> refine ⟨hr, fun x' hx0 hxr ↦ ?_⟩
  · have hEq : (-1 : ℝ) ^ (σ + 1) * x' = -((-1 : ℝ) ^ σ * x') := by rw [pow_succ]; ring
    rw [hEq]
    exact (A.reflect_explored _ t).mp (h x' hx0 hxr)
  · rw [A.reflect_explored]
    have hEq : -((-1 : ℝ) ^ σ * x') = (-1 : ℝ) ^ (σ + 1) * x' := by rw [pow_succ]; ring
    rw [hEq]
    exact h x' hx0 hxr

/-- Under finite competitive ratio `CR_A ≤ c`, the central island reaches distance `M` by time
`c * M + 1`. -/
lemma centralIslandRadius_ge_of_cr {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) {c : ℝ}
    (hc : 0 ≤ c) (hcr : competitiveRatio A ≤ ENNReal.ofReal c) (σ : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    M ≤ centralIslandRadius A σ (c * M + 1) := by
  have ht : 0 ≤ c * M + 1 := by nlinarith
  refine le_csSup (centralIslandSet_bddAbove hp A σ ht) ?_
  refine ⟨by linarith, fun x' hx0 hxr ↦ ?_⟩
  by_cases hx1 : x' < 1
  · refine A.explored_unit _ _ ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hx0]
    exact hx1
  · have hx_ge1 : 1 ≤ |(-1 : ℝ) ^ σ * x'| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hx0]
      exact not_lt.mp hx1
    by_contra hnot
    have hle := le_mul_abs_of_not_explored A hc hcr hx_ge1 hnot
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hx0] at hle
    nlinarith

/-- If the central island grows strictly in direction `(-1)^σ` between `t₁` and `t₂`, then `A`
must visit the old boundary `(-1)^σ * R^σ_A(t₁)` at some time `s ∈ [t₁, t₂]`. -/
lemma exists_pos_eq_of_centralIslandRadius_lt {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) (σ : ℕ)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht12 : t₁ ≤ t₂)
    (hlt : centralIslandRadius A σ t₁ < centralIslandRadius A σ t₂) :
    ∃ s ∈ Set.Icc t₁ t₂, A.pos s = (-1 : ℝ) ^ σ * centralIslandRadius A σ t₁ := by
  set R₁ := centralIslandRadius A σ t₁
  set R₂ := centralIslandRadius A σ t₂
  set x₀ : ℝ := (-1 : ℝ) ^ σ * R₁
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ht12)
      (A.continuousOn_abs_pos_sub ht₁ x₀)
  refine ⟨s₀, hs₀_mem, ?_⟩
  by_contra hne
  have hpos : 0 < |A.pos s₀ - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set δ : ℝ := min (|A.pos s₀ - x₀| / 2) ((R₂ - R₁) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨x', hx_ge, hx_le, hnot⟩ := exists_not_explored_of_gt_centralIslandRadius hp A σ ht₁ hδ
  have hx_lt_R2 : x' < R₂ := by
    have : δ ≤ (R₂ - R₁) / 2 := min_le_right _ _
    linarith
  have hx0' : 0 ≤ x' := le_trans (by linarith [one_le_centralIslandRadius hp A σ ht₁]) hx_ge
  have hexp : A.explored ((-1 : ℝ) ^ σ * x') t₂ :=
    explored_of_lt_centralIslandRadius hp A σ (le_trans ht₁ ht12) hx0' hx_lt_R2
  obtain ⟨s, hs_mem, hpos_s⟩ :=
    A.exists_pos_eq_of_explored_diff hp ht₁ ht12 hnot hexp
  have hdist : |A.pos s - x₀| ≤ δ := by
    rw [hpos_s]
    dsimp only [x₀]
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sub_nonneg.mpr hx_ge)]
    linarith
  have hle : |A.pos s₀ - x₀| ≤ |A.pos s - x₀| := hs₀_min hs_mem
  have hδ_le : δ ≤ |A.pos s₀ - x₀| / 2 := min_le_left _ _
  linarith

/-- If `(-1)^σ * A.pos s < centralIslandRadius A σ t₁` for all `s ∈ [t₁, t₂]`, then the central
island cannot grow in direction `(-1)^σ` during `[t₁, t₂]`. -/
lemma centralIslandRadius_eq_of_pos_lt {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) (σ : ℕ)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht12 : t₁ ≤ t₂)
    (hstay : ∀ s ∈ Set.Icc t₁ t₂, (-1 : ℝ) ^ σ * A.pos s < centralIslandRadius A σ t₁) :
    centralIslandRadius A σ t₂ = centralIslandRadius A σ t₁ := by
  refine le_antisymm ?_ (centralIslandRadius_mono hp A σ ht₁ ht12)
  by_contra hgt
  obtain ⟨s, hs_mem, hpos_s⟩ :=
    exists_pos_eq_of_centralIslandRadius_lt hp A σ ht₁ ht12 (not_le.mp hgt)
  have hlt := hstay s hs_mem
  have hsq : (-1 : ℝ) ^ σ * (-1 : ℝ) ^ σ = 1 := by rw [← mul_pow]; norm_num
  rw [hpos_s, ← mul_assoc, hsq, one_mul] at hlt
  exact lt_irrefl _ hlt

/-! ### Period Extraction `X(A)` -/

/-- First time at which the central island expands beyond `(-1, 1)` on either side. -/
noncomputable def firstGrowthTime {p : ℕ} (A : SearchAlgorithm p) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ (1 < centralIslandRadius A 0 t ∨ 1 < centralIslandRadius A 1 t)}

/-- Normalize `A` by reflecting if side `-1` expands first at `firstGrowthTime A` (leaving
`competitiveRatio` unchanged). -/
noncomputable def normalizeSide {p : ℕ} (A : SearchAlgorithm p) : SearchAlgorithm p := by
  classical
  exact if ∀ ε : ℝ, 0 < ε → 1 < centralIslandRadius A 0 (firstGrowthTime A + ε) then A
  else A.reflect

/-- `normalizeSide A` preserves the competitive ratio of `A`. -/
lemma normalizeSide_competitiveRatio {p : ℕ} (A : SearchAlgorithm p) :
    competitiveRatio (normalizeSide A) = competitiveRatio A := by
  unfold normalizeSide
  split_ifs
  · rfl
  · exact A.reflect_competitiveRatio

/-- Recursive state `(t_i, r_i, r_{i+1})` for the period-extraction map `X(B)` (`main.tex:574-580`).
Here `r_0 = 1`, `r_1 = 1`, and `r_{i+2} = |x_i|` for `i ≥ 0`. -/
noncomputable def periodState {p : ℕ} (B : SearchAlgorithm p) : ℕ → ℝ × ℝ × ℝ
  | 0 => (firstGrowthTime B, 1, 1)
  | i + 1 =>
    let st := periodState B i
    let ti1 := sSup {t : ℝ | st.1 ≤ t ∧ centralIslandRadius B (i + 1) t = st.2.2}
    (ti1, st.2.2, centralIslandRadius B i ti1)

/-- Start time `t_i` of period `i` in `X(B)`. -/
noncomputable def periodTime {p : ℕ} (B : SearchAlgorithm p) (i : ℕ) : ℝ :=
  (periodState B i).1

/-- Island radius `r_i` (`r_0 = 1`, `r_1 = 1`, `r_{i+2} = |x_i|`) in `X(B)`. -/
noncomputable def periodRadius {p : ℕ} (B : SearchAlgorithm p) (i : ℕ) : ℝ :=
  (periodState B i).2.1

/-- Signed period endpoint `x_i = (-1)^i * r_{i+2}` for `i ≥ 0` in `X(B)`. -/
noncomputable def periodCoord {p : ℕ} (B : SearchAlgorithm p) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * periodRadius B (i + 2)

/-- Helper: second-component shift in `periodState`. -/
private lemma periodState_snd_eq {p : ℕ} (B : SearchAlgorithm p) (i : ℕ) :
    (periodState B i).2.2 = periodRadius B (i + 1) := by
  rfl

/-- `periodRadius B 0 = 1`. -/
@[simp]
lemma periodRadius_zero {p : ℕ} (B : SearchAlgorithm p) : periodRadius B 0 = 1 := by
  rfl

/-- `periodRadius B 1 = 1`. -/
@[simp]
lemma periodRadius_one {p : ℕ} (B : SearchAlgorithm p) : periodRadius B 1 = 1 := by
  rfl

/-- `periodTime B 0 = firstGrowthTime B`. -/
lemma periodTime_zero {p : ℕ} (B : SearchAlgorithm p) : periodTime B 0 = firstGrowthTime B := by
  rfl

/-- Recursive formula for `periodTime B (i + 1)`. -/
lemma periodTime_succ {p : ℕ} (B : SearchAlgorithm p) (i : ℕ) :
    periodTime B (i + 1) =
      sSup {t : ℝ | periodTime B i ≤ t ∧
        centralIslandRadius B (i + 1) t = periodRadius B (i + 1)} := by
  rfl

/-- Recursive formula for `periodRadius B (i + 2)`. -/
lemma periodRadius_add_two {p : ℕ} (B : SearchAlgorithm p) (i : ℕ) :
    periodRadius B (i + 2) = centralIslandRadius B i (periodTime B (i + 1)) := by
  rfl

/-- Reflection preserves `firstGrowthTime`. -/
private lemma firstGrowthTime_reflect {p : ℕ} (A : SearchAlgorithm p) :
    firstGrowthTime A.reflect = firstGrowthTime A := by
  unfold firstGrowthTime
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, centralIslandRadius_reflect, centralIslandRadius_add_two, or_comm]

/-- Normalization invariants at `t_0 = firstGrowthTime (normalizeSide A)`. -/
private lemma normalizeSide_base {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) {c : ℝ}
    (hc : 0 ≤ c) (hcr : competitiveRatio A ≤ ENNReal.ofReal c) :
    let B := normalizeSide A
    let t0 := firstGrowthTime B
    1 ≤ t0 ∧
      (∀ s : ℝ, 0 ≤ s → s < t0 →
        centralIslandRadius B 0 s = 1 ∧ centralIslandRadius B 1 s = 1) ∧
      (∀ ε : ℝ, 0 < ε → 1 < centralIslandRadius B 0 (t0 + ε)) ∧
      B.pos t0 = 1 ∧
      centralIslandRadius B 1 t0 = 1 := by
  -- Establish base properties for `A` at `tA = firstGrowthTime A` first.
  set SA : Set ℝ :=
    {t : ℝ | 0 ≤ t ∧ (1 < centralIslandRadius A 0 t ∨ 1 < centralIslandRadius A 1 t)}
  have hSA_ne : SA.Nonempty := by
    refine ⟨c * 2 + 1, by nlinarith, Or.inl ?_⟩
    have h2 := centralIslandRadius_ge_of_cr hp A hc hcr 0 (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hSA_bdd : BddBelow SA := ⟨1, fun t ht ↦ by
    by_contra hlt
    have hle : max 1 t = 1 := max_eq_left (not_le.mp hlt).le
    have h0 := centralIslandRadius_le_max hp A 0 ht.1
    have h1 := centralIslandRadius_le_max hp A 1 ht.1
    rw [hle] at h0 h1
    rcases ht.2 with h | h <;> linarith⟩
  set tA := firstGrowthTime A
  have htA_ge1 : 1 ≤ tA := le_csInf hSA_ne fun t ht ↦ by
    by_contra hlt
    have hle : max 1 t = 1 := max_eq_left (not_le.mp hlt).le
    have h0 := centralIslandRadius_le_max hp A 0 ht.1
    have h1 := centralIslandRadius_le_max hp A 1 ht.1
    rw [hle] at h0 h1
    rcases ht.2 with h | h <;> linarith
  have hA_before : ∀ s : ℝ, 0 ≤ s → s < tA →
      centralIslandRadius A 0 s = 1 ∧ centralIslandRadius A 1 s = 1 := by
    intro s hs hlt
    have hnot : s ∉ SA := fun hmem ↦ not_lt.mpr (csInf_le hSA_bdd hmem) hlt
    dsimp only [SA] at hnot
    simp only [Set.mem_ofPred_eq, hs, true_and, not_or, not_lt] at hnot
    exact ⟨le_antisymm hnot.1 (one_le_centralIslandRadius hp A 0 hs),
      le_antisymm hnot.2 (one_le_centralIslandRadius hp A 1 hs)⟩
  have hA_either : ∀ ε : ℝ, 0 < ε →
      1 < centralIslandRadius A 0 (tA + ε) ∨ 1 < centralIslandRadius A 1 (tA + ε) := by
    intro ε hε
    obtain ⟨t, ht_mem, ht_lt⟩ := (csInf_lt_iff hSA_bdd hSA_ne).mp (show tA < tA + ε by linarith)
    rcases ht_mem.2 with h0 | h1
    · exact Or.inl (lt_of_lt_of_le h0 (centralIslandRadius_mono hp A 0 ht_mem.1 ht_lt.le))
    · exact Or.inr (lt_of_lt_of_le h1 (centralIslandRadius_mono hp A 1 ht_mem.1 ht_lt.le))
  -- Establish all 5 properties for `B = normalizeSide A`.
  have hB_core :
      let B := normalizeSide A
      let t0 := firstGrowthTime B
      1 ≤ t0 ∧
        (∀ s : ℝ, 0 ≤ s → s < t0 →
          centralIslandRadius B 0 s = 1 ∧ centralIslandRadius B 1 s = 1) ∧
        (∀ ε : ℝ, 0 < ε → 1 < centralIslandRadius B 0 (t0 + ε)) := by
    unfold normalizeSide
    split_ifs with h0
    · exact ⟨htA_ge1, hA_before, h0⟩
    · refine ⟨by rw [firstGrowthTime_reflect]; exact htA_ge1, ?_, ?_⟩
      · intro s hs hlt
        rw [firstGrowthTime_reflect] at hlt
        have hb := hA_before s hs hlt
        rw [centralIslandRadius_reflect, centralIslandRadius_reflect, centralIslandRadius_add_two]
        exact ⟨hb.2, hb.1⟩
      · intro ε hε
        rw [firstGrowthTime_reflect, centralIslandRadius_reflect]
        push Not at h0
        obtain ⟨ε₀, hε₀, hle₀⟩ := h0
        set δ := min ε ε₀
        have hδ : 0 < δ := lt_min hε hε₀
        rcases hA_either δ hδ with h_0 | h_1
        · have hm := centralIslandRadius_mono hp A 0 (by linarith)
            (show tA + δ ≤ tA + ε₀ by linarith [min_le_right ε ε₀])
          linarith
        · exact lt_of_lt_of_le h_1 (centralIslandRadius_mono hp A 1 (by linarith)
            (show tA + δ ≤ tA + ε by linarith [min_le_left ε ε₀]))
  obtain ⟨ht0_ge1, hB_before, hB_after⟩ := hB_core
  set B := normalizeSide A
  set t0 := firstGrowthTime B
  have hB_pos : B.pos t0 = 1 := by
    by_contra hne
    have hpos : 0 < |B.pos t0 - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    set δ := min (1 / 2) (|B.pos t0 - 1| / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    have ht_sub : 0 ≤ t0 - δ := by linarith [min_le_left (1 / 2) (|B.pos t0 - 1| / 2)]
    have hR_sub : centralIslandRadius B 0 (t0 - δ) = 1 :=
      (hB_before (t0 - δ) ht_sub (by linarith)).1
    have hR_add : 1 < centralIslandRadius B 0 (t0 + δ) := hB_after δ hδ
    obtain ⟨s, hs_mem, hpos_s⟩ :=
      exists_pos_eq_of_centralIslandRadius_lt hp B 0 ht_sub (by linarith) (hR_sub.symm ▸ hR_add)
    rw [hR_sub, pow_zero, one_mul] at hpos_s
    have hlip := B.lipschitz_pos t0 s (by linarith) (le_trans ht_sub hs_mem.1)
    rw [hpos_s] at hlip
    have hdist : |t0 - s| ≤ δ := by
      rw [abs_le]; constructor <;> linarith [hs_mem.1, hs_mem.2]
    have hδ_le : δ ≤ |B.pos t0 - 1| / 2 := min_le_right _ _
    linarith
  have hB_R1 : centralIslandRadius B 1 t0 = 1 := by
    set t_pre := t0 - 1 / 2
    have ht_pre : 0 ≤ t_pre := by dsimp only [t_pre]; linarith
    have hR_pre : centralIslandRadius B 1 t_pre = 1 :=
      (hB_before t_pre ht_pre (by dsimp only [t_pre]; linarith)).2
    have hstay : ∀ s ∈ Set.Icc t_pre t0,
        (-1 : ℝ) ^ 1 * B.pos s < centralIslandRadius B 1 t_pre := by
      intro s hs
      rw [hR_pre, pow_one, neg_one_mul]
      have hlip := B.lipschitz_pos s t0 (le_trans ht_pre hs.1) (by linarith)
      rw [hB_pos, abs_le, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hlip
      dsimp only [t_pre] at hs
      linarith [hs.1]
    rw [centralIslandRadius_eq_of_pos_lt hp B 1 ht_pre (by dsimp only [t_pre]; linarith) hstay,
      hR_pre]
  exact ⟨ht0_ge1, hB_before, hB_after, hB_pos, hB_R1⟩

/-- Complete invariant package for the period extraction `X(normalizeSide A)` under finite
competitive ratio `CR_A ≤ c`. -/
theorem period_invariants {p : ℕ} (hp : 0 < p) (A : SearchAlgorithm p) {c : ℝ}
    (hc : 0 ≤ c) (hcr : competitiveRatio A ≤ ENNReal.ofReal c) :
    let B := normalizeSide A
    competitiveRatio B = competitiveRatio A ∧
    (∀ i : ℕ,
      1 ≤ periodTime B i ∧
      1 ≤ periodRadius B i ∧
      periodRadius B i < periodRadius B (i + 2) ∧
      periodTime B i + periodRadius B i + periodRadius B (i + 1) ≤ periodTime B (i + 1) ∧
      B.pos (periodTime B i) = (-1 : ℝ) ^ i * periodRadius B i ∧
      centralIslandRadius B (i + 1) (periodTime B i) = periodRadius B (i + 1) ∧
      (∀ s : ℝ, 0 ≤ s → s < periodTime B i → centralIslandRadius B i s ≤ periodRadius B i) ∧
      (∀ ε : ℝ, 0 < ε → periodRadius B i < centralIslandRadius B i (periodTime B i + ε)) ∧
      periodTime B i ≤ c * periodRadius B i) := by
  set B := normalizeSide A
  have hcrB_eq : competitiveRatio B = competitiveRatio A := normalizeSide_competitiveRatio A
  have hcrB : competitiveRatio B ≤ ENNReal.ofReal c := hcrB_eq ▸ hcr
  refine ⟨hcrB_eq, ?_⟩
  -- Core inductive invariant at step `i`.
  have hcore : ∀ i : ℕ,
      1 ≤ periodTime B i ∧
      1 ≤ periodRadius B i ∧
      1 ≤ periodRadius B (i + 1) ∧
      B.pos (periodTime B i) = (-1 : ℝ) ^ i * periodRadius B i ∧
      centralIslandRadius B (i + 1) (periodTime B i) = periodRadius B (i + 1) ∧
      (∀ s : ℝ, 0 ≤ s → s < periodTime B i → centralIslandRadius B i s ≤ periodRadius B i) ∧
      (∀ ε : ℝ, 0 < ε → periodRadius B i < centralIslandRadius B i (periodTime B i + ε)) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨ht0, hbef, haft, hpos0, hR1⟩ := normalizeSide_base hp A hc hcr
      refine ⟨ht0, le_rfl, le_rfl, ?_, hR1, ?_, haft⟩
      · rw [periodTime_zero, periodRadius_zero, pow_zero, one_mul]; exact hpos0
      · intro s hs hlt
        rw [periodRadius_zero]
        exact (hbef s hs hlt).1.le
    | succ i ih =>
      obtain ⟨hti, hri, hri1, hposi, hRi1, hbef_i, haft_i⟩ := ih
      set ti := periodTime B i
      set ri := periodRadius B i
      set ri1 := periodRadius B (i + 1)
      set S : Set ℝ := {t : ℝ | ti ≤ t ∧ centralIslandRadius B (i + 1) t = ri1}
      have hS_ne : S.Nonempty := ⟨ti, le_rfl, hRi1⟩
      have hS_bdd : BddAbove S := by
        refine ⟨c * (ri1 + 1) + 1, fun t ht ↦ ?_⟩
        by_contra hgt
        have hM := centralIslandRadius_ge_of_cr hp B hc hcrB (i + 1) (by linarith : 1 ≤ ri1 + 1)
        have hm := centralIslandRadius_mono hp B (i + 1) (by nlinarith) (not_le.mp hgt).le
        rw [ht.2] at hm
        linarith
      set ti1 := periodTime B (i + 1)
      have hti1_def : ti1 = sSup S := periodTime_succ B i
      -- Show `ti + ri + ri1 ≤ ti1`.
      have hgap : ti + ri + ri1 ≤ ti1 := by
        by_contra hlt
        push Not at hlt
        set s_mid := (ti1 + (ti + ri + ri1)) / 2
        have hs_ge_ti : ti ≤ s_mid := by
          have hti_le : ti ≤ ti1 := hti1_def ▸ le_csSup hS_bdd ⟨le_rfl, hRi1⟩
          dsimp only [s_mid]; linarith
        have hs_lt_end : s_mid < ti + ri + ri1 := by dsimp only [s_mid]; linarith
        have hstay : ∀ s ∈ Set.Icc ti s_mid,
            (-1 : ℝ) ^ (i + 1) * B.pos s < centralIslandRadius B (i + 1) ti := by
          intro s hs
          rw [hRi1]
          have hlip := B.lipschitz_pos s ti (by linarith [hs.1]) (by linarith)
          rw [hposi, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hlip
          have hsign : (-1 : ℝ) ^ (i + 1) * ((-1 : ℝ) ^ i * ri) = -ri := by
            rw [pow_succ]
            have hsq : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
            linear_combination -ri * hsq
          have hdiff :
              (-1 : ℝ) ^ (i + 1) * B.pos s + ri =
                (-1 : ℝ) ^ (i + 1) * (B.pos s - (-1 : ℝ) ^ i * ri) := by
            linear_combination hsign
          have hle_abs : (-1 : ℝ) ^ (i + 1) * (B.pos s - (-1 : ℝ) ^ i * ri) ≤
              |B.pos s - (-1 : ℝ) ^ i * ri| := by
            calc
              (-1 : ℝ) ^ (i + 1) * (B.pos s - (-1 : ℝ) ^ i * ri)
                  ≤ |(-1 : ℝ) ^ (i + 1) * (B.pos s - (-1 : ℝ) ^ i * ri)| := le_abs_self _
              _ = |B.pos s - (-1 : ℝ) ^ i * ri| := by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          linarith [hs.2]
        have hEq := centralIslandRadius_eq_of_pos_lt hp B (i + 1) (by linarith) hs_ge_ti hstay
        have hmem : s_mid ∈ S := ⟨hs_ge_ti, hEq.trans hRi1⟩
        have hle : s_mid ≤ ti1 := hti1_def ▸ le_csSup hS_bdd hmem
        dsimp only [s_mid] at hle
        linarith
      have hti1_ge1 : 1 ≤ ti1 := by linarith
      have hti_lt : ti < ti1 := by linarith
      have hbef_i1 : ∀ s : ℝ, 0 ≤ s → s < ti1 → centralIslandRadius B (i + 1) s ≤ ri1 := by
        intro s hs hlt
        obtain ⟨t, ht_mem, hst⟩ := (lt_csSup_iff hS_bdd hS_ne).mp (hti1_def ▸ hlt)
        exact (centralIslandRadius_mono hp B (i + 1) hs hst.le).trans ht_mem.2.le
      have haft_i1 : ∀ ε : ℝ, 0 < ε → ri1 < centralIslandRadius B (i + 1) (ti1 + ε) := by
        intro ε hε
        have hnot : ti1 + ε ∉ S := fun hmem ↦ by
          have hle : ti1 + ε ≤ ti1 := hti1_def ▸ le_csSup hS_bdd hmem
          linarith
        dsimp only [S] at hnot
        simp only [Set.mem_ofPred_eq, not_and] at hnot
        have hne : centralIslandRadius B (i + 1) (ti1 + ε) ≠ ri1 := hnot (by linarith)
        have hge : ri1 ≤ centralIslandRadius B (i + 1) (ti1 + ε) :=
          hRi1 ▸ centralIslandRadius_mono hp B (i + 1) (by linarith) (by linarith)
        exact lt_of_le_of_ne hge hne.symm
      have hpos_i1 : B.pos ti1 = (-1 : ℝ) ^ (i + 1) * ri1 := by
        by_contra hne
        have hpos : 0 < |B.pos ti1 - (-1 : ℝ) ^ (i + 1) * ri1| := abs_pos.mpr (sub_ne_zero.mpr hne)
        set δ := min ((ti1 - ti) / 2) (|B.pos ti1 - (-1 : ℝ) ^ (i + 1) * ri1| / 2)
        have hδ : 0 < δ := lt_min (by linarith) (by linarith)
        have hts_ge : ti ≤ ti1 - δ := by
          linarith [min_le_left ((ti1 - ti) / 2) (|B.pos ti1 - (-1 : ℝ) ^ (i + 1) * ri1| / 2)]
        have hR_sub : centralIslandRadius B (i + 1) (ti1 - δ) = ri1 := by
          refine le_antisymm (hbef_i1 (ti1 - δ) (by linarith) (by linarith)) ?_
          exact hRi1 ▸ centralIslandRadius_mono hp B (i + 1) (by linarith) hts_ge
        have hR_add : ri1 < centralIslandRadius B (i + 1) (ti1 + δ) := haft_i1 δ hδ
        obtain ⟨s, hs_mem, hpos_s⟩ :=
          exists_pos_eq_of_centralIslandRadius_lt hp B (i + 1) (by linarith) (by linarith)
            (hR_sub.symm ▸ hR_add)
        rw [hR_sub] at hpos_s
        have hlip := B.lipschitz_pos ti1 s (by linarith) (by linarith [hs_mem.1])
        rw [hpos_s] at hlip
        have hdist : |ti1 - s| ≤ δ := by
          rw [abs_le]; constructor <;> linarith [hs_mem.1, hs_mem.2]
        have hδ_le : δ ≤ |B.pos ti1 - (-1 : ℝ) ^ (i + 1) * ri1| / 2 := min_le_right _ _
        linarith
      have hri2_ge1 : 1 ≤ periodRadius B (i + 2) := by
        rw [periodRadius_add_two]
        exact one_le_centralIslandRadius hp B i (by linarith)
      have hRi2 : centralIslandRadius B (i + 2) ti1 = periodRadius B (i + 2) := by
        rw [centralIslandRadius_add_two, periodRadius_add_two]
      exact ⟨hti1_ge1, hri1, hri2_ge1, hpos_i1, hRi2, hbef_i1, haft_i1⟩
  -- Deduce the full list of 9 invariants for every `i`.
  intro i
  obtain ⟨hti, hri, hri1, hposi, hRi1, hbef, haft⟩ := hcore i
  obtain ⟨hti1, _, hri2, hposi1, _, hbef1, haft1⟩ := hcore (i + 1)
  have hgap :
      periodTime B i + periodRadius B i + periodRadius B (i + 1) ≤ periodTime B (i + 1) := by
    by_contra hlt
    push Not at hlt
    have hlip := B.lipschitz_pos (periodTime B i) (periodTime B (i + 1))
      (by linarith) (by linarith)
    rw [hposi, hposi1] at hlip
    have hdiff : (-1 : ℝ) ^ i * periodRadius B i - (-1 : ℝ) ^ (i + 1) * periodRadius B (i + 1) =
        (-1 : ℝ) ^ i * (periodRadius B i + periodRadius B (i + 1)) := by
      rw [pow_succ]; ring
    rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by linarith)] at hlip
    have hti_le : periodTime B i ≤ periodTime B (i + 1) := by
      have hS_bdd : BddAbove
          {t : ℝ | periodTime B i ≤ t ∧
            centralIslandRadius B (i + 1) t = periodRadius B (i + 1)} := by
        refine ⟨c * (periodRadius B (i + 1) + 1) + 1, fun t ht ↦ ?_⟩
        by_contra hgt
        have hM := centralIslandRadius_ge_of_cr hp B hc hcrB (i + 1)
          (by linarith : 1 ≤ periodRadius B (i + 1) + 1)
        have hm := centralIslandRadius_mono hp B (i + 1) (by nlinarith) (not_le.mp hgt).le
        rw [ht.2] at hm
        linarith
      rw [periodTime_succ]
      exact le_csSup hS_bdd ⟨le_rfl, hRi1⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hti_le)] at hlip
    linarith
  have hstrict : periodRadius B i < periodRadius B (i + 2) := by
    set δ := (periodTime B (i + 1) - periodTime B i) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have h1 := haft δ hδ
    have h2 := centralIslandRadius_mono hp B i (by linarith)
      (show periodTime B i + δ ≤ periodTime B (i + 1) by dsimp only [δ]; linarith)
    rw [periodRadius_add_two]
    linarith
  have hcr1 : periodTime B i ≤ c * periodRadius B i := by
    by_contra hgt
    push Not at hgt
    set ε := min (1 / 2) ((periodTime B i - c * periodRadius B i) / (2 * (c + 1)))
    have hε : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht_sub : 0 ≤ periodTime B i - ε := by
      linarith [min_le_left (1 / 2) ((periodTime B i - c * periodRadius B i) / (2 * (c + 1)))]
    have hR_le : centralIslandRadius B i (periodTime B i - ε) ≤ periodRadius B i :=
      hbef (periodTime B i - ε) ht_sub (by linarith)
    obtain ⟨x', hx_ge, hx_le, hnot⟩ :=
      exists_not_explored_of_gt_centralIslandRadius hp B i ht_sub hε
    have hx_ge1 : 1 ≤ |(-1 : ℝ) ^ i * x'| := by
      have h1 := one_le_centralIslandRadius hp B i ht_sub
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by linarith)]
      linarith
    have hle := le_mul_abs_of_not_explored B hc hcrB hx_ge1 hnot
    have h1 := one_le_centralIslandRadius hp B i ht_sub
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by linarith)] at hle
    have hcx : c * x' ≤ c * (periodRadius B i + ε) :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    have hε_le : ε ≤ (periodTime B i - c * periodRadius B i) / (2 * (c + 1)) := min_le_right _ _
    have hmul : (c + 1) * ε ≤ (periodTime B i - c * periodRadius B i) / 2 := by
      have := (le_div_iff₀ (show (0 : ℝ) < 2 * (c + 1) by linarith)).mp hε_le
      linarith
    linarith
  exact ⟨hti, hri, hstrict, hgap, hposi, hRi1, hbef, haft, hcr1⟩

end Papers.arxiv_2502_07000
