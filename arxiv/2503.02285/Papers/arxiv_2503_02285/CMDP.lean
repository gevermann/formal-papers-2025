module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Garde, Jaya Prakash Champati, Arpan
   Chattopadhyay, "Minimizing Age of Detection for a Markov Source over a Lossy Channel",
   arXiv:2503.02285 (v1), https://arxiv.org/abs/2503.02285. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02285.Defs

/-!
# Countable-State CMDP Lagrangian Duality and Monotonicity (`arXiv:2503.02285v1`)

Lagrangian relaxation theory for the infinite-horizon constrained Age of Detection Markov Decision
Process (Section II-B Eq. (6) and Section II-C Eqs. (7)–(8) of `arXiv:2503.02285v1`) over
history-dependent policies `MDP.HistoryPolicy (AoDState X) Bool` on the countable state space
`AoDState X`:

1. **Infinite-horizon `liminf`/`limsup` averages and dual objective (Eqs. (6)–(8))**:
   `liminfExpectedStageCost`, `limsupExpectedStageCost`, `liminfExpectedAoD`,
   `limsupExpectedUsage`, `liminfExpectedLagrangian`, and `aodDualObj`.
2. **CMDP weak duality, complementary slackness, and strong duality sufficiency
   (`main.tex:217-222`)**: `aodCMDP_weak_duality`, `aodCMDP_optimal_of_lagrangian_eq`, and
   `aodCMDP_optimal_of_lagrangian_eq_pos`.
3. **Antitonicity of optimal Lagrangian sampling frequency in `λ` (`main.tex:222`)**:
   `aodCMDP_usage_antitone_of_lagrangian_optimal` and `exists_convex_combination_usage_eq`.
4. **Consequence of the `j ≠ i` restriction in Eq. (5) for `τ₁ = 0` initial states**:
   `neverSamplePolicy` preserves `τ₁ = 0` a.s. at every epoch `t` when starting from `s₀.1 = 0`,
   achieving zero `avgExpectedAoD` and zero `avgExpectedUsage` for every `ν ≥ 0`.

## Main declarations

- `Papers.arxiv_2503_02285.liminfExpectedStageCost`,
  `Papers.arxiv_2503_02285.limsupExpectedStageCost`,
  `Papers.arxiv_2503_02285.liminfExpectedAoD`,
  `Papers.arxiv_2503_02285.limsupExpectedUsage`,
  `Papers.arxiv_2503_02285.liminfExpectedLagrangian`,
  `Papers.arxiv_2503_02285.aodDualObj`.
- `Papers.arxiv_2503_02285.aodCMDP_weak_duality`,
  `Papers.arxiv_2503_02285.aodCMDP_optimal_of_lagrangian_eq`,
  `Papers.arxiv_2503_02285.aodCMDP_optimal_of_lagrangian_eq_pos`,
  `Papers.arxiv_2503_02285.aodCMDP_usage_antitone_of_lagrangian_optimal`,
  `Papers.arxiv_2503_02285.exists_convex_combination_usage_eq`.
- `Papers.arxiv_2503_02285.neverSamplePolicy`,
  `Papers.arxiv_2503_02285.avgExpectedAoD_neverSamplePolicy_eq_zero`.

## Source correspondence

Formalizes Eq. (6) (`main.tex:191-196`), Eq. (7) (`main.tex:208-212`), Eq. (8)
(`main.tex:218-220`), and the Lagrangian optimality and monotonicity statements (`main.tex:222`) of
`main.tex` (`arXiv:2503.02285v1`). See `README.md#formalization-notes` for notes on Proposition 1
and the `τ₁ = 0` behavior of Eq. (5).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2503_02285

/-! ### 1. Infinite-Horizon Trajectory Averages and Boundedness -/

section InfiniteHorizonAverages

/-- Long-run `liminf` expected stage cost over finite Cesàro horizons `T → ∞`. -/
def liminfExpectedStageCost {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X)
    (f : AoDState X → Bool → ℝ) : ℝ :=
  Filter.liminf (fun T : ℕ ↦ avgExpectedStageCost P hP q hq₀ hq₁ π s₀ f T) atTop

/-- Long-run `limsup` expected stage cost over finite Cesàro horizons `T → ∞`. -/
def limsupExpectedStageCost {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X)
    (f : AoDState X → Bool → ℝ) : ℝ :=
  Filter.limsup (fun T : ℕ ↦ avgExpectedStageCost P hP q hq₀ hq₁ π s₀ f T) atTop

/-- Long-run `liminf` expected AoD (`main.tex:193`). -/
def liminfExpectedAoD {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) : ℝ :=
  liminfExpectedStageCost P hP q hq₀ hq₁ π s₀ (aodCost P q)

/-- Long-run `limsup` expected sampling frequency (`main.tex:194`). -/
def limsupExpectedUsage {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) : ℝ :=
  limsupExpectedStageCost P hP q hq₀ hq₁ π s₀ (fun _ u ↦ actionCost u)

/-- Long-run `liminf` expected Lagrangian cost (`main.tex:210`). -/
def liminfExpectedLagrangian {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (lam : ℝ) : ℝ :=
  liminfExpectedStageCost P hP q hq₀ hq₁ π s₀ (lagrangianAoDCost P q lam)

/-- Lagrangian dual objective `inf_π E^π[c^λ] - λ ν` (`main.tex:219`, Eq. (8)). -/
def aodDualObj {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) (nu lam : ℝ) : ℝ :=
  (⨅ π : MDP.HistoryPolicy (AoDState X) Bool,
    liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam) - lam * nu

lemma liminfExpectedStageCost_def {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X)
    (f : AoDState X → Bool → ℝ) :
    liminfExpectedStageCost P hP q hq₀ hq₁ π s₀ f =
      Filter.liminf (fun T : ℕ ↦ avgExpectedStageCost P hP q hq₀ hq₁ π s₀ f T) atTop :=
  (rfl)

lemma limsupExpectedStageCost_def {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X)
    (f : AoDState X → Bool → ℝ) :
    limsupExpectedStageCost P hP q hq₀ hq₁ π s₀ f =
      Filter.limsup (fun T : ℕ ↦ avgExpectedStageCost P hP q hq₀ hq₁ π s₀ f T) atTop :=
  (rfl)

lemma liminfExpectedAoD_def {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) :
    liminfExpectedAoD P hP q hq₀ hq₁ π s₀ =
      Filter.liminf (fun T : ℕ ↦ avgExpectedAoD P hP q hq₀ hq₁ π s₀ T) atTop := by
  simp only [liminfExpectedAoD, liminfExpectedStageCost_def, avgExpectedAoD_def]

lemma limsupExpectedUsage_def {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) :
    limsupExpectedUsage P hP q hq₀ hq₁ π s₀ =
      Filter.limsup (fun T : ℕ ↦ avgExpectedUsage P hP q hq₀ hq₁ π s₀ T) atTop := by
  simp only [limsupExpectedUsage, limsupExpectedStageCost_def, avgExpectedUsage_def]

lemma liminfExpectedLagrangian_def {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (lam : ℝ) :
    liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam =
      Filter.liminf (fun T : ℕ ↦ avgExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam T) atTop := by
  simp only [liminfExpectedLagrangian, liminfExpectedStageCost_def, avgExpectedLagrangian_def]

lemma aodDualObj_def {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) (nu lam : ℝ) :
    aodDualObj P hP q hq₀ hq₁ s₀ nu lam =
      (⨅ π : MDP.HistoryPolicy (AoDState X) Bool,
        liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam) - lam * nu :=
  (rfl)

private lemma avgExpectedStageCost_bounds {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X)
    {f : AoDState X → Bool → ℝ} {a b : ℝ} (hf : ∀ s u, a ≤ f s u ∧ f s u ≤ b)
    {T : ℕ} (hT : 1 ≤ T) :
    a ≤ avgExpectedStageCost P hP q hq₀ hq₁ π s₀ f T ∧
      avgExpectedStageCost P hP q hq₀ hq₁ π s₀ f T ≤ b := by
  let μ := MDP.trajMeasure (aodStepPMF P hP q hq₀ hq₁) π s₀
  have hM : ∀ s u, |f s u| ≤ max |a| |b| := fun s u ↦ by
    rw [abs_le]
    have h1 := (hf s u).1
    have h2 := (hf s u).2
    constructor
    · linarith [neg_abs_le a, le_max_left |a| |b|]
    · linarith [le_abs_self b, le_max_right |a| |b|]
  have hint (t : ℕ) : Integrable (fun ω : ℕ → AoDState X × Bool ↦ f (ω t).1 (ω t).2) μ := by
    refine Integrable.of_bound
      ((measurable_of_countable (fun sa : AoDState X × Bool ↦ f sa.1 sa.2)).comp
        (measurable_pi_apply t)).aestronglyMeasurable (max |a| |b|)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hM (ω t).1 (ω t).2)
  have hstep (t : ℕ) : a ≤ (∫ ω, f (ω t).1 (ω t).2 ∂μ) ∧ (∫ ω, f (ω t).1 (ω t).2 ∂μ) ≤ b := by
    constructor
    · have h := integral_mono (integrable_const a) (hint t) fun ω ↦ (hf (ω t).1 (ω t).2).1
      simpa [μ] using h
    · have h := integral_mono (hint t) (integrable_const b) fun ω ↦ (hf (ω t).1 (ω t).2).2
      simpa [μ] using h
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rw [avgExpectedStageCost_def]
  constructor
  · calc a = (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, a := by
          simp [Finset.sum_const, Finset.card_range, hTpos.ne']
      _ ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, f (ω t).1 (ω t).2 ∂μ := by
          gcongr with t _; exact (hstep t).1
  · calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, f (ω t).1 (ω t).2 ∂μ
        ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, b := by
          gcongr with t _; exact (hstep t).2
      _ = b := by simp [Finset.sum_const, Finset.card_range, hTpos.ne']

lemma isBoundedUnder_avgExpectedAoD {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun T ↦ avgExpectedAoD P hP q hq₀ hq₁ π s₀ T) ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop (fun T ↦ avgExpectedAoD P hP q hq₀ hq₁ π s₀ T) := by
  have hb : ∀ T ≥ 1,
      0 ≤ avgExpectedAoD P hP q hq₀ hq₁ π s₀ T ∧
        avgExpectedAoD P hP q hq₀ hq₁ π s₀ T ≤ 1 := fun T hT ↦ by
    rw [avgExpectedAoD_def]
    exact avgExpectedStageCost_bounds P hP q hq₀ hq₁ π s₀
      (fun s u ↦ ⟨aodCost_nonneg hP hq₁ s u, aodCost_le_one hP hq₀ s u⟩) hT
  exact ⟨⟨1, Filter.eventually_map.mpr (eventually_ge_atTop 1 |>.mono fun T hT ↦ (hb T hT).2)⟩,
    ⟨0, Filter.eventually_map.mpr (eventually_ge_atTop 1 |>.mono fun T hT ↦ (hb T hT).1)⟩⟩

lemma isBoundedUnder_avgExpectedUsage {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun T ↦ avgExpectedUsage P hP q hq₀ hq₁ π s₀ T) ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop (fun T ↦ avgExpectedUsage P hP q hq₀ hq₁ π s₀ T) := by
  have hb : ∀ T ≥ 1,
      0 ≤ avgExpectedUsage P hP q hq₀ hq₁ π s₀ T ∧
        avgExpectedUsage P hP q hq₀ hq₁ π s₀ T ≤ 1 := fun T hT ↦ by
    rw [avgExpectedUsage_def]
    exact avgExpectedStageCost_bounds P hP q hq₀ hq₁ π s₀
      (fun _ u ↦ ⟨actionCost_nonneg u, actionCost_le_one u⟩) hT
  exact ⟨⟨1, Filter.eventually_map.mpr (eventually_ge_atTop 1 |>.mono fun T hT ↦ (hb T hT).2)⟩,
    ⟨0, Filter.eventually_map.mpr (eventually_ge_atTop 1 |>.mono fun T hT ↦ (hb T hT).1)⟩⟩

private lemma avgExpectedLagrangian_bounds {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (lam : ℝ)
    {T : ℕ} (hT : 1 ≤ T) :
    min lam 0 ≤ avgExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam T ∧
      avgExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam T ≤ 1 + max lam 0 := by
  rw [avgExpectedLagrangian_eq, avgExpectedAoD_def, avgExpectedUsage_def]
  have ha := avgExpectedStageCost_bounds P hP q hq₀ hq₁ π s₀
    (fun s u ↦ ⟨aodCost_nonneg hP hq₁ s u, aodCost_le_one hP hq₀ s u⟩) hT
  have hu := avgExpectedStageCost_bounds P hP q hq₀ hq₁ π s₀
    (fun _ u ↦ ⟨actionCost_nonneg u, actionCost_le_one u⟩) hT
  have hlow : min lam 0 ≤ lam * avgExpectedStageCost P hP q hq₀ hq₁ π s₀
      (fun _ u ↦ actionCost u) T := by
    rcases le_total lam 0 with hlam | hlam
    · rw [min_eq_left hlam]; nlinarith [hu.1, hu.2]
    · rw [min_eq_right hlam]; exact mul_nonneg hlam hu.1
  have hup : lam * avgExpectedStageCost P hP q hq₀ hq₁ π s₀
      (fun _ u ↦ actionCost u) T ≤ max lam 0 := by
    rcases le_total lam 0 with hlam | hlam
    · rw [max_eq_right hlam]; exact mul_nonpos_of_nonpos_of_nonneg hlam hu.1
    · rw [max_eq_left hlam]; nlinarith [hu.1, hu.2]
  constructor <;> linarith [ha.1, ha.2]

lemma isBoundedUnder_avgExpectedLagrangian {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (lam : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun T ↦ avgExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam T) ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun T ↦ avgExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam T) := by
  exact ⟨⟨1 + max lam 0, Filter.eventually_map.mpr
      (eventually_ge_atTop 1 |>.mono fun T hT ↦ (avgExpectedLagrangian_bounds P hP q hq₀ hq₁
        π s₀ lam hT).2)⟩,
    ⟨min lam 0, Filter.eventually_map.mpr
      (eventually_ge_atTop 1 |>.mono fun T hT ↦ (avgExpectedLagrangian_bounds P hP q hq₀ hq₁
        π s₀ lam hT).1)⟩⟩

lemma min_le_liminfExpectedLagrangian {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (lam : ℝ) :
    min lam 0 ≤ liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam := by
  have hb := isBoundedUnder_avgExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam
  rw [liminfExpectedLagrangian_def]
  refine Filter.le_liminf_of_le hb.1.isCoboundedUnder_ge ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact (avgExpectedLagrangian_bounds P hP q hq₀ hq₁ π s₀ lam hT).1

lemma bddBelow_range_liminfExpectedLagrangian {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) (lam : ℝ) :
    BddBelow (Set.range fun π : MDP.HistoryPolicy (AoDState X) Bool ↦
      liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam) :=
  ⟨min lam 0, fun _ ⟨π, hπ⟩ ↦ hπ ▸ min_le_liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam⟩

end InfiniteHorizonAverages

/-! ### 2. `liminf`/`limsup` Inequalities and CMDP Duality (Eq. (8), `main.tex:218-222`) -/

section CMDPDuality

private lemma isBoundedUnder_add_const {f : ℕ → ℝ} (c : ℝ)
    (hf_le : Filter.IsBoundedUnder (· ≤ ·) atTop f)
    (hf_ge : Filter.IsBoundedUnder (· ≥ ·) atTop f) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun T ↦ f T + c) ∧
      Filter.IsBoundedUnder (· ≥ ·) atTop (fun T ↦ f T + c) := by
  obtain ⟨M, hM⟩ := hf_le
  obtain ⟨m, hm⟩ := hf_ge
  refine ⟨⟨M + c, Filter.eventually_map.mpr ?_⟩, ⟨m + c, Filter.eventually_map.mpr ?_⟩⟩
  · exact (Filter.eventually_map.mp hM).mono fun T hT ↦ by linarith
  · exact (Filter.eventually_map.mp hm).mono fun T hT ↦ by linarith

private lemma liminf_add_const_eq {f : ℕ → ℝ} (c : ℝ)
    (hf_le : Filter.IsBoundedUnder (· ≤ ·) atTop f)
    (hf_ge : Filter.IsBoundedUnder (· ≥ ·) atTop f) :
    Filter.liminf (fun T ↦ f T + c) atTop = Filter.liminf f atTop + c := by
  have hfc := isBoundedUnder_add_const c hf_le hf_ge
  apply le_antisymm
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    have hev := Filter.eventually_lt_of_lt_liminf hb hfc.2
    have hlow : b - c ≤ Filter.liminf f atTop :=
      Filter.le_liminf_of_le hf_le.isCoboundedUnder_ge (hev.mono fun T hT ↦ by linarith)
    linarith
  · have hsub : Filter.liminf f atTop ≤ Filter.liminf (fun T ↦ f T + c) atTop - c := by
      refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
      have hev := Filter.eventually_lt_of_lt_liminf hb hf_ge
      have hlow : b + c ≤ Filter.liminf (fun T ↦ f T + c) atTop :=
        Filter.le_liminf_of_le hfc.1.isCoboundedUnder_ge (hev.mono fun T hT ↦ by linarith)
      linarith
    linarith

private lemma liminf_add_mul_le {f g : ℕ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hf_le : Filter.IsBoundedUnder (· ≤ ·) atTop f)
    (hf_ge : Filter.IsBoundedUnder (· ≥ ·) atTop f)
    (hg_le : Filter.IsBoundedUnder (· ≤ ·) atTop g)
    (hg_ge : Filter.IsBoundedUnder (· ≥ ·) atTop g) :
    Filter.liminf (fun T ↦ f T + lam * g T) atTop ≤
      Filter.liminf f atTop + lam * Filter.limsup g atTop := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set u : ℝ := Filter.limsup g atTop + ε / lam
    have hu : Filter.limsup g atTop < u := lt_add_of_pos_right _ (div_pos hε hlam_pos)
    have hev : ∀ᶠ T in atTop, g T < u := Filter.eventually_lt_of_limsup_lt hu hg_le
    have ⟨mf, hmf⟩ := hf_ge
    have ⟨mg, hmg⟩ := hg_ge
    have hfg_ge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun T ↦ f T + lam * g T) :=
      ⟨mf + lam * mg, Filter.eventually_map.mpr
        (((Filter.eventually_map.mp hmf).and (Filter.eventually_map.mp hmg)).mono
          fun T ⟨h1, h2⟩ ↦ by nlinarith)⟩
    have hfu := isBoundedUnder_add_const (lam * u) hf_le hf_ge
    have hle := Filter.liminf_le_liminf (hev.mono fun T hT ↦ by nlinarith) hfg_ge
      hfu.1.isCoboundedUnder_ge
    rw [liminf_add_const_eq (lam * u) hf_le hf_ge] at hle
    have hmul : lam * u = lam * Filter.limsup g atTop + ε := by
      dsimp only [u]; field_simp [hlam_pos.ne']
    linarith

private lemma liminf_add_mul_eq_of_tendsto {f g : ℕ → ℝ} (lam Lg : ℝ)
    (hf_le : Filter.IsBoundedUnder (· ≤ ·) atTop f)
    (hf_ge : Filter.IsBoundedUnder (· ≥ ·) atTop f)
    (hg : Tendsto g atTop (𝓝 Lg)) :
    Filter.liminf (fun T ↦ f T + lam * g T) atTop = Filter.liminf f atTop + lam * Lg := by
  have ⟨mf, hmf⟩ := hf_ge
  have ⟨Mf, hMf⟩ := hf_le
  have hmul_lim : Tendsto (fun T ↦ lam * g T) atTop (𝓝 (lam * Lg)) :=
    (tendsto_const_nhds (x := lam)).mul hg
  have hfg_ge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun T ↦ f T + lam * g T) := by
    have hbound : ∀ᶠ T in atTop, lam * Lg - 1 ≤ lam * g T :=
      (hmul_lim.eventually (Ioi_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    exact ⟨mf + (lam * Lg - 1), Filter.eventually_map.mpr
      (((Filter.eventually_map.mp hmf).and hbound).mono fun _ ⟨h1, h2⟩ ↦ by linarith)⟩
  have hfg_le : Filter.IsBoundedUnder (· ≤ ·) atTop (fun T ↦ f T + lam * g T) := by
    have hbound : ∀ᶠ T in atTop, lam * g T ≤ lam * Lg + 1 :=
      (hmul_lim.eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    exact ⟨Mf + (lam * Lg + 1), Filter.eventually_map.mpr
      (((Filter.eventually_map.mp hMf).and hbound).mono fun _ ⟨h1, h2⟩ ↦ by linarith)⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ T in atTop, lam * g T < lam * Lg + ε :=
      hmul_lim.eventually (Iio_mem_nhds (by linarith))
    have hfu := isBoundedUnder_add_const (lam * Lg + ε) hf_le hf_ge
    have hle := Filter.liminf_le_liminf (hev.mono fun T hT ↦ by linarith) hfg_ge
      hfu.1.isCoboundedUnder_ge
    rw [liminf_add_const_eq (lam * Lg + ε) hf_le hf_ge] at hle
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ T in atTop, lam * Lg - ε < lam * g T :=
      hmul_lim.eventually (Ioi_mem_nhds (by linarith))
    have hfl := isBoundedUnder_add_const (lam * Lg - ε) hf_le hf_ge
    have hle := Filter.liminf_le_liminf (hev.mono fun T hT ↦ by linarith) hfl.2
      hfg_le.isCoboundedUnder_ge
    rw [liminf_add_const_eq (lam * Lg - ε) hf_le hf_ge] at hle
    linarith

lemma liminfExpectedLagrangian_le_add_mul {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) {lam : ℝ} (hlam : 0 ≤ lam) :
    liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam ≤
      liminfExpectedAoD P hP q hq₀ hq₁ π s₀ + lam * limsupExpectedUsage P hP q hq₀ hq₁ π s₀ := by
  have ha := isBoundedUnder_avgExpectedAoD P hP q hq₀ hq₁ π s₀
  have hu := isBoundedUnder_avgExpectedUsage P hP q hq₀ hq₁ π s₀
  rw [liminfExpectedLagrangian_def, liminfExpectedAoD_def, limsupExpectedUsage_def]
  simp_rw [avgExpectedLagrangian_eq]
  exact liminf_add_mul_le hlam ha.1 ha.2 hu.1 hu.2

lemma liminfExpectedLagrangian_eq_of_tendsto {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (π : MDP.HistoryPolicy (AoDState X) Bool) (s₀ : AoDState X) (lam gc gu : ℝ)
    (hc : Tendsto (fun T ↦ avgExpectedAoD P hP q hq₀ hq₁ π s₀ T) atTop (𝓝 gc))
    (hu : Tendsto (fun T ↦ avgExpectedUsage P hP q hq₀ hq₁ π s₀ T) atTop (𝓝 gu)) :
    liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam = gc + lam * gu := by
  have ha := isBoundedUnder_avgExpectedAoD P hP q hq₀ hq₁ π s₀
  rw [liminfExpectedLagrangian_def]
  simp_rw [avgExpectedLagrangian_eq]
  rw [liminf_add_mul_eq_of_tendsto lam gu ha.1 ha.2 hu, hc.liminf_eq]

/-- **CMDP weak duality** (Eq. (8), `main.tex:218-220`): for any `λ ≥ 0` and any history-dependent
policy `π` satisfying `limsupExpectedUsage π ≤ ν`, the dual objective at `λ` is at most
`liminfExpectedAoD π`. -/
theorem aodCMDP_weak_duality {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) {nu lam : ℝ} (hlam : 0 ≤ lam)
    {π : MDP.HistoryPolicy (AoDState X) Bool}
    (hfeas : limsupExpectedUsage P hP q hq₀ hq₁ π s₀ ≤ nu) :
    aodDualObj P hP q hq₀ hq₁ s₀ nu lam ≤ liminfExpectedAoD P hP q hq₀ hq₁ π s₀ := by
  have hb := bddBelow_range_liminfExpectedLagrangian P hP q hq₀ hq₁ s₀ lam
  have h1 : ⨅ π', liminfExpectedLagrangian P hP q hq₀ hq₁ π' s₀ lam ≤
      liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam :=
    ciInf_le hb π
  have h2 := liminfExpectedLagrangian_le_add_mul P hP q hq₀ hq₁ π s₀ hlam
  have h3 : lam * limsupExpectedUsage P hP q hq₀ hq₁ π s₀ ≤ lam * nu :=
    mul_le_mul_of_nonneg_left hfeas hlam
  rw [aodDualObj_def]
  linarith

/-- **CMDP optimality and strong duality from Lagrangian optimality and complementary slackness**
(`main.tex:222`): if `λ* ≥ 0`, `π*` minimizes the `λ*`-Lagrangian cost over all history-dependent
policies with convergent Cesàro averages `(g_c*, g_u*)`, `g_u* ≤ ν`, and `λ* (g_u* - ν) = 0`, then
`π*` minimizes average AoD among all feasible history-dependent policies and `λ*` maximizes the dual
objective Eq. (8) with zero duality gap. -/
theorem aodCMDP_optimal_of_lagrangian_eq {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) {nu lamStar gcStar guStar : ℝ} (hlam : 0 ≤ lamStar)
    {πStar : MDP.HistoryPolicy (AoDState X) Bool}
    (hcStar : Tendsto (fun T ↦ avgExpectedAoD P hP q hq₀ hq₁ πStar s₀ T) atTop (𝓝 gcStar))
    (huStar : Tendsto (fun T ↦ avgExpectedUsage P hP q hq₀ hq₁ πStar s₀ T) atTop (𝓝 guStar))
    (hopt : ∀ π : MDP.HistoryPolicy (AoDState X) Bool,
      liminfExpectedLagrangian P hP q hq₀ hq₁ πStar s₀ lamStar ≤
        liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lamStar)
    (hfeasStar : guStar ≤ nu) (hcs : lamStar * (guStar - nu) = 0) :
    (limsupExpectedUsage P hP q hq₀ hq₁ πStar s₀ ≤ nu) ∧
      (∀ π : MDP.HistoryPolicy (AoDState X) Bool,
        limsupExpectedUsage P hP q hq₀ hq₁ π s₀ ≤ nu →
          gcStar ≤ liminfExpectedAoD P hP q hq₀ hq₁ π s₀) ∧
      (aodDualObj P hP q hq₀ hq₁ s₀ nu lamStar = gcStar) ∧
      (∀ lam : ℝ, 0 ≤ lam →
        aodDualObj P hP q hq₀ hq₁ s₀ nu lam ≤ aodDualObj P hP q hq₀ hq₁ s₀ nu lamStar) := by
  have hb := bddBelow_range_liminfExpectedLagrangian P hP q hq₀ hq₁ s₀ lamStar
  have hinf : (⨅ π, liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lamStar) =
      liminfExpectedLagrangian P hP q hq₀ hq₁ πStar s₀ lamStar :=
    le_antisymm (ciInf_le hb πStar) (le_ciInf hopt)
  have hlag : liminfExpectedLagrangian P hP q hq₀ hq₁ πStar s₀ lamStar =
      gcStar + lamStar * guStar :=
    liminfExpectedLagrangian_eq_of_tendsto P hP q hq₀ hq₁ πStar s₀ lamStar gcStar guStar hcStar
      huStar
  have hdual : aodDualObj P hP q hq₀ hq₁ s₀ nu lamStar = gcStar := by
    rw [aodDualObj_def, hinf, hlag]
    linarith
  have hfeas_lim : limsupExpectedUsage P hP q hq₀ hq₁ πStar s₀ ≤ nu := by
    rw [limsupExpectedUsage_def, huStar.limsup_eq]
    exact hfeasStar
  refine ⟨hfeas_lim, ?_, hdual, ?_⟩
  · intro π hfeas
    have hw := aodCMDP_weak_duality P hP q hq₀ hq₁ s₀ hlam hfeas
    rwa [hdual] at hw
  · intro lam hlam'
    have hw := aodCMDP_weak_duality P hP q hq₀ hq₁ s₀ hlam' hfeas_lim
    rw [liminfExpectedAoD_def, hcStar.liminf_eq] at hw
    linarith

/-- Direct specialization of `aodCMDP_optimal_of_lagrangian_eq` matching `main.tex:222`
(`λ* > 0` and equality constraint `g_u* = ν`). -/
theorem aodCMDP_optimal_of_lagrangian_eq_pos {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) {nu lamStar gcStar : ℝ} (hlam : 0 < lamStar)
    {πStar : MDP.HistoryPolicy (AoDState X) Bool}
    (hcStar : Tendsto (fun T ↦ avgExpectedAoD P hP q hq₀ hq₁ πStar s₀ T) atTop (𝓝 gcStar))
    (huStar : Tendsto (fun T ↦ avgExpectedUsage P hP q hq₀ hq₁ πStar s₀ T) atTop (𝓝 nu))
    (hopt : ∀ π : MDP.HistoryPolicy (AoDState X) Bool,
      liminfExpectedLagrangian P hP q hq₀ hq₁ πStar s₀ lamStar ≤
        liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lamStar) :
    (∀ π : MDP.HistoryPolicy (AoDState X) Bool,
      limsupExpectedUsage P hP q hq₀ hq₁ π s₀ ≤ nu →
        gcStar ≤ liminfExpectedAoD P hP q hq₀ hq₁ π s₀) ∧
      (aodDualObj P hP q hq₀ hq₁ s₀ nu lamStar = gcStar) := by
  have h := aodCMDP_optimal_of_lagrangian_eq P hP q hq₀ hq₁ s₀ hlam.le hcStar huStar hopt le_rfl
    (by simp)
  exact ⟨h.2.1, h.2.2.1⟩

/-- **Antitonicity of optimal Lagrangian sampling frequency in `λ`** (`main.tex:222`):
if `λ₁ < λ₂` and `π₁`, `π₂` are optimal for the `λ₁`- and `λ₂`-Lagrangian MDPs with convergent
Cesàro averages `(g_{c1}, g_{u1})` and `(g_{c2}, g_{u2})`, then `g_{u2} ≤ g_{u1}`. -/
theorem aodCMDP_usage_antitone_of_lagrangian_optimal {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) {lam₁ lam₂ gc₁ gu₁ gc₂ gu₂ : ℝ} (hlam : lam₁ < lam₂)
    {π₁ π₂ : MDP.HistoryPolicy (AoDState X) Bool}
    (hc₁ : Tendsto (fun T ↦ avgExpectedAoD P hP q hq₀ hq₁ π₁ s₀ T) atTop (𝓝 gc₁))
    (hu₁ : Tendsto (fun T ↦ avgExpectedUsage P hP q hq₀ hq₁ π₁ s₀ T) atTop (𝓝 gu₁))
    (hc₂ : Tendsto (fun T ↦ avgExpectedAoD P hP q hq₀ hq₁ π₂ s₀ T) atTop (𝓝 gc₂))
    (hu₂ : Tendsto (fun T ↦ avgExpectedUsage P hP q hq₀ hq₁ π₂ s₀ T) atTop (𝓝 gu₂))
    (hopt₁ : ∀ π : MDP.HistoryPolicy (AoDState X) Bool,
      liminfExpectedLagrangian P hP q hq₀ hq₁ π₁ s₀ lam₁ ≤
        liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam₁)
    (hopt₂ : ∀ π : MDP.HistoryPolicy (AoDState X) Bool,
      liminfExpectedLagrangian P hP q hq₀ hq₁ π₂ s₀ lam₂ ≤
        liminfExpectedLagrangian P hP q hq₀ hq₁ π s₀ lam₂) :
    gu₂ ≤ gu₁ := by
  have h1 := hopt₁ π₂
  have h2 := hopt₂ π₁
  rw [liminfExpectedLagrangian_eq_of_tendsto P hP q hq₀ hq₁ π₁ s₀ lam₁ gc₁ gu₁ hc₁ hu₁,
    liminfExpectedLagrangian_eq_of_tendsto P hP q hq₀ hq₁ π₂ s₀ lam₁ gc₂ gu₂ hc₂ hu₂] at h1
  rw [liminfExpectedLagrangian_eq_of_tendsto P hP q hq₀ hq₁ π₂ s₀ lam₂ gc₂ gu₂ hc₂ hu₂,
    liminfExpectedLagrangian_eq_of_tendsto P hP q hq₀ hq₁ π₁ s₀ lam₂ gc₁ gu₁ hc₁ hu₁] at h2
  have hdiff : 0 ≤ (lam₂ - lam₁) * (gu₁ - gu₂) := by linarith
  have hsub := nonneg_of_mul_nonneg_right hdiff (sub_pos.mpr hlam)
  linarith

/-- Convex combination weights for two `λ*`-optimal policies bracketing `ν` (`main.tex:222`):
if `g_{u+} ≤ ν ≤ g_{u-}` and both achieve the optimal `λ*`-Lagrangian cost `g*(λ*)`, then the
mixture fraction `α = (ν - g_{u+}) / (g_{u-} - g_{u+}) ∈ [0, 1]` (or `1` when `g_{u-} = g_{u+}`)
satisfies `α g_{u-} + (1 - α) g_{u+} = ν` and `α g_{c-} + (1 - α) g_{c+} = g*(λ*) - λ* ν`. -/
theorem exists_convex_combination_usage_eq {lamStar nu gStar gcMinus guMinus gcPlus guPlus : ℝ}
    (hlo : guPlus ≤ nu) (hhi : nu ≤ guMinus)
    (hMinus : gcMinus + lamStar * guMinus = gStar)
    (hPlus : gcPlus + lamStar * guPlus = gStar) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1,
      α * guMinus + (1 - α) * guPlus = nu ∧
      α * gcMinus + (1 - α) * gcPlus = gStar - lamStar * nu := by
  rcases eq_or_lt_of_le (hlo.trans hhi) with heq | hlt
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · linarith
    · have hgu : guMinus = nu := by linarith
      rw [hgu] at hMinus
      linarith
  · refine ⟨(nu - guPlus) / (guMinus - guPlus), ⟨?_, ?_⟩, ?_, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hlt).le
    · rw [div_le_one (sub_pos.mpr hlt)]; linarith
    · field_simp [(sub_pos.mpr hlt).ne']; ring
    · have hgcMinus : gcMinus = gStar - lamStar * guMinus := by linarith
      have hgcPlus : gcPlus = gStar - lamStar * guPlus := by linarith
      rw [hgcMinus, hgcPlus]
      field_simp [(sub_pos.mpr hlt).ne']
      ring

end CMDPDuality

/-! ### 3. Degeneracy of Literal Eq. (5) Under `neverSamplePolicy` from `τ₁ = 0` -/

section NeverSamplePolicy

/-- The stationary policy that never sends a sampling request (`u_t = false` everywhere). -/
def neverSamplePolicy {X : Type} : MDP.HistoryPolicy (AoDState X) Bool :=
  fun _ _ ↦ PMF.pure false

lemma neverSamplePolicy_def {X : Type} :
    (neverSamplePolicy : MDP.HistoryPolicy (AoDState X) Bool) = fun _ _ ↦ PMF.pure false :=
  (rfl)

@[simp, grind =]
lemma neverSamplePolicy_apply {X : Type} (t : ℕ) (h : MDP.History (AoDState X) Bool t) :
    neverSamplePolicy t h = PMF.pure false :=
  (rfl)

private lemma aodStepPMF_false_tau1_ne_zero {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {s s' : AoDState X} (hs : s.1 = 0) (hs' : s'.1 ≠ 0) :
    aodStepPMF P hP q hq₀ hq₁ s false s' = 0 := by
  classical
  rw [aodStepPMF_def, ite_eq_right Bool.false_ne_true, PMF.map_apply, tsum_eq_zero_iff]
  intro b
  cases b with
  | true =>
    have hne : s' ≠ (0, s.2.1 + 1, s.2.2.2, s.2.2.2) := fun h ↦ hs' (by rw [h])
    simp only [↓reduceIte, ite_eq_right hne]
  | false =>
    have hne : s' ≠ (s.1, s.2.1 + 1, s.2.2.1, s.2.2.2) := fun h ↦ hs' (by rw [h, hs])
    simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hne]

private lemma prefixPMF_neverSample_tau1_ne_zero {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {s₀ : AoDState X} (hs₀ : s₀.1 = 0) :
    ∀ (t : ℕ) (h : MDP.History (AoDState X) Bool t),
      h.lastState.1 ≠ 0 →
      MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) neverSamplePolicy s₀ t h = 0
  | 0, h, hh => by
    rw [MDP.prefixPMF_zero]
    let h' : AoDState X := h
    change (PMF.pure s₀) h' = 0
    rw [PMF.pure_apply, ite_eq_right]
    intro heq
    exact hh (by simpa [h', heq] using hs₀)
  | t + 1, h, hh => by
    rw [MDP.prefixPMF_succ]
    rcases h with ⟨hPrev, a, x'⟩
    have hx' : x'.1 ≠ 0 := hh
    let p : MDP.History (AoDState X) Bool t × Bool × AoDState X := (hPrev, a, x')
    change ((MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) neverSamplePolicy s₀ t).bind fun h₀ ↦
        (neverSamplePolicy t h₀).bind fun a' ↦
          (aodStepPMF P hP q hq₀ hq₁ h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro h₀
    by_cases h0_zero : h₀.lastState.1 = 0
    · by_cases hh₀ : h₀ = hPrev
      · subst hh₀
        have hfalse : ((neverSamplePolicy t h₀).bind fun a' ↦
            (aodStepPMF P hP q hq₀ hq₁ h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0 := by
          rw [PMF.bind_apply, neverSamplePolicy_apply, tsum_eq_single false]
          · simp only [PMF.pure_apply, ↓reduceIte, one_mul, PMF.map_apply]
            rw [tsum_eq_zero_iff]
            intro y
            by_cases hy : p = (h₀, false, y)
            · have hyx : x' = y := congrArg (fun z ↦ z.2.2) hy
              subst hyx
              rw [ite_eq_left hy, aodStepPMF_false_tau1_ne_zero P hP q hq₀ hq₁ h0_zero hx']
            · rw [ite_eq_right hy]
          · intro b hb; simp [PMF.pure_apply, hb]
        rw [hfalse, mul_zero]
      · have hzero_map : ((neverSamplePolicy t h₀).bind fun a' ↦
            (aodStepPMF P hP q hq₀ hq₁ h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0 := by
          rw [PMF.bind_apply, tsum_eq_zero_iff]
          intro b
          have hmap : ((aodStepPMF P hP q hq₀ hq₁ h₀.lastState b).map fun y ↦
              (h₀, b, y)) p = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff]
            intro y
            have hne : p ≠ (h₀, b, y) := fun heq ↦
              hh₀ (congrArg Prod.fst heq).symm
            simp only [ite_eq_right hne]
          rw [hmap, mul_zero]
        rw [hzero_map, mul_zero]
    · rw [prefixPMF_neverSample_tau1_ne_zero P hP q hq₀ hq₁ hs₀ t h₀ h0_zero, zero_mul]

private lemma prefixPMF_neverSample_action_ne_false {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (s₀ : AoDState X) (t : ℕ) (h : MDP.History (AoDState X) Bool (t + 1))
    (ha : h.2.1 ≠ false) :
    MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) neverSamplePolicy s₀ (t + 1) h = 0 := by
  rw [MDP.prefixPMF_succ]
  rcases h with ⟨hPrev, a, x'⟩
  have ha' : a ≠ false := ha
  let p : MDP.History (AoDState X) Bool t × Bool × AoDState X := (hPrev, a, x')
  change ((MDP.prefixPMF (aodStepPMF P hP q hq₀ hq₁) neverSamplePolicy s₀ t).bind fun h₀ ↦
      (neverSamplePolicy t h₀).bind fun a' ↦
        (aodStepPMF P hP q hq₀ hq₁ h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro h₀
  have hzero : ((neverSamplePolicy t h₀).bind fun a' ↦
      (aodStepPMF P hP q hq₀ hq₁ h₀.lastState a').map fun y ↦ (h₀, a', y)) p = 0 := by
    rw [PMF.bind_apply, tsum_eq_zero_iff]
    intro b
    rw [neverSamplePolicy_apply]
    by_cases hb : b = false
    · subst hb
      have hmap : ((aodStepPMF P hP q hq₀ hq₁ h₀.lastState false).map fun y ↦
          (h₀, false, y)) p = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro y
        have hne : p ≠ (h₀, false, y) := fun heq ↦
          ha' (congrArg (fun z ↦ z.2.1) heq)
        simp only [ite_eq_right hne]
      rw [hmap, mul_zero]
    · simp [PMF.pure_apply, hb]
  rw [hzero, mul_zero]

/-- Under `neverSamplePolicy` starting from any initial state with `τ₁ = 0`, the trajectory keeps
`τ₁ = 0` almost surely and takes `u_t = false` almost surely at every epoch `t`, so both
`avgExpectedAoD` and `avgExpectedUsage` equal `0` at every finite horizon `T`. -/
theorem avgExpectedAoD_neverSamplePolicy_eq_zero {X : Type} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) [MeasurableSpace (AoDState X)] [MeasurableSingletonClass (AoDState X)]
    (hP : IsStochasticMatrix P) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {s₀ : AoDState X} (hs₀ : s₀.1 = 0) (T : ℕ) :
    avgExpectedAoD P hP q hq₀ hq₁ neverSamplePolicy s₀ T = 0 ∧
      avgExpectedUsage P hP q hq₀ hq₁ neverSamplePolicy s₀ T = 0 := by
  let μ := MDP.trajMeasure (aodStepPMF P hP q hq₀ hq₁) neverSamplePolicy s₀
  have htau1 (t : ℕ) : μ {ω : ℕ → AoDState X × Bool | (ω t).1.1 ≠ 0} = 0 := by
    let S : Set (MDP.History (AoDState X) Bool t) := {h | h.lastState.1 ≠ 0}
    have hS : MeasurableSet S := .of_discrete
    have hpre : {ω : ℕ → AoDState X × Bool | (ω t).1.1 ≠ 0} = MDP.trajToHistory t ⁻¹' S := by
      ext ω
      have hlast : (MDP.trajToHistory (S := AoDState X) (A := Bool) t ω).lastState = (ω t).1 := by
        cases t with
        | zero => rfl
        | succ _ => rfl
      simp [S, hlast]
    rw [hpre, ← Measure.map_apply (MDP.measurable_trajToHistory t) hS,
      MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_apply_eq_zero_iff _ hS, Set.disjoint_iff]
    intro h ⟨hsup, hmem⟩
    exact hsup (prefixPMF_neverSample_tau1_ne_zero P hP q hq₀ hq₁ hs₀ t h hmem)
  have hact (t : ℕ) : μ {ω : ℕ → AoDState X × Bool | (ω t).2 ≠ false} = 0 := by
    let S : Set (MDP.History (AoDState X) Bool (t + 1)) := {h | h.2.1 ≠ false}
    have hS : MeasurableSet S := .of_discrete
    have hpre : {ω : ℕ → AoDState X × Bool | (ω t).2 ≠ false} =
        MDP.trajToHistory (t + 1) ⁻¹' S := rfl
    rw [hpre, ← Measure.map_apply (MDP.measurable_trajToHistory (t + 1)) hS,
      MDP.map_trajMeasure_eq_prefixPMF, PMF.toMeasure_apply_eq_zero_iff _ hS, Set.disjoint_iff]
    intro h ⟨hsup, hmem⟩
    exact hsup (prefixPMF_neverSample_action_ne_false P hP q hq₀ hq₁ s₀ t h hmem)
  have hAeCost (t : ℕ) :
      (fun ω : ℕ → AoDState X × Bool ↦ aodCost P q (ω t).1 (ω t).2) =ᵐ[μ] 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (htau1 t)] with ω hω
    have hzero : (ω t).1.1 = 0 := not_not.mp hω
    rcases hpair : ω t with ⟨⟨τ₁, τ₂, i, j⟩, u⟩
    rw [hpair] at hzero
    have hzero' : τ₁ = 0 := hzero
    subst hzero'
    exact aodCost_tau1_zero P q τ₂ i j u
  have hAeAct (t : ℕ) :
      (fun ω : ℕ → AoDState X × Bool ↦ actionCost (ω t).2) =ᵐ[μ] 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (hact t)] with ω hω
    have hfalse : (ω t).2 = false := not_not.mp hω
    simp [hfalse]
  constructor
  · rw [avgExpectedAoD_def, avgExpectedStageCost_def]
    have hsum : ∑ t ∈ Finset.range T,
        ∫ ω, aodCost P q (ω t).1 (ω t).2 ∂μ = 0 :=
      Finset.sum_eq_zero fun t _ ↦ integral_eq_zero_of_ae (hAeCost t)
    change (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, aodCost P q (ω t).1 (ω t).2 ∂μ = 0
    rw [hsum, mul_zero]
  · rw [avgExpectedUsage_def, avgExpectedStageCost_def]
    have hsum : ∑ t ∈ Finset.range T,
        ∫ ω, actionCost (ω t).2 ∂μ = 0 :=
      Finset.sum_eq_zero fun t _ ↦ integral_eq_zero_of_ae (hAeAct t)
    change (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, actionCost (ω t).2 ∂μ = 0
    rw [hsum, mul_zero]

end NeverSamplePolicy

end Papers.arxiv_2503_02285

end
end
