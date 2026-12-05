module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fang Chen, Xianping Guo, Xin Guo, Junyu
   Zhang, "Algorithms for zero-sum stochastic games with the risk-sensitive average criterion",
   arXiv:2505.04546, https://arxiv.org/abs/2505.04546. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04546.SaddleApproximation

/-!
# Constant Stage-Cost Shift Invariance

This module establishes additive stage-cost shift invariance (`shiftedGame`) bridging the
nonnegativity normalization of Section 2 (`IsNonnegCost`) to signed stage payoffs
$c(i, a, b) = R(b^c) - C(a, b^p)$ in Section 5.

## Main declarations

* `Papers.arxiv_2505_04546.shiftedGame`: shifts every stage cost of a risk-sensitive stochastic
  game `G` by an additive constant `c₀`, leaving `theta`, admissible action sets, and the
  transition kernel unchanged.
* `Papers.arxiv_2505_04546.isIrreducibleGame_shiftedGame`: invariance of Assumption 3.1
  (`IsIrreducibleGame`) under constant cost shifts.
* `Papers.arxiv_2505_04546.costSpan_shiftedGame_eq`: invariance of stage-cost span $M_c$.
* `Papers.arxiv_2505_04546.hasGameValue_shiftedGame_iff`: invariance of game value existence.
* `Papers.arxiv_2505_04546.isEpsSaddlePoint_shiftedGame_iff`,
  `Papers.arxiv_2505_04546.isSaddlePoint_shiftedGame_iff`: equivalence of ($\varepsilon$-)saddle
  points under policy transport between `G` and `shiftedGame G c₀`.
* `Papers.arxiv_2505_04546.shiftedGame_hasGameValue_and_saddle`: existence of game value and
  stationary saddle point for any irreducible risk-sensitive stochastic game with signed costs.
* `Papers.arxiv_2505_04546.algo2SaddlePair_isEpsSaddlePoint_of_shifted`: transfer of Algorithm 1
  and Algorithm 2 guarantees from `shiftedGame G c₀` to `G`.

## Source correspondence

* Section 2 (nonnegativity normalization) and Section 5 (`\label{exm-P}`, Proposition 5.1, and
  numerical verification of Algorithms 1 and 2 on signed stage payoffs $R(b^c) - C(a, b^p)$).
-/

public section

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_04546

section CostShift

variable {E A B : Type*} [Fintype E]

/-- Shifts every stage cost of a risk-sensitive stochastic game `G` by an additive constant `c₀`,
leaving `theta`, admissible action sets, and the transition kernel unchanged. -/
def shiftedGame (G : RiskSensitiveGame E A B) (c₀ : ℝ) : RiskSensitiveGame E A B where
  theta := G.theta
  theta_pos := G.theta_pos
  admA := G.admA
  admA_nonempty := G.admA_nonempty
  admB := G.admB
  admB_nonempty := G.admB_nonempty
  transProb := G.transProb
  transProb_nonneg := G.transProb_nonneg
  transProb_sum_eq_one := G.transProb_sum_eq_one
  cost i a b := G.cost i a b + c₀

lemma shiftedGame_def (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    shiftedGame G c₀ =
      { theta := G.theta
        theta_pos := G.theta_pos
        admA := G.admA
        admA_nonempty := G.admA_nonempty
        admB := G.admB
        admB_nonempty := G.admB_nonempty
        transProb := G.transProb
        transProb_nonneg := G.transProb_nonneg
        transProb_sum_eq_one := G.transProb_sum_eq_one
        cost := fun i a b ↦ G.cost i a b + c₀ } := by
  unfold shiftedGame; rfl

@[simp, grind =]
lemma shiftedGame_theta (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    (shiftedGame G c₀).theta = G.theta := by
  unfold shiftedGame; rfl

@[simp, grind =]
lemma shiftedGame_admA (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    (shiftedGame G c₀).admA = G.admA := by
  unfold shiftedGame; rfl

@[simp, grind =]
lemma shiftedGame_admB (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    (shiftedGame G c₀).admB = G.admB := by
  unfold shiftedGame; rfl

@[simp, grind =]
lemma shiftedGame_transProb (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    (shiftedGame G c₀).transProb = G.transProb := by
  unfold shiftedGame; rfl

@[simp, grind =]
lemma shiftedGame_cost (G : RiskSensitiveGame E A B) (c₀ : ℝ) (i : E) (a : A) (b : B) :
    (shiftedGame G c₀).cost i a b = G.cost i a b + c₀ := by
  unfold shiftedGame; rfl

/-- Transports a Player 1 policy from `G` to `shiftedGame G c₀`. -/
def Policy1.toShifted {G : RiskSensitiveGame E A B} (c₀ : ℝ) (π : Policy1 G) :
    Policy1 (shiftedGame G c₀) where
  kernel := π.kernel
  isProbDistOn := π.isProbDistOn

/-- Transports a Player 1 policy from `shiftedGame G c₀` back to `G`. -/
def Policy1.ofShifted {G : RiskSensitiveGame E A B} {c₀ : ℝ}
    (π : Policy1 (shiftedGame G c₀)) : Policy1 G where
  kernel := π.kernel
  isProbDistOn := π.isProbDistOn

/-- Transports a Player 2 policy from `G` to `shiftedGame G c₀`. -/
def Policy2.toShifted {G : RiskSensitiveGame E A B} (c₀ : ℝ) (σ : Policy2 G) :
    Policy2 (shiftedGame G c₀) where
  kernel := σ.kernel
  isProbDistOn := σ.isProbDistOn

/-- Transports a Player 2 policy from `shiftedGame G c₀` back to `G`. -/
def Policy2.ofShifted {G : RiskSensitiveGame E A B} {c₀ : ℝ}
    (σ : Policy2 (shiftedGame G c₀)) : Policy2 G where
  kernel := σ.kernel
  isProbDistOn := σ.isProbDistOn

/-- Transports a stationary Player 1 policy from `shiftedGame G c₀` back to `G`. -/
def StationaryPolicy1.ofShifted {G : RiskSensitiveGame E A B} {c₀ : ℝ}
    (φ : StationaryPolicy1 (shiftedGame G c₀)) : StationaryPolicy1 G where
  kernel := φ.kernel
  isProbDistOn := φ.isProbDistOn

/-- Transports a stationary Player 2 policy from `shiftedGame G c₀` back to `G`. -/
def StationaryPolicy2.ofShifted {G : RiskSensitiveGame E A B} {c₀ : ℝ}
    (ψ : StationaryPolicy2 (shiftedGame G c₀)) : StationaryPolicy2 G where
  kernel := ψ.kernel
  isProbDistOn := ψ.isProbDistOn

/-- Transports a deterministic stationary Player 1 policy from `G` to `shiftedGame G c₀`. -/
def DetStationaryPolicy1.toShifted {G : RiskSensitiveGame E A B} (c₀ : ℝ)
    (f : DetStationaryPolicy1 G) : DetStationaryPolicy1 (shiftedGame G c₀) where
  act := f.act
  act_mem := f.act_mem

/-- Transports a deterministic stationary Player 1 policy from `shiftedGame G c₀` back to `G`. -/
def DetStationaryPolicy1.ofShifted {G : RiskSensitiveGame E A B} {c₀ : ℝ}
    (f : DetStationaryPolicy1 (shiftedGame G c₀)) : DetStationaryPolicy1 G where
  act := f.act
  act_mem := f.act_mem

/-- Transports a deterministic stationary Player 2 policy from `G` to `shiftedGame G c₀`. -/
def DetStationaryPolicy2.toShifted {G : RiskSensitiveGame E A B} (c₀ : ℝ)
    (g : DetStationaryPolicy2 G) : DetStationaryPolicy2 (shiftedGame G c₀) where
  act := g.act
  act_mem := g.act_mem

/-- Transports a deterministic stationary Player 2 policy from `shiftedGame G c₀` back to `G`. -/
def DetStationaryPolicy2.ofShifted {G : RiskSensitiveGame E A B} {c₀ : ℝ}
    (g : DetStationaryPolicy2 (shiftedGame G c₀)) : DetStationaryPolicy2 G where
  act := g.act
  act_mem := g.act_mem

@[simp]
lemma StationaryPolicy1.ofShifted_toPolicy1 {G : RiskSensitiveGame E A B} {c₀ : ℝ}
    (φ : StationaryPolicy1 (shiftedGame G c₀)) :
    φ.ofShifted.toPolicy1 = φ.toPolicy1.ofShifted := by
  rw [StationaryPolicy1.toPolicy1_def, StationaryPolicy1.toPolicy1_def]; rfl

@[simp]
lemma StationaryPolicy2.ofShifted_toPolicy2 {G : RiskSensitiveGame E A B} {c₀ : ℝ}
    (ψ : StationaryPolicy2 (shiftedGame G c₀)) :
    ψ.ofShifted.toPolicy2 = ψ.toPolicy2.ofShifted := by
  rw [StationaryPolicy2.toPolicy2_def, StationaryPolicy2.toPolicy2_def]; rfl

@[simp]
lemma Policy1.ofShifted_toShifted {G : RiskSensitiveGame E A B} (c₀ : ℝ) (π : Policy1 G) :
    (π.toShifted c₀).ofShifted = π := by
  unfold Policy1.toShifted Policy1.ofShifted; rfl

@[simp]
lemma Policy1.toShifted_ofShifted {G : RiskSensitiveGame E A B} {c₀ : ℝ}
    (π : Policy1 (shiftedGame G c₀)) :
    π.ofShifted.toShifted c₀ = π := by
  unfold Policy1.toShifted Policy1.ofShifted; rfl

@[simp]
lemma Policy2.ofShifted_toShifted {G : RiskSensitiveGame E A B} (c₀ : ℝ) (σ : Policy2 G) :
    (σ.toShifted c₀).ofShifted = σ := by
  unfold Policy2.toShifted Policy2.ofShifted; rfl

@[simp]
lemma Policy2.toShifted_ofShifted {G : RiskSensitiveGame E A B} {c₀ : ℝ}
    (σ : Policy2 (shiftedGame G c₀)) :
    σ.ofShifted.toShifted c₀ = σ := by
  unfold Policy2.toShifted Policy2.ofShifted; rfl

/-- Shifting stage costs by a constant preserves Assumption 3.1 (`IsIrreducibleGame`). -/
theorem isIrreducibleGame_shiftedGame (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    IsIrreducibleGame (shiftedGame G c₀) ↔ IsIrreducibleGame G := by
  classical
  rw [isIrreducibleGame_iff_exists_pow_pos, isIrreducibleGame_iff_exists_pow_pos]
  have hk1_to : ∀ (f : DetStationaryPolicy1 G) (i : E) (a : A),
      (f.toShifted c₀).toStationaryPolicy1.kernel i a = f.toStationaryPolicy1.kernel i a := by
    intro f i a
    by_cases ha : a = f.act i
    · subst ha
      exact (DetStationaryPolicy1.toStationaryPolicy1_kernel_self (f.toShifted c₀) i).trans
        (DetStationaryPolicy1.toStationaryPolicy1_kernel_self f i).symm
    · exact (DetStationaryPolicy1.toStationaryPolicy1_kernel_of_ne _ ha).trans
        (DetStationaryPolicy1.toStationaryPolicy1_kernel_of_ne _ ha).symm
  have hk2_to : ∀ (g : DetStationaryPolicy2 G) (i : E) (b : B),
      (g.toShifted c₀).toStationaryPolicy2.kernel i b = g.toStationaryPolicy2.kernel i b := by
    intro g i b
    by_cases hb : b = g.act i
    · subst hb
      exact (DetStationaryPolicy2.toStationaryPolicy2_kernel_self (g.toShifted c₀) i).trans
        (DetStationaryPolicy2.toStationaryPolicy2_kernel_self g i).symm
    · exact (DetStationaryPolicy2.toStationaryPolicy2_kernel_of_ne _ hb).trans
        (DetStationaryPolicy2.toStationaryPolicy2_kernel_of_ne _ hb).symm
  have hk1_of : ∀ (f : DetStationaryPolicy1 (shiftedGame G c₀)) (i : E) (a : A),
      f.toStationaryPolicy1.kernel i a = f.ofShifted.toStationaryPolicy1.kernel i a := by
    intro f i a
    by_cases ha : a = f.act i
    · subst ha
      exact (DetStationaryPolicy1.toStationaryPolicy1_kernel_self f i).trans
        (DetStationaryPolicy1.toStationaryPolicy1_kernel_self f.ofShifted i).symm
    · exact (DetStationaryPolicy1.toStationaryPolicy1_kernel_of_ne _ ha).trans
        (DetStationaryPolicy1.toStationaryPolicy1_kernel_of_ne _ ha).symm
  have hk2_of : ∀ (g : DetStationaryPolicy2 (shiftedGame G c₀)) (i : E) (b : B),
      g.toStationaryPolicy2.kernel i b = g.ofShifted.toStationaryPolicy2.kernel i b := by
    intro g i b
    by_cases hb : b = g.act i
    · subst hb
      exact (DetStationaryPolicy2.toStationaryPolicy2_kernel_self g i).trans
        (DetStationaryPolicy2.toStationaryPolicy2_kernel_self g.ofShifted i).symm
    · exact (DetStationaryPolicy2.toStationaryPolicy2_kernel_of_ne _ hb).trans
        (DetStationaryPolicy2.toStationaryPolicy2_kernel_of_ne _ hb).symm
  refine ⟨fun h f g ↦ ?_, fun h f g ↦ ?_⟩
  · have hmat :
        stationaryTransMatrix (shiftedGame G c₀) (f.toShifted c₀).toStationaryPolicy1
            (g.toShifted c₀).toStationaryPolicy2 =
          stationaryTransMatrix G f.toStationaryPolicy1 g.toStationaryPolicy2 := by
      ext i j
      simp only [stationaryTransMatrix_apply, shiftedGame_admA, shiftedGame_admB,
        shiftedGame_transProb, hk1_to, hk2_to]
    rw [← hmat]; exact h (f.toShifted c₀) (g.toShifted c₀)
  · have hmat :
        stationaryTransMatrix (shiftedGame G c₀) f.toStationaryPolicy1 g.toStationaryPolicy2 =
          stationaryTransMatrix G f.ofShifted.toStationaryPolicy1
            g.ofShifted.toStationaryPolicy2 := by
      ext i j
      simp only [stationaryTransMatrix_apply, shiftedGame_admA, shiftedGame_admB,
        shiftedGame_transProb, hk1_of, hk2_of]
    rw [hmat]; exact h f.ofShifted g.ofShifted

lemma admissibleTriples_shiftedGame_eq (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    admissibleTriples (shiftedGame G c₀) = admissibleTriples G := by
  ext p; simp

lemma maxCost_shiftedGame_eq [Nonempty E] (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    maxCost (shiftedGame G c₀) = maxCost G + c₀ := by
  rw [maxCost_def, maxCost_def]
  simp_rw [admissibleTriples_shiftedGame_eq, shiftedGame_cost]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p hp ↦ ?_
    have h1 := Finset.le_sup' (fun q : E × A × B ↦ G.cost q.1 q.2.1 q.2.2) hp
    linarith
  · obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' (admissibleTriples_nonempty G)
      (fun q : E × A × B ↦ G.cost q.1 q.2.1 q.2.2)
    have h1 := Finset.le_sup' (fun q : E × A × B ↦ G.cost q.1 q.2.1 q.2.2 + c₀) hp
    linarith

lemma minCost_shiftedGame_eq [Nonempty E] (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    minCost (shiftedGame G c₀) = minCost G + c₀ := by
  rw [minCost_def, minCost_def]
  simp_rw [admissibleTriples_shiftedGame_eq, shiftedGame_cost]
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' (admissibleTriples_nonempty G)
      (fun q : E × A × B ↦ G.cost q.1 q.2.1 q.2.2)
    have h1 := Finset.inf'_le (fun q : E × A × B ↦ G.cost q.1 q.2.1 q.2.2 + c₀) hp
    linarith
  · refine Finset.le_inf' _ _ fun p hp ↦ ?_
    have h1 := Finset.inf'_le (fun q : E × A × B ↦ G.cost q.1 q.2.1 q.2.2) hp
    linarith

/-- Stage-cost span $M_c$ is invariant under adding a constant `c₀` to all stage costs. -/
theorem costSpan_shiftedGame_eq [Nonempty E] (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    costSpan (shiftedGame G c₀) = costSpan G := by
  rw [costSpan_def, costSpan_def, maxCost_shiftedGame_eq, minCost_shiftedGame_eq]; ring

lemma avoidanceProb_shiftedGame_eq (G : RiskSensitiveGame E A B) (c₀ : ℝ) (j : E) :
    ∀ (k : ℕ) (i : E), avoidanceProb (shiftedGame G c₀) j k i = avoidanceProb G j k i
  | 0, _ => by rw [avoidanceProb_zero, avoidanceProb_zero]
  | k + 1, i => by
      classical
      rw [avoidanceProb_succ, avoidanceProb_succ]
      simp only [shiftedGame_admA, shiftedGame_admB, shiftedGame_transProb,
        avoidanceProb_shiftedGame_eq G c₀ j k]

lemma bestAnchorReturnRate_shiftedGame_eq [Nonempty E] (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    bestAnchorReturnRate (shiftedGame G c₀) = bestAnchorReturnRate G := by
  simp only [bestAnchorReturnRate_eq, avoidanceProb_shiftedGame_eq]

lemma saddleThreshold_shiftedGame_eq [Nonempty E] (G : RiskSensitiveGame E A B)
    (c₀ eta : ℝ) :
    saddleThreshold (shiftedGame G c₀) eta = saddleThreshold G eta := by
  rw [saddleThreshold_def, saddleThreshold_def, costSpan_shiftedGame_eq]

section ShiftedValues

variable [Finite A] [Finite B]
  [MeasurableSpace E] [MeasurableSingletonClass E]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

lemma pathLaw_shiftedGame_eq (G : RiskSensitiveGame E A B) (c₀ : ℝ) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    pathLaw (shiftedGame G c₀) i (π.toShifted c₀) (σ.toShifted c₀) = pathLaw G i π σ := by
  have hspec := isPathLawSpec_pathLaw G i π σ
  exact IsPathLawSpec.eq_pathLaw
    { isProbabilityMeasure := hspec.isProbabilityMeasure
      init_state_eq_one := hspec.init_state_eq_one
      action_step := fun n h hadm a b ↦ hspec.action_step n h hadm a b
      state_step := fun n h hadm a ha b hb j ↦ hspec.state_step n h hadm a ha b hb j }

lemma expCumCostExpectation_shiftedGame_eq (G : RiskSensitiveGame E A B) (c₀ : ℝ) (i : E)
    (π : Policy1 G) (σ : Policy2 G) (n : ℕ) :
    expCumCostExpectation (shiftedGame G c₀) i (π.toShifted c₀) (σ.toShifted c₀) n =
      Real.exp (G.theta * (n : ℝ) * c₀) * expCumCostExpectation G i π σ n := by
  rw [expCumCostExpectation_def, expCumCostExpectation_def, pathLaw_shiftedGame_eq,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hcum : cumCost (shiftedGame G c₀) n ω = cumCost G n ω + (n : ℝ) * c₀ := by
    simp [cumCost_def, Finset.sum_add_distrib]
  dsimp only
  rw [shiftedGame_theta, hcum, ← Real.exp_add]
  congr 1; ring

lemma riskSensitiveStageRatio_shiftedGame_eq (G : RiskSensitiveGame E A B) (c₀ : ℝ) (i : E)
    (π : Policy1 G) (σ : Policy2 G) {n : ℕ} (hn : 1 ≤ n) :
    riskSensitiveStageRatio (shiftedGame G c₀) i (π.toShifted c₀) (σ.toShifted c₀) n =
      riskSensitiveStageRatio G i π σ n + c₀ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [riskSensitiveStageRatio_def, riskSensitiveStageRatio_def, shiftedGame_theta,
    expCumCostExpectation_shiftedGame_eq,
    Real.log_mul (Real.exp_pos _).ne' (expCumCostExpectation_pos G i π σ n).ne', Real.log_exp]
  field_simp [G.theta_pos.ne', hn_pos.ne']; ring

private lemma real_limsup_add_const (f : ℕ → ℝ)
    (hbdd : IsBoundedUnder (· ≤ ·) Filter.atTop f)
    (hcob : IsCoboundedUnder (· ≤ ·) Filter.atTop f) (c₀ : ℝ) :
    Filter.limsup (fun n ↦ f n + c₀) Filter.atTop = Filter.limsup f Filter.atTop + c₀ := by
  have hbdd' : IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ f n + c₀) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M + c₀, eventually_map.mpr ?_⟩
    filter_upwards [eventually_map.mp hM] with n hn
    linarith
  have hcob' : IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ f n + c₀) := by
    obtain ⟨m, hm⟩ := hcob
    refine ⟨m + c₀, fun a ha ↦ ?_⟩
    have ha' : ∀ᶠ x in Filter.map f Filter.atTop, x ≤ a - c₀ := by
      refine eventually_map.mpr ?_
      filter_upwards [eventually_map.mp ha] with n hn
      linarith
    linarith [hm (a := a - c₀) ha']
  exact ((OrderIso.addRight c₀).limsup_apply hbdd hcob hbdd' hcob').symm

/-- Shifting stage costs by `c₀` shifts the risk-sensitive average cost by `+ c₀`. -/
theorem riskSensitiveAvgCost_shiftedGame_eq (G : RiskSensitiveGame E A B) (c₀ : ℝ) (i : E)
    (π : Policy1 G) (σ : Policy2 G) :
    riskSensitiveAvgCost (shiftedGame G c₀) i (π.toShifted c₀) (σ.toShifted c₀) =
      riskSensitiveAvgCost G i π σ + c₀ := by
  rw [riskSensitiveAvgCost_def, riskSensitiveAvgCost_def,
    Filter.limsup_congr (eventually_atTop.mpr ⟨1, fun _ hn ↦
      riskSensitiveStageRatio_shiftedGame_eq G c₀ i π σ hn⟩),
    real_limsup_add_const (riskSensitiveStageRatio G i π σ)
      (isBoundedUnder_le_riskSensitiveStageRatio G i π σ)
      (isCoboundedUnder_le_riskSensitiveStageRatio G i π σ) c₀]

private def policy1ShiftedEquiv (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    Policy1 G ≃ Policy1 (shiftedGame G c₀) where
  toFun := Policy1.toShifted c₀
  invFun := Policy1.ofShifted
  left_inv := Policy1.ofShifted_toShifted c₀
  right_inv := Policy1.toShifted_ofShifted

private def policy2ShiftedEquiv (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    Policy2 G ≃ Policy2 (shiftedGame G c₀) where
  toFun := Policy2.toShifted c₀
  invFun := Policy2.ofShifted
  left_inv := Policy2.ofShifted_toShifted c₀
  right_inv := Policy2.toShifted_ofShifted

private lemma real_iSup_add_const {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hbdd : BddAbove (Set.range f)) (c : ℝ) :
    (⨆ i, (f i + c)) = (⨆ i, f i) + c := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd' : BddAbove (Set.range fun i ↦ f i + c) :=
    ⟨M + c, by rintro _ ⟨j, rfl⟩; linarith [hM ⟨j, rfl⟩]⟩
  refine le_antisymm (ciSup_le fun i ↦ by linarith [le_ciSup ⟨M, hM⟩ i]) ?_
  have hle : (⨆ i, f i) ≤ (⨆ i, (f i + c)) - c :=
    ciSup_le fun i ↦ by linarith [le_ciSup hbdd' i]
  linarith

private lemma real_iInf_add_const {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hbdd : BddBelow (Set.range f)) (c : ℝ) :
    (⨅ i, (f i + c)) = (⨅ i, f i) + c := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow (Set.range fun i ↦ f i + c) :=
    ⟨m + c, by rintro _ ⟨j, rfl⟩; linarith [hm ⟨j, rfl⟩]⟩
  refine le_antisymm ?_ (le_ciInf fun i ↦ by linarith [ciInf_le ⟨m, hm⟩ i])
  have hle : (⨅ i, (f i + c)) - c ≤ ⨅ i, f i :=
    le_ciInf fun i ↦ by linarith [ciInf_le hbdd' i]
  linarith

lemma upperValue_shiftedGame_eq (G : RiskSensitiveGame E A B) (c₀ : ℝ) (i : E) :
    upperValue (shiftedGame G c₀) i = upperValue G i + c₀ := by
  rw [upperValue_def, upperValue_def, ← (policy1ShiftedEquiv G c₀).iInf_comp]
  have hsup : ∀ π : Policy1 G,
      (⨆ σ : Policy2 (shiftedGame G c₀),
        riskSensitiveAvgCost (shiftedGame G c₀) i (π.toShifted c₀) σ) =
      (⨆ σ : Policy2 G, riskSensitiveAvgCost G i π σ) + c₀ := fun π ↦ by
    rw [← (policy2ShiftedEquiv G c₀).iSup_comp]
    simp_rw [policy2ShiftedEquiv, Equiv.coe_fn_mk, riskSensitiveAvgCost_shiftedGame_eq]
    exact real_iSup_add_const _ (bddAbove_range_riskSensitiveAvgCost_right G i π) c₀
  simp_rw [policy1ShiftedEquiv, Equiv.coe_fn_mk, hsup]
  exact real_iInf_add_const _ (bddBelow_range_iSup_riskSensitiveAvgCost G i) c₀

lemma lowerValue_shiftedGame_eq (G : RiskSensitiveGame E A B) (c₀ : ℝ) (i : E) :
    lowerValue (shiftedGame G c₀) i = lowerValue G i + c₀ := by
  rw [lowerValue_def, lowerValue_def, ← (policy2ShiftedEquiv G c₀).iSup_comp]
  have hinf : ∀ σ : Policy2 G,
      (⨅ π : Policy1 (shiftedGame G c₀),
        riskSensitiveAvgCost (shiftedGame G c₀) i π (σ.toShifted c₀)) =
      (⨅ π : Policy1 G, riskSensitiveAvgCost G i π σ) + c₀ := fun σ ↦ by
    rw [← (policy1ShiftedEquiv G c₀).iInf_comp]
    simp_rw [policy1ShiftedEquiv, Equiv.coe_fn_mk, riskSensitiveAvgCost_shiftedGame_eq]
    exact real_iInf_add_const _ (bddBelow_range_riskSensitiveAvgCost_left G i σ) c₀
  simp_rw [policy2ShiftedEquiv, Equiv.coe_fn_mk, hinf]
  exact real_iSup_add_const _ (bddAbove_range_iInf_riskSensitiveAvgCost G i) c₀

/-- Existence of the game value is invariant under constant cost shifts. -/
theorem hasGameValue_shiftedGame_iff (G : RiskSensitiveGame E A B) (c₀ : ℝ) :
    HasGameValue (shiftedGame G c₀) ↔ HasGameValue G := by
  simp only [hasGameValue_def, lowerValue_shiftedGame_eq, upperValue_shiftedGame_eq,
    add_left_inj]

lemma gameValue_shiftedGame_eq (G : RiskSensitiveGame E A B) (c₀ : ℝ) (i : E) :
    gameValue (shiftedGame G c₀) i = gameValue G i + c₀ :=
  upperValue_shiftedGame_eq G c₀ i

/-- A policy pair is an $\varepsilon$-saddle point of `shiftedGame G c₀` if and only if its
transport back to `G` is an $\varepsilon$-saddle point of `G`. -/
theorem isEpsSaddlePoint_shiftedGame_iff (G : RiskSensitiveGame E A B) (c₀ ε : ℝ)
    (π : Policy1 (shiftedGame G c₀)) (σ : Policy2 (shiftedGame G c₀)) :
    IsEpsSaddlePoint (shiftedGame G c₀) ε π σ ↔
      IsEpsSaddlePoint G ε π.ofShifted σ.ofShifted := by
  simp only [isEpsSaddlePoint_iff, isEpsOptimal1_iff, isEpsOptimal2_iff, gameValue_shiftedGame_eq]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i σ' ↦ ?_, fun i π' ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i σ' ↦ ?_, fun i π' ↦ ?_⟩⟩
  · have h := h1 i (σ'.toShifted c₀)
    have hπ : π = π.ofShifted.toShifted c₀ := (Policy1.toShifted_ofShifted π).symm
    rw [hπ, riskSensitiveAvgCost_shiftedGame_eq] at h; linarith
  · have h := h2 i (π'.toShifted c₀)
    have hσ : σ = σ.ofShifted.toShifted c₀ := (Policy2.toShifted_ofShifted σ).symm
    rw [hσ, riskSensitiveAvgCost_shiftedGame_eq] at h; linarith
  · have h := h1 i σ'.ofShifted
    have hπ : π = π.ofShifted.toShifted c₀ := (Policy1.toShifted_ofShifted π).symm
    have hσ : σ' = σ'.ofShifted.toShifted c₀ := (Policy2.toShifted_ofShifted σ').symm
    rw [hπ, hσ, riskSensitiveAvgCost_shiftedGame_eq]; linarith
  · have h := h2 i π'.ofShifted
    have hπ : π' = π'.ofShifted.toShifted c₀ := (Policy1.toShifted_ofShifted π').symm
    have hσ : σ = σ.ofShifted.toShifted c₀ := (Policy2.toShifted_ofShifted σ).symm
    rw [hπ, hσ, riskSensitiveAvgCost_shiftedGame_eq]; linarith

/-- A policy pair is a saddle point of `shiftedGame G c₀` if and only if its transport back to `G`
is a saddle point of `G`. -/
theorem isSaddlePoint_shiftedGame_iff (G : RiskSensitiveGame E A B) (c₀ : ℝ)
    (π : Policy1 (shiftedGame G c₀)) (σ : Policy2 (shiftedGame G c₀)) :
    IsSaddlePoint (shiftedGame G c₀) π σ ↔ IsSaddlePoint G π.ofShifted σ.ofShifted :=
  isEpsSaddlePoint_shiftedGame_iff G c₀ 0 π σ

theorem isEpsValueApprox_shiftedGame_iff [Nonempty E] (G : RiskSensitiveGame E A B)
    (c₀ ε r : ℝ) :
    IsEpsValueApprox (shiftedGame G c₀) ε r ↔ IsEpsValueApprox G ε (r - c₀) := by
  simp only [isEpsValueApprox_iff_forall, gameValue_shiftedGame_eq]
  refine forall_congr' fun i ↦ ?_
  have heq : gameValue G i + c₀ - r = gameValue G i - (r - c₀) := by ring
  rw [heq]

/-- Any irreducible risk-sensitive stochastic game on finite state/action spaces admits a game
value and a stationary saddle point, even when stage costs are signed, by shifting costs by
`-minCost G`. -/
theorem shiftedGame_hasGameValue_and_saddle [Nonempty E]
    (G : RiskSensitiveGame E A B) (hirr : IsIrreducibleGame G) :
    HasGameValue G ∧
      ∃ (φ_star : StationaryPolicy1 G) (ψ_star : StationaryPolicy2 G),
        IsSaddlePoint G φ_star.toPolicy1 ψ_star.toPolicy2 := by
  generalize hc₀ : -minCost G = c₀
  have hc_nonneg : IsNonnegCost (shiftedGame G c₀) := by
    rw [isNonnegCost_iff]
    intro i a ha b hb
    rw [shiftedGame_cost]
    have hmin := minCost_le_cost G ha hb
    linarith
  have hirr' : IsIrreducibleGame (shiftedGame G c₀) :=
    (isIrreducibleGame_shiftedGame G c₀).mpr hirr
  obtain ⟨hval', _, φ', ψ', hsad'⟩ := pro_value_gameValue_and_saddle hirr' hc_nonneg
  have hsad : IsSaddlePoint G φ'.ofShifted.toPolicy1 ψ'.ofShifted.toPolicy2 := by
    rw [StationaryPolicy1.ofShifted_toPolicy1, StationaryPolicy2.ofShifted_toPolicy2]
    exact (isSaddlePoint_shiftedGame_iff G c₀ φ'.toPolicy1 ψ'.toPolicy2).mp hsad'
  exact ⟨(hasGameValue_shiftedGame_iff G c₀).mp hval', φ'.ofShifted, ψ'.ofShifted, hsad⟩

/-- Algorithm 1 and Algorithm 2 guarantees transfer from a nonnegative cost-shifted game
`shiftedGame G c₀` back to the original game `G` with signed stage costs. -/
theorem algo2SaddlePair_isEpsSaddlePoint_of_shifted [Nonempty E] [DecidableEq E]
    {G : RiskSensitiveGame E A B} {c₀ : ℝ}
    (hirr : IsIrreducibleGame (shiftedGame G c₀)) (hc : IsNonnegCost (shiftedGame G c₀))
    (hspan : 0 < costSpan G) {ε : ℝ} (hε : 0 < ε)
    (htheta :
      bestAnchorReturnRate G < 1 → G.theta < saddleThreshold G (bestAnchorReturnRate G)) :
    IsEpsValueApprox G ε (algo1Value (shiftedGame G c₀) ε - c₀) ∧
      IsEpsSaddlePoint G ε
        (algo2SaddlePair (shiftedGame G c₀) ε).1.ofShifted.toPolicy1
        (algo2SaddlePair (shiftedGame G c₀) ε).2.ofShifted.toPolicy2 := by
  have hspan' : 0 < costSpan (shiftedGame G c₀) := by rwa [costSpan_shiftedGame_eq]
  have htheta' :
      bestAnchorReturnRate (shiftedGame G c₀) < 1 →
        (shiftedGame G c₀).theta <
          saddleThreshold (shiftedGame G c₀) (bestAnchorReturnRate (shiftedGame G c₀)) := by
    rw [bestAnchorReturnRate_shiftedGame_eq, saddleThreshold_shiftedGame_eq, shiftedGame_theta]
    exact htheta
  obtain ⟨_, _, hval⟩ := algo1Value_spec hirr hc hε
  have hsad := algo2SaddlePair_isEpsSaddlePoint hirr hc hspan' hε htheta'
  rw [isEpsValueApprox_shiftedGame_iff] at hval
  rw [isEpsSaddlePoint_shiftedGame_iff] at hsad
  exact ⟨hval, hsad⟩

end ShiftedValues

end CostShift

end Papers.arxiv_2505_04546
