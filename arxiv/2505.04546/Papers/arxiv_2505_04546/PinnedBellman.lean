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

public import Papers.arxiv_2505_04546.ValueApproximation

/-!
# Pinned Shapley Bellman Operator and Saddle Horizon Parameters

This module formalizes the foundational definitions and preliminary bounds in Section 4 of the
paper: Proposition 4.1 (approximate Perron-Shapley eigenvector verification of $\varepsilon$-saddle
points), LP optimality characterization of minimax selectors, anchor-state escape rates
$\eta(i_*)$ and optimal anchor selection $i_*$, the risk-sensitivity threshold, block horizon
$k_\varepsilon$ and total step count $N_\varepsilon = k_\varepsilon |E|$, and the pinned Shapley
Bellman iterates $U_n^\rho$.

## Main declarations

* `Papers.arxiv_2505_04546.pro_var_sd`: approximate eigenvector $\varepsilon$-saddle point
  verification (Proposition 4.1).
* `Papers.arxiv_2505_04546.isMinimaxSelector_of_lpOptimal`: minimax selector characterization
  from Primal and Dual LP optimality.
* `Papers.arxiv_2505_04546.anchorReturnRate`, `Papers.arxiv_2505_04546.bestAnchorState`,
  `Papers.arxiv_2505_04546.bestAnchorReturnRate`: anchor-state $|E|$-step return rates and
  optimal anchor state $i_*$.
* `Papers.arxiv_2505_04546.saddleThreshold`, `Papers.arxiv_2505_04546.saddleBlockSteps`,
  `Papers.arxiv_2505_04546.saddleTotalSteps`: risk-sensitivity threshold and horizon parameters
  $k_\varepsilon$ and $N_\varepsilon$.
* `Papers.arxiv_2505_04546.pinnedIter`: pinned Shapley Bellman iterates $U_n^\rho$ anchored at
  $i_* \in E$.

## Source correspondence

* Proposition `\label{var-sd}` (Section 4): `pro_var_sd`.
* Equations `\label{l-var}`, and `\label{defn-UU}`
  (Section 4): `anchorReturnRate`, `bestAnchorState`, `bestAnchorReturnRate`, `saddleThreshold`,
  `saddleBlockSteps`, `saddleTotalSteps`, `pinnedIter`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2505_04546

/-! ### Proposition 4.1 and LP optimality characterization -/

section SaddlePropAndLP

variable {E A B : Type*} [Fintype E]

/-- **Proposition 4.1**: if $h : E \to \mathbb{R}$ satisfies
$h \le h^* \le e^{\theta \varepsilon} h$ for a strictly positive Perron-Shapley eigenvector $h^*$,
then any minimax selector $(\varphi_h, \psi_h)$ of $h$ is an $\varepsilon$-saddle point. -/
theorem pro_var_sd [Nonempty E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {G : RiskSensitiveGame E A B} (hc : IsNonnegCost G)
    {ε : ℝ} (hε : 0 ≤ ε)
    {h_star : E → ℝ} (hh_star_pos : h_star ∈ posFuncs E)
    (heig : IsShapleySolution G (perronRoot G) h_star)
    {h : E → ℝ}
    (hbound : ∀ i : E, h i ≤ h_star i ∧ h_star i ≤ Real.exp (G.theta * ε) * h i)
    {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G}
    (hsel : IsMinimaxSelector G h φ ψ) :
    IsEpsSaddlePoint G ε φ.toPolicy1 ψ.toPolicy2 := by
  have hh_pos : h ∈ posFuncs E := fun i ↦ by
    have h1 := (hh_star_pos i).trans_le (hbound i).2
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h1
  exact (isEpsSaddlePoint_of_approx_shapleyEigenvec hc hε hh_star_pos heig hh_pos hbound hsel).2.2

lemma probDistSet_nonempty {α : Type*} {s : Finset α} (hs : s.Nonempty) :
    (probDistSet s).Nonempty := by
  classical
  obtain ⟨a, ha⟩ := hs
  exact ⟨diracDist a, isProbDistOn_diracDist ha⟩

lemma bddAbove_shapleyStageOp_of_probDist (G : RiskSensitiveGame E A B) (h : E → ℝ)
    (i : E) {μ : A → ℝ} (hμ : μ ∈ probDistSet (G.admA i)) :
    BddAbove ((fun ν : B → ℝ ↦ shapleyStageOp G μ ν h i) '' probDistSet (G.admB i)) := by
  refine ⟨∑ a ∈ G.admA i, ∑ b ∈ G.admB i, |shapleyStageKernel G h i a b|, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  dsimp only
  rw [shapleyStageOp_apply]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  calc shapleyStageKernel G h i a b * μ a * ν b
      ≤ |shapleyStageKernel G h i a b * μ a * ν b| := le_abs_self _
    _ = |shapleyStageKernel G h i a b| * μ a * ν b := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hμ.nonneg a), abs_of_nonneg (hν.nonneg b)]
    _ ≤ |shapleyStageKernel G h i a b| :=
        (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hμ.nonneg a)) (hν.le_one b)).trans
          (mul_le_of_le_one_right (abs_nonneg _) (hμ.le_one a))

lemma bddBelow_shapleyStageOp_of_probDist (G : RiskSensitiveGame E A B) (h : E → ℝ)
    (i : E) {ν : B → ℝ} (hν : ν ∈ probDistSet (G.admB i)) :
    BddBelow ((fun μ : A → ℝ ↦ shapleyStageOp G μ ν h i) '' probDistSet (G.admA i)) := by
  refine ⟨-(∑ a ∈ G.admA i, ∑ b ∈ G.admB i, |shapleyStageKernel G h i a b|), ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only
  rw [shapleyStageOp_apply]
  refine neg_le_of_abs_le ?_
  refine (Finset.abs_sum_le_sum_abs
      (fun a ↦ ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * μ a * ν b) (G.admA i)).trans
    (Finset.sum_le_sum fun a _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs
      (fun b ↦ shapleyStageKernel G h i a b * μ a * ν b) (G.admB i)).trans
    (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (hμ.nonneg a), abs_of_nonneg (hν.nonneg b)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hμ.nonneg a)) (hν.le_one b)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hμ.le_one a))

/-- Any pair of stationary policies solving the Primal and Dual linear programs at every state
$i \in E$ forms a minimax selector of $h$. -/
theorem isMinimaxSelector_of_lpOptimal (G : RiskSensitiveGame E A B) (h : E → ℝ)
    {w v : E → ℝ} {φ : StationaryPolicy1 G} {ψ : StationaryPolicy2 G}
    (hprimal : ∀ i : E, IsPrimalLPOptimal G h i (w i) (φ.kernel i))
    (hdual : ∀ i : E, IsDualLPOptimal G h i (v i) (ψ.kernel i)) :
    IsMinimaxSelector G h φ ψ := by
  obtain ⟨φ₀, ψ₀, _, hprimal₀, hdual₀⟩ := exists_isMinimaxSelector_and_lpOptimal G h
  rw [isMinimaxSelector_iff]
  intro i
  obtain ⟨hp_feas, hp_opt⟩ := isPrimalLPOptimal_iff.mp (hprimal i)
  obtain ⟨hp₀_feas, hp₀_opt⟩ := isPrimalLPOptimal_iff.mp (hprimal₀ i)
  obtain ⟨hd_feas, hd_opt⟩ := isDualLPOptimal_iff.mp (hdual i)
  obtain ⟨hd₀_feas, hd₀_opt⟩ := isDualLPOptimal_iff.mp (hdual₀ i)
  have hw_eq : w i = shapleyOp G h i :=
    le_antisymm (hp_opt (shapleyOp G h i) (φ₀.kernel i) hp₀_feas)
      (hp₀_opt (w i) (φ.kernel i) hp_feas)
  have hv_eq : v i = shapleyOp G h i :=
    le_antisymm (hd₀_opt (v i) (ψ.kernel i) hd_feas)
      (hd_opt (shapleyOp G h i) (ψ₀.kernel i) hd₀_feas)
  have hprimal_row : ∀ b ∈ G.admB i,
      ∑ a ∈ G.admA i, shapleyStageKernel G h i a b * φ.kernel i a ≤ shapleyOp G h i :=
    hw_eq ▸ (isPrimalLPFeasible_iff.mp hp_feas).2
  have hdual_col : ∀ a ∈ G.admA i,
      shapleyOp G h i ≤ ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * ψ.kernel i b :=
    hv_eq ▸ (isDualLPFeasible_iff.mp hd_feas).2
  have hsup_le :
      sSup ((fun ν ↦ shapleyStageOp G (φ.kernel i) ν h i) '' probDistSet (G.admB i)) ≤
        shapleyOp G h i := by
    refine csSup_le ((probDistSet_nonempty (G.admB_nonempty i)).image _) ?_
    rintro _ ⟨ν, hν, rfl⟩
    dsimp only
    rw [shapleyStageOp_apply, Finset.sum_comm]
    calc ∑ b ∈ G.admB i, ∑ a ∈ G.admA i, shapleyStageKernel G h i a b * φ.kernel i a * ν b
        = ∑ b ∈ G.admB i,
            (∑ a ∈ G.admA i, shapleyStageKernel G h i a b * φ.kernel i a) * ν b :=
          Finset.sum_congr rfl fun b _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ b ∈ G.admB i, shapleyOp G h i * ν b :=
          Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right (hprimal_row b hb) (hν.nonneg b)
      _ = shapleyOp G h i := by rw [← Finset.mul_sum, hν.sum_mem_eq_one, mul_one]
  have hle_sup :
      shapleyOp G h i ≤
        sSup ((fun ν ↦ shapleyStageOp G (φ.kernel i) ν h i) '' probDistSet (G.admB i)) := by
    rw [shapleyOp_apply]
    exact csInf_le ⟨-(∑ a ∈ G.admA i, ∑ b ∈ G.admB i, |shapleyStageKernel G h i a b|), by
        rintro _ ⟨μ, hμ, rfl⟩
        obtain ⟨ν₀, hν₀⟩ := probDistSet_nonempty (G.admB_nonempty i)
        refine le_trans ?_ (le_csSup (bddAbove_shapleyStageOp_of_probDist G h i hμ) ⟨ν₀, hν₀, rfl⟩)
        dsimp only
        rw [shapleyStageOp_apply]
        refine neg_le_of_abs_le ?_
        refine (Finset.abs_sum_le_sum_abs
            (fun a ↦ ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * μ a * ν₀ b) (G.admA i)).trans
          (Finset.sum_le_sum fun a _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs
            (fun b ↦ shapleyStageKernel G h i a b * μ a * ν₀ b) (G.admB i)).trans
          (Finset.sum_le_sum fun b _ ↦ ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hμ.nonneg a), abs_of_nonneg (hν₀.nonneg b)]
        exact (mul_le_of_le_one_right
            (mul_nonneg (abs_nonneg _) (hμ.nonneg a)) (hν₀.le_one b)).trans
          (mul_le_of_le_one_right (abs_nonneg _) (hμ.le_one a))⟩
      ⟨φ.kernel i, φ.isProbDistOn i, rfl⟩
  have hinf_ge :
      shapleyOp G h i ≤
        sInf ((fun μ ↦ shapleyStageOp G μ (ψ.kernel i) h i) '' probDistSet (G.admA i)) := by
    refine le_csInf ((probDistSet_nonempty (G.admA_nonempty i)).image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    rw [shapleyStageOp_apply]
    calc shapleyOp G h i
        = ∑ a ∈ G.admA i, shapleyOp G h i * μ a := by
          rw [← Finset.mul_sum, hμ.sum_mem_eq_one, mul_one]
      _ ≤ ∑ a ∈ G.admA i,
            (∑ b ∈ G.admB i, shapleyStageKernel G h i a b * ψ.kernel i b) * μ a :=
          Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right (hdual_col a ha) (hμ.nonneg a)
      _ = ∑ a ∈ G.admA i, ∑ b ∈ G.admB i, shapleyStageKernel G h i a b * μ a * ψ.kernel i b :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hinf_le :
      sInf ((fun μ ↦ shapleyStageOp G μ (ψ.kernel i) h i) '' probDistSet (G.admA i)) ≤
        shapleyOp G h i := by
    rw [shapleyOp_apply]
    refine le_csInf ((probDistSet_nonempty (G.admA_nonempty i)).image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact (csInf_le (bddBelow_shapleyStageOp_of_probDist G h i (ψ.isProbDistOn i))
      ⟨μ, hμ, rfl⟩).trans
      (le_csSup (bddAbove_shapleyStageOp_of_probDist G h i hμ) ⟨ψ.kernel i, ψ.isProbDistOn i, rfl⟩)
  have hsup_eq :
      sSup ((fun ν ↦ shapleyStageOp G (φ.kernel i) ν h i) '' probDistSet (G.admB i)) =
        shapleyOp G h i := le_antisymm hsup_le hle_sup
  have hinf_eq :
      sInf ((fun μ ↦ shapleyStageOp G μ (ψ.kernel i) h i) '' probDistSet (G.admA i)) =
        shapleyOp G h i := le_antisymm hinf_le hinf_ge
  have hstage_eq : shapleyStageOp G (φ.kernel i) (ψ.kernel i) h i = shapleyOp G h i :=
    le_antisymm
      (hsup_eq ▸ le_csSup (bddAbove_shapleyStageOp_of_probDist G h i (φ.isProbDistOn i))
        ⟨ψ.kernel i, ψ.isProbDistOn i, rfl⟩)
      (hinf_eq ▸ csInf_le (bddBelow_shapleyStageOp_of_probDist G h i (ψ.isProbDistOn i))
        ⟨φ.kernel i, φ.isProbDistOn i, rfl⟩)
  exact ⟨hsup_eq.symm, hinf_eq.symm, hstage_eq.symm⟩

end SaddlePropAndLP

/-! ### Anchor-state escape rates, horizon parameters, and pinned Bellman iterates -/

section AnchorHorizonAndPinnedIter

variable {E A B : Type*} [Fintype E]

/-- Anchor-state escape rate $\eta(i_*) := 1 - \max_{i \in E} V_{|E|}^{i_*}(i)$ measuring the
worst-case $|E|$-step return probability to anchor state $i_* \in E$. -/
@[expose] noncomputable def anchorReturnRate [Nonempty E]
    (G : RiskSensitiveGame E A B) (i_star : E) : ℝ :=
  1 - Finset.univ.sup' Finset.univ_nonempty (fun i : E ↦ avoidanceProb G i_star (Fintype.card E) i)

lemma anchorReturnRate_def [Nonempty E] (G : RiskSensitiveGame E A B) (i_star : E) :
    anchorReturnRate G i_star =
      1 - Finset.univ.sup' Finset.univ_nonempty
        (fun i : E ↦ avoidanceProb G i_star (Fintype.card E) i) := rfl

lemma one_sub_anchorReturnRate_eq [Nonempty E] (G : RiskSensitiveGame E A B) (i_star : E) :
    1 - anchorReturnRate G i_star =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : E ↦ avoidanceProb G i_star (Fintype.card E) i) := by
  rw [anchorReturnRate_def, sub_sub_cancel]

lemma avoidanceProb_card_le_one_sub_anchorReturnRate [Nonempty E]
    (G : RiskSensitiveGame E A B) (i_star i : E) :
    avoidanceProb G i_star (Fintype.card E) i ≤ 1 - anchorReturnRate G i_star := by
  rw [one_sub_anchorReturnRate_eq]
  exact Finset.le_sup' (fun j : E ↦ avoidanceProb G i_star (Fintype.card E) j) (Finset.mem_univ i)

lemma anchorReturnRate_nonneg [Nonempty E] (G : RiskSensitiveGame E A B) (i_star : E) :
    0 ≤ anchorReturnRate G i_star := by
  rw [anchorReturnRate_def, sub_nonneg]
  exact Finset.sup'_le _ _ fun i _ ↦ avoidanceProb_le_one G i_star (Fintype.card E) i

lemma anchorReturnRate_le_one [Nonempty E] (G : RiskSensitiveGame E A B) (i_star : E) :
    anchorReturnRate G i_star ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty E›
  rw [anchorReturnRate_def, sub_le_self_iff]
  exact (avoidanceProb_nonneg G i_star (Fintype.card E) i₀).trans
    (Finset.le_sup' (fun i : E ↦ avoidanceProb G i_star (Fintype.card E) i) (Finset.mem_univ i₀))

/-- The global irreducibility coefficient bounds every anchor-state return rate from below:
$\gamma \le \eta(i_*)$ for all $i_* \in E$. -/
theorem irreducibilityCoeff_le_anchorReturnRate [Nonempty E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (G : RiskSensitiveGame E A B) (i_star : E) :
    irreducibilityCoeff G ≤ anchorReturnRate G i_star := by
  rw [irreducibilityCoeff_eq_one_sub_max_avoidanceProb, anchorReturnRate_def]
  refine sub_le_sub_left (Finset.sup'_le _ _ fun i _ ↦ ?_) (1 : ℝ)
  exact Finset.le_sup' (fun ij : E × E ↦ avoidanceProb G ij.2 (Fintype.card E) ij.1)
    (Finset.mem_univ (i, i_star))

lemma anchorReturnRate_pos_of_isIrreducibleGame [Nonempty E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {G : RiskSensitiveGame E A B} (hirr : IsIrreducibleGame G) (i_star : E) :
    0 < anchorReturnRate G i_star :=
  ((isIrreducibleGame_iff_irreducibilityCoeff_pos G).mp hirr).trans_le
    (irreducibilityCoeff_le_anchorReturnRate G i_star)

/-- Optimal anchor state $i_* := \arg\min_{j \in E} \max_{i \in E} V_{|E|}^j(i)$ maximizing the
$|E|$-step return rate (Corollary 4.1 / Algorithm 2 Step 1). -/
noncomputable def bestAnchorState [Nonempty E] (G : RiskSensitiveGame E A B) : E :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : E ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun i : E ↦ avoidanceProb G j (Fintype.card E) i))).choose

lemma bestAnchorState_spec [Nonempty E] (G : RiskSensitiveGame E A B) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun j : E ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i : E ↦ avoidanceProb G j (Fintype.card E) i)) =
    Finset.univ.sup' Finset.univ_nonempty
      (fun i : E ↦ avoidanceProb G (bestAnchorState G) (Fintype.card E) i) :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : E ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun i : E ↦ avoidanceProb G j (Fintype.card E) i))).choose_spec.2

/-- Optimal anchor-state return rate $\eta := 1 - \max_{i \in E} V_{|E|}^{i_*}(i)$ at
`bestAnchorState G` (Corollary 4.1 / Algorithm 2 Step 1). -/
@[expose] noncomputable def bestAnchorReturnRate [Nonempty E] (G : RiskSensitiveGame E A B) : ℝ :=
  anchorReturnRate G (bestAnchorState G)

lemma bestAnchorReturnRate_def [Nonempty E] (G : RiskSensitiveGame E A B) :
    bestAnchorReturnRate G = anchorReturnRate G (bestAnchorState G) := rfl

lemma bestAnchorReturnRate_eq [Nonempty E] (G : RiskSensitiveGame E A B) :
    bestAnchorReturnRate G =
      1 - Finset.univ.inf' Finset.univ_nonempty
        (fun j : E ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun i : E ↦ avoidanceProb G j (Fintype.card E) i)) := by
  rw [bestAnchorReturnRate_def, anchorReturnRate_def, bestAnchorState_spec]

theorem anchorReturnRate_le_bestAnchorReturnRate [Nonempty E]
    (G : RiskSensitiveGame E A B) (i_star : E) :
    anchorReturnRate G i_star ≤ bestAnchorReturnRate G := by
  rw [anchorReturnRate_def, bestAnchorReturnRate_eq]
  refine sub_le_sub_left ?_ (1 : ℝ)
  exact Finset.inf'_le
    (fun j : E ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun i : E ↦ avoidanceProb G j (Fintype.card E) i))
    (Finset.mem_univ i_star)

theorem irreducibilityCoeff_le_bestAnchorReturnRate [Nonempty E] [Finite A] [Finite B]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (G : RiskSensitiveGame E A B) :
    irreducibilityCoeff G ≤ bestAnchorReturnRate G :=
  irreducibilityCoeff_le_anchorReturnRate G (bestAnchorState G)

lemma bestAnchorReturnRate_le_one [Nonempty E] (G : RiskSensitiveGame E A B) :
    bestAnchorReturnRate G ≤ 1 :=
  anchorReturnRate_le_one G (bestAnchorState G)

/-- Risk-sensitivity threshold $\frac{-\ln(1 - \eta)}{|E| M_c}$ ensuring contraction of the
$|E|$-step pinned Bellman map when $\eta < 1$. -/
@[expose] noncomputable def saddleThreshold [Nonempty E]
    (G : RiskSensitiveGame E A B) (eta : ℝ) : ℝ :=
  -Real.log (1 - eta) / ((Fintype.card E : ℝ) * costSpan G)

lemma saddleThreshold_def [Nonempty E] (G : RiskSensitiveGame E A B) (eta : ℝ) :
    saddleThreshold G eta = -Real.log (1 - eta) / ((Fintype.card E : ℝ) * costSpan G) := rfl

lemma exp_mul_one_sub_lt_one_of_lt_saddleThreshold [Nonempty E]
    {G : RiskSensitiveGame E A B} (hspan : 0 < costSpan G) {eta : ℝ}
    (heta_pos : 0 < eta) (heta_le : eta ≤ 1)
    (htheta : eta < 1 → G.theta < saddleThreshold G eta) :
    Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) * (1 - eta) < 1 := by
  rcases eq_or_lt_of_le heta_le with rfl | heta_lt
  · simp
  · have h1m_pos : 0 < 1 - eta := sub_pos.mpr heta_lt
    have hden_pos : 0 < (Fintype.card E : ℝ) * costSpan G :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hspan
    have hlt := htheta heta_lt
    rw [saddleThreshold_def, lt_div_iff₀ hden_pos] at hlt
    have hsum_neg : G.theta * (Fintype.card E : ℝ) * costSpan G + Real.log (1 - eta) < 0 := by
      linarith
    calc Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) * (1 - eta)
        = Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G + Real.log (1 - eta)) := by
          rw [Real.exp_add, Real.exp_log h1m_pos]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hsum_neg
      _ = 1 := Real.exp_zero

/-- Block iteration count $k_\varepsilon \ge 1$ (`\label{l-var}` / Algorithm 2 Step 1):
$k_\varepsilon = 1$ when $\eta = 1$, and otherwise the smallest positive integer exceeding
$\frac{\ln \eta + \ln(1 - (1 - \eta)e^{\theta |E| M_c}) + \ln(e^{\theta \varepsilon / 2} - 1) -
2\theta |E| M_c}{\theta |E| M_c + \ln(1 - \eta)}$. -/
@[expose] noncomputable def saddleBlockSteps [Nonempty E] (G : RiskSensitiveGame E A B)
    (eta ε : ℝ) : ℕ :=
  if 1 ≤ eta then 1
  else
    max 1
      (Nat.floor
          ((Real.log eta +
                Real.log (1 - (1 - eta) * Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G)) +
                Real.log (Real.exp (G.theta * ε / 2) - 1) -
                2 * G.theta * (Fintype.card E : ℝ) * costSpan G) /
              (G.theta * (Fintype.card E : ℝ) * costSpan G + Real.log (1 - eta))) +
        1)

lemma saddleBlockSteps_def [Nonempty E] (G : RiskSensitiveGame E A B) (eta ε : ℝ) :
    saddleBlockSteps G eta ε =
      if 1 ≤ eta then 1
      else
        max 1
          (Nat.floor
              ((Real.log eta +
                    Real.log
                      (1 - (1 - eta) * Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G)) +
                    Real.log (Real.exp (G.theta * ε / 2) - 1) -
                    2 * G.theta * (Fintype.card E : ℝ) * costSpan G) /
                  (G.theta * (Fintype.card E : ℝ) * costSpan G + Real.log (1 - eta))) +
            1) := rfl

lemma one_le_saddleBlockSteps [Nonempty E] (G : RiskSensitiveGame E A B) (eta ε : ℝ) :
    1 ≤ saddleBlockSteps G eta ε := by
  rw [saddleBlockSteps_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left 1 _

lemma saddleBlockSteps_contract_bound [Nonempty E]
    {G : RiskSensitiveGame E A B} (hspan : 0 < costSpan G) {eta ε : ℝ}
    (heta_pos : 0 < eta) (heta_le : eta ≤ 1) (hε : 0 < ε)
    (htheta : eta < 1 → G.theta < saddleThreshold G eta) :
    (Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) * (1 - eta)) ^
        saddleBlockSteps G eta ε *
      Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G) ≤
    eta * Real.exp (-G.theta * (Fintype.card E : ℝ) * costSpan G) *
      (1 - (1 - eta) * Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G)) *
      (Real.exp (G.theta * ε / 2) - 1) := by
  have hexp_half_pos : 0 < Real.exp (G.theta * ε / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos G.theta_pos hε) zero_lt_two))
  rcases eq_or_lt_of_le heta_le with rfl | heta_lt
  · have hk1 : saddleBlockSteps G 1 ε = 1 := by
      rw [saddleBlockSteps_def, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
    rw [hk1]
    simp only [sub_self, mul_zero, pow_one, zero_mul, one_mul, sub_zero, mul_one]
    exact mul_nonneg (Real.exp_pos _).le hexp_half_pos.le
  · have hnot : ¬(1 ≤ eta) := not_le.mpr heta_lt
    have h1m_pos : 0 < 1 - eta := sub_pos.mpr heta_lt
    have hden_pos : 0 < (Fintype.card E : ℝ) * costSpan G :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hspan
    have hlt_thresh := htheta heta_lt
    rw [saddleThreshold_def, lt_div_iff₀ hden_pos] at hlt_thresh
    let M : ℝ := G.theta * (Fintype.card E : ℝ) * costSpan G
    let den : ℝ := M + Real.log (1 - eta)
    have hden_neg : den < 0 := by dsimp [den, M]; linarith
    have h1m_exp_pos : 0 < 1 - (1 - eta) * Real.exp M := by
      have hprod := exp_mul_one_sub_lt_one_of_lt_saddleThreshold hspan heta_pos heta_le htheta
      dsimp [M]
      linarith
    let num : ℝ :=
      Real.log eta + Real.log (1 - (1 - eta) * Real.exp M) +
        Real.log (Real.exp (G.theta * ε / 2) - 1) - 2 * M
    have hk_gt : num / den < (saddleBlockSteps G eta ε : ℝ) := by
      have hk_eq : saddleBlockSteps G eta ε = max 1 (Nat.floor (num / den) + 1) := by
        rw [saddleBlockSteps_def, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
        dsimp [num, den, M]
        ring_nf
      have hfloor_lt : num / den < ((Nat.floor (num / den) + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one (num / den)
      rw [hk_eq]
      exact hfloor_lt.trans_le (Nat.cast_le.mpr (le_max_right 1 _))
    have hmul_lt : (saddleBlockSteps G eta ε : ℝ) * den < num :=
      (div_lt_iff_of_neg hden_neg).mp hk_gt
    have hexp_lt : Real.exp ((saddleBlockSteps G eta ε : ℝ) * den) < Real.exp num :=
      Real.exp_lt_exp.mpr hmul_lt
    have hlhs_eq :
        Real.exp ((saddleBlockSteps G eta ε : ℝ) * den) =
          (Real.exp M * (1 - eta)) ^ saddleBlockSteps G eta ε := by
      rw [Real.exp_nat_mul]
      congr 1
      dsimp [den]
      rw [Real.exp_add, Real.exp_log h1m_pos]
    have hrhs_eq :
        Real.exp num =
          eta * (1 - (1 - eta) * Real.exp M) * (Real.exp (G.theta * ε / 2) - 1) *
            Real.exp (-2 * M) := by
      dsimp [num]
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log heta_pos,
        Real.exp_log h1m_exp_pos, Real.exp_log hexp_half_pos, neg_mul]
    rw [hlhs_eq, hrhs_eq] at hexp_lt
    have hstep := mul_le_mul_of_nonneg_right hexp_lt.le (Real.exp_pos M).le
    refine hstep.trans_eq ?_
    calc eta * (1 - (1 - eta) * Real.exp M) * (Real.exp (G.theta * ε / 2) - 1) *
          Real.exp (-2 * M) * Real.exp M
        = eta * (Real.exp (-2 * M) * Real.exp M) * (1 - (1 - eta) * Real.exp M) *
            (Real.exp (G.theta * ε / 2) - 1) := by ring
      _ = eta * Real.exp (-G.theta * (Fintype.card E : ℝ) * costSpan G) *
            (1 - (1 - eta) * Real.exp (G.theta * (Fintype.card E : ℝ) * costSpan G)) *
            (Real.exp (G.theta * ε / 2) - 1) := by
          rw [← Real.exp_add]
          have hexp_m : -2 * M + M = -G.theta * (Fintype.card E : ℝ) * costSpan G := by
            dsimp [M]; ring
          rw [hexp_m]

/-- Total Bellman iteration count $N_\varepsilon := k_\varepsilon |E|$. -/
@[expose] noncomputable def saddleTotalSteps [Nonempty E] (G : RiskSensitiveGame E A B)
    (eta ε : ℝ) : ℕ :=
  saddleBlockSteps G eta ε * Fintype.card E

lemma saddleTotalSteps_def [Nonempty E] (G : RiskSensitiveGame E A B) (eta ε : ℝ) :
    saddleTotalSteps G eta ε = saddleBlockSteps G eta ε * Fintype.card E := rfl

lemma card_le_saddleTotalSteps [Nonempty E] (G : RiskSensitiveGame E A B) (eta ε : ℝ) :
    Fintype.card E ≤ saddleTotalSteps G eta ε := by
  rw [saddleTotalSteps_def]
  exact Nat.le_mul_of_pos_left _ (one_le_saddleBlockSteps G eta ε)

lemma one_le_saddleTotalSteps [Nonempty E] (G : RiskSensitiveGame E A B) (eta ε : ℝ) :
    1 ≤ saddleTotalSteps G eta ε :=
  (Nat.succ_le_of_lt Fintype.card_pos).trans (card_le_saddleTotalSteps G eta ε)

/-- Pinned Shapley Bellman iterates $U_n^\rho$ anchored at $i_* \in E$ (`\label{defn-U}` and
`\label{defn-UU}`): $U_0^\rho = \delta_{i_*}$ and
$U_{n+1}^\rho(i) = \delta_{i_*}(i) +
e^{-\theta \rho}(1 - \delta_{i_*}(i))\mathcal{L}U_n^\rho(i)$. -/
@[expose] noncomputable def pinnedIter [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) : ℕ → (E → ℝ)
  | 0, i => if i = i_star then 1 else 0
  | n + 1, i =>
      (if i = i_star then 1 else 0) +
        Real.exp (-G.theta * rho) * (if i = i_star then 0 else 1) *
          shapleyOp G (pinnedIter G i_star rho n) i

@[simp]
lemma pinnedIter_zero [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) (i : E) :
    pinnedIter G i_star rho 0 i = if i = i_star then 1 else 0 := rfl

@[simp]
lemma pinnedIter_succ [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) (n : ℕ) (i : E) :
    pinnedIter G i_star rho (n + 1) i =
      (if i = i_star then 1 else 0) +
        Real.exp (-G.theta * rho) * (if i = i_star then 0 else 1) *
          shapleyOp G (pinnedIter G i_star rho n) i := rfl

@[simp]
lemma pinnedIter_self [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) (n : ℕ) :
    pinnedIter G i_star rho n i_star = 1 := by
  cases n <;> simp

lemma pinnedIter_zero_of_ne [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) {i : E} (hi : i ≠ i_star) :
    pinnedIter G i_star rho 0 i = 0 := by
  simp [hi]

lemma pinnedIter_succ_of_ne [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) (n : ℕ) {i : E} (hi : i ≠ i_star) :
    pinnedIter G i_star rho (n + 1) i =
      Real.exp (-G.theta * rho) * shapleyOp G (pinnedIter G i_star rho n) i := by
  simp [hi]

lemma pinnedIter_mem_nonnegFuncs [DecidableEq E] (G : RiskSensitiveGame E A B)
    (i_star : E) (rho : ℝ) (n : ℕ) :
    pinnedIter G i_star rho n ∈ nonnegFuncs E := by
  induction n with
  | zero =>
      intro i
      simp only [pinnedIter_zero]
      split_ifs <;> norm_num
  | succ n ih =>
      intro i
      by_cases hi : i = i_star
      · subst hi; simp
      · rw [pinnedIter_succ_of_ne G i_star rho n hi]
        exact mul_nonneg (Real.exp_pos _).le (shapleyOp_mem_nonnegFuncs G ih i)

end AnchorHorizonAndPinnedIter

end Papers.arxiv_2505_04546
