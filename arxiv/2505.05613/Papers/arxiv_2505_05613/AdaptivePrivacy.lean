module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Azize, Yulian Wu, Junya Honda,
   Francesco Orabona, Shinji Ito, Debabrota Basu, "Optimal Regret of Bernoulli Bandits under
   Global Differential Privacy", arXiv:2505.05613 (v1), https://arxiv.org/abs/2505.05613v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05613.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.GroupPrivacy
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import PaperLib.InformationTheory.Renyi.Gaussian
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Adaptive Continual Release for Bandits, Differential Privacy Properties, and Continual Release

Adaptive continual release differential privacy for multi-armed bandits and its links to Tree DP,
Table DP, and View DP (Appendix B), foundational differential privacy post-processing, group
privacy, simple and parallel composition, and Laplace mechanism guarantees (Appendix H), and the
phase-partition continual release mechanism and noise-shift coupling for bounded rewards
(Appendix E) of `arXiv:2505.05613v1`, proved under standard Lean axioms.

## Main declarations
- Appendix B: `Papers.arxiv_2505_05613.RewardFeedingAdversary`,
  `Papers.arxiv_2505_05613.IsAdaptiveContinualApproxDP`,
  `Papers.arxiv_2505_05613.IsAdaptiveContinualPureDP`,
  `Papers.arxiv_2505_05613.IsAdaptiveContinualPureDPOn`,
  `Papers.arxiv_2505_05613.IsAdaptiveContinualZCDP`, `Papers.arxiv_2505_05613.RewardTree`,
  `Papers.arxiv_2505_05613.tableToAdversary`,
  `Papers.arxiv_2505_05613.isAdaptiveContinualApproxDP_iff_isTreeApproxDP`,
  `Papers.arxiv_2505_05613.IsAdaptiveContinualApproxDP.isApproxDP_tableMechanism`,
  `Papers.arxiv_2505_05613.isAdaptiveContinualPureDP_iff_isTableDP`,
  `Papers.arxiv_2505_05613.isAdaptiveContinualPureDP_iff_isViewDP`,
  `Papers.arxiv_2505_05613.isAdaptiveContinualPureDPOn_iff_isTableDPOn`,
  `Papers.arxiv_2505_05613.isAdaptiveContinualPureDPOn_iff_isViewDPOn`.
- Appendix H: `Papers.arxiv_2505_05613.IsPureDP.postProcess`,
  `Papers.arxiv_2505_05613.IsDifferentiallyPrivate.postProcess_map`,
  `Papers.arxiv_2505_05613.IsPureDP.group_privacy_hammingDist`,
  `Papers.arxiv_2505_05613.IsDifferentiallyPrivate.group_privacy_hammingDist_pure`,
  `Papers.arxiv_2505_05613.IsViewDPOn.viewMechanism_le_exp_mul_hammingDist`,
  `Papers.arxiv_2505_05613.IsViewDPOn.sum_viewMechanism_le_exp_mul_hammingDist`,
  `Papers.arxiv_2505_05613.IsViewDPOn.viewMechanism_boolToReal_le_of_Icc`,
  `Papers.arxiv_2505_05613.IsApproxDP.group_privacy_hammingDist`,
  `Papers.arxiv_2505_05613.IsDifferentiallyPrivate.group_privacy_hammingDist_approx`,
  `Papers.arxiv_2505_05613.exists_approxDP_not_pure_group_privacy_bound`,
  `Papers.arxiv_2505_05613.piKernel`,
  `Papers.arxiv_2505_05613.IsApproxDP.piKernel_simpleComposition`,
  `Papers.arxiv_2505_05613.IsZCDP.simpleComposition`,
  `Papers.arxiv_2505_05613.IsApproxDP.piKernel_parallel`,
  `Papers.arxiv_2505_05613.IsZCDP.parallelComposition_sup`,
  `Papers.arxiv_2505_05613.laplaceMechanism`,
  `Papers.arxiv_2505_05613.isDifferentiallyPrivate_laplaceMechanism_of_l1Sensitivity`.
- Appendix E: `Papers.arxiv_2505_05613.PhasePartition`,
  `Papers.arxiv_2505_05613.phasePartialSum`,
  `Papers.arxiv_2505_05613.l1Sensitivity_phasePartialSum_le_one`,
  `Papers.arxiv_2505_05613.noisyPartialSumMechanism`,
  `Papers.arxiv_2505_05613.cumulativeSumMap`,
  `Papers.arxiv_2505_05613.continualReleaseMechanism`,
  `Papers.arxiv_2505_05613.isDifferentiallyPrivate_continualReleaseMechanism`,
  `Papers.arxiv_2505_05613.isApproxIndistinguishable_continualReleaseMechanism_of_adjacentListsOn`
  and `Papers.arxiv_2505_05613.isViewDPOn_ofRandomized_laplacePiMeasure`.

## Source correspondence
- `appendix/interactive_dp_def.tex`: Definition 10
  (`RewardFeedingAdversary`, `advLeftRewards`, `advRightRewards`, `advViewLeft`, `advViewRight`,
  `AdvRewardsMem`); Definition 11 (`\label{def:adap_cont_dp}`: `IsAdaptiveContinualApproxDP`,
  `IsAdaptiveContinualPureDP`, `IsAdaptiveContinualApproxDPOn`, `IsAdaptiveContinualPureDPOn`,
  `IsAdaptiveContinualZCDP`); Remark 12 (`\label{rem:int_cont}`: `advViewLeft_eq_viewMechanism`,
  `advViewRight_eq_viewMechanism`, `adjacentDatasets_advLeftRewards_advRightRewards`,
  `adjacentListsOn_advLeftRewards_advRightRewards`, `isProbDist_advViewLeft`,
  `isProbDist_advViewRight`); Remark 13 (`\label{rem:tree_input}`: `RewardTree`, `treeView`,
  `AdjacentRewardTrees`, `isAdaptiveContinualApproxDP_iff_isTreeApproxDP`,
  `isAdaptiveContinualPureDP_iff_isTreePureDP`); Reduction (`\label{red:table_to_adv}`:
  `tableToAdversary`, `advViewLeft_tableToAdversary`, `advViewRight_tableToAdversary`,
  `sum_advView_tableToAdversary`); Proposition 14 (`\label{prop:adap_table_view}`:
  `IsAdaptiveContinualApproxDP.isApproxDP_tableMechanism`,
  `IsAdaptiveContinualZCDP.isDiscreteZCDP_tableMechanism`,
  `isAdaptiveContinualPureDPOn_iff_isTableDPOn`, `isAdaptiveContinualPureDPOn_iff_isViewDPOn`,
  `isAdaptiveContinualPureDP_iff_isTableDP`, `isAdaptiveContinualPureDP_iff_isViewDP`).
- `appendix/usefull_lemmas.tex`: Proposition 27 (`\label{prp:post_proc}`:
  `IsPureDP.postProcess`, `IsApproxDP.postProcess`, `IsDifferentiallyPrivate.postProcess_map`);
  Proposition 28 (`\label{prp:grp_priv}`, `\eqref{eq:grp_DP}`: `IsPureDP.group_privacy_hammingDist`,
  `IsDifferentiallyPrivate.group_privacy_hammingDist_pure`,
  `IsViewDPOn.viewMechanism_le_exp_mul_hammingDist`,
  `IsViewDPOn.sum_viewMechanism_le_exp_mul_hammingDist`,
  `IsViewDPOn.viewMechanism_boolToReal_le_of_Icc`, `IsApproxDP.group_privacy_hammingDist`,
  `IsDifferentiallyPrivate.group_privacy_hammingDist_approx`,
  `exists_approxDP_not_pure_group_privacy_bound`,
  `exists_differentiallyPrivate_not_pure_group_privacy_bound`); Proposition 29
  (`\label{prp:compo}`: `piKernel`, `IsPureDP.piKernel_simpleComposition`,
  `IsApproxDP.piKernel_simpleComposition`, `IsZCDP.simpleComposition`); Lemma 30
  (`\label{lem:paral_compo}`: `IsApproxDP.piKernel_parallel`, `IsPureDP.piKernel_parallel`,
  `IsZCDP.parallelComposition_of_le`, `IsZCDP.parallelComposition_sup`,
  `IsZCDP.parallelComposition`); Theorem 31 (`\label{thm:laplace}`: `laplaceMechanism`,
  `isDifferentiallyPrivate_laplaceMechanism_of_l1Sensitivity`).
- `appendix/privacy_analysis.tex`: Lemma 21 (`\label{lem:priv}`:
  `PhasePartition`, `phasePartialSum`, `l1Sensitivity_phasePartialSum_le_one`,
  `noisyPartialSumMechanism`, `isDifferentiallyPrivate_noisyPartialSumMechanism`,
  `cumulativeSumMap`, `cumulativeSumMap_phasePartialSum_add`, `continualReleaseMechanism`,
  `isDifferentiallyPrivate_continualReleaseMechanism`,
  `isApproxIndistinguishable_continualReleaseMechanism_of_adjacentListsOn`,
  `measureReal_laplacePiMeasure_preimage_add_le`, `isViewDPOn_ofRandomized_laplacePiMeasure`).

## Formalization Notes
In Proposition 28 (`\label{prp:grp_priv}`, `appendix/usefull_lemmas.tex`, lines 8–13 of
`arXiv:2505.05613v1`), Eq. `\eqref{eq:grp_DP}` states the purely multiplicative inequality
$\mathcal{M}_D(A) \le e^{\epsilon d_{\mathrm{Ham}}(D, D')} \mathcal{M}_{D'}(A)$ for an
$(\epsilon, \delta)$-DP mechanism without restricting to $\delta = 0$ (the paper uses it only for
pure $\epsilon$-DP policies). For $\delta \in (0, 1)$, $\epsilon \ge 0$, and $n \ge 1$, this bound
fails at Hamming distance $1$ (`exists_approxDP_not_pure_group_privacy_bound`,
`exists_differentiallyPrivate_not_pure_group_privacy_bound`); we prove both the $\delta = 0$
multiplicative bounds and the general $(\epsilon, \delta)$-DP geometric-slack bounds
(`IsApproxDP.group_privacy_hammingDist`,
`IsDifferentiallyPrivate.group_privacy_hammingDist_approx`).
-/

@[expose] public section
namespace Papers.arxiv_2505_05613
open Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

section AdaptiveContinualRelease
variable {K T : ℕ}

/-- A $T$-round reward-feeding adversary over $K$ arms mapping prefixes to $(r_t^L, r_t^R)$. -/
structure RewardFeedingAdversary (K T : ℕ) where
  /-- Pair of left and right channel rewards $(r_t^L, r_t^R)$ emitted at round $t$. -/
  step : (t : Fin T) → (Fin T → Fin K) → ℝ × ℝ
  /-- Prefix locality: `step t a` depends only on $(a_s)_{s \le t}$. -/
  congr_prefix : ∀ (t : Fin T) {a a' : Fin T → Fin K},
    (∀ s : Fin T, s ≤ t → a s = a' s) → step t a = step t a'

/-- Left-channel reward sequence $t \mapsto (\mathcal{A}_t(a)).1$ along trajectory $a$. -/
def advLeftRewards (A : RewardFeedingAdversary K T) (a : Fin T → Fin K) : Fin T → ℝ :=
  fun t ↦ (A.step t a).1
@[simp, grind =] theorem advLeftRewards_apply (A : RewardFeedingAdversary K T) (a : Fin T → Fin K)
    (t : Fin T) : advLeftRewards A a t = (A.step t a).1 := rfl
/-- Right-channel reward sequence substituting $(\mathcal{A}_{t^\star}(a)).2$ at $t = t^\star$. -/
def advRightRewards (A : RewardFeedingAdversary K T) (tStar : Fin T) (a : Fin T → Fin K) :
    Fin T → ℝ := fun t ↦ if t = tStar then (A.step t a).2 else (A.step t a).1
@[simp, grind =] theorem advRightRewards_apply (A : RewardFeedingAdversary K T) (tStar : Fin T)
    (a : Fin T → Fin K) (t : Fin T) :
    advRightRewards A tStar a t = if t = tStar then (A.step t a).2 else (A.step t a).1 := rfl
/-- Left-channel adversary view probability mass on trajectory $a \in [K]^T$. -/
noncomputable def advViewLeft (A : RewardFeedingAdversary K T) (π : BanditPolicy K T)
    (a : Fin T → Fin K) : ℝ := ∏ t : Fin T, π.kernel t a (advLeftRewards A a) (a t)
/-- Right-channel adversary view probability mass at challenge round $t^\star$ on $a \in [K]^T$. -/
noncomputable def advViewRight (A : RewardFeedingAdversary K T) (π : BanditPolicy K T)
    (tStar : Fin T) (a : Fin T → Fin K) : ℝ :=
  ∏ t : Fin T, π.kernel t a (advRightRewards A tStar a) (a t)
/-- Left adversary view probability expressed via `viewMechanism`. -/
theorem advViewLeft_eq_viewMechanism (A : RewardFeedingAdversary K T) (π : BanditPolicy K T)
    (a : Fin T → Fin K) : advViewLeft A π a = viewMechanism π (advLeftRewards A a) a := rfl
/-- Right adversary view probability at $t^\star$ expressed via `viewMechanism`. -/
theorem advViewRight_eq_viewMechanism (A : RewardFeedingAdversary K T) (π : BanditPolicy K T)
    (tStar : Fin T) (a : Fin T → Fin K) :
    advViewRight A π tStar a = viewMechanism π (advRightRewards A tStar a) a := rfl
/-- `advLeftRewards A a` and `advRightRewards A tStar a` differ in at most round $t^\star$. -/
theorem adjacentDatasets_advLeftRewards_advRightRewards (A : RewardFeedingAdversary K T)
    (tStar : Fin T) (a : Fin T → Fin K) :
    InformationTheory.AdjacentDatasets (advLeftRewards A a) (advRightRewards A tStar a) :=
  (InformationTheory.adjacentDatasets_iff _ _).mpr
    ⟨tStar, fun t ht ↦ by simp [advLeftRewards, advRightRewards, ht]⟩

/-- Domain membership predicate requiring all rewards emitted by $\mathcal{A}$ to lie in $R$. -/
def AdvRewardsMem (R : Set ℝ) (A : RewardFeedingAdversary K T) : Prop :=
  ∀ (t : Fin T) (a : Fin T → Fin K), (A.step t a).1 ∈ R ∧ (A.step t a).2 ∈ R
/-- Domain-restricted adjacency of `advLeftRewards A a` and `advRightRewards A tStar a` on $R$. -/
theorem adjacentListsOn_advLeftRewards_advRightRewards {R : Set ℝ} {A : RewardFeedingAdversary K T}
    (hA : AdvRewardsMem R A) (tStar : Fin T) (a : Fin T → Fin K) :
    AdjacentListsOn R (advLeftRewards A a) (advRightRewards A tStar a) := by
  refine ⟨fun t ↦ (hA t a).1, fun t ↦ ?_, adjacentDatasets_advLeftRewards_advRightRewards A tStar a⟩
  dsimp [advRightRewards]; split_ifs <;> [exact (hA t a).2; exact (hA t a).1]
/-- Nonnegativity of `advViewLeft`. -/
theorem advViewLeft_nonneg (A : RewardFeedingAdversary K T) (π : BanditPolicy K T)
    (a : Fin T → Fin K) : 0 ≤ advViewLeft A π a := trajectoryProd_nonneg π (advLeftRewards A) a
/-- Nonnegativity of `advViewRight`. -/
theorem advViewRight_nonneg (A : RewardFeedingAdversary K T) (π : BanditPolicy K T) (tStar : Fin T)
    (a : Fin T → Fin K) : 0 ≤ advViewRight A π tStar a :=
  trajectoryProd_nonneg π (advRightRewards A tStar) a
/-- For $K > 0$, `advViewLeft A π` is a probability distribution on trajectories. -/
theorem isProbDist_advViewLeft [NeZero K] (A : RewardFeedingAdversary K T) (π : BanditPolicy K T) :
    IsProbDist (advViewLeft A π) :=
  isProbDist_trajectoryProd π (advLeftRewards A) fun s _ _ h ↦
    congrArg Prod.fst (A.congr_prefix s h)
/-- For $K > 0$, `advViewRight A π tStar` is a probability distribution on trajectories. -/
theorem isProbDist_advViewRight [NeZero K] (A : RewardFeedingAdversary K T) (π : BanditPolicy K T)
    (tStar : Fin T) : IsProbDist (advViewRight A π tStar) :=
  isProbDist_trajectoryProd π (advRightRewards A tStar) fun s _ _ h ↦ by
    simp only [advRightRewards_apply, A.congr_prefix s h]

/-- Adversary obtained from $\mathcal{A}$ by swapping left and right channels at round $t^\star$. -/
def RewardFeedingAdversary.swapAt (A : RewardFeedingAdversary K T) (tStar : Fin T) :
    RewardFeedingAdversary K T where
  step t a := if t = tStar then (A.step t a).swap else A.step t a
  congr_prefix t _ _ h := by simp only [A.congr_prefix t h]
@[simp, grind =] theorem advLeftRewards_swapAt (A : RewardFeedingAdversary K T) (tStar : Fin T)
    (a : Fin T → Fin K) : advLeftRewards (A.swapAt tStar) a = advRightRewards A tStar a := by
  ext t; dsimp [advLeftRewards, advRightRewards, RewardFeedingAdversary.swapAt]; split_ifs <;> rfl
@[simp, grind =] theorem advRightRewards_swapAt (A : RewardFeedingAdversary K T) (tStar : Fin T)
    (a : Fin T → Fin K) : advRightRewards (A.swapAt tStar) tStar a = advLeftRewards A a := by
  ext t; dsimp [advLeftRewards, advRightRewards, RewardFeedingAdversary.swapAt]; split_ifs <;> rfl
@[simp, grind =] theorem advViewLeft_swapAt (A : RewardFeedingAdversary K T) (π : BanditPolicy K T)
    (tStar : Fin T) : advViewLeft (A.swapAt tStar) π = advViewRight A π tStar := by
  ext a; simp [advViewLeft, advViewRight]
@[simp, grind =] theorem advViewRight_swapAt (A : RewardFeedingAdversary K T) (π : BanditPolicy K T)
    (tStar : Fin T) : advViewRight (A.swapAt tStar) π tStar = advViewLeft A π := by
  ext a; simp [advViewLeft, advViewRight]

/-- Approximate $(\epsilon, \delta)$-DP of $\pi$ in the adaptive continual release model. -/
def IsAdaptiveContinualApproxDP (π : BanditPolicy K T) (ε δ : ℝ) : Prop :=
  ∀ (A : RewardFeedingAdversary K T) (tStar : Fin T) (S : Finset (Fin T → Fin K)),
    (∑ a ∈ S, advViewLeft A π a) - Real.exp ε * (∑ a ∈ S, advViewRight A π tStar a) ≤ δ
/-- Additive event-bound characterization of `IsAdaptiveContinualApproxDP`. -/
theorem isAdaptiveContinualApproxDP_iff (π : BanditPolicy K T) (ε δ : ℝ) :
    IsAdaptiveContinualApproxDP π ε δ ↔
      ∀ (A : RewardFeedingAdversary K T) (tStar : Fin T) (S : Finset (Fin T → Fin K)),
        ∑ a ∈ S, advViewLeft A π a ≤ Real.exp ε * (∑ a ∈ S, advViewRight A π tStar a) + δ := by
  simp only [IsAdaptiveContinualApproxDP, sub_le_iff_le_add, add_comm δ]
/-- Symmetric right-to-left view bound deduced from `IsAdaptiveContinualApproxDP` via `swapAt`. -/
theorem IsAdaptiveContinualApproxDP.right_le_exp_mul_left_add {π : BanditPolicy K T} {ε δ : ℝ}
    (h : IsAdaptiveContinualApproxDP π ε δ) (A : RewardFeedingAdversary K T) (tStar : Fin T)
    (S : Finset (Fin T → Fin K)) :
    ∑ a ∈ S, advViewRight A π tStar a ≤ Real.exp ε * (∑ a ∈ S, advViewLeft A π a) + δ := by
  simpa using (isAdaptiveContinualApproxDP_iff π ε δ).mp h (A.swapAt tStar) tStar S
/-- Pure $\epsilon$-differential privacy of $\pi$ in the adaptive continual release model. -/
def IsAdaptiveContinualPureDP (π : BanditPolicy K T) (ε : ℝ) : Prop :=
  IsAdaptiveContinualApproxDP π ε 0
/-- Pointwise trajectory characterization of `IsAdaptiveContinualPureDP`. -/
theorem isAdaptiveContinualPureDP_iff_pointwise (π : BanditPolicy K T) (ε : ℝ) :
    IsAdaptiveContinualPureDP π ε ↔
      ∀ (A : RewardFeedingAdversary K T) (tStar : Fin T) (a : Fin T → Fin K),
        advViewLeft A π a ≤ Real.exp ε * advViewRight A π tStar a := by
  rw [IsAdaptiveContinualPureDP, isAdaptiveContinualApproxDP_iff]
  refine ⟨fun h A tStar a ↦ by simpa using h A tStar {a}, fun h A tStar S ↦ ?_⟩
  rw [add_zero, Finset.mul_sum]; exact Finset.sum_le_sum fun a _ ↦ h A tStar a

/-- Domain-restricted $(\epsilon, \delta)$-DP in the adaptive continual release model on $R$. -/
def IsAdaptiveContinualApproxDPOn (R : Set ℝ) (π : BanditPolicy K T) (ε δ : ℝ) : Prop :=
  ∀ (A : RewardFeedingAdversary K T), AdvRewardsMem R A →
    ∀ (tStar : Fin T) (S : Finset (Fin T → Fin K)),
      (∑ a ∈ S, advViewLeft A π a) - Real.exp ε * (∑ a ∈ S, advViewRight A π tStar a) ≤ δ
/-- Domain-restricted pure $\epsilon$-DP in the adaptive continual release model on $R$. -/
def IsAdaptiveContinualPureDPOn (R : Set ℝ) (π : BanditPolicy K T) (ε : ℝ) : Prop :=
  IsAdaptiveContinualApproxDPOn R π ε 0
/-- Pointwise trajectory characterization of `IsAdaptiveContinualPureDPOn`. -/
theorem isAdaptiveContinualPureDPOn_iff_pointwise (R : Set ℝ) (π : BanditPolicy K T) (ε : ℝ) :
    IsAdaptiveContinualPureDPOn R π ε ↔
      ∀ (A : RewardFeedingAdversary K T), AdvRewardsMem R A → ∀ (tStar : Fin T) (a : Fin T → Fin K),
        advViewLeft A π a ≤ Real.exp ε * advViewRight A π tStar a := by
  simp only [IsAdaptiveContinualPureDPOn, IsAdaptiveContinualApproxDPOn, sub_le_iff_le_add,
    zero_add]
  refine ⟨fun h A hA tStar a ↦ by simpa using h A hA tStar {a}, fun h A hA tStar S ↦ ?_⟩
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ ↦ h A hA tStar a
@[simp, grind =] theorem isAdaptiveContinualApproxDPOn_univ_iff (π : BanditPolicy K T) (ε δ : ℝ) :
    IsAdaptiveContinualApproxDPOn Set.univ π ε δ ↔ IsAdaptiveContinualApproxDP π ε δ := by
  simp [IsAdaptiveContinualApproxDPOn, IsAdaptiveContinualApproxDP, AdvRewardsMem]
@[simp, grind =] theorem isAdaptiveContinualPureDPOn_univ_iff (π : BanditPolicy K T) (ε : ℝ) :
    IsAdaptiveContinualPureDPOn Set.univ π ε ↔ IsAdaptiveContinualPureDP π ε := by
  simp [IsAdaptiveContinualPureDPOn, IsAdaptiveContinualPureDP]

/-- Zero-concentrated differential privacy ($\rho$-zCDP) in the adaptive continual release model. -/
def IsAdaptiveContinualZCDP [NeZero K] (π : BanditPolicy K T) (ρ : ℝ) : Prop :=
  ∀ (A : RewardFeedingAdversary K T) (tStar : Fin T) (α : ℝ), 1 < α →
    InformationTheory.renyiDiv (ENNReal.ofReal α) (isProbDist_advViewLeft A π).toPMF.toMeasure
      (isProbDist_advViewRight A π tStar).toPMF.toMeasure ≤ ENNReal.ofReal (ρ * α)
/-- Zero-concentrated differential privacy ($\rho$-zCDP) of a discrete Markov kernel $M$. -/
def IsDiscreteZCDP {D Y : Type*} [Fintype Y] [MeasurableSpace Y] (Adj : D → D → Prop)
    {M : D → Y → ℝ} (hM : InformationTheory.IsDiscreteMarkovKernel M) (ρ : ℝ) : Prop :=
  ∀ ⦃x x' : D⦄, Adj x x' → ∀ α : ℝ, 1 < α →
    InformationTheory.renyiDiv (ENNReal.ofReal α) (hM.toMeasure x) (hM.toMeasure x') ≤
      ENNReal.ofReal (ρ * α)

/-- A $T$-depth tree of rewards over $K$ arms with prefix-local node rewards. -/
structure RewardTree (K T : ℕ) where
  /-- Node reward at depth $t$ along trajectory $a$. -/
  reward : (t : Fin T) → (Fin T → Fin K) → ℝ
  /-- Prefix locality: `reward t a` depends only on $(a_s)_{s \le t}$. -/
  congr_prefix : ∀ (t : Fin T) {a a' : Fin T → Fin K},
    (∀ s : Fin T, s ≤ t → a s = a' s) → reward t a = reward t a'

/-- Trajectory view distribution induced by policy $\pi$ interacting with reward tree $\tau$. -/
noncomputable def treeView (π : BanditPolicy K T) (τ : RewardTree K T) (a : Fin T → Fin K) : ℝ :=
  ∏ t : Fin T, π.kernel t a (fun s ↦ τ.reward s a) (a t)
/-- For $K > 0$, `treeView π τ` is a probability distribution on trajectories. -/
theorem isProbDist_treeView [NeZero K] (π : BanditPolicy K T) (τ : RewardTree K T) :
    IsProbDist (treeView π τ) :=
  isProbDist_trajectoryProd π (fun a s ↦ τ.reward s a) (fun s _ _ h ↦ τ.congr_prefix s h)
/-- Adjacency of two reward trees agreeing at all depths outside at most one depth $t^\star$. -/
def AdjacentRewardTrees (τ τ' : RewardTree K T) : Prop :=
  ∃ tStar : Fin T, ∀ t : Fin T, t ≠ tStar → τ.reward t = τ'.reward t
/-- Approximate $(\epsilon, \delta)$-DP of `treeView π` on `AdjacentRewardTrees`. -/
def IsTreeApproxDP (π : BanditPolicy K T) (ε δ : ℝ) : Prop :=
  InformationTheory.IsApproxDP AdjacentRewardTrees (treeView π) ε δ
/-- Pure $\epsilon$-differential privacy of `treeView π` on `AdjacentRewardTrees`. -/
def IsTreePureDP (π : BanditPolicy K T) (ε : ℝ) : Prop :=
  InformationTheory.IsPureDP AdjacentRewardTrees (treeView π) ε

private def advLeftTree (A : RewardFeedingAdversary K T) : RewardTree K T where
  reward t a := (A.step t a).1
  congr_prefix t _ _ h := congrArg Prod.fst (A.congr_prefix t h)
private def advRightTree (A : RewardFeedingAdversary K T) (tStar : Fin T) : RewardTree K T where
  reward t a := if t = tStar then (A.step t a).2 else (A.step t a).1
  congr_prefix t _ _ h := by simp only [A.congr_prefix t h]
private lemma adjacentRewardTrees_advLeftTree_advRightTree (A : RewardFeedingAdversary K T)
    (tStar : Fin T) : AdjacentRewardTrees (advLeftTree A) (advRightTree A tStar) :=
  ⟨tStar, fun t ht ↦ funext fun _ ↦ by simp [advLeftTree, advRightTree, ht]⟩
private def treesToAdversary (τ τ' : RewardTree K T) : RewardFeedingAdversary K T where
  step t a := (τ.reward t a, τ'.reward t a)
  congr_prefix t _ _ h := Prod.ext (τ.congr_prefix t h) (τ'.congr_prefix t h)

/-- Equivalence of adaptive continual $(\epsilon, \delta)$-DP and $(\epsilon, \delta)$-Tree DP. -/
theorem isAdaptiveContinualApproxDP_iff_isTreeApproxDP (π : BanditPolicy K T) (ε δ : ℝ) :
    IsAdaptiveContinualApproxDP π ε δ ↔ IsTreeApproxDP π ε δ := by
  rw [isAdaptiveContinualApproxDP_iff, IsTreeApproxDP, InformationTheory.isApproxDP_iff]
  refine ⟨fun h τ τ' ⟨tStar, hAdj⟩ S ↦ ?_, fun h A tStar S ↦
    h (adjacentRewardTrees_advLeftTree_advRightTree A tStar) S⟩
  have hL : advViewLeft (treesToAdversary τ τ') π = treeView π τ := rfl
  have hR : advViewRight (treesToAdversary τ τ') π tStar = treeView π τ' := by
    ext a
    have hrew : advRightRewards (treesToAdversary τ τ') tStar a = fun s ↦ τ'.reward s a := by
      ext s; dsimp [advRightRewards, treesToAdversary]
      by_cases hs : s = tStar <;> [simp [hs]; simp [hs, hAdj s hs]]
    dsimp [advViewRight, treeView]; simp only [hrew]
  rw [← hL, ← hR]; exact h (treesToAdversary τ τ') tStar S
/-- Equivalence between adaptive continual pure $\epsilon$-DP and pure $\epsilon$-Tree DP. -/
theorem isAdaptiveContinualPureDP_iff_isTreePureDP (π : BanditPolicy K T) (ε : ℝ) :
    IsAdaptiveContinualPureDP π ε ↔ IsTreePureDP π ε := by
  rw [IsAdaptiveContinualPureDP, IsTreePureDP, InformationTheory.isPureDP_iff,
    isAdaptiveContinualApproxDP_iff_isTreeApproxDP]; rfl

/-- Adversary $\mathcal{A}(x, x')$ emitting $(x_{t, a_t}, x'_{t, a_t})$ at round $t$. -/
def tableToAdversary (x x' : Fin T → Fin K → ℝ) : RewardFeedingAdversary K T where
  step t a := (x t (a t), x' t (a t))
  congr_prefix t _ _ h := by rw [h t le_rfl]
/-- Left view distribution of `tableToAdversary x x'` equals `tableMechanism π x`. -/
@[simp, grind =] theorem advViewLeft_tableToAdversary (x x' : Fin T → Fin K → ℝ)
    (π : BanditPolicy K T) : advViewLeft (tableToAdversary x x') π = tableMechanism π x := rfl
/-- Right view of `tableToAdversary x x'` equals `tableMechanism π x'` when $x, x'$ agree off
$t^\star$. -/
theorem advViewRight_tableToAdversary {x x' : Fin T → Fin K → ℝ} {tStar : Fin T}
    (hAdj : ∀ t : Fin T, t ≠ tStar → x t = x' t) (π : BanditPolicy K T) :
    advViewRight (tableToAdversary x x') π tStar = tableMechanism π x' := by
  ext a; rw [advViewRight_eq_viewMechanism, tableMechanism_eq_viewMechanism]
  have hrew : advRightRewards (tableToAdversary x x') tStar a = fun s ↦ x' s (a s) := by
    ext s; dsimp [advRightRewards, tableToAdversary]
    by_cases hs : s = tStar <;> [simp [hs]; simp [hs, hAdj s hs]]
  rw [hrew]
/-- Event-probability simulation of `tableMechanism π` on adjacent tables via `tableToAdversary`. -/
theorem sum_advView_tableToAdversary {x x' : Fin T → Fin K → ℝ} {tStar : Fin T}
    (hAdj : ∀ t : Fin T, t ≠ tStar → x t = x' t) (π : BanditPolicy K T)
    (S : Finset (Fin T → Fin K)) :
    (∑ a ∈ S, advViewLeft (tableToAdversary x x') π a = ∑ a ∈ S, tableMechanism π x a) ∧
      (∑ a ∈ S, advViewRight (tableToAdversary x x') π tStar a =
        ∑ a ∈ S, tableMechanism π x' a) := by
  rw [advViewLeft_tableToAdversary, advViewRight_tableToAdversary hAdj]; exact ⟨rfl, rfl⟩

/-- Adaptive continual $(\epsilon, \delta)$-DP implies $(\epsilon, \delta)$-Table DP. -/
theorem IsAdaptiveContinualApproxDP.isApproxDP_tableMechanism {π : BanditPolicy K T} {ε δ : ℝ}
    (h : IsAdaptiveContinualApproxDP π ε δ) :
    InformationTheory.IsApproxDP InformationTheory.AdjacentDatasets (tableMechanism π) ε δ := by
  rw [InformationTheory.isApproxDP_iff]; intro x x' hAdj0 S
  obtain ⟨tStar, hAdj⟩ := (InformationTheory.adjacentDatasets_iff x x').mp hAdj0
  have hA := (isAdaptiveContinualApproxDP_iff π ε δ).mp h (tableToAdversary x x') tStar S
  rwa [advViewLeft_tableToAdversary, advViewRight_tableToAdversary hAdj] at hA

/-- Adaptive continual $\rho$-zCDP implies $\rho$-zCDP of `tableMechanism π`. -/
theorem IsAdaptiveContinualZCDP.isDiscreteZCDP_tableMechanism [NeZero K] {π : BanditPolicy K T}
    {ρ : ℝ} (h : IsAdaptiveContinualZCDP π ρ) :
    IsDiscreteZCDP InformationTheory.AdjacentDatasets (isDiscreteMarkovKernel_tableMechanism π)
      ρ := by
  intro x x' hAdj0 α hα
  obtain ⟨tStar, hAdj⟩ := (InformationTheory.adjacentDatasets_iff x x').mp hAdj0
  have hA := h (tableToAdversary x x') tStar α hα
  have hL : (isProbDist_advViewLeft (tableToAdversary x x') π).toPMF.toMeasure =
      (isDiscreteMarkovKernel_tableMechanism π).toMeasure x := by
    rw [InformationTheory.IsDiscreteMarkovKernel.toMeasure_apply]; congr 1
  have hR : (isProbDist_advViewRight (tableToAdversary x x') π tStar).toPMF.toMeasure =
      (isDiscreteMarkovKernel_tableMechanism π).toMeasure x' := by
    rw [InformationTheory.IsDiscreteMarkovKernel.toMeasure_apply]; congr 1; ext a
    rw [IsProbDist.toPMF_apply, IsProbDist.toPMF_apply,
      congrFun (advViewRight_tableToAdversary hAdj π) a]
  rwa [hL, hR] at hA

/-- Domain-restricted adaptive continual $(\epsilon, \delta)$-DP implies Table DP on $R$. -/
theorem IsAdaptiveContinualApproxDPOn.isApproxDP_tableMechanism {R : Set ℝ}
    {π : BanditPolicy K T} {ε δ : ℝ} (h : IsAdaptiveContinualApproxDPOn R π ε δ) :
    InformationTheory.IsApproxDP (AdjacentTablesOn R) (tableMechanism π) ε δ := by
  rw [InformationTheory.isApproxDP_iff]; rintro x x' ⟨hx, hx', hAdj0⟩ S
  obtain ⟨tStar, hAdj⟩ := (InformationTheory.adjacentDatasets_iff x x').mp hAdj0
  have hA := sub_le_iff_le_add.mp (h (tableToAdversary x x')
    (fun t a ↦ ⟨hx t (a t), hx' t (a t)⟩) tStar S)
  rw [add_comm δ] at hA
  rwa [advViewLeft_tableToAdversary, advViewRight_tableToAdversary hAdj] at hA

/-- Domain-restricted pure $\epsilon$-View DP on $R$ implies adaptive continual pure DP on $R$. -/
theorem IsViewDPOn.isAdaptiveContinualPureDPOn {R : Set ℝ} {π : BanditPolicy K T} {ε : ℝ}
    (h : IsViewDPOn R π ε) : IsAdaptiveContinualPureDPOn R π ε := by
  rw [isAdaptiveContinualPureDPOn_iff_pointwise]
  intro A hA tStar a; rw [advViewLeft_eq_viewMechanism, advViewRight_eq_viewMechanism]
  exact h.pointwise (adjacentListsOn_advLeftRewards_advRightRewards hA tStar a) a
/-- Equivalence between adaptive continual pure $\epsilon$-DP and $\epsilon$-Table DP on $R$. -/
theorem isAdaptiveContinualPureDPOn_iff_isTableDPOn (R : Set ℝ) (π : BanditPolicy K T) (ε : ℝ) :
    IsAdaptiveContinualPureDPOn R π ε ↔ IsTableDPOn R π ε :=
  ⟨fun h ↦ InformationTheory.isPureDP_iff.mpr h.isApproxDP_tableMechanism,
    fun h ↦ ((isTableDPOn_iff_isViewDPOn R π ε).mp h).isAdaptiveContinualPureDPOn⟩
/-- Equivalence between adaptive continual pure $\epsilon$-DP and $\epsilon$-View DP on $R$. -/
theorem isAdaptiveContinualPureDPOn_iff_isViewDPOn (R : Set ℝ) (π : BanditPolicy K T) (ε : ℝ) :
    IsAdaptiveContinualPureDPOn R π ε ↔ IsViewDPOn R π ε :=
  (isAdaptiveContinualPureDPOn_iff_isTableDPOn R π ε).trans (isTableDPOn_iff_isViewDPOn R π ε)
/-- Equivalence between adaptive continual pure $\epsilon$-DP and $\epsilon$-Table DP. -/
theorem isAdaptiveContinualPureDP_iff_isTableDP (π : BanditPolicy K T) (ε : ℝ) :
    IsAdaptiveContinualPureDP π ε ↔ IsTableDP π ε := by
  rw [← isAdaptiveContinualPureDPOn_univ_iff, ← isTableDPOn_univ_iff,
    isAdaptiveContinualPureDPOn_iff_isTableDPOn]
/-- Equivalence between adaptive continual pure $\epsilon$-DP and $\epsilon$-View DP. -/
theorem isAdaptiveContinualPureDP_iff_isViewDP (π : BanditPolicy K T) (ε : ℝ) :
    IsAdaptiveContinualPureDP π ε ↔ IsViewDP π ε :=
  (isAdaptiveContinualPureDP_iff_isTableDP π ε).trans (isTableDP_iff_isViewDP π ε)

end AdaptiveContinualRelease

section ExistingDPProperties

/-- Randomized post-processing for discrete $\epsilon$-pure DP via `compKernel`. -/
theorem IsPureDP.postProcess {D Y Z : Type*} [Fintype Y] [Fintype Z] {Adj : D → D → Prop}
    {M : D → Y → ℝ} {K : Y → Z → ℝ} {ε : ℝ} (hM : InformationTheory.IsPureDP Adj M ε)
    (hK : InformationTheory.IsDiscreteMarkovKernel K) :
    InformationTheory.IsPureDP Adj (InformationTheory.compKernel M K) ε := hM.compKernel hK
/-- Randomized post-processing for discrete $(\epsilon, \delta)$-DP via `compKernel`. -/
theorem IsApproxDP.postProcess {D Y Z : Type*} [Fintype Y] [Fintype Z] {Adj : D → D → Prop}
    {M : D → Y → ℝ} {K : Y → Z → ℝ} {ε δ : ℝ} (hM : InformationTheory.IsApproxDP Adj M ε δ)
    (hK : InformationTheory.IsDiscreteMarkovKernel K) :
    InformationTheory.IsApproxDP Adj (InformationTheory.compKernel M K) ε δ := hM.compKernel hK
/-- Measure-theoretic post-processing along a measurable map $f : Y \to Z$. -/
theorem IsDifferentiallyPrivate.postProcess_map {X Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {n : ℕ} {M : (Fin n → X) → Measure Y} {ε δ : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ) {f : Y → Z} (hf : Measurable f) :
    InformationTheory.IsDifferentiallyPrivate (fun D ↦ (M D).map f) ε δ := hM.map hf

/-- Pure-DP multiplicative group privacy for discrete mechanisms across $D, D' \in X^n$. -/
theorem IsPureDP.group_privacy_hammingDist {X Y : Type*} [DecidableEq X] {n : ℕ}
    {M : (Fin n → X) → Y → ℝ} {ε : ℝ}
    (hM : InformationTheory.IsPureDP InformationTheory.AdjacentDatasets M ε)
    (D D' : Fin n → X) (A : Finset Y) :
    ∑ y ∈ A, M D y ≤ Real.exp (ε * (hammingDist D D' : ℝ)) * (∑ y ∈ A, M D' y) := by
  rw [mul_comm ε]
  exact hM.adjChain (InformationTheory.adjChain_adjacentDatasets_hammingDist D D') A
/-- Pointwise multiplicative group privacy for discrete $\epsilon$-pure DP mechanisms. -/
theorem IsPureDP.pointwise_group_privacy_hammingDist {X Y : Type*} [DecidableEq X] {n : ℕ}
    {M : (Fin n → X) → Y → ℝ} {ε : ℝ}
    (hM : InformationTheory.IsPureDP InformationTheory.AdjacentDatasets M ε)
    (D D' : Fin n → X) (y : Y) :
    M D y ≤ Real.exp (ε * (hammingDist D D' : ℝ)) * M D' y := by
  simpa using IsPureDP.group_privacy_hammingDist hM D D' {y}

/-- Geometric-slack group privacy along a $k$-step chain for measure $(\epsilon, \delta)$-DP. -/
theorem IsDifferentiallyPrivate.adjChain_geometric {X Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → X) → Measure Y} {ε δ : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ) {k : ℕ} {D₀ Dₖ : Fin n → X}
    (hChain : InformationTheory.AdjChain InformationTheory.AdjacentDatasets k D₀ Dₖ)
    {A : Set Y} (hA : MeasurableSet A) :
    (M D₀).real A ≤ Real.exp ((k : ℝ) * ε) * (M Dₖ).real A +
      δ * ∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * ε) := by
  have hM_iff := (InformationTheory.isDifferentiallyPrivate_iff M ε δ).mp hM
  induction hChain with
  | zero _ => simp
  | @succ k x₀ xₖ x' _ hStep ih =>
    have hMul := mul_le_mul_of_nonneg_left
      (((hM_iff xₖ x' hStep).approxIndistinguishableReal hA).1) (Real.exp_nonneg ((k : ℝ) * ε))
    have hExp : Real.exp ((k : ℝ) * ε) * Real.exp ε = Real.exp (((k + 1 : ℕ) : ℝ) * ε) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [mul_add, ← mul_assoc, hExp] at hMul; rw [Finset.sum_range_succ]; linarith
/-- Repaired measure-theoretic $(\epsilon, \delta)$-DP group privacy with geometric slack. -/
theorem IsDifferentiallyPrivate.group_privacy_hammingDist_approx {X Y : Type*} [DecidableEq X]
    [MeasurableSpace Y] {n : ℕ} {M : (Fin n → X) → Measure Y} {ε δ : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ) (D D' : Fin n → X)
    {A : Set Y} (hA : MeasurableSet A) :
    (M D).real A ≤ Real.exp (ε * (hammingDist D D' : ℝ)) * (M D').real A +
      δ * ∑ i ∈ Finset.range (hammingDist D D'), Real.exp ((i : ℝ) * ε) := by
  rw [mul_comm ε]
  exact IsDifferentiallyPrivate.adjChain_geometric hM
    (InformationTheory.adjChain_adjacentDatasets_hammingDist D D') hA
/-- Pure-DP ($\delta = 0$) measure-theoretic multiplicative group privacy across $D, D' \in X^n$. -/
theorem IsDifferentiallyPrivate.group_privacy_hammingDist_pure {X Y : Type*} [DecidableEq X]
    [MeasurableSpace Y] {n : ℕ} {M : (Fin n → X) → Measure Y} {ε : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε 0) (D D' : Fin n → X)
    {A : Set Y} (hA : MeasurableSet A) :
    (M D).real A ≤ Real.exp (ε * (hammingDist D D' : ℝ)) * (M D').real A := by
  simpa using IsDifferentiallyPrivate.group_privacy_hammingDist_approx hM D D' hA

/-- Two reward lists $r, r' \in R^T$ are joined by a `hammingDist r r'`-step `AdjacentListsOn R`
chain. -/
theorem adjChain_adjacentListsOn_hammingDist [DecidableEq ℝ] {T : ℕ} {R : Set ℝ}
    {r r' : Fin T → ℝ} (hr : ∀ t, r t ∈ R) (hr' : ∀ t, r' t ∈ R) :
    InformationTheory.AdjChain (AdjacentListsOn R) (hammingDist r r') r r' := by
  generalize hk : hammingDist r r' = k
  induction k generalizing r r' with
  | zero => rw [hammingDist_eq_zero] at hk; subst hk; exact InformationTheory.AdjChain.zero r
  | succ k ih =>
    have hpos : 0 < (Finset.univ.filter fun i : Fin T ↦ r i ≠ r' i).card := by
      rw [← hammingDist, hk]; exact Nat.succ_pos k
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
    have hne : r i₀ ≠ r' i₀ := (Finset.mem_filter.mp hi₀).2
    let u : Fin T → ℝ := Function.update r' i₀ (r i₀)
    have hu : ∀ t, u t ∈ R := fun t ↦ by
      dsimp [u]; by_cases ht : t = i₀ <;> [(subst ht; simp [hr]); simp [ht, hr']]
    have hfilter : (Finset.univ.filter fun i : Fin T ↦ r i ≠ r' i) =
        insert i₀ (Finset.univ.filter fun i : Fin T ↦ r i ≠ u i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, u]
      by_cases hi : i = i₀ <;> [(subst hi; simp [hne]); simp [hi]]
    have hnotMem : i₀ ∉ Finset.univ.filter fun i : Fin T ↦ r i ≠ u i := by simp [u]
    have hcard : hammingDist r u = k := by
      have h1 : hammingDist r r' = hammingDist r u + 1 := by
        simp only [hammingDist]; rw [hfilter, Finset.card_insert_of_notMem hnotMem]
      omega
    exact InformationTheory.AdjChain.succ (ih hr hu hcard)
      ⟨hu, hr', (InformationTheory.adjacentDatasets_update r' i₀ (r i₀)).symm⟩

/-- Pointwise domain-restricted View DP multiplicative group privacy across $r, r' \in R^T$. -/
theorem IsViewDPOn.viewMechanism_le_exp_mul_hammingDist [DecidableEq ℝ] {K T : ℕ} {R : Set ℝ}
    {π : BanditPolicy K T} {ε : ℝ} (h : IsViewDPOn R π ε) {r r' : Fin T → ℝ}
    (hr : ∀ t, r t ∈ R) (hr' : ∀ t, r' t ∈ R) (a : Fin T → Fin K) :
    viewMechanism π r a ≤ Real.exp (ε * (hammingDist r r' : ℝ)) * viewMechanism π r' a := by
  rw [mul_comm ε]; exact h.pointwise_of_adjChain (adjChain_adjacentListsOn_hammingDist hr hr') a
/-- Event-level domain-restricted View DP multiplicative group privacy across $r, r' \in R^T$. -/
theorem IsViewDPOn.sum_viewMechanism_le_exp_mul_hammingDist [DecidableEq ℝ] {K T : ℕ} {R : Set ℝ}
    {π : BanditPolicy K T} {ε : ℝ} (h : IsViewDPOn R π ε) {r r' : Fin T → ℝ}
    (hr : ∀ t, r t ∈ R) (hr' : ∀ t, r' t ∈ R) (A : Finset (Fin T → Fin K)) :
    ∑ a ∈ A, viewMechanism π r a ≤
      Real.exp (ε * (hammingDist r r' : ℝ)) * (∑ a ∈ A, viewMechanism π r' a) := by
  rw [mul_comm ε]; exact h.adjChain (adjChain_adjacentListsOn_hammingDist hr hr') A

private lemma hammingDist_boolToReal_comp [DecidableEq ℝ] {T : ℕ} (b b' : Fin T → Bool) :
    hammingDist (boolToReal ∘ b) (boolToReal ∘ b') = hammingDist b b' := by
  refine congrArg Finset.card (Finset.filter_congr fun t _ ↦ ?_)
  dsimp only [Function.comp_apply]; cases b t <;> cases b' t <;> simp
/-- `DecidableEq ℝ`-free Bernoulli-reward View DP group privacy for `boolToReal ∘ b`. -/
theorem IsViewDPOn.viewMechanism_boolToReal_le_of_Icc {K T : ℕ} {π : BanditPolicy K T} {ε : ℝ}
    (h : IsViewDPOn (Set.Icc 0 1) π ε) (b b' : Fin T → Bool) (a : Fin T → Fin K) :
    viewMechanism π (boolToReal ∘ b) a ≤
      Real.exp (ε * (hammingDist b b' : ℝ)) * viewMechanism π (boolToReal ∘ b') a := by
  classical
  rw [← hammingDist_boolToReal_comp b b']
  exact h.viewMechanism_le_exp_mul_hammingDist (r := boolToReal ∘ b) (r' := boolToReal ∘ b')
    (fun t ↦ boolToReal_mem_Icc (b t)) (fun t ↦ boolToReal_mem_Icc (b' t)) a
/-- Event-level `DecidableEq ℝ`-free Bernoulli-reward View DP group privacy on `Set.Icc 0 1`. -/
theorem IsViewDPOn.sum_viewMechanism_boolToReal_le_of_Icc {K T : ℕ} {π : BanditPolicy K T} {ε : ℝ}
    (h : IsViewDPOn (Set.Icc 0 1) π ε) (b b' : Fin T → Bool) (A : Finset (Fin T → Fin K)) :
    ∑ a ∈ A, viewMechanism π (boolToReal ∘ b) a ≤
      Real.exp (ε * (hammingDist b b' : ℝ)) * (∑ a ∈ A, viewMechanism π (boolToReal ∘ b') a) := by
  classical
  rw [← hammingDist_boolToReal_comp b b']
  exact h.sum_viewMechanism_le_exp_mul_hammingDist (r := boolToReal ∘ b) (r' := boolToReal ∘ b')
    (fun t ↦ boolToReal_mem_Icc (b t)) (fun t ↦ boolToReal_mem_Icc (b' t)) A
/-- Pointwise View DP multiplicative group privacy across reward lists $r, r' \in \mathbb{R}^T$. -/
theorem IsViewDP.viewMechanism_le_exp_mul_hammingDist [DecidableEq ℝ] {K T : ℕ}
    {π : BanditPolicy K T} {ε : ℝ} (h : IsViewDP π ε) (r r' : Fin T → ℝ) (a : Fin T → Fin K) :
    viewMechanism π r a ≤ Real.exp (ε * (hammingDist r r' : ℝ)) * viewMechanism π r' a :=
  IsPureDP.pointwise_group_privacy_hammingDist h r r' a
/-- Event-level View DP multiplicative group privacy across $r, r' \in \mathbb{R}^T$. -/
theorem IsViewDP.sum_viewMechanism_le_exp_mul_hammingDist [DecidableEq ℝ] {K T : ℕ}
    {π : BanditPolicy K T} {ε : ℝ} (h : IsViewDP π ε) (r r' : Fin T → ℝ)
    (A : Finset (Fin T → Fin K)) :
    ∑ a ∈ A, viewMechanism π r a ≤
      Real.exp (ε * (hammingDist r r' : ℝ)) * (∑ a ∈ A, viewMechanism π r' a) :=
  IsPureDP.group_privacy_hammingDist h r r' A

/-- Discrete $(\epsilon, \delta)$-DP group privacy along a $k$-step chain with geometric slack. -/
theorem IsApproxDP.adjChain_geometric {D Y : Type*} {Adj : D → D → Prop} {M : D → Y → ℝ}
    {ε δ : ℝ} (hM : InformationTheory.IsApproxDP Adj M ε δ) {k : ℕ} {x₀ xₖ : D}
    (hChain : InformationTheory.AdjChain Adj k x₀ xₖ) (A : Finset Y) :
    ∑ y ∈ A, M x₀ y ≤ Real.exp ((k : ℝ) * ε) * (∑ y ∈ A, M xₖ y) +
      δ * ∑ i ∈ Finset.range k, Real.exp ((i : ℝ) * ε) := by
  have hM_iff := InformationTheory.isApproxDP_iff.mp hM
  induction hChain with
  | zero _ => simp
  | @succ k x₀ xₖ x' _ hStep ih =>
    have hMul := mul_le_mul_of_nonneg_left (hM_iff hStep A) (Real.exp_nonneg ((k : ℝ) * ε))
    have hExp : Real.exp ((k : ℝ) * ε) * Real.exp ε = Real.exp (((k + 1 : ℕ) : ℝ) * ε) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [mul_add, ← mul_assoc, hExp] at hMul; rw [Finset.sum_range_succ]; linarith
/-- Repaired discrete $(\epsilon, \delta)$-DP group privacy across $D, D' \in X^n$. -/
theorem IsApproxDP.group_privacy_hammingDist {X Y : Type*} [DecidableEq X] {n : ℕ}
    {M : (Fin n → X) → Y → ℝ} {ε δ : ℝ}
    (hM : InformationTheory.IsApproxDP InformationTheory.AdjacentDatasets M ε δ)
    (D D' : Fin n → X) (A : Finset Y) :
    ∑ y ∈ A, M D y ≤ Real.exp (ε * (hammingDist D D' : ℝ)) * (∑ y ∈ A, M D' y) +
      δ * ∑ i ∈ Finset.range (hammingDist D D'), Real.exp ((i : ℝ) * ε) := by
  rw [mul_comm ε]
  exact IsApproxDP.adjChain_geometric hM
    (InformationTheory.adjChain_adjacentDatasets_hammingDist D D') A

/-- For $n \ge 1$, $\epsilon \ge 0$, and $\delta \in (0, 1)$, there exist an $(\epsilon, \delta)$-DP
discrete Markov kernel on $\mathrm{Fin}\,n \to \mathrm{Bool}$, datasets $D, D'$ at Hamming distance
$1$, and an event $A$ violating $M_D(A) \le e^{\epsilon d_{\mathrm{Ham}}(D, D')} M_{D'}(A)$. -/
theorem exists_approxDP_not_pure_group_privacy_bound {n : ℕ} [NeZero n] {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ (M : (Fin n → Bool) → Bool → ℝ) (D D' : Fin n → Bool) (A : Finset Bool),
      InformationTheory.IsDiscreteMarkovKernel M ∧
      InformationTheory.IsApproxDP InformationTheory.AdjacentDatasets M ε δ ∧
      hammingDist D D' = 1 ∧
      Real.exp (ε * (hammingDist D D' : ℝ)) * (∑ y ∈ A, M D' y) < ∑ y ∈ A, M D y := by
  let M : (Fin n → Bool) → Bool → ℝ :=
    fun D b ↦ if D 0 then (if b then δ else 1 - δ) else (if b then 0 else 1)
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hM : InformationTheory.IsDiscreteMarkovKernel M := by
    rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun D b ↦ by dsimp [M]; cases D 0 <;> cases b <;> simp <;> linarith [hδ.1, hδ.2],
      fun D ↦ by rw [Fintype.sum_bool]; dsimp [M]; cases D 0 <;> simp⟩
  have hDP : InformationTheory.IsApproxDP InformationTheory.AdjacentDatasets M ε δ := by
    rw [InformationTheory.isApproxDP_iff]; intro D D' _ S
    have hS : ∀ g : Bool → ℝ, ∑ b ∈ S, g b =
        (if true ∈ S then g true else 0) + (if false ∈ S then g false else 0) := fun g ↦ by
      have hEq : S = Finset.univ.filter (· ∈ S) := by ext b; simp
      rw [hEq, Finset.sum_filter, Fintype.sum_bool]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum_le : ∑ b ∈ S, M D b ≤ (∑ b ∈ S, M D' b) + δ := by
      rw [hS, hS]; dsimp [M]; cases D 0 <;> cases D' 0 <;> split_ifs <;> linarith [hδ.1, hδ.2]
    nlinarith [hM.sum_finset_nonneg D' S]
  let D' : Fin n → Bool := fun _ ↦ false
  let D : Fin n → Bool := Function.update D' 0 true
  have hHam : hammingDist D D' = 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ D i ≠ D' i) = {0} := by
      ext i; by_cases hi : i = 0 <;> simp [D, D', hi]
    simp only [hammingDist, hfilt, Finset.card_singleton]
  refine ⟨M, D, D', {true}, hM, hDP, hHam, ?_⟩; simp [M, D, D', hδ.1]

/-- Measure-theoretic counterpart of `exists_approxDP_not_pure_group_privacy_bound`. -/
theorem exists_differentiallyPrivate_not_pure_group_privacy_bound {n : ℕ} [NeZero n] {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ (M : (Fin n → Bool) → Measure Bool) (D D' : Fin n → Bool) (A : Set Bool),
      (∀ S, IsProbabilityMeasure (M S)) ∧ InformationTheory.IsDifferentiallyPrivate M ε δ ∧
      MeasurableSet A ∧ hammingDist D D' = 1 ∧
      Real.exp (ε * (hammingDist D D' : ℝ)) * (M D').real A < (M D).real A := by
  obtain ⟨M₀, D, D', A, hM₀, hDP₀, hHam, hlt⟩ :=
    exists_approxDP_not_pure_group_privacy_bound (n := n) hε hδ
  refine ⟨hM₀.toMeasure, D, D', (A : Set Bool), hM₀.toMeasure_isProbabilityMeasure,
    hDP₀.isDifferentiallyPrivate_toMeasure hM₀, A.measurableSet, hHam, ?_⟩
  simpa [hM₀.measureReal_toMeasure_finset] using hlt

/-- Finite-family product discrete Markov kernel $\prod_{i \in \iota} M_i(D, y_i)$. -/
noncomputable def piKernel {D ι : Type*} [Fintype ι] {Y : ι → Type*}
    (M : ∀ i : ι, D → Y i → ℝ) (x : D) (y : ∀ i : ι, Y i) : ℝ := ∏ i : ι, M i x (y i)
/-- Product closure of `IsDiscreteMarkovKernel` under `piKernel`. -/
theorem IsDiscreteMarkovKernel.piKernel {D ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*}
    [∀ i, Fintype (Y i)] {M : ∀ i : ι, D → Y i → ℝ}
    (hM : ∀ i : ι, InformationTheory.IsDiscreteMarkovKernel (M i)) :
    InformationTheory.IsDiscreteMarkovKernel (piKernel M) := by
  rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x y ↦ Finset.prod_nonneg fun i _ ↦ (hM i).nonneg x (y i), fun x ↦ ?_⟩
  change ∑ y : ∀ i : ι, Y i, ∏ i : ι, M i x (y i) = 1
  rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ ↦ (hM i).sum_eq_one x

/-- Simple composition for discrete pure DP: `piKernel M` is $(\sum_i \epsilon_i)$-pure DP. -/
theorem IsPureDP.piKernel_simpleComposition {D ι : Type*} [Fintype ι] {Y : ι → Type*}
    {Adj : D → D → Prop} {M : ∀ i : ι, D → Y i → ℝ} {ε : ι → ℝ}
    (hM : ∀ i : ι, InformationTheory.IsPureDP Adj (M i) (ε i)) (hnn : ∀ i x y, 0 ≤ M i x y) :
    InformationTheory.IsPureDP Adj (piKernel M) (∑ i : ι, ε i) := by
  rw [InformationTheory.isPureDP_iff_pointwise]; intro x x' hx y
  simp only [piKernel, Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ ↦ hnn i x (y i)) fun i _ ↦ (hM i).pointwise hx (y i)

private def pushKernel {A B : Type*} [DecidableEq B] (f : A → B) (a : A) (b : B) : ℝ :=
  if f a = b then 1 else 0
private lemma isDiscreteMarkovKernel_pushKernel {A B : Type*} [Fintype B] [DecidableEq B]
    (f : A → B) : InformationTheory.IsDiscreteMarkovKernel (pushKernel f) := by
  rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  exact ⟨fun _ _ ↦ by dsimp [pushKernel]; split_ifs <;> norm_num, fun _ ↦ by simp [pushKernel]⟩
private lemma compKernel_pushKernel_equiv {D A B : Type*} [Fintype A] [DecidableEq B]
    (N : D → A → ℝ) (e : A ≃ B) :
    InformationTheory.compKernel N (pushKernel e) = fun x b ↦ N x (e.symm b) := by
  classical
  ext x b; have heq : ∀ y : A, (e y = b) ↔ (y = e.symm b) := fun _ ↦ e.eq_symm_apply.symm
  simp only [InformationTheory.compKernel_apply, pushKernel, mul_ite, mul_one, mul_zero, heq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Simple composition for discrete $(\epsilon_i, \delta_i)$-DP via `piKernel`. -/
theorem IsApproxDP.piKernel_simpleComposition {D ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, Fintype (Y i)] {Adj : D → D → Prop} {M : ∀ i : ι, D → Y i → ℝ} {ε δ : ι → ℝ}
    (hM : ∀ i : ι, InformationTheory.IsApproxDP Adj (M i) (ε i) (δ i))
    (hK : ∀ i : ι, InformationTheory.IsDiscreteMarkovKernel (M i)) :
    InformationTheory.IsApproxDP Adj (piKernel M) (∑ i : ι, ε i) (∑ i : ι, δ i) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦ ∀ {Z : α → Type _} [∀ i, Fintype (Z i)]
      (M' : ∀ i : α, D → Z i → ℝ) (ε' δ' : α → ℝ),
      (∀ i, InformationTheory.IsApproxDP Adj (M' i) (ε' i) (δ' i)) →
      (∀ i, InformationTheory.IsDiscreteMarkovKernel (M' i)) →
      InformationTheory.IsApproxDP Adj (piKernel M') (∑ i : α, ε' i) (∑ i : α, δ' i))
    ?_ ?_ ?_ ι M ε δ hM hK
  · intro α β _ e ih Z _ M' ε' δ' hM' hK'
    let _ : Fintype α := Fintype.ofEquiv β e.symm; let _ : DecidableEq α := Classical.decEq α
    have h1 := ih (fun a ↦ M' (e a)) (fun a ↦ ε' (e a)) (fun a ↦ δ' (e a))
      (fun a ↦ hM' (e a)) (fun a ↦ hK' (e a))
    rw [Equiv.sum_comp e ε', Equiv.sum_comp e δ'] at h1
    let E : (∀ a : α, Z (e a)) ≃ (∀ b : β, Z b) := Equiv.piCongrLeft Z e
    have hcomp : InformationTheory.compKernel (piKernel fun a ↦ M' (e a)) (pushKernel E) =
        piKernel M' := by
      rw [compKernel_pushKernel_equiv]; ext x v; exact Equiv.prod_comp e fun b ↦ M' b x (v b)
    rw [← hcomp]; exact h1.compKernel (isDiscreteMarkovKernel_pushKernel E)
  · intro Z _ M' ε' δ' _ _; rw [InformationTheory.isApproxDP_iff]; intro x x' _ S
    have hsum0e : (∑ i : PEmpty, ε' i) = 0 := rfl; have hsum0d : (∑ i : PEmpty, δ' i) = 0 := rfl
    have h1 : ∀ y : ∀ i : PEmpty, Z i, piKernel M' x y = 1 := fun _ ↦ rfl
    have h2 : ∀ y : ∀ i : PEmpty, Z i, piKernel M' x' y = 1 := fun _ ↦ rfl
    simp only [hsum0e, hsum0d, Real.exp_zero, one_mul, add_zero, h1, h2, le_rfl]
  · intro α _ ih Z _ M' ε' δ' hM' hK'; let _ : DecidableEq α := Classical.decEq α
    have htail := ih (fun a ↦ M' (some a)) (fun a ↦ ε' (some a)) (fun a ↦ δ' (some a))
      (fun a ↦ hM' (some a)) (fun a ↦ hK' (some a))
    have hprod := (hM' none).prodKernel htail (hK' none)
      (IsDiscreteMarkovKernel.piKernel fun a ↦ hK' (some a))
    rw [Fintype.sum_option, Fintype.sum_option]
    let ev : Z none × (∀ a : α, Z (some a)) ≃ ∀ o : Option α, Z o :=
      { toFun := fun p o ↦ Option.casesOn o p.1 p.2, invFun := fun f ↦ (f none, fun a ↦ f (some a)),
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun f ↦ funext fun o ↦ by cases o <;> rfl }
    have hcomp : InformationTheory.compKernel
        (InformationTheory.prodKernel (M' none) (piKernel fun a : α ↦ M' (some a)))
        (pushKernel ev) = piKernel M' := by
      rw [compKernel_pushKernel_equiv]; ext x v
      simp [InformationTheory.prodKernel_apply, piKernel, Fintype.prod_option, ev]
    rw [← hcomp]; exact hprod.compKernel (isDiscreteMarkovKernel_pushKernel ev)

/-- Zero-concentrated differential privacy ($\rho$-zCDP) for a measure-valued mechanism on $X^n$. -/
def IsZCDP {X Y : Type*} [MeasurableSpace Y] {n : ℕ} (M : (Fin n → X) → Measure Y) (ρ : ℝ) :
    Prop :=
  ∀ ⦃D D' : Fin n → X⦄, InformationTheory.AdjacentDatasets D D' → ∀ α : ℝ, 1 < α →
    InformationTheory.renyiDiv (ENNReal.ofReal α) (M D) (M D') ≤ ENNReal.ofReal (ρ * α)
/-- Simple composition for $\rho_i$-zCDP ($\rho_i \ge 0$): $D \mapsto \bigotimes_i M_i(D)$ is
$(\sum_i \rho_i)$-zCDP. -/
theorem IsZCDP.simpleComposition {X ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {n : ℕ} {M : ∀ i : ι, (Fin n → X) → Measure (Y i)}
    [∀ i D, IsProbabilityMeasure (M i D)] {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hM : ∀ i, IsZCDP (M i) (ρ i)) :
    IsZCDP (fun D ↦ Measure.pi fun i ↦ M i D) (∑ i : ι, ρ i) := by
  intro D D' hAdj α hα
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one hα)).ne'
  rw [InformationTheory.renyiDiv_pi _ _ hα0, Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hρ i) (le_trans zero_le_one hα.le)]
  exact Finset.sum_le_sum fun i _ ↦ hM i hAdj α hα

/-- Parallel composition for discrete $(\epsilon, \delta)$-DP over pairwise disjoint slices. -/
theorem IsApproxDP.piKernel_parallel {X ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, Fintype (Y i)] {n : ℕ} {S : ι → Set (Fin n)}
    (hDisj : Set.Pairwise Set.univ (Disjoint on S))
    {M : ∀ i : ι, (Fin n → X) → Y i → ℝ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hLoc : ∀ (i : ι) ⦃D D' : Fin n → X⦄, (∀ t ∈ S i, D t = D' t) → M i D = M i D')
    (hM : ∀ i : ι, InformationTheory.IsApproxDP InformationTheory.AdjacentDatasets (M i) ε δ)
    (hK : ∀ i : ι, InformationTheory.IsDiscreteMarkovKernel (M i)) :
    InformationTheory.IsApproxDP InformationTheory.AdjacentDatasets (piKernel M) ε δ := by
  classical
  rw [InformationTheory.isApproxDP_iff]; intro D D' hAdj0 E
  obtain ⟨t₀, hAdj⟩ := (InformationTheory.adjacentDatasets_iff D D').mp hAdj0
  by_cases hex : ∃ i₀ : ι, t₀ ∈ S i₀
  · rcases hex with ⟨i₀, hi₀⟩
    have hEq_other : ∀ i : ι, i ≠ i₀ → M i D = M i D' := fun i hi ↦
      hLoc i fun t ht ↦ hAdj t fun h ↦
        Set.disjoint_left.mp (hDisj (Set.mem_univ i) (Set.mem_univ i₀) hi) ht (h ▸ hi₀)
    let ε' : ι → ℝ := fun i ↦ if i = i₀ then ε else 0
    let δ' : ι → ℝ := fun i ↦ if i = i₀ then δ else 0
    let AdjPair : (Fin n → X) → (Fin n → X) → Prop := fun A B ↦ A = D ∧ B = D'
    have hM' : ∀ i : ι, InformationTheory.IsApproxDP AdjPair (M i) (ε' i) (δ' i) := fun i ↦ by
      rw [InformationTheory.isApproxDP_iff]; rintro A B ⟨rfl, rfl⟩ F
      by_cases hi : i = i₀
      · subst hi; simp only [ε', δ', ↓reduceIte]
        exact (InformationTheory.isApproxDP_iff.mp (hM i)) hAdj0 F
      · simp only [ε', δ', hi, ↓reduceIte, Real.exp_zero, one_mul, add_zero, hEq_other i hi, le_rfl]
    have hcomp := IsApproxDP.piKernel_simpleComposition hM' hK
    have hsum_ε : ∑ i : ι, ε' i = ε := by simp [ε']
    have hsum_δ : ∑ i : ι, δ' i = δ := by simp [δ']
    rw [hsum_ε, hsum_δ] at hcomp; exact (InformationTheory.isApproxDP_iff.mp hcomp) ⟨rfl, rfl⟩ E
  · push Not at hex
    have hEq_all : piKernel M D = piKernel M D' := by
      ext y; simp only [piKernel]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hLoc i fun t ht ↦ hAdj t fun h ↦ hex i (h ▸ ht)]
    rw [hEq_all]
    nlinarith [Real.one_le_exp hε, (IsDiscreteMarkovKernel.piKernel hK).sum_finset_nonneg D' E]

/-- Parallel composition for discrete pure $\epsilon$-DP over pairwise disjoint dataset slices. -/
theorem IsPureDP.piKernel_parallel {X ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, Fintype (Y i)] {n : ℕ} {S : ι → Set (Fin n)}
    (hDisj : Set.Pairwise Set.univ (Disjoint on S))
    {M : ∀ i : ι, (Fin n → X) → Y i → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hLoc : ∀ (i : ι) ⦃D D' : Fin n → X⦄, (∀ t ∈ S i, D t = D' t) → M i D = M i D')
    (hM : ∀ i : ι, InformationTheory.IsPureDP InformationTheory.AdjacentDatasets (M i) ε)
    (hK : ∀ i : ι, InformationTheory.IsDiscreteMarkovKernel (M i)) :
    InformationTheory.IsPureDP InformationTheory.AdjacentDatasets (piKernel M) ε :=
  InformationTheory.isPureDP_iff.mpr (IsApproxDP.piKernel_parallel hDisj hε le_rfl hLoc
    (fun i ↦ InformationTheory.isPureDP_iff.mp (hM i)) hK)

/-- Parallel composition for heterogeneous $\rho_i$-zCDP over pairwise disjoint slices. -/
theorem IsZCDP.parallelComposition_of_le {X ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {n : ℕ} {S : ι → Set (Fin n)}
    (hDisj : Set.Pairwise Set.univ (Disjoint on S))
    {M : ∀ i : ι, (Fin n → X) → Measure (Y i)} [∀ i D, IsProbabilityMeasure (M i D)]
    {ρ : ι → ℝ} {ρMax : ℝ} (hLoc : ∀ (i : ι) ⦃D D' : Fin n → X⦄,
      (∀ t ∈ S i, D t = D' t) → M i D = M i D')
    (hM : ∀ i : ι, IsZCDP (M i) (ρ i)) (hρ : ∀ i : ι, ρ i ≤ ρMax) :
    IsZCDP (fun D ↦ Measure.pi fun i ↦ M i D) ρMax := by
  classical
  intro D D' hAdj0 α hα
  obtain ⟨t₀, hAdj⟩ := (InformationTheory.adjacentDatasets_iff D D').mp hAdj0
  have hα0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one hα)).ne'
  rw [InformationTheory.renyiDiv_pi _ _ hα0]
  by_cases hex : ∃ i₀ : ι, t₀ ∈ S i₀
  · rcases hex with ⟨i₀, hi₀⟩
    rw [Finset.sum_eq_single i₀]
    · exact (hM i₀ hAdj0 α hα).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hρ i₀) (zero_le_one.trans hα.le)))
    · intro i _ hi
      have hEq : M i D = M i D' := hLoc i fun t ht ↦ hAdj t fun h ↦
        Set.disjoint_left.mp (hDisj (Set.mem_univ i) (Set.mem_univ i₀) hi) ht (h ▸ hi₀)
      rw [hEq, InformationTheory.renyiDiv_self]
    · simp
  · push Not at hex
    have hzero : ∑ i : ι, InformationTheory.renyiDiv (ENNReal.ofReal α) (M i D) (M i D') = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hLoc i fun t ht ↦ hAdj t fun h ↦ hex i (h ▸ ht), InformationTheory.renyiDiv_self]
    rw [hzero]; exact zero_le

/-- Parallel composition for $\rho_i$-zCDP on nonempty $\iota$, achieving $(\max_i \rho_i)$-zCDP. -/
theorem IsZCDP.parallelComposition_sup {X ι : Type*} [Fintype ι] [Nonempty ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {n : ℕ} {S : ι → Set (Fin n)}
    (hDisj : Set.Pairwise Set.univ (Disjoint on S))
    {M : ∀ i : ι, (Fin n → X) → Measure (Y i)} [∀ i D, IsProbabilityMeasure (M i D)]
    {ρ : ι → ℝ} (hLoc : ∀ (i : ι) ⦃D D' : Fin n → X⦄, (∀ t ∈ S i, D t = D' t) → M i D = M i D')
    (hM : ∀ i : ι, IsZCDP (M i) (ρ i)) :
    IsZCDP (fun D ↦ Measure.pi fun i ↦ M i D) (Finset.univ.sup' Finset.univ_nonempty ρ) :=
  IsZCDP.parallelComposition_of_le hDisj hLoc hM fun i ↦ Finset.le_sup' ρ (Finset.mem_univ i)
/-- Parallel composition for homogeneous $\rho$-zCDP mechanisms over pairwise disjoint slices. -/
theorem IsZCDP.parallelComposition {X ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {n : ℕ} {S : ι → Set (Fin n)}
    (hDisj : Set.Pairwise Set.univ (Disjoint on S))
    {M : ∀ i : ι, (Fin n → X) → Measure (Y i)} [∀ i D, IsProbabilityMeasure (M i D)]
    {ρ : ℝ} (hLoc : ∀ (i : ι) ⦃D D' : Fin n → X⦄, (∀ t ∈ S i, D t = D' t) → M i D = M i D')
    (hM : ∀ i : ι, IsZCDP (M i) ρ) :
    IsZCDP (fun D ↦ Measure.pi fun i ↦ M i D) ρ :=
  IsZCDP.parallelComposition_of_le hDisj hLoc hM fun _ ↦ le_rfl

/-- Vector Laplace mechanism $\mathcal{M}_L(f, \epsilon)(D) = f(D) + (Y_i)_{i \in \iota}$ with
$Y_i \sim \mathrm{Lap}(s / \epsilon)$. -/
noncomputable def laplaceMechanism {X ι : Type*} [Fintype ι] {n : ℕ}
    (f : (Fin n → X) → (ι → ℝ)) (s ε : ℝ) (D : Fin n → X) : Measure (ι → ℝ) :=
  InformationTheory.laplacePiMeasure (f D) (s / ε)
/-- Pure $\epsilon$-DP of `laplaceMechanism f s ε` for $\ell_1$-sensitivity $s > 0$ and
$\epsilon > 0$. -/
theorem isDifferentiallyPrivate_laplaceMechanism_of_l1Sensitivity {X ι : Type*} [Fintype ι]
    {n : ℕ} {f : (Fin n → X) → (ι → ℝ)} {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hf : ∀ D D' : Fin n → X, InformationTheory.AdjacentDatasets D D' →
      ∑ i : ι, |f D i - f D' i| ≤ s) :
    InformationTheory.IsDifferentiallyPrivate (laplaceMechanism f s ε) ε 0 :=
  InformationTheory.isDifferentiallyPrivate_laplaceMechanism hs hε hf

end ExistingDPProperties

section ContinualRelease

/-- Partition of $T$ rounds into $m$ contiguous phases $0 = t_0 < t_1 < \dots < t_m = T$. -/
structure PhasePartition (T m : ℕ) where
  /-- Phase boundary $t_p \in \{0, \dots, T\}$ for $p \in \mathrm{Fin}\,(m + 1)$. -/
  boundary : Fin (m + 1) → ℕ
  /-- The initial boundary starts at $0$. -/
  boundary_zero : boundary 0 = 0
  /-- The terminal boundary equals the horizon $T$. -/
  boundary_last : boundary (Fin.last m) = T
  /-- Strict monotonicity $t_0 < t_1 < \dots < t_m$ of phase boundaries. -/
  strictMono : StrictMono boundary

private lemma PhasePartition.val_le_boundary {T m : ℕ} (P : PhasePartition T m) :
    ∀ i : Fin (m + 1), i.1 ≤ P.boundary i
  | ⟨0, _⟩ => Nat.zero_le _
  | ⟨k + 1, hk⟩ => Nat.succ_le_of_lt (lt_of_le_of_lt
      (P.val_le_boundary ⟨k, Nat.lt_of_succ_lt hk⟩)
      (P.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
/-- Every `PhasePartition T m` satisfies $m \le T$. -/
theorem PhasePartition.le_horizon {T m : ℕ} (P : PhasePartition T m) : m ≤ T :=
  P.boundary_last ▸ P.val_le_boundary (Fin.last m)

/-- The $p$-th half-open phase interval $\{t \in \mathrm{Fin}\,T \mid t_p \le t < t_{p+1}\}$. -/
def PhasePartition.phaseInterval {T m : ℕ} (P : PhasePartition T m) (p : Fin m) : Finset (Fin T) :=
  Finset.univ.filter fun t : Fin T ↦ P.boundary (Fin.castSucc p) ≤ t.1 ∧ t.1 < P.boundary p.succ
@[simp, grind =] theorem PhasePartition.mem_phaseInterval_iff {T m : ℕ} (P : PhasePartition T m)
    (p : Fin m) (t : Fin T) :
    t ∈ P.phaseInterval p ↔ P.boundary (Fin.castSucc p) ≤ t.1 ∧ t.1 < P.boundary p.succ := by
  simp [PhasePartition.phaseInterval]
/-- Distinct phase intervals `P.phaseInterval p` and `P.phaseInterval q` are disjoint. -/
theorem PhasePartition.disjoint_phaseInterval {T m : ℕ} (P : PhasePartition T m) {p q : Fin m}
    (hpq : p ≠ q) : Disjoint (P.phaseInterval p) (P.phaseInterval q) := by
  rw [Finset.disjoint_left]; intro t htp htq; rw [P.mem_phaseInterval_iff] at htp htq
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have := P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt); omega
  · have := P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt); omega
/-- Pairwise disjointness of coerced phase slices `p ↦ (P.phaseInterval p : Set (Fin T))`. -/
theorem PhasePartition.pairwise_disjoint_coe_phaseInterval {T m : ℕ} (P : PhasePartition T m) :
    Set.Pairwise Set.univ (Disjoint on fun p : Fin m ↦ (P.phaseInterval p : Set (Fin T))) :=
  fun _ _ _ _ hpq ↦ Finset.disjoint_coe.mpr (P.disjoint_phaseInterval hpq)

/-- Phase partial sum $\sum_{t \in \mathrm{phaseInterval}(p)} r_t$ of rewards during phase $p$. -/
def phasePartialSum {T m : ℕ} (P : PhasePartition T m) (r : Fin T → ℝ) (p : Fin m) : ℝ :=
  ∑ t ∈ P.phaseInterval p, r t

/-- On bounded rewards $r, r' \in [0, 1]^T$ differing in at most one round, `phasePartialSum P r`
has $\ell_1$-sensitivity at most $1$. -/
theorem l1Sensitivity_phasePartialSum_le_one {T m : ℕ} (P : PhasePartition T m)
    {r r' : Fin T → ℝ} (hAdj : AdjacentListsOn (Set.Icc 0 1) r r') :
    ∑ p : Fin m, |phasePartialSum P r p - phasePartialSum P r' p| ≤ 1 := by
  rcases hAdj with ⟨hr, hr', hAdj0⟩
  obtain ⟨t₀, ht₀⟩ := (InformationTheory.adjacentDatasets_iff r r').mp hAdj0
  have hterm : ∀ p : Fin m, |phasePartialSum P r p - phasePartialSum P r' p| =
      if t₀ ∈ P.phaseInterval p then |r t₀ - r' t₀| else 0 := fun p ↦ by
    dsimp only [phasePartialSum]; rw [← Finset.sum_sub_distrib]
    split_ifs with hmem
    · rw [Finset.sum_eq_single t₀]
      · intro t _ hne; rw [ht₀ t hne, sub_self]
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero, abs_zero]; intro t ht; rw [ht₀ t (fun h ↦ hmem (h ▸ ht)), sub_self]
  simp_rw [hterm]
  have hcard : (Finset.univ.filter fun p : Fin m ↦ t₀ ∈ P.phaseInterval p).card ≤ 1 := by
    rw [Finset.card_le_one]; intro p hp q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    by_contra hpq; exact Finset.disjoint_left.mp (P.disjoint_phaseInterval hpq) hp hq
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hdiff : |r t₀ - r' t₀| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hr t₀).1, (hr' t₀).2], by linarith [(hr t₀).2, (hr' t₀).1]⟩
  have hcr : ((Finset.univ.filter fun p : Fin m ↦ t₀ ∈ P.phaseInterval p).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  nlinarith [abs_nonneg (r t₀ - r' t₀)]

/-- Noisy phase partial-sum mechanism $\mathcal{P}$ with i.i.d. $\mathrm{Lap}(1 / \epsilon)$ noise
on $[0, 1]^T$. -/
noncomputable def noisyPartialSumMechanism {T m : ℕ} (P : PhasePartition T m) (ε : ℝ)
    (r : Fin T → Set.Icc (0 : ℝ) 1) : Measure (Fin m → ℝ) :=
  InformationTheory.laplacePiMeasure (phasePartialSum P fun t ↦ (r t : ℝ)) (1 / ε)
/-- For $\epsilon > 0$, `noisyPartialSumMechanism P ε` is pure $\epsilon$-DP on $[0, 1]^T$. -/
theorem isDifferentiallyPrivate_noisyPartialSumMechanism {T m : ℕ} (P : PhasePartition T m)
    {ε : ℝ} (hε : 0 < ε) :
    InformationTheory.IsDifferentiallyPrivate (noisyPartialSumMechanism P ε) ε 0 := by
  refine InformationTheory.isDifferentiallyPrivate_laplaceMechanism zero_lt_one hε fun r r' h ↦ ?_
  obtain ⟨t₀, hAdj⟩ := (InformationTheory.adjacentDatasets_iff r r').mp h
  exact l1Sensitivity_phasePartialSum_le_one P ⟨fun t ↦ (r t).2, fun t ↦ (r' t).2,
    (InformationTheory.adjacentDatasets_iff _ _).mpr
      ⟨t₀, fun t ht ↦ congrArg Subtype.val (hAdj t ht)⟩⟩

/-- Cumulative-sum post-processing map $x \mapsto (\sum_{p \le k} x_p)_{k \in \mathrm{Fin}\,m}$. -/
def cumulativeSumMap {m : ℕ} (x : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin m ↦ p ≤ k), x p
/-- Continuity of `cumulativeSumMap`. -/
theorem continuous_cumulativeSumMap {m : ℕ} :
    Continuous (cumulativeSumMap : (Fin m → ℝ) → (Fin m → ℝ)) :=
  continuous_pi fun _ ↦ by dsimp [cumulativeSumMap]; fun_prop
/-- Measurability of `cumulativeSumMap`. -/
theorem measurable_cumulativeSumMap {m : ℕ} :
    Measurable (cumulativeSumMap : (Fin m → ℝ) → (Fin m → ℝ)) :=
  continuous_cumulativeSumMap.measurable

/-- Disjoint-union decomposition of $\{t < t_{k+1}\}$ into $\bigsqcup_{p \le k} [t_p, t_{p+1})$. -/
theorem PhasePartition.biUnion_phaseInterval_Iic {T m : ℕ} (P : PhasePartition T m) (k : Fin m) :
    (Finset.univ.filter fun p : Fin m ↦ p ≤ k).biUnion P.phaseInterval =
      Finset.univ.filter fun t : Fin T ↦ t.1 < P.boundary k.succ := by
  ext t; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    P.mem_phaseInterval_iff]
  refine ⟨fun ⟨p, hpk, _, hlt⟩ ↦
      lt_of_lt_of_le hlt (P.strictMono.monotone (Fin.succ_le_succ_iff.mpr hpk)), fun hlt ↦ ?_⟩
  have hfind : ∀ (n : ℕ) (hn : n < m), t.1 < P.boundary (⟨n, hn⟩ : Fin m).succ →
      ∃ p : Fin m, p ≤ ⟨n, hn⟩ ∧ P.boundary p.castSucc ≤ t.1 ∧ t.1 < P.boundary p.succ := by
    intro n; induction n with
    | zero =>
      intro hn ht0; have h0 : (⟨0, hn⟩ : Fin m).castSucc = 0 := Fin.ext (by simp)
      exact ⟨⟨0, hn⟩, le_rfl, by rw [h0, P.boundary_zero]; exact Nat.zero_le t.1, ht0⟩
    | succ n ih =>
      intro hn htn; let k₀ : Fin m := ⟨n, Nat.lt_of_succ_lt hn⟩
      rcases lt_or_ge t.1 (P.boundary k₀.succ) with hlt0 | hge0
      · obtain ⟨p, hp, hge, hlt'⟩ := ih (Nat.lt_of_succ_lt hn) hlt0
        exact ⟨p, hp.trans (Fin.mk_le_mk.mpr (Nat.le_succ n)), hge, hlt'⟩
      · exact ⟨⟨n + 1, hn⟩, le_rfl, hge0, htn⟩
  exact hfind k.1 k.2 hlt

/-- Telescoping identity for `cumulativeSumMap` applied to noisy phase partial sums. -/
theorem cumulativeSumMap_phasePartialSum_add {T m : ℕ} (P : PhasePartition T m)
    (r : Fin T → ℝ) (Y : Fin m → ℝ) (k : Fin m) :
    cumulativeSumMap (fun p ↦ phasePartialSum P r p + Y p) k =
      (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < P.boundary k.succ), r t) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin m ↦ p ≤ k), Y p := by
  dsimp only [cumulativeSumMap, phasePartialSum]
  rw [Finset.sum_add_distrib, ← Finset.sum_biUnion, P.biUnion_phaseInterval_Iic]
  exact fun _ _ _ _ hpq ↦ P.disjoint_phaseInterval hpq

/-- Continual release mechanism $\mathcal{C} = \mathrm{cumulativeSumMap} \circ \mathcal{P}$ on
$[0, 1]^T$. -/
noncomputable def continualReleaseMechanism {T m : ℕ} (P : PhasePartition T m) (ε : ℝ)
    (r : Fin T → Set.Icc (0 : ℝ) 1) : Measure (Fin m → ℝ) :=
  (noisyPartialSumMechanism P ε r).map cumulativeSumMap
/-- For $\epsilon > 0$, `continualReleaseMechanism P ε` is pure $\epsilon$-DP on $[0, 1]^T$. -/
theorem isDifferentiallyPrivate_continualReleaseMechanism {T m : ℕ} (P : PhasePartition T m)
    {ε : ℝ} (hε : 0 < ε) :
    InformationTheory.IsDifferentiallyPrivate (continualReleaseMechanism P ε) ε 0 :=
  IsDifferentiallyPrivate.postProcess_map (isDifferentiallyPrivate_noisyPartialSumMechanism P hε)
    measurable_cumulativeSumMap

/-- For $\epsilon > 0$ and `AdjacentListsOn (Set.Icc 0 1) r r'`, the cumulative noisy sum laws under
$r$ and $r'$ are $(\epsilon, 0)$-indistinguishable. -/
theorem isApproxIndistinguishable_continualReleaseMechanism_of_adjacentListsOn {T m : ℕ}
    (P : PhasePartition T m) {ε : ℝ} (hε : 0 < ε) {r r' : Fin T → ℝ}
    (hAdj : AdjacentListsOn (Set.Icc 0 1) r r') :
    InformationTheory.IsApproxIndistinguishable ε 0
      ((InformationTheory.laplacePiMeasure (phasePartialSum P r) (1 / ε)).map cumulativeSumMap)
      ((InformationTheory.laplacePiMeasure (phasePartialSum P r') (1 / ε)).map
        cumulativeSumMap) := by
  have hb : 0 < 1 / ε := one_div_pos.mpr hε
  have hle : (∑ p : Fin m, |phasePartialSum P r p - phasePartialSum P r' p|) / (1 / ε) ≤ ε := by
    rw [div_le_iff₀ hb]
    exact (l1Sensitivity_phasePartialSum_le_one P hAdj).trans_eq (by field_simp [hε.ne'])
  exact ((InformationTheory.isApproxIndistinguishable_laplacePiMeasure hb
    (phasePartialSum P r) (phasePartialSum P r')).mono hle le_rfl).map measurable_cumulativeSumMap

/-- Translation ratio bound for `laplacePiMeasure 0 (1 / ε)` under $\sum_j |\delta_j| \le 1$. -/
theorem measureReal_laplacePiMeasure_preimage_add_le {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε)
    (δ : ι → ℝ) (hδ : ∑ j : ι, |δ j| ≤ 1) {E : Set (ι → ℝ)} (hE : MeasurableSet E) :
    (InformationTheory.laplacePiMeasure (0 : ι → ℝ) (1 / ε)).real ((· + δ) ⁻¹' E) ≤
      Real.exp ε * (InformationTheory.laplacePiMeasure (0 : ι → ℝ) (1 / ε)).real E := by
  have hb : 0 < 1 / ε := one_div_pos.mpr hε
  have hmap : (InformationTheory.laplacePiMeasure (0 : ι → ℝ) (1 / ε)).real ((· + δ) ⁻¹' E) =
      (InformationTheory.laplacePiMeasure δ (1 / ε)).real E := by
    rw [← map_measureReal_apply (measurable_add_const δ) hE,
      InformationTheory.laplacePiMeasure_map_add_const, zero_add]
  have hle : (∑ j : ι, |δ j - (0 : ι → ℝ) j|) / (1 / ε) ≤ ε := by
    rw [div_le_iff₀ hb]
    calc
      ∑ j : ι, |δ j - (0 : ι → ℝ) j| = ∑ j : ι, |δ j| := by simp
      _ ≤ 1 := hδ
      _ = ε * (1 / ε) := by field_simp [hε.ne']
  have hInd := (InformationTheory.isApproxIndistinguishable_laplacePiMeasure hb δ 0).mono hle le_rfl
  have hReal := (hInd.approxIndistinguishableReal hE).1
  rwa [add_zero, ← hmap] at hReal

/-- Trajectory-shift criterion for pure $\epsilon$-View DP of `BanditPolicy.ofRandomized P f hf`
driven by centered `Lap(1 / ε)` product noise. -/
theorem isViewDPOn_ofRandomized_laplacePiMeasure {K T : ℕ} [NeZero K] {ι : Type*} [Fintype ι]
    {R : Set ℝ} {ε : ℝ} (hε : 0 < ε) (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hP : P = InformationTheory.laplacePiMeasure (0 : ι → ℝ) (1 / ε))
    (f : (ι → ℝ) → DeterministicPolicy K T) (hf : ∀ t a r, Measurable fun ξ ↦ (f ξ).step t a r)
    (hShift : ∀ ⦃r r' : Fin T → ℝ⦄, AdjacentListsOn R r r' → ∀ a : Fin T → Fin K,
      ∃ δ : ι → ℝ, (∑ j : ι, |δ j| ≤ 1) ∧ ∀ ξ : ι → ℝ, (f ξ).run r = a → (f (ξ + δ)).run r' = a) :
    IsViewDPOn R (BanditPolicy.ofRandomized P f hf) ε := by
  change InformationTheory.IsPureDP (AdjacentListsOn R)
    (viewMechanism (BanditPolicy.ofRandomized P f hf)) ε
  rw [InformationTheory.isPureDP_iff_pointwise]; intro r r' hAdj a
  obtain ⟨δ, hδ, hSub⟩ := hShift hAdj a
  rw [viewMechanism_ofRandomized, viewMechanism_ofRandomized]
  have hsub : {ξ : ι → ℝ | (f ξ).run r = a} ⊆ (· + δ) ⁻¹' {η : ι → ℝ | (f η).run r' = a} :=
    fun ξ hξ ↦ hSub ξ hξ
  refine (measureReal_mono hsub).trans ?_
  subst hP
  exact measureReal_laplacePiMeasure_preimage_add_le hε δ hδ (measurableSet_run_eq f hf r' a)

end ContinualRelease
end Papers.arxiv_2505_05613
