module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Chen, "A Law of Emergence: Maximum
   Causal Power at the Mesoscale", arXiv:2508.12016 (v1), https://arxiv.org/abs/2508.12016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.GibbsBoltzmann
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2508_12016.DomainModels
public import TauCeti.Probability.Quantile.Finite

/-!
# Agent-Based Collective Stigmergy Model (Section 4.2 & Appendix B.2)

This module formalizes the agent-based collective stigmergy model (ABM) from Section 4.2 and
Appendix B.2 of `arXiv:2508.12016v1` wired into canonical `PaperLib` and `TauCeti` carriers:

1. **Boltzmann Chemotactic Neighbor Selection & Periodic Lattice Transition Kernel**:
   - Boltzmann neighbor selection distribution `abmNeighborPMF`, partition function
     `abmPartitionFn`, and selection probabilities `abmNeighborProb` instantiated via canonical
     `InformationTheory.boltzmannPMF` and `InformationTheory.partitionFn`.
   - The four von Neumann neighbors `vonNeumannNeighbor` (injective on lattices of side length
     $L \ge 3$) and 2D periodic lattice agent transition kernel `abmAgentKernel`, reducing to
     uniform probability $1/4$ on constant pheromone blocks (`abmAgentKernel_const_block`).
2. **Pheromone Deposition, Evaporation & Periodic Gaussian Diffusion**:
   - Single-site pheromone update `pheromoneUpdate` with evaporation retention $\gamma$ and
     per-agent deposition $\delta$, and the full 3-stage deposition-evaporation-diffusion step
     `abmDiffuseStep` with normalized discrete periodic Gaussian weights `abmGaussianKernelWeight`,
     symmetry `abmGaussianWeight_symm`, constant-field invariance `abmDiffuseStep_const`,
     nonnegativity (`abmDiffuseStep_nonneg`), and mass balance (`sum_abmDiffuseStep`).
3. **Coupled Multi-Agent + Pheromone Markov Kernel**:
   - Full system state `ABMState L N_agents`, site occupation counts `abmAgentCount` summing to
     `N_agents` (`sum_abmAgentCount_eq`), independent multi-agent movement PMF `abmMultiAgentPMF`,
     and coupled Markov kernel `abmStepKernel` (`instIsMarkovKernel_abmStepKernel`) with
     almost-sure mass balance (`abmStepKernel_ae_mass_eq`) and nonnegativity
     (`abmStepKernel_ae_nonneg`).
4. **Block-Constant Intervention, `Fin 3` Tertile Readout, EI Bounds & Appendix B.2 Witness**:
   - Block-constant pheromone intervention `abmBlockConstPheromone`, intervention probability
     measure `abmInterventionMeasure`, and mixture `abmTargetMixtureMeasure`.
   - Empirical tertile discretization `abmTertileDiscretize` / `abmTertileDiscretizeFin3`
     (bridged by `fin3ToSign`), torus block coarse-graining `abmBlockCoarseGrain` /
     `abmBlockCoarseGrainFin3` / `abmStateCoarseGrain`, effective information equivalence
     `effectiveInfoENNReal_abmStateCoarseGrain_eq_fin3`, upper bounds
     `effectiveInfoBits_abmStepKernel_le` and `perBlockEffectiveInfoBits_abmStepKernel_le`,
     and the concrete Appendix B.2 witness `appendixB2_abm_system_witness`.

## Main declarations

- `Papers.«arxiv-2508.12016».abmNeighborPMF`,
  `Papers.«arxiv-2508.12016».abmPartitionFn`,
  `Papers.«arxiv-2508.12016».abmNeighborProb`,
  `Papers.«arxiv-2508.12016».sum_abmNeighborProb_eq_one`,
  `Papers.«arxiv-2508.12016».abmNeighborProb_const`,
  `Papers.«arxiv-2508.12016».abmNeighborProb_lt_iff`
- `Papers.«arxiv-2508.12016».vonNeumannNeighbor`,
  `Papers.«arxiv-2508.12016».vonNeumannNeighbor_injective`,
  `Papers.«arxiv-2508.12016».abmAgentKernel`,
  `Papers.«arxiv-2508.12016».abmAgentKernel_const_block`
- `Papers.«arxiv-2508.12016».pheromoneUpdate`,
  `Papers.«arxiv-2508.12016».abmGaussianWeight`,
  `Papers.«arxiv-2508.12016».abmGaussianWeight_symm`,
  `Papers.«arxiv-2508.12016».abmGaussianKernelWeight`,
  `Papers.«arxiv-2508.12016».abmDiffuseStep`,
  `Papers.«arxiv-2508.12016».abmDiffuseStep_const`,
  `Papers.«arxiv-2508.12016».abmDiffuseStep_nonneg`,
  `Papers.«arxiv-2508.12016».sum_abmDiffuseStep`
- `Papers.«arxiv-2508.12016».ABMState`,
  `Papers.«arxiv-2508.12016».abmAgentCount`,
  `Papers.«arxiv-2508.12016».sum_abmAgentCount_eq`,
  `Papers.«arxiv-2508.12016».abmMultiAgentPMF`,
  `Papers.«arxiv-2508.12016».abmStepKernel`,
  `Papers.«arxiv-2508.12016».abmStepKernel_apply`,
  `Papers.«arxiv-2508.12016».abmStepKernel_ae_mass_eq`,
  `Papers.«arxiv-2508.12016».abmStepKernel_ae_nonneg`
- `Papers.«arxiv-2508.12016».abmTertileDiscretize`,
  `Papers.«arxiv-2508.12016».monotone_abmTertileDiscretize`,
  `Papers.«arxiv-2508.12016».abmBlockCoarseGrain`,
  `Papers.«arxiv-2508.12016».abmBlockCoarseGrain_const_block`,
  `Papers.«arxiv-2508.12016».abmBlockConstPheromone`,
  `Papers.«arxiv-2508.12016».abmBlockConstPheromone_apply_block`,
  `Papers.«arxiv-2508.12016».abmInterventionMeasure`,
  `Papers.«arxiv-2508.12016».abmTargetMixtureMeasure`,
  `Papers.«arxiv-2508.12016».abmTertileDiscretizeFin3`,
  `Papers.«arxiv-2508.12016».abmTertileDiscretize_eq_fin3ToSign`,
  `Papers.«arxiv-2508.12016».abmBlockCoarseGrainFin3`,
  `Papers.«arxiv-2508.12016».abmStateCoarseGrain`,
  `Papers.«arxiv-2508.12016».measurable_abmBlockCoarseGrainFin3`,
  `Papers.«arxiv-2508.12016».abmStateCoarseGrain_eq_comp_fin3`,
  `Papers.«arxiv-2508.12016».effectiveInfoENNReal_abmStateCoarseGrain_eq_fin3`,
  `Papers.«arxiv-2508.12016».effectiveInfoBits_abmStepKernel_le`,
  `Papers.«arxiv-2508.12016».perBlockEffectiveInfoBits_abmStepKernel_le`,
  `Papers.«arxiv-2508.12016».appendixB2_abm_system_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.12016v1`):
- Section 4.2 (lines 198–230) and Appendix B.2 (lines 350–357): Agent-based collective stigmergy
  model, Boltzmann neighbor selection, pheromone deposition-evaporation-diffusion, coupled
  multi-agent Markov kernel, block interventions, tertile readout discretization, and Appendix B.2
  validation witness ($64 \times 64$ grid, $400$ agents, $\kappa = 2$, $\delta = 0.5$,
  $\gamma = 0.95$, $\sigma = 1.0$, $b = 8$, targets $P \in \{0, 5, 10\}$).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2508_12016

/-! ### Section 4.2 & Appendix B.2: Agent-Based Collective Stigmergy Model (ABM) -/

section AgentBasedModel

/-- The Boltzmann neighbor choice distribution
$p_i = \exp(\kappa P_i) / \sum_{j \in \mathrm{Fin}\,4} \exp(\kappa P_j)$ over the four
von Neumann neighbors, instantiated via canonical `InformationTheory.boltzmannPMF` with
effective energy $E_j = -P_j$ and inverse temperature $\kappa$. -/
abbrev abmNeighborPMF (κ : ℝ) (P : Fin 4 → ℝ) : PMF (Fin 4) :=
  boltzmannPMF (fun j ↦ -P j) κ

/-- The Boltzmann partition function $\sum_{j \in \mathrm{Fin}\,4} \exp(\kappa P_j)$ for an agent's
four von Neumann neighbors with pheromone levels $P : \mathrm{Fin}\,4 \to \mathbb{R}$ and
sensitivity $\kappa$, instantiated via canonical `InformationTheory.partitionFn`. -/
abbrev abmPartitionFn (κ : ℝ) (P : Fin 4 → ℝ) : ℝ :=
  partitionFn (fun j ↦ -P j) κ

/-- The probability $p_i = \exp(\kappa P_i) / \sum_{j \in \mathrm{Fin}\,4} \exp(\kappa P_j)$ of an
agent moving to von Neumann neighbor $i \in \mathrm{Fin}\,4$ under pheromone field $P$ and
sensitivity $\kappa$. -/
abbrev abmNeighborProb (κ : ℝ) (P : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (abmNeighborPMF κ P i).toReal

/-- Definitional unfolding of `abmPartitionFn`. -/
theorem abmPartitionFn_def (κ : ℝ) (P : Fin 4 → ℝ) :
    abmPartitionFn κ P = ∑ j : Fin 4, Real.exp (κ * P j) := by
  rw [abmPartitionFn, partitionFn_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring_nf

/-- The Boltzmann partition function `abmPartitionFn κ P` is strictly positive. -/
theorem abmPartitionFn_pos (κ : ℝ) (P : Fin 4 → ℝ) :
    0 < abmPartitionFn κ P :=
  partitionFn_pos (fun j ↦ -P j) κ

/-- Definitional unfolding of `abmNeighborProb`. -/
theorem abmNeighborProb_def (κ : ℝ) (P : Fin 4 → ℝ) (i : Fin 4) :
    abmNeighborProb κ P i = Real.exp (κ * P i) / abmPartitionFn κ P := by
  rw [abmNeighborProb, abmNeighborPMF, boltzmannPMF_toReal_apply]
  congr 2
  ring

/-- Every neighbor transition probability `abmNeighborProb κ P i` is strictly positive. -/
theorem abmNeighborProb_pos (κ : ℝ) (P : Fin 4 → ℝ) (i : Fin 4) :
    0 < abmNeighborProb κ P i := by
  rw [abmNeighborProb_def]
  exact div_pos (Real.exp_pos _) (abmPartitionFn_pos κ P)

/-- The neighbor transition probabilities sum to $1$ across the four von Neumann neighbors. -/
theorem sum_abmNeighborProb_eq_one (κ : ℝ) (P : Fin 4 → ℝ) :
    ∑ i : Fin 4, abmNeighborProb κ P i = 1 := by
  simp_rw [abmNeighborProb_def]
  rw [← Finset.sum_div, ← abmPartitionFn_def,
    div_self (abmPartitionFn_pos κ P).ne']

/-- Within a uniform pheromone block $P_i = c$ (such as the MaxEnt block initialization
$P \in \{0, 5, 10\}$ in Appendix B.2), each of the four von Neumann neighbors is selected with
equal probability $1/4$. -/
theorem abmNeighborProb_const (κ c : ℝ) (i : Fin 4) :
    abmNeighborProb κ (fun _ ↦ c) i = 1 / 4 := by
  rw [abmNeighborProb_def, abmPartitionFn_def, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hexp : Real.exp (κ * c) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp]

/-- For positive chemotactic sensitivity $\kappa > 0$, neighbor $j$ has strictly higher selection
probability than neighbor $i$ if and only if $P_i < P_j$. -/
theorem abmNeighborProb_lt_iff {κ : ℝ} (hκ : 0 < κ) (P : Fin 4 → ℝ) (i j : Fin 4) :
    abmNeighborProb κ P i < abmNeighborProb κ P j ↔ P i < P j := by
  rw [abmNeighborProb_def, abmNeighborProb_def,
    div_lt_div_iff_of_pos_right (abmPartitionFn_pos κ P),
    Real.exp_lt_exp, mul_lt_mul_iff_right₀ hκ]

/-- The four von Neumann neighbors $(x_1 + 1, x_2)$, $(x_1 - 1, x_2)$, $(x_1, x_2 + 1)$, and
$(x_1, x_2 - 1)$ of a site $x = (x_1, x_2)$ on the periodic 2D lattice
$\mathbb{Z}/L\mathbb{Z} \times \mathbb{Z}/L\mathbb{Z}$. -/
def vonNeumannNeighbor {L : ℕ} (x : ZMod L × ZMod L) : Fin 4 → ZMod L × ZMod L
  | 0 => (x.1 + 1, x.2)
  | 1 => (x.1 - 1, x.2)
  | 2 => (x.1, x.2 + 1)
  | 3 => (x.1, x.2 - 1)

/-- On any periodic lattice of side length $L \ge 3$, the four von Neumann neighbors of every
site $x$ are pairwise distinct. -/
theorem vonNeumannNeighbor_injective {L : ℕ} (hL : 3 ≤ L) (x : ZMod L × ZMod L) :
    Function.Injective (vonNeumannNeighbor x) := by
  have : NeZero L := ⟨by omega⟩
  have h1 : (1 : ZMod L) ≠ 0 := by
    intro h
    have hdvd : L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 L).mp (by simpa using h)
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega) hdvd
  have h2 : (2 : ZMod L) ≠ 0 := by
    intro h
    have hdvd : L ∣ 2 := (ZMod.natCast_eq_zero_iff 2 L).mp (by simpa using h)
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hdvd
  intro i j hij
  by_cases heq : i = j
  · exact heq
  · fin_cases i <;> fin_cases j <;> try exact absurd rfl heq
    all_goals
      simp only [vonNeumannNeighbor, Prod.mk.injEq] at hij
      first
      | exact absurd (by linear_combination hij.1 : (1 : ZMod L) = 0) h1
      | exact absurd (by linear_combination -hij.1 : (1 : ZMod L) = 0) h1
      | exact absurd (by linear_combination hij.1 : (2 : ZMod L) = 0) h2
      | exact absurd (by linear_combination -hij.1 : (2 : ZMod L) = 0) h2
      | exact absurd (by linear_combination hij.2 : (2 : ZMod L) = 0) h2
      | exact absurd (by linear_combination -hij.2 : (2 : ZMod L) = 0) h2

/-- Canonical 2D periodic lattice ABM agent transition Markov kernel on
$\mathbb{Z}/L\mathbb{Z} \times \mathbb{Z}/L\mathbb{Z}$ with chemotactic sensitivity $\kappa$
and pheromone field $P$. -/
def abmAgentKernel (L : ℕ) [NeZero L] (κ : ℝ) (P : ZMod L × ZMod L → ℝ) :
    Kernel (ZMod L × ZMod L) (ZMod L × ZMod L) :=
  Kernel.ofPMF fun x ↦
    (abmNeighborPMF κ fun j ↦ P (vonNeumannNeighbor x j)).map (vonNeumannNeighbor x)

/-- When the pheromone field $P$ takes a constant value $c$ across the four von Neumann neighbors
of $x$ ($L \ge 3$), `abmAgentKernel L κ P` assigns probability $1/4$ to each neighbor. -/
theorem abmAgentKernel_const_block {L : ℕ} [NeZero L] (hL : 3 ≤ L) (κ c : ℝ)
    {x : ZMod L × ZMod L} {P : ZMod L × ZMod L → ℝ}
    (hP : ∀ j : Fin 4, P (vonNeumannNeighbor x j) = c) (i : Fin 4) :
    (abmAgentKernel L κ P x {vonNeumannNeighbor x i}).toReal = 1 / 4 := by
  rw [abmAgentKernel, Kernel.ofPMF_apply_singleton, PMF.map_apply]
  rw [tsum_eq_single i]
  · simp only [↓reduceIte]
    have hfun : (fun k : Fin 4 ↦ P (vonNeumannNeighbor x k)) = fun _ ↦ c := funext hP
    rw [hfun]
    exact abmNeighborProb_const κ c i
  · intro j hj
    have hne : vonNeumannNeighbor x i ≠ vonNeumannNeighbor x j :=
      fun heq ↦ hj (vonNeumannNeighbor_injective hL x heq).symm
    simp [hne]

/-- Single-site pheromone deposition and evaporation update
$P_{t+1}(x) = \gamma (P_t(x) + \delta n_t(x))$ with evaporation retention factor $\gamma$
($\gamma = 0.95$ in Appendix B.2), per-agent deposition $\delta$ ($\delta = 0.5$), and agent count
$n_t(x) \in \mathbb{N}$. -/
def pheromoneUpdate (γ δ P_x : ℝ) (agentsAtSite : ℕ) : ℝ :=
  γ * (P_x + δ * (agentsAtSite : ℝ))

/-- Definitional unfolding of `pheromoneUpdate`. -/
theorem pheromoneUpdate_def (γ δ P_x : ℝ) (agentsAtSite : ℕ) :
    pheromoneUpdate γ δ P_x agentsAtSite = γ * (P_x + δ * (agentsAtSite : ℝ)) := by
  rfl

/-- For nonnegative retention $\gamma \ge 0$, deposition $\delta \ge 0$, and initial pheromone
$P_x \ge 0$, the updated pheromone level is nonnegative. -/
theorem pheromoneUpdate_nonneg {γ δ P_x : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hP : 0 ≤ P_x)
    (agentsAtSite : ℕ) :
    0 ≤ pheromoneUpdate γ δ P_x agentsAtSite := by
  rw [pheromoneUpdate_def]
  positivity

private def periodicDistSq1D {L : ℕ} (d : ZMod L) : ℝ :=
  (min d.val (L - d.val) : ℝ) ^ 2

/-- Unnormalized discrete periodic 2D Gaussian weight
$\exp(-d_{\mathbb{T}^2}(x, y)^2 / (2\sigma^2))$ on
$\mathbb{Z}/L\mathbb{Z} \times \mathbb{Z}/L\mathbb{Z}$. -/
def abmGaussianWeight (L : ℕ) (σ : ℝ) (x y : ZMod L × ZMod L) : ℝ :=
  Real.exp (-(periodicDistSq1D (x.1 - y.1) + periodicDistSq1D (x.2 - y.2)) / (2 * σ ^ 2))

/-- Column-normalized discrete periodic 2D Gaussian diffusion kernel weight on
$\mathbb{Z}/L\mathbb{Z} \times \mathbb{Z}/L\mathbb{Z}$. -/
def abmGaussianKernelWeight (L : ℕ) [NeZero L] (σ : ℝ) (x y : ZMod L × ZMod L) : ℝ :=
  abmGaussianWeight L σ x y / ∑ z : ZMod L × ZMod L, abmGaussianWeight L σ z y

private lemma sum_abmGaussianWeight_pos (L : ℕ) [NeZero L] (σ : ℝ) (y : ZMod L × ZMod L) :
    0 < ∑ z : ZMod L × ZMod L, abmGaussianWeight L σ z y :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma abmGaussianKernelWeight_nonneg (L : ℕ) [NeZero L] (σ : ℝ)
    (x y : ZMod L × ZMod L) :
    0 ≤ abmGaussianKernelWeight L σ x y :=
  div_nonneg (Real.exp_pos _).le (sum_abmGaussianWeight_pos L σ y).le

private lemma sum_abmGaussianKernelWeight_eq_one (L : ℕ) [NeZero L] (σ : ℝ)
    (y : ZMod L × ZMod L) :
    ∑ x : ZMod L × ZMod L, abmGaussianKernelWeight L σ x y = 1 := by
  simp only [abmGaussianKernelWeight]
  rw [← Finset.sum_div, div_self (sum_abmGaussianWeight_pos L σ y).ne']

/-- Full 3-stage ABM pheromone field update (Appendix B.2): agent deposition $P + \delta n$,
evaporation by retention factor $\gamma$, and normalized discrete periodic Gaussian diffusion
with width $\sigma$. -/
def abmDiffuseStep (L : ℕ) [NeZero L] (γ δ σ : ℝ)
    (P : ZMod L × ZMod L → ℝ) (n : ZMod L × ZMod L → ℕ)
    (x : ZMod L × ZMod L) : ℝ :=
  ∑ y : ZMod L × ZMod L,
    abmGaussianKernelWeight L σ x y * pheromoneUpdate γ δ (P y) (n y)

/-- For $\gamma \ge 0$, $\delta \ge 0$, and nonnegative pheromone field $P \ge 0$, the updated
diffused pheromone field `abmDiffuseStep L γ δ σ P n` is everywhere nonnegative. -/
theorem abmDiffuseStep_nonneg {L : ℕ} [NeZero L] {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (σ : ℝ)
    {P : ZMod L × ZMod L → ℝ} (hP : ∀ y, 0 ≤ P y) (n : ZMod L × ZMod L → ℕ)
    (x : ZMod L × ZMod L) :
    0 ≤ abmDiffuseStep L γ δ σ P n x :=
  Finset.sum_nonneg fun y _ ↦
    mul_nonneg (abmGaussianKernelWeight_nonneg L σ x y)
      (pheromoneUpdate_nonneg hγ hδ (hP y) (n y))

/-- Normalized Gaussian diffusion preserves total pheromone mass after deposition and evaporation:
$\sum_x P_{t+1}(x) = \gamma \sum_x (P_t(x) + \delta n_t(x))$. -/
theorem sum_abmDiffuseStep (L : ℕ) [NeZero L] (γ δ σ : ℝ)
    (P : ZMod L × ZMod L → ℝ) (n : ZMod L × ZMod L → ℕ) :
    ∑ x : ZMod L × ZMod L, abmDiffuseStep L γ δ σ P n x =
      γ * ∑ x : ZMod L × ZMod L, (P x + δ * (n x : ℝ)) := by
  simp only [abmDiffuseStep]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_abmGaussianKernelWeight_eq_one, one_mul, pheromoneUpdate_def,
    ← Finset.mul_sum]

private lemma periodicDistSq1D_neg (L : ℕ) [NeZero L] (d : ZMod L) :
    periodicDistSq1D (-d) = periodicDistSq1D d := by
  by_cases hd : d = 0
  · subst hd
    simp [periodicDistSq1D]
  · have hneg : -d ≠ 0 := neg_ne_zero.mpr hd
    have hd_lt : d.val < L := ZMod.val_lt d
    have hneg_lt : (-d).val < L := ZMod.val_lt (-d)
    have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h ↦ hd (by
      rw [← ZMod.natCast_zmod_val d, h, Nat.cast_zero])
    have hneg_pos : 0 < (-d).val := Nat.pos_of_ne_zero fun h ↦ hneg (by
      rw [← ZMod.natCast_zmod_val (-d), h, Nat.cast_zero])
    have hdvd : L ∣ (-d).val + d.val := by
      refine (ZMod.natCast_eq_zero_iff ((-d).val + d.val) L).mp ?_
      simp
    rcases hdvd with ⟨k, hk⟩
    have hk_eq : k = 1 := by nlinarith
    subst hk_eq
    have hval_neg : (-d).val = L - d.val := by omega
    have hval_real : ((-d).val : ℝ) = (L : ℝ) - (d.val : ℝ) := by
      rw [hval_neg, Nat.cast_sub hd_lt.le]
    simp only [periodicDistSq1D, hval_real, sub_sub_cancel, min_comm]

/-- Symmetry of the discrete periodic 2D Gaussian weight `abmGaussianWeight L σ x y`. -/
theorem abmGaussianWeight_symm (L : ℕ) [NeZero L] (σ : ℝ) (x y : ZMod L × ZMod L) :
    abmGaussianWeight L σ x y = abmGaussianWeight L σ y x := by
  simp only [abmGaussianWeight]
  rw [show y.1 - x.1 = -(x.1 - y.1) by ring, show y.2 - x.2 = -(x.2 - y.2) by ring,
    periodicDistSq1D_neg, periodicDistSq1D_neg]

private lemma sum_abmGaussianWeight_eq_const (L : ℕ) [NeZero L] (σ : ℝ)
    (y : ZMod L × ZMod L) :
    ∑ z : ZMod L × ZMod L, abmGaussianWeight L σ z y =
      ∑ d : ZMod L × ZMod L, abmGaussianWeight L σ d 0 := by
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun z ↦ abmGaussianWeight L σ z y)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  change abmGaussianWeight L σ (d + y) y = abmGaussianWeight L σ d 0
  simp only [abmGaussianWeight, Prod.fst_add, Prod.snd_add, add_sub_cancel_right,
    Prod.fst_zero, Prod.snd_zero, sub_zero]

private lemma sum_abmGaussianKernelWeight_eq_one_right (L : ℕ) [NeZero L] (σ : ℝ)
    (x : ZMod L × ZMod L) :
    ∑ y : ZMod L × ZMod L, abmGaussianKernelWeight L σ x y = 1 := by
  have hrow : ∀ y : ZMod L × ZMod L,
      abmGaussianKernelWeight L σ x y = abmGaussianKernelWeight L σ y x := fun y ↦ by
    simp only [abmGaussianKernelWeight, abmGaussianWeight_symm L σ x y,
      sum_abmGaussianWeight_eq_const L σ y, sum_abmGaussianWeight_eq_const L σ x]
  simp_rw [hrow]
  exact sum_abmGaussianKernelWeight_eq_one L σ x

/-- On a spatially uniform pheromone field $P \equiv c$ with zero agent deposition ($n \equiv 0$),
the 3-stage ABM diffusion step reduces identically to $\gamma c$. -/
theorem abmDiffuseStep_const (L : ℕ) [NeZero L] (γ δ σ c : ℝ) (x : ZMod L × ZMod L) :
    abmDiffuseStep L γ δ σ (fun _ ↦ c) (fun _ ↦ 0) x = γ * c := by
  simp only [abmDiffuseStep, pheromoneUpdate_def, Nat.cast_zero, mul_zero, add_zero,
    ← Finset.sum_mul, sum_abmGaussianKernelWeight_eq_one_right, one_mul]

/-- Full microscopic state of the $N$-agent collective stigmergy ABM on the periodic $L \times L$
lattice: agent positions `Fin N_agents → ZMod L × ZMod L` paired with the pheromone field
`ZMod L × ZMod L → ℝ`. -/
abbrev ABMState (L N_agents : ℕ) : Type :=
  (Fin N_agents → ZMod L × ZMod L) × (ZMod L × ZMod L → ℝ)

/-- Number of agents occupying lattice site `x : ZMod L × ZMod L` in configuration `pos`. -/
def abmAgentCount {L N_agents : ℕ} (pos : Fin N_agents → ZMod L × ZMod L)
    (x : ZMod L × ZMod L) : ℕ :=
  (Finset.univ.filter fun k ↦ pos k = x).card

/-- Definitional unfolding of `abmAgentCount`. -/
theorem abmAgentCount_def {L N_agents : ℕ} (pos : Fin N_agents → ZMod L × ZMod L)
    (x : ZMod L × ZMod L) :
    abmAgentCount pos x = (Finset.univ.filter fun k ↦ pos k = x).card := by
  rfl

/-- Total agent occupation counts summed over all sites of the $L \times L$ torus equal
`N_agents`. -/
theorem sum_abmAgentCount_eq (L N_agents : ℕ) [NeZero L]
    (pos : Fin N_agents → ZMod L × ZMod L) :
    ∑ x : ZMod L × ZMod L, abmAgentCount pos x = N_agents := by
  simp only [abmAgentCount]
  rw [← Finset.card_eq_sum_card_fiberwise (f := pos) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- Joint independent Boltzmann chemotactic movement distribution over all `N_agents` agents on
the periodic $L \times L$ lattice given pheromone field `P` and positions `pos`. -/
def abmMultiAgentPMF (L N_agents : ℕ) (κ : ℝ)
    (P : ZMod L × ZMod L → ℝ) (pos : Fin N_agents → ZMod L × ZMod L) :
    PMF (Fin N_agents → ZMod L × ZMod L) :=
  PMF.pi fun k ↦
    (abmNeighborPMF κ fun j ↦ P (vonNeumannNeighbor (pos k) j)).map (vonNeumannNeighbor (pos k))

/-- Definitional unfolding of `abmMultiAgentPMF`. -/
theorem abmMultiAgentPMF_def (L N_agents : ℕ) (κ : ℝ)
    (P : ZMod L × ZMod L → ℝ) (pos : Fin N_agents → ZMod L × ZMod L) :
    abmMultiAgentPMF L N_agents κ P pos =
      PMF.pi fun k ↦
        (abmNeighborPMF κ fun j ↦ P (vonNeumannNeighbor (pos k) j)).map
          (vonNeumannNeighbor (pos k)) := by
  rfl

/-- Pointwise mass evaluation of `abmMultiAgentPMF`. -/
@[simp, grind =]
theorem abmMultiAgentPMF_apply (L N_agents : ℕ) (κ : ℝ)
    (P : ZMod L × ZMod L → ℝ) (pos pos' : Fin N_agents → ZMod L × ZMod L) :
    abmMultiAgentPMF L N_agents κ P pos pos' =
      ∏ k : Fin N_agents,
        ((abmNeighborPMF κ fun j ↦ P (vonNeumannNeighbor (pos k) j)).map
          (vonNeumannNeighbor (pos k))) (pos' k) := by
  rfl

private def abmStepMeasure (L N_agents : ℕ) [NeZero L] (κ γ δ σ : ℝ)
    (s : ABMState L N_agents) : Measure (ABMState L N_agents) :=
  (abmMultiAgentPMF L N_agents κ s.2 s.1).toMeasure.map
    (fun pos' ↦ (pos', abmDiffuseStep L γ δ σ s.2 (abmAgentCount pos')))

private lemma measurable_abmDiffuseStep_fixed (L : ℕ) [NeZero L] (γ δ σ : ℝ)
    (n : ZMod L × ZMod L → ℕ) :
    Measurable (fun P : ZMod L × ZMod L → ℝ ↦ abmDiffuseStep L γ δ σ P n) := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  simp only [abmDiffuseStep, pheromoneUpdate_def]
  refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
  exact measurable_const.mul (measurable_const.mul ((measurable_pi_apply y).add measurable_const))

private lemma measurable_abmNeighborPMF_fixed (L : ℕ) (κ : ℝ)
    (x : ZMod L × ZMod L) (j : Fin 4) :
    Measurable (fun P : ZMod L × ZMod L → ℝ ↦
      abmNeighborPMF κ (fun i ↦ P (vonNeumannNeighbor x i)) j) := by
  have heq : (fun P : ZMod L × ZMod L → ℝ ↦
      abmNeighborPMF κ (fun i ↦ P (vonNeumannNeighbor x i)) j) =
      fun P ↦ ENNReal.ofReal
        (abmNeighborProb κ (fun i ↦ P (vonNeumannNeighbor x i)) j) := by
    funext P
    exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ j)).symm
  rw [heq]
  simp_rw [abmNeighborProb_def, abmPartitionFn_def]
  refine ENNReal.continuous_ofReal.measurable.comp ?_
  refine Measurable.div ?_ ?_
  · exact Real.measurable_exp.comp
      (measurable_const.mul (measurable_pi_apply (vonNeumannNeighbor x j)))
  · refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Real.measurable_exp.comp
      (measurable_const.mul (measurable_pi_apply (vonNeumannNeighbor x i)))

private lemma measurable_abmMultiAgentPMF_fixed (L N_agents : ℕ) (κ : ℝ)
    (pos₀ pos' : Fin N_agents → ZMod L × ZMod L) :
    Measurable (fun P : ZMod L × ZMod L → ℝ ↦ abmMultiAgentPMF L N_agents κ P pos₀ pos') := by
  simp_rw [abmMultiAgentPMF_apply]
  refine Finset.measurable_prod Finset.univ fun k _ ↦ ?_
  have hmap : ∀ P : ZMod L × ZMod L → ℝ,
      ((abmNeighborPMF κ fun j ↦ P (vonNeumannNeighbor (pos₀ k) j)).map
        (vonNeumannNeighbor (pos₀ k))) (pos' k) =
      ∑ j : Fin 4,
        if vonNeumannNeighbor (pos₀ k) j = pos' k then
          abmNeighborPMF κ (fun i ↦ P (vonNeumannNeighbor (pos₀ k) i)) j
        else 0 := fun P ↦ by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [@eq_comm _ (pos' k)]
  simp_rw [hmap]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  by_cases h : vonNeumannNeighbor (pos₀ k) j = pos' k
  · simp only [h, ↓reduceIte]
    exact measurable_abmNeighborPMF_fixed L κ (pos₀ k) j
  · simp only [h, ↓reduceIte]
    exact measurable_const

private lemma measurable_abmStepMeasure (L N_agents : ℕ) [NeZero L] (κ γ δ σ : ℝ) :
    Measurable (abmStepMeasure L N_agents κ γ δ σ) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hsum : (fun s : ABMState L N_agents ↦ abmStepMeasure L N_agents κ γ δ σ s A) =
      fun s ↦ ∑ pos' : Fin N_agents → ZMod L × ZMod L,
        abmMultiAgentPMF L N_agents κ s.2 s.1 pos' *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (pos', abmDiffuseStep L γ δ σ s.2 (abmAgentCount pos')) := by
    funext s
    rw [abmStepMeasure, Measure.map_apply (Measurable.of_discrete : Measurable _) hA,
      PMF.toMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun pos' _ ↦ ?_
    by_cases hmem : (pos', abmDiffuseStep L γ δ σ s.2 (abmAgentCount pos')) ∈ A
    · simp [hmem]
    · simp [hmem]
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun pos' _ ↦ Measurable.mul ?_ ?_
  · have hsplit : (fun s : ABMState L N_agents ↦ abmMultiAgentPMF L N_agents κ s.2 s.1 pos') =
        fun s ↦ ∑ pos₀ : Fin N_agents → ZMod L × ZMod L,
          if s.1 = pos₀ then abmMultiAgentPMF L N_agents κ s.2 pos₀ pos' else 0 := by
      funext s
      rw [Finset.sum_eq_single s.1]
      · simp
      · intro pos₀ _ hne
        simp [hne.symm]
      · intro h
        exact absurd (Finset.mem_univ s.1) h
    rw [hsplit]
    refine Finset.measurable_sum Finset.univ fun pos₀ _ ↦ Measurable.ite ?_ ?_ measurable_const
    · exact (MeasurableSet.of_discrete : MeasurableSet ({pos₀} : Set _)).preimage measurable_fst
    · exact (measurable_abmMultiAgentPMF_fixed L N_agents κ pos₀ pos').comp measurable_snd
  · exact (measurable_const.indicator hA).comp
      (measurable_const.prodMk ((measurable_abmDiffuseStep_fixed L γ δ σ _).comp measurable_snd))

/-- Coupled $N$-agent + pheromone one-step Markov transition kernel on `ABMState L N_agents`:
simultaneously samples new agent positions `pos'` from `abmMultiAgentPMF L N_agents κ P pos` and
updates the pheromone field via `abmDiffuseStep L γ δ σ P (abmAgentCount pos')`. -/
def abmStepKernel (L N_agents : ℕ) [NeZero L] (κ γ δ σ : ℝ) :
    Kernel (ABMState L N_agents) (ABMState L N_agents) :=
  Kernel.mk (abmStepMeasure L N_agents κ γ δ σ)
    (measurable_abmStepMeasure L N_agents κ γ δ σ)

/-- Pointwise measure evaluation of `abmStepKernel`. -/
theorem abmStepKernel_apply (L N_agents : ℕ) [NeZero L] (κ γ δ σ : ℝ)
    (s : ABMState L N_agents) :
    abmStepKernel L N_agents κ γ δ σ s =
      (abmMultiAgentPMF L N_agents κ s.2 s.1).toMeasure.map
        (fun pos' ↦ (pos', abmDiffuseStep L γ δ σ s.2 (abmAgentCount pos'))) := by
  rfl

/-- `abmStepKernel L N_agents κ γ δ σ` is a Markov kernel. -/
instance instIsMarkovKernel_abmStepKernel (L N_agents : ℕ) [NeZero L] (κ γ δ σ : ℝ) :
    IsMarkovKernel (abmStepKernel L N_agents κ γ δ σ) := by
  refine ⟨fun s ↦ ⟨?_⟩⟩
  rw [abmStepKernel_apply,
    Measure.map_apply (Measurable.of_discrete : Measurable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Almost-sure pheromone mass conservation for the coupled $N$-agent ABM step:
$\sum_x P_{t+1}(x) = \gamma (\sum_x P_t(x) + \delta N_{\mathrm{agents}})$. -/
theorem abmStepKernel_ae_mass_eq (L N_agents : ℕ) [NeZero L] (κ γ δ σ : ℝ)
    (s : ABMState L N_agents) :
    ∀ᵐ s' ∂(abmStepKernel L N_agents κ γ δ σ s),
      ∑ x : ZMod L × ZMod L, s'.2 x =
        γ * (∑ x : ZMod L × ZMod L, s.2 x + δ * (N_agents : ℝ)) := by
  rw [abmStepKernel_apply]
  have hmeas_sum : Measurable (fun s' : ABMState L N_agents ↦ ∑ x : ZMod L × ZMod L, s'.2 x) :=
    Finset.measurable_sum Finset.univ fun x _ ↦ (measurable_pi_apply x).comp measurable_snd
  have hset : MeasurableSet {s' : ABMState L N_agents |
      ∑ x : ZMod L × ZMod L, s'.2 x =
        γ * (∑ x : ZMod L × ZMod L, s.2 x + δ * (N_agents : ℝ))} :=
    measurableSet_eq_fun hmeas_sum measurable_const
  rw [ae_map_iff (Measurable.of_discrete : Measurable _).aemeasurable hset]
  refine Filter.Eventually.of_forall fun pos' ↦ ?_
  dsimp only
  rw [sum_abmDiffuseStep]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hcnt : ∑ x : ZMod L × ZMod L, (abmAgentCount pos' x : ℝ) = (N_agents : ℝ) := by
    exact_mod_cast sum_abmAgentCount_eq L N_agents pos'
  rw [hcnt]

/-- Almost-sure nonnegativity of the updated pheromone field under `abmStepKernel` when
$\gamma \ge 0$, $\delta \ge 0$, and the initial pheromone field is nonnegative. -/
theorem abmStepKernel_ae_nonneg {L N_agents : ℕ} [NeZero L] (κ : ℝ) {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (σ : ℝ) {s : ABMState L N_agents} (hs : ∀ x, 0 ≤ s.2 x) :
    ∀ᵐ s' ∂(abmStepKernel L N_agents κ γ δ σ s), ∀ x, 0 ≤ s'.2 x := by
  rw [abmStepKernel_apply]
  have hset : MeasurableSet {s' : ABMState L N_agents | ∀ x, 0 ≤ s'.2 x} := by
    have heq : {s' : ABMState L N_agents | ∀ x, 0 ≤ s'.2 x} =
        ⋂ x : ZMod L × ZMod L, {s' : ABMState L N_agents | 0 ≤ s'.2 x} := by
      ext s'
      simp
    rw [heq]
    refine MeasurableSet.iInter fun x ↦ ?_
    exact measurableSet_le measurable_const ((measurable_pi_apply x).comp measurable_snd)
  rw [ae_map_iff (Measurable.of_discrete : Measurable _).aemeasurable hset]
  exact Filter.Eventually.of_forall fun pos' x ↦
    abmDiffuseStep_nonneg hγ hδ σ hs (abmAgentCount pos') x

/-- Empirical tertile discretization of block-averaged pheromone levels (Appendix B.2):
maps values below the lower tertile $q_{1/3} = \mu.\mathrm{quantile}(1/3)$ to $-1$, values
above the upper tertile $q_{2/3} = \mu.\mathrm{quantile}(2/3)$ to $+1$, and intermediate values
to $0$. -/
def abmTertileDiscretize (μ : Measure ℝ) (x : ℝ) : ℤ :=
  if x < μ.quantile (1 / 3) then -1 else if μ.quantile (2 / 3) < x then 1 else 0

/-- Definitional unfolding of `abmTertileDiscretize`. -/
theorem abmTertileDiscretize_def (μ : Measure ℝ) (x : ℝ) :
    abmTertileDiscretize μ x =
      if x < μ.quantile (1 / 3) then -1 else if μ.quantile (2 / 3) < x then 1 else 0 := by
  rfl

/-- Monotonicity of tertile discretization `abmTertileDiscretize μ` on $\mathbb{R}$ for any
measure $\mu$ on $\mathbb{R}$. -/
theorem monotone_abmTertileDiscretize (μ : Measure ℝ) :
    Monotone (abmTertileDiscretize μ) := by
  have hq : μ.quantile (1 / 3) ≤ μ.quantile (2 / 3) :=
    μ.monotoneOn_quantile ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  intro x y hxy
  rw [abmTertileDiscretize_def, abmTertileDiscretize_def]
  split_ifs <;> first | decide | (exfalso; linarith)

/-- Macroscopic block-discretized ABM pheromone readout on a periodic $(K b) \times (K b)$
lattice: averages pheromone levels over each $b \times b$ block `u : ZMod K × ZMod K` via
`torusBlockEquiv K b` and applies `abmTertileDiscretize μ`. -/
def abmBlockCoarseGrain (K b : ℕ) [NeZero K] [NeZero b] (μ : Measure ℝ)
    (P : ZMod (K * b) × ZMod (K * b) → ℝ) (u : ZMod K × ZMod K) : ℤ :=
  abmTertileDiscretize μ (blockMean fun i : LatticeBlock 2 b ↦ P (torusBlockEquiv K b (u, i)))

/-- Definitional unfolding of `abmBlockCoarseGrain`. -/
theorem abmBlockCoarseGrain_def (K b : ℕ) [NeZero K] [NeZero b] (μ : Measure ℝ)
    (P : ZMod (K * b) × ZMod (K * b) → ℝ) (u : ZMod K × ZMod K) :
    abmBlockCoarseGrain K b μ P u =
      abmTertileDiscretize μ
        (blockMean fun i : LatticeBlock 2 b ↦ P (torusBlockEquiv K b (u, i))) := by
  rfl

/-- On a uniform pheromone block where `P` takes the constant value `c u` across all micro-sites
of block `u`, the block mean equals `c u` and `abmBlockCoarseGrain K b μ P u` reduces to
`abmTertileDiscretize μ (c u)`. -/
theorem abmBlockCoarseGrain_const_block (K b : ℕ) [NeZero K] [NeZero b] (μ : Measure ℝ)
    {P : ZMod (K * b) × ZMod (K * b) → ℝ} (c : ZMod K × ZMod K → ℝ) (u : ZMod K × ZMod K)
    (hP : ∀ i : LatticeBlock 2 b, P (torusBlockEquiv K b (u, i)) = c u) :
    abmBlockCoarseGrain K b μ P u = abmTertileDiscretize μ (c u) := by
  rw [abmBlockCoarseGrain_def]
  have hfun : (fun i : LatticeBlock 2 b ↦ P (torusBlockEquiv K b (u, i))) =
      fun _ ↦ c u := funext hP
  rw [hfun, blockMean_const 2 (NeZero.pos b) (c u)]

/-- Block-constant pheromone field on the periodic $(K b) \times (K b)$ torus taking value `c u`
at every micro-site of block `u : ZMod K × ZMod K`. -/
def abmBlockConstPheromone (K b : ℕ) [NeZero K] [NeZero b] (c : ZMod K × ZMod K → ℝ) :
    ZMod (K * b) × ZMod (K * b) → ℝ :=
  fun x ↦ c (torusBlockEquiv K b |>.symm x).1

/-- Definitional unfolding of `abmBlockConstPheromone`. -/
theorem abmBlockConstPheromone_def (K b : ℕ) [NeZero K] [NeZero b]
    (c : ZMod K × ZMod K → ℝ) (x : ZMod (K * b) × ZMod (K * b)) :
    abmBlockConstPheromone K b c x = c (torusBlockEquiv K b |>.symm x).1 := by
  rfl

/-- On every micro-site `(u, i)` in block `u`, `abmBlockConstPheromone K b c` evaluates to `c u`. -/
@[simp, grind =]
theorem abmBlockConstPheromone_apply_block (K b : ℕ) [NeZero K] [NeZero b]
    (c : ZMod K × ZMod K → ℝ) (u : ZMod K × ZMod K) (i : LatticeBlock 2 b) :
    abmBlockConstPheromone K b c (torusBlockEquiv K b (u, i)) = c u := by
  simp [abmBlockConstPheromone]

/-- Single-target block intervention measure on `ABMState (K * b) N_agents`: initializes the
`N_agents` agents uniformly at random on the $(K b) \times (K b)$ torus and fixes the pheromone
field to the block-constant field `abmBlockConstPheromone K b c`. -/
def abmInterventionMeasure (K b N_agents : ℕ) [NeZero K] [NeZero b]
    (c : ZMod K × ZMod K → ℝ) : Measure (ABMState (K * b) N_agents) :=
  (PMF.uniformFintype (Fin N_agents → ZMod (K * b) × ZMod (K * b))).toMeasure.prod
    (Measure.dirac (abmBlockConstPheromone K b c))

/-- Definitional unfolding of `abmInterventionMeasure`. -/
theorem abmInterventionMeasure_def (K b N_agents : ℕ) [NeZero K] [NeZero b]
    (c : ZMod K × ZMod K → ℝ) :
    abmInterventionMeasure K b N_agents c =
      (PMF.uniformFintype (Fin N_agents → ZMod (K * b) × ZMod (K * b))).toMeasure.prod
        (Measure.dirac (abmBlockConstPheromone K b c)) := by
  rfl

/-- `abmInterventionMeasure K b N_agents c` is a probability measure. -/
instance instIsProbabilityMeasure_abmInterventionMeasure (K b N_agents : ℕ) [NeZero K] [NeZero b]
    (c : ZMod K × ZMod K → ℝ) :
    IsProbabilityMeasure (abmInterventionMeasure K b N_agents c) := by
  rw [abmInterventionMeasure_def]
  infer_instance

/-- Equal-weight mixture of block-constant ABM interventions across a nonempty finite family
`targets : Fin n → ZMod K × ZMod K → ℝ` (e.g. $P \in \{0, 5, 10\}$ in Appendix B.2). -/
def abmTargetMixtureMeasure (K b N_agents : ℕ) [NeZero K] [NeZero b] {n : ℕ} (_hn : 0 < n)
    (targets : Fin n → ZMod K × ZMod K → ℝ) : Measure (ABMState (K * b) N_agents) :=
  (n : ℝ≥0∞)⁻¹ • ∑ k : Fin n, abmInterventionMeasure K b N_agents (targets k)

/-- Definitional unfolding of `abmTargetMixtureMeasure`. -/
theorem abmTargetMixtureMeasure_def (K b N_agents : ℕ) [NeZero K] [NeZero b] {n : ℕ}
    (_hn : 0 < n) (targets : Fin n → ZMod K × ZMod K → ℝ) :
    abmTargetMixtureMeasure K b N_agents _hn targets =
      (n : ℝ≥0∞)⁻¹ • ∑ k : Fin n, abmInterventionMeasure K b N_agents (targets k) := by
  rfl

/-- `abmTargetMixtureMeasure K b N_agents hn targets` is a probability measure. -/
instance instIsProbabilityMeasure_abmTargetMixtureMeasure (K b N_agents : ℕ)
    [NeZero K] [NeZero b] {n : ℕ} (hn : 0 < n) (targets : Fin n → ZMod K × ZMod K → ℝ) :
    IsProbabilityMeasure (abmTargetMixtureMeasure K b N_agents hn targets) := by
  refine ⟨?_⟩
  rw [abmTargetMixtureMeasure_def, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp_rw [measure_univ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)

/-- Three-level `Fin 3` tertile discretization of block-averaged pheromone levels: maps
`< μ.quantile (1 / 3)` to `0`, `> μ.quantile (2 / 3)` to `2`, and the middle tertile to `1`. -/
def abmTertileDiscretizeFin3 (μ : Measure ℝ) (x : ℝ) : Fin 3 :=
  if x < μ.quantile (1 / 3) then 0 else if μ.quantile (2 / 3) < x then 2 else 1

/-- Definitional unfolding of `abmTertileDiscretizeFin3`. -/
theorem abmTertileDiscretizeFin3_def (μ : Measure ℝ) (x : ℝ) :
    abmTertileDiscretizeFin3 μ x =
      if x < μ.quantile (1 / 3) then 0 else if μ.quantile (2 / 3) < x then 2 else 1 := by
  rfl

/-- Pointwise evaluation of `abmTertileDiscretizeFin3`. -/
@[simp, grind =]
theorem abmTertileDiscretizeFin3_apply (μ : Measure ℝ) (x : ℝ) :
    abmTertileDiscretizeFin3 μ x =
      if x < μ.quantile (1 / 3) then 0 else if μ.quantile (2 / 3) < x then 2 else 1 := by
  rfl

/-- Exact correspondence between the `ℤ`-valued tertile discretization `abmTertileDiscretize` and
the `Fin 3`-valued discretization `abmTertileDiscretizeFin3` via `fin3ToSign`. -/
theorem abmTertileDiscretize_eq_fin3ToSign (μ : Measure ℝ) (x : ℝ) :
    abmTertileDiscretize μ x = fin3ToSign (abmTertileDiscretizeFin3 μ x) := by
  rw [abmTertileDiscretize_def, abmTertileDiscretizeFin3_def]
  split_ifs <;> simp

/-- Three-level (`Fin 3`-valued) macroscopic block-discretized ABM state readout on a periodic
$(K b) \times (K b)$ torus. -/
def abmBlockCoarseGrainFin3 (K b N_agents : ℕ) [NeZero K] [NeZero b] (μ : Measure ℝ)
    (s : ABMState (K * b) N_agents) (u : ZMod K × ZMod K) : Fin 3 :=
  abmTertileDiscretizeFin3 μ (blockMean fun i : LatticeBlock 2 b ↦ s.2 (torusBlockEquiv K b (u, i)))

/-- Definitional unfolding of `abmBlockCoarseGrainFin3`. -/
theorem abmBlockCoarseGrainFin3_def (K b N_agents : ℕ) [NeZero K] [NeZero b] (μ : Measure ℝ)
    (s : ABMState (K * b) N_agents) (u : ZMod K × ZMod K) :
    abmBlockCoarseGrainFin3 K b N_agents μ s u =
      abmTertileDiscretizeFin3 μ
        (blockMean fun i : LatticeBlock 2 b ↦ s.2 (torusBlockEquiv K b (u, i))) := by
  rfl

/-- Pointwise evaluation of `abmBlockCoarseGrainFin3`. -/
@[simp, grind =]
theorem abmBlockCoarseGrainFin3_apply (K b N_agents : ℕ) [NeZero K] [NeZero b] (μ : Measure ℝ)
    (s : ABMState (K * b) N_agents) (u : ZMod K × ZMod K) :
    abmBlockCoarseGrainFin3 K b N_agents μ s u =
      abmTertileDiscretizeFin3 μ
        (blockMean fun i : LatticeBlock 2 b ↦ s.2 (torusBlockEquiv K b (u, i))) := by
  rfl

/-- `ℤ`-valued macroscopic block-discretized ABM state readout lifted from `abmBlockCoarseGrain`. -/
def abmStateCoarseGrain (K b N_agents : ℕ) [NeZero K] [NeZero b] (μ : Measure ℝ)
    (s : ABMState (K * b) N_agents) (u : ZMod K × ZMod K) : ℤ :=
  abmBlockCoarseGrain K b μ s.2 u

/-- Definitional unfolding of `abmStateCoarseGrain`. -/
theorem abmStateCoarseGrain_def (K b N_agents : ℕ) [NeZero K] [NeZero b] (μ : Measure ℝ)
    (s : ABMState (K * b) N_agents) (u : ZMod K × ZMod K) :
    abmStateCoarseGrain K b N_agents μ s u = abmBlockCoarseGrain K b μ s.2 u := by
  rfl

/-- Measurability of the `Fin 3`-valued block coarse-graining map `abmBlockCoarseGrainFin3` on
`ABMState (K * b) N_agents`. -/
theorem measurable_abmBlockCoarseGrainFin3 (K b N_agents : ℕ) [NeZero K] [NeZero b]
    (μ : Measure ℝ) :
    Measurable (abmBlockCoarseGrainFin3 K b N_agents μ) := by
  refine measurable_pi_iff.mpr fun u ↦ ?_
  have hdisc : Measurable (abmTertileDiscretizeFin3 μ) := by
    change Measurable fun x : ℝ ↦
      if x < μ.quantile (1 / 3) then (0 : Fin 3) else if μ.quantile (2 / 3) < x then 2 else 1
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const)
  have hmean : Measurable (fun s : ABMState (K * b) N_agents ↦
      blockMean fun i : LatticeBlock 2 b ↦ s.2 (torusBlockEquiv K b (u, i))) := by
    refine (measurable_blockMean 2 b).comp ?_
    exact measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (torusBlockEquiv K b (u, i))).comp measurable_snd
  exact hdisc.comp hmean

/-- Exact factorization of the `ℤ`-valued ABM state readout `abmStateCoarseGrain` through
`abmBlockCoarseGrainFin3` via coordinatewise composition with `fin3ToSign`. -/
theorem abmStateCoarseGrain_eq_comp_fin3 (K b N_agents : ℕ) [NeZero K] [NeZero b]
    (μ : Measure ℝ) :
    abmStateCoarseGrain K b N_agents μ =
      fun s u ↦ fin3ToSign (abmBlockCoarseGrainFin3 K b N_agents μ s u) := by
  funext s u
  exact abmTertileDiscretize_eq_fin3ToSign μ _

private lemma postcomp_fin3ToSign_injective_abm (K : ℕ) :
    Function.Injective (fun (f : ZMod K × ZMod K → Fin 3) u ↦ fin3ToSign (f u)) := by
  intro f g hfg
  funext u
  exact fin3ToSign_injective (congrFun hfg u)

private lemma mutualInfo_map_prodMap_of_leftInverse_abm
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {f : α → γ} {g : β → δ} {f' : γ → α} {g' : δ → β}
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (hlf : Function.LeftInverse f' f) (hlg : Function.LeftInverse g' g) :
    mutualInfo (ρ.map (Prod.map f g)) = mutualInfo ρ := by
  refine le_antisymm (mutualInfo_map_prodMap_le ρ hf hg) ?_
  have hinv := mutualInfo_map_prodMap_le (ρ.map (Prod.map f g)) hf' hg'
  have hcomp : Prod.map f' g' ∘ Prod.map f g = id := by
    ext ⟨a, b⟩ <;> simp [hlf a, hlg b]
  rwa [Measure.map_map (hf'.prodMap hg') (hf.prodMap hg), hcomp, Measure.map_id] at hinv

/-- Effective information (`effectiveInfoENNReal`) of `abmStepKernel` is identical for the
`ℤ`-valued readout `abmStateCoarseGrain` and its `Fin 3`-valued representation
`abmBlockCoarseGrainFin3`. -/
theorem effectiveInfoENNReal_abmStateCoarseGrain_eq_fin3
    (K b N_agents : ℕ) [NeZero K] [NeZero b] (κ γ δ σ : ℝ) (μ : Measure ℝ) (dt : ℕ)
    (μ_do : Measure (ABMState (K * b) N_agents)) [IsProbabilityMeasure μ_do] :
    effectiveInfoENNReal (abmStepKernel (K * b) N_agents κ γ δ σ) dt
        (abmStateCoarseGrain K b N_agents μ) μ_do =
      effectiveInfoENNReal (abmStepKernel (K * b) N_agents κ γ δ σ) dt
        (abmBlockCoarseGrainFin3 K b N_agents μ) μ_do := by
  let emb : (ZMod K × ZMod K → Fin 3) → (ZMod K × ZMod K → ℤ) :=
    fun f u ↦ fin3ToSign (f u)
  have hemb_inj : Function.Injective emb := postcomp_fin3ToSign_injective_abm K
  have : Nonempty (ZMod K × ZMod K → Fin 3) := ⟨fun _ ↦ 0⟩
  let inv : (ZMod K × ZMod K → ℤ) → (ZMod K × ZMod K → Fin 3) := Function.invFun emb
  have hleft : Function.LeftInverse inv emb := Function.leftInverse_invFun hemb_inj
  have hT_eq :
      abmStateCoarseGrain K b N_agents μ = emb ∘ abmBlockCoarseGrainFin3 K b N_agents μ := by
    funext s u
    exact (abmStateCoarseGrain_eq_comp_fin3 K b N_agents μ) ▸ rfl
  have h_fin3_meas : Measurable (abmBlockCoarseGrainFin3 K b N_agents μ) :=
    measurable_abmBlockCoarseGrainFin3 K b N_agents μ
  have hemb_meas : Measurable emb := Measurable.of_discrete
  have hinv_meas : Measurable inv := Measurable.of_discrete
  have hjoint :
      macroJointLaw (abmStepKernel (K * b) N_agents κ γ δ σ) dt
          (abmStateCoarseGrain K b N_agents μ) μ_do =
        (macroJointLaw (abmStepKernel (K * b) N_agents κ γ δ σ) dt
          (abmBlockCoarseGrainFin3 K b N_agents μ) μ_do).map (Prod.map emb emb) := by
    rw [macroJointLaw_def, macroJointLaw_def, hT_eq,
      Measure.map_map (hemb_meas.prodMap hemb_meas) (h_fin3_meas.prodMap h_fin3_meas),
      Prod.map_comp_map]
  have : IsProbabilityMeasure
      (macroJointLaw (abmStepKernel (K * b) N_agents κ γ δ σ) dt
        (abmBlockCoarseGrainFin3 K b N_agents μ) μ_do) :=
    isProbabilityMeasure_macroJointLaw
      (abmStepKernel (K * b) N_agents κ γ δ σ) dt h_fin3_meas μ_do
  rw [effectiveInfoENNReal_def, effectiveInfoENNReal_def, hjoint]
  exact mutualInfo_map_prodMap_of_leftInverse_abm _ hemb_meas hemb_meas hinv_meas hinv_meas
    hleft hleft

/-- **Upper bound on ABM effective information (bits)**: under any intervention probability
measure `μ_do`, the effective information of the three-level tertile coarse-graining
`abmBlockCoarseGrainFin3 K b N_agents μ` on a $(K b) \times (K b)$ torus is at most
$K^2 \log_2 3$. -/
theorem effectiveInfoBits_abmStepKernel_le (K b N_agents : ℕ) [NeZero K] [NeZero b]
    (κ γ δ σ : ℝ) (μ : Measure ℝ) (dt : ℕ)
    (μ_do : Measure (ABMState (K * b) N_agents)) [IsProbabilityMeasure μ_do] :
    effectiveInfoBits (abmStepKernel (K * b) N_agents κ γ δ σ) dt
        (abmBlockCoarseGrainFin3 K b N_agents μ) μ_do ≤
      (K ^ 2 : ℝ) * Real.logb 2 3 := by
  have hle := effectiveInfoBits_le_logb_two_card
    (abmStepKernel (K * b) N_agents κ γ δ σ) dt
    (measurable_abmBlockCoarseGrainFin3 K b N_agents μ) μ_do
  have hcard : Fintype.card (ZMod K × ZMod K → Fin 3) = 3 ^ (K ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card, ← sq]
  rw [hcard, Nat.cast_pow, Real.logb_pow, Nat.cast_pow] at hle
  exact hle

/-- **Upper bound on ABM per-block effective information (bits)**: normalizing by
`numBlocks = K ^ 2` gives $\bar{\mathrm{EI}}_\ell \le \log_2 3$. -/
theorem perBlockEffectiveInfoBits_abmStepKernel_le (K b N_agents : ℕ) [NeZero K] [NeZero b]
    (κ γ δ σ : ℝ) (μ : Measure ℝ) (dt : ℕ)
    (μ_do : Measure (ABMState (K * b) N_agents)) [IsProbabilityMeasure μ_do] :
    perBlockEffectiveInfoBits (K ^ 2) (abmStepKernel (K * b) N_agents κ γ δ σ) dt
        (abmBlockCoarseGrainFin3 K b N_agents μ) μ_do ≤
      Real.logb 2 3 := by
  have hK2 : 0 < K ^ 2 := pow_pos (NeZero.pos K) 2
  have hK2_ne : (K ^ 2 : ℝ) ≠ 0 := by exact_mod_cast hK2.ne'
  have hle := effectiveInfoBits_abmStepKernel_le K b N_agents κ γ δ σ μ dt μ_do
  have hper := (perBlockEffectiveInfoBits_le_iff_of_pos hK2
    (abmStepKernel (K * b) N_agents κ γ δ σ) dt
    (abmBlockCoarseGrainFin3 K b N_agents μ) μ_do ((K ^ 2 : ℝ) * Real.logb 2 3)).mpr hle
  rwa [Nat.cast_pow, mul_div_cancel_left₀ _ hK2_ne] at hper

/-- Concrete Appendix B.2 ABM validation witness at $L = 64$ ($K = 8$, $b = 8$,
$N_{\mathrm{agents}} = 400$, $\kappa = 2$, $\delta = 0.5$, $\gamma = 0.95$, $\sigma = 1.0$) with
block targets $P \in \{0, 5, 10\}$: verifies $8 \cdot 8 = 64$, per-block effective information
$\bar{\mathrm{EI}}_\ell \in [0, \log_2 3]$, and almost-sure pheromone nonnegativity plus exact
mass balance $\sum_x P'(x) = 0.95 (\sum_x P(x) + 0.5 \cdot 400)$. -/
theorem appendixB2_abm_system_witness (μ : Measure ℝ) :
    let targets : Fin 3 → ZMod 8 × ZMod 8 → ℝ := fun k _ ↦ ![(0 : ℝ), 5, 10] k
    let μ_do := abmTargetMixtureMeasure 8 8 400 (by norm_num : 0 < 3) targets
    8 * 8 = 64 ∧
      perBlockEffectiveInfoBits (8 ^ 2)
          (abmStepKernel (8 * 8) 400 (2 : ℝ) (0.95 : ℝ) (0.5 : ℝ) (1.0 : ℝ)) 1
          (abmBlockCoarseGrainFin3 8 8 400 μ) μ_do ∈ Icc 0 (Real.logb 2 3) ∧
        (∀ s : ABMState (8 * 8) 400, (∀ x, 0 ≤ s.2 x) →
          ∀ᵐ s' ∂(abmStepKernel (8 * 8) 400 (2 : ℝ) (0.95 : ℝ) (0.5 : ℝ) (1.0 : ℝ) s),
            (∀ x, 0 ≤ s'.2 x) ∧
              ∑ x : ZMod (8 * 8) × ZMod (8 * 8), s'.2 x =
                (0.95 : ℝ) * (∑ x : ZMod (8 * 8) × ZMod (8 * 8), s.2 x + (0.5 : ℝ) * 400)) := by
  intro targets μ_do
  refine ⟨by norm_num,
    ⟨perBlockEffectiveInfoBits_nonneg _ _ _ _ _,
      perBlockEffectiveInfoBits_abmStepKernel_le 8 8 400 2 0.95 0.5 1.0 μ 1 μ_do⟩,
    fun s hs ↦ ?_⟩
  exact (abmStepKernel_ae_nonneg 2 (by norm_num) (by norm_num) 1.0 hs).and
    (by simpa using abmStepKernel_ae_mass_eq (8 * 8) 400 2 0.95 0.5 1.0 s)

end AgentBasedModel

end Papers.arxiv_2508_12016
