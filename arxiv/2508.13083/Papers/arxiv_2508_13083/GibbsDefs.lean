module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Z. Sobel, "Congested Clique Counting
   for Local Gibbs Distributions", arXiv:2508.13083, https://arxiv.org/abs/2508.13083. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Distributions.HardCore
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ProperColoring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gibbs Distributions, Pairwise MRFs, Potts Model, and Hardcore Model

This module formalizes Section 2.2 ("Gibbs Distributions on Graphical Models") and Section 2.5
("Pairwise Markov Random Fields") of Joshua Z. Sobel,
*Congested Clique Counting for Local Gibbs Distributions* (`arXiv:2508.13083`).

## Main definitions

* `Papers.arxiv_2508_13083.GibbsModel`: a finite graph-labeling space with a bounded
  `ℕ`-valued Hamiltonian `H : (V → 𝒜) → ℕ`.
* `Papers.arxiv_2508_13083.GibbsModel.partitionFunction`,
  `Papers.arxiv_2508_13083.GibbsModel.gibbsPMF`,
  `Papers.arxiv_2508_13083.GibbsModel.partitionFunctionInfty`: partition function `Z(β)`,
  Gibbs distribution at inverse temperature `β`, and zero-temperature limit `Z(∞)`.
* `Papers.arxiv_2508_13083.PairwiseMRF`: pairwise Markov random field on a `SimpleGraph V`
  with vertex potentials `b_v` and edge potentials `A_e` (not required to be symmetric in the
  two labels).
* `Papers.arxiv_2508_13083.pottsModel`, `Papers.arxiv_2508_13083.pottsMRF`: the
  antiferromagnetic Potts model and its pairwise MRF representation.
* `Papers.arxiv_2508_13083.hardcoreModel`, `Papers.arxiv_2508_13083.hardcoreMRF`: the
  hardcore model on independent sets, bridged directly to `SimpleGraph.hardCorePartition` and
  `SimpleGraph.hardCorePMF` from `TauCeti.Probability.Distributions.HardCore`.

## Main results

* `Papers.arxiv_2508_13083.GibbsModel.tendsto_partitionFunction_atTop`:
  `Z(β) → Z(∞)` as `β → ∞`.
* `Papers.arxiv_2508_13083.pottsModel_partitionFunction_zero`,
  `Papers.arxiv_2508_13083.pottsModel_partitionFunctionInfty`,
  `Papers.arxiv_2508_13083.pottsMRF_representsGibbs`: Potts partition identities and MRF
  equivalence.
* `Papers.arxiv_2508_13083.hardcoreModel_partitionFunction_eq_hardCorePartition`,
  `Papers.arxiv_2508_13083.hardcoreModel_gibbsPMF_map_eq_hardCorePMF`,
  `Papers.arxiv_2508_13083.hardcoreMRF_representsGibbs`: Hardcore partition identities,
  `TauCeti` bridge, and MRF equivalence.
-/

public section

open scoped NNReal ENNReal
open Filter Topology

namespace Papers.arxiv_2508_13083

/-! ### General Gibbs Distributions and Partition Functions -/

/-- A finite Gibbs model on vertex labelings `V → 𝒜`: a nonempty finite set `states ⊆ (V → 𝒜)`
together with a bounded nonnegative integer Hamiltonian `hamiltonian : (V → 𝒜) → ℕ` taking values
in `{0, 1, ..., maxEnergy}` on `states`. -/
@[ext]
structure GibbsModel (V 𝒜 : Type*) where
  /-- The subset `𝒮` of valid vertex labelings. -/
  states : Finset (V → 𝒜)
  /-- The valid state space is nonempty. -/
  states_nonempty : states.Nonempty
  /-- The Hamiltonian `H : 𝒮 → {0, ..., h}`. -/
  hamiltonian : (V → 𝒜) → ℕ
  /-- Upper bound `h` on the Hamiltonian over valid states. -/
  maxEnergy : ℕ
  /-- Every valid labeling has energy at most `maxEnergy`. -/
  hamiltonian_le : ∀ σ ∈ states, hamiltonian σ ≤ maxEnergy

namespace GibbsModel

variable {V 𝒜 : Type*} (M : GibbsModel V 𝒜)

/-- Unnormalized Gibbs weight `exp(-β H(σ))` on valid labelings and `0` outside `M.states`. -/
noncomputable def weight [DecidableEq (V → 𝒜)] (β : ℝ) (σ : V → 𝒜) : ℝ :=
  if σ ∈ M.states then Real.exp (-β * (M.hamiltonian σ : ℝ)) else 0

/-- The partition function `Z(β) = ∑_{σ ∈ 𝒮} exp(-β H(σ))` (Section 2.2, Definition 2). -/
noncomputable def partitionFunction (β : ℝ) : ℝ :=
  ∑ σ ∈ M.states, Real.exp (-β * (M.hamiltonian σ : ℝ))

theorem weight_eq_ite [DecidableEq (V → 𝒜)] (β : ℝ) (σ : V → 𝒜) :
    M.weight β σ = if σ ∈ M.states then Real.exp (-β * (M.hamiltonian σ : ℝ)) else 0 := by
  rfl

theorem partitionFunction_eq_sum (β : ℝ) :
    M.partitionFunction β = ∑ σ ∈ M.states, Real.exp (-β * (M.hamiltonian σ : ℝ)) := by
  rfl

/-- The set of zero-energy (ground) states `{σ ∈ 𝒮 | H(σ) = 0}`. -/
def groundStates : Finset (V → 𝒜) :=
  M.states.filter fun σ ↦ M.hamiltonian σ = 0

theorem mem_groundStates (σ : V → 𝒜) :
    σ ∈ M.groundStates ↔ σ ∈ M.states ∧ M.hamiltonian σ = 0 := by
  simp [groundStates]

/-- The zero-temperature partition function `Z(∞) = |{σ ∈ 𝒮 | H(σ) = 0}|`. -/
noncomputable def partitionFunctionInfty : ℝ :=
  (M.groundStates.card : ℝ)

theorem partitionFunctionInfty_eq_card :
    M.partitionFunctionInfty = (M.groundStates.card : ℝ) := by
  rfl

theorem partitionFunctionInfty_nonneg : 0 ≤ M.partitionFunctionInfty :=
  Nat.cast_nonneg _

theorem weight_nonneg [DecidableEq (V → 𝒜)] (β : ℝ) (σ : V → 𝒜) :
    0 ≤ M.weight β σ := by
  unfold weight
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem sum_weight [Fintype V] [DecidableEq V] [Fintype 𝒜] [DecidableEq (V → 𝒜)] (β : ℝ) :
    ∑ σ : V → 𝒜, M.weight β σ = M.partitionFunction β := by
  unfold weight partitionFunction
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem partitionFunction_pos (β : ℝ) : 0 < M.partitionFunction β :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) M.states_nonempty

theorem partitionFunction_zero : M.partitionFunction 0 = (M.states.card : ℝ) := by
  simp [partitionFunction]

theorem partitionFunction_anti : Antitone M.partitionFunction := by
  intro β₁ β₂ hβ
  refine Finset.sum_le_sum fun σ _ ↦ Real.exp_le_exp.mpr ?_
  have hH : (0 : ℝ) ≤ (M.hamiltonian σ : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem partitionFunctionInfty_le_partitionFunction (β : ℝ) :
    M.partitionFunctionInfty ≤ M.partitionFunction β := by
  unfold partitionFunctionInfty partitionFunction groundStates
  have hcard :
      ((M.states.filter fun σ ↦ M.hamiltonian σ = 0).card : ℝ) =
        ∑ _σ ∈ M.states.filter (fun σ ↦ M.hamiltonian σ = 0), (1 : ℝ) := by
    simp
  rw [hcard]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun σ ↦ M.hamiltonian σ = 0) M.states)
    fun _ _ _ ↦ (Real.exp_pos _).le)
  refine Finset.sum_le_sum fun σ hσ ↦ ?_
  have h0 : M.hamiltonian σ = 0 := (Finset.mem_filter.mp hσ).2
  simp [h0]

theorem partitionFunction_le_ground_add {β : ℝ} (hβ : 0 ≤ β) :
    M.partitionFunction β ≤
      M.partitionFunctionInfty + (M.states.card : ℝ) * Real.exp (-β) := by
  unfold partitionFunction partitionFunctionInfty groundStates
  rw [← Finset.sum_filter_add_sum_filter_not M.states (fun σ ↦ M.hamiltonian σ = 0)]
  have hground :
      ∑ σ ∈ M.states.filter (fun σ ↦ M.hamiltonian σ = 0),
        Real.exp (-β * (M.hamiltonian σ : ℝ)) =
      ((M.states.filter (fun σ ↦ M.hamiltonian σ = 0)).card : ℝ) := by
    have h1 : ∀ σ ∈ M.states.filter (fun σ ↦ M.hamiltonian σ = 0),
        Real.exp (-β * (M.hamiltonian σ : ℝ)) = 1 := fun σ hσ ↦ by
      simp [(Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hground]
  gcongr
  calc
    ∑ σ ∈ M.states.filter (fun σ ↦ ¬M.hamiltonian σ = 0),
        Real.exp (-β * (M.hamiltonian σ : ℝ))
      ≤ ∑ _σ ∈ M.states.filter (fun σ ↦ ¬M.hamiltonian σ = 0), Real.exp (-β) := by
        refine Finset.sum_le_sum fun σ hσ ↦ Real.exp_le_exp.mpr ?_
        have hpos : 1 ≤ M.hamiltonian σ := Nat.pos_of_ne_zero (Finset.mem_filter.mp hσ).2
        have hposR : (1 : ℝ) ≤ (M.hamiltonian σ : ℝ) := by exact_mod_cast hpos
        nlinarith
    _ = ((M.states.filter (fun σ ↦ ¬M.hamiltonian σ = 0)).card : ℝ) * Real.exp (-β) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M.states.card : ℝ) * Real.exp (-β) := by
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_filter_le M.states _) (Real.exp_pos _).le

/-- As `β → ∞`, `Z(β)` converges to the ground-state count `Z(∞)`. -/
theorem tendsto_partitionFunction_atTop :
    Tendsto M.partitionFunction atTop (𝓝 M.partitionFunctionInfty) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)))
    (Filter.eventually_atTop.mpr ⟨0, fun β _ ↦ M.partitionFunctionInfty_le_partitionFunction β⟩)
    (Filter.eventually_atTop.mpr ⟨0, fun β hβ ↦ M.partitionFunction_le_ground_add hβ⟩)

/-- The Gibbs probability distribution at inverse temperature `β` (Section 2.2, Definition 1),
supported on `M.states` with mass `exp(-β H(σ)) / Z(β)`. -/
noncomputable def gibbsPMF (β : ℝ) : PMF (V → 𝒜) :=
  let _ : DecidableEq (V → 𝒜) := Classical.decEq (V → 𝒜)
  PMF.normalize (fun σ ↦ ENNReal.ofReal (M.weight β σ))
    (by
      have htsum :
          ∑' σ : V → 𝒜, ENNReal.ofReal (M.weight β σ) =
            ∑ σ ∈ M.states, ENNReal.ofReal (Real.exp (-β * (M.hamiltonian σ : ℝ))) := by
        rw [tsum_eq_sum (s := M.states)]
        · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          simp [weight, hσ]
        · intro σ hσ
          simp [weight, hσ]
      rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
      exact (ENNReal.ofReal_pos.mpr (M.partitionFunction_pos β)).ne')
    (by
      have htsum :
          ∑' σ : V → 𝒜, ENNReal.ofReal (M.weight β σ) =
            ∑ σ ∈ M.states, ENNReal.ofReal (Real.exp (-β * (M.hamiltonian σ : ℝ))) := by
        rw [tsum_eq_sum (s := M.states)]
        · refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          simp [weight, hσ]
        · intro σ hσ
          simp [weight, hσ]
      rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_ne_top)

theorem gibbsPMF_apply [DecidableEq (V → 𝒜)] (β : ℝ) (σ : V → 𝒜) :
    M.gibbsPMF β σ =
      ENNReal.ofReal (M.weight β σ) / ENNReal.ofReal (M.partitionFunction β) := by
  have hdec :
      (fun τ ↦ @weight V 𝒜 M (Classical.decEq (V → 𝒜)) β τ) =
        fun τ ↦ M.weight β τ := by
    funext τ
    unfold weight
    split_ifs <;> rfl
  have htsum :
      ∑' τ : V → 𝒜, ENNReal.ofReal (M.weight β τ) = ENNReal.ofReal (M.partitionFunction β) := by
    rw [tsum_eq_sum (s := M.states)]
    · rw [partitionFunction, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      simp [weight, hτ]
    · intro τ hτ
      simp [weight, hτ]
  simp only [gibbsPMF, PMF.normalize_apply, div_eq_mul_inv, hdec, htsum]

theorem gibbsPMF_toReal_apply [DecidableEq (V → 𝒜)] (β : ℝ) (σ : V → 𝒜) :
    (M.gibbsPMF β σ).toReal = M.weight β σ / M.partitionFunction β := by
  rw [M.gibbsPMF_apply, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (M.weight_nonneg β σ),
    ENNReal.toReal_ofReal (M.partitionFunction_pos β).le]

theorem gibbsPMF_apply_of_mem (β : ℝ) {σ : V → 𝒜} (hσ : σ ∈ M.states) :
    M.gibbsPMF β σ =
      ENNReal.ofReal (Real.exp (-β * (M.hamiltonian σ : ℝ))) /
        ENNReal.ofReal (M.partitionFunction β) := by
  classical
  rw [M.gibbsPMF_apply, weight, ite_eq_left hσ]

theorem gibbsPMF_apply_of_not_mem (β : ℝ) {σ : V → 𝒜} (hσ : σ ∉ M.states) :
    M.gibbsPMF β σ = 0 := by
  classical
  rw [M.gibbsPMF_apply, weight, ite_eq_right hσ, ENNReal.ofReal_zero]
  simp

theorem mem_support_gibbsPMF_iff (β : ℝ) (σ : V → 𝒜) :
    σ ∈ (M.gibbsPMF β).support ↔ σ ∈ M.states := by
  rw [PMF.mem_support_iff]
  by_cases hσ : σ ∈ M.states
  · simp only [hσ, iff_true, M.gibbsPMF_apply_of_mem β hσ]
    exact (ENNReal.div_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top).ne'
  · simp [hσ, M.gibbsPMF_apply_of_not_mem β hσ]

end GibbsModel

/-! ### Pairwise Markov Random Fields -/

/-- A pairwise Markov random field on a simple graph `G` with alphabet `𝒜` (Section 2.5).
Each vertex `v` carries a nonnegative potential `vertexWeight v : 𝒜 → ℝ≥0`, and each undirected
edge `{u, v}` carries a nonnegative potential `edgeWeight u v : 𝒜 → 𝒜 → ℝ≥0` satisfying
orientation invariance `edgeWeight v u y x = edgeWeight u v x y` (without requiring
`edgeWeight u v x y = edgeWeight u v y x`). -/
@[ext]
structure PairwiseMRF (V 𝒜 : Type*) (G : SimpleGraph V) where
  /-- Vertex constraint `b_v : 𝒜 → ℝ≥0`. -/
  vertexWeight : V → 𝒜 → ℝ≥0
  /-- Edge constraint `A_{(u,v)} : 𝒜 × 𝒜 → ℝ≥0`. -/
  edgeWeight : V → V → 𝒜 → 𝒜 → ℝ≥0
  /-- Orientation consistency on undirected edges: swapping endpoints swaps label arguments. -/
  edgeWeight_symm : ∀ u v x y, edgeWeight v u y x = edgeWeight u v x y

namespace PairwiseMRF

variable {V 𝒜 : Type*} {G : SimpleGraph V}

/-- Orientation-independent evaluation of the edge potential on an undirected edge `e : Sym2 V`. -/
def edgePotential (F : PairwiseMRF V 𝒜 G) (σ : V → 𝒜) (e : Sym2 V) : ℝ≥0 :=
  Sym2.lift ⟨fun u v ↦ F.edgeWeight u v (σ u) (σ v),
    fun u v ↦ (F.edgeWeight_symm u v (σ u) (σ v)).symm⟩ e

@[simp]
theorem edgePotential_mk (F : PairwiseMRF V 𝒜 G) (σ : V → 𝒜) (u v : V) :
    F.edgePotential σ s(u, v) = F.edgeWeight u v (σ u) (σ v) := by
  rfl

/-- Unnormalized MRF weight `∏_v b_v(σ(v)) * ∏_{e ∈ E(G)} A_e(σ)` of a labeling `σ`. -/
noncomputable def configWeight [Fintype V] [DecidableRel G.Adj] (F : PairwiseMRF V 𝒜 G)
    (σ : V → 𝒜) : ℝ≥0 :=
  (∏ v : V, F.vertexWeight v (σ v)) * ∏ e ∈ G.edgeFinset, F.edgePotential σ e

theorem configWeight_eq_prod [Fintype V] [DecidableRel G.Adj] (F : PairwiseMRF V 𝒜 G)
    (σ : V → 𝒜) :
    F.configWeight σ =
      (∏ v : V, F.vertexWeight v (σ v)) * ∏ e ∈ G.edgeFinset, F.edgePotential σ e := by
  rfl

/-- Normalizing constant `∑_σ configWeight(σ)` of a pairwise MRF. -/
noncomputable def partitionFunction [Fintype V] [DecidableEq V] [Fintype 𝒜] [DecidableRel G.Adj]
    (F : PairwiseMRF V 𝒜 G) : ℝ≥0 :=
  ∑ σ : V → 𝒜, F.configWeight σ

theorem partitionFunction_eq_sum [Fintype V] [DecidableEq V] [Fintype 𝒜] [DecidableRel G.Adj]
    (F : PairwiseMRF V 𝒜 G) :
    F.partitionFunction = ∑ σ : V → 𝒜, F.configWeight σ := by
  rfl

/-- The probability distribution induced by a pairwise MRF with positive normalizing constant. -/
noncomputable def pmf [Fintype V] [DecidableEq V] [Fintype 𝒜] [DecidableRel G.Adj]
    (F : PairwiseMRF V 𝒜 G) (hZ : 0 < F.partitionFunction) : PMF (V → 𝒜) :=
  PMF.normalize (fun σ ↦ (F.configWeight σ : ℝ≥0∞))
    (by
      rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
      exact_mod_cast hZ.ne')
    (by
      rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
      exact ENNReal.coe_ne_top)

theorem pmf_apply [Fintype V] [DecidableEq V] [Fintype 𝒜] [DecidableRel G.Adj]
    (F : PairwiseMRF V 𝒜 G) (hZ : 0 < F.partitionFunction) (σ : V → 𝒜) :
    F.pmf hZ σ = (F.configWeight σ : ℝ≥0∞) / (F.partitionFunction : ℝ≥0∞) := by
  simp only [pmf, PMF.normalize_apply, tsum_fintype, partitionFunction, div_eq_mul_inv,
    ENNReal.ofNNReal_finsetSum]

/-- A pairwise MRF `F` represents a `GibbsModel` `M` at inverse temperature `β` when its
configuration weights are proportional to `M.weight β` with a positive constant of
proportionality. -/
def RepresentsGibbs [Fintype V] [DecidableRel G.Adj] [DecidableEq (V → 𝒜)]
    (F : PairwiseMRF V 𝒜 G) (M : GibbsModel V 𝒜) (β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ σ : V → 𝒜, (F.configWeight σ : ℝ) = c * M.weight β σ

theorem representsGibbs_of_proportional [Fintype V] [DecidableRel G.Adj] [DecidableEq (V → 𝒜)]
    {F : PairwiseMRF V 𝒜 G} {M : GibbsModel V 𝒜} {β : ℝ}
    (c : ℝ) (hc : 0 < c) (hwt : ∀ σ : V → 𝒜, (F.configWeight σ : ℝ) = c * M.weight β σ) :
    F.RepresentsGibbs M β :=
  ⟨c, hc, hwt⟩

theorem RepresentsGibbs.partitionFunction_pos [Fintype V] [DecidableEq V] [Fintype 𝒜]
    [DecidableRel G.Adj] [DecidableEq (V → 𝒜)] {F : PairwiseMRF V 𝒜 G} {M : GibbsModel V 𝒜}
    {β : ℝ} (h : F.RepresentsGibbs M β) :
    0 < F.partitionFunction := by
  rcases h with ⟨c, hc, hwt⟩
  have hsum : (F.partitionFunction : ℝ) = c * M.partitionFunction β := by
    rw [partitionFunction, NNReal.coe_sum]
    simp_rw [hwt, ← Finset.mul_sum, M.sum_weight]
  exact_mod_cast (hsum ▸ mul_pos hc (M.partitionFunction_pos β))

theorem RepresentsGibbs.pmf_eq [Fintype V] [DecidableEq V] [Fintype 𝒜] [DecidableRel G.Adj]
    [DecidableEq (V → 𝒜)] {F : PairwiseMRF V 𝒜 G} {M : GibbsModel V 𝒜} {β : ℝ}
    (h : F.RepresentsGibbs M β) :
    F.pmf h.partitionFunction_pos = M.gibbsPMF β := by
  rcases h with ⟨c, hc, hwt⟩
  have hZ : (F.partitionFunction : ℝ) = c * M.partitionFunction β := by
    rw [partitionFunction, NNReal.coe_sum]
    simp_rw [hwt, ← Finset.mul_sum, M.sum_weight]
  ext σ
  rw [F.pmf_apply, M.gibbsPMF_apply]
  have hnum : (F.configWeight σ : ℝ≥0∞) = ENNReal.ofReal c * ENNReal.ofReal (M.weight β σ) := by
    rw [← ENNReal.ofReal_coe_nnreal, hwt σ, ENNReal.ofReal_mul hc.le]
  have hden : (F.partitionFunction : ℝ≥0∞) =
      ENNReal.ofReal c * ENNReal.ofReal (M.partitionFunction β) := by
    rw [← ENNReal.ofReal_coe_nnreal, hZ, ENNReal.ofReal_mul hc.le]
  rw [hnum, hden,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]

end PairwiseMRF

/-! ### The Potts Model -/

section Potts

variable {V : Type*}

/-- Boolean indicator on an undirected edge `e` testing whether `σ` assigns both endpoints the
same color. -/
def isMonoEdgeBool {q : ℕ} (σ : V → Fin q) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦ decide (σ u = σ v), fun _ _ ↦ by simp [eq_comm]⟩ e

/-- Predicate on an undirected edge `e` indicating that `σ` assigns the same color to both
endpoints. -/
def isMonoEdge {q : ℕ} (σ : V → Fin q) (e : Sym2 V) : Prop :=
  isMonoEdgeBool σ e = true

instance instDecidableIsMonoEdge {q : ℕ} (σ : V → Fin q) (e : Sym2 V) :
    Decidable (isMonoEdge σ e) :=
  inferInstanceAs (Decidable (isMonoEdgeBool σ e = true))

@[simp]
theorem isMonoEdge_mk {q : ℕ} (σ : V → Fin q) (u v : V) :
    isMonoEdge σ s(u, v) ↔ σ u = σ v := by
  simp [isMonoEdge, isMonoEdgeBool]

/-- The Potts Hamiltonian: the number of monochromatic edges under coloring `σ`
(Section 2.2, Definition 3). -/
def pottsHamiltonian [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (σ : V → Fin q) : ℕ :=
  (G.edgeFinset.filter (isMonoEdge σ)).card

theorem pottsHamiltonian_le_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (σ : V → Fin q) : pottsHamiltonian G σ ≤ G.edgeFinset.card :=
  Finset.card_filter_le _ _

theorem pottsHamiltonian_eq_zero_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (σ : V → Fin q) : pottsHamiltonian G σ = 0 ↔ G.IsProperColoring σ := by
  rw [pottsHamiltonian, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    SimpleGraph.isProperColoring_iff]
  constructor
  · intro h u v huv
    have hnot := h (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv))
    simpa [isMonoEdge_mk] using hnot
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      simpa [isMonoEdge_mk] using h u v (G.mem_edgeSet.mp (G.mem_edgeFinset.mp he))

/-- The antiferromagnetic Potts model on `G` with `q ≥ 1` colors as a `GibbsModel`
(Section 2.2, Definition 3). -/
def pottsModel [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    [NeZero q] : GibbsModel V (Fin q) where
  states := Finset.univ
  states_nonempty := ⟨fun _ ↦ 0, Finset.mem_univ _⟩
  hamiltonian := pottsHamiltonian G
  maxEnergy := G.edgeFinset.card
  hamiltonian_le := fun σ _ ↦ pottsHamiltonian_le_card_edgeFinset G σ

theorem pottsModel_states [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) [NeZero q] : (pottsModel G q).states = Finset.univ := by
  rfl

theorem pottsModel_hamiltonian [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) [NeZero q] (σ : V → Fin q) :
    (pottsModel G q).hamiltonian σ = pottsHamiltonian G σ := by
  rfl

theorem pottsModel_maxEnergy [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) [NeZero q] : (pottsModel G q).maxEnergy = G.edgeFinset.card := by
  rfl

theorem pottsHamiltonian_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (σ : V → Fin q) :
    pottsHamiltonian G σ = ∑ e ∈ G.edgeFinset, if isMonoEdge σ e then 1 else 0 := by
  rw [pottsHamiltonian, Finset.card_filter]

theorem pottsModel_partitionFunction_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) [NeZero q] :
    (pottsModel G q).partitionFunction 0 = (q : ℝ) ^ Fintype.card V := by
  rw [GibbsModel.partitionFunction_zero]
  simp [pottsModel]

theorem pottsModel_groundStates_eq_properColorings [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) [NeZero q] :
    (pottsModel G q).groundStates = G.properColorings q := by
  ext σ
  simp [GibbsModel.groundStates, pottsModel, pottsHamiltonian_eq_zero_iff,
    SimpleGraph.mem_properColorings]

theorem pottsModel_partitionFunctionInfty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) [NeZero q] :
    (pottsModel G q).partitionFunctionInfty = ((G.properColorings q).card : ℝ) := by
  rw [GibbsModel.partitionFunctionInfty, pottsModel_groundStates_eq_properColorings]

/-- The pairwise MRF for the Potts model at edge activity `lam = exp(-β)` (Section 2.5,
Example 2): `b_v(x) = 1` and `A_e(x, y) = lam` if `x = y`, else `1`. -/
def pottsMRF (G : SimpleGraph V) (q : ℕ) (lam : ℝ≥0) : PairwiseMRF V (Fin q) G where
  vertexWeight _ _ := 1
  edgeWeight _ _ x y := if x = y then lam else 1
  edgeWeight_symm _ _ x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]

@[simp]
theorem pottsMRF_vertexWeight (G : SimpleGraph V) (q : ℕ) (lam : ℝ≥0) (v : V) (x : Fin q) :
    (pottsMRF G q lam).vertexWeight v x = 1 := by
  rfl

@[simp]
theorem pottsMRF_edgeWeight (G : SimpleGraph V) (q : ℕ) (lam : ℝ≥0) (u v : V) (x y : Fin q) :
    (pottsMRF G q lam).edgeWeight u v x y = if x = y then lam else 1 := by
  rfl

theorem pottsMRF_configWeight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (lam : ℝ≥0) (σ : V → Fin q) :
    (pottsMRF G q lam).configWeight σ = lam ^ pottsHamiltonian G σ := by
  unfold PairwiseMRF.configWeight pottsHamiltonian
  have hpot : ∀ e ∈ G.edgeFinset,
      (pottsMRF G q lam).edgePotential σ e = if isMonoEdge σ e then lam else 1 := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      simp only [PairwiseMRF.edgePotential_mk, pottsMRF, isMonoEdge_mk]
  rw [Finset.prod_congr rfl hpot]
  simp only [pottsMRF, Finset.prod_const_one, one_mul, Finset.prod_ite, Finset.prod_const,
    mul_one]

/-- The Potts pairwise MRF with `lam = exp(-β)` represents `pottsModel G q` at inverse
temperature `β` (Section 2.5, Example 2). -/
theorem pottsMRF_representsGibbs [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) [NeZero q] (β : ℝ) :
    (pottsMRF G q (NNReal.mk (Real.exp (-β)) (Real.exp_pos _).le)).RepresentsGibbs
      (pottsModel G q) β := by
  refine ⟨1, zero_lt_one, fun σ ↦ ?_⟩
  rw [pottsMRF_configWeight, one_mul, GibbsModel.weight]
  simp only [pottsModel, Finset.mem_univ, ite_true, NNReal.coe_pow, NNReal.coe_mk,
    ← Real.exp_nat_mul]
  ring_nf

/-- At `lam = 0` (`β = ∞`), the Potts MRF is the uniform distribution on proper `q`-colorings. -/
theorem pottsMRF_zero_pmf [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ) (hne : (G.properColorings q).Nonempty) :
    ∃ hZ : 0 < (pottsMRF G q 0).partitionFunction,
      (pottsMRF G q 0).pmf hZ =
        Cslib.Probability.PMF.uniformOfFinset (G.properColorings q) hne := by
  have hwt : ∀ σ : V → Fin q,
      (pottsMRF G q 0).configWeight σ = if σ ∈ G.properColorings q then 1 else 0 := by
    intro σ
    rw [pottsMRF_configWeight]
    by_cases hmem : σ ∈ G.properColorings q
    · have h0 : pottsHamiltonian G σ = 0 :=
        (pottsHamiltonian_eq_zero_iff G σ).mpr ((SimpleGraph.mem_properColorings (G := G)).mp hmem)
      simp [hmem, h0]
    · have hne0 : pottsHamiltonian G σ ≠ 0 := fun h0 ↦
        hmem ((SimpleGraph.mem_properColorings (G := G)).mpr
          ((pottsHamiltonian_eq_zero_iff G σ).mp h0))
      simp [hmem, zero_pow hne0]
  have hZeq : (pottsMRF G q 0).partitionFunction = ((G.properColorings q).card : ℝ≥0) := by
    unfold PairwiseMRF.partitionFunction
    simp_rw [hwt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hZ : 0 < (pottsMRF G q 0).partitionFunction := by
    rw [hZeq]
    exact_mod_cast hne.card_pos
  refine ⟨hZ, ?_⟩
  ext σ
  rw [PairwiseMRF.pmf_apply, hwt σ, hZeq, Cslib.Probability.PMF.uniformOfFinset_apply]
  split_ifs <;> simp [div_eq_mul_inv]

end Potts

/-! ### The Hardcore Model -/

section Hardcore

variable {V : Type*}

/-- Convert a `{0, 1}`-labeling `V → Bool` to its indicator subset of vertices labeled `true`. -/
def boolToFinset [Fintype V] (σ : V → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ σ v = true

/-- Convert a subset of vertices `s : Finset V` to its `{0, 1}`-labeling `V → Bool`. -/
def finsetToBool [DecidableEq V] (s : Finset V) : V → Bool :=
  fun v ↦ decide (v ∈ s)

theorem mem_boolToFinset [Fintype V] {σ : V → Bool} {v : V} :
    v ∈ boolToFinset σ ↔ σ v = true := by
  simp [boolToFinset]

theorem boolToFinset_finsetToBool [Fintype V] [DecidableEq V] (s : Finset V) :
    boolToFinset (finsetToBool s) = s := by
  ext v
  simp [boolToFinset, finsetToBool]

theorem finsetToBool_boolToFinset [Fintype V] [DecidableEq V] (σ : V → Bool) :
    finsetToBool (boolToFinset σ) = σ := by
  funext v
  simp [boolToFinset, finsetToBool]

/-- Canonical equivalence between `{0, 1}`-labelings forming an independent set and `TauCeti`'s
independent-set subtype `{s : Finset V // G.IsIndepSet (s : Set V)}`. -/
def indepSetEquiv [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    {σ : V → Bool // G.IsIndepSet (boolToFinset σ : Set V)} ≃
      {s : Finset V // G.IsIndepSet (s : Set V)} where
  toFun σ := ⟨boolToFinset σ.1, σ.2⟩
  invFun s := ⟨finsetToBool s.1, by simpa [boolToFinset_finsetToBool] using s.2⟩
  left_inv σ := Subtype.ext (finsetToBool_boolToFinset σ.1)
  right_inv s := Subtype.ext (boolToFinset_finsetToBool s.1)

/-- The set of valid `{0, 1}`-labelings whose `true` vertices form an independent set of `G`. -/
def indepLabelings [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V → Bool) :=
  Finset.univ.filter fun σ ↦ ∀ u v, G.Adj u v → σ u = true → σ v ≠ true

theorem mem_indepLabelings_iff_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → Bool) :
    σ ∈ indepLabelings G ↔ ∀ u v, G.Adj u v → σ u = true → σ v ≠ true := by
  simp [indepLabelings]

theorem mem_indepLabelings_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → Bool) :
    σ ∈ indepLabelings G ↔ G.IsIndepSet (boolToFinset σ : Set V) := by
  rw [indepLabelings, Finset.mem_filter, SimpleGraph.isIndepSet_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h u hu v hv _ huv
    exact h u v huv (mem_boolToFinset.mp (Finset.mem_coe.mp hu))
      (mem_boolToFinset.mp (Finset.mem_coe.mp hv))
  · intro h u v huv hu hv
    exact h (Finset.mem_coe.mpr (mem_boolToFinset.mpr hu))
      (Finset.mem_coe.mpr (mem_boolToFinset.mpr hv)) (G.ne_of_adj huv) huv

theorem false_mem_indepLabelings [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (fun _ : V ↦ false) ∈ indepLabelings G := by
  simp [indepLabelings]

/-- The hardcore model on `G` as a `GibbsModel` with alphabet `Bool`, valid states equal to
independent sets, and Hamiltonian `H(σ) = |{v | σ(v) = true}|` (Section 2.2, Definition 4). -/
def hardcoreModel [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    GibbsModel V Bool where
  states := indepLabelings G
  states_nonempty := ⟨fun _ ↦ false, false_mem_indepLabelings G⟩
  hamiltonian σ := (boolToFinset σ).card
  maxEnergy := Fintype.card V
  hamiltonian_le _ _ := Finset.card_le_univ _

theorem hardcoreModel_states [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (hardcoreModel G).states = indepLabelings G := by
  rfl

theorem hardcoreModel_hamiltonian [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : V → Bool) :
    (hardcoreModel G).hamiltonian σ = (boolToFinset σ).card := by
  rfl

theorem hardcoreModel_maxEnergy [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (hardcoreModel G).maxEnergy = Fintype.card V := by
  rfl

theorem card_boolToFinset_eq_sum [Fintype V] (σ : V → Bool) :
    (boolToFinset σ).card = ∑ v : V, if σ v = true then 1 else 0 := by
  rw [boolToFinset, Finset.card_filter]

/-- The hardcore partition function in terms of fugacity `λ ≥ 0`, reusing
`SimpleGraph.hardCorePartition` from `TauCeti.Probability.Distributions.HardCore`. -/
noncomputable abbrev hardcorePartition [Fintype V] (G : SimpleGraph V) (lam : ℝ≥0) : ℝ≥0 :=
  G.hardCorePartition lam

private theorem sum_indepLabelings_eq_hardCorePartition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0) :
    ∑ σ ∈ indepLabelings G, lam ^ (boolToFinset σ).card = G.hardCorePartition lam := by
  rw [SimpleGraph.hardCorePartition_def]
  have hsum :
      ∑ σ ∈ indepLabelings G, lam ^ (boolToFinset σ).card =
        ∑ s : {s : Finset V // G.IsIndepSet (s : Set V)}, lam ^ s.1.card := by
    refine Finset.sum_nbij'
      (fun σ ↦ if h : σ ∈ indepLabelings G then
        ⟨boolToFinset σ, (mem_indepLabelings_iff G σ).mp h⟩
        else ⟨∅, by simp [SimpleGraph.isIndepSet_iff]⟩)
      (fun s ↦ finsetToBool s.1) ?_ ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro s _
      exact (mem_indepLabelings_iff G _).mpr (by simpa [boolToFinset_finsetToBool] using s.2)
    · intro σ hσ
      simp [hσ, finsetToBool_boolToFinset]
    · intro s _
      have hs : finsetToBool s.1 ∈ indepLabelings G :=
        (mem_indepLabelings_iff G _).mpr (by simpa [boolToFinset_finsetToBool] using s.2)
      apply Subtype.ext
      simp [hs, boolToFinset_finsetToBool]
    · intro σ hσ
      simp [hσ]
  rw [hsum]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext s
  simp

/-- Under the change of variable `β = -ln λ` (`λ > 0`), the Gibbs partition function of
`hardcoreModel G` coincides with `SimpleGraph.hardCorePartition G lam` (Section 2.2). -/
theorem hardcoreModel_partitionFunction_eq_hardCorePartition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ≥0} (hlam : 0 < lam) :
    (hardcoreModel G).partitionFunction (-Real.log (lam : ℝ)) = (G.hardCorePartition lam : ℝ) := by
  rw [GibbsModel.partitionFunction, ← sum_indepLabelings_eq_hardCorePartition G lam, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change Real.exp (-(-Real.log (lam : ℝ)) * ((boolToFinset σ).card : ℝ)) =
    ((lam ^ (boolToFinset σ).card : ℝ≥0) : ℝ)
  rw [neg_neg, mul_comm, Real.exp_nat_mul,
    Real.exp_log (show (0 : ℝ) < (lam : ℝ) by exact_mod_cast hlam), NNReal.coe_pow]

/-- Pushing the Gibbs PMF of `hardcoreModel G` at `β = -ln λ` (`λ > 0`) to `Finset V` matches
`SimpleGraph.hardCorePMF G lam` (Section 2.2). -/
theorem hardcoreModel_gibbsPMF_map_eq_hardCorePMF [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ≥0} (hlam : 0 < lam)
    (s : {t : Finset V // G.IsIndepSet (t : Set V)}) :
    (hardcoreModel G).gibbsPMF (-Real.log (lam : ℝ)) (finsetToBool s.1) =
      G.hardCorePMF lam s := by
  have hs : finsetToBool s.1 ∈ (hardcoreModel G).states :=
    (mem_indepLabelings_iff G _).mpr (by simpa [boolToFinset_finsetToBool] using s.2)
  rw [GibbsModel.gibbsPMF_apply_of_mem _ _ hs, SimpleGraph.hardCorePMF_apply,
    hardcoreModel_partitionFunction_eq_hardCorePartition G hlam]
  have hexp :
      Real.exp (-(-Real.log (lam : ℝ)) * ((hardcoreModel G).hamiltonian (finsetToBool s.1) : ℝ)) =
        ((lam ^ s.1.card : ℝ≥0) : ℝ) := by
    simp only [hardcoreModel, boolToFinset_finsetToBool, neg_neg, mul_comm, Real.exp_nat_mul,
      Real.exp_log (show (0 : ℝ) < (lam : ℝ) by exact_mod_cast hlam), NNReal.coe_pow]
  rw [hexp, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]

theorem hardcoreModel_partitionFunction_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (hardcoreModel G).partitionFunction 0 = (G.hardCorePartition 1 : ℝ) := by
  simpa using hardcoreModel_partitionFunction_eq_hardCorePartition G (lam := 1) zero_lt_one

theorem hardcoreModel_groundStates [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (hardcoreModel G).groundStates = {fun _ ↦ false} := by
  ext σ
  simp only [GibbsModel.groundStates, hardcoreModel, Finset.mem_filter, Finset.mem_singleton,
    Finset.card_eq_zero]
  constructor
  · rintro ⟨_, h0⟩
    funext v
    by_contra hv
    have hvt : σ v = true := by cases h : σ v <;> simp_all
    have hmem : v ∈ boolToFinset σ := mem_boolToFinset.mpr hvt
    rw [h0] at hmem
    exact Finset.notMem_empty v hmem
  · rintro rfl
    refine ⟨false_mem_indepLabelings G, ?_⟩
    ext v
    simp [boolToFinset]

theorem hardcoreModel_partitionFunctionInfty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (hardcoreModel G).partitionFunctionInfty = 1 := by
  rw [GibbsModel.partitionFunctionInfty, hardcoreModel_groundStates]
  simp

/-- The pairwise MRF for the hardcore model at fugacity `lam ≥ 0` (Section 2.5, Example 1):
`b_v(false) = 1`, `b_v(true) = lam`, and `A_e(true, true) = 0`, `1` otherwise. -/
def hardcoreMRF (G : SimpleGraph V) (lam : ℝ≥0) : PairwiseMRF V Bool G where
  vertexWeight _ x := if x then lam else 1
  edgeWeight _ _ x y := if x && y then 0 else 1
  edgeWeight_symm _ _ x y := by cases x <;> cases y <;> rfl

@[simp]
theorem hardcoreMRF_vertexWeight (G : SimpleGraph V) (lam : ℝ≥0) (v : V) (x : Bool) :
    (hardcoreMRF G lam).vertexWeight v x = if x then lam else 1 := by
  rfl

@[simp]
theorem hardcoreMRF_edgeWeight (G : SimpleGraph V) (lam : ℝ≥0) (u v : V) (x y : Bool) :
    (hardcoreMRF G lam).edgeWeight u v x y = if x && y then 0 else 1 := by
  rfl

theorem hardcoreMRF_configWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ≥0) (σ : V → Bool) :
    (hardcoreMRF G lam).configWeight σ =
      if σ ∈ indepLabelings G then lam ^ (boolToFinset σ).card else 0 := by
  unfold PairwiseMRF.configWeight
  have hv : ∏ v : V, (hardcoreMRF G lam).vertexWeight v (σ v) = lam ^ (boolToFinset σ).card := by
    simp only [hardcoreMRF, boolToFinset, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  rw [hv]
  by_cases hσ : σ ∈ indepLabelings G
  · rw [ite_eq_left hσ]
    have he : ∀ e ∈ G.edgeFinset, (hardcoreMRF G lam).edgePotential σ e = 1 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        change (if σ u && σ v then (0 : ℝ≥0) else 1) = 1
        have hadj : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
        have hnot : ¬(σ u = true ∧ σ v = true) := fun ⟨hu, hv⟩ ↦
          (Finset.mem_filter.mp hσ).2 u v hadj hu hv
        cases hu : σ u <;> cases hv : σ v <;> simp_all
    rw [Finset.prod_eq_one he, mul_one]
  · rw [ite_eq_right hσ]
    have hex : ∃ u v, G.Adj u v ∧ σ u = true ∧ σ v = true := by
      rw [indepLabelings, Finset.mem_filter] at hσ
      push Not at hσ
      exact hσ (Finset.mem_univ σ)
    rcases hex with ⟨u, v, huv, hu, hv⟩
    have hzero : ∏ e ∈ G.edgeFinset, (hardcoreMRF G lam).edgePotential σ e = 0 := by
      refine Finset.prod_eq_zero (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv)) ?_
      change (if σ u && σ v then (0 : ℝ≥0) else 1) = 0
      simp [hu, hv]
    rw [hzero, mul_zero]

theorem hardcoreMRF_partitionFunction_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ≥0) :
    (hardcoreMRF G lam).partitionFunction = G.hardCorePartition lam := by
  unfold PairwiseMRF.partitionFunction
  simp_rw [hardcoreMRF_configWeight]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact sum_indepLabelings_eq_hardCorePartition G lam

/-- The hardcore pairwise MRF with fugacity `lam > 0` represents `hardcoreModel G` at inverse
temperature `β = -ln lam` (Section 2.5, Example 1). -/
theorem hardcoreMRF_representsGibbs [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {lam : ℝ≥0} (hlam : 0 < lam) :
    (hardcoreMRF G lam).RepresentsGibbs (hardcoreModel G) (-Real.log (lam : ℝ)) := by
  refine ⟨1, zero_lt_one, fun σ ↦ ?_⟩
  rw [hardcoreMRF_configWeight, one_mul, GibbsModel.weight]
  change ((if σ ∈ indepLabelings G then lam ^ (boolToFinset σ).card else 0 : ℝ≥0) : ℝ) =
    if σ ∈ indepLabelings G then
      Real.exp (-(-Real.log (lam : ℝ)) * ((boolToFinset σ).card : ℝ))
    else 0
  split_ifs
  · rw [NNReal.coe_pow, neg_neg, mul_comm, Real.exp_nat_mul,
      Real.exp_log (by exact_mod_cast hlam)]
  · simp

end Hardcore

end Papers.arxiv_2508_13083
