module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Lai, Michael C. H. Choi,
   "Information-theoretic coordinate subset and partition selection of multivariate Markov
   chains via submodular optimization", arXiv:2503.23340, https://arxiv.org/abs/2503.23340, DOI:
   https://doi.org/10.1007/s10878-026-01417-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.Optimization.Combinatorial.DistortedGreedy
public import Papers.arxiv_2503_23340.OrthantMonotonize

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Distorted Greedy Maximization and Sensor Placement

This module formalizes the generalized distorted greedy algorithm on $k$-subpartitions for
maximizing differences $g(\mathbf{S}) - c(\mathbf{S})$ of a monotone $k$-submodular function $g$
and a nonnegative coordinate-modular cost $c$ subject to $\mathbf{S} \preceq \mathbf{V}$ and
$|\mathrm{supp}(\mathbf{S})| \le m$, proves the potential recurrence, step-gain lower bound, and
$(1 - e^{-1})$-approximation guarantees (including baseline-shifted zero-cost and coupled
positive-part / $\beta$-shifted orthant-monotonized corollaries and the $k = 1$ trajectory
bridge), and instantiates the framework on the multivariate sensor placement entropy problem under
standard Lean axioms. Coordinate-modular penalties $c(\mathbf{S}) = \sum_{j=1}^k \sum_{e \in S_j}
w_j(e)$ are parameterized by block-indexed weights `w : Fin k → E → ℝ` (`kModularCost w`,
specializing to block-independent weights via `kModularCost_const_coord`), and
`genDistortedGreedyStep` leaves $\mathbf{S}_{i+1} = \mathbf{S}_i$ when all candidates below
$\mathbf{V}$ are exhausted.

## Main declarations

- `kModularCost`, `genDistortedPotential`, `genDistortedRawGain`, `genDistortedGain`,
  `genDistortedCandidates`, `genDistortedChoice?`, `genDistortedBestGain`,
  `genDistortedGreedyStep`, `genDistortedGreedySeq`, `genDistortedGreedySet`,
  `genDistortedGreedySet_le`, `card_supp_genDistortedGreedySet_le`, `IsGenDistortedGreedyStep`:
  coordinate-modular costs, distorted potentials, candidate pairs, greedy transitions, and
  $m$-step trajectories on `KSubpartition k E`.
- `isGenDistortedGreedyStep_finOneOrderIso_symm`,
  `finOneOrderIso_genDistortedGreedyStep_eq_of_unique`,
  `finOneOrderIso_genDistortedGreedySeq_eq_of_unique`,
  `finOneOrderIso_genDistortedGreedySet_eq_of_unique`: $k = 1$ trajectory transport along
  `KSubpartition.finOneOrderIso`.
- `genDistortedPotential_succ_sub`, `le_genDistortedBestGain`,
  `genDistortedPotential_succ_sub_ge`: potential step identity and multi-coordinate exchange
  step-gain lower bound.
- `gen_distorted_greedy_bound_raw`, `gen_distorted_greedy_bound_poly`,
  `gen_distorted_greedy_bound`, `gen_distorted_greedy_bound_of_le`,
  `gen_distorted_greedy_bound_sup'`, `gen_distorted_greedy_bound_zero_cost_shifted_poly`,
  `gen_distorted_greedy_bound_zero_cost_shifted`,
  `posPartOrthantMonotonize_gen_distorted_greedy_bound`,
  `shiftedOrthantMonotonize_gen_distorted_greedy_bound`: polynomial and $(1 - e^{-1})$
  approximation guarantees for monotone $k$-submodular and orthant-submodular objectives.
- `sensorPlacementEntropy`, `sensorPlacementEntropy_def`, `sensorPlacementEntropy_bot`,
  `sensorPlacementEntropy_nonneg`, `monotone_sensorPlacementEntropy`,
  `isKSubmodular_sensorPlacementEntropy`, `sensorPlacement_gen_distorted_greedy_bound`:
  multivariate sensor placement joint Shannon entropy and its $(1 - e^{-1})$ guarantee.

## Source correspondence

Source file: `submodular_untracked.tex` (`arXiv:2503.23340`):

- `\label{alg:generalized_distorted_greedy}`: `kModularCost`, `kModularCost_const_coord`,
  `kModularCost_fin_one`, `genDistortedPotential`, `genDistortedRawGain`, `genDistortedGain`,
  `genDistortedCandidates`, `genDistortedChoice?`, `genDistortedBestGain`,
  `genDistortedGreedyStep`, `genDistortedGreedySeq`, `genDistortedGreedySet`,
  `genDistortedGreedySet_le`, `card_supp_genDistortedGreedySet_le`, `IsGenDistortedGreedyStep`,
  `isGenDistortedGreedyStep_finOneOrderIso_symm`,
  `finOneOrderIso_genDistortedGreedyStep_eq_of_unique`.
- `\label{lem:gen_dist_grdy_lem1}`: `IsGenDistortedGreedyStep.potential_sub`,
  `genDistortedPotential_step_sub`, `genDistortedPotential_succ_sub`.
- `\label{lem:gen_dist_grdy_lem2}`: `le_genDistortedBestGain_of_le`, `le_genDistortedBestGain`,
  `genDistortedPotential_succ_sub_ge`.
- `\label{thm:lb_gen_distgrdy}`: `gen_distorted_greedy_bound_raw`,
  `gen_distorted_greedy_bound_poly`, `gen_distorted_greedy_bound`,
  `gen_distorted_greedy_bound_of_le`, `gen_distorted_greedy_bound_sup'`,
  `gen_distorted_greedy_bound_zero_cost_shifted_poly`,
  `gen_distorted_greedy_bound_zero_cost_shifted`,
  `posPartOrthantMonotonize_gen_distorted_greedy_bound`,
  `shiftedOrthantMonotonize_gen_distorted_greedy_bound`.
- `\label{eg:sensor_placement}`: `sensorPlacementEntropy`, `sensorPlacementEntropy_def`,
  `sensorPlacementEntropy_bot`, `sensorPlacementEntropy_nonneg`,
  `monotone_sensorPlacementEntropy`, `isKSubmodular_sensorPlacementEntropy`,
  `sensorPlacement_gen_distorted_greedy_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_23340

open Optimization Finset MeasureTheory InformationTheory
open scoped BigOperators

/-! ### 1. Coordinate Modular Costs and Generalized Distorted Greedy Trajectories -/

section GenDistortedDefs
variable {k : ℕ} {E : Type*}

/-- Coordinate-indexed modular cost $c_w(\mathbf{S}) = \sum_{j=1}^k \sum_{e \in S_j} w_j(e)$ on
`KSubpartition k E`. -/
def kModularCost (w : Fin k → E → ℝ) (S : KSubpartition k E) : ℝ :=
  ∑ j : Fin k, ∑ e ∈ S.parts j, w j e
theorem kModularCost_def (w : Fin k → E → ℝ) (S : KSubpartition k E) :
    kModularCost w S = ∑ j : Fin k, ∑ e ∈ S.parts j, w j e := rfl
@[simp, grind =] theorem kModularCost_bot (w : Fin k → E → ℝ) :
    kModularCost w (⊥ : KSubpartition k E) = 0 := by simp [kModularCost]
@[simp, grind =] theorem kModularCost_zero (S : KSubpartition k E) :
    kModularCost (0 : Fin k → E → ℝ) S = 0 := by simp [kModularCost]

/-- Globally nonnegative coordinate weights yield a nonnegative `kModularCost`. -/
theorem kModularCost_nonneg {w : Fin k → E → ℝ} (hw : ∀ j e, 0 ≤ w j e)
    (S : KSubpartition k E) : 0 ≤ kModularCost w S :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun e _ ↦ hw j e

/-- Nonnegative coordinate weights on `V` make `kModularCost w` monotone below `V`. -/
theorem kModularCost_mono_of_nonneg_on {w : Fin k → E → ℝ} {S T V : KSubpartition k E}
    (hw : ∀ j, ∀ e ∈ V.parts j, 0 ≤ w j e) (hST : S ≤ T) (hTV : T ≤ V) :
    kModularCost w S ≤ kModularCost w T :=
  Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (hST j) fun e heT _ ↦
    hw j e (hTV j heT)

/-- Globally nonnegative coordinate weights make `kModularCost w` monotone with respect to `≤`. -/
theorem kModularCost_mono_of_nonneg {w : Fin k → E → ℝ} (hw : ∀ j e, 0 ≤ w j e)
    {S T : KSubpartition k E} (hST : S ≤ T) : kModularCost w S ≤ kModularCost w T :=
  kModularCost_mono_of_nonneg_on (fun j e _ ↦ hw j e) hST le_rfl

/-- Assigning a fresh element `e ∉ S.supp` to coordinate `j` adds `w j e` to `kModularCost w S`. -/
theorem kModularCost_assign_of_notMem_supp [DecidableEq E] (w : Fin k → E → ℝ)
    {S : KSubpartition k E} (j : Fin k) {e : E} (he : e ∉ S.supp) :
    kModularCost w (S.assign j e) = kModularCost w S + w j e := by
  have h := kMarginalGain_coordSum_of_notMem_supp w j he
  rw [kMarginalGain_def] at h; simp only [kModularCost_def] at *; linarith

/-- Coordinate-independent weights `fun _ e ↦ w₀ e` sum `w₀` over `S.supp`. -/
theorem kModularCost_const_coord [DecidableEq E] (w₀ : E → ℝ) (S : KSubpartition k E) :
    kModularCost (fun _ e ↦ w₀ e) S = ∑ e ∈ S.supp, w₀ e := by
  rw [kModularCost_def, KSubpartition.supp_def,
    Finset.sum_biUnion fun _ _ _ _ hij ↦ S.disjoint_parts_of_ne hij]

/-- At `k = 1`, `kModularCost w S` coincides with `modularCost (w 0) (finOneOrderIso S)`. -/
@[simp, grind =] theorem kModularCost_fin_one (w : Fin 1 → E → ℝ) (S : KSubpartition 1 E) :
    kModularCost w S = modularCost (w 0) (KSubpartition.finOneOrderIso S) := by
  rw [kModularCost_def, Fin.sum_univ_one, KSubpartition.finOneOrderIso_apply, modularCost_def]

/-- Generalized distorted potential
$\Phi_i(\mathbf{S}) = (1 - 1 / m)^{m - i} g(\mathbf{S}) - c_w(\mathbf{S})$. -/
noncomputable def genDistortedPotential (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ) (m i : ℕ)
    (S : KSubpartition k E) : ℝ :=
  (1 - 1 / (m : ℝ)) ^ (m - i) * g S - kModularCost w S
theorem genDistortedPotential_def (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ) (m i : ℕ)
    (S : KSubpartition k E) :
    genDistortedPotential g w m i S =
      (1 - 1 / (m : ℝ)) ^ (m - i) * g S - kModularCost w S := rfl
@[simp, grind =] theorem genDistortedPotential_zero (g : KSubpartition k E → ℝ)
    (w : Fin k → E → ℝ) (m : ℕ) (S : KSubpartition k E) :
    genDistortedPotential g w m 0 S = (1 - 1 / (m : ℝ)) ^ m * g S - kModularCost w S := by
  simp [genDistortedPotential]
@[simp, grind =] theorem genDistortedPotential_self (g : KSubpartition k E → ℝ)
    (w : Fin k → E → ℝ) (m : ℕ) (S : KSubpartition k E) :
    genDistortedPotential g w m m S = g S - kModularCost w S := by
  simp [genDistortedPotential]

variable [DecidableEq E]

/-- Raw distorted coordinate marginal gain
$\delta_i(\mathbf{S}, j, e) = (1 - 1 / m)^{m - (i + 1)} \Delta_{e,j} g(\mathbf{S}) - w_j(e)$. -/
noncomputable def genDistortedRawGain (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ) (m i : ℕ)
    (S : KSubpartition k E) (j : Fin k) (e : E) : ℝ :=
  (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * kMarginalGain g j e S - w j e
theorem genDistortedRawGain_def (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ) (m i : ℕ)
    (S : KSubpartition k E) (j : Fin k) (e : E) :
    genDistortedRawGain g w m i S j e =
      (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * kMarginalGain g j e S - w j e := rfl

/-- Truncated distorted coordinate marginal gain
$\Psi_i(\mathbf{S}, j, e) = \max(0, \delta_i(\mathbf{S}, j, e))$. -/
noncomputable def genDistortedGain (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ) (m i : ℕ)
    (S : KSubpartition k E) (j : Fin k) (e : E) : ℝ :=
  max 0 (genDistortedRawGain g w m i S j e)
theorem genDistortedGain_def (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ) (m i : ℕ)
    (S : KSubpartition k E) (j : Fin k) (e : E) :
    genDistortedGain g w m i S j e = max 0 (genDistortedRawGain g w m i S j e) := rfl

/-- `genDistortedGain` is always nonnegative. -/
theorem genDistortedGain_nonneg (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ) (m i : ℕ)
    (S : KSubpartition k E) (j : Fin k) (e : E) :
    0 ≤ genDistortedGain g w m i S j e := le_max_left _ _

/-- `genDistortedGain` dominates `genDistortedRawGain`. -/
theorem genDistortedRawGain_le_genDistortedGain (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (m i : ℕ) (S : KSubpartition k E) (j : Fin k) (e : E) :
    genDistortedRawGain g w m i S j e ≤ genDistortedGain g w m i S j e := le_max_right _ _

/-- Feasible candidate set
$\{(j, e) \in \mathrm{Fin}\,k \times E \mid e \in V_j \setminus S_j\}$. -/
def genDistortedCandidates (V S : KSubpartition k E) : Finset (Fin k × E) :=
  Finset.univ.biUnion fun j ↦ (V.parts j \ S.parts j).image (fun e ↦ (j, e))
theorem genDistortedCandidates_def (V S : KSubpartition k E) :
    genDistortedCandidates V S =
      Finset.univ.biUnion fun j ↦ (V.parts j \ S.parts j).image (fun e ↦ (j, e)) := rfl
@[simp, grind =] theorem mem_genDistortedCandidates_iff {V S : KSubpartition k E}
    {p : Fin k × E} :
    p ∈ genDistortedCandidates V S ↔ p.2 ∈ V.parts p.1 \ S.parts p.1 := by
  rcases p with ⟨j, e⟩; simp [genDistortedCandidates]
@[simp, grind =] theorem genDistortedCandidates_self (V : KSubpartition k E) :
    genDistortedCandidates V V = ∅ := by ext p; simp

/-- Selected maximizer `(j*, e*) ∈ genDistortedCandidates V S` when candidates exist, or `none`
when `genDistortedCandidates V S = ∅`. -/
noncomputable def genDistortedChoice? (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) (S : KSubpartition k E) : Option (Fin k × E) :=
  if hne : (genDistortedCandidates V S).Nonempty then
    some (Classical.choose
      (Finset.exists_max_image (genDistortedCandidates V S).attach
        (fun p ↦ genDistortedRawGain g w m i S p.1.1 p.1.2) hne.attach)).1
  else none
theorem genDistortedChoice?_def (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) (S : KSubpartition k E) :
    genDistortedChoice? g w V m i S =
      if hne : (genDistortedCandidates V S).Nonempty then
        some (Classical.choose
          (Finset.exists_max_image (genDistortedCandidates V S).attach
            (fun p ↦ genDistortedRawGain g w m i S p.1.1 p.1.2) hne.attach)).1
      else none := rfl

/-- When no candidates exist, `genDistortedChoice?` returns `none`. -/
theorem genDistortedChoice?_of_empty (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    {V S : KSubpartition k E} (m i : ℕ) (hemp : genDistortedCandidates V S = ∅) :
    genDistortedChoice? g w V m i S = none := by simp [genDistortedChoice?, hemp]

/-- Step optimal truncated gain $\Psi_i(\mathbf{S}, j^*, e^*)$ over `genDistortedCandidates V S`. -/
noncomputable def genDistortedBestGain (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) (S : KSubpartition k E) : ℝ :=
  if hne : (genDistortedCandidates V S).Nonempty then
    let p := (Classical.choose
      (Finset.exists_max_image (genDistortedCandidates V S).attach
        (fun q ↦ genDistortedRawGain g w m i S q.1.1 q.1.2) hne.attach)).1
    max 0 (genDistortedRawGain g w m i S p.1 p.2)
  else 0
theorem genDistortedBestGain_def (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) (S : KSubpartition k E) :
    genDistortedBestGain g w V m i S =
      if hne : (genDistortedCandidates V S).Nonempty then
        let p := (Classical.choose
          (Finset.exists_max_image (genDistortedCandidates V S).attach
            (fun q ↦ genDistortedRawGain g w m i S q.1.1 q.1.2) hne.attach)).1
        max 0 (genDistortedRawGain g w m i S p.1 p.2)
      else 0 := rfl

/-- Single iteration of the generalized distorted greedy algorithm maximizing
`genDistortedRawGain` over `genDistortedCandidates V S` and assigning `e*` to `j*` iff its raw
distorted gain is strictly positive. -/
noncomputable def genDistortedGreedyStep (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) (S : KSubpartition k E) : KSubpartition k E :=
  if hne : (genDistortedCandidates V S).Nonempty then
    let p := (Classical.choose
      (Finset.exists_max_image (genDistortedCandidates V S).attach
        (fun q ↦ genDistortedRawGain g w m i S q.1.1 q.1.2) hne.attach)).1
    if 0 < genDistortedRawGain g w m i S p.1 p.2 then S.assign p.1 p.2 else S
  else S
theorem genDistortedGreedyStep_def (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) (S : KSubpartition k E) :
    genDistortedGreedyStep g w V m i S =
      if hne : (genDistortedCandidates V S).Nonempty then
        let p := (Classical.choose
          (Finset.exists_max_image (genDistortedCandidates V S).attach
            (fun q ↦ genDistortedRawGain g w m i S q.1.1 q.1.2) hne.attach)).1
        if 0 < genDistortedRawGain g w m i S p.1 p.2 then S.assign p.1 p.2 else S
      else S := rfl

/-- When `genDistortedCandidates V S = ∅`, `genDistortedBestGain` evaluates to `0`. -/
theorem genDistortedBestGain_of_empty (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    {V S : KSubpartition k E} (m i : ℕ) (hemp : genDistortedCandidates V S = ∅) :
    genDistortedBestGain g w V m i S = 0 := by simp [genDistortedBestGain, hemp]

/-- When `genDistortedCandidates V S = ∅`, `genDistortedGreedyStep` leaves `S` unchanged. -/
theorem genDistortedGreedyStep_of_empty (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    {V S : KSubpartition k E} (m i : ℕ) (hemp : genDistortedCandidates V S = ∅) :
    genDistortedGreedyStep g w V m i S = S := by simp [genDistortedGreedyStep, hemp]

/-- Explicit characterization of the selected maximizer `(j*, e*) ∈ genDistortedCandidates V S`
when candidates exist, linking `genDistortedChoice?`, `genDistortedBestGain`, and
`genDistortedGreedyStep`. -/
theorem exists_mem_genDistortedCandidates_eq (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    {V S : KSubpartition k E} (m i : ℕ) (hne : (genDistortedCandidates V S).Nonempty) :
    ∃ p ∈ genDistortedCandidates V S,
      genDistortedChoice? g w V m i S = some p ∧
      (∀ q ∈ genDistortedCandidates V S,
        genDistortedRawGain g w m i S q.1 q.2 ≤ genDistortedRawGain g w m i S p.1 p.2) ∧
      genDistortedBestGain g w V m i S = genDistortedGain g w m i S p.1 p.2 ∧
      genDistortedGreedyStep g w V m i S =
        if 0 < genDistortedRawGain g w m i S p.1 p.2 then S.assign p.1 p.2 else S := by
  let hmax := Finset.exists_max_image (genDistortedCandidates V S).attach
    (fun q ↦ genDistortedRawGain g w m i S q.1.1 q.1.2) hne.attach
  let pSub := Classical.choose hmax
  refine ⟨pSub.1, pSub.2, by simp [genDistortedChoice?, hne, pSub],
    fun q hq ↦ (Classical.choose_spec hmax).2 ⟨q, hq⟩ (Finset.mem_attach _ _),
    by simp [genDistortedBestGain, genDistortedGain, hne, pSub],
    by simp [genDistortedGreedyStep, hne, pSub]⟩

/-- `genDistortedBestGain` is always nonnegative. -/
theorem genDistortedBestGain_nonneg (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) (S : KSubpartition k E) :
    0 ≤ genDistortedBestGain g w V m i S := by
  by_cases hne : (genDistortedCandidates V S).Nonempty
  · obtain ⟨p, _, _, _, hbest, _⟩ := exists_mem_genDistortedCandidates_eq g w m i hne
    rw [hbest]; exact genDistortedGain_nonneg g w m i S p.1 p.2
  · simp [genDistortedBestGain, hne]

/-- Every candidate `e ∈ V.parts j \ S.parts j` has raw distorted gain bounded above by
`genDistortedBestGain`. -/
theorem genDistortedRawGain_le_genDistortedBestGain (g : KSubpartition k E → ℝ)
    (w : Fin k → E → ℝ) {V S : KSubpartition k E} (m i : ℕ) {j : Fin k} {e : E}
    (he : e ∈ V.parts j \ S.parts j) :
    genDistortedRawGain g w m i S j e ≤ genDistortedBestGain g w V m i S := by
  have hmem : (j, e) ∈ genDistortedCandidates V S := mem_genDistortedCandidates_iff.mpr he
  obtain ⟨p, _, _, hmax, hbest, _⟩ := exists_mem_genDistortedCandidates_eq g w m i ⟨(j, e), hmem⟩
  exact hbest ▸ (hmax (j, e) hmem).trans (genDistortedRawGain_le_genDistortedGain g w m i S p.1 p.2)

/-- Every candidate `e ∈ V.parts j \ S.parts j` has truncated distorted gain bounded above by
`genDistortedBestGain`. -/
theorem genDistortedGain_le_genDistortedBestGain (g : KSubpartition k E → ℝ)
    (w : Fin k → E → ℝ) {V S : KSubpartition k E} (m i : ℕ) {j : Fin k} {e : E}
    (he : e ∈ V.parts j \ S.parts j) :
    genDistortedGain g w m i S j e ≤ genDistortedBestGain g w V m i S :=
  max_le (genDistortedBestGain_nonneg g w V m i S)
    (genDistortedRawGain_le_genDistortedBestGain g w m i he)

/-- When candidates exist, `genDistortedBestGain` equals the supremum of `genDistortedGain` over
`genDistortedCandidates V S`. -/
theorem genDistortedBestGain_eq_sup' (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    {V S : KSubpartition k E} (m i : ℕ) (hne : (genDistortedCandidates V S).Nonempty) :
    genDistortedBestGain g w V m i S =
      (genDistortedCandidates V S).sup' hne (fun p ↦ genDistortedGain g w m i S p.1 p.2) := by
  obtain ⟨p, hp, _, _, hbest, _⟩ := exists_mem_genDistortedCandidates_eq g w m i hne
  exact le_antisymm (hbest ▸ Finset.le_sup' (f := fun q ↦ genDistortedGain g w m i S q.1 q.2) hp)
    (Finset.sup'_le hne _ fun q hq ↦
      genDistortedGain_le_genDistortedBestGain g w m i (mem_genDistortedCandidates_iff.mp hq))

/-- From any `S ≤ V`, `genDistortedGreedyStep` is inflationary (`S ≤ S'`). -/
theorem le_genDistortedGreedyStep_of_le (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    {V S : KSubpartition k E} (m i : ℕ) (hSV : S ≤ V) :
    S ≤ genDistortedGreedyStep g w V m i S := by
  by_cases hne : (genDistortedCandidates V S).Nonempty
  · obtain ⟨p, hp, _, _, _, hstep⟩ := exists_mem_genDistortedCandidates_eq g w m i hne
    rw [hstep]; split_ifs
    · exact S.le_assign_of_notMem_supp p.1
        (KSubpartition.notMem_supp_of_le_of_mem_sdiff hSV (mem_genDistortedCandidates_iff.mp hp))
    · exact le_rfl
  · simp [genDistortedGreedyStep, hne]

/-- `genDistortedGreedyStep` preserves the upper bound `≤ V`. -/
theorem genDistortedGreedyStep_le_of_le (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    {V S : KSubpartition k E} (m i : ℕ) (hSV : S ≤ V) :
    genDistortedGreedyStep g w V m i S ≤ V := by
  by_cases hne : (genDistortedCandidates V S).Nonempty
  · obtain ⟨p, hp, _, _, _, hstep⟩ := exists_mem_genDistortedCandidates_eq g w m i hne
    rw [hstep]; split_ifs
    · exact S.assign_le_of_le_of_mem hSV
        (Finset.sdiff_subset (mem_genDistortedCandidates_iff.mp hp))
    · exact hSV
  · simp [genDistortedGreedyStep, hne, hSV]

/-- Each step of `genDistortedGreedyStep` increases support cardinality by at most `1`. -/
theorem card_supp_genDistortedGreedyStep_le (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) (S : KSubpartition k E) :
    (genDistortedGreedyStep g w V m i S).supp.card ≤ S.supp.card + 1 := by
  by_cases hne : (genDistortedCandidates V S).Nonempty
  · obtain ⟨p, _, _, _, _, hstep⟩ := exists_mem_genDistortedCandidates_eq g w m i hne
    rw [hstep]; split_ifs <;> [exact KSubpartition.supp_assign S p.1 p.2 ▸
      Finset.card_insert_le p.2 S.supp; omega]
  · simp [genDistortedGreedyStep, hne]

/-- Trajectory `(S_i)_{i ∈ ℕ}` of the generalized distorted greedy algorithm starting from `⊥`. -/
noncomputable def genDistortedGreedySeq (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m : ℕ) : ℕ → KSubpartition k E
  | 0 => ⊥
  | i + 1 => genDistortedGreedyStep g w V m i (genDistortedGreedySeq g w V m i)
@[simp, grind =] theorem genDistortedGreedySeq_zero (g : KSubpartition k E → ℝ)
    (w : Fin k → E → ℝ) (V : KSubpartition k E) (m : ℕ) :
    genDistortedGreedySeq g w V m 0 = ⊥ := rfl
@[simp, grind =] theorem genDistortedGreedySeq_succ (g : KSubpartition k E → ℝ)
    (w : Fin k → E → ℝ) (V : KSubpartition k E) (m i : ℕ) :
    genDistortedGreedySeq g w V m (i + 1) =
      genDistortedGreedyStep g w V m i (genDistortedGreedySeq g w V m i) := rfl

/-- Final `m`-step output $\mathbf{S}_m$ of the generalized distorted greedy algorithm. -/
noncomputable def genDistortedGreedySet (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m : ℕ) : KSubpartition k E :=
  genDistortedGreedySeq g w V m m
theorem genDistortedGreedySet_def (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m : ℕ) :
    genDistortedGreedySet g w V m = genDistortedGreedySeq g w V m m := rfl
@[simp, grind =] theorem genDistortedGreedySet_zero (g : KSubpartition k E → ℝ)
    (w : Fin k → E → ℝ) (V : KSubpartition k E) :
    genDistortedGreedySet g w V 0 = ⊥ := rfl

/-- Every iterate `genDistortedGreedySeq g w V m i` satisfies `S_i ≤ V`. -/
theorem genDistortedGreedySeq_le (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) : genDistortedGreedySeq g w V m i ≤ V := by
  induction i with
  | zero => exact bot_le
  | succ i ih => exact genDistortedGreedyStep_le_of_le g w m i ih

/-- The trajectory `i ↦ genDistortedGreedySeq g w V m i` is monotone in `i`. -/
theorem genDistortedGreedySeq_mono (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m : ℕ) : Monotone (genDistortedGreedySeq g w V m) :=
  monotone_nat_of_le_succ fun i ↦
    le_genDistortedGreedyStep_of_le g w m i (genDistortedGreedySeq_le g w V m i)

/-- Every iterate `genDistortedGreedySeq g w V m i` has support cardinality at most `i`. -/
theorem card_supp_genDistortedGreedySeq_le (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) : (genDistortedGreedySeq g w V m i).supp.card ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    exact (card_supp_genDistortedGreedyStep_le g w V m i _).trans (Nat.add_le_add_right ih 1)

/-- The output `genDistortedGreedySet g w V m` satisfies `S_m ≤ V`. -/
theorem genDistortedGreedySet_le (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m : ℕ) : genDistortedGreedySet g w V m ≤ V :=
  genDistortedGreedySeq_le g w V m m

/-- The output `genDistortedGreedySet g w V m` has support cardinality at most `m`. -/
theorem card_supp_genDistortedGreedySet_le (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m : ℕ) : (genDistortedGreedySet g w V m).supp.card ≤ m :=
  card_supp_genDistortedGreedySeq_le g w V m m

/-- Congruence of `genDistortedGreedyStep` when objectives agree below `V` and weights agree on
coordinates of `V`. -/
theorem genDistortedGreedyStep_congr_of_le {g₁ g₂ : KSubpartition k E → ℝ}
    {w₁ w₂ : Fin k → E → ℝ} {V S : KSubpartition k E}
    (hg : ∀ ⦃T : KSubpartition k E⦄, T ≤ V → g₁ T = g₂ T)
    (hw : ∀ (j : Fin k) ⦃e : E⦄, e ∈ V.parts j → w₁ j e = w₂ j e)
    (m i : ℕ) (hSV : S ≤ V) :
    genDistortedGreedyStep g₁ w₁ V m i S = genDistortedGreedyStep g₂ w₂ V m i S := by
  have hfun : ∀ q : {p // p ∈ genDistortedCandidates V S},
      genDistortedRawGain g₁ w₁ m i S q.1.1 q.1.2 =
        genDistortedRawGain g₂ w₂ m i S q.1.1 q.1.2 := fun ⟨⟨j, e⟩, hp⟩ ↦ by
    have heV : e ∈ V.parts j := Finset.sdiff_subset (mem_genDistortedCandidates_iff.mp hp)
    simp only [genDistortedRawGain_def, kMarginalGain_def,
      hg (S.assign_le_of_le_of_mem hSV heV), hg hSV, hw j heV]
  by_cases hne : (genDistortedCandidates V S).Nonempty
  · simp only [genDistortedGreedyStep_def, hne, ↓reduceDIte]
    have hchoose : (Classical.choose (Finset.exists_max_image (genDistortedCandidates V S).attach
          (fun q ↦ genDistortedRawGain g₁ w₁ m i S q.1.1 q.1.2) hne.attach)) =
        (Classical.choose (Finset.exists_max_image (genDistortedCandidates V S).attach
          (fun q ↦ genDistortedRawGain g₂ w₂ m i S q.1.1 q.1.2) hne.attach)) := by
      congr 1; funext x; simp only [hfun]
    let q₂ := Classical.choose (Finset.exists_max_image (genDistortedCandidates V S).attach
      (fun q ↦ genDistortedRawGain g₂ w₂ m i S q.1.1 q.1.2) hne.attach)
    rw [hchoose]
    change (if 0 < genDistortedRawGain g₁ w₁ m i S q₂.1.1 q₂.1.2 then _ else _) = _
    rw [hfun q₂]
  · simp [genDistortedGreedyStep_def, hne]

/-- Congruence of `genDistortedGreedySeq` when objectives and weights agree on `V`. -/
theorem genDistortedGreedySeq_congr_of_le {g₁ g₂ : KSubpartition k E → ℝ}
    {w₁ w₂ : Fin k → E → ℝ} {V : KSubpartition k E}
    (hg : ∀ ⦃T : KSubpartition k E⦄, T ≤ V → g₁ T = g₂ T)
    (hw : ∀ (j : Fin k) ⦃e : E⦄, e ∈ V.parts j → w₁ j e = w₂ j e) (m i : ℕ) :
    genDistortedGreedySeq g₁ w₁ V m i = genDistortedGreedySeq g₂ w₂ V m i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [genDistortedGreedySeq_succ, genDistortedGreedySeq_succ, ih]
    exact genDistortedGreedyStep_congr_of_le hg hw m i (genDistortedGreedySeq_le g₂ w₂ V m i)

/-- Congruence of `genDistortedGreedySet` when objectives and weights agree on `V`. -/
theorem genDistortedGreedySet_congr_of_le {g₁ g₂ : KSubpartition k E → ℝ}
    {w₁ w₂ : Fin k → E → ℝ} {V : KSubpartition k E}
    (hg : ∀ ⦃T : KSubpartition k E⦄, T ≤ V → g₁ T = g₂ T)
    (hw : ∀ (j : Fin k) ⦃e : E⦄, e ∈ V.parts j → w₁ j e = w₂ j e) (m : ℕ) :
    genDistortedGreedySet g₁ w₁ V m = genDistortedGreedySet g₂ w₂ V m :=
  genDistortedGreedySeq_congr_of_le hg hw m m

private lemma monotone_and_isKSubmodular_inf_of_le {g : KSubpartition k E → ℝ}
    {V : KSubpartition k E}
    (hmono : ∀ ⦃A B : KSubpartition k E⦄, A ≤ B → B ≤ V → g A ≤ g B)
    (hsub : ∀ ⦃A B : KSubpartition k E⦄, A ≤ V → B ≤ V →
      g (A ⊓ B) + g (A.sqcup B) ≤ g A + g B) :
    Monotone (fun S ↦ g (S ⊓ V)) ∧ IsKSubmodular (fun S ↦ g (S ⊓ V)) := by
  refine ⟨fun A B hAB ↦ hmono (inf_le_inf_right V hAB) inf_le_right, fun X Y ↦ ?_⟩
  have hinf : (X ⊓ Y) ⊓ V = (X ⊓ V) ⊓ (Y ⊓ V) := by
    ext j e; simp only [KSubpartition.inf_parts, Finset.mem_inter]; tauto
  have hjoin_le : (X.sqcup Y) ⊓ V ≤ (X ⊓ V).sqcup (Y ⊓ V) := fun j e he ↦ by
    rw [KSubpartition.sqcup_parts_of_le inf_le_right inf_le_right j, Finset.mem_union]
    rw [KSubpartition.inf_parts, Finset.mem_inter, KSubpartition.mem_sqcup_parts_iff] at he
    exact he.1.1.imp (fun hX ↦ Finset.mem_inter.mpr ⟨hX, he.2⟩)
      (fun hY ↦ Finset.mem_inter.mpr ⟨hY, he.2⟩)
  have hle_join : g ((X.sqcup Y) ⊓ V) ≤ g ((X ⊓ V).sqcup (Y ⊓ V)) :=
    hmono hjoin_le (KSubpartition.sqcup_le_of_le inf_le_right inf_le_right)
  have hsub_V := hsub (inf_le_right : X ⊓ V ≤ V) (inf_le_right : Y ⊓ V ≤ V)
  dsimp only; rw [hinf]; linarith

/-- Relational generalized distorted greedy transition predicate capturing any tie-breaking choice
among maximizers of `genDistortedRawGain` on `genDistortedCandidates V S`. -/
def IsGenDistortedGreedyStep (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) (S S' : KSubpartition k E) : Prop :=
  (S' = S ∧ genDistortedBestGain g w V m i S = 0) ∨
    ∃ (j : Fin k) (e : E), e ∈ V.parts j \ S.parts j ∧
      0 < genDistortedRawGain g w m i S j e ∧
      genDistortedBestGain g w V m i S = genDistortedRawGain g w m i S j e ∧
      S' = S.assign j e
theorem isGenDistortedGreedyStep_def (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) (m i : ℕ) (S S' : KSubpartition k E) :
    IsGenDistortedGreedyStep g w V m i S S' =
      ((S' = S ∧ genDistortedBestGain g w V m i S = 0) ∨
        ∃ (j : Fin k) (e : E), e ∈ V.parts j \ S.parts j ∧
          0 < genDistortedRawGain g w m i S j e ∧
          genDistortedBestGain g w V m i S = genDistortedRawGain g w m i S j e ∧
          S' = S.assign j e) := rfl
@[simp, grind =] theorem isGenDistortedGreedyStep_iff {g : KSubpartition k E → ℝ}
    {w : Fin k → E → ℝ} {V : KSubpartition k E} {m i : ℕ} {S S' : KSubpartition k E} :
    IsGenDistortedGreedyStep g w V m i S S' ↔
      (S' = S ∧ genDistortedBestGain g w V m i S = 0) ∨
        ∃ (j : Fin k) (e : E), e ∈ V.parts j \ S.parts j ∧
          0 < genDistortedRawGain g w m i S j e ∧
          genDistortedBestGain g w V m i S = genDistortedRawGain g w m i S j e ∧
          S' = S.assign j e := Iff.rfl

/-- `genDistortedGreedyStep` satisfies `IsGenDistortedGreedyStep`. -/
theorem isGenDistortedGreedyStep_genDistortedGreedyStep (g : KSubpartition k E → ℝ)
    (w : Fin k → E → ℝ) (V : KSubpartition k E) (m i : ℕ) (S : KSubpartition k E) :
    IsGenDistortedGreedyStep g w V m i S (genDistortedGreedyStep g w V m i S) := by
  by_cases hne : (genDistortedCandidates V S).Nonempty
  · obtain ⟨p, hp, _, _, hbest, hstep⟩ := exists_mem_genDistortedCandidates_eq g w m i hne
    rw [hstep]
    by_cases hpos : 0 < genDistortedRawGain g w m i S p.1 p.2
    · simp only [hpos, ↓reduceIte, isGenDistortedGreedyStep_iff, hbest, genDistortedGain_def,
        max_eq_right hpos.le]
      exact Or.inr ⟨p.1, p.2, mem_genDistortedCandidates_iff.mp hp, hpos, rfl, rfl⟩
    · simp only [hpos, ↓reduceIte]
      exact isGenDistortedGreedyStep_iff.mpr (Or.inl ⟨rfl,
        by rw [hbest, genDistortedGain_def, max_eq_left (not_lt.mp hpos)]⟩)
  · rw [isGenDistortedGreedyStep_iff]
    exact Or.inl ⟨by simp [genDistortedGreedyStep, hne], by simp [genDistortedBestGain, hne]⟩

/-- Any transition satisfying `IsGenDistortedGreedyStep` preserves `≤ V`. -/
theorem IsGenDistortedGreedyStep.le_of_le {g : KSubpartition k E → ℝ} {w : Fin k → E → ℝ}
    {V S S' : KSubpartition k E} {m i : ℕ}
    (hstep : IsGenDistortedGreedyStep g w V m i S S') (hSV : S ≤ V) : S' ≤ V := by
  rcases hstep with ⟨rfl, _⟩ | ⟨j, e, he, _, _, rfl⟩
  · exact hSV
  · exact S.assign_le_of_le_of_mem hSV (Finset.sdiff_subset he)

end GenDistortedDefs

/-! ### 2. Exact $k = 1$ Trajectory Transport Along `KSubpartition.finOneOrderIso` -/

section FinOneBridge
variable {E : Type*} [DecidableEq E]

private lemma genDistortedRawGain_finOneOrderIso_symm (g : Finset E → ℝ) (w₀ : E → ℝ) (m i : ℕ)
    (S : Finset E) (j : Fin 1) (e : E) :
    genDistortedRawGain (g ∘ KSubpartition.finOneOrderIso) (fun _ ↦ w₀) m i
        (KSubpartition.finOneOrderIso.symm S) j e =
      distortedRawGain g w₀ m i S e := by
  rw [Subsingleton.elim j 0, genDistortedRawGain_def, kMarginalGain_comp_finOneOrderIso,
    distortedRawGain_def]

private lemma genDistortedBestGain_finOneOrderIso_symm (g : Finset E → ℝ) (w₀ : E → ℝ)
    (U : Finset E) (m i : ℕ) (S : Finset E) :
    genDistortedBestGain (g ∘ KSubpartition.finOneOrderIso) (fun _ ↦ w₀)
        (KSubpartition.finOneOrderIso.symm U) m i (KSubpartition.finOneOrderIso.symm S) =
      distortedBestGain g w₀ U m i S := by
  set V₁ := KSubpartition.finOneOrderIso.symm U
  set S₁ := KSubpartition.finOneOrderIso.symm S
  by_cases hne : (U \ S).Nonempty
  · have ⟨e₀, he₀⟩ := hne
    have hneC : (genDistortedCandidates V₁ S₁).Nonempty :=
      ⟨(0, e₀), mem_genDistortedCandidates_iff.mpr (by simpa [V₁, S₁] using he₀)⟩
    obtain ⟨e, he, hmaxE, hbestE, _⟩ := exists_mem_sdiff_distortedGreedyStep g w₀ m i hne
    obtain ⟨p, hp, _, hmaxP, hbestP, _⟩ :=
      exists_mem_genDistortedCandidates_eq (g ∘ KSubpartition.finOneOrderIso) (fun _ ↦ w₀) m i hneC
    rw [hbestP, genDistortedGain_def, genDistortedRawGain_finOneOrderIso_symm, hbestE]
    have hpU : p.2 ∈ U \ S := by simpa [V₁, S₁] using mem_genDistortedCandidates_iff.mp hp
    have hle1 : distortedRawGain g w₀ m i S p.2 ≤ distortedRawGain g w₀ m i S e := hmaxE p.2 hpU
    have hle2 : distortedRawGain g w₀ m i S e ≤ distortedRawGain g w₀ m i S p.2 := by
      have hm := hmaxP (0, e) (mem_genDistortedCandidates_iff.mpr (by simpa [V₁, S₁] using he))
      rwa [genDistortedRawGain_finOneOrderIso_symm, genDistortedRawGain_finOneOrderIso_symm] at hm
    rw [le_antisymm hle1 hle2]
  · have hempC : genDistortedCandidates V₁ S₁ = ∅ := by
      ext ⟨j, e⟩; rw [Subsingleton.elim j 0, mem_genDistortedCandidates_iff]
      simp only [Finset.notMem_empty, iff_false]; exact fun h ↦ hne ⟨e, by simpa [V₁, S₁] using h⟩
    rw [genDistortedBestGain_of_empty _ _ m i hempC, distortedBestGain_def]; simp [hne]

/-- Transporting `distortedGreedyStep` along `KSubpartition.finOneOrderIso.symm` yields a valid
`IsGenDistortedGreedyStep` for `g ∘ KSubpartition.finOneOrderIso` at $k = 1$. -/
theorem isGenDistortedGreedyStep_finOneOrderIso_symm (g : Finset E → ℝ) (w₀ : E → ℝ)
    (U : Finset E) (m i : ℕ) (S : Finset E) :
    IsGenDistortedGreedyStep (g ∘ KSubpartition.finOneOrderIso) (fun _ ↦ w₀)
      (KSubpartition.finOneOrderIso.symm U) m i
      (KSubpartition.finOneOrderIso.symm S)
      (KSubpartition.finOneOrderIso.symm (distortedGreedyStep g w₀ U m i S)) := by
  by_cases hne : (U \ S).Nonempty
  · obtain ⟨e, he, _, hbest, hstep⟩ := exists_mem_sdiff_distortedGreedyStep g w₀ m i hne
    rw [hstep]
    by_cases hpos : 0 < distortedRawGain g w₀ m i S e
    · simp only [hpos, ↓reduceIte, isGenDistortedGreedyStep_iff]
      refine Or.inr ⟨0, e, by simpa using he, ?_, ?_,
        (KSubpartition.finOneOrderIso_symm_assign S 0 e).symm⟩
      · rwa [genDistortedRawGain_finOneOrderIso_symm]
      · rw [genDistortedBestGain_finOneOrderIso_symm, hbest, max_eq_right hpos.le,
          genDistortedRawGain_finOneOrderIso_symm]
    · simp only [hpos, ↓reduceIte]
      exact isGenDistortedGreedyStep_iff.mpr (Or.inl ⟨rfl, by
        rw [genDistortedBestGain_finOneOrderIso_symm, hbest, max_eq_left (not_lt.mp hpos)]⟩)
  · rw [isGenDistortedGreedyStep_iff]
    refine Or.inl ⟨by rw [distortedGreedyStep_def]; simp [hne], ?_⟩
    rw [genDistortedBestGain_finOneOrderIso_symm, distortedBestGain_def]; simp [hne]

/-- When positive maximizers of `distortedRawGain` on `U \ S` are unique (or no positive gain
exists), `KSubpartition.finOneOrderIso` maps `genDistortedGreedyStep` directly onto
`distortedGreedyStep`. -/
theorem finOneOrderIso_genDistortedGreedyStep_eq_of_unique (g : Finset E → ℝ) (w₀ : E → ℝ)
    (U : Finset E) (m i : ℕ) (S : Finset E)
    (huniq : ∀ e₁ ∈ U \ S, ∀ e₂ ∈ U \ S,
      0 < distortedRawGain g w₀ m i S e₁ →
      distortedRawGain g w₀ m i S e₁ = distortedRawGain g w₀ m i S e₂ → e₁ = e₂) :
    KSubpartition.finOneOrderIso
        (genDistortedGreedyStep (g ∘ KSubpartition.finOneOrderIso) (fun _ ↦ w₀)
          (KSubpartition.finOneOrderIso.symm U) m i (KSubpartition.finOneOrderIso.symm S)) =
      distortedGreedyStep g w₀ U m i S := by
  have h1 := isGenDistortedGreedyStep_genDistortedGreedyStep
    (g ∘ KSubpartition.finOneOrderIso) (fun _ ↦ w₀)
    (KSubpartition.finOneOrderIso.symm U) m i (KSubpartition.finOneOrderIso.symm S)
  have h2 := isGenDistortedGreedyStep_finOneOrderIso_symm g w₀ U m i S
  rcases h1 with ⟨heq1, hbest0⟩ | ⟨j₁, e₁, he₁, hpos₁, hbest₁, heq1⟩
  · rcases h2 with ⟨heq2, _⟩ | ⟨_, _, _, _, hbest₂, _⟩
    · rw [heq1, OrderIso.apply_symm_apply]
      exact KSubpartition.finOneOrderIso.symm.injective heq2.symm
    · linarith [hbest0.symm.trans hbest₂]
  · rcases h2 with ⟨_, hbest0⟩ | ⟨j₂, e₂, he₂, _, hbest₂, heq2⟩
    · linarith [hbest0.symm.trans hbest₁]
    · rw [Subsingleton.elim j₁ 0] at he₁ hpos₁ hbest₁ heq1
      rw [Subsingleton.elim j₂ 0] at he₂ hbest₂ heq2
      rw [genDistortedRawGain_finOneOrderIso_symm] at hpos₁ hbest₁ hbest₂
      have he12 : e₁ = e₂ := huniq e₁ (by simpa using he₁) (e₂ := e₂) (by simpa using he₂)
        hpos₁ (hbest₁.symm.trans hbest₂)
      subst he12
      rw [heq1, KSubpartition.finOneOrderIso_symm_assign, OrderIso.apply_symm_apply]
      exact KSubpartition.finOneOrderIso.symm.injective
        (heq2.trans (KSubpartition.finOneOrderIso_symm_assign S 0 e₁)).symm

/-- Trajectory-level $k = 1$ equality under unique positive maximizers at each step `< r`. -/
theorem finOneOrderIso_genDistortedGreedySeq_eq_of_unique (g : Finset E → ℝ) (w₀ : E → ℝ)
    (U : Finset E) (m r : ℕ)
    (huniq : ∀ i < r, let S := distortedGreedySeq g w₀ U m i
      ∀ e₁ ∈ U \ S, ∀ e₂ ∈ U \ S,
        0 < distortedRawGain g w₀ m i S e₁ →
        distortedRawGain g w₀ m i S e₁ = distortedRawGain g w₀ m i S e₂ → e₁ = e₂) :
    KSubpartition.finOneOrderIso
        (genDistortedGreedySeq (g ∘ KSubpartition.finOneOrderIso) (fun _ ↦ w₀)
          (KSubpartition.finOneOrderIso.symm U) m r) =
      distortedGreedySeq g w₀ U m r := by
  induction r with
  | zero => simp
  | succ i ih =>
    have hprev := ih fun j hj ↦ huniq j (Nat.lt_succ_of_lt hj)
    have hsymm : genDistortedGreedySeq (g ∘ KSubpartition.finOneOrderIso) (fun _ ↦ w₀)
          (KSubpartition.finOneOrderIso.symm U) m i =
        KSubpartition.finOneOrderIso.symm (distortedGreedySeq g w₀ U m i) :=
      KSubpartition.finOneOrderIso.injective (hprev.trans (OrderIso.apply_symm_apply _ _).symm)
    rw [genDistortedGreedySeq_succ, hsymm, distortedGreedySeq_succ]
    exact finOneOrderIso_genDistortedGreedyStep_eq_of_unique g w₀ U m i _
      (huniq i (Nat.lt_succ_self i))

/-- Output-level $k = 1$ equality under unique positive maximizers across all `m` steps. -/
theorem finOneOrderIso_genDistortedGreedySet_eq_of_unique (g : Finset E → ℝ) (w₀ : E → ℝ)
    (U : Finset E) (m : ℕ)
    (huniq : ∀ i < m, let S := distortedGreedySeq g w₀ U m i
      ∀ e₁ ∈ U \ S, ∀ e₂ ∈ U \ S,
        0 < distortedRawGain g w₀ m i S e₁ →
        distortedRawGain g w₀ m i S e₁ = distortedRawGain g w₀ m i S e₂ → e₁ = e₂) :
    KSubpartition.finOneOrderIso
        (genDistortedGreedySet (g ∘ KSubpartition.finOneOrderIso) (fun _ ↦ w₀)
          (KSubpartition.finOneOrderIso.symm U) m) =
      distortedGreedySet g w₀ U m := by
  rw [genDistortedGreedySet_def, distortedGreedySet_def]
  exact finOneOrderIso_genDistortedGreedySeq_eq_of_unique g w₀ U m m huniq

end FinOneBridge

/-! ### 3. Potential Step Identity, Step-Gain Lower Bound, and $(1 - e^{-1})$ Guarantees -/

section GenDistortedBounds
variable {k : ℕ} {E : Type*} [DecidableEq E]

/-- Potential step identity for any transition satisfying `IsGenDistortedGreedyStep`. -/
theorem IsGenDistortedGreedyStep.potential_sub {g : KSubpartition k E → ℝ} {w : Fin k → E → ℝ}
    {V S S' : KSubpartition k E} {m i : ℕ}
    (hstep : IsGenDistortedGreedyStep g w V m i S S') (hi : i < m) (hSV : S ≤ V) :
    genDistortedPotential g w m (i + 1) S' - genDistortedPotential g w m i S =
      genDistortedBestGain g w V m i S +
        1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g S := by
  have hpow : (1 - 1 / (m : ℝ)) ^ (m - i) =
      (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (1 - 1 / (m : ℝ)) := by
    rw [show m - i = (m - (i + 1)) + 1 by omega, pow_succ]
  have halg : genDistortedPotential g w m (i + 1) S' - genDistortedPotential g w m i S =
      ((1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (g S' - g S) -
        (kModularCost w S' - kModularCost w S)) +
        1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g S := by
    simp only [genDistortedPotential_def, hpow]; ring
  rw [halg]
  rcases hstep with ⟨rfl, hbest⟩ | ⟨j, e, he, _, hbest, rfl⟩
  · rw [hbest]; ring
  · have heS : e ∉ S.supp := KSubpartition.notMem_supp_of_le_of_mem_sdiff hSV he
    rw [hbest, kModularCost_assign_of_notMem_supp w j heS, genDistortedRawGain_def,
      kMarginalGain_def]
    ring

/-- Single-step potential identity from an arbitrary feasible state `S ≤ V` at iteration `i < m`. -/
theorem genDistortedPotential_step_sub (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    {V S : KSubpartition k E} {m i : ℕ} (hi : i < m) (hSV : S ≤ V) :
    genDistortedPotential g w m (i + 1) (genDistortedGreedyStep g w V m i S) -
        genDistortedPotential g w m i S =
      genDistortedBestGain g w V m i S +
        1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g S :=
  (isGenDistortedGreedyStep_genDistortedGreedyStep g w V m i S).potential_sub hi hSV

/-- Potential step identity along the generalized distorted greedy trajectory `(S_i)`: for every
`i < m`, $\Phi_{i+1}(\mathbf{S}_{i+1}) - \Phi_i(\mathbf{S}_i) = \Psi_i(\mathbf{S}_i, j^*, e^*) +
\frac{1}{m}(1 - \frac{1}{m})^{m - (i + 1)} g(\mathbf{S}_i)$. -/
theorem genDistortedPotential_succ_sub (g : KSubpartition k E → ℝ) (w : Fin k → E → ℝ)
    (V : KSubpartition k E) {m i : ℕ} (hi : i < m) :
    genDistortedPotential g w m (i + 1) (genDistortedGreedySeq g w V m (i + 1)) -
        genDistortedPotential g w m i (genDistortedGreedySeq g w V m i) =
      genDistortedBestGain g w V m i (genDistortedGreedySeq g w V m i) +
        1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) *
          g (genDistortedGreedySeq g w V m i) :=
  genDistortedPotential_step_sub g w hi (genDistortedGreedySeq_le g w V m i)

/-- Step-gain lower bound from any feasible state `S ≤ V` against any feasible `OPT ≤ V` with
`OPT.supp.card ≤ m` at step `i < m`. -/
theorem le_genDistortedBestGain_of_le {g : KSubpartition k E → ℝ} (hg : IsKSubmodular g)
    (hmono : Monotone g) {w : Fin k → E → ℝ} {V S OPT : KSubpartition k E}
    (hw : ∀ j, ∀ e ∈ V.parts j, 0 ≤ w j e) {m i : ℕ} (hi : i < m) (hSV : S ≤ V)
    (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    1 / (m : ℝ) *
        ((1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (g OPT - g S) - kModularCost w OPT) ≤
      genDistortedBestGain g w V m i S := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hbase_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hm1
  have hpow_nn : 0 ≤ (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) := pow_nonneg hbase_nn _
  let U : Fin k → Finset E := fun j ↦ (V.parts j \ S.parts j) ∩ OPT.parts j
  have hU_sub : ∀ j, U j ⊆ OPT.parts j := fun _ ↦ Finset.inter_subset_right
  have hU_card : ∑ j : Fin k, (U j).card ≤ m :=
    (Finset.sum_le_sum fun j _ ↦ Finset.card_le_card (hU_sub j)).trans
      (OPT.card_supp.symm.trans_le hcard)
  have hsum_le_best :
      ∑ j : Fin k, ∑ e ∈ U j, genDistortedRawGain g w m i S j e ≤
        (m : ℝ) * genDistortedBestGain g w V m i S := by
    calc
      ∑ j : Fin k, ∑ e ∈ U j, genDistortedRawGain g w m i S j e
        ≤ ∑ j : Fin k, ∑ _e ∈ U j, genDistortedBestGain g w V m i S :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun e heU ↦
            genDistortedRawGain_le_genDistortedBestGain g w m i (Finset.inter_subset_left heU)
      _ = ((∑ j : Fin k, (U j).card : ℕ) : ℝ) * genDistortedBestGain g w V m i S := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
      _ ≤ (m : ℝ) * genDistortedBestGain g w V m i S :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hU_card)
            (genDistortedBestGain_nonneg g w V m i S)
  have hsum_expand :
      ∑ j : Fin k, ∑ e ∈ U j, genDistortedRawGain g w m i S j e =
        (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (∑ j : Fin k, ∑ e ∈ U j, kMarginalGain g j e S) -
          ∑ j : Fin k, ∑ e ∈ U j, w j e := by
    simp only [genDistortedRawGain_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hexch : (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (g OPT - g S) ≤
      (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (∑ j : Fin k, ∑ e ∈ U j, kMarginalGain g j e S) :=
    mul_le_mul_of_nonneg_left (hg.sub_le_sum_kMarginalGain_of_le hmono hSV hOPTV) hpow_nn
  have hw_le : ∑ j : Fin k, ∑ e ∈ U j, w j e ≤ kModularCost w OPT := by
    rw [kModularCost_def]
    exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (hU_sub j)
      fun e heOPT _ ↦ hw j e (hOPTV j heOPT)
  have hm_mul : (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (g OPT - g S) - kModularCost w OPT ≤
      (m : ℝ) * genDistortedBestGain g w V m i S := by linarith
  calc
    1 / (m : ℝ) * ((1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * (g OPT - g S) - kModularCost w OPT)
      ≤ 1 / (m : ℝ) * ((m : ℝ) * genDistortedBestGain g w V m i S) :=
        mul_le_mul_of_nonneg_left hm_mul (by positivity)
    _ = genDistortedBestGain g w V m i S := by field_simp [hm_pos.ne']

/-- Step-gain lower bound along the generalized distorted greedy trajectory `(S_i)`: for monotone
$k$-submodular `g`, nonnegative modular weights `w`, `i < m`, and feasible `OPT ≤ V` with
`OPT.supp.card ≤ m`, $\Psi_i(\mathbf{S}_i, j^*, e^*) \ge \frac{1}{m}((1 - \frac{1}{m})^{m - (i+1)}
(g(\mathbf{OPT}) - g(\mathbf{S}_i)) - c_w(\mathbf{OPT}))$. -/
theorem le_genDistortedBestGain {g : KSubpartition k E → ℝ} (hg : IsKSubmodular g)
    (hmono : Monotone g) {w : Fin k → E → ℝ} (hw : ∀ j e, 0 ≤ w j e)
    {V OPT : KSubpartition k E} {m i : ℕ} (hi : i < m) (hOPTV : OPT ≤ V)
    (hcard : OPT.supp.card ≤ m) :
    1 / (m : ℝ) *
        ((1 - 1 / (m : ℝ)) ^ (m - (i + 1)) *
          (g OPT - g (genDistortedGreedySeq g w V m i)) - kModularCost w OPT) ≤
      genDistortedBestGain g w V m i (genDistortedGreedySeq g w V m i) :=
  le_genDistortedBestGain_of_le hg hmono (fun j e _ ↦ hw j e) hi
    (genDistortedGreedySeq_le g w V m i) hOPTV hcard

/-- Potential increment lower bound combining the step identity and step-gain bound at `i < m`. -/
theorem genDistortedPotential_succ_sub_ge {g : KSubpartition k E → ℝ} (hg : IsKSubmodular g)
    (hmono : Monotone g) {w : Fin k → E → ℝ} {V OPT : KSubpartition k E}
    (hw : ∀ j, ∀ e ∈ V.parts j, 0 ≤ w j e) {m i : ℕ} (hi : i < m) (hOPTV : OPT ≤ V)
    (hcard : OPT.supp.card ≤ m) :
    1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g OPT -
        1 / (m : ℝ) * kModularCost w OPT ≤
      genDistortedPotential g w m (i + 1) (genDistortedGreedySeq g w V m (i + 1)) -
        genDistortedPotential g w m i (genDistortedGreedySeq g w V m i) := by
  linarith [genDistortedPotential_succ_sub g w V hi,
    le_genDistortedBestGain_of_le hg hmono hw hi (genDistortedGreedySeq_le g w V m i) hOPTV hcard]

private lemma sum_distorted_weights (m : ℕ) :
    ∑ i ∈ Finset.range m, 1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) =
      1 - (1 - 1 / (m : ℝ)) ^ m := by
  have hrefl : ∑ i ∈ Finset.range m, (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) =
      ∑ i ∈ Finset.range m, (1 - 1 / (m : ℝ)) ^ i := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [show m - (i + 1) = m - 1 - i by omega]]
    exact Finset.sum_range_reflect (fun r ↦ (1 - 1 / (m : ℝ)) ^ r) m
  rw [← Finset.mul_sum, hrefl]
  linarith [geom_sum_mul (1 - 1 / (m : ℝ)) m]

private lemma gen_distorted_greedy_bound_raw_of_seq {g : KSubpartition k E → ℝ}
    (hg : IsKSubmodular g) (hmono : Monotone g) {w : Fin k → E → ℝ} {V OPT : KSubpartition k E}
    (hw : ∀ j, ∀ e ∈ V.parts j, 0 ≤ w j e) {m : ℕ} (hm : 1 ≤ m) {seq : ℕ → KSubpartition k E}
    (h0 : seq 0 = ⊥) (hstep : ∀ i < m, IsGenDistortedGreedyStep g w V m i (seq i) (seq (i + 1)))
    (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - kModularCost w OPT ≤
      g (seq m) - kModularCost w (seq m) - (1 - 1 / (m : ℝ)) ^ m * g ⊥ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hleV : ∀ i ≤ m, seq i ≤ V := fun i ↦ by
    induction i with
    | zero => intro _; rw [h0]; exact bot_le
    | succ i ih => intro hi; exact (hstep i (Nat.lt_of_succ_le hi)).le_of_le (ih (by omega))
  have htel : ∑ i ∈ Finset.range m,
      (genDistortedPotential g w m (i + 1) (seq (i + 1)) -
        genDistortedPotential g w m i (seq i)) =
      g (seq m) - kModularCost w (seq m) - (1 - 1 / (m : ℝ)) ^ m * g ⊥ := by
    rw [Finset.sum_range_sub (fun i ↦ genDistortedPotential g w m i (seq i)) m, h0]; simp
  have hsum_lb : ∑ i ∈ Finset.range m,
      (1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g OPT -
        1 / (m : ℝ) * kModularCost w OPT) ≤
      ∑ i ∈ Finset.range m,
        (genDistortedPotential g w m (i + 1) (seq (i + 1)) -
          genDistortedPotential g w m i (seq i)) :=
    Finset.sum_le_sum fun i hi ↦ by
      have him := Finset.mem_range.mp hi
      linarith [(hstep i him).potential_sub him (hleV i him.le),
        le_genDistortedBestGain_of_le hg hmono hw him (hleV i him.le) hOPTV hcard]
  have hlhs : ∑ i ∈ Finset.range m,
      (1 / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ (m - (i + 1)) * g OPT -
        1 / (m : ℝ) * kModularCost w OPT) =
      (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - kModularCost w OPT := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_distorted_weights m,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hm_ne]
  linarith

/-- Sign-free raw generalized distorted greedy lower bound (`1 ≤ m`, no sign assumption on `g ⊥`):
$(1 - (1 - 1 / m)^m) g(\mathbf{OPT}) - c_w(\mathbf{OPT}) \le g(\mathbf{S}_m) - c_w(\mathbf{S}_m) -
(1 - 1 / m)^m g(\emptyset)$. -/
theorem gen_distorted_greedy_bound_raw {g : KSubpartition k E → ℝ} (hg : IsKSubmodular g)
    (hmono : Monotone g) {w : Fin k → E → ℝ} {V OPT : KSubpartition k E}
    (hw : ∀ j, ∀ e ∈ V.parts j, 0 ≤ w j e) {m : ℕ} (hm : 1 ≤ m) (hOPTV : OPT ≤ V)
    (hcard : OPT.supp.card ≤ m) :
    (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - kModularCost w OPT ≤
      g (genDistortedGreedySet g w V m) - kModularCost w (genDistortedGreedySet g w V m) -
        (1 - 1 / (m : ℝ)) ^ m * g ⊥ :=
  gen_distorted_greedy_bound_raw_of_seq hg hmono hw hm (seq := genDistortedGreedySeq g w V m) rfl
    (fun i _ ↦ isGenDistortedGreedyStep_genDistortedGreedyStep g w V m i _) hOPTV hcard

/-- Polynomial generalized distorted greedy lower bound (`1 ≤ m`, `0 ≤ g ⊥`):
$(1 - (1 - 1 / m)^m) g(\mathbf{OPT}) - c_w(\mathbf{OPT}) \le g(\mathbf{S}_m) -
c_w(\mathbf{S}_m)$. -/
theorem gen_distorted_greedy_bound_poly {g : KSubpartition k E → ℝ} (hg : IsKSubmodular g)
    (hmono : Monotone g) (hg0 : 0 ≤ g ⊥) {w : Fin k → E → ℝ} (hw : ∀ j e, 0 ≤ w j e)
    {V OPT : KSubpartition k E} {m : ℕ} (hm : 1 ≤ m) (hOPTV : OPT ≤ V)
    (hcard : OPT.supp.card ≤ m) :
    (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT - kModularCost w OPT ≤
      g (genDistortedGreedySet g w V m) - kModularCost w (genDistortedGreedySet g w V m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hbase_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hm
  have hbot_nn : 0 ≤ (1 - 1 / (m : ℝ)) ^ m * g ⊥ := mul_nonneg (pow_nonneg hbase_nn m) hg0
  linarith [gen_distorted_greedy_bound_raw hg hmono (fun j e _ ↦ hw j e) hm hOPTV hcard]

/-- Constrained generalized distorted greedy $(1 - e^{-1})$ guarantee on `{S | S ≤ V}` for all
`m : ℕ`. -/
theorem gen_distorted_greedy_bound_of_le {g : KSubpartition k E → ℝ} {V OPT : KSubpartition k E}
    (hmono : ∀ ⦃A B : KSubpartition k E⦄, A ≤ B → B ≤ V → g A ≤ g B)
    (hsub : ∀ ⦃A B : KSubpartition k E⦄, A ≤ V → B ≤ V →
      g (A ⊓ B) + g (A.sqcup B) ≤ g A + g B)
    (hg0 : 0 ≤ g ⊥) {w : Fin k → E → ℝ} (hw : ∀ j, ∀ e ∈ V.parts j, 0 ≤ w j e)
    (m : ℕ) (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤
      g (genDistortedGreedySet g w V m) - kModularCost w (genDistortedGreedySet g w V m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hOPT_bot : OPT = ⊥ :=
      (KSubpartition.eq_of_le_of_card_supp_le bot_le (by simpa using hcard)).symm
    subst hOPT_bot; simp only [genDistortedGreedySet_zero, kModularCost_bot, sub_zero]
    nlinarith [Real.exp_pos (-1)]
  · obtain ⟨hmonoC, hsubC⟩ := monotone_and_isKSubmodular_inf_of_le hmono hsub
    have hcongr : genDistortedGreedySet (fun S ↦ g (S ⊓ V)) w V m =
        genDistortedGreedySet g w V m :=
      genDistortedGreedySet_congr_of_le (fun _ hTV ↦ congrArg g (inf_of_le_left hTV))
        (fun _ _ _ ↦ rfl) m
    have hraw := gen_distorted_greedy_bound_raw hsubC hmonoC hw hm hOPTV hcard
    rw [hcongr, inf_of_le_left hOPTV, inf_of_le_left (genDistortedGreedySet_le g w V m),
      inf_of_le_left (bot_le : (⊥ : KSubpartition k E) ≤ V)] at hraw
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hbase_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hm
    have hbot_nn : 0 ≤ (1 - 1 / (m : ℝ)) ^ m * g ⊥ := mul_nonneg (pow_nonneg hbase_nn m) hg0
    have hOPT_nn : 0 ≤ g OPT := hg0.trans (hmono bot_le hOPTV)
    have hexp : (1 - 1 / (m : ℝ)) ^ m ≤ Real.exp (-1) :=
      Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hm)
    have hmul : (1 - Real.exp (-1)) * g OPT ≤ (1 - (1 - 1 / (m : ℝ)) ^ m) * g OPT :=
      mul_le_mul_of_nonneg_right (by linarith) hOPT_nn
    linarith

/-- Generalized distorted greedy $(1 - e^{-1})$ guarantee (valid for every `m : ℕ`): for monotone
$k$-submodular `g` with `0 ≤ g ⊥` and nonnegative modular weights `w`,
$(1 - e^{-1}) g(\mathbf{OPT}) - c_w(\mathbf{OPT}) \le g(\mathbf{S}_m) - c_w(\mathbf{S}_m)$ for
all `OPT ≤ V` with `OPT.supp.card ≤ m`. -/
theorem gen_distorted_greedy_bound {g : KSubpartition k E → ℝ} (hg : IsKSubmodular g)
    (hmono : Monotone g) (hg0 : 0 ≤ g ⊥) {w : Fin k → E → ℝ} (hw : ∀ j e, 0 ≤ w j e)
    {V OPT : KSubpartition k E} (m : ℕ) (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤
      g (genDistortedGreedySet g w V m) - kModularCost w (genDistortedGreedySet g w V m) :=
  gen_distorted_greedy_bound_of_le (fun _ _ hAB _ ↦ hmono hAB) (fun _ _ _ _ ↦ hg.apply _ _)
    hg0 (fun j e _ ↦ hw j e) m hOPTV hcard

/-- Supremum form of `gen_distorted_greedy_bound` over `{S ∈ V.belowFinset | S.supp.card ≤ m}`. -/
theorem gen_distorted_greedy_bound_sup' {g : KSubpartition k E → ℝ} (hg : IsKSubmodular g)
    (hmono : Monotone g) (hg0 : 0 ≤ g ⊥) {w : Fin k → E → ℝ} (hw : ∀ j e, 0 ≤ w j e)
    (V : KSubpartition k E) (m : ℕ) :
    let feas := V.belowFinset.filter (fun S ↦ S.supp.card ≤ m)
    have hne : feas.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨by simp [bot_le], by simp⟩⟩
    feas.sup' hne (fun OPT ↦ (1 - Real.exp (-1)) * g OPT - kModularCost w OPT) ≤
      g (genDistortedGreedySet g w V m) - kModularCost w (genDistortedGreedySet g w V m) := by
  intro feas hne; refine Finset.sup'_le hne _ fun OPT hOPT ↦ ?_
  rcases Finset.mem_filter.mp hOPT with ⟨hbelow, hcard⟩
  exact gen_distorted_greedy_bound hg hmono hg0 hw m (KSubpartition.mem_belowFinset_iff.mp hbelow)
    hcard

/-- Baseline-shifted polynomial zero-cost bound (`w = 0`, `1 ≤ m`, no sign assumption on `g ⊥`):
$(1 - (1 - 1 / m)^m) (g(\mathbf{OPT}) - g(\emptyset)) \le g(\mathbf{S}_m) - g(\emptyset)$. -/
theorem gen_distorted_greedy_bound_zero_cost_shifted_poly {g : KSubpartition k E → ℝ}
    (hg : IsKSubmodular g) (hmono : Monotone g) {V OPT : KSubpartition k E} {m : ℕ} (hm : 1 ≤ m)
    (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    (1 - (1 - 1 / (m : ℝ)) ^ m) * (g OPT - g ⊥) ≤
      g (genDistortedGreedySet g 0 V m) - g ⊥ := by
  have hraw := gen_distorted_greedy_bound_raw hg hmono
    (w := 0) (fun _ _ _ ↦ le_rfl) hm hOPTV hcard
  simp only [kModularCost_zero, sub_zero] at hraw; linarith

/-- Baseline-shifted $(1 - e^{-1})$ zero-cost bound (`w = 0`, all `m : ℕ`, no sign assumption on
`g ⊥`): $(1 - e^{-1})(g(\mathbf{OPT}) - g(\emptyset)) \le g(\mathbf{S}_m) - g(\emptyset)$. -/
theorem gen_distorted_greedy_bound_zero_cost_shifted {g : KSubpartition k E → ℝ}
    (hg : IsKSubmodular g) (hmono : Monotone g) {V OPT : KSubpartition k E} (m : ℕ)
    (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    (1 - Real.exp (-1)) * (g OPT - g ⊥) ≤
      g (genDistortedGreedySet g 0 V m) - g ⊥ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hOPT_bot : OPT = ⊥ :=
      (KSubpartition.eq_of_le_of_card_supp_le bot_le (by simpa using hcard)).symm
    subst hOPT_bot; simp
  · have hpoly := gen_distorted_greedy_bound_zero_cost_shifted_poly hg hmono hm hOPTV hcard
    have hexp : (1 - 1 / (m : ℝ)) ^ m ≤ Real.exp (-1) :=
      Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hm)
    exact (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (hmono bot_le))).trans hpoly

/-- Clamping `posPartOrthantMonotonize f V` to `S ⊓ V` leaves `genDistortedGreedySet` unchanged. -/
theorem genDistortedGreedySet_posPartOrthantMonotonize_inf_eq (f : KSubpartition k E → ℝ)
    (V : KSubpartition k E) (m : ℕ) :
    genDistortedGreedySet (fun S ↦ posPartOrthantMonotonize f V (S ⊓ V))
        (posPartOrthantWeight f V) V m =
      genDistortedGreedySet (posPartOrthantMonotonize f V) (posPartOrthantWeight f V) V m :=
  genDistortedGreedySet_congr_of_le
    (fun _ hTV ↦ posPartOrthantMonotonize_inf_eq_of_le f hTV) (fun _ _ _ ↦ rfl) m

/-- Positive-part orthant-monotonized generalized distorted greedy $(1 - e^{-1})$ guarantee: for
any orthant-submodular `f : KSubpartition k E → ℝ` with `0 ≤ f ⊥`, running `genDistortedGreedySet`
on `g = posPartOrthantMonotonize f V` and `w = posPartOrthantWeight f V` outputs `S_m ≤ V` with
`S_m.supp.card ≤ m` and $(1 - e^{-1}) g(\mathbf{OPT}) - c_w(\mathbf{OPT}) \le f(\mathbf{S}_m)$
for every `OPT ≤ V` with `OPT.supp.card ≤ m`. -/
theorem posPartOrthantMonotonize_gen_distorted_greedy_bound {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) (hf0 : 0 ≤ f ⊥) {V OPT : KSubpartition k E} (m : ℕ)
    (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    let g := posPartOrthantMonotonize f V
    let w := posPartOrthantWeight f V
    let S_m := genDistortedGreedySet g w V m
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤ f S_m := by
  intro g w S_m
  refine ⟨genDistortedGreedySet_le g w V m, card_supp_genDistortedGreedySet_le g w V m, ?_⟩
  have hbound := gen_distorted_greedy_bound_of_le
    (fun _ _ hAB hBV ↦ monotoneOn_posPartOrthantMonotonize hf hAB hBV)
    (fun _ _ hAV hBV ↦ posPartOrthantMonotonize_inf_add_sqcup_le hf hAV hBV)
    (by simpa [g] using hf0) (fun j e _ ↦ posPartOrthantWeight_nonneg f V j e) m hOPTV hcard
  have hrec : g S_m - kModularCost w S_m = f S_m := by
    simpa only [g, w, kModularCost_def] using posPartOrthantMonotonize_sub_sum_eq f V S_m
  rwa [hrec] at hbound

/-- Clamping `shiftedOrthantMonotonize f V β` to `S ⊓ V` leaves `genDistortedGreedySet`
unchanged. -/
theorem genDistortedGreedySet_shiftedOrthantMonotonize_inf_eq (f : KSubpartition k E → ℝ)
    (V : KSubpartition k E) (β : ℝ) (m : ℕ) :
    genDistortedGreedySet (fun S ↦ shiftedOrthantMonotonize f V β (S ⊓ V))
        (shiftedOrthantWeight f V β) V m =
      genDistortedGreedySet (shiftedOrthantMonotonize f V β) (shiftedOrthantWeight f V β) V m :=
  genDistortedGreedySet_congr_of_le
    (fun _ hTV ↦ shiftedOrthantMonotonize_inf_eq_of_le f β hTV) (fun _ _ _ ↦ rfl) m

/-- Per-element $\beta$-shifted orthant-monotonized generalized distorted greedy $(1 - e^{-1})$
guarantee: for any orthant-submodular `f : KSubpartition k E → ℝ` with `0 ≤ f ⊥` and shift
`β ≤ 0` satisfying `∀ j, ∀ e ∈ V.parts j, β ≤ f (V.eraseAt j e) - f V`, running
`genDistortedGreedySet` on `g = shiftedOrthantMonotonize f V β` and
`w = shiftedOrthantWeight f V β` outputs `S_m ≤ V` with `S_m.supp.card ≤ m` and
$(1 - e^{-1}) g(\mathbf{OPT}) - c_w(\mathbf{OPT}) \le f(\mathbf{S}_m)$ for every `OPT ≤ V` with
`OPT.supp.card ≤ m`. -/
theorem shiftedOrthantMonotonize_gen_distorted_greedy_bound {f : KSubpartition k E → ℝ}
    (hf : IsOrthantSubmodular f) (hf0 : 0 ≤ f ⊥) {V OPT : KSubpartition k E} {β : ℝ}
    (hβ0 : β ≤ 0) (hβ : ∀ j, ∀ e ∈ V.parts j, β ≤ f (V.eraseAt j e) - f V) (m : ℕ)
    (hOPTV : OPT ≤ V) (hcard : OPT.supp.card ≤ m) :
    let g := shiftedOrthantMonotonize f V β
    let w := shiftedOrthantWeight f V β
    let S_m := genDistortedGreedySet g w V m
    S_m ≤ V ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) * g OPT - kModularCost w OPT ≤ f S_m := by
  intro g w S_m
  refine ⟨genDistortedGreedySet_le g w V m, card_supp_genDistortedGreedySet_le g w V m, ?_⟩
  have hbound := gen_distorted_greedy_bound_of_le
    (fun _ _ hAB hBV ↦ monotoneOn_shiftedOrthantMonotonize hf hβ0 hAB hBV)
    (fun _ _ hAV hBV ↦ shiftedOrthantMonotonize_inf_add_sqcup_le hf hβ0 hAV hBV)
    (by simpa [g] using hf0) (fun _ _ he ↦ shiftedOrthantWeight_nonneg hβ he) m hOPTV hcard
  have hrec : g S_m - kModularCost w S_m = f S_m := by
    simpa only [g, w, kModularCost_def] using shiftedOrthantMonotonize_sub_sum_eq f V β S_m
  rwa [hrec] at hbound

end GenDistortedBounds

/-! ### 4. Multivariate Sensor Placement Entropy and Generalized Distorted Greedy Guarantee -/

section SensorPlacement
variable {V : Type*} [DecidableEq V] {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {α : V × Fin k → Type*} [∀ p, Fintype (α p)] [∀ p, MeasurableSpace (α p)]

/-- Joint Shannon entropy $f(\mathbf{S}) = H(\{X_e^j : j \in \llbracket k \rrbracket,\,
e \in S_j\})$ of a $k$-subpartition sensor placement $\mathbf{S}$ over locations $V$. -/
noncomputable def sensorPlacementEntropy (Xobs : ∀ p : V × Fin k, Ω → α p) (μ : Measure Ω)
    (S : KSubpartition k V) : ℝ :=
  subsetEntropyRVReal Xobs μ S.indexedGraph

/-- Definitional formula for `sensorPlacementEntropy`. -/
theorem sensorPlacementEntropy_def (Xobs : ∀ p : V × Fin k, Ω → α p) (μ : Measure Ω)
    (S : KSubpartition k V) :
    sensorPlacementEntropy Xobs μ S = subsetEntropyRVReal Xobs μ S.indexedGraph := rfl

/-- The empty sensor placement has zero joint entropy. -/
@[simp, grind =] theorem sensorPlacementEntropy_bot (Xobs : ∀ p : V × Fin k, Ω → α p)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    sensorPlacementEntropy Xobs μ ⊥ = 0 := by
  rw [sensorPlacementEntropy_def, KSubpartition.indexedGraph_bot, subsetEntropyRVReal_empty]

/-- Joint Shannon entropy of any sensor placement is nonnegative. -/
theorem sensorPlacementEntropy_nonneg [∀ p, MeasurableSingletonClass (α p)]
    (Xobs : ∀ p : V × Fin k, Ω → α p) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : ∀ p, Measurable (Xobs p)) (S : KSubpartition k V) :
    0 ≤ sensorPlacementEntropy Xobs μ S := by
  rw [sensorPlacementEntropy_def]
  exact (isPolymatroidRank_subsetEntropyRVReal fun p ↦ (hX p).aemeasurable).nonneg S.indexedGraph

/-- Sensor placement joint Shannon entropy is monotonically non-decreasing in the
$k$-subpartition. -/
theorem monotone_sensorPlacementEntropy [∀ p, MeasurableSingletonClass (α p)]
    (Xobs : ∀ p : V × Fin k, Ω → α p) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : ∀ p, Measurable (Xobs p)) :
    Monotone (sensorPlacementEntropy Xobs μ) := by
  have hpoly := isPolymatroidRank_subsetEntropyRVReal (U := Xobs) (P := μ)
    fun p ↦ (hX p).aemeasurable
  exact (isKSubmodular_comp_indexedGraph hpoly.mono
    ((TauCeti.isSubmodular_def _).mpr hpoly.submodular)).1

/-- Sensor placement joint Shannon entropy is $k$-submodular on `KSubpartition k V`. -/
theorem isKSubmodular_sensorPlacementEntropy [∀ p, MeasurableSingletonClass (α p)]
    (Xobs : ∀ p : V × Fin k, Ω → α p) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : ∀ p, Measurable (Xobs p)) :
    IsKSubmodular (sensorPlacementEntropy Xobs μ) := by
  have hpoly := isPolymatroidRank_subsetEntropyRVReal (U := Xobs) (P := μ)
    fun p ↦ (hX p).aemeasurable
  exact (isKSubmodular_comp_indexedGraph hpoly.mono
    ((TauCeti.isSubmodular_def _).mpr hpoly.submodular)).2

/-- Generalized distorted greedy $(1 - e^{-1})$ guarantee for sensor placement: for any upper
bound `B : KSubpartition k V`, cardinality budget `m : ℕ`, and feasible `OPT ≤ B` with
`OPT.supp.card ≤ m`, running `genDistortedGreedySet` with zero cost outputs `S_m ≤ B` with
`S_m.supp.card ≤ m` and $(1 - e^{-1}) f(\mathbf{OPT}) \le f(\mathbf{S}_m)$. -/
theorem sensorPlacement_gen_distorted_greedy_bound [∀ p, MeasurableSingletonClass (α p)]
    (Xobs : ∀ p : V × Fin k, Ω → α p) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : ∀ p, Measurable (Xobs p)) {B OPT : KSubpartition k V} (m : ℕ)
    (hOPTB : OPT ≤ B) (hcard : OPT.supp.card ≤ m) :
    let S_m := genDistortedGreedySet (sensorPlacementEntropy Xobs μ) 0 B m
    S_m ≤ B ∧ S_m.supp.card ≤ m ∧
      (1 - Real.exp (-1)) * sensorPlacementEntropy Xobs μ OPT ≤
        sensorPlacementEntropy Xobs μ S_m := by
  intro S_m
  have hk := isKSubmodular_sensorPlacementEntropy Xobs μ hX
  have hm := monotone_sensorPlacementEntropy Xobs μ hX
  have h0 : 0 ≤ sensorPlacementEntropy Xobs μ ⊥ := by rw [sensorPlacementEntropy_bot]
  have hbound := gen_distorted_greedy_bound hk hm h0 (w := 0) (fun _ _ ↦ le_rfl) m hOPTB hcard
  simp only [kModularCost_zero, sub_zero] at hbound
  exact ⟨genDistortedGreedySet_le _ 0 B m, card_supp_genDistortedGreedySet_le _ 0 B m, hbound⟩

end SensorPlacement

end Papers.arxiv_2503_23340
