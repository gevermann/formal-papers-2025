module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Robertson, Sanmi Koyejo, "Let's
   Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes", arXiv:2508.05469 (v4),
   https://arxiv.org/abs/2508.05469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Papers.arxiv_2508_05469.EmpiricalType
public import Papers.arxiv_2508_05469.TvdAndChannels
public import Papers.arxiv_2508_05469.TypeBasedTests

/-!
# Information Elicitation Games, Overseer Optimality, and Weak DSIC

This module formalizes the multi-agent information elicitation game, finite-sample empirical-type
payoffs, overseer best-response optimality, gaming-resistance data-processing inequalities, and
weak dominant-strategy incentive compatibility (DSIC) from Zachary Robertson and Sanmi Koyejo,
*Let's Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes* (`arXiv:2508.05469v4`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The collapse lemma,
three-agent witness, relabeling invariance, and strict-DSIC counterexample are placed in the
companion module `Papers.arxiv_2508_05469.GameWitnesses`.

## Main declarations

* **Population elicitation game**: `pairReportLaw`, `pairReportLaw_def`, `agentScoreENN`,
  `agentScoreENN_def`, `overseerScoreENN`, `overseerScoreENN_def`,
  `overseerScoreENN_eq_sum_agentScoreENN`, `agentAffineUtility`, `agentAffineUtility_def`,
  `agentScoreRV`, `agentScoreRV_def`, `agentScoreRV_eq_agentScoreENN`.
* **Finite-sample empirical-type game & overseer best-response**: `samplePairReportLaw`,
  `samplePairReportLaw_def`, `typeTestTprIn_pairReportLaw_eq`, `sampleAgentScore`,
  `sampleAgentScore_def`, `sampleOverseerScore`, `sampleOverseerScore_def`,
  `sampleOverseerScore_eq_sum_sampleAgentScore`, `typeTestAgentScore`, `typeTestAgentScore_def`,
  `typeTestOverseerScore`, `typeTestOverseerScore_def`,
  `typeTestOverseerScore_eq_sum_typeTestAgentScore`, `pairTestAgentScore`,
  `pairTestAgentScore_def`, `pairTestOverseerScore`, `pairTestOverseerScore_def`,
  `pairTestOverseerScore_eq_sum_pairTestAgentScore`, `typeTestOverseerScore_one_eq_zero`,
  `typeTestOverseerScore_le_probTvDist_pi`, `pairTestOverseerScore_le_tvdOverseerScore`,
  `exists_pairTestOverseerScore_eq_tvdOverseerScore`.
* **Gaming-resistance & weak DSIC**: `gamingResistance_dpi_kernel`, `gamingResistance_dpi_fun`,
  `weakDSIC_agentScoreENN_kernel`, `weakDSIC_agentScoreENN_update_kernel`,
  `weakDSIC_agentScoreRV`, `weakDSIC_agentScoreRV_update`,
  `weakDSIC_agentAffineUtility_kernel`, `weakDSIC_agentAffineUtility_update_kernel`,
  `weakDSIC_agentAffineUtility_dominant_kernel`, `tvdWeakDSIC_agentAffineUtility_kernel`,
  `tvdWeakDSIC_agentAffineUtility_update_kernel`.

## Source correspondence

Formalizes `Lets_Measure.tex` (`arXiv:2508.05469v4`):
- `\label{sec:info-elicitation}` (Eq. `(2)` and Overseer best-response property): population and
  empirical-type multi-agent reporting utilities and Scheffé-separator overseer optimality.
- `\label{sec:incentiveQuality}` (Gaming-Resistance $\Rightarrow$ DPI, From GR to DSIC): weak
  DSIC results here, with collapse, relabeling invariance, and binary witnesses in
  `GameWitnesses`.

## Formalization notes

* In `\label{sec:incentiveQuality}` ("From GR to DSIC", `Lets_Measure.tex:230`,
  `arXiv:2508.05469v4`), uniqueness for strictly convex $f$ and non-degenerate signals holds at
  best up to deterministic relabeling bijections; see
  `Papers.arxiv_2508_05469.GameWitnesses` for relabeling invariance and the explicit binary
  counterexample on `balancedSymmChannel`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2508_05469

/-! ### Population multi-agent information elicitation game -/

section PopulationElicitationGame

/-- Joint distribution of the reports of agents `i` and `j` under Markov reporting kernels `θ`
applied to the private-signal joint distribution `ρ i j`. -/
noncomputable def pairReportLaw {ι : Type*} {α β : ι → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (i j : ι) :
    Measure (β i × β j) :=
  (θ i ∥ₖ θ j) ∘ₘ ρ i j

/-- Definitional unfolding of `pairReportLaw`. -/
theorem pairReportLaw_def {ι : Type*} {α β : ι → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (i j : ι) :
    pairReportLaw ρ θ i j = (θ i ∥ₖ θ j) ∘ₘ ρ i j := by
  rfl

/-- Extended-nonnegative $f$-mutual-information score of agent `i`, summing `fMutualInfo f`
over all distinct peer agents `j ≠ i`. -/
noncomputable def agentScoreENN {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (f : ℝ → ℝ) (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (i : ι) :
    ℝ≥0∞ :=
  ∑ j ∈ Finset.univ.erase i, fMutualInfo f (pairReportLaw ρ θ i j)

/-- Definitional unfolding of `agentScoreENN`. -/
theorem agentScoreENN_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (f : ℝ → ℝ) (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (i : ι) :
    agentScoreENN f ρ θ i =
      ∑ j ∈ Finset.univ.erase i, fMutualInfo f (pairReportLaw ρ θ i j) := by
  rfl

/-- Extended-nonnegative overseer aggregate $f$-mutual-information objective over all distinct
ordered agent pairs `(i, j)` with `j ≠ i` (Eq. `(2)`). -/
noncomputable def overseerScoreENN {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (f : ℝ → ℝ) (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) : ℝ≥0∞ :=
  ∑ i : ι, ∑ j ∈ Finset.univ.erase i, fMutualInfo f (pairReportLaw ρ θ i j)

/-- Definitional unfolding of `overseerScoreENN`. -/
theorem overseerScoreENN_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (f : ℝ → ℝ) (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) :
    overseerScoreENN f ρ θ =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, fMutualInfo f (pairReportLaw ρ θ i j) := by
  rfl

/-- The overseer aggregate objective `overseerScoreENN` equals the sum of all individual agent
scores `agentScoreENN` (Eq. `(2)`). -/
theorem overseerScoreENN_eq_sum_agentScoreENN {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (f : ℝ → ℝ) (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) :
    overseerScoreENN f ρ θ = ∑ i : ι, agentScoreENN f ρ θ i := by
  rw [overseerScoreENN_def]
  simp_rw [agentScoreENN_def]

/-- Real-valued affine payment utility `a * (agentScoreENN f ρ θ i).toReal + b` of agent `i`. -/
noncomputable def agentAffineUtility {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (f : ℝ → ℝ) (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k))
    (a b : ℝ) (i : ι) : ℝ :=
  a * (agentScoreENN f ρ θ i).toReal + b

/-- Definitional unfolding of `agentAffineUtility`. -/
theorem agentAffineUtility_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (f : ℝ → ℝ) (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k))
    (a b : ℝ) (i : ι) :
    agentAffineUtility f ρ θ a b i = a * (agentScoreENN f ρ θ i).toReal + b := by
  rfl

/-- Random-variable form of agent `i`'s extended-nonnegative $f$-mutual-information score under
deterministic measurable reporting maps `σ k : α k → β k` on private signals `Y k : Ω → α k`. -/
noncomputable def agentScoreRV {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {α β : ι → Type*} [∀ k, MeasurableSpace (β k)]
    (f : ℝ → ℝ) (Y : ∀ k, Ω → α k) (σ : ∀ k, α k → β k) (P : Measure Ω) (i : ι) : ℝ≥0∞ :=
  ∑ j ∈ Finset.univ.erase i, fMutualInfoRV f (σ i ∘ Y i) (σ j ∘ Y j) P

/-- Definitional unfolding of `agentScoreRV`. -/
theorem agentScoreRV_def {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {α β : ι → Type*} [∀ k, MeasurableSpace (β k)]
    (f : ℝ → ℝ) (Y : ∀ k, Ω → α k) (σ : ∀ k, α k → β k) (P : Measure Ω) (i : ι) :
    agentScoreRV f Y σ P i =
      ∑ j ∈ Finset.univ.erase i, fMutualInfoRV f (σ i ∘ Y i) (σ j ∘ Y j) P := by
  rfl

/-- Equivalence between `agentScoreRV` and `agentScoreENN` with deterministic reporting
kernels. -/
theorem agentScoreRV_eq_agentScoreENN {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {α β : ι → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (f : ℝ → ℝ) (Y : ∀ k, Ω → α k) (σ : ∀ k, α k → β k) (P : Measure Ω)
    (hY : ∀ k, Measurable (Y k)) (hσ : ∀ k, Measurable (σ k)) (i : ι) :
    agentScoreRV f Y σ P i =
      agentScoreENN f (fun a b ↦ P.map fun ω ↦ (Y a ω, Y b ω))
        (fun k ↦ Kernel.deterministic (σ k) (hσ k)) i := by
  rw [agentScoreRV_def, agentScoreENN_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fMutualInfoRV_def, pairReportLaw_def, Kernel.deterministic_parallelComp_deterministic,
    Measure.deterministic_comp_eq_map, Measure.map_map ((hσ i).prodMap (hσ j))
      ((hY i).prodMk (hY j))]
  rfl

end PopulationElicitationGame

/-! ### Finite-sample empirical-type elicitation game and overseer best-response -/

section FiniteSampleElicitationGame

/-- `N`-fold i.i.d. product distribution of the reported pairs `(Y_i, Y_j)` for agents `i` and
`j` under reporting kernels `θ` and private-signal joint law `ρ i j`. -/
noncomputable def samplePairReportLaw {ι : Type*} {α β : ι → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (N : ℕ) (i j : ι) :
    Measure (Fin N → β i × β j) :=
  Measure.pi fun _ : Fin N ↦ pairReportLaw ρ θ i j

/-- Definitional unfolding of `samplePairReportLaw`. -/
theorem samplePairReportLaw_def {ι : Type*} {α β : ι → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (N : ℕ) (i j : ι) :
    samplePairReportLaw ρ θ N i j = Measure.pi fun _ : Fin N ↦ pairReportLaw ρ θ i j := by
  rfl

/-- The empirical-type test true-positive rate on `pairReportLaw ρ θ i j` over `N` i.i.d. draws
equals the `samplePairReportLaw ρ θ N i j` real probability of the acceptance event. -/
theorem typeTestTprIn_pairReportLaw_eq {ι : Type*} {α β : ι → Type*} {C : ι → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (N : ℕ)
    (r : ∀ i j, EmpiricalJointType (β i) (β j) → C i) (A : ∀ i, Set (C i)) (i j : ι) :
    typeTestTprIn (pairReportLaw ρ θ i j) N (r i j) (A i) =
      (samplePairReportLaw ρ θ N i j).real {S | r i j (empiricalJointType S) ∈ A i} := by
  rw [typeTestTprIn_def, samplePairReportLaw_def]

/-- Finite-sample empirical-type payoff `u_i = ∑ j ≠ i, I_hat i j (T(S i j))` of agent `i`
from pairwise empirical joint types (Eq. `(2)`). -/
noncomputable def sampleAgentScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} {N : ℕ}
    (I_hat : ∀ i j, EmpiricalJointType (β i) (β j) → ℝ)
    (S : ∀ i j, Fin N → β i × β j) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, I_hat i j (empiricalJointType (S i j))

/-- Definitional unfolding of `sampleAgentScore`. -/
theorem sampleAgentScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} {N : ℕ}
    (I_hat : ∀ i j, EmpiricalJointType (β i) (β j) → ℝ)
    (S : ∀ i j, Fin N → β i × β j) (i : ι) :
    sampleAgentScore I_hat S i =
      ∑ j ∈ Finset.univ.erase i, I_hat i j (empiricalJointType (S i j)) := by
  rfl

/-- Finite-sample empirical-type overseer objective
`u_overseer = ∑ i, ∑ j ≠ i, I_hat i j (T(S i j))` over distinct ordered agent pairs
(Eq. `(2)`). -/
noncomputable def sampleOverseerScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} {N : ℕ}
    (I_hat : ∀ i j, EmpiricalJointType (β i) (β j) → ℝ)
    (S : ∀ i j, Fin N → β i × β j) : ℝ :=
  ∑ i : ι, ∑ j ∈ Finset.univ.erase i, I_hat i j (empiricalJointType (S i j))

/-- Definitional unfolding of `sampleOverseerScore`. -/
theorem sampleOverseerScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} {N : ℕ}
    (I_hat : ∀ i j, EmpiricalJointType (β i) (β j) → ℝ)
    (S : ∀ i j, Fin N → β i × β j) :
    sampleOverseerScore I_hat S =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, I_hat i j (empiricalJointType (S i j)) := by
  rfl

/-- The finite-sample overseer objective `sampleOverseerScore` equals the sum of all individual
agent scores `sampleAgentScore` (Eq. `(2)`). -/
theorem sampleOverseerScore_eq_sum_sampleAgentScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} {N : ℕ}
    (I_hat : ∀ i j, EmpiricalJointType (β i) (β j) → ℝ)
    (S : ∀ i j, Fin N → β i × β j) :
    sampleOverseerScore I_hat S = ∑ i : ι, sampleAgentScore I_hat S i := by
  rw [sampleOverseerScore_def]
  simp_rw [sampleAgentScore_def]

/-- Expected agent `i` payoff induced by categorical empirical-type tests `(r i j, A i)` over
`N` i.i.d. report pairs. -/
noncomputable def typeTestAgentScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (N : ℕ)
    (r : ∀ i j, EmpiricalJointType (β i) (β j) → C i) (A : ∀ i, Set (C i)) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, typeTestYoudenJIn (pairReportLaw ρ θ i j) N (r i j) (A i)

/-- Definitional unfolding of `typeTestAgentScore`. -/
theorem typeTestAgentScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (N : ℕ)
    (r : ∀ i j, EmpiricalJointType (β i) (β j) → C i) (A : ∀ i, Set (C i)) (i : ι) :
    typeTestAgentScore ρ θ N r A i =
      ∑ j ∈ Finset.univ.erase i, typeTestYoudenJIn (pairReportLaw ρ θ i j) N (r i j) (A i) := by
  rfl

/-- Expected overseer payoff induced by categorical empirical-type tests `(r i j, A i)` over `N`
i.i.d. report pairs across distinct ordered pairs `(i, j)` with `j ≠ i`. -/
noncomputable def typeTestOverseerScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (N : ℕ)
    (r : ∀ i j, EmpiricalJointType (β i) (β j) → C i) (A : ∀ i, Set (C i)) : ℝ :=
  ∑ i : ι, ∑ j ∈ Finset.univ.erase i, typeTestYoudenJIn (pairReportLaw ρ θ i j) N (r i j) (A i)

/-- Definitional unfolding of `typeTestOverseerScore`. -/
theorem typeTestOverseerScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (N : ℕ)
    (r : ∀ i j, EmpiricalJointType (β i) (β j) → C i) (A : ∀ i, Set (C i)) :
    typeTestOverseerScore ρ θ N r A =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        typeTestYoudenJIn (pairReportLaw ρ θ i j) N (r i j) (A i) := by
  rfl

/-- The expected empirical-type overseer payoff `typeTestOverseerScore` equals the sum of all
individual agent payoffs `typeTestAgentScore`. -/
theorem typeTestOverseerScore_eq_sum_typeTestAgentScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k)) (N : ℕ)
    (r : ∀ i j, EmpiricalJointType (β i) (β j) → C i) (A : ∀ i, Set (C i)) :
    typeTestOverseerScore ρ θ N r A = ∑ i : ι, typeTestAgentScore ρ θ N r A i := by
  rw [typeTestOverseerScore_def]
  simp_rw [typeTestAgentScore_def]

/-- Expected agent `i` payoff induced by single-pair categorical tests `(r i j, A i)`. -/
noncomputable def pairTestAgentScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k))
    (r : ∀ i j, β i × β j → C i) (A : ∀ i, Set (C i)) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, pairTestYoudenJIn (pairReportLaw ρ θ i j) (r i j) (A i)

/-- Definitional unfolding of `pairTestAgentScore`. -/
theorem pairTestAgentScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k))
    (r : ∀ i j, β i × β j → C i) (A : ∀ i, Set (C i)) (i : ι) :
    pairTestAgentScore ρ θ r A i =
      ∑ j ∈ Finset.univ.erase i, pairTestYoudenJIn (pairReportLaw ρ θ i j) (r i j) (A i) := by
  rfl

/-- Expected overseer payoff induced by single-pair categorical tests `(r i j, A i)` across
distinct ordered pairs `(i, j)` with `j ≠ i`. -/
noncomputable def pairTestOverseerScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k))
    (r : ∀ i j, β i × β j → C i) (A : ∀ i, Set (C i)) : ℝ :=
  ∑ i : ι, ∑ j ∈ Finset.univ.erase i, pairTestYoudenJIn (pairReportLaw ρ θ i j) (r i j) (A i)

/-- Definitional unfolding of `pairTestOverseerScore`. -/
theorem pairTestOverseerScore_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k))
    (r : ∀ i j, β i × β j → C i) (A : ∀ i, Set (C i)) :
    pairTestOverseerScore ρ θ r A =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        pairTestYoudenJIn (pairReportLaw ρ θ i j) (r i j) (A i) := by
  rfl

/-- The expected single-pair overseer payoff `pairTestOverseerScore` equals the sum of all
individual agent payoffs `pairTestAgentScore`. -/
theorem pairTestOverseerScore_eq_sum_pairTestAgentScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) (θ : ∀ k, Kernel (α k) (β k))
    (r : ∀ i j, β i × β j → C i) (A : ∀ i, Set (C i)) :
    pairTestOverseerScore ρ θ r A = ∑ i : ι, pairTestAgentScore ρ θ r A i := by
  rw [pairTestOverseerScore_def]
  simp_rw [pairTestAgentScore_def]

private lemma isProbabilityMeasure_pairReportLaw {ι : Type*} {α β : ι → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (θ : ∀ k, Kernel (α k) (β k)) [∀ k, IsMarkovKernel (θ k)] (i j : ι) :
    IsProbabilityMeasure (pairReportLaw ρ θ i j) := by
  rw [pairReportLaw_def]
  infer_instance

/-- For sample size `N = 1`, every empirical-type overseer test achieves zero aggregate payoff
because all single-pair samples share the same empirical joint type. -/
theorem typeTestOverseerScore_one_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (θ : ∀ k, Kernel (α k) (β k)) [∀ k, IsMarkovKernel (θ k)]
    (r : ∀ i j, EmpiricalJointType (β i) (β j) → C i) (A : ∀ i, Set (C i)) :
    typeTestOverseerScore ρ θ 1 r A = 0 := by
  rw [typeTestOverseerScore_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have := isProbabilityMeasure_pairReportLaw ρ θ i j
  exact typeTestYoudenJIn_one_eq_zero (pairReportLaw ρ θ i j) (r i j) (A i)

/-- **Finite-sample empirical-type overseer upper bound**: on countable discrete report spaces,
every categorical empirical-type test `(r, A)` over `N` i.i.d. samples achieves expected overseer
payoff at most the aggregate `N`-fold product total-variation distance across all distinct
ordered pairs `(i, j)` with `j ≠ i`. -/
theorem typeTestOverseerScore_le_probTvDist_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    [∀ k, Countable (β k)] [∀ k, MeasurableSingletonClass (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (θ : ∀ k, Kernel (α k) (β k)) [∀ k, IsMarkovKernel (θ k)]
    (N : ℕ) (r : ∀ i j, EmpiricalJointType (β i) (β j) → C i) (A : ∀ i, Set (C i)) :
    typeTestOverseerScore ρ θ N r A ≤
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        probTvDist (Measure.pi fun _ : Fin N ↦ pairReportLaw ρ θ i j)
          (Measure.pi fun _ : Fin N ↦
            (pairReportLaw ρ θ i j).fst.prod (pairReportLaw ρ θ i j).snd) := by
  rw [typeTestOverseerScore_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have := isProbabilityMeasure_pairReportLaw ρ θ i j
  exact typeTestYoudenJIn_le_probTvDist_pi (pairReportLaw ρ θ i j) N (r i j) (A i)

/-- **Overseer upper bound**: on countable discrete report spaces, every single-pair categorical
test `(r, A)` achieves overseer payoff at most the aggregate TVD mutual information across all
distinct ordered pairs `(i, j)` with `j ≠ i`. -/
theorem pairTestOverseerScore_le_tvdOverseerScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β C : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    [∀ k, Countable (β k)] [∀ k, MeasurableSingletonClass (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (θ : ∀ k, Kernel (α k) (β k)) [∀ k, IsMarkovKernel (θ k)]
    (r : ∀ i j, β i × β j → C i) (A : ∀ i, Set (C i)) :
    pairTestOverseerScore ρ θ r A ≤
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (tvdMutualInfo (pairReportLaw ρ θ i j)).toReal := by
  rw [pairTestOverseerScore_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have := isProbabilityMeasure_pairReportLaw ρ θ i j
  exact pairTestYoudenJIn_le_tvdMutualInfo (pairReportLaw ρ θ i j) (r i j) (A i)

/-- **Overseer best-response attainment**: on countable discrete report spaces, there exists a
binary single-pair classifier `r i j : β i × β j → Bool` whose overseer payoff equals the exact
aggregate TVD mutual information
`∑ i, ∑ j ∈ Finset.univ.erase i, (tvdMutualInfo (pairReportLaw ρ θ i j)).toReal`. -/
theorem exists_pairTestOverseerScore_eq_tvdOverseerScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    [∀ k, Countable (β k)] [∀ k, MeasurableSingletonClass (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (θ : ∀ k, Kernel (α k) (β k)) [∀ k, IsMarkovKernel (θ k)] :
    ∃ r : ∀ i j, β i × β j → Bool,
      pairTestOverseerScore ρ θ r (fun _ ↦ {true}) =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          (tvdMutualInfo (pairReportLaw ρ θ i j)).toReal := by
  classical
  have hprob : ∀ i j, IsProbabilityMeasure (pairReportLaw ρ θ i j) :=
    isProbabilityMeasure_pairReportLaw ρ θ
  let r : ∀ i j, β i × β j → Bool :=
    fun i j ↦ Classical.choose (exists_pairTestYoudenJ_eq_tvdMutualInfo (pairReportLaw ρ θ i j))
  refine ⟨r, ?_⟩
  rw [pairTestOverseerScore_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hspec :
      pairTestYoudenJ (pairReportLaw ρ θ i j) (r i j) =
        (tvdMutualInfo (pairReportLaw ρ θ i j)).toReal :=
    Classical.choose_spec (exists_pairTestYoudenJ_eq_tvdMutualInfo (pairReportLaw ρ θ i j))
  rw [← hspec, pairTestYoudenJIn_def, pairTestTprIn_def, pairTestTnrIn_def,
    pairTestYoudenJ_def, pairTestTpr_def, pairTestTnr_def]
  have ht :
      {p : β i × β j | r i j p ∈ ({true} : Set Bool)} =
        {p : β i × β j | r i j p = true} := by
    ext p; simp
  have hf :
      {p : β i × β j | r i j p ∉ ({true} : Set Bool)} =
        {p : β i × β j | r i j p = false} := by
    ext p; simp
  rw [ht, hf]

end FiniteSampleElicitationGame

/-! ### Gaming-Resistance implies DPI and Weak DSIC -/

section GamingResistanceAndWeakDSIC

/-- **Gaming-resistance implies DPI (Markov-kernel form)**: post-processing the first coordinate
through a Markov kernel `κ` never increases `fMutualInfo` against any peer Markov kernel `θ₂`. -/
theorem gamingResistance_dpi_kernel
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (κ : Kernel α γ) [IsMarkovKernel κ]
    (θ₂ : Kernel β δ) [IsMarkovKernel θ₂] :
    fMutualInfo f ((κ ∥ₖ θ₂) ∘ₘ ρ) ≤ fMutualInfo f (((Kernel.id : Kernel α α) ∥ₖ θ₂) ∘ₘ ρ) := by
  have hcomp : (κ ∥ₖ θ₂) ∘ₘ ρ =
      (κ ∥ₖ (Kernel.id : Kernel δ δ)) ∘ₘ (((Kernel.id : Kernel α α) ∥ₖ θ₂) ∘ₘ ρ) := by
    rw [Measure.comp_assoc, Kernel.parallelComp_id_right_comp_parallelComp, Kernel.comp_id]
  rw [hcomp]
  exact fMutualInfo_kernel_fst_le hf hf1 _ κ

/-- **Gaming-resistance implies DPI (measurable-map form)**: post-processing `X` by a measurable
map `g` never increases `fMutualInfoRV` against `h ∘ Y`. -/
theorem gamingResistance_dpi_fun
    {α β γ δ Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : α → γ} {h : β → δ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hg : Measurable g) (hh : Measurable h) :
    fMutualInfoRV f (g ∘ X) (h ∘ Y) P ≤ fMutualInfoRV f X (h ∘ Y) P := by
  simpa only [Function.id_comp] using
    fMutualInfoRV_comp_le hf hf1 hX (hh.comp_aemeasurable hY) hg measurable_id

/-- **Weak DSIC (kernel score)**: for any peer strategies `θ j`, truthful identity reporting
maximizes agent `i`'s extended-nonnegative $f$-mutual-information score. -/
theorem weakDSIC_agentScoreENN_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (θ : ∀ k, Kernel (α k) (β k)) [∀ k, IsMarkovKernel (θ k)] (i : ι) :
    agentScoreENN f ρ θ i ≤
      ∑ j ∈ Finset.univ.erase i, fMutualInfo f ((Kernel.id ∥ₖ θ j) ∘ₘ ρ i j) := by
  rw [agentScoreENN_def]
  exact Finset.sum_le_sum fun j _ ↦ gamingResistance_dpi_kernel hf hf1 (ρ i j) (θ i) (θ j)

/-- **Weak DSIC (kernel score, homogeneous report space)**: `Function.update` form comparing `θ`
with updating agent `i` to `Kernel.id`. -/
theorem weakDSIC_agentScoreENN_update_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, MeasurableSpace (α k)]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (θ : ∀ k, Kernel (α k) (α k)) [∀ k, IsMarkovKernel (θ k)] (i : ι) :
    agentScoreENN f ρ θ i ≤ agentScoreENN f ρ (Function.update θ i Kernel.id) i := by
  refine (weakDSIC_agentScoreENN_kernel hf hf1 ρ θ i).trans_eq ?_
  rw [agentScoreENN_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [pairReportLaw_def, Function.update_self,
    Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Weak DSIC (random-variable score)**: for arbitrary measurable peer strategies `σ j`,
truthful identity reporting on `Y i` maximizes agent `i`'s score. -/
theorem weakDSIC_agentScoreRV
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (Y : ∀ k, Ω → α k) (σ : ∀ k, α k → β k) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : ∀ k, AEMeasurable (Y k) P) (hσ : ∀ k, Measurable (σ k)) (i : ι) :
    agentScoreRV f Y σ P i ≤
      ∑ j ∈ Finset.univ.erase i, fMutualInfoRV f (Y i) (σ j ∘ Y j) P := by
  rw [agentScoreRV_def]
  exact Finset.sum_le_sum fun j _ ↦
    gamingResistance_dpi_fun hf hf1 (hY i) (hY j) (hσ i) (hσ j)

/-- **Weak DSIC (random-variable score, homogeneous report space)**: `Function.update` form. -/
theorem weakDSIC_agentScoreRV_update
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {α : ι → Type*} [∀ k, MeasurableSpace (α k)]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (Y : ∀ k, Ω → α k) (σ : ∀ k, α k → α k) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : ∀ k, AEMeasurable (Y k) P) (hσ : ∀ k, Measurable (σ k)) (i : ι) :
    agentScoreRV f Y σ P i ≤ agentScoreRV f Y (Function.update σ i id) P i := by
  refine (weakDSIC_agentScoreRV hf hf1 Y σ P hY hσ i).trans_eq ?_
  rw [agentScoreRV_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj), Function.id_comp]

/-- **Weak DSIC (affine utility)**: for nonnegatively scaled affine payments `a ≥ 0` and finite
truthful pairwise $f$-mutual informations, truthful reporting weakly maximizes expected
utility. -/
theorem weakDSIC_agentAffineUtility_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (θ : ∀ k, Kernel (α k) (β k)) [∀ k, IsMarkovKernel (θ k)]
    {a b : ℝ} (ha : 0 ≤ a) (i : ι)
    (hfin : ∀ j ∈ Finset.univ.erase i, fMutualInfo f ((Kernel.id ∥ₖ θ j) ∘ₘ ρ i j) ≠ ⊤) :
    agentAffineUtility f ρ θ a b i ≤
      a * (∑ j ∈ Finset.univ.erase i, fMutualInfo f ((Kernel.id ∥ₖ θ j) ∘ₘ ρ i j)).toReal +
        b := by
  rw [agentAffineUtility_def]
  have hsum_ne_top :
      (∑ j ∈ Finset.univ.erase i, fMutualInfo f ((Kernel.id ∥ₖ θ j) ∘ₘ ρ i j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hfin
  have htoReal := ENNReal.toReal_mono hsum_ne_top (weakDSIC_agentScoreENN_kernel hf hf1 ρ θ i)
  linarith [mul_le_mul_of_nonneg_left htoReal ha]

/-- **Weak DSIC (affine utility, homogeneous report space)**: `Function.update` form. -/
theorem weakDSIC_agentAffineUtility_update_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, MeasurableSpace (α k)]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (θ : ∀ k, Kernel (α k) (α k)) [∀ k, IsMarkovKernel (θ k)]
    {a b : ℝ} (ha : 0 ≤ a) (i : ι)
    (hfin : ∀ j ∈ Finset.univ.erase i, fMutualInfo f ((Kernel.id ∥ₖ θ j) ∘ₘ ρ i j) ≠ ⊤) :
    agentAffineUtility f ρ θ a b i ≤
      agentAffineUtility f ρ (Function.update θ i Kernel.id) a b i := by
  refine (weakDSIC_agentAffineUtility_kernel hf hf1 ρ θ ha i hfin).trans_eq ?_
  rw [agentAffineUtility_def, agentScoreENN_def]
  refine congrArg (fun s : ℝ≥0∞ ↦ a * s.toReal + b) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [pairReportLaw_def, Function.update_self,
    Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **Weak DSIC (affine utility, explicit dominant-strategy form)**: for every peer strategy
profile `θ` and every unilateral deviation `θ_i` of agent `i`, truthful reporting `Kernel.id`
weakly maximizes agent `i`'s affine utility. -/
theorem weakDSIC_agentAffineUtility_dominant_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, MeasurableSpace (α k)]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    {a b : ℝ} (ha : 0 ≤ a) (i : ι) :
    ∀ (θ : ∀ k, Kernel (α k) (α k)) [∀ k, IsMarkovKernel (θ k)]
      (θ_i : Kernel (α i) (α i)) [IsMarkovKernel θ_i],
      (∀ j ∈ Finset.univ.erase i, fMutualInfo f ((Kernel.id ∥ₖ θ j) ∘ₘ ρ i j) ≠ ⊤) →
        agentAffineUtility f ρ (Function.update θ i θ_i) a b i ≤
          agentAffineUtility f ρ (Function.update θ i Kernel.id) a b i := by
  intro θ hθ θ_i hθi hfin
  have hupd : ∀ k, IsMarkovKernel (Function.update θ i θ_i k) := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simpa using hθi
    · simp [hk, hθ k]
  have hfin' : ∀ j ∈ Finset.univ.erase i,
      fMutualInfo f ((Kernel.id ∥ₖ Function.update θ i θ_i j) ∘ₘ ρ i j) ≠ ⊤ := by
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    exact hfin j hj
  have hle := weakDSIC_agentAffineUtility_update_kernel hf hf1 ρ (Function.update θ i θ_i)
    (b := b) ha i hfin'
  simpa [Function.update_idem] using hle

/-- **Weak DSIC for TVD-MI affine utility**: on countable discrete spaces, finiteness holds
automatically and truthful reporting weakly maximizes affine TVD-MI utility. -/
theorem tvdWeakDSIC_agentAffineUtility_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    [∀ k, Countable (α k)] [∀ k, MeasurableSingletonClass (α k)]
    [∀ k, Countable (β k)] [∀ k, MeasurableSingletonClass (β k)]
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (θ : ∀ k, Kernel (α k) (β k)) [∀ k, IsMarkovKernel (θ k)]
    {a b : ℝ} (ha : 0 ≤ a) (i : ι) :
    agentAffineUtility (fun t : ℝ ↦ |t - 1| / 2) ρ θ a b i ≤
      a * (∑ j ∈ Finset.univ.erase i, tvdMutualInfo ((Kernel.id ∥ₖ θ j) ∘ₘ ρ i j)).toReal +
        b :=
  by
    have hfin : ∀ j ∈ Finset.univ.erase i,
        fMutualInfo (fun t : ℝ ↦ |t - 1| / 2) ((Kernel.id ∥ₖ θ j) ∘ₘ ρ i j) ≠ ⊤ :=
      fun j _ ↦ by
        rw [← tvdMutualInfo_def]
        exact tvdMutualInfo_ne_top ((Kernel.id ∥ₖ θ j) ∘ₘ ρ i j)
    simpa only [tvdMutualInfo_def] using
      weakDSIC_agentAffineUtility_kernel convexOn_abs_sub_one_div_two_Ioi (by simp) ρ θ ha i
        hfin

/-- **Weak DSIC for TVD-MI affine utility (homogeneous report space)**: `Function.update` form. -/
theorem tvdWeakDSIC_agentAffineUtility_update_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ k, MeasurableSpace (α k)]
    [∀ k, Countable (α k)] [∀ k, MeasurableSingletonClass (α k)]
    (ρ : ∀ i j, Measure (α i × α j)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (θ : ∀ k, Kernel (α k) (α k)) [∀ k, IsMarkovKernel (θ k)]
    {a b : ℝ} (ha : 0 ≤ a) (i : ι) :
    agentAffineUtility (fun t : ℝ ↦ |t - 1| / 2) ρ θ a b i ≤
      agentAffineUtility (fun t : ℝ ↦ |t - 1| / 2) ρ (Function.update θ i Kernel.id) a b i :=
  weakDSIC_agentAffineUtility_update_kernel convexOn_abs_sub_one_div_two_Ioi (by simp) ρ θ ha i
    fun j _ ↦ by
      rw [← tvdMutualInfo_def]
      exact tvdMutualInfo_ne_top ((Kernel.id ∥ₖ θ j) ∘ₘ ρ i j)

end GamingResistanceAndWeakDSIC

end Papers.arxiv_2508_05469
