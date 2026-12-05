module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Lewis Ramsden,
   Apostolos D. Papaioannou, "Finite-Time Ruin for the Compound Markov Binomial Risk Model",
   arXiv:2507.16448, https://arxiv.org/abs/2507.16448. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2507_16448.Preliminaries
public import TauCeti.Probability.MarkovChain.Stationary

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ballot-Type Theorems, Stationary Modulated Jumps, Counterexamples, and Takács Survival Formulas

Formalization under standard Lean axioms of Section 3 (`\section{Ballot-Type Theorem}`),
Appendix A1 (`\subsection*{A1.}`), and the zero-initial-surplus survival results of Section 4
(`\section{Finite-Time Ruin - x = 0}`, Proposition 2 and Remark 3) for `arXiv:2507.16448v1`.

## Main declarations

* `Papers.arxiv_2507_16448.envKernelGen`, `Papers.arxiv_2507_16448.stepKernelGen`,
  `Papers.arxiv_2507_16448.pathMeasureGen`, `Papers.arxiv_2507_16448.isStationary_jump_seq_gen`,
  `Papers.arxiv_2507_16448.isStationary_claimSize_seq`,
  `Papers.arxiv_2507_16448.claimSize_jointLaw_eq_of_isStationary`,
  `Papers.arxiv_2507_16448.claimSize_tuple_prob_eq_matrix_prod`.
* `Papers.arxiv_2507_16448.cyclicShiftWord`, `Papers.arxiv_2507_16448.wordPartialSum`,
  `Papers.arxiv_2507_16448.card_strictBallotRotations`, `Papers.arxiv_2507_16448.claimWordMat`,
  `Papers.arxiv_2507_16448.IsCyclicallyExchangeableClaims`,
  `Papers.arxiv_2507_16448.isCyclicallyExchangeableClaims_of_unique`,
  `Papers.arxiv_2507_16448.isCyclicallyExchangeableClaims_of_stateIndep`,
  `Papers.arxiv_2507_16448.ballot_theorem_of_cyclicallyExchangeable`,
  `Papers.arxiv_2507_16448.ballot_condProb_of_cyclicallyExchangeable`,
  `Papers.arxiv_2507_16448.trace_ballot_identity`.
* `Papers.arxiv_2507_16448.ballotCounterexampleKernel`,
  `Papers.arxiv_2507_16448.ballotCounterexampleStat`,
  `Papers.arxiv_2507_16448.ballotCounterexample_standing_assumptions`,
  `Papers.arxiv_2507_16448.ballot_identity_counterexample_fin2`,
  `Papers.arxiv_2507_16448.takacs_ruin_zero_counterexample_fin2`,
  `Papers.arxiv_2507_16448.real_jump_ballot_counterexample`.
* `Papers.arxiv_2507_16448.ruinTime_zero_eq_one_prob`,
  `Papers.arxiv_2507_16448.takacs_survival_prob_of_cyclicallyExchangeable`,
  `Papers.arxiv_2507_16448.takacs_survival_prob_of_unique`,
  `Papers.arxiv_2507_16448.trace_takacs_survival_identity`.

## Source correspondence

* Proposition 1 (`\label{Prop:Increm}`, lines 217–225) and Appendix A1 (lines 625–657):
  `isStationary_jump_seq_gen`, `jump_jointLaw_eq_gen`, `isStationary_claimSize_seq`,
  `claimSize_jointLaw_eq_of_isStationary`, `claimSize_tuple_prob_eq_matrix_prod`.
* Theorem 1 (`\label{PropBallottheorem}`, lines 230–252): counterexamples
  `ballot_identity_counterexample_fin2` and `real_jump_ballot_counterexample`; sharp repairs
  `card_strictBallotRotations`, `ballot_theorem_of_cyclicallyExchangeable`,
  `ballot_condProb_of_cyclicallyExchangeable`, and `trace_ballot_identity`.
* Proposition 2 (`\label{Prop:Ruin0}`, lines 261–281) and Remark 3 (lines 283–285):
  `ruinTime_zero_eq_one_prob`, `ruinTime_zero_eq_one_prob_eq_sub`, counterexample
  `takacs_ruin_zero_counterexample_fin2`, sharp repair
  `takacs_survival_prob_of_cyclicallyExchangeable`, unconditional scalar case
  `takacs_survival_prob_of_unique`, and trace identity `trace_takacs_survival_identity`.

## Formalization Notes

In `arXiv:2507.16448v1`, Theorem 1 embeds `S^d_k` into continuous
time via `S^d_t := S^d_{\lfloor t \rfloor}` and applies Theorem 2.1 of Kallenberg (1999), which
requires continuous-time shift stationarity (or cyclic exchangeability of `(C_1, …, C_n)` together
with upward skip-freeness `C_k ∈ ℕ`). Under stationary Markov modulation alone (`N ≥ 2`),
`(C_1, …, C_n)` is time-stationary (`isStationary_claimSize_seq`) but need not be cyclically
exchangeable: `ballot_identity_counterexample_fin2` and `takacs_ruin_zero_counterexample_fin2`
exhibit a two-state model satisfying all standing assumptions of Section 2 where Eq. `(3.1)` gives
`6 / 11 ≠ 1 / 2` on `{S_2 = 1}` and Eq. `(4.1)` gives `2 / 5 ≠ 31 / 80` at `n = 2`. Moreover, for
`N = 1` i.i.d. jumps, `real_jump_ballot_counterexample` shows that non-integer jumps in `{3/5, 4/5}`
give `1 ≠ 3 / 10` on `{S_2 = 7 / 5}`. Both formulas hold sharply for `C_k ∈ ℕ` under
`IsCyclicallyExchangeableClaims` (automatic when `N = 1`) and unconditionally in matrix-trace form.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2507_16448

private lemma toReal_measure_partition {E β : Type*} [Countable E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (μ : Measure (ℕ → ℕ × E)) [IsFiniteMeasure μ]
    (k : ℕ) (s : Finset β) {P : (ℕ → ℕ × E) → Prop} {g : (ℕ → ℕ × E) → β}
    (hP : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ t ≤ k, ω₁ t = ω₂ t) → (P ω₁ ↔ P ω₂))
    (hg : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ t ≤ k, ω₁ t = ω₂ t) → g ω₁ = g ω₂)
    (hmem : ∀ ω, P ω → g ω ∈ s) :
    (μ {ω | P ω}).toReal = ∑ b ∈ s, (μ {ω | P ω ∧ g ω = b}).toReal := by
  have hunion : {ω : ℕ → ℕ × E | P ω} = ⋃ b ∈ s, {ω | P ω ∧ g ω = b} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨g ω, hmem ω h, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hdisj : (s : Set β).PairwiseDisjoint (fun b ↦ {ω : ℕ → ℕ × E | P ω ∧ g ω = b}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hmeas : ∀ b ∈ s, MeasurableSet {ω : ℕ → ℕ × E | P ω ∧ g ω = b} := fun b _ ↦
    measurableSet_of_depends_on_prefix (k := k) fun ω₁ ω₂ h ↦ by
      simp only [Set.mem_ofPred_eq, hg ω₁ ω₂ h]; exact and_congr_left fun _ ↦ hP ω₁ ω₂ h
  rw [hunion, measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]

/-! ### 1. Stationarity of modulated jumps and explicit Appendix A1 matrix formula -/

section StationaryModulatedJumps

variable {E α : Type*} [MeasurableSpace E] [MeasurableSpace α]

/-- Marginal environment transition kernel `κg.map Prod.snd` induced by `κg : Kernel E (α × E)`. -/
noncomputable def envKernelGen (κg : Kernel E (α × E)) : Kernel E E := κg.map Prod.snd

/-- Unfolding identity for `envKernelGen`. -/
theorem envKernelGen_def (κg : Kernel E (α × E)) : envKernelGen κg = κg.map Prod.snd := rfl

/-- `envKernelGen κg` is a Markov kernel whenever `κg` is a Markov kernel. -/
instance instIsMarkovKernelEnvKernelGen (κg : Kernel E (α × E)) [IsMarkovKernel κg] :
    IsMarkovKernel (envKernelGen κg) := Kernel.IsMarkovKernel.map κg measurable_snd

/-- Homogeneous step kernel on `α × E` reading `p.2` and sampling from `κg p.2`. -/
noncomputable def stepKernelGen (κg : Kernel E (α × E)) : Kernel (α × E) (α × E) :=
  κg.comap Prod.snd measurable_snd

/-- Unfolding identity for `stepKernelGen`. -/
theorem stepKernelGen_def (κg : Kernel E (α × E)) :
    stepKernelGen κg = κg.comap Prod.snd measurable_snd := rfl

/-- Pointwise evaluation of `stepKernelGen κg`. -/
@[simp, grind =]
theorem stepKernelGen_apply (κg : Kernel E (α × E)) (p : α × E) : stepKernelGen κg p = κg p.2 := rfl

/-- `stepKernelGen κg` is a Markov kernel whenever `κg` is a Markov kernel. -/
instance instIsMarkovKernelStepKernelGen (κg : Kernel E (α × E)) [IsMarkovKernel κg] :
    IsMarkovKernel (stepKernelGen κg) := by rw [stepKernelGen_def]; infer_instance

/-- Canonical path law on `ℕ → α × E` for a modulated jump kernel `κg` with initial environment
distribution `μ₀` and placeholder time-`0` jump `a₀`. -/
noncomputable def pathMeasureGen (κg : Kernel E (α × E)) [IsMarkovKernel κg]
    (μ₀ : Measure E) (a₀ : α) : Measure (ℕ → α × E) :=
  TauCeti.Probability.markovChainLaw (μ₀.map fun i ↦ (a₀, i)) (stepKernelGen κg)

/-- Unfolding identity for `pathMeasureGen`. -/
theorem pathMeasureGen_def (κg : Kernel E (α × E)) [IsMarkovKernel κg] (μ₀ : Measure E) (a₀ : α) :
    pathMeasureGen κg μ₀ a₀ =
      TauCeti.Probability.markovChainLaw (μ₀.map fun i ↦ (a₀, i)) (stepKernelGen κg) := rfl

/-- `pathMeasureGen κg μ₀ a₀` is a probability measure whenever `μ₀` is a probability measure. -/
instance instIsProbabilityMeasurePathMeasureGen (κg : Kernel E (α × E)) [IsMarkovKernel κg]
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (a₀ : α) :
    IsProbabilityMeasure (pathMeasureGen κg μ₀ a₀) := by
  have hmeas : Measurable fun i : E ↦ (a₀, i) := measurable_const.prodMk measurable_id
  have : IsProbabilityMeasure (μ₀.map fun i ↦ (a₀, i)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [pathMeasureGen_def]; infer_instance

private lemma stepKernelGen_comp_eq (κg : Kernel E (α × E)) (ν : Measure (α × E)) :
    stepKernelGen κg ∘ₘ ν = κg ∘ₘ (ν.map Prod.snd) := by
  rw [stepKernelGen_def, ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map]

/-- If `μ₀` is invariant for `envKernelGen κg`, then `κg ∘ₘ μ₀` is invariant for
`stepKernelGen κg`. -/
theorem invariant_stepKernelGen_comp {κg : Kernel E (α × E)} {μ₀ : Measure E}
    (hμ : (envKernelGen κg).Invariant μ₀) : (stepKernelGen κg).Invariant (κg ∘ₘ μ₀) := by
  rw [Kernel.Invariant, stepKernelGen_comp_eq, Measure.map_comp μ₀ κg measurable_snd,
    ← envKernelGen_def, hμ.def]

/-- Shifting `pathMeasureGen κg μ₀ a₀` by one step yields the homogeneous Markov chain started from
`κg ∘ₘ μ₀`. -/
theorem pathMeasureGen_map_shift_one (κg : Kernel E (α × E)) [IsMarkovKernel κg] (μ₀ : Measure E)
    [IsFiniteMeasure μ₀] (a₀ : α) :
    (pathMeasureGen κg μ₀ a₀).map (TauCeti.Probability.shift (α × E)) =
      TauCeti.Probability.markovChainLaw (κg ∘ₘ μ₀) (stepKernelGen κg) := by
  have hmeas : Measurable fun i : E ↦ (a₀, i) := measurable_const.prodMk measurable_id
  have : IsFiniteMeasure (μ₀.map fun i ↦ (a₀, i)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
        exact measure_lt_top μ₀ Set.univ⟩
  have h1 := Measure.markovChainLaw_map_shift_iterate
    (μ₀.map fun i ↦ (a₀, i)) (stepKernelGen κg) 1
  simp only [Function.iterate_one, pow_one] at h1
  rw [pathMeasureGen_def, h1, stepKernelGen_comp_eq, Measure.map_map measurable_snd hmeas]
  simp [Function.comp_def]

/-- Under an invariant initial environment measure `μ₀`, the positive-time jump sequence
`k ↦ (ω (k + 1)).1` is strictly shift-stationary on `ℕ → α`. -/
theorem isStationary_jump_seq_gen {κg : Kernel E (α × E)} [IsMarkovKernel κg] {μ₀ : Measure E}
    [IsFiniteMeasure μ₀] (hμ : (envKernelGen κg).Invariant μ₀) (a₀ : α) (d : ℕ) :
    (pathMeasureGen κg μ₀ a₀).map (fun ω k ↦ (ω (k + 1 + d)).1) =
      (pathMeasureGen κg μ₀ a₀).map (fun ω k ↦ (ω (k + 1)).1) := by
  let projFst : (ℕ → α × E) → (ℕ → α) := fun ω k ↦ (ω k).1
  have hproj : Measurable projFst :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hshift1 : Measurable (TauCeti.Probability.shift (α × E)) :=
    TauCeti.Probability.measurable_shift
  have hshiftd : Measurable ((TauCeti.Probability.shift (α × E))^[d]) :=
    TauCeti.Probability.measurable_shift_iterate d
  have hcomp_d : (fun ω : ℕ → α × E ↦ fun k ↦ (ω (k + 1 + d)).1) =
      projFst ∘ (TauCeti.Probability.shift (α × E))^[d] ∘ TauCeti.Probability.shift (α × E) := by
    ext ω k; simp [projFst, TauCeti.Probability.shift_iterate_apply,
      TauCeti.Probability.shift_apply, Nat.add_assoc, Nat.add_comm]
  have hcomp_0 : (fun ω : ℕ → α × E ↦ fun k ↦ (ω (k + 1)).1) =
      projFst ∘ TauCeti.Probability.shift (α × E) := by
    ext ω k; simp [projFst, TauCeti.Probability.shift_apply]
  have hmp := ((invariant_stepKernelGen_comp hμ).measurePreserving_shift_markovChainLaw).iterate d
  rw [hcomp_d, ← Measure.map_map hproj (hshiftd.comp hshift1),
    ← Measure.map_map hshiftd hshift1, pathMeasureGen_map_shift_one κg μ₀ a₀, hmp.map_eq,
    ← pathMeasureGen_map_shift_one κg μ₀ a₀, Measure.map_map hproj hshift1, ← hcomp_0]

/-- Finite-dimensional marginal stationarity for general modulated jump kernels: for any `1 ≤ m` and
any index tuple `i : Fin (r + 1) → ℕ`, `(ω (1 + i s)).1` and `(ω (m + i s)).1` have the same joint
distribution on `Fin (r + 1) → α`. -/
theorem jump_jointLaw_eq_gen {κg : Kernel E (α × E)} [IsMarkovKernel κg] {μ₀ : Measure E}
    [IsFiniteMeasure μ₀] (hμ : (envKernelGen κg).Invariant μ₀) (a₀ : α) {m : ℕ} (hm : 1 ≤ m)
    (r : ℕ) (i : Fin (r + 1) → ℕ) :
    (pathMeasureGen κg μ₀ a₀).map (fun ω s ↦ (ω (1 + i s)).1) =
      (pathMeasureGen κg μ₀ a₀).map (fun ω s ↦ (ω (m + i s)).1) := by
  let evalTuple : (ℕ → α) → (Fin (r + 1) → α) := fun u s ↦ u (i s)
  let seq1 : (ℕ → α × E) → (ℕ → α) := fun ω k ↦ (ω (k + 1)).1
  let seqm : (ℕ → α × E) → (ℕ → α) := fun ω k ↦ (ω (k + 1 + (m - 1))).1
  have heval : Measurable evalTuple := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (i s)
  have hseq1 : Measurable seq1 :=
    measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp (measurable_pi_apply _)
  have hseqm : Measurable seqm :=
    measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp (measurable_pi_apply _)
  have hL : (fun ω : ℕ → α × E ↦ fun s ↦ (ω (1 + i s)).1) = evalTuple ∘ seq1 := by
    ext ω s; simp [evalTuple, seq1, Nat.add_comm]
  have hR : (fun ω : ℕ → α × E ↦ fun s ↦ (ω (m + i s)).1) = evalTuple ∘ seqm := by
    ext ω s; simp only [Function.comp_apply, evalTuple, seqm]; congr 2; omega
  rw [hL, hR, ← Measure.map_map heval hseq1, ← Measure.map_map heval hseqm]
  exact congrArg (Measure.map evalTuple) (isStationary_jump_seq_gen hμ a₀ (m - 1)).symm

end StationaryModulatedJumps

section CompoundMarkovBinomialStationarity

variable {E : Type*} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- Jump-and-environment kernel `E → Measure (ℕ × E)` associated to `κ : E → PMF (ℕ × E)`. -/
noncomputable def jumpKernel (κ : E → PMF (ℕ × E)) : Kernel E (ℕ × E) :=
  Kernel.ofFunOfCountable fun i ↦ (κ i).toMeasure

/-- `jumpKernel κ` is a Markov kernel. -/
instance instIsMarkovKernelJumpKernel (κ : E → PMF (ℕ × E)) : IsMarkovKernel (jumpKernel κ) :=
  ⟨fun i ↦ by change IsProbabilityMeasure (κ i).toMeasure; infer_instance⟩

/-- `pathMeasureGen` for `jumpKernel κ`, `ν.toMeasure`, and `a₀ = 0` coincides with
`pathMeasure κ ν`. -/
theorem pathMeasureGen_jumpKernel_eq_pathMeasure (κ : E → PMF (ℕ × E)) (ν : PMF E) :
    pathMeasureGen (jumpKernel κ) ν.toMeasure 0 = pathMeasure κ ν := by
  have hinit := PMF.toMeasure_map (fun i : E ↦ ((0 : ℕ), i)) ν (by fun_prop)
  have hκ : stepKernelGen (jumpKernel κ) = stepKernel κ := by ext p : 1; rfl
  simp only [pathMeasureGen_def, pathMeasure_def, hinit, hκ]

/-- Matrix stationarity `IsStationary κ π` is equivalent to measure-theoretic kernel invariance
`(envKernelGen (jumpKernel κ)).Invariant π.toMeasure`. -/
theorem isStationary_iff_invariant_envKernel (κ : E → PMF (ℕ × E)) (π : PMF E) :
    IsStationary κ π ↔ (envKernelGen (jumpKernel κ)).Invariant π.toMeasure := by
  have hsing : ∀ i j : E, (envKernelGen (jumpKernel κ) i {j}).toReal = transMat κ i j :=
    fun i j ↦ by
      have hval : envKernelGen (jumpKernel κ) i {j} = ∑' m : ℕ, κ i (m, j) := by
        rw [envKernelGen_def, Kernel.map_apply _ measurable_snd]
        change ((κ i).toMeasure.map Prod.snd) {j} = _
        rw [Measure.map_apply measurable_snd (measurableSet_singleton j),
          PMF.toMeasure_apply _ (measurable_snd (measurableSet_singleton j)), tsum_prod']
        refine tsum_congr fun m ↦ (tsum_eq_single j fun l hlj ↦ ?_).trans ?_
        · simp [Set.indicator, hlj]
        · simp [Set.indicator]
      rw [hval, transMat_apply, ENNReal.tsum_toReal_eq fun m ↦ (κ i).apply_ne_top (m, j)]; rfl
  have hbind : ∀ j : E, ((envKernelGen (jumpKernel κ) ∘ₘ π.toMeasure) {j}).toReal =
      (pmfVec π ᵥ* transMat κ) j := fun j ↦ by
    rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (measurableSet_singleton j),
      tsum_fintype, ENNReal.toReal_sum fun i _ ↦ by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      hsing, Matrix.vecMul, dotProduct, pmfVec_apply]
  refine ⟨fun hπ ↦ Measure.ext_of_singleton fun j ↦ ?_, fun hinv ↦ funext fun j ↦ ?_⟩
  · rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), hbind j, hπ,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), pmfVec_apply]
  · rw [← hbind j, hinv.def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      pmfVec_apply]

/-- Under a stationary initial environment law `π`, the shifted claim-size sequence
`k ↦ claimSize ω (m + k)` for any `1 ≤ m` has the same path distribution on `ℕ → ℕ` as
`k ↦ claimSize ω (1 + k)`. -/
theorem isStationary_claimSize_seq {κ : E → PMF (ℕ × E)} {π : PMF E}
    (hπ : IsStationary κ π) {m : ℕ} (hm : 1 ≤ m) :
    (pathMeasure κ π).map (fun ω k ↦ claimSize ω (m + k)) =
      (pathMeasure κ π).map (fun ω k ↦ claimSize ω (1 + k)) := by
  rw [← pathMeasureGen_jumpKernel_eq_pathMeasure]
  have hinv := (isStationary_iff_invariant_envKernel κ π).mp hπ
  have hgen := isStationary_jump_seq_gen hinv 0 (m - 1)
  have hL : (fun ω : ℕ → ℕ × E ↦ fun k ↦ claimSize ω (m + k)) =
      fun ω k ↦ (ω (k + 1 + (m - 1))).1 := by
    ext ω k; simp only [claimSize_apply]; congr 2; omega
  have hR : (fun ω : ℕ → ℕ × E ↦ fun k ↦ claimSize ω (1 + k)) =
      fun ω k ↦ (ω (k + 1)).1 := by ext ω k; simp [claimSize_apply, Nat.add_comm]
  rw [hL, hR, hgen]

/-- Finite-dimensional stationarity of claim sizes: under a stationary initial distribution `π`, for
every `1 ≤ m` and any tuple `i : Fin (r + 1) → ℕ`, `(C_{1 + i_0}, …, C_{1 + i_r})` and
`(C_{m + i_0}, …, C_{m + i_r})` have identical joint distributions on `Fin (r + 1) → ℕ`. -/
theorem claimSize_jointLaw_eq_of_isStationary {κ : E → PMF (ℕ × E)} {π : PMF E}
    (hπ : IsStationary κ π) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (i : Fin (r + 1) → ℕ) :
    (pathMeasure κ π).map (fun ω s ↦ claimSize ω (1 + i s)) =
      (pathMeasure κ π).map (fun ω s ↦ claimSize ω (m + i s)) := by
  rw [← pathMeasureGen_jumpKernel_eq_pathMeasure]
  exact jump_jointLaw_eq_gen ((isStationary_iff_invariant_envKernel κ π).mp hπ) 0 hm r i

/-- Multi-step marginal environment transition probability `ℙ_i(J_n = j) = (P^n)_{i, j}` under
`statePathMeasure κ i`. -/
theorem statePathMeasure_envState_toReal [DecidableEq E] (κ : E → PMF (ℕ × E))
    (n : ℕ) (i j : E) :
    (statePathMeasure κ i {ω | envState ω n = j}).toReal = (transMat κ ^ n) i j := by
  have heq : {ω : ℕ → ℕ × E | envState ω n = j} =
      ⋃ m : ℕ, {ω | aggClaim ω n = m ∧ envState ω n = j} := by ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint
      fun m : ℕ ↦ {ω : ℕ → ℕ × E | aggClaim ω n = m ∧ envState ω n = j}) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  rw [heq, measure_iUnion hdisj fun m ↦ (measurable_aggClaim n (measurableSet_singleton m)).inter
      (measurable_envState n (measurableSet_singleton j)),
    ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _,
    ← (hasSum_claimMatConv_eq_transMat_pow κ n i j).tsum_eq]
  exact tsum_congr fun m ↦ aggClaim_prob_eq_claimMatConv κ n m i j

private lemma statePathMeasure_delayed_step_toReal [DecidableEq E] (κ : E → PMF (ℕ × E))
    (d c : ℕ) (i j : E) :
    (statePathMeasure κ i {ω | claimSize ω (d + 1) = c ∧ envState ω (d + 1) = j}).toReal =
      (transMat κ ^ d * claimMat κ c) i j := by
  let post : Set (ℕ → ℕ × E) := {ω' | claimSize ω' 1 = c ∧ envState ω' 1 = j}
  have hpost : MeasurableSet post := (measurable_claimSize 1 (measurableSet_singleton c)).inter
    (measurable_envState 1 (measurableSet_singleton j))
  rw [toReal_measure_partition _ (d + 1) Finset.univ (g := fun ω ↦ envState ω d)
    (fun _ _ h ↦ by simp [claimSize_apply, envState_apply, h (d + 1) le_rfl])
    (fun _ _ h ↦ congrArg Prod.snd (h d (by omega))) (fun _ _ ↦ Finset.mem_univ _),
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hset : {ω : ℕ → ℕ × E |
      (claimSize ω (d + 1) = c ∧ envState ω (d + 1) = j) ∧ envState ω d = l} =
      {ω | envState ω d = l} ∩ shiftFrom d ⁻¹' post := by ext ω; simp [post, and_comm]
  rw [hset, statePathMeasure_inter_shiftFrom_preimage_toReal κ i d l
    (fun _ _ h ↦ by simp only [Set.mem_ofPred_eq, envState_apply, h d le_rfl]) (fun _ h ↦ h) hpost,
    statePathMeasure_envState_toReal, statePathMeasure_step_one_toReal]

private lemma list_ofFn_prod_snoc {M : Type*} [Monoid M] {r : ℕ} (f : Fin (r + 1) → M) :
    (List.ofFn f).prod = (List.ofFn fun s : Fin r ↦ f s.castSucc).prod * f (Fin.last r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun s ↦ f s.succ, List.ofFn_succ, List.prod_cons,
      mul_assoc]; rfl

private lemma statePathMeasure_claimSize_tuple_one_envState_toReal [DecidableEq E]
    (κ : E → PMF (ℕ × E)) :
    ∀ (r : ℕ) {i : Fin (r + 1) → ℕ} (_ : i 0 = 0) (_ : StrictMono i)
      (k : Fin (r + 1) → ℕ) (j₀ j₁ : E),
      (statePathMeasure κ j₀
        {ω | (∀ s : Fin (r + 1), claimSize ω (1 + i s) = k s) ∧
          envState ω (1 + i (Fin.last r)) = j₁}).toReal =
        (claimMat κ (k 0) * (List.ofFn fun s : Fin r ↦
          transMat κ ^ (i s.succ - 1 - i s.castSucc) * claimMat κ (k s.succ)).prod) j₀ j₁
  | 0, i, hi0, _, k, j₀, j₁ => by
    have hset : {ω : ℕ → ℕ × E |
        (∀ s : Fin 1, claimSize ω (1 + i s) = k s) ∧ envState ω (1 + i (Fin.last 0)) = j₁} =
        {ω | claimSize ω 1 = k 0 ∧ envState ω 1 = j₁} := by
      ext ω; simp [Fin.forall_fin_one, Fin.last, hi0]
    rw [hset, statePathMeasure_step_one_toReal]; simp
  | r + 1, i, hi0, hmono, k, j₀, j₁ => by
    let i' : Fin (r + 1) → ℕ := fun s ↦ i s.castSucc
    let k' : Fin (r + 1) → ℕ := fun s ↦ k s.castSucc
    let a : ℕ := i' (Fin.last r)
    let b : ℕ := i (Fin.last (r + 1))
    let d : ℕ := b - 1 - a
    have hab : a < b := hmono (Fin.castSucc_lt_last (Fin.last r))
    have htime : (1 + a) + (d + 1) = 1 + b := by omega
    rw [toReal_measure_partition _ (1 + b) Finset.univ (g := fun ω ↦ envState ω (1 + a))
      (fun _ _ h ↦ and_congr
        (forall_congr' fun s ↦ by
          have := hmono.monotone (Fin.le_last s)
          rw [claimSize_apply, claimSize_apply, h (1 + i s) (by omega)])
        (by rw [envState_apply, envState_apply, h (1 + b) le_rfl]))
      (fun _ _ h ↦ congrArg Prod.snd (h (1 + a) (by omega))) (fun _ _ ↦ Finset.mem_univ _),
      list_ofFn_prod_snoc, ← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    let pre : Set (ℕ → ℕ × E) :=
      {ω | (∀ s : Fin (r + 1), claimSize ω (1 + i' s) = k' s) ∧ envState ω (1 + a) = l}
    let post : Set (ℕ → ℕ × E) :=
      {ω' | claimSize ω' (d + 1) = k (Fin.last (r + 1)) ∧ envState ω' (d + 1) = j₁}
    have hpost : MeasurableSet post :=
      (measurable_claimSize (d + 1) (measurableSet_singleton _)).inter
        (measurable_envState (d + 1) (measurableSet_singleton j₁))
    have hset : {ω : ℕ → ℕ × E |
        ((∀ s : Fin (r + 2), claimSize ω (1 + i s) = k s) ∧ envState ω (1 + b) = j₁) ∧
          envState ω (1 + a) = l} = pre ∩ shiftFrom (1 + a) ⁻¹' post := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, pre, post,
        claimSize_shiftFrom_succ, envState_shiftFrom, htime]
      refine ⟨fun ⟨⟨hall, hst⟩, hl⟩ ↦ ⟨⟨fun s ↦ hall s.castSucc, hl⟩, hall (Fin.last (r + 1)), hst⟩,
        fun ⟨⟨hall, hl⟩, hlast, hst⟩ ↦ ⟨⟨fun s ↦ ?_, hst⟩, hl⟩⟩
      rcases Fin.eq_castSucc_or_eq_last s with ⟨s', rfl⟩ | rfl <;> [exact hall s'; exact hlast]
    have hmono' : StrictMono i' := fun _ _ hxy ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hxy)
    have hpre_dep : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ t ≤ 1 + a, ω₁ t = ω₂ t) →
        (ω₁ ∈ pre ↔ ω₂ ∈ pre) := fun _ _ h ↦ and_congr
      (forall_congr' fun s ↦ by
        have : i' s ≤ a := hmono'.monotone (Fin.le_last s)
        rw [claimSize_apply, claimSize_apply, h (1 + i' s) (by omega)])
      (by rw [envState_apply, envState_apply, h (1 + a) le_rfl])
    rw [hset, statePathMeasure_inter_shiftFrom_preimage_toReal κ j₀ (1 + a) l hpre_dep
      (fun _ h ↦ h.2) hpost,
      statePathMeasure_claimSize_tuple_one_envState_toReal κ r hi0 hmono' k' j₀ l,
      statePathMeasure_delayed_step_toReal]
    rfl

/-- Explicit matrix-product formula for stationary finite-dimensional claim probabilities: under a
stationary initial distribution `π`, for every `1 ≤ m`, strictly increasing offsets
`i : Fin (r + 1) → ℕ`, and claim levels `k : Fin (r + 1) → ℕ`,
`ℙ_π(∀ s, C_{m + i_s} = k_s) = π (Λ(k_0) ∏_{s=0}^{r-1} P^{i_{s+1} - 1 - i_s} Λ(k_{s+1})) 1`,
which is independent of `m`. -/
theorem claimSize_tuple_prob_eq_matrix_prod [DecidableEq E] {κ : E → PMF (ℕ × E)} {π : PMF E}
    (hπ : IsStationary κ π) {m : ℕ} (hm : 1 ≤ m) {r : ℕ} {i : Fin (r + 1) → ℕ}
    (hi : StrictMono i) (k : Fin (r + 1) → ℕ) :
    (pathMeasure κ π {ω | ∀ s : Fin (r + 1), claimSize ω (m + i s) = k s}).toReal =
      pmfVec π ᵥ* (claimMat κ (k 0) *
        (List.ofFn fun s : Fin r ↦
          transMat κ ^ (i s.succ - 1 - i s.castSucc) * claimMat κ (k s.succ)).prod) ⬝ᵥ 1 := by
  let i₀ : Fin (r + 1) → ℕ := fun s ↦ i s - i 0
  have hi₀_zero : i₀ 0 = 0 := Nat.sub_self (i 0)
  have hi₀_mono : StrictMono i₀ := fun a b hab ↦ by
    have := hi.monotone (Fin.zero_le a); have := hi hab; dsimp only [i₀]; omega
  have hlaw := claimSize_jointLaw_eq_of_isStationary hπ (show 1 ≤ m + i 0 by omega) r i₀
  have hprob_eq : pathMeasure κ π {ω | ∀ s : Fin (r + 1), claimSize ω (m + i s) = k s} =
      pathMeasure κ π {ω | ∀ s : Fin (r + 1), claimSize ω (1 + i₀ s) = k s} := by
    have hpre_m : {ω : ℕ → ℕ × E | ∀ s : Fin (r + 1), claimSize ω (m + i s) = k s} =
        (fun ω s ↦ claimSize ω ((m + i 0) + i₀ s)) ⁻¹' {k} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, i₀]
      exact forall_congr' fun s ↦ by
        have := hi.monotone (Fin.zero_le s)
        rw [show (m + i 0) + (i s - i 0) = m + i s by omega]
    have hpre_1 : {ω : ℕ → ℕ × E | ∀ s : Fin (r + 1), claimSize ω (1 + i₀ s) = k s} =
        (fun ω s ↦ claimSize ω (1 + i₀ s)) ⁻¹' {k} := by ext ω; simp [funext_iff]
    rw [hpre_m, hpre_1,
      ← Measure.map_apply (measurable_pi_iff.mpr fun _ ↦ measurable_claimSize _)
        (measurableSet_singleton k),
      ← Measure.map_apply (measurable_pi_iff.mpr fun _ ↦ measurable_claimSize _)
        (measurableSet_singleton k), hlaw]
  rw [hprob_eq, toReal_measure_partition _ (1 + i₀ (Fin.last r)) Finset.univ
    (g := fun ω ↦ envState ω (1 + i₀ (Fin.last r)))
    (fun _ _ h ↦ forall_congr' fun s ↦ by
      have := hi₀_mono.monotone (Fin.le_last s)
      simp [claimSize_apply, h (1 + i₀ s) (by omega)])
    (fun _ _ h ↦ congrArg Prod.snd (h _ le_rfl)) (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [pathMeasure_eq_sum_statePathMeasure,
    statePathMeasure_claimSize_tuple_one_envState_toReal κ r hi₀_zero hi₀_mono k]
  have hdiff : (List.ofFn fun s : Fin r ↦
      transMat κ ^ (i₀ s.succ - 1 - i₀ s.castSucc) * claimMat κ (k s.succ)) =
      (List.ofFn fun s : Fin r ↦
        transMat κ ^ (i s.succ - 1 - i s.castSucc) * claimMat κ (k s.succ)) := by
    congr 1; ext s
    have := hi.monotone (Fin.zero_le s.castSucc); have := hi (Fin.castSucc_lt_succ (i := s))
    rw [show i₀ s.succ - 1 - i₀ s.castSucc = i s.succ - 1 - i s.castSucc by dsimp only [i₀]; omega]
  rw [hdiff]; simp [dotProduct, Matrix.vecMul, mul_one]

end CompoundMarkovBinomialStationarity

/-! ### 2. Raney's cycle lemma, cyclic claim exchangeability, and repaired ballot theorems -/

section RaneyAndBallotTheorems

/-- Cyclic rotation `r ↦ c ((r + s) mod n)` of a finite word `c : Fin n → ℕ` by `s : Fin n`. -/
def cyclicShiftWord {n : ℕ} (s : Fin n) (c : Fin n → ℕ) : Fin n → ℕ :=
  fun r ↦ c ⟨(r.1 + s.1) % n, Nat.mod_lt _ r.pos⟩

/-- Unfolding identity for `cyclicShiftWord`. -/
theorem cyclicShiftWord_def {n : ℕ} (s : Fin n) (c : Fin n → ℕ) :
    cyclicShiftWord s c = fun r ↦ c ⟨(r.1 + s.1) % n, Nat.mod_lt _ r.pos⟩ := rfl

/-- Coordinate evaluation of `cyclicShiftWord`. -/
@[simp, grind =]
theorem cyclicShiftWord_apply {n : ℕ} (s : Fin n) (c : Fin n → ℕ) (r : Fin n) :
    cyclicShiftWord s c r = c ⟨(r.1 + s.1) % n, Nat.mod_lt _ r.pos⟩ := rfl

/-- Prefix sum `∑_{r < k} w r` of the first `k` letters of a word `w : Fin n → ℕ`. -/
def wordPartialSum {n : ℕ} (w : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), w r

/-- Unfolding identity for `wordPartialSum`. -/
theorem wordPartialSum_def {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    wordPartialSum w k = ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), w r := rfl

private lemma wordPartialSum_zero {n : ℕ} (w : Fin n → ℕ) : wordPartialSum w 0 = 0 := by
  simp [wordPartialSum]

private lemma wordPartialSum_succ_of_lt {n : ℕ} (w : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    wordPartialSum w (k + 1) = wordPartialSum w k + w ⟨k, hk⟩ := by
  have hfilt : Finset.univ.filter (fun r : Fin n ↦ r.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin n ↦ r.1 < k)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [wordPartialSum, wordPartialSum, hfilt, Finset.sum_insert (by simp), add_comm]

private lemma wordPartialSum_self {n : ℕ} (w : Fin n → ℕ) :
    wordPartialSum w n = ∑ r : Fin n, w r := by
  rw [wordPartialSum, Finset.filter_true_of_mem fun r _ ↦ r.2]

private def cyclicShiftEquiv {n : ℕ} (s : Fin n) : Equiv.Perm (Fin n) where
  toFun r := ⟨(r.1 + s.1) % n, Nat.mod_lt _ s.pos⟩
  invFun r := ⟨(r.1 + (n - s.1)) % n, Nat.mod_lt _ s.pos⟩
  left_inv r := by
    ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r.1 + s.1 + (n - s.1) = r.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
  right_inv r := by
    ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r.1 + (n - s.1) + s.1 = r.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt r.2]

private lemma sum_cyclicShiftWord {n : ℕ} (s : Fin n) (c : Fin n → ℕ) :
    ∑ r : Fin n, cyclicShiftWord s c r = ∑ r : Fin n, c r :=
  Fintype.sum_equiv (cyclicShiftEquiv s) _ _ fun _ ↦ rfl

private def periodicSurplus {n : ℕ} (hn : 0 < n) (c : Fin n → ℕ) : ℕ → ℤ
  | 0 => 0
  | t + 1 => periodicSurplus hn c t + 1 - (c ⟨t % n, Nat.mod_lt _ hn⟩ : ℤ)

private lemma periodicSurplus_add_sub {n : ℕ} (hn : 0 < n) (c : Fin n → ℕ) (s : Fin n) :
    ∀ {k : ℕ}, k ≤ n → periodicSurplus hn c (s.1 + k) - periodicSurplus hn c s.1 =
      (k : ℤ) - (wordPartialSum (cyclicShiftWord s c) k : ℤ)
  | 0, _ => by simp [wordPartialSum_zero]
  | k + 1, hk => by
    have hlt : k < n := Nat.lt_of_succ_le hk
    have ih := periodicSurplus_add_sub hn c s hlt.le
    rw [Nat.add_succ, wordPartialSum_succ_of_lt _ hlt]
    change (periodicSurplus hn c (s.1 + k) + 1 -
        (c ⟨(s.1 + k) % n, Nat.mod_lt _ hn⟩ : ℤ)) - periodicSurplus hn c s.1 = _
    have hc : c ⟨(s.1 + k) % n, Nat.mod_lt _ hn⟩ = cyclicShiftWord s c ⟨k, hlt⟩ := by
      simp [cyclicShiftWord_apply, Nat.add_comm]
    rw [hc]; push_cast; linarith

private lemma periodicSurplus_add_period {n : ℕ} (hn : 0 < n) (c : Fin n → ℕ) :
    ∀ t : ℕ, periodicSurplus hn c (t + n) =
      periodicSurplus hn c t + ((n : ℤ) - (∑ r : Fin n, c r : ℕ))
  | 0 => by
    have h0 := periodicSurplus_add_sub hn c ⟨0, hn⟩ le_rfl
    simpa only [zero_add, periodicSurplus, sub_zero, wordPartialSum_self, sum_cyclicShiftWord]
      using h0
  | t + 1 => by
    have ih := periodicSurplus_add_period hn c t
    rw [show t + 1 + n = (t + n) + 1 by omega]
    change periodicSurplus hn c (t + n) + 1 - (c ⟨(t + n) % n, Nat.mod_lt _ hn⟩ : ℤ) =
      (periodicSurplus hn c t + 1 - (c ⟨t % n, Nat.mod_lt _ hn⟩ : ℤ)) + _
    rw [show (⟨(t + n) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨t % n, Nat.mod_lt _ hn⟩ from
      Fin.ext (Nat.add_mod_right t n), ih]; ring

/-- Decidability of the strict ballot condition over cyclic rotations `cyclicShiftWord s c`. -/
instance instDecidableStrictBallotShift {n : ℕ} (c : Fin n → ℕ) :
    DecidablePred (fun s : Fin n ↦
      ∀ k ∈ Finset.Ioc 0 n, (wordPartialSum (cyclicShiftWord s c) k : ℤ) - (k : ℤ) < 0) :=
  fun _ ↦ inferInstance

/-- **Discrete Raney Cycle Lemma**: for any `0 < n` and word `c : Fin n → ℕ` with total sum
`∑ r, c r = m` and `m < n`, exactly `n - m` cyclic rotations `cyclicShiftWord s c` (`s : Fin n`)
satisfy `∀ k ∈ Ioc 0 n, wordPartialSum (cyclicShiftWord s c) k - k < 0`. -/
theorem card_strictBallotRotations {n m : ℕ} (hn : 0 < n) (c : Fin n → ℕ)
    (hsum : ∑ r : Fin n, c r = m) (hmn : m < n) :
    (Finset.univ.filter fun s : Fin n ↦
      ∀ k ∈ Finset.Ioc 0 n, (wordPartialSum (cyclicShiftWord s c) k : ℤ) - (k : ℤ) < 0).card =
      n - m := by
  classical
  let u : ℕ → ℤ := periodicSurplus hn c
  have hu_period : ∀ t : ℕ, u (t + n) = u t + ((n : ℤ) - (m : ℤ)) := fun t ↦ by
    simpa [u, hsum] using periodicSurplus_add_period hn c t
  have hu_skip : ∀ t : ℕ, u (t + 1) ≤ u t + 1 := fun t ↦ by
    dsimp only [u]; change periodicSurplus hn c t + 1 - (c ⟨t % n, Nat.mod_lt _ hn⟩ : ℤ) ≤ _; omega
  have hIcc_ne : (Finset.Icc 0 n).Nonempty := ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
  let M : ℕ → ℤ := fun t ↦ (Finset.Icc 0 n).inf' hIcc_ne fun k ↦ u (t + k)
  have hM_period : M n = M 0 + ((n : ℤ) - (m : ℤ)) := by
    have hshift : ∀ k : ℕ, u (n + k) = u (0 + k) + ((n : ℤ) - (m : ℤ)) := fun k ↦ by
      rw [zero_add, Nat.add_comm n k, hu_period k]
    refine le_antisymm ?_ ?_
    · rw [← sub_le_iff_le_add]; refine Finset.le_inf' hIcc_ne _ fun k hk ↦ ?_
      linarith [Finset.inf'_le (f := fun j ↦ u (n + j)) hk, hshift k]
    · refine Finset.le_inf' hIcc_ne _ fun k hk ↦ ?_
      linarith [Finset.inf'_le (f := fun j ↦ u (0 + j)) hk, hshift k]
  have hM_rec : ∀ t : ℕ, M t = min (u t) (M (t + 1)) := fun t ↦ by
    refine le_antisymm (le_min ?_ ?_) (Finset.le_inf' hIcc_ne _ fun k hk ↦ ?_)
    · simpa only [Nat.add_zero] using Finset.inf'_le (f := fun k ↦ u (t + k))
        (Finset.left_mem_Icc.mpr (Nat.zero_le n))
    · refine Finset.le_inf' hIcc_ne _ fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      rcases lt_or_eq_of_le hj.2 with hlt | hjeq
      · simpa only [Nat.add_assoc, Nat.add_comm 1 j] using
          Finset.inf'_le (f := fun k ↦ u (t + k)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · rw [hjeq]
        have hle1 : M t ≤ u (t + 1) :=
          Finset.inf'_le (f := fun k ↦ u (t + k)) (Finset.mem_Icc.mpr ⟨by omega, hn⟩)
        have := hu_period (t + 1); omega
    · rcases k with _ | j
      · simp
      · simp only [Finset.mem_Icc] at hk
        have hmem : j ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hle : M (t + 1) ≤ u ((t + 1) + j) :=
          Finset.inf'_le (f := fun r ↦ u ((t + 1) + r)) hmem
        rw [show t + (j + 1) = (t + 1) + j by omega]
        exact (min_le_right (u t) (M (t + 1))).trans hle
  have hM_step : ∀ t : ℕ, M (t + 1) - M t =
      if ∀ k ∈ Finset.Ioc 0 n, u t < u (t + k) then 1 else 0 := fun t ↦ by
    have hiff : u t < M (t + 1) ↔ ∀ k ∈ Finset.Ioc 0 n, u t < u (t + k) := by
      rw [Finset.lt_inf'_iff]; refine ⟨fun h k hk ↦ ?_, fun h j hj ↦ ?_⟩
      · simp only [Finset.mem_Ioc] at hk
        simpa only [show t + 1 + (k - 1) = t + k by omega] using
          h (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · simp only [Finset.mem_Icc] at hj
        rcases lt_or_eq_of_le hj.2 with hlt | hjeq
        · simpa only [show t + 1 + j = t + (j + 1) by omega] using
            h (j + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        · rw [hjeq]; have := h 1 (Finset.mem_Ioc.mpr ⟨by omega, hn⟩)
          have := hu_period (t + 1); omega
    split_ifs with hall
    · have hlt := hiff.mpr hall
      have hmin : M t = u t := by rw [hM_rec t, min_eq_left hlt.le]
      have hle_next : M (t + 1) ≤ u (t + 1) := by
        simpa only [Nat.add_zero] using Finset.inf'_le (f := fun k ↦ u (t + 1 + k))
          (Finset.left_mem_Icc.mpr (Nat.zero_le n))
      have := hu_skip t; omega
    · have hmin : M t = M (t + 1) := by
        rw [hM_rec t, min_eq_right (not_lt.mp fun hlt ↦ hall (hiff.mp hlt))]
      omega
  have hcond_eq : ∀ s : Fin n, (∀ k ∈ Finset.Ioc 0 n, u s.1 < u (s.1 + k)) ↔
      (∀ k ∈ Finset.Ioc 0 n, (wordPartialSum (cyclicShiftWord s c) k : ℤ) - (k : ℤ) < 0) :=
    fun s ↦ forall₂_congr fun k hk ↦ by
      have hsub := periodicSurplus_add_sub hn c s (Finset.mem_Ioc.mp hk).2
      change u (s.1 + k) - u s.1 = _ at hsub; omega
  have hcard_int : ((Finset.univ.filter fun s : Fin n ↦
      ∀ k ∈ Finset.Ioc 0 n,
        (wordPartialSum (cyclicShiftWord s c) k : ℤ) - (k : ℤ) < 0).card : ℤ) =
      (n : ℤ) - (m : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    calc (∑ s : Fin n, ((if ∀ k ∈ Finset.Ioc 0 n,
            (wordPartialSum (cyclicShiftWord s c) k : ℤ) - (k : ℤ) < 0
          then 1 else 0 : ℕ) : ℤ))
        = ∑ s : Fin n, (M (s.1 + 1) - M s.1) := Finset.sum_congr rfl fun s _ ↦ by
          rw [hM_step s.1]; simp only [hcond_eq s]; split_ifs <;> rfl
      _ = (n : ℤ) - (m : ℤ) := by
          rw [Fin.sum_univ_eq_sum_range (fun t ↦ M (t + 1) - M t) n,
            Finset.sum_range_sub M n, hM_period]; ring
  omega

private def IsStrictBallotWord {n : ℕ} (c : Fin n → ℕ) : Prop :=
  ∀ k ∈ Finset.Ioc 0 n, (wordPartialSum c k : ℤ) - (k : ℤ) < 0

private instance instDecidablePredIsStrictBallotWord {n : ℕ} :
    DecidablePred (IsStrictBallotWord (n := n)) :=
  fun _ ↦ by unfold IsStrictBallotWord; infer_instance

private def wordsWithSum (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter fun c ↦ ∑ r : Fin n, c r = m

private lemma mem_wordsWithSum {n m : ℕ} {c : Fin n → ℕ} :
    c ∈ wordsWithSum n m ↔ ∑ r : Fin n, c r = m := by
  simp only [wordsWithSum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum r
  have := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r); omega

private lemma sum_strictBallotWord_of_cyclicInvariant {n m : ℕ} (hn : 0 < n)
    (f : (Fin n → ℕ) → ℝ)
    (hinv : ∀ c ∈ wordsWithSum n m, ∀ s : Fin n, f (cyclicShiftWord s c) = f c) :
    ∑ c ∈ (wordsWithSum n m).filter IsStrictBallotWord, f c =
      (if m < n then 1 - (m : ℝ) / n else 0) * ∑ c ∈ wordsWithSum n m, f c := by
  by_cases hmn : m < n
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmn hnot]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hshift_sum : ∀ s : Fin n,
        ∑ c ∈ (wordsWithSum n m).filter IsStrictBallotWord, f c =
          ∑ c ∈ wordsWithSum n m,
            (if IsStrictBallotWord (cyclicShiftWord s c) then (1 : ℝ) else 0) * f c := fun s ↦ by
      rw [Finset.sum_filter]
      let e : Equiv.Perm (Fin n) := cyclicShiftEquiv s
      have he : ∀ c : Fin n → ℕ, cyclicShiftWord s c = c ∘ e := fun _ ↦ rfl
      let sinv : Fin n := ⟨(n - s.1) % n, Nat.mod_lt _ hn⟩
      have hsinv : ∀ c : Fin n → ℕ, cyclicShiftWord sinv c = c ∘ e.symm := fun c ↦ by
        ext r; simp only [cyclicShiftWord_apply, Function.comp_apply, e, cyclicShiftEquiv]
        congr 1; ext; simp [sinv, Nat.add_mod]
      have hback : ∀ c : Fin n → ℕ, cyclicShiftWord s (cyclicShiftWord sinv c) = c := fun c ↦ by
        rw [he, hsinv, Function.comp_assoc, e.symm_comp_self, Function.comp_id]
      have hfwd : ∀ c : Fin n → ℕ, cyclicShiftWord sinv (cyclicShiftWord s c) = c := fun c ↦ by
        rw [hsinv, he, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
      have hmem_s : ∀ {w : Fin n → ℕ}, w ∈ wordsWithSum n m →
          ∀ t, cyclicShiftWord t w ∈ wordsWithSum n m :=
        fun hw _ ↦ mem_wordsWithSum.mpr ((sum_cyclicShiftWord _ _).trans (mem_wordsWithSum.mp hw))
      refine Finset.sum_bij (fun c _ ↦ cyclicShiftWord sinv c) (fun _ hc ↦ hmem_s hc sinv)
        (fun c₁ _ c₂ _ hq ↦ by rw [← hback c₁, ← hback c₂, hq])
        (fun c hc ↦ ⟨cyclicShiftWord s c, hmem_s hc s, hfwd c⟩) fun c hc ↦ ?_
      have hf_eq := hinv (cyclicShiftWord sinv c) (hmem_s hc sinv) s
      rw [hback c] at hf_eq ⊢; rw [hf_eq]; split_ifs <;> ring
    have hmul : (n : ℝ) * ∑ c ∈ (wordsWithSum n m).filter IsStrictBallotWord, f c =
        ((n - m : ℕ) : ℝ) * ∑ c ∈ wordsWithSum n m, f c := by
      calc (n : ℝ) * ∑ c ∈ (wordsWithSum n m).filter IsStrictBallotWord, f c
          = ∑ _s : Fin n, ∑ c ∈ (wordsWithSum n m).filter IsStrictBallotWord, f c := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ c ∈ wordsWithSum n m,
              (∑ s : Fin n, if IsStrictBallotWord (cyclicShiftWord s c) then (1 : ℝ) else 0) *
                f c := by
            rw [Finset.sum_congr rfl fun s _ ↦ hshift_sum s, Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ c ∈ wordsWithSum n m, ((n - m : ℕ) : ℝ) * f c := Finset.sum_congr rfl fun c hc ↦ by
            have hfilt : (Finset.univ.filter fun s : Fin n ↦
                IsStrictBallotWord (cyclicShiftWord s c)) = Finset.univ.filter fun s : Fin n ↦
                  ∀ k ∈ Finset.Ioc 0 n,
                    (wordPartialSum (cyclicShiftWord s c) k : ℤ) - (k : ℤ) < 0 := by
              ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
            have hsum1 : (∑ s : Fin n,
                if IsStrictBallotWord (cyclicShiftWord s c) then (1 : ℝ) else 0) =
                ((Finset.univ.filter fun s : Fin n ↦
                  IsStrictBallotWord (cyclicShiftWord s c)).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
            rw [hsum1, hfilt, card_strictBallotRotations hn c (mem_wordsWithSum.mp hc) hmn]
        _ = ((n - m : ℕ) : ℝ) * ∑ c ∈ wordsWithSum n m, f c := (Finset.mul_sum _ _ _).symm
    have hrat : (1 - (m : ℝ) / n) = ((n - m : ℕ) : ℝ) / n := by
      rw [Nat.cast_sub hmn.le, sub_div, div_self hn_ne]
    rw [hrat, div_mul_eq_mul_div, eq_div_iff hn_ne, mul_comm _ (n : ℝ)]; exact hmul
  · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hmn, zero_mul]
    have hempty : (wordsWithSum n m).filter IsStrictBallotWord = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro c hc hbal
      have hlt := hbal n (Finset.mem_Ioc.mpr ⟨hn, le_rfl⟩)
      rw [wordPartialSum_self, mem_wordsWithSum.mp hc] at hlt; omega
    rw [hempty, Finset.sum_empty]

/-- Ordered claim-matrix product `Λ(c_0) Λ(c_1) ⋯ Λ(c_{n-1})` along a claim word `c : Fin n → ℕ`. -/
noncomputable def claimWordMat {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) {n : ℕ} (c : Fin n → ℕ) : Matrix E E ℝ :=
  (List.ofFn fun r : Fin n ↦ claimMat κ (c r)).prod

/-- Unfolding identity for `claimWordMat`. -/
theorem claimWordMat_def {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) {n : ℕ} (c : Fin n → ℕ) :
    claimWordMat κ c = (List.ofFn fun r : Fin n ↦ claimMat κ (c r)).prod := rfl

private lemma list_ofFn_cyclicShift {α : Type*} {n : ℕ} (s : Fin n) (g : Fin n → α) :
    List.ofFn (fun r : Fin n ↦ g ⟨(r.1 + s.1) % n, Nat.mod_lt _ r.pos⟩) =
      (List.ofFn g).drop s.1 ++ (List.ofFn g).take s.1 := by
  apply List.ext_getElem
  · simp [Nat.le_of_lt s.2]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1; rw [List.getElem_ofFn]
    by_cases hlt : i < n - s.1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_drop, List.getElem_ofFn]
      congr 1; ext; dsimp only; rw [Nat.add_comm s.1 i, Nat.mod_eq_of_lt (by omega)]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_ofFn]
      congr 1; ext; simp only [List.length_drop, List.length_ofFn]
      rw [show i + s.1 = (i - (n - s.1)) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

/-- Matrix trace of `claimWordMat κ c` is invariant under every cyclic word rotation
`cyclicShiftWord s c`. -/
theorem trace_claimWordMat_cyclicShiftWord {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) {n : ℕ} (s : Fin n) (c : Fin n → ℕ) :
    Matrix.trace (claimWordMat κ (cyclicShiftWord s c)) = Matrix.trace (claimWordMat κ c) := by
  let L : List (Matrix E E ℝ) := List.ofFn fun r : Fin n ↦ claimMat κ (c r)
  have hrot : List.ofFn (fun r : Fin n ↦ claimMat κ (cyclicShiftWord s c r)) =
      L.drop s.1 ++ L.take s.1 := list_ofFn_cyclicShift s fun r ↦ claimMat κ (c r)
  have hprod : L.prod = (L.take s.1).prod * (L.drop s.1).prod := by
    rw [← List.prod_append, List.take_append_drop]
  rw [claimWordMat_def, claimWordMat_def, hrot]
  change Matrix.trace (L.drop s.1 ++ L.take s.1).prod = Matrix.trace L.prod
  rw [List.prod_append, hprod, Matrix.trace_mul_comm]

private lemma aggClaim_eq_wordPartialSum_of_claimWord {E' : Type*} {n : ℕ} {ω : ℕ → ℕ × E'}
    {c : Fin n → ℕ} (hc : ∀ r : Fin n, claimSize ω (r.1 + 1) = c r) :
    ∀ {k : ℕ}, k ≤ n → aggClaim ω k = wordPartialSum c k
  | 0, _ => by simp [wordPartialSum_zero]
  | k + 1, hk => by
    have hlt : k < n := Nat.lt_of_succ_le hk
    rw [aggClaim_succ, aggClaim_eq_wordPartialSum_of_claimWord hc hlt.le,
      wordPartialSum_succ_of_lt c hlt, hc ⟨k, hlt⟩]

private lemma toReal_measure_aggClaim_words {E' : Type*} [Countable E'] [MeasurableSpace E']
    [DiscreteMeasurableSpace E'] (μ : Measure (ℕ → ℕ × E')) [IsFiniteMeasure μ]
    (n m : ℕ) {Q : (ℕ → ℕ × E') → Prop}
    (hQ : ∀ ω₁ ω₂ : ℕ → ℕ × E', (∀ t ≤ n, ω₁ t = ω₂ t) → (Q ω₁ ↔ Q ω₂)) :
    (μ {ω | aggClaim ω n = m ∧ Q ω}).toReal = ∑ c ∈ wordsWithSum n m,
      (μ {ω | (∀ r : Fin n, claimSize ω (r.1 + 1) = c r) ∧ Q ω}).toReal := by
  have hagg : ∀ ω : ℕ → ℕ × E', aggClaim ω n = ∑ r : Fin n, claimSize ω (r.1 + 1) := fun ω ↦ by
    simpa only [wordPartialSum_self] using
      aggClaim_eq_wordPartialSum_of_claimWord (c := fun r : Fin n ↦ claimSize ω (r.1 + 1))
        (fun _ ↦ rfl) le_rfl
  rw [toReal_measure_partition μ n (wordsWithSum n m)
    (g := fun ω (r : Fin n) ↦ claimSize ω (r.1 + 1))
    (fun ω₁ ω₂ h ↦ and_congr
      (by
        have hsum : (∑ r : Fin n, claimSize ω₁ (r.1 + 1)) = ∑ r : Fin n, claimSize ω₂ (r.1 + 1) :=
          Finset.sum_congr rfl fun r _ ↦ congrArg Prod.fst (h (r.1 + 1) (by omega))
        rw [hagg ω₁, hagg ω₂, hsum]) (hQ ω₁ ω₂ h))
    (fun _ _ h ↦ funext fun r ↦ congrArg Prod.fst (h (r.1 + 1) (by omega)))
    (fun ω ⟨hm', _⟩ ↦ mem_wordsWithSum.mpr (by rwa [← hagg]))]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  congr 2; ext ω; simp only [Set.mem_ofPred_eq, funext_iff]
  refine ⟨fun ⟨⟨_, hq⟩, hcw⟩ ↦ ⟨hcw, hq⟩, fun ⟨hcw, hq⟩ ↦ ⟨⟨?_, hq⟩, hcw⟩⟩
  rw [aggClaim_eq_wordPartialSum_of_claimWord hcw le_rfl, wordPartialSum_self,
    mem_wordsWithSum.mp hc]

private lemma toReal_measure_ballot_words {E' : Type*} [Countable E'] [MeasurableSpace E']
    [DiscreteMeasurableSpace E'] (μ : Measure (ℕ → ℕ × E')) [IsFiniteMeasure μ]
    (n m : ℕ) {Q : (ℕ → ℕ × E') → Prop}
    (hQ : ∀ ω₁ ω₂ : ℕ → ℕ × E', (∀ t ≤ n, ω₁ t = ω₂ t) → (Q ω₁ ↔ Q ω₂)) :
    (μ {ω | (∀ k ∈ Finset.Ioc 0 n, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧
      aggClaim ω n = m ∧ Q ω}).toReal =
      ∑ c ∈ (wordsWithSum n m).filter IsStrictBallotWord,
        (μ {ω | (∀ r : Fin n, claimSize ω (r.1 + 1) = c r) ∧ Q ω}).toReal := by
  have hagg_dep : ∀ ω₁ ω₂ : ℕ → ℕ × E', (∀ t ≤ n, ω₁ t = ω₂ t) →
      ∀ k ≤ n, aggClaim ω₁ k = aggClaim ω₂ k := fun _ _ h k hk ↦
    Finset.sum_congr rfl fun r hr ↦ congrArg Prod.fst (h r ((Finset.mem_Icc.mp hr).2.trans hk))
  rw [toReal_measure_partition μ n ((wordsWithSum n m).filter IsStrictBallotWord)
    (P := fun ω ↦ (∀ k ∈ Finset.Ioc 0 n, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧
      aggClaim ω n = m ∧ Q ω)
    (g := fun ω (r : Fin n) ↦ claimSize ω (r.1 + 1))
    (fun ω₁ ω₂ h ↦ and_congr
      (forall₂_congr fun k hk ↦ by rw [hagg_dep ω₁ ω₂ h k (Finset.mem_Ioc.mp hk).2])
      (and_congr (by rw [hagg_dep ω₁ ω₂ h n le_rfl]) (hQ ω₁ ω₂ h)))
    (fun _ _ h ↦ funext fun r ↦ congrArg Prod.fst (h (r.1 + 1) (by omega)))
    (fun ω ⟨hbal, hm', _⟩ ↦ Finset.mem_filter.mpr ⟨mem_wordsWithSum.mpr (by
        have := aggClaim_eq_wordPartialSum_of_claimWord
          (c := fun r : Fin n ↦ claimSize ω (r.1 + 1)) (fun _ ↦ rfl) le_rfl
        rw [wordPartialSum_self, hm'] at this; exact this.symm),
      fun k hk ↦ by
        rw [← aggClaim_eq_wordPartialSum_of_claimWord (fun _ ↦ rfl) (Finset.mem_Ioc.mp hk).2]
        exact hbal k hk⟩)]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  obtain ⟨hsum, hbal⟩ := Finset.mem_filter.mp hc
  congr 2; ext ω; simp only [Set.mem_ofPred_eq, funext_iff]
  refine ⟨fun ⟨⟨_, _, hq⟩, hcw⟩ ↦ ⟨hcw, hq⟩, fun ⟨hcw, hq⟩ ↦ ⟨⟨fun k hk ↦ ?_, ?_, hq⟩, hcw⟩⟩
  · rw [aggClaim_eq_wordPartialSum_of_claimWord hcw (Finset.mem_Ioc.mp hk).2]; exact hbal k hk
  · rw [aggClaim_eq_wordPartialSum_of_claimWord hcw le_rfl, wordPartialSum_self,
      mem_wordsWithSum.mp hsum]

section WordProbabilities

variable {E : Type*} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- Joint probability of observing claim word `c : Fin n → ℕ` and terminal state `J_n = j` from
initial state `J_0 = i` equals `claimWordMat κ c i j`. -/
theorem statePathMeasure_claimWord_envState_toReal [DecidableEq E] (κ : E → PMF (ℕ × E))
    (i j : E) :
    ∀ {n : ℕ} (c : Fin n → ℕ),
      (statePathMeasure κ i
        {ω | (∀ r : Fin n, claimSize ω (r.1 + 1) = c r) ∧ envState ω n = j}).toReal =
        claimWordMat κ c i j
  | 0, c => by
    have hset : {ω : ℕ → ℕ × E |
        (∀ r : Fin 0, claimSize ω (r.1 + 1) = c r) ∧ envState ω 0 = j} =
        {ω | envState ω 0 = j} := by ext ω; simp
    rw [hset, statePathMeasure_envState_zero_toReal, claimWordMat_def]
    by_cases hij : i = j <;> simp [hij]
  | n + 1, c => by
    let c' : Fin n → ℕ := fun r ↦ c r.castSucc
    let post : Set (ℕ → ℕ × E) := {ω' | claimSize ω' 1 = c (Fin.last n) ∧ envState ω' 1 = j}
    have hpost : MeasurableSet post := (measurable_claimSize 1 (measurableSet_singleton _)).inter
      (measurable_envState 1 (measurableSet_singleton j))
    rw [toReal_measure_partition _ (n + 1) Finset.univ (g := fun ω ↦ envState ω n)
      (fun _ _ h ↦ and_congr
        (forall_congr' fun r ↦ by rw [claimSize_apply, claimSize_apply, h (r.1 + 1) (by omega)])
        (by rw [envState_apply, envState_apply, h (n + 1) le_rfl]))
      (fun _ _ h ↦ congrArg Prod.snd (h n (by omega))) (fun _ _ ↦ Finset.mem_univ _),
      claimWordMat_def, list_ofFn_prod_snoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    let pre : Set (ℕ → ℕ × E) :=
      {ω | (∀ r : Fin n, claimSize ω (r.1 + 1) = c' r) ∧ envState ω n = l}
    have hset : {ω : ℕ → ℕ × E |
        ((∀ r : Fin (n + 1), claimSize ω (r.1 + 1) = c r) ∧ envState ω (n + 1) = j) ∧
          envState ω n = l} = pre ∩ shiftFrom n ⁻¹' post := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, pre, post,
        claimSize_shiftFrom_succ, envState_shiftFrom]
      refine ⟨fun ⟨⟨hall, hst⟩, hl⟩ ↦ ⟨⟨fun r ↦ hall r.castSucc, hl⟩, hall (Fin.last n), hst⟩,
        fun ⟨⟨hall, hl⟩, hlast, hst⟩ ↦ ⟨⟨fun r ↦ ?_, hst⟩, hl⟩⟩
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl <;> [exact hall r'; exact hlast]
    have hpre_dep : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ t ≤ n, ω₁ t = ω₂ t) →
        (ω₁ ∈ pre ↔ ω₂ ∈ pre) := fun _ _ h ↦ and_congr
      (forall_congr' fun r ↦ by rw [claimSize_apply, claimSize_apply, h (r.1 + 1) (by omega)])
      (by rw [envState_apply, envState_apply, h n le_rfl])
    rw [hset, statePathMeasure_inter_shiftFrom_preimage_toReal κ i n l hpre_dep (fun _ h ↦ h.2)
      hpost, statePathMeasure_claimWord_envState_toReal κ i l c', claimWordMat_def,
      statePathMeasure_step_one_toReal]

/-- Marginal finite-horizon claim-word probability
`ℙ_ν(∀ r < n, C_{r+1} = c_r) = ν (claimWordMat κ c) 1`. -/
theorem pathMeasure_claimWord_toReal [DecidableEq E] (κ : E → PMF (ℕ × E)) (ν : PMF E)
    {n : ℕ} (c : Fin n → ℕ) :
    (pathMeasure κ ν {ω | ∀ r : Fin n, claimSize ω (r.1 + 1) = c r}).toReal =
      pmfVec ν ᵥ* claimWordMat κ c ⬝ᵥ 1 := by
  rw [toReal_measure_partition _ n Finset.univ (g := fun ω ↦ envState ω n)
    (fun _ _ h ↦ forall_congr' fun r ↦ by simp [claimSize_apply, h (r.1 + 1) (by omega)])
    (fun _ _ h ↦ congrArg Prod.snd (h n le_rfl)) (fun _ _ ↦ Finset.mem_univ _)]
  simp_rw [pathMeasure_eq_sum_statePathMeasure, statePathMeasure_claimWord_envState_toReal]
  simp [dotProduct, Matrix.vecMul, mul_one]

private lemma claimMatConv_eq_sum_claimWordMat [DecidableEq E] (κ : E → PMF (ℕ × E)) (n m : ℕ) :
    claimMatConv κ n m = ∑ c ∈ wordsWithSum n m, claimWordMat κ c := by
  ext i j
  rw [← aggClaim_prob_eq_claimMatConv, Matrix.sum_apply,
    toReal_measure_aggClaim_words _ n m fun _ _ h ↦ by
      rw [envState_apply, envState_apply, h n le_rfl]]
  exact Finset.sum_congr rfl fun c _ ↦ statePathMeasure_claimWord_envState_toReal κ i j c

/-- Cyclic claim-exchangeability condition at horizon `n`: the joint distribution of
`(C_1, …, C_n)` under `pathMeasure κ ν` is invariant under all cyclic shifts `cyclicShiftWord s`. -/
def IsCyclicallyExchangeableClaims (κ : E → PMF (ℕ × E)) (ν : PMF E) (n : ℕ) : Prop :=
  ∀ (c : Fin n → ℕ) (s : Fin n),
    (pathMeasure κ ν {ω | ∀ r : Fin n, claimSize ω (r.1 + 1) = cyclicShiftWord s c r}).toReal =
      (pathMeasure κ ν {ω | ∀ r : Fin n, claimSize ω (r.1 + 1) = c r}).toReal

/-- Unfolding identity for `IsCyclicallyExchangeableClaims`. -/
theorem isCyclicallyExchangeableClaims_def (κ : E → PMF (ℕ × E)) (ν : PMF E) (n : ℕ) :
    IsCyclicallyExchangeableClaims κ ν n ↔
      ∀ (c : Fin n → ℕ) (s : Fin n),
        (pathMeasure κ ν {ω | ∀ r : Fin n, claimSize ω (r.1 + 1) = cyclicShiftWord s c r}).toReal =
          (pathMeasure κ ν {ω | ∀ r : Fin n, claimSize ω (r.1 + 1) = c r}).toReal := Iff.rfl

/-- Matrix-product characterization of `IsCyclicallyExchangeableClaims`. -/
theorem isCyclicallyExchangeableClaims_iff_claimWordMat [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (ν : PMF E) (n : ℕ) :
    IsCyclicallyExchangeableClaims κ ν n ↔
      ∀ (c : Fin n → ℕ) (s : Fin n),
        pmfVec ν ᵥ* claimWordMat κ (cyclicShiftWord s c) ⬝ᵥ 1 =
          pmfVec ν ᵥ* claimWordMat κ c ⬝ᵥ 1 := by
  simp_rw [isCyclicallyExchangeableClaims_def, pathMeasure_claimWord_toReal]

/-- On a single-state environment `[Unique E]` (`N = 1`), `IsCyclicallyExchangeableClaims κ ν n`
holds unconditionally for every `κ`, `ν`, and `n`. -/
theorem isCyclicallyExchangeableClaims_of_unique {ι : Type*} [Unique ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (κ : ι → PMF (ℕ × ι)) (ν : PMF ι) (n : ℕ) :
    IsCyclicallyExchangeableClaims κ ν n := by
  classical
  have htr : ∀ M : Matrix ι ι ℝ, pmfVec ν ᵥ* M ⬝ᵥ 1 = Matrix.trace M := fun M ↦ by
    have hsum1 := sum_pmfVec ν
    rw [Fintype.sum_unique, pmfVec_apply] at hsum1
    simp [dotProduct, Matrix.vecMul, Matrix.trace, Matrix.diag, hsum1]
  rw [isCyclicallyExchangeableClaims_iff_claimWordMat]
  intro c s; rw [htr, htr, trace_claimWordMat_cyclicShiftWord]

private lemma list_prod_mulVec_one_of_rowConst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ → ℝ) (A : ℕ → Matrix ι ι ℝ) (hA : ∀ m, A m *ᵥ 1 = p m • 1) :
    ∀ w : List ℕ, (w.map A).prod *ᵥ 1 = (w.map p).prod • (1 : ι → ℝ)
  | [] => by simp
  | m :: ms => by
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      list_prod_mulVec_one_of_rowConst p A hA ms, Matrix.mulVec_smul, hA m, smul_smul, mul_comm]

/-- Whenever the one-step marginal claim probabilities `∑_j Λ(m)_{i, j}` do not depend on the
current environment state `i`, `IsCyclicallyExchangeableClaims κ ν n` holds for every initial
distribution `ν` and horizon `n`. -/
theorem isCyclicallyExchangeableClaims_of_stateIndep (κ : E → PMF (ℕ × E)) (ν : PMF E) (n : ℕ)
    (hindep : ∀ (m : ℕ) (i₁ i₂ : E), ∑ j : E, claimMat κ m i₁ j = ∑ j : E, claimMat κ m i₂ j) :
    IsCyclicallyExchangeableClaims κ ν n := by
  classical
  rcases isEmpty_or_nonempty E with hE | hne
  · rw [isCyclicallyExchangeableClaims_iff_claimWordMat]; intro c s; simp
  · obtain ⟨i₀⟩ := hne
    let p : ℕ → ℝ := fun m ↦ ∑ j : E, claimMat κ m i₀ j
    have hrow : ∀ m : ℕ, claimMat κ m *ᵥ 1 = p m • 1 := fun m ↦ by
      ext i; simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply,
        smul_eq_mul, p]; exact hindep m i i₀
    have hword : ∀ c : Fin n → ℕ, pmfVec ν ᵥ* claimWordMat κ c ⬝ᵥ 1 = ∏ r : Fin n, p (c r) :=
      fun c ↦ by
        rw [← Matrix.dotProduct_mulVec, claimWordMat_def]
        have hmap : (List.ofFn fun r : Fin n ↦ claimMat κ (c r)) =
            (List.ofFn c).map (claimMat κ) := by rw [List.map_ofFn]; rfl
        have hpprod : ((List.ofFn c).map p).prod = ∏ r : Fin n, p (c r) := by
          rw [List.map_ofFn, ← Fin.prod_ofFn]; rfl
        rw [hmap, list_prod_mulVec_one_of_rowConst p (claimMat κ) hrow (List.ofFn c),
          dotProduct_smul, dotProduct_pmfVec_one, smul_eq_mul, mul_one, hpprod]
    rw [isCyclicallyExchangeableClaims_iff_claimWordMat]
    intro c s; rw [hword, hword]; exact Fintype.prod_equiv (cyclicShiftEquiv s) _ _ fun _ ↦ rfl

/-- **Sharp Repaired Ballot Theorem (joint probability form)**: under cyclic claim exchangeability
`IsCyclicallyExchangeableClaims κ ν n` (`0 < n`), for every aggregate claim level `m : ℕ`,
`ℙ_ν((∀ k ∈ Ioc 0 n, S_k - k < 0) ∧ S_n = m) = (if m < n then 1 - m / n else 0) * ℙ_ν(S_n = m)`. -/
theorem ballot_theorem_of_cyclicallyExchangeable {κ : E → PMF (ℕ × E)} {ν : PMF E} {n : ℕ}
    (hn : 0 < n) (hcyc : IsCyclicallyExchangeableClaims κ ν n) (m : ℕ) :
    (pathMeasure κ ν
      {ω | (∀ k ∈ Finset.Ioc 0 n, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧
        aggClaim ω n = m}).toReal =
      (if m < n then 1 - (m : ℝ) / n else 0) *
        (pathMeasure κ ν {ω | aggClaim ω n = m}).toReal := by
  have h1 := toReal_measure_ballot_words (pathMeasure κ ν) n m (Q := fun _ ↦ True)
    (fun _ _ _ ↦ Iff.rfl)
  have h2 := toReal_measure_aggClaim_words (pathMeasure κ ν) n m (Q := fun _ ↦ True)
    (fun _ _ _ ↦ Iff.rfl)
  simp only [and_true] at h1 h2
  rw [h1, h2]
  exact sum_strictBallotWord_of_cyclicInvariant hn _ fun c _ s ↦ hcyc c s

/-- **Sharp Repaired Ballot Theorem (conditional probability form)**: under
`IsCyclicallyExchangeableClaims κ ν n` (`0 < n`) and positive conditioning probability
`(pathMeasure κ ν {ω | aggClaim ω n = m}).toReal ≠ 0`,
`ℙ_ν(∀ k ∈ Ioc 0 n, S_k - k < 0 | S_n = m) = if m < n then 1 - m / n else 0`. -/
theorem ballot_condProb_of_cyclicallyExchangeable {κ : E → PMF (ℕ × E)} {ν : PMF E} {n : ℕ}
    (hn : 0 < n) (hcyc : IsCyclicallyExchangeableClaims κ ν n) {m : ℕ}
    (hpos : (pathMeasure κ ν {ω | aggClaim ω n = m}).toReal ≠ 0) :
    (pathMeasure κ ν
      ({ω | ∀ k ∈ Finset.Ioc 0 n, (aggClaim ω k : ℤ) - (k : ℤ) < 0} ∩
        {ω | aggClaim ω n = m})).toReal /
      (pathMeasure κ ν {ω | aggClaim ω n = m}).toReal =
      if m < n then 1 - (m : ℝ) / n else 0 := by
  have hinter : ({ω : ℕ → ℕ × E | ∀ k ∈ Finset.Ioc 0 n, (aggClaim ω k : ℤ) - (k : ℤ) < 0} ∩
      {ω | aggClaim ω n = m}) =
      {ω | (∀ k ∈ Finset.Ioc 0 n, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧ aggClaim ω n = m} := rfl
  rw [hinter, ballot_theorem_of_cyclicallyExchangeable hn hcyc m, mul_div_cancel_right₀ _ hpos]

/-- **Unconditional Markov-Modulated Cyclic Trace Ballot Theorem**: for ANY finite state space `E`,
ANY kernel `κ : E → PMF (ℕ × E)` (with zero cyclic-exchangeability assumption), `0 < n`, and
`m : ℕ`, summing the diagonal return-to-initial-state ballot probabilities yields
`∑_i ℙ_i((∀ k ∈ Ioc 0 n, S_k - k < 0) ∧ S_n = m ∧ J_n = i) =
  (if m < n then 1 - m / n else 0) * tr(Λ^{*n}(m))`. -/
theorem trace_ballot_identity [DecidableEq E] (κ : E → PMF (ℕ × E)) {n : ℕ} (hn : 0 < n)
    (m : ℕ) :
    (∑ i : E, (statePathMeasure κ i
      {ω | (∀ k ∈ Finset.Ioc 0 n, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧
        aggClaim ω n = m ∧ envState ω n = i}).toReal) =
      (if m < n then 1 - (m : ℝ) / n else 0) * Matrix.trace (claimMatConv κ n m) := by
  have hdiag : ∀ i : E,
      (statePathMeasure κ i
        {ω | (∀ k ∈ Finset.Ioc 0 n, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧
          aggClaim ω n = m ∧ envState ω n = i}).toReal =
        ∑ c ∈ (wordsWithSum n m).filter IsStrictBallotWord, claimWordMat κ c i i := fun i ↦ by
    rw [toReal_measure_ballot_words _ n m fun _ _ h ↦ by
      rw [envState_apply, envState_apply, h n le_rfl]]
    exact Finset.sum_congr rfl fun c _ ↦ statePathMeasure_claimWord_envState_toReal κ i i c
  simp_rw [hdiag]
  rw [Finset.sum_comm, claimMatConv_eq_sum_claimWordMat]
  have htr_sum : Matrix.trace (∑ c ∈ wordsWithSum n m, claimWordMat κ c) =
      ∑ c ∈ wordsWithSum n m, Matrix.trace (claimWordMat κ c) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]; exact Finset.sum_comm
  rw [htr_sum]
  exact sum_strictBallotWord_of_cyclicInvariant hn (fun c ↦ Matrix.trace (claimWordMat κ c))
    fun c _ s ↦ trace_claimWordMat_cyclicShiftWord κ s c

end WordProbabilities

end RaneyAndBallotTheorems

/-! ### 3. Explicit stationary counterexamples to unguarded ballot and Takács formulas -/

section StationaryCounterexamples

/-- Transition probabilities `λ_{i, j}(m)` of the two-state stationary counterexample kernel. -/
noncomputable def ballotCounterexampleWeight (i : Fin 2) (p : ℕ × Fin 2) : ℝ :=
  if i = 0 then
    match p.1 with
    | 0 => if p.2 = 0 then 2 / 5 else 1 / 10
    | 1 => if p.2 = 0 then 1 / 10 else 4 / 10
    | _ => 0
  else
    match p.1 with
    | 0 => if p.2 = 0 then 1 / 5 else 3 / 10
    | 2 => if p.2 = 0 then 3 / 10 else 2 / 10
    | _ => 0

private lemma ballotCounterexampleWeight_nonneg (i : Fin 2) (p : ℕ × Fin 2) :
    0 ≤ ballotCounterexampleWeight i p := by
  fin_cases i <;> rcases p with ⟨_ | _ | _ | _, j⟩ <;> fin_cases j <;>
    norm_num [ballotCounterexampleWeight]

/-- Explicit two-state (`Fin 2`) compound Markov binomial kernel whose claim matrices are
`Λ(0) = !![2/5, 1/10; 1/5, 3/10]`, `Λ(1) = !![1/10, 4/10; 0, 0]`,
`Λ(2) = !![0, 0; 3/10, 2/10]`, and `Λ(m) = 0` for `m ≥ 3`. -/
noncomputable def ballotCounterexampleKernel (i : Fin 2) : PMF (ℕ × Fin 2) :=
  PMF.ofFinset (fun p ↦ ENNReal.ofReal (ballotCounterexampleWeight i p))
    (Finset.range 3 ×ˢ Finset.univ)
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ ballotCounterexampleWeight_nonneg i p,
        Finset.sum_product]
      have hsum : (∑ m ∈ Finset.range 3, ∑ j : Fin 2, ballotCounterexampleWeight i (m, j)) = 1 := by
        fin_cases i <;>
          simp [Finset.sum_range_succ, Fin.sum_univ_two, ballotCounterexampleWeight] <;> norm_num
      rw [hsum, ENNReal.ofReal_one])
    (fun p hp ↦ by
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true, not_lt] at hp
      rcases p with ⟨m, j⟩; obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      fin_cases i <;> simp [ballotCounterexampleWeight])

private lemma claimMat_ballotCounterexampleKernel_eq (m : ℕ) (i j : Fin 2) :
    claimMat ballotCounterexampleKernel m i j = ballotCounterexampleWeight i (m, j) := by
  rw [claimMat_apply, ballotCounterexampleKernel, PMF.ofFinset_apply,
    ENNReal.toReal_ofReal (ballotCounterexampleWeight_nonneg i (m, j))]

/-- Zero-claim matrix `Λ(0) = !![2/5, 1/10; 1/5, 3/10]` of `ballotCounterexampleKernel`. -/
theorem claimMat_ballotCounterexampleKernel_zero :
    claimMat ballotCounterexampleKernel 0 = !![(2 / 5 : ℝ), 1 / 10; 1 / 5, 3 / 10] := by
  ext i j; rw [claimMat_ballotCounterexampleKernel_eq]
  fin_cases i <;> fin_cases j <;> simp [ballotCounterexampleWeight]

/-- Size-`1` claim matrix `Λ(1) = !![1/10, 4/10; 0, 0]` of `ballotCounterexampleKernel`. -/
theorem claimMat_ballotCounterexampleKernel_one :
    claimMat ballotCounterexampleKernel 1 = !![(1 / 10 : ℝ), 4 / 10; 0, 0] := by
  ext i j; rw [claimMat_ballotCounterexampleKernel_eq]
  fin_cases i <;> fin_cases j <;> simp [ballotCounterexampleWeight]

/-- Size-`2` claim matrix `Λ(2) = !![0, 0; 3/10, 2/10]` of `ballotCounterexampleKernel`. -/
theorem claimMat_ballotCounterexampleKernel_two :
    claimMat ballotCounterexampleKernel 2 = !![(0 : ℝ), 0; 3 / 10, 2 / 10] := by
  ext i j; rw [claimMat_ballotCounterexampleKernel_eq]
  fin_cases i <;> fin_cases j <;> simp [ballotCounterexampleWeight]

/-- All claim matrices `Λ(m)` of `ballotCounterexampleKernel` vanish for `m ≥ 3`. -/
theorem claimMat_ballotCounterexampleKernel_of_ge_three {m : ℕ} (hm : 3 ≤ m) :
    claimMat ballotCounterexampleKernel m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  ext i j; rw [claimMat_ballotCounterexampleKernel_eq]
  fin_cases i <;> fin_cases j <;> simp [ballotCounterexampleWeight]

/-- Marginal environment transition matrix `P = !![1/2, 1/2; 1/2, 1/2]` of
`ballotCounterexampleKernel`. -/
theorem transMat_ballotCounterexampleKernel :
    transMat ballotCounterexampleKernel = !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2] := by
  ext i j; rw [transMat_apply, tsum_eq_sum (s := Finset.range 3) fun m hm ↦ by
    rw [claimMat_ballotCounterexampleKernel_of_ge_three (by simpa using hm), Matrix.zero_apply]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    claimMat_ballotCounterexampleKernel_eq]
  fin_cases i <;> fin_cases j <;> simp [ballotCounterexampleWeight] <;> norm_num

/-- Uniform stationary distribution `π = (1/2, 1/2)` of `ballotCounterexampleKernel` on `Fin 2`. -/
noncomputable def ballotCounterexampleStat : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- Probability vector `pmfVec ballotCounterexampleStat = ![1/2, 1/2]`. -/
theorem pmfVec_ballotCounterexampleStat :
    pmfVec ballotCounterexampleStat = ![(1 / 2 : ℝ), 1 / 2] := by
  ext i; fin_cases i <;> simp [pmfVec_apply, ballotCounterexampleStat]

/-- `ballotCounterexampleKernel` and `ballotCounterexampleStat` satisfy every standing model
assumption simultaneously: strict positivity of `Λ(0)`, `IsUnit Λ(0)`, ergodicity of `P`, and
stationarity `π P = π`. -/
theorem ballotCounterexample_standing_assumptions :
    (∀ i j : Fin 2, 0 < claimMat ballotCounterexampleKernel 0 i j) ∧
      IsUnit (claimMat ballotCounterexampleKernel 0) ∧
      PaperLib.Matrix.IsErgodicChain (fun _ ↦ transMat ballotCounterexampleKernel) ∧
      IsStationary ballotCounterexampleKernel ballotCounterexampleStat := by
  have hpos : ∀ i j : Fin 2, 0 < claimMat ballotCounterexampleKernel 0 i j := fun i j ↦ by
    rw [claimMat_ballotCounterexampleKernel_zero]; fin_cases i <;> fin_cases j <;> norm_num
  have hunit : IsUnit (claimMat ballotCounterexampleKernel 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, claimMat_ballotCounterexampleKernel_zero,
      Matrix.det_fin_two_of]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hstat : IsStationary ballotCounterexampleKernel ballotCounterexampleStat := by
    rw [isStationary_def, pmfVec_ballotCounterexampleStat, transMat_ballotCounterexampleKernel]
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  exact ⟨hpos, hunit, isErgodicChain_const_transMat hpos, hstat⟩

private lemma pair_claims_prob_fin2 (c₁ c₂ : ℕ) :
    (pathMeasure ballotCounterexampleKernel ballotCounterexampleStat
      {ω | claimSize ω 1 = c₁ ∧ claimSize ω 2 = c₂}).toReal =
      pmfVec ballotCounterexampleStat ᵥ*
        (claimMat ballotCounterexampleKernel c₁ * claimMat ballotCounterexampleKernel c₂) ⬝ᵥ 1 := by
  have hset : {ω : ℕ → ℕ × Fin 2 | claimSize ω 1 = c₁ ∧ claimSize ω 2 = c₂} =
      {ω | ∀ r : Fin 2, claimSize ω (r.1 + 1) = ![c₁, c₂] r} := by ext ω; simp [Fin.forall_fin_two]
  rw [hset, pathMeasure_claimWord_toReal, claimWordMat_def]; simp [List.ofFn_succ]

/-- Counterexample to the unguarded stationary ballot identity at `n = 2`, `S_2 = 1`:
`ℙ_π(S_2 = 1) = 11 / 40`, `ℙ_π((∀ 0 < k ≤ 2, S_k - k < 0) ∧ S_2 = 1) = 3 / 20`, and the conditional
ballot probability equals `6 / 11 ≠ 1 - 1 / 2`. -/
theorem ballot_identity_counterexample_fin2 :
    let μ := pathMeasure ballotCounterexampleKernel ballotCounterexampleStat
    (μ {ω | aggClaim ω 2 = 1}).toReal = 11 / 40 ∧
      (μ {ω | (∀ k ∈ Finset.Ioc 0 2, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧
        aggClaim ω 2 = 1}).toReal = 3 / 20 ∧
      (μ ({ω | ∀ k ∈ Finset.Ioc 0 2, (aggClaim ω k : ℤ) - (k : ℤ) < 0} ∩
        {ω | aggClaim ω 2 = 1})).toReal / (μ {ω | aggClaim ω 2 = 1}).toReal = 6 / 11 ∧
      (μ ({ω | ∀ k ∈ Finset.Ioc 0 2, (aggClaim ω k : ℤ) - (k : ℤ) < 0} ∩
        {ω | aggClaim ω 2 = 1})).toReal / (μ {ω | aggClaim ω 2 = 1}).toReal ≠ 1 - (1 : ℝ) / 2 := by
  intro μ
  have hS2 : (μ {ω | aggClaim ω 2 = 1}).toReal = 11 / 40 := by
    rw [pathMeasure_aggClaim_eq_vecMul_claimMatConv, pmfVec_ballotCounterexampleStat,
      claimMatConv_succ, Finset.sum_range_succ, Finset.sum_range_one, claimMatConv_one,
      claimMatConv_one, claimMat_ballotCounterexampleKernel_zero,
      claimMat_ballotCounterexampleKernel_one]
    simp [dotProduct, Matrix.vecMul, Fin.sum_univ_two]; norm_num
  have hjoint_eq : {ω : ℕ → ℕ × Fin 2 |
      (∀ k ∈ Finset.Ioc 0 2, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧ aggClaim ω 2 = 1} =
      {ω | claimSize ω 1 = 0 ∧ claimSize ω 2 = 1} := by
    ext ω; have hagg1 : aggClaim ω 1 = claimSize ω 1 := by simp [aggClaim_succ]
    have hagg2 : aggClaim ω 2 = claimSize ω 1 + claimSize ω 2 := by rw [aggClaim_succ, hagg1]
    simp only [Set.mem_ofPred_eq, hagg2]
    refine ⟨fun ⟨hbal, _⟩ ↦ ?_, fun ⟨hc1, hc2⟩ ↦ ⟨fun k hk ↦ ?_, by omega⟩⟩
    · have h1 := hbal 1 (by simp); rw [hagg1] at h1; omega
    · have hk_eq : k = 1 ∨ k = 2 := by simp only [Finset.mem_Ioc] at hk; omega
      rcases hk_eq with rfl | rfl <;> [rw [hagg1, hc1]; rw [hagg2, hc1, hc2]] <;> omega
  have hjoint : (μ {ω | (∀ k ∈ Finset.Ioc 0 2, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧
      aggClaim ω 2 = 1}).toReal = 3 / 20 := by
    rw [hjoint_eq, pair_claims_prob_fin2, pmfVec_ballotCounterexampleStat,
      claimMat_ballotCounterexampleKernel_zero, claimMat_ballotCounterexampleKernel_one]
    simp [dotProduct, Matrix.vecMul, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hinter : ({ω : ℕ → ℕ × Fin 2 | ∀ k ∈ Finset.Ioc 0 2, (aggClaim ω k : ℤ) - (k : ℤ) < 0} ∩
      {ω | aggClaim ω 2 = 1}) =
      {ω | (∀ k ∈ Finset.Ioc 0 2, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧ aggClaim ω 2 = 1} := rfl
  have hcond : (μ ({ω | ∀ k ∈ Finset.Ioc 0 2, (aggClaim ω k : ℤ) - (k : ℤ) < 0} ∩
      {ω | aggClaim ω 2 = 1})).toReal / (μ {ω | aggClaim ω 2 = 1}).toReal = 6 / 11 := by
    rw [hinter, hjoint, hS2]; norm_num
  exact ⟨hS2, hjoint, hcond, by rw [hcond]; norm_num⟩

/-- Counterexample to the unguarded Takács zero-surplus survival formula at `n = 2`:
`ℙ_π(τ^-_0 ≥ 3) = 2 / 5` (`32 / 80`), while `(1 / 2) ∑_{m=0}^1 (2 - m) π Λ^{*2}(m) 1 = 31 / 80`. -/
theorem takacs_ruin_zero_counterexample_fin2 :
    let μ := pathMeasure ballotCounterexampleKernel ballotCounterexampleStat
    (μ {ω | ((2 + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω}).toReal = 2 / 5 ∧
      (1 / (2 : ℝ)) * ∑ m ∈ Finset.range 2, ((2 - m : ℕ) : ℝ) *
        (pmfVec ballotCounterexampleStat ᵥ*
          claimMatConv ballotCounterexampleKernel 2 m ⬝ᵥ 1) = 31 / 80 ∧
      (μ {ω | ((2 + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω}).toReal ≠
        (1 / (2 : ℝ)) * ∑ m ∈ Finset.range 2, ((2 - m : ℕ) : ℝ) *
          (pmfVec ballotCounterexampleStat ᵥ*
            claimMatConv ballotCounterexampleKernel 2 m ⬝ᵥ 1) := by
  intro μ
  have hsurv_set : {ω : ℕ → ℕ × Fin 2 | ((2 + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω} =
      {ω | claimSize ω 1 = 0 ∧ claimSize ω 2 = 0} ∪
        {ω | claimSize ω 1 = 0 ∧ claimSize ω 2 = 1} := by
    ext ω; have hagg1 : aggClaim ω 1 = claimSize ω 1 := by simp [aggClaim_succ]
    have hagg2 : aggClaim ω 2 = claimSize ω 1 + claimSize ω 2 := by rw [aggClaim_succ, hagg1]
    simp only [Set.mem_ofPred_eq, Set.mem_union, ruinTime_ge_succ_iff, surplus_def, zero_add]
    refine ⟨fun h ↦ ?_, fun h k hk0 hkle ↦ ?_⟩
    · have h1 := h 1 (by omega) (by omega); have h2 := h 2 (by omega) (by omega)
      rw [hagg1] at h1; rw [hagg2] at h2
      have hc1 : claimSize ω 1 = 0 := by omega
      have hc2 : claimSize ω 2 = 0 ∨ claimSize ω 2 = 1 := by omega
      rcases hc2 with h0 | h1' <;> [exact Or.inl ⟨hc1, h0⟩; exact Or.inr ⟨hc1, h1'⟩]
    · have hk_eq : k = 1 ∨ k = 2 := by omega
      rcases h with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
        (rcases hk_eq with rfl | rfl <;> [rw [hagg1, hc1]; rw [hagg2, hc1, hc2]] <;> omega)
  have hdisj : Disjoint {ω : ℕ → ℕ × Fin 2 | claimSize ω 1 = 0 ∧ claimSize ω 2 = 0}
      {ω | claimSize ω 1 = 0 ∧ claimSize ω 2 = 1} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
  have hmeas01 : MeasurableSet {ω : ℕ → ℕ × Fin 2 | claimSize ω 1 = 0 ∧ claimSize ω 2 = 1} :=
    (measurable_claimSize 1 (measurableSet_singleton 0)).inter
      (measurable_claimSize 2 (measurableSet_singleton 1))
  have hsurv : (μ {ω | ((2 + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω}).toReal = 2 / 5 := by
    rw [hsurv_set, measure_union hdisj hmeas01,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      pair_claims_prob_fin2, pair_claims_prob_fin2, pmfVec_ballotCounterexampleStat,
      claimMat_ballotCounterexampleKernel_zero, claimMat_ballotCounterexampleKernel_one]
    simp [dotProduct, Matrix.vecMul, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hrhs : (1 / (2 : ℝ)) * ∑ m ∈ Finset.range 2, ((2 - m : ℕ) : ℝ) *
      (pmfVec ballotCounterexampleStat ᵥ*
        claimMatConv ballotCounterexampleKernel 2 m ⬝ᵥ 1) = 31 / 80 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pmfVec_ballotCounterexampleStat,
      claimMatConv_succ, Finset.sum_range_one, claimMatConv_one, claimMatConv_succ,
      Finset.sum_range_succ, Finset.sum_range_one, claimMatConv_one, claimMatConv_one,
      claimMat_ballotCounterexampleKernel_zero, claimMat_ballotCounterexampleKernel_one]
    simp [dotProduct, Matrix.vecMul, Fin.sum_univ_two]; norm_num
  exact ⟨hsurv, hrhs, by rw [hsurv, hrhs]; norm_num⟩

/-- Constant Markov kernel `Unit → Measure (ℝ × Unit)` for i.i.d. jumps in `{3 / 5, 4 / 5}`. -/
noncomputable def realJumpCounterexampleKernel : Kernel Unit (ℝ × Unit) :=
  Kernel.const Unit (((PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)).map
    fun b ↦ (if b = 0 then (3 / 5 : ℝ) else 4 / 5, ())).toMeasure)

/-- `realJumpCounterexampleKernel` is a Markov kernel. -/
instance instIsMarkovKernelRealJumpCounterexampleKernel :
    IsMarkovKernel realJumpCounterexampleKernel := by
  rw [realJumpCounterexampleKernel]; infer_instance

/-- Non-integer jump counterexample in discrete time (`E = Unit`, i.i.d. jumps in `{3/5, 4/5}`):
`Measure.dirac ()` is stationary, `{S_2 = 7 / 5}` has probability `1 / 2`, yet
`ℙ(∀ k ∈ Ioc 0 2, S_k - k < 0 | S_2 = 7 / 5) = 1 ≠ 1 - (7 / 5) / 2`. -/
theorem real_jump_ballot_counterexample :
    let μ := pathMeasureGen realJumpCounterexampleKernel (Measure.dirac ()) (0 : ℝ)
    (envKernelGen realJumpCounterexampleKernel).Invariant (Measure.dirac ()) ∧
      (μ {ω | (ω 1).1 + (ω 2).1 = 7 / 5}).toReal = 1 / 2 ∧
      (μ ({ω | ∀ k ∈ Finset.Ioc 0 2, (∑ r ∈ Finset.Icc 1 k, (ω r).1) - (k : ℝ) < 0} ∩
        {ω | (ω 1).1 + (ω 2).1 = 7 / 5})).toReal /
          (μ {ω | (ω 1).1 + (ω 2).1 = 7 / 5}).toReal = 1 ∧
      (μ ({ω | ∀ k ∈ Finset.Ioc 0 2, (∑ r ∈ Finset.Icc 1 k, (ω r).1) - (k : ℝ) < 0} ∩
        {ω | (ω 1).1 + (ω 2).1 = 7 / 5})).toReal /
          (μ {ω | (ω 1).1 + (ω 2).1 = 7 / 5}).toReal ≠ 1 - (7 / 5 : ℝ) / 2 := by
  intro μ
  have hinv : (envKernelGen realJumpCounterexampleKernel).Invariant (Measure.dirac ()) := by
    refine Measure.ext_of_singleton fun u ↦ ?_; cases u
    have h1 : ∀ (ν : Measure Unit) [IsProbabilityMeasure ν], ν {()} = 1 := fun ν _ ↦ by
      simpa [Set.univ_unique] using (measure_univ (μ := ν))
    rw [h1, h1]
  let valOf : Fin 2 → ℝ × Unit := fun b ↦ (if b = 0 then (3 / 5 : ℝ) else 4 / 5, ())
  let prefOf : Fin 2 × Fin 2 → (Fin 3 → ℝ × Unit) := fun p ↦ ![(0, ()), valOf p.1, valOf p.2]
  let cyl : Fin 2 × Fin 2 → Set (ℕ → ℝ × Unit) :=
    fun p ↦ (fun ω (r : Fin 3) ↦ ω r.1) ⁻¹' {prefOf p}
  have hmeas_proj : Measurable fun (ω : ℕ → ℝ × Unit) (r : Fin 3) ↦ ω r.1 :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  have hcyl_meas : ∀ p : Fin 2 × Fin 2, MeasurableSet (cyl p) :=
    fun p ↦ hmeas_proj (measurableSet_singleton (prefOf p))
  have hval_inj : Function.Injective valOf := fun b₁ b₂ h ↦ by
    have h1 := congrArg Prod.fst h
    fin_cases b₁ <;> fin_cases b₂ <;> [rfl; norm_num [valOf] at h1; norm_num [valOf] at h1; rfl]
  have hcyl_disj : ((Finset.univ : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)).PairwiseDisjoint
      cyl := fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
    hne (Prod.ext (hval_inj (congrFun (h1.symm.trans h2) 1))
      (hval_inj (congrFun (h1.symm.trans h2) 2)))
  have hpmf_val : ∀ b : Fin 2, realJumpCounterexampleKernel () {valOf b} =
      ENNReal.ofReal (1 / 2) := fun b ↦ by
    rw [realJumpCounterexampleKernel, Kernel.const_apply,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply, tsum_fintype,
      Fin.sum_univ_two]; fin_cases b <;> norm_num [valOf]
  have hcyl_prob : ∀ p : Fin 2 × Fin 2, μ (cyl p) = ENNReal.ofReal (1 / 4) := fun p ↦ by
    change (pathMeasureGen realJumpCounterexampleKernel (Measure.dirac ()) 0) (cyl p) = _
    rw [← Measure.map_apply hmeas_proj (measurableSet_singleton (prefOf p)),
      pathMeasureGen_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
    have h0 : (Measure.map (fun i : Unit ↦ ((0 : ℝ), i)) (Measure.dirac ())) {prefOf p 0} = 1 := by
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_preimage (by fun_prop) (measurableSet_singleton _))]
      simp [prefOf]
    rw [h0, one_mul, Fin.prod_univ_two]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, stepKernelGen_apply]
    change realJumpCounterexampleKernel () {valOf p.1} *
      realJumpCounterexampleKernel () {valOf p.2} = _
    rw [hpmf_val p.1, hpmf_val p.2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  let U : Set (ℕ → ℝ × Unit) := ⋃ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), cyl p
  have hU_one : μ U = 1 := by
    rw [measure_biUnion_finset hcyl_disj fun p _ ↦ hcyl_meas p]
    simp only [hcyl_prob, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [nsmul_eq_mul, show ((2 * 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hUc_zero : μ Uᶜ = 0 := by
    rw [measure_compl (Finset.measurableSet_biUnion _ fun p _ ↦ hcyl_meas p) (measure_ne_top μ U),
      measure_univ, hU_one, tsub_self]
  have hinter_U : ∀ A : Set (ℕ → ℝ × Unit), μ A = μ (A ∩ U) := fun A ↦ by
    have hsub : A ⊆ (A ∩ U) ∪ Uᶜ := fun ω hω ↦ by
      by_cases hU : ω ∈ U <;> [exact Or.inl ⟨hω, hU⟩; exact Or.inr hU]
    exact le_antisymm ((measure_mono hsub).trans
      ((measure_union_le _ _).trans (by rw [hUc_zero, add_zero])))
      (measure_mono Set.inter_subset_left)
  have hcyl_iff : ∀ (ω : ℕ → ℝ × Unit) (p : Fin 2 × Fin 2),
      ω ∈ cyl p ↔ ω 0 = (0, ()) ∧ ω 1 = valOf p.1 ∧ ω 2 = valOf p.2 := fun ω p ↦ by
    simp only [cyl, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ r ↦ by fin_cases r <;> assumption⟩
  let E_sum : Set (ℕ → ℝ × Unit) := {ω | (ω 1).1 + (ω 2).1 = 7 / 5}
  let E_bal : Set (ℕ → ℝ × Unit) :=
    {ω | ∀ k ∈ Finset.Ioc 0 2, (∑ r ∈ Finset.Icc 1 k, (ω r).1) - (k : ℝ) < 0}
  have hsum_inter : E_sum ∩ U = cyl (0, 1) ∪ cyl (1, 0) := by
    ext ω; simp only [E_sum, U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_univ, exists_prop, true_and, Set.mem_union, Prod.exists, Fin.exists_fin_two,
      hcyl_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨hsum, (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) | (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)⟩
      · exfalso; rw [h1, h2] at hsum; norm_num [valOf] at hsum
      · exact Or.inl ⟨h0, h1, h2⟩
      · exact Or.inr ⟨h0, h1, h2⟩
      · exfalso; rw [h1, h2] at hsum; norm_num [valOf] at hsum
    · rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨by rw [h1, h2]; norm_num [valOf], Or.inl (Or.inr ⟨h0, h1, h2⟩)⟩
      · exact ⟨by rw [h1, h2]; norm_num [valOf], Or.inr (Or.inl ⟨h0, h1, h2⟩)⟩
  have hbal_sub : E_sum ∩ U ⊆ E_bal := by
    rw [hsum_inter]; rintro ω (hω | hω) k hk
    · obtain ⟨_, h1, h2⟩ := (hcyl_iff ω (0, 1)).mp hω
      have hk_eq : k = 1 ∨ k = 2 := by simp only [Finset.mem_Ioc] at hk; omega
      rcases hk_eq with rfl | rfl
      · simp [h1, valOf]; norm_num
      · rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]; simp [h1, h2, valOf]; norm_num
    · obtain ⟨_, h1, h2⟩ := (hcyl_iff ω (1, 0)).mp hω
      have hk_eq : k = 1 ∨ k = 2 := by simp only [Finset.mem_Ioc] at hk; omega
      rcases hk_eq with rfl | rfl
      · simp [h1, valOf]; norm_num
      · rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]; simp [h1, h2, valOf]; norm_num
  have hprob_sum : (μ E_sum).toReal = 1 / 2 := by
    have hdisj01 : Disjoint (cyl (0, 1)) (cyl (1, 0)) :=
      hcyl_disj (Finset.mem_univ _) (Finset.mem_univ _) (by decide)
    rw [hinter_U E_sum, hsum_inter, measure_union hdisj01 (hcyl_meas (1, 0)), hcyl_prob (0, 1),
      hcyl_prob (1, 0), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hprob_both : (μ (E_bal ∩ E_sum)).toReal = 1 / 2 := by
    have heq : (E_bal ∩ E_sum) ∩ U = E_sum ∩ U :=
      Set.Subset.antisymm (fun _ h ↦ ⟨h.1.2, h.2⟩) (fun _ h ↦ ⟨⟨hbal_sub h, h.1⟩, h.2⟩)
    rw [hinter_U (E_bal ∩ E_sum), heq, ← hinter_U E_sum, hprob_sum]
  have hcond : (μ (E_bal ∩ E_sum)).toReal / (μ E_sum).toReal = 1 := by
    rw [hprob_both, hprob_sum]; norm_num
  exact ⟨hinv, hprob_sum, hcond, by rw [hcond]; norm_num⟩

end StationaryCounterexamples

/-! ### 4. Zero-initial-surplus ruin at period `1` and repaired Takács survival formulas -/

section TakacsZeroSurplus

private lemma toReal_ruinTime_zero_partition {E' : Type*} [Countable E'] [MeasurableSpace E']
    [DiscreteMeasurableSpace E'] (μ : Measure (ℕ → ℕ × E')) [IsFiniteMeasure μ]
    {n : ℕ} (hn : 0 < n) {Q : (ℕ → ℕ × E') → Prop}
    (hQ : ∀ ω₁ ω₂ : ℕ → ℕ × E', (∀ t ≤ n, ω₁ t = ω₂ t) → (Q ω₁ ↔ Q ω₂)) :
    (μ {ω | ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ Q ω}).toReal =
      ∑ m ∈ Finset.range n,
        (μ {ω | (∀ k ∈ Finset.Ioc 0 n, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧
          aggClaim ω n = m ∧ Q ω}).toReal := by
  rw [toReal_measure_partition μ n (Finset.range n) (g := fun ω ↦ aggClaim ω n)
    (fun ω₁ ω₂ h ↦ and_congr
      (by simp only [ruinTime_ge_succ_iff]
          exact forall₂_congr fun k _ ↦ imp_congr_right fun hk ↦ by
            rw [surplus_eq_of_eq_on_prefix 0 h hk]) (hQ ω₁ ω₂ h))
    (fun _ _ h ↦ Finset.sum_congr rfl fun r hr ↦ congrArg Prod.fst (h r (Finset.mem_Icc.mp hr).2))
    (fun ω ⟨hsurv, _⟩ ↦ Finset.mem_range.mpr (by
      have := (ruinTime_ge_succ_iff.mp hsurv) n hn le_rfl
      simp only [surplus_def, zero_add] at this; omega))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2; ext ω; simp only [Set.mem_ofPred_eq, ruinTime_ge_succ_iff, surplus_def, zero_add]
  refine ⟨fun ⟨⟨h, hq⟩, hm'⟩ ↦ ⟨fun k hk ↦ ?_, hm', hq⟩,
    fun ⟨h, hm', hq⟩ ↦ ⟨⟨fun k hk0 hkle ↦ ?_, hq⟩, hm'⟩⟩
  · have := h k (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2; omega
  · have := h k (Finset.mem_Ioc.mpr ⟨hk0, hkle⟩); omega

variable {E : Type*} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- Unconditional first-period zero-surplus ruin probability identity
`ℙ_π(τ^-_0 = 1) = ℙ_π(C_1 ≥ 1)`. -/
theorem ruinTime_zero_eq_one_prob (κ : E → PMF (ℕ × E)) (π : PMF E) :
    (pathMeasure κ π {ω | ruinTime 0 ω = 1}).toReal =
      (pathMeasure κ π {ω | 1 ≤ claimSize ω 1}).toReal := by
  congr 2; ext ω; exact ruinTime_eq_one_iff

/-- Matrix-form evaluation `ℙ_π(τ^-_0 = 1) = 1 - π Λ(0) 1` for zero initial surplus. -/
theorem ruinTime_zero_eq_one_prob_eq_sub (κ : E → PMF (ℕ × E)) (π : PMF E) :
    (pathMeasure κ π {ω | ruinTime 0 ω = 1}).toReal =
      1 - (pmfVec π ᵥ* claimMat κ 0 ⬝ᵥ 1) := by
  classical
  rw [ruinTime_zero_eq_one_prob]
  have hcompl : {ω : ℕ → ℕ × E | 1 ≤ claimSize ω 1} = {ω | aggClaim ω 1 = 0}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, aggClaim_succ, aggClaim_zero, zero_add]
    omega
  have hmeas0 : MeasurableSet {ω : ℕ → ℕ × E | aggClaim ω 1 = 0} :=
    measurable_aggClaim 1 (measurableSet_singleton 0)
  rw [hcompl, prob_compl_eq_one_sub hmeas0, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, pathMeasure_aggClaim_eq_vecMul_claimMatConv, claimMatConv_one]

/-- **Repaired Takács-Type Survival Formula**: under cyclic claim exchangeability
`IsCyclicallyExchangeableClaims κ π n` (`0 < n`),
`ℙ_π(τ^-_0 ≥ n + 1) = (1 / n) ∑_{m=0}^{n-1} (n - m) π Λ^{*n}(m) 1`. -/
theorem takacs_survival_prob_of_cyclicallyExchangeable [DecidableEq E] {κ : E → PMF (ℕ × E)}
    {π : PMF E} {n : ℕ} (hn : 0 < n) (hcyc : IsCyclicallyExchangeableClaims κ π n) :
    (pathMeasure κ π {ω | ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω}).toReal =
      (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
        ((n - m : ℕ) : ℝ) * (pmfVec π ᵥ* claimMatConv κ n m ⬝ᵥ 1) := by
  have hpart := toReal_ruinTime_zero_partition (pathMeasure κ π) hn (Q := fun _ ↦ True)
    (fun _ _ _ ↦ Iff.rfl)
  simp only [and_true] at hpart; rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m < n := Finset.mem_range.mp hm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [ballot_theorem_of_cyclicallyExchangeable hn hcyc m,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hmn hnot,
    pathMeasure_aggClaim_eq_vecMul_claimMatConv, ← mul_assoc]
  congr 1; rw [Nat.cast_sub hmn.le]; field_simp

/-- **Unconditional Unmodulated (`N = 1`) Takács Survival Formula**: on `[Unique E]`, the
Takács-type zero-surplus survival formula holds unconditionally for every `κ`, `π`, and `0 < n`. -/
theorem takacs_survival_prob_of_unique {ι : Type*} [Unique ι] [DecidableEq ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (κ : ι → PMF (ℕ × ι)) (π : PMF ι) {n : ℕ} (hn : 0 < n) :
    (pathMeasure κ π {ω | ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω}).toReal =
      (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
        ((n - m : ℕ) : ℝ) * (pmfVec π ᵥ* claimMatConv κ n m ⬝ᵥ 1) :=
  takacs_survival_prob_of_cyclicallyExchangeable hn (isCyclicallyExchangeableClaims_of_unique κ π n)

/-- **Unconditional Markov-Modulated Trace Takács Survival Formula**: for ANY finite state space
`E`, ANY kernel `κ : E → PMF (ℕ × E)`, and `0 < n`,
`∑_i ℙ_i(τ^-_0 ≥ n + 1 ∧ J_n = i) = (1 / n) ∑_{m=0}^{n-1} (n - m) tr(Λ^{*n}(m))`. -/
theorem trace_takacs_survival_identity [DecidableEq E] (κ : E → PMF (ℕ × E)) {n : ℕ} (hn : 0 < n) :
    (∑ i : E, (statePathMeasure κ i
      {ω | ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ envState ω n = i}).toReal) =
      (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
        ((n - m : ℕ) : ℝ) * Matrix.trace (claimMatConv κ n m) := by
  have hdiag : ∀ i : E, (statePathMeasure κ i
      {ω | ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ envState ω n = i}).toReal =
      ∑ m ∈ Finset.range n, (statePathMeasure κ i
        {ω | (∀ k ∈ Finset.Ioc 0 n, (aggClaim ω k : ℤ) - (k : ℤ) < 0) ∧
          aggClaim ω n = m ∧ envState ω n = i}).toReal :=
    fun i ↦ toReal_ruinTime_zero_partition _ hn fun _ _ h ↦ by
      rw [envState_apply, envState_apply, h n le_rfl]
  simp_rw [hdiag]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m < n := Finset.mem_range.mp hm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [trace_ballot_identity κ hn m, ite_eq_left_iff.mpr fun hnot ↦ absurd hmn hnot, ← mul_assoc]
  congr 1; rw [Nat.cast_sub hmn.le]; field_simp

end TakacsZeroSurplus
end Papers.arxiv_2507_16448
