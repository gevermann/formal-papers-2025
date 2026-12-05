module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Delattre, Nicolas Fournier, "Markov
   Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm",
   arXiv:2501.08800, https://arxiv.org/abs/2501.08800, DOI: https://doi.org/10.1137/25m1726200.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2501_08800.Model

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.PiSystem
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Episode Stopping Times, First-Visit Returns, and Episode Law Measurability

This module formalizes the single-episode stopping-time, strong Markov, and kernel-measurability
infrastructure of Sylvain Delattre and Nicolas Fournier, *Markov Decision Processes: On the
Convergence of the Monte-Carlo First-Visit Algorithm* (`arXiv:2501.08800`):

1. **Single-episode filtration and first-visit stopping time**: the path filtration
   `episodeFiltration`, the first-visit stopping time `firstVisitTime` ($\tau_z$), its
   stopping-time property `isStoppingTime_firstVisitTime`, and the first-visit discounted return
   `FiniteMDP.firstVisitReturn` ($G_z$).
2. **Single-episode strong Markov identities**: exact set-integral identities and uniform `L²`
   variance bounds for `FiniteMDP.firstVisitReturn` over events in the stopped $\sigma$-algebra
   under `FiniteMDP.episodeLawFromInit`.
3. **Measurability of episode laws**: `FiniteMDP.measurable_episodeLawFromInit`,
   `FiniteMDP.measurable_episodeLawFromInit_apply`, the resulting Markov kernel
   `FiniteMDP.episodeLawKernel`, and measurability of `FiniteMDP.qValueSM`.

## Main declarations

* `Papers.arxiv_2501_08800.episodeFiltration`,
  `Papers.arxiv_2501_08800.firstVisitTime`,
  `Papers.arxiv_2501_08800.isStoppingTime_firstVisitTime`.
* `Papers.arxiv_2501_08800.FiniteMDP.firstVisitReturn`,
  `Papers.arxiv_2501_08800.FiniteMDP.memLp_two_firstVisitReturn`,
  `Papers.arxiv_2501_08800.FiniteMDP.setIntegral_firstVisitReturn_eq`,
  `Papers.arxiv_2501_08800.FiniteMDP.setIntegral_firstVisitReturn_sq_le`,
  `Papers.arxiv_2501_08800.FiniteMDP.integral_totalReward_sub_qValueSM_sq_le`,
  `Papers.arxiv_2501_08800.FiniteMDP.setIntegral_firstVisitReturn_sub_qValueSM_sq_eq`,
  `Papers.arxiv_2501_08800.FiniteMDP.setIntegral_firstVisitReturn_sub_qValueSM_sq_le`,
  `Papers.arxiv_2501_08800.FiniteMDP.episodeLawFromInit_eval_zero_eq`.
* `Papers.arxiv_2501_08800.FiniteMDP.measurable_episodeLawFromInit`,
  `Papers.arxiv_2501_08800.FiniteMDP.measurable_episodeLawFromInit_apply`,
  `Papers.arxiv_2501_08800.FiniteMDP.episodeLawKernel`,
  `Papers.arxiv_2501_08800.FiniteMDP.isMarkovKernel_episodeLawKernel`,
  `Papers.arxiv_2501_08800.FiniteMDP.stronglyMeasurable_qValueSM_comp`,
  `Papers.arxiv_2501_08800.FiniteMDP.measurable_qValueSM_comp`.

## Source correspondence

* Subsection 2.3 (`\label{gca}`, `\eqref{gg2}`) in `3revision.tex`
  (lines 369–412): `episodeFiltration`, `firstVisitTime`, `FiniteMDP.firstVisitReturn`.
* Section 5 in `3revision.tex` (lines 1080–1165): strong Markov set-integral
  identities and conditional-variance upper bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_08800

/-! ### Single-episode filtration and first-visit stopping time -/

section FirstVisitStopping

/-- The natural filtration $(\mathcal{G}_n)_{n \ge 0}$ of a single episode trajectory
`EpisodePath X A`. -/
abbrev episodeFiltration (X : Type*) (A : X → Type*) [∀ x, MeasurableSpace (A x)] :
    Filtration ℕ (inferInstance : MeasurableSpace (EpisodePath X A)) :=
  Filtration.piLE (X := fun _ ↦ EpisodeStep X A)

/-- First-visit time $\tau_z(w) = \inf \{t \ge 0 : (X_t, A_t) = z\}$ along an episode path, with
convention $\inf \emptyset = \infty$. -/
def firstVisitTime {X : Type*} {A : X → Type*} (z : StateAction X A)
    (w : EpisodePath X A) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ (w n).1 = z}

/-- Definitional unfolding of `firstVisitTime`. -/
lemma firstVisitTime_def {X : Type*} {A : X → Type*} (z : StateAction X A)
    (w : EpisodePath X A) :
    firstVisitTime z w = sInf {t : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = t ∧ (w n).1 = z} := by rfl

/-- If `(w n).1 = z`, then `firstVisitTime z w ≤ n`. -/
lemma firstVisitTime_le_of_eq {X : Type*} {A : X → Type*} {z : StateAction X A}
    {w : EpisodePath X A} {n : ℕ} (h : (w n).1 = z) :
    firstVisitTime z w ≤ n :=
  sInf_le ⟨n, rfl, h⟩

/-- Characterization of `firstVisitTime z w = ⊤`: the pair `z` is never visited. -/
lemma firstVisitTime_eq_top_iff {X : Type*} {A : X → Type*} (z : StateAction X A)
    (w : EpisodePath X A) :
    firstVisitTime z w = ⊤ ↔ ∀ n : ℕ, (w n).1 ≠ z := by
  rw [firstVisitTime_def, sInf_eq_top]
  constructor
  · intro h n hn
    exact ENat.natCast_ne_top n (h (n : ℕ∞) ⟨n, rfl, hn⟩)
  · rintro h _ ⟨n, rfl, hn⟩
    exact absurd hn (h n)

/-- Characterization of `firstVisitTime z w ≠ ⊤`: the pair `z` is visited at some finite step. -/
lemma firstVisitTime_ne_top_iff {X : Type*} {A : X → Type*} (z : StateAction X A)
    (w : EpisodePath X A) :
    firstVisitTime z w ≠ ⊤ ↔ ∃ n : ℕ, (w n).1 = z := by
  rw [ne_eq, firstVisitTime_eq_top_iff]
  push Not
  rfl

/-- Characterization of `firstVisitTime z w = (n : ℕ∞)`: `z` is visited at step `n` and not
earlier. -/
lemma firstVisitTime_eq_coe_iff {X : Type*} {A : X → Type*} (z : StateAction X A)
    (w : EpisodePath X A) (n : ℕ) :
    firstVisitTime z w = (n : ℕ∞) ↔ (w n).1 = z ∧ ∀ k < n, (w k).1 ≠ z := by
  constructor
  · intro h
    have hne : firstVisitTime z w ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top n
    have hex : ∃ m : ℕ, (w m).1 = z := (firstVisitTime_ne_top_iff z w).1 hne
    classical
    let m₀ := Nat.find hex
    have hm₀ : firstVisitTime z w = (m₀ : ℕ∞) := by
      refine le_antisymm (firstVisitTime_le_of_eq (Nat.find_spec hex)) ?_
      rw [firstVisitTime_def]
      refine le_sInf ?_
      rintro _ ⟨k, rfl, hk⟩
      exact Nat.cast_le.2 (Nat.find_min' hex hk)
    have hmn : m₀ = n := Nat.cast_injective (hm₀.symm.trans h)
    subst hmn
    exact ⟨Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
  · rintro ⟨hn, hlt⟩
    refine le_antisymm (firstVisitTime_le_of_eq hn) ?_
    rw [firstVisitTime_def]
    refine le_sInf ?_
    rintro _ ⟨k, rfl, hk⟩
    by_contra hnot
    exact hlt k (Nat.cast_lt.1 (not_le.1 hnot)) hk

/-- Characterization of `firstVisitTime z w ≤ (n : ℕ∞)`. -/
lemma firstVisitTime_le_coe_iff {X : Type*} {A : X → Type*} (z : StateAction X A)
    (w : EpisodePath X A) (n : ℕ) :
    firstVisitTime z w ≤ (n : ℕ∞) ↔ ∃ k ≤ n, (w k).1 = z := by
  constructor
  · intro h
    have hne : firstVisitTime z w ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
    obtain ⟨m, hm⟩ := (WithTop.ne_top_iff_exists).1 hne
    refine ⟨m, Nat.cast_le.1 (hm.symm ▸ h), ((firstVisitTime_eq_coe_iff z w m).1 hm.symm).1⟩
  · rintro ⟨k, hkn, hk⟩
    exact (firstVisitTime_le_of_eq hk).trans (Nat.cast_le.2 hkn)

/-- At a finite first-visit time `n`, the state-action pair `(w n).1` equals `z`. -/
lemma stateAction_at_firstVisitTime {X : Type*} {A : X → Type*} {z : StateAction X A}
    {w : EpisodePath X A} {n : ℕ} (h : firstVisitTime z w = (n : ℕ∞)) :
    (w n).1 = z :=
  ((firstVisitTime_eq_coe_iff z w n).1 h).1

/-- `firstVisitTime z w = 0` iff the initial state-action pair is `z`. -/
lemma firstVisitTime_eq_zero_iff {X : Type*} {A : X → Type*} (z : StateAction X A)
    (w : EpisodePath X A) :
    firstVisitTime z w = 0 ↔ (w 0).1 = z := by
  simpa using firstVisitTime_eq_coe_iff z w 0

/-- If `(w 0).1 = z`, then `firstVisitTime z w ≠ ⊤`. -/
lemma firstVisitTime_ne_top_of_eval_zero {X : Type*} {A : X → Type*} {z : StateAction X A}
    {w : EpisodePath X A} (h : (w 0).1 = z) :
    firstVisitTime z w ≠ ⊤ :=
  (firstVisitTime_ne_top_iff z w).2 ⟨0, h⟩

private lemma withTopNat_measurableSpace_eq_enat :
    (WithTop.instMeasurableSpace : MeasurableSpace (WithTop ℕ)) = ENat.instMeasurableSpace := by
  refine le_antisymm le_top fun s _ ↦ ?_
  rw [← Set.biUnion_of_singleton s]
  exact MeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ measurableSet_singleton x

/-- The first-visit time `firstVisitTime z` is an `episodeFiltration X A`-stopping time. -/
theorem isStoppingTime_firstVisitTime {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (z : StateAction X A) :
    IsStoppingTime (episodeFiltration X A) (firstVisitTime z) := by
  intro n
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have hmeas_u : MeasurableSet[episodeFiltration X A n]
      (⋃ k ∈ Finset.range (n + 1), {w : EpisodePath X A | (w k).1 = z}) := by
    refine Finset.measurableSet_biUnion (Finset.range (n + 1)) fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hmeas_k : Measurable[episodeFiltration X A n] (fun w : EpisodePath X A ↦ (w k).1) :=
      measurable_fst.comp
        ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ EpisodeStep X A) k).mono
          ((episodeFiltration X A).mono hkn) le_rfl)
    exact hmeas_k (MeasurableSet.of_discrete (s := {z}))
  have hset : {w : EpisodePath X A | firstVisitTime z w ≤ (n : ℕ∞)} =
      ⋃ k ∈ Finset.range (n + 1), {w : EpisodePath X A | (w k).1 = z} := by
    ext w
    simp [firstVisitTime_le_coe_iff]
  exact hset.symm ▸ hmeas_u

/-- `firstVisitTime z` is measurable with respect to its stopped $\sigma$-algebra. -/
lemma measurable_firstVisitTime_stopped {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (z : StateAction X A) :
    Measurable[(isStoppingTime_firstVisitTime z).measurableSpace] (firstVisitTime z) :=
  withTopNat_measurableSpace_eq_enat ▸ (isStoppingTime_firstVisitTime z).measurable

/-- `firstVisitTime z` is measurable on `EpisodePath X A`. -/
lemma measurable_firstVisitTime {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (z : StateAction X A) :
    Measurable (firstVisitTime z) :=
  withTopNat_measurableSpace_eq_enat ▸ (isStoppingTime_firstVisitTime z).measurable'

/-- The finite-visit event `{w | firstVisitTime z w ≠ ⊤}` belongs to the stopped $\sigma$-algebra.
-/
lemma measurableSet_firstVisitTime_ne_top_stopped {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (z : StateAction X A) :
    MeasurableSet[(isStoppingTime_firstVisitTime z).measurableSpace]
      {w : EpisodePath X A | firstVisitTime z w ≠ ⊤} :=
  ((measurableSet_singleton (⊤ : ℕ∞)).preimage (measurable_firstVisitTime_stopped z)).compl

/-- The finite-visit event `{w | firstVisitTime z w ≠ ⊤}` is measurable. -/
lemma measurableSet_firstVisitTime_ne_top {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (z : StateAction X A) :
    MeasurableSet {w : EpisodePath X A | firstVisitTime z w ≠ ⊤} :=
  (isStoppingTime_firstVisitTime z).measurableSpace_le _
    (measurableSet_firstVisitTime_ne_top_stopped z)

/-- The level set `{w | firstVisitTime z w = (n : ℕ∞)}` is `episodeFiltration X A n`-measurable.
-/
lemma measurableSet_firstVisitTime_eq_coe {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (z : StateAction X A) (n : ℕ) :
    MeasurableSet[episodeFiltration X A n]
      {w : EpisodePath X A | firstVisitTime z w = (n : ℕ∞)} :=
  (isStoppingTime_firstVisitTime z).measurableSet_eq n

/-- Intersecting any stopped-$\sigma$-algebra event `B` with `{firstVisitTime z = n}` yields an
`episodeFiltration X A n`-measurable event. -/
lemma measurableSet_inter_firstVisitTime_eq {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (z : StateAction X A) {B : Set (EpisodePath X A)}
    (hB : MeasurableSet[(isStoppingTime_firstVisitTime z).measurableSpace] B) (n : ℕ) :
    MeasurableSet[episodeFiltration X A n]
      (B ∩ {w : EpisodePath X A | firstVisitTime z w = (n : ℕ∞)}) := by
  have hle : MeasurableSet[episodeFiltration X A n]
      (B ∩ {w : EpisodePath X A | (firstVisitTime z w : WithTop ℕ) ≤ (n : WithTop ℕ)}) :=
    (((isStoppingTime_firstVisitTime z).measurableSet B).1 hB).2 n
  have heq : B ∩ {w : EpisodePath X A | firstVisitTime z w = (n : ℕ∞)} =
      (B ∩ {w : EpisodePath X A | (firstVisitTime z w : WithTop ℕ) ≤ (n : WithTop ℕ)}) ∩
        {w : EpisodePath X A | firstVisitTime z w = (n : ℕ∞)} := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hwB, hwn⟩ ↦ ⟨⟨hwB, hwn.le⟩, hwn⟩, fun ⟨⟨hwB, _⟩, hwn⟩ ↦ ⟨hwB, hwn⟩⟩
  rw [heq]
  exact hle.inter (measurableSet_firstVisitTime_eq_coe z n)

end FirstVisitStopping

/-! ### First-visit discounted return and single-episode strong Markov identities -/

section SingleEpisodeStrongMarkov

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  (M : FiniteMDP X A)

/-- First-visit discounted return
$G_z(w) = \sum_{t \in \mathbb{N}} \gamma^t R_{\tau_z(w) + t + 1}$, with convention $G_z(w) = 0$
when $\tau_z(w) = \infty$. -/
def FiniteMDP.firstVisitReturn (z : StateAction X A) (w : EpisodePath X A) : ℝ :=
  match firstVisitTime z w with
  | ⊤ => 0
  | (n : ℕ) => M.totalReward ((shift (EpisodeStep X A))^[n] w)

/-- Definitional unfolding of `FiniteMDP.firstVisitReturn`. -/
lemma FiniteMDP.firstVisitReturn_def (z : StateAction X A) (w : EpisodePath X A) :
    M.firstVisitReturn z w =
      match firstVisitTime z w with
      | ⊤ => 0
      | (n : ℕ) => M.totalReward ((shift (EpisodeStep X A))^[n] w) := by rfl

/-- Convention `M.firstVisitReturn z w = 0` when `z` is never visited. -/
@[simp] lemma FiniteMDP.firstVisitReturn_eq_zero_of_eq_top {z : StateAction X A}
    {w : EpisodePath X A} (h : firstVisitTime z w = ⊤) :
    M.firstVisitReturn z w = 0 := by
  rw [M.firstVisitReturn_def, h]
  rfl

/-- Evaluation of `M.firstVisitReturn z w` when `firstVisitTime z w = (n : ℕ∞)`. -/
lemma FiniteMDP.firstVisitReturn_of_eq_coe {z : StateAction X A} {w : EpisodePath X A} {n : ℕ}
    (h : firstVisitTime z w = (n : ℕ∞)) :
    M.firstVisitReturn z w = M.totalReward ((shift (EpisodeStep X A))^[n] w) := by
  rw [M.firstVisitReturn_def, h]

/-- Series formula `G_z(w) = ∑' t, γ^t * R_{n + t + 1}` when `firstVisitTime z w = (n : ℕ∞)`. -/
lemma FiniteMDP.firstVisitReturn_of_eq_coe_eq_tsum {z : StateAction X A} {w : EpisodePath X A}
    {n : ℕ} (h : firstVisitTime z w = (n : ℕ∞)) :
    M.firstVisitReturn z w = ∑' t : ℕ, M.γ ^ t * (w (n + t + 1)).2 := by
  rw [M.firstVisitReturn_of_eq_coe h, M.totalReward_def]
  refine tsum_congr fun t ↦ ?_
  simp only [shift_iterate_apply]
  congr 3
  omega

variable [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]

/-- Measurability of `M.firstVisitReturn z`. -/
lemma FiniteMDP.measurable_firstVisitReturn (z : StateAction X A) :
    Measurable (M.firstVisitReturn z) := by
  have heq : M.firstVisitReturn z = fun w ↦
      ∑' n : ℕ, ({w' : EpisodePath X A | firstVisitTime z w' = (n : ℕ∞)}).indicator
        (fun w' ↦ M.totalReward ((shift (EpisodeStep X A))^[n] w')) w := by
    funext w
    cases hτ : firstVisitTime z w with
    | top =>
      rw [M.firstVisitReturn_eq_zero_of_eq_top hτ]
      have h0 : ∀ n : ℕ, ({w' : EpisodePath X A | firstVisitTime z w' = (n : ℕ∞)}).indicator
          (fun w' ↦ M.totalReward ((shift (EpisodeStep X A))^[n] w')) w = 0 := fun n ↦ by
        simp [hτ, (ENat.natCast_ne_top n).symm]
      simp [h0]
    | coe n =>
      rw [M.firstVisitReturn_of_eq_coe hτ]
      symm
      rw [tsum_eq_single n]
      · simp [hτ]
      · intro k hkn
        have hne : (n : ℕ∞) ≠ (k : ℕ∞) := fun h ↦ hkn (Nat.cast_injective h.symm)
        simp [hτ, hne]
  rw [heq]
  refine Measurable.tsum fun n ↦ ?_
  have hmeas_set : MeasurableSet {w' : EpisodePath X A | firstVisitTime z w' = (n : ℕ∞)} :=
    (episodeFiltration X A).le n _ (measurableSet_firstVisitTime_eq_coe z n)
  exact (M.measurable_totalReward.comp (measurable_shift_iterate n)).indicator hmeas_set

private lemma markovChainLaw_smul {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0∞) (ν : Measure α) (κ : Kernel α α) [IsMarkovKernel κ] :
    markovChainLaw (c • ν) κ = c • markovChainLaw ν κ := by
  ext s hs
  rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_smul_measure,
    smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.bind_apply hs (Kernel.aemeasurable _)]

private lemma FiniteMDP.map_shift_succ_restrict_episodeLawFromInit
    (ν : PMF (StateAction X A)) (π : SMPolicy X A) (z : StateAction X A) (n : ℕ)
    {B : Set (EpisodePath X A)} (hB : MeasurableSet[episodeFiltration X A n] B)
    (hBz : B ⊆ {w : EpisodePath X A | (w n).1 = z}) :
    ((M.episodeLawFromInit ν π).restrict B).map ((shift (EpisodeStep X A))^[n + 1]) =
      (M.episodeLawFromInit ν π B) •
        ((M.episodeLawFromInit (PMF.pure z) π).map (shift (EpisodeStep X A))) := by
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  have _ : IsProbabilityMeasure (initFromPMF ν) := isProbabilityMeasure_initFromPMF ν
  have _ : IsProbabilityMeasure (M.episodeLawFromInit ν π) :=
    M.isProbabilityMeasure_episodeLawFromInit ν π
  set μ := M.episodeLawFromInit ν π
  have hB_meas : MeasurableSet B := (episodeFiltration X A).le n _ hB
  have hB_pre := (Filtration.piLE_eq_comap_prefix (α := EpisodeStep X A) n) ▸ hB
  obtain ⟨A₀, hA₀, rfl⟩ := hB_pre
  have hshift_comp : (shift (EpisodeStep X A))^[n + 1] =
      shift (EpisodeStep X A) ∘ (shift (EpisodeStep X A))^[n] := Function.iterate_succ' _ n
  rw [hshift_comp, ← Measure.map_map measurable_shift (measurable_shift_iterate n)]
  have hμ_def : μ = markovChainLaw (initFromPMF ν) (M.smStepKernel π) :=
    M.episodeLawFromInit_def ν π
  have hstep1 : (μ.restrict ((fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀)).map
      ((shift (EpisodeStep X A))^[n]) =
      markovChainLaw (((μ.restrict ((fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀)).map
        fun x ↦ x n)) (M.smStepKernel π) := by
    rw [hμ_def]
    exact Measure.markovChainLaw_restrict_map_shift_iterate
      (initFromPMF ν) (M.smStepKernel π) n hA₀
  rw [hstep1]
  have _ : IsFiniteMeasure ((μ.restrict ((fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀)).map
      fun x ↦ x n) := by
    refine ⟨?_⟩
    rw [Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact measure_lt_top μ _
  have hstep2 := Measure.markovChainLaw_map_shift_iterate
    ((μ.restrict ((fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀)).map fun x ↦ x n)
    (M.smStepKernel π) 1
  simp only [Function.iterate_one, pow_one] at hstep2
  rw [hstep2]
  have hinit_eq : (M.smStepKernel π) ∘ₘ
      ((μ.restrict ((fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀)).map fun x ↦ x n) =
      (μ ((fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀)) • M.stepDistFrom z π := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hs) (measurable_pi_apply n),
      smul_apply, smul_eq_mul]
    have hcongr : ∫⁻ w in (fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀, M.smStepKernel π (w n) s ∂μ =
        ∫⁻ _ in (fun x (i : Fin (n + 1)) ↦ x i.1) ⁻¹' A₀, M.stepDistFrom z π s ∂μ := by
      refine setLIntegral_congr_fun hB_meas fun w hw ↦ ?_
      rw [FiniteMDP.smStepKernel_apply, hBz hw]
    rw [hcongr, setLIntegral_const, mul_comm]
  rw [hinit_eq, markovChainLaw_smul]
  congr 1
  have h0 := M.map_shift_markovChainLaw_dirac π z 0
  rw [M.episodeLawFromInit_def (PMF.pure z) π, initFromPMF_pure]
  exact h0.symm

private lemma FiniteMDP.setLIntegral_firstVisitReturn_comp
    (ν : PMF (StateAction X A)) (π : SMPolicy X A) (z : StateAction X A)
    {B : Set (EpisodePath X A)}
    (hB : MeasurableSet[(isStoppingTime_firstVisitTime z).measurableSpace] B)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in B ∩ {w | firstVisitTime z w ≠ ⊤}, g (M.firstVisitReturn z w)
        ∂(M.episodeLawFromInit ν π) =
      (M.episodeLawFromInit ν π) (B ∩ {w | firstVisitTime z w ≠ ⊤}) *
        ∫⁻ w, g (M.totalReward w) ∂(M.episodeLawFromInit (PMF.pure z) π) := by
  set μ := M.episodeLawFromInit ν π
  set μz := M.episodeLawFromInit (PMF.pure z) π
  set S : ℕ → Set (EpisodePath X A) :=
    fun n ↦ B ∩ {w : EpisodePath X A | firstVisitTime z w = (n : ℕ∞)}
  have hS_filt : ∀ n, MeasurableSet[episodeFiltration X A n] (S n) :=
    fun n ↦ measurableSet_inter_firstVisitTime_eq z hB n
  have hS_meas : ∀ n, MeasurableSet (S n) :=
    fun n ↦ (episodeFiltration X A).le n _ (hS_filt n)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    refine Set.disjoint_left.2 fun w hwi hwj ↦ hij ?_
    exact Nat.cast_injective (hwi.2.symm.trans hwj.2)
  have hS_union : B ∩ {w : EpisodePath X A | firstVisitTime z w ≠ ⊤} = ⋃ n : ℕ, S n := by
    ext w
    simp only [S, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hwB, hne⟩
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
      exact ⟨n, hwB, hn.symm⟩
    · rintro ⟨n, hwB, hwn⟩
      exact ⟨hwB, by rw [hwn]; exact ENat.natCast_ne_top n⟩
  let f : EpisodePath X A → ℝ := fun w ↦ ∑' t : ℕ, M.γ ^ t * (w t).2
  have hf_meas : Measurable f :=
    Measurable.tsum fun t ↦ measurable_const.mul (measurable_snd.comp (measurable_pi_apply t))
  have htot_eq : ∀ w : EpisodePath X A, M.totalReward w = f (shift (EpisodeStep X A) w) :=
    fun w ↦ by simp only [FiniteMDP.totalReward_def, f, shift_apply]
  have hterm : ∀ n : ℕ,
      ∫⁻ w in S n, g (M.firstVisitReturn z w) ∂μ = μ (S n) * ∫⁻ w, g (M.totalReward w) ∂μz := by
    intro n
    have hcongr : ∫⁻ w in S n, g (M.firstVisitReturn z w) ∂μ =
        ∫⁻ w in S n, g (f ((shift (EpisodeStep X A))^[n + 1] w)) ∂μ := by
      refine setLIntegral_congr_fun (hS_meas n) fun w hw ↦ ?_
      rw [M.firstVisitReturn_of_eq_coe hw.2, htot_eq]
      congr 2
      exact (Function.iterate_succ_apply' (shift (EpisodeStep X A)) n w).symm
    have hgf : Measurable (fun w ↦ g (f w)) := hg.comp hf_meas
    rw [hcongr, ← lintegral_map hgf (measurable_shift_iterate (n + 1)),
      M.map_shift_succ_restrict_episodeLawFromInit ν π z n (hS_filt n)
        (fun w hw ↦ stateAction_at_firstVisitTime hw.2),
      lintegral_smul_measure, smul_eq_mul,
      lintegral_map hgf measurable_shift]
    simp_rw [← htot_eq]
    rfl
  rw [hS_union, lintegral_iUnion hS_meas hS_disj, measure_iUnion hS_disj hS_meas]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right]

private lemma FiniteMDP.integrableOn_and_setIntegral_firstVisitReturn_comp
    (ν : PMF (StateAction X A)) (π : SMPolicy X A) (z : StateAction X A)
    {B : Set (EpisodePath X A)}
    (hB : MeasurableSet[(isStoppingTime_firstVisitTime z).measurableSpace] B)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun w ↦ g (M.totalReward w)) (M.episodeLawFromInit (PMF.pure z) π)) :
    IntegrableOn (fun w ↦ g (M.firstVisitReturn z w))
        (B ∩ {w | firstVisitTime z w ≠ ⊤}) (M.episodeLawFromInit ν π) ∧
      ∫ w in B ∩ {w | firstVisitTime z w ≠ ⊤}, g (M.firstVisitReturn z w)
          ∂(M.episodeLawFromInit ν π) =
        (M.episodeLawFromInit ν π).real (B ∩ {w | firstVisitTime z w ≠ ⊤}) *
          ∫ w, g (M.totalReward w) ∂(M.episodeLawFromInit (PMF.pure z) π) := by
  have _ : IsProbabilityMeasure (M.episodeLawFromInit ν π) :=
    M.isProbabilityMeasure_episodeLawFromInit ν π
  have _ : IsProbabilityMeasure (M.episodeLawFromInit (PMF.pure z) π) :=
    M.isProbabilityMeasure_episodeLawFromInit (PMF.pure z) π
  set μ := M.episodeLawFromInit ν π
  set μz := M.episodeLawFromInit (PMF.pure z) π
  have hint : IntegrableOn (fun w ↦ g (M.firstVisitReturn z w))
      (B ∩ {w | firstVisitTime z w ≠ ⊤}) μ := by
    refine ⟨(hg_meas.comp (M.measurable_firstVisitReturn z)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      M.setLIntegral_firstVisitReturn_comp ν π z hB (g := fun r ↦ ‖g r‖ₑ) hg_meas.eNorm]
    exact ENNReal.mul_lt_top (measure_lt_top μ _) hg_int.2
  refine ⟨hint, ?_⟩
  set S : ℕ → Set (EpisodePath X A) :=
    fun n ↦ B ∩ {w : EpisodePath X A | firstVisitTime z w = (n : ℕ∞)}
  have hS_filt : ∀ n, MeasurableSet[episodeFiltration X A n] (S n) :=
    fun n ↦ measurableSet_inter_firstVisitTime_eq z hB n
  have hS_meas : ∀ n, MeasurableSet (S n) :=
    fun n ↦ (episodeFiltration X A).le n _ (hS_filt n)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    refine Set.disjoint_left.2 fun w hwi hwj ↦ hij ?_
    exact Nat.cast_injective (hwi.2.symm.trans hwj.2)
  have hS_union : B ∩ {w : EpisodePath X A | firstVisitTime z w ≠ ⊤} = ⋃ n : ℕ, S n := by
    ext w
    simp only [S, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hwB, hne⟩
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
      exact ⟨n, hwB, hn.symm⟩
    · rintro ⟨n, hwB, hwn⟩
      exact ⟨hwB, by rw [hwn]; exact ENat.natCast_ne_top n⟩
  let f : EpisodePath X A → ℝ := fun w ↦ ∑' t : ℕ, M.γ ^ t * (w t).2
  have hf_meas : Measurable f :=
    Measurable.tsum fun t ↦ measurable_const.mul (measurable_snd.comp (measurable_pi_apply t))
  have htot_eq : ∀ w : EpisodePath X A, M.totalReward w = f (shift (EpisodeStep X A) w) :=
    fun w ↦ by simp only [FiniteMDP.totalReward_def, f, shift_apply]
  have hterm : ∀ n : ℕ,
      ∫ w in S n, g (M.firstVisitReturn z w) ∂μ = μ.real (S n) * ∫ w, g (M.totalReward w) ∂μz := by
    intro n
    have hcongr : ∫ w in S n, g (M.firstVisitReturn z w) ∂μ =
        ∫ w in S n, g (f ((shift (EpisodeStep X A))^[n + 1] w)) ∂μ := by
      refine setIntegral_congr_fun (hS_meas n) fun w hw ↦ ?_
      rw [M.firstVisitReturn_of_eq_coe hw.2, htot_eq]
      congr 2
      exact (Function.iterate_succ_apply' (shift (EpisodeStep X A)) n w).symm
    have hgf : Measurable (fun w ↦ g (f w)) := hg_meas.comp hf_meas
    rw [hcongr,
      ← integral_map (measurable_shift_iterate (n + 1)).aemeasurable hgf.aestronglyMeasurable,
      M.map_shift_succ_restrict_episodeLawFromInit ν π z n (hS_filt n)
        (fun w hw ↦ stateAction_at_firstVisitTime hw.2),
      integral_smul_measure, smul_eq_mul,
      integral_map measurable_shift.aemeasurable hgf.aestronglyMeasurable]
    simp_rw [← htot_eq, Measure.real_def]
    rfl
  rw [hS_union] at hint ⊢
  rw [integral_iUnion hS_meas hS_disj hint]
  simp_rw [hterm]
  rw [tsum_mul_right]
  congr 1
  rw [Measure.real_def, measure_iUnion hS_disj hS_meas,
    ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top μ (S n))]
  rfl

/-- `M.firstVisitReturn z` belongs to `L²(M.episodeLawFromInit ν π)`. -/
theorem FiniteMDP.memLp_two_firstVisitReturn (ν : PMF (StateAction X A)) (π : SMPolicy X A)
    (z : StateAction X A) :
    MemLp (M.firstVisitReturn z) 2 (M.episodeLawFromInit ν π) := by
  have _ : IsProbabilityMeasure (M.episodeLawFromInit ν π) :=
    M.isProbabilityMeasure_episodeLawFromInit ν π
  have _ : IsProbabilityMeasure (M.episodeLawFromInit (PMF.pure z) π) :=
    M.isProbabilityMeasure_episodeLawFromInit (PMF.pure z) π
  refine (memLp_two_iff_integrable_sq (M.measurable_firstVisitReturn z).aestronglyMeasurable).2 ?_
  have hsq_pure : Integrable (fun w ↦ (M.totalReward w) ^ 2)
      (M.episodeLawFromInit (PMF.pure z) π) :=
    (memLp_two_iff_integrable_sq M.measurable_totalReward.aestronglyMeasurable).1
      (M.integral_totalReward_sq_le_episodeLawFromInit (PMF.pure z) π).1
  have hint_on := (M.integrableOn_and_setIntegral_firstVisitReturn_comp ν π z MeasurableSet.univ
    (g := fun r : ℝ ↦ r ^ 2) (measurable_id.pow_const 2) hsq_pure).1
  rw [Set.univ_inter] at hint_on
  rw [← integrableOn_univ]
  have hmeas_ne := measurableSet_firstVisitTime_ne_top z
  rw [show (Set.univ : Set (EpisodePath X A)) =
      {w | firstVisitTime z w ≠ ⊤} ∪ {w | firstVisitTime z w ≠ ⊤}ᶜ from
    (Set.union_compl_self _).symm]
  refine hint_on.union ?_
  have hzero : EqOn (fun w ↦ (M.firstVisitReturn z w) ^ 2) (fun _ ↦ 0)
      {w | firstVisitTime z w ≠ ⊤}ᶜ := fun w hw ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hw
    simp [M.firstVisitReturn_eq_zero_of_eq_top hw]
  exact (integrableOn_zero).congr_fun hzero.symm hmeas_ne.compl

/-- Single-episode strong Markov identity: for every stopped-$\sigma$-algebra event `B`,
`∫ w in B, G_z(w) dℙ_{ν, π} = ℙ_{ν, π}(B ∩ {τ_z < ∞}) * Q_π(z)`. -/
theorem FiniteMDP.setIntegral_firstVisitReturn_eq (ν : PMF (StateAction X A)) (π : SMPolicy X A)
    (z : StateAction X A) {B : Set (EpisodePath X A)}
    (hB : MeasurableSet[(isStoppingTime_firstVisitTime z).measurableSpace] B) :
    ∫ w in B, M.firstVisitReturn z w ∂(M.episodeLawFromInit ν π) =
      (M.episodeLawFromInit ν π).real (B ∩ {w | firstVisitTime z w ≠ ⊤}) * M.qValueSM π z := by
  have _ : IsProbabilityMeasure (M.episodeLawFromInit ν π) :=
    M.isProbabilityMeasure_episodeLawFromInit ν π
  have _ : IsProbabilityMeasure (M.episodeLawFromInit (PMF.pure z) π) :=
    M.isProbabilityMeasure_episodeLawFromInit (PMF.pure z) π
  have hB_meas : MeasurableSet B := (isStoppingTime_firstVisitTime z).measurableSpace_le _ hB
  have hne_meas : MeasurableSet {w : EpisodePath X A | firstVisitTime z w ≠ ⊤} :=
    measurableSet_firstVisitTime_ne_top z
  have htot_int : Integrable M.totalReward (M.episodeLawFromInit (PMF.pure z) π) :=
    (M.integral_totalReward_sq_le_episodeLawFromInit (PMF.pure z) π).1.integrable one_le_two
  have hsplit : B = (B ∩ {w | firstVisitTime z w ≠ ⊤}) ∪ (B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ) :=
    (Set.inter_union_compl B _).symm
  have hdisj : Disjoint (B ∩ {w | firstVisitTime z w ≠ ⊤}) (B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hres := M.integrableOn_and_setIntegral_firstVisitReturn_comp ν π z hB
    (g := fun r : ℝ ↦ r) measurable_id htot_int
  have hcompl_zero : ∫ w in B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ, M.firstVisitReturn z w
      ∂(M.episodeLawFromInit ν π) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_not] at hw
    exact M.firstVisitReturn_eq_zero_of_eq_top hw.2
  have hcompl_int : IntegrableOn (M.firstVisitReturn z)
      (B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ) (M.episodeLawFromInit ν π) :=
    ((M.memLp_two_firstVisitReturn ν π z).integrable one_le_two).integrableOn
  conv_lhs => rw [hsplit]
  rw [setIntegral_union hdisj (hB_meas.inter hne_meas.compl) hres.1 hcompl_int,
    hcompl_zero, add_zero, hres.2, M.integral_totalReward_pure π z]

/-- Single-episode strong Markov second-moment bound: for every stopped-$\sigma$-algebra event `B`,
`∫ w in B, G_z(w)^2 dℙ_{ν, π} ≤ ℙ_{ν, π}(B ∩ {τ_z < ∞}) * (K / (1 - γ)^2)`. -/
theorem FiniteMDP.setIntegral_firstVisitReturn_sq_le (ν : PMF (StateAction X A))
    (π : SMPolicy X A) (z : StateAction X A) {B : Set (EpisodePath X A)}
    (hB : MeasurableSet[(isStoppingTime_firstVisitTime z).measurableSpace] B) :
    ∫ w in B, (M.firstVisitReturn z w) ^ 2 ∂(M.episodeLawFromInit ν π) ≤
      (M.episodeLawFromInit ν π).real (B ∩ {w | firstVisitTime z w ≠ ⊤}) *
        (M.secondMomentBound / (1 - M.γ) ^ 2) := by
  have _ : IsProbabilityMeasure (M.episodeLawFromInit ν π) :=
    M.isProbabilityMeasure_episodeLawFromInit ν π
  have _ : IsProbabilityMeasure (M.episodeLawFromInit (PMF.pure z) π) :=
    M.isProbabilityMeasure_episodeLawFromInit (PMF.pure z) π
  have hB_meas : MeasurableSet B := (isStoppingTime_firstVisitTime z).measurableSpace_le _ hB
  have hne_meas : MeasurableSet {w : EpisodePath X A | firstVisitTime z w ≠ ⊤} :=
    measurableSet_firstVisitTime_ne_top z
  have hsq := M.integral_totalReward_sq_le_episodeLawFromInit (PMF.pure z) π
  have hsq_int : Integrable (fun w ↦ (M.totalReward w) ^ 2)
      (M.episodeLawFromInit (PMF.pure z) π) :=
    (memLp_two_iff_integrable_sq M.measurable_totalReward.aestronglyMeasurable).1 hsq.1
  have hres := M.integrableOn_and_setIntegral_firstVisitReturn_comp ν π z hB
    (g := fun r : ℝ ↦ r ^ 2) (measurable_id.pow_const 2) hsq_int
  have hsplit : B = (B ∩ {w | firstVisitTime z w ≠ ⊤}) ∪ (B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ) :=
    (Set.inter_union_compl B _).symm
  have hdisj : Disjoint (B ∩ {w | firstVisitTime z w ≠ ⊤}) (B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hcompl_zero : ∫ w in B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ, (M.firstVisitReturn z w) ^ 2
      ∂(M.episodeLawFromInit ν π) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_not] at hw
    simp [M.firstVisitReturn_eq_zero_of_eq_top hw.2]
  have hcompl_int : IntegrableOn (fun w ↦ (M.firstVisitReturn z w) ^ 2)
      (B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ) (M.episodeLawFromInit ν π) :=
    ((memLp_two_iff_integrable_sq (M.measurable_firstVisitReturn z).aestronglyMeasurable).1
      (M.memLp_two_firstVisitReturn ν π z)).integrableOn
  conv_lhs => rw [hsplit]
  rw [setIntegral_union hdisj (hB_meas.inter hne_meas.compl) hres.1 hcompl_int,
    hcompl_zero, add_zero, hres.2]
  exact mul_le_mul_of_nonneg_left hsq.2 ENNReal.toReal_nonneg

/-- Centered second-moment bound for `M.totalReward` starting at `z`:
`∫ w, (G(w) - Q_π(z))^2 dℙ_{z, π} ≤ K / (1 - γ)^2`. -/
lemma FiniteMDP.integral_totalReward_sub_qValueSM_sq_le (π : SMPolicy X A)
    (z : StateAction X A) :
    Integrable (fun w ↦ (M.totalReward w - M.qValueSM π z) ^ 2)
        (M.episodeLawFromInit (PMF.pure z) π) ∧
      ∫ w, (M.totalReward w - M.qValueSM π z) ^ 2 ∂(M.episodeLawFromInit (PMF.pure z) π) ≤
        M.secondMomentBound / (1 - M.γ) ^ 2 := by
  have _ : IsProbabilityMeasure (M.episodeLawFromInit (PMF.pure z) π) :=
    M.isProbabilityMeasure_episodeLawFromInit (PMF.pure z) π
  set μz := M.episodeLawFromInit (PMF.pure z) π
  set q := M.qValueSM π z
  have h2 := M.integral_totalReward_sq_le_episodeLawFromInit (PMF.pure z) π
  have hsq_int : Integrable (fun w ↦ (M.totalReward w) ^ 2) μz :=
    (memLp_two_iff_integrable_sq M.measurable_totalReward.aestronglyMeasurable).1 h2.1
  have htot_int : Integrable M.totalReward μz := h2.1.integrable one_le_two
  have hsub_int : Integrable (fun w ↦ (M.totalReward w) ^ 2 - (2 * q) * M.totalReward w) μz :=
    hsq_int.sub (htot_int.const_mul (2 * q))
  have hexpand : (fun w ↦ (M.totalReward w - q) ^ 2) =
      fun w ↦ ((M.totalReward w) ^ 2 - (2 * q) * M.totalReward w) + q ^ 2 := by
    funext w; ring
  have hint : Integrable (fun w ↦ (M.totalReward w - q) ^ 2) μz := by
    rw [hexpand]
    exact hsub_int.add (integrable_const (q ^ 2))
  refine ⟨hint, ?_⟩
  rw [hexpand, integral_add hsub_int (integrable_const (q ^ 2)),
    integral_sub hsq_int (htot_int.const_mul (2 * q)), integral_const_mul,
    M.integral_totalReward_pure π z, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hq_sq : 0 ≤ q ^ 2 := sq_nonneg q
  linarith [h2.2]

/-- Single-episode strong Markov conditional-variance identity: for every stopped-$\sigma$-algebra
event `B`, the centered squared return integrates to
`ℙ_{ν, π}(B ∩ {τ_z < ∞}) * Var_{z, π}(G)`. -/
lemma FiniteMDP.setIntegral_firstVisitReturn_sub_qValueSM_sq_eq
    (ν : PMF (StateAction X A)) (π : SMPolicy X A) (z : StateAction X A)
    {B : Set (EpisodePath X A)}
    (hB : MeasurableSet[(isStoppingTime_firstVisitTime z).measurableSpace] B) :
    ∫ w in B, (if firstVisitTime z w ≠ ⊤ then (M.firstVisitReturn z w - M.qValueSM π z) ^ 2 else 0)
        ∂(M.episodeLawFromInit ν π) =
      (M.episodeLawFromInit ν π).real (B ∩ {w | firstVisitTime z w ≠ ⊤}) *
        ∫ w, (M.totalReward w - M.qValueSM π z) ^ 2 ∂(M.episodeLawFromInit (PMF.pure z) π) := by
  have _ : IsProbabilityMeasure (M.episodeLawFromInit ν π) :=
    M.isProbabilityMeasure_episodeLawFromInit ν π
  have hB_meas : MeasurableSet B := (isStoppingTime_firstVisitTime z).measurableSpace_le _ hB
  have hne_meas : MeasurableSet {w : EpisodePath X A | firstVisitTime z w ≠ ⊤} :=
    measurableSet_firstVisitTime_ne_top z
  have hg_meas : Measurable (fun r : ℝ ↦ (r - M.qValueSM π z) ^ 2) :=
    (measurable_id.sub measurable_const).pow_const 2
  have hres := M.integrableOn_and_setIntegral_firstVisitReturn_comp ν π z hB hg_meas
    (M.integral_totalReward_sub_qValueSM_sq_le π z).1
  have hsplit : B = (B ∩ {w | firstVisitTime z w ≠ ⊤}) ∪ (B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ) :=
    (Set.inter_union_compl B _).symm
  have hdisj : Disjoint (B ∩ {w | firstVisitTime z w ≠ ⊤}) (B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hon_eq : EqOn
      (fun w ↦ if firstVisitTime z w ≠ ⊤ then (M.firstVisitReturn z w - M.qValueSM π z) ^ 2 else 0)
      (fun w ↦ (M.firstVisitReturn z w - M.qValueSM π z) ^ 2)
      (B ∩ {w | firstVisitTime z w ≠ ⊤}) := fun _ hw ↦ ite_eq_left hw.2
  have hcompl_eq : EqOn
      (fun w ↦ if firstVisitTime z w ≠ ⊤ then (M.firstVisitReturn z w - M.qValueSM π z) ^ 2 else 0)
      (fun _ ↦ 0)
      (B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ) := fun _ hw ↦ ite_eq_right hw.2
  have hint1 : IntegrableOn
      (fun w ↦ if firstVisitTime z w ≠ ⊤ then (M.firstVisitReturn z w - M.qValueSM π z) ^ 2 else 0)
      (B ∩ {w | firstVisitTime z w ≠ ⊤}) (M.episodeLawFromInit ν π) :=
    hres.1.congr_fun hon_eq.symm (hB_meas.inter hne_meas)
  have hint2 : IntegrableOn
      (fun w ↦ if firstVisitTime z w ≠ ⊤ then (M.firstVisitReturn z w - M.qValueSM π z) ^ 2 else 0)
      (B ∩ {w | firstVisitTime z w ≠ ⊤}ᶜ) (M.episodeLawFromInit ν π) :=
    integrableOn_zero.congr_fun hcompl_eq.symm (hB_meas.inter hne_meas.compl)
  conv_lhs => rw [hsplit]
  rw [setIntegral_union hdisj (hB_meas.inter hne_meas.compl) hint1 hint2,
    setIntegral_congr_fun (hB_meas.inter hne_meas) hon_eq,
    setIntegral_congr_fun (hB_meas.inter hne_meas.compl) hcompl_eq,
    integral_zero, add_zero, hres.2]

/-- Single-episode strong Markov conditional-variance upper bound: for every
stopped-$\sigma$-algebra event `B`,
`∫ w in B, 𝟙_{τ_z < ∞} (G_z(w) - Q_π(z))^2 dℙ_{ν, π} ≤ ℙ_{ν, π}(B ∩ {τ_z < ∞}) * (K / (1 - γ)^2)`.
-/
theorem FiniteMDP.setIntegral_firstVisitReturn_sub_qValueSM_sq_le
    (ν : PMF (StateAction X A)) (π : SMPolicy X A) (z : StateAction X A)
    {B : Set (EpisodePath X A)}
    (hB : MeasurableSet[(isStoppingTime_firstVisitTime z).measurableSpace] B) :
    ∫ w in B, (if firstVisitTime z w ≠ ⊤ then (M.firstVisitReturn z w - M.qValueSM π z) ^ 2 else 0)
        ∂(M.episodeLawFromInit ν π) ≤
      (M.episodeLawFromInit ν π).real (B ∩ {w | firstVisitTime z w ≠ ⊤}) *
        (M.secondMomentBound / (1 - M.γ) ^ 2) := by
  rw [M.setIntegral_firstVisitReturn_sub_qValueSM_sq_eq ν π z hB]
  exact mul_le_mul_of_nonneg_left (M.integral_totalReward_sub_qValueSM_sq_le π z).2
    ENNReal.toReal_nonneg

/-- Exact probability of starting at `(X_0, A_0) = z` under `M.episodeLawFromInit ν π`. -/
theorem FiniteMDP.episodeLawFromInit_eval_zero_eq (ν : PMF (StateAction X A)) (π : SMPolicy X A)
    (z : StateAction X A) :
    M.episodeLawFromInit ν π {w : EpisodePath X A | (w 0).1 = z} = ν z := by
  classical
  have _ : IsMarkovKernel (M.smStepKernel π) := M.isMarkovKernel_smStepKernel π
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have hs : MeasurableSet ({p : EpisodeStep X A | p.1 = z}) :=
    measurable_fst (MeasurableSet.of_discrete (s := {z}))
  rw [M.episodeLawFromInit_def,
    show {w : EpisodePath X A | (w 0).1 = z} =
        (fun w : EpisodePath X A ↦ w 0) ⁻¹' {p : EpisodeStep X A | p.1 = z} from rfl,
    ← Measure.map_apply (measurable_pi_apply 0) hs,
    TauCeti.Probability.markovChainLaw_map_eval_zero, initFromPMF_apply ν hs]
  have hterm : ∀ z' : StateAction X A,
      ν z' * ({p : EpisodeStep X A | p.1 = z}).indicator 1 (z', (0 : ℝ)) =
        if z' = z then ν z else 0 := fun z' ↦ by
    by_cases hz : z' = z
    · subst hz; simp
    · simp [hz]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end SingleEpisodeStrongMarkov

/-! ### Measurability of episode laws and `Q`-values -/

section EpisodeLawMeasurability

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] (M : FiniteMDP X A)

private lemma FiniteMDP.measurable_stepDistFrom_apply {Ω : Type*} {m : MeasurableSpace Ω}
    {π : Ω → SMPolicy X A} (hπ : ∀ x a, Measurable[m] (fun ω ↦ π ω x a))
    (z : StateAction X A) {s : Set (EpisodeStep X A)} (hs : MeasurableSet s) :
    Measurable[m] (fun ω ↦ M.stepDistFrom z (π ω) s) := by
  simp_rw [M.stepDistFrom_apply z _ hs]
  refine Finset.measurable_sum Finset.univ fun z' _ ↦ ?_
  exact ((measurable_const.mul (hπ z'.1 z'.2)).mul measurable_const)

variable [∀ x, DiscreteMeasurableSpace (A x)]

private lemma FiniteMDP.measurable_episodeLawFromInit_prefix_rect {Ω : Type*}
    {m : MeasurableSpace Ω}
    {ν : Ω → PMF (StateAction X A)} {π : Ω → SMPolicy X A}
    (hν : ∀ z, Measurable[m] (fun ω ↦ ν ω z))
    (hπ : ∀ x a, Measurable[m] (fun ω ↦ π ω x a)) :
    ∀ (n : ℕ) (C : Fin (n + 1) → Set (EpisodeStep X A)), (∀ i, MeasurableSet (C i)) →
      Measurable[m]
        (fun ω ↦ M.episodeLawFromInit (ν ω) (π ω) {w | ∀ i : Fin (n + 1), w i.1 ∈ C i})
  | 0, C, hC => by
    have hEq : ∀ ω, M.episodeLawFromInit (ν ω) (π ω) {w | ∀ i : Fin 1, w i.1 ∈ C i} =
        initFromPMF (ν ω) (C 0) := fun ω ↦ by
      have _ : IsMarkovKernel (M.smStepKernel (π ω)) := M.isMarkovKernel_smStepKernel (π ω)
      rw [M.episodeLawFromInit_def,
        show {w : EpisodePath X A | ∀ i : Fin 1, w i.1 ∈ C i} =
            (fun w : EpisodePath X A ↦ w 0) ⁻¹' C 0 by
          ext w; simp [Fin.forall_fin_one],
        ← Measure.map_apply (measurable_pi_apply 0) (hC 0),
        TauCeti.Probability.markovChainLaw_map_eval_zero]
    simp_rw [hEq, initFromPMF_apply _ (hC 0)]
    refine Finset.measurable_sum Finset.univ fun z _ ↦ (hν z).mul measurable_const
  | n + 1, C, hC => by
    have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
    have ih := FiniteMDP.measurable_episodeLawFromInit_prefix_rect hν hπ n
    let B : Set (EpisodePath X A) := {w | ∀ i : Fin (n + 1), w i.1 ∈ C i.castSucc}
    have hB_filt : MeasurableSet[episodeFiltration X A n] B := by
      have hB_eq : B = ⋂ i : Fin (n + 1), {w : EpisodePath X A | w i.1 ∈ C i.castSucc} := by
        ext w; simp [B]
      rw [hB_eq]
      refine MeasurableSet.iInter fun i ↦ ?_
      have hi : i.1 ≤ n := Nat.lt_succ_iff.1 i.2
      have hmi : Measurable[episodeFiltration X A n] (fun w : EpisodePath X A ↦ w i.1) :=
        (Filtration.adapted_piLE (X := fun _ : ℕ ↦ EpisodeStep X A) i.1).mono
          ((episodeFiltration X A).mono hi) le_rfl
      exact hmi (hC i.castSucc)
    have hB_meas : MeasurableSet B := (episodeFiltration X A).le n _ hB_filt
    have hrect_eq : {w : EpisodePath X A | ∀ i : Fin (n + 2), w i.1 ∈ C i} =
        B ∩ (fun w : EpisodePath X A ↦ w (n + 1)) ⁻¹' C (Fin.last (n + 1)) := by
      ext w
      simp only [B, mem_ofPred_eq, mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hw
        exact ⟨fun i ↦ hw i.castSucc, hw (Fin.last (n + 1))⟩
      · rintro ⟨hpre, hlast⟩ i
        refine Fin.lastCases hlast (fun j ↦ hpre j) i
    let C' : StateAction X A → Fin (n + 1) → Set (EpisodeStep X A) := fun z i ↦
      if i = Fin.last n then C i.castSucc ∩ {p : EpisodeStep X A | p.1 = z} else C i.castSucc
    have hC'_meas : ∀ z i, MeasurableSet (C' z i) := fun z i ↦ by
      dsimp only [C']
      split_ifs
      · exact (hC i.castSucc).inter (measurable_fst (MeasurableSet.of_discrete (s := {z})))
      · exact hC i.castSucc
    have hsplit_eq : ∀ ω,
        M.episodeLawFromInit (ν ω) (π ω) {w | ∀ i : Fin (n + 2), w i.1 ∈ C i} =
          ∑ z : StateAction X A,
            M.stepDistFrom z (π ω) (C (Fin.last (n + 1))) *
              M.episodeLawFromInit (ν ω) (π ω) {w | ∀ i : Fin (n + 1), w i.1 ∈ C' z i} := by
      intro ω
      have _ : IsMarkovKernel (M.smStepKernel (π ω)) := M.isMarkovKernel_smStepKernel (π ω)
      have _ : IsProbabilityMeasure (initFromPMF (ν ω)) := isProbabilityMeasure_initFromPMF (ν ω)
      set μ := M.episodeLawFromInit (ν ω) (π ω)
      have hμ_def : μ = markovChainLaw (initFromPMF (ν ω)) (M.smStepKernel (π ω)) :=
        M.episodeLawFromInit_def (ν ω) (π ω)
      conv_lhs => rw [hrect_eq, hμ_def]
      rw [Measure.markovChainLaw_inter_preimage_eval_succ (initFromPMF (ν ω))
          (M.smStepKernel (π ω)) n hB_filt (hC (Fin.last (n + 1))),
        ← hμ_def]
      have hdecomp : B = ⋃ z : StateAction X A, (B ∩ {w : EpisodePath X A | (w n).1 = z}) := by
        ext w; simp
      have hpiece_meas : ∀ z : StateAction X A,
          MeasurableSet (B ∩ {w : EpisodePath X A | (w n).1 = z}) := fun z ↦
        hB_meas.inter ((measurable_fst.comp (measurable_pi_apply n))
          (MeasurableSet.of_discrete (s := {z})))
      have hpiece_disj : Pairwise (Function.onFun Disjoint fun z : StateAction X A ↦
          B ∩ {w : EpisodePath X A | (w n).1 = z}) := by
        intro z₁ z₂ hne
        exact Set.disjoint_left.2 fun w h1 h2 ↦ hne (h1.2.symm.trans h2.2)
      rw [hdecomp, lintegral_iUnion hpiece_meas hpiece_disj, tsum_fintype]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hcongr : ∫⁻ w in B ∩ {w | (w n).1 = z}, M.smStepKernel (π ω) (w n)
            (C (Fin.last (n + 1))) ∂μ =
          ∫⁻ _ in B ∩ {w | (w n).1 = z}, M.stepDistFrom z (π ω) (C (Fin.last (n + 1))) ∂μ := by
        refine setLIntegral_congr_fun (hpiece_meas z) fun w hw ↦ ?_
        rw [FiniteMDP.smStepKernel_apply, hw.2]
      rw [hcongr, setLIntegral_const]
      congr 2
      ext w
      simp only [B, C', mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hw, hwn⟩ i
        split_ifs with hi
        · subst hi; exact ⟨hw _, hwn⟩
        · exact hw i
      · intro hw
        refine ⟨fun i ↦ ?_, ?_⟩
        · have hi := hw i
          split_ifs at hi
          · exact hi.1
          · exact hi
        · have hlast := hw (Fin.last n)
          simp only [ite_true] at hlast
          exact hlast.2
    simp_rw [hsplit_eq]
    refine Finset.measurable_sum Finset.univ fun z _ ↦ ?_
    exact (M.measurable_stepDistFrom_apply hπ z (hC (Fin.last (n + 1)))).mul
      (ih (C' z) (hC'_meas z))

/-- Measurability of the episode path law `ω ↦ M.episodeLawFromInit (ν ω) (π ω)` as a measure-valued
function whenever the coordinate evaluations of `ν` and `π` are `m`-measurable. -/
theorem FiniteMDP.measurable_episodeLawFromInit {Ω : Type*} {m : MeasurableSpace Ω}
    {ν : Ω → PMF (StateAction X A)} {π : Ω → SMPolicy X A}
    (hν : ∀ z, Measurable[m] (fun ω ↦ ν ω z))
    (hπ : ∀ x a, Measurable[m] (fun ω ↦ π ω x a)) :
    @Measurable Ω (Measure (EpisodePath X A)) m inferInstance
      (fun ω ↦ M.episodeLawFromInit (ν ω) (π ω)) := by
  let : MeasurableSpace Ω := m
  have _ : ∀ ω, IsProbabilityMeasure (M.episodeLawFromInit (ν ω) (π ω)) :=
    fun ω ↦ M.isProbabilityMeasure_episodeLawFromInit (ν ω) (π ω)
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders fun s hs ↦ ?_
  rw [measurableCylinders_nat] at hs
  simp only [mem_iUnion, mem_singleton_iff] at hs
  obtain ⟨a, S, hS, rfl⟩ := hs
  let μa : Ω → Measure ((i : Finset.Iic a) → EpisodeStep X A) :=
    fun ω ↦ (M.episodeLawFromInit (ν ω) (π ω)).map (frestrictLe a)
  have _ : ∀ ω, IsProbabilityMeasure (μa ω) := fun ω ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_frestrictLe a).aemeasurable).2 inferInstance
  have hμa_meas : Measurable μa := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi fun t ht ↦ ?_
    rcases ht with ⟨D, hD, rfl⟩
    have hDm : ∀ i : Finset.Iic a, MeasurableSet (D i) := fun i ↦ hD i (Set.mem_univ i)
    let C : Fin (a + 1) → Set (EpisodeStep X A) :=
      fun i ↦ D ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩
    have hC : ∀ i, MeasurableSet (C i) := fun i ↦ hDm _
    have hEq : ∀ ω, μa ω (Set.univ.pi D) =
        M.episodeLawFromInit (ν ω) (π ω) {w | ∀ i : Fin (a + 1), w i.1 ∈ C i} := fun ω ↦ by
      rw [Measure.map_apply (measurable_frestrictLe a) (MeasurableSet.univ_pi hDm)]
      congr 1
      ext w
      simp only [C, Set.mem_preimage, Set.mem_univ_pi, mem_ofPred_eq, frestrictLe_apply]
      constructor
      · intro hw i; exact hw ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩
      · intro hw j; exact hw ⟨j.1, Nat.lt_succ_of_le (Finset.mem_Iic.1 j.2)⟩
    simp_rw [hEq]
    exact M.measurable_episodeLawFromInit_prefix_rect hν hπ a C hC
  have hcyl : ∀ ω, M.episodeLawFromInit (ν ω) (π ω) (cylinder (Finset.Iic a) S) = μa ω S :=
    fun ω ↦ (Measure.map_apply (measurable_frestrictLe a) hS).symm
  simp_rw [hcyl]
  exact (Measure.measurable_coe hS).comp hμa_meas

/-- Measurability of `ω ↦ M.episodeLawFromInit (ν ω) (π ω) B` for every measurable path event `B`.
-/
theorem FiniteMDP.measurable_episodeLawFromInit_apply {Ω : Type*} {m : MeasurableSpace Ω}
    {ν : Ω → PMF (StateAction X A)} {π : Ω → SMPolicy X A}
    (hν : ∀ z, Measurable[m] (fun ω ↦ ν ω z))
    (hπ : ∀ x a, Measurable[m] (fun ω ↦ π ω x a))
    {B : Set (EpisodePath X A)} (hB : MeasurableSet B) :
    Measurable[m] (fun ω ↦ M.episodeLawFromInit (ν ω) (π ω) B) := by
  let : MeasurableSpace Ω := m
  exact (Measure.measurable_coe hB).comp (M.measurable_episodeLawFromInit hν hπ)

/-- Markov kernel `ω ↦ M.episodeLawFromInit (ν ω) (π ω)` induced by `m`-measurable `(ν, π)`. -/
def FiniteMDP.episodeLawKernel {Ω : Type*} (m : MeasurableSpace Ω)
    (ν : Ω → PMF (StateAction X A)) (π : Ω → SMPolicy X A)
    (hν : ∀ z, Measurable[m] (fun ω ↦ ν ω z))
    (hπ : ∀ x a, Measurable[m] (fun ω ↦ π ω x a)) :
    @Kernel Ω (EpisodePath X A) m inferInstance :=
  @Kernel.mk Ω (EpisodePath X A) m inferInstance
    (fun ω ↦ M.episodeLawFromInit (ν ω) (π ω))
    (M.measurable_episodeLawFromInit hν hπ)

/-- Evaluation of `M.episodeLawKernel`. -/
@[simp] lemma FiniteMDP.episodeLawKernel_apply {Ω : Type*} (m : MeasurableSpace Ω)
    (ν : Ω → PMF (StateAction X A)) (π : Ω → SMPolicy X A)
    (hν : ∀ z, Measurable[m] (fun ω ↦ ν ω z))
    (hπ : ∀ x a, Measurable[m] (fun ω ↦ π ω x a)) (ω : Ω) :
    M.episodeLawKernel m ν π hν hπ ω = M.episodeLawFromInit (ν ω) (π ω) := by rfl

/-- `M.episodeLawKernel` is a Markov kernel. -/
theorem FiniteMDP.isMarkovKernel_episodeLawKernel {Ω : Type*} (m : MeasurableSpace Ω)
    (ν : Ω → PMF (StateAction X A)) (π : Ω → SMPolicy X A)
    (hν : ∀ z, Measurable[m] (fun ω ↦ ν ω z))
    (hπ : ∀ x a, Measurable[m] (fun ω ↦ π ω x a)) :
    @IsMarkovKernel Ω (EpisodePath X A) m inferInstance (M.episodeLawKernel m ν π hν hπ) :=
  ⟨fun ω ↦ M.isProbabilityMeasure_episodeLawFromInit (ν ω) (π ω)⟩

/-- Strong `m`-measurability of `ω ↦ M.qValueSM (π ω) z` when `π` has `m`-measurable coordinates.
-/
theorem FiniteMDP.stronglyMeasurable_qValueSM_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {π : Ω → SMPolicy X A} (hπ : ∀ x a, Measurable[m] (fun ω ↦ π ω x a))
    (z : StateAction X A) :
    StronglyMeasurable[m] (fun ω ↦ M.qValueSM (π ω) z) := by
  let : MeasurableSpace Ω := m
  let κ : Kernel Ω (EpisodePath X A) :=
    M.episodeLawKernel m (fun _ ↦ PMF.pure z) π (fun _ ↦ measurable_const) hπ
  have _ : IsMarkovKernel κ := M.isMarkovKernel_episodeLawKernel m _ _ _ _
  have heq : (fun ω ↦ M.qValueSM (π ω) z) = fun ω ↦ ∫ w, M.totalReward w ∂(κ ω) :=
    funext fun ω ↦ (M.integral_totalReward_pure (π ω) z).symm
  rw [heq]
  exact StronglyMeasurable.integral_kernel_prod_right
    (M.measurable_totalReward.comp measurable_snd).stronglyMeasurable

/-- `m`-measurability of `ω ↦ M.qValueSM (π ω) z` when `π` has `m`-measurable coordinates. -/
theorem FiniteMDP.measurable_qValueSM_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {π : Ω → SMPolicy X A} (hπ : ∀ x a, Measurable[m] (fun ω ↦ π ω x a))
    (z : StateAction X A) :
    Measurable[m] (fun ω ↦ M.qValueSM (π ω) z) :=
  (M.stronglyMeasurable_qValueSM_comp hπ z).measurable

end EpisodeLawMeasurability

end Papers.arxiv_2501_08800
