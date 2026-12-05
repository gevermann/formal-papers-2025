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

public import Papers.arxiv_2501_08800.AbsorbingRemark
public import Papers.arxiv_2501_08800.FirstVisit

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Finite-Episode First-Visit Algorithm (Algorithm 3), Remark 8, and Convergence

This module formalizes Subsection 2.5 (Algorithm 3, equations `\eqref{fvf0}`–`\eqref{fvf3}`,
Remark 8 `\label{plur}`), the Section 7 proof of Remark 8, and the finite-episode convergence
theorems combining Theorem 5, Remark 7, and Remark 8 of Sylvain Delattre and Nicolas Fournier,
*Markov Decision Processes: On the
Convergence of the Monte-Carlo First-Visit Algorithm* (`arXiv:2501.08800`), under standard Lean
axioms:

1. **Algorithm 3 iterates (`\eqref{fvf0}`–`\eqref{fvf3}`)**: truncated visit counts
   `truncVisitCount` ($\tilde N_k(x, a)$) and `truncStateVisitCount` ($\tilde N_k(x)$), truncated
   exploration rates `truncFvEps` ($\tilde\varepsilon_k(x) = (1 + \tilde N_k(x))^{-\theta}$),
   empirical truncated first-visit Q-values `FiniteMDP.truncFvQValue` ($\tilde Q^k(x, a)$), and
   $\varepsilon$-greedy policies `FiniteMDP.truncFvPolicy` ($\tilde\pi^k$), together with
   positivity, `stoppedPath`-invariance on non-terminal states, and `pastFiltration`-measurability.
2. **Remark 8 — pathwise and coupled equivalence**: pathwise coincidence of
   Algorithm 3 and Algorithm 2 quantities on absorbing finite-hitting episodes, almost-sure
   finiteness and coincidence on any probability space realizing Algorithm 2
   (`FiniteMDP.ae_truncFv_eq_fv_of_firstVisit`), and the coupled convergence corollary
   (`FiniteMDP.ae_tendsto_truncFv_of_firstVisit`).
3. **Standalone canonical Algorithm 3 law (`FiniteMDP.finiteEpisodeLaw`)**: Ionescu–Tulcea
   realization driven directly by `FiniteMDP.truncFvPolicy`, equality of stopped-trajectory laws
   `FiniteMDP.map_stoppedPath_finiteEpisodeLaw_eq_firstVisitLaw` with `FiniteMDP.firstVisitLaw`,
   and standalone almost-sure convergence of value functions and non-terminal Q-values directly
   under `FiniteMDP.finiteEpisodeLaw` (`FiniteMDP.ae_tendsto_valueSM_finiteEpisodeLaw`,
   `FiniteMDP.ae_tendsto_truncFvQValue_finiteEpisodeLaw`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2501_08800`:

* `truncVisitCount`, `truncStateVisitCount`, `truncFvEps`, `FiniteMDP.truncFvQValue`,
  `FiniteMDP.truncFvPolicy`, `FiniteMDP.isPositiveSMPolicy_truncFvPolicy`,
  `FiniteMDP.isPositiveSMPolicy_fvPolicy`, `FiniteMDP.truncFvQValue_stoppedPath`,
  `FiniteMDP.truncFvPolicy_stoppedPath`, `FiniteMDP.measurable_truncFvQValue_pastFiltration`,
  `FiniteMDP.measurable_truncFvPolicy_pastFiltration`.
* `truncVisitCount_eq_visitCount_of_absorbing`, `FiniteMDP.truncFvQValue_eq_fvQValue_of_absorbing`,
  `FiniteMDP.truncFvPolicy_eq_fvPolicy_of_absorbing`,
  `FiniteMDP.valueSM_truncFvPolicy_eq_fvPolicy_of_absorbing`,
  `FiniteMDP.ae_absorbing_of_hasCondEpisodeLaw`,
  `FiniteMDP.ae_terminalHitTime_lt_top_of_hasCondEpisodeLaw`,
  `FiniteMDP.ae_truncFv_eq_fv_of_firstVisit`, `FiniteMDP.ae_tendsto_truncFv_of_firstVisit`.
* `FiniteMDP.finiteEpisodeLaw`, `FiniteMDP.isProbabilityMeasure_finiteEpisodeLaw`,
  `FiniteMDP.hasCondEpisodeLaw_finiteEpisodeLaw`,
  `FiniteMDP.ae_truncFv_eq_fv_finiteEpisodeLaw`,
  `FiniteMDP.map_stoppedPath_finiteEpisodeLaw_eq_firstVisitLaw`,
  `FiniteMDP.ae_tendsto_valueSM_finiteEpisodeLaw`,
  `FiniteMDP.ae_tendsto_truncFvQValue_finiteEpisodeLaw`.

## Source correspondence

* Subsection 2.5 (Remark 8 `\label{plur}`, Algorithm 3 `\eqref{fvf0}`–`\eqref{fvf3}`) in
  `3revision.tex` (lines 644–692).
* Section 7 (Proof of Remark 8 `\label{plur}`) in `3revision.tex` (lines 1295–1324).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_08800

/-! ### Private helpers -/

section PrivateHelpers

private lemma epsGreedyPolicy_apply_eq_of_eq {X : Type*} {A : X → Type*}
    [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
    {ε₁ ε₂ : X → ℝ} {q₁ q₂ : StateAction X A → ℝ} {x : X}
    (hε : ε₁ x = ε₂ x) (hq : ∀ b : A x, q₁ ⟨x, b⟩ = q₂ ⟨x, b⟩) (a : A x) :
    epsGreedyPolicy ε₁ q₁ x a = epsGreedyPolicy ε₂ q₂ x a := by
  have hfun : (fun b : A x ↦ q₁ ⟨x, b⟩) = fun b : A x ↦ q₂ ⟨x, b⟩ := funext hq
  rw [epsGreedyPolicy_apply, epsGreedyPolicy_apply, hε, hfun]

private lemma measurableSet_tendsto_real {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℝ} (hf : ∀ k, Measurable (f k)) (c : ℝ) :
    MeasurableSet {ω : Ω | Tendsto (fun k ↦ f k ω) atTop (𝓝 c)} := by
  have hset : {ω : Ω | Tendsto (fun k ↦ f k ω) atTop (𝓝 c)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k),
        {ω : Ω | |f k ω - c| < ((m : ℝ) + 1)⁻¹} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
      Real.dist_eq]
    constructor
    · intro h m
      exact h ((m : ℝ) + 1)⁻¹ (by positivity)
    · intro h ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      refine ⟨N, fun k hk ↦ (hN k hk).trans ?_⟩
      simpa only [one_div] using hm
  rw [hset]
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hm : Measurable (fun ω ↦ |f k ω - c|) :=
    continuous_abs.measurable.comp ((hf k).sub measurable_const)
  exact hm measurableSet_Iio

private lemma measurable_valueSM_of_measurable {X : Type*} {A : X → Type*}
    [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    (M : FiniteMDP X A) {Ω : Type*} {m : MeasurableSpace Ω} {π : Ω → SMPolicy X A}
    (hπ : ∀ x a, Measurable[m] (fun ω ↦ π ω x a)) (x : X) :
    Measurable[m] (fun ω ↦ M.valueSM (π ω) x) := by
  let : MeasurableSpace Ω := m
  have hiter : ∀ (N : ℕ) (y : X), Measurable (fun ω ↦ (M.policyBellmanOp (π ω))^[N] 0 y) := by
    intro N
    induction N with
    | zero =>
      intro y
      simp
    | succ N ih =>
      intro y
      have hfun : (fun ω ↦ (M.policyBellmanOp (π ω))^[N + 1] 0 y) =
          fun ω ↦ (∑ a : A y, M.instantReward ⟨y, a⟩ * (π ω y a).toReal) +
            M.γ * ∑ z : X, (∑ a : A y, (M.P ⟨y, a⟩ z).toReal * (π ω y a).toReal) *
              (M.policyBellmanOp (π ω))^[N] 0 z := funext fun ω ↦ by
        rw [Function.iterate_succ_apply', FiniteMDP.policyBellmanOp_def, FiniteMDP.policyReward_def,
          FiniteMDP.policyTransEval_def]
        congr 2
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [FiniteMDP.policyTrans_def]
      rw [hfun]
      refine (Finset.measurable_sum Finset.univ fun a _ ↦
        measurable_const.mul (ENNReal.measurable_toReal.comp (hπ y a))).add ?_
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun z _ ↦ ?_)
      exact (Finset.measurable_sum Finset.univ fun a _ ↦
        measurable_const.mul (ENNReal.measurable_toReal.comp (hπ y a))).mul (ih z)
  refine measurable_of_tendsto_metrizable (fun N ↦ hiter N x) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  have hcont := M.contractingWith_policyBellmanOp (π ω)
  have hfix : Function.IsFixedPt (M.policyBellmanOp (π ω)) (M.valueSM (π ω)) :=
    M.policyBellmanOp_valueSM (π ω)
  have htend : Tendsto (fun N ↦ (M.policyBellmanOp (π ω))^[N] 0) atTop (𝓝 (M.valueSM (π ω))) := by
    have huniq := hcont.fixedPoint_unique hfix
    rw [huniq]
    exact hcont.tendsto_iterate_fixedPoint 0
  exact (continuous_apply x).continuousAt.tendsto.comp htend

private lemma measure_eq_of_map_frestrictLe {E : Type*} [MeasurableSpace E]
    {μ ν : Measure (ℕ → E)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n : ℕ, μ.map (frestrictLe (π := fun _ : ℕ ↦ E) n) =
      ν.map (frestrictLe (π := fun _ : ℕ ↦ E) n)) :
    μ = ν := by
  let C : Set (Set (ℕ → E)) :=
    squareCylinders (fun _ : ℕ ↦ {s : Set E | MeasurableSet s})
  refine ext_of_generate_finite C generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ _ hs _ ht _ ↦ hs.inter ht) (fun _ ↦ MeasurableSet.univ))
    ?_ (by simp)
  intro s hs
  rcases hs with ⟨I, t, ht, rfl⟩
  let n : ℕ := I.sup id
  let S : Set ((i : Finset.Iic n) → E) :=
    ⋂ i : Finset.Iic n, if i.1 ∈ I then {u : (j : Finset.Iic n) → E | u i ∈ t i.1} else Set.univ
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.iInter fun i ↦ ?_
    by_cases hi : i.1 ∈ I
    · simp only [hi, ↓reduceIte]
      exact (measurable_pi_apply i) (ht i.1 (Set.mem_univ i.1))
    · simp only [hi, ↓reduceIte]
      exact MeasurableSet.univ
  have hpre : Set.pi (I : Set ℕ) t = frestrictLe (π := fun _ : ℕ ↦ E) n ⁻¹' S := by
    ext ω
    simp only [Set.mem_pi, Finset.mem_coe, Set.mem_preimage, S, Set.mem_iInter]
    constructor
    · intro hω i
      by_cases hi : i.1 ∈ I
      · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq, frestrictLe_apply]
        exact hω i.1 hi
      · simp [hi]
    · intro hω i hi
      have hle : i ≤ n := Finset.le_sup (f := id) hi
      have hi' := hω ⟨i, Finset.mem_Iic.2 hle⟩
      simpa [hi, frestrictLe_apply] using hi'
  rw [hpre, ← Measure.map_apply (measurable_frestrictLe n) hS_meas, h n,
    Measure.map_apply (measurable_frestrictLe n) hS_meas]

private def snocIic {E : Type*} (n : ℕ)
    (q : ((i : Finset.Iic n) → E) × E) : (i : Finset.Iic (n + 1)) → E :=
  fun i ↦ if hi : i.1 ≤ n then q.1 ⟨i.1, Finset.mem_Iic.2 hi⟩ else q.2

private lemma measurable_snocIic {E : Type*} [MeasurableSpace E] (n : ℕ) :
    Measurable (snocIic (E := E) n) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  dsimp only [snocIic]
  by_cases hi : i.1 ≤ n
  · simp only [hi, ↓reduceDIte]
    exact (measurable_pi_apply (⟨i.1, Finset.mem_Iic.2 hi⟩ : Finset.Iic n)).comp measurable_fst
  · simp only [hi, ↓reduceDIte]
    exact measurable_snd

private lemma snocIic_comp_frestrictLe {E : Type*} (n : ℕ) (ω : ℕ → E) :
    snocIic n (frestrictLe (π := fun _ : ℕ ↦ E) n ω, ω (n + 1)) =
      frestrictLe (π := fun _ : ℕ ↦ E) (n + 1) ω := by
  funext i
  dsimp only [snocIic, frestrictLe_apply]
  by_cases hi : i.1 ≤ n
  · simp only [hi, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]
    have hi_le : i.1 ≤ n + 1 := Finset.mem_Iic.1 i.2
    have hi_eq : i.1 = n + 1 := by omega
    rw [hi_eq]

private lemma measurableSet_absorbingPath {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] (Δ : Set X) :
    MeasurableSet {w : EpisodePath X A |
      ∀ n m : ℕ, (w n).1.1 ∈ Δ → n ≤ m → (w m).1.1 ∈ Δ ∧ (w (m + 1)).2 = 0} := by
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have hset : {w : EpisodePath X A |
      ∀ n m : ℕ, (w n).1.1 ∈ Δ → n ≤ m → (w m).1.1 ∈ Δ ∧ (w (m + 1)).2 = 0} =
      ⋂ n : ℕ, ⋂ m : ℕ, ⋂ (_ : n ≤ m),
        ({w : EpisodePath X A | (w n).1.1 ∉ Δ} ∪
          ({w : EpisodePath X A | (w m).1.1 ∈ Δ} ∩
            {w : EpisodePath X A | (w (m + 1)).2 = 0})) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff]
    refine forall_congr' fun n ↦ forall_congr' fun m ↦ ?_
    constructor
    · intro h hnm
      by_cases hn : (w n).1.1 ∈ Δ
      · exact Or.inr (h hn hnm)
      · exact Or.inl hn
    · intro h hn hnm
      rcases h hnm with hnot | hok
      · exact absurd hn hnot
      · exact hok
  rw [hset]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.union ?_ (MeasurableSet.inter ?_ ?_)
  · exact (measurable_fst.comp (measurable_pi_apply n))
      (@MeasurableSet.of_discrete (StateAction X A) _ _ {z | z.1 ∉ Δ})
  · exact (measurable_fst.comp (measurable_pi_apply m))
      (@MeasurableSet.of_discrete (StateAction X A) _ _ {z | z.1 ∈ Δ})
  · exact (measurable_snd.comp (measurable_pi_apply (m + 1))) (measurableSet_singleton 0)

end PrivateHelpers

/-! ### Algorithm 3 iterates (`\eqref{fvf0}`–`\eqref{fvf3}`) -/

section AlgorithmThreeDefs

variable {X : Type*} {A : X → Type*} {Ω : Type*}

/-- Truncated visit count
$\tilde N_k(z) = \sum_{i < k} \mathbf{1}_{\{\tilde\tau^{i+1}_z < \infty\}}$ counting how many of
the first `k` episodes visit `z` before hitting `Δ`. -/
def truncVisitCount (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (z : StateAction X A) : ℕ :=
  ∑ i ∈ Finset.range k, if truncFirstVisitTime Δ z (ep i ω) ≠ ⊤ then 1 else 0

/-- Definitional unfolding of `truncVisitCount`. -/
lemma truncVisitCount_def (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (z : StateAction X A) :
    truncVisitCount Δ ep k ω z =
      ∑ i ∈ Finset.range k, if truncFirstVisitTime Δ z (ep i ω) ≠ ⊤ then 1 else 0 := by rfl

/-- At `k = 0`, `truncVisitCount` vanishes. -/
@[simp] lemma truncVisitCount_zero (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (ω : Ω)
    (z : StateAction X A) :
    truncVisitCount Δ ep 0 ω z = 0 := by
  simp [truncVisitCount_def]

/-- One-step recursion for `truncVisitCount`. -/
lemma truncVisitCount_succ (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (z : StateAction X A) :
    truncVisitCount Δ ep (k + 1) ω z =
      truncVisitCount Δ ep k ω z + if truncFirstVisitTime Δ z (ep k ω) ≠ ⊤ then 1 else 0 := by
  simp [truncVisitCount_def, Finset.sum_range_succ]

/-- `truncVisitCount` at step `k` depends only on episodes `0, …, k - 1`. -/
lemma truncVisitCount_congr {Ω₁ Ω₂ : Type*} (Δ : Set X) {ep₁ : ℕ → Ω₁ → EpisodePath X A}
    {ep₂ : ℕ → Ω₂ → EpisodePath X A} {k : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂} (z : StateAction X A)
    (h : ∀ i < k, ep₁ i ω₁ = ep₂ i ω₂) :
    truncVisitCount Δ ep₁ k ω₁ z = truncVisitCount Δ ep₂ k ω₂ z := by
  rw [truncVisitCount_def, truncVisitCount_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h i (Finset.mem_range.1 hi)]

/-- For any non-terminal pair `z` (`z.1 ∉ Δ`), `truncVisitCount` is invariant under replacing each
episode by its `stoppedPath Δ`. -/
lemma truncVisitCount_stoppedPath [∀ x, Nonempty (A x)] {Δ : Set X}
    (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) {z : StateAction X A} (hz : z.1 ∉ Δ) :
    truncVisitCount Δ (fun i ω' ↦ stoppedPath Δ (ep i ω')) k ω z =
      truncVisitCount Δ ep k ω z := by
  rw [truncVisitCount_def, truncVisitCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [truncFirstVisitTime_stoppedPath hz]

/-- `truncVisitCount Δ ep k · z` is measurable with respect to `pastFiltration ep h k`. -/
lemma measurable_truncVisitCount_pastFiltration
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    {m0 : MeasurableSpace Ω} (Δ : Set X)
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (z : StateAction X A) :
    Measurable[pastFiltration ep h k] (fun ω ↦ truncVisitCount Δ ep k ω z) := by
  let : MeasurableSpace Ω := pastFiltration ep h k
  have hdef : (fun ω ↦ truncVisitCount Δ ep k ω z) =
      fun ω ↦ ∑ i ∈ Finset.range k,
        if truncFirstVisitTime Δ z (ep i ω) ≠ ⊤ then (1 : ℕ) else 0 := rfl
  rw [hdef]
  refine Finset.measurable_sum (Finset.range k) fun i hi ↦ ?_
  have hep_i : Measurable (ep i) :=
    (comap_measurable (ep i)).mono
      (epFullSigma_le_pastFiltration_of_lt ep h (Finset.mem_range.1 hi)) le_rfl
  have hset : MeasurableSet {ω | truncFirstVisitTime Δ z (ep i ω) ≠ ⊤} :=
    ((measurable_truncFirstVisitTime Δ z).comp hep_i)
      (MeasurableSet.compl (measurableSet_singleton ⊤))
  exact Measurable.ite hset measurable_const measurable_const

section TruncStateAndEps

variable [∀ x, Fintype (A x)]

/-- Total truncated state visit count $\tilde N_k(x) = \sum_{a \in \mathcal{A}_x} \tilde N_k(x, a)$
over the first `k` episodes. -/
def truncStateVisitCount (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (x : X) : ℕ :=
  ∑ a : A x, truncVisitCount Δ ep k ω ⟨x, a⟩

/-- Definitional unfolding of `truncStateVisitCount`. -/
lemma truncStateVisitCount_def (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (x : X) :
    truncStateVisitCount Δ ep k ω x = ∑ a : A x, truncVisitCount Δ ep k ω ⟨x, a⟩ := by rfl

/-- At `k = 0`, `truncStateVisitCount` vanishes. -/
@[simp] lemma truncStateVisitCount_zero (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (ω : Ω)
    (x : X) :
    truncStateVisitCount Δ ep 0 ω x = 0 := by
  simp [truncStateVisitCount_def]

/-- `truncStateVisitCount` at step `k` depends only on episodes `0, …, k - 1`. -/
lemma truncStateVisitCount_congr {Ω₁ Ω₂ : Type*} (Δ : Set X) {ep₁ : ℕ → Ω₁ → EpisodePath X A}
    {ep₂ : ℕ → Ω₂ → EpisodePath X A} {k : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂} (x : X)
    (h : ∀ i < k, ep₁ i ω₁ = ep₂ i ω₂) :
    truncStateVisitCount Δ ep₁ k ω₁ x = truncStateVisitCount Δ ep₂ k ω₂ x := by
  rw [truncStateVisitCount_def, truncStateVisitCount_def]
  exact Finset.sum_congr rfl fun a _ ↦ truncVisitCount_congr Δ ⟨x, a⟩ h

/-- For any non-terminal state `x ∉ Δ`, `truncStateVisitCount` is invariant under replacing each
episode by its `stoppedPath Δ`. -/
lemma truncStateVisitCount_stoppedPath [∀ x, Nonempty (A x)] {Δ : Set X}
    (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) {x : X} (hx : x ∉ Δ) :
    truncStateVisitCount Δ (fun i ω' ↦ stoppedPath Δ (ep i ω')) k ω x =
      truncStateVisitCount Δ ep k ω x := by
  rw [truncStateVisitCount_def, truncStateVisitCount_def]
  exact Finset.sum_congr rfl fun a _ ↦ truncVisitCount_stoppedPath ep k ω hx

/-- `truncStateVisitCount Δ ep k · x` is measurable with respect to `pastFiltration ep h k`. -/
lemma measurable_truncStateVisitCount_pastFiltration
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    {m0 : MeasurableSpace Ω} (Δ : Set X)
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (x : X) :
    Measurable[pastFiltration ep h k] (fun ω ↦ truncStateVisitCount Δ ep k ω x) := by
  let : MeasurableSpace Ω := pastFiltration ep h k
  have hdef : (fun ω ↦ truncStateVisitCount Δ ep k ω x) =
      fun ω ↦ ∑ a : A x, truncVisitCount Δ ep k ω ⟨x, a⟩ := rfl
  rw [hdef]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    measurable_truncVisitCount_pastFiltration Δ ep h k ⟨x, a⟩

/-- Truncated exploration rate schedule $\tilde\varepsilon_k(x) = (1 + \tilde N_k(x))^{-\theta}$
for Algorithm 3 (`\eqref{fvf1}`). -/
def truncFvEps (θ : ℝ) (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (x : X) : ℝ :=
  (1 + (truncStateVisitCount Δ ep k ω x : ℝ)) ^ (-θ)

/-- Definitional unfolding of `truncFvEps`. -/
lemma truncFvEps_def (θ : ℝ) (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (x : X) :
    truncFvEps θ Δ ep k ω x = (1 + (truncStateVisitCount Δ ep k ω x : ℝ)) ^ (-θ) := by rfl

/-- Equivalent reciprocal form $\tilde\varepsilon_k(x) = 1 / (1 + \tilde N_k(x))^\theta$. -/
lemma truncFvEps_eq_one_div (θ : ℝ) (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (x : X) :
    truncFvEps θ Δ ep k ω x = 1 / (1 + (truncStateVisitCount Δ ep k ω x : ℝ)) ^ θ := by
  rw [truncFvEps_def, Real.rpow_neg (by positivity), one_div]

/-- At `k = 0`, `truncFvEps` equals `1`. -/
@[simp] lemma truncFvEps_zero (θ : ℝ) (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (ω : Ω)
    (x : X) :
    truncFvEps θ Δ ep 0 ω x = 1 := by
  simp [truncFvEps_def]

/-- `truncFvEps` is strictly positive for all parameters and trajectories. -/
lemma truncFvEps_pos (θ : ℝ) (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (x : X) :
    0 < truncFvEps θ Δ ep k ω x := by
  rw [truncFvEps_def]
  exact Real.rpow_pos_of_pos (by positivity) (-θ)

/-- For `0 ≤ θ`, `truncFvEps` lies in `[0, 1]`. -/
lemma truncFvEps_mem_Icc {θ : ℝ} (hθ : 0 ≤ θ) (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A)
    (k : ℕ) (ω : Ω) (x : X) :
    truncFvEps θ Δ ep k ω x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(truncFvEps_pos θ Δ ep k ω x).le, ?_⟩
  rw [truncFvEps_def]
  have h1 : (1 : ℝ) ≤ 1 + (truncStateVisitCount Δ ep k ω x : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (truncStateVisitCount Δ ep k ω x)]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hθ)

/-- `truncFvEps` at step `k` depends only on episodes `0, …, k - 1`. -/
lemma truncFvEps_congr {Ω₁ Ω₂ : Type*} (θ : ℝ) (Δ : Set X) {ep₁ : ℕ → Ω₁ → EpisodePath X A}
    {ep₂ : ℕ → Ω₂ → EpisodePath X A} {k : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂} (x : X)
    (h : ∀ i < k, ep₁ i ω₁ = ep₂ i ω₂) :
    truncFvEps θ Δ ep₁ k ω₁ x = truncFvEps θ Δ ep₂ k ω₂ x := by
  rw [truncFvEps_def, truncFvEps_def, truncStateVisitCount_congr Δ x h]

/-- For any non-terminal state `x ∉ Δ`, `truncFvEps` is invariant under replacing each episode by
its `stoppedPath Δ`. -/
lemma truncFvEps_stoppedPath [∀ x, Nonempty (A x)] (θ : ℝ) {Δ : Set X}
    (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) {x : X} (hx : x ∉ Δ) :
    truncFvEps θ Δ (fun i ω' ↦ stoppedPath Δ (ep i ω')) k ω x =
      truncFvEps θ Δ ep k ω x := by
  rw [truncFvEps_def, truncFvEps_def, truncStateVisitCount_stoppedPath ep k ω hx]

/-- `truncFvEps θ Δ ep k · x` is measurable with respect to `pastFiltration ep h k`. -/
lemma measurable_truncFvEps_pastFiltration
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    {m0 : MeasurableSpace Ω} (θ : ℝ) (Δ : Set X)
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (x : X) :
    Measurable[pastFiltration ep h k] (fun ω ↦ truncFvEps θ Δ ep k ω x) := by
  let : MeasurableSpace Ω := pastFiltration ep h k
  have hdef : (fun ω ↦ truncFvEps θ Δ ep k ω x) =
      fun ω ↦ (1 + (truncStateVisitCount Δ ep k ω x : ℝ)) ^ (-θ) := rfl
  rw [hdef]
  have hcast : Measurable (fun ω ↦ (truncStateVisitCount Δ ep k ω x : ℝ)) :=
    measurable_from_top.comp (measurable_truncStateVisitCount_pastFiltration Δ ep h k x)
  exact (measurable_const.add hcast).pow_const (-θ)

end TruncStateAndEps

section TruncQValueAndPolicy

variable [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  (M : FiniteMDP X A)

/-- Empirical truncated first-visit Q-value estimate
$\tilde Q^k(z) = (\sum_{i < k} \mathbf{1}_{\{\tilde\tau^{i+1}_z < \infty\}} \tilde G^{i+1}_z) /
\tilde N_k(z)$ (`\eqref{fvf2}`), with Lean's `0 / 0 = 0` convention matching $\tilde Q^0 = 0$. -/
def FiniteMDP.truncFvQValue (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (z : StateAction X A) : ℝ :=
  (∑ i ∈ Finset.range k,
      if truncFirstVisitTime Δ z (ep i ω) ≠ ⊤ then M.truncFirstVisitReturn Δ z (ep i ω) else 0) /
    (truncVisitCount Δ ep k ω z : ℝ)

/-- Definitional unfolding of `FiniteMDP.truncFvQValue`. -/
lemma FiniteMDP.truncFvQValue_def (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (z : StateAction X A) :
    M.truncFvQValue Δ ep k ω z =
      (∑ i ∈ Finset.range k,
        if truncFirstVisitTime Δ z (ep i ω) ≠ ⊤ then
          M.truncFirstVisitReturn Δ z (ep i ω)
        else 0) /
      (truncVisitCount Δ ep k ω z : ℝ) := by rfl

/-- At `k = 0`, `M.truncFvQValue` vanishes identically. -/
@[simp] lemma FiniteMDP.truncFvQValue_zero (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (ω : Ω)
    (z : StateAction X A) :
    M.truncFvQValue Δ ep 0 ω z = 0 := by
  simp [FiniteMDP.truncFvQValue_def]

/-- `M.truncFvQValue` at step `k` depends only on episodes `0, …, k - 1`. -/
lemma FiniteMDP.truncFvQValue_congr {Ω₁ Ω₂ : Type*} (Δ : Set X) {ep₁ : ℕ → Ω₁ → EpisodePath X A}
    {ep₂ : ℕ → Ω₂ → EpisodePath X A} {k : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂} (z : StateAction X A)
    (h : ∀ i < k, ep₁ i ω₁ = ep₂ i ω₂) :
    M.truncFvQValue Δ ep₁ k ω₁ z = M.truncFvQValue Δ ep₂ k ω₂ z := by
  rw [FiniteMDP.truncFvQValue_def, FiniteMDP.truncFvQValue_def, truncVisitCount_congr Δ z h]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h i (Finset.mem_range.1 hi)]

/-- For any non-terminal pair `z` (`z.1 ∉ Δ`), `M.truncFvQValue` is invariant under replacing each
episode by its `stoppedPath Δ`. -/
lemma FiniteMDP.truncFvQValue_stoppedPath {Δ : Set X} (ep : ℕ → Ω → EpisodePath X A) (k : ℕ)
    (ω : Ω) {z : StateAction X A} (hz : z.1 ∉ Δ) :
    M.truncFvQValue Δ (fun i ω' ↦ stoppedPath Δ (ep i ω')) k ω z =
      M.truncFvQValue Δ ep k ω z := by
  rw [FiniteMDP.truncFvQValue_def, FiniteMDP.truncFvQValue_def,
    truncVisitCount_stoppedPath ep k ω hz]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [truncFirstVisitTime_stoppedPath hz, M.truncFirstVisitReturn_stoppedPath hz]

/-- Stationary Markov $\varepsilon$-greedy policy
$\tilde\pi^k = \pi^{\tilde\varepsilon_k}_{\tilde Q^k}$ generated by Algorithm 3
(`\eqref{fvf1}`). -/
def FiniteMDP.truncFvPolicy (θ : ℝ) (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) :
    SMPolicy X A :=
  epsGreedyPolicy (truncFvEps θ Δ ep k ω) (M.truncFvQValue Δ ep k ω)

/-- Definitional unfolding of `FiniteMDP.truncFvPolicy`. -/
lemma FiniteMDP.truncFvPolicy_def (θ : ℝ) (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ)
    (ω : Ω) :
    M.truncFvPolicy θ Δ ep k ω =
      epsGreedyPolicy (truncFvEps θ Δ ep k ω) (M.truncFvQValue Δ ep k ω) := by rfl

/-- At `k = 0`, `M.truncFvPolicy` is the uniform policy
`epsGreedyPolicy (fun _ ↦ 1) (fun _ ↦ 0)`. -/
lemma FiniteMDP.truncFvPolicy_zero (θ : ℝ) (Δ : Set X) (ep : ℕ → Ω → EpisodePath X A) (ω : Ω) :
    M.truncFvPolicy θ Δ ep 0 ω = epsGreedyPolicy (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) := by
  rw [FiniteMDP.truncFvPolicy_def]
  congr 1
  · funext x; exact truncFvEps_zero θ Δ ep ω x
  · funext z; exact M.truncFvQValue_zero Δ ep ω z

/-- `M.truncFvPolicy` at step `k` depends only on episodes `0, …, k - 1`. -/
lemma FiniteMDP.truncFvPolicy_congr {Ω₁ Ω₂ : Type*} (θ : ℝ) (Δ : Set X)
    {ep₁ : ℕ → Ω₁ → EpisodePath X A} {ep₂ : ℕ → Ω₂ → EpisodePath X A}
    {k : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂} (h : ∀ i < k, ep₁ i ω₁ = ep₂ i ω₂) :
    M.truncFvPolicy θ Δ ep₁ k ω₁ = M.truncFvPolicy θ Δ ep₂ k ω₂ := by
  rw [FiniteMDP.truncFvPolicy_def, FiniteMDP.truncFvPolicy_def]
  congr 1
  · funext x; exact truncFvEps_congr θ Δ x h
  · funext z; exact M.truncFvQValue_congr Δ z h

/-- For `0 ≤ θ`, every Algorithm 3 policy `M.truncFvPolicy θ Δ ep k ω` is strictly positive. -/
theorem FiniteMDP.isPositiveSMPolicy_truncFvPolicy {θ : ℝ} (hθ : 0 ≤ θ) (Δ : Set X)
    (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) :
    IsPositiveSMPolicy (M.truncFvPolicy θ Δ ep k ω) := by
  rw [isPositiveSMPolicy_iff]
  intro x a
  rw [FiniteMDP.truncFvPolicy_def]
  exact (epsGreedyPolicy_pos_of_pos (truncFvEps_pos θ Δ ep k ω x)
    (truncFvEps_mem_Icc hθ Δ ep k ω x).2 (M.truncFvQValue Δ ep k ω) a).1.ne'

/-- For `0 ≤ θ`, every Algorithm 2 policy `M.fvPolicy θ ep k ω` is strictly positive. -/
theorem FiniteMDP.isPositiveSMPolicy_fvPolicy {θ : ℝ} (hθ : 0 ≤ θ)
    (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) :
    IsPositiveSMPolicy (M.fvPolicy θ ep k ω) := by
  rw [isPositiveSMPolicy_iff]
  intro x a
  rw [FiniteMDP.fvPolicy_def]
  exact (epsGreedyPolicy_pos_of_pos (fvEps_pos θ ep k ω x)
    (fvEps_mem_Icc hθ ep k ω x).2 (M.fvQValue ep k ω) a).1.ne'

/-- For any non-terminal state `x ∉ Δ` and action `a : A x`, `M.truncFvPolicy` is invariant under
replacing each episode by its `stoppedPath Δ`. -/
lemma FiniteMDP.truncFvPolicy_stoppedPath (θ : ℝ) {Δ : Set X} (ep : ℕ → Ω → EpisodePath X A)
    (k : ℕ) (ω : Ω) {x : X} (hx : x ∉ Δ) (a : A x) :
    M.truncFvPolicy θ Δ (fun i ω' ↦ stoppedPath Δ (ep i ω')) k ω x a =
      M.truncFvPolicy θ Δ ep k ω x a := by
  rw [FiniteMDP.truncFvPolicy_def, FiniteMDP.truncFvPolicy_def]
  exact epsGreedyPolicy_apply_eq_of_eq (truncFvEps_stoppedPath θ ep k ω hx)
    (fun b ↦ M.truncFvQValue_stoppedPath ep k ω hx) a

/-- `M.truncFvQValue Δ ep k · z` is measurable with respect to `pastFiltration ep h k`. -/
theorem FiniteMDP.measurable_truncFvQValue_pastFiltration
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    {m0 : MeasurableSpace Ω} (Δ : Set X)
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (z : StateAction X A) :
    Measurable[pastFiltration ep h k] (fun ω ↦ M.truncFvQValue Δ ep k ω z) := by
  let : MeasurableSpace Ω := pastFiltration ep h k
  have hdef : (fun ω ↦ M.truncFvQValue Δ ep k ω z) =
      fun ω ↦
        (∑ i ∈ Finset.range k,
          if truncFirstVisitTime Δ z (ep i ω) ≠ ⊤ then
            M.truncFirstVisitReturn Δ z (ep i ω)
          else 0) /
        (truncVisitCount Δ ep k ω z : ℝ) := rfl
  rw [hdef]
  refine Measurable.div ?_
    (measurable_from_top.comp (measurable_truncVisitCount_pastFiltration Δ ep h k z))
  refine Finset.measurable_sum (Finset.range k) fun i hi ↦ ?_
  have hep_i : Measurable (ep i) :=
    (comap_measurable (ep i)).mono
      (epFullSigma_le_pastFiltration_of_lt ep h (Finset.mem_range.1 hi)) le_rfl
  have hset : MeasurableSet {ω | truncFirstVisitTime Δ z (ep i ω) ≠ ⊤} :=
    ((measurable_truncFirstVisitTime Δ z).comp hep_i)
      (MeasurableSet.compl (measurableSet_singleton ⊤))
  exact Measurable.ite hset ((M.measurable_truncFirstVisitReturn Δ z).comp hep_i) measurable_const

/-- `M.truncFvPolicy θ Δ ep k · x a` is measurable with respect to `pastFiltration ep h k`. -/
theorem FiniteMDP.measurable_truncFvPolicy_pastFiltration
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    {m0 : MeasurableSpace Ω} (θ : ℝ) (Δ : Set X)
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (x : X) (a : A x) :
    Measurable[pastFiltration ep h k] (fun ω ↦ M.truncFvPolicy θ Δ ep k ω x a) := by
  have hdef : (fun ω ↦ M.truncFvPolicy θ Δ ep k ω x a) =
      fun ω ↦ epsGreedyPolicy (truncFvEps θ Δ ep k ω) (M.truncFvQValue Δ ep k ω) x a := rfl
  rw [hdef]
  exact measurable_epsGreedyPolicy_apply
    (fun y ↦ measurable_truncFvEps_pastFiltration θ Δ ep h k y)
    (fun z ↦ M.measurable_truncFvQValue_pastFiltration Δ ep h k z) x a

end TruncQValueAndPolicy

end AlgorithmThreeDefs

/-! ### Remark 8: pathwise and coupled equivalence with Algorithm 2 -/

section RemarkEight

variable {X : Type*} {A : X → Type*} {Ω : Type*}

/-- Pathwise coincidence of `truncVisitCount` and `visitCount` on non-terminal pairs along
absorbing episodes. -/
lemma truncVisitCount_eq_visitCount_of_absorbing {Δ : Set X} {ep : ℕ → Ω → EpisodePath X A}
    {k : ℕ} {ω : Ω} {z : StateAction X A} (hz : z.1 ∉ Δ)
    (habs : ∀ i < k, ∀ n m : ℕ, (ep i ω n).1.1 ∈ Δ → n ≤ m →
      (ep i ω m).1.1 ∈ Δ ∧ (ep i ω (m + 1)).2 = 0) :
    truncVisitCount Δ ep k ω z = visitCount ep k ω z := by
  rw [truncVisitCount_def, visitCount_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [truncFirstVisitTime_eq_firstVisitTime_of_absorbing hz (habs i (Finset.mem_range.1 hi))]

/-- Pathwise coincidence of `truncStateVisitCount` and `stateVisitCount` on non-terminal states
along absorbing episodes. -/
lemma truncStateVisitCount_eq_stateVisitCount_of_absorbing [∀ x, Fintype (A x)] {Δ : Set X}
    {ep : ℕ → Ω → EpisodePath X A} {k : ℕ} {ω : Ω} {x : X} (hx : x ∉ Δ)
    (habs : ∀ i < k, ∀ n m : ℕ, (ep i ω n).1.1 ∈ Δ → n ≤ m →
      (ep i ω m).1.1 ∈ Δ ∧ (ep i ω (m + 1)).2 = 0) :
    truncStateVisitCount Δ ep k ω x = stateVisitCount ep k ω x := by
  rw [truncStateVisitCount_def, stateVisitCount_def]
  exact Finset.sum_congr rfl fun a _ ↦ truncVisitCount_eq_visitCount_of_absorbing hx habs

/-- Pathwise coincidence of `truncFvEps` and `fvEps` on non-terminal states along absorbing
episodes. -/
lemma truncFvEps_eq_fvEps_of_absorbing [∀ x, Fintype (A x)] (θ : ℝ) {Δ : Set X}
    {ep : ℕ → Ω → EpisodePath X A} {k : ℕ} {ω : Ω} {x : X} (hx : x ∉ Δ)
    (habs : ∀ i < k, ∀ n m : ℕ, (ep i ω n).1.1 ∈ Δ → n ≤ m →
      (ep i ω m).1.1 ∈ Δ ∧ (ep i ω (m + 1)).2 = 0) :
    truncFvEps θ Δ ep k ω x = fvEps θ ep k ω x := by
  rw [truncFvEps_def, fvEps_def, truncStateVisitCount_eq_stateVisitCount_of_absorbing hx habs]

variable [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  (M : FiniteMDP X A)

/-- Pathwise coincidence of `M.truncFvQValue` and `M.fvQValue` on non-terminal pairs along
absorbing finite-hitting episodes. -/
theorem FiniteMDP.truncFvQValue_eq_fvQValue_of_absorbing {Δ : Set X}
    {ep : ℕ → Ω → EpisodePath X A} {k : ℕ} {ω : Ω} {z : StateAction X A} (hz : z.1 ∉ Δ)
    (habs : ∀ i < k, ∀ n m : ℕ, (ep i ω n).1.1 ∈ Δ → n ≤ m →
      (ep i ω m).1.1 ∈ Δ ∧ (ep i ω (m + 1)).2 = 0)
    (hfin : ∀ i < k, terminalHitTime Δ (ep i ω) < ⊤) :
    M.truncFvQValue Δ ep k ω z = M.fvQValue ep k ω z := by
  rw [FiniteMDP.truncFvQValue_def, FiniteMDP.fvQValue_def,
    truncVisitCount_eq_visitCount_of_absorbing hz habs]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.1 hi
  rw [truncFirstVisitTime_eq_firstVisitTime_of_absorbing hz (habs i hik),
    M.truncFirstVisitReturn_eq_firstVisitReturn_of_absorbing hz (habs i hik) (hfin i hik),
    visitIndicator_def]
  split_ifs <;> simp

/-- Pathwise coincidence of `M.truncFvPolicy` and `M.fvPolicy` on non-terminal states along
absorbing finite-hitting episodes. -/
theorem FiniteMDP.truncFvPolicy_eq_fvPolicy_of_absorbing (θ : ℝ) {Δ : Set X}
    {ep : ℕ → Ω → EpisodePath X A} {k : ℕ} {ω : Ω} {x : X} (hx : x ∉ Δ)
    (habs : ∀ i < k, ∀ n m : ℕ, (ep i ω n).1.1 ∈ Δ → n ≤ m →
      (ep i ω m).1.1 ∈ Δ ∧ (ep i ω (m + 1)).2 = 0)
    (hfin : ∀ i < k, terminalHitTime Δ (ep i ω) < ⊤) (a : A x) :
    M.truncFvPolicy θ Δ ep k ω x a = M.fvPolicy θ ep k ω x a := by
  rw [FiniteMDP.truncFvPolicy_def, FiniteMDP.fvPolicy_def]
  exact epsGreedyPolicy_apply_eq_of_eq
    (truncFvEps_eq_fvEps_of_absorbing θ hx habs)
    (fun b ↦ M.truncFvQValue_eq_fvQValue_of_absorbing hx habs hfin) a

/-- Pathwise equality of policy value functions `M.valueSM (M.truncFvPolicy θ Δ ep k ω)` and
`M.valueSM (M.fvPolicy θ ep k ω)` on the entire state space `X` along absorbing finite-hitting
episodes (via Remark 7(i)). -/
theorem FiniteMDP.valueSM_truncFvPolicy_eq_fvPolicy_of_absorbing
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] [DecidableEq X]
    (θ : ℝ) {Δ : Set X} (hΔ : M.HasAbsorbingTerminal Δ)
    {ep : ℕ → Ω → EpisodePath X A} {k : ℕ} {ω : Ω}
    (habs : ∀ i < k, ∀ n m : ℕ, (ep i ω n).1.1 ∈ Δ → n ≤ m →
      (ep i ω m).1.1 ∈ Δ ∧ (ep i ω (m + 1)).2 = 0)
    (hfin : ∀ i < k, terminalHitTime Δ (ep i ω) < ⊤) (x : X) :
    M.valueSM (M.truncFvPolicy θ Δ ep k ω) x = M.valueSM (M.fvPolicy θ ep k ω) x :=
  M.valueSM_eq_of_eq_on_compl_terminal hΔ
    (fun _ hy a ↦ M.truncFvPolicy_eq_fvPolicy_of_absorbing θ hy habs hfin a) x

variable [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] [DecidableEq X]

/-- Under any conditional episode law and `HasAbsorbingTerminal Δ`, almost surely every episode
remains in `Δ` with zero rewards after hitting `Δ`. -/
theorem FiniteMDP.ae_absorbing_of_hasCondEpisodeLaw {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {Δ : Set X} (hΔ : M.HasAbsorbingTerminal Δ)
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    {ν : ℕ → Ω → PMF (StateAction X A)} {π : ℕ → Ω → SMPolicy X A}
    (hLaw : M.HasCondEpisodeLaw μ ep h ν π) :
    ∀ᵐ ω ∂μ, ∀ k n m : ℕ, (ep k ω n).1.1 ∈ Δ → n ≤ m →
      (ep k ω m).1.1 ∈ Δ ∧ (ep k ω (m + 1)).2 = 0 := by
  rw [ae_all_iff]
  intro k
  let A : Set (EpisodePath X A) :=
    {w : EpisodePath X A | ∀ n m : ℕ, (w n).1.1 ∈ Δ → n ≤ m → (w m).1.1 ∈ Δ ∧ (w (m + 1)).2 = 0}
  have hB : MeasurableSet Aᶜ := (measurableSet_absorbingPath Δ).compl
  rw [ae_iff]
  have hpre : {ω : Ω | ¬ ∀ n m : ℕ, (ep k ω n).1.1 ∈ Δ → n ≤ m →
      (ep k ω m).1.1 ∈ Δ ∧ (ep k ω (m + 1)).2 = 0} = Set.univ ∩ ep k ⁻¹' Aᶜ := by
    ext ω
    simp [A]
  rw [hpre, hLaw.measure_inter_preimage k MeasurableSet.univ hB]
  have hzero : ∀ ω, M.episodeLawFromInit (ν k ω) (π k ω) Aᶜ = 0 := fun ω ↦ by
    have hae := M.ae_mem_terminal_of_ge_hitTime hΔ (ν k ω) (π k ω)
    exact ae_iff.1 hae
  simp [hzero]

/-- Under any conditional episode law driven by positive stationary Markov policies and
`HasAbsorbingTerminal Δ`, almost surely every episode hits `Δ` in finite time. -/
theorem FiniteMDP.ae_terminalHitTime_lt_top_of_hasCondEpisodeLaw {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {Δ : Set X} (hΔ : M.HasAbsorbingTerminal Δ)
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    {ν : ℕ → Ω → PMF (StateAction X A)} {π : ℕ → Ω → SMPolicy X A}
    (hLaw : M.HasCondEpisodeLaw μ ep h ν π) (hπ : ∀ k ω, IsPositiveSMPolicy (π k ω)) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, terminalHitTime Δ (ep k ω) < ⊤ := by
  rw [ae_all_iff]
  intro k
  let B : Set (EpisodePath X A) := {w : EpisodePath X A | terminalHitTime Δ w = ⊤}
  have hB : MeasurableSet B := measurableSet_terminalHitTime_eq_top Δ
  rw [ae_iff]
  have hpre : {ω : Ω | ¬ terminalHitTime Δ (ep k ω) < ⊤} = Set.univ ∩ ep k ⁻¹' B := by
    ext ω
    simp [B, lt_top_iff_ne_top]
  rw [hpre, hLaw.measure_inter_preimage k MeasurableSet.univ hB]
  have hzero : ∀ ω, M.episodeLawFromInit (ν k ω) (π k ω) B = 0 := fun ω ↦ by
    have hae := M.ae_terminalHitTime_lt_top_episodeLawFromInit hΔ (ν k ω) (hπ k ω)
    have heq : B = {w : EpisodePath X A | ¬ terminalHitTime Δ w < ⊤} := by
      ext w; simp [B, lt_top_iff_ne_top]
    rw [heq]
    exact ae_iff.1 hae
  simp [hzero]

/-- **Remark 8**: on any probability space realizing Algorithm 2 under
`HasAbsorbingTerminal Δ` and `0 ≤ θ`, almost surely every episode terminates in finite time,
Algorithm 3's Q-values and policies (both on `ep` and on `stoppedPath Δ ∘ ep`) coincide with
Algorithm 2's outside `Δ`, and their value functions coincide on all of `X`. -/
theorem FiniteMDP.ae_truncFv_eq_fv_of_firstVisit {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {Δ : Set X} (hΔ : M.HasAbsorbingTerminal Δ) {θ : ℝ} (hθ : 0 ≤ θ) {μ₀ : PMF X}
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    (hLaw : M.HasCondEpisodeLaw μ ep h
      (fun k ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ ep k ω)) (M.fvPolicy θ ep)) :
    ∀ᵐ ω ∂μ,
      (∀ k : ℕ, terminalHitTime Δ (ep k ω) < ⊤) ∧
      (∀ (k : ℕ) (x : X), x ∉ Δ → ∀ a : A x,
        M.truncFvQValue Δ ep k ω ⟨x, a⟩ = M.fvQValue ep k ω ⟨x, a⟩ ∧
        M.truncFvQValue Δ (fun i ω' ↦ stoppedPath Δ (ep i ω')) k ω ⟨x, a⟩ =
          M.fvQValue ep k ω ⟨x, a⟩ ∧
        M.truncFvPolicy θ Δ ep k ω x a = M.fvPolicy θ ep k ω x a ∧
        M.truncFvPolicy θ Δ (fun i ω' ↦ stoppedPath Δ (ep i ω')) k ω x a =
          M.fvPolicy θ ep k ω x a) ∧
      (∀ (k : ℕ) (x : X),
        M.valueSM (M.truncFvPolicy θ Δ ep k ω) x = M.valueSM (M.fvPolicy θ ep k ω) x ∧
        M.valueSM (M.truncFvPolicy θ Δ (fun i ω' ↦ stoppedPath Δ (ep i ω')) k ω) x =
          M.valueSM (M.fvPolicy θ ep k ω) x) := by
  have habs := M.ae_absorbing_of_hasCondEpisodeLaw hΔ hLaw
  have hfin := M.ae_terminalHitTime_lt_top_of_hasCondEpisodeLaw hΔ hLaw
    (fun k ω ↦ M.isPositiveSMPolicy_fvPolicy hθ ep k ω)
  filter_upwards [habs, hfin] with ω hω_abs hω_fin
  refine ⟨hω_fin, ?_, ?_⟩
  · intro k x hx a
    have hq := M.truncFvQValue_eq_fvQValue_of_absorbing (k := k) (z := ⟨x, a⟩) hx
      (fun i _ ↦ hω_abs i) (fun i _ ↦ hω_fin i)
    have hpol := M.truncFvPolicy_eq_fvPolicy_of_absorbing (k := k) θ hx
      (fun i _ ↦ hω_abs i) (fun i _ ↦ hω_fin i) a
    exact ⟨hq, (M.truncFvQValue_stoppedPath ep k ω hx).trans hq,
      hpol, (M.truncFvPolicy_stoppedPath θ ep k ω hx a).trans hpol⟩
  · intro k x
    have hv := M.valueSM_truncFvPolicy_eq_fvPolicy_of_absorbing (k := k) θ hΔ
      (fun i _ ↦ hω_abs i) (fun i _ ↦ hω_fin i) x
    have hv_stop :
        M.valueSM (M.truncFvPolicy θ Δ (fun i ω' ↦ stoppedPath Δ (ep i ω')) k ω) x =
          M.valueSM (M.truncFvPolicy θ Δ ep k ω) x :=
      M.valueSM_eq_of_eq_on_compl_terminal hΔ
        (fun _ hy a ↦ M.truncFvPolicy_stoppedPath θ ep k ω hy a) x
    exact ⟨hv, hv_stop.trans hv⟩

/-- Coupled finite-episode convergence theorem combining Theorem 5, Remark 7, and Remark 8. -/
theorem FiniteMDP.ae_tendsto_truncFv_of_firstVisit {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Δ : Set X} (hΔ : M.HasAbsorbingTerminal Δ)
    (hγ : M.γ < 1 / 2) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) {μ₀ : PMF X} (hμ₀ : ∀ x, 0 < μ₀ x)
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    (hLaw : M.HasCondEpisodeLaw μ ep h
      (fun k ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ ep k ω)) (M.fvPolicy θ ep)) :
    ∀ᵐ ω ∂μ,
      (∀ k : ℕ, terminalHitTime Δ (ep k ω) < ⊤) ∧
      (∀ x : X,
        Tendsto (fun k ↦ M.valueSM (M.truncFvPolicy θ Δ ep k ω) x) atTop (𝓝 (M.optValue x))) ∧
      (∀ z : StateAction X A, z.1 ∉ Δ →
        Tendsto (fun k ↦ M.truncFvQValue Δ ep k ω z) atTop (𝓝 (M.optQValue z))) := by
  have heq := M.ae_truncFv_eq_fv_of_firstVisit hΔ hθ.1.le hLaw
  have hv := M.ae_tendsto_valueSM_of_firstVisit hγ hθ hμ₀ hLaw
  have hq := M.ae_tendsto_fvQValue_of_firstVisit hγ hθ hμ₀ hLaw
  filter_upwards [heq, hv, hq] with ω ⟨hfin, hq_eq, hv_eq⟩ hωv hωq
  refine ⟨hfin, fun x ↦ ?_, fun z hz ↦ ?_⟩
  · exact (hωv x).congr fun k ↦ (hv_eq k x).1.symm
  · rcases z with ⟨x, a⟩
    exact (hωq ⟨x, a⟩).congr fun k ↦ (hq_eq k x hz a).1.symm

end RemarkEight

/-! ### Canonical Ionescu–Tulcea realization of Algorithm 3 and standalone convergence -/

section FiniteEpisodePrefixHelpers

private def truncDefaultEpisode (X : Type*) (A : X → Type*) [Nonempty X] [∀ x, Nonempty (A x)] :
    EpisodePath X A :=
  let x₀ : X := Classical.arbitrary X
  fun _ ↦ (⟨x₀, Classical.arbitrary (A x₀)⟩, (0 : ℝ))

private def truncExtendPrefix {X : Type*} {A : X → Type*} [Nonempty X] [∀ x, Nonempty (A x)]
    (n : ℕ) (u : (i : Finset.Iic n) → EpisodePath X A) :
    ℕ → EpisodePath X A :=
  fun i ↦ if hi : i ≤ n then u ⟨i, Finset.mem_Iic.2 hi⟩ else truncDefaultEpisode X A

private lemma measurable_truncExtendPrefix {X : Type*} {A : X → Type*}
    [Nonempty X] [∀ x, Nonempty (A x)] [∀ x, MeasurableSpace (A x)] (n : ℕ) :
    Measurable (truncExtendPrefix (X := X) (A := A) n) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  dsimp only [truncExtendPrefix]
  by_cases hi : i ≤ n
  · simp only [hi, ↓reduceDIte]
    exact measurable_pi_apply (⟨i, Finset.mem_Iic.2 hi⟩ : Finset.Iic n)
  · simp only [hi, ↓reduceDIte]
    exact measurable_const

end FiniteEpisodePrefixHelpers

section FiniteEpisodeCanonical

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
  (M : FiniteMDP X A)

private def truncFvPolicy₀ : SMPolicy X A :=
  epsGreedyPolicy (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)

private def FiniteMDP.truncFvPolicyStep (θ : ℝ) (Δ : Set X) (n : ℕ)
    (u : (i : Finset.Iic n) → EpisodePath X A) : SMPolicy X A :=
  M.truncFvPolicy θ Δ (fun i ω ↦ ω i) (n + 1) (truncExtendPrefix n u)

private lemma FiniteMDP.measurable_truncFvPolicyStep (θ : ℝ) (Δ : Set X) (n : ℕ)
    (x : X) (a : A x) :
    Measurable (fun u : (i : Finset.Iic n) → EpisodePath X A ↦
      M.truncFvPolicyStep θ Δ n u x a) :=
  ((M.measurable_truncFvPolicy_pastFiltration θ Δ (fun i (ω : ℕ → EpisodePath X A) ↦ ω i)
    (fun i ↦ measurable_pi_apply i) (n + 1) x a).mono
    ((pastFiltration (fun i (ω : ℕ → EpisodePath X A) ↦ ω i)
      (fun i ↦ measurable_pi_apply i)).le (n + 1)) le_rfl).comp
    (measurable_truncExtendPrefix n)

private def FiniteMDP.truncFvInitStep (θ : ℝ) (Δ : Set X) (μ₀ : PMF X) (n : ℕ)
    (u : (i : Finset.Iic n) → EpisodePath X A) : PMF (StateAction X A) :=
  initFromStatePMF μ₀ (M.truncFvPolicyStep θ Δ n u)

private lemma FiniteMDP.measurable_truncFvInitStep (θ : ℝ) (Δ : Set X) (μ₀ : PMF X) (n : ℕ)
    (z : StateAction X A) :
    Measurable (fun u : (i : Finset.Iic n) → EpisodePath X A ↦
      M.truncFvInitStep θ Δ μ₀ n u z) := by
  have hfun : (fun u : (i : Finset.Iic n) → EpisodePath X A ↦ M.truncFvInitStep θ Δ μ₀ n u z) =
      fun u ↦ μ₀ z.1 * M.truncFvPolicyStep θ Δ n u z.1 z.2 :=
    funext fun u ↦ initFromStatePMF_apply μ₀ (M.truncFvPolicyStep θ Δ n u) z
  rw [hfun]
  exact measurable_const.mul (M.measurable_truncFvPolicyStep θ Δ n z.1 z.2)

omit [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] in
private lemma FiniteMDP.multiEpisodePolicy_truncFvPolicyStep (θ : ℝ) (Δ : Set X) :
    multiEpisodePolicy (truncFvPolicy₀ (X := X) (A := A)) (M.truncFvPolicyStep θ Δ) =
      M.truncFvPolicy θ Δ (fun i ω ↦ ω i) := by
  funext k ω
  cases k with
  | zero =>
    rw [multiEpisodePolicy_zero, M.truncFvPolicy_zero]
    rfl
  | succ n =>
    rw [multiEpisodePolicy_succ]
    refine M.truncFvPolicy_congr θ Δ fun i hi ↦ ?_
    have hle : i ≤ n := Nat.lt_succ_iff.1 hi
    simp [truncExtendPrefix, hle, frestrictLe]

omit [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] in
private lemma FiniteMDP.multiEpisodeInit_truncFvInitStep (θ : ℝ) (Δ : Set X) (μ₀ : PMF X) :
    multiEpisodeInit (initFromStatePMF μ₀ truncFvPolicy₀) (M.truncFvInitStep θ Δ μ₀) =
      fun k ω ↦ initFromStatePMF μ₀ (M.truncFvPolicy θ Δ (fun i ω ↦ ω i) k ω) := by
  funext k ω
  have hpol := congrFun (congrFun (M.multiEpisodePolicy_truncFvPolicyStep θ Δ) k) ω
  cases k with
  | zero =>
    rw [multiEpisodeInit_zero, M.truncFvPolicy_zero]
    rfl
  | succ n =>
    rw [multiEpisodeInit_succ, FiniteMDP.truncFvInitStep]
    rw [multiEpisodePolicy_succ] at hpol
    rw [hpol]

/-- Canonical Ionescu–Tulcea multi-episode probability measure on `ℕ → EpisodePath X A` realizing
Algorithm 3 with exponent `θ`, terminal set `Δ`, and initial state distribution `μ₀`. -/
def FiniteMDP.finiteEpisodeLaw (θ : ℝ) (Δ : Set X) (μ₀ : PMF X) :
    Measure (ℕ → EpisodePath X A) :=
  M.multiEpisodeLaw (initFromStatePMF μ₀ truncFvPolicy₀) truncFvPolicy₀
    (M.truncFvInitStep θ Δ μ₀) (M.truncFvPolicyStep θ Δ)
    (M.measurable_truncFvInitStep θ Δ μ₀) (M.measurable_truncFvPolicyStep θ Δ)

/-- `M.finiteEpisodeLaw θ Δ μ₀` is a probability measure. -/
theorem FiniteMDP.isProbabilityMeasure_finiteEpisodeLaw (θ : ℝ) (Δ : Set X) (μ₀ : PMF X) :
    IsProbabilityMeasure (M.finiteEpisodeLaw θ Δ μ₀) :=
  M.isProbabilityMeasure_multiEpisodeLaw _ _ _ _ _ _

/-- The canonical Algorithm 3 law satisfies `FiniteMDP.HasCondEpisodeLaw` with initial distribution
`initFromStatePMF μ₀ (M.truncFvPolicy θ Δ (fun i ω ↦ ω i) k ω)` and policy
`M.truncFvPolicy θ Δ (fun i ω ↦ ω i)`. -/
theorem FiniteMDP.hasCondEpisodeLaw_finiteEpisodeLaw (θ : ℝ) (Δ : Set X) (μ₀ : PMF X) :
    M.HasCondEpisodeLaw (M.finiteEpisodeLaw θ Δ μ₀)
      (fun k ω ↦ ω k) (fun k ↦ measurable_pi_apply k)
      (fun k ω ↦ initFromStatePMF μ₀ (M.truncFvPolicy θ Δ (fun i ω ↦ ω i) k ω))
      (M.truncFvPolicy θ Δ (fun i ω ↦ ω i)) := by
  rw [← M.multiEpisodeInit_truncFvInitStep θ Δ μ₀, ← M.multiEpisodePolicy_truncFvPolicyStep θ Δ]
  exact M.hasCondEpisodeLaw_multiEpisodeLaw _ _ _ _ _ _

/-- Under `HasAbsorbingTerminal Δ` and `0 ≤ θ`, almost surely under `M.finiteEpisodeLaw θ Δ μ₀`
every episode hits `Δ` in finite time, and Algorithm 3's Q-values, policies, and value functions
coincide with the untruncated quantities outside `Δ` (and on all of `X` for `M.valueSM`). -/
theorem FiniteMDP.ae_truncFv_eq_fv_finiteEpisodeLaw [DecidableEq X] {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) {θ : ℝ} (hθ : 0 ≤ θ) (μ₀ : PMF X) :
    ∀ᵐ ω ∂(M.finiteEpisodeLaw θ Δ μ₀),
      (∀ k : ℕ, terminalHitTime Δ (ω k) < ⊤) ∧
      (∀ (k : ℕ) (x : X), x ∉ Δ → ∀ a : A x,
        M.truncFvQValue Δ (fun i ω' ↦ ω' i) k ω ⟨x, a⟩ =
          M.fvQValue (fun i ω' ↦ ω' i) k ω ⟨x, a⟩ ∧
        M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) k ω x a =
          M.fvPolicy θ (fun i ω' ↦ ω' i) k ω x a) ∧
      (∀ (k : ℕ) (x : X),
        M.valueSM (M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) k ω) x =
          M.valueSM (M.fvPolicy θ (fun i ω' ↦ ω' i) k ω) x) := by
  have hLaw := M.hasCondEpisodeLaw_finiteEpisodeLaw θ Δ μ₀
  have habs := M.ae_absorbing_of_hasCondEpisodeLaw hΔ hLaw
  have hfin := M.ae_terminalHitTime_lt_top_of_hasCondEpisodeLaw hΔ hLaw
    (fun k (ω : ℕ → EpisodePath X A) ↦
      M.isPositiveSMPolicy_truncFvPolicy hθ Δ (fun i (ω' : ℕ → EpisodePath X A) ↦ ω' i) k ω)
  filter_upwards [habs, hfin] with ω hω_abs hω_fin
  refine ⟨hω_fin, ?_, ?_⟩
  · intro k x hx a
    exact ⟨M.truncFvQValue_eq_fvQValue_of_absorbing (k := k) (z := ⟨x, a⟩) hx
        (fun i _ ↦ hω_abs i) (fun i _ ↦ hω_fin i),
      M.truncFvPolicy_eq_fvPolicy_of_absorbing (k := k) θ hx
        (fun i _ ↦ hω_abs i) (fun i _ ↦ hω_fin i) a⟩
  · intro k x
    exact M.valueSM_truncFvPolicy_eq_fvPolicy_of_absorbing (k := k) θ hΔ
      (fun i _ ↦ hω_abs i) (fun i _ ↦ hω_fin i) x

/-- **Law-coupling equality between Algorithm 3 and Algorithm 2**: under `HasAbsorbingTerminal Δ`
and `0 ≤ θ`, pushing `M.finiteEpisodeLaw θ Δ μ₀` and `M.firstVisitLaw θ μ₀` forward along
episode-wise stopping `fun ω k ↦ stoppedPath Δ (ω k)` yields the exact same probability measure. -/
theorem FiniteMDP.map_stoppedPath_finiteEpisodeLaw_eq_firstVisitLaw [DecidableEq X] {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) {θ : ℝ} (hθ : 0 ≤ θ) (μ₀ : PMF X) :
    Measure.map (fun ω k ↦ stoppedPath Δ (ω k)) (M.finiteEpisodeLaw θ Δ μ₀) =
      Measure.map (fun ω k ↦ stoppedPath Δ (ω k)) (M.firstVisitLaw θ μ₀) := by
  let Φ : (ℕ → EpisodePath X A) → (ℕ → EpisodePath X A) := fun ω k ↦ stoppedPath Δ (ω k)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.2 fun k ↦ (measurable_stoppedPath Δ).comp (measurable_pi_apply k)
  let μ₁ := M.finiteEpisodeLaw θ Δ μ₀
  let μ₂ := M.firstVisitLaw θ μ₀
  have _ : IsProbabilityMeasure μ₁ := M.isProbabilityMeasure_finiteEpisodeLaw θ Δ μ₀
  have _ : IsProbabilityMeasure μ₂ := M.isProbabilityMeasure_firstVisitLaw θ μ₀
  have _ : IsProbabilityMeasure (μ₁.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (μ₂.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).2 inferInstance
  have hLaw₁ := M.hasCondEpisodeLaw_finiteEpisodeLaw θ Δ μ₀
  have hLaw₂ := M.hasCondEpisodeLaw_firstVisitLaw θ μ₀
  refine measure_eq_of_map_frestrictLe fun n ↦ ?_
  induction n with
  | zero =>
    let eq0 : ((i : Finset.Iic 0) → EpisodePath X A) ≃ᵐ EpisodePath X A :=
      MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ EpisodePath X A)
    have hmap0_eq : μ₁.map (fun ω ↦ ω 0) = μ₂.map (fun ω ↦ ω 0) := by
      ext B hB
      rw [Measure.map_apply (measurable_pi_apply 0) hB,
        Measure.map_apply (measurable_pi_apply 0) hB]
      have hpre : (fun ω : ℕ → EpisodePath X A ↦ ω 0) ⁻¹' B =
          Set.univ ∩ (fun ω : ℕ → EpisodePath X A ↦ ω 0) ⁻¹' B := (Set.univ_inter _).symm
      rw [hpre, hLaw₁.measure_inter_preimage 0 MeasurableSet.univ hB,
        hLaw₂.measure_inter_preimage 0 MeasurableSet.univ hB]
      have hpol₁ : ∀ ω : ℕ → EpisodePath X A,
          M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) 0 ω = truncFvPolicy₀ := fun ω ↦
        M.truncFvPolicy_zero θ Δ (fun i ω' ↦ ω' i) ω
      have hpol₂ : ∀ ω : ℕ → EpisodePath X A,
          M.fvPolicy θ (fun i ω' ↦ ω' i) 0 ω = truncFvPolicy₀ := fun ω ↦
        M.fvPolicy_zero θ (fun i ω' ↦ ω' i) ω
      simp_rw [hpol₁, hpol₂, Measure.restrict_univ, lintegral_const]
      simp
    have hfac : frestrictLe (π := fun _ : ℕ ↦ EpisodePath X A) 0 ∘ Φ =
        (eq0.symm ∘ stoppedPath Δ) ∘ (fun ω : ℕ → EpisodePath X A ↦ ω 0) := by
      funext ω i
      have hi : i = ⟨0, Finset.mem_Iic.2 le_rfl⟩ := by
        ext
        exact Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 i.2)
      subst hi
      rfl
    rw [Measure.map_map (measurable_frestrictLe 0) hΦ_meas,
      Measure.map_map (measurable_frestrictLe 0) hΦ_meas, hfac,
      ← Measure.map_map (eq0.symm.measurable.comp (measurable_stoppedPath Δ))
        (measurable_pi_apply 0),
      ← Measure.map_map (eq0.symm.measurable.comp (measurable_stoppedPath Δ))
        (measurable_pi_apply 0), hmap0_eq]
  | succ n ih =>
    let pairMap : (ℕ → EpisodePath X A) →
        ((i : Finset.Iic n) → EpisodePath X A) × EpisodePath X A :=
      fun ω ↦ (frestrictLe n ω, ω (n + 1))
    have hpair_meas : Measurable pairMap :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
    have hcomp_snoc : frestrictLe (π := fun _ : ℕ ↦ EpisodePath X A) (n + 1) =
        snocIic n ∘ pairMap := funext fun ω ↦ (snocIic_comp_frestrictLe n ω).symm
    rw [hcomp_snoc, ← Measure.map_map (measurable_snocIic n) hpair_meas,
      ← Measure.map_map (measurable_snocIic n) hpair_meas]
    congr 1
    have _ : IsProbabilityMeasure ((μ₁.map Φ).map pairMap) :=
      (Measure.isProbabilityMeasure_map_iff hpair_meas.aemeasurable).2 inferInstance
    have _ : IsProbabilityMeasure ((μ₂.map Φ).map pairMap) :=
      (Measure.isProbabilityMeasure_map_iff hpair_meas.aemeasurable).2 inferInstance
    refine Measure.ext_prod fun {S B} hS hB ↦ ?_
    let Φn : ((i : Finset.Iic n) → EpisodePath X A) → ((i : Finset.Iic n) → EpisodePath X A) :=
      fun u i ↦ stoppedPath Δ (u i)
    have hΦn_meas : Measurable Φn :=
      measurable_pi_iff.2 fun i ↦ (measurable_stoppedPath Δ).comp (measurable_pi_apply i)
    have hcomm : frestrictLe (π := fun _ : ℕ ↦ EpisodePath X A) n ∘ Φ =
        Φn ∘ frestrictLe n := rfl
    have hS_past : MeasurableSet[pastFiltration (fun k (ω : ℕ → EpisodePath X A) ↦ ω k)
        (fun k ↦ measurable_pi_apply k) (n + 1)]
        ((frestrictLe (π := fun _ : ℕ ↦ EpisodePath X A) n ∘ Φ) ⁻¹' S) := by
      rw [pastFiltration_coord_succ n, hcomm]
      exact ⟨Φn ⁻¹' S, hΦn_meas hS, rfl⟩
    have hB_stop : MeasurableSet (stoppedPath Δ ⁻¹' B) := hB.preimage (measurable_stoppedPath Δ)
    have hpre_rect : pairMap ∘ Φ ⁻¹' (S ×ˢ B) =
        ((frestrictLe (π := fun _ : ℕ ↦ EpisodePath X A) n ∘ Φ) ⁻¹' S) ∩
          (fun ω : ℕ → EpisodePath X A ↦ ω (n + 1)) ⁻¹' (stoppedPath Δ ⁻¹' B) := rfl
    let g : ((i : Finset.Iic n) → EpisodePath X A) → ℝ≥0∞ := fun u ↦
      M.episodeLawFromInit (M.truncFvInitStep θ Δ μ₀ n u)
        (M.truncFvPolicyStep θ Δ n u) (stoppedPath Δ ⁻¹' B)
    have hg_meas : Measurable g := by
      have hfun : g = fun u ↦
          M.episodeLawKernel inferInstance (M.truncFvInitStep θ Δ μ₀ n)
            (M.truncFvPolicyStep θ Δ n) (M.measurable_truncFvInitStep θ Δ μ₀ n)
            (M.measurable_truncFvPolicyStep θ Δ n) u (stoppedPath Δ ⁻¹' B) :=
        funext fun u ↦ by
          dsimp only [g]
          rw [M.episodeLawKernel_apply]
      rw [hfun]
      exact Kernel.measurable_coe _ hB_stop
    have hstep_stop : ∀ ω : ℕ → EpisodePath X A,
        M.truncFvPolicy θ Δ (fun i ω' ↦ stoppedPath Δ (ω' i)) (n + 1) ω =
          M.truncFvPolicyStep θ Δ n (frestrictLe n (Φ ω)) := fun ω ↦ by
      have hcongr : M.truncFvPolicy θ Δ (fun i ω' ↦ stoppedPath Δ (ω' i)) (n + 1) ω =
          M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) (n + 1) (Φ ω) :=
        M.truncFvPolicy_congr θ Δ fun _ _ ↦ rfl
      have h := congrFun (congrFun (M.multiEpisodePolicy_truncFvPolicyStep θ Δ) (n + 1)) (Φ ω)
      rw [multiEpisodePolicy_succ] at h
      exact hcongr.trans h.symm
    have hg_eq₁ : ∀ ω : ℕ → EpisodePath X A,
        M.episodeLawFromInit
            (initFromStatePMF μ₀ (M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) (n + 1) ω))
            (M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) (n + 1) ω) (stoppedPath Δ ⁻¹' B) =
          g (frestrictLe n (Φ ω)) := fun ω ↦ by
      have hpol_eq : ∀ x ∉ Δ, ∀ a : A x,
          M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) (n + 1) ω x a =
            M.truncFvPolicyStep θ Δ n (frestrictLe n (Φ ω)) x a := fun x hx a ↦ by
        rw [← M.truncFvPolicy_stoppedPath θ (fun i ω' ↦ ω' i) (n + 1) ω hx a, hstep_stop ω]
      have hmap := M.map_stoppedPath_episodeLawFromInit_eq_of_eq_on_compl_terminal Δ μ₀ hpol_eq
      have happly := congrArg (fun ν : Measure (EpisodePath X A) ↦ ν B) hmap
      rw [Measure.map_apply (measurable_stoppedPath Δ) hB,
        Measure.map_apply (measurable_stoppedPath Δ) hB] at happly
      exact happly
    have hg_eq₂ : ∀ᵐ ω ∂μ₂,
        M.episodeLawFromInit
            (initFromStatePMF μ₀ (M.fvPolicy θ (fun i ω' ↦ ω' i) (n + 1) ω))
            (M.fvPolicy θ (fun i ω' ↦ ω' i) (n + 1) ω) (stoppedPath Δ ⁻¹' B) =
          g (frestrictLe n (Φ ω)) := by
      filter_upwards [M.ae_truncFv_eq_fv_of_firstVisit hΔ hθ hLaw₂] with ω ⟨_, hqpol, _⟩
      have hpol_eq : ∀ x ∉ Δ, ∀ a : A x,
          M.fvPolicy θ (fun i ω' ↦ ω' i) (n + 1) ω x a =
            M.truncFvPolicyStep θ Δ n (frestrictLe n (Φ ω)) x a := fun x hx a ↦ by
        rw [← (hqpol (n + 1) x hx a).2.2.2, hstep_stop ω]
      have hmap := M.map_stoppedPath_episodeLawFromInit_eq_of_eq_on_compl_terminal Δ μ₀ hpol_eq
      have happly := congrArg (fun ν : Measure (EpisodePath X A) ↦ ν B) hmap
      rw [Measure.map_apply (measurable_stoppedPath Δ) hB,
        Measure.map_apply (measurable_stoppedPath Δ) hB] at happly
      exact happly
    rw [Measure.map_map hpair_meas hΦ_meas, Measure.map_map hpair_meas hΦ_meas,
      Measure.map_apply (hpair_meas.comp hΦ_meas) (hS.prod hB),
      Measure.map_apply (hpair_meas.comp hΦ_meas) (hS.prod hB),
      hpre_rect, hLaw₁.measure_inter_preimage (n + 1) hS_past hB_stop,
      hLaw₂.measure_inter_preimage (n + 1) hS_past hB_stop]
    have hcomp_meas : Measurable (frestrictLe (π := fun _ : ℕ ↦ EpisodePath X A) n ∘ Φ) :=
      (measurable_frestrictLe n).comp hΦ_meas
    have hlhs : ∫⁻ ω in (frestrictLe n ∘ Φ) ⁻¹' S,
        M.episodeLawFromInit
          (initFromStatePMF μ₀ (M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) (n + 1) ω))
          (M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) (n + 1) ω) (stoppedPath Δ ⁻¹' B) ∂μ₁ =
        ∫⁻ u in S, g u ∂((μ₁.map Φ).map (frestrictLe n)) := by
      simp_rw [hg_eq₁]
      rw [Measure.map_map (measurable_frestrictLe n) hΦ_meas,
        setLIntegral_map hS hg_meas hcomp_meas]
      rfl
    have hrhs : ∫⁻ ω in (frestrictLe n ∘ Φ) ⁻¹' S,
        M.episodeLawFromInit
          (initFromStatePMF μ₀ (M.fvPolicy θ (fun i ω' ↦ ω' i) (n + 1) ω))
          (M.fvPolicy θ (fun i ω' ↦ ω' i) (n + 1) ω) (stoppedPath Δ ⁻¹' B) ∂μ₂ =
        ∫⁻ u in S, g u ∂((μ₂.map Φ).map (frestrictLe n)) := by
      rw [lintegral_congr_ae (ae_restrict_of_ae hg_eq₂)]
      rw [Measure.map_map (measurable_frestrictLe n) hΦ_meas,
        setLIntegral_map hS hg_meas hcomp_meas]
      rfl
    rw [hlhs, hrhs, ih]

/-- Standalone almost-sure convergence of Algorithm 3's policy value functions directly under its
canonical Ionescu–Tulcea law `M.finiteEpisodeLaw θ Δ μ₀`. -/
theorem FiniteMDP.ae_tendsto_valueSM_finiteEpisodeLaw [DecidableEq X] {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) (hγ : M.γ < 1 / 2) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1)
    {μ₀ : PMF X} (hμ₀ : ∀ x, 0 < μ₀ x) :
    ∀ᵐ ω ∂(M.finiteEpisodeLaw θ Δ μ₀),
      (∀ k : ℕ, terminalHitTime Δ (ω k) < ⊤) ∧
      ∀ x : X, Tendsto (fun k ↦ M.valueSM (M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) k ω) x)
        atTop (𝓝 (M.optValue x)) := by
  let Φ : (ℕ → EpisodePath X A) → (ℕ → EpisodePath X A) := fun ω k ↦ stoppedPath Δ (ω k)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.2 fun k ↦ (measurable_stoppedPath Δ).comp (measurable_pi_apply k)
  have hfin : ∀ᵐ ω ∂(M.finiteEpisodeLaw θ Δ μ₀), ∀ k : ℕ, terminalHitTime Δ (ω k) < ⊤ :=
    (M.ae_truncFv_eq_fv_finiteEpisodeLaw hΔ hθ.1.le μ₀).mono fun _ h ↦ h.1
  let P : (ℕ → EpisodePath X A) → Prop := fun η ↦
    ∀ x : X, Tendsto (fun k ↦ M.valueSM (M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) k η) x)
      atTop (𝓝 (M.optValue x))
  have hP_meas : MeasurableSet {η | P η} := by
    have hset : {η | P η} = ⋂ x : X,
        {η | Tendsto (fun k ↦ M.valueSM (M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) k η) x)
          atTop (𝓝 (M.optValue x))} := by
      ext η; simp [P]
    rw [hset]
    refine MeasurableSet.iInter fun x ↦ measurableSet_tendsto_real (fun k ↦ ?_) (M.optValue x)
    exact measurable_valueSM_of_measurable M
      (fun y a ↦ (M.measurable_truncFvPolicy_pastFiltration θ Δ (fun i (ω : ℕ → EpisodePath X A) ↦
        ω i) (fun i ↦ measurable_pi_apply i) k y a).mono
        ((pastFiltration (fun i (ω : ℕ → EpisodePath X A) ↦ ω i)
          (fun i ↦ measurable_pi_apply i)).le k) le_rfl) x
  have hpol_Φ : ∀ (ω : ℕ → EpisodePath X A) (k : ℕ),
      M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) k (Φ ω) =
        M.truncFvPolicy θ Δ (fun i ω' ↦ stoppedPath Δ (ω' i)) k ω := fun ω k ↦
    M.truncFvPolicy_congr θ Δ fun _ _ ↦ rfl
  have hP_inv : ∀ ω : ℕ → EpisodePath X A, P (Φ ω) ↔ P ω := fun ω ↦ by
    refine forall_congr' fun x ↦ ?_
    have heq : ∀ k : ℕ,
        M.valueSM (M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) k (Φ ω)) x =
          M.valueSM (M.truncFvPolicy θ Δ (fun i ω' ↦ ω' i) k ω) x := fun k ↦ by
      rw [hpol_Φ ω k]
      exact M.valueSM_eq_of_eq_on_compl_terminal hΔ
        (fun y hy a ↦ M.truncFvPolicy_stoppedPath θ (fun i ω' ↦ ω' i) k ω hy a) x
    simp_rw [heq]
  have hP_fv : ∀ᵐ ω ∂(M.firstVisitLaw θ μ₀), P (Φ ω) := by
    have hLaw₂ := M.hasCondEpisodeLaw_firstVisitLaw θ μ₀
    have _ : IsProbabilityMeasure (M.firstVisitLaw θ μ₀) :=
      M.isProbabilityMeasure_firstVisitLaw θ μ₀
    filter_upwards [M.ae_truncFv_eq_fv_of_firstVisit hΔ hθ.1.le hLaw₂,
      M.ae_tendsto_valueSM_firstVisitLaw hγ hθ hμ₀] with ω ⟨_, _, hv_eq⟩ hv x
    exact (hv x).congr fun k ↦ by rw [hpol_Φ ω k, (hv_eq k x).2]
  have hP_map : ∀ᵐ η ∂((M.finiteEpisodeLaw θ Δ μ₀).map Φ), P η := by
    rw [M.map_stoppedPath_finiteEpisodeLaw_eq_firstVisitLaw hΔ hθ.1.le μ₀,
      ae_map_iff hΦ_meas.aemeasurable hP_meas]
    exact hP_fv
  have hP_fe : ∀ᵐ ω ∂(M.finiteEpisodeLaw θ Δ μ₀), P ω := by
    rw [ae_map_iff hΦ_meas.aemeasurable hP_meas] at hP_map
    exact hP_map.mono fun ω hω ↦ (hP_inv ω).1 hω
  exact hfin.and hP_fe

/-- Standalone almost-sure convergence of Algorithm 3's empirical truncated Q-values outside `Δ`
directly under its canonical Ionescu–Tulcea law `M.finiteEpisodeLaw θ Δ μ₀`. -/
theorem FiniteMDP.ae_tendsto_truncFvQValue_finiteEpisodeLaw [DecidableEq X] {Δ : Set X}
    (hΔ : M.HasAbsorbingTerminal Δ) (hγ : M.γ < 1 / 2) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1)
    {μ₀ : PMF X} (hμ₀ : ∀ x, 0 < μ₀ x) :
    ∀ᵐ ω ∂(M.finiteEpisodeLaw θ Δ μ₀),
      (∀ k : ℕ, terminalHitTime Δ (ω k) < ⊤) ∧
      ∀ z : StateAction X A, z.1 ∉ Δ →
        Tendsto (fun k ↦ M.truncFvQValue Δ (fun i ω' ↦ ω' i) k ω z)
          atTop (𝓝 (M.optQValue z)) := by
  let Φ : (ℕ → EpisodePath X A) → (ℕ → EpisodePath X A) := fun ω k ↦ stoppedPath Δ (ω k)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.2 fun k ↦ (measurable_stoppedPath Δ).comp (measurable_pi_apply k)
  have hfin : ∀ᵐ ω ∂(M.finiteEpisodeLaw θ Δ μ₀), ∀ k : ℕ, terminalHitTime Δ (ω k) < ⊤ :=
    (M.ae_truncFv_eq_fv_finiteEpisodeLaw hΔ hθ.1.le μ₀).mono fun _ h ↦ h.1
  let Q : (ℕ → EpisodePath X A) → Prop := fun η ↦
    ∀ z : StateAction X A, z.1 ∉ Δ →
      Tendsto (fun k ↦ M.truncFvQValue Δ (fun i ω' ↦ ω' i) k η z) atTop (𝓝 (M.optQValue z))
  have hQ_meas : MeasurableSet {η | Q η} := by
    have hset : {η | Q η} = ⋂ z : StateAction X A, ⋂ (_ : z.1 ∉ Δ),
        {η | Tendsto (fun k ↦ M.truncFvQValue Δ (fun i ω' ↦ ω' i) k η z)
          atTop (𝓝 (M.optQValue z))} := by
      ext η; simp [Q]
    rw [hset]
    refine MeasurableSet.iInter fun z ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_tendsto_real (fun k ↦ ?_) (M.optQValue z)
    exact (M.measurable_truncFvQValue_pastFiltration Δ (fun i (ω : ℕ → EpisodePath X A) ↦ ω i)
      (fun i ↦ measurable_pi_apply i) k z).mono
      ((pastFiltration (fun i (ω : ℕ → EpisodePath X A) ↦ ω i)
        (fun i ↦ measurable_pi_apply i)).le k) le_rfl
  have hq_Φ : ∀ (ω : ℕ → EpisodePath X A) (k : ℕ) (z : StateAction X A),
      M.truncFvQValue Δ (fun i ω' ↦ ω' i) k (Φ ω) z =
        M.truncFvQValue Δ (fun i ω' ↦ stoppedPath Δ (ω' i)) k ω z := fun ω k z ↦
    M.truncFvQValue_congr Δ z fun _ _ ↦ rfl
  have hQ_inv : ∀ ω : ℕ → EpisodePath X A, Q (Φ ω) ↔ Q ω := fun ω ↦ by
    refine forall_congr' fun z ↦ imp_congr_right fun hz ↦ ?_
    have heq : ∀ k : ℕ,
        M.truncFvQValue Δ (fun i ω' ↦ ω' i) k (Φ ω) z =
          M.truncFvQValue Δ (fun i ω' ↦ ω' i) k ω z := fun k ↦ by
      rw [hq_Φ ω k z]
      exact M.truncFvQValue_stoppedPath (fun i ω' ↦ ω' i) k ω hz
    simp_rw [heq]
  have hQ_fv : ∀ᵐ ω ∂(M.firstVisitLaw θ μ₀), Q (Φ ω) := by
    have hLaw₂ := M.hasCondEpisodeLaw_firstVisitLaw θ μ₀
    have _ : IsProbabilityMeasure (M.firstVisitLaw θ μ₀) :=
      M.isProbabilityMeasure_firstVisitLaw θ μ₀
    filter_upwards [M.ae_truncFv_eq_fv_of_firstVisit hΔ hθ.1.le hLaw₂,
      M.ae_tendsto_fvQValue_firstVisitLaw hγ hθ hμ₀] with ω ⟨_, hq_eq, _⟩ hq z hz
    rcases z with ⟨x, a⟩
    exact (hq ⟨x, a⟩).congr fun k ↦ by rw [hq_Φ ω k ⟨x, a⟩, (hq_eq k x hz a).2.1]
  have hQ_map : ∀ᵐ η ∂((M.finiteEpisodeLaw θ Δ μ₀).map Φ), Q η := by
    rw [M.map_stoppedPath_finiteEpisodeLaw_eq_firstVisitLaw hΔ hθ.1.le μ₀,
      ae_map_iff hΦ_meas.aemeasurable hQ_meas]
    exact hQ_fv
  have hQ_fe : ∀ᵐ ω ∂(M.finiteEpisodeLaw θ Δ μ₀), Q ω := by
    rw [ae_map_iff hΦ_meas.aemeasurable hQ_meas] at hQ_map
    exact hQ_map.mono fun ω hω ↦ (hQ_inv ω).1 hω
  exact hfin.and hQ_fe

end FiniteEpisodeCanonical

end Papers.arxiv_2501_08800
