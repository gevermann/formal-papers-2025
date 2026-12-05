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
public import Papers.arxiv_2501_08800.GeneralAlgorithm

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# First-Visit Algorithm (Algorithm 2) and Convergence Theorem (Theorem 5)

This module formalizes Subsection 2.4 (Algorithm 2, Theorem 5 `\label{mmrr}`) and Section 6
(`\label{convfv}`, Proof of Theorem 5) of Sylvain Delattre and Nicolas Fournier, *Markov Decision
Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm* (`arXiv:2501.08800`), under
standard Lean axioms:

1. **Algorithm 2 definitions and Algorithm 1 specialization**: visit counts `visitCount`
   ($N_k(x,a)$) and `stateVisitCount` ($N_k(x)$), exploration schedule `fvEps`
   ($\varepsilon_k(x) = (1 + N_k(x))^{-\theta}$), empirical first-visit Q-values
   `FiniteMDP.fvQValue` ($\bar Q^k(x,a)$), $\varepsilon$-greedy policies `FiniteMDP.fvPolicy`
   ($\bar\pi^k$), inverse-count step sizes `fvStepSize` ($\alpha_k(x,a) = N_{k+1}(x,a)^{-1}$),
   adaptedness to `pastFiltration` / `infoSigma`, and the exact algebraic specialization identity
   `FiniteMDP.fvQValue_succ_eq_generalAlgorithm`.
2. **Series identities under infinite visits**: exact partial-sum reindexing lemmas
   `sum_range_inv_count_eq_harmonic` and `sum_range_inv_count_sq_eq`, implying divergence of
   $\sum_k \alpha_k(z)\mathbf{1}_{\{\tau^{k+1}_z < \infty\}}$ whenever $N_k(z) \to \infty$ and
   unconditional convergence of $\sum_k (\alpha_k(z)\mathbf{1}_{\{\tau^{k+1}_z < \infty\}})^2$.
3. **Almost-sure infinite visits**: `FiniteMDP.ae_tendsto_visitCount_atTop`, proved via a
   deterministic exploration lower bound on initial-pair probabilities together with conditional
   expectations on the bounded-count events $\{S_i < B\}$.
4. **Theorem 5 and canonical realization**: almost-sure convergence of
   `FiniteMDP.fvQValue` (`FiniteMDP.ae_tendsto_fvQValue_of_firstVisit`) and of the policy value
   functions `M.valueSM (M.fvPolicy θ ep k ω)` (`FiniteMDP.ae_tendsto_valueSM_of_firstVisit`) for
   $\gamma < 1/2$, $\theta \in (0, 1]$, and strictly positive $\mu_0$, together with the canonical
   Ionescu–Tulcea realization `FiniteMDP.firstVisitLaw` and its direct convergence theorem
   `FiniteMDP.ae_tendsto_valueSM_firstVisitLaw`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2501_08800`:

* `visitCount`, `stateVisitCount`, `fvEps`, `FiniteMDP.fvQValue`, `FiniteMDP.fvPolicy`,
  `fvStepSize`, `FiniteMDP.fvQValue_succ_eq_generalAlgorithm`,
  `FiniteMDP.measurable_fvQValue_pastFiltration`, `FiniteMDP.measurable_fvPolicy_pastFiltration`.
* `sum_range_inv_count_eq_harmonic`, `sum_range_inv_count_sq_eq`,
  `not_summable_fvStepSize_mul_visitIndicator`, `summable_fvStepSize_mul_visitIndicator_sq`.
* `FiniteMDP.ae_tendsto_visitCount_atTop`.
* `FiniteMDP.ae_tendsto_fvQValue_of_firstVisit`, `FiniteMDP.ae_tendsto_valueSM_of_firstVisit`,
  `FiniteMDP.firstVisitLaw`, `FiniteMDP.isProbabilityMeasure_firstVisitLaw`,
  `FiniteMDP.hasCondEpisodeLaw_firstVisitLaw`, `FiniteMDP.ae_tendsto_fvQValue_firstVisitLaw`,
  `FiniteMDP.ae_tendsto_valueSM_firstVisitLaw`.

## Source correspondence

* Subsection 2.4 (Algorithm 2, `\eqref{fv0}`–`\eqref{fv2}`, Theorem 5 `\label{mmrr}`) in
  `3revision.tex` (lines 491–596).
* Section 6 (`\label{convfv}`, Proof of Theorem 5) in `3revision.tex` (lines 1176–1239).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_08800

/-! ### Visit counts, exploration rates, and Algorithm 2 iterates -/

section FirstVisitDefs

variable {X : Type*} {A : X → Type*} {Ω : Type*}

/-- Number of episodes among the first `k` in which the state-action pair `z` is visited at some
finite time. -/
def visitCount (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (z : StateAction X A) : ℕ :=
  ∑ i ∈ Finset.range k, if firstVisitTime z (ep i ω) ≠ ⊤ then 1 else 0

/-- Definitional unfolding of `visitCount`. -/
lemma visitCount_def (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (z : StateAction X A) :
    visitCount ep k ω z =
      ∑ i ∈ Finset.range k, if firstVisitTime z (ep i ω) ≠ ⊤ then 1 else 0 := by rfl

/-- At `k = 0`, `visitCount` vanishes. -/
@[simp] lemma visitCount_zero (ep : ℕ → Ω → EpisodePath X A) (ω : Ω) (z : StateAction X A) :
    visitCount ep 0 ω z = 0 := by
  simp [visitCount_def]

/-- One-step recursion for `visitCount`. -/
lemma visitCount_succ (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (z : StateAction X A) :
    visitCount ep (k + 1) ω z =
      visitCount ep k ω z + if firstVisitTime z (ep k ω) ≠ ⊤ then 1 else 0 := by
  simp [visitCount_def, Finset.sum_range_succ]

/-- Real cast of `visitCount` expressed as the sum of `visitIndicator` over the first `k`
episodes. -/
lemma visitCount_cast_eq_sum_visitIndicator (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (z : StateAction X A) :
    (visitCount ep k ω z : ℝ) = ∑ i ∈ Finset.range k, visitIndicator z (ep i ω) := by
  rw [visitCount_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [visitIndicator_def]
  split_ifs <;> simp

/-- Real-cast one-step recursion for `visitCount`. -/
lemma visitCount_succ_cast (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (z : StateAction X A) :
    (visitCount ep (k + 1) ω z : ℝ) =
      (visitCount ep k ω z : ℝ) + visitIndicator z (ep k ω) := by
  rw [visitCount_cast_eq_sum_visitIndicator, visitCount_cast_eq_sum_visitIndicator,
    Finset.sum_range_succ]

/-- `visitCount` over the first `k` episodes is at most `k`. -/
lemma visitCount_le (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (z : StateAction X A) :
    visitCount ep k ω z ≤ k := by
  rw [visitCount_def]
  calc ∑ i ∈ Finset.range k, (if firstVisitTime z (ep i ω) ≠ ⊤ then 1 else 0)
      ≤ ∑ _i ∈ Finset.range k, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = k := by simp

/-- Monotonicity of `visitCount` in the episode index `k`. -/
lemma visitCount_mono (ep : ℕ → Ω → EpisodePath X A) (ω : Ω) (z : StateAction X A) :
    Monotone (fun k ↦ visitCount ep k ω z) := by
  intro k l hkl
  dsimp only
  rw [visitCount_def, visitCount_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hkl)

/-- `visitCount` at step `k` depends only on episodes `0, …, k - 1`. -/
lemma visitCount_congr {Ω₁ Ω₂ : Type*} {ep₁ : ℕ → Ω₁ → EpisodePath X A}
    {ep₂ : ℕ → Ω₂ → EpisodePath X A} {k : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂} (z : StateAction X A)
    (h : ∀ i < k, ep₁ i ω₁ = ep₂ i ω₂) :
    visitCount ep₁ k ω₁ z = visitCount ep₂ k ω₂ z := by
  rw [visitCount_def, visitCount_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h i (Finset.mem_range.1 hi)]

/-- Inverse-count step size $\alpha_k(z) = N_{k+1}(z)^{-1}$ (with convention $0^{-1} = 0$). -/
def fvStepSize (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (z : StateAction X A) : ℝ :=
  (visitCount ep (k + 1) ω z : ℝ)⁻¹

/-- Definitional unfolding of `fvStepSize`. -/
lemma fvStepSize_def (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (z : StateAction X A) :
    fvStepSize ep k ω z = (visitCount ep (k + 1) ω z : ℝ)⁻¹ := by rfl

/-- `fvStepSize` always lies in `[0, 1]`. -/
lemma fvStepSize_mem_Icc (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (z : StateAction X A) :
    fvStepSize ep k ω z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fvStepSize_def]
  refine ⟨inv_nonneg.2 (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos (visitCount ep (k + 1) ω z) with h0 | hpos
  · simp [h0]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast hpos)

section MeasurableVisitCount

variable [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]

/-- `visitCount ep k · z` is measurable with respect to `pastFiltration ep h k`. -/
lemma measurable_visitCount_pastFiltration {m0 : MeasurableSpace Ω}
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (z : StateAction X A) :
    Measurable[pastFiltration ep h k] (fun ω ↦ visitCount ep k ω z) := by
  let : MeasurableSpace Ω := pastFiltration ep h k
  have hdef : (fun ω ↦ visitCount ep k ω z) =
      fun ω ↦ ∑ i ∈ Finset.range k, if firstVisitTime z (ep i ω) ≠ ⊤ then (1 : ℕ) else 0 := rfl
  rw [hdef]
  refine Finset.measurable_sum (Finset.range k) fun i hi ↦ ?_
  have hik : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.1 hi)
  have hle : infoSigma ep h i z ≤ pastFiltration ep h k :=
    (infoSigma_le_pastFiltration_succ ep h i z).trans ((pastFiltration ep h).mono hik)
  have hset : MeasurableSet[pastFiltration ep h k] {ω | firstVisitTime z (ep i ω) ≠ ⊤} :=
    hle _ (measurableSet_firstVisitTime_ne_top_infoSigma ep h i z)
  exact Measurable.ite hset measurable_const measurable_const

/-- `visitCount ep (k + 1) · z` is measurable with respect to `infoSigma ep h k z`. -/
lemma measurable_visitCount_succ_infoSigma {m0 : MeasurableSpace Ω}
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (z : StateAction X A) :
    Measurable[infoSigma ep h k z] (fun ω ↦ visitCount ep (k + 1) ω z) := by
  let : MeasurableSpace Ω := infoSigma ep h k z
  have hdef : (fun ω ↦ visitCount ep (k + 1) ω z) =
      fun ω ↦ visitCount ep k ω z + if firstVisitTime z (ep k ω) ≠ ⊤ then 1 else 0 :=
    funext fun ω ↦ visitCount_succ ep k ω z
  rw [hdef]
  have hprev : Measurable (fun ω ↦ visitCount ep k ω z) :=
    (measurable_visitCount_pastFiltration ep h k z).mono (pastFiltration_le_infoSigma ep h k z)
      le_rfl
  have hind : Measurable (fun ω ↦ if firstVisitTime z (ep k ω) ≠ ⊤ then (1 : ℕ) else 0) :=
    Measurable.ite (measurableSet_firstVisitTime_ne_top_infoSigma ep h k z)
      measurable_const measurable_const
  exact hprev.add hind

/-- `fvStepSize ep k · z` is measurable with respect to `infoSigma ep h k z`. -/
lemma measurable_fvStepSize_infoSigma {m0 : MeasurableSpace Ω}
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (z : StateAction X A) :
    Measurable[infoSigma ep h k z] (fun ω ↦ fvStepSize ep k ω z) := by
  let : MeasurableSpace Ω := infoSigma ep h k z
  have hdef : (fun ω ↦ fvStepSize ep k ω z) =
      fun ω ↦ ((visitCount ep (k + 1) ω z : ℝ))⁻¹ := rfl
  rw [hdef]
  exact ((measurable_from_top.comp (measurable_visitCount_succ_infoSigma ep h k z)).inv)

end MeasurableVisitCount

section StateVisitAndEps

variable [∀ x, Fintype (A x)]

/-- Total visit count $N_k(x) = \sum_{a \in \mathcal{A}_x} N_k(x, a)$ at state `x` over the first
`k` episodes. -/
def stateVisitCount (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (x : X) : ℕ :=
  ∑ a : A x, visitCount ep k ω ⟨x, a⟩

/-- Definitional unfolding of `stateVisitCount`. -/
lemma stateVisitCount_def (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (x : X) :
    stateVisitCount ep k ω x = ∑ a : A x, visitCount ep k ω ⟨x, a⟩ := by rfl

/-- At `k = 0`, `stateVisitCount` vanishes. -/
@[simp] lemma stateVisitCount_zero (ep : ℕ → Ω → EpisodePath X A) (ω : Ω) (x : X) :
    stateVisitCount ep 0 ω x = 0 := by
  simp [stateVisitCount_def]

/-- `visitCount` for a state-action pair is bounded above by `stateVisitCount` at its state. -/
lemma visitCount_le_stateVisitCount (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (x : X)
    (a : A x) :
    visitCount ep k ω ⟨x, a⟩ ≤ stateVisitCount ep k ω x := by
  rw [stateVisitCount_def]
  exact Finset.single_le_sum (f := fun b : A x ↦ visitCount ep k ω ⟨x, b⟩)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)

/-- `stateVisitCount` over the first `k` episodes is at most `|A x| * k`. -/
lemma stateVisitCount_le (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (x : X) :
    stateVisitCount ep k ω x ≤ Fintype.card (A x) * k := by
  rw [stateVisitCount_def]
  calc ∑ a : A x, visitCount ep k ω ⟨x, a⟩
      ≤ ∑ _a : A x, k := Finset.sum_le_sum fun a _ ↦ visitCount_le ep k ω ⟨x, a⟩
    _ = Fintype.card (A x) * k := by simp

/-- `stateVisitCount` at step `k` depends only on episodes `0, …, k - 1`. -/
lemma stateVisitCount_congr {Ω₁ Ω₂ : Type*} {ep₁ : ℕ → Ω₁ → EpisodePath X A}
    {ep₂ : ℕ → Ω₂ → EpisodePath X A} {k : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂} (x : X)
    (h : ∀ i < k, ep₁ i ω₁ = ep₂ i ω₂) :
    stateVisitCount ep₁ k ω₁ x = stateVisitCount ep₂ k ω₂ x := by
  rw [stateVisitCount_def, stateVisitCount_def]
  exact Finset.sum_congr rfl fun a _ ↦ visitCount_congr ⟨x, a⟩ h

/-- `stateVisitCount ep k · x` is measurable with respect to `pastFiltration ep h k`. -/
lemma measurable_stateVisitCount_pastFiltration
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    {m0 : MeasurableSpace Ω}
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (x : X) :
    Measurable[pastFiltration ep h k] (fun ω ↦ stateVisitCount ep k ω x) := by
  let : MeasurableSpace Ω := pastFiltration ep h k
  have hdef : (fun ω ↦ stateVisitCount ep k ω x) =
      fun ω ↦ ∑ a : A x, visitCount ep k ω ⟨x, a⟩ := rfl
  rw [hdef]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    measurable_visitCount_pastFiltration ep h k ⟨x, a⟩

/-- Exploration rate schedule $\varepsilon_k(x) = (1 + N_k(x))^{-\theta}$ for the first-visit
algorithm. -/
def fvEps (θ : ℝ) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (x : X) : ℝ :=
  (1 + (stateVisitCount ep k ω x : ℝ)) ^ (-θ)

/-- Definitional unfolding of `fvEps`. -/
lemma fvEps_def (θ : ℝ) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (x : X) :
    fvEps θ ep k ω x = (1 + (stateVisitCount ep k ω x : ℝ)) ^ (-θ) := by rfl

/-- Equivalent reciprocal form $\varepsilon_k(x) = 1 / (1 + N_k(x))^\theta$. -/
lemma fvEps_eq_one_div (θ : ℝ) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (x : X) :
    fvEps θ ep k ω x = 1 / (1 + (stateVisitCount ep k ω x : ℝ)) ^ θ := by
  rw [fvEps_def, Real.rpow_neg (by positivity), one_div]

/-- At `k = 0`, `fvEps` equals `1`. -/
@[simp] lemma fvEps_zero (θ : ℝ) (ep : ℕ → Ω → EpisodePath X A) (ω : Ω) (x : X) :
    fvEps θ ep 0 ω x = 1 := by
  simp [fvEps_def]

/-- `fvEps` is strictly positive for all parameters and trajectories. -/
lemma fvEps_pos (θ : ℝ) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (x : X) :
    0 < fvEps θ ep k ω x := by
  rw [fvEps_def]
  exact Real.rpow_pos_of_pos (by positivity) (-θ)

/-- For `0 ≤ θ`, `fvEps` lies in `[0, 1]`. -/
lemma fvEps_mem_Icc {θ : ℝ} (hθ : 0 ≤ θ) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (x : X) :
    fvEps θ ep k ω x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(fvEps_pos θ ep k ω x).le, ?_⟩
  rw [fvEps_def]
  have hnn : (0 : ℝ) ≤ (stateVisitCount ep k ω x : ℝ) := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + (stateVisitCount ep k ω x : ℝ) := by linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.2 hθ)

/-- `fvEps` at step `k` depends only on episodes `0, …, k - 1`. -/
lemma fvEps_congr {Ω₁ Ω₂ : Type*} (θ : ℝ) {ep₁ : ℕ → Ω₁ → EpisodePath X A}
    {ep₂ : ℕ → Ω₂ → EpisodePath X A} {k : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂} (x : X)
    (h : ∀ i < k, ep₁ i ω₁ = ep₂ i ω₂) :
    fvEps θ ep₁ k ω₁ x = fvEps θ ep₂ k ω₂ x := by
  rw [fvEps_def, fvEps_def, stateVisitCount_congr x h]

/-- `fvEps θ ep k · x` is measurable with respect to `pastFiltration ep h k`. -/
lemma measurable_fvEps_pastFiltration
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    {m0 : MeasurableSpace Ω}
    (θ : ℝ) (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (x : X) :
    Measurable[pastFiltration ep h k] (fun ω ↦ fvEps θ ep k ω x) := by
  let : MeasurableSpace Ω := pastFiltration ep h k
  have hdef : (fun ω ↦ fvEps θ ep k ω x) =
      fun ω ↦ (1 + (stateVisitCount ep k ω x : ℝ)) ^ (-θ) := rfl
  rw [hdef]
  have hcast : Measurable (fun ω ↦ (stateVisitCount ep k ω x : ℝ)) :=
    measurable_from_top.comp (measurable_stateVisitCount_pastFiltration ep h k x)
  exact (measurable_const.add hcast).pow_const (-θ)

/-- Whenever the state visit count diverges to `∞` and `0 < θ`, the exploration rate `fvEps`
converges to `0`. -/
lemma tendsto_fvEps_zero_of_tendsto_stateVisitCount {θ : ℝ} (hθ : 0 < θ)
    {ep : ℕ → Ω → EpisodePath X A} {ω : Ω} {x : X}
    (hN : Tendsto (fun k ↦ stateVisitCount ep k ω x) atTop atTop) :
    Tendsto (fun k ↦ fvEps θ ep k ω x) atTop (𝓝 0) := by
  have hcast : Tendsto (fun k ↦ 1 + (stateVisitCount ep k ω x : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_natCast_atTop_atTop.comp hN)
  have hpow : Tendsto (fun k ↦ (1 + (stateVisitCount ep k ω x : ℝ)) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp hcast
  exact (tendsto_inv_atTop_zero.comp hpow).congr fun k ↦ by
    rw [Function.comp_apply, ← one_div, fvEps_eq_one_div]

end StateVisitAndEps

section FvQValueAndPolicy

variable [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  (M : FiniteMDP X A)

/-- Empirical first-visit Q-value estimate
$\bar Q^k(z) = \frac{\sum_{i < k} \mathbf{1}_{\{\tau^{i+1}_z < \infty\}} G^{i+1}_z}{N_k(z)}$
with Lean's `0 / 0 = 0` convention matching $\bar Q^0 = 0$. -/
def FiniteMDP.fvQValue (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (z : StateAction X A) : ℝ :=
  (∑ i ∈ Finset.range k, visitIndicator z (ep i ω) * M.firstVisitReturn z (ep i ω)) /
    (visitCount ep k ω z : ℝ)

/-- Definitional unfolding of `FiniteMDP.fvQValue`. -/
lemma FiniteMDP.fvQValue_def (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω)
    (z : StateAction X A) :
    M.fvQValue ep k ω z =
      (∑ i ∈ Finset.range k, visitIndicator z (ep i ω) * M.firstVisitReturn z (ep i ω)) /
        (visitCount ep k ω z : ℝ) := by rfl

/-- At `k = 0`, `M.fvQValue` vanishes identically. -/
@[simp] lemma FiniteMDP.fvQValue_zero (ep : ℕ → Ω → EpisodePath X A) (ω : Ω)
    (z : StateAction X A) :
    M.fvQValue ep 0 ω z = 0 := by
  simp [FiniteMDP.fvQValue_def]

/-- `M.fvQValue` at step `k` depends only on episodes `0, …, k - 1`. -/
lemma FiniteMDP.fvQValue_congr {Ω₁ Ω₂ : Type*} {ep₁ : ℕ → Ω₁ → EpisodePath X A}
    {ep₂ : ℕ → Ω₂ → EpisodePath X A} {k : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂} (z : StateAction X A)
    (h : ∀ i < k, ep₁ i ω₁ = ep₂ i ω₂) :
    M.fvQValue ep₁ k ω₁ z = M.fvQValue ep₂ k ω₂ z := by
  rw [FiniteMDP.fvQValue_def, FiniteMDP.fvQValue_def, visitCount_congr z h]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h i (Finset.mem_range.1 hi)]

/-- Stationary Markov $\varepsilon$-greedy policy $\bar\pi^k = \pi^{\varepsilon_k}_{\bar Q^k}$
generated by the first-visit algorithm. -/
def FiniteMDP.fvPolicy (θ : ℝ) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) :
    SMPolicy X A :=
  epsGreedyPolicy (fvEps θ ep k ω) (M.fvQValue ep k ω)

/-- Definitional unfolding of `FiniteMDP.fvPolicy`. -/
lemma FiniteMDP.fvPolicy_def (θ : ℝ) (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) :
    M.fvPolicy θ ep k ω = epsGreedyPolicy (fvEps θ ep k ω) (M.fvQValue ep k ω) := by rfl

/-- At `k = 0`, `M.fvPolicy` is the uniform policy `epsGreedyPolicy (fun _ ↦ 1) (fun _ ↦ 0)`. -/
lemma FiniteMDP.fvPolicy_zero (θ : ℝ) (ep : ℕ → Ω → EpisodePath X A) (ω : Ω) :
    M.fvPolicy θ ep 0 ω = epsGreedyPolicy (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) := by
  rw [FiniteMDP.fvPolicy_def]
  congr 1
  · funext x; exact fvEps_zero θ ep ω x
  · funext z; exact M.fvQValue_zero ep ω z

/-- `M.fvPolicy` at step `k` depends only on episodes `0, …, k - 1`. -/
lemma FiniteMDP.fvPolicy_congr {Ω₁ Ω₂ : Type*} (θ : ℝ) {ep₁ : ℕ → Ω₁ → EpisodePath X A}
    {ep₂ : ℕ → Ω₂ → EpisodePath X A} {k : ℕ} {ω₁ : Ω₁} {ω₂ : Ω₂}
    (h : ∀ i < k, ep₁ i ω₁ = ep₂ i ω₂) :
    M.fvPolicy θ ep₁ k ω₁ = M.fvPolicy θ ep₂ k ω₂ := by
  rw [FiniteMDP.fvPolicy_def, FiniteMDP.fvPolicy_def]
  congr 1
  · funext x; exact fvEps_congr θ x h
  · funext z; exact M.fvQValue_congr z h

/-- Exact algebraic specialization of the empirical first-visit average into the general-algorithm
stochastic-approximation update with step size `fvStepSize`. -/
theorem FiniteMDP.fvQValue_succ_eq_generalAlgorithm (ep : ℕ → Ω → EpisodePath X A) (k : ℕ)
    (ω : Ω) (z : StateAction X A) :
    M.fvQValue ep (k + 1) ω z =
      (1 - fvStepSize ep k ω z * visitIndicator z (ep k ω)) * M.fvQValue ep k ω z +
        fvStepSize ep k ω z * visitIndicator z (ep k ω) * M.firstVisitReturn z (ep k ω) := by
  rw [FiniteMDP.fvQValue_def, FiniteMDP.fvQValue_def, fvStepSize_def,
    Finset.sum_range_succ, visitCount_succ_cast]
  by_cases hvis : firstVisitTime z (ep k ω) ≠ ⊤
  · rw [visitIndicator_of_ne_top hvis, one_mul, mul_one]
    set S : ℝ := ∑ i ∈ Finset.range k, visitIndicator z (ep i ω) * M.firstVisitReturn z (ep i ω)
    set N : ℕ := visitCount ep k ω z
    have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · have hS0 : S = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hzero : (if firstVisitTime z (ep i ω) ≠ ⊤ then (1 : ℕ) else 0) = 0 := by
          have hsum0 : ∑ j ∈ Finset.range k,
              (if firstVisitTime z (ep j ω) ≠ ⊤ then (1 : ℕ) else 0) = 0 := hN0
          exact (Finset.sum_eq_zero_iff.1 hsum0) i hi
        have htop : firstVisitTime z (ep i ω) = ⊤ := by
          by_contra hne
          simp [hne] at hzero
        rw [visitIndicator_of_eq_top htop, zero_mul]
      simp [hN0, hS0]
    · have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
      field_simp
      ring
  · have htop : firstVisitTime z (ep k ω) = ⊤ := not_not.1 hvis
    rw [visitIndicator_of_eq_top htop]
    simp

variable [∀ x, MeasurableSpace (A x)]

/-- `M.fvQValue ep k · z` is measurable with respect to `pastFiltration ep h k`. -/
theorem FiniteMDP.measurable_fvQValue_pastFiltration
    [∀ x, DiscreteMeasurableSpace (A x)] {m0 : MeasurableSpace Ω}
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (z : StateAction X A) :
    Measurable[pastFiltration ep h k] (fun ω ↦ M.fvQValue ep k ω z) :=
  M.measurable_qHat_pastFiltration_of_eq_const (q0 := fun _ ↦ 0)
    (fun ω ↦ funext fun z' ↦ M.fvQValue_zero ep ω z')
    (fun n z' ↦ measurable_fvStepSize_infoSigma ep h n z')
    (fun n ω z' ↦ M.fvQValue_succ_eq_generalAlgorithm ep n ω z') k z

/-- `M.fvPolicy θ ep k · x a` is measurable with respect to `pastFiltration ep h k`. -/
theorem FiniteMDP.measurable_fvPolicy_pastFiltration
    [∀ x, DiscreteMeasurableSpace (A x)] {m0 : MeasurableSpace Ω}
    (θ : ℝ) (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k))
    (k : ℕ) (x : X) (a : A x) :
    Measurable[pastFiltration ep h k] (fun ω ↦ M.fvPolicy θ ep k ω x a) := by
  have hfun : (fun ω ↦ M.fvPolicy θ ep k ω x a) =
      fun ω ↦ epsGreedyPolicy (fvEps θ ep k ω) (M.fvQValue ep k ω) x a := rfl
  rw [hfun]
  exact M.measurable_epsGreedyPolicy_qHat_pastFiltration (q0 := fun _ ↦ 0)
    (fun ω ↦ funext fun z' ↦ M.fvQValue_zero ep ω z')
    (fun n x' ↦ measurable_fvEps_pastFiltration θ ep h n x')
    (fun n z' ↦ measurable_fvStepSize_infoSigma ep h n z')
    (fun n ω z' ↦ M.fvQValue_succ_eq_generalAlgorithm ep n ω z') k x a

end FvQValueAndPolicy

end FirstVisitDefs

/-! ### Partial-sum reindexing and step-size series -/

section SeriesIdentities

private lemma sum_range_ite_count_apply {b : ℕ → Prop} [DecidablePred b] (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        (if b k then f (∑ i ∈ Finset.range (k + 1), if b i then 1 else 0) else 0) =
      ∑ m ∈ Finset.range (∑ i ∈ Finset.range n, if b i then 1 else 0), f (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    by_cases hbn : b n
    · simp only [hbn, ↓reduceIte, Finset.sum_range_succ]
    · simp [hbn]

/-- Exact partial-sum reindexing of inverse visit counts onto the harmonic partial sum. -/
theorem sum_range_inv_count_eq_harmonic {b : ℕ → Prop} [DecidablePred b] (n : ℕ) :
    ∑ k ∈ Finset.range n,
        (if b k then ((∑ i ∈ Finset.range (k + 1), if b i then 1 else 0 : ℕ) : ℝ)⁻¹ else 0) =
      ∑ m ∈ Finset.range (∑ i ∈ Finset.range n, if b i then 1 else 0), ((m : ℝ) + 1)⁻¹ := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    sum_range_ite_count_apply (b := b) (fun m ↦ (m : ℝ)⁻¹) n

/-- Exact partial-sum reindexing of squared inverse visit counts onto the inverse-square partial
sum. -/
theorem sum_range_inv_count_sq_eq {b : ℕ → Prop} [DecidablePred b] (n : ℕ) :
    ∑ k ∈ Finset.range n,
        (if b k then (((∑ i ∈ Finset.range (k + 1), if b i then 1 else 0 : ℕ) : ℝ)⁻¹) ^ 2
          else 0) =
      ∑ m ∈ Finset.range (∑ i ∈ Finset.range n, if b i then 1 else 0), (((m : ℝ) + 1)⁻¹) ^ 2 := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    sum_range_ite_count_apply (b := b) (fun m ↦ ((m : ℝ)⁻¹) ^ 2) n

private lemma not_summable_inv_nat_add_one :
    ¬ Summable (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) := by
  intro hsum
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    refine (summable_nat_add_iff 1).1 ?_
    refine hsum.congr fun m ↦ ?_
    simp [one_div]
  exact Real.not_summable_one_div_natCast h1

private lemma summable_inv_nat_add_one_sq :
    Summable (fun m : ℕ ↦ (((m : ℝ) + 1)⁻¹) ^ 2) := by
  have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  refine ((summable_nat_add_iff 1).2 hbase).congr fun m ↦ ?_
  rw [one_div, inv_pow]
  push_cast
  rfl

/-- Whenever a state-action pair `z` is visited infinitely often along `ep · ω`, the effective
step-size series $\sum_k \alpha_k(z)\mathbf{1}_{\{\tau^{k+1}_z < \infty\}}$ diverges. -/
theorem not_summable_fvStepSize_mul_visitIndicator {X : Type*} {A : X → Type*} {Ω : Type*}
    {ep : ℕ → Ω → EpisodePath X A} {ω : Ω} {z : StateAction X A}
    (hinf : Tendsto (fun k ↦ visitCount ep k ω z) atTop atTop) :
    ¬ Summable (fun k ↦ fvStepSize ep k ω z * visitIndicator z (ep k ω)) := by
  classical
  intro hsum
  have hnonneg : ∀ k, 0 ≤ fvStepSize ep k ω z * visitIndicator z (ep k ω) := fun k ↦
    mul_nonneg (fvStepSize_mem_Icc ep k ω z).1 (visitIndicator_mem_Icc z (ep k ω)).1
  have hle_harm : ∀ M : ℕ, ∑ m ∈ Finset.range M, ((m : ℝ) + 1)⁻¹ ≤
      ∑' k, fvStepSize ep k ω z * visitIndicator z (ep k ω) := fun M ↦ by
    obtain ⟨n, hn⟩ := (tendsto_atTop.1 hinf M).exists
    have hsub : ∑ m ∈ Finset.range M, ((m : ℝ) + 1)⁻¹ ≤
        ∑ m ∈ Finset.range (visitCount ep n ω z), ((m : ℝ) + 1)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ ↦ by positivity
    have hreidx : ∑ m ∈ Finset.range (visitCount ep n ω z), ((m : ℝ) + 1)⁻¹ =
        ∑ k ∈ Finset.range n, fvStepSize ep k ω z * visitIndicator z (ep k ω) := by
      rw [visitCount_def, ← sum_range_inv_count_eq_harmonic (b := fun i ↦ firstVisitTime z
        (ep i ω) ≠ ⊤) n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [fvStepSize_def, visitCount_def, visitIndicator_def]
      split_ifs <;> simp
    exact hsub.trans (hreidx.le.trans (hsum.sum_le_tsum (Finset.range n) fun k _ ↦ hnonneg k))
  exact not_summable_inv_nat_add_one
    (summable_of_sum_range_le (fun _ ↦ by positivity) hle_harm)

/-- The squared effective step-size series
$\sum_k (\alpha_k(z)\mathbf{1}_{\{\tau^{k+1}_z < \infty\}})^2$ always converges. -/
theorem summable_fvStepSize_mul_visitIndicator_sq {X : Type*} {A : X → Type*} {Ω : Type*}
    (ep : ℕ → Ω → EpisodePath X A) (ω : Ω) (z : StateAction X A) :
    Summable (fun k ↦ (fvStepSize ep k ω z * visitIndicator z (ep k ω)) ^ 2) := by
  classical
  refine summable_of_sum_range_le (c := ∑' m : ℕ, (((m : ℝ) + 1)⁻¹) ^ 2)
    (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  have hreidx : ∑ k ∈ Finset.range n, (fvStepSize ep k ω z * visitIndicator z (ep k ω)) ^ 2 =
      ∑ m ∈ Finset.range (visitCount ep n ω z), (((m : ℝ) + 1)⁻¹) ^ 2 := by
    rw [visitCount_def, ← sum_range_inv_count_sq_eq (b := fun i ↦ firstVisitTime z
      (ep i ω) ≠ ⊤) n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fvStepSize_def, visitCount_def, visitIndicator_def]
    split_ifs <;> simp
  rw [hreidx]
  exact summable_inv_nat_add_one_sq.sum_le_tsum (Finset.range (visitCount ep n ω z))
    fun _ _ ↦ sq_nonneg _

end SeriesIdentities

/-! ### Almost-sure infinite visits -/

section InfiniteVisitsHelpers

private def initCount {X : Type*} {A : X → Type*} {Ω : Type*}
    (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (z : StateAction X A) : ℕ := by
  classical
  exact ∑ i ∈ Finset.range k, if (ep i ω 0).1 = z then 1 else 0

private lemma initCount_le_visitCount {X : Type*} {A : X → Type*} {Ω : Type*}
    (ep : ℕ → Ω → EpisodePath X A) (k : ℕ) (ω : Ω) (z : StateAction X A) :
    initCount ep k ω z ≤ visitCount ep k ω z := by
  classical
  rw [initCount, visitCount_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h0 : (ep i ω 0).1 = z
  · have hne : firstVisitTime z (ep i ω) ≠ ⊤ := fun htop ↦
      (firstVisitTime_eq_top_iff z (ep i ω)).1 htop 0 h0
    simp [h0, hne]
  · simp [h0]

private lemma initCount_mono {X : Type*} {A : X → Type*} {Ω : Type*}
    (ep : ℕ → Ω → EpisodePath X A) (ω : Ω) (z : StateAction X A) :
    Monotone (fun k ↦ initCount ep k ω z) := fun _ _ hkl ↦ by
  classical
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hkl)

private lemma measurable_initCount_pastFiltration {X : Type*} {A : X → Type*}
    [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ) (z : StateAction X A) :
    Measurable[pastFiltration ep h k] (fun ω ↦ initCount ep k ω z) := by
  classical
  let : MeasurableSpace Ω := pastFiltration ep h k
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have h0 : Measurable (fun w : EpisodePath X A ↦ (w 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  refine Finset.measurable_sum (Finset.range k) fun i hi ↦ ?_
  have hep_i : Measurable (ep i) :=
    (comap_measurable (ep i)).mono
      (epFullSigma_le_pastFiltration_of_lt ep h (Finset.mem_range.1 hi)) le_rfl
  have hset : MeasurableSet {ω | (ep i ω 0).1 = z} :=
    (h0.comp hep_i) (MeasurableSet.of_discrete (s := {z}))
  exact Measurable.ite hset measurable_const measurable_const

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (k : ℕ) (hf : ∀ i < k, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.range k, f i ω) μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfun : (fun ω ↦ ∑ i ∈ Finset.range (k + 1), f i ω) =
        fun ω ↦ (∑ i ∈ Finset.range k, f i ω) + f k ω :=
      funext fun ω ↦ Finset.sum_range_succ (fun i ↦ f i ω) k
    rw [hfun]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf k (Nat.lt_succ_self k))

private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (k : ℕ) (hf : ∀ i < k, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ Finset.range k, f i ω) ∂μ = ∑ i ∈ Finset.range k, ∫ ω, f i ω ∂μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfun : (fun ω ↦ ∑ i ∈ Finset.range (k + 1), f i ω) =
        fun ω ↦ (∑ i ∈ Finset.range k, f i ω) + f k ω :=
      funext fun ω ↦ Finset.sum_range_succ (fun i ↦ f i ω) k
    rw [hfun, integral_add (integrable_sum_range k fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
      (hf k (Nat.lt_succ_self k)), ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi),
      Finset.sum_range_succ]

private lemma sum_range_ite_count_lt_eq_min {b : ℕ → Prop} [DecidablePred b] (B k : ℕ) :
    ∑ i ∈ Finset.range k,
        (if (∑ j ∈ Finset.range i, if b j then 1 else 0) < B then
          (if b i then (1 : ℕ) else 0) else 0) =
      min (∑ j ∈ Finset.range k, if b j then 1 else 0) B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    set s := ∑ j ∈ Finset.range k, if b j then 1 else 0
    by_cases hbk : b k
    · simp only [hbk, ↓reduceIte]
      split_ifs <;> omega
    · simp [hbk]

end InfiniteVisitsHelpers

section InfiniteVisits

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)]
  (M : FiniteMDP X A)

omit [∀ x, MeasurableSpace (A x)] in
private lemma FiniteMDP.initFromStatePMF_fvPolicy_lower_bound {Ω : Type*}
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (μ₀ : PMF X)
    (ep : ℕ → Ω → EpisodePath X A) (i : ℕ) (ω : Ω) (z : StateAction X A) :
    ((μ₀ z.1).toReal / (Fintype.card (A z.1) : ℝ) ^ 2) * ((i : ℝ) + 1)⁻¹ ≤
      (initFromStatePMF μ₀ (M.fvPolicy θ ep i ω) z).toReal := by
  rw [initFromStatePMF_apply, ENNReal.toReal_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card (A z.1) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A z.1)
  have hpol : fvEps θ ep i ω z.1 / (Fintype.card (A z.1) : ℝ) ≤
      (M.fvPolicy θ ep i ω z.1 z.2).toReal :=
    div_card_le_epsGreedyPolicy_toReal (fvEps_mem_Icc hθ.1.le ep i ω z.1) (M.fvQValue ep i ω) z.2
  have hN_nat : 1 + stateVisitCount ep i ω z.1 ≤ Fintype.card (A z.1) * (i + 1) := by
    have h1 : 1 ≤ Fintype.card (A z.1) := Fintype.card_pos (α := A z.1)
    have h2 : stateVisitCount ep i ω z.1 ≤ Fintype.card (A z.1) * i :=
      stateVisitCount_le ep i ω z.1
    linarith [Nat.mul_succ (Fintype.card (A z.1)) i]
  have hN_real : 1 + (stateVisitCount ep i ω z.1 : ℝ) ≤
      (Fintype.card (A z.1) : ℝ) * ((i : ℝ) + 1) := by
    exact_mod_cast hN_nat
  have h1_le : (1 : ℝ) ≤ 1 + (stateVisitCount ep i ω z.1 : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (stateVisitCount ep i ω z.1)]
  have hpow_le : (1 + (stateVisitCount ep i ω z.1 : ℝ)) ^ θ ≤
      (Fintype.card (A z.1) : ℝ) * ((i : ℝ) + 1) :=
    ((Real.rpow_le_rpow_of_exponent_le h1_le hθ.2).trans_eq (Real.rpow_one _)).trans hN_real
  have hpow_pos : 0 < (1 + (stateVisitCount ep i ω z.1 : ℝ)) ^ θ := by positivity
  have heps_lb : ((Fintype.card (A z.1) : ℝ) * ((i : ℝ) + 1))⁻¹ ≤ fvEps θ ep i ω z.1 := by
    rw [fvEps_eq_one_div, one_div]
    exact (inv_le_inv₀ (by positivity) hpow_pos).2 hpow_le
  have hdiv_lb : ((Fintype.card (A z.1) : ℝ) ^ 2)⁻¹ * ((i : ℝ) + 1)⁻¹ ≤
      fvEps θ ep i ω z.1 / (Fintype.card (A z.1) : ℝ) := by
    have hstep := div_le_div_of_nonneg_right heps_lb hcard_pos.le
    refine (le_of_eq ?_).trans hstep
    field_simp
  have hmul := mul_le_mul_of_nonneg_left (hdiv_lb.trans hpol) (ENNReal.toReal_nonneg (a := μ₀ z.1))
  refine (le_of_eq ?_).trans hmul
  ring

/-- Almost-sure divergence of every state-action visit count under Algorithm 2 when `θ ∈ (0, 1]`
and the initial state law `μ₀` is strictly positive on every state. -/
theorem FiniteMDP.ae_tendsto_visitCount_atTop
    [∀ x, DiscreteMeasurableSpace (A x)]
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) {μ₀ : PMF X} (hμ₀ : ∀ x, 0 < μ₀ x)
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    (hLaw : M.HasCondEpisodeLaw μ ep h
      (fun k ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ ep k ω)) (M.fvPolicy θ ep)) :
    ∀ᵐ ω ∂μ, ∀ z, Tendsto (fun k ↦ visitCount ep k ω z) atTop atTop := by
  have _ : Finite (StateAction X A) := inferInstance
  rw [ae_all_iff]
  intro z
  have hν_meas : ∀ i w, Measurable[pastFiltration ep h i]
      (fun ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ ep i ω) w) := fun i w ↦ by
    have hfun : (fun ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ ep i ω) w) =
        fun ω ↦ μ₀ w.1 * M.fvPolicy θ ep i ω w.1 w.2 :=
      funext fun ω ↦ initFromStatePMF_apply μ₀ (M.fvPolicy θ ep i ω) w
    rw [hfun]
    let : MeasurableSpace Ω := pastFiltration ep h i
    exact measurable_const.mul (M.measurable_fvPolicy_pastFiltration θ ep h i w.1 w.2)
  let I : ℕ → Ω → ℝ := fun i ↦ ({ω | (ep i ω 0).1 = z}).indicator (1 : Ω → ℝ)
  let p : ℕ → Ω → ℝ := fun i ω ↦ (initFromStatePMF μ₀ (M.fvPolicy θ ep i ω) z).toReal
  have _ : DiscreteMeasurableSpace (StateAction X A) := discreteMeasurableSpace_stateAction
  have h0_meas : Measurable (fun w : EpisodePath X A ↦ (w 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  have hI_meas : ∀ i, Measurable (I i) := fun i ↦
    measurable_const.indicator ((h0_meas.comp (h i)) (MeasurableSet.of_discrete (s := {z})))
  have hI_int : ∀ i, Integrable (I i) μ := fun i ↦
    Integrable.of_bound (hI_meas i).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      dsimp only [I]
      by_cases hω : (ep i ω 0).1 = z <;> simp [hω])
  have hp_meas : ∀ i, Measurable (p i) := fun i ↦
    (ENNReal.measurable_toReal.comp (hν_meas i z)).mono ((pastFiltration ep h).le i) le_rfl
  have hp_int : ∀ i, Integrable (p i) μ := fun i ↦
    Integrable.of_bound (hp_meas i).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      dsimp only [p]
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hle : initFromStatePMF μ₀ (M.fvPolicy θ ep i ω) z ≤ ENNReal.ofReal 1 := by
        rw [ENNReal.ofReal_one]
        exact PMF.coe_le_one (initFromStatePMF μ₀ (M.fvPolicy θ ep i ω)) z
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one hle)
  let c : ℝ := (μ₀ z.1).toReal / (Fintype.card (A z.1) : ℝ) ^ 2
  have hc_pos : 0 < c := by
    have hμ_pos : 0 < (μ₀ z.1).toReal :=
      ENNReal.toReal_pos (hμ₀ z.1).ne' (PMF.apply_ne_top μ₀ z.1)
    have hcard_pos : (0 : ℝ) < (Fintype.card (A z.1) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := A z.1)
    exact div_pos hμ_pos (sq_pos_of_pos hcard_pos)
  have hE_null : ∀ B : ℕ, μ {ω | ∀ i, initCount ep i ω z < B} = 0 := fun B ↦ by
    let Aset : ℕ → Set Ω := fun i ↦ {ω | initCount ep i ω z < B}
    have hA_past : ∀ i, MeasurableSet[pastFiltration ep h i] (Aset i) := fun i ↦
      measurable_initCount_pastFiltration ep h i z (MeasurableSet.of_discrete (s := {n | n < B}))
    have hA_m0 : ∀ i, MeasurableSet (Aset i) := fun i ↦ (pastFiltration ep h).le i _ (hA_past i)
    let E : Set Ω := {ω | ∀ i, initCount ep i ω z < B}
    have hE_eq : E = ⋂ i : ℕ, Aset i := by ext ω; simp [E, Aset]
    have hE_m0 : MeasurableSet E := hE_eq ▸ MeasurableSet.iInter hA_m0
    have hterm_eq : ∀ i, ∫ ω, (Aset i).indicator (p i) ω ∂μ =
        ∫ ω, (Aset i).indicator (I i) ω ∂μ := fun i ↦ by
      rw [integral_indicator (hA_m0 i), integral_indicator (hA_m0 i)]
      have hce := M.condExp_indicator_init_eq hLaw i (hν_meas i) z
      rw [← setIntegral_congr_ae (hA_m0 i) (hce.mono fun ω hω _ ↦ hω),
        setIntegral_condExp ((pastFiltration ep h).le i) (hI_int i) (hA_past i)]
    have hbound : ∀ k : ℕ,
        (c * ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹) * μ.real E ≤ (B : ℝ) := fun k ↦ by
      have hsum_eq : ∫ ω, (∑ i ∈ Finset.range k, (Aset i).indicator (p i) ω) ∂μ =
          ∫ ω, (∑ i ∈ Finset.range k, (Aset i).indicator (I i) ω) ∂μ := by
        rw [integral_sum_range k fun i _ ↦ (hp_int i).indicator (hA_m0 i),
          integral_sum_range k fun i _ ↦ (hI_int i).indicator (hA_m0 i)]
        exact Finset.sum_congr rfl fun i _ ↦ hterm_eq i
      have hrhs_le : ∫ ω, (∑ i ∈ Finset.range k, (Aset i).indicator (I i) ω) ∂μ ≤ (B : ℝ) := by
        classical
        have hpt : ∀ ω, ∑ i ∈ Finset.range k, (Aset i).indicator (I i) ω ≤ (B : ℝ) := fun ω ↦ by
          have hcast : ∑ i ∈ Finset.range k, (Aset i).indicator (I i) ω =
              ((∑ i ∈ Finset.range k,
                if initCount ep i ω z < B then
                  (if (ep i ω 0).1 = z then (1 : ℕ) else 0) else 0 : ℕ) : ℝ) := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hlt : initCount ep i ω z < B
            · have hmemA : ω ∈ Aset i := hlt
              rw [Set.indicator_of_mem hmemA]
              simp only [hlt, ↓reduceIte]
              dsimp only [I]
              by_cases h0 : (ep i ω 0).1 = z
              · have hmem0 : ω ∈ {ω' | (ep i ω' 0).1 = z} := h0
                rw [Set.indicator_of_mem hmem0, Pi.one_apply]
                simp only [h0, ↓reduceIte, Nat.cast_one]
              · have hmem0 : ω ∉ {ω' | (ep i ω' 0).1 = z} := h0
                rw [Set.indicator_of_notMem hmem0]
                simp only [h0, ↓reduceIte, Nat.cast_zero]
            · have hmemA : ω ∉ Aset i := hlt
              rw [Set.indicator_of_notMem hmemA]
              simp only [hlt, ↓reduceIte, Nat.cast_zero]
          have hmin : (∑ i ∈ Finset.range k,
              if initCount ep i ω z < B then
                (if (ep i ω 0).1 = z then (1 : ℕ) else 0) else 0) =
              min (initCount ep k ω z) B := by
            simp only [initCount]
            convert sum_range_ite_count_lt_eq_min (b := fun j ↦ (ep j ω 0).1 = z) B k using 2
            congr!
          rw [hcast, hmin]
          exact_mod_cast Nat.min_le_right _ B
        calc ∫ ω, (∑ i ∈ Finset.range k, (Aset i).indicator (I i) ω) ∂μ
            ≤ ∫ _ω, (B : ℝ) ∂μ :=
              integral_mono (integrable_sum_range k fun i _ ↦ (hI_int i).indicator (hA_m0 i))
                (integrable_const (B : ℝ)) hpt
          _ = (B : ℝ) := by simp
      have hlhs_ge : (c * ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹) * μ.real E ≤
          ∫ ω, (∑ i ∈ Finset.range k, (Aset i).indicator (p i) ω) ∂μ := by
        have hp_sum_int : Integrable (fun ω ↦ ∑ i ∈ Finset.range k, (Aset i).indicator (p i) ω) μ :=
          integrable_sum_range k fun i _ ↦ (hp_int i).indicator (hA_m0 i)
        have hnonneg : ∀ ω, 0 ≤ ∑ i ∈ Finset.range k, (Aset i).indicator (p i) ω := fun ω ↦
          Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) ω
        have honE : ∀ ω ∈ E, c * ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹ ≤
            ∑ i ∈ Finset.range k, (Aset i).indicator (p i) ω := fun ω hω ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Set.indicator_of_mem (hω i)]
          exact M.initFromStatePMF_fvPolicy_lower_bound hθ μ₀ ep i ω z
        calc (c * ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹) * μ.real E
            = ∫ _ω in E, (c * ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in E, (∑ i ∈ Finset.range k, (Aset i).indicator (p i) ω) ∂μ :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top μ E)) hp_sum_int.integrableOn
                hE_m0 honE
          _ ≤ ∫ ω, (∑ i ∈ Finset.range k, (Aset i).indicator (p i) ω) ∂μ :=
              setIntegral_le_integral hp_sum_int (ae_of_all _ hnonneg)
      exact hlhs_ge.trans (hsum_eq.le.trans hrhs_le)
    have hreal_zero : μ.real E = 0 := by
      by_contra hne
      have hE_pos : 0 < μ.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      have hcE_pos : 0 < c * μ.real E := mul_pos hc_pos hE_pos
      have hharm : ∀ k : ℕ, ∑ i ∈ Finset.range k, ((i : ℝ) + 1)⁻¹ ≤ (B : ℝ) / (c * μ.real E) := by
        intro k
        rw [le_div_iff₀ hcE_pos]
        linarith [hbound k]
      exact not_summable_inv_nat_add_one
        (summable_of_sum_range_le (fun _ ↦ by positivity) hharm)
    exact (measureReal_eq_zero_iff (measure_ne_top μ E)).1 hreal_zero
  have hunion_null : μ (⋃ B : ℕ, {ω | ∀ i, initCount ep i ω z < B}) = 0 :=
    measure_iUnion_null hE_null
  have hae : ∀ᵐ ω ∂μ, ω ∉ ⋃ B : ℕ, {ω | ∀ i, initCount ep i ω z < B} :=
    compl_mem_ae_iff.2 (by simpa using hunion_null)
  refine hae.mono fun ω hω ↦ tendsto_atTop_atTop.2 fun B ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_forall, not_lt] at hω
  obtain ⟨k, hk⟩ := hω B
  refine ⟨k, fun n hkn ↦ ?_⟩
  exact (hk.trans (initCount_mono ep ω z hkn)).trans (initCount_le_visitCount ep n ω z)

end InfiniteVisits

/-! ### Theorem 5 and canonical Ionescu–Tulcea realization -/

section FirstVisitPrefixHelpers

private def fvDefaultEpisode (X : Type*) (A : X → Type*) [Nonempty X] [∀ x, Nonempty (A x)] :
    EpisodePath X A :=
  let x₀ : X := Classical.arbitrary X
  fun _ ↦ (⟨x₀, Classical.arbitrary (A x₀)⟩, (0 : ℝ))

private def fvExtendPrefix {X : Type*} {A : X → Type*} [Nonempty X] [∀ x, Nonempty (A x)]
    (n : ℕ) (u : (i : Finset.Iic n) → EpisodePath X A) :
    ℕ → EpisodePath X A :=
  fun i ↦ if hi : i ≤ n then u ⟨i, Finset.mem_Iic.2 hi⟩ else fvDefaultEpisode X A

private lemma measurable_fvExtendPrefix {X : Type*} {A : X → Type*}
    [Nonempty X] [∀ x, Nonempty (A x)] [∀ x, MeasurableSpace (A x)] (n : ℕ) :
    Measurable (fvExtendPrefix (X := X) (A := A) n) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  dsimp only [fvExtendPrefix]
  by_cases hi : i ≤ n
  · simp only [hi, ↓reduceDIte]
    exact measurable_pi_apply (⟨i, Finset.mem_Iic.2 hi⟩ : Finset.Iic n)
  · simp only [hi, ↓reduceDIte]
    exact measurable_const

end FirstVisitPrefixHelpers

section FirstVisitConvergence

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
  (M : FiniteMDP X A)

/-- Almost-sure convergence of the empirical first-visit Q-values `M.fvQValue` to `M.optQValue`
when `M.γ < 1 / 2`, `θ ∈ (0, 1]`, and `μ₀` is strictly positive on every state. -/
theorem FiniteMDP.ae_tendsto_fvQValue_of_firstVisit
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hγ : M.γ < 1 / 2) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) {μ₀ : PMF X} (hμ₀ : ∀ x, 0 < μ₀ x)
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    (hLaw : M.HasCondEpisodeLaw μ ep h
      (fun k ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ ep k ω)) (M.fvPolicy θ ep)) :
    ∀ᵐ ω ∂μ, ∀ z, Tendsto (fun k ↦ M.fvQValue ep k ω z) atTop (𝓝 (M.optQValue z)) := by
  have hinf := M.ae_tendsto_visitCount_atTop hθ hμ₀ hLaw
  have hν_meas : ∀ k z, Measurable[pastFiltration ep h k]
      (fun ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ ep k ω) z) := fun k z ↦ by
    have hfun : (fun ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ ep k ω) z) =
        fun ω ↦ μ₀ z.1 * M.fvPolicy θ ep k ω z.1 z.2 :=
      funext fun ω ↦ initFromStatePMF_apply μ₀ (M.fvPolicy θ ep k ω) z
    rw [hfun]
    let : MeasurableSpace Ω := pastFiltration ep h k
    exact measurable_const.mul (M.measurable_fvPolicy_pastFiltration θ ep h k z.1 z.2)
  have hε_lim : ∀ᵐ ω ∂μ, ∀ x, Tendsto (fun k ↦ fvEps θ ep k ω x) atTop (𝓝 0) :=
    hinf.mono fun ω hω x ↦ by
      obtain ⟨a⟩ := ‹∀ x, Nonempty (A x)› x
      have hstate : Tendsto (fun k ↦ stateVisitCount ep k ω x) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ visitCount_le_stateVisitCount ep k ω x a) (hω ⟨x, a⟩)
      exact tendsto_fvEps_zero_of_tendsto_stateVisitCount hθ.1 hstate
  have hα_div : ∀ᵐ ω ∂μ, ∀ z,
      ¬ Summable (fun k ↦ fvStepSize ep k ω z * visitIndicator z (ep k ω)) :=
    hinf.mono fun ω hω z ↦ not_summable_fvStepSize_mul_visitIndicator (hω z)
  have hα_sq : ∀ᵐ ω ∂μ, ∀ z,
      Summable (fun k ↦ (fvStepSize ep k ω z * visitIndicator z (ep k ω)) ^ 2) :=
    ae_of_all _ fun ω z ↦ summable_fvStepSize_mul_visitIndicator_sq ep ω z
  exact M.ae_tendsto_qHat_of_generalAlgorithm hγ (q0 := fun _ ↦ 0)
    (fun ω ↦ funext fun z ↦ M.fvQValue_zero ep ω z)
    (fun k x ↦ measurable_fvEps_pastFiltration θ ep h k x)
    (fun k ω x ↦ fvEps_mem_Icc hθ.1.le ep k ω x)
    hν_meas
    (fun k z ↦ measurable_fvStepSize_infoSigma ep h k z)
    (fun k ω z ↦ fvStepSize_mem_Icc ep k ω z)
    hLaw
    (fun k ω z ↦ M.fvQValue_succ_eq_generalAlgorithm ep k ω z)
    hε_lim hα_div hα_sq

/-- Almost-sure convergence of the first-visit policy value functions
`M.valueSM (M.fvPolicy θ ep k)` to the optimal value function `M.optValue` when `M.γ < 1 / 2`,
`θ ∈ (0, 1]`, and `μ₀` is strictly positive on every state. -/
theorem FiniteMDP.ae_tendsto_valueSM_of_firstVisit
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hγ : M.γ < 1 / 2) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) {μ₀ : PMF X} (hμ₀ : ∀ x, 0 < μ₀ x)
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    (hLaw : M.HasCondEpisodeLaw μ ep h
      (fun k ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ ep k ω)) (M.fvPolicy θ ep)) :
    ∀ᵐ ω ∂μ, ∀ x,
      Tendsto (fun k ↦ M.valueSM (M.fvPolicy θ ep k ω) x) atTop (𝓝 (M.optValue x)) := by
  have hinf := M.ae_tendsto_visitCount_atTop hθ hμ₀ hLaw
  have hν_meas : ∀ k z, Measurable[pastFiltration ep h k]
      (fun ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ ep k ω) z) := fun k z ↦ by
    have hfun : (fun ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ ep k ω) z) =
        fun ω ↦ μ₀ z.1 * M.fvPolicy θ ep k ω z.1 z.2 :=
      funext fun ω ↦ initFromStatePMF_apply μ₀ (M.fvPolicy θ ep k ω) z
    rw [hfun]
    let : MeasurableSpace Ω := pastFiltration ep h k
    exact measurable_const.mul (M.measurable_fvPolicy_pastFiltration θ ep h k z.1 z.2)
  have hε_lim : ∀ᵐ ω ∂μ, ∀ x, Tendsto (fun k ↦ fvEps θ ep k ω x) atTop (𝓝 0) :=
    hinf.mono fun ω hω x ↦ by
      obtain ⟨a⟩ := ‹∀ x, Nonempty (A x)› x
      have hstate : Tendsto (fun k ↦ stateVisitCount ep k ω x) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ visitCount_le_stateVisitCount ep k ω x a) (hω ⟨x, a⟩)
      exact tendsto_fvEps_zero_of_tendsto_stateVisitCount hθ.1 hstate
  have hα_div : ∀ᵐ ω ∂μ, ∀ z,
      ¬ Summable (fun k ↦ fvStepSize ep k ω z * visitIndicator z (ep k ω)) :=
    hinf.mono fun ω hω z ↦ not_summable_fvStepSize_mul_visitIndicator (hω z)
  have hα_sq : ∀ᵐ ω ∂μ, ∀ z,
      Summable (fun k ↦ (fvStepSize ep k ω z * visitIndicator z (ep k ω)) ^ 2) :=
    ae_of_all _ fun ω z ↦ summable_fvStepSize_mul_visitIndicator_sq ep ω z
  exact M.ae_tendsto_valueSM_of_generalAlgorithm hγ (q0 := fun _ ↦ 0)
    (fun ω ↦ funext fun z ↦ M.fvQValue_zero ep ω z)
    (fun k x ↦ measurable_fvEps_pastFiltration θ ep h k x)
    (fun k ω x ↦ fvEps_mem_Icc hθ.1.le ep k ω x)
    hν_meas
    (fun k z ↦ measurable_fvStepSize_infoSigma ep h k z)
    (fun k ω z ↦ fvStepSize_mem_Icc ep k ω z)
    hLaw
    (fun k ω z ↦ M.fvQValue_succ_eq_generalAlgorithm ep k ω z)
    hε_lim hα_div hα_sq

/-! ### Canonical Ionescu–Tulcea realization of Algorithm 2 -/

private def fvPolicy₀ : SMPolicy X A :=
  epsGreedyPolicy (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)

private def FiniteMDP.fvPolicyStep (θ : ℝ) (n : ℕ)
    (u : (i : Finset.Iic n) → EpisodePath X A) : SMPolicy X A :=
  M.fvPolicy θ (fun i ω ↦ ω i) (n + 1) (fvExtendPrefix n u)

private lemma FiniteMDP.measurable_fvPolicyStep (θ : ℝ) (n : ℕ) (x : X) (a : A x) :
    Measurable (fun u : (i : Finset.Iic n) → EpisodePath X A ↦ M.fvPolicyStep θ n u x a) :=
  ((M.measurable_fvPolicy_pastFiltration θ (fun i (ω : ℕ → EpisodePath X A) ↦ ω i)
    (fun i ↦ measurable_pi_apply i) (n + 1) x a).mono
    ((pastFiltration (fun i (ω : ℕ → EpisodePath X A) ↦ ω i)
      (fun i ↦ measurable_pi_apply i)).le (n + 1)) le_rfl).comp
    (measurable_fvExtendPrefix n)

private def FiniteMDP.fvInitStep (θ : ℝ) (μ₀ : PMF X) (n : ℕ)
    (u : (i : Finset.Iic n) → EpisodePath X A) : PMF (StateAction X A) :=
  initFromStatePMF μ₀ (M.fvPolicyStep θ n u)

private lemma FiniteMDP.measurable_fvInitStep (θ : ℝ) (μ₀ : PMF X) (n : ℕ)
    (z : StateAction X A) :
    Measurable (fun u : (i : Finset.Iic n) → EpisodePath X A ↦ M.fvInitStep θ μ₀ n u z) := by
  have hfun : (fun u : (i : Finset.Iic n) → EpisodePath X A ↦ M.fvInitStep θ μ₀ n u z) =
      fun u ↦ μ₀ z.1 * M.fvPolicyStep θ n u z.1 z.2 :=
    funext fun u ↦ initFromStatePMF_apply μ₀ (M.fvPolicyStep θ n u) z
  rw [hfun]
  exact measurable_const.mul (M.measurable_fvPolicyStep θ n z.1 z.2)

omit [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] in
private lemma FiniteMDP.multiEpisodePolicy_fvPolicyStep (θ : ℝ) :
    multiEpisodePolicy (fvPolicy₀ (X := X) (A := A)) (M.fvPolicyStep θ) =
      M.fvPolicy θ (fun i ω ↦ ω i) := by
  funext k ω
  cases k with
  | zero =>
    rw [multiEpisodePolicy_zero, M.fvPolicy_zero]
    rfl
  | succ n =>
    rw [multiEpisodePolicy_succ]
    refine M.fvPolicy_congr θ fun i hi ↦ ?_
    have hle : i ≤ n := Nat.lt_succ_iff.1 hi
    simp [fvExtendPrefix, hle, frestrictLe]

omit [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)] in
private lemma FiniteMDP.multiEpisodeInit_fvInitStep (θ : ℝ) (μ₀ : PMF X) :
    multiEpisodeInit (initFromStatePMF μ₀ fvPolicy₀) (M.fvInitStep θ μ₀) =
      fun k ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ (fun i ω ↦ ω i) k ω) := by
  funext k ω
  have hpol := congrFun (congrFun (M.multiEpisodePolicy_fvPolicyStep θ) k) ω
  cases k with
  | zero =>
    rw [multiEpisodeInit_zero, M.fvPolicy_zero]
    rfl
  | succ n =>
    rw [multiEpisodeInit_succ, FiniteMDP.fvInitStep]
    rw [multiEpisodePolicy_succ] at hpol
    rw [hpol]

/-- Canonical Ionescu–Tulcea multi-episode probability measure on `ℕ → EpisodePath X A` realizing
the first-visit algorithm with exponent `θ` and initial state distribution `μ₀`. -/
def FiniteMDP.firstVisitLaw (θ : ℝ) (μ₀ : PMF X) : Measure (ℕ → EpisodePath X A) :=
  M.multiEpisodeLaw (initFromStatePMF μ₀ fvPolicy₀) fvPolicy₀
    (M.fvInitStep θ μ₀) (M.fvPolicyStep θ)
    (M.measurable_fvInitStep θ μ₀) (M.measurable_fvPolicyStep θ)

/-- `M.firstVisitLaw θ μ₀` is a probability measure. -/
theorem FiniteMDP.isProbabilityMeasure_firstVisitLaw (θ : ℝ) (μ₀ : PMF X) :
    IsProbabilityMeasure (M.firstVisitLaw θ μ₀) :=
  M.isProbabilityMeasure_multiEpisodeLaw _ _ _ _ _ _

/-- The canonical first-visit law satisfies `FiniteMDP.HasCondEpisodeLaw` with initial distribution
`initFromStatePMF μ₀ (M.fvPolicy θ (fun i ω ↦ ω i) k ω)` and policy
`M.fvPolicy θ (fun i ω ↦ ω i)`. -/
theorem FiniteMDP.hasCondEpisodeLaw_firstVisitLaw (θ : ℝ) (μ₀ : PMF X) :
    M.HasCondEpisodeLaw (M.firstVisitLaw θ μ₀)
      (fun k ω ↦ ω k) (fun k ↦ measurable_pi_apply k)
      (fun k ω ↦ initFromStatePMF μ₀ (M.fvPolicy θ (fun i ω ↦ ω i) k ω))
      (M.fvPolicy θ (fun i ω ↦ ω i)) := by
  rw [← M.multiEpisodeInit_fvInitStep θ μ₀, ← M.multiEpisodePolicy_fvPolicyStep θ]
  exact M.hasCondEpisodeLaw_multiEpisodeLaw _ _ _ _ _ _

/-- Almost-sure convergence of `M.fvQValue` to `M.optQValue` directly under the canonical
Ionescu–Tulcea law `M.firstVisitLaw θ μ₀`. -/
theorem FiniteMDP.ae_tendsto_fvQValue_firstVisitLaw
    (hγ : M.γ < 1 / 2) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) {μ₀ : PMF X} (hμ₀ : ∀ x, 0 < μ₀ x) :
    ∀ᵐ ω ∂(M.firstVisitLaw θ μ₀), ∀ z,
      Tendsto (fun k ↦ M.fvQValue (fun i ω ↦ ω i) k ω z) atTop (𝓝 (M.optQValue z)) := by
  have _ : IsProbabilityMeasure (M.firstVisitLaw θ μ₀) := M.isProbabilityMeasure_firstVisitLaw θ μ₀
  exact M.ae_tendsto_fvQValue_of_firstVisit hγ hθ hμ₀ (M.hasCondEpisodeLaw_firstVisitLaw θ μ₀)

/-- Almost-sure convergence of the first-visit policy value functions to `M.optValue` directly
under the canonical Ionescu–Tulcea law `M.firstVisitLaw θ μ₀`. -/
theorem FiniteMDP.ae_tendsto_valueSM_firstVisitLaw
    (hγ : M.γ < 1 / 2) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) {μ₀ : PMF X} (hμ₀ : ∀ x, 0 < μ₀ x) :
    ∀ᵐ ω ∂(M.firstVisitLaw θ μ₀), ∀ x,
      Tendsto (fun k ↦ M.valueSM (M.fvPolicy θ (fun i ω ↦ ω i) k ω) x)
        atTop (𝓝 (M.optValue x)) := by
  have _ : IsProbabilityMeasure (M.firstVisitLaw θ μ₀) := M.isProbabilityMeasure_firstVisitLaw θ μ₀
  exact M.ae_tendsto_valueSM_of_firstVisit hγ hθ hμ₀ (M.hasCondEpisodeLaw_firstVisitLaw θ μ₀)

end FirstVisitConvergence

end Papers.arxiv_2501_08800
