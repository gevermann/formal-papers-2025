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

public import PaperLib.Probability.StochasticApproximation.AsynchronousContractionExt
public import Papers.arxiv_2501_08800.Contraction
public import Papers.arxiv_2501_08800.EpisodeFiltration

import Mathlib.Analysis.PSeries
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# General Algorithm (Algorithm 1) and Convergence Theorem (Theorem 3)

This module formalizes Subsection 2.3 (`\label{gca}`, Algorithm 1, Theorem 3 `\label{mrg}`,
condition `\eqref{cqdev}`) and Section 5 (`\label{convgen}`, Proof of Theorem 3) of Sylvain
Delattre and Nicolas Fournier, *Markov Decision Processes: On the Convergence of the Monte-Carlo
First-Visit Algorithm* (`arXiv:2501.08800`):

1. **Visit indicator, Algorithm 1 recursion, and adaptedness**: the finite-visit indicator
   `visitIndicator` ($\mathbf{1}_{\{\tau_z < \infty\}}$), its measurability with respect to
   `infoSigma` ($\mathcal{I}^k_z$), inductive `pastFiltration`-measurability of the iterates
   $\hat Q^k$ and $\varepsilon$-greedy policies $\hat\pi^k = \pi^{\varepsilon_k}_{\hat Q^k}$, and
   the algebraic rewriting of the Algorithm 1 update (`\eqref{gg3}`) into the asynchronous
   stochastic-approximation recursion driven by `FiniteMDP.evalGreedyAsyncOp` and
   `FiniteMDP.firstVisitNoise`.
2. **Theorem 3**: almost-sure convergence of the Q-value iterates
   `FiniteMDP.ae_tendsto_qHat_of_generalAlgorithm` (Section 5, Step 2, via
   `ProbabilityTheory.ae_tendsto_of_isOneSidedAsyncContraction_crossFiltration`, Lemma 9, and the
   strong Markov conditional-expectation identities of `EpisodeFiltration`) and almost-sure
   convergence of the policy value functions `FiniteMDP.ae_tendsto_valueSM_of_generalAlgorithm`
   (combining Step 2 with Step 1 from `Contraction`).
3. **Non-vacuity witness**: `exists_generalAlgorithm_witness` realizes all hypotheses and
   conclusions of Theorem 3 on a nontrivial `FiniteMDP Unit (fun _ ↦ Bool)` with discount factor
   $\gamma = 1/4 < 1/2$ and distinct optimal Q-values under the canonical Ionescu–Tulcea law
   `FiniteMDP.multiEpisodeLaw`.

## Main declarations

* `Papers.arxiv_2501_08800.visitIndicator`,
  `Papers.arxiv_2501_08800.measurable_visitIndicator_infoSigma`,
  `Papers.arxiv_2501_08800.stronglyMeasurable_mul_visitIndicator_infoSigma`.
* `Papers.arxiv_2501_08800.FiniteMDP.generalAlgorithm_step_eq_asyncContraction`,
  `Papers.arxiv_2501_08800.FiniteMDP.measurable_qHat_pastFiltration`,
  `Papers.arxiv_2501_08800.FiniteMDP.measurable_epsGreedyPolicy_qHat_pastFiltration`.
* `Papers.arxiv_2501_08800.FiniteMDP.ae_tendsto_qHat_of_generalAlgorithm`,
  `Papers.arxiv_2501_08800.FiniteMDP.ae_tendsto_valueSM_of_generalAlgorithm`.
* `Papers.arxiv_2501_08800.exists_generalAlgorithm_witness`.

## Source correspondence

* Subsection 2.3 (`\label{gca}`, Algorithm 1, `\eqref{gg1}`–`\eqref{gg3}`, Theorem 3 `\label{mrg}`,
  condition `\eqref{cqdev}`) in `3revision.tex` (lines 369–448).
* Section 5 (`\label{convgen}`, Proof of Theorem 3) in `3revision.tex` (lines 1043–1174).

## Formalization Notes

None (the intermediate Step 1 identity mismatch in `3revision.tex`, lines 1064–1066, is already
recorded and witnessed in `Papers/arxiv_2501_08800/Contraction.lean`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_08800

/-! ### Visit indicator and measurability -/

section VisitIndicator

variable {X : Type*} {A : X → Type*}

/-- Real-valued finite-visit indicator $\mathbf{1}_{\{\tau_z(w) < \infty\}}$ along an episode path
`w`. -/
def visitIndicator (z : StateAction X A) (w : EpisodePath X A) : ℝ :=
  if firstVisitTime z w ≠ ⊤ then 1 else 0

/-- Definitional unfolding of `visitIndicator`. -/
lemma visitIndicator_def (z : StateAction X A) (w : EpisodePath X A) :
    visitIndicator z w = if firstVisitTime z w ≠ ⊤ then 1 else 0 := by rfl

/-- When `z` is visited at some finite time along `w`, `visitIndicator z w = 1`. -/
@[simp] lemma visitIndicator_of_ne_top {z : StateAction X A} {w : EpisodePath X A}
    (h : firstVisitTime z w ≠ ⊤) :
    visitIndicator z w = 1 := by
  rw [visitIndicator_def, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]

/-- When `z` is never visited along `w`, `visitIndicator z w = 0`. -/
@[simp] lemma visitIndicator_of_eq_top {z : StateAction X A} {w : EpisodePath X A}
    (h : firstVisitTime z w = ⊤) :
    visitIndicator z w = 0 := by
  rw [visitIndicator_def, ite_eq_right_iff.mpr fun hc ↦ (hc h).elim]

/-- `visitIndicator z w` takes values in `[0, 1]`. -/
lemma visitIndicator_mem_Icc (z : StateAction X A) (w : EpisodePath X A) :
    visitIndicator z w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [visitIndicator_def]
  split_ifs <;> exact ⟨by norm_num, by norm_num⟩

/-- Idempotence of `visitIndicator`: `(visitIndicator z w) ^ 2 = visitIndicator z w`. -/
@[simp] lemma visitIndicator_sq (z : StateAction X A) (w : EpisodePath X A) :
    (visitIndicator z w) ^ 2 = visitIndicator z w := by
  rw [visitIndicator_def]
  split_ifs <;> norm_num

/-- Multiplicative idempotence of `visitIndicator`. -/
@[simp] lemma visitIndicator_mul_self (z : StateAction X A) (w : EpisodePath X A) :
    visitIndicator z w * visitIndicator z w = visitIndicator z w := by
  rw [← sq, visitIndicator_sq]

/-- If episode `w` starts at `(w 0).1 = z`, then `visitIndicator z w = 1`. -/
lemma visitIndicator_eq_one_of_eval_zero {z : StateAction X A} {w : EpisodePath X A}
    (h : (w 0).1 = z) :
    visitIndicator z w = 1 := by
  refine visitIndicator_of_ne_top ?_
  intro htop
  exact (firstVisitTime_eq_top_iff z w).1 htop 0 h

/-- Multiplying a step size in `[0, 1]` by `visitIndicator z w` stays in `[0, 1]`. -/
lemma mul_visitIndicator_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (z : StateAction X A) (w : EpisodePath X A) :
    a * visitIndicator z w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [visitIndicator_def]
  split_ifs
  · simpa only [mul_one] using ha
  · simp

/-- Squaring a scaled visit indicator simplifies using idempotence of `visitIndicator`. -/
lemma mul_visitIndicator_sq (a : ℝ) (z : StateAction X A) (w : EpisodePath X A) :
    (a * visitIndicator z w) ^ 2 = a ^ 2 * visitIndicator z w := by
  rw [mul_pow, visitIndicator_sq]

variable [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]

/-- `visitIndicator z` is measurable on `EpisodePath X A`. -/
lemma measurable_visitIndicator (z : StateAction X A) :
    Measurable (visitIndicator z) := by
  have hdef : visitIndicator z = fun w ↦ if firstVisitTime z w ≠ ⊤ then (1 : ℝ) else 0 := rfl
  rw [hdef]
  exact Measurable.ite (measurableSet_firstVisitTime_ne_top z) measurable_const measurable_const

/-- The finite-visit indicator of episode `k` at `z` is `infoSigma ep h k z`-measurable. -/
lemma measurable_visitIndicator_infoSigma {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ)
    (z : StateAction X A) :
    Measurable[infoSigma ep h k z] (fun ω ↦ visitIndicator z (ep k ω)) := by
  let : MeasurableSpace Ω := infoSigma ep h k z
  exact Measurable.ite (measurableSet_firstVisitTime_ne_top_infoSigma ep h k z)
    measurable_const measurable_const

/-- Strong `infoSigma ep h k z`-measurability of `ω ↦ visitIndicator z (ep k ω)`. -/
lemma stronglyMeasurable_visitIndicator_infoSigma {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ)
    (z : StateAction X A) :
    StronglyMeasurable[infoSigma ep h k z] (fun ω ↦ visitIndicator z (ep k ω)) :=
  (measurable_visitIndicator_infoSigma ep h k z).stronglyMeasurable

/-- The finite-visit indicator of episode `k` at `z` is `pastFiltration ep h (k + 1)`-measurable.
-/
lemma measurable_visitIndicator_pastFiltration_succ {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k)) (k : ℕ)
    (z : StateAction X A) :
    Measurable[pastFiltration ep h (k + 1)] (fun ω ↦ visitIndicator z (ep k ω)) :=
  (measurable_visitIndicator_infoSigma ep h k z).mono
    (infoSigma_le_pastFiltration_succ ep h k z) le_rfl

/-- Strong `infoSigma ep h k z`-measurability of the effective step size
`α k ω z * visitIndicator z (ep k ω)`. -/
lemma stronglyMeasurable_mul_visitIndicator_infoSigma {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ep : ℕ → Ω → EpisodePath X A) (h : ∀ k, Measurable (ep k))
    {α : ℕ → Ω → StateAction X A → ℝ} {k : ℕ} {z : StateAction X A}
    (hα : Measurable[infoSigma ep h k z] (fun ω ↦ α k ω z)) :
    StronglyMeasurable[infoSigma ep h k z]
      (fun ω ↦ α k ω z * visitIndicator z (ep k ω)) :=
  (hα.mul (measurable_visitIndicator_infoSigma ep h k z)).stronglyMeasurable

end VisitIndicator

/-! ### Algorithm 1 recursion, adaptedness, and convergence -/

section GeneralAlgorithm

variable {X : Type*} {A : X → Type*}
  [Fintype X] [Nonempty X] [∀ x, Fintype (A x)] [∀ x, Nonempty (A x)]
  [∀ x, MeasurableSpace (A x)] [∀ x, DiscreteMeasurableSpace (A x)]
  (M : FiniteMDP X A)

/-- Algebraic rewriting of the general-algorithm update into the asynchronous
stochastic-approximation recursion driven by `M.evalGreedyAsyncOp` and `M.firstVisitNoise`. -/
lemma FiniteMDP.generalAlgorithm_step_eq_asyncContraction {Ω : Type*}
    (ep : ℕ → Ω → EpisodePath X A)
    (qHat : ℕ → Ω → StateAction X A → ℝ)
    (ε : ℕ → Ω → X → ℝ) (α : ℕ → Ω → StateAction X A → ℝ)
    (k : ℕ) (ω : Ω) (z : StateAction X A) :
    (1 - α k ω z * visitIndicator z (ep k ω)) * qHat k ω z +
        α k ω z * visitIndicator z (ep k ω) * M.firstVisitReturn z (ep k ω) =
      qHat k ω z + (α k ω z * visitIndicator z (ep k ω)) *
        (M.evalGreedyAsyncOp (fun w ↦ ε k ω w.1) (qHat k ω) z - qHat k ω z +
          M.firstVisitNoise ep (fun n ω' ↦ epsGreedyPolicy (ε n ω') (qHat n ω')) k z ω) := by
  by_cases hvis : firstVisitTime z (ep k ω) ≠ ⊤
  · rw [visitIndicator_of_ne_top hvis, FiniteMDP.firstVisitNoise_def,
      ite_eq_left_iff.mpr fun hc ↦ (hc hvis).elim,
      FiniteMDP.evalGreedyAsyncOp_comp_fst, FiniteMDP.evalGreedyOp_apply]
    ring
  · rw [visitIndicator_of_eq_top (not_not.1 hvis)]
    ring

/-- Inductive `pastFiltration`-measurability of the Q-value iterates `qHat` under the
general-algorithm update recursion. -/
theorem FiniteMDP.measurable_qHat_pastFiltration {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    {qHat : ℕ → Ω → StateAction X A → ℝ} {α : ℕ → Ω → StateAction X A → ℝ}
    (hq0 : ∀ z, Measurable[pastFiltration ep h 0] (fun ω ↦ qHat 0 ω z))
    (hα_meas : ∀ k z, Measurable[infoSigma ep h k z] (fun ω ↦ α k ω z))
    (hq_rec : ∀ k ω z,
      qHat (k + 1) ω z =
        (1 - α k ω z * visitIndicator z (ep k ω)) * qHat k ω z +
          α k ω z * visitIndicator z (ep k ω) * M.firstVisitReturn z (ep k ω)) :
    ∀ k z, Measurable[pastFiltration ep h k] (fun ω ↦ qHat k ω z) := by
  intro k
  induction k with
  | zero => exact hq0
  | succ k ih =>
    intro z
    have hfun : (fun ω ↦ qHat (k + 1) ω z) = fun ω ↦
        (1 - α k ω z * visitIndicator z (ep k ω)) * qHat k ω z +
          α k ω z * visitIndicator z (ep k ω) * M.firstVisitReturn z (ep k ω) :=
      funext fun ω ↦ hq_rec k ω z
    rw [hfun]
    let : MeasurableSpace Ω := pastFiltration ep h (k + 1)
    have hq_k : Measurable (fun ω ↦ qHat k ω z) :=
      (ih z).mono ((pastFiltration ep h).mono (Nat.le_succ k)) le_rfl
    have hα_k : Measurable (fun ω ↦ α k ω z) :=
      (hα_meas k z).mono (infoSigma_le_pastFiltration_succ ep h k z) le_rfl
    have hind_k : Measurable (fun ω ↦ visitIndicator z (ep k ω)) :=
      measurable_visitIndicator_pastFiltration_succ ep h k z
    have hG_k : Measurable (fun ω ↦ M.firstVisitReturn z (ep k ω)) :=
      (M.stronglyMeasurable_firstVisitReturn_pastFiltration_succ ep h k z).measurable
    have hlam_k : Measurable (fun ω ↦ α k ω z * visitIndicator z (ep k ω)) := hα_k.mul hind_k
    exact ((measurable_const.sub hlam_k).mul hq_k).add (hlam_k.mul hG_k)

/-- Inductive `pastFiltration`-measurability of `qHat` starting from a deterministic initial
Q-function `q0`. -/
lemma FiniteMDP.measurable_qHat_pastFiltration_of_eq_const {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    {q0 : StateAction X A → ℝ}
    {qHat : ℕ → Ω → StateAction X A → ℝ} {α : ℕ → Ω → StateAction X A → ℝ}
    (hq0 : ∀ ω, qHat 0 ω = q0)
    (hα_meas : ∀ k z, Measurable[infoSigma ep h k z] (fun ω ↦ α k ω z))
    (hq_rec : ∀ k ω z,
      qHat (k + 1) ω z =
        (1 - α k ω z * visitIndicator z (ep k ω)) * qHat k ω z +
          α k ω z * visitIndicator z (ep k ω) * M.firstVisitReturn z (ep k ω)) :
    ∀ k z, Measurable[pastFiltration ep h k] (fun ω ↦ qHat k ω z) :=
  M.measurable_qHat_pastFiltration
    (fun z ↦ by
      have hconst : (fun ω ↦ qHat 0 ω z) = fun _ ↦ q0 z := funext fun ω ↦ by rw [hq0 ω]
      rw [hconst]
      exact measurable_const)
    hα_meas hq_rec

/-- Inductive `pastFiltration`-measurability of the $\varepsilon$-greedy policies
`epsGreedyPolicy (ε k ω) (qHat k ω)` generated by the general algorithm. -/
theorem FiniteMDP.measurable_epsGreedyPolicy_qHat_pastFiltration
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    {q0 : StateAction X A → ℝ}
    {qHat : ℕ → Ω → StateAction X A → ℝ}
    {ε : ℕ → Ω → X → ℝ} {α : ℕ → Ω → StateAction X A → ℝ}
    (hq0 : ∀ ω, qHat 0 ω = q0)
    (hε_meas : ∀ k x, Measurable[pastFiltration ep h k] (fun ω ↦ ε k ω x))
    (hα_meas : ∀ k z, Measurable[infoSigma ep h k z] (fun ω ↦ α k ω z))
    (hq_rec : ∀ k ω z,
      qHat (k + 1) ω z =
        (1 - α k ω z * visitIndicator z (ep k ω)) * qHat k ω z +
          α k ω z * visitIndicator z (ep k ω) * M.firstVisitReturn z (ep k ω)) :
    ∀ k x a, Measurable[pastFiltration ep h k] (fun ω ↦ epsGreedyPolicy (ε k ω) (qHat k ω) x a) :=
  fun k x a ↦ measurable_epsGreedyPolicy_apply (hε_meas k)
    (M.measurable_qHat_pastFiltration_of_eq_const hq0 hα_meas hq_rec k) x a

/-- Almost-sure convergence of the Q-value iterates `qHat` to `M.optQValue` for the general
first-visit Monte-Carlo algorithm when `M.γ < 1 / 2`. -/
theorem FiniteMDP.ae_tendsto_qHat_of_generalAlgorithm
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hγ : M.γ < 1 / 2)
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    {q0 : StateAction X A → ℝ}
    {qHat : ℕ → Ω → StateAction X A → ℝ}
    {ε : ℕ → Ω → X → ℝ}
    {ν : ℕ → Ω → PMF (StateAction X A)}
    {α : ℕ → Ω → StateAction X A → ℝ}
    (hq0 : ∀ ω, qHat 0 ω = q0)
    (hε_meas : ∀ k x, Measurable[pastFiltration ep h k] (fun ω ↦ ε k ω x))
    (hε_mem : ∀ k ω x, ε k ω x ∈ Set.Icc (0 : ℝ) 1)
    (hν_meas : ∀ k z, Measurable[pastFiltration ep h k] (fun ω ↦ ν k ω z))
    (hα_meas : ∀ k z, Measurable[infoSigma ep h k z] (fun ω ↦ α k ω z))
    (hα_mem : ∀ k ω z, α k ω z ∈ Set.Icc (0 : ℝ) 1)
    (hLaw : M.HasCondEpisodeLaw μ ep h ν (fun k ω ↦ epsGreedyPolicy (ε k ω) (qHat k ω)))
    (hq_rec : ∀ k ω z,
      qHat (k + 1) ω z =
        (1 - α k ω z * visitIndicator z (ep k ω)) * qHat k ω z +
          α k ω z * visitIndicator z (ep k ω) * M.firstVisitReturn z (ep k ω))
    (hε_lim : ∀ᵐ ω ∂μ, ∀ x, Tendsto (fun k ↦ ε k ω x) atTop (𝓝 0))
    (hα_div : ∀ᵐ ω ∂μ, ∀ z, ¬ Summable (fun k ↦ α k ω z * visitIndicator z (ep k ω)))
    (hα_sq : ∀ᵐ ω ∂μ, ∀ z, Summable (fun k ↦ (α k ω z * visitIndicator z (ep k ω)) ^ 2)) :
    ∀ᵐ ω ∂μ, ∀ z, Tendsto (fun k ↦ qHat k ω z) atTop (𝓝 (M.optQValue z)) := by
  let πHat : ℕ → Ω → SMPolicy X A := fun k ω ↦ epsGreedyPolicy (ε k ω) (qHat k ω)
  have hπ_meas : ∀ k x a, Measurable[pastFiltration ep h k] (fun ω ↦ πHat k ω x a) :=
    M.measurable_epsGreedyPolicy_qHat_pastFiltration hq0 hε_meas hα_meas hq_rec
  let ξ : ℕ → Ω → StateAction X A → ℝ
    | 0, _, _ => 0
    | k + 1, ω, z => M.firstVisitNoise ep πHat k z ω
  refine ae_tendsto_of_isOneSidedAsyncContraction_crossFiltration
    (M.isOneSidedAsyncContraction_evalGreedyAsyncOp hγ)
    (fun k z ↦ infoSigma ep h k z)
    (infoSigma_le ep h)
    (infoSigma_le_succ ep h)
    (fHat := qHat)
    (η := fun k ω z ↦ ε k ω z.1)
    (ξ := ξ)
    (lam := fun k ω z ↦ α k ω z * visitIndicator z (ep k ω))
    (fun k z ↦ ae_of_all _ fun ω ↦ hε_mem k ω z.1)
    (fun z ↦ hε_lim.mono fun ω hω ↦ hω z.1)
    (fun k z ↦ stronglyMeasurable_mul_visitIndicator_infoSigma ep h (hα_meas k z))
    (fun k z ↦ ae_of_all _ fun ω ↦ mul_visitIndicator_mem_Icc (hα_mem k ω z) z (ep k ω))
    (fun z ↦ hα_div.mono fun ω hω ↦ hω z)
    (fun z ↦ hα_sq.mono fun ω hω ↦ hω z)
    (fun k z ↦ M.stronglyMeasurable_firstVisitNoise_infoSigma_succ ep h (hπ_meas k) z z)
    (fun k z ↦ M.memLp_two_firstVisitNoise hLaw k (hν_meas k) (hπ_meas k) z)
    (fun k z ↦ M.condExp_firstVisitNoise_eq_zero hLaw k (hν_meas k) (hπ_meas k) z)
    ⟨M.secondMomentBound / (1 - M.γ) ^ 2,
      fun k z ↦ M.condExp_firstVisitNoise_sq_le hLaw k (hν_meas k) (hπ_meas k) z⟩
    (fun k z ↦ ae_of_all _ fun ω ↦
      (hq_rec k ω z).trans (M.generalAlgorithm_step_eq_asyncContraction ep qHat ε α k ω z))

/-- Almost-sure convergence of the policy value functions `M.valueSM (epsGreedyPolicy (ε k ω)
(qHat k ω))` to the optimal value function `M.optValue` for the general first-visit Monte-Carlo
algorithm when `M.γ < 1 / 2`. -/
theorem FiniteMDP.ae_tendsto_valueSM_of_generalAlgorithm
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hγ : M.γ < 1 / 2)
    {ep : ℕ → Ω → EpisodePath X A} {h : ∀ k, Measurable (ep k)}
    {q0 : StateAction X A → ℝ}
    {qHat : ℕ → Ω → StateAction X A → ℝ}
    {ε : ℕ → Ω → X → ℝ}
    {ν : ℕ → Ω → PMF (StateAction X A)}
    {α : ℕ → Ω → StateAction X A → ℝ}
    (hq0 : ∀ ω, qHat 0 ω = q0)
    (hε_meas : ∀ k x, Measurable[pastFiltration ep h k] (fun ω ↦ ε k ω x))
    (hε_mem : ∀ k ω x, ε k ω x ∈ Set.Icc (0 : ℝ) 1)
    (hν_meas : ∀ k z, Measurable[pastFiltration ep h k] (fun ω ↦ ν k ω z))
    (hα_meas : ∀ k z, Measurable[infoSigma ep h k z] (fun ω ↦ α k ω z))
    (hα_mem : ∀ k ω z, α k ω z ∈ Set.Icc (0 : ℝ) 1)
    (hLaw : M.HasCondEpisodeLaw μ ep h ν (fun k ω ↦ epsGreedyPolicy (ε k ω) (qHat k ω)))
    (hq_rec : ∀ k ω z,
      qHat (k + 1) ω z =
        (1 - α k ω z * visitIndicator z (ep k ω)) * qHat k ω z +
          α k ω z * visitIndicator z (ep k ω) * M.firstVisitReturn z (ep k ω))
    (hε_lim : ∀ᵐ ω ∂μ, ∀ x, Tendsto (fun k ↦ ε k ω x) atTop (𝓝 0))
    (hα_div : ∀ᵐ ω ∂μ, ∀ z, ¬ Summable (fun k ↦ α k ω z * visitIndicator z (ep k ω)))
    (hα_sq : ∀ᵐ ω ∂μ, ∀ z, Summable (fun k ↦ (α k ω z * visitIndicator z (ep k ω)) ^ 2)) :
    ∀ᵐ ω ∂μ, ∀ x,
      Tendsto (fun k ↦ M.valueSM (epsGreedyPolicy (ε k ω) (qHat k ω)) x) atTop (𝓝 (M.optValue x)) :=
  ((M.ae_tendsto_qHat_of_generalAlgorithm hγ hq0 hε_meas hε_mem hν_meas hα_meas hα_mem hLaw
    hq_rec hε_lim hα_div hα_sq).and hε_lim).mono fun ω ⟨hqω, hεω⟩ x ↦
    M.tendsto_valueSM_epsGreedyPolicy_of_tendsto (fun k x' ↦ hε_mem k ω x')
      (tendsto_pi_nhds.2 fun x' ↦ hεω x') (tendsto_pi_nhds.2 fun z ↦ hqω z) x

end GeneralAlgorithm

/-! ### Non-vacuity witness -/

section NonVacuityWitness

private def witnessMDP : FiniteMDP Unit (fun _ ↦ Bool) where
  P := fun _ ↦ PMF.pure ()
  S := fun z _ ↦ Measure.dirac (if z.2 then (1 : ℝ) else 0)
  isProb_S := fun _ _ ↦ Measure.dirac.isProbabilityMeasure
  sq_integrable_S := fun _ _ ↦ integrable_dirac (by simp)
  γ := 1 / 4
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

private def witnessAltSA (k : ℕ) : StateAction Unit (fun _ ↦ Bool) :=
  if k % 2 = 0 then ⟨(), false⟩ else ⟨(), true⟩

private def witnessDefaultEp : EpisodePath Unit (fun _ ↦ Bool) :=
  fun _ ↦ (⟨(), false⟩, 0)

private def witnessExtend (n : ℕ)
    (u : (i : Finset.Iic n) → EpisodePath Unit (fun _ ↦ Bool)) :
    ℕ → EpisodePath Unit (fun _ ↦ Bool) :=
  fun i ↦ if hi : i ≤ n then u ⟨i, Finset.mem_Iic.2 hi⟩ else witnessDefaultEp

private lemma measurable_witnessExtend (n : ℕ) :
    Measurable (witnessExtend n) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  dsimp only [witnessExtend]
  by_cases hi : i ≤ n
  · simp only [hi, ↓reduceDIte]
    exact measurable_pi_apply (⟨i, Finset.mem_Iic.2 hi⟩ : Finset.Iic n)
  · simp only [hi, ↓reduceDIte]
    exact measurable_const

private def witnessQHat :
    ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → StateAction Unit (fun _ ↦ Bool) → ℝ
  | 0, _, _ => 0
  | k + 1, ω, z =>
    (1 - (1 / ((k : ℝ) + 2)) * visitIndicator z (ω k)) * witnessQHat k ω z +
      (1 / ((k : ℝ) + 2)) * visitIndicator z (ω k) * witnessMDP.firstVisitReturn z (ω k)

private lemma witnessQHat_congr : ∀ {k : ℕ} {ω₁ ω₂ : ℕ → EpisodePath Unit (fun _ ↦ Bool)},
    (∀ i < k, ω₁ i = ω₂ i) → witnessQHat k ω₁ = witnessQHat k ω₂
  | 0, _, _, _ => rfl
  | k + 1, ω₁, ω₂, h => by
    funext z
    have hprev : witnessQHat k ω₁ = witnessQHat k ω₂ :=
      witnessQHat_congr fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hk : ω₁ k = ω₂ k := h k (Nat.lt_succ_self k)
    simp only [witnessQHat, hprev, hk]

private lemma measurable_witnessQHat : ∀ (k : ℕ) (z : StateAction Unit (fun _ ↦ Bool)),
    Measurable (fun ω ↦ witnessQHat k ω z)
  | 0, _ => measurable_const
  | k + 1, z => by
    have hq := measurable_witnessQHat k z
    have hind : Measurable (fun ω : ℕ → EpisodePath Unit (fun _ ↦ Bool) ↦
        visitIndicator z (ω k)) :=
      (measurable_visitIndicator z).comp (measurable_pi_apply k)
    have hG : Measurable (fun ω : ℕ → EpisodePath Unit (fun _ ↦ Bool) ↦
        witnessMDP.firstVisitReturn z (ω k)) :=
      (witnessMDP.measurable_firstVisitReturn z).comp (measurable_pi_apply k)
    exact ((measurable_const.sub (measurable_const.mul hind)).mul hq).add
      ((measurable_const.mul hind).mul hG)

private lemma not_summable_one_div_two_mul_add_two :
    ¬ Summable (fun m : ℕ ↦ (1 : ℝ) / ((2 * m : ℕ) + 2 : ℝ)) := by
  intro hsum
  have h1 : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / ((m : ℝ) + 1))) := by
    refine hsum.congr fun m ↦ ?_
    push_cast
    field_simp
  have h2 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) := by
    have := h1.mul_left (2 : ℝ)
    refine this.congr fun m ↦ ?_
    ring
  have h3 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff 1).1 (by simpa only [Nat.cast_add, Nat.cast_one] using h2)
  exact Real.not_summable_one_div_natCast h3

private lemma not_summable_one_div_two_mul_add_three :
    ¬ Summable (fun m : ℕ ↦ (1 : ℝ) / (((2 * m + 1 : ℕ) : ℝ) + 2)) := by
  intro hsum
  have hle : ∀ m : ℕ, (1 / 2 : ℝ) * (1 / ((m : ℝ) + 2)) ≤
      (1 : ℝ) / (((2 * m + 1 : ℕ) : ℝ) + 2) := fun m ↦ by
    have hpos1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) + 2 := by positivity
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le hpos1 ?_
    push_cast
    linarith
  have h1 : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * (1 / ((m : ℝ) + 2))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum
  have h2 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) := by
    refine (h1.mul_left (2 : ℝ)).congr fun m ↦ ?_
    ring
  have h3 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff 2).1 (by simpa only [Nat.cast_add, Nat.cast_ofNat] using h2)
  exact Real.not_summable_one_div_natCast h3

private lemma summable_one_div_add_two_sq :
    Summable (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 2)) ^ 2) := by
  have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  refine ((summable_nat_add_iff 2).2 hbase).congr fun k ↦ ?_
  rw [one_div_pow]
  push_cast
  rfl

/-- Joint non-vacuity witness for `FiniteMDP.ae_tendsto_qHat_of_generalAlgorithm` and
`FiniteMDP.ae_tendsto_valueSM_of_generalAlgorithm`: on a nontrivial `FiniteMDP Unit (fun _ ↦ Bool)`
with `γ = 1 / 4 < 1 / 2` and distinct optimal Q-values, the canonical Ionescu–Tulcea multi-episode
law with deterministic alternating initial pairs, `ε_k = 1 / (k + 1)`, and `α_k = 1 / (k + 2)`
satisfies every hypothesis and conclusion of the general-algorithm convergence theorem. -/
theorem exists_generalAlgorithm_witness :
    ∃ (M : FiniteMDP Unit (fun _ ↦ Bool))
      (μ : Measure (ℕ → EpisodePath Unit (fun _ ↦ Bool)))
      (q0 : StateAction Unit (fun _ ↦ Bool) → ℝ)
      (qHat : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → StateAction Unit (fun _ ↦ Bool) → ℝ)
      (ε : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → Unit → ℝ)
      (ν : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → PMF (StateAction Unit (fun _ ↦ Bool)))
      (α : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → StateAction Unit (fun _ ↦ Bool) → ℝ),
      IsProbabilityMeasure μ ∧
      M.γ < 1 / 2 ∧
      M.optQValue ⟨(), false⟩ ≠ M.optQValue ⟨(), true⟩ ∧
      (∀ ω, qHat 0 ω = q0) ∧
      (∀ k x, Measurable[pastFiltration (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i) k]
        (fun ω ↦ ε k ω x)) ∧
      (∀ k ω x, ε k ω x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k z, Measurable[pastFiltration (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i) k]
        (fun ω ↦ ν k ω z)) ∧
      (∀ k z, Measurable[infoSigma (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i) k z]
        (fun ω ↦ α k ω z)) ∧
      (∀ k ω z, α k ω z ∈ Set.Icc (0 : ℝ) 1) ∧
      M.HasCondEpisodeLaw μ (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i) ν
        (fun k ω ↦ epsGreedyPolicy (ε k ω) (qHat k ω)) ∧
      (∀ k ω z,
        qHat (k + 1) ω z =
          (1 - α k ω z * visitIndicator z (ω k)) * qHat k ω z +
            α k ω z * visitIndicator z (ω k) * M.firstVisitReturn z (ω k)) ∧
      (∀ᵐ ω ∂μ, ∀ x, Tendsto (fun k ↦ ε k ω x) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂μ, ∀ z, ¬ Summable (fun k ↦ α k ω z * visitIndicator z (ω k))) ∧
      (∀ᵐ ω ∂μ, ∀ z, Summable (fun k ↦ (α k ω z * visitIndicator z (ω k)) ^ 2)) ∧
      (∀ᵐ ω ∂μ, ∀ z, Tendsto (fun k ↦ qHat k ω z) atTop (𝓝 (M.optQValue z))) ∧
      (∀ᵐ ω ∂μ, ∀ x,
        Tendsto (fun k ↦ M.valueSM (epsGreedyPolicy (ε k ω) (qHat k ω)) x) atTop
          (𝓝 (M.optValue x))) := by
  let M := witnessMDP
  let ep : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → EpisodePath Unit (fun _ ↦ Bool) :=
    fun i ω ↦ ω i
  let h : ∀ i, Measurable (ep i) := fun i ↦ measurable_pi_apply i
  let q0 : StateAction Unit (fun _ ↦ Bool) → ℝ := fun _ ↦ 0
  let qHat := witnessQHat
  let εDet : ℕ → Unit → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 1)
  let ε : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → Unit → ℝ := fun k _ ↦ εDet k
  let α : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → StateAction Unit (fun _ ↦ Bool) → ℝ :=
    fun k _ _ ↦ 1 / ((k : ℝ) + 2)
  let ν₀ : PMF (StateAction Unit (fun _ ↦ Bool)) := PMF.pure (witnessAltSA 0)
  let π₀ : SMPolicy Unit (fun _ ↦ Bool) := epsGreedyPolicy (εDet 0) q0
  let νStep : (n : ℕ) → ((i : Finset.Iic n) → EpisodePath Unit (fun _ ↦ Bool)) →
      PMF (StateAction Unit (fun _ ↦ Bool)) :=
    fun n _ ↦ PMF.pure (witnessAltSA (n + 1))
  let πStep : (n : ℕ) → ((i : Finset.Iic n) → EpisodePath Unit (fun _ ↦ Bool)) →
      SMPolicy Unit (fun _ ↦ Bool) :=
    fun n u ↦ epsGreedyPolicy (εDet (n + 1)) (witnessQHat (n + 1) (witnessExtend n u))
  have hνStep : ∀ n z, Measurable (fun u ↦ νStep n u z) := fun _ _ ↦ measurable_const
  have hπStep : ∀ n x a, Measurable (fun u ↦ πStep n u x a) := fun n x a ↦
    measurable_epsGreedyPolicy_apply (fun _ ↦ measurable_const)
      (fun z ↦ (measurable_witnessQHat (n + 1) z).comp (measurable_witnessExtend n)) x a
  let μ := M.multiEpisodeLaw ν₀ π₀ νStep πStep hνStep hπStep
  have hprob : IsProbabilityMeasure μ :=
    M.isProbabilityMeasure_multiEpisodeLaw ν₀ π₀ νStep πStep hνStep hπStep
  let ν : ℕ → (ℕ → EpisodePath Unit (fun _ ↦ Bool)) → PMF (StateAction Unit (fun _ ↦ Bool)) :=
    fun k _ ↦ PMF.pure (witnessAltSA k)
  have hν_eq : multiEpisodeInit ν₀ νStep = ν := by
    funext k ω
    cases k with
    | zero => exact multiEpisodeInit_zero ν₀ νStep ω
    | succ n => exact multiEpisodeInit_succ ν₀ νStep n ω
  have hπ_eq : multiEpisodePolicy π₀ πStep = fun k ω ↦ epsGreedyPolicy (ε k ω) (qHat k ω) := by
    funext k ω
    cases k with
    | zero => exact multiEpisodePolicy_zero π₀ πStep ω
    | succ n =>
      rw [multiEpisodePolicy_succ]
      dsimp only [πStep, ε, qHat]
      congr 1
      exact witnessQHat_congr fun i hi ↦ by
        have hle : i ≤ n := Nat.lt_succ_iff.1 hi
        simp [witnessExtend, hle, frestrictLe]
  have hLaw : M.HasCondEpisodeLaw μ ep h ν (fun k ω ↦ epsGreedyPolicy (ε k ω) (qHat k ω)) := by
    rw [← hν_eq, ← hπ_eq]
    exact M.hasCondEpisodeLaw_multiEpisodeLaw ν₀ π₀ νStep πStep hνStep hπStep
  have hγ : M.γ < 1 / 2 := by norm_num [M, witnessMDP]
  have hopt_ne : M.optQValue ⟨(), false⟩ ≠ M.optQValue ⟨(), true⟩ := by
    have h0 := (M.optQValue_bellman ⟨(), false⟩).2
    have h1 := (M.optQValue_bellman ⟨(), true⟩).2
    have hr : ∀ a : Bool, M.instantReward ⟨(), a⟩ = if a then (1 : ℝ) else 0 := fun a ↦ by
      rw [FiniteMDP.instantReward_def]
      simp only [M, witnessMDP, Fintype.sum_unique, PMF.pure_apply_self, ENNReal.toReal_one,
        one_mul, FiniteMDP.meanReward_def, integral_dirac]
    have hr0 : M.instantReward ⟨(), false⟩ = 0 := by simpa using hr false
    have hr1 : M.instantReward ⟨(), true⟩ = 1 := by simpa using hr true
    have hP : M.P ⟨(), false⟩ = M.P ⟨(), true⟩ := rfl
    rw [hr0, hP] at h0
    rw [hr1] at h1
    linarith
  have hq0 : ∀ ω, qHat 0 ω = q0 := fun _ ↦ rfl
  have hε_meas : ∀ k x, Measurable[pastFiltration ep h k] (fun ω ↦ ε k ω x) :=
    fun _ _ ↦ measurable_const
  have hε_mem : ∀ k ω x, ε k ω x ∈ Set.Icc (0 : ℝ) 1 := fun k _ _ ↦
    ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩
  have hν_meas : ∀ k z, Measurable[pastFiltration ep h k] (fun ω ↦ ν k ω z) :=
    fun _ _ ↦ measurable_const
  have hα_meas : ∀ k z, Measurable[infoSigma ep h k z] (fun ω ↦ α k ω z) :=
    fun _ _ ↦ measurable_const
  have hα_mem : ∀ k ω z, α k ω z ∈ Set.Icc (0 : ℝ) 1 := fun k _ _ ↦
    ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩
  have hq_rec : ∀ k ω z,
      qHat (k + 1) ω z =
        (1 - α k ω z * visitIndicator z (ω k)) * qHat k ω z +
          α k ω z * visitIndicator z (ω k) * M.firstVisitReturn z (ω k) :=
    fun _ _ _ ↦ rfl
  have hε_lim : ∀ᵐ ω ∂μ, ∀ x, Tendsto (fun k ↦ ε k ω x) atTop (𝓝 0) :=
    ae_of_all _ fun _ _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat
  have hae_init : ∀ᵐ ω ∂μ, ∀ k, (ω k 0).1 = witnessAltSA k := by
    rw [ae_all_iff]
    intro k
    have _ : DiscreteMeasurableSpace (StateAction Unit (fun _ ↦ Bool)) :=
      discreteMeasurableSpace_stateAction
    let B : Set (EpisodePath Unit (fun _ ↦ Bool)) := {w | (w 0).1 = witnessAltSA k}
    have hB : MeasurableSet B :=
      (measurable_fst.comp (measurable_pi_apply 0))
        (MeasurableSet.of_discrete (s := {witnessAltSA k}))
    have hmeas_pre : μ (ep k ⁻¹' B) = 1 := by
      have hdis := hLaw.measure_inter_preimage k MeasurableSet.univ hB
      simp only [Set.univ_inter, Measure.restrict_univ] at hdis
      rw [hdis]
      have hcongr : ∀ ω, M.episodeLawFromInit (ν k ω) (epsGreedyPolicy (ε k ω) (qHat k ω)) B = 1 :=
        fun ω ↦ by
          rw [M.episodeLawFromInit_eval_zero_eq, PMF.pure_apply_self]
      simp_rw [hcongr]
      rw [lintegral_const, measure_univ, mul_one]
    rw [ae_iff]
    have hcompl : {ω | ¬ (ω k 0).1 = witnessAltSA k} = (ep k ⁻¹' B)ᶜ := rfl
    rw [hcompl, prob_compl_eq_one_sub (hB.preimage (h k)), hmeas_pre, tsub_self]
  have hα_div : ∀ᵐ ω ∂μ, ∀ z, ¬ Summable (fun k ↦ α k ω z * visitIndicator z (ω k)) := by
    refine hae_init.mono fun ω hω z ↦ ?_
    rcases z with ⟨⟨⟩, a⟩
    cases a with
    | false =>
      intro hsum
      have hsub := hsum.comp_injective (fun m n (hmn : 2 * m = 2 * n) ↦ by omega)
      refine not_summable_one_div_two_mul_add_two (hsub.congr fun m ↦ ?_)
      have hinit : (ω (2 * m) 0).1 = ⟨(), false⟩ := by
        simpa [witnessAltSA] using hω (2 * m)
      simp only [Function.comp_apply, α, visitIndicator_eq_one_of_eval_zero hinit, mul_one]
    | true =>
      intro hsum
      have hsub := hsum.comp_injective (fun m n (hmn : 2 * m + 1 = 2 * n + 1) ↦ by omega)
      refine not_summable_one_div_two_mul_add_three (hsub.congr fun m ↦ ?_)
      have hinit : (ω (2 * m + 1) 0).1 = ⟨(), true⟩ := by
        simpa [witnessAltSA] using hω (2 * m + 1)
      simp only [Function.comp_apply, α, visitIndicator_eq_one_of_eval_zero hinit, mul_one]
  have hα_sq : ∀ᵐ ω ∂μ, ∀ z, Summable (fun k ↦ (α k ω z * visitIndicator z (ω k)) ^ 2) :=
    ae_of_all _ fun ω z ↦
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun k ↦ by
          rw [mul_visitIndicator_sq]
          exact mul_le_of_le_one_right (sq_nonneg _) (visitIndicator_mem_Icc z (ω k)).2)
        summable_one_div_add_two_sq
  have hq_lim := M.ae_tendsto_qHat_of_generalAlgorithm hγ hq0 hε_meas hε_mem hν_meas hα_meas
    hα_mem hLaw hq_rec hε_lim hα_div hα_sq
  have hval_lim := M.ae_tendsto_valueSM_of_generalAlgorithm hγ hq0 hε_meas hε_mem hν_meas hα_meas
    hα_mem hLaw hq_rec hε_lim hα_div hα_sq
  exact ⟨M, μ, q0, qHat, ε, ν, α, hprob, hγ, hopt_ne, hq0, hε_meas, hε_mem, hν_meas, hα_meas,
    hα_mem, hLaw, hq_rec, hε_lim, hα_div, hα_sq, hq_lim, hval_lim⟩

end NonVacuityWitness

end Papers.arxiv_2501_08800
