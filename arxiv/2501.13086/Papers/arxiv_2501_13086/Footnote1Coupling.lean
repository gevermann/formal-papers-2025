module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_13086.FiniteVersionModel

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# Two-State Misinformation Chain and Footnote 1 Coupling

This module develops the misinformation Markov chain and the stochastic-dominance coupling of
Footnote 1 (Section II-B, line 150) and Section IV of
`arXiv:2501.13086v1`:

1. **Two-state misinformation chain**:
   - `misinfoMatrix`, `misinfoChain`: two-state Markov chain on `Fin 2` (`0 = \mathcal{T}`,
     `1 = \mathcal{F}`) with transition matrix $\begin{pmatrix} p & 1-p \\ 0 & 1 \end{pmatrix}$.
   - `misinfoChain_qualityDist_true` ($\mathbb{P}[M_{\mathcal{T}}(k) = \mathcal{T}] = p^k$),
     `misinfoChain_qualityDist_false` ($\mathbb{P}[M_{\mathcal{T}}(k) = \mathcal{F}] = 1 - p^k$),
     and `misinfoChain_qualityDist_absorbing`.
2. **Discrete Footnote 1 trajectory coupling**:
   - `timelinessAccept`, `truthPrevailsAccept`, `timelinessStep`, `truthPrevailsStep`,
     `timelinessRun`, `truthPrevailsRun`.
   - `timelinessRun_le_truthPrevailsRun`: pointwise version-lag equality and truth dominance.
3. **Continuous-time Footnote 1 stochastic dominance (`forwardPoissonMeasure G rate`)**:
   - `coupledTruthStep`, `coupledTruthRun`, `truthPrevailsQualityCondProb`,
     `truthPrevailsTruthfulProb`.
   - `forwardTruthfulProb_le_truthPrevailsTruthfulProb`:
     `forwardQualityProb G rate (misinfoChain p hp0 hp1) i t (some 0) ≤
      truthPrevailsTruthfulProb G rate p hp1 i t`.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 1. Two-State Misinformation Markov Chain -/

section MisinfoMarkovChain

/-- Transition matrix $\begin{pmatrix} p & 1 - p \\ 0 & 1 \end{pmatrix}$ of the two-state
misinformation Markov chain on $\{\mathcal{T}, \mathcal{F}\}$ (`Fin 2`, with `0` = $\mathcal{T}$
and `1` = $\mathcal{F}$; Section IV, lines 191--198). -/
@[expose] def misinfoMatrix (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![p, 1 - p], ![0, 1]]

@[simp, grind =]
lemma misinfoMatrix_zero_zero (p : ℝ) : misinfoMatrix p 0 0 = p := rfl

@[simp, grind =]
lemma misinfoMatrix_zero_one (p : ℝ) : misinfoMatrix p 0 1 = 1 - p := rfl

@[simp, grind =]
lemma misinfoMatrix_one_zero (p : ℝ) : misinfoMatrix p 1 0 = 0 := rfl

@[simp, grind =]
lemma misinfoMatrix_one_one (p : ℝ) : misinfoMatrix p 1 1 = 1 := rfl

/-- Closed-form $k$-step power of `misinfoMatrix p`. -/
theorem misinfoMatrix_pow (p : ℝ) (k : ℕ) :
    (misinfoMatrix p ^ k) 0 0 = p ^ k ∧
      (misinfoMatrix p ^ k) 0 1 = 1 - p ^ k ∧
      (misinfoMatrix p ^ k) 1 0 = 0 ∧
      (misinfoMatrix p ^ k) 1 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨h00, h01, h10, h11⟩
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Fin.sum_univ_two, h00, h01, h10, h11, misinfoMatrix_zero_zero,
      misinfoMatrix_zero_one, misinfoMatrix_one_zero, misinfoMatrix_one_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The two-state misinformation discrete-time Markov chain $M = (\{\mathcal{T}, \mathcal{F}\}, T)$
for $p \in [0, 1]$ (Section IV, lines 189--200). -/
@[expose] def misinfoChain (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : QualityChain 2 :=
  (⟨misinfoMatrix p, Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun s s' ↦ by fin_cases s <;> fin_cases s' <;> simp [hp0, hp1],
     fun s ↦ by fin_cases s <;> simp [Fin.sum_univ_two]⟩⟩ : Matrix.rowStochastic ℝ (Fin 2))

lemma misinfoChain_trans {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (misinfoChain p hp0 hp1).trans = misinfoMatrix p := rfl

/-- **Observation 1 (`\label{obs:markov_mix}`, first identity)**:
$\mathbb{P}[M_{\mathcal{T}}(k) = \mathcal{T}] = p^k$. -/
@[simp, grind =]
theorem misinfoChain_qualityDist_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (misinfoChain p hp0 hp1).qualityDist 0 k 0 = p ^ k := by
  rw [QualityChain.qualityDist_def, misinfoChain_trans]
  exact (misinfoMatrix_pow p k).1

/-- **Observation 1 (`\label{obs:markov_mix}`, second identity)**:
$\mathbb{P}[M_{\mathcal{T}}(k) = \mathcal{F}] = 1 - p^k$. -/
@[simp, grind =]
theorem misinfoChain_qualityDist_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (misinfoChain p hp0 hp1).qualityDist 0 k 1 = 1 - p ^ k := by
  rw [QualityChain.qualityDist_def, misinfoChain_trans]
  exact (misinfoMatrix_pow p k).2.1

/-- Once a packet reaches $\mathcal{F}$ (state `1`), it stays in $\mathcal{F}$ permanently. -/
@[simp, grind =]
theorem misinfoChain_qualityDist_absorbing {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (misinfoChain p hp0 hp1).qualityDist 1 k 1 = 1 := by
  rw [QualityChain.qualityDist_def, misinfoChain_trans]
  exact (misinfoMatrix_pow p k).2.2.2

end MisinfoMarkovChain

/-! ### 2. Discrete Footnote 1 Coupling (`timelinessRun_le_truthPrevailsRun`) -/

section DiscreteFootnote1

/-- One-step packet acceptance rule in our "timeliness prevails" model: node $i$ accepts an
incoming packet from neighbor $j$ iff $j$'s packet is strictly fresher (`lagJ < lagI`). -/
@[expose] def timelinessAccept (lagI lagJ : ℕ) (truthI incomingTruth : Bool) : Bool :=
  if lagJ < lagI then incomingTruth else truthI

/-- One-step packet acceptance rule in the Kaswan--Ulukus "truth prevails" model (Footnote 1,
line 150): node $i$ accepts strictly fresher packets (`lagJ < lagI`) and also accepts truthful
incoming packets of the same version age (`lagJ = lagI ∧ incomingTruth = true`). -/
@[expose] def truthPrevailsAccept (lagI lagJ : ℕ) (truthI incomingTruth : Bool) : Bool :=
  if lagJ < lagI then incomingTruth
  else if lagJ = lagI then truthI || incomingTruth
  else truthI

theorem timelinessAccept_le_truthPrevailsAccept (lagI lagJ : ℕ)
    {truthI₁ truthI₂ incoming₁ incoming₂ : Bool}
    (hI : truthI₁ ≤ truthI₂) (hIn : incoming₁ ≤ incoming₂) :
    timelinessAccept lagI lagJ truthI₁ incoming₁ ≤
      truthPrevailsAccept lagI lagJ truthI₂ incoming₂ := by
  unfold timelinessAccept truthPrevailsAccept
  by_cases hlt : lagJ < lagI
  · simp [hlt, hIn]
  · by_cases heq : lagJ = lagI
    · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_left heq]
      revert hI
      cases truthI₁ <;> cases truthI₂ <;> cases incoming₂ <;> decide
    · simp [hlt, heq, hI]

/-- A discrete coupled gossip transmission event `(sender, receiver, survivesTruthfully)`. -/
structure CoupledGossipEvent (V : Type*) where
  /-- Sending node $j \in V$. -/
  sender : V
  /-- Receiving node $i \in V$. -/
  receiver : V
  /-- Coupled Bernoulli($p$) indicator that a truthful transmission survives uncorrupted. -/
  survivesTruthfully : Bool

variable {V : Type*} [DecidableEq V]

/-- Network `(lag, truth)` trajectory state for discrete coupled event lists. -/
abbrev CoupledNetworkState (V : Type*) := (V → ℕ) × (V → Bool)

/-- One discrete coupled step under the "timeliness prevails" update rule. -/
@[expose] def timelinessStep (ev : CoupledGossipEvent V) (st : CoupledNetworkState V) :
    CoupledNetworkState V :=
  let incomingTruth := st.2 ev.sender && ev.survivesTruthfully
  (Function.update st.1 ev.receiver (min (st.1 ev.receiver) (st.1 ev.sender)),
   Function.update st.2 ev.receiver
     (timelinessAccept (st.1 ev.receiver) (st.1 ev.sender) (st.2 ev.receiver) incomingTruth))

/-- One discrete coupled step under the Kaswan--Ulukus "truth prevails" update rule. -/
@[expose] def truthPrevailsStep (ev : CoupledGossipEvent V) (st : CoupledNetworkState V) :
    CoupledNetworkState V :=
  let incomingTruth := st.2 ev.sender && ev.survivesTruthfully
  (Function.update st.1 ev.receiver (min (st.1 ev.receiver) (st.1 ev.sender)),
   Function.update st.2 ev.receiver
     (truthPrevailsAccept (st.1 ev.receiver) (st.1 ev.sender) (st.2 ev.receiver) incomingTruth))

/-- Discrete trajectory under the "timeliness prevails" model along `events`. -/
@[expose] def timelinessRun (events : List (CoupledGossipEvent V)) (init : CoupledNetworkState V) :
    CoupledNetworkState V :=
  events.foldl (fun st ev ↦ timelinessStep ev st) init

/-- Discrete trajectory under the "truth prevails" model along `events`. -/
@[expose] def truthPrevailsRun (events : List (CoupledGossipEvent V))
    (init : CoupledNetworkState V) : CoupledNetworkState V :=
  events.foldl (fun st ev ↦ truthPrevailsStep ev st) init

private lemma step_preserves_lag_and_dominance (ev : CoupledGossipEvent V)
    {st₁ st₂ : CoupledNetworkState V}
    (hlag : st₁.1 = st₂.1) (htruth : ∀ v : V, st₁.2 v ≤ st₂.2 v) :
    (timelinessStep ev st₁).1 = (truthPrevailsStep ev st₂).1 ∧
      ∀ v : V, (timelinessStep ev st₁).2 v ≤ (truthPrevailsStep ev st₂).2 v := by
  refine ⟨by simp [timelinessStep, truthPrevailsStep, hlag], fun v ↦ ?_⟩
  simp only [timelinessStep, truthPrevailsStep]
  by_cases hv : v = ev.receiver
  · subst hv
    simp only [Function.update_self, hlag]
    refine timelinessAccept_le_truthPrevailsAccept _ _ (htruth ev.receiver) ?_
    have hs := htruth ev.sender
    revert hs
    cases st₁.2 ev.sender <;> cases st₂.2 ev.sender <;> cases ev.survivesTruthfully <;> decide
  · simp [Function.update_of_ne hv, htruth v]

/-- **Footnote 1 (discrete trajectory coupling)**: along any sequence of coupled transmissions,
version lags remain identical and truth in "timeliness prevails" is pointwise dominated by truth
in the Kaswan--Ulukus "truth prevails" model. -/
theorem timelinessRun_le_truthPrevailsRun (events : List (CoupledGossipEvent V))
    (init : CoupledNetworkState V) :
    (timelinessRun events init).1 = (truthPrevailsRun events init).1 ∧
      ∀ i : V, (timelinessRun events init).2 i ≤ (truthPrevailsRun events init).2 i := by
  suffices h : ∀ (st₁ st₂ : CoupledNetworkState V),
      st₁.1 = st₂.1 → (∀ v : V, st₁.2 v ≤ st₂.2 v) →
      (timelinessRun events st₁).1 = (truthPrevailsRun events st₂).1 ∧
        ∀ i : V, (timelinessRun events st₁).2 i ≤ (truthPrevailsRun events st₂).2 i from
    h init init rfl (fun _ ↦ le_rfl)
  induction events with
  | nil => exact fun _ _ h1 h2 ↦ ⟨h1, h2⟩
  | cons ev rest ih =>
    intro st₁ st₂ hlag htruth
    obtain ⟨hlag', htruth'⟩ := step_preserves_lag_and_dominance ev hlag htruth
    exact ih (timelinessStep ev st₁) (truthPrevailsStep ev st₂) hlag' htruth'

end DiscreteFootnote1

/-! ### 3. Continuous-Time Footnote 1 Coupling on `forwardPoissonMeasure` -/

section ContinuousTimeFootnote1

section CoupledTruthDynamics

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Bernoulli($p$) probability mass function on `Bool` representing whether a single packet
transmission preserves truthfulness (`true` w.p. $p$, `false` w.p. $1 - p$). -/
@[expose] noncomputable def misinfoBernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hsum : ∑ b : Bool, (if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      rw [Fintype.sum_bool]
      simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    exact hsum ▸ hasSum_fintype _⟩

@[simp]
lemma misinfoBernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    misinfoBernoulliPMF p hp0 hp1 b = if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) :=
  rfl

private lemma misinfoChain_qualityPMF_map_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((misinfoChain p hp0 hp1).qualityPMF 0 1).map (fun s : Fin 2 ↦ decide (s = 0)) =
      misinfoBernoulliPMF p hp0 hp1 := by
  ext b
  rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two, misinfoBernoulliPMF_apply]
  cases b <;>
    simp [QualityChain.qualityPMF_apply, QualityChain.qualityDist_one, misinfoChain_trans]

/-- One coupled stochastic step for `(timelinessTruth, truthPrevailsTruth)` along forward event
`ev = (τ, e)`. -/
noncomputable def coupledTruthStep (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (st : V → FreshNodeState)
    (μ : PMF ((V → Option Bool) × (V → Option Bool)))
    (ev : ℝ≥0 × FwdEdge G) : PMF ((V → Option Bool) × (V → Option Bool)) :=
  match ev.2.val with
  | (none, some v) =>
    if (st v).1 < (ev.1 : ℝ) then
      μ.bind fun q ↦ (misinfoBernoulliPMF p hp0 hp1).map fun b ↦
        (Function.update q.1 v (some b), Function.update q.2 v (some b))
    else μ
  | (some u, some v) =>
    if (st v).1 < (st u).1 then
      μ.bind fun q ↦ (misinfoBernoulliPMF p hp0 hp1).map fun b ↦
        (match q.1 u with
         | none => q.1
         | some tu => Function.update q.1 v (some (tu && b)),
         match q.2 u with
         | none => q.2
         | some tu => Function.update q.2 v (some (tu && b)))
    else if 0 < (st v).1 ∧ (st v).1 = (st u).1 then
      μ.bind fun q ↦ (misinfoBernoulliPMF p hp0 hp1).map fun b ↦
        (q.1, Function.update q.2 v (match q.2 v, q.2 u with
          | some tv, some tu => some (tv || (tu && b))
          | _, _ => q.2 v))
    else μ
  | _ => μ

/-- Multi-step evolution of the coupled `(timelinessTruth, truthPrevailsTruth)` distribution along
an event sequence `events`. -/
noncomputable def coupledTruthRun (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    List (ℝ≥0 × FwdEdge G) → (V → FreshNodeState) →
      PMF ((V → Option Bool) × (V → Option Bool)) →
      PMF ((V → Option Bool) × (V → Option Bool))
  | [], _, μ => μ
  | ev :: rest, st, μ =>
    coupledTruthRun p hp0 hp1 rest (freshStep G st ev) (coupledTruthStep G p hp0 hp1 st μ ev)

private lemma coupledTruthRun_fst_eq_freshQuality (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (l : List (ℝ≥0 × FwdEdge G)) (st : V → FreshNodeState)
      (μ_q : PMF (V → Option (Fin 2)))
      (μ_c : PMF ((V → Option Bool) × (V → Option Bool))),
      μ_c.map Prod.fst = μ_q.map (fun x v ↦ (x v).map (fun s ↦ decide (s = 0))) →
      (coupledTruthRun G p hp0 hp1 l st μ_c).map Prod.fst =
        (freshQualityRun G (misinfoChain p hp0 hp1) l st μ_q).map
          (fun x v ↦ (x v).map (fun s ↦ decide (s = 0)))
  | [], _, _, _, h => h
  | ⟨τ, e⟩ :: rest, st, μ_q, μ_c, h => by
    let π : (V → Option (Fin 2)) → (V → Option Bool) :=
      fun x v ↦ (x v).map (fun s ↦ decide (s = 0))
    simp only [coupledTruthRun, freshQualityRun_cons]
    refine coupledTruthRun_fst_eq_freshQuality p hp0 hp1 rest _ _ _ ?_
    refine fwdEdge_cases G (P := fun e ↦
      (coupledTruthStep G p hp0 hp1 st μ_c (τ, e)).map Prod.fst =
        (freshQualityStep G (misinfoChain p hp0 hp1) st μ_q (τ, e)).map π) ?_ ?_ e
    · intro v
      simp only [coupledTruthStep, FwdEdge.fromSource_val, freshQualityStep_fromSource]
      split_ifs with hcond
      · rw [PMF.map_bind, PMF.map_bind]
        have hstep1 :
            (μ_c.bind fun q ↦ ((misinfoBernoulliPMF p hp0 hp1).map fun b ↦
              (Function.update q.1 v (some b), Function.update q.2 v (some b))).map Prod.fst) =
              (μ_c.map Prod.fst).bind fun q₁ ↦
                (misinfoBernoulliPMF p hp0 hp1).map fun b ↦ Function.update q₁ v (some b) := by
          rw [PMF.bind_map]
          refine congrArg μ_c.bind (funext fun q ↦ ?_)
          rw [PMF.map_comp]
          rfl
        rw [hstep1, h, PMF.bind_map]
        refine congrArg μ_q.bind (funext fun q ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [← misinfoChain_qualityPMF_map_eq p hp0 hp1, PMF.map_comp, PMF.map_comp]
        congr 1; funext s' w
        by_cases hw : w = v <;> simp [π, hw]
      · exact h
    · intro u v hxy
      simp only [coupledTruthStep, FwdEdge.internal_val, freshQualityStep_internal]
      by_cases hcond : (st v).1 < (st u).1
      · rw [ite_eq_left hcond, ite_eq_left hcond, PMF.map_bind, PMF.map_bind]
        have hstep1 :
            (μ_c.bind fun q ↦ ((misinfoBernoulliPMF p hp0 hp1).map fun b ↦
              (match q.1 u with
               | none => q.1
               | some tu => Function.update q.1 v (some (tu && b)),
               match q.2 u with
               | none => q.2
               | some tu => Function.update q.2 v (some (tu && b)))).map Prod.fst) =
              (μ_c.map Prod.fst).bind fun q₁ ↦ (misinfoBernoulliPMF p hp0 hp1).map fun b ↦
                match q₁ u with
                | none => q₁
                | some tu => Function.update q₁ v (some (tu && b)) := by
          rw [PMF.bind_map]
          refine congrArg μ_c.bind (funext fun q ↦ ?_)
          rw [PMF.map_comp]
          rfl
        rw [hstep1, h, PMF.bind_map]
        refine congrArg μ_q.bind (funext fun q ↦ ?_)
        dsimp only [Function.comp_apply]
        cases hqu : q u with
        | none =>
          simp only [π, Option.map_none, PMF.pure_map]
          exact PMF.map_const _ _
        | some s_u =>
          fin_cases s_u
          · have hs0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
            rw [hs0]
            simp only [π, Option.map_some, decide_true, Bool.true_and]
            rw [← misinfoChain_qualityPMF_map_eq p hp0 hp1, PMF.map_comp, PMF.map_comp]
            congr 1; funext s' w
            by_cases hw : w = v <;> simp [hw]
          · have hs1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
            rw [hs1]
            simp only [π, Option.map_some, show decide ((1 : Fin 2) = 0) = false by decide,
              Bool.false_and]
            have hmc : PMF.map (fun _ : Bool ↦ Function.update (π q) v (some false))
                (misinfoBernoulliPMF p hp0 hp1) =
                PMF.pure (Function.update (π q) v (some false)) :=
              PMF.map_const _ _
            rw [hmc]
            have hpure : ((misinfoChain p hp0 hp1).qualityPMF 1 1) = PMF.pure 1 := by
              ext s'; fin_cases s' <;>
                simp [QualityChain.qualityPMF_apply, QualityChain.qualityDist_one,
                  misinfoChain_trans]
            rw [hpure, PMF.pure_map, PMF.pure_map]
            congr 1; funext w
            by_cases hw : w = v <;> simp [π, hw]
      · rw [ite_eq_right hcond, ite_eq_right hcond]
        split_ifs with heq
        · rw [PMF.map_bind]
          have hstep1 :
              (μ_c.bind fun q ↦ ((misinfoBernoulliPMF p hp0 hp1).map fun b ↦
                (q.1, Function.update q.2 v (match q.2 v, q.2 u with
                  | some tv, some tu => some (tv || (tu && b))
                  | _, _ => q.2 v))).map Prod.fst) = μ_c.map Prod.fst := by
            have hconst : ∀ q : (V → Option Bool) × (V → Option Bool),
                ((misinfoBernoulliPMF p hp0 hp1).map fun b ↦
                  (q.1, Function.update q.2 v (match q.2 v, q.2 u with
                    | some tv, some tu => some (tv || (tu && b))
                    | _, _ => q.2 v))).map Prod.fst = PMF.pure q.1 := by
              intro q
              rw [PMF.map_comp]
              exact PMF.map_const (misinfoBernoulliPMF p hp0 hp1) q.1
            simp_rw [hconst]
            rw [show (fun q : (V → Option Bool) × (V → Option Bool) ↦ PMF.pure q.1) =
              PMF.pure ∘ Prod.fst from rfl, PMF.bind_pure_comp]
          rwa [hstep1]
        · exact h

private lemma coupledTruthRun_support_dominance (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (l : List (ℝ≥0 × FwdEdge G)) (st : V → FreshNodeState)
      (μ : PMF ((V → Option Bool) × (V → Option Bool))),
      (∀ q ∈ μ.support, ∀ w, (q.1 w = none ↔ q.2 w = none) ∧
        (q.1 w = some true → q.2 w = some true)) →
      ∀ q ∈ (coupledTruthRun G p hp0 hp1 l st μ).support,
        ∀ w, (q.1 w = none ↔ q.2 w = none) ∧ (q.1 w = some true → q.2 w = some true)
  | [], _, μ, hμ => fun q hq ↦ hμ q hq
  | ⟨τ, e⟩ :: rest, st, μ, hμ => by
    refine coupledTruthRun_support_dominance p hp0 hp1 rest _ _ ?_
    refine fwdEdge_cases G (P := fun e ↦
      ∀ q ∈ (coupledTruthStep G p hp0 hp1 st μ (τ, e)).support,
        ∀ w, (q.1 w = none ↔ q.2 w = none) ∧ (q.1 w = some true → q.2 w = some true)) ?_ ?_ e
    · intro v q hq w
      simp only [coupledTruthStep, FwdEdge.fromSource_val] at hq
      split_ifs at hq with hcond
      · rw [PMF.mem_support_bind_iff] at hq
        rcases hq with ⟨q₀, hq₀, hqb⟩
        rw [PMF.mem_support_map_iff] at hqb
        rcases hqb with ⟨b, _, rfl⟩
        by_cases hwv : w = v
        · subst hwv
          simp [Function.update_self]
        · simp only [Function.update_of_ne hwv]
          exact hμ q₀ hq₀ w
      · exact hμ q hq w
    · intro u v hxy q hq w
      simp only [coupledTruthStep, FwdEdge.internal_val] at hq
      split_ifs at hq with hcond heq
      · rw [PMF.mem_support_bind_iff] at hq
        rcases hq with ⟨q₀, hq₀, hqb⟩
        rw [PMF.mem_support_map_iff] at hqb
        rcases hqb with ⟨b, _, rfl⟩
        have hnone_u : q₀.1 u = none ↔ q₀.2 u = none := (hμ q₀ hq₀ u).1
        cases hq1u : q₀.1 u with
        | none =>
          have hq2u : q₀.2 u = none := hnone_u.mp hq1u
          simp only [hq2u]
          exact hμ q₀ hq₀ w
        | some tu₁ =>
          cases hq2u : q₀.2 u with
          | none =>
            have hcontr := hq1u.symm.trans (hnone_u.mpr hq2u)
            contradiction
          | some tu₂ =>
            by_cases hwv : w = v
            · subst hwv
              simp only [Function.update_self, Option.some.injEq, Bool.and_eq_true]
              refine ⟨by simp, fun ⟨h1, h2⟩ ↦ ?_⟩
              subst h1 h2
              have hq2t : q₀.2 u = some true := (hμ q₀ hq₀ u).2 hq1u
              rw [hq2u, Option.some.injEq] at hq2t
              simp [hq2t]
            · simp only [Function.update_of_ne hwv]
              exact hμ q₀ hq₀ w
      · rw [PMF.mem_support_bind_iff] at hq
        rcases hq with ⟨q₀, hq₀, hqb⟩
        rw [PMF.mem_support_map_iff] at hqb
        rcases hqb with ⟨b, _, rfl⟩
        by_cases hwv : w = v
        · subst hwv
          simp only [Function.update_self]
          refine ⟨?_, fun hw1 ↦ ?_⟩
          · cases hq1w : q₀.1 w with
            | none =>
              have hq2w : q₀.2 w = none := (hμ q₀ hq₀ w).1.mp hq1w
              simp [hq2w]
            | some tv1 =>
              have hq2w_ne : q₀.2 w ≠ none := fun h ↦ by
                have hcontr := hq1w.symm.trans ((hμ q₀ hq₀ w).1.mpr h)
                contradiction
              obtain ⟨tv2, hq2w⟩ := Option.ne_none_iff_exists'.mp hq2w_ne
              cases hq2u : q₀.2 u <;> simp [hq2w]
          · have h2 := (hμ q₀ hq₀ w).2 hw1
            rw [h2]
            cases hq₂u : q₀.2 u <;> simp
        · simp only [Function.update_of_ne hwv]
          exact hμ q₀ hq₀ w
      · exact hμ q hq w

private def optTimeVal {M : ℕ} (t : Fin M → ℝ≥0) : Option (Fin M) → ℝ
  | none => 0
  | some i => (t i : ℝ)

private lemma optTimeVal_lt_congr {M : ℕ} (t₁ t₂ : Fin M → ℝ≥0)
    (hz : ∀ idx, decide (t₁ idx = 0) = decide (t₂ idx = 0))
    (hcmp : ∀ i j, decide (t₁ i ≤ t₁ j) = decide (t₂ i ≤ t₂ j))
    (o₁ o₂ : Option (Fin M)) :
    (optTimeVal t₁ o₁ < optTimeVal t₁ o₂) ↔ (optTimeVal t₂ o₁ < optTimeVal t₂ o₂) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp [optTimeVal]
    | some j =>
      simp only [optTimeVal, NNReal.coe_pos, pos_iff_ne_zero]
      exact not_congr (by simpa [decide_eq_decide] using hz j)
  | some i =>
    cases o₂ with
    | none => simp [optTimeVal]
    | some j =>
      simp only [optTimeVal, NNReal.coe_lt_coe]
      have hc12 := hcmp i j
      have hc21 := hcmp j i
      simp only [decide_eq_decide] at hc12 hc21
      constructor <;> intro h
      · refine lt_of_le_of_ne (hc12.mp h.le) fun heq ↦ ?_
        exact h.ne (le_antisymm h.le (hc21.mpr (heq ▸ le_rfl)))
      · refine lt_of_le_of_ne (hc12.mpr h.le) fun heq ↦ ?_
        exact h.ne (le_antisymm h.le (hc21.mp (heq ▸ le_rfl)))

private lemma optTimeVal_pos_and_eq_congr {M : ℕ} (t₁ t₂ : Fin M → ℝ≥0)
    (hz : ∀ idx, decide (t₁ idx = 0) = decide (t₂ idx = 0))
    (hcmp : ∀ i j, decide (t₁ i ≤ t₁ j) = decide (t₂ i ≤ t₂ j))
    (o₁ o₂ : Option (Fin M)) :
    (0 < optTimeVal t₁ o₁ ∧ optTimeVal t₁ o₁ = optTimeVal t₁ o₂) ↔
      (0 < optTimeVal t₂ o₁ ∧ optTimeVal t₂ o₁ = optTimeVal t₂ o₂) := by
  cases o₁ with
  | none => simp [optTimeVal]
  | some i =>
    cases o₂ with
    | none =>
      simp only [optTimeVal, NNReal.coe_pos, NNReal.coe_eq_zero]
      exact iff_of_false (fun h ↦ h.1.ne' h.2) (fun h ↦ h.1.ne' h.2)
    | some j =>
      simp only [optTimeVal, NNReal.coe_pos, pos_iff_ne_zero, ne_eq, NNReal.coe_inj]
      have hzi := hz i
      have hcij := hcmp i j
      have hcji := hcmp j i
      simp only [decide_eq_decide] at hzi hcij hcji
      rw [not_congr hzi]
      exact and_congr Iff.rfl (by simp only [le_antisymm_iff, hcij, hcji])

private lemma coupledTruthRun_congr_order (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {M : ℕ}
    (t₁ t₂ : Fin M → ℝ≥0)
    (hz : ∀ idx, decide (t₁ idx = 0) = decide (t₂ idx = 0))
    (hcmp : ∀ i j, decide (t₁ i ≤ t₁ j) = decide (t₂ i ≤ t₂ j))
    (es : Fin M → FwdEdge G) :
    ∀ (idxList : List (Fin M))
      (st₁ st₂ : V → FreshNodeState)
      (orig : V → Option (Fin M)),
      (∀ v, (st₁ v).1 = optTimeVal t₁ (orig v) ∧
            (st₂ v).1 = optTimeVal t₂ (orig v) ∧
            (st₁ v).2 = (st₂ v).2) →
      ∀ μ,
        coupledTruthRun G p hp0 hp1 (idxList.map fun k ↦ (t₁ k, es k)) st₁ μ =
          coupledTruthRun G p hp0 hp1 (idxList.map fun k ↦ (t₂ k, es k)) st₂ μ
  | [], _, _, _, _, _ => rfl
  | k :: rest, st₁, st₂, orig, hinv, μ => by
    have hcond_src : ∀ v, ((st₁ v).1 < (t₁ k : ℝ)) ↔ ((st₂ v).1 < (t₂ k : ℝ)) := fun v ↦ by
      rw [(hinv v).1, (hinv v).2.1]
      exact optTimeVal_lt_congr t₁ t₂ hz hcmp (orig v) (some k)
    have hcond_int : ∀ u v, ((st₁ v).1 < (st₁ u).1) ↔ ((st₂ v).1 < (st₂ u).1) := fun u v ↦ by
      rw [(hinv v).1, (hinv u).1, (hinv v).2.1, (hinv u).2.1]
      exact optTimeVal_lt_congr t₁ t₂ hz hcmp (orig v) (orig u)
    have hstep_same :
        coupledTruthStep G p hp0 hp1 st₁ μ (t₁ k, es k) =
          coupledTruthStep G p hp0 hp1 st₂ μ (t₂ k, es k) := by
      refine fwdEdge_cases G (P := fun e ↦
        coupledTruthStep G p hp0 hp1 st₁ μ (t₁ k, e) =
          coupledTruthStep G p hp0 hp1 st₂ μ (t₂ k, e)) ?_ ?_ (es k)
      · intro v
        simp only [coupledTruthStep, FwdEdge.fromSource_val]
        by_cases h1 : (st₁ v).1 < (t₁ k : ℝ)
        · rw [ite_eq_left h1, ite_eq_left ((hcond_src v).mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt (hcond_src v).mpr h1)]
      · intro u v _
        simp only [coupledTruthStep, FwdEdge.internal_val]
        have heq_uv : (0 < (st₁ v).1 ∧ (st₁ v).1 = (st₁ u).1) ↔
            (0 < (st₂ v).1 ∧ (st₂ v).1 = (st₂ u).1) := by
          rw [(hinv v).1, (hinv u).1, (hinv v).2.1, (hinv u).2.1]
          exact optTimeVal_pos_and_eq_congr t₁ t₂ hz hcmp (orig v) (orig u)
        by_cases h1 : (st₁ v).1 < (st₁ u).1
        · rw [ite_eq_left h1, ite_eq_left ((hcond_int u v).mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt (hcond_int u v).mpr h1)]
          by_cases h2 : 0 < (st₁ v).1 ∧ (st₁ v).1 = (st₁ u).1
          · rw [ite_eq_left h2, ite_eq_left (heq_uv.mp h2)]
          · rw [ite_eq_right h2, ite_eq_right (mt heq_uv.mpr h2)]
    rw [List.map_cons, coupledTruthRun, List.map_cons, coupledTruthRun, hstep_same]
    let orig' : V → Option (Fin M) := fun w ↦
      match (es k).val with
      | (none, some v) =>
        if (st₁ v).1 < (t₁ k : ℝ) then (if w = v then some k else orig w) else orig w
      | (some u, some v) =>
        if (st₁ v).1 < (st₁ u).1 then (if w = v then orig u else orig w) else orig w
      | _ => orig w
    refine coupledTruthRun_congr_order p hp0 hp1 t₁ t₂ hz hcmp es rest
      (freshStep G st₁ (t₁ k, es k)) (freshStep G st₂ (t₂ k, es k)) orig' ?_ _
    intro w
    refine fwdEdge_cases G (P := fun e ↦
      (freshStep G st₁ (t₁ k, e) w).1 =
        optTimeVal t₁ (match e.val with
          | (none, some v) =>
            if (st₁ v).1 < (t₁ k : ℝ) then (if w = v then some k else orig w) else orig w
          | (some u, some v) =>
            if (st₁ v).1 < (st₁ u).1 then (if w = v then orig u else orig w) else orig w
          | _ => orig w) ∧
      (freshStep G st₂ (t₂ k, e) w).1 =
        optTimeVal t₂ (match e.val with
          | (none, some v) =>
            if (st₁ v).1 < (t₁ k : ℝ) then (if w = v then some k else orig w) else orig w
          | (some u, some v) =>
            if (st₁ v).1 < (st₁ u).1 then (if w = v then orig u else orig w) else orig w
          | _ => orig w) ∧
      (freshStep G st₁ (t₁ k, e) w).2 = (freshStep G st₂ (t₂ k, e) w).2) ?_ ?_ (es k)
    · intro v
      simp only [FwdEdge.fromSource_val, freshStep_fromSource]
      by_cases h1 : (st₁ v).1 < (t₁ k : ℝ)
      · have h2 := (hcond_src v).mp h1
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1]
        by_cases hw : w = v
        · subst hw; simp [Function.update_self, optTimeVal]
        · simp only [ite_eq_right hw, Function.update_of_ne hw]
          exact hinv w
      · have h2 : ¬ (st₂ v).1 < (t₂ k : ℝ) := mt (hcond_src v).mpr h1
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1]
        exact hinv w
    · intro u v hxy
      simp only [FwdEdge.internal_val, freshStep_internal]
      by_cases h1 : (st₁ v).1 < (st₁ u).1
      · have h2 := (hcond_int u v).mp h1
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1]
        by_cases hw : w = v
        · subst hw
          simp only [Function.update_self]
          exact ⟨(hinv u).1, (hinv u).2.1, congrArg (· + 1) (hinv u).2.2⟩
        · simp only [ite_eq_right hw, Function.update_of_ne hw]
          exact hinv w
      · have h2 : ¬ (st₂ v).1 < (st₂ u).1 := mt (hcond_int u v).mpr h1
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1]
        exact hinv w

end CoupledTruthDynamics

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Conditional probability that node `i` holds truthful information at time `t` in the
Kaswan--Ulukus "truth prevails" model given Poisson realization `η`. -/
noncomputable def truthPrevailsQualityCondProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : V) (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) : ℝ :=
  (((coupledTruthRun G p hp0 hp1 (orderedTimedEvents G t η) freshInit
    (PMF.pure (fun _ ↦ none, fun _ ↦ none))).map (·.2 i)) (some true)).toReal

lemma truthPrevailsQualityCondProb_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : V) (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    truthPrevailsQualityCondProb G p hp0 hp1 i t η =
      (((coupledTruthRun G p hp0 hp1 (orderedTimedEvents G t η) freshInit
        (PMF.pure (fun _ ↦ none, fun _ ↦ none))).map (·.2 i)) (some true)).toReal := (rfl)

theorem forwardQualityCondProb_misinfo_le_truthPrevails {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : V) (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    forwardQualityCondProb G (misinfoChain p hp0 hp1) i t η (some 0) ≤
      truthPrevailsQualityCondProb G p hp0 hp1 i t η := by
  let μ_c := coupledTruthRun G p hp0 hp1 (orderedTimedEvents G t η) freshInit
    (PMF.pure (fun _ ↦ none, fun _ ↦ none))
  have hfst : μ_c.map Prod.fst =
      (freshQualityStatePMF G (misinfoChain p hp0 hp1) (orderedTimedEvents G t η)).map
        (fun x v ↦ (x v).map (fun s ↦ decide (s = 0))) := by
    refine coupledTruthRun_fst_eq_freshQuality G p hp0 hp1 _ _ _ _ ?_
    rw [PMF.pure_map, PMF.pure_map]
    rfl
  have hdom : ∀ q ∈ μ_c.support, q.1 i = some true → q.2 i = some true := fun q hq ↦
    (coupledTruthRun_support_dominance G p hp0 hp1 _ _ _ (fun q0 hq0 w ↦ by
      rw [PMF.mem_support_iff] at hq0
      have h0 : q0 = (fun _ ↦ none, fun _ ↦ none) := by
        by_contra hne
        exact hq0 (PMF.pure_apply_of_ne _ _ hne)
      subst h0
      simp) q hq i).2
  have h1 : forwardQualityCondProb G (misinfoChain p hp0 hp1) i t η (some 0) =
      ((μ_c.map (·.1 i)) (some true)).toReal := by
    rw [forwardQualityCondProb_some]
    have hmar : (if 0 < (freshRun G (orderedTimedEvents G t η) freshInit i).1 then
        (misinfoChain p hp0 hp1).qualityDist 0
          (freshRun G (orderedTimedEvents G t η) freshInit i).2 0 else 0) =
        (((freshQualityStatePMF G (misinfoChain p hp0 hp1) (orderedTimedEvents G t η)).map
          (· i)) (some 0)).toReal := by
      rw [freshQualityStatePMF_marginal_apply_some]
      split_ifs
      · exact (ENNReal.toReal_ofReal ((misinfoChain p hp0 hp1).qualityDist_nonneg 0 _ 0)).symm
      · simp
    rw [hmar]
    congr 1
    have hm1 : (μ_c.map Prod.fst).map (· i) = μ_c.map (·.1 i) := by rw [PMF.map_comp]; rfl
    rw [← hm1, hfst, PMF.map_comp, PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun x ↦ ?_
    cases hxi : x i with
    | none => simp [hxi]
    | some s => fin_cases s <;> simp [hxi]
  rw [h1, truthPrevailsQualityCondProb_def]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun q ↦ ?_
  by_cases hq : μ_c q = 0
  · simp [hq]
  · have hq_mem : q ∈ μ_c.support := (PMF.mem_support_iff _ _).mpr hq
    by_cases h1t : some true = q.1 i
    · have h2t := hdom q hq_mem h1t.symm
      rw [ite_eq_left h1t, ite_eq_left h2t.symm]
    · simp [h1t]

/-- Marginal probability that node `i` holds truthful information at time `t` in the Kaswan--Ulukus
"truth prevails" model under `forwardPoissonMeasure G rate`. -/
noncomputable def truthPrevailsTruthfulProb (rate p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : V) (t : ℝ≥0) : ℝ :=
  ∫ η, truthPrevailsQualityCondProb G p hp0 hp1 i t η ∂(forwardPoissonMeasure G rate)

lemma truthPrevailsTruthfulProb_def (rate p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : V) (t : ℝ≥0) :
    truthPrevailsTruthfulProb G rate p hp0 hp1 i t =
      ∫ η, truthPrevailsQualityCondProb G p hp0 hp1 i t η ∂(forwardPoissonMeasure G rate) := (rfl)

private lemma measurable_truthPrevailsQualityCondProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : V) (t : ℝ≥0) :
    Measurable fun η : FwdEdge G → Measure ℝ≥0 ↦
      truthPrevailsQualityCondProb G p hp0 hp1 i t η := by
  let f : List (ℝ≥0 × FwdEdge G) → ℝ := fun l ↦
    (((coupledTruthRun G p hp0 hp1 l freshInit
      (PMF.pure (fun _ ↦ none, fun _ ↦ none))).map (·.2 i)) (some true)).toReal
  have hfun : (fun η : FwdEdge G → Measure ℝ≥0 ↦
      truthPrevailsQualityCondProb G p hp0 hp1 i t η) =
      fun η ↦ f (orderedChannelEventsOn 0 t η) := by
    funext η
    rw [truthPrevailsQualityCondProb_def, orderedTimedEvents_def,
      orderedChannelEventsOn_fwdEdge_eq G 0 t η]
  rw [hfun]
  refine measurable_comp_orderedChannelEventsOn_of_order f 0 t fun l₁ l₂ hlen hsnd hz hcmp ↦ ?_
  have hl1 : (List.finRange l₁.length).map (fun k ↦ (l₁[k].1, l₁[k].2)) = l₁ := by
    apply List.ext_getElem
    · simp
    · intro n hn _; simp
  have hl2 : (List.finRange l₁.length).map (fun k ↦ (l₂[k.cast hlen].1, l₁[k].2)) = l₂ := by
    apply List.ext_getElem
    · simp [hlen]
    · intro n hn _
      have hsnd_n : l₁[n].2 = l₂[n].2 := by
        have hq := congrArg (fun l : List (FwdEdge G) ↦ l[n]?) hsnd
        simp only [List.getElem?_eq_getElem (by simpa using hn : n < (l₁.map Prod.snd).length),
          List.getElem?_eq_getElem (by simpa [hlen] using hn : n < (l₂.map Prod.snd).length),
          List.getElem_map, Option.some.injEq] at hq
        exact hq
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.getElem_fin]
      exact Prod.ext rfl hsnd_n
  have hrun := coupledTruthRun_congr_order G p hp0 hp1
    (fun k ↦ l₁[k].1) (fun k ↦ l₂[k.cast hlen].1) hz hcmp (fun k ↦ l₁[k].2)
    (List.finRange l₁.length) freshInit freshInit (fun _ ↦ none)
    (fun _ ↦ ⟨rfl, rfl, rfl⟩) (PMF.pure (fun _ ↦ none, fun _ ↦ none))
  rw [hl1, hl2] at hrun
  dsimp only [f]
  rw [hrun]

private lemma integrable_truthPrevailsQualityCondProb (rate p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : V) (t : ℝ≥0) :
    Integrable (fun η ↦ truthPrevailsQualityCondProb G p hp0 hp1 i t η)
      (forwardPoissonMeasure G rate) := by
  refine Integrable.of_bound
    (measurable_truthPrevailsQualityCondProb G p hp0 hp1 i t).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun η ↦ ?_
  rw [truthPrevailsQualityCondProb_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one

/-- **Footnote 1 (Section II-B, line 150, continuous-time stochastic dominance)**:
for every gossip network $G$, rate $\lambda > 0$, truthfulness probability $p \in [0, 1]$, vertex
$i$, and time $t \ge 0$, the marginal probability that node $i$ holds truthful information at time
$t$ under `forwardPoissonMeasure G rate` in our "timeliness prevails" model is bounded above by the
corresponding probability in the coupled Kaswan--Ulukus "truth prevails" model. -/
theorem forwardTruthfulProb_le_truthPrevailsTruthfulProb (rate : ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (i : V) (t : ℝ≥0) :
    forwardQualityProb G rate (misinfoChain p hp0 hp1) i t (some 0) ≤
      truthPrevailsTruthfulProb G rate p hp0 hp1 i t := by
  rw [forwardQualityProb_def, truthPrevailsTruthfulProb_def]
  exact integral_mono (integrable_forwardQualityCondProb G rate (misinfoChain p hp0 hp1) i t _)
    (integrable_truthPrevailsQualityCondProb G rate p hp0 hp1 i t)
    (forwardQualityCondProb_misinfo_le_truthPrevails G hp0 hp1 i t)

end ContinuousTimeFootnote1

end Papers.arxiv_2501_13086
