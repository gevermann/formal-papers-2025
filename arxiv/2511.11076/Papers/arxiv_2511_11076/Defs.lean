module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.BirthDeathScale
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Definitions for Birth-and-Death Continuous-Time Random Walks

Core definitions for non-Markov birth-and-death continuous-time random walks (CTRWs) on
$\mathbb{N}_0 = \{0, 1, 2, \dots\}$, following Sections 2 and 3 of Pilipenko and Tkachenko
(`arXiv:2511.11076`).

## Main declarations

* `BirthDeathRatesValid`, `WaitingLawsValid`: standing admissibility conditions on the embedded
  birth-and-death transition probabilities $p_i, q_i$ and positive waiting-time laws
  $\tau_i^+, \tau_i^-$.
* `ctrwStepDuration`, `ctrwJumpTime`, `ctrwPath`: jump durations $\tau^k$, jump epochs $T_k$,
  and the right-continuous piecewise-constant continuous-time random walk $X(t)$ valued in
  $\mathbb{N}_0 \cup \{\infty\}$ (`WithTop ℕ`).
* `chainHitStep`, `ctrwHitTime`, `ctrwExplosionTime`: discrete hitting steps $\varkappa_n$,
  continuous hitting times $\sigma_n$, and the moment of explosion $\sigma_\infty$.
* `IsBirthDeathCTRW`: distributional specification of a birth-and-death CTRW on an arbitrary
  probability space $(\Omega, \mathcal{F}, \mathsf{P})$.
* `CanonicalCtrwSpace`, `canonicalCtrwMeasure`, `ImplodesFromInfty`: canonical product-space
  realization and the tail-uniform implosion definition.
* `scaleStep`, `jumpLaplace`, `jumpLaplaceDefect`, `speedMeasure`: the canonical scale
  increments $\delta_k$, Laplace transform defect $\Phi_i = 1 - \mathsf{E}\mathrm{e}^{-\tau_i}$,
  and speed measure weights $\nu_i$.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex`:
* `\label{def of X}` (Definition 2.1): `ctrwStepDuration`, `ctrwJumpTime`, `ctrwPath`.
* `\label{def of moment of exp}` (Definition 2.2): `ctrwHitTime`, `ctrwExplosionTime`.
* Definition 2.3 (lines 164–169): `ImplodesFromInfty`.
* `\label{eqn: delta}` and `\label{eqn: nu}`: `scaleStep`, `jumpLaplace`, `jumpLaplaceDefect`,
  `speedMeasure`.

-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11076

/-! ### 1. Standing Parameter Conditions -/

/-- Standing admissibility condition on the right-jump probabilities `p : ℕ → ℝ` of a
birth-and-death Markov chain on `ℕ`: `p 0 = 1` (reflecting barrier at `0`) and
`0 < p i < 1` for every `i ≥ 1`, with left-jump probability `q i = 1 - p i`. -/
def BirthDeathRatesValid (p : ℕ → ℝ) : Prop :=
  p 0 = 1 ∧ ∀ i : ℕ, 1 ≤ i → 0 < p i ∧ p i < 1

/-- Unfolding lemma for `BirthDeathRatesValid`. -/
lemma birthDeathRatesValid_def (p : ℕ → ℝ) :
    BirthDeathRatesValid p = (p 0 = 1 ∧ ∀ i : ℕ, 1 ≤ i → 0 < p i ∧ p i < 1) := rfl

/-- Standing admissibility condition on the right and left waiting-time distributions
`μPlus μMinus : ℕ → Measure ℝ`: every `μPlus i` and `μMinus i` is a probability measure
supported on `(0, ∞)`. -/
def WaitingLawsValid (μPlus μMinus : ℕ → Measure ℝ) : Prop :=
  (∀ i : ℕ, IsProbabilityMeasure (μPlus i)) ∧
    (∀ i : ℕ, IsProbabilityMeasure (μMinus i)) ∧
    (∀ i : ℕ, μPlus i (Ioi 0) = 1) ∧
    (∀ i : ℕ, μMinus i (Ioi 0) = 1)

/-- Unfolding lemma for `WaitingLawsValid`. -/
lemma waitingLawsValid_def (μPlus μMinus : ℕ → Measure ℝ) :
    WaitingLawsValid μPlus μMinus =
      ((∀ i : ℕ, IsProbabilityMeasure (μPlus i)) ∧
        (∀ i : ℕ, IsProbabilityMeasure (μMinus i)) ∧
        (∀ i : ℕ, μPlus i (Ioi 0) = 1) ∧
        (∀ i : ℕ, μMinus i (Ioi 0) = 1)) := rfl

/-! ### 2. Jump Epochs, Continuous-Time Random Walk, and Hitting Times -/

section ProcessDefs

variable {Ω : Type*}

/-- The `k`-th step waiting time `τ^k`: equals `τPlus i k` when `X k = i` and `X (k + 1) = i + 1`,
and `τMinus i k` otherwise (in particular when `X k = i` and `X (k + 1) = i - 1`). -/
noncomputable def ctrwStepDuration (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  if X (k + 1) ω = X k ω + 1 then τPlus (X k ω) k ω else τMinus (X k ω) k ω

/-- Unfolding equation for `ctrwStepDuration`. -/
lemma ctrwStepDuration_def (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ctrwStepDuration X τPlus τMinus k ω =
      if X (k + 1) ω = X k ω + 1 then τPlus (X k ω) k ω else τMinus (X k ω) k ω := rfl

/-- The `k`-th jump epoch `T_k = ∑_{j < k} τ^j`, with `T_0 = 0` and `T_{k+1} = T_k + τ^k`. -/
noncomputable def ctrwJumpTime (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, ctrwStepDuration X τPlus τMinus j ω

/-- Unfolding equation for `ctrwJumpTime`. -/
lemma ctrwJumpTime_def (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ctrwJumpTime X τPlus τMinus k ω =
      ∑ j ∈ Finset.range k, ctrwStepDuration X τPlus τMinus j ω := rfl

@[simp]
lemma ctrwJumpTime_zero (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    ctrwJumpTime X τPlus τMinus 0 ω = 0 := by
  simp [ctrwJumpTime_def]

@[simp]
lemma ctrwJumpTime_succ (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ctrwJumpTime X τPlus τMinus (k + 1) ω =
      ctrwJumpTime X τPlus τMinus k ω + ctrwStepDuration X τPlus τMinus k ω := by
  simp [ctrwJumpTime_def, Finset.sum_range_succ]

/-- The continuous-time random walk `X(t)` (`t ≥ 0`) valued in `WithTop ℕ = ℕ ∪ {∞}`:
equals `X k` on `[T_k, T_{k+1})` and `⊤` (`∞`) at or after explosion (or for `t < 0`). -/
noncomputable def ctrwPath (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ)
    (t : ℝ) (ω : Ω) : WithTop ℕ := by
  classical
  exact if h : 0 ≤ t ∧ ∃ k : ℕ, ctrwJumpTime X τPlus τMinus k ω ≤ t ∧
      t < ctrwJumpTime X τPlus τMinus (k + 1) ω then
    (X (Classical.choose h.2) ω : WithTop ℕ)
  else ⊤

/-- Discrete hitting step `ϰ_n = inf {k ≥ 0 | X_k = n}` in `WithTop ℕ`. -/
noncomputable def chainHitStep (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : WithTop ℕ :=
  sInf {m : WithTop ℕ | ∃ k : ℕ, (k : WithTop ℕ) = m ∧ X k ω = n}

/-- Definitional expansion of `chainHitStep`. -/
lemma chainHitStep_def (X : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    chainHitStep X n ω = sInf {m : WithTop ℕ | ∃ k : ℕ, (k : WithTop ℕ) = m ∧ X k ω = n} := rfl

/-- First continuous hitting time `σ_n = inf {t ≥ 0 | X(t) = n}` in `ℝ≥0∞`. -/
noncomputable def ctrwHitTime (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r = t ∧
    ctrwPath X τPlus τMinus r ω = (n : WithTop ℕ)}

/-- Definitional expansion of `ctrwHitTime`. -/
lemma ctrwHitTime_def (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ctrwHitTime X τPlus τMinus n ω =
      sInf {t : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r = t ∧
        ctrwPath X τPlus τMinus r ω = (n : WithTop ℕ)} := rfl

/-- The moment of explosion `σ_∞ = lim_{n → ∞} σ_n` in `ℝ≥0∞`. -/
noncomputable def ctrwExplosionTime (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ)
    (ω : Ω) : ℝ≥0∞ :=
  liminf (fun n : ℕ ↦ ctrwHitTime X τPlus τMinus n ω) atTop

/-- Definitional expansion of `ctrwExplosionTime`. -/
lemma ctrwExplosionTime_def (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    ctrwExplosionTime X τPlus τMinus ω =
      liminf (fun n : ℕ ↦ ctrwHitTime X τPlus τMinus n ω) atTop := rfl

end ProcessDefs

/-! ### 3. Basic Deterministic Path and Hitting-Time Lemmas -/

section DeterministicPath

variable {Ω : Type*} {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ} {ω : Ω}

lemma ctrwStepDuration_pos (hpos : ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω) (k : ℕ) :
    0 < ctrwStepDuration X τPlus τMinus k ω := by
  rw [ctrwStepDuration_def]
  split_ifs
  · exact (hpos (X k ω) k).1
  · exact (hpos (X k ω) k).2

lemma ctrwJumpTime_strictMono (hpos : ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω) :
    StrictMono (fun k : ℕ ↦ ctrwJumpTime X τPlus τMinus k ω) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [ctrwJumpTime_succ]
    linarith [ctrwStepDuration_pos (X := X) hpos k]

lemma ctrwJumpTime_nonneg (hpos : ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω) (k : ℕ) :
    0 ≤ ctrwJumpTime X τPlus τMinus k ω := by
  simpa using (ctrwJumpTime_strictMono (X := X) hpos).monotone (Nat.zero_le k)

/-- On `[T_k, T_{k+1})`, `ctrwPath` takes the value `(X k ω : WithTop ℕ)`. -/
lemma ctrwPath_of_mem_Ico (hpos : ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω)
    {k : ℕ} {t : ℝ}
    (ht1 : ctrwJumpTime X τPlus τMinus k ω ≤ t)
    (ht2 : t < ctrwJumpTime X τPlus τMinus (k + 1) ω) :
    ctrwPath X τPlus τMinus t ω = (X k ω : WithTop ℕ) := by
  classical
  have ht0 : 0 ≤ t := (ctrwJumpTime_nonneg (X := X) hpos k).trans ht1
  have hex : ∃ j : ℕ, ctrwJumpTime X τPlus τMinus j ω ≤ t ∧
      t < ctrwJumpTime X τPlus τMinus (j + 1) ω := ⟨k, ht1, ht2⟩
  have hcond : 0 ≤ t ∧ ∃ j : ℕ, ctrwJumpTime X τPlus τMinus j ω ≤ t ∧
      t < ctrwJumpTime X τPlus τMinus (j + 1) ω := ⟨ht0, hex⟩
  unfold ctrwPath
  split_ifs
  congr 1
  let j : ℕ := Classical.choose hcond.2
  have hspec := Classical.choose_spec hcond.2
  have hsm := ctrwJumpTime_strictMono (X := X) hpos
  have h1 : j < k + 1 := hsm.lt_iff_lt.mp (hspec.1.trans_lt ht2)
  have h2 : k < j + 1 := hsm.lt_iff_lt.mp (ht1.trans_lt hspec.2)
  have hjk : j = k := by omega
  exact congrArg (fun m ↦ X m ω) hjk

/-- At `t = 0`, `ctrwPath` equals the initial state `X 0 ω`. -/
lemma ctrwPath_zero (hpos : ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω) :
    ctrwPath X τPlus τMinus 0 ω = (X 0 ω : WithTop ℕ) :=
  ctrwPath_of_mem_Ico hpos (by simp) (by
    rw [ctrwJumpTime_succ X τPlus τMinus 0 ω, ctrwJumpTime_zero, zero_add]
    exact ctrwStepDuration_pos (X := X) hpos 0)

/-- If `t ≥ T_k` for all `k`, then `ctrwPath` equals `⊤` (`∞`). -/
lemma ctrwPath_eq_top_of_forall_ge {t : ℝ}
    (hge : ∀ k : ℕ, ctrwJumpTime X τPlus τMinus k ω ≤ t) :
    ctrwPath X τPlus τMinus t ω = ⊤ := by
  classical
  unfold ctrwPath
  split_ifs with h
  · rcases h with ⟨_, k, _, hlt⟩
    exact absurd (hge (k + 1)) (not_le_of_gt hlt)
  · rfl

/-- If `ctrwPath X τPlus τMinus r ω = (n : WithTop ℕ)` with `0 ≤ r`, then there exists `k`
such that `X k ω = n` and `ctrwJumpTime X τPlus τMinus k ω ≤ r`. -/
lemma exists_step_of_ctrwPath_eq_coe {r : ℝ} {n : ℕ}
    (h : ctrwPath X τPlus τMinus r ω = (n : WithTop ℕ)) :
    ∃ k : ℕ, X k ω = n ∧ ctrwJumpTime X τPlus τMinus k ω ≤ r := by
  classical
  unfold ctrwPath at h
  split_ifs at h with hcond
  · exact ⟨Classical.choose hcond.2, WithTop.coe_eq_coe.mp h, (Classical.choose_spec hcond.2).1⟩
  · exact absurd h WithTop.top_ne_coe

/-- The continuous hitting time `σ_n` equals `T_{ϰ_n}` (and `⊤` if `ϰ_n = ⊤`). -/
theorem ctrwHitTime_eq_jumpTime_chainHitStep
    (hpos : ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω) (n : ℕ) :
    ctrwHitTime X τPlus τMinus n ω =
      match chainHitStep X n ω with
      | ⊤ => ⊤
      | (m : ℕ) => ENNReal.ofReal (ctrwJumpTime X τPlus τMinus m ω) := by
  let S_step : Set (WithTop ℕ) := {m : WithTop ℕ | ∃ k : ℕ, (k : WithTop ℕ) = m ∧ X k ω = n}
  let S_time : Set ℝ≥0∞ := {t : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ENNReal.ofReal r = t ∧
    ctrwPath X τPlus τMinus r ω = (n : WithTop ℕ)}
  change sInf S_time = match sInf S_step with | ⊤ => ⊤ | (m : ℕ) => _
  cases hstep : sInf S_step with
  | top =>
    have hemp : S_time = ∅ := by
      ext t
      simp only [S_time, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro r _ _ hpath
      obtain ⟨k, hk, _⟩ := exists_step_of_ctrwPath_eq_coe hpath
      have hmem : (k : WithTop ℕ) ∈ S_step := ⟨k, rfl, hk⟩
      have hle : sInf S_step ≤ (k : WithTop ℕ) := sInf_le hmem
      rw [hstep] at hle
      exact not_le_of_gt (WithTop.coe_lt_top k) hle
    rw [hemp, sInf_empty]
  | coe m =>
    have hm_mem : (m : WithTop ℕ) ∈ S_step := by
      have hne : S_step.Nonempty := by
        by_contra! hemp
        rw [hemp, sInf_empty] at hstep
        exact WithTop.top_ne_coe hstep
      have hmem' := csInf_mem hne
      rw [hstep] at hmem'
      exact hmem'
    obtain ⟨k₀, hk₀_eq, hk₀_val⟩ := hm_mem
    have hk₀m : k₀ = m := WithTop.coe_eq_coe.mp hk₀_eq
    subst hk₀m
    apply le_antisymm
    · refine sInf_le ⟨ctrwJumpTime X τPlus τMinus k₀ ω,
        ctrwJumpTime_nonneg hpos k₀, rfl, ?_⟩
      rw [ctrwPath_of_mem_Ico hpos le_rfl (by
        rw [ctrwJumpTime_succ X τPlus τMinus k₀ ω]
        linarith [ctrwStepDuration_pos (X := X) hpos k₀]), hk₀_val]
    · refine le_sInf fun t ht ↦ ?_
      obtain ⟨r, hr0, rfl, hpath⟩ := ht
      obtain ⟨k, hk_val, hk_le⟩ := exists_step_of_ctrwPath_eq_coe hpath
      have hmk : k₀ ≤ k := WithTop.coe_le_coe.mp (hstep ▸ sInf_le ⟨k, rfl, hk_val⟩)
      exact ENNReal.ofReal_le_ofReal
        (((ctrwJumpTime_strictMono hpos).monotone hmk).trans hk_le)

/-- Nearest-neighbor property for a trajectory `x : ℕ → ℕ`. -/
def IsNearestNeighborPath (x : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, x (k + 1) = x k + 1 ∨ x (k + 1) + 1 = x k

/-- Definitional expansion of `IsNearestNeighborPath`. -/
lemma isNearestNeighborPath_def (x : ℕ → ℕ) :
    IsNearestNeighborPath x =
      (∀ k : ℕ, x (k + 1) = x k + 1 ∨ x (k + 1) + 1 = x k) := rfl

/-- Characterization of `IsNearestNeighborPath`. -/
lemma isNearestNeighborPath_iff (x : ℕ → ℕ) :
    IsNearestNeighborPath x ↔
      ∀ k : ℕ, x (k + 1) = x k + 1 ∨ x (k + 1) + 1 = x k := Iff.rfl

/-- For a nearest-neighbor path starting at `x 0 ≤ n`, hitting `n + 1` requires first
hitting `n`. -/
lemma chainHitStep_mono_of_ge_zero (hx : IsNearestNeighborPath (fun k ↦ X k ω))
    {n : ℕ} (hn : X 0 ω ≤ n) :
    chainHitStep X n ω ≤ chainHitStep X (n + 1) ω := by
  refine le_sInf fun m hm ↦ ?_
  obtain ⟨k, rfl, hk⟩ := hm
  have hex : ∀ k : ℕ, n + 1 ≤ X k ω → ∃ j ≤ k, X j ω = n := by
    intro k
    induction k with
    | zero =>
      intro h0
      omega
    | succ k ih =>
      intro hk1
      by_cases hk' : n + 1 ≤ X k ω
      · obtain ⟨j, hjk, hj⟩ := ih hk'
        exact ⟨j, hjk.trans (Nat.le_succ k), hj⟩
      · have hstep : X (k + 1) ω = X k ω + 1 ∨ X (k + 1) ω + 1 = X k ω := hx k
        have hxk : X k ω = n := by omega
        exact ⟨k, Nat.le_succ k, hxk⟩
  obtain ⟨j, hjk, hj⟩ := hex k (by omega)
  refine (sInf_le ?_).trans (WithTop.coe_le_coe.mpr hjk)
  exact ⟨j, rfl, hj⟩

/-- For a nearest-neighbor trajectory with positive waiting times, `n ↦ σ_n` is monotone on
`{n | X 0 ω ≤ n}`, so `σ_∞ = ⨆ n, σ_n` and `σ_n → σ_∞` as `n → ∞`. -/
theorem tendsto_ctrwHitTime_ctrwExplosionTime
    (hx : IsNearestNeighborPath (fun k ↦ X k ω))
    (hpos : ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω) :
    Tendsto (fun n : ℕ ↦ ctrwHitTime X τPlus τMinus n ω) atTop
      (𝓝 (ctrwExplosionTime X τPlus τMinus ω)) := by
  have hmono : MonotoneOn (fun n : ℕ ↦ ctrwHitTime X τPlus τMinus n ω) (Ici (X 0 ω)) := by
    intro a ha b hb hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hak ih =>
      refine (ih (ha.trans hak)).trans ?_
      change ctrwHitTime X τPlus τMinus k ω ≤ ctrwHitTime X τPlus τMinus (k + 1) ω
      rw [ctrwHitTime_eq_jumpTime_chainHitStep hpos k,
        ctrwHitTime_eq_jumpTime_chainHitStep hpos (k + 1)]
      have hstep_le := chainHitStep_mono_of_ge_zero (X := X) (ω := ω) hx (ha.trans hak)
      cases hk1 : chainHitStep X (k + 1) ω with
      | top => simp
      | coe m1 =>
        rw [hk1] at hstep_le
        cases hk0 : chainHitStep X k ω with
        | top =>
          rw [hk0] at hstep_le
          exact absurd hstep_le (not_le_of_gt (WithTop.coe_lt_top m1))
        | coe m0 =>
          rw [hk0] at hstep_le
          exact ENNReal.ofReal_le_ofReal
            ((ctrwJumpTime_strictMono hpos).monotone (WithTop.coe_le_coe.mp hstep_le))
  have hev : ∀ᶠ m in atTop, ∀ n ≥ m,
      ctrwHitTime X τPlus τMinus m ω ≤ ctrwHitTime X τPlus τMinus n ω := by
    filter_upwards [eventually_ge_atTop (X 0 ω)] with m hm n hmn
    exact hmono hm (hm.trans hmn) hmn
  have hlim : Tendsto (fun m : ℕ ↦ ⨅ n ≥ m, ctrwHitTime X τPlus τMinus n ω) atTop
      (𝓝 (⨆ m : ℕ, ⨅ n ≥ m, ctrwHitTime X τPlus τMinus n ω)) :=
    tendsto_atTop_iSup fun m₁ m₂ hm ↦ biInf_mono fun n hn ↦ hm.trans hn
  have hcongr : (fun n : ℕ ↦ ctrwHitTime X τPlus τMinus n ω) =ᶠ[atTop]
      (fun m : ℕ ↦ ⨅ n ≥ m, ctrwHitTime X τPlus τMinus n ω) := by
    filter_upwards [hev] with m hm
    exact le_antisymm (le_iInf fun n ↦ le_iInf fun hmn ↦ hm n hmn)
      (iInf_le_of_le m (iInf_le _ le_rfl))
  have heq : ctrwExplosionTime X τPlus τMinus ω =
      ⨆ m : ℕ, ⨅ n ≥ m, ctrwHitTime X τPlus τMinus n ω := by
    rw [ctrwExplosionTime, liminf_eq_iSup_iInf_of_nat]
  rw [heq]
  exact hlim.congr' hcongr.symm

end DeterministicPath

/-! ### 4. Probabilistic Specification and Canonical Product Realization -/

/-- A continuous-time random walk `X(t)` on `(Ω, P)` with initial distribution `ν₀`,
right-jump probabilities `p`, and waiting-time distributions `μPlus, μMinus`:
1. `P` is a probability measure;
2. the embedded chain `(X_k)_{k ≥ 0}` has law `markovChainLaw ν₀ (birthDeathKernel p)`;
3. each `τPlus i k` has law `μPlus i` and each `τMinus i k` has law `μMinus i`;
4. the embedded chain is independent of the waiting-time family, and all waiting times
   `{τPlus i k, τMinus i k}_{i, k}` are mutually independent under `P`. -/
structure IsBirthDeathCTRW {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν₀ : Measure ℕ) (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ)
    (X : ℕ → Ω → ℕ) (τPlus τMinus : ℕ → ℕ → Ω → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  chain_hasLaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν₀ (birthDeathKernel p)) P
  tauPlus_hasLaw : ∀ i k : ℕ, HasLaw (τPlus i k) (μPlus i) P
  tauMinus_hasLaw : ∀ i k : ℕ, HasLaw (τMinus i k) (μMinus i) P
  chain_indep_waiting : IndepFun (fun ω n ↦ X n ω)
    (fun ω ↦ (fun ik : ℕ × ℕ ↦ τPlus ik.1 ik.2 ω, fun ik : ℕ × ℕ ↦ τMinus ik.1 ik.2 ω)) P
  waiting_iIndep : iIndepFun (β := fun _ : (ℕ × ℕ) ⊕ (ℕ × ℕ) ↦ ℝ)
    (fun idx ↦ match idx with
      | Sum.inl (i, k) => τPlus i k
      | Sum.inr (i, k) => τMinus i k) P

/-- The canonical sample space `(ℕ → ℕ) × ((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ)` carrying the embedded
Markov chain and the independent families of right and left waiting times. -/
abbrev CanonicalCtrwSpace : Type := (ℕ → ℕ) × ((ℕ × ℕ) → ℝ) × ((ℕ × ℕ) → ℝ)

/-- Canonical embedded Markov chain coordinate on `CanonicalCtrwSpace`. -/
def canonicalChain (k : ℕ) (ω : CanonicalCtrwSpace) : ℕ := ω.1 k

/-- Definitional expansion of `canonicalChain`. -/
lemma canonicalChain_def (k : ℕ) (ω : CanonicalCtrwSpace) :
    canonicalChain k ω = ω.1 k := rfl

/-- Canonical right waiting-time coordinate `τ_{i,k}^+` on `CanonicalCtrwSpace`. -/
def canonicalTauPlus (i k : ℕ) (ω : CanonicalCtrwSpace) : ℝ := ω.2.1 (i, k)

/-- Definitional expansion of `canonicalTauPlus`. -/
lemma canonicalTauPlus_def (i k : ℕ) (ω : CanonicalCtrwSpace) :
    canonicalTauPlus i k ω = ω.2.1 (i, k) := rfl

/-- Canonical left waiting-time coordinate `τ_{i,k}^-` on `CanonicalCtrwSpace`. -/
def canonicalTauMinus (i k : ℕ) (ω : CanonicalCtrwSpace) : ℝ := ω.2.2 (i, k)

/-- Definitional expansion of `canonicalTauMinus`. -/
lemma canonicalTauMinus_def (i k : ℕ) (ω : CanonicalCtrwSpace) :
    canonicalTauMinus i k ω = ω.2.2 (i, k) := rfl

/-- Canonical product probability measure on `CanonicalCtrwSpace` with initial state law `ν₀`,
right-jump probabilities `p`, and waiting-time laws `μPlus, μMinus`. -/
noncomputable def canonicalCtrwMeasure (ν₀ : Measure ℕ) (p : ℕ → ℝ)
    (μPlus μMinus : ℕ → Measure ℝ) :
    Measure CanonicalCtrwSpace :=
  (markovChainLaw ν₀ (birthDeathKernel p)).prod
    ((Measure.infinitePi fun ik : ℕ × ℕ ↦ μPlus ik.1).prod
      (Measure.infinitePi fun ik : ℕ × ℕ ↦ μMinus ik.1))

/-- Definitional expansion of `canonicalCtrwMeasure`. -/
lemma canonicalCtrwMeasure_def (ν₀ : Measure ℕ) (p : ℕ → ℝ)
    (μPlus μMinus : ℕ → Measure ℝ) :
    canonicalCtrwMeasure ν₀ p μPlus μMinus =
      (markovChainLaw ν₀ (birthDeathKernel p)).prod
        ((Measure.infinitePi fun ik : ℕ × ℕ ↦ μPlus ik.1).prod
          (Measure.infinitePi fun ik : ℕ × ℕ ↦ μMinus ik.1)) := rfl

instance instIsProbabilityMeasureCanonicalCtrwMeasure (ν₀ : Measure ℕ) (p : ℕ → ℝ)
    (μPlus μMinus : ℕ → Measure ℝ) [IsProbabilityMeasure ν₀]
    [∀ i, IsProbabilityMeasure (μPlus i)] [∀ i, IsProbabilityMeasure (μMinus i)] :
    IsProbabilityMeasure (canonicalCtrwMeasure ν₀ p μPlus μMinus) := by
  rw [canonicalCtrwMeasure_def]
  infer_instance

private lemma markovChainLaw_eq_of_kernel_eq {κ₁ κ₂ : Kernel ℕ ℕ}
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (h : κ₁ = κ₂) (ν : Measure ℕ) :
    markovChainLaw ν κ₁ = markovChainLaw ν κ₂ := by
  subst h; congr!

/-- Under `p 0 = 1` and `p x ∈ [0, 1]`, the embedded chain of any `IsBirthDeathCTRW` has law
`markovChainLaw ν₀ (Kernel.reflectingBirthDeathKernel p hp0 hpIcc)`. -/
lemma IsBirthDeathCTRW.chain_hasLaw_reflectingBirthDeathKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν₀ : Measure ℕ} {p : ℕ → ℝ}
    {μPlus μMinus : ℕ → Measure ℝ} {X : ℕ → Ω → ℕ} {τPlus τMinus : ℕ → ℕ → Ω → ℝ}
    (h : IsBirthDeathCTRW P ν₀ p μPlus μMinus X τPlus τMinus)
    (hp0 : p 0 = 1) (hpIcc : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) :
    HasLaw (fun ω n ↦ X n ω)
      (markovChainLaw ν₀ (Kernel.reflectingBirthDeathKernel p hp0 hpIcc)) P := by
  rw [← markovChainLaw_eq_of_kernel_eq (birthDeathKernel_eq_reflectingBirthDeathKernel hp0 hpIcc)]
  exact h.chain_hasLaw

/-- Under `p 0 = 1` and `p x ∈ [0, 1]`, `canonicalCtrwMeasure` uses the canonical
`Kernel.reflectingBirthDeathKernel p hp0 hpIcc`. -/
lemma canonicalCtrwMeasure_eq_reflectingBirthDeathKernel (ν₀ : Measure ℕ) {p : ℕ → ℝ}
    (hp0 : p 0 = 1) (hpIcc : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (μPlus μMinus : ℕ → Measure ℝ) :
    canonicalCtrwMeasure ν₀ p μPlus μMinus =
      (markovChainLaw ν₀ (Kernel.reflectingBirthDeathKernel p hp0 hpIcc)).prod
        ((Measure.infinitePi fun ik : ℕ × ℕ ↦ μPlus ik.1).prod
          (Measure.infinitePi fun ik : ℕ × ℕ ↦ μMinus ik.1)) := by
  rw [canonicalCtrwMeasure_def,
    markovChainLaw_eq_of_kernel_eq (birthDeathKernel_eq_reflectingBirthDeathKernel hp0 hpIcc)]

/-- Canonical continuous-time random walk `X(t)` on `CanonicalCtrwSpace`. -/
noncomputable def canonicalCtrwPath : ℝ → CanonicalCtrwSpace → WithTop ℕ :=
  ctrwPath canonicalChain canonicalTauPlus canonicalTauMinus

/-- Definitional expansion of `canonicalCtrwPath`. -/
lemma canonicalCtrwPath_def (t : ℝ) (ω : CanonicalCtrwSpace) :
    canonicalCtrwPath t ω =
      ctrwPath canonicalChain canonicalTauPlus canonicalTauMinus t ω := rfl

/-- Canonical first hitting time `σ_n` on `CanonicalCtrwSpace`. -/
noncomputable def canonicalCtrwHitTime : ℕ → CanonicalCtrwSpace → ℝ≥0∞ :=
  ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus

/-- Definitional expansion of `canonicalCtrwHitTime`. -/
lemma canonicalCtrwHitTime_def (n : ℕ) (ω : CanonicalCtrwSpace) :
    canonicalCtrwHitTime n ω =
      ctrwHitTime canonicalChain canonicalTauPlus canonicalTauMinus n ω := rfl

/-- Canonical moment of explosion `σ_∞` on `CanonicalCtrwSpace`. -/
noncomputable def canonicalCtrwExplosionTime : CanonicalCtrwSpace → ℝ≥0∞ :=
  ctrwExplosionTime canonicalChain canonicalTauPlus canonicalTauMinus

/-- Definitional expansion of `canonicalCtrwExplosionTime`. -/
lemma canonicalCtrwExplosionTime_def (ω : CanonicalCtrwSpace) :
    canonicalCtrwExplosionTime ω =
      ctrwExplosionTime canonicalChain canonicalTauPlus canonicalTauMinus ω := rfl

/-- Definition 2.3 (Implosion from infinity): `X` implodes from `∞` if
`lim_{C → +∞} sup_i mathsf{P}_i(σ_0 > C) = 0`. -/
def ImplodesFromInfty (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) : Prop :=
  Tendsto
    (fun C : ℝ ↦ ⨆ i : ℕ,
      (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus).real
        {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω})
    atTop (𝓝 0)

/-- Characterization of `ImplodesFromInfty`. -/
lemma implodesFromInfty_iff (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) :
    ImplodesFromInfty p μPlus μMinus ↔
      Tendsto
        (fun C : ℝ ↦ ⨆ i : ℕ,
          (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus).real
            {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω})
        atTop (𝓝 0) := Iff.rfl

/-! ### 5. Scale Increments, Laplace Defect, and Speed Measure -/

/-- Canonical scale increments `δ_k = (q_1 ⋯ q_k) / (p_1 ⋯ p_k)` (`k ≥ 0`), with `δ_0 = 1`. -/
noncomputable def scaleStep (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  birthDeathScaleStep p k

/-- Definitional expansion of `scaleStep`. -/
lemma scaleStep_def (p : ℕ → ℝ) (k : ℕ) :
    scaleStep p k = birthDeathScaleStep p k := rfl

@[simp]
lemma scaleStep_zero (p : ℕ → ℝ) : scaleStep p 0 = 1 :=
  birthDeathScaleStep_zero p

lemma scaleStep_succ (p : ℕ → ℝ) (k : ℕ) :
    scaleStep p (k + 1) = scaleStep p k * ((1 - p (k + 1)) / p (k + 1)) :=
  birthDeathScaleStep_succ p k

/-- Expected Laplace transform `mathsf{E} e^{-τ_i}` of the jump waiting time from state `i`,
given by `p_i mathsf{E} e^{-τ_i^+} + q_i mathsf{E} e^{-τ_i^-}`. -/
noncomputable def jumpLaplace (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (i : ℕ) : ℝ :=
  p i * (∫ x, Real.exp (-x) ∂(μPlus i)) + (1 - p i) * (∫ x, Real.exp (-x) ∂(μMinus i))

/-- Definitional expansion of `jumpLaplace`. -/
lemma jumpLaplace_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (i : ℕ) :
    jumpLaplace p μPlus μMinus i =
      p i * (∫ x, Real.exp (-x) ∂(μPlus i)) +
        (1 - p i) * (∫ x, Real.exp (-x) ∂(μMinus i)) := rfl

/-- Laplace transform defect `Φ_i = 1 - mathsf{E} e^{-τ_i} = p_i Φ_i^+ + q_i Φ_i^-`. -/
noncomputable def jumpLaplaceDefect (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (i : ℕ) : ℝ :=
  1 - jumpLaplace p μPlus μMinus i

/-- Definitional expansion of `jumpLaplaceDefect`. -/
lemma jumpLaplaceDefect_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (i : ℕ) :
    jumpLaplaceDefect p μPlus μMinus i = 1 - jumpLaplace p μPlus μMinus i := rfl

/-- Speed measure weights `ν_i = (1 - mathsf{E} e^{-τ_i}) (p_1 ⋯ p_{i-1}) / (q_1 ⋯ q_i)`
for `i ≥ 0`. -/
noncomputable def speedMeasure (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (i : ℕ) : ℝ :=
  jumpLaplaceDefect p μPlus μMinus i *
    ((∏ j ∈ Finset.Icc 1 (i - 1), p j) / (∏ j ∈ Finset.Icc 1 i, (1 - p j)))

/-- Definitional expansion of `speedMeasure`. -/
lemma speedMeasure_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (i : ℕ) :
    speedMeasure p μPlus μMinus i =
      jumpLaplaceDefect p μPlus μMinus i *
        ((∏ j ∈ Finset.Icc 1 (i - 1), p j) / (∏ j ∈ Finset.Icc 1 i, (1 - p j))) := rfl

@[simp]
lemma speedMeasure_zero (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) (hp0 : p 0 = 1) :
    speedMeasure p μPlus μMinus 0 = 1 - ∫ x, Real.exp (-x) ∂(μPlus 0) := by
  simp [speedMeasure, jumpLaplaceDefect, jumpLaplace, hp0]

lemma speedMeasure_one (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) :
    speedMeasure p μPlus μMinus 1 = jumpLaplaceDefect p μPlus μMinus 1 / (1 - p 1) := by
  simp [speedMeasure, div_eq_mul_inv]

end Papers.arxiv_2511_11076
