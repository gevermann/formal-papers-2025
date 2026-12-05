module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Amiriara, Mahtab Mirmohseni, Rahim
   Tafazolli, "PLS-Assisted Offloading for Edge Computing-Enabled Post-Quantum Security in
   Resource-Constrained Devices", arXiv:2504.09437, https://arxiv.org/abs/2504.09437. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2504_09437.Formulation
public import Papers.arxiv_2504_09437.Subproblem1
public import Papers.arxiv_2504_09437.Subproblem2
public import Papers.arxiv_2504_09437.Subproblem3

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overall AO-SCA Algorithm, Complexity, Baselines, and Witnesses (`arXiv:2504.09437`, III-D & IV)

This module formalizes Section III-D (Algorithm 1 convergence, termination, and asymptotic
computational complexity) and the structural dominance and monotonicity claims of Section IV
(Baselines BL I–III and the No-EVE upper bound) of Hamid Amiriara, Mahtab Mirmohseni, and
Rahim Tafazolli, *PLS-Assisted Offloading for Edge Computing-Enabled Post-Quantum Security in
Resource-Constrained Devices* (`arXiv:2504.09437`, `main.tex:325-406`), together with
unconditional non-degenerate joint-hypothesis witnesses.

## Main definitions

* `Papers.arxiv_2504_09437.AOSCAIterate`, `IsValidAOSCAStep`: Feasible iterates and valid
  three-step alternating-optimization / SCA transitions (Algorithm 1, `main.tex:327-350`),
  paired with a monotone-safeguarded Step 3 repair (`safeguardedSP3Update`).
* `Papers.arxiv_2504_09437.uccAlloc`, `flcLatency`, `noEveSystem`: Formal definitions of
  Baseline II (UCC), Baseline III (FLC), and the No-EVE upper bound (`main.tex:364-369`).
* `Papers.arxiv_2504_09437.nonDegenerateSystem`: Concrete non-degenerate two-RCD system with
  simultaneous offloading, friendly jamming, positive secrecy rate, and nonzero CSI uncertainty.

## Main results

* `Papers.arxiv_2504_09437.aoSca_obj_antitone`, `aoSca_converges`, `aoSca_terminates`:
  Monotone descent, convergence to a finite nonnegative limit, and finite termination for any
  stopping tolerance `\delta_{\mathrm{AO}} > 0` (`main.tex:338, 350`).
* `Papers.arxiv_2504_09437.aoSca_complexity_bound`, `aoSca_complexity_isBigO`: Asymptotic
  overall complexity `\mathcal{O}(R_{\mathrm{AO}} (R_{\mathrm{SCA}} K^{3.5} + K \log K))`
  (`main.tex:351-355`).
* `Papers.arxiv_2504_09437.optValP2_le_ctp`, `optValP2_le_ucc`, `optValP2_le_flc`,
  `sp2Opt_lt_ucc_of_heterogeneous`, `flcLatency_invariant_totalCap`,
  `optValP2_noEve_le_optValP2`, `optValP_noEve_le_optValP`: Dominance of the joint optimization
  over Baselines I–III, strict Cauchy–Schwarz gain over UCC for heterogeneous PQC workloads,
  invariance of FLC to `f^{\mathrm{Tot}}`, and lower-bound property of the No-EVE scenario
  (`main.tex:364-406`).
* `Papers.arxiv_2504_09437.optValP2_anti_totalCap`, `totalLatencyUB_mono_dataSize`:
  Monotonicity with respect to `f^{\mathrm{Tot}}` and `d_k` (`main.tex:395, 401`).
* `Papers.arxiv_2504_09437.nonDegenerate_joint_witness`: Unconditional non-degenerate joint
  satisfiability witness across `(P)`, `(P.1)`, `(P.2)`, `(SP1)`, `(SP1.r)`, and AO-SCA.
-/

public section

namespace Papers.arxiv_2504_09437

open scoped BigOperators Topology
open Filter

variable {K : ℕ}

/-! ### Algorithm 1: AO-SCA Convergence and Termination (`main.tex:327-350`) -/

/-- A feasible iterate `(p^{(r)}, f^{(r)}, \alpha^{(r)}, t^{\mathrm{Th},(r)})` of Algorithm 1
for the conservative robust formulation `(P.2)` (`main.tex:332-338`). -/
structure AOSCAIterate (sys : SystemParams K) where
  /-- Transmit power vector `p^{(r)}`. -/
  power : Fin K → ℝ
  /-- PQES computing capacity allocation vector `f^{(r)}`. -/
  alloc : Fin K → ℝ
  /-- Binary offloading mode vector `\alpha^{(r)}`. -/
  mode : Fin K → ℝ
  /-- Latency threshold vector `t^{\mathrm{Th},(r)}`. -/
  thresh : Fin K → ℝ
  /-- Feasibility for `(P.2)`. -/
  feasible : IsP2Feasible sys power alloc mode thresh

/-- Objective value `\sum_{k \in \mathcal{K}} t_k^{\mathrm{Th},(r)}` of an AO-SCA iterate. -/
@[expose]
def aoScaObj {sys : SystemParams K} (it : AOSCAIterate sys) : ℝ :=
  ∑ k, it.thresh k

/-- Every AO-SCA iterate has nonnegative objective value (`main.tex:350`). -/
theorem aoScaObj_nonneg {sys : SystemParams K} (it : AOSCAIterate sys) :
    0 ≤ aoScaObj it :=
  sum_tTh_nonneg_of_p2Feasible it.feasible

/-- A valid three-step AO-SCA transition `cur \mapsto next` (Algorithm 1, `main.tex:333-338`)
where Step 1 solves the convex SCA subproblem `(SP1.r)` to obtain `next.power` and intermediate
latency thresholds `t₁`, Step 2 updates `next.alloc` via the closed-form KKT allocation
`eq:SP2_opt` over `\mathcal{K}_{\mathrm{Off}}` when nonempty, and Step 3 produces a feasible
binary offloading decision `next.mode` that does not increase the latency objective (satisfied by
either an exact `(SP3)` optimizer or the monotone-safeguarded greedy update
`safeguardedSP3Update`). -/
@[expose]
def IsValidAOSCAStep (sys : SystemParams K) (cur next : AOSCAIterate sys) : Prop :=
  ∃ t₁ : Fin K → ℝ,
    IsSP1rFeasible sys cur.alloc cur.mode cur.power next.power t₁ ∧
    (∀ p' t', IsSP1rFeasible sys cur.alloc cur.mode cur.power p' t' →
      ∑ k, t₁ k ≤ ∑ k, t' k) ∧
    next.alloc = (if (offloadingSet cur.mode).Nonempty then
      sp2OptAlloc sys (offloadingSet cur.mode) else cur.alloc) ∧
    ∑ k, next.thresh k ≤ systemLatencyUB sys next.power next.alloc cur.mode

/-- Monotone-safeguarded Step 3 offloading update: uses `sp3Greedy` when the greedy candidate
keeps positive conservative secrecy rate on all offloaded devices and does not worsen total
latency, and otherwise retains the current mode `αCur`. -/
@[expose]
noncomputable def safeguardedSP3Update (sys : SystemParams K) (p f αCur : Fin K → ℝ) :
    Fin K → ℝ :=
  by
    classical
    let tLoc := localLatency sys
    let tTra := fun k ↦ transmissionLatency sys (secrecyRateLB sys p k) k
    let tOff := offloadingLatency sys f
    let αCand := sp3Greedy f (offloadingGain tLoc tTra tOff) sys.totalCap
    exact if (∀ k, αCand k = 1 → 0 < f k ∧ 0 < secrecyRateLB sys p k) ∧
        systemLatencyUB sys p f αCand ≤ systemLatencyUB sys p f αCur then
      αCand
    else
      αCur

/-- `safeguardedSP3Update` always produces a `(P.2)`-feasible offloading mode with latency at most
`systemLatencyUB sys p f αCur`. -/
theorem safeguardedSP3Update_feasible_and_monotone (sys : SystemParams K) {p f αCur : Fin K → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hpM : ∀ k, p k ≤ sys.maxPower)
    (hbin : IsBinary αCur) (hcap : ∑ k, αCur k * f k ≤ sys.totalCap)
    (hfpos : ∀ k, αCur k = 1 → 0 < f k) (hsr : ∀ k, αCur k = 1 → 0 < secrecyRateLB sys p k) :
    let αNew := safeguardedSP3Update sys p f αCur
    IsP2Feasible sys p f αNew (totalLatencyUB sys p f αNew) ∧
    systemLatencyUB sys p f αNew ≤ systemLatencyUB sys p f αCur := by
  classical
  dsimp only [safeguardedSP3Update]
  split_ifs with hcond
  · have hgr := sp3Greedy_feasible (f := f) (gain := offloadingGain (localLatency sys)
        (fun k ↦ transmissionLatency sys (secrecyRateLB sys p k) k)
        (offloadingLatency sys f)) (le_of_lt sys.totalCap_pos)
    refine ⟨⟨hp0, hpM, hgr.comp_cap, hgr.binary,
      fun k hk ↦ (hcond.1 k hk).1, fun k hk ↦ (hcond.1 k hk).2, fun _ ↦ le_rfl⟩, hcond.2⟩
  · exact ⟨⟨hp0, hpM, hcap, hbin, hfpos, hsr, fun _ ↦ le_rfl⟩, le_rfl⟩

/-- Every valid AO-SCA step monotonically non-increases the objective value (`main.tex:350`). -/
theorem aoSca_step_nonincreasing {sys : SystemParams K} {cur next : AOSCAIterate sys}
    (hstep : IsValidAOSCAStep sys cur next) : aoScaObj next ≤ aoScaObj cur := by
  rcases hstep with ⟨t₁, h1_feas, h1_opt, h2_eq, h3_mono⟩
  have hcur_sp1 : IsSP1Feasible sys cur.alloc cur.mode cur.power cur.thresh :=
    (isP2Feasible_iff_isSP1Feasible cur.feasible.binary cur.feasible.comp_cap
      cur.feasible.alloc_pos).mp cur.feasible
  have h1 := sca_step_nonincreasing hcur_sp1 h1_feas h1_opt
  have h1_p2 : IsP2Feasible sys next.power cur.alloc cur.mode t₁ :=
    (isP2Feasible_iff_isSP1Feasible cur.feasible.binary cur.feasible.comp_cap
      cur.feasible.alloc_pos).mpr h1.1
  have hlat1_le : systemLatencyUB sys next.power cur.alloc cur.mode ≤ ∑ k, t₁ k :=
    Finset.sum_le_sum fun k _ ↦ h1_p2.latencyUB_le k
  have hlat2_le : systemLatencyUB sys next.power next.alloc cur.mode ≤
      systemLatencyUB sys next.power cur.alloc cur.mode := by
    rw [h2_eq]
    split_ifs with hne
    · exact (sp2OptAlloc_offloadingSet_minimizes_systemLatencyUB sys
        cur.feasible.binary hne cur.feasible.alloc_pos cur.feasible.comp_cap).2.2
    · exact le_rfl
  dsimp only [aoScaObj]
  exact le_trans h3_mono (le_trans hlat2_le (le_trans hlat1_le h1.2))

/-- The objective sequence generated by valid AO-SCA steps is antitone (`main.tex:350`). -/
theorem aoSca_obj_antitone {sys : SystemParams K} (seq : ℕ → AOSCAIterate sys)
    (hsteps : ∀ r, IsValidAOSCAStep sys (seq r) (seq (r + 1))) :
    Antitone (fun r ↦ aoScaObj (seq r)) :=
  antitone_nat_of_succ_le fun r ↦ aoSca_step_nonincreasing (hsteps r)

/-- Convergence of the AO-SCA algorithm (`main.tex:350`): the objective sequence is non-increasing
and bounded below by `0`, so it converges to a finite nonnegative limit `L ≥ 0`. -/
theorem aoSca_converges {sys : SystemParams K} (seq : ℕ → AOSCAIterate sys)
    (hsteps : ∀ r, IsValidAOSCAStep sys (seq r) (seq (r + 1))) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun r ↦ aoScaObj (seq r)) atTop (𝓝 L) := by
  have hanti : Antitone (fun r ↦ aoScaObj (seq r)) := aoSca_obj_antitone seq hsteps
  have hbdd : BddBelow (Set.range fun r ↦ aoScaObj (seq r)) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; exact aoScaObj_nonneg (seq r)⟩
  refine ⟨⨅ r, aoScaObj (seq r), ?_, tendsto_atTop_ciInf hanti hbdd⟩
  exact le_ciInf fun r ↦ aoScaObj_nonneg (seq r)

/-- Finite termination of Algorithm 1 (`main.tex:338, 350`): for every positive stopping threshold
`\delta_{\mathrm{AO}} > 0`, the successive objective change eventually falls strictly below
`\delta_{\mathrm{AO}}`. -/
theorem aoSca_terminates {sys : SystemParams K} (seq : ℕ → AOSCAIterate sys)
    (hsteps : ∀ r, IsValidAOSCAStep sys (seq r) (seq (r + 1)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, |aoScaObj (seq r) - aoScaObj (seq (r + 1))| < δ := by
  obtain ⟨L, _, hlim⟩ := aoSca_converges seq hsteps
  have hlim_succ : Tendsto (fun r ↦ aoScaObj (seq (r + 1))) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun r ↦ aoScaObj (seq r) - aoScaObj (seq (r + 1))) atTop (𝓝 0) := by
    simpa only [sub_self] using hlim.sub hlim_succ
  have hev : ∀ᶠ r in atTop, |aoScaObj (seq r) - aoScaObj (seq (r + 1))| < δ := by
    have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
    filter_upwards [hdiff.eventually hball] with r hr
    simpa [Real.dist_eq] using hr
  exact hev.exists

/-! ### Computational Complexity Analysis (`main.tex:351-355`) -/

/-- Lower bound `1 / 2 < \ln 2`, used to absorb the `\mathcal{O}(K)` term of Sub-problem 2 into
`\mathcal{O}(K \log K)` for `K ≥ 2`. -/
private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.log ((2 : ℝ)⁻¹) < (2 : ℝ)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  rw [Real.log_inv] at h1
  linarith

/-- Explicit constant bound combining Sub-problems 1–3 (`main.tex:351-355`):
`R_{\mathrm{AO}} (c_1 R_{\mathrm{SCA}} K^{3.5} + c_2 K + c_3 K \log K) ≤
(c_1 + 2 c_2 + c_3) R_{\mathrm{AO}} (R_{\mathrm{SCA}} K^{3.5} + K \log K)`
for all `K ≥ 2` and nonnegative `R_{\mathrm{AO}}, R_{\mathrm{SCA}}, c_1, c_2, c_3`. -/
theorem aoSca_complexity_bound {rAO rSCA c₁ c₂ c₃ x : ℝ}
    (hrAO : 0 ≤ rAO) (hrSCA : 0 ≤ rSCA) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hx : 2 ≤ x) :
    rAO * (c₁ * rSCA * x ^ (7 / 2 : ℝ) + c₂ * x + c₃ * x * Real.log x) ≤
      (c₁ + 2 * c₂ + c₃) * (rAO * (rSCA * x ^ (7 / 2 : ℝ) + x * Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hlogx : (1 / 2 : ℝ) < Real.log x :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hx)
  have hx_le : x ≤ 2 * (x * Real.log x) := by nlinarith
  have hpow_nonneg : 0 ≤ x ^ (7 / 2 : ℝ) := Real.rpow_nonneg (le_of_lt hx_pos) _
  have hxlog_nonneg : 0 ≤ x * Real.log x := by nlinarith
  have hinner : c₁ * rSCA * x ^ (7 / 2 : ℝ) + c₂ * x + c₃ * x * Real.log x ≤
      (c₁ + 2 * c₂ + c₃) * (rSCA * x ^ (7 / 2 : ℝ) + x * Real.log x) := by
    have hterm1 : c₁ * rSCA * x ^ (7 / 2 : ℝ) ≤ (c₁ + 2 * c₂ + c₃) * (rSCA * x ^ (7 / 2 : ℝ)) := by
      have h1 : 0 ≤ rSCA * x ^ (7 / 2 : ℝ) := mul_nonneg hrSCA hpow_nonneg
      nlinarith
    have hterm2 : c₂ * x + c₃ * x * Real.log x ≤ (c₁ + 2 * c₂ + c₃) * (x * Real.log x) := by
      nlinarith
    linarith
  calc
    rAO * (c₁ * rSCA * x ^ (7 / 2 : ℝ) + c₂ * x + c₃ * x * Real.log x)
        ≤ rAO * ((c₁ + 2 * c₂ + c₃) * (rSCA * x ^ (7 / 2 : ℝ) + x * Real.log x)) :=
      mul_le_mul_of_nonneg_left hinner hrAO
    _ = (c₁ + 2 * c₂ + c₃) * (rAO * (rSCA * x ^ (7 / 2 : ℝ) + x * Real.log x)) := by ring

/-- Asymptotic overall computational complexity (`main.tex:355`):
`\mathcal{O}(R_{\mathrm{AO}} (R_{\mathrm{SCA}} K^{3.5} + K + K \log K)) =
\mathcal{O}(R_{\mathrm{AO}} (R_{\mathrm{SCA}} K^{3.5} + K \log K))` as `K \to \infty`. -/
theorem aoSca_complexity_isBigO {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (rAO rSCA : ℕ → ℝ) (hrAO : ∀ n, 0 ≤ rAO n) (hrSCA : ∀ n, 0 ≤ rSCA n) :
    (fun n : ℕ ↦ rAO n * (c₁ * rSCA n * (n : ℝ) ^ (7 / 2 : ℝ) + c₂ * (n : ℝ) +
        c₃ * (n : ℝ) * Real.log (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ rAO n * (rSCA n * (n : ℝ) ^ (7 / 2 : ℝ) + (n : ℝ) * Real.log (n : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (c₁ + 2 * c₂ + c₃) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hxn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogx : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hpow : 0 ≤ (n : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hLHS_nonneg : 0 ≤ rAO n * (c₁ * rSCA n * (n : ℝ) ^ (7 / 2 : ℝ) + c₂ * (n : ℝ) +
      c₃ * (n : ℝ) * Real.log (n : ℝ)) := by
    refine mul_nonneg (hrAO n) ?_
    have h1 : 0 ≤ c₁ * rSCA n * (n : ℝ) ^ (7 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg hc₁ (hrSCA n)) hpow
    have h2 : 0 ≤ c₂ * (n : ℝ) := mul_nonneg hc₂ (by linarith)
    have h3 : 0 ≤ c₃ * (n : ℝ) * Real.log (n : ℝ) :=
      mul_nonneg (mul_nonneg hc₃ (by linarith)) hlogx
    linarith
  have hRHS_nonneg : 0 ≤ rAO n * (rSCA n * (n : ℝ) ^ (7 / 2 : ℝ) +
      (n : ℝ) * Real.log (n : ℝ)) := by
    refine mul_nonneg (hrAO n) ?_
    have h1 : 0 ≤ rSCA n * (n : ℝ) ^ (7 / 2 : ℝ) := mul_nonneg (hrSCA n) hpow
    have h2 : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := mul_nonneg (by linarith) hlogx
    linarith
  rw [Real.norm_of_nonneg hLHS_nonneg, Real.norm_of_nonneg hRHS_nonneg]
  exact aoSca_complexity_bound (hrAO n) (hrSCA n) hc₁ hc₂ hc₃ hxn

/-! ### Baselines (BL I–III), No-EVE Upper Bound (UB), and Monotonicity (`main.tex:364-406`) -/

/-- Baseline I (CTP, `main.tex:365`): constant maximum transmit power `p_k = p^{\mathrm{Max}}`. -/
abbrev IsCTPFeasible (sys : SystemParams K) (f α tTh : Fin K → ℝ) : Prop :=
  IsP2Feasible sys (fun _ ↦ sys.maxPower) f α tTh

/-- Baseline I dominance: the optimal latency of `(P.2)` (and `(P)`) is at most the latency of
any constant-transmit-power (CTP) feasible configuration (`main.tex:365, 396`). -/
theorem optValP2_le_ctp {sys : SystemParams K} {f α tTh : Fin K → ℝ}
    (h : IsCTPFeasible sys f α tTh) : optValP2 sys ≤ ∑ k, tTh k :=
  csInf_le (p2ObjSet_nonempty_bddBelow sys).2 ⟨fun _ ↦ sys.maxPower, f, α, tTh, h, rfl⟩

/-- Baseline II (UCC, `main.tex:367`): uniform PQES computing capacity allocation
`f_k = f^{\mathrm{Tot}} / |S|` among associated offloading users `S`. -/
@[expose]
noncomputable def uccAlloc (sys : SystemParams K) (S : Finset (Fin K)) : Fin K → ℝ :=
  fun _ ↦ sys.totalCap / (S.card : ℝ)

/-- `uccAlloc` is strictly positive and saturates the capacity constraint on nonempty `S`. -/
theorem uccAlloc_feasible (sys : SystemParams K) {S : Finset (Fin K)} (hS : S.Nonempty) :
    (∀ k ∈ S, 0 < uccAlloc sys S k) ∧ ∑ k ∈ S, uccAlloc sys S k = sys.totalCap := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  refine ⟨fun _ _ ↦ div_pos sys.totalCap_pos hcard_pos, ?_⟩
  dsimp only [uccAlloc]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- Baseline II dominance: any feasible configuration using uniform computing capacity allocation
upper-bounds `optValP2 sys`. -/
theorem optValP2_le_ucc {sys : SystemParams K} {p α tTh : Fin K → ℝ}
    (h : IsP2Feasible sys p (uccAlloc sys (offloadingSet α)) α tTh) :
    optValP2 sys ≤ ∑ k, tTh k :=
  csInf_le (p2ObjSet_nonempty_bddBelow sys).2
    ⟨p, uccAlloc sys (offloadingSet α), α, tTh, h, rfl⟩

/-- Analytical comparison of optimal `(SP2)` allocation versus Baseline II (UCC): for any
nonempty offloading set `S`, `sp2OptAlloc` achieves latency at most `uccAlloc`, and strictly less
whenever two offloading RCDs have distinct computational workloads `d_i c_i \ne d_j c_j`
(`main.tex:367, 396`). -/
theorem sp2Opt_lt_ucc_of_heterogeneous (sys : SystemParams K) {S : Finset (Fin K)}
    (hS : S.Nonempty) :
    sp2Obj sys S (sp2OptAlloc sys S) ≤ sp2Obj sys S (uccAlloc sys S) ∧
    ((∃ i ∈ S, ∃ j ∈ S,
        sys.dataSize i * sys.cyclesPerBit i ≠ sys.dataSize j * sys.cyclesPerBit j) →
      sp2Obj sys S (sp2OptAlloc sys S) < sp2Obj sys S (uccAlloc sys S)) := by
  obtain ⟨hucc_pos, hucc_sum⟩ := uccAlloc_feasible sys hS
  have hle : sp2Obj sys S (sp2OptAlloc sys S) ≤ sp2Obj sys S (uccAlloc sys S) :=
    sp2OptAlloc_isGlobalMin sys hS hucc_pos (le_of_eq hucc_sum)
  refine ⟨hle, ?_⟩
  rintro ⟨i, hi, j, hj, hne⟩
  apply lt_of_le_of_ne hle
  intro heq
  have huniq := sp2OptAlloc_unique sys hS hucc_pos (le_of_eq hucc_sum) heq.symm
  have hi_eq := huniq i hi
  have hj_eq := huniq j hj
  have heq_opt : sp2OptAlloc sys S i = sp2OptAlloc sys S j := by
    rw [← hi_eq, ← hj_eq]
    rfl
  exact hne ((sp2OptAlloc_eq_iff_workload_eq sys hS i j).mp heq_opt)

/-- Baseline III (FLC, `main.tex:368`): total latency under full local computing (`\alpha = 0`). -/
@[expose]
noncomputable def flcLatency (sys : SystemParams K) : ℝ :=
  ∑ k, localLatency sys k

/-- Baseline III dominance: `optValP2 sys ≤ flcLatency sys`. -/
theorem optValP2_le_flc (sys : SystemParams K) : optValP2 sys ≤ flcLatency sys :=
  csInf_le (p2ObjSet_nonempty_bddBelow sys).2 ⟨0, 0, 0, localLatency sys,
    fullLocal_p2Feasible sys 0, rfl⟩

/-- Baseline III invariance (`main.tex:402`): full local computing latency is strictly invariant
to changes in the PQES computing capacity `f^{\mathrm{Tot}}`. -/
theorem flcLatency_invariant_totalCap (sys₁ sys₂ : SystemParams K)
    (hd : sys₁.dataSize = sys₂.dataSize) (hc : sys₁.cyclesPerBit = sys₂.cyclesPerBit)
    (hf0 : sys₁.localCap = sys₂.localCap) :
    flcLatency sys₁ = flcLatency sys₂ := by
  dsimp only [flcLatency]
  exact Finset.sum_congr rfl fun k _ ↦
    localLatency_congr (congrFun hd k) (congrFun hc k) hf0

/-- Upper-bound reference system (UB - No EVE, `main.tex:369`): identical to `sys` except that
EVE's channel gains and estimation error are set to `0` (`g_k = 0`, `\epsilon = 0`). -/
@[expose]
def noEveSystem (sys : SystemParams K) : SystemParams K where
  dataSize := sys.dataSize
  cyclesPerBit := sys.cyclesPerBit
  localCap := sys.localCap
  bandwidth := sys.bandwidth
  pqesGain := sys.pqesGain
  estEveGain := fun _ ↦ 0
  maxError := 0
  noiseRcd := sys.noiseRcd
  noiseEve := sys.noiseEve
  totalCap := sys.totalCap
  maxPower := sys.maxPower
  dataSize_pos := sys.dataSize_pos
  cyclesPerBit_pos := sys.cyclesPerBit_pos
  localCap_pos := sys.localCap_pos
  bandwidth_pos := sys.bandwidth_pos
  pqesGain_nonneg := sys.pqesGain_nonneg
  maxError_nonneg := le_rfl
  maxError_le_estEveGain _ := le_rfl
  noiseRcd_pos := sys.noiseRcd_pos
  noiseEve_pos := sys.noiseEve_pos
  totalCap_pos := sys.totalCap_pos
  maxPower_pos := sys.maxPower_pos

/-- In the No-EVE scenario, `R_k^{\mathrm{EVE},\mathrm{UB}} = 0`. -/
theorem noEve_eveRateUB_eq_zero (sys : SystemParams K) (p : Fin K → ℝ) (k : Fin K) :
    eveRateUB (noEveSystem sys) p k = 0 :=
  eveRateUB_eq_zero_of_zero_eve (noEveSystem sys) p rfl rfl

/-- In the No-EVE scenario, the conservative secrecy rate equals `R_k^{\mathrm{RCD}}`. -/
theorem noEve_secrecyRateLB_eq_rcdRate (sys : SystemParams K) {p : Fin K → ℝ}
    (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    secrecyRateLB (noEveSystem sys) p k = rcdRate sys p k := by
  rw [secrecyRateLB_eq_rcdRate_of_eveRateUB_eq_zero (noEveSystem sys) hp
    (noEve_eveRateUB_eq_zero sys p k)]
  rfl

/-- Secrecy rate with EVE is bounded above by the No-EVE rate
(`SR_k^{\mathrm{LB}} ≤ SR_k^{\mathrm{NoEVE}}`). -/
theorem secrecyRateLB_le_noEve (sys : SystemParams K) {p : Fin K → ℝ}
    (hp : ∀ j, 0 ≤ p j) (k : Fin K) :
    secrecyRateLB sys p k ≤ secrecyRateLB (noEveSystem sys) p k := by
  rw [noEve_secrecyRateLB_eq_rcdRate sys hp k]
  exact secrecyRateLB_le_rcdRate sys hp k

/-- Performance upper bound / latency lower bound of the No-EVE scenario (`main.tex:369`):
`optValP2 (noEveSystem sys) ≤ optValP2 sys` and `optValP (noEveSystem sys) ≤ optValP sys`. -/
theorem optValP2_noEve_le_optValP2 (sys : SystemParams K) :
    optValP2 (noEveSystem sys) ≤ optValP2 sys := by
  refine le_csInf (p2ObjSet_nonempty_bddBelow sys).1 ?_
  rintro v ⟨p, f, α, tTh, hfeas, rfl⟩
  have hnoeve : IsP2Feasible (noEveSystem sys) p f α tTh := by
    refine ⟨hfeas.power_nonneg, hfeas.power_le_max, hfeas.comp_cap, hfeas.binary, hfeas.alloc_pos,
      ?_, ?_⟩
    · intro k h1
      exact lt_of_lt_of_le (hfeas.secrecyLB_pos k h1)
        (secrecyRateLB_le_noEve sys hfeas.power_nonneg k)
    · intro k
      rcases hfeas.binary k with h0 | h1
      · rw [totalLatencyUB_of_zero _ p f α h0]
        have hloc : localLatency (noEveSystem sys) k = localLatency sys k := rfl
        rw [hloc, ← totalLatencyUB_of_zero sys p f α h0]
        exact hfeas.latencyUB_le k
      · rw [totalLatencyUB_of_one _ p f α h1]
        have hlb_pos : 0 < secrecyRateLB sys p k := hfeas.secrecyLB_pos k h1
        have hsr_le := secrecyRateLB_le_noEve sys hfeas.power_nonneg k
        have htra : transmissionLatency (noEveSystem sys) (secrecyRateLB (noEveSystem sys) p k) k ≤
            transmissionLatency sys (secrecyRateLB sys p k) k := by
          rw [transmissionLatency_congr (sys₂ := sys) rfl rfl rfl]
          exact transmissionLatency_anti sys hlb_pos hsr_le k
        have hoff : offloadingLatency (noEveSystem sys) f k = offloadingLatency sys f k := rfl
        have h1_le := hfeas.latencyUB_le k
        rw [totalLatencyUB_of_one sys p f α h1] at h1_le
        linarith
  exact csInf_le (p2ObjSet_nonempty_bddBelow (noEveSystem sys)).2
    ⟨p, f, α, tTh, hnoeve, rfl⟩

/-- No-EVE optimal latency lower-bounds `optValP sys` (`main.tex:369`). -/
theorem optValP_noEve_le_optValP (sys : SystemParams K) :
    optValP (noEveSystem sys) ≤ optValP sys := by
  rw [optValP_eq_optValP2, optValP_eq_optValP2]
  exact optValP2_noEve_le_optValP2 sys

/-- Monotonicity with respect to data size `d_k` (`main.tex:395`): increasing `dataSize`
componentwise (holding other parameters fixed) increases `totalLatencyUB` for any binary
offloading decision and positive `f_k, SR_k^{\mathrm{LB}}`. -/
theorem totalLatencyUB_mono_dataSize {sys₁ sys₂ : SystemParams K}
    (hd : ∀ k, sys₁.dataSize k ≤ sys₂.dataSize k)
    (hc : sys₁.cyclesPerBit = sys₂.cyclesPerBit) (hf0 : sys₁.localCap = sys₂.localCap)
    (hB : sys₁.bandwidth = sys₂.bandwidth) (hh : sys₁.pqesGain = sys₂.pqesGain)
    (hg : sys₁.estEveGain = sys₂.estEveGain) (heps : sys₁.maxError = sys₂.maxError)
    (hnR : sys₁.noiseRcd = sys₂.noiseRcd) (hnE : sys₁.noiseEve = sys₂.noiseEve)
    {p f α : Fin K → ℝ} {k : Fin K} (hα : α k = 0 ∨ α k = 1)
    (hf : α k = 1 → 0 < f k) (hsr : α k = 1 → 0 < secrecyRateLB sys₁ p k) :
    totalLatencyUB sys₁ p f α k ≤ totalLatencyUB sys₂ p f α k := by
  have hsr_eq : secrecyRateLB sys₁ p k = secrecyRateLB sys₂ p k :=
    secrecyRateLB_congr hh hg heps hnR hnE
  rcases hα with h0 | h1
  · rw [totalLatencyUB_of_zero sys₁ p f α h0, totalLatencyUB_of_zero sys₂ p f α h0]
    exact localLatency_mono_dataSize (hd k) (congrFun hc k) hf0
  · rw [totalLatencyUB_of_one sys₁ p f α h1, totalLatencyUB_of_one sys₂ p f α h1, ← hsr_eq]
    have htra := transmissionLatency_mono_dataSize (hd k) hB (hsr h1)
    have hoff := offloadingLatency_mono_dataSize (hd k) (congrFun hc k) (hf h1)
    linarith

/-- Monotonicity with respect to PQES computing capacity `f^{\mathrm{Tot}}` (`main.tex:401`):
increasing `totalCap` (holding all other parameters fixed) monotonically non-increases the optimal
total latency `optValP2` (and `optValP`). -/
theorem optValP2_anti_totalCap {sys₁ sys₂ : SystemParams K}
    (hd : sys₁.dataSize = sys₂.dataSize) (hc : sys₁.cyclesPerBit = sys₂.cyclesPerBit)
    (hf0 : sys₁.localCap = sys₂.localCap) (hB : sys₁.bandwidth = sys₂.bandwidth)
    (hh : sys₁.pqesGain = sys₂.pqesGain) (hg : sys₁.estEveGain = sys₂.estEveGain)
    (heps : sys₁.maxError = sys₂.maxError) (hnR : sys₁.noiseRcd = sys₂.noiseRcd)
    (hnE : sys₁.noiseEve = sys₂.noiseEve) (hpM : sys₁.maxPower = sys₂.maxPower)
    (hfTot : sys₁.totalCap ≤ sys₂.totalCap) :
    optValP2 sys₂ ≤ optValP2 sys₁ := by
  have hsr_eq : ∀ p k, secrecyRateLB sys₁ p k = secrecyRateLB sys₂ p k :=
    fun _ _ ↦ secrecyRateLB_congr hh hg heps hnR hnE
  have hlat_eq : ∀ p f α k, totalLatencyUB sys₁ p f α k = totalLatencyUB sys₂ p f α k :=
    fun p _ _ k ↦ totalLatencyUB_congr (congrFun hd k) (congrFun hc k) hf0 hB (hsr_eq p k)
  refine le_csInf (p2ObjSet_nonempty_bddBelow sys₁).1 ?_
  rintro v ⟨p, f, α, tTh, hfeas, rfl⟩
  have hfeas₂ : IsP2Feasible sys₂ p f α tTh := by
    refine ⟨hfeas.power_nonneg, fun k ↦ hpM ▸ hfeas.power_le_max k,
      le_trans hfeas.comp_cap hfTot, hfeas.binary, hfeas.alloc_pos, ?_, ?_⟩
    · intro k h1
      rw [← hsr_eq p k]
      exact hfeas.secrecyLB_pos k h1
    · intro k
      rw [← hlat_eq p f α k]
      exact hfeas.latencyUB_le k
  exact csInf_le (p2ObjSet_nonempty_bddBelow sys₂).2 ⟨p, f, α, tTh, hfeas₂, rfl⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Concrete non-degenerate two-device PLS-assisted offloading system with heterogeneous PQC
workloads, active offloading (RCD `0`), active friendly jamming (RCD `1`), strictly positive
secrecy rate under nonzero CSI uncertainty `\epsilon = 1/10 > 0`. -/
@[expose]
noncomputable def nonDegenerateSystem : SystemParams 2 where
  dataSize := ![10, 20]
  cyclesPerBit := ![2, 5]
  localCap := 1
  bandwidth := 1
  pqesGain := ![4, 1 / 10]
  estEveGain := ![1 / 5, 1]
  maxError := 1 / 10
  noiseRcd := 1
  noiseEve := 1
  totalCap := 4
  maxPower := 2
  dataSize_pos k := by fin_cases k <;> norm_num
  cyclesPerBit_pos k := by fin_cases k <;> norm_num
  localCap_pos := by norm_num
  bandwidth_pos := by norm_num
  pqesGain_nonneg k := by fin_cases k <;> norm_num
  maxError_nonneg := by norm_num
  maxError_le_estEveGain k := by fin_cases k <;> norm_num
  noiseRcd_pos := by norm_num
  noiseEve_pos := by norm_num
  totalCap_pos := by norm_num
  maxPower_pos := by norm_num

/-- Unconditional non-degenerate joint-hypothesis witness: `nonDegenerateSystem` simultaneously
inhabits `(P)`, `(P.1)`, `(P.2)`, `(SP1)`, and `(SP1.r)` with both an active offloading RCD
(achieving strictly positive worst-case secrecy rate `SR_0^{\mathrm{LB}} > 0`) and an active
friendly-jamming RCD under nonzero CSI uncertainty `\epsilon > 0`. -/
theorem nonDegenerate_joint_witness :
    let sys := nonDegenerateSystem
    let p : Fin 2 → ℝ := ![2, 2]
    let f : Fin 2 → ℝ := ![4, 1]
    let α : Fin 2 → ℝ := ![1, 0]
    let tTh : Fin 2 → ℝ := totalLatencyUB sys p f α
    0 < sys.maxError ∧
    (offloadingSet α).Nonempty ∧
    (nonOffloadingSet α).Nonempty ∧
    0 < secrecyRateLB sys p 0 ∧
    IsPFeasible sys p f α ∧
    IsP1Feasible sys p f α tTh ∧
    IsP2Feasible sys p f α tTh ∧
    IsSP1Feasible sys f α p tTh ∧
    IsSP1rFeasible sys f α p p tTh := by
  intro sys p f α tTh
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k ↦ by fin_cases k <;> norm_num [p]
  have hp_max : ∀ k, p k ≤ sys.maxPower := fun k ↦ by
    fin_cases k <;> norm_num [p, sys, nonDegenerateSystem]
  have hbin : IsBinary α := fun k ↦ by fin_cases k <;> simp [α]
  have hcap : ∑ k, α k * f k ≤ sys.totalCap := by
    rw [Fin.sum_univ_two]
    norm_num [α, f, sys, nonDegenerateSystem]
  have hf_pos : ∀ k, α k = 1 → 0 < f k := by
    intro k hk
    fin_cases k
    · norm_num [f]
    · norm_num [α] at hk
  have hrcd0 : rcdRate sys p 0 = Real.logb 2 (23 / 3) := by
    rw [rcdRate_eq_logb_div sys hp_nonneg 0, rcdTotalPower_eq_add_interfNoise,
      rcdInterfNoise_eq_sum_ite, Fin.sum_univ_two]
    dsimp only [sys, nonDegenerateSystem, p]
    norm_num
  have heve0 : eveRateUB sys p 0 = Real.logb 2 (17 / 14) := by
    rw [eveRateUB_eq_logb_div sys hp_nonneg 0, eveUBTotalPower_eq_sum_estEveGain,
      eveUBInterfNoise_eq_sum_estEveGain, Fin.sum_univ_two]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton]
    dsimp only [sys, nonDegenerateSystem, p]
    norm_num
  have hsr0_pos : 0 < secrecyRateLB sys p 0 := by
    apply secrecyRateLB_pos_of_lt
    rw [hrcd0, heve0]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hsr_pos : ∀ k, α k = 1 → 0 < secrecyRateLB sys p k := by
    intro k hk
    fin_cases k
    · exact hsr0_pos
    · norm_num [α] at hk
  have hp2 : IsP2Feasible sys p f α tTh :=
    ⟨hp_nonneg, hp_max, hcap, hbin, hf_pos, hsr_pos, fun _ ↦ le_rfl⟩
  have hp1 : IsP1Feasible sys p f α tTh := isP2Feasible_iff_isP1Feasible.mp hp2
  have hsp1 : IsSP1Feasible sys f α p tTh :=
    (isP2Feasible_iff_isSP1Feasible hbin hcap hf_pos).mp hp2
  have hsp1r : IsSP1rFeasible sys f α p p tTh := self_sp1rFeasible_of_sp1Feasible hsp1
  refine ⟨by norm_num [sys, nonDegenerateSystem],
    ⟨0, mem_offloadingSet.mpr (by norm_num [α])⟩,
    ⟨1, mem_nonOffloadingSet.mpr (by norm_num [α])⟩,
    hsr0_pos, hp1.base, hp1, hp2, hsp1, hsp1r⟩

/-- Unconditional non-degenerate witness for `SP3Decision`: a three-task instance that belongs to
`SP3Decision` alongside the concrete unsatisfiable instance `sp3UnsatInstance ∉ SP3Decision`. -/
theorem nonDegenerate_sp3Decision_witness :
    let x : SP3DecisionInstance :=
      ⟨[⟨5, 1, 1, 2⟩, ⟨4, 1, 1, 1⟩, ⟨4, 1, 1, 1⟩], 2, 9⟩
    x ∈ SP3Decision ∧ sp3UnsatInstance ∉ SP3Decision := by
  intro x
  refine ⟨⟨fun k ↦ if k = 0 then false else true, ?_, ?_⟩, sp3UnsatInstance_not_mem⟩
  · change (∑ k : Fin 3, if (if k = 0 then false else true) = true then
      ([⟨5, 1, 1, 2⟩, ⟨4, 1, 1, 1⟩, ⟨4, 1, 1, 1⟩] : List SP3Task)[k].allocCap else 0) ≤ 2
    rw [Fin.sum_univ_three]
    decide
  · change (∑ k : Fin 3, if (if k = 0 then false else true) = true then
      ([⟨5, 1, 1, 2⟩, ⟨4, 1, 1, 1⟩, ⟨4, 1, 1, 1⟩] : List SP3Task)[k].traTime +
        ([⟨5, 1, 1, 2⟩, ⟨4, 1, 1, 1⟩, ⟨4, 1, 1, 1⟩] : List SP3Task)[k].offTime
      else ([⟨5, 1, 1, 2⟩, ⟨4, 1, 1, 1⟩, ⟨4, 1, 1, 1⟩] : List SP3Task)[k].localTime) ≤ 9
    rw [Fin.sum_univ_three]
    decide

/-- Unconditional non-degenerate witness for `AOSCAIterate` and `IsValidAOSCAStep`: a two-device
system with active offloading (RCD `0`) and active local computing (RCD `1`) admitting an infinite
sequence of valid AO-SCA steps (`∀ r, IsValidAOSCAStep sys (seq r) (seq (r + 1))`). -/
theorem nonDegenerate_aoSca_witness :
    ∃ (sys : SystemParams 2) (seq : ℕ → AOSCAIterate sys),
      (offloadingSet (seq 0).mode).Nonempty ∧
      (nonOffloadingSet (seq 0).mode).Nonempty ∧
      ∀ r, IsValidAOSCAStep sys (seq r) (seq (r + 1)) := by
  let sys : SystemParams 2 :=
    { dataSize := ![10, 20]
      cyclesPerBit := ![2, 5]
      localCap := 1
      bandwidth := 1
      pqesGain := ![4, 0]
      estEveGain := ![0, 0]
      maxError := 0
      noiseRcd := 1
      noiseEve := 1
      totalCap := 4
      maxPower := 2
      dataSize_pos := fun k ↦ by fin_cases k <;> norm_num
      cyclesPerBit_pos := fun k ↦ by fin_cases k <;> norm_num
      localCap_pos := by norm_num
      bandwidth_pos := by norm_num
      pqesGain_nonneg := fun k ↦ by fin_cases k <;> norm_num
      maxError_nonneg := by norm_num
      maxError_le_estEveGain := fun k ↦ by fin_cases k <;> norm_num
      noiseRcd_pos := by norm_num
      noiseEve_pos := by norm_num
      totalCap_pos := by norm_num
      maxPower_pos := by norm_num }
  let α : Fin 2 → ℝ := ![1, 0]
  have hbin : IsBinary α := fun k ↦ by fin_cases k <;> simp [α]
  have hoff : offloadingSet α = {0} := by
    ext k
    rw [mem_offloadingSet, Finset.mem_singleton]
    fin_cases k <;> simp [α]
  have hoff_ne : (offloadingSet α).Nonempty := ⟨0, by rw [hoff]; simp⟩
  let p : Fin 2 → ℝ := ![2, 0]
  let f : Fin 2 → ℝ := sp2OptAlloc sys (offloadingSet α)
  let tTh : Fin 2 → ℝ := totalLatencyUB sys p f α
  have hp_nonneg : ∀ k, 0 ≤ p k := fun k ↦ by fin_cases k <;> norm_num [p]
  have hp_max : ∀ k, p k ≤ sys.maxPower := fun k ↦ by fin_cases k <;> norm_num [p, sys]
  have hcap : ∑ k, α k * f k ≤ sys.totalCap := by
    rw [sum_binary_mul hbin, sp2OptAlloc_sum_eq sys hoff_ne]
  have hf_pos : ∀ k, α k = 1 → 0 < f k := fun k _ ↦ sp2OptAlloc_pos sys hoff_ne k
  have hsurr_eq : ∀ q : Fin 2 → ℝ, scaSurrogateRate sys 0 p q = Real.logb 2 (4 * q 0 + 1) := by
    intro q
    rw [scaSurrogateRate_eq_logb_of_zero_interf_eve sys
      (fun j hj ↦ by fin_cases j <;> simp_all [sys])
      (fun j ↦ by fin_cases j <;> norm_num [sys]) rfl rfl rfl p q]
    congr 1
    dsimp only [sys]
    norm_num
    ring
  have hsr0_eq : secrecyRateLB sys p 0 = Real.logb 2 9 := by
    have heq := scaSurrogateRate_self sys hp_nonneg 0
    rw [hsurr_eq p] at heq
    have h9 : (4 * p 0 + 1 : ℝ) = 9 := by norm_num [p]
    rw [h9] at heq
    have hnonneg : 0 ≤ rcdRate sys p 0 - eveRateUB sys p 0 := by
      rw [← heq]
      exact Real.logb_nonneg (by norm_num) (by norm_num)
    rw [secrecyRateLB_eq_sub_of_le sys (sub_nonneg.mp hnonneg), ← heq]
  have hsr0_pos : 0 < secrecyRateLB sys p 0 := by
    rw [hsr0_eq]
    exact Real.logb_pos (by norm_num) (by norm_num)
  have hsr_pos : ∀ k, α k = 1 → 0 < secrecyRateLB sys p k := by
    intro k hk
    fin_cases k
    · exact hsr0_pos
    · norm_num [α] at hk
  have hp2 : IsP2Feasible sys p f α tTh :=
    ⟨hp_nonneg, hp_max, hcap, hbin, hf_pos, hsr_pos, fun _ ↦ le_rfl⟩
  let it : AOSCAIterate sys := ⟨p, f, α, tTh, hp2⟩
  refine ⟨sys, fun _ ↦ it, hoff_ne, ⟨1, mem_nonOffloadingSet.mpr (by norm_num [it, α])⟩, fun _ ↦ ?_⟩
  have hsp1r : IsSP1rFeasible sys f α p p tTh :=
    self_sp1rFeasible_of_sp1Feasible ((isP2Feasible_iff_isSP1Feasible hbin hcap hf_pos).mp hp2)
  refine ⟨tTh, hsp1r, ?_, ?_, le_rfl⟩
  · intro p' t' hfeas'
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have ht1 : tTh 1 ≤ t' 1 := by
      have hloc := hfeas'.nonOff_latency_le 1 (by norm_num [it, α])
      have heq1 : tTh 1 = localLatency sys 1 := totalLatencyUB_of_zero sys p f α (by norm_num [α])
      linarith
    have ht0 : tTh 0 ≤ t' 0 := by
      have hgt := hfeas'.off_time_gt 0 (by norm_num [it, α])
      have hrate := hfeas'.off_surrogate_ge 0 (by norm_num [it, α])
      rw [hsurr_eq p'] at hrate
      have hlog_le : Real.logb 2 (4 * p' 0 + 1) ≤ Real.logb 2 9 := by
        apply Real.logb_le_logb_of_le (by norm_num)
        · linarith [hfeas'.power_nonneg 0]
        · linarith [hfeas'.power_le_max 0]
      have hreq_le : requiredSecrecyRate sys f 0 (t' 0) ≤ secrecyRateLB sys p 0 := by
        rw [hsr0_eq]
        exact le_trans hrate hlog_le
      have hle_ub := ((sp1Cons_iff_totalLatencyUB_le sys (α := α) (by norm_num [α])).mpr
        ⟨hgt, hreq_le⟩).2
      exact hle_ub
    linarith
  · simp only [it, hoff_ne, ↓reduceIte]
    rfl

end Papers.arxiv_2504_09437
