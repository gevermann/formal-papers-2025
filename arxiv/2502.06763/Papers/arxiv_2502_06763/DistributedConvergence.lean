module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Abdelmouamin Messilem, Guido
   Carnevale, Ruggero Carli, "Distributed Constraint-Coupled Optimization: Harnessing
   ADMM-consensus for robustness", arXiv:2502.06763, https://arxiv.org/abs/2502.06763. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06763.CentralizedAnalysis
public import Papers.arxiv_2502_06763.DistributedConsensus
public import Papers.arxiv_2502_06763.ProblemSetup

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Distributed Convergence, Robust Asynchronous Variant, and Microgrid Model

Formalization of the main distributed convergence theorem (Algorithm 1), its asynchronous
packet-loss variant (Algorithm 2), and the three-phase microgrid ancillary-services case study:

* **Agent-wise synchronous protocol**: `algOneProxy`, `algOneMsg`, `algOnePrimalStep`,
  `algOneDualStep`, `algOneDartStep`, and `distTraj_succ_algOne_eq`, proving exact equivalence
  between neighborhood-summed agent updates and `distTraj`.
* **Exponential convergence**: `distTraj_exp_decay`, `distTraj_primal_dual_exp_decay`, and
  `distTraj_uniform_split_exp_decay`, instantiating the two-timescale composite Lyapunov theorem
  under standard Lean axioms.
* **Asynchronous and packet-loss protocol**: `robustAdmmMsg`, `robustAlgStep`, `robustAlgTraj`,
  synchronous specialization (`robustAlgStep_all_active_recv_eq_distStep`), local freeze/update
  characterization (`robustAlgStep_local_cases`), and arbitrary-schedule fixed-point invariance
  (`robustAlgStep_fixed_of_consensus`).
* **Microgrid ancillary services**: `microgridCost`, `microgridCoupling`,
  `microgrid_isProblemAssumptions` (for `R_g > 0`, `a_i > 0`, `b_i = 0`), and
  `not_differentiableAt_microgridLoss_zero` (sharpness at `x_i = 0` when `b_i ≠ 0`).
* **Concrete non-vacuity witness**: `twoAgent_distributedConvergence_witness`.

## Source correspondence

Formalizes Algorithm 1, Theorem 1 (`\label{th:convegence}`, `(8)`),
Section `\label{sec:proof}`, Section `\label{sec:robust_algorithm}`,
and Section `\label{sec:numerical_simulations}` (`(19)`–`(23)`,
`\label{eq:cost}`–`\label{eq:problem_dis}`) of `main_.tex`
(`arXiv:2502.06763`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2502_06763.ErrataWitnesses`
regarding the local constraint offset `b_i` vs `b`, the `λ_t - 1 λ^*` shorthand in `(8)`,
the `α` vs `β` relaxation symbol, and non-differentiability of `b_i ‖x_i‖` at `0`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix SimpleGraph
open PaperLib
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2502_06763

/-! ### Agent-wise Algorithm 1 formulation -/

section AlgorithmOne

/-- Agent `i`'s local closed-form proxy pair `(α̂_i^x, α̂_i^λ)` computed using neighbor sum over
`j ∈ agentNeighbors G i`, modeling
`(1 + ρ deg_i)⁻¹ * ([A_i x_i - b_i; λ_i] + ∑_{j ∈ N_i} z_{ij})`. -/
def algOneProxy {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ : ℝ) (i : Fin N)
    (xi : LocalPrimal n i) (lami : ConsensusDual m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) : ConsensusDual m × ConsensusDual m :=
  (WithLp.toLp 2 fun k : Fin m ↦
      (1 + ρ * (agentDegree G i : ℝ))⁻¹ *
        ((localCoupledLin (A_loc i) xi - b_loc i) k +
          ∑ j ∈ agentNeighbors G i,
            if h : G.Adj i j then z (⟨(i, j), h⟩, (0, k)) else 0),
   WithLp.toLp 2 fun k : Fin m ↦
      (1 + ρ * (agentDegree G i : ℝ))⁻¹ *
        (lami k +
          ∑ j ∈ agentNeighbors G i,
            if h : G.Adj i j then z (⟨(i, j), h⟩, (1, k)) else 0))

/-- First component of `algOneProxy` equals `localPrimalProxy`. -/
@[simp, grind =]
theorem algOneProxy_fst_eq_localPrimalProxy {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ : ℝ) (i : Fin N)
    (xi : LocalPrimal n i) (lami : ConsensusDual m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    (algOneProxy G A_loc b_loc ρ i xi lami z).1 =
      localPrimalProxy G A_loc b_loc ρ i xi z := by
  ext k
  have hdeg : agentDegree G i = G.degree i := rfl
  simp only [algOneProxy, localPrimalProxy_apply, hdeg, PiLp.toLp_apply]
  congr 2
  have hsum :
      (∑ d : G.Dart with d.fst = i, z (d, (0, k))) =
        ∑ d : G.Dart with d.fst = i,
          if h : G.Adj d.fst d.snd then z (⟨(d.fst, d.snd), h⟩, (0, k)) else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with h
    · rfl
    · exact absurd d.adj h
  rw [hsum, sum_dart_fst_eq_sum_agentNeighbors G i
    (fun a b ↦ if h : G.Adj a b then z (⟨(a, b), h⟩, (0, k)) else 0)]

/-- Second component of `algOneProxy` equals `localDualProxy`. -/
@[simp, grind =]
theorem algOneProxy_snd_eq_localDualProxy {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ : ℝ) (i : Fin N)
    (xi : LocalPrimal n i) (lami : ConsensusDual m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    (algOneProxy G A_loc b_loc ρ i xi lami z).2 =
      localDualProxy G ρ i lami z := by
  ext k
  have hdeg : agentDegree G i = G.degree i := rfl
  simp only [algOneProxy, localDualProxy_apply, hdeg, PiLp.toLp_apply]
  congr 2
  have hsum :
      (∑ d : G.Dart with d.fst = i, z (d, (1, k))) =
        ∑ d : G.Dart with d.fst = i,
          if h : G.Adj d.fst d.snd then z (⟨(d.fst, d.snd), h⟩, (1, k)) else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with h
    · rfl
    · exact absurd d.adj h
  rw [hsum, sum_dart_fst_eq_sum_agentNeighbors G i
    (fun a b ↦ if h : G.Adj a b then z (⟨(a, b), h⟩, (1, k)) else 0)]

/-- Local message `m_{i → j} = -z_{ij} + 2 * ρ * (α̂_i^x, α̂_i^λ)` transmitted along dart `d`
from `d.fst` to `d.snd`. -/
def algOneMsg {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ : ℝ)
    (x : PrimalSpace n) (lam : AgentDual N m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (d : G.Dart) (r : Fin 2 × Fin m) : ℝ :=
  -z (d, r) + 2 * ρ *
    if r.1 = 0 then (algOneProxy G A_loc b_loc ρ d.fst (blockProj x d.fst)
      (agentDualBlock lam d.fst) z).1 r.2
    else (algOneProxy G A_loc b_loc ρ d.fst (blockProj x d.fst)
      (agentDualBlock lam d.fst) z).2 r.2

/-- Local primal gradient-descent update for agent `i` driven by its consensus-ADMM dual proxy. -/
def algOnePrimalStep {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ γ : ℝ) (i : Fin N)
    (xi : LocalPrimal n i) (lami : ConsensusDual m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) : LocalPrimal n i :=
  xi - γ • (gradient (f_loc i) xi +
    (localCoupledLin (A_loc i)).adjoint (algOneProxy G A_loc b_loc ρ i xi lami z).2)

/-- Local dual ascent and consensus-penalty update for agent `i` driven by its consensus-ADMM
proxies. -/
def algOneDualStep {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ γ : ℝ) (i : Fin N)
    (xi : LocalPrimal n i) (lami : ConsensusDual m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) : ConsensusDual m :=
  lami + γ • (κ • ((algOneProxy G A_loc b_loc ρ i xi lami z).2 - lami) +
    (algOneProxy G A_loc b_loc ρ i xi lami z).1)

/-- Edge-variable update along dart `d` using received neighbor message `algOneMsg ... d.symm`. -/
def algOneDartStep {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (x : PrimalSpace n) (lam : AgentDual N m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (p : G.Dart × (Fin 2 × Fin m)) : ℝ :=
  (1 - β) * z p + β * algOneMsg G A_loc b_loc ρ x lam z p.1.symm p.2

/-- Exact step-level equivalence between the agent-wise neighbor-summed local updates and the
aggregate distributed trajectory `distTraj`. -/
theorem distTraj_succ_algOne_eq {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β γ : ℝ)
    (p₀ : WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ))
    (t : ℕ) :
    let pt := distTraj G f_loc A_loc b_loc κ ρ β γ p₀ t
    let pnext := distTraj G f_loc A_loc b_loc κ ρ β γ p₀ (t + 1)
    (∀ i : Fin N, blockProj pnext.1.fst i =
      algOnePrimalStep G f_loc A_loc b_loc ρ γ i
        (blockProj pt.1.fst i) (agentDualBlock pt.1.snd i) pt.2) ∧
    (∀ i : Fin N, agentDualBlock pnext.1.snd i =
      algOneDualStep G A_loc b_loc κ ρ γ i
        (blockProj pt.1.fst i) (agentDualBlock pt.1.snd i) pt.2) ∧
    (pnext.2 = algOneDartStep G A_loc b_loc ρ β pt.1.fst pt.1.snd pt.2) := by
  intro pt pnext
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, funext fun ⟨d, ⟨a, k⟩⟩ ↦ ?_⟩
  · change blockProj (pt.1 + γ • distSlowDrift G f_loc A_loc b_loc κ ρ pt.1 pt.2).fst i = _
    rw [WithLp.add_fst, WithLp.smul_fst, blockProj_add, blockProj_smul,
      distSlowDrift_fst_blockProj]
    simp only [algOnePrimalStep, algOneProxy_snd_eq_localDualProxy]
    have hneg : ∀ u v : LocalPrimal n i, -u - v = -(u + v) := fun u v ↦ by abel
    rw [hneg, smul_neg, ← sub_eq_add_neg]
  · change agentDualBlock (pt.1 + γ • distSlowDrift G f_loc A_loc b_loc κ ρ pt.1 pt.2).snd i = _
    ext k
    simp only [WithLp.add_snd, WithLp.smul_snd, agentDualBlock_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, algOneDualStep, algOneProxy_fst_eq_localPrimalProxy,
      algOneProxy_snd_eq_localDualProxy]
    have hsnd := congrArg (fun v : ConsensusDual m ↦ v k)
      (distSlowDrift_snd_agentDualBlock G f_loc A_loc b_loc κ ρ pt.1 pt.2 i)
    rw [agentDualBlock_apply] at hsnd
    rw [hsnd]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
      agentDualBlock_apply]
  · change distAdmmStep G A_loc b_loc ρ β pt.1 pt.2 (d, (a, k)) =
      algOneDartStep G A_loc b_loc ρ β pt.1.fst pt.1.snd pt.2 (d, (a, k))
    fin_cases a
    · change distAdmmStep G A_loc b_loc ρ β pt.1 pt.2 (d, (0, k)) = _
      rw [distAdmmStep_apply_zero, algOneDartStep, algOneMsg]
      simp [Dart.fst_symm]
    · change distAdmmStep G A_loc b_loc ρ β pt.1 pt.2 (d, (1, k)) = _
      rw [distAdmmStep_apply_one, algOneDartStep, algOneMsg]
      simp [Dart.fst_symm]

end AlgorithmOne

/-! ### Exponential convergence under split local offsets -/

section MainConvergenceTheorem

/-- **Composite tracking-norm exponential convergence**: on a connected network `G`, under
`IsProblemAssumptions f_loc A_loc`, any local constraint splitting `∑ i, b_loc i = b`, `0 < κ`,
`0 < ρ`, and `β ∈ Set.Ioo 0 1`, there exists `γBar > 0` such that for every `γ ∈ Set.Ioo 0 γBar`,
the distributed primal-dual consensus trajectory `distTraj` converges exponentially to the unique
consensus saddle point `(xStar, consensusLift N m lamStar)` and quasi-steady-state equilibrium
manifold `admmReducedEq`. -/
theorem distTraj_exp_decay {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected) [DecidableRel G.Adj]
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    {b_loc : Fin N → ConsensusDual m} {b : ConsensusDual m} (hb : ∑ i : Fin N, b_loc i = b)
    {κ ρ β : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {xStar : PrimalSpace n} {lamStar : ConsensusDual m}
    (hstd : IsStdSaddlePoint f_loc A_loc b xStar lamStar) :
    let χStar : WithLp 2 (PrimalSpace n × AgentDual N m) :=
      WithLp.toLp 2 (xStar, consensusLift N m lamStar)
    ∃ γBar > 0, ∀ γ ∈ Set.Ioo 0 γBar, ∃ a₀ > 0, ∃ a₂ > 0,
      ∀ (p₀ : WithLp 2 (PrimalSpace n × AgentDual N m) ×
          (G.Dart × (Fin 2 × Fin m) → ℝ)) (t : ℕ),
        let pt := distTraj G f_loc A_loc b_loc κ ρ β γ p₀ t
        Real.sqrt (‖pt.1 - χStar‖ ^ 2 +
            ‖zPerpProj m G ρ β pt.2 - admmReducedEq G A_loc b_loc ρ β pt.1‖ ^ 2) ≤
          a₀ * Real.sqrt (‖p₀.1 - χStar‖ ^ 2 +
              ‖zPerpProj m G ρ β p₀.2 - admmReducedEq G A_loc b_loc ρ β p₀.1‖ ^ 2) *
            Real.exp (-a₂ * (t : ℝ)) := by
  intro χStar
  obtain ⟨_, _, cLo, cHi, c₁, c₂, c₃, _, _, hW⟩ :=
    isSlowLyapunov_centralizedLyapunov hG hAssump hκ hstd
  obtain ⟨U, b₁, b₂, b₃, b₄, _, _, hU⟩ :=
    exists_admm_fastLyapunov G A_loc b_loc hρ hβ
  have hgStar : centralizedDrift f_loc A_loc b κ χStar = 0 :=
    (centralizedDrift_eq_zero_iff hG hAssump hκ hstd χStar).2 rfl
  obtain ⟨Lg, _, hLg⟩ := lipschitz_centralizedDrift hAssump b κ
  obtain ⟨Lgt, _, hLgt⟩ := lipschitz_distReducedDrift hG hb κ hρ hβ
  obtain ⟨Leq, _, hLeq⟩ := lipschitz_admmReducedEq G A_loc b_loc ρ β
  obtain ⟨γBar, hγBar, hdecay⟩ :=
    Optimization.exists_stepsize_twoTimeScale_exp_decay hW hU hgStar hLg hLgt hLeq
  refine ⟨γBar, hγBar, fun γ hγ ↦ ?_⟩
  obtain ⟨a₀, ha₀, a₂, ha₂, htraj⟩ := hdecay γ hγ
  refine ⟨a₀, ha₀, a₂, ha₂, fun p₀ t ↦ ?_⟩
  have hproj := distTraj_proj_eq_twoTimeScaleTraj G f_loc A_loc b_loc κ hρ hβ γ p₀ t
  have hstep := htraj (p₀.1, zPerpProj m G ρ β p₀.2) t
  have h1 : (distTraj G f_loc A_loc b_loc κ ρ β γ p₀ t).1 =
      (Optimization.twoTimeScaleTraj
        (distReducedDrift G f_loc A_loc b_loc κ ρ β)
        (admmReducedStep G A_loc b_loc ρ β) γ (p₀.1, zPerpProj m G ρ β p₀.2) t).1 :=
    congrArg Prod.fst hproj
  have h2 : zPerpProj m G ρ β (distTraj G f_loc A_loc b_loc κ ρ β γ p₀ t).2 =
      (Optimization.twoTimeScaleTraj
        (distReducedDrift G f_loc A_loc b_loc κ ρ β)
        (admmReducedStep G A_loc b_loc ρ β) γ (p₀.1, zPerpProj m G ρ β p₀.2) t).2 :=
    congrArg Prod.snd hproj
  simpa only [h1, h2] using hstep

/-- **Primal-dual Euclidean exponential convergence**: under the hypotheses of `distTraj_exp_decay`,
for every initial state `p₀` and `γ ∈ Set.Ioo 0 γBar`, there exist `a₁ > 0` and `a₂ > 0` such that
the stacked primal-dual error `‖pt.1 - WithLp.toLp 2 (xStar, consensusLift N m lamStar)‖` is bounded
by `a₁ * exp (-a₂ * t)` for all `t : ℕ`. -/
theorem distTraj_primal_dual_exp_decay {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected) [DecidableRel G.Adj]
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    {b_loc : Fin N → ConsensusDual m} {b : ConsensusDual m} (hb : ∑ i : Fin N, b_loc i = b)
    {κ ρ β : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {xStar : PrimalSpace n} {lamStar : ConsensusDual m}
    (hstd : IsStdSaddlePoint f_loc A_loc b xStar lamStar) :
    ∃ γBar > 0, ∀ γ ∈ Set.Ioo 0 γBar,
      ∀ (p₀ : WithLp 2 (PrimalSpace n × AgentDual N m) ×
          (G.Dart × (Fin 2 × Fin m) → ℝ)),
        ∃ a₁ > 0, ∃ a₂ > 0, ∀ t : ℕ,
          let pt := distTraj G f_loc A_loc b_loc κ ρ β γ p₀ t
          ‖pt.1 - WithLp.toLp 2 (xStar, consensusLift N m lamStar)‖ ≤
            a₁ * Real.exp (-a₂ * (t : ℝ)) := by
  obtain ⟨γBar, hγBar, hmain⟩ := distTraj_exp_decay hG hAssump hb hκ hρ hβ hstd
  refine ⟨γBar, hγBar, fun γ hγ p₀ ↦ ?_⟩
  obtain ⟨a₀, ha₀, a₂, ha₂, hbound⟩ := hmain γ hγ
  set S0 := Real.sqrt
    (‖p₀.1 - WithLp.toLp 2 (xStar, consensusLift N m lamStar)‖ ^ 2 +
      ‖zPerpProj m G ρ β p₀.2 - admmReducedEq G A_loc b_loc ρ β p₀.1‖ ^ 2)
  have ha₁ : 0 < max (a₀ * S0) 1 := lt_max_of_lt_right zero_lt_one
  refine ⟨max (a₀ * S0) 1, ha₁, a₂, ha₂, fun t ↦ ?_⟩
  set pt := distTraj G f_loc A_loc b_loc κ ρ β γ p₀ t
  have hnorm_le : ‖pt.1 - WithLp.toLp 2 (xStar, consensusLift N m lamStar)‖ ≤
      Real.sqrt (‖pt.1 - WithLp.toLp 2 (xStar, consensusLift N m lamStar)‖ ^ 2 +
        ‖zPerpProj m G ρ β pt.2 - admmReducedEq G A_loc b_loc ρ β pt.1‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h1 := hbound p₀ t
  dsimp only at h1
  calc ‖pt.1 - WithLp.toLp 2 (xStar, consensusLift N m lamStar)‖
      ≤ Real.sqrt (‖pt.1 - WithLp.toLp 2 (xStar, consensusLift N m lamStar)‖ ^ 2 +
          ‖zPerpProj m G ρ β pt.2 - admmReducedEq G A_loc b_loc ρ β pt.1‖ ^ 2) := hnorm_le
    _ ≤ a₀ * S0 * Real.exp (-a₂ * (t : ℝ)) := h1
    _ ≤ max (a₀ * S0) 1 * Real.exp (-a₂ * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Canonical uniform-split instantiation `b_loc i := (1 / (N : ℝ)) • b` of `distTraj_exp_decay`. -/
theorem distTraj_uniform_split_exp_decay {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected) [DecidableRel G.Adj]
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    (b : ConsensusDual m) {κ ρ β : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {xStar : PrimalSpace n} {lamStar : ConsensusDual m}
    (hstd : IsStdSaddlePoint f_loc A_loc b xStar lamStar) :
    let b_loc : Fin N → ConsensusDual m := fun _ ↦ (1 / (N : ℝ)) • b
    let χStar : WithLp 2 (PrimalSpace n × AgentDual N m) :=
      WithLp.toLp 2 (xStar, consensusLift N m lamStar)
    ∃ γBar > 0, ∀ γ ∈ Set.Ioo 0 γBar, ∃ a₀ > 0, ∃ a₂ > 0,
      ∀ (p₀ : WithLp 2 (PrimalSpace n × AgentDual N m) ×
          (G.Dart × (Fin 2 × Fin m) → ℝ)) (t : ℕ),
        let pt := distTraj G f_loc A_loc b_loc κ ρ β γ p₀ t
        Real.sqrt (‖pt.1 - χStar‖ ^ 2 +
            ‖zPerpProj m G ρ β pt.2 - admmReducedEq G A_loc b_loc ρ β pt.1‖ ^ 2) ≤
          a₀ * Real.sqrt (‖p₀.1 - χStar‖ ^ 2 +
              ‖zPerpProj m G ρ β p₀.2 - admmReducedEq G A_loc b_loc ρ β p₀.1‖ ^ 2) *
            Real.exp (-a₂ * (t : ℝ)) := by
  have : NeZero N := neZero_of_connected hG
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hb : (∑ _i : Fin N, (1 / (N : ℝ)) • b) = b := by
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hN]
  exact distTraj_exp_decay hG hAssump hb hκ hρ hβ hstd

end MainConvergenceTheorem

/-! ### Robust asynchronous and packet-loss protocol -/

section RobustAlgorithm

/-- Local ADMM message transmitted by `j` to `i` (`m_{j → i}`) evaluated from `(x, lam, z)` using
`localPrimalProxy` and `localDualProxy` at the sender vertex `d.fst`. -/
def robustAdmmMsg {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ : ℝ)
    (x : PrimalSpace n) (lam : AgentDual N m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (d : G.Dart) (r : Fin 2 × Fin m) : ℝ :=
  -z (d, r) + 2 * ρ *
    if r.1 = 0 then localPrimalProxy G A_loc b_loc ρ d.fst (blockProj x d.fst) z r.2
    else localDualProxy G ρ d.fst (agentDualBlock lam d.fst) z r.2

/-- `algOneMsg` and `robustAdmmMsg` compute the identical neighbor message formula. -/
@[simp]
theorem algOneMsg_eq_robustAdmmMsg {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ : ℝ)
    (x : PrimalSpace n) (lam : AgentDual N m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (d : G.Dart) (r : Fin 2 × Fin m) :
    algOneMsg G A_loc b_loc ρ x lam z d r =
      robustAdmmMsg G A_loc b_loc ρ x lam z d r := by
  simp [algOneMsg, robustAdmmMsg]

/-- One step of the asynchronous and packet-loss distributed protocol, parameterized by
agent-activity mask `active : Fin N → Bool` and packet-reception mask `recv : G.Dart → Bool`
(where `recv d = true` means agent `d.fst` receives `m_{d.snd → d.fst}` from neighbor `d.snd`). -/
def robustAlgStep {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β γ : ℝ)
    (active : Fin N → Bool) (recv : G.Dart → Bool)
    (p : WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ)) :
    WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ) :=
  let drift := distSlowDrift G f_loc A_loc b_loc κ ρ p.1 p.2
  (WithLp.toLp 2
     (blockAssemble fun i ↦
        if active i then blockProj p.1.fst i + γ • blockProj drift.fst i
        else blockProj p.1.fst i,
      WithLp.toLp 2 fun q : Fin N × Fin m ↦
        if active q.1 then p.1.snd q + γ • drift.snd q else p.1.snd q),
   fun ⟨d, r⟩ ↦
     if active d.fst && recv d then
       (1 - β) * p.2 (d, r) +
         β * robustAdmmMsg G A_loc b_loc ρ p.1.fst p.1.snd p.2 d.symm r
     else p.2 (d, r))

/-- Definitional unfolding of `robustAlgStep`. -/
theorem robustAlgStep_def {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β γ : ℝ)
    (active : Fin N → Bool) (recv : G.Dart → Bool)
    (p : WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ)) :
    robustAlgStep G f_loc A_loc b_loc κ ρ β γ active recv p =
      let drift := distSlowDrift G f_loc A_loc b_loc κ ρ p.1 p.2
      (WithLp.toLp 2
         (blockAssemble fun i ↦
            if active i then blockProj p.1.fst i + γ • blockProj drift.fst i
            else blockProj p.1.fst i,
          WithLp.toLp 2 fun q : Fin N × Fin m ↦
            if active q.1 then p.1.snd q + γ • drift.snd q else p.1.snd q),
       fun ⟨d, r⟩ ↦
         if active d.fst && recv d then
           (1 - β) * p.2 (d, r) +
             β * robustAdmmMsg G A_loc b_loc ρ p.1.fst p.1.snd p.2 d.symm r
         else p.2 (d, r)) := rfl

/-- When all agents are active and no packets are lost (`active = fun _ ↦ true`,
`recv = fun _ ↦ true`), `robustAlgStep` coincides identically with `distStep`. -/
theorem robustAlgStep_all_active_recv_eq_distStep {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β γ : ℝ)
    (p : WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ)) :
    robustAlgStep G f_loc A_loc b_loc κ ρ β γ (fun _ ↦ true) (fun _ ↦ true) p =
      distStep G f_loc A_loc b_loc κ ρ β γ p := by
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) (funext fun ⟨d, ⟨a, k⟩⟩ ↦ ?_)
  · change (robustAlgStep G f_loc A_loc b_loc κ ρ β γ (fun _ ↦ true) (fun _ ↦ true) p).1.fst =
      (distStep G f_loc A_loc b_loc κ ρ β γ p).1.fst
    simp only [robustAlgStep_def, distStep_def, WithLp.toLp_fst, ite_true, WithLp.add_fst,
      WithLp.smul_fst]
    ext ⟨i, j⟩
    simp only [blockAssemble_apply, PiLp.add_apply, PiLp.smul_apply, blockProj_apply, smul_eq_mul]
  · ext q
    simp [robustAlgStep_def, distStep_def]
  · fin_cases a
    · change (if (fun _ ↦ true) d.fst && (fun _ ↦ true) d then
          (1 - β) * p.2 (d, (0, k)) +
            β * robustAdmmMsg G A_loc b_loc ρ p.1.fst p.1.snd p.2 d.symm (0, k)
        else p.2 (d, (0, k))) = distAdmmStep G A_loc b_loc ρ β p.1 p.2 (d, (0, k))
      rw [Bool.and_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), robustAdmmMsg,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Dart.fst_symm, distAdmmStep_apply_zero]
    · change (if (fun _ ↦ true) d.fst && (fun _ ↦ true) d then
          (1 - β) * p.2 (d, (1, k)) +
            β * robustAdmmMsg G A_loc b_loc ρ p.1.fst p.1.snd p.2 d.symm (1, k)
        else p.2 (d, (1, k))) = distAdmmStep G A_loc b_loc ρ β p.1 p.2 (d, (1, k))
      have hne : ((1 : Fin 2) = 0) → False := by decide
      rw [Bool.and_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), robustAdmmMsg,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Dart.fst_symm,
        distAdmmStep_apply_one]

/-- Time-varying trajectory of `robustAlgStep` under activation schedule `active : ℕ → Fin N → Bool`
and packet-reception schedule `recv : ℕ → G.Dart → Bool`. -/
def robustAlgTraj {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β γ : ℝ)
    (active : ℕ → Fin N → Bool) (recv : ℕ → G.Dart → Bool)
    (p₀ : WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ)) :
    ℕ → WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ)
  | 0 => p₀
  | t + 1 =>
    robustAlgStep G f_loc A_loc b_loc κ ρ β γ (active t) (recv t)
      (robustAlgTraj G f_loc A_loc b_loc κ ρ β γ active recv p₀ t)

/-- Agent-local update characterization of `robustAlgStep` (inactive agents freeze all variables;
lost-packet edges keep prior `z (d, r)`). -/
theorem robustAlgStep_local_cases {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β γ : ℝ)
    (active : Fin N → Bool) (recv : G.Dart → Bool)
    (p : WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ)) :
    let pnext := robustAlgStep G f_loc A_loc b_loc κ ρ β γ active recv p
    (∀ i : Fin N, active i = false →
      blockProj pnext.1.fst i = blockProj p.1.fst i ∧
      agentDualBlock pnext.1.snd i = agentDualBlock p.1.snd i) ∧
    (∀ i : Fin N, active i = true →
      blockProj pnext.1.fst i =
        algOnePrimalStep G f_loc A_loc b_loc ρ γ i
          (blockProj p.1.fst i) (agentDualBlock p.1.snd i) p.2 ∧
      agentDualBlock pnext.1.snd i =
        algOneDualStep G A_loc b_loc κ ρ γ i
          (blockProj p.1.fst i) (agentDualBlock p.1.snd i) p.2) ∧
    (∀ d : G.Dart, ∀ r : Fin 2 × Fin m,
      (active d.fst = false ∨ recv d = false) → pnext.2 (d, r) = p.2 (d, r)) := by
  intro pnext
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun d r hdrop ↦ ?_⟩
  · constructor
    · simp [pnext, robustAlgStep_def, hi]
    · ext k
      simp [pnext, robustAlgStep_def, hi]
  · constructor
    · simp only [pnext, robustAlgStep_def, WithLp.toLp_fst, blockProj_blockAssemble, hi, ↓reduceIte,
        distSlowDrift_fst_blockProj, algOnePrimalStep, algOneProxy_snd_eq_localDualProxy]
      have hneg : ∀ u v : LocalPrimal n i, -u - v = -(u + v) := fun u v ↦ by abel
      rw [hneg, smul_neg, ← sub_eq_add_neg]
    · ext k
      simp only [pnext, robustAlgStep_def, WithLp.toLp_snd, agentDualBlock_apply, hi, ↓reduceIte,
        algOneDualStep, algOneProxy_fst_eq_localPrimalProxy,
        algOneProxy_snd_eq_localDualProxy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.sub_apply]
      have hsnd := congrArg (fun v : ConsensusDual m ↦ v k)
        (distSlowDrift_snd_agentDualBlock G f_loc A_loc b_loc κ ρ p.1 p.2 i)
      rw [agentDualBlock_apply] at hsnd
      rw [hsnd]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
        agentDualBlock_apply]
  · have hbool : (active d.fst && recv d) = false := by
      rcases hdrop with h | h <;> simp [h]
    dsimp only [pnext, robustAlgStep_def]
    rw [hbool]
    rfl

/-- Fixed-point invariance of `robustAlgStep` under **arbitrary** activation masks `active` and
packet-loss masks `recv`: at the optimal saddle-point + equilibrium ADMM pair
`pStar = (WithLp.toLp 2 (xStar, consensusLift N m lamStar), M *ᵥ zEq χStar)`, every step of
`robustAlgStep` fixes `pStar` regardless of which agents wake up or which packets are dropped. -/
theorem robustAlgStep_fixed_of_consensus {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected) [DecidableRel G.Adj]
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    (hAssump : IsProblemAssumptions f_loc A_loc)
    {b_loc : Fin N → ConsensusDual m} {b : ConsensusDual m} (hb : ∑ i : Fin N, b_loc i = b)
    {κ ρ β : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (γ : ℝ)
    {xStar : PrimalSpace n} {lamStar : ConsensusDual m}
    (hstd : IsStdSaddlePoint f_loc A_loc b xStar lamStar)
    (active : Fin N → Bool) (recv : G.Dart → Bool) :
    let χStar : WithLp 2 (PrimalSpace n × AgentDual N m) :=
      WithLp.toLp 2 (xStar, consensusLift N m lamStar)
    let zStar : G.Dart × (Fin 2 × Fin m) → ℝ :=
      admmBasisM m G ρ β *ᵥ (admmReducedEq G A_loc b_loc ρ β χStar).ofLp
    robustAlgStep G f_loc A_loc b_loc κ ρ β γ active recv (χStar, zStar) = (χStar, zStar) := by
  intro χStar zStar
  have hdrift : distSlowDrift G f_loc A_loc b_loc κ ρ χStar zStar = 0 := by
    have heq : distSlowDrift G f_loc A_loc b_loc κ ρ χStar zStar =
        distReducedDrift G f_loc A_loc b_loc κ ρ β χStar (admmReducedEq G A_loc b_loc ρ β χStar) :=
      rfl
    rw [heq, distReducedDrift_admmReducedEq hG hb κ hρ hβ χStar]
    exact (centralizedDrift_eq_zero_iff hG hAssump hκ hstd χStar).2 rfl
  have hfix_z : Optimization.consensusAdmmMatrix G (Fin 2 × Fin m) ρ β *ᵥ zStar +
      Optimization.consensusAdmmInput G (Fin 2 × Fin m) ρ β
        (admmNodeInput A_loc b_loc χStar.fst χStar.snd) = zStar := by
    dsimp only [zStar]
    rw [admmReducedEq_def, WithLp.ofLp_toLp]
    exact Optimization.consensusAdmm_isFixedPt_basisM_mulVec_reducedEq G (Fin 2 × Fin m) hρ hβ _
  refine Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) (funext fun ⟨d, r⟩ ↦ ?_)
  · change (robustAlgStep G f_loc A_loc b_loc κ ρ β γ active recv (χStar, zStar)).1.fst = χStar.fst
    rw [← blockAssemble_blockProj χStar.fst]
    simp only [robustAlgStep_def, hdrift, WithLp.toLp_fst, WithLp.zero_fst, blockProj_zero,
      smul_zero, add_zero, ite_self, blockAssemble_blockProj]
  · ext ⟨i, k⟩
    simp [robustAlgStep_def, hdrift]
  · dsimp only [robustAlgStep_def]
    by_cases hrun : active d.fst && recv d
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrun h)]
      rcases r with ⟨a, k⟩
      have hstep := congr_fun hfix_z (d, (a, k))
      rw [Optimization.consensusAdmm_step_apply] at hstep
      have hmsg : (1 - β) * zStar (d, (a, k)) +
          β * robustAdmmMsg G A_loc b_loc ρ χStar.fst χStar.snd zStar d.symm (a, k) =
          (1 - β) * zStar (d, (a, k)) +
            β * (-zStar (d.symm, (a, k)) +
              2 * ρ * Optimization.admmLocalProxy G (Fin 2 × Fin m) ρ
                (admmNodeInput A_loc b_loc χStar.fst χStar.snd) zStar (d.snd, (a, k))) := by
        fin_cases a
        · simp [robustAdmmMsg, admmLocalProxy_zero_eq_localPrimalProxy, Dart.fst_symm]
        · simp [robustAdmmMsg, admmLocalProxy_one_eq_localDualProxy]
      exact hmsg.trans hstep
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrun)]

end RobustAlgorithm

/-! ### Section 6 microgrid ancillary-services model -/

section MicrogridCaseStudy

/-- Local microgrid power-loss cost (`0` = PCC grid node `3 R_g ‖x₀‖²`, `i+1` = converter `i+1`
with loss `a_i ‖x_i‖² + b_i ‖x_i‖ + c_i`) over `N_x + 1` agents with 6-dimensional `dq`-current
vectors `(I⁺_d, I⁺_q, I⁻_d, I⁻_q, I⁰_d, I⁰_q)`. -/
def microgridCost (N_x : ℕ) (Rg : ℝ) (a b c : Fin N_x → ℝ)
    (i : Fin (N_x + 1)) (x : LocalPrimal (fun _ : Fin (N_x + 1) ↦ 6) i) : ℝ :=
  Fin.cases (fun x0 : LocalPrimal (fun _ : Fin (N_x + 1) ↦ 6) 0 ↦ 3 * Rg * ‖x0‖ ^ 2)
    (fun (j : Fin N_x) (xj : LocalPrimal (fun _ : Fin (N_x + 1) ↦ 6) j.succ) ↦
      a j * ‖xj‖ ^ 2 + b j * ‖xj‖ + c j)
    i x

/-- Power-balance Kirchhoff coupling matrices `A_i = I_6` (`∑_{i=0}^{N_x} x_i = g`) on
`Fin (N_x + 1)` agents. -/
def microgridCoupling (N_x : ℕ) (_i : Fin (N_x + 1)) : Matrix (Fin 6) (Fin 6) ℝ := 1

/-- Under `Rg > 0`, `∀ j, a j > 0`, and smooth quadratic losses `b = 0`, the microgrid
ancillary-services optimization problem satisfies `IsProblemAssumptions`. -/
theorem microgrid_isProblemAssumptions (N_x : ℕ) {Rg : ℝ} (hRg : 0 < Rg)
    {a : Fin N_x → ℝ} (ha : ∀ j : Fin N_x, 0 < a j) (c : Fin N_x → ℝ) :
    IsProblemAssumptions (microgridCost N_x Rg a (fun _ ↦ 0) c) (microgridCoupling N_x) := by
  let f := microgridCost N_x Rg a (fun _ ↦ 0) c
  let w : Fin (N_x + 1) → ℝ := Fin.cases (3 * Rg) a
  have hw_pos : ∀ i : Fin (N_x + 1), 0 < w i := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ha j) i
    change 0 < 3 * Rg
    linarith
  let L_w : ℝ := 2 * Finset.univ.sup' Finset.univ_nonempty w
  have hLw_pos : 0 < L_w := by
    have h0 : w 0 ≤ Finset.univ.sup' Finset.univ_nonempty w :=
      Finset.le_sup' w (Finset.mem_univ 0)
    have hp0 : 0 < w 0 := hw_pos 0
    change 0 < 2 * Finset.univ.sup' Finset.univ_nonempty w
    linarith [h0, hp0]
  let μ_w : ℝ := 2 * Finset.univ.inf' Finset.univ_nonempty w
  have hμw_pos : 0 < μ_w := by
    have hinf : 0 < Finset.univ.inf' Finset.univ_nonempty w :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hw_pos i
    dsimp only [μ_w]
    linarith
  have hf_eq : ∀ i x, f i x = w i * ‖x‖ ^ 2 + Fin.cases (0 : ℝ) c i := by
    intro i x
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change 3 * Rg * ‖x‖ ^ 2 = (3 * Rg) * ‖x‖ ^ 2 + 0
      ring
    · change a j * ‖x‖ ^ 2 + 0 * ‖x‖ + c j = a j * ‖x‖ ^ 2 + c j
      ring
  have hgrad_at : ∀ i (x : LocalPrimal (fun _ : Fin (N_x + 1) ↦ 6) i),
      HasGradientAt (f i) ((2 * w i) • x) x := by
    intro i x
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hfn : f i = fun y ↦ w i * ‖y‖ ^ 2 + Fin.cases (0 : ℝ) c i := funext (hf_eq i)
    rw [hfn]
    have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (w i)).add_const
      (Fin.cases (0 : ℝ) c i)
    convert hd using 1
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]
    ring
  have hdiff : ∀ i : Fin (N_x + 1), Differentiable ℝ (f i) :=
    fun i x ↦ (hgrad_at i x).differentiableAt
  have hgrad_eq : ∀ i : Fin (N_x + 1), gradient (f i) = fun x ↦ (2 * w i) • x :=
    fun i ↦ funext fun x ↦ (hgrad_at i x).gradient
  have hstrong : StrongConvexOn Set.univ μ_w (totalCost f) := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun x _ ↦ hasGradientAt_totalCost hdiff x)]
    intro x _ y _
    rw [inner_primalSpace_eq_sum, norm_sq_primalSpace_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [blockProj_sub, blockProj_sub, blockProj_totalGrad, blockProj_totalGrad, hgrad_eq]
    simp only [← smul_sub, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hle : μ_w ≤ 2 * w i := by
      have hinf := Finset.inf'_le w (Finset.mem_univ i)
      dsimp only [μ_w]
      linarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hlip : ∀ i : Fin (N_x + 1), LipschitzWith ⟨L_w, hLw_pos.le⟩ (gradient (f i)) := by
    intro i
    rw [hgrad_eq]
    refine lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_
    change ‖(2 * w i) • u - (2 * w i) • v‖ ≤ L_w * ‖u - v‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by have := hw_pos i; positivity)]
    have hle : 2 * w i ≤ L_w := by
      have hsup := Finset.le_sup' w (Finset.mem_univ i)
      dsimp only [L_w]
      linarith
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hsurj : Function.Surjective (coupledLin (microgridCoupling N_x)) := by
    intro y
    refine ⟨blockAssemble fun i ↦ if i = 0 then y else 0, ?_⟩
    ext k
    rw [coupledLin_apply_eq_sum, Finset.sum_eq_single (0 : Fin (N_x + 1))]
    · simp [microgridCoupling, localCoupledLin_apply, Matrix.one_apply]
    · intro i _ hi
      simp [hi, microgridCoupling]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  exact ⟨hdiff, ⟨μ_w, hμw_pos, hstrong⟩, ⟨L_w, hLw_pos, hlip⟩, hsurj⟩

/-- When `b j ≠ 0`, the converter loss function `a_j ‖x‖² + b_j ‖x‖ + c_j` is not differentiable at
`0` in `EuclideanSpace ℝ (Fin 6)`. -/
theorem not_differentiableAt_microgridLoss_zero (N_x : ℕ) (Rg : ℝ)
    (a b c : Fin N_x → ℝ) {j : Fin N_x} (hb : b j ≠ 0) :
    ¬ DifferentiableAt ℝ (microgridCost N_x Rg a b c j.succ) 0 := by
  intro hd
  let g : EuclideanSpace ℝ (Fin 6) → ℝ :=
    fun x ↦ microgridCost N_x Rg a b c j.succ x - a j * ‖x‖ ^ 2 - c j
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have hsq : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 6) ↦ a j * ‖x‖ ^ 2) 0 :=
      ((hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 6))).hasFDerivAt.const_mul
        (a j)).differentiableAt
    exact (hd.sub hsq).sub_const (c j)
  have hg_eq : g = fun x : EuclideanSpace ℝ (Fin 6) ↦ b j * ‖x‖ := by
    ext x
    change a j * ‖x‖ ^ 2 + b j * ‖x‖ + c j - a j * ‖x‖ ^ 2 - c j = b j * ‖x‖
    ring
  rw [hg_eq] at hg_diff
  have hnorm_eq : (fun x : EuclideanSpace ℝ (Fin 6) ↦ ‖x‖) =
      fun x : EuclideanSpace ℝ (Fin 6) ↦ (b j)⁻¹ * (b j * ‖x‖) := by
    ext x
    rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  have hnorm_diff : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 6) ↦ ‖x‖) 0 := by
    rw [hnorm_eq]
    exact hg_diff.const_mul (b j)⁻¹
  have hd_line : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
    let e0 : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (Pi.single 0 1)
    have he0 : ‖e0‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e0, Fin.sum_univ_succ]
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ ‖t • e0‖) 0 := by
      have hmap : DifferentiableAt ℝ (fun t : ℝ ↦ t • e0) 0 :=
        differentiableAt_id.smul_const e0
      have hnorm0 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 6) ↦ ‖x‖) ((0 : ℝ) • e0) :=
        by rwa [zero_smul]
      exact hnorm0.comp 0 hmap
    have hlin_eq : (fun t : ℝ ↦ ‖t • e0‖) = fun t : ℝ ↦ |t| := by
      ext t
      rw [norm_smul, he0, mul_one, Real.norm_eq_abs]
    rwa [hlin_eq] at hline
  exact not_differentiableAt_abs_zero hd_line

end MicrogridCaseStudy

/-! ### Non-vacuity witness for distributed convergence and asynchronous invariance -/

section Witnesses

/-- Concrete two-agent convergence witness instantiating `twoAgent_problemAssumptions_witness`
with uniform constraint splitting `b_loc := fun _ ↦ (1 / 2) • b`, `κ = 1`, `ρ = 1`, and
`β = 1 / 2`: `distTraj` converges exponentially to `(xStar, consensusLift 2 1 lamStar)`, and
`robustAlgStep` leaves `(χStar, M *ᵥ zEq χStar)` fixed for every activation/packet-loss mask. -/
theorem twoAgent_distributedConvergence_witness :
    let f_loc : (i : Fin 2) → LocalPrimal ![2, 1] i → ℝ := fun i ↦
      match i with
      | ⟨0, _⟩ => fun x ↦ ‖x‖ ^ 2
      | ⟨1, _⟩ => fun x ↦ 2 * ‖x‖ ^ 2
    let A_loc : (i : Fin 2) → Matrix (Fin 1) (Fin (![2, 1] i)) ℝ := fun i ↦
      match i with
      | ⟨0, _⟩ => !![(1 : ℝ), 0]
      | ⟨1, _⟩ => !![(1 : ℝ)]
    let G : SimpleGraph (Fin 2) := ⊤
    let b : ConsensusDual 1 := WithLp.toLp 2 ![(3 : ℝ)]
    let b_loc : Fin 2 → ConsensusDual 1 := fun _ ↦ (1 / 2 : ℝ) • b
    let xStar : PrimalSpace ![2, 1] :=
      blockAssemble fun i : Fin 2 ↦
        match i with
        | ⟨0, _⟩ => (WithLp.toLp 2 ![(2 : ℝ), 0] : LocalPrimal ![2, 1] 0)
        | ⟨1, _⟩ => (WithLp.toLp 2 ![(1 : ℝ)] : LocalPrimal ![2, 1] 1)
    let lamStar : ConsensusDual 1 := WithLp.toLp 2 ![(-4 : ℝ)]
    let χStar : WithLp 2 (PrimalSpace ![2, 1] × AgentDual 2 1) :=
      WithLp.toLp 2 (xStar, consensusLift 2 1 lamStar)
    ∃ γBar > 0, ∀ γ ∈ Set.Ioo 0 γBar,
      (∀ (p₀ : WithLp 2 (PrimalSpace ![2, 1] × AgentDual 2 1) ×
          (G.Dart × (Fin 2 × Fin 1) → ℝ)),
        ∃ a₁ > 0, ∃ a₂ > 0, ∀ t : ℕ,
          ‖(distTraj G f_loc A_loc b_loc 1 1 (1 / 2) γ p₀ t).1 - χStar‖ ≤
            a₁ * Real.exp (-a₂ * (t : ℝ))) ∧
      (∀ (active : Fin 2 → Bool) (recv : G.Dart → Bool),
        robustAlgStep G f_loc A_loc b_loc 1 1 (1 / 2) γ active recv
          (χStar, admmBasisM 1 G 1 (1 / 2) *ᵥ
            (admmReducedEq G A_loc b_loc 1 (1 / 2) χStar).ofLp) =
          (χStar, admmBasisM 1 G 1 (1 / 2) *ᵥ
            (admmReducedEq G A_loc b_loc 1 (1 / 2) χStar).ofLp)) := by
  intro f_loc A_loc G b b_loc xStar lamStar χStar
  obtain ⟨hconn, hassump, _, hstd, _, _⟩ := twoAgent_problemAssumptions_witness
  have hb : ∑ i : Fin 2, b_loc i = b := by
    simp only [b_loc, Fin.sum_univ_two, ← add_smul]
    norm_num
  have hβ : ((1 / 2 : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨γBar, hγBar, hdecay⟩ :=
    distTraj_primal_dual_exp_decay hconn hassump hb zero_lt_one zero_lt_one hβ hstd
  refine ⟨γBar, hγBar, fun γ hγ ↦ ⟨hdecay γ hγ, fun active recv ↦ ?_⟩⟩
  exact robustAlgStep_fixed_of_consensus hconn hassump hb zero_lt_one zero_lt_one hβ γ hstd
    active recv

end Witnesses

end Papers.arxiv_2502_06763

end
