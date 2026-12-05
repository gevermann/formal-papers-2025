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

public import PaperLib.Optimization.PrimalDual.ConsensusADMM.Operator
public import PaperLib.Optimization.PrimalDual.ConsensusADMM.Spectral
public import PaperLib.Optimization.Control.DiscreteTimescale.CompositeLyapunov
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2502_06763.CentralizedAnalysis
public import Papers.arxiv_2502_06763.ProblemSetup

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Consensus-ADMM Proxy Dynamics and Orthogonal Reduction

Formalization of the consensus-ADMM proxy generator, local variational subproblems, aggregate
slow-fast operator reformulation, orthogonal fixed-point coordinate reduction, quasi-steady-state
equilibrium reconstruction, and fast boundary-layer Stein Lyapunov stability certificate:

* **Node proxy inputs and local ADMM proxies**: `admmNodeInput`, `localPrimalProxy`,
  `localDualProxy`, `isMinOn_localProxy_subproblem`, and neighbor-fiber sum rewrites.
* **Aggregate distributed dynamics**: `distSlowDrift`, `distAdmmStep`, `distStep`, and `distTraj`.
* **Orthogonal reduction and boundary-layer coordinates**: `admmPerpRank`, `admmBasisB`,
  `admmBasisM`, `admmReducedMatrix`, `zKerProj`, `zPerpProj`, `distReducedDrift`,
  `admmReducedInput`, `admmReducedStep`, `admmReducedEq`, `distSlowDrift_eq_reduced`, and
  `zPerpProj_distAdmmStep`.
* **Equilibrium reconstruction, fast Lyapunov certificate, and Lipschitz bounds**:
  `distReducedDrift_admmReducedEq`, `exists_admm_fastLyapunov`, `lipschitz_admmReducedEq`, and
  `lipschitz_distReducedDrift`.

## Source correspondence

Formalizes the consensus-ADMM design, aggregate reformulation,
orthogonal reduction, and boundary-layer Lyapunov lemma
of `main_.tex` with explicit local constraint offsets
`b_loc : Fin N → ConsensusDual m`.

## Formalization Notes

See `README.md#formalization-notes` regarding the local constraint offset `b_i` vs global `b` in
`\label{eq:agg}`, Algorithm 1, and
`\label{eq:distributed_primadual_aggregate}`.
-/

@[expose] public section

noncomputable section

open Finset Matrix SimpleGraph
open PaperLib
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2502_06763

/-! ### Local ADMM proxy inputs and variational characterization -/

section LocalProxy

/-- Dimension-`2m` node input vector stacking `A_i x_i - b_loc i` (on feature index `0`) and
`lam_i` (on feature index `1`) at each agent `i : Fin N`. -/
def admmNodeInput {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    (x : PrimalSpace n) (lam : AgentDual N m) : Fin N × (Fin 2 × Fin m) → ℝ :=
  fun p ↦
    if p.2.1 = 0 then (localCoupledLin (A_loc p.1) (blockProj x p.1) - b_loc p.1) p.2.2
    else agentDualBlock lam p.1 p.2.2

/-- Definitional unfolding of `admmNodeInput`. -/
theorem admmNodeInput_def {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    (x : PrimalSpace n) (lam : AgentDual N m) :
    admmNodeInput A_loc b_loc x lam =
      fun p ↦
        if p.2.1 = 0 then (localCoupledLin (A_loc p.1) (blockProj x p.1) - b_loc p.1) p.2.2
        else agentDualBlock lam p.1 p.2.2 := rfl

/-- Primal feature-`0` entry of `admmNodeInput`. -/
@[simp, grind =]
theorem admmNodeInput_zero {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    (x : PrimalSpace n) (lam : AgentDual N m) (i : Fin N) (k : Fin m) :
    admmNodeInput A_loc b_loc x lam (i, (0, k)) =
      (localCoupledLin (A_loc i) (blockProj x i) - b_loc i) k := rfl

/-- Dual feature-`1` entry of `admmNodeInput`. -/
@[simp, grind =]
theorem admmNodeInput_one {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    (x : PrimalSpace n) (lam : AgentDual N m) (i : Fin N) (k : Fin m) :
    admmNodeInput A_loc b_loc x lam (i, (1, k)) = agentDualBlock lam i k := rfl

/-- Vertex sum of `admmNodeInput` on primal coordinates equals
`coupledLin A_loc x - ∑ i, b_loc i`. -/
theorem sum_admmNodeInput_zero {N m : ℕ} {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    (x : PrimalSpace n) (lam : AgentDual N m) (k : Fin m) :
    (∑ i : Fin N, admmNodeInput A_loc b_loc x lam (i, (0, k))) =
      (coupledLin A_loc x - ∑ i : Fin N, b_loc i) k := by
  simp only [admmNodeInput_zero, PiLp.sub_apply, Finset.sum_sub_distrib,
    coupledLin_apply_eq_sum]
  change (∑ i : Fin N, EuclideanSpace.proj k (localCoupledLin (A_loc i) (blockProj x i))) -
      (∑ i : Fin N, EuclideanSpace.proj k (b_loc i)) =
    EuclideanSpace.proj k (∑ i : Fin N, localCoupledLin (A_loc i) (blockProj x i)) -
      EuclideanSpace.proj k (∑ i : Fin N, b_loc i)
  simp [map_sum]

/-- Vertex sum of `admmNodeInput` on dual coordinates equals `(N : ℝ) * consensusAvg N m lam k`. -/
theorem sum_admmNodeInput_one {N m : ℕ} [NeZero N] {n : Fin N → ℕ}
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    (x : PrimalSpace n) (lam : AgentDual N m) (k : Fin m) :
    (∑ i : Fin N, admmNodeInput A_loc b_loc x lam (i, (1, k))) =
      (N : ℝ) * consensusAvg N m lam k := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [admmNodeInput_one, agentDualBlock_apply, consensusAvg_apply]
  field_simp [hN]

/-- Local primal ADMM proxy `α̂_i^x(x_i, z_i)` in `ConsensusDual m`. -/
def localPrimalProxy {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    (ρ : ℝ) (i : Fin N) (xi : LocalPrimal n i)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) : ConsensusDual m :=
  WithLp.toLp 2 fun k : Fin m ↦
    (1 + ρ * (G.degree i : ℝ))⁻¹ *
      ((localCoupledLin (A_loc i) xi - b_loc i) k +
        ∑ d : G.Dart with d.fst = i, z (d, (0, k)))

/-- Definitional unfolding of `localPrimalProxy`. -/
theorem localPrimalProxy_def {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    (ρ : ℝ) (i : Fin N) (xi : LocalPrimal n i)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    localPrimalProxy G A_loc b_loc ρ i xi z =
      WithLp.toLp 2 fun k : Fin m ↦
        (1 + ρ * (G.degree i : ℝ))⁻¹ *
          ((localCoupledLin (A_loc i) xi - b_loc i) k +
            ∑ d : G.Dart with d.fst = i, z (d, (0, k))) := rfl

/-- Coordinate evaluation of `localPrimalProxy`. -/
@[simp, grind =]
theorem localPrimalProxy_apply {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    (ρ : ℝ) (i : Fin N) (xi : LocalPrimal n i)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (k : Fin m) :
    localPrimalProxy G A_loc b_loc ρ i xi z k =
      (1 + ρ * (G.degree i : ℝ))⁻¹ *
        ((localCoupledLin (A_loc i) xi - b_loc i) k +
          ∑ d : G.Dart with d.fst = i, z (d, (0, k))) := rfl

/-- Local dual ADMM proxy `α̂_i^λ(λ_i, z_i)` in `ConsensusDual m`. -/
def localDualProxy {N m : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (i : Fin N) (lami : ConsensusDual m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) : ConsensusDual m :=
  WithLp.toLp 2 fun k : Fin m ↦
    (1 + ρ * (G.degree i : ℝ))⁻¹ *
      (lami k + ∑ d : G.Dart with d.fst = i, z (d, (1, k)))

/-- Definitional unfolding of `localDualProxy`. -/
theorem localDualProxy_def {N m : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (i : Fin N) (lami : ConsensusDual m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    localDualProxy G ρ i lami z =
      WithLp.toLp 2 fun k : Fin m ↦
        (1 + ρ * (G.degree i : ℝ))⁻¹ *
          (lami k + ∑ d : G.Dart with d.fst = i, z (d, (1, k))) := rfl

/-- Coordinate evaluation of `localDualProxy`. -/
@[simp, grind =]
theorem localDualProxy_apply {N m : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (i : Fin N) (lami : ConsensusDual m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (k : Fin m) :
    localDualProxy G ρ i lami z k =
      (1 + ρ * (G.degree i : ℝ))⁻¹ *
        (lami k + ∑ d : G.Dart with d.fst = i, z (d, (1, k))) := rfl

/-- `localPrimalProxy` agrees with `Optimization.admmLocalProxy` on primal feature `(0, k)`. -/
theorem admmLocalProxy_zero_eq_localPrimalProxy {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    (ρ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (i : Fin N) (k : Fin m) :
    Optimization.admmLocalProxy G (Fin 2 × Fin m) ρ
        (admmNodeInput A_loc b_loc x lam) z (i, (0, k)) =
      localPrimalProxy G A_loc b_loc ρ i (blockProj x i) z k := by
  rw [Optimization.admmLocalProxy_apply, admmNodeInput_zero, localPrimalProxy_apply]

/-- `localDualProxy` agrees with `Optimization.admmLocalProxy` on dual feature `(1, k)`. -/
theorem admmLocalProxy_one_eq_localDualProxy {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    (ρ : ℝ) (x : PrimalSpace n) (lam : AgentDual N m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (i : Fin N) (k : Fin m) :
    Optimization.admmLocalProxy G (Fin 2 × Fin m) ρ
        (admmNodeInput A_loc b_loc x lam) z (i, (1, k)) =
      localDualProxy G ρ i (agentDualBlock lam i) z k := by
  rw [Optimization.admmLocalProxy_apply, admmNodeInput_one, localDualProxy_apply]

/-- Rewriting the tail-dart fiber sum over `{d : G.Dart | d.fst = i}` as a sum over
`j ∈ agentNeighbors G i`. -/
theorem sum_dart_fst_eq_sum_agentNeighbors {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i : Fin N)
    (g : Fin N → Fin N → ℝ) :
    (∑ d : G.Dart with d.fst = i, g d.fst d.snd) =
      ∑ j ∈ agentNeighbors G i, g i j := by
  have h1 :
      (∑ d : G.Dart with d.fst = i, g d.fst d.snd) =
        ∑ d : G.Dart with d.fst = i, g i d.snd :=
    Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
  rw [h1]
  refine Finset.sum_bij (fun d _ ↦ d.snd) ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_agentNeighbors_iff]
    rw [Finset.mem_filter] at hd
    rw [← hd.2]
    exact d.adj
  · intro d₁ hd₁ d₂ hd₂ hEq
    rw [Finset.mem_filter] at hd₁ hd₂
    exact Dart.ext _ _ (Prod.ext (hd₁.2.trans hd₂.2.symm) hEq)
  · intro j hj
    rw [mem_agentNeighbors_iff] at hj
    exact ⟨⟨(i, j), hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro _ _; rfl

/-- Variational characterization: for `0 < ρ`, the stacked pair `(localPrimalProxy, localDualProxy)`
is the unique global minimizer of agent `i`'s strongly convex quadratic ADMM subproblem. -/
theorem isMinOn_localProxy_subproblem {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    {ρ : ℝ} (hρ : 0 < ρ) (x : PrimalSpace n) (lam : AgentDual N m)
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (i : Fin N) :
    let u := admmNodeInput A_loc b_loc x lam
    let sOpt : Fin 2 × Fin m → ℝ := fun r ↦
      if r.1 = 0 then localPrimalProxy G A_loc b_loc ρ i (blockProj x i) z r.2
      else localDualProxy G ρ i (agentDualBlock lam i) z r.2
    IsMinOn (Optimization.admmLocalSubproblemObj G (Fin 2 × Fin m) ρ u z i) Set.univ sOpt ∧
      ∀ s : Fin 2 × Fin m → ℝ,
        IsMinOn (Optimization.admmLocalSubproblemObj G (Fin 2 × Fin m) ρ u z i) Set.univ s →
        s = sOpt := by
  intro u sOpt
  have hopt_eq :
      sOpt = fun r ↦ Optimization.admmLocalProxy G (Fin 2 × Fin m) ρ u z (i, r) := by
    ext ⟨a, k⟩
    fin_cases a
    · simp [sOpt, u, admmLocalProxy_zero_eq_localPrimalProxy]
    · simp [sOpt, u, admmLocalProxy_one_eq_localDualProxy]
  rw [hopt_eq]
  exact Optimization.isMinOn_admmLocalProxy_subproblem G (Fin 2 × Fin m) hρ u z i

end LocalProxy

/-! ### Aggregate distributed dynamics -/

section DistributedDynamics

/-- Slow primal-dual drift field of the distributed algorithm parameterized by local constraint
offsets `b_loc : Fin N → ConsensusDual m`, penalty `κ`, and ADMM weight `ρ`. -/
def distSlowDrift {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    WithLp 2 (PrimalSpace n × AgentDual N m) :=
  WithLp.toLp 2
    (blockAssemble fun i ↦
       -gradient (f_loc i) (blockProj χ.fst i) -
         (localCoupledLin (A_loc i)).adjoint (localDualProxy G ρ i (agentDualBlock χ.snd i) z),
     WithLp.toLp 2 fun p : Fin N × Fin m ↦
       (κ • (localDualProxy G ρ p.1 (agentDualBlock χ.snd p.1) z - agentDualBlock χ.snd p.1) +
         localPrimalProxy G A_loc b_loc ρ p.1 (blockProj χ.fst p.1) z) p.2)

/-- Definitional unfolding of `distSlowDrift`. -/
theorem distSlowDrift_def {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    distSlowDrift G f_loc A_loc b_loc κ ρ χ z =
      WithLp.toLp 2
        (blockAssemble fun i ↦
           -gradient (f_loc i) (blockProj χ.fst i) -
             (localCoupledLin (A_loc i)).adjoint
               (localDualProxy G ρ i (agentDualBlock χ.snd i) z),
         WithLp.toLp 2 fun p : Fin N × Fin m ↦
           (κ • (localDualProxy G ρ p.1 (agentDualBlock χ.snd p.1) z -
              agentDualBlock χ.snd p.1) +
             localPrimalProxy G A_loc b_loc ρ p.1 (blockProj χ.fst p.1) z) p.2) := rfl

/-- Primal block-`i` projection of `distSlowDrift`. -/
@[simp, grind =]
theorem distSlowDrift_fst_blockProj {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (i : Fin N) :
    blockProj (distSlowDrift G f_loc A_loc b_loc κ ρ χ z).fst i =
      -gradient (f_loc i) (blockProj χ.fst i) -
        (localCoupledLin (A_loc i)).adjoint (localDualProxy G ρ i (agentDualBlock χ.snd i) z) := by
  rw [distSlowDrift_def, WithLp.toLp_fst, blockProj_blockAssemble]

/-- Dual block-`i` projection of `distSlowDrift`. -/
@[simp, grind =]
theorem distSlowDrift_snd_agentDualBlock {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (i : Fin N) :
    agentDualBlock (distSlowDrift G f_loc A_loc b_loc κ ρ χ z).snd i =
      κ • (localDualProxy G ρ i (agentDualBlock χ.snd i) z - agentDualBlock χ.snd i) +
        localPrimalProxy G A_loc b_loc ρ i (blockProj χ.fst i) z := by
  ext k
  rfl

/-- Fast consensus-ADMM update `T *ᵥ z + g(x, λ)` on the full directed-edge space. -/
def distAdmmStep {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) : G.Dart × (Fin 2 × Fin m) → ℝ :=
  Optimization.consensusAdmmMatrix G (Fin 2 × Fin m) ρ β *ᵥ z +
    Optimization.consensusAdmmInput G (Fin 2 × Fin m) ρ β (admmNodeInput A_loc b_loc χ.fst χ.snd)

/-- Definitional unfolding of `distAdmmStep`. -/
theorem distAdmmStep_def {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    distAdmmStep G A_loc b_loc ρ β χ z =
      Optimization.consensusAdmmMatrix G (Fin 2 × Fin m) ρ β *ᵥ z +
        Optimization.consensusAdmmInput G (Fin 2 × Fin m) ρ β
          (admmNodeInput A_loc b_loc χ.fst χ.snd) := rfl

/-- Entrywise expansion of `distAdmmStep` on primal feature `(d, (0, k))`. -/
@[simp, grind =]
theorem distAdmmStep_apply_zero {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (d : G.Dart) (k : Fin m) :
    distAdmmStep G A_loc b_loc ρ β χ z (d, (0, k)) =
      (1 - β) * z (d, (0, k)) +
        β * (-z (d.symm, (0, k)) +
          2 * ρ * localPrimalProxy G A_loc b_loc ρ d.snd (blockProj χ.fst d.snd) z k) := by
  rw [distAdmmStep_def, Optimization.consensusAdmm_step_apply,
    admmLocalProxy_zero_eq_localPrimalProxy]

/-- Entrywise expansion of `distAdmmStep` on dual feature `(d, (1, k))`. -/
@[simp, grind =]
theorem distAdmmStep_apply_one {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) (d : G.Dart) (k : Fin m) :
    distAdmmStep G A_loc b_loc ρ β χ z (d, (1, k)) =
      (1 - β) * z (d, (1, k)) +
        β * (-z (d.symm, (1, k)) +
          2 * ρ * localDualProxy G ρ d.snd (agentDualBlock χ.snd d.snd) z k) := by
  rw [distAdmmStep_def, Optimization.consensusAdmm_step_apply,
    admmLocalProxy_one_eq_localDualProxy]

/-- Aggregate one-step transition map `(χ, z) ↦ (χ + γ • distSlowDrift χ z, distAdmmStep χ z)`. -/
def distStep {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β γ : ℝ) :
    WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ) →
      WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ) :=
  Optimization.twoTimeScaleStep (distSlowDrift G f_loc A_loc b_loc κ ρ)
    (distAdmmStep G A_loc b_loc ρ β) γ

/-- Definitional unfolding of `distStep`. -/
theorem distStep_def {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β γ : ℝ)
    (p : WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ)) :
    distStep G f_loc A_loc b_loc κ ρ β γ p =
      (p.1 + γ • distSlowDrift G f_loc A_loc b_loc κ ρ p.1 p.2,
       distAdmmStep G A_loc b_loc ρ β p.1 p.2) := rfl

/-- Discrete-time trajectory of `distStep` from initial state `p₀`. -/
def distTraj {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β γ : ℝ)
    (p₀ : WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ)) :
    ℕ → WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ) :=
  Optimization.twoTimeScaleTraj (distSlowDrift G f_loc A_loc b_loc κ ρ)
    (distAdmmStep G A_loc b_loc ρ β) γ p₀

/-- Initial condition `t = 0` of `distTraj`. -/
@[simp, grind =]
theorem distTraj_zero {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β γ : ℝ)
    (p₀ : WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ)) :
    distTraj G f_loc A_loc b_loc κ ρ β γ p₀ 0 = p₀ := rfl

/-- Step recurrence `t + 1` of `distTraj`. -/
@[simp, grind =]
theorem distTraj_succ {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β γ : ℝ)
    (p₀ : WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ))
    (t : ℕ) :
    distTraj G f_loc A_loc b_loc κ ρ β γ p₀ (t + 1) =
      distStep G f_loc A_loc b_loc κ ρ β γ (distTraj G f_loc A_loc b_loc κ ρ β γ p₀ t) := rfl

end DistributedDynamics

/-! ### Orthogonal reduction and reduced two-timescale equivalence -/

section OrthogonalReduction

/-- Rank of the fixed-point subspace of `consensusAdmmMatrix` for `Fin 2 × Fin m`. -/
abbrev admmKernelRank {N : ℕ} (m : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ β : ℝ) : ℕ :=
  Optimization.consensusAdmmKernelRank G (Fin 2 × Fin m) ρ β

/-- Rank of the orthogonal complement of the fixed-point subspace for `Fin 2 × Fin m`. -/
abbrev admmPerpRank {N : ℕ} (m : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ β : ℝ) : ℕ :=
  Optimization.consensusAdmmPerpRank G (Fin 2 × Fin m) ρ β

/-- Reduced orthogonal coordinate space `EuclideanSpace ℝ (Fin (admmPerpRank m G ρ β))`. -/
abbrev AdmmPerpSpace {N : ℕ} (m : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ β : ℝ) : Type :=
  EuclideanSpace ℝ (Fin (admmPerpRank m G ρ β))

/-- Fixed-point orthonormal basis matrix `B` on `G.Dart × (Fin 2 × Fin m)`. -/
abbrev admmBasisB {N : ℕ} (m : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ β : ℝ) :
    Matrix (G.Dart × (Fin 2 × Fin m)) (Fin (admmKernelRank m G ρ β)) ℝ :=
  Optimization.consensusAdmmBasisB G (Fin 2 × Fin m) ρ β

/-- Orthogonal-complement orthonormal basis matrix `M` on `G.Dart × (Fin 2 × Fin m)`. -/
abbrev admmBasisM {N : ℕ} (m : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ β : ℝ) :
    Matrix (G.Dart × (Fin 2 × Fin m)) (Fin (admmPerpRank m G ρ β)) ℝ :=
  Optimization.consensusAdmmBasisM G (Fin 2 × Fin m) ρ β

/-- Reduced Schur-stable matrix `T_⊥ = Mᵀ * T * M`. -/
abbrev admmReducedMatrix {N : ℕ} (m : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ β : ℝ) :
    Matrix (Fin (admmPerpRank m G ρ β)) (Fin (admmPerpRank m G ρ β)) ℝ :=
  Optimization.consensusAdmmReducedMatrix G (Fin 2 × Fin m) ρ β

/-- Fixed-point coordinate projection `z ↦ Bᵀ *ᵥ z`. -/
def zKerProj {N : ℕ} (m : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ β : ℝ) (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    EuclideanSpace ℝ (Fin (admmKernelRank m G ρ β)) :=
  WithLp.toLp 2 ((admmBasisB m G ρ β)ᵀ *ᵥ z)

/-- Definitional unfolding of `zKerProj`. -/
theorem zKerProj_def {N : ℕ} (m : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ β : ℝ) (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    zKerProj m G ρ β z = WithLp.toLp 2 ((admmBasisB m G ρ β)ᵀ *ᵥ z) := rfl

/-- Boundary-layer coordinate projection `z ↦ Mᵀ *ᵥ z`. -/
def zPerpProj {N : ℕ} (m : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ β : ℝ) (z : G.Dart × (Fin 2 × Fin m) → ℝ) : AdmmPerpSpace m G ρ β :=
  WithLp.toLp 2 ((admmBasisM m G ρ β)ᵀ *ᵥ z)

/-- Definitional unfolding of `zPerpProj`. -/
theorem zPerpProj_def {N : ℕ} (m : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ β : ℝ) (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    zPerpProj m G ρ β z = WithLp.toLp 2 ((admmBasisM m G ρ β)ᵀ *ᵥ z) := rfl

/-- Exact orthogonal reconstruction `B *ᵥ (zKerProj z).ofLp + M *ᵥ (zPerpProj z).ofLp = z`. -/
theorem basisB_mulVec_zKerProj_add_basisM_mulVec_zPerpProj
    {N : ℕ} (m : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ β : ℝ) (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    admmBasisB m G ρ β *ᵥ (zKerProj m G ρ β z).ofLp +
        admmBasisM m G ρ β *ᵥ (zPerpProj m G ρ β z).ofLp = z := by
  have h := congrArg (fun A ↦ A *ᵥ z)
    (Optimization.consensusAdmmBasisB_mul_transpose_add_basisM G (Fin 2 × Fin m) ρ β)
  simpa [zKerProj_def, zPerpProj_def, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec] using h

/-- Reduced slow drift evaluated on the lifted state `M *ᵥ zPerp.ofLp`. -/
def distReducedDrift {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (zPerp : AdmmPerpSpace m G ρ β) :
    WithLp 2 (PrimalSpace n × AgentDual N m) :=
  distSlowDrift G f_loc A_loc b_loc κ ρ χ (admmBasisM m G ρ β *ᵥ zPerp.ofLp)

/-- Definitional unfolding of `distReducedDrift`. -/
theorem distReducedDrift_def {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (zPerp : AdmmPerpSpace m G ρ β) :
    distReducedDrift G f_loc A_loc b_loc κ ρ β χ zPerp =
      distSlowDrift G f_loc A_loc b_loc κ ρ χ (admmBasisM m G ρ β *ᵥ zPerp.ofLp) := rfl

/-- Primal block-`i` projection of `distReducedDrift` written via `consensusAdmmReducedProxy`. -/
theorem distReducedDrift_fst_blockProj {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (zPerp : AdmmPerpSpace m G ρ β) (i : Fin N) :
    blockProj (distReducedDrift G f_loc A_loc b_loc κ ρ β χ zPerp).fst i =
      -gradient (f_loc i) (blockProj χ.fst i) -
        (localCoupledLin (A_loc i)).adjoint
          (WithLp.toLp 2 fun k ↦
            Optimization.consensusAdmmReducedProxy G (Fin 2 × Fin m) ρ β
              (admmNodeInput A_loc b_loc χ.fst χ.snd) zPerp.ofLp (i, (1, k))) := by
  rw [distReducedDrift_def, distSlowDrift_fst_blockProj]
  congr 2
  ext k
  rw [Optimization.consensusAdmmReducedProxy_def]
  change (localDualProxy G ρ i (agentDualBlock χ.snd i) (admmBasisM m G ρ β *ᵥ zPerp.ofLp)) k =
    Optimization.admmLocalProxy G (Fin 2 × Fin m) ρ
      (admmNodeInput A_loc b_loc χ.fst χ.snd) (admmBasisM m G ρ β *ᵥ zPerp.ofLp) (i, (1, k))
  rw [admmLocalProxy_one_eq_localDualProxy]

/-- Dual block-`i` projection of `distReducedDrift` written via `consensusAdmmReducedProxy`. -/
theorem distReducedDrift_snd_agentDualBlock {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (zPerp : AdmmPerpSpace m G ρ β) (i : Fin N) :
    agentDualBlock (distReducedDrift G f_loc A_loc b_loc κ ρ β χ zPerp).snd i =
      κ • ((WithLp.toLp 2 fun k ↦
          Optimization.consensusAdmmReducedProxy G (Fin 2 × Fin m) ρ β
            (admmNodeInput A_loc b_loc χ.fst χ.snd) zPerp.ofLp (i, (1, k))) -
          agentDualBlock χ.snd i) +
        (WithLp.toLp 2 fun k ↦
          Optimization.consensusAdmmReducedProxy G (Fin 2 × Fin m) ρ β
            (admmNodeInput A_loc b_loc χ.fst χ.snd) zPerp.ofLp (i, (0, k))) := by
  rw [distReducedDrift_def, distSlowDrift_snd_agentDualBlock]
  have h1 :
      (WithLp.toLp 2 fun k ↦
          Optimization.consensusAdmmReducedProxy G (Fin 2 × Fin m) ρ β
            (admmNodeInput A_loc b_loc χ.fst χ.snd) zPerp.ofLp (i, (1, k))) =
        localDualProxy G ρ i (agentDualBlock χ.snd i) (admmBasisM m G ρ β *ᵥ zPerp.ofLp) := by
    ext k
    rw [Optimization.consensusAdmmReducedProxy_def, PiLp.toLp_apply,
      admmLocalProxy_one_eq_localDualProxy]
  have h0 :
      (WithLp.toLp 2 fun k ↦
          Optimization.consensusAdmmReducedProxy G (Fin 2 × Fin m) ρ β
            (admmNodeInput A_loc b_loc χ.fst χ.snd) zPerp.ofLp (i, (0, k))) =
        localPrimalProxy G A_loc b_loc ρ i (blockProj χ.fst i)
          (admmBasisM m G ρ β *ᵥ zPerp.ofLp) := by
    ext k
    rw [Optimization.consensusAdmmReducedProxy_def, PiLp.toLp_apply,
      admmLocalProxy_zero_eq_localPrimalProxy]
  rw [h1, h0]

/-- Orthogonality invariance of the slow drift: `distSlowDrift` depends on `z` only through
`zPerpProj m G ρ β z`. -/
theorem distSlowDrift_eq_reduced {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ : ℝ) {ρ β : ℝ}
    (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    distSlowDrift G f_loc A_loc b_loc κ ρ χ z =
      distReducedDrift G f_loc A_loc b_loc κ ρ β χ (zPerpProj m G ρ β z) := by
  have hproxy : ∀ i (a : Fin 2) (k : Fin m),
      Optimization.admmLocalProxy G (Fin 2 × Fin m) ρ
          (admmNodeInput A_loc b_loc χ.fst χ.snd) z (i, (a, k)) =
        Optimization.admmLocalProxy G (Fin 2 × Fin m) ρ
          (admmNodeInput A_loc b_loc χ.fst χ.snd)
          (admmBasisM m G ρ β *ᵥ (zPerpProj m G ρ β z).ofLp) (i, (a, k)) := fun i a k ↦ by
    have hred := congr_fun
      (Optimization.admmLocalProxy_eq_reducedProxy G (Fin 2 × Fin m) hρ hβ
        (admmNodeInput A_loc b_loc χ.fst χ.snd) z) (i, (a, k))
    rw [Optimization.consensusAdmmReducedProxy_def] at hred
    exact hred
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (distSlowDrift G f_loc A_loc b_loc κ ρ χ z).fst =
      (distReducedDrift G f_loc A_loc b_loc κ ρ β χ (zPerpProj m G ρ β z)).fst
    rw [← blockAssemble_blockProj (distSlowDrift G f_loc A_loc b_loc κ ρ χ z).fst,
      ← blockAssemble_blockProj
        (distReducedDrift G f_loc A_loc b_loc κ ρ β χ (zPerpProj m G ρ β z)).fst]
    congr 1
    ext i j
    rw [distSlowDrift_fst_blockProj, distReducedDrift_def, distSlowDrift_fst_blockProj]
    have hdual :
        localDualProxy G ρ i (agentDualBlock χ.snd i) z =
          localDualProxy G ρ i (agentDualBlock χ.snd i)
            (admmBasisM m G ρ β *ᵥ (zPerpProj m G ρ β z).ofLp) := by
      ext k
      rw [← admmLocalProxy_one_eq_localDualProxy G A_loc b_loc ρ χ.fst χ.snd z i k,
        ← admmLocalProxy_one_eq_localDualProxy G A_loc b_loc ρ χ.fst χ.snd
          (admmBasisM m G ρ β *ᵥ (zPerpProj m G ρ β z).ofLp) i k]
      exact hproxy i 1 k
    rw [hdual]
  · ext ⟨i, k⟩
    change (agentDualBlock (distSlowDrift G f_loc A_loc b_loc κ ρ χ z).snd i) k =
      (agentDualBlock
        (distReducedDrift G f_loc A_loc b_loc κ ρ β χ (zPerpProj m G ρ β z)).snd i) k
    rw [distSlowDrift_snd_agentDualBlock, distReducedDrift_def, distSlowDrift_snd_agentDualBlock]
    have hdual :
        localDualProxy G ρ i (agentDualBlock χ.snd i) z =
          localDualProxy G ρ i (agentDualBlock χ.snd i)
            (admmBasisM m G ρ β *ᵥ (zPerpProj m G ρ β z).ofLp) := by
      ext k'
      rw [← admmLocalProxy_one_eq_localDualProxy G A_loc b_loc ρ χ.fst χ.snd z i k',
        ← admmLocalProxy_one_eq_localDualProxy G A_loc b_loc ρ χ.fst χ.snd
          (admmBasisM m G ρ β *ᵥ (zPerpProj m G ρ β z).ofLp) i k']
      exact hproxy i 1 k'
    have hprim :
        localPrimalProxy G A_loc b_loc ρ i (blockProj χ.fst i) z =
          localPrimalProxy G A_loc b_loc ρ i (blockProj χ.fst i)
            (admmBasisM m G ρ β *ᵥ (zPerpProj m G ρ β z).ofLp) := by
      ext k'
      rw [← admmLocalProxy_zero_eq_localPrimalProxy G A_loc b_loc ρ χ.fst χ.snd z i k',
        ← admmLocalProxy_zero_eq_localPrimalProxy G A_loc b_loc ρ χ.fst χ.snd
          (admmBasisM m G ρ β *ᵥ (zPerpProj m G ρ β z).ofLp) i k']
      exact hproxy i 0 k'
    rw [hdual, hprim]

/-- Reduced affine input `g_⊥(x, λ) = Mᵀ *ᵥ b(u(x, λ))` as a raw coordinate vector. -/
def admmReducedInput {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) : Fin (admmPerpRank m G ρ β) → ℝ :=
  Optimization.consensusAdmmReducedInput G (Fin 2 × Fin m) ρ β
    (admmNodeInput A_loc b_loc χ.fst χ.snd)

/-- Definitional unfolding of `admmReducedInput`. -/
theorem admmReducedInput_def {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    admmReducedInput G A_loc b_loc ρ β χ =
      Optimization.consensusAdmmReducedInput G (Fin 2 × Fin m) ρ β
        (admmNodeInput A_loc b_loc χ.fst χ.snd) := rfl

/-- Reduced fast subsystem update `z_⊥ ↦ T_⊥ *ᵥ z_⊥ + g_⊥(χ)` in `AdmmPerpSpace m G ρ β`. -/
def admmReducedStep {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (zPerp : AdmmPerpSpace m G ρ β) : AdmmPerpSpace m G ρ β :=
  WithLp.toLp 2
    (admmReducedMatrix m G ρ β *ᵥ zPerp.ofLp + admmReducedInput G A_loc b_loc ρ β χ)

/-- Definitional unfolding of `admmReducedStep`. -/
theorem admmReducedStep_def {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (zPerp : AdmmPerpSpace m G ρ β) :
    admmReducedStep G A_loc b_loc ρ β χ zPerp =
      WithLp.toLp 2
        (admmReducedMatrix m G ρ β *ᵥ zPerp.ofLp + admmReducedInput G A_loc b_loc ρ β χ) := rfl

/-- Parameterized quasi-steady-state equilibrium manifold `z_⊥^eq(χ)` in `AdmmPerpSpace`. -/
def admmReducedEq {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) : AdmmPerpSpace m G ρ β :=
  WithLp.toLp 2
    (Optimization.consensusAdmmReducedEq G (Fin 2 × Fin m) ρ β
      (admmNodeInput A_loc b_loc χ.fst χ.snd))

/-- Definitional unfolding of `admmReducedEq`. -/
theorem admmReducedEq_def {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    admmReducedEq G A_loc b_loc ρ β χ =
      WithLp.toLp 2
        (Optimization.consensusAdmmReducedEq G (Fin 2 × Fin m) ρ β
          (admmNodeInput A_loc b_loc χ.fst χ.snd)) := rfl

/-- Coordinate projection intertwines `distAdmmStep` with `admmReducedStep`:
`zPerpProj (distAdmmStep χ z) = admmReducedStep χ (zPerpProj z)`. -/
theorem zPerpProj_distAdmmStep {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
    (z : G.Dart × (Fin 2 × Fin m) → ℝ) :
    zPerpProj m G ρ β (distAdmmStep G A_loc b_loc ρ β χ z) =
      admmReducedStep G A_loc b_loc ρ β χ (zPerpProj m G ρ β z) := by
  let B := admmBasisB m G ρ β
  let M := admmBasisM m G ρ β
  let T := Optimization.consensusAdmmMatrix G (Fin 2 × Fin m) ρ β
  have hMTz : Mᵀ *ᵥ (T *ᵥ z) = admmReducedMatrix m G ρ β *ᵥ (Mᵀ *ᵥ z) := by
    calc Mᵀ *ᵥ (T *ᵥ z)
        = Mᵀ *ᵥ (T *ᵥ (B *ᵥ (Bᵀ *ᵥ z) + M *ᵥ (Mᵀ *ᵥ z))) := by
            have hdecomp := basisB_mulVec_zKerProj_add_basisM_mulVec_zPerpProj m G ρ β z
            rw [zKerProj_def, zPerpProj_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp] at hdecomp
            rw [hdecomp]
      _ = (Mᵀ * (T * B)) *ᵥ (Bᵀ *ᵥ z) + (Mᵀ * T * M) *ᵥ (Mᵀ *ᵥ z) := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Mᵀ * B) *ᵥ (Bᵀ *ᵥ z) + admmReducedMatrix m G ρ β *ᵥ (Mᵀ *ᵥ z) := by
            rw [Optimization.consensusAdmmMatrix_mul_basisB]
            rfl
      _ = admmReducedMatrix m G ρ β *ᵥ (Mᵀ *ᵥ z) := by
            rw [Optimization.consensusAdmmBasisM_transpose_mul_basisB, Matrix.zero_mulVec, zero_add]
  ext j
  change (Mᵀ *ᵥ (T *ᵥ z + Optimization.consensusAdmmInput G (Fin 2 × Fin m) ρ β
      (admmNodeInput A_loc b_loc χ.fst χ.snd))) j =
    (admmReducedMatrix m G ρ β *ᵥ (Mᵀ *ᵥ z) + admmReducedInput G A_loc b_loc ρ β χ) j
  rw [Matrix.mulVec_add, hMTz]
  rfl

/-- Along any distributed trajectory `distTraj`, the projected pair `(χ_t, zPerpProj z_t)` equals
the reduced two-timescale trajectory `Optimization.twoTimeScaleTraj` driven by `distReducedDrift`
and `admmReducedStep`. -/
theorem distTraj_proj_eq_twoTimeScaleTraj {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (f_loc : (i : Fin N) → LocalPrimal n i → ℝ)
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (κ : ℝ) {ρ β : ℝ}
    (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (γ : ℝ)
    (p₀ : WithLp 2 (PrimalSpace n × AgentDual N m) × (G.Dart × (Fin 2 × Fin m) → ℝ))
    (t : ℕ) :
    let p := distTraj G f_loc A_loc b_loc κ ρ β γ p₀ t
    (p.1, zPerpProj m G ρ β p.2) =
      Optimization.twoTimeScaleTraj
        (distReducedDrift G f_loc A_loc b_loc κ ρ β)
        (admmReducedStep G A_loc b_loc ρ β) γ (p₀.1, zPerpProj m G ρ β p₀.2) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only at ih ⊢
    let pt := distTraj G f_loc A_loc b_loc κ ρ β γ p₀ t
    have ih1 : pt.1 = (Optimization.twoTimeScaleTraj
        (distReducedDrift G f_loc A_loc b_loc κ ρ β)
        (admmReducedStep G A_loc b_loc ρ β) γ (p₀.1, zPerpProj m G ρ β p₀.2) t).1 :=
      congrArg Prod.fst ih
    have ih2 : zPerpProj m G ρ β pt.2 = (Optimization.twoTimeScaleTraj
        (distReducedDrift G f_loc A_loc b_loc κ ρ β)
        (admmReducedStep G A_loc b_loc ρ β) γ (p₀.1, zPerpProj m G ρ β p₀.2) t).2 :=
      congrArg Prod.snd ih
    rw [distTraj_succ, distStep_def, Optimization.twoTimeScaleTraj_succ,
      Optimization.twoTimeScaleStep_def]
    refine Prod.ext ?_ ?_
    · dsimp only
      change pt.1 + γ • distSlowDrift G f_loc A_loc b_loc κ ρ pt.1 pt.2 = _
      rw [distSlowDrift_eq_reduced G f_loc A_loc b_loc κ hρ hβ, ih1, ih2]
    · dsimp only
      change zPerpProj m G ρ β (distAdmmStep G A_loc b_loc ρ β pt.1 pt.2) = _
      rw [zPerpProj_distAdmmStep, ih1, ih2]

end OrthogonalReduction

/-! ### Equilibrium reconstruction, fast Lyapunov, and Lipschitz bounds -/

section ReconstructionAndBounds

/-- Perfect reconstruction along the equilibrium manifold: when `G.Connected`, `0 < ρ`,
`β ∈ Set.Ioo 0 1`, and `∑ i, b_loc i = b`, `distReducedDrift` evaluated at `admmReducedEq χ`
equals `centralizedDrift f_loc A_loc b κ χ`. -/
theorem distReducedDrift_admmReducedEq {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected) [DecidableRel G.Adj]
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    {b_loc : Fin N → ConsensusDual m} {b : ConsensusDual m} (hb : ∑ i : Fin N, b_loc i = b)
    (κ : ℝ) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (χ : WithLp 2 (PrimalSpace n × AgentDual N m)) :
    distReducedDrift G f_loc A_loc b_loc κ ρ β χ (admmReducedEq G A_loc b_loc ρ β χ) =
      centralizedDrift f_loc A_loc b κ χ := by
  have : NeZero N := neZero_of_connected hG
  let u := admmNodeInput A_loc b_loc χ.fst χ.snd
  have havg0 : ∀ i : Fin N,
      (WithLp.toLp 2 fun k ↦
          Optimization.consensusAdmmReducedProxy G (Fin 2 × Fin m) ρ β u
            (admmReducedEq G A_loc b_loc ρ β χ).ofLp (i, (0, k))) =
        (1 / (N : ℝ)) • (coupledLin A_loc χ.fst - b) := by
    intro i
    ext k
    have hpx := Optimization.consensusAdmmReducedProxy_eq_avg_of_connected
      G (Fin 2 × Fin m) hG hρ hβ u i (0, k)
    rw [Fintype.card_fin] at hpx
    have hof :
        (admmReducedEq G A_loc b_loc ρ β χ).ofLp =
          Optimization.consensusAdmmReducedEq G (Fin 2 × Fin m) ρ β u := rfl
    rw [PiLp.toLp_apply, hof, hpx, sum_admmNodeInput_zero, hb]
    simp
  have havg1 : ∀ i : Fin N,
      (WithLp.toLp 2 fun k ↦
          Optimization.consensusAdmmReducedProxy G (Fin 2 × Fin m) ρ β u
            (admmReducedEq G A_loc b_loc ρ β χ).ofLp (i, (1, k))) =
        consensusAvg N m χ.snd := by
    intro i
    ext k
    have hpx := Optimization.consensusAdmmReducedProxy_eq_avg_of_connected
      G (Fin 2 × Fin m) hG hρ hβ u i (1, k)
    rw [Fintype.card_fin] at hpx
    have hof :
        (admmReducedEq G A_loc b_loc ρ β χ).ofLp =
          Optimization.consensusAdmmReducedEq G (Fin 2 × Fin m) ρ β u := rfl
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [PiLp.toLp_apply, hof, hpx, sum_admmNodeInput_one]
    field_simp [hN]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (distReducedDrift G f_loc A_loc b_loc κ ρ β χ
        (admmReducedEq G A_loc b_loc ρ β χ)).fst =
      (centralizedDrift f_loc A_loc b κ χ).fst
    rw [← blockAssemble_blockProj
        (distReducedDrift G f_loc A_loc b_loc κ ρ β χ (admmReducedEq G A_loc b_loc ρ β χ)).fst,
      ← blockAssemble_blockProj (centralizedDrift f_loc A_loc b κ χ).fst]
    congr 1
    ext i j
    rw [distReducedDrift_fst_blockProj, centralizedDrift_fst_blockProj, havg1 i]
  · ext ⟨i, k⟩
    change agentDualBlock
        (distReducedDrift G f_loc A_loc b_loc κ ρ β χ (admmReducedEq G A_loc b_loc ρ β χ)).snd i k =
      agentDualBlock (centralizedDrift f_loc A_loc b κ χ).snd i k
    rw [distReducedDrift_snd_agentDualBlock, centralizedDrift_snd_agentDualBlock, havg0 i, havg1 i]

/-- Fast boundary-layer Lyapunov certificate constructed from the discrete-time Stein series on the
Schur-stable reduced consensus-ADMM matrix `admmReducedMatrix`, with strictly positive constants
`b₁, b₂, b₃, b₄ > 0` and homogeneous Stein decrease `U (T_⊥ z) - U z ≤ -b₃ * ‖z‖ ^ 2`. -/
theorem exists_admm_fastLyapunov {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (U : AdmmPerpSpace m G ρ β → ℝ) (b₁ b₂ b₃ b₄ : ℝ),
      0 < b₄ ∧
      (∀ z : AdmmPerpSpace m G ρ β,
        U (WithLp.toLp 2 (admmReducedMatrix m G ρ β *ᵥ z.ofLp)) - U z ≤ -b₃ * ‖z‖ ^ 2) ∧
      Optimization.IsFastLyapunov U
        (admmReducedStep G A_loc b_loc ρ β)
        (admmReducedEq G A_loc b_loc ρ β)
        b₁ b₂ b₃ b₄ := by
  have hT : (admmReducedMatrix m G ρ β).IsSchurStable :=
    Optimization.consensusAdmmReducedMatrix_isSchurStable G (Fin 2 × Fin m) hρ hβ
  have hzEq : ∀ χ : WithLp 2 (PrimalSpace n × AgentDual N m),
      (1 - admmReducedMatrix m G ρ β) *ᵥ (admmReducedEq G A_loc b_loc ρ β χ).ofLp =
        admmReducedInput G A_loc b_loc ρ β χ := fun χ ↦ by
    rw [admmReducedEq_def, WithLp.ofLp_toLp]
    exact Optimization.consensusAdmmReducedEq_fixed G (Fin 2 × Fin m) hρ hβ _
  obtain ⟨b₁, b₂, b₄, hU⟩ :=
    Optimization.exists_isFastLyapunov_of_isSchurStable hT
      (admmReducedInput G A_loc b_loc ρ β)
      (admmReducedEq G A_loc b_loc ρ β)
      hzEq
  let U : AdmmPerpSpace m G ρ β → ℝ :=
    fun z ↦ z.ofLp ⬝ᵥ (admmReducedMatrix m G ρ β).steinSeries 1 *ᵥ z.ofLp
  let zEq0 := admmReducedEq G A_loc b_loc ρ β 0
  have hstep_hom : ∀ z : AdmmPerpSpace m G ρ β,
      admmReducedStep G A_loc b_loc ρ β 0 (z + zEq0) - zEq0 =
        WithLp.toLp 2 (admmReducedMatrix m G ρ β *ᵥ z.ofLp) := fun z ↦ by
    have hg0 : admmReducedInput G A_loc b_loc ρ β 0 =
        zEq0.ofLp - admmReducedMatrix m G ρ β *ᵥ zEq0.ofLp := by
      rw [← hzEq 0, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext j
    simp only [admmReducedStep_def, PiLp.sub_apply, Pi.add_apply, WithLp.ofLp_add,
      Matrix.mulVec_add, hg0, Pi.sub_apply]
    ring
  have hb4_pos : 0 < b₄ + 1 := add_pos_of_nonneg_of_pos hU.b₄_nonneg zero_lt_one
  refine ⟨U, b₁, b₂, 1, b₄ + 1, hb4_pos, fun z ↦ ?_, ?_⟩
  · have hdec := hU.step_sub_le 0 (z + zEq0)
    have h1 : admmReducedStep G A_loc b_loc ρ β 0 (z + zEq0) - zEq0 =
        WithLp.toLp 2 (admmReducedMatrix m G ρ β *ᵥ z.ofLp) := hstep_hom z
    have h2 : z + zEq0 - zEq0 = z := add_sub_cancel_right z zEq0
    change U _ - U _ ≤ -(1 : ℝ) * ‖z‖ ^ 2
    rwa [← admmReducedStep_def, h1, h2] at hdec
  · refine ⟨hU.b₁_pos, hU.b₂_pos, hU.b₃_pos, hb4_pos.le, hU.quad_bounds, hU.step_sub_le,
      fun z z' ↦ (hU.abs_sub_le z z').trans ?_⟩
    have hnn : 0 ≤ ‖z - z'‖ * (‖z‖ + ‖z'‖) := by positivity
    nlinarith

private lemma norm_toLp_two_mulVec_le {α β : Type*} [Fintype α] [Fintype β]
    (B : Matrix α β ℝ) (x : β → ℝ) :
    ‖WithLp.toLp 2 (B *ᵥ x)‖ ≤ ‖B‖ * ‖WithLp.toLp 2 x‖ := by
  have hrep : B * Matrix.replicateCol Unit x = Matrix.replicateCol Unit (B *ᵥ x) := by
    ext i _
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [← Matrix.frobenius_norm_replicateCol (ι := Unit) (B *ᵥ x),
    ← Matrix.frobenius_norm_replicateCol (ι := Unit) x, ← hrep]
  exact Matrix.frobenius_norm_mul B (Matrix.replicateCol Unit x)

/-- Global Lipschitz bound for `admmReducedEq` with respect to `χ`. -/
theorem lipschitz_admmReducedEq {N m : ℕ} {n : Fin N → ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ)
    (b_loc : Fin N → ConsensusDual m) (ρ β : ℝ) :
    ∃ Leq ≥ 0, ∀ χ χ' : WithLp 2 (PrimalSpace n × AgentDual N m),
      ‖admmReducedEq G A_loc b_loc ρ β χ - admmReducedEq G A_loc b_loc ρ β χ'‖ ≤
        Leq * ‖χ - χ'‖ := by
  obtain ⟨L_u, hLu_nn, hLu⟩ :=
    Optimization.norm_toLp_two_consensusAdmmReducedEq_sub_le G (Fin 2 × Fin m) ρ β
  let M_A : ℝ := ∑ i : Fin N, ‖localCoupledLin (A_loc i)‖
  have hMA_nn : 0 ≤ M_A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C : ℝ := M_A + 1
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨L_u * C, mul_nonneg hLu_nn hC_nn, fun χ χ' ↦ ?_⟩
  let u₁ := admmNodeInput A_loc b_loc χ.fst χ.snd
  let u₂ := admmNodeInput A_loc b_loc χ'.fst χ'.snd
  have hu_diff : ‖WithLp.toLp 2 (u₁ - u₂)‖ ≤ C * ‖χ - χ'‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _))).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    have hsplit :
        (∑ i : Fin N, ∑ r : Fin 2 × Fin m, (u₁ (i, r) - u₂ (i, r)) ^ 2) =
          (∑ i : Fin N, ‖localCoupledLin (A_loc i) (blockProj (χ.fst - χ'.fst) i)‖ ^ 2) +
            ‖χ.snd - χ'.snd‖ ^ 2 := by
      have hterm : ∀ i : Fin N,
          (∑ r : Fin 2 × Fin m, (u₁ (i, r) - u₂ (i, r)) ^ 2) =
            ‖localCoupledLin (A_loc i) (blockProj (χ.fst - χ'.fst) i)‖ ^ 2 +
              ∑ k : Fin m, (χ.snd (i, k) - χ'.snd (i, k)) ^ 2 := fun i ↦ by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        congr 1
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [u₁, u₂]
        rw [admmNodeInput_zero, admmNodeInput_zero, blockProj_sub, map_sub]
        simp only [PiLp.sub_apply]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      rfl
    have hprim :
        (∑ i : Fin N, ‖localCoupledLin (A_loc i) (blockProj (χ.fst - χ'.fst) i)‖ ^ 2) ≤
          M_A ^ 2 * ‖χ.fst - χ'.fst‖ ^ 2 := by
      rw [norm_sq_primalSpace_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi1 : ‖localCoupledLin (A_loc i) (blockProj (χ.fst - χ'.fst) i)‖ ≤
          ‖localCoupledLin (A_loc i)‖ * ‖blockProj (χ.fst - χ'.fst) i‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hi2 : ‖localCoupledLin (A_loc i)‖ ≤ M_A :=
        Finset.single_le_sum (f := fun j ↦ ‖localCoupledLin (A_loc j)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have hi3 : ‖localCoupledLin (A_loc i) (blockProj (χ.fst - χ'.fst) i)‖ ≤
          M_A * ‖blockProj (χ.fst - χ'.fst) i‖ :=
        hi1.trans (mul_le_mul_of_nonneg_right hi2 (norm_nonneg _))
      have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMA_nn (norm_nonneg _))).mpr hi3
      rwa [mul_pow] at hsq
    have hprod : ‖χ - χ'‖ ^ 2 = ‖χ.fst - χ'.fst‖ ^ 2 + ‖χ.snd - χ'.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    change (∑ i : Fin N, ∑ r : Fin 2 × Fin m, (u₁ (i, r) - u₂ (i, r)) ^ 2) ≤
      (C * ‖χ - χ'‖) ^ 2
    rw [hsplit, mul_pow, hprod]
    nlinarith [sq_nonneg ‖χ.fst - χ'.fst‖, sq_nonneg ‖χ.snd - χ'.snd‖, hprim]
  have h1 : ‖admmReducedEq G A_loc b_loc ρ β χ - admmReducedEq G A_loc b_loc ρ β χ'‖ ≤
      L_u * ‖WithLp.toLp 2 (u₁ - u₂)‖ := by
    rw [admmReducedEq_def, admmReducedEq_def]
    exact hLu u₁ u₂
  calc ‖admmReducedEq G A_loc b_loc ρ β χ - admmReducedEq G A_loc b_loc ρ β χ'‖
      ≤ L_u * ‖WithLp.toLp 2 (u₁ - u₂)‖ := h1
    _ ≤ L_u * (C * ‖χ - χ'‖) := mul_le_mul_of_nonneg_left hu_diff hLu_nn
    _ = (L_u * C) * ‖χ - χ'‖ := by ring

/-- Global Lipschitz bound on `distReducedDrift χ zPerp - centralizedDrift χ` in terms of
`‖zPerp - admmReducedEq χ‖`. -/
theorem lipschitz_distReducedDrift {N m : ℕ} {n : Fin N → ℕ}
    {G : SimpleGraph (Fin N)} (hG : G.Connected) [DecidableRel G.Adj]
    {f_loc : (i : Fin N) → LocalPrimal n i → ℝ}
    {A_loc : (i : Fin N) → Matrix (Fin m) (Fin (n i)) ℝ}
    {b_loc : Fin N → ConsensusDual m} {b : ConsensusDual m} (hb : ∑ i : Fin N, b_loc i = b)
    (κ : ℝ) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ Lgt ≥ 0, ∀ (χ : WithLp 2 (PrimalSpace n × AgentDual N m))
      (zPerp : AdmmPerpSpace m G ρ β),
      ‖distReducedDrift G f_loc A_loc b_loc κ ρ β χ zPerp -
          centralizedDrift f_loc A_loc b κ χ‖ ≤
        Lgt * ‖zPerp - admmReducedEq G A_loc b_loc ρ β χ‖ := by
  let Q : Matrix (Fin N × (Fin 2 × Fin m)) (Fin (admmPerpRank m G ρ β)) ℝ :=
    Optimization.admmResolventMatrix G (Fin 2 × Fin m) ρ *
      (Optimization.dartIncidenceMatrix G (Fin 2 × Fin m))ᵀ * admmBasisM m G ρ β
  let M_A : ℝ := ∑ i : Fin N, ‖localCoupledLin (A_loc i)‖
  have hMA_nn : 0 ≤ M_A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let K_diff : ℝ := Real.sqrt (M_A ^ 2 + 2 * κ ^ 2 + 2) * ‖Q‖
  refine ⟨K_diff, mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg Q), fun χ zPerp ↦ ?_⟩
  rw [← distReducedDrift_admmReducedEq hG hb κ hρ hβ χ]
  set zEq := admmReducedEq G A_loc b_loc ρ β χ
  set δ := zPerp - zEq
  set q : Fin N × (Fin 2 × Fin m) → ℝ := Q *ᵥ δ.ofLp
  have hq_norm : ‖WithLp.toLp 2 q‖ ≤ ‖Q‖ * ‖δ‖ := by
    have h := norm_toLp_two_mulVec_le Q δ.ofLp
    rwa [WithLp.toLp_ofLp] at h
  have hq_diff : ∀ i (a : Fin 2) (k : Fin m),
      Optimization.consensusAdmmReducedProxy G (Fin 2 × Fin m) ρ β
          (admmNodeInput A_loc b_loc χ.fst χ.snd) zPerp.ofLp (i, (a, k)) -
        Optimization.consensusAdmmReducedProxy G (Fin 2 × Fin m) ρ β
          (admmNodeInput A_loc b_loc χ.fst χ.snd) zEq.ofLp (i, (a, k)) =
        q (i, (a, k)) := fun i a k ↦ by
    rw [Optimization.consensusAdmmReducedProxy_def, Optimization.consensusAdmmReducedProxy_def,
      Optimization.admmLocalProxy_def, Optimization.admmLocalProxy_def]
    have hlin :
        Optimization.admmResolventMatrix G (Fin 2 × Fin m) ρ *ᵥ
            (admmNodeInput A_loc b_loc χ.fst χ.snd +
              (Optimization.dartIncidenceMatrix G (Fin 2 × Fin m))ᵀ *ᵥ
                (admmBasisM m G ρ β *ᵥ zPerp.ofLp)) -
          Optimization.admmResolventMatrix G (Fin 2 × Fin m) ρ *ᵥ
            (admmNodeInput A_loc b_loc χ.fst χ.snd +
              (Optimization.dartIncidenceMatrix G (Fin 2 × Fin m))ᵀ *ᵥ
                (admmBasisM m G ρ β *ᵥ zEq.ofLp)) = q := by
      rw [← Matrix.mulVec_sub]
      have hsub :
          (admmNodeInput A_loc b_loc χ.fst χ.snd +
              (Optimization.dartIncidenceMatrix G (Fin 2 × Fin m))ᵀ *ᵥ
                (admmBasisM m G ρ β *ᵥ zPerp.ofLp)) -
            (admmNodeInput A_loc b_loc χ.fst χ.snd +
              (Optimization.dartIncidenceMatrix G (Fin 2 × Fin m))ᵀ *ᵥ
                (admmBasisM m G ρ β *ᵥ zEq.ofLp)) =
            ((Optimization.dartIncidenceMatrix G (Fin 2 × Fin m))ᵀ * admmBasisM m G ρ β) *ᵥ
              δ.ofLp := by
        rw [add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub,
          Matrix.mulVec_mulVec]
        rfl
      rw [hsub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    exact congr_fun hlin (i, (a, k))
  let q₀ : Fin N → ConsensusDual m := fun i ↦ WithLp.toLp 2 fun k ↦ q (i, (0, k))
  let q₁ : Fin N → ConsensusDual m := fun i ↦ WithLp.toLp 2 fun k ↦ q (i, (1, k))
  have hq_sq : ‖WithLp.toLp 2 q‖ ^ 2 = ∑ i : Fin N, (‖q₀ i‖ ^ 2 + ‖q₁ i‖ ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
  set diff :=
    distReducedDrift G f_loc A_loc b_loc κ ρ β χ zPerp -
      distReducedDrift G f_loc A_loc b_loc κ ρ β χ zEq
  have hfst_blk : ∀ i : Fin N,
      blockProj diff.fst i = -(localCoupledLin (A_loc i)).adjoint (q₁ i) := fun i ↦ by
    dsimp only [diff]
    rw [WithLp.sub_fst, blockProj_sub, distReducedDrift_fst_blockProj,
      distReducedDrift_fst_blockProj]
    have hsub :
        (WithLp.toLp 2 fun k ↦
            Optimization.consensusAdmmReducedProxy G (Fin 2 × Fin m) ρ β
              (admmNodeInput A_loc b_loc χ.fst χ.snd) zPerp.ofLp (i, (1, k))) -
          (WithLp.toLp 2 fun k ↦
            Optimization.consensusAdmmReducedProxy G (Fin 2 × Fin m) ρ β
              (admmNodeInput A_loc b_loc χ.fst χ.snd) zEq.ofLp (i, (1, k))) = q₁ i := by
      ext k
      exact hq_diff i 1 k
    have halg : ∀ u v w : LocalPrimal n i, (-u - v) - (-u - w) = -(v - w) := fun u v w ↦ by abel
    rw [halg, ← map_sub, hsub]
  have hsnd_blk : ∀ i : Fin N,
      agentDualBlock diff.snd i = κ • q₁ i + q₀ i := fun i ↦ by
    ext k
    dsimp only [diff]
    change (agentDualBlock
        (distReducedDrift G f_loc A_loc b_loc κ ρ β χ zPerp).snd i k -
        agentDualBlock
          (distReducedDrift G f_loc A_loc b_loc κ ρ β χ zEq).snd i k) = _
    rw [distReducedDrift_snd_agentDualBlock, distReducedDrift_snd_agentDualBlock]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, q₁, q₀]
    rw [← hq_diff i 1 k, ← hq_diff i 0 k]
    ring
  have hdiff_sq : ‖diff‖ ^ 2 ≤ (M_A ^ 2 + 2 * κ ^ 2 + 2) * ‖WithLp.toLp 2 q‖ ^ 2 := by
    have hfst_sq : ‖diff.fst‖ ^ 2 ≤ M_A ^ 2 * ∑ i : Fin N, ‖q₁ i‖ ^ 2 := by
      rw [norm_sq_primalSpace_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hfst_blk i, norm_neg]
      have h1 : ‖(localCoupledLin (A_loc i)).adjoint (q₁ i)‖ ≤
          ‖(localCoupledLin (A_loc i)).adjoint‖ * ‖q₁ i‖ := ContinuousLinearMap.le_opNorm _ _
      rw [ContinuousLinearMap.adjoint.norm_map] at h1
      have h2 : ‖localCoupledLin (A_loc i)‖ ≤ M_A :=
        Finset.single_le_sum (f := fun j ↦ ‖localCoupledLin (A_loc j)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      have h4 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMA_nn (norm_nonneg _))).mpr h3
      rwa [mul_pow] at h4
    have hsnd_sq : ‖diff.snd‖ ^ 2 ≤ (2 * κ ^ 2 + 2) * ∑ i : Fin N, (‖q₀ i‖ ^ 2 + ‖q₁ i‖ ^ 2) := by
      have hsum_blk : ‖diff.snd‖ ^ 2 = ∑ i : Fin N, ‖agentDualBlock diff.snd i‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [EuclideanSpace.real_norm_sq_eq]
        rfl
      rw [hsum_blk, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hsnd_blk i]
      have hn : ‖κ • q₁ i + q₀ i‖ ≤ |κ| * ‖q₁ i‖ + ‖q₀ i‖ := by
        calc ‖κ • q₁ i + q₀ i‖
            ≤ ‖κ • q₁ i‖ + ‖q₀ i‖ := norm_add_le _ _
          _ = |κ| * ‖q₁ i‖ + ‖q₀ i‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hsq : ‖κ • q₁ i + q₀ i‖ ^ 2 ≤ (|κ| * ‖q₁ i‖ + ‖q₀ i‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
      have hdiff_nn : 0 ≤ (|κ| * ‖q₁ i‖ - ‖q₀ i‖) ^ 2 := sq_nonneg _
      have halg : (|κ| * ‖q₁ i‖ + ‖q₀ i‖) ^ 2 ≤ 2 * κ ^ 2 * ‖q₁ i‖ ^ 2 + 2 * ‖q₀ i‖ ^ 2 := by
        nlinarith [sq_abs κ, hdiff_nn]
      have hrhs : 2 * κ ^ 2 * ‖q₁ i‖ ^ 2 + 2 * ‖q₀ i‖ ^ 2 ≤
          (2 * κ ^ 2 + 2) * (‖q₀ i‖ ^ 2 + ‖q₁ i‖ ^ 2) := by
        nlinarith [sq_nonneg κ, sq_nonneg ‖q₀ i‖, sq_nonneg ‖q₁ i‖]
      exact hsq.trans (halg.trans hrhs)
    have hprod : ‖diff‖ ^ 2 = ‖diff.fst‖ ^ 2 + ‖diff.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
    have hq1_le : ∑ i : Fin N, ‖q₁ i‖ ^ 2 ≤ ∑ i : Fin N, (‖q₀ i‖ ^ 2 + ‖q₁ i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_left (sq_nonneg _)
    rw [hprod, hq_sq]
    nlinarith [hfst_sq, hsnd_sq, hq1_le]
  have hdiff_le : ‖diff‖ ≤ Real.sqrt (M_A ^ 2 + 2 * κ ^ 2 + 2) * ‖WithLp.toLp 2 q‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hdiff_sq
  calc ‖diff‖
      ≤ Real.sqrt (M_A ^ 2 + 2 * κ ^ 2 + 2) * ‖WithLp.toLp 2 q‖ := hdiff_le
    _ ≤ Real.sqrt (M_A ^ 2 + 2 * κ ^ 2 + 2) * (‖Q‖ * ‖δ‖) :=
        mul_le_mul_of_nonneg_left hq_norm (Real.sqrt_nonneg _)
    _ = K_diff * ‖δ‖ := by dsimp only [K_diff]; ring

end ReconstructionAndBounds

end Papers.arxiv_2502_06763

end
