module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristian F. Nino, Omkar Sudhir Patil, Christopher D. Petersen, Sean Phillips, and Warren E. Dixon,
"Collaborative Spacecraft Servicing under Partial Feedback using Lyapunov-based Deep Neural
Networks", arXiv:2501.04160 (v1), https://arxiv.org/abs/2501.04160. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2501_04160.StabilityAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# End-to-End Closed-Loop Lb-DNN Stability, Shared UAT Padding, and Integral $\rho$-Filter

This module connects the concrete `LbDNN` neural network model (`LbDNN.lean`) and the
implementable integral $\rho$-filter (`ObserverAndProjection.lean`) directly to Theorem 1 and the
signal boundedness theorem (`StabilityAnalysis.lean`):

- Isometric reparameterization of arbitrary multi-layer `LbDNN` parameters onto canonical
  `EuclideanSpace ℝ (Fin net.paramCount)` (`LbDNN.inEquiv`, `LbDNN.outEquiv`, `LbDNN.paramEquiv`,
  `LbDNN.reparamEval`), preserving `ContDiff`, backpropagation weight gradients
  (`LbDNN.hasFDerivAt_reparamEval_weight`), and quadratic Taylor remainder bounds
  (`LbDNN.reparamEval_eq_taylor`, `LbDNN.norm_taylorRem_reparam_le`).
- Shared-width universal approximation (`exists_shared_singleHiddenNet_approx_compact`): pads
  per-agent `exists_lbDNN_approx_compact` single-hidden-layer sigmoid networks to a common width
  `H` so all agents share one `LbDNN` architecture and parameter dimension `p = net.paramCount`.
- Existence of compact Lipschitz, drift-mismatch, network-value, Jacobian, and Hessian bounds
  (`exists_lbDNN_compact_bounds`) from `ContDiff ℝ 1` drifts and `ContDiff ℝ 2` activations.
- End-to-end stability and uniform signal boundedness (`closedLoop_lbDNN_exponential_uub_stability`)
  instantiated directly on `net.reparamEval`, `fderiv ℝ`, `net.taylorRem`, and the integral
  $\rho$-filter (`rhoFilterIntegralRHS`, `rhoFilter_hasDerivAt_of_integralEq`).

## Main declarations

- `LbDNN.paramCount_pos_of_outDim_pos`, `LbDNN.instNeZeroParamCountOfOutDim`
- `LbDNN.inEquiv`, `LbDNN.outEquiv`, `LbDNN.paramEquiv`, `LbDNN.reparamEval`
- `LbDNN.contDiff_reparamEval`, `LbDNN.hasFDerivAt_reparamEval_weight`,
  `LbDNN.reparamEval_eq_taylor`, `LbDNN.norm_taylorRem_reparam_le`
- `exists_shared_singleHiddenNet_approx_compact`,
  `exists_shared_singleHiddenNet_scaled_approx_compact`, `exists_lbDNN_compact_bounds`
- `closedLoop_lbDNN_exponential_uub_stability`

## Source correspondence

- Section 2.2 (`\label{eq:DNN}`, `\label{eq:DNN Gradient}`): `LbDNN.reparamEval`,
  `LbDNN.hasFDerivAt_reparamEval_weight`.
- Section 4.1 (`\label{eq:LbDNN}`, `\label{eq:TaylorApproximation}`, `Assumption 3`):
  `exists_shared_singleHiddenNet_approx_compact`, `LbDNN.reparamEval_eq_taylor`,
  `LbDNN.norm_taylorRem_reparam_le`.
- Section 4.2 & Section 5 (`\label{eq:rho implemented}`, `\label{eq:solution-1}`,
  lines 828–841, 897–911, 1035–1059): `exists_lbDNN_compact_bounds`,
  `closedLoop_lbDNN_exponential_uub_stability`.
-/

public section

open Filter Set Topology
open scoped BigOperators Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_04160

/-! ### 1. Isometric `LbDNN` Reparameterization, Backpropagation, and Taylor Remainder -/

section ReparameterizedLbDNN

namespace LbDNN

/-- Any `LbDNN` with positive output dimension has strictly positive parameter count. -/
theorem paramCount_pos_of_outDim_pos (net : LbDNN) [NeZero net.outDim] :
    0 < net.paramCount := by
  rw [paramCount_eq_sum]
  let j : Fin (net.numHidden + 1) := ⟨net.numHidden, Nat.lt_succ_self _⟩
  have hlast : net.layerDim j.succ = net.outDim := by
    simp [j, Fin.succ]
  have hterm_pos : 0 < (net.layerDim j.castSucc + 1) * net.layerDim j.succ := by
    rw [hlast]
    exact Nat.mul_pos (Nat.succ_pos _) (NeZero.pos net.outDim)
  have hle :
      (net.layerDim j.castSucc + 1) * net.layerDim j.succ ≤
        ∑ k : Fin (net.numHidden + 1), (net.layerDim k.castSucc + 1) * net.layerDim k.succ :=
    Finset.single_le_sum
      (f := fun k : Fin (net.numHidden + 1) ↦
        (net.layerDim k.castSucc + 1) * net.layerDim k.succ)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  exact lt_of_lt_of_le hterm_pos hle

instance instNeZeroParamCountOfOutDim (net : LbDNN) [NeZero net.outDim] :
    NeZero net.paramCount :=
  ⟨(paramCount_pos_of_outDim_pos net).ne'⟩

/-- Canonical linear isometry `EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin net.inDim)`
given `net.inDim = 6`. -/
@[expose] noncomputable def inEquiv (net : LbDNN) (hin : net.inDim = 6) :
    EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin net.inDim) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hin.symm)

/-- Canonical linear isometry `EuclideanSpace ℝ (Fin net.outDim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)`
given `net.outDim = 3`. -/
@[expose] noncomputable def outEquiv (net : LbDNN) (hout : net.outDim = 3) :
    EuclideanSpace ℝ (Fin net.outDim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hout)

/-- Canonical linear isometry
`EuclideanSpace ℝ (Fin net.paramCount) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (LbDNNParamIdx net)`
matching flattened `ℝ^p` parameter vectors with `LbDNNParamIdx net`. -/
@[expose] noncomputable def paramEquiv (net : LbDNN) :
    EuclideanSpace ℝ (Fin net.paramCount) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (LbDNNParamIdx net) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (LbDNNParamIdx net)).symm

lemma norm_inEquiv (net : LbDNN) (hin : net.inDim = 6) (κ : EuclideanSpace ℝ (Fin 6)) :
    ‖net.inEquiv hin κ‖ = ‖κ‖ :=
  (net.inEquiv hin).norm_map κ

lemma norm_outEquiv (net : LbDNN) (hout : net.outDim = 3)
    (y : EuclideanSpace ℝ (Fin net.outDim)) :
    ‖net.outEquiv hout y‖ = ‖y‖ :=
  (net.outEquiv hout).norm_map y

lemma norm_paramEquiv (net : LbDNN) (θ : EuclideanSpace ℝ (Fin net.paramCount)) :
    ‖net.paramEquiv θ‖ = ‖θ‖ :=
  net.paramEquiv.norm_map θ

/-- Reparameterized multi-layer Lb-DNN evaluation map
`\Phi : ℝ^6 × ℝ^{p} → ℝ^3` on canonical Euclidean spaces. -/
@[expose] noncomputable def reparamEval (net : LbDNN) (hin : net.inDim = 6)
    (hout : net.outDim = 3) (κ : EuclideanSpace ℝ (Fin 6))
    (θ : EuclideanSpace ℝ (Fin net.paramCount)) : EuclideanSpace ℝ (Fin 3) :=
  net.outEquiv hout (net.eval (net.inEquiv hin κ) (net.paramEquiv θ))

lemma reparamEval_def (net : LbDNN) (hin : net.inDim = 6) (hout : net.outDim = 3)
    (κ : EuclideanSpace ℝ (Fin 6)) (θ : EuclideanSpace ℝ (Fin net.paramCount)) :
    net.reparamEval hin hout κ θ =
      net.outEquiv hout (net.eval (net.inEquiv hin κ) (net.paramEquiv θ)) := rfl

/-- Joint smoothness `ContDiff ℝ n` of `net.reparamEval` when `net.act` is `ContDiff ℝ n`. -/
theorem contDiff_reparamEval (net : LbDNN) (hin : net.inDim = 6) (hout : net.outDim = 3)
    {n : WithTop ℕ∞} (hact : ContDiff ℝ n net.act) :
    ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin net.paramCount) ↦
        net.reparamEval hin hout p.1 p.2) := by
  have hL1 :
      ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin net.paramCount) ↦
        (net.inEquiv hin p.1, net.paramEquiv p.2)) :=
    ((net.inEquiv hin).contDiff.comp contDiff_fst).prodMk
      (net.paramEquiv.contDiff.comp contDiff_snd)
  have hinner :
      ContDiff ℝ n
        ((fun p : EuclideanSpace ℝ (Fin net.inDim) × EuclideanSpace ℝ (LbDNNParamIdx net) ↦
            net.eval p.1 p.2) ∘
          (fun p : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin net.paramCount) ↦
            (net.inEquiv hin p.1, net.paramEquiv p.2))) :=
    (net.contDiff_eval hact).comp hL1
  exact (net.outEquiv hout).contDiff.comp hinner

/-- Backpropagation weight derivative identity for `net.reparamEval` (`eq:DNN Gradient`). -/
theorem hasFDerivAt_reparamEval_weight (net : LbDNN) (hin : net.inDim = 6) (hout : net.outDim = 3)
    (hact : Differentiable ℝ net.act) (κ : EuclideanSpace ℝ (Fin 6))
    (θ : EuclideanSpace ℝ (Fin net.paramCount)) :
    DifferentiableAt ℝ (fun θ' ↦ net.reparamEval hin hout κ θ') θ ∧
      ∀ δθ (i : Fin 3),
        fderiv ℝ (fun θ' ↦ net.reparamEval hin hout κ θ') θ δθ i =
          net.stageFDeriv (net.inEquiv hin κ).ofLp (net.paramEquiv θ) (net.paramEquiv δθ)
            (net.numHidden + 1) le_rfl ((finCongr hout.symm i).cast net.layerDim_last.symm) := by
  obtain ⟨hdiff, hback⟩ := net.hasFDerivAt_eval_weight hact (net.inEquiv hin κ) (net.paramEquiv θ)
  let Lout := (net.outEquiv hout).toContinuousLinearEquiv.toContinuousLinearMap
  let Lparam := net.paramEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp :
      HasFDerivAt (fun θ' ↦ net.reparamEval hin hout κ θ')
        ((Lout.comp (fderiv ℝ (fun ψ' ↦ net.eval (net.inEquiv hin κ) ψ')
          (net.paramEquiv θ))).comp Lparam) θ :=
    (Lout.hasFDerivAt.comp (net.paramEquiv θ) hdiff.hasFDerivAt).comp θ Lparam.hasFDerivAt
  refine ⟨hcomp.differentiableAt, fun δθ i ↦ ?_⟩
  rw [hcomp.fderiv]
  have h1 :
      ((Lout.comp (fderiv ℝ (fun ψ' ↦ net.eval (net.inEquiv hin κ) ψ')
        (net.paramEquiv θ))).comp Lparam) δθ =
        net.outEquiv hout (fderiv ℝ (fun ψ' ↦ net.eval (net.inEquiv hin κ) ψ')
          (net.paramEquiv θ) (net.paramEquiv δθ)) := rfl
  rw [h1, outEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]
  exact hback (net.paramEquiv δθ) (finCongr hout.symm i)

/-- Norm invariance of the weight Jacobian between `reparamEval` and `eval`. -/
theorem norm_fderiv_reparamEval_eq (net : LbDNN) (hin : net.inDim = 6) (hout : net.outDim = 3)
    (κ : EuclideanSpace ℝ (Fin 6)) (θ : EuclideanSpace ℝ (Fin net.paramCount)) :
    ‖fderiv ℝ (fun θ' ↦ net.reparamEval hin hout κ θ') θ‖ =
      ‖fderiv ℝ (fun ψ' ↦ net.eval (net.inEquiv hin κ) ψ') (net.paramEquiv θ)‖ := by
  have heq : (fun θ' ↦ net.reparamEval hin hout κ θ') =
      (net.outEquiv hout) ∘ ((fun ψ' ↦ net.eval (net.inEquiv hin κ) ψ') ∘ net.paramEquiv) := rfl
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), heq,
    (net.outEquiv hout).norm_iteratedFDeriv_comp_left _ θ 1,
    net.paramEquiv.norm_iteratedFDeriv_comp_right _ θ 1,
    norm_iteratedFDeriv_one]

/-- Norm invariance of the second parameter derivative between `reparamEval` and `eval`. -/
theorem norm_iteratedFDeriv_two_reparamEval_eq (net : LbDNN) (hin : net.inDim = 6)
    (hout : net.outDim = 3) (κ : EuclideanSpace ℝ (Fin 6))
    (θ : EuclideanSpace ℝ (Fin net.paramCount)) :
    ‖iteratedFDeriv ℝ 2 (fun θ' ↦ net.reparamEval hin hout κ θ') θ‖ =
      ‖iteratedFDeriv ℝ 2 (fun ψ' ↦ net.eval (net.inEquiv hin κ) ψ') (net.paramEquiv θ)‖ := by
  have heq : (fun θ' ↦ net.reparamEval hin hout κ θ') =
      (net.outEquiv hout) ∘ ((fun ψ' ↦ net.eval (net.inEquiv hin κ) ψ') ∘ net.paramEquiv) := rfl
  rw [heq, (net.outEquiv hout).norm_iteratedFDeriv_comp_left _ θ 2,
    net.paramEquiv.norm_iteratedFDeriv_comp_right _ θ 2]

/-- Exact first-order Taylor expansion of `net.reparamEval` (`eq:TaylorApproximation`). -/
theorem reparamEval_eq_taylor (net : LbDNN) (hin : net.inDim = 6) (hout : net.outDim = 3)
    (hact : Differentiable ℝ net.act) (κ : EuclideanSpace ℝ (Fin 6))
    (θstar θhat : EuclideanSpace ℝ (Fin net.paramCount)) :
    net.reparamEval hin hout κ θstar =
      net.reparamEval hin hout κ θhat +
        fderiv ℝ (fun θ' ↦ net.reparamEval hin hout κ θ') θhat (θstar - θhat) +
        net.outEquiv hout
          (net.taylorRem (net.inEquiv hin κ) (net.paramEquiv θstar) (net.paramEquiv θhat)) := by
  obtain ⟨hdiff, _⟩ := net.hasFDerivAt_eval_weight hact (net.inEquiv hin κ) (net.paramEquiv θhat)
  let Lout := (net.outEquiv hout).toContinuousLinearEquiv.toContinuousLinearMap
  let Lparam := net.paramEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp :
      HasFDerivAt (fun θ' ↦ net.reparamEval hin hout κ θ')
        ((Lout.comp (fderiv ℝ (fun ψ' ↦ net.eval (net.inEquiv hin κ) ψ')
          (net.paramEquiv θhat))).comp Lparam) θhat :=
    (Lout.hasFDerivAt.comp (net.paramEquiv θhat) hdiff.hasFDerivAt).comp θhat Lparam.hasFDerivAt
  have hfd :
      fderiv ℝ (fun θ' ↦ net.reparamEval hin hout κ θ') θhat (θstar - θhat) =
        net.outEquiv hout
          (fderiv ℝ (fun ψ' ↦ net.eval (net.inEquiv hin κ) ψ') (net.paramEquiv θhat)
            (net.paramEquiv θstar - net.paramEquiv θhat)) := by
    rw [hcomp.fderiv]
    change net.outEquiv hout
      (fderiv ℝ (fun ψ' ↦ net.eval (net.inEquiv hin κ) ψ') (net.paramEquiv θhat)
        (net.paramEquiv (θstar - θhat))) = _
    rw [net.paramEquiv.map_sub]
  have htay := net.eval_eq_taylor (net.inEquiv hin κ) (net.paramEquiv θstar) (net.paramEquiv θhat)
  have hmap := congrArg (net.outEquiv hout) htay
  simp only [map_add] at hmap
  change net.reparamEval hin hout κ θstar =
      net.reparamEval hin hout κ θhat +
        (net.outEquiv hout)
          ((fderiv ℝ (fun θ ↦ net.eval (net.inEquiv hin κ) θ) (net.paramEquiv θhat))
            (net.paramEquiv θstar - net.paramEquiv θhat)) +
        (net.outEquiv hout)
          (net.taylorRem (net.inEquiv hin κ) (net.paramEquiv θstar) (net.paramEquiv θhat)) at hmap
  rwa [← hfd] at hmap

/-- Quadratic Lagrange bound on the reparameterized Taylor remainder (`main.tex` line 613). -/
theorem norm_taylorRem_reparam_le (net : LbDNN) (hin : net.inDim = 6) (hout : net.outDim = 3)
    (hact : ContDiff ℝ 2 net.act) (κ : EuclideanSpace ℝ (Fin 6))
    {θstar θhat : EuclideanSpace ℝ (Fin net.paramCount)} {R M : ℝ}
    (hθstar : ‖θstar‖ ≤ R) (hθhat : ‖θhat‖ ≤ R)
    (hM : ∀ θ : EuclideanSpace ℝ (Fin net.paramCount), ‖θ‖ ≤ R →
      ‖iteratedFDeriv ℝ 2 (fun θ' ↦ net.reparamEval hin hout κ θ') θ‖ ≤ M) :
    ‖net.outEquiv hout
        (net.taylorRem (net.inEquiv hin κ) (net.paramEquiv θstar) (net.paramEquiv θhat))‖ ≤
      (M / 2) * ‖θstar - θhat‖ ^ 2 := by
  rw [norm_outEquiv]
  have hM' : ∀ ψ : EuclideanSpace ℝ (LbDNNParamIdx net), ‖ψ‖ ≤ R →
      ‖iteratedFDeriv ℝ 2 (fun ψ' ↦ net.eval (net.inEquiv hin κ) ψ') ψ‖ ≤ M := by
    intro ψ hψ
    let θ := net.paramEquiv.symm ψ
    have hψ_eq : net.paramEquiv θ = ψ := net.paramEquiv.apply_symm_apply ψ
    have hθ_norm : ‖θ‖ ≤ R := by
      have hn : ‖θ‖ = ‖ψ‖ := by
        simp [θ]
      exact hn ▸ hψ
    have hinv := norm_iteratedFDeriv_two_reparamEval_eq net hin hout κ θ
    rw [hψ_eq] at hinv
    exact hinv.symm.trans_le (hM θ hθ_norm)
  have hθs' : ‖net.paramEquiv θstar‖ ≤ R := by rw [norm_paramEquiv]; exact hθstar
  have hθh' : ‖net.paramEquiv θhat‖ ≤ R := by rw [norm_paramEquiv]; exact hθhat
  have hle := net.norm_taylorRem_le hact (net.inEquiv hin κ) hθs' hθh' hM'
  have hsub : ‖net.paramEquiv θstar - net.paramEquiv θhat‖ = ‖θstar - θhat‖ := by
    rw [← net.paramEquiv.map_sub, norm_paramEquiv]
  rwa [hsub] at hle

end LbDNN

end ReparameterizedLbDNN

/-! ### 2. Shared-Width Multi-Agent Universal Approximation (`eq:LbDNN`) -/

section SharedUAT

private lemma eval_singleHiddenNet_pad {dIn H H' dOut : ℕ} (act : ℝ → ℝ) (hH : H ≤ H')
    (κ : EuclideanSpace ℝ (Fin dIn))
    (θ : EuclideanSpace ℝ (LbDNNParamIdx (LbDNN.singleHiddenNet dIn H dOut act))) :
    let θpad : EuclideanSpace ℝ (LbDNNParamIdx (LbDNN.singleHiddenNet dIn H' dOut act)) :=
      WithLp.toLp 2 fun idx ↦
        match idx with
        | ⟨⟨0, _⟩, a, m⟩ =>
            if hm : (m : ℕ) < H then θ ⟨⟨0, Nat.zero_lt_two⟩, a, ⟨m, hm⟩⟩ else 0
        | ⟨⟨1, _⟩, m, r⟩ =>
            Fin.lastCases (θ ⟨⟨1, Nat.one_lt_two⟩, Fin.last H, r⟩)
              (fun m' : Fin H' ↦
                if hm : (m' : ℕ) < H then
                  θ ⟨⟨1, Nat.one_lt_two⟩, (⟨m', hm⟩ : Fin H).castSucc, r⟩
                else 0) m
    (LbDNN.singleHiddenNet dIn H' dOut act).eval κ θpad =
      (LbDNN.singleHiddenNet dIn H dOut act).eval κ θ := by
  intro θpad
  ext r
  rw [LbDNN.eval_one_hidden dIn H' dOut act κ θpad r,
    LbDNN.eval_one_hidden dIn H dOut act κ θ r]
  have hlast :
      θpad ⟨⟨1, Nat.one_lt_two⟩, Fin.last H', r⟩ =
        θ ⟨⟨1, Nat.one_lt_two⟩, Fin.last H, r⟩ := by
    dsimp only [θpad]
    exact Fin.lastCases_last
  rw [hlast]
  congr 1
  let e : Fin H ⊕ Fin (H' - H) ≃ Fin H' :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hH))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hleft :
      (∑ m : Fin H,
          θpad ⟨⟨1, Nat.one_lt_two⟩, (e (Sum.inl m)).castSucc, r⟩ *
            act ((∑ j : Fin dIn,
                θpad ⟨⟨0, Nat.zero_lt_two⟩, j.castSucc, e (Sum.inl m)⟩ * κ j) +
              θpad ⟨⟨0, Nat.zero_lt_two⟩, Fin.last dIn, e (Sum.inl m)⟩)) =
        ∑ m : Fin H,
          θ ⟨⟨1, Nat.one_lt_two⟩, m.castSucc, r⟩ *
            act ((∑ j : Fin dIn, θ ⟨⟨0, Nat.zero_lt_two⟩, j.castSucc, m⟩ * κ j) +
              θ ⟨⟨0, Nat.zero_lt_two⟩, Fin.last dIn, m⟩) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_val : (e (Sum.inl m) : ℕ) = m := rfl
    have hm_lt : (e (Sum.inl m) : ℕ) < H := by rw [hm_val]; exact m.isLt
    have hidx : (⟨(e (Sum.inl m) : ℕ), hm_lt⟩ : Fin H) = m := Fin.ext hm_val
    have hout_w :
        θpad ⟨⟨1, Nat.one_lt_two⟩, (e (Sum.inl m)).castSucc, r⟩ =
          θ ⟨⟨1, Nat.one_lt_two⟩, m.castSucc, r⟩ := by
      dsimp only [θpad]
      erw [Fin.lastCases_castSucc]
      simp [hm_val]
    have hbias_in :
        θpad ⟨⟨0, Nat.zero_lt_two⟩, Fin.last dIn, e (Sum.inl m)⟩ =
          θ ⟨⟨0, Nat.zero_lt_two⟩, Fin.last dIn, m⟩ := by
      dsimp only [θpad]
      split_ifs with h
      · exact congrArg θ (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext hm_val))))
      · exact absurd hm_lt h
    have hin_w : ∀ j : Fin dIn,
        θpad ⟨⟨0, Nat.zero_lt_two⟩, j.castSucc, e (Sum.inl m)⟩ =
          θ ⟨⟨0, Nat.zero_lt_two⟩, j.castSucc, m⟩ := fun j ↦ by
      dsimp only [θpad]
      split_ifs with h
      · exact congrArg θ (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext hm_val))))
      · exact absurd hm_lt h
    simp_rw [hout_w, hbias_in, hin_w]
  have hright :
      (∑ m : Fin (H' - H),
          θpad ⟨⟨1, Nat.one_lt_two⟩, (e (Sum.inr m)).castSucc, r⟩ *
            act ((∑ j : Fin dIn,
                θpad ⟨⟨0, Nat.zero_lt_two⟩, j.castSucc, e (Sum.inr m)⟩ * κ j) +
              θpad ⟨⟨0, Nat.zero_lt_two⟩, Fin.last dIn, e (Sum.inr m)⟩)) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hge : ¬ ((e (Sum.inr m) : ℕ) < H) := by
      change ¬ (H + (m : ℕ) < H)
      omega
    have hout_zero : θpad ⟨⟨1, Nat.one_lt_two⟩, (e (Sum.inr m)).castSucc, r⟩ = 0 := by
      dsimp only [θpad]
      erw [Fin.lastCases_castSucc]
      simp [hge]
    rw [hout_zero, zero_mul]
  rw [hleft, hright, add_zero]

/-- **Shared-Width Multi-Agent Universal Approximation (`eq:LbDNN`, `main.tex` line 570)**:
for `N` agents with continuous drifts `f0, f i`, compact domain radius `Υ`, and prescribed error
tolerance `εBar > 0`, there exist a single common hidden width `H` (so all agents share one
`LbDNN` architecture `net = singleHiddenNet 6 H 3 Real.sigmoid` and parameter dimension
`p = net.paramCount`) and ideal parameters `θstar i : EuclideanSpace ℝ (Fin net.paramCount)`
satisfying `‖net.reparamEval rfl rfl κ (θstar i) - (f0 κ - f i κ)‖ < εBar` uniformly over
`‖κ‖ ≤ Υ`. -/
theorem exists_shared_singleHiddenNet_approx_compact {N : ℕ}
    (f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (hf0 : Continuous f0) (hf : ∀ i, Continuous (f i))
    {Υ εBar : ℝ} (hε : 0 < εBar) :
    ∃ (H : ℕ)
      (θstar : Fin N →
        EuclideanSpace ℝ (Fin (LbDNN.singleHiddenNet 6 H 3 Real.sigmoid).paramCount)),
      ∀ i : Fin N, ∀ κ : EuclideanSpace ℝ (Fin 6), ‖κ‖ ≤ Υ →
        ‖(LbDNN.singleHiddenNet 6 H 3 Real.sigmoid).reparamEval rfl rfl κ (θstar i) -
            (f0 κ - f i κ)‖ < εBar := by
  have hex : ∀ i : Fin N,
      ∃ (Hi : ℕ)
        (θi : EuclideanSpace ℝ (LbDNNParamIdx (LbDNN.singleHiddenNet 6 Hi 3 Real.sigmoid))),
        ∀ κ : EuclideanSpace ℝ (Fin 6), ‖κ‖ ≤ Υ →
          let out : EuclideanSpace ℝ (Fin 3) :=
            (LbDNN.singleHiddenNet 6 Hi 3 Real.sigmoid).eval κ θi
          ‖out - (f0 κ - f i κ)‖ < εBar :=
    fun i ↦ LbDNN.exists_lbDNN_approx_compact (fun κ ↦ f0 κ - f i κ) (hf0.sub (hf i)) hε
  choose Hi θi happrox_i using hex
  let H : ℕ := Finset.univ.sup Hi
  let net := LbDNN.singleHiddenNet 6 H 3 Real.sigmoid
  let θpad_idx : Fin N → EuclideanSpace ℝ (LbDNNParamIdx net) := fun i ↦
    WithLp.toLp 2 fun idx ↦
      match idx with
      | ⟨⟨0, _⟩, a, m⟩ =>
          if hm : (m : ℕ) < Hi i then θi i ⟨⟨0, Nat.zero_lt_two⟩, a, ⟨m, hm⟩⟩ else 0
      | ⟨⟨1, _⟩, m, r⟩ =>
          Fin.lastCases (θi i ⟨⟨1, Nat.one_lt_two⟩, Fin.last (Hi i), r⟩)
            (fun m' : Fin H ↦
              if hm : (m' : ℕ) < Hi i then
                θi i ⟨⟨1, Nat.one_lt_two⟩, (⟨m', hm⟩ : Fin (Hi i)).castSucc, r⟩
              else 0) m
  let θstar : Fin N → EuclideanSpace ℝ (Fin net.paramCount) := fun i ↦
    net.paramEquiv.symm (θpad_idx i)
  refine ⟨H, θstar, fun i κ hκ ↦ ?_⟩
  have hH_le : Hi i ≤ H := Finset.le_sup (Finset.mem_univ i)
  have heval_eq := eval_singleHiddenNet_pad (dIn := 6) (dOut := 3) Real.sigmoid hH_le κ (θi i)
  have h1 : net.inEquiv (show net.inDim = 6 from rfl) κ = κ := by
    ext a
    simp [LbDNN.inEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]
    rfl
  have h2 : ∀ y, net.outEquiv (show net.outDim = 3 from rfl) y = y := fun y ↦ by
    ext a
    simp [LbDNN.outEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]
    rfl
  have hrep :
      (LbDNN.singleHiddenNet 6 H 3 Real.sigmoid).reparamEval rfl rfl κ (θstar i) =
        net.eval κ (θpad_idx i) := by
    change net.outEquiv (show net.outDim = 3 from rfl)
      (net.eval (net.inEquiv (show net.inDim = 6 from rfl) κ) (net.paramEquiv (θstar i))) =
      net.eval κ (θpad_idx i)
    rw [h1, h2, net.paramEquiv.apply_symm_apply]
  rw [hrep]
  have hpad :
      (net.eval κ (θpad_idx i) : EuclideanSpace ℝ (Fin 3)) =
        (LbDNN.singleHiddenNet 6 (Hi i) 3 Real.sigmoid).eval κ (θi i) :=
    heval_eq
  rw [hpad]
  exact happrox_i i κ hκ

/-- **Output-Scaled Shared-Width Universal Approximation**: for any `outScale > 0`, the scaled
network `outScale • net.reparamEval rfl rfl` approximates `f0 - f i` within `εBar` uniformly on
`‖κ‖ ≤ Υ` for a shared hidden width `H`. -/
theorem exists_shared_singleHiddenNet_scaled_approx_compact {N : ℕ}
    (f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (hf0 : Continuous f0) (hf : ∀ i, Continuous (f i))
    {outScale Υ εBar : ℝ} (houtScale : 0 < outScale) (hε : 0 < εBar) :
    ∃ (H : ℕ)
      (θstar : Fin N →
        EuclideanSpace ℝ (Fin (LbDNN.singleHiddenNet 6 H 3 Real.sigmoid).paramCount)),
      ∀ i : Fin N, ∀ κ : EuclideanSpace ℝ (Fin 6), ‖κ‖ ≤ Υ →
        ‖outScale • (LbDNN.singleHiddenNet 6 H 3 Real.sigmoid).reparamEval rfl rfl κ (θstar i) -
            (f0 κ - f i κ)‖ < εBar := by
  obtain ⟨H, θstar, happrox⟩ := exists_shared_singleHiddenNet_approx_compact
    (fun κ ↦ outScale⁻¹ • f0 κ) (fun i κ ↦ outScale⁻¹ • f i κ)
    (hf0.const_smul outScale⁻¹) (fun i ↦ (hf i).const_smul outScale⁻¹)
    (div_pos hε houtScale)
  refine ⟨H, θstar, fun i κ hκ ↦ ?_⟩
  have hsc := happrox i κ hκ
  have heq :
      outScale • (LbDNN.singleHiddenNet 6 H 3 Real.sigmoid).reparamEval rfl rfl κ (θstar i) -
          (f0 κ - f i κ) =
        outScale •
          ((LbDNN.singleHiddenNet 6 H 3 Real.sigmoid).reparamEval rfl rfl κ (θstar i) -
            (outScale⁻¹ • f0 κ - outScale⁻¹ • f i κ)) := by
    simp [smul_sub, smul_smul, mul_inv_cancel₀ houtScale.ne']
  rw [heq, norm_smul, Real.norm_of_nonneg houtScale.le]
  exact (mul_lt_mul_of_pos_left hsc houtScale).trans_eq (mul_div_cancel₀ εBar houtScale.ne')

end SharedUAT

/-! ### 3. Compact Lipschitz, Jacobian, and Hessian Bounds (`main.tex` lines 613 & 828–841) -/

section CompactBounds

private lemma exists_nonneg_bound_on_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {g : X → ℝ} (hg : ContinuousOn g K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, g x ≤ B := by
  have hbdd : BddAbove (g '' K) := hK.bddAbove_image hg
  exact ⟨max 0 (sSup (g '' K)), le_max_left _ _,
    fun x hx ↦ (le_csSup hbdd (Set.mem_image_of_mem g hx)).trans (le_max_right _ _)⟩

private lemma norm_stack3_le_sum {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ‖stack3 x‖ ≤ ∑ i : Fin N, ‖x i‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [norm_sq_stack3]
  change ∑ i ∈ (Finset.univ : Finset (Fin N)), ‖x i‖ ^ 2 ≤
    (∑ i ∈ (Finset.univ : Finset (Fin N)), ‖x i‖) ^ 2
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs_nn : 0 ≤ ∑ i ∈ s, ‖x i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have ha_nn : 0 ≤ ‖x a‖ := norm_nonneg _
    nlinarith

/-- **Existence of Compact Domain Bounds (`main.tex` lines 613 & 828–841)**:
whenever `f0` and each `f i` are `C^1` and the Lb-DNN activation `net.act` is `C^2`, there exist
nonnegative constants `LNN, DConst, PhiBar, LPhi, M` realizing:
- `LipschitzOnWith LNN f0 (closedBall 0 R)` and `∀ i, LipschitzOnWith LNN (f i) (closedBall 0 R)`,
- `‖stack3 fun i ↦ f0 (κ i) - f i (κ i)‖ ≤ DConst` whenever `∀ i, ‖κ i‖ ≤ Υ`, and
- uniform compact value (`PhiBar`), Jacobian (`LPhi`), and second-derivative (`M`) bounds for
  `net.reparamEval hin hout` on `closedBall 0 Υ × closedBall 0 Rθ`. -/
theorem exists_lbDNN_compact_bounds {N : ℕ}
    (f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (hf0 : ContDiff ℝ 1 f0) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (net : LbDNN) (hin : net.inDim = 6) (hout : net.outDim = 3)
    (hact : ContDiff ℝ 2 net.act)
    (R Υ Rθ : ℝ) :
    ∃ (LNN : NNReal) (DConst PhiBar LPhi M : ℝ),
      0 ≤ DConst ∧ 0 ≤ PhiBar ∧ 0 ≤ LPhi ∧ 0 ≤ M ∧
      LipschitzOnWith LNN f0 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R) ∧
      (∀ i, LipschitzOnWith LNN (f i) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R)) ∧
      (∀ κ : Fin N → EuclideanSpace ℝ (Fin 6), (∀ i, ‖κ i‖ ≤ Υ) →
        ‖stack3 fun i ↦ f0 (κ i) - f i (κ i)‖ ≤ DConst) ∧
      (∀ κ : EuclideanSpace ℝ (Fin 6), ∀ th : EuclideanSpace ℝ (Fin net.paramCount),
        ‖κ‖ ≤ Υ → ‖th‖ ≤ Rθ → ‖net.reparamEval hin hout κ th‖ ≤ PhiBar) ∧
      (∀ κ : EuclideanSpace ℝ (Fin 6), ∀ th : EuclideanSpace ℝ (Fin net.paramCount),
        ‖κ‖ ≤ Υ → ‖th‖ ≤ Rθ →
          ‖fderiv ℝ (fun θ' ↦ net.reparamEval hin hout κ θ') th‖ ≤ LPhi) ∧
      (∀ κ : EuclideanSpace ℝ (Fin 6), ∀ th : EuclideanSpace ℝ (Fin net.paramCount),
        ‖κ‖ ≤ Υ → ‖th‖ ≤ Rθ →
          ‖iteratedFDeriv ℝ 2 (fun θ' ↦ net.reparamEval hin hout κ θ') th‖ ≤ M) := by
  let KR : Set (EuclideanSpace ℝ (Fin 6)) := Metric.closedBall 0 R
  have hKR : IsCompact KR := isCompact_closedBall 0 R
  have hKR_conv : Convex ℝ KR := convex_closedBall 0 R
  obtain ⟨B0, hB0_nn, hB0⟩ := exists_nonneg_bound_on_compact hKR
    (hf0.continuous_fderiv one_ne_zero).norm.continuousOn
  have hBi_ex : ∀ i : Fin N, ∃ Bi : ℝ, 0 ≤ Bi ∧ ∀ x ∈ KR, ‖fderiv ℝ (f i) x‖ ≤ Bi :=
    fun i ↦ exists_nonneg_bound_on_compact hKR
      ((hf i).continuous_fderiv one_ne_zero).norm.continuousOn
  choose Bi hBi_nn hBi using hBi_ex
  let Lreal : ℝ := B0 + ∑ i : Fin N, Bi i
  have hLreal_nn : 0 ≤ Lreal :=
    add_nonneg hB0_nn (Finset.sum_nonneg fun i _ ↦ hBi_nn i)
  let LNN : NNReal := ⟨Lreal, hLreal_nn⟩
  have hLip0 : LipschitzOnWith LNN f0 KR := by
    refine hKR_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (hf0.differentiable one_ne_zero) x) (fun x hx ↦ ?_)
    exact_mod_cast (hB0 x hx).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hBi_nn i))
  have hLipi : ∀ i : Fin N, LipschitzOnWith LNN (f i) KR := fun i ↦ by
    refine hKR_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ ((hf i).differentiable one_ne_zero) x) (fun x hx ↦ ?_)
    have hBi_le : Bi i ≤ ∑ j : Fin N, Bi j :=
      Finset.single_le_sum (fun j _ ↦ hBi_nn j) (Finset.mem_univ i)
    exact_mod_cast (hBi i x hx).trans (hBi_le.trans (le_add_of_nonneg_left hB0_nn))
  let KΥ : Set (EuclideanSpace ℝ (Fin 6)) := Metric.closedBall 0 Υ
  have hKΥ : IsCompact KΥ := isCompact_closedBall 0 Υ
  have hDi_ex : ∀ i : Fin N, ∃ Di : ℝ, 0 ≤ Di ∧ ∀ x ∈ KΥ, ‖f0 x - f i x‖ ≤ Di :=
    fun i ↦ exists_nonneg_bound_on_compact hKΥ
      ((hf0.continuous.sub (hf i).continuous).norm.continuousOn)
  choose Di hDi_nn hDi using hDi_ex
  let DConst : ℝ := ∑ i : Fin N, Di i
  have hD_nn : 0 ≤ DConst := Finset.sum_nonneg fun i _ ↦ hDi_nn i
  have hD_bd : ∀ κ : Fin N → EuclideanSpace ℝ (Fin 6), (∀ i, ‖κ i‖ ≤ Υ) →
      ‖stack3 fun i ↦ f0 (κ i) - f i (κ i)‖ ≤ DConst := by
    intro κ hκ
    refine (norm_stack3_le_sum _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine hDi i (κ i) ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hκ i
  let KRθ : Set (EuclideanSpace ℝ (Fin net.paramCount)) := Metric.closedBall 0 Rθ
  let Kprod := KΥ ×ˢ KRθ
  have hKprod : IsCompact Kprod := hKΥ.prod (isCompact_closedBall 0 Rθ)
  let evalPair : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin net.paramCount) →
      EuclideanSpace ℝ (Fin 3) := fun z ↦ net.reparamEval hin hout z.1 z.2
  have hEval : ContDiff ℝ 2 evalPair := net.contDiff_reparamEval hin hout hact
  obtain ⟨PhiBar, hPhi_nn, hPhi⟩ := exists_nonneg_bound_on_compact hKprod
    hEval.continuous.norm.continuousOn
  have hContD1 : Continuous
      (fun z : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin net.paramCount) ↦
        ‖fderiv ℝ (fun θ' ↦ net.reparamEval hin hout z.1 θ') z.2‖) := by
    have hc1 :=
      (_root_.ContDiff.continuous_iteratedFDeriv_prod_right hEval 1 (by norm_num)).norm
    refine hc1.congr fun z ↦ ?_
    exact norm_iteratedFDeriv_one (𝕜 := ℝ) (fun θ' ↦ net.reparamEval hin hout z.1 θ')
  obtain ⟨LPhi, hLPhi_nn, hLPhi⟩ := exists_nonneg_bound_on_compact hKprod hContD1.continuousOn
  have hContD2 : Continuous
      (fun z : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin net.paramCount) ↦
        ‖iteratedFDeriv ℝ 2 (fun θ' ↦ net.reparamEval hin hout z.1 θ') z.2‖) :=
    (_root_.ContDiff.continuous_iteratedFDeriv_prod_right hEval 2 (by norm_num)).norm
  obtain ⟨M, hM_nn, hM⟩ := exists_nonneg_bound_on_compact hKprod hContD2.continuousOn
  refine ⟨LNN, DConst, PhiBar, LPhi, M, hD_nn, hPhi_nn, hLPhi_nn, hM_nn,
    hLip0, hLipi, hD_bd, ?_, ?_, ?_⟩
  · intro κ th hκ hth
    have hmem : (κ, th) ∈ Kprod := by
      refine Set.mem_prod.mpr ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; exact hκ
      · rw [Metric.mem_closedBall, dist_zero_right]; exact hth
    exact hPhi (κ, th) hmem
  · intro κ th hκ hth
    have hmem : (κ, th) ∈ Kprod := by
      refine Set.mem_prod.mpr ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; exact hκ
      · rw [Metric.mem_closedBall, dist_zero_right]; exact hth
    exact hLPhi (κ, th) hmem
  · intro κ th hκ hth
    have hmem : (κ, th) ∈ Kprod := by
      refine Set.mem_prod.mpr ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; exact hκ
      · rw [Metric.mem_closedBall, dist_zero_right]; exact hth
    exact hM (κ, th) hmem

end CompactBounds

/-! ### 4. End-to-End Closed-Loop Theorem on `LbDNN` and Integral $\rho$-Filter -/

section EndToEndLbDNN

private lemma continuous_relPosError {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (b : Fin N → ℝ) {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    {q0 : ℝ → EuclideanSpace ℝ (Fin 3)} (hq0 : Continuous q0)
    {q : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)} (hq : ∀ j, Continuous (q j)) (i : Fin N) :
    Continuous (fun s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i) := by
  have heq : (fun s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i) =
      fun s ↦ (∑ j ∈ G.neighborFinset i, (q j s - q i s)) +
        b i • ((C i)ᵀ.toEuclideanLin.toContinuousLinearMap
          ((C i).toEuclideanLin.toContinuousLinearMap (q0 s - q i s))) := rfl
  rw [heq]
  have hsum : Continuous (fun s ↦ ∑ j ∈ G.neighborFinset i, (q j s - q i s)) := by
    induction (G.neighborFinset i) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact ((hq j).sub (hq i)).add ih
  exact hsum.add
    (((C i)ᵀ.toEuclideanLin.toContinuousLinearMap.continuous.comp
      ((C i).toEuclideanLin.toContinuousLinearMap.continuous.comp
        (hq0.sub (hq i)))).const_smul (b i))

/-- **End-to-End Theorem 1 and Uniform Signal Boundedness on `LbDNN` and Integral $\rho$-Filter**:
combines `LbDNN.reparamEval`, exact backpropagation Jacobian `fderiv ℝ`, quadratic Taylor remainder
`LbDNN.taylorRem` (`LbDNN.eval_eq_taylor`, `LbDNN.norm_taylorRem_le`), the integral
$\rho$-filter (`rhoFilterIntegralRHS`, `rhoFilter_hasDerivAt_of_integralEq`), Krstic projection
invariance (`norm_le_of_hasDerivWithinAt_krsticProj`, `norm_krsticProj_le`), Theorem 1
(`closedLoop_exponential_uub_stability`), and uniform signal boundedness
(`closedLoop_all_signals_bounded`) under standard Lean axioms. -/
theorem closedLoop_lbDNN_exponential_uub_stability {N : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.Connected)
    {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    {m : Fin N → ℕ} (C : ∀ i, Matrix (Fin (m i)) (Fin 3) ℝ)
    (htrack : IsTrackable b C)
    (net : LbDNN) [NeZero net.outDim] (hin : net.inDim = 6) (hout : net.outDim = 3)
    (hact : ContDiff ℝ 2 net.act)
    {outScale : ℝ} (houtScale : 0 < outScale)
    {Γ : Fin N → Matrix (Fin net.paramCount) (Fin net.paramCount) ℝ}
    (hΓ : ∀ i, (Γ i).PosDef)
    {lamInvMin lamInvMax lamΓMin lamΓMax : ℝ}
    (hlamInvMin : 0 < lamInvMin) (hlamΓMin : 0 < lamΓMin)
    (hlow_Γ : ∀ i, lamInvMin ≤
      ((hΓ i).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)⁻¹)
    (hhigh_Γ : ∀ i,
      ((hΓ i).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin net.paramCount) - 1,
          Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ ≤ lamInvMax)
    (hΓ_low : ∀ i, lamΓMin ≤ (hΓ i).isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin net.paramCount) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hΓ_high : ∀ i, (hΓ i).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ lamΓMax)
    (f0 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (f : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3))
    (g : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (gInv : Fin N → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (hg_inv : ∀ i qv, g i qv * gInv i qv = 1)
    (ω : ℝ → EuclideanSpace ℝ (Fin 3))
    (θstar : Fin N → EuclideanSpace ℝ (Fin net.paramCount))
    {q0Bar q0DotBar ωBar θbar εbar M LPhi PhiBar DConst gBar gInvBar eps
      k1 k2 k3 k4 k5 k6 χ t0 : ℝ}
    {LNN : NNReal}
    (hf0 : LipschitzOnWith LNN f0
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6))
        (max (upsilonRadius (maxEigInteraction G b C) k1 k3 χ)
          (q0Bar + q0DotBar + (k1 + 2) * χ))))
    (hf : ∀ i, LipschitzOnWith LNN (f i)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6))
        (max (upsilonRadius (maxEigInteraction G b C) k1 k3 χ)
          (q0Bar + q0DotBar + (k1 + 2) * χ))))
    (hθbar : 0 < θbar) (hM : 0 ≤ M) (hLPhi : 0 ≤ LPhi) (hgBar : 0 ≤ gBar)
    (heps : 0 < eps) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 ≤ k3) (hk4 : 0 < k4) (hk6 : 0 ≤ k6)
    (hθstar : IdealWeightsBounded θbar θstar)
    {q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3)}
    {q qdot ηhat ζhat ρ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3)}
    {θhat : Fin N → ℝ → EuclideanSpace ℝ (Fin net.paramCount)}
    (hq0_cont : Continuous q0) (hq_cont : ∀ i, Continuous (q i))
    (hηhat_cont : ∀ i, Continuous (ηhat i)) (hρ_cont : ∀ i, Continuous (ρ i))
    (htarg_bd : TargetBounded q0Bar q0DotBar q0 q0dot t0)
    (hdist_bd : DisturbanceBounded ωBar ω t0)
    (hθhat_init : ∀ i, ‖θhat i t0‖ ≤ Real.sqrt (1 + eps) * θbar)
    (hε_bd : ∀ i κ,
      ‖κ‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ →
        ‖(f0 κ - f i κ) - outScale • net.reparamEval hin hout κ (θstar i)‖ ≤ εbar)
    (hPhi_bd : ∀ κ th,
      ‖κ‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ →
        ‖th‖ ≤ Real.sqrt (1 + eps) * θbar →
          ‖outScale • net.reparamEval hin hout κ th‖ ≤ PhiBar)
    (hDΦ_bd : ∀ κ th,
      ‖κ‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ →
        ‖th‖ ≤ Real.sqrt (1 + eps) * θbar →
          ‖fderiv ℝ (fun θ' ↦ outScale • net.reparamEval hin hout κ θ') th‖ ≤ LPhi)
    (hM_bd : ∀ κ th,
      ‖κ‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ →
        ‖th‖ ≤ Real.sqrt (1 + eps) * θbar →
          outScale * ‖iteratedFDeriv ℝ 2 (fun θ' ↦ net.reparamEval hin hout κ θ') th‖ ≤ M)
    (hh_bd : ∀ κ : Fin N → EuclideanSpace ℝ (Fin 6),
      (∀ i, ‖κ i‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ) →
        ‖stack3 fun i ↦ f0 (κ i) - f i (κ i)‖ ≤ DConst)
    (hg_bd : ∀ i qv, ‖qv‖ ≤ q0Bar + χ →
      ‖(g i qv).toEuclideanLin.toContinuousLinearMap‖ ≤ gBar)
    (hgInv_bd : ∀ i qv, ‖qv‖ ≤ q0Bar + χ →
      ‖(gInv i qv).toEuclideanLin.toContinuousLinearMap‖ ≤ gInvBar)
    (htarg : ∀ t ≥ t0, TargetDynamics f0 q0 q0dot t)
    (hserv : ∀ i, ∀ t ≥ t0, ServicerDynamics (f i) (g i) ω (q i) (qdot i)
      (fun s ↦
        let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
        let ηtildes := ηs - ηhat i s
        let κs := pack6 ηs (ζhat i s)
        distributedController (gInv i (q i s))
          (outScale • net.reparamEval hin hout κs (θhat i s)) k1 k2 k3
          ηs (ζhat i s) ηtildes (ρ i s)) t)
    (hobs : ∀ t ≥ t0, DistributedObserver G b C g k3 k4 k5 q
      (fun i s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i) ηhat ζhat ρ
      (fun i s ↦
        let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
        let ηtildes := ηs - ηhat i s
        let κs := pack6 ηs (ζhat i s)
        distributedController (gInv i (q i s))
          (outScale • net.reparamEval hin hout κs (θhat i s)) k1 k2 k3
          ηs (ζhat i s) ηtildes (ρ i s)) t)
    (hρ_int : ∀ i s,
      ρ i s = rhoFilterIntegralRHS k3 k4 k5
        (fun u ↦ relPosError G b C (q0 u) (fun j ↦ q j u) i - ηhat i u) (ρ i) t0 s)
    (hθhat : ∀ i, ∀ t ≥ t0,
      let ηs := relPosError G b C (q0 t) (fun j ↦ q j t) i
      let κs := pack6 ηs (ζhat i t)
      let τi :=
        (fderiv ℝ (fun θ' ↦ outScale • net.reparamEval hin hout κs θ') (θhat i t)).adjoint
            (ζhat i t + k1 • ηs) -
          k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
      HasDerivAt (θhat i) (krsticProj (Γ i) θbar eps τi (θhat i t)) t) :
    let L : ℝ := (LNN : ℝ)
    let p : ℕ := net.paramCount
    let lamHMin := minEigInteraction G b C
    let lamHBar := maxEigInteraction G b C
    let lamJMin := minEigParamInteraction G p
    let lamJMax := maxEigParamInteraction G p
    let lam1 := (1 / 2 : ℝ) * min 1 lamInvMin
    let lam2 := (1 / 2 : ℝ) * max 1 lamInvMax
    let α1 := alpha1Rate k1 L N lamHBar LPhi
    let α2 := alpha2Rate k1 k2 k3 L N lamHMin lamHBar LPhi
    let α3 := alpha3Rate k3 L N lamHBar LPhi
    let α4 := alpha4Rate k1 k2 k3 k4 L N lamHBar LPhi
    let α5 := alpha5Rate k5 L N lamHBar LPhi
    let α6 := alpha6Rate k1 k3 k6 lamHBar lamJMin LPhi
    let lam3 := minDecayRate α1 α2 α3 α4 α5 α6
    let deltaBar := (N : ℝ) * ((M / 2) * (1 + Real.sqrt (1 + eps)) ^ 2 * θbar ^ 2 + εbar)
    let δ := uubDisturbanceBound k2 k4 k6 L N q0Bar q0DotBar ωBar θbar deltaBar DConst
      lamHMin lamHBar lamJMax
    let uBar := gInvBar * (PhiBar + k2 * (((2 * k1 + 1) * lamHBar + 2 * k3 + 3) * χ))
    let θdotBar := (1 + lamΓMax / lamΓMin) * lamΓMax *
      (LPhi * (((2 * k1 + 1) * lamHBar + k3 + 2) * χ) +
        k6 * (1 + 2 * (N : ℝ)) * (Real.sqrt (1 + eps) * θbar))
    let z := closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat
    0 < lam3 →
    FeasibleDomainBound lam1 lam2 lam3 δ χ →
    z t0 ∈ stabilizingSet lam1 lam2 lam3 δ χ →
    (∀ t ≥ t0, z t ∈ localDomain χ) ∧
    (∀ t ≥ t0, ∀ i : Fin N,
      pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) (upsilonRadius lamHBar k1 k3 χ)) ∧
    (∀ t ≥ t0,
      lyapunovV Γ (z t) ≤ lyapunovV Γ (z t0) * Real.exp (-(lam3 / lam2) * (t - t0)) +
        ((lam2 * δ) / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))) ∧
    (∀ t ≥ t0,
      (z t).norm ≤ Real.sqrt (lam2 / lam1) *
        Real.sqrt ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
          (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0))))) ∧
    Tendsto
      (fun t ↦ Real.sqrt (lam2 / lam1) *
        Real.sqrt ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
          (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))))
      atTop (𝓝 (Real.sqrt ((lam2 / lam1) * (δ / lam3)))) ∧
    (∀ t ≥ t0, ∀ i : Fin N,
      let η := fun j s ↦ relPosError G b C (q0 s) (fun l ↦ q l s) j
      let u := fun j s ↦ distributedController (gInv j (q j s))
        (outScale • net.reparamEval hin hout (pack6 (η j s) (ζhat j s)) (θhat j s))
        k1 k2 k3 (η j s) (ζhat j s) (η j s - ηhat j s) (ρ j s)
      let τ :=
        (fderiv ℝ (fun θ' ↦ outScale • net.reparamEval hin hout
            (pack6 (η i t) (ζhat i t)) θ') (θhat i t)).adjoint
          (ζhat i t + k1 • η i t) -
        k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
      ‖η i t‖ ≤ lamHBar * χ ∧
      ‖ζhat i t‖ ≤ (lamHBar * (k1 + 1) + k3 + 2) * χ ∧
      ‖ηhat i t‖ ≤ (lamHBar + 1) * χ ∧
      ‖ρ i t‖ ≤ χ ∧
      ‖q i t‖ ≤ q0Bar + χ ∧
      ‖qdot i t‖ ≤ q0DotBar + (k1 + 1) * χ ∧
      ‖θhat i t‖ ≤ Real.sqrt (1 + eps) * θbar ∧
      ‖u i t‖ ≤ uBar ∧
      ‖(∑ j ∈ G.neighborFinset i,
          ((g j (q j t)).toEuclideanLin (u j t) - (g i (q i t)).toEuclideanLin (u i t))) -
        b i • (((C i)ᵀ * C i).toEuclideanLin ((g i (q i t)).toEuclideanLin (u i t))) -
        (k3 ^ 2 - 2) • (η i t - ηhat i t) - (2 * k3 + k4 + k5) • ρ i t‖ ≤
        (2 * (N : ℝ) + lamHBar) * gBar * uBar + (|k3 ^ 2 - 2| + |2 * k3 + k4 + k5|) * χ ∧
      ‖krsticProj (Γ i) θbar eps τ (θhat i t)‖ ≤ θdotBar) := by
  dsimp only
  intro hlam3_pos hfeas hz0
  let Φ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin net.paramCount) →
      EuclideanSpace ℝ (Fin 3) := fun _ κ th ↦ outScale • net.reparamEval hin hout κ th
  let DΦ : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin net.paramCount) →
      (EuclideanSpace ℝ (Fin net.paramCount) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun _ κ th ↦ fderiv ℝ (fun θ' ↦ outScale • net.reparamEval hin hout κ θ') th
  let ε : Fin N → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3) :=
    fun i κ ↦ (f0 κ - f i κ) - outScale • net.reparamEval hin hout κ (θstar i)
  let R1 : Fin N → EuclideanSpace ℝ (Fin net.paramCount) → EuclideanSpace ℝ (Fin 6) →
      EuclideanSpace ℝ (Fin 3) := fun i θtilde κ ↦
    outScale • net.outEquiv hout
      (net.taylorRem (net.inEquiv hin κ) (net.paramEquiv (θstar i))
        (net.paramEquiv (θstar i - θtilde)))
  have hact_diff : Differentiable ℝ net.act := (hact.differentiable (by norm_num))
  have happrox : ∀ i κ θhat,
      f0 κ - f i κ =
        Φ i κ θhat + DΦ i κ θhat (θstar i - θhat) + R1 i (θstar i - θhat) κ + ε i κ := by
    intro i κ θhat
    have hdiff := (net.hasFDerivAt_reparamEval_weight hin hout hact_diff κ θhat).1
    have hfd_smul :
        fderiv ℝ (fun θ' ↦ outScale • net.reparamEval hin hout κ θ') θhat =
          outScale • fderiv ℝ (fun θ' ↦ net.reparamEval hin hout κ θ') θhat :=
      (hdiff.hasFDerivAt.const_smul outScale).fderiv
    have htay := congrArg (fun v ↦ outScale • v)
      (net.reparamEval_eq_taylor hin hout hact_diff κ (θstar i) θhat)
    simp only [smul_add] at htay
    dsimp only [Φ, DΦ, R1, ε]
    rw [hfd_smul, FunLike.coe_smul, Pi.smul_apply, sub_sub_cancel, ← htay]
    abel
  have hsqrt_ge_one : 1 ≤ Real.sqrt (1 + eps) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + eps) := Real.sqrt_le_sqrt (by linarith)
  have hθstar_ball : ∀ i : Fin N, ‖θstar i‖ ≤ Real.sqrt (1 + eps) * θbar := fun i ↦
    (hθstar.2 i).trans (le_mul_of_one_le_left hθbar.le hsqrt_ge_one)
  have hR1_bd : ∀ i κ θtilde,
      ‖κ‖ ≤ upsilonRadius (maxEigInteraction G b C) k1 k3 χ →
        ‖θstar i - θtilde‖ ≤ Real.sqrt (1 + eps) * θbar →
          ‖R1 i θtilde κ‖ ≤ (M / 2) * ‖θtilde‖ ^ 2 := by
    intro i κ θtilde hκ hθt
    have hM' : ∀ θ : EuclideanSpace ℝ (Fin net.paramCount),
        ‖θ‖ ≤ Real.sqrt (1 + eps) * θbar →
          ‖iteratedFDeriv ℝ 2 (fun θ' ↦ net.reparamEval hin hout κ θ') θ‖ ≤ M / outScale :=
      fun θ hθ ↦ (le_div_iff₀' houtScale).mpr (hM_bd κ θ hκ hθ)
    have hle := net.norm_taylorRem_reparam_le hin hout hact κ (hθstar_ball i) hθt hM'
    have hsub : θstar i - (θstar i - θtilde) = θtilde := sub_sub_cancel (θstar i) θtilde
    rw [hsub] at hle
    dsimp only [R1]
    rw [norm_smul, Real.norm_of_nonneg houtScale.le]
    calc outScale *
          ‖net.outEquiv hout
            (net.taylorRem (net.inEquiv hin κ) (net.paramEquiv (θstar i))
              (net.paramEquiv (θstar i - θtilde)))‖
        ≤ outScale * (((M / outScale) / 2) * ‖θtilde‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle houtScale.le
      _ = (M / 2) * ‖θtilde‖ ^ 2 := by field_simp [houtScale.ne']
  have hρ : ∀ i, ∀ t ≥ t0,
      let ηs := fun j s ↦ relPosError G b C (q0 s) (fun l ↦ q l s) j
      let ηdots := fun j s ↦ relPosError G b C (q0dot s) (fun l ↦ qdot l s) j
      let ηtildes := fun j s ↦ ηs j s - ηhat j s
      let rtildes := fun j s ↦ (ηdots j s - ζhat j s) + k3 • ηtildes j s + ρ j s
      HasDerivAt (ρ i) (ηtildes i t - (k3 + k4) • rtildes i t - k5 • ρ i t) t := by
    intro i t ht
    have hη_cont : Continuous (fun s ↦
        relPosError G b C (q0 s) (fun j ↦ q j s) i - ηhat i s) :=
      (continuous_relPosError G b C hq0_cont hq_cont i).sub (hηhat_cont i)
    have hη_deriv : HasDerivAt
        (fun s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i - ηhat i s)
        (relPosError G b C (q0dot t) (fun j ↦ qdot j t) i - ζhat i t) t :=
      (hasDerivAt_relPosError G b C (htarg t ht).1 (fun j ↦ (hserv j t ht).1) i).sub
        (hobs t ht i).1
    exact rhoFilter_hasDerivAt_of_integralEq hη_cont (hρ_cont i) hη_deriv (hρ_int i)
  have hmain := closedLoop_exponential_uub_stability G hG hb C htrack hΓ hlamInvMin hlow_Γ
    hhigh_Γ f0 f g gInv hg_inv ω Φ DΦ θstar ε R1 happrox hf0 hf hθbar hM hLPhi heps hk1 hk2
    hk3 hk4 hk6 hθstar htarg_bd hdist_bd hθhat_init hR1_bd hε_bd
    (fun _ κ th hκ hth ↦ hDΦ_bd κ th hκ hth) hh_bd htarg hserv hobs hρ hθhat hlam3_pos hfeas hz0
  have hsig := closedLoop_all_signals_bounded G hb C hΓ g gInv Φ DΦ θstar
    (k4 := k4) (k5 := k5) hk1.le hk2 hk3 hk6 hgBar hθbar
    heps hLPhi hlamΓMin hΓ_low hΓ_high htarg_bd hθhat_init hθhat hg_bd hgInv_bd
    (fun _ κ th hκ hth ↦ hPhi_bd κ th hκ hth) (fun _ κ th hκ hth ↦ hDΦ_bd κ th hκ hth) hmain.1
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2, hsig⟩

end EndToEndLbDNN

end Papers.arxiv_2501_04160
