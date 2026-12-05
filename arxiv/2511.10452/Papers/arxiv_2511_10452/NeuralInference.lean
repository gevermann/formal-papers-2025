module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Learning parameter-dependent shear viscosity from data, with application to sea and land
   ice", arXiv:2511.10452, https://arxiv.org/abs/2511.10452. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.PiecewiseLinear
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Neural-Network Effective Shear Viscosity, Loss Functionals, and Adjoint FEM Gradients

This module formalizes under standard Lean axioms the neural-network parameterization of the
parameter-dependent effective shear viscosity, the stress and velocity training loss functionals
with sparsity and monotonicity penalties, the continuum evaluation error metrics, and the
adjoint-state gradient formula discretized with continuous piecewise-linear (`P₁`) finite
elements on a 50-cell uniform mesh from Gonzalo G. de Diego and Georg Stadler (*Learning
parameter-dependent shear viscosity from data, with application to sea and land ice*,
`arXiv:2511.10452`).

## Main declarations

- **Shifted ELU output activation and `tanh` asymptotics**:
  `eluPlusOne`, `eluPlusOne_pos`, `eluPlusOne_nonneg`, `strictMono_eluPlusOne`,
  `hasDerivAt_eluPlusOne`, `deriv_eluPlusOne`, `contDiff_one_eluPlusOne`,
  `not_contDiff_two_eluPlusOne`, `abs_tanh_lt_one`, `tendsto_tanh_atTop`, `tendsto_tanh_atBot`,
  `exists_bound_annChain_cons_tanh`.
- **Effective shear viscosity neural network**:
  `ShearViscosityNetwork`, `ShearViscosityNetwork.xi`, `ShearViscosityNetwork.chi`,
  `ShearViscosityNetwork.eval`, `ShearViscosityNetwork.contDiff_xi`,
  `ShearViscosityNetwork.chi_pos`, `ShearViscosityNetwork.contDiff_chi`,
  `ShearViscosityNetwork.eval_pos`, `ShearViscosityNetwork.contDiffOn_eval_Ioi`,
  `ShearViscosityNetwork.contDiffOn_eval_uncurry`,
  `ShearViscosityNetwork.exists_bounds_eval_of_cons`,
  `ShearViscosityNetwork.tendsto_eval_atTop_of_cons`,
  `ShearViscosityNetwork.tendsto_eval_atTop_of_nonzero_weights`, `affineLayerL1Norm`,
  `annChainL1Norm`, `ShearViscosityNetwork.l1Norm`, `exampleShearViscosityNetwork`.
- **Training loss functionals and continuum error metrics**:
  `shearStressPred`, `stressMisfitLoss`, `stressMisfitLoss_nonneg`, `stressMisfitLoss_eq_zero_iff`,
  `velocityMisfitLoss`, `velocityMisfitLoss_nonneg`, `velocityMisfitLoss_eq_zero_iff`,
  `monotonicityPenalty`, `monotonicityPenalty_nonneg`, `monotonicityPenalty_eq_zero_of_nonneg`,
  `monotonicityPenalty_const_eq_zero`, `monotonicityPenalty_eq_zero_iff`, `penalizedLoss`,
  `penalizedStressLoss`, `penalizedStressLoss_eq_zero_iff`, `penalizedVelocityLoss`,
  `penalizedVelocityLoss_eq_zero_iff`, `stressEvalError`, `velocityEvalError`.
- **Adjoint gradient method and 50-cell `P₁` FEM discretization**:
  `hasFDerivAt_pdeConstrainedFunctional`, `hasFDerivAt_pdeConstrainedFunctional_of_adjoint`,
  `hasFDerivAt_multiExperimentObjective`, `p1MeshCells`, `p1VelocityStep`, `p1VelocityNode`,
  `p1VelocityHat`, `p1VelocitySpace`, `p1VelocityReconstruct`, `p1VelocityEvalCLM`,
  `p1VelocityReconstruct_apply_node`, `finrank_p1VelocitySpace`,
  `hasFDerivAt_p1VelocityMisfit`, `hasFDerivAt_p1DiscreteVelocityLoss`.

## Source correspondence

From `main.tex` (`arXiv:2511.10452`):

- **Subsection 2.3** (`\label{subsec:shear_visc_as_NN}`, eq. (397) and line 400):
  `eluPlusOne`, `ShearViscosityNetwork`, `ShearViscosityNetwork.xi`, `ShearViscosityNetwork.chi`,
  `ShearViscosityNetwork.eval`, positivity, `C¹` / `C^∞` regularity, and large-strain-rate
  asymptotic saturation via `Real.tanh`.
- **Subsection 2.4** (`\label{subsec:optimizing_the_NN}`, eqs. (415), (429), (437), (445), (451)):
  `shearStressPred`, `stressMisfitLoss`, `velocityMisfitLoss`, `affineLayerL1Norm`,
  `annChainL1Norm`, `ShearViscosityNetwork.l1Norm`, `monotonicityPenalty`, `penalizedLoss`,
  `penalizedStressLoss`, `penalizedVelocityLoss`.
- **Subsection 2.5** (`\label{subsec:comp_setup}`, lines 458–465):
  `hasFDerivAt_pdeConstrainedFunctional`, `hasFDerivAt_multiExperimentObjective`, and the
  50-cell uniform `P₁` finite-element space `p1VelocitySpace` and nodal evaluation
  `p1VelocityReconstruct` built on `FiniteElement.p1Node`, `FiniteElement.p1HatFun`,
  `FiniteElement.p1InterpCLM`, and `FiniteElement.p1L2Submodule`.
- **Section 3.1** (eqs. (534)–(540)):
  `stressEvalError` and `velocityEvalError`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_10452

/-! ### 1. Shifted ELU Activation and Hyperbolic Tangent Asymptotics -/

section ShiftedELU

/-- Shifted exponential linear unit (ELU + 1) output activation `x ↦ x + 1` for `x ≥ 0` and
`x ↦ exp x` for `x < 0`. -/
def eluPlusOne (x : ℝ) : ℝ :=
  if 0 ≤ x then x + 1 else Real.exp x

/-- Definitional expansion of `eluPlusOne`. -/
theorem eluPlusOne_def (x : ℝ) :
    eluPlusOne x = if 0 ≤ x then x + 1 else Real.exp x := rfl

@[simp, grind =]
theorem eluPlusOne_of_nonneg {x : ℝ} (hx : 0 ≤ x) : eluPlusOne x = x + 1 :=
  ite_eq_left hx

@[simp, grind =]
theorem eluPlusOne_of_neg {x : ℝ} (hx : x < 0) : eluPlusOne x = Real.exp x :=
  ite_eq_right (not_le.mpr hx)

@[grind =]
theorem eluPlusOne_zero : eluPlusOne 0 = 1 := by
  simp

/-- `eluPlusOne` is strictly positive everywhere on `ℝ`. -/
theorem eluPlusOne_pos (x : ℝ) : 0 < eluPlusOne x := by
  rw [eluPlusOne_def]
  split_ifs with hx
  · linarith
  · exact Real.exp_pos x

/-- `eluPlusOne` is nonnegative everywhere on `ℝ`. -/
theorem eluPlusOne_nonneg (x : ℝ) : 0 ≤ eluPlusOne x :=
  (eluPlusOne_pos x).le

/-- `eluPlusOne` is strictly monotonically increasing on `ℝ`. -/
theorem strictMono_eluPlusOne : StrictMono eluPlusOne := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · have hy : 0 ≤ y := hx.trans hxy.le
    rw [eluPlusOne_of_nonneg hx, eluPlusOne_of_nonneg hy]
    linarith
  · rw [eluPlusOne_of_neg hx]
    rcases le_or_gt 0 y with hy | hy
    · rw [eluPlusOne_of_nonneg hy]
      have hexp : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
      linarith
    · rw [eluPlusOne_of_neg hy]
      exact Real.exp_lt_exp.mpr hxy

/-- Derivative of `eluPlusOne`: `1` on `[0, ∞)` and `Real.exp x` on `(-∞, 0]`, matching `1` at
`0`. -/
theorem hasDerivAt_eluPlusOne (x : ℝ) :
    HasDerivAt eluPlusOne (if 0 ≤ x then 1 else Real.exp x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_right (not_le.mpr hx)]
    have heq : eluPlusOne =ᶠ[𝓝 x] Real.exp := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      exact eluPlusOne_of_neg ht
    exact (Real.hasDerivAt_exp x).congr_of_eventuallyEq heq
  · rw [ite_eq_left le_rfl]
    have hLeft : HasDerivWithinAt eluPlusOne 1 (Iic 0) 0 := by
      have hexp : HasDerivWithinAt Real.exp 1 (Iic 0) 0 := by
        simpa using (Real.hasDerivAt_exp 0).hasDerivWithinAt
      refine hexp.congr (fun t ht ↦ ?_) (by simp)
      rcases lt_or_eq_of_le (mem_Iic.mp ht) with hlt | rfl
      · exact eluPlusOne_of_neg hlt
      · simp
    have hRight : HasDerivWithinAt eluPlusOne 1 (Ici 0) 0 := by
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ t + 1) 1 (Ici 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).add_const 1).hasDerivWithinAt
      exact hlin.congr (fun t ht ↦ eluPlusOne_of_nonneg (mem_Ici.mp ht)) (by simp)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact hLeft.union hRight
  · rw [ite_eq_left hx.le]
    have heq : eluPlusOne =ᶠ[𝓝 x] fun t : ℝ ↦ t + 1 := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact eluPlusOne_of_nonneg (le_of_lt ht)
    have hlin : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := by
      simpa using (hasDerivAt_id x).add_const 1
    exact hlin.congr_of_eventuallyEq heq

/-- `eluPlusOne` is differentiable everywhere on `ℝ`. -/
theorem differentiable_eluPlusOne : Differentiable ℝ eluPlusOne :=
  fun x ↦ (hasDerivAt_eluPlusOne x).differentiableAt

/-- `eluPlusOne` is continuous everywhere on `ℝ`. -/
theorem continuous_eluPlusOne : Continuous eluPlusOne :=
  differentiable_eluPlusOne.continuous

/-- Exact formula for `deriv eluPlusOne`. -/
theorem deriv_eluPlusOne (x : ℝ) :
    deriv eluPlusOne x = if 0 ≤ x then 1 else Real.exp x :=
  (hasDerivAt_eluPlusOne x).deriv

/-- The first derivative of `eluPlusOne` is continuous on `ℝ`. -/
theorem continuous_deriv_eluPlusOne : Continuous (deriv eluPlusOne) := by
  have hfun : deriv eluPlusOne = fun x : ℝ ↦ if x ≤ 0 then Real.exp x else 1 := by
    ext x
    rw [deriv_eluPlusOne]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [ite_eq_right (not_le.mpr hx), ite_eq_left hx.le]
    · simp
    · rw [ite_eq_left hx.le, ite_eq_right (not_le.mpr hx)]
  rw [hfun]
  refine Continuous.if (fun a ha ↦ ?_) Real.continuous_exp continuous_const
  change a ∈ frontier (Iic (0 : ℝ)) at ha
  rw [frontier_Iic, mem_singleton_iff] at ha
  subst ha
  simp

/-- `eluPlusOne` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_one_eluPlusOne : ContDiff ℝ 1 eluPlusOne :=
  contDiff_one_iff_deriv.mpr ⟨differentiable_eluPlusOne, continuous_deriv_eluPlusOne⟩

/-- Sharpness: `eluPlusOne` is not `C²` on `ℝ` because its second derivative jumps from `1` to
`0` across `0`. -/
theorem not_contDiff_two_eluPlusOne : ¬ ContDiff ℝ 2 eluPlusOne := by
  intro h2
  have h2' : ContDiff ℝ ((1 : ℕ∞) + 1 : WithTop ℕ∞) eluPlusOne := by
    norm_num
    exact h2
  have h1 : ContDiff ℝ (1 : ℕ∞) (deriv eluPlusOne) :=
    (contDiff_succ_iff_deriv.mp h2').2.2
  have hd_diff : Differentiable ℝ (deriv eluPlusOne) := h1.differentiable (by simp)
  have hd : HasDerivAt (deriv eluPlusOne) (deriv (deriv eluPlusOne) 0) 0 :=
    (hd_diff 0).hasDerivAt
  have hLeft : HasDerivWithinAt (deriv eluPlusOne) 1 (Iic 0) 0 := by
    have hexp : HasDerivWithinAt Real.exp 1 (Iic 0) 0 := by
      simpa using (Real.hasDerivAt_exp 0).hasDerivWithinAt
    refine hexp.congr (fun t ht ↦ ?_) (by simp [deriv_eluPlusOne])
    rw [deriv_eluPlusOne]
    rcases lt_or_eq_of_le (mem_Iic.mp ht) with hlt | rfl
    · rw [ite_eq_right (not_le.mpr hlt)]
    · simp
  have hRight : HasDerivWithinAt (deriv eluPlusOne) 0 (Ici 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).congr (fun t ht ↦ ?_)
      (by simp [deriv_eluPlusOne])
    rw [deriv_eluPlusOne, ite_eq_left (mem_Ici.mp ht)]
  have hd1 : deriv (deriv eluPlusOne) 0 = 1 :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hLeft
  have hd0 : deriv (deriv eluPlusOne) 0 = 0 :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hRight
  linarith

end ShiftedELU

section TanhAsymptotics

/-- Strict bound `|Real.tanh x| < 1` for every `x : ℝ`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  have hsq : |Real.sinh x| < |Real.cosh x| := sq_lt_sq.mp (by
    linarith [Real.cosh_sq_sub_sinh_sq x])
  rwa [abs_of_pos (Real.cosh_pos x)] at hsq

/-- Non-strict bound `|Real.tanh x| ≤ 1` for every `x : ℝ`. -/
theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 :=
  (abs_tanh_lt_one x).le

private lemma tanh_eq_one_sub_exp_div (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have hneg : Real.exp (-x) = Real.exp (-2 * x) * Real.exp x := by
    rw [← Real.exp_add]
    ring_nf
  rw [hneg]
  field_simp [hexp]

/-- `Real.tanh x → 1` as `x → +∞`. -/
theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hfun : Real.tanh = fun x : ℝ ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) :=
    funext tanh_eq_one_sub_exp_div
  rw [hfun]
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hlim : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hexp).div (tendsto_const_nhds.add hexp) (by norm_num)
  simpa using hlim

/-- `Real.tanh x → -1` as `x → -∞`. -/
theorem tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have hneg : Real.tanh = fun x : ℝ ↦ -Real.tanh (-x) := by
    ext x
    simp [Real.tanh_neg]
  rw [hneg]
  simpa using (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg

/-- Any `Real.tanh`-activated `ANNChain` with at least one hidden layer
(`ANNChain.cons head tail`) is globally bounded on `Fin m → ℝ`. -/
theorem exists_bound_annChain_cons_tanh {m k n : ℕ}
    (head : NeuralNetwork.AffineLayer m k) (tail : NeuralNetwork.ANNChain k n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : Fin m → ℝ) (i : Fin n),
        |(NeuralNetwork.ANNChain.cons head tail).realize Real.tanh x i| ≤ C := by
  let K : Set (Fin k → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨0, fun _ _ ↦ by norm_num⟩
  let g : (Fin k → ℝ) → ℝ := fun v ↦ ∑ i : Fin n, |tail.realize Real.tanh v i|
  have hg_cont : Continuous g := by
    have hsum : ∀ s : Finset (Fin n),
        Continuous fun v : Fin k → ℝ ↦ ∑ i ∈ s, |tail.realize Real.tanh v i| := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert i s hi ih =>
        have hi_cont : Continuous fun v : Fin k → ℝ ↦ |tail.realize Real.tanh v i| :=
          continuous_abs.comp ((continuous_apply i).comp
            (tail.continuous_realize (NeuralNetwork.contDiff_tanh (k := 1)).continuous))
        simpa [Finset.sum_insert hi] using hi_cont.fun_add ih
    exact hsum Finset.univ
  obtain ⟨v₀, _, hv₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hg_cont.continuousOn
  refine ⟨g v₀, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x i ↦ ?_⟩
  have hx_mem : NeuralNetwork.multidimAct Real.tanh (head.eval x) ∈ K := fun j _ ↦ by
    rw [NeuralNetwork.multidimAct_apply]
    exact abs_le.mp (abs_tanh_le_one _)
  have hle_sum : |tail.realize Real.tanh (NeuralNetwork.multidimAct Real.tanh (head.eval x)) i| ≤
      g (NeuralNetwork.multidimAct Real.tanh (head.eval x)) :=
    Finset.single_le_sum (f := fun j ↦
      |tail.realize Real.tanh (NeuralNetwork.multidimAct Real.tanh (head.eval x)) j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  simpa [NeuralNetwork.ANNChain.realize_cons] using hle_sum.trans (hv₀_max hx_mem)

end TanhAsymptotics

/-! ### 2. Neural-Network Effective Shear Viscosity Parameterization -/

section ViscosityNetwork

/-- Pair of feedforward `Real.tanh`-activated neural networks representing the effective shear
viscosity `ψ_θ(s, λ) = exp(ξ(λ)) * χ(log s, λ)`: `xiChain : ℝ → ℝ` models `ξ(λ)`, while
`chiChain : ℝ² → ℝ` feeds into `eluPlusOne` to form `χ(z, λ) > 0`. -/
@[ext]
structure ShearViscosityNetwork where
  /-- Feedforward network `ℝ → ℝ` parameterizing the log-amplitude `ξ(λ)`. -/
  xiChain : NeuralNetwork.ANNChain 1 1
  /-- Feedforward network `ℝ² → ℝ` feeding into `eluPlusOne` to form `χ(log s, λ)`. -/
  chiChain : NeuralNetwork.ANNChain 2 1

namespace ShearViscosityNetwork

/-- Log-scale temperature/concentration factor `ξ(λ)` of a `ShearViscosityNetwork`. -/
def xi (net : ShearViscosityNetwork) (lam : ℝ) : ℝ :=
  net.xiChain.realize Real.tanh ![lam] 0

/-- Definitional expansion of `ShearViscosityNetwork.xi`. -/
theorem xi_def (net : ShearViscosityNetwork) (lam : ℝ) :
    net.xi lam = net.xiChain.realize Real.tanh ![lam] 0 := rfl

/-- Precomposed non-negative factor `χ(z, λ) = eluPlusOne (chiChain(z, λ))`. -/
def chi (net : ShearViscosityNetwork) (z lam : ℝ) : ℝ :=
  eluPlusOne (net.chiChain.realize Real.tanh ![z, lam] 0)

/-- Definitional expansion of `ShearViscosityNetwork.chi`. -/
theorem chi_def (net : ShearViscosityNetwork) (z lam : ℝ) :
    net.chi z lam = eluPlusOne (net.chiChain.realize Real.tanh ![z, lam] 0) := rfl

/-- Neural-network effective shear viscosity `ψ_θ(s, λ) = exp(ξ(λ)) * χ(log s, λ)`.
Mathematically intended for strain-rate invariants `s > 0`; at `s = 0`, `Real.log 0 = 0` gives
a positive totalized value. -/
def eval (net : ShearViscosityNetwork) (s lam : ℝ) : ℝ :=
  Real.exp (net.xi lam) * net.chi (Real.log s) lam

/-- Definitional expansion of `ShearViscosityNetwork.eval`. -/
theorem eval_def (net : ShearViscosityNetwork) (s lam : ℝ) :
    net.eval s lam = Real.exp (net.xi lam) * net.chi (Real.log s) lam := rfl

private lemma contDiff_vecOne : ContDiff ℝ ⊤ (fun lam : ℝ ↦ (![lam] : Fin 1 → ℝ)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  exact contDiff_id

private lemma contDiff_vecTwo :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd

/-- Smoothness (`C^k` for every `k : WithTop ℕ∞`, including `⊤`) of `net.xi`. -/
theorem contDiff_xi (net : ShearViscosityNetwork) {k : WithTop ℕ∞} :
    ContDiff ℝ k net.xi := by
  have hreal : ContDiff ℝ k (net.xiChain.realize Real.tanh) :=
    net.xiChain.contDiff_realize NeuralNetwork.contDiff_tanh
  change ContDiff ℝ k fun lam : ℝ ↦ net.xiChain.realize Real.tanh ![lam] 0
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    (hreal.comp (contDiff_vecOne.of_le le_top))

/-- Strict positivity `0 < net.chi z lam` for all inputs and network parameters. -/
theorem chi_pos (net : ShearViscosityNetwork) (z lam : ℝ) : 0 < net.chi z lam :=
  eluPlusOne_pos _

/-- Nonnegativity `0 ≤ net.chi z lam` for all inputs and network parameters. -/
theorem chi_nonneg (net : ShearViscosityNetwork) (z lam : ℝ) : 0 ≤ net.chi z lam :=
  eluPlusOne_nonneg _

/-- Joint `C¹` regularity of `(z, λ) ↦ net.chi z λ` on `ℝ × ℝ`. -/
theorem contDiff_chi (net : ShearViscosityNetwork) :
    ContDiff ℝ 1 (Function.uncurry net.chi) := by
  have hreal : ContDiff ℝ 1 (net.chiChain.realize Real.tanh) :=
    net.chiChain.contDiff_realize NeuralNetwork.contDiff_tanh
  have hpre : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ net.chiChain.realize Real.tanh ![p.1, p.2] 0) :=
    (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
      (hreal.comp (contDiff_vecTwo.of_le le_top))
  exact contDiff_one_eluPlusOne.comp hpre

/-- Strict positivity `0 < net.eval s lam` for all inputs and network parameters. -/
theorem eval_pos (net : ShearViscosityNetwork) (s lam : ℝ) : 0 < net.eval s lam :=
  mul_pos (Real.exp_pos _) (net.chi_pos _ _)

/-- Nonnegativity `0 ≤ net.eval s lam` (thermodynamic dissipativity) for all inputs and
network parameters. -/
theorem eval_nonneg (net : ShearViscosityNetwork) (s lam : ℝ) : 0 ≤ net.eval s lam :=
  (net.eval_pos s lam).le

/-- Continuous differentiability (`C¹`) of `(s, λ) ↦ net.eval s λ` on `(0, ∞) × ℝ`. -/
theorem contDiffOn_eval_uncurry (net : ShearViscosityNetwork) :
    ContDiffOn ℝ 1 (Function.uncurry net.eval) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hxi : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ Real.exp (net.xi p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    ((net.contDiff_xi (k := 1)).comp contDiff_snd).exp.contDiffOn
  have hlog : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (Real.log p.1, p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    refine ContDiffOn.prodMk ?_ contDiff_snd.contDiffOn
    exact (Real.contDiffOn_log.mono fun x hx ↦ ne_of_gt hx).comp contDiff_fst.contDiffOn
      fun p hp ↦ hp.1
  have hchi : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ net.chi (Real.log p.1) p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    net.contDiff_chi.comp_contDiffOn hlog
  exact hxi.mul hchi

/-- Continuous differentiability (`C¹`) of `s ↦ net.eval s lam` on `(0, ∞)` for fixed `lam`. -/
theorem contDiffOn_eval_Ioi (net : ShearViscosityNetwork) (lam : ℝ) :
    ContDiffOn ℝ 1 (fun s : ℝ ↦ net.eval s lam) (Set.Ioi (0 : ℝ)) := by
  have hslice : ContDiffOn ℝ 1 (fun s : ℝ ↦ (s, lam)) (Set.Ioi (0 : ℝ)) :=
    contDiffOn_id.prodMk contDiffOn_const
  exact net.contDiffOn_eval_uncurry.comp hslice fun s hs ↦ ⟨hs, trivial⟩

/-- Global uniform positive lower and upper bounds on `s ↦ net.eval s lam` whenever `chiChain`
has at least one hidden layer (`ANNChain.cons head tail`). -/
theorem exists_bounds_eval_of_cons (net : ShearViscosityNetwork) {k : ℕ}
    (head : NeuralNetwork.AffineLayer 2 k) (tail : NeuralNetwork.ANNChain k 1)
    (hchi : net.chiChain = NeuralNetwork.ANNChain.cons head tail) (lam : ℝ) :
    ∃ cMin cMax : ℝ, 0 < cMin ∧ cMin ≤ cMax ∧
      ∀ s : ℝ, cMin ≤ net.eval s lam ∧ net.eval s lam ≤ cMax := by
  obtain ⟨C, _, hC⟩ := exists_bound_annChain_cons_tanh head tail
  refine ⟨Real.exp (net.xi lam) * eluPlusOne (-C),
    Real.exp (net.xi lam) * eluPlusOne C,
    mul_pos (Real.exp_pos _) (eluPlusOne_pos _), ?_, fun s ↦ ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact strictMono_eluPlusOne.monotone (by linarith)
  · have hbound := abs_le.mp (hC ![Real.log s, lam] 0)
    have hchi_eq : net.chi (Real.log s) lam =
        eluPlusOne ((NeuralNetwork.ANNChain.cons head tail).realize Real.tanh
          ![Real.log s, lam] 0) := by
      rw [chi_def, hchi]
    rw [eval_def, hchi_eq]
    refine ⟨mul_le_mul_of_nonneg_left (strictMono_eluPlusOne.monotone hbound.1)
        (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_left (strictMono_eluPlusOne.monotone hbound.2)
        (Real.exp_pos _).le⟩

/-- Asymptotic hidden-layer saturation vector as `z → +∞` for a 2-input affine layer `head`. -/
def asymptoticHiddenVec {k : ℕ} (head : NeuralNetwork.AffineLayer 2 k) (lam : ℝ) :
    Fin k → ℝ :=
  fun i ↦
    if 0 < head.weight i 0 then 1
    else if head.weight i 0 < 0 then -1
    else Real.tanh (head.weight i 1 * lam + head.bias i)

/-- Definitional expansion of `asymptoticHiddenVec`. -/
theorem asymptoticHiddenVec_def {k : ℕ} (head : NeuralNetwork.AffineLayer 2 k) (lam : ℝ) :
    asymptoticHiddenVec head lam = fun i ↦
      if 0 < head.weight i 0 then 1
      else if head.weight i 0 < 0 then -1
      else Real.tanh (head.weight i 1 * lam + head.bias i) := rfl

/-- When `chiChain` has at least one hidden layer (`ANNChain.cons head tail`), `s ↦ net.eval s lam`
converges as `s → +∞` to a finite, strictly positive constant viscosity. -/
theorem tendsto_eval_atTop_of_cons (net : ShearViscosityNetwork) {k : ℕ}
    (head : NeuralNetwork.AffineLayer 2 k) (tail : NeuralNetwork.ANNChain k 1)
    (hchi : net.chiChain = NeuralNetwork.ANNChain.cons head tail) (lam : ℝ) :
    Tendsto (fun s : ℝ ↦ net.eval s lam) atTop
      (𝓝 (Real.exp (net.xi lam) *
        eluPlusOne (tail.realize Real.tanh (asymptoticHiddenVec head lam) 0))) := by
  have hhidden : Tendsto
      (fun s : ℝ ↦ NeuralNetwork.multidimAct Real.tanh (head.eval ![Real.log s, lam]))
      atTop (𝓝 (asymptoticHiddenVec head lam)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have heval : ∀ s : ℝ, head.eval ![Real.log s, lam] i =
        head.weight i 0 * Real.log s + (head.weight i 1 * lam + head.bias i) := by
      intro s
      simp only [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp only [NeuralNetwork.multidimAct_apply, heval, asymptoticHiddenVec]
    rcases lt_trichotomy (head.weight i 0) 0 with hneg | hzero | hpos
    · rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hneg]
      have hbot : Tendsto
          (fun s : ℝ ↦ head.weight i 0 * Real.log s + (head.weight i 1 * lam + head.bias i))
          atTop atBot :=
        ((tendsto_id.const_mul_atTop_of_neg hneg).comp Real.tendsto_log_atTop).atBot_add
          tendsto_const_nhds
      exact tendsto_tanh_atBot.comp hbot
    · rw [hzero, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0)]
      simp
    · rw [ite_eq_left hpos]
      have htop : Tendsto
          (fun s : ℝ ↦ head.weight i 0 * Real.log s + (head.weight i 1 * lam + head.bias i))
          atTop atTop :=
        ((tendsto_id.const_mul_atTop hpos).comp Real.tendsto_log_atTop).atTop_add
          tendsto_const_nhds
      exact tendsto_tanh_atTop.comp htop
  have htail_cont : Continuous (fun v : Fin k → ℝ ↦
      Real.exp (net.xi lam) * eluPlusOne (tail.realize Real.tanh v 0)) :=
    continuous_const.mul (continuous_eluPlusOne.comp
      ((continuous_apply 0).comp
        (tail.continuous_realize (NeuralNetwork.contDiff_tanh (k := 1)).continuous)))
  have hlim := (htail_cont.continuousAt.tendsto).comp hhidden
  refine hlim.congr fun s ↦ ?_
  simp only [Function.comp_apply, eval_def, chi_def, hchi, NeuralNetwork.ANNChain.realize_cons]

/-- When every hidden neuron in the first layer has nonzero weight on `log s`, the asymptotic
large-strain-rate viscosity limit uses the pure sign vector `±1` independent of `λ` inside
`asymptoticHiddenVec`. -/
theorem tendsto_eval_atTop_of_nonzero_weights (net : ShearViscosityNetwork) {k : ℕ}
    (head : NeuralNetwork.AffineLayer 2 k) (tail : NeuralNetwork.ANNChain k 1)
    (hchi : net.chiChain = NeuralNetwork.ANNChain.cons head tail)
    (hw : ∀ i : Fin k, head.weight i 0 ≠ 0) (lam : ℝ) :
    Tendsto (fun s : ℝ ↦ net.eval s lam) atTop
      (𝓝 (Real.exp (net.xi lam) *
        eluPlusOne (tail.realize Real.tanh
          (fun i ↦ if 0 < head.weight i 0 then (1 : ℝ) else -1) 0))) := by
  have hvec : asymptoticHiddenVec head lam =
      fun i ↦ if 0 < head.weight i 0 then (1 : ℝ) else -1 := by
    ext i
    simp only [asymptoticHiddenVec]
    split_ifs with hp hn
    · rfl
    · rfl
    · exact absurd (le_antisymm (not_lt.mp hp) (not_lt.mp hn)) (hw i)
  simpa [hvec] using net.tendsto_eval_atTop_of_cons head tail hchi lam

end ShearViscosityNetwork

end ViscosityNetwork

section ParameterL1Norm

/-- `ℓ₁` norm of an `AffineLayer m n`, summing the absolute values of all weights and biases. -/
def affineLayerL1Norm {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin m, |L.weight i j|) + ∑ i : Fin n, |L.bias i|

/-- Definitional expansion of `affineLayerL1Norm`. -/
theorem affineLayerL1Norm_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    affineLayerL1Norm L =
      (∑ i : Fin n, ∑ j : Fin m, |L.weight i j|) + ∑ i : Fin n, |L.bias i| := rfl

/-- Nonnegativity of `affineLayerL1Norm`. -/
theorem affineLayerL1Norm_nonneg {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    0 ≤ affineLayerL1Norm L :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `affineLayerL1Norm L = 0` if and only if all weights and biases of `L` vanish. -/
theorem affineLayerL1Norm_eq_zero_iff {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    affineLayerL1Norm L = 0 ↔ L.weight = 0 ∧ L.bias = 0 := by
  rw [affineLayerL1Norm_def,
    add_eq_zero_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  constructor
  · rintro ⟨hw, hb⟩
    refine ⟨?_, ?_⟩
    · ext i j
      have hwi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
        (hw i (Finset.mem_univ i)) j (Finset.mem_univ j)
      exact abs_eq_zero.mp hwi
    · ext i
      exact abs_eq_zero.mp (hb i (Finset.mem_univ i))
  · rintro ⟨hw, hb⟩
    simp [hw, hb]

/-- Triangle inequality for `affineLayerL1Norm` under entrywise addition of layers. -/
theorem affineLayerL1Norm_add_le {m n : ℕ} (L₁ L₂ : NeuralNetwork.AffineLayer m n) :
    affineLayerL1Norm ⟨L₁.weight + L₂.weight, L₁.bias + L₂.bias⟩ ≤
      affineLayerL1Norm L₁ + affineLayerL1Norm L₂ := by
  simp only [affineLayerL1Norm_def, Matrix.add_apply, Pi.add_apply]
  have hw : (∑ i : Fin n, ∑ j : Fin m, |L₁.weight i j + L₂.weight i j|) ≤
      (∑ i : Fin n, ∑ j : Fin m, |L₁.weight i j|) +
        (∑ i : Fin n, ∑ j : Fin m, |L₂.weight i j|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
  have hb : (∑ i : Fin n, |L₁.bias i + L₂.bias i|) ≤
      (∑ i : Fin n, |L₁.bias i|) + (∑ i : Fin n, |L₂.bias i|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
  linarith

/-- Absolute homogeneity of `affineLayerL1Norm` under scalar multiplication of weights and
biases. -/
theorem affineLayerL1Norm_smul {m n : ℕ} (c : ℝ) (L : NeuralNetwork.AffineLayer m n) :
    affineLayerL1Norm ⟨c • L.weight, c • L.bias⟩ = |c| * affineLayerL1Norm L := by
  simp only [affineLayerL1Norm_def, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul,
    ← Finset.mul_sum, mul_add]

/-- `ℓ₁` parameter norm of an `ANNChain`, summing `affineLayerL1Norm` across all layers. -/
def annChainL1Norm : {m n : ℕ} → NeuralNetwork.ANNChain m n → ℝ
  | _, _, .single L => affineLayerL1Norm L
  | _, _, .cons head tail => affineLayerL1Norm head + annChainL1Norm tail

@[simp, grind =]
theorem annChainL1Norm_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    annChainL1Norm (.single L) = affineLayerL1Norm L := rfl

@[simp, grind =]
theorem annChainL1Norm_cons {m k n : ℕ}
    (head : NeuralNetwork.AffineLayer m k) (tail : NeuralNetwork.ANNChain k n) :
    annChainL1Norm (.cons head tail) = affineLayerL1Norm head + annChainL1Norm tail := rfl

/-- Nonnegativity of `annChainL1Norm`. -/
theorem annChainL1Norm_nonneg {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    0 ≤ annChainL1Norm c := by
  induction c with
  | single L => exact affineLayerL1Norm_nonneg L
  | cons head tail ih => exact add_nonneg (affineLayerL1Norm_nonneg head) ih

/-- `annChainL1Norm c = 0` if and only if every layer in `c` has zero weights and biases. -/
theorem annChainL1Norm_eq_zero_iff {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    annChainL1Norm c = 0 ↔ ∀ j : ℕ, (c.layerAt j).weight = 0 ∧ (c.layerAt j).bias = 0 := by
  induction c with
  | single L =>
    rw [annChainL1Norm_single, affineLayerL1Norm_eq_zero_iff]
    constructor
    · rintro ⟨hw, hb⟩ j
      cases j with
      | zero => exact ⟨hw, hb⟩
      | succ _ => exact ⟨rfl, rfl⟩
    · intro h
      exact h 0
  | cons head tail ih =>
    rw [annChainL1Norm_cons,
      add_eq_zero_iff_of_nonneg (affineLayerL1Norm_nonneg head) (annChainL1Norm_nonneg tail),
      affineLayerL1Norm_eq_zero_iff, ih]
    constructor
    · rintro ⟨hhead, htail⟩ j
      cases j with
      | zero => exact hhead
      | succ j' => exact htail j'
    · intro h
      exact ⟨h 0, fun j ↦ h (j + 1)⟩

/-- Total `ℓ₁` parameter norm `‖θ‖_{ℓ₁}` of a `ShearViscosityNetwork`. -/
def ShearViscosityNetwork.l1Norm (net : ShearViscosityNetwork) : ℝ :=
  annChainL1Norm net.xiChain + annChainL1Norm net.chiChain

/-- Definitional expansion of `ShearViscosityNetwork.l1Norm`. -/
theorem ShearViscosityNetwork.l1Norm_def (net : ShearViscosityNetwork) :
    net.l1Norm = annChainL1Norm net.xiChain + annChainL1Norm net.chiChain := rfl

/-- Nonnegativity of `ShearViscosityNetwork.l1Norm`. -/
theorem ShearViscosityNetwork.l1Norm_nonneg (net : ShearViscosityNetwork) :
    0 ≤ net.l1Norm :=
  add_nonneg (annChainL1Norm_nonneg net.xiChain) (annChainL1Norm_nonneg net.chiChain)

/-- `net.l1Norm = 0` if and only if every weight and bias in both `xiChain` and `chiChain`
vanishes. -/
theorem ShearViscosityNetwork.l1Norm_eq_zero_iff (net : ShearViscosityNetwork) :
    net.l1Norm = 0 ↔
      (∀ j : ℕ, (net.xiChain.layerAt j).weight = 0 ∧ (net.xiChain.layerAt j).bias = 0) ∧
      (∀ j : ℕ, (net.chiChain.layerAt j).weight = 0 ∧ (net.chiChain.layerAt j).bias = 0) := by
  rw [ShearViscosityNetwork.l1Norm_def,
    add_eq_zero_iff_of_nonneg (annChainL1Norm_nonneg _) (annChainL1Norm_nonneg _),
    annChainL1Norm_eq_zero_iff, annChainL1Norm_eq_zero_iff]

end ParameterL1Norm

section NetworkWitness

/-- Non-degenerate 2-layer benchmark `ShearViscosityNetwork` witness with one width-2 hidden layer
in both `xiChain` and `chiChain`. -/
def exampleShearViscosityNetwork : ShearViscosityNetwork where
  xiChain := .cons ⟨!![1; 0], ![0, 0]⟩ (.single ⟨!![1, 0], ![0]⟩)
  chiChain := .cons ⟨!![1, 0; 0, 1], ![0, 0]⟩ (.single ⟨!![1, 1], ![0]⟩)

private lemma exampleXi_eval (lam : ℝ) :
    exampleShearViscosityNetwork.xi lam = Real.tanh lam := by
  have h1 : (⟨!![1; 0], ![0, 0]⟩ : NeuralNetwork.AffineLayer 1 2).eval ![lam] = ![lam, 0] := by
    ext i
    fin_cases i <;> simp
  have h2 : (⟨!![1, 0], ![0]⟩ : NeuralNetwork.AffineLayer 2 1).eval
      (NeuralNetwork.multidimAct Real.tanh ![lam, 0]) = ![Real.tanh lam] := by
    ext i
    fin_cases i
    simp [dotProduct, Fin.sum_univ_two]
  rw [ShearViscosityNetwork.xi_def, exampleShearViscosityNetwork,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single, h1, h2]
  rfl

private lemma exampleChi_eval (z lam : ℝ) :
    exampleShearViscosityNetwork.chi z lam =
      eluPlusOne (Real.tanh z + Real.tanh lam) := by
  have h1 : (⟨!![1, 0; 0, 1], ![0, 0]⟩ : NeuralNetwork.AffineLayer 2 2).eval ![z, lam] =
      ![z, lam] := by
    ext i
    fin_cases i <;> simp
  have h2 : (⟨!![1, 1], ![0]⟩ : NeuralNetwork.AffineLayer 2 1).eval
      (NeuralNetwork.multidimAct Real.tanh ![z, lam]) =
      ![Real.tanh z + Real.tanh lam] := by
    ext i
    fin_cases i
    simp [dotProduct, Fin.sum_univ_two]
  rw [ShearViscosityNetwork.chi_def, exampleShearViscosityNetwork,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single, h1, h2]
  rfl

/-- The benchmark 2-layer witness has hidden depth `1`, strictly positive `ℓ₁` parameter norm,
strictly positive viscosity everywhere, and non-constant dependence on both strain rate and
external parameter. -/
theorem exampleShearViscosityNetwork_properties :
    exampleShearViscosityNetwork.xiChain.hiddenLength = 1 ∧
    exampleShearViscosityNetwork.chiChain.hiddenLength = 1 ∧
    0 < exampleShearViscosityNetwork.l1Norm ∧
    (∀ s lam : ℝ, 0 < exampleShearViscosityNetwork.eval s lam) ∧
    exampleShearViscosityNetwork.eval 1 0 ≠
      exampleShearViscosityNetwork.eval (Real.exp 1) 0 ∧
    exampleShearViscosityNetwork.eval 1 0 ≠
      exampleShearViscosityNetwork.eval 1 1 := by
  refine ⟨rfl, rfl, ?_, fun s lam ↦ exampleShearViscosityNetwork.eval_pos s lam, ?_, ?_⟩
  · have hl : exampleShearViscosityNetwork.l1Norm = 6 := by
      simp [exampleShearViscosityNetwork, ShearViscosityNetwork.l1Norm,
        affineLayerL1Norm, Fin.sum_univ_two]
      norm_num
    linarith
  · have ht1 : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
    rw [ShearViscosityNetwork.eval_def, ShearViscosityNetwork.eval_def, exampleXi_eval,
      exampleChi_eval, exampleChi_eval, Real.log_one, Real.log_exp]
    simp only [Real.tanh_zero, add_zero, eluPlusOne_zero, eluPlusOne_of_nonneg ht1.le]
    intro h
    have hmul := mul_left_cancel₀ (Real.exp_ne_zero 0) h
    linarith
  · have ht1 : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
    have hexp : 1 < Real.exp (Real.tanh 1) := Real.one_lt_exp_iff.mpr ht1
    have helu : 1 < eluPlusOne (Real.tanh 1) := by
      rw [eluPlusOne_of_nonneg ht1.le]
      linarith
    rw [ShearViscosityNetwork.eval_def, ShearViscosityNetwork.eval_def, exampleXi_eval,
      exampleXi_eval, exampleChi_eval, exampleChi_eval, Real.log_one]
    simp only [Real.tanh_zero, Real.exp_zero, one_mul, zero_add, eluPlusOne_zero]
    nlinarith

end NetworkWitness

/-! ### 3. Loss Functionals, Penalties, and Continuum Evaluation Errors -/

section LossFunctionals

/-- One-dimensional constitutive shear stress `τ = ψ(|γDot|, λ) * γDot`. -/
def shearStressPred (ψ : ℝ → ℝ → ℝ) (γDot lam : ℝ) : ℝ :=
  ψ |γDot| lam * γDot

/-- Definitional expansion of `shearStressPred`. -/
theorem shearStressPred_def (ψ : ℝ → ℝ → ℝ) (γDot lam : ℝ) :
    shearStressPred ψ γDot lam = ψ |γDot| lam * γDot := rfl

@[simp, grind =]
theorem shearStressPred_zero (ψ : ℝ → ℝ → ℝ) (lam : ℝ) :
    shearStressPred ψ 0 lam = 0 := by
  simp [shearStressPred_def]

@[simp, grind =]
theorem shearStressPred_neg (ψ : ℝ → ℝ → ℝ) (γDot lam : ℝ) :
    shearStressPred ψ (-γDot) lam = -shearStressPred ψ γDot lam := by
  simp [shearStressPred_def, abs_neg, mul_neg]

/-- Stress misfit loss functional `J_s` summing squared log-stress residuals across `N` steady
states and `M` sampling points per state. Requires `0 < N` for non-degenerate averaging. -/
def stressMisfitLoss {N M : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin N → ℝ)
    (γDot τ : Fin N → Fin M → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin M,
    (Real.log |τ k i| - Real.log |shearStressPred ψ (γDot k i) (lam k)|) ^ 2

/-- Definitional expansion of `stressMisfitLoss`. -/
theorem stressMisfitLoss_def {N M : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin N → ℝ)
    (γDot τ : Fin N → Fin M → ℝ) :
    stressMisfitLoss ψ lam γDot τ =
      (1 / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin M,
        (Real.log |τ k i| - Real.log |shearStressPred ψ (γDot k i) (lam k)|) ^ 2 := rfl

/-- `stressMisfitLoss` is always nonnegative. -/
theorem stressMisfitLoss_nonneg {N M : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin N → ℝ)
    (γDot τ : Fin N → Fin M → ℝ) : 0 ≤ stressMisfitLoss ψ lam γDot τ :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact stress reproduction yields zero `stressMisfitLoss`. -/
theorem stressMisfitLoss_eq_zero_of_exact {N M : ℕ} (ψ : ℝ → ℝ → ℝ) (lam : Fin N → ℝ)
    (γDot τ : Fin N → Fin M → ℝ)
    (hexact : ∀ k i, τ k i = shearStressPred ψ (γDot k i) (lam k)) :
    stressMisfitLoss ψ lam γDot τ = 0 := by
  simp [stressMisfitLoss_def, hexact]

/-- On `0 < N` steady states with nonzero stresses, nonzero strain rates, and nonzero viscosities,
`stressMisfitLoss` vanishes if and only if stress magnitudes match identically. -/
theorem stressMisfitLoss_eq_zero_iff {N M : ℕ} (hN : 0 < N) (ψ : ℝ → ℝ → ℝ)
    (lam : Fin N → ℝ) (γDot τ : Fin N → Fin M → ℝ)
    (hτ : ∀ k i, τ k i ≠ 0) (hγ : ∀ k i, γDot k i ≠ 0)
    (hψ : ∀ k i, ψ |γDot k i| (lam k) ≠ 0) :
    stressMisfitLoss ψ lam γDot τ = 0 ↔
      ∀ k i, |τ k i| = |ψ |γDot k i| (lam k) * γDot k i| := by
  have hinv : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  rw [stressMisfitLoss_def, mul_eq_zero, or_iff_right hinv.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h k i
    have hki := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h k (Finset.mem_univ k)) i (Finset.mem_univ i)
    have hlog : Real.log |τ k i| = Real.log |shearStressPred ψ (γDot k i) (lam k)| :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hki)
    have hpos1 : 0 < |τ k i| := abs_pos.mpr (hτ k i)
    have hpos2 : 0 < |shearStressPred ψ (γDot k i) (lam k)| :=
      abs_pos.mpr (mul_ne_zero (hψ k i) (hγ k i))
    exact Real.log_injOn_pos hpos1 hpos2 hlog
  · intro h k _
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [shearStressPred_def, h k i]

/-- When viscosities are nonnegative and observed stresses share sign with strain rates, zero
`stressMisfitLoss` characterizes exact signed constitutive reproduction. -/
theorem stressMisfitLoss_eq_zero_signed_iff {N M : ℕ} (hN : 0 < N) (ψ : ℝ → ℝ → ℝ)
    (lam : Fin N → ℝ) (γDot τ : Fin N → Fin M → ℝ)
    (hτ : ∀ k i, τ k i ≠ 0) (hγ : ∀ k i, γDot k i ≠ 0)
    (hψ : ∀ k i, 0 < ψ |γDot k i| (lam k))
    (hsign : ∀ k i, 0 ≤ τ k i ↔ 0 ≤ γDot k i) :
    stressMisfitLoss ψ lam γDot τ = 0 ↔
      ∀ k i, τ k i = shearStressPred ψ (γDot k i) (lam k) := by
  rw [stressMisfitLoss_eq_zero_iff hN ψ lam γDot τ hτ hγ fun k i ↦ (hψ k i).ne']
  refine forall₂_congr fun k i ↦ ?_
  constructor
  · intro habs
    rcases le_or_gt 0 (γDot k i) with hg | hg
    · have ht : 0 ≤ τ k i := (hsign k i).mpr hg
      have hp : 0 ≤ ψ |γDot k i| (lam k) * γDot k i := mul_nonneg (hψ k i).le hg
      rwa [abs_of_nonneg ht, abs_of_nonneg hp] at habs
    · have ht : τ k i < 0 := lt_of_not_ge fun h ↦ absurd ((hsign k i).mp h) (not_le.mpr hg)
      have hp : ψ |γDot k i| (lam k) * γDot k i < 0 := mul_neg_of_pos_of_neg (hψ k i) hg
      rw [abs_of_neg ht, abs_of_neg hp] at habs
      exact neg_inj.mp habs
  · intro heq
    rw [heq, shearStressPred_def]

/-- Velocity misfit loss functional `J_v` summing squared nodal velocity discrepancies across `N`
steady states and `M` spatial sampling points `yGrid`. Requires `0 < N`. -/
def velocityMisfitLoss {N M : ℕ} (uObs : Fin N → Fin M → ℝ)
    (uPred : Fin N → ℝ → ℝ) (yGrid : Fin M → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin M, (uObs k i - uPred k (yGrid i)) ^ 2

/-- Definitional expansion of `velocityMisfitLoss`. -/
theorem velocityMisfitLoss_def {N M : ℕ} (uObs : Fin N → Fin M → ℝ)
    (uPred : Fin N → ℝ → ℝ) (yGrid : Fin M → ℝ) :
    velocityMisfitLoss uObs uPred yGrid =
      (1 / (N : ℝ)) * ∑ k : Fin N, ∑ i : Fin M, (uObs k i - uPred k (yGrid i)) ^ 2 := rfl

/-- `velocityMisfitLoss` is always nonnegative. -/
theorem velocityMisfitLoss_nonneg {N M : ℕ} (uObs : Fin N → Fin M → ℝ)
    (uPred : Fin N → ℝ → ℝ) (yGrid : Fin M → ℝ) :
    0 ≤ velocityMisfitLoss uObs uPred yGrid :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < N`, `velocityMisfitLoss` vanishes if and only if predicted velocities match all
observations at every sample point. -/
theorem velocityMisfitLoss_eq_zero_iff {N M : ℕ} (hN : 0 < N)
    (uObs : Fin N → Fin M → ℝ) (uPred : Fin N → ℝ → ℝ) (yGrid : Fin M → ℝ) :
    velocityMisfitLoss uObs uPred yGrid = 0 ↔
      ∀ k i, uPred k (yGrid i) = uObs k i := by
  have hinv : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  rw [velocityMisfitLoss_def, mul_eq_zero, or_iff_right hinv.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h k i
    have hki := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h k (Finset.mem_univ k)) i (Finset.mem_univ i)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hki)).symm
  · intro h k _
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [h k i]

/-- Monotonicity penalty functional `Π` integrating `(min (∂_{γDot} (ψ(|γDot|, λ) * γDot)) 0)²`
over `Q ⊆ ℝ²` with respect to planar Lebesgue measure `volume`. -/
def monotonicityPenalty (ψ : ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) : ℝ :=
  ∫ p in Q, (min (deriv (fun γ ↦ ψ |γ| p.2 * γ) p.1) 0) ^ 2

/-- Definitional expansion of `monotonicityPenalty`. -/
theorem monotonicityPenalty_def (ψ : ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) :
    monotonicityPenalty ψ Q =
      ∫ p in Q, (min (deriv (fun γ ↦ ψ |γ| p.2 * γ) p.1) 0) ^ 2 := rfl

/-- `monotonicityPenalty` is always nonnegative. -/
theorem monotonicityPenalty_nonneg (ψ : ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) :
    0 ≤ monotonicityPenalty ψ Q :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- If `γ ↦ ψ(|γ|, λ) * γ` has nonnegative derivative everywhere on `Q`, then
`monotonicityPenalty` vanishes on `Q`. -/
theorem monotonicityPenalty_eq_zero_of_nonneg (ψ : ℝ → ℝ → ℝ) {Q : Set (ℝ × ℝ)}
    (hmono : ∀ p ∈ Q, 0 ≤ deriv (fun γ ↦ ψ |γ| p.2 * γ) p.1) :
    monotonicityPenalty ψ Q = 0 := by
  rw [monotonicityPenalty_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
  rw [min_eq_right (hmono p hp)]
  norm_num

/-- Non-vacuity witness: any nonnegative constant Newtonian viscosity `ψ(s, λ) = c` (`c ≥ 0`)
incurs zero `monotonicityPenalty` on every planar set `Q ⊆ ℝ²`. -/
theorem monotonicityPenalty_const_eq_zero {c : ℝ} (hc : 0 ≤ c) (Q : Set (ℝ × ℝ)) :
    monotonicityPenalty (fun _ _ ↦ c) Q = 0 := by
  refine monotonicityPenalty_eq_zero_of_nonneg (fun _ _ ↦ c) fun p _ ↦ ?_
  have hd : HasDerivAt (fun γ : ℝ ↦ c * γ) c p.1 := by
    simpa using (hasDerivAt_id p.1).const_mul c
  rw [hd.deriv]
  exact hc

/-- On an open region `Q ⊆ ℝ²` where the stress derivative is continuous on `Q` and the penalty
integrand is integrable on `Q`, `monotonicityPenalty` vanishes if and only if the stress derivative
is everywhere nonnegative on `Q`. -/
theorem monotonicityPenalty_eq_zero_iff (ψ : ℝ → ℝ → ℝ) {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q)
    (hcont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun γ ↦ ψ |γ| p.2 * γ) p.1) Q)
    (hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ (min (deriv (fun γ ↦ ψ |γ| p.2 * γ) p.1) 0) ^ 2) Q) :
    monotonicityPenalty ψ Q = 0 ↔
      ∀ p ∈ Q, 0 ≤ deriv (fun γ ↦ ψ |γ| p.2 * γ) p.1 := by
  refine ⟨fun h0 ↦ ?_, monotonicityPenalty_eq_zero_of_nonneg ψ⟩
  let f : ℝ × ℝ → ℝ := fun p ↦ (min (deriv (fun γ ↦ ψ |γ| p.2 * γ) p.1) 0) ^ 2
  have hf_ae : f =ᵐ[volume.restrict Q] 0 := by
    rwa [monotonicityPenalty_def,
      integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint] at h0
  by_contra hneg
  push Not at hneg
  obtain ⟨p₀, hp₀Q, hp₀_lt⟩ := hneg
  have hf_contOn : ContinuousOn f Q :=
    ((continuous_id.min continuous_const).comp_continuousOn hcont).pow 2
  have hf_cont : ContinuousAt f p₀ := hf_contOn.continuousAt (hQ.mem_nhds hp₀Q)
  have hf_pos : 0 < f p₀ := by
    have hmin : min (deriv (fun γ ↦ ψ |γ| p₀.2 * γ) p₀.1) 0 < 0 :=
      min_lt_of_left_lt hp₀_lt
    exact sq_pos_of_neg hmin
  have hU_open : IsOpen {p : ℝ × ℝ | p ∈ Q ∧ 0 < f p} := by
    refine isOpen_iff_mem_nhds.mpr fun p ⟨hpQ, hfp⟩ ↦ ?_
    have hp_cont : ContinuousAt f p := hf_contOn.continuousAt (hQ.mem_nhds hpQ)
    exact Filter.inter_mem (hQ.mem_nhds hpQ) (hp_cont.eventually (Ioi_mem_nhds hfp))
  have hmeas_pos : 0 < (volume.restrict Q) {p : ℝ × ℝ | p ∈ Q ∧ 0 < f p} := by
    rw [Measure.restrict_apply hU_open.measurableSet,
      inter_eq_self_of_subset_left
        (show {p : ℝ × ℝ | p ∈ Q ∧ 0 < f p} ⊆ Q from fun _ hp ↦ hp.1)]
    exact hU_open.measure_pos volume ⟨p₀, hp₀Q, hf_pos⟩
  have hmeas_zero : (volume.restrict Q) {p : ℝ × ℝ | p ∈ Q ∧ 0 < f p} = 0 := by
    refine measure_mono_null (fun p (hp : p ∈ Q ∧ 0 < f p) ↦ ?_) (ae_iff.mp hf_ae)
    exact ne_of_gt hp.2
  exact hmeas_pos.ne' hmeas_zero

/-- Generic penalized loss `baseLoss + β₁ * l1Norm + β₂ * monPen`. -/
def penalizedLoss (baseLoss β₁ β₂ l1Norm monPen : ℝ) : ℝ :=
  baseLoss + β₁ * l1Norm + β₂ * monPen

/-- Definitional expansion of `penalizedLoss`. -/
theorem penalizedLoss_def (baseLoss β₁ β₂ l1Norm monPen : ℝ) :
    penalizedLoss baseLoss β₁ β₂ l1Norm monPen =
      baseLoss + β₁ * l1Norm + β₂ * monPen := rfl

/-- Nonnegativity of `penalizedLoss` under nonnegative components and penalty weights. -/
theorem penalizedLoss_nonneg {baseLoss β₁ β₂ l1Norm monPen : ℝ}
    (hbase : 0 ≤ baseLoss) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hl1 : 0 ≤ l1Norm) (hmon : 0 ≤ monPen) :
    0 ≤ penalizedLoss baseLoss β₁ β₂ l1Norm monPen :=
  add_nonneg (add_nonneg hbase (mul_nonneg hβ₁ hl1)) (mul_nonneg hβ₂ hmon)

/-- Penalized stress training objective `Ĵ_s(θ) = J_s(θ) + β₁ ‖θ‖_{ℓ₁} + β₂ Π(θ)`. -/
def penalizedStressLoss {N M : ℕ} (net : ShearViscosityNetwork) (lam : Fin N → ℝ)
    (γDot τ : Fin N → Fin M → ℝ) (Q : Set (ℝ × ℝ)) (β₁ β₂ : ℝ) : ℝ :=
  penalizedLoss (stressMisfitLoss net.eval lam γDot τ) β₁ β₂ net.l1Norm
    (monotonicityPenalty net.eval Q)

/-- Definitional expansion of `penalizedStressLoss`. -/
theorem penalizedStressLoss_def {N M : ℕ} (net : ShearViscosityNetwork) (lam : Fin N → ℝ)
    (γDot τ : Fin N → Fin M → ℝ) (Q : Set (ℝ × ℝ)) (β₁ β₂ : ℝ) :
    penalizedStressLoss net lam γDot τ Q β₁ β₂ =
      stressMisfitLoss net.eval lam γDot τ + β₁ * net.l1Norm +
        β₂ * monotonicityPenalty net.eval Q := rfl

/-- Nonnegativity of `penalizedStressLoss` for `0 ≤ β₁` and `0 ≤ β₂`. -/
theorem penalizedStressLoss_nonneg {N M : ℕ} (net : ShearViscosityNetwork) (lam : Fin N → ℝ)
    (γDot τ : Fin N → Fin M → ℝ) (Q : Set (ℝ × ℝ)) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    0 ≤ penalizedStressLoss net lam γDot τ Q β₁ β₂ :=
  penalizedLoss_nonneg (stressMisfitLoss_nonneg _ _ _ _) hβ₁ hβ₂ net.l1Norm_nonneg
    (monotonicityPenalty_nonneg _ _)

/-- When `0 < β₁` and `0 < β₂`, `penalizedStressLoss` vanishes if and only if stress misfit,
`ℓ₁` parameter norm, and monotonicity penalty all vanish simultaneously. -/
theorem penalizedStressLoss_eq_zero_iff {N M : ℕ} (net : ShearViscosityNetwork)
    (lam : Fin N → ℝ) (γDot τ : Fin N → Fin M → ℝ) (Q : Set (ℝ × ℝ)) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    penalizedStressLoss net lam γDot τ Q β₁ β₂ = 0 ↔
      stressMisfitLoss net.eval lam γDot τ = 0 ∧
      net.l1Norm = 0 ∧
      monotonicityPenalty net.eval Q = 0 := by
  have h1 : 0 ≤ stressMisfitLoss net.eval lam γDot τ + β₁ * net.l1Norm :=
    add_nonneg (stressMisfitLoss_nonneg _ _ _ _) (mul_nonneg hβ₁.le net.l1Norm_nonneg)
  have h2 : 0 ≤ β₂ * monotonicityPenalty net.eval Q :=
    mul_nonneg hβ₂.le (monotonicityPenalty_nonneg _ _)
  rw [penalizedStressLoss_def, add_eq_zero_iff_of_nonneg h1 h2,
    add_eq_zero_iff_of_nonneg (stressMisfitLoss_nonneg _ _ _ _)
      (mul_nonneg hβ₁.le net.l1Norm_nonneg),
    mul_eq_zero, mul_eq_zero, or_iff_right hβ₁.ne', or_iff_right hβ₂.ne', and_assoc]

/-- Penalized velocity training objective `Ĵ_v(θ) = J_v(θ) + β₁ ‖θ‖_{ℓ₁} + β₂ Π(θ)`. -/
def penalizedVelocityLoss {N M : ℕ} (net : ShearViscosityNetwork)
    (uPred : Fin N → ℝ → ℝ) (uObs : Fin N → Fin M → ℝ) (yGrid : Fin M → ℝ)
    (Q : Set (ℝ × ℝ)) (β₁ β₂ : ℝ) : ℝ :=
  penalizedLoss (velocityMisfitLoss uObs uPred yGrid) β₁ β₂ net.l1Norm
    (monotonicityPenalty net.eval Q)

/-- Definitional expansion of `penalizedVelocityLoss`. -/
theorem penalizedVelocityLoss_def {N M : ℕ} (net : ShearViscosityNetwork)
    (uPred : Fin N → ℝ → ℝ) (uObs : Fin N → Fin M → ℝ) (yGrid : Fin M → ℝ)
    (Q : Set (ℝ × ℝ)) (β₁ β₂ : ℝ) :
    penalizedVelocityLoss net uPred uObs yGrid Q β₁ β₂ =
      velocityMisfitLoss uObs uPred yGrid + β₁ * net.l1Norm +
        β₂ * monotonicityPenalty net.eval Q := rfl

/-- Nonnegativity of `penalizedVelocityLoss` for `0 ≤ β₁` and `0 ≤ β₂`. -/
theorem penalizedVelocityLoss_nonneg {N M : ℕ} (net : ShearViscosityNetwork)
    (uPred : Fin N → ℝ → ℝ) (uObs : Fin N → Fin M → ℝ) (yGrid : Fin M → ℝ)
    (Q : Set (ℝ × ℝ)) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    0 ≤ penalizedVelocityLoss net uPred uObs yGrid Q β₁ β₂ :=
  penalizedLoss_nonneg (velocityMisfitLoss_nonneg _ _ _) hβ₁ hβ₂ net.l1Norm_nonneg
    (monotonicityPenalty_nonneg _ _)

/-- When `0 < β₁` and `0 < β₂`, `penalizedVelocityLoss` vanishes if and only if velocity misfit,
`ℓ₁` parameter norm, and monotonicity penalty all vanish simultaneously. -/
theorem penalizedVelocityLoss_eq_zero_iff {N M : ℕ} (net : ShearViscosityNetwork)
    (uPred : Fin N → ℝ → ℝ) (uObs : Fin N → Fin M → ℝ) (yGrid : Fin M → ℝ)
    (Q : Set (ℝ × ℝ)) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    penalizedVelocityLoss net uPred uObs yGrid Q β₁ β₂ = 0 ↔
      velocityMisfitLoss uObs uPred yGrid = 0 ∧
      net.l1Norm = 0 ∧
      monotonicityPenalty net.eval Q = 0 := by
  have h1 : 0 ≤ velocityMisfitLoss uObs uPred yGrid + β₁ * net.l1Norm :=
    add_nonneg (velocityMisfitLoss_nonneg _ _ _) (mul_nonneg hβ₁.le net.l1Norm_nonneg)
  have h2 : 0 ≤ β₂ * monotonicityPenalty net.eval Q :=
    mul_nonneg hβ₂.le (monotonicityPenalty_nonneg _ _)
  rw [penalizedVelocityLoss_def, add_eq_zero_iff_of_nonneg h1 h2,
    add_eq_zero_iff_of_nonneg (velocityMisfitLoss_nonneg _ _ _)
      (mul_nonneg hβ₁.le net.l1Norm_nonneg),
    mul_eq_zero, mul_eq_zero, or_iff_right hβ₁.ne', or_iff_right hβ₂.ne', and_assoc]

/-- Continuum stress evaluation error `ε_s` comparing two shear viscosities `ψTrue` and `ψModel`
across `Nlam` parameter values `T` over `[γMin, γMax]`. -/
def stressEvalError {Nlam : ℕ} (ψTrue ψModel : ℝ → ℝ → ℝ) (T : Fin Nlam → ℝ)
    (γMin γMax : ℝ) : ℝ :=
  (1 / (Nlam : ℝ)) * ∑ i : Fin Nlam, ∫ γ in Set.Icc γMin γMax,
    (Real.log |ψTrue |γ| (T i) * γ| - Real.log |ψModel |γ| (T i) * γ|) ^ 2

/-- Definitional expansion of `stressEvalError`. -/
theorem stressEvalError_def {Nlam : ℕ} (ψTrue ψModel : ℝ → ℝ → ℝ) (T : Fin Nlam → ℝ)
    (γMin γMax : ℝ) :
    stressEvalError ψTrue ψModel T γMin γMax =
      (1 / (Nlam : ℝ)) * ∑ i : Fin Nlam, ∫ γ in Set.Icc γMin γMax,
        (Real.log |ψTrue |γ| (T i) * γ| - Real.log |ψModel |γ| (T i) * γ|) ^ 2 := rfl

/-- `stressEvalError` is always nonnegative. -/
theorem stressEvalError_nonneg {Nlam : ℕ} (ψTrue ψModel : ℝ → ℝ → ℝ) (T : Fin Nlam → ℝ)
    (γMin γMax : ℝ) : 0 ≤ stressEvalError ψTrue ψModel T γMin γMax :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg Nlam))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- Symmetry of `stressEvalError` in the reference and inferred viscosities. -/
theorem stressEvalError_comm {Nlam : ℕ} (ψTrue ψModel : ℝ → ℝ → ℝ) (T : Fin Nlam → ℝ)
    (γMin γMax : ℝ) :
    stressEvalError ψTrue ψModel T γMin γMax =
      stressEvalError ψModel ψTrue T γMin γMax := by
  simp only [stressEvalError_def]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (ae_of_all _ fun γ ↦ ?_)
  ring

/-- Vanishing of `stressEvalError` when the inferred viscosity matches the reference viscosity. -/
@[simp, grind =]
theorem stressEvalError_self {Nlam : ℕ} (ψ : ℝ → ℝ → ℝ) (T : Fin Nlam → ℝ)
    (γMin γMax : ℝ) : stressEvalError ψ ψ T γMin γMax = 0 := by
  simp [stressEvalError_def]

/-- Continuum velocity evaluation error `ε_v` comparing `uTrue` and `uModel` over `[0, L]`,
normalized by `uMax k ^ 2`. -/
def velocityEvalError {N : ℕ} (uTrue uModel : Fin N → ℝ → ℝ) (uMax : Fin N → ℝ)
    (L : ℝ) : ℝ :=
  ∑ k : Fin N, (1 / ((N : ℝ) * (uMax k) ^ 2)) *
    ∫ y in Set.Icc (0 : ℝ) L, (uTrue k y - uModel k y) ^ 2

/-- Definitional expansion of `velocityEvalError`. -/
theorem velocityEvalError_def {N : ℕ} (uTrue uModel : Fin N → ℝ → ℝ) (uMax : Fin N → ℝ)
    (L : ℝ) :
    velocityEvalError uTrue uModel uMax L =
      ∑ k : Fin N, (1 / ((N : ℝ) * (uMax k) ^ 2)) *
        ∫ y in Set.Icc (0 : ℝ) L, (uTrue k y - uModel k y) ^ 2 := rfl

/-- `velocityEvalError` is always nonnegative. -/
theorem velocityEvalError_nonneg {N : ℕ} (uTrue uModel : Fin N → ℝ → ℝ)
    (uMax : Fin N → ℝ) (L : ℝ) : 0 ≤ velocityEvalError uTrue uModel uMax L :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)))
      (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Symmetry of `velocityEvalError` in the reference and inferred velocity profiles. -/
theorem velocityEvalError_comm {N : ℕ} (uTrue uModel : Fin N → ℝ → ℝ)
    (uMax : Fin N → ℝ) (L : ℝ) :
    velocityEvalError uTrue uModel uMax L = velocityEvalError uModel uTrue uMax L := by
  simp only [velocityEvalError_def]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  ring

/-- Vanishing of `velocityEvalError` when the inferred velocity profiles coincide with the
reference profiles. -/
@[simp, grind =]
theorem velocityEvalError_self {N : ℕ} (u : Fin N → ℝ → ℝ) (uMax : Fin N → ℝ) (L : ℝ) :
    velocityEvalError u u uMax L = 0 := by
  simp [velocityEvalError_def]

end LossFunctionals

/-! ### 4. Adjoint Gradient Method and 50-Cell `P₁` Finite-Element Discretization -/

section AdjointGradient

/-- Exact Fréchet adjoint-state gradient theorem for PDE-constrained optimization:
if `R(u(θ), θ) = 0` identically, `u` and `R` are Fréchet differentiable at `(u θ₀, θ₀)` with
partial derivatives `duR` and `dθR`, `g` has Fréchet derivative `g'` at `u θ₀`, and `adj` solves
the adjoint equation `⟪adj, duR δu⟫_ℝ = g' δu`, then `θ ↦ g (u θ)` has Fréchet derivative
`δθ ↦ -⟪adj, dθR δθ⟫_ℝ` at `θ₀`. -/
theorem hasFDerivAt_pdeConstrainedFunctional
    {Θ U : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {u : Θ → U} {R : U → Θ → U} {g : U → ℝ} {θ₀ : Θ}
    {u' : Θ →L[ℝ] U} {duR : U →L[ℝ] U} {dθR : Θ →L[ℝ] U} {g' : U →L[ℝ] ℝ} {adj : U}
    (hRes : ∀ θ, R (u θ) θ = 0)
    (hu : HasFDerivAt u u' θ₀)
    (hR : HasFDerivAt (fun p : U × Θ ↦ R p.1 p.2) (duR.coprod dθR) (u θ₀, θ₀))
    (hg : HasFDerivAt g g' (u θ₀))
    (hadj : ∀ δu : U, ⟪adj, duR δu⟫_ℝ = g' δu) :
    HasFDerivAt (fun θ ↦ g (u θ)) (-((innerSL ℝ adj).comp dθR)) θ₀ := by
  have hpair : HasFDerivAt (fun θ ↦ (u θ, θ))
      (u'.prod (ContinuousLinearMap.id ℝ Θ)) θ₀ :=
    hu.prodMk (hasFDerivAt_id θ₀)
  have hcomp : HasFDerivAt (fun θ ↦ R (u θ) θ)
      ((duR.coprod dθR).comp (u'.prod (ContinuousLinearMap.id ℝ Θ))) θ₀ :=
    hR.comp (f := fun θ ↦ (u θ, θ)) θ₀ hpair
  have hzero : HasFDerivAt (fun θ ↦ R (u θ) θ) (0 : Θ →L[ℝ] U) θ₀ := by
    have hz : (fun θ ↦ R (u θ) θ) = fun _ ↦ (0 : U) := funext hRes
    rw [hz]
    exact hasFDerivAt_const (0 : U) θ₀
  have hEq : (duR.coprod dθR).comp (u'.prod (ContinuousLinearMap.id ℝ Θ)) = 0 :=
    hcomp.unique hzero
  have hdu : ∀ δθ : Θ, duR (u' δθ) = -dθR δθ := fun δθ ↦ by
    have h0 := DFunLike.congr_fun hEq δθ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.coprod_apply, zero_apply] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hfg : HasFDerivAt (fun θ ↦ g (u θ)) (g'.comp u') θ₀ := hg.comp θ₀ hu
  have hderivEq : g'.comp u' = -((innerSL ℝ adj).comp dθR) := by
    ext δθ
    simp only [ContinuousLinearMap.comp_apply, neg_apply]
    rw [← hadj (u' δθ), hdu δθ, inner_neg_right]
    rfl
  rwa [hderivEq] at hfg

/-- Hilbert-space corollary expressing the adjoint equation directly via
`ContinuousLinearMap.adjoint` and the Riesz representation of `g'`. -/
theorem hasFDerivAt_pdeConstrainedFunctional_of_adjoint
    {Θ U : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {u : Θ → U} {R : U → Θ → U} {g : U → ℝ} {θ₀ : Θ}
    {u' : Θ →L[ℝ] U} {duR : U →L[ℝ] U} {dθR : Θ →L[ℝ] U} {g' : U →L[ℝ] ℝ} {adj : U}
    (hRes : ∀ θ, R (u θ) θ = 0)
    (hu : HasFDerivAt u u' θ₀)
    (hR : HasFDerivAt (fun p : U × Θ ↦ R p.1 p.2) (duR.coprod dθR) (u θ₀, θ₀))
    (hg : HasFDerivAt g g' (u θ₀))
    (hadj : duR.adjoint adj = (InnerProductSpace.toDual ℝ U).symm g') :
    HasFDerivAt (fun θ ↦ g (u θ)) (-((innerSL ℝ adj).comp dθR)) θ₀ := by
  refine hasFDerivAt_pdeConstrainedFunctional hRes hu hR hg fun δu ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, InnerProductSpace.toDual_symm_apply]

/-- Multi-experiment adjoint gradient theorem for an averaged objective
`θ ↦ (1 / N) * ∑ k, g k (u k θ)` constrained by `N` decoupled state equations
`R k (u k θ) θ = 0` (`N` forward states and `N` adjoint states, `2N` solves in total). -/
theorem hasFDerivAt_multiExperimentObjective
    {N : ℕ} {Θ U : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {u : Fin N → Θ → U} {R : Fin N → U → Θ → U} {g : Fin N → U → ℝ} {θ₀ : Θ}
    {u' : Fin N → Θ →L[ℝ] U} {duR : Fin N → U →L[ℝ] U} {dθR : Fin N → Θ →L[ℝ] U}
    {g' : Fin N → U →L[ℝ] ℝ} {adj : Fin N → U}
    (hRes : ∀ k θ, R k (u k θ) θ = 0)
    (hu : ∀ k, HasFDerivAt (u k) (u' k) θ₀)
    (hR : ∀ k, HasFDerivAt (fun p : U × Θ ↦ R k p.1 p.2) ((duR k).coprod (dθR k))
      (u k θ₀, θ₀))
    (hg : ∀ k, HasFDerivAt (g k) (g' k) (u k θ₀))
    (hadj : ∀ k (δu : U), ⟪adj k, duR k δu⟫_ℝ = g' k δu) :
    HasFDerivAt (fun θ ↦ (1 / (N : ℝ)) * ∑ k : Fin N, g k (u k θ))
      (-((1 / (N : ℝ)) • ∑ k : Fin N, (innerSL ℝ (adj k)).comp (dθR k)))
      θ₀ := by
  have hsum : HasFDerivAt (fun θ ↦ ∑ k : Fin N, g k (u k θ))
      (∑ k : Fin N, -((innerSL ℝ (adj k)).comp (dθR k))) θ₀ :=
    HasFDerivAt.fun_sum fun k _ ↦
      hasFDerivAt_pdeConstrainedFunctional (hRes k) (hu k) (hR k) (hg k) (hadj k)
  have hsmul := hsum.const_smul (1 / (N : ℝ))
  have hf_eq : ((1 / (N : ℝ)) • fun θ ↦ ∑ k : Fin N, g k (u k θ)) =
      fun θ ↦ (1 / (N : ℝ)) * ∑ k : Fin N, g k (u k θ) := by
    ext θ; simp [smul_eq_mul]
  have hd_eq : (1 / (N : ℝ)) •
      ∑ k : Fin N, -((innerSL ℝ (adj k)).comp (dθR k)) =
      -((1 / (N : ℝ)) • ∑ k : Fin N, (innerSL ℝ (adj k)).comp (dθR k)) := by
    simp [Finset.sum_neg_distrib, smul_neg]
  rwa [hf_eq, hd_eq] at hsmul

end AdjointGradient

section UniformP1Mesh50

/-- Number of equal-length finite-element cells used in all 1D steady problems in the paper. -/
def p1MeshCells : ℕ := 50

lemma p1MeshCells_eq : p1MeshCells = 50 := rfl

/-- Uniform step size `L / 50` of the 50-cell `P₁` mesh on `[0, L]`. -/
def p1VelocityStep (L : ℝ) : ℝ :=
  FiniteElement.p1Step 0 L 50

/-- Exact step formula `p1VelocityStep L = L / 50`. -/
theorem p1VelocityStep_eq (L : ℝ) : p1VelocityStep L = L / 50 := by
  simp [p1VelocityStep, FiniteElement.p1Step_def]

/-- Positivity of `p1VelocityStep L` when `0 < L`. -/
theorem p1VelocityStep_pos {L : ℝ} (hL : 0 < L) : 0 < p1VelocityStep L :=
  FiniteElement.p1Step_pos hL (Nat.succ_pos 49)

/-- The `i`-th uniform node (`i : Fin 51`) on `[0, L]` for the 50-cell `P₁` mesh. -/
def p1VelocityNode (L : ℝ) (hL : 0 < L) (i : Fin 51) : Set.Icc (0 : ℝ) L :=
  FiniteElement.p1Node 0 L hL 50 (Nat.succ_pos 49) i

/-- Definitional formula for `p1VelocityNode`. -/
theorem p1VelocityNode_def (L : ℝ) (hL : 0 < L) (i : Fin 51) :
    p1VelocityNode L hL i = FiniteElement.p1Node 0 L hL 50 (Nat.succ_pos 49) i := rfl

/-- The `i`-th continuous piecewise-linear hat basis function on the 50-cell mesh over `[0, L]`. -/
def p1VelocityHat (L : ℝ) (hL : 0 < L) (i : Fin 51) : C(Set.Icc (0 : ℝ) L, ℝ) :=
  FiniteElement.p1HatFun 0 L hL 50 (Nat.succ_pos 49) i

/-- Definitional formula for `p1VelocityHat`. -/
theorem p1VelocityHat_def (L : ℝ) (hL : 0 < L) (i : Fin 51) :
    p1VelocityHat L hL i = FiniteElement.p1HatFun 0 L hL 50 (Nat.succ_pos 49) i := rfl

/-- Partition of unity for the 50-cell `P₁` hat basis on `[0, L]`. -/
theorem sum_p1VelocityHat_eq_one (L : ℝ) (hL : 0 < L) (x : Set.Icc (0 : ℝ) L) :
    ∑ i : Fin 51, p1VelocityHat L hL i x = 1 :=
  FiniteElement.sum_p1HatFun_eq_one 0 L hL 50 (Nat.succ_pos 49) x

/-- The 51-dimensional `L²([0, L])` subspace spanned by the 50-cell `P₁` hat functions. -/
def p1VelocitySpace (L : ℝ) (hL : 0 < L) :
    Submodule ℝ (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) L))) :=
  FiniteElement.p1L2Submodule 0 L hL 50 (Nat.succ_pos 49)

/-- Exact dimension `51` of the 50-cell `P₁` velocity space on `[0, L]`. -/
theorem finrank_p1VelocitySpace (L : ℝ) (hL : 0 < L) :
    Module.finrank ℝ (p1VelocitySpace L hL) = 51 :=
  FiniteElement.finrank_p1L2Submodule 0 L hL 50 (Nat.succ_pos 49)

/-- Continuous `P₁` velocity reconstruction `∑ i, u i • p1VelocityHat L hL i` from a nodal vector
`u : EuclideanSpace ℝ (Fin 51)`. -/
def p1VelocityReconstruct (L : ℝ) (hL : 0 < L)
    (u : EuclideanSpace ℝ (Fin 51)) : C(Set.Icc (0 : ℝ) L, ℝ) :=
  ∑ i : Fin 51, u i • p1VelocityHat L hL i

/-- Definitional formula for `p1VelocityReconstruct`. -/
theorem p1VelocityReconstruct_def (L : ℝ) (hL : 0 < L)
    (u : EuclideanSpace ℝ (Fin 51)) :
    p1VelocityReconstruct L hL u = ∑ i : Fin 51, u i • p1VelocityHat L hL i := rfl

/-- Pointwise evaluation formula for `p1VelocityReconstruct`. -/
@[grind =]
theorem p1VelocityReconstruct_apply (L : ℝ) (hL : 0 < L)
    (u : EuclideanSpace ℝ (Fin 51)) (x : Set.Icc (0 : ℝ) L) :
    p1VelocityReconstruct L hL u x = ∑ i : Fin 51, u i * p1VelocityHat L hL i x := by
  simp [p1VelocityReconstruct_def, ContinuousMap.sum_apply, smul_eq_mul]

/-- Exact nodal recovery: `p1VelocityReconstruct L hL u` takes value `u i` at node `i`. -/
@[simp, grind =]
theorem p1VelocityReconstruct_apply_node (L : ℝ) (hL : 0 < L)
    (u : EuclideanSpace ℝ (Fin 51)) (i : Fin 51) :
    p1VelocityReconstruct L hL u (p1VelocityNode L hL i) = u i := by
  have hlag := FiniteElement.isCardinalLagrangeBasis_p1HatFun 0 L hL 50 (Nat.succ_pos 49)
  rw [p1VelocityReconstruct_apply,
    Finset.sum_eq_single i
      (fun j _ hji ↦ by
        rw [p1VelocityNode_def, p1VelocityHat_def, hlag.2 i j hji.symm, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    p1VelocityNode_def, p1VelocityHat_def, hlag.1 i, mul_one]

/-- Exact invariance under the `P₁` Lagrange interpolator on `[0, L]`. -/
theorem p1Interp_p1VelocityReconstruct (L : ℝ) (hL : 0 < L)
    (u : EuclideanSpace ℝ (Fin 51)) :
    FiniteElement.p1InterpCLM 0 L hL 50 (Nat.succ_pos 49)
      (p1VelocityReconstruct L hL u) = p1VelocityReconstruct L hL u := by
  ext x
  rw [FiniteElement.p1InterpCLM_apply_eval, p1VelocityReconstruct_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← p1VelocityNode_def, ← p1VelocityHat_def, p1VelocityReconstruct_apply_node]

/-- Injectivity of the nodal reconstruction map from `EuclideanSpace ℝ (Fin 51)` to
`C(Set.Icc 0 L, ℝ)`. -/
theorem p1VelocityReconstruct_injective (L : ℝ) (hL : 0 < L) :
    Function.Injective (p1VelocityReconstruct L hL) := by
  intro u v huv
  ext i
  have h := congrArg (fun f : C(Set.Icc (0 : ℝ) L, ℝ) ↦ f (p1VelocityNode L hL i)) huv
  rwa [p1VelocityReconstruct_apply_node, p1VelocityReconstruct_apply_node] at h

/-- Continuous linear evaluation functional `u ↦ p1VelocityReconstruct L hL u y` at any point
`y ∈ [0, L]`. -/
def p1VelocityEvalCLM (L : ℝ) (hL : 0 < L) (y : Set.Icc (0 : ℝ) L) :
    EuclideanSpace ℝ (Fin 51) →L[ℝ] ℝ :=
  ∑ i : Fin 51, p1VelocityHat L hL i y • PiLp.proj 2 (fun _ : Fin 51 ↦ ℝ) i

/-- Evaluation identity linking `p1VelocityEvalCLM` and `p1VelocityReconstruct`. -/
@[simp, grind =]
theorem p1VelocityEvalCLM_apply (L : ℝ) (hL : 0 < L) (y : Set.Icc (0 : ℝ) L)
    (u : EuclideanSpace ℝ (Fin 51)) :
    p1VelocityEvalCLM L hL y u = p1VelocityReconstruct L hL u y := by
  simp only [p1VelocityEvalCLM, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, PiLp.proj_apply,
    p1VelocityReconstruct_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact Fréchet derivative of the discrete 50-cell `P₁` velocity misfit functional
`u ↦ ∑ i, (uObs i - p1VelocityReconstruct L hL u (yGrid i))²`. -/
theorem hasFDerivAt_p1VelocityMisfit {M : ℕ} (L : ℝ) (hL : 0 < L)
    (uObs : Fin M → ℝ) (yGrid : Fin M → Set.Icc (0 : ℝ) L)
    (u : EuclideanSpace ℝ (Fin 51)) :
    HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 51) ↦
        ∑ i : Fin M, (uObs i - p1VelocityReconstruct L hL v (yGrid i)) ^ 2)
      (∑ i : Fin M,
        (-2 * (uObs i - p1VelocityReconstruct L hL u (yGrid i))) •
          p1VelocityEvalCLM L hL (yGrid i))
      u := by
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hev : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 51) ↦
      uObs i - p1VelocityEvalCLM L hL (yGrid i) v)
      (-p1VelocityEvalCLM L hL (yGrid i)) u := by
    simpa using (hasFDerivAt_const (uObs i) u).fun_sub
      (p1VelocityEvalCLM L hL (yGrid i)).hasFDerivAt
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2)
      (2 * (uObs i - p1VelocityEvalCLM L hL (yGrid i) u))
      (uObs i - p1VelocityEvalCLM L hL (yGrid i) u) := by
    simpa using hasDerivAt_pow 2 (uObs i - p1VelocityEvalCLM L hL (yGrid i) u)
  have hcomp := hsq.comp_hasFDerivAt u hev
  change HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 51) ↦
      (uObs i - p1VelocityEvalCLM L hL (yGrid i) v) ^ 2) _ u at hcomp
  have hfun : (fun v : EuclideanSpace ℝ (Fin 51) ↦
      (uObs i - p1VelocityEvalCLM L hL (yGrid i) v) ^ 2) =
      fun v ↦ (uObs i - p1VelocityReconstruct L hL v (yGrid i)) ^ 2 := by
    ext v; simp
  have hd_eq : (2 * (uObs i - p1VelocityEvalCLM L hL (yGrid i) u)) •
      (-p1VelocityEvalCLM L hL (yGrid i)) =
      (-2 * (uObs i - p1VelocityReconstruct L hL u (yGrid i))) •
        p1VelocityEvalCLM L hL (yGrid i) := by
    ext δu
    simp only [smul_apply, neg_apply, smul_eq_mul, p1VelocityEvalCLM_apply]
    ring
  rwa [hfun, hd_eq] at hcomp

/-- End-to-end discrete adjoint gradient theorem for `velocityMisfitLoss` over `N` steady
50-cell `P₁` Galerkin solutions on `[0, L]`. -/
theorem hasFDerivAt_p1DiscreteVelocityLoss {N M : ℕ} {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (L : ℝ) (hL : 0 < L)
    (uObs : Fin N → Fin M → ℝ) (yGrid : Fin M → Set.Icc (0 : ℝ) L)
    {u : Fin N → Θ → EuclideanSpace ℝ (Fin 51)}
    {R : Fin N → EuclideanSpace ℝ (Fin 51) → Θ → EuclideanSpace ℝ (Fin 51)}
    {θ₀ : Θ}
    {u' : Fin N → Θ →L[ℝ] EuclideanSpace ℝ (Fin 51)}
    {duR : Fin N → EuclideanSpace ℝ (Fin 51) →L[ℝ] EuclideanSpace ℝ (Fin 51)}
    {dθR : Fin N → Θ →L[ℝ] EuclideanSpace ℝ (Fin 51)}
    {adj : Fin N → EuclideanSpace ℝ (Fin 51)}
    (hRes : ∀ k θ, R k (u k θ) θ = 0)
    (hu : ∀ k, HasFDerivAt (u k) (u' k) θ₀)
    (hR : ∀ k, HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin 51) × Θ ↦ R k p.1 p.2)
      ((duR k).coprod (dθR k)) (u k θ₀, θ₀))
    (hadj : ∀ k (δu : EuclideanSpace ℝ (Fin 51)),
      ⟪adj k, duR k δu⟫_ℝ =
        ∑ i : Fin M,
          (-2 * (uObs k i - p1VelocityReconstruct L hL (u k θ₀) (yGrid i))) *
            p1VelocityReconstruct L hL δu (yGrid i)) :
    HasFDerivAt
      (fun θ ↦ velocityMisfitLoss uObs
        (fun k y ↦
          if hy : y ∈ Set.Icc (0 : ℝ) L then
            p1VelocityReconstruct L hL (u k θ) ⟨y, hy⟩
          else 0)
        (fun i ↦ (yGrid i : ℝ)))
      (-((1 / (N : ℝ)) • ∑ k : Fin N, (innerSL ℝ (adj k)).comp (dθR k)))
      θ₀ := by
  let g : Fin N → EuclideanSpace ℝ (Fin 51) → ℝ := fun k v ↦
    ∑ i : Fin M, (uObs k i - p1VelocityReconstruct L hL v (yGrid i)) ^ 2
  let g' : Fin N → EuclideanSpace ℝ (Fin 51) →L[ℝ] ℝ := fun k ↦
    ∑ i : Fin M,
      (-2 * (uObs k i - p1VelocityReconstruct L hL (u k θ₀) (yGrid i))) •
        p1VelocityEvalCLM L hL (yGrid i)
  have hg : ∀ k, HasFDerivAt (g k) (g' k) (u k θ₀) :=
    fun k ↦ hasFDerivAt_p1VelocityMisfit L hL (uObs k) yGrid (u k θ₀)
  have hadj' : ∀ k (δu : EuclideanSpace ℝ (Fin 51)), ⟪adj k, duR k δu⟫_ℝ = g' k δu := by
    intro k δu
    rw [hadj k δu]
    simp only [g', FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, p1VelocityEvalCLM_apply]
  have hmain := hasFDerivAt_multiExperimentObjective hRes hu hR hg hadj'
  have hloss_eq : (fun θ ↦ (1 / (N : ℝ)) * ∑ k : Fin N, g k (u k θ)) =
      fun θ ↦ velocityMisfitLoss uObs
        (fun k y ↦
          if hy : y ∈ Set.Icc (0 : ℝ) L then
            p1VelocityReconstruct L hL (u k θ) ⟨y, hy⟩
          else 0)
        (fun i ↦ (yGrid i : ℝ)) := by
    ext θ
    simp only [velocityMisfitLoss_def, g]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hy : (yGrid i : ℝ) ∈ Set.Icc (0 : ℝ) L := (yGrid i).2
    simp [hy]
  rwa [hloss_eq] at hmain

end UniformP1Mesh50

end Papers.arxiv_2511_10452

end
