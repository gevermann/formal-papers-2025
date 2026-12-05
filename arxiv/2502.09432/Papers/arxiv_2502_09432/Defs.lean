module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Non-Rectangular $L_p$ Robust Markov Decision Processes

This module defines the standing finite-state, finite-action discounted Markov Decision Process
(MDP) and robust MDP objects from Sections 2–3 and Appendices A and C of
*Dual Formulation for Non-Rectangular $L_p$ Robust Markov Decision Processes* (`arXiv:2502.09432`),
and establishes their fundamental linear-algebraic and monotonicity properties under standard Lean
axioms.

## Main definitions

- `IsProbDist`, `IsTransitionKernel`, `IsPolicy`: probability simplices, transition kernels, and
  stationary randomized policies.
- `policyKernel`, `policyAvg`, `occupancyMatrix`, `valueFn`, `occMeasure`, `returnVal`, `qFn`:
  induced Markov matrix $P^\pi$, policy averaging operator $H^\pi$, fundamental occupancy matrix
  $D^\pi_P = (I - \gamma P^\pi)^{-1}$, value function $v^\pi_P$, occupation measure $d^\pi_P$,
  expected return $J^\pi_P$, and state-action value function $Q^\pi_P$.
- `robustReturn`, `optRobustReturn`: robust policy return $J^\pi_{\mathcal{U}}$ and optimal robust
  return $J^*_{\mathcal{U}}$.
- `lpNorm`, `gstd`: finite-dimensional $L_p$ norm (backed by Mathlib's `WithLp`) and generalized
  $q$-standard deviation $\sigma_q(v) = \inf_{w \in \mathbb{R}} \|v - w\mathbf{1}\|_q$.
- `saRectSet`, `sRectSet`, `nonRectSet`, `ValidUncertaintySet`, `pertDirSet`, `radiusBallSet`,
  `sRadiusBallSet`: `sa`-rectangular, `s`-rectangular, and non-rectangular $L_p$ uncertainty sets
  and dual feasible sets $\mathcal{K}, \mathcal{B}$.

## Main results

- `policyKernel_mem_rowStochastic`: $P^\pi$ is row-stochastic (`Matrix.rowStochastic`).
- `isUnit_one_sub_smul_of_rowStochastic`: $I - \gamma M$ is invertible for row-stochastic $M$ and
  $0 \le \gamma < 1$.
- `inv_one_sub_smul_nonneg`, `sum_inv_one_sub_smul_row`: entrywise nonnegativity and exact row
  sums $(1 - \gamma)^{-1}$ of $(I - \gamma M)^{-1}$.
- `valueFn_eq_bellman`, `valueFn_unique`: Bellman fixed-point characterization of $v^\pi_P$.
- `occMeasure_flow_conservation`: dual flow-conservation constraint for $d^\pi_P$.
- `returnVal_sub_eq_sum_qFn`: exact Performance Difference Lemma for discounted MDPs.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_09432

section BasicDefs

variable {ι S A : Type*}

/-- A real-valued vector on a finite type `ι` lies in the probability simplex `Δ_ι` if it is
entrywise nonnegative and sums to `1`. -/
def IsProbDist [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- A transition kernel `P : S → A → S → ℝ` maps every state-action pair `(s, a)` to a
probability distribution over next states `S`. -/
def IsTransitionKernel [Fintype S] (P : S → A → S → ℝ) : Prop :=
  ∀ s a, IsProbDist (P s a)

/-- A stationary randomized policy `π : S → A → ℝ` maps every state `s` to a probability
distribution over actions `A`. -/
def IsPolicy [Fintype A] (π : S → A → ℝ) : Prop :=
  ∀ s, IsProbDist (π s)

/-- The set of all valid stationary policies `Π = (Δ_A)^S`. -/
def policySet (S A : Type*) [Fintype A] : Set (S → A → ℝ) :=
  {π | IsPolicy π}

/-- The policy-induced transition matrix `P^π(s, s') = ∑ a, π(a|s) P(s'|s, a)`. -/
def policyKernel [Fintype A] (P : S → A → S → ℝ) (π : S → A → ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a, π s a * P s a s'

/-- The policy averaging operator `(H^π x)(s) = ∑ a, π(a|s) x(s, a)`. -/
def policyAvg [Fintype A] (π : S → A → ℝ) (x : S → A → ℝ) : S → ℝ :=
  fun s ↦ ∑ a, π s a * x s a

/-- The occupancy (fundamental) matrix `D^π_P = (I - γ P^π)⁻¹`. -/
noncomputable def occupancyMatrix [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (γ : ℝ) : Matrix S S ℝ :=
  (1 - γ • policyKernel P π)⁻¹

/-- The value function `v^π_{P, R} = D^π_P R^π`. -/
noncomputable def valueFn [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) : S → ℝ :=
  occupancyMatrix P π γ *ᵥ policyAvg π R

/-- The discounted state occupation measure `d^π_{P, μ} = μᵀ D^π_P`. -/
noncomputable def occMeasure [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) : S → ℝ :=
  μ ᵥ* occupancyMatrix P π γ

/-- The expected discounted return `J^π_P = ⟨μ, v^π_P⟩`. -/
noncomputable def returnVal [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) : ℝ :=
  μ ⬝ᵥ valueFn P R π γ

/-- The state-action value function `Q^π_{P, R}(s, a) = R(s, a) + γ ⟨P(·|s, a), v^π_{P, R}⟩`. -/
noncomputable def qFn [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (s : S) (a : A) : ℝ :=
  R s a + γ * (P s a ⬝ᵥ valueFn P R π γ)

/-- The robust return of policy `π` over an uncertainty set `U`: `J^π_U = inf_{P ∈ U} J^π_P`. -/
noncomputable def robustReturn [Fintype S] [DecidableEq S] [Fintype A]
    (U : Set (S → A → S → ℝ)) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) : ℝ :=
  sInf ((fun P ↦ returnVal P R π γ μ) '' U)

/-- The optimal robust return over stationary policies: `J*_U = sup_{π ∈ Π} J^π_U`. -/
noncomputable def optRobustReturn [Fintype S] [DecidableEq S] [Fintype A]
    (U : Set (S → A → S → ℝ)) (R : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) : ℝ :=
  sSup ((fun π ↦ robustReturn U R π γ μ) '' {π | IsPolicy π})

/-- The finite-dimensional `L_p` norm of a vector `v : ι → ℝ`, defined via Mathlib's `WithLp`. -/
noncomputable def lpNorm [Fintype ι] (p : ℝ≥0∞) (v : ι → ℝ) : ℝ :=
  ‖WithLp.toLp p v‖

/-- The generalized `q`-standard deviation (GSTD) `σ_q(v) = inf_{w ∈ ℝ} ‖v - w 1‖_q`. -/
noncomputable def gstd [Fintype S] (q : ℝ≥0∞) (v : S → ℝ) : ℝ :=
  sInf (Set.range fun w : ℝ ↦ lpNorm q (fun s ↦ v s - w))

/-- A transition kernel `P` satisfies the simplex row-sum constraint if `∑ s', P s a s' = 1` for
every `(s, a)`. -/
def HasUnitRowSums [Fintype S] (P : S → A → S → ℝ) : Prop :=
  ∀ s a, ∑ s', P s a s' = 1

/-- Every kernel in the uncertainty set `U` is a valid transition kernel (nonnegative entries and
unit row sums), formalizing the standing small-radius validity condition of Sections 2–3. -/
def ValidUncertaintySet [Fintype S] (U : Set (S → A → S → ℝ)) : Prop :=
  ∀ P ∈ U, IsTransitionKernel P

/-- The `sa`-rectangular `L_p` uncertainty set centered at nominal kernel `Phat` with radius vector
`β : S → A → ℝ`: `{P | ∑ s', P s a s' = 1 ∧ ‖P s a - Phat s a‖_p ≤ β s a}`. -/
def saRectSet [Fintype S] (Phat : S → A → S → ℝ) (p : ℝ≥0∞) (β : S → A → ℝ) :
    Set (S → A → S → ℝ) :=
  {P | HasUnitRowSums P ∧ ∀ s a, lpNorm p (fun s' ↦ P s a s' - Phat s a s') ≤ β s a}

/-- The `s`-rectangular `L_p` uncertainty set centered at `Phat` with state radius vector
`β : S → ℝ`: `{P | ∑ s', P s a s' = 1 ∧ ∀ s, ‖P s - Phat s‖_p ≤ β s}`. -/
def sRectSet [Fintype S] [Fintype A] (Phat : S → A → S → ℝ) (p : ℝ≥0∞) (β : S → ℝ) :
    Set (S → A → S → ℝ) :=
  {P | HasUnitRowSums P ∧
    ∀ s, lpNorm p (fun as' : A × S ↦ P s as'.1 as'.2 - Phat s as'.1 as'.2) ≤ β s}

/-- The non-rectangular `L_p` uncertainty set centered at `Phat` with global radius `β : ℝ`:
`{P | ∑ s', P s a s' = 1 ∧ ‖P - Phat‖_p ≤ β}`. -/
def nonRectSet [Fintype S] [Fintype A] (Phat : S → A → S → ℝ) (p : ℝ≥0∞) (β : ℝ) :
    Set (S → A → S → ℝ) :=
  {P | HasUnitRowSums P ∧
    lpNorm p (fun sas' : (S × A) × S ↦ P sas'.1.1 sas'.1.2 sas'.2 -
      Phat sas'.1.1 sas'.1.2 sas'.2) ≤ β}

/-- The adversarial perturbation direction set `K_p = {k : S → ℝ | ‖k‖_p ≤ 1 ∧ ∑ s, k s = 0}`. -/
def pertDirSet [Fintype S] (p : ℝ≥0∞) : Set (S → ℝ) :=
  {k | lpNorm p k ≤ 1 ∧ ∑ s, k s = 0}

/-- The nonnegative `L_p` radius ball `B_p(β) = {b : S → A → ℝ | b ≥ 0 ∧ ‖b‖_p ≤ β}`. -/
def radiusBallSet [Fintype S] [Fintype A] (p : ℝ≥0∞) (β : ℝ) : Set (S → A → ℝ) :=
  {b | (∀ s a, 0 ≤ b s a) ∧ lpNorm p (fun sa : S × A ↦ b sa.1 sa.2) ≤ β}

/-- The `s`-rectangular nonnegative radius set
`B^s_p(β) = {b : S → A → ℝ | b ≥ 0 ∧ ∀ s, ‖b s‖_p ≤ β s}`. -/
def sRadiusBallSet [Fintype A] (p : ℝ≥0∞) (β : S → ℝ) : Set (S → A → ℝ) :=
  {b | (∀ s a, 0 ≤ b s a) ∧ ∀ s, lpNorm p (b s) ≤ β s}

/-- Rank-one perturbation kernel `(Phat - b kᵀ)(s'|s, a) = Phat(s'|s, a) - b(s, a) * k(s')`. -/
def rankOneKernel (Phat : S → A → S → ℝ) (b : S → A → ℝ) (k : S → ℝ) : S → A → S → ℝ :=
  fun s a s' ↦ Phat s a s' - b s a * k s'

end BasicDefs

section BasicAPI

variable {ι S A : Type*}

/-- Every entry of a probability distribution is at most `1`. -/
theorem IsProbDist.le_one [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) (i : ι) : p i ≤ 1 := by
  calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
    _ = 1 := hp.2

/-- Characterization of `IsProbDist`. -/
theorem isProbDist_iff [Fintype ι] {p : ι → ℝ} :
    IsProbDist p ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 :=
  Iff.rfl

/-- Characterization of `IsTransitionKernel`. -/
theorem isTransitionKernel_iff [Fintype S] {P : S → A → S → ℝ} :
    IsTransitionKernel P ↔ ∀ s a, IsProbDist (P s a) :=
  Iff.rfl

/-- Characterization of `IsPolicy`. -/
theorem isPolicy_iff [Fintype A] {π : S → A → ℝ} :
    IsPolicy π ↔ ∀ s, IsProbDist (π s) :=
  Iff.rfl

/-- Membership in `policySet`. -/
theorem mem_policySet [Fintype A] {π : S → A → ℝ} :
    π ∈ policySet S A ↔ IsPolicy π :=
  Iff.rfl

/-- Characterization of `HasUnitRowSums`. -/
theorem hasUnitRowSums_iff [Fintype S] {P : S → A → S → ℝ} :
    HasUnitRowSums P ↔ ∀ s a, ∑ s', P s a s' = 1 :=
  Iff.rfl

/-- Characterization of `ValidUncertaintySet`. -/
theorem validUncertaintySet_iff [Fintype S] {U : Set (S → A → S → ℝ)} :
    ValidUncertaintySet U ↔ ∀ P ∈ U, IsTransitionKernel P :=
  Iff.rfl

/-- Membership in `saRectSet`. -/
theorem mem_saRectSet [Fintype S] {Phat : S → A → S → ℝ} {p : ℝ≥0∞} {β : S → A → ℝ}
    {P : S → A → S → ℝ} :
    P ∈ saRectSet Phat p β ↔
      HasUnitRowSums P ∧ ∀ s a, lpNorm p (fun s' ↦ P s a s' - Phat s a s') ≤ β s a :=
  Iff.rfl

/-- Membership in `sRectSet`. -/
theorem mem_sRectSet [Fintype S] [Fintype A] {Phat : S → A → S → ℝ} {p : ℝ≥0∞} {β : S → ℝ}
    {P : S → A → S → ℝ} :
    P ∈ sRectSet Phat p β ↔
      HasUnitRowSums P ∧
      ∀ s, lpNorm p (fun as' : A × S ↦ P s as'.1 as'.2 - Phat s as'.1 as'.2) ≤ β s :=
  Iff.rfl

/-- Membership in `nonRectSet`. -/
theorem mem_nonRectSet [Fintype S] [Fintype A] {Phat : S → A → S → ℝ} {p : ℝ≥0∞} {β : ℝ}
    {P : S → A → S → ℝ} :
    P ∈ nonRectSet Phat p β ↔
      HasUnitRowSums P ∧
      lpNorm p (fun sas' : (S × A) × S ↦ P sas'.1.1 sas'.1.2 sas'.2 -
        Phat sas'.1.1 sas'.1.2 sas'.2) ≤ β :=
  Iff.rfl

/-- Membership in `pertDirSet`. -/
theorem mem_pertDirSet [Fintype S] {p : ℝ≥0∞} {k : S → ℝ} :
    k ∈ pertDirSet p ↔ lpNorm p k ≤ 1 ∧ ∑ s, k s = 0 :=
  Iff.rfl

/-- Membership in `radiusBallSet`. -/
theorem mem_radiusBallSet [Fintype S] [Fintype A] {p : ℝ≥0∞} {β : ℝ} {b : S → A → ℝ} :
    b ∈ radiusBallSet p β ↔
      (∀ s a, 0 ≤ b s a) ∧ lpNorm p (fun sa : S × A ↦ b sa.1 sa.2) ≤ β :=
  Iff.rfl

/-- Membership in `sRadiusBallSet`. -/
theorem mem_sRadiusBallSet [Fintype A] {p : ℝ≥0∞} {β : S → ℝ} {b : S → A → ℝ} :
    b ∈ sRadiusBallSet p β ↔ (∀ s a, 0 ≤ b s a) ∧ ∀ s, lpNorm p (b s) ≤ β s :=
  Iff.rfl

/-- Entrywise evaluation of `rankOneKernel`. -/
@[simp]
theorem rankOneKernel_apply (Phat : S → A → S → ℝ) (b : S → A → ℝ) (k : S → ℝ)
    (s : S) (a : A) (s' : S) :
    rankOneKernel Phat b k s a s' = Phat s a s' - b s a * k s' := by
  rfl

/-- Characterization of `gstd` as an infimum over constant shifts. -/
theorem gstd_eq_sInf [Fintype S] (q : ℝ≥0∞) (v : S → ℝ) :
    gstd q v = sInf (Set.range fun w : ℝ ↦ lpNorm q (fun s ↦ v s - w)) := by
  rfl

/-- Characterization of `robustReturn` as an infimum over `U`. -/
theorem robustReturn_eq_sInf [Fintype S] [DecidableEq S] [Fintype A]
    (U : Set (S → A → S → ℝ)) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) :
    robustReturn U R π γ μ = sInf ((fun P ↦ returnVal P R π γ μ) '' U) := by
  rfl

/-- Characterization of `optRobustReturn` as a supremum over policies. -/
theorem optRobustReturn_eq_sSup [Fintype S] [DecidableEq S] [Fintype A]
    (U : Set (S → A → S → ℝ)) (R : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) :
    optRobustReturn U R γ μ =
      sSup ((fun π ↦ robustReturn U R π γ μ) '' {π | IsPolicy π}) := by
  rfl

/-- Formula for `occupancyMatrix`. -/
theorem occupancyMatrix_eq_inv [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (γ : ℝ) :
    occupancyMatrix P π γ = (1 - γ • policyKernel P π)⁻¹ := by
  rfl

/-- Formula for `valueFn`. -/
theorem valueFn_eq_mulVec [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) :
    valueFn P R π γ = occupancyMatrix P π γ *ᵥ policyAvg π R := by
  rfl

/-- Formula for `occMeasure`. -/
theorem occMeasure_eq_vecMul [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) :
    occMeasure P π γ μ = μ ᵥ* occupancyMatrix P π γ := by
  rfl

/-- Formula for `returnVal`. -/
theorem returnVal_eq_dot [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) :
    returnVal P R π γ μ = μ ⬝ᵥ valueFn P R π γ := by
  rfl

/-- Formula for `qFn`. -/
theorem qFn_eq [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (π : S → A → ℝ) (γ : ℝ) (s : S) (a : A) :
    qFn P R π γ s a = R s a + γ * (P s a ⬝ᵥ valueFn P R π γ) := by
  rfl

/-- Every valid transition kernel has unit row sums. -/
theorem IsTransitionKernel.hasUnitRowSums [Fintype S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) : HasUnitRowSums P :=
  fun s a ↦ (hP s a).2

/-- Entrywise expansion of the policy-induced transition matrix `P^π`. -/
@[simp]
theorem policyKernel_apply [Fintype A] (P : S → A → S → ℝ) (π : S → A → ℝ) (s s' : S) :
    policyKernel P π s s' = ∑ a, π s a * P s a s' := by
  rfl

/-- Pointwise evaluation of the policy averaging operator `H^π`. -/
@[simp]
theorem policyAvg_apply [Fintype A] (π : S → A → ℝ) (x : S → A → ℝ) (s : S) :
    policyAvg π x s = ∑ a, π s a * x s a := by
  rfl

/-- `policyAvg π` is additive in the state-action vector. -/
theorem policyAvg_add [Fintype A] (π : S → A → ℝ) (x y : S → A → ℝ) :
    policyAvg π (fun s a ↦ x s a + y s a) = policyAvg π x + policyAvg π y := by
  ext s
  simp [policyAvg, mul_add, Finset.sum_add_distrib]

/-- `policyAvg π` commutes with scalar multiplication. -/
theorem policyAvg_smul [Fintype A] (π : S → A → ℝ) (c : ℝ) (x : S → A → ℝ) :
    policyAvg π (fun s a ↦ c * x s a) = c • policyAvg π x := by
  ext s
  simp only [policyAvg, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- `policyAvg π` preserves nonnegativity when `π` is a valid policy. -/
theorem policyAvg_nonneg [Fintype A] {π : S → A → ℝ} (hπ : IsPolicy π) {x : S → A → ℝ}
    (hx : ∀ s a, 0 ≤ x s a) (s : S) : 0 ≤ policyAvg π x s :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ((hπ s).1 a) (hx s a)

/-- `policyKernel` of a rank-one perturbation `Phat - b kᵀ` equals `Phat^π - b^π kᵀ`. -/
theorem policyKernel_rankOneKernel [Fintype A] (Phat : S → A → S → ℝ) (b : S → A → ℝ)
    (k : S → ℝ) (π : S → A → ℝ) :
    policyKernel (rankOneKernel Phat b k) π =
      policyKernel Phat π - Matrix.vecMulVec (policyAvg π b) k := by
  ext s s'
  simp only [policyKernel_apply, rankOneKernel, Matrix.sub_apply, Matrix.vecMulVec_apply,
    policyAvg_apply, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- The policy-induced transition matrix `P^π` is row-stochastic whenever `P` is a transition
kernel and `π` is a valid policy. -/
theorem policyKernel_mem_rowStochastic [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {π : S → A → ℝ} (hP : IsTransitionKernel P) (hπ : IsPolicy π) :
    policyKernel P π ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun s s' ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg ((hπ s).1 a) ((hP s a).1 s'),
    fun s ↦ ?_⟩
  simp only [policyKernel_apply]
  rw [Finset.sum_comm]
  calc ∑ a, ∑ s', π s a * P s a s'
      = ∑ a, π s a * ∑ s', P s a s' := by
          refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ a, π s a := by
          refine Finset.sum_congr rfl fun a _ ↦ by rw [(hP s a).2, mul_one]
    _ = 1 := (hπ s).2

/-- The `L_p` norm is always nonnegative for `1 ≤ p`. -/
theorem lpNorm_nonneg [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ι → ℝ) : 0 ≤ lpNorm p v :=
  norm_nonneg (WithLp.toLp p v)

/-- `lpNorm` of the zero vector is `0` for `1 ≤ p`. -/
@[simp]
theorem lpNorm_zero [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] : lpNorm p (0 : ι → ℝ) = 0 := by
  change ‖(0 : PiLp p (fun _ : ι ↦ ℝ))‖ = 0
  exact norm_zero

/-- `lpNorm` is invariant under negation for `1 ≤ p`. -/
@[simp]
theorem lpNorm_neg [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ι → ℝ) :
    lpNorm p (-v) = lpNorm p v := by
  change ‖-(WithLp.toLp p v : PiLp p (fun _ : ι ↦ ℝ))‖ =
    ‖(WithLp.toLp p v : PiLp p (fun _ : ι ↦ ℝ))‖
  exact norm_neg _

/-- `lpNorm` is positively homogeneous for `1 ≤ p`. -/
theorem lpNorm_smul [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ) (v : ι → ℝ) :
    lpNorm p (c • v) = |c| * lpNorm p v := by
  change ‖c • (WithLp.toLp p v : PiLp p (fun _ : ι ↦ ℝ))‖ =
    |c| * ‖(WithLp.toLp p v : PiLp p (fun _ : ι ↦ ℝ))‖
  rw [norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `lpNorm` when `1 ≤ p`. -/
theorem lpNorm_add_le [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] (u v : ι → ℝ) :
    lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v :=
  norm_add_le (WithLp.toLp p u) (WithLp.toLp p v)

/-- Formula for `lpNorm p` when `0 < p < ∞`. -/
theorem lpNorm_eq_sum [Fintype ι] {p : ℝ≥0∞} (hp : 0 < p.toReal) (v : ι → ℝ) :
    lpNorm p v = (∑ i, |v i| ^ p.toReal) ^ (1 / p.toReal) := by
  unfold lpNorm
  rw [PiLp.norm_eq_sum hp]
  simp only [Real.norm_eq_abs]

/-- Formula for `lpNorm 1`. -/
theorem lpNorm_one [Fintype ι] (v : ι → ℝ) : lpNorm 1 v = ∑ i, |v i| := by
  unfold lpNorm
  rw [PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs]

/-- Formula for `lpNorm 2`. -/
theorem lpNorm_two [Fintype ι] (v : ι → ℝ) : lpNorm 2 v = √(∑ i, |v i| ^ 2) := by
  unfold lpNorm
  rw [PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs]

/-- Squared `L_2` norm equals the sum of squares. -/
theorem lpNorm_two_sq [Fintype ι] (v : ι → ℝ) : lpNorm 2 v ^ 2 = ∑ i, v i ^ 2 := by
  rw [lpNorm_two, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [sq_abs]

/-- Formula for `lpNorm ∞`. -/
theorem lpNorm_top [Fintype ι] (v : ι → ℝ) : lpNorm ∞ v = ⨆ i, |v i| := by
  unfold lpNorm
  rw [PiLp.norm_eq_ciSup]
  simp only [Real.norm_eq_abs]

/-- Every coordinate satisfies `|v i| ≤ lpNorm p v` for `1 ≤ p`. -/
theorem abs_le_lpNorm [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : ι → ℝ) (i : ι) :
    |v i| ≤ lpNorm p v := by
  simpa [lpNorm, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp p v) i

/-- `lpNorm p v = 0 ↔ v = 0` for `1 ≤ p`. -/
theorem lpNorm_eq_zero_iff [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {v : ι → ℝ} :
    lpNorm p v = 0 ↔ v = 0 := by
  unfold lpNorm
  rw [norm_eq_zero]
  exact WithLp.toLp_eq_zero p

/-- `lpNorm p` is continuous on `ι → ℝ` for `1 ≤ p`. -/
@[fun_prop]
theorem continuous_lpNorm [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (lpNorm (ι := ι) p) := by
  unfold lpNorm
  exact continuous_norm.comp (PiLp.continuous_toLp p (fun _ : ι ↦ ℝ))

/-- `lpNorm` of a product `(a, b) ↦ u a * v b` factors as `lpNorm p u * lpNorm p v` for `1 ≤ p`. -/
theorem lpNorm_mul_prod {α β : Type*} [Fintype α] [Fintype β] {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]
    (u : α → ℝ) (v : β → ℝ) :
    lpNorm p (fun ab : α × β ↦ u ab.1 * v ab.2) = lpNorm p u * lpNorm p v := by
  by_cases hp_top : p = ∞
  · subst hp_top
    rw [lpNorm_top, lpNorm_top, lpNorm_top]
    by_cases hα : Nonempty α
    · by_cases hβ : Nonempty β
      · have hbu : BddAbove (Set.range fun a : α ↦ |u a|) := (Set.finite_range _).bddAbove
        have hbv : BddAbove (Set.range fun b : β ↦ |v b|) := (Set.finite_range _).bddAbove
        have hbdd : BddAbove (Set.range fun ab : α × β ↦ |u ab.1 * v ab.2|) :=
          (Set.finite_range _).bddAbove
        apply le_antisymm
        · refine ciSup_le fun ab ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (le_ciSup hbu ab.1) (le_ciSup hbv ab.2) (abs_nonneg _)
            (le_ciSup_of_le hbu hα.some (abs_nonneg _))
        · obtain ⟨a₀, ha₀⟩ := Finite.exists_max (fun a ↦ |u a|)
          obtain ⟨b₀, hb₀⟩ := Finite.exists_max (fun b ↦ |v b|)
          have hsu : ⨆ a, |u a| = |u a₀| := le_antisymm (ciSup_le ha₀) (le_ciSup hbu a₀)
          have hsv : ⨆ b, |v b| = |v b₀| := le_antisymm (ciSup_le hb₀) (le_ciSup hbv b₀)
          rw [hsu, hsv, ← abs_mul]
          exact le_ciSup hbdd (a₀, b₀)
      · have : IsEmpty β := not_nonempty_iff.mp hβ
        have : IsEmpty (α × β) := inferInstance
        simp
    · have : IsEmpty α := not_nonempty_iff.mp hα
      have : IsEmpty (α × β) := inferInstance
      simp
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hp1.out)) hp_top
    rw [lpNorm_eq_sum hp_pos, lpNorm_eq_sum hp_pos, lpNorm_eq_sum hp_pos]
    have hsum :
        ∑ ab : α × β, |u ab.1 * v ab.2| ^ p.toReal =
          (∑ a : α, |u a| ^ p.toReal) * (∑ b : β, |v b| ^ p.toReal) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [hsum, Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

end BasicAPI

section FundamentalMatrix

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- For any row-stochastic matrix `M` and discount factor `0 ≤ γ < 1`, the matrix `I - γ M` is
invertible (`IsUnit`). -/
theorem isUnit_one_sub_smul_of_rowStochastic {M : Matrix S S ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsUnit (1 - γ • M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hne : Nonempty S := by
    by_contra h
    have : IsEmpty S := not_nonempty_iff.mp h
    exact hx_ne (Subsingleton.elim x 0)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i : S ↦ |x i|)
  have hxi : x i₀ = γ * ∑ j, M i₀ j * x j := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hx0
    have h := congr_fun hx0 i₀
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.mulVec, dotProduct] at h
    linarith
  have hle : |x i₀| ≤ γ * |x i₀| := by
    calc |x i₀|
        = |γ * ∑ j, M i₀ j * x j| := by rw [hxi]
      _ = γ * |∑ j, M i₀ j * x j| := by rw [abs_mul, abs_of_nonneg hγ0]
      _ ≤ γ * ∑ j, |M i₀ j * x j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hγ0
      _ ≤ γ * ∑ j, M i₀ j * |x i₀| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hγ0
          rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hM)]
          exact mul_le_mul_of_nonneg_left (hi₀ j) (Matrix.nonneg_of_mem_rowStochastic hM)
      _ = γ * ((∑ j, M i₀ j) * |x i₀|) := by rw [Finset.sum_mul]
      _ = γ * |x i₀| := by rw [Matrix.sum_row_of_mem_rowStochastic hM i₀, one_mul]
  have h0 : |x i₀| = 0 := by nlinarith [abs_nonneg (x i₀)]
  apply hx_ne
  ext i
  have : |x i| ≤ 0 := h0 ▸ hi₀ i
  exact abs_nonpos_iff.mp this

/-- If `x - γ M x ≥ 0` entrywise for row-stochastic `M` and `0 ≤ γ < 1`, then `x ≥ 0` entrywise. -/
theorem nonneg_of_sub_smul_mulVec_nonneg {M : Matrix S S ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : S → ℝ}
    (hx : ∀ i, 0 ≤ ((1 - γ • M) *ᵥ x) i) (i : S) : 0 ≤ x i := by
  have : Nonempty S := ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min x
  have hrow : γ * ∑ j, M i₀ j * x j ≤ x i₀ := by
    have h := hx i₀
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h
    linarith
  have hge : γ * x i₀ ≤ x i₀ := by
    calc γ * x i₀
        = γ * ((∑ j, M i₀ j) * x i₀) := by rw [Matrix.sum_row_of_mem_rowStochastic hM i₀, one_mul]
      _ = γ * ∑ j, M i₀ j * x i₀ := by rw [Finset.sum_mul]
      _ ≤ γ * ∑ j, M i₀ j * x j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀ j) (Matrix.nonneg_of_mem_rowStochastic hM)) hγ0
      _ ≤ x i₀ := hrow
  have h0 : 0 ≤ x i₀ := by nlinarith
  exact le_trans h0 (hi₀ i)

/-- Every entry of `(I - γ M)⁻¹` is nonnegative for row-stochastic `M` and `0 ≤ γ < 1`. -/
theorem inv_one_sub_smul_nonneg {M : Matrix S S ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (i j : S) :
    0 ≤ (1 - γ • M)⁻¹ i j := by
  have hu : IsUnit (1 - γ • M) := isUnit_one_sub_smul_of_rowStochastic hM hγ0 hγ1
  have hmul : (1 - γ • M) * (1 - γ • M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  let x : S → ℝ := (1 - γ • M)⁻¹ *ᵥ Pi.single j 1
  have hx : ∀ k, 0 ≤ ((1 - γ • M) *ᵥ x) k := by
    intro k
    change 0 ≤ ((1 - γ • M) *ᵥ ((1 - γ • M)⁻¹ *ᵥ Pi.single j 1)) k
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  have hnn := nonneg_of_sub_smul_mulVec_nonneg hM hγ0 hγ1 hx i
  simpa [x, Matrix.mulVec_single] using hnn

/-- Each row of `(I - γ M)⁻¹` sums to `(1 - γ)⁻¹` for row-stochastic `M` and `0 ≤ γ < 1`. -/
theorem sum_inv_one_sub_smul_row {M : Matrix S S ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (i : S) :
    ∑ j, (1 - γ • M)⁻¹ i j = (1 - γ)⁻¹ := by
  have hu : IsUnit (1 - γ • M) := isUnit_one_sub_smul_of_rowStochastic hM hγ0 hγ1
  have hmul : (1 - γ • M)⁻¹ * (1 - γ • M) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have h1 : (1 - γ • M) *ᵥ (fun _ : S ↦ (1 - γ)⁻¹) = (1 : S → ℝ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hM k, one_mul]
    have hne : 1 - γ ≠ 0 := by linarith
    field_simp
  have h2 : (1 - γ • M)⁻¹ *ᵥ (1 : S → ℝ) = fun _ : S ↦ (1 - γ)⁻¹ := by
    rw [← h1, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct] using congr_fun h2 i

/-- For any transition kernel `P`, policy `π`, and `0 ≤ γ < 1`, `I - γ P^π` is invertible. -/
theorem isUnit_one_sub_smul_policyKernel [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsUnit (1 - γ • policyKernel P π) :=
  isUnit_one_sub_smul_of_rowStochastic (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1

/-- Left inverse identity `D^π_P (I - γ P^π) = I`. -/
theorem occupancyMatrix_mul_one_sub [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    occupancyMatrix P π γ * (1 - γ • policyKernel P π) = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_policyKernel hP hπ hγ0 hγ1))

/-- Right inverse identity `(I - γ P^π) D^π_P = I`. -/
theorem one_sub_mul_occupancyMatrix [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 - γ • policyKernel P π) * occupancyMatrix P π γ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_policyKernel hP hπ hγ0 hγ1))

/-- Every entry of the occupancy matrix `D^π_P` is nonnegative. -/
theorem occupancyMatrix_nonneg [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s s' : S) : 0 ≤ occupancyMatrix P π γ s s' :=
  inv_one_sub_smul_nonneg (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1 s s'

/-- Each row of the occupancy matrix `D^π_P` sums to `(1 - γ)⁻¹`. -/
theorem occupancyMatrix_row_sum [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) : ∑ s', occupancyMatrix P π γ s s' = (1 - γ)⁻¹ :=
  sum_inv_one_sub_smul_row (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1 s

/-- Diagonal dominance lower bound: `D^π_P(s, s) ≥ 1`, hence `d^π_P(s) ≥ μ(s)`. -/
theorem occupancyMatrix_ge_one_diag [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) : 1 ≤ occupancyMatrix P π γ s s := by
  have hmul := congr_fun (congr_fun (occupancyMatrix_mul_one_sub hP hπ hγ0 hγ1) s) s
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply_eq] at hmul
  have hnonneg : 0 ≤ (occupancyMatrix P π γ * policyKernel P π) s s := by
    simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (occupancyMatrix_nonneg hP hπ hγ0 hγ1 s t)
      (Matrix.nonneg_of_mem_rowStochastic (policyKernel_mem_rowStochastic hP hπ))
  nlinarith

/-- The value function `v^π_P` satisfies the Bellman equation `v^π_P = R^π + γ P^π v^π_P`. -/
theorem valueFn_eq_bellman [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (R : S → A → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    valueFn P R π γ = policyAvg π R + γ • (policyKernel P π *ᵥ valueFn P R π γ) := by
  have h1 : (1 - γ • policyKernel P π) *ᵥ valueFn P R π γ = policyAvg π R := by
    unfold valueFn
    rw [Matrix.mulVec_mulVec, one_sub_mul_occupancyMatrix hP hπ hγ0 hγ1, Matrix.one_mulVec]
  ext s
  have hs := congr_fun h1 s
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hs
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- The value function `v^π_P` is the unique solution to `v = R^π + γ P^π v`. -/
theorem valueFn_unique [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (R : S → A → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {v : S → ℝ}
    (hv : v = policyAvg π R + γ • (policyKernel P π *ᵥ v)) :
    v = valueFn P R π γ := by
  have h1 : (1 - γ • policyKernel P π) *ᵥ v = policyAvg π R := by
    ext s
    have hs := congr_fun hv s
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs
    linarith
  calc v = (occupancyMatrix P π γ * (1 - γ • policyKernel P π)) *ᵥ v := by
          rw [occupancyMatrix_mul_one_sub hP hπ hγ0 hγ1, Matrix.one_mulVec]
    _ = occupancyMatrix P π γ *ᵥ ((1 - γ • policyKernel P π) *ᵥ v) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = valueFn P R π γ := by rw [h1]; rfl

/-- Monotonicity comparison: if `v ≤ R^π + γ P^π v` componentwise, then `v ≤ v^π_P`. -/
theorem le_valueFn_of_le_bellman [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (R : S → A → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {v : S → ℝ}
    (hv : ∀ s, v s ≤ policyAvg π R s + γ * (policyKernel P π *ᵥ v) s) (s : S) :
    v s ≤ valueFn P R π γ s := by
  have hsub : ∀ t, 0 ≤ ((1 - γ • policyKernel P π) *ᵥ (valueFn P R π γ - v)) t := by
    intro t
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    have hval := congr_fun (valueFn_eq_bellman hP hπ R hγ0 hγ1) t
    have hvt := hv t
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval
    linarith
  have hnn := nonneg_of_sub_smul_mulVec_nonneg (policyKernel_mem_rowStochastic hP hπ) hγ0 hγ1 hsub s
  linarith [show (valueFn P R π γ - v) s = valueFn P R π γ s - v s from rfl]

/-- The occupation measure `d^π_P` is entrywise nonnegative. -/
theorem occMeasure_nonneg [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hμ : IsProbDist μ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) : 0 ≤ occMeasure P π γ μ s := by
  unfold occMeasure
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hμ.1 t) (occupancyMatrix_nonneg hP hπ hγ0 hγ1 t s)

/-- The occupation measure dominates the initial distribution: `μ(s) ≤ d^π_P(s)`. -/
theorem init_le_occMeasure [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hμ : IsProbDist μ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) : μ s ≤ occMeasure P π γ μ s := by
  unfold occMeasure
  simp only [Matrix.vecMul, dotProduct]
  calc μ s = μ s * 1 := (mul_one _).symm
    _ ≤ μ s * occupancyMatrix P π γ s s :=
        mul_le_mul_of_nonneg_left (occupancyMatrix_ge_one_diag hP hπ hγ0 hγ1 s) (hμ.1 s)
    _ ≤ ∑ t, μ t * occupancyMatrix P π γ t s :=
        Finset.single_le_sum (fun t _ ↦ mul_nonneg (hμ.1 t)
          (occupancyMatrix_nonneg hP hπ hγ0 hγ1 t s)) (Finset.mem_univ s)

/-- The total mass of the occupation measure is `(1 - γ)⁻¹`. -/
theorem sum_occMeasure [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hμ : IsProbDist μ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : ∑ s, occMeasure P π γ μ s = (1 - γ)⁻¹ := by
  unfold occMeasure
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  calc ∑ t, ∑ s, μ t * occupancyMatrix P π γ t s
      = ∑ t, μ t * ∑ s, occupancyMatrix P π γ t s :=
        Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ t, μ t * (1 - γ)⁻¹ :=
        Finset.sum_congr rfl fun t _ ↦ by rw [occupancyMatrix_row_sum hP hπ hγ0 hγ1 t]
    _ = (∑ t, μ t) * (1 - γ)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = (1 - γ)⁻¹ := by rw [hμ.2, one_mul]

/-- Flow conservation equation (Section 2): `d^π_P(s) - γ ∑ s', d^π_P(s') P^π(s', s) = μ(s)`. -/
theorem occMeasure_flow_conservation [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : S → ℝ) (s : S) :
    occMeasure P π γ μ s - γ * ∑ s', occMeasure P π γ μ s' * policyKernel P π s' s = μ s := by
  have h : occMeasure P π γ μ ᵥ* (1 - γ • policyKernel P π) = μ := by
    unfold occMeasure
    rw [Matrix.vecMul_vecMul, occupancyMatrix_mul_one_sub hP hπ hγ0 hγ1, Matrix.vecMul_one]
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul] at h
  have hs := congr_fun h s
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct] at hs
  exact hs

/-- Dual return identity `J^π_P = ⟨μ, v^π_P⟩ = ⟨d^π_P, R^π⟩`. -/
theorem returnVal_eq_dot_occMeasure [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (π : S → A → ℝ) (γ : ℝ) (μ : S → ℝ) :
    returnVal P R π γ μ = occMeasure P π γ μ ⬝ᵥ policyAvg π R := by
  unfold returnVal valueFn occMeasure
  exact Matrix.dotProduct_mulVec μ (occupancyMatrix P π γ) (policyAvg π R)

/-- Value function equals policy-averaged Q-function: `v^π_P(s) = ∑ a, π(a|s) Q^π_P(s, a)`. -/
theorem sum_policy_mul_qFn [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (R : S → A → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    ∑ a, π s a * qFn P R π γ s a = valueFn P R π γ s := by
  have hbell := congr_fun (valueFn_eq_bellman hP hπ R hγ0 hγ1) s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, policyAvg_apply, Matrix.mulVec, dotProduct,
    policyKernel_apply] at hbell
  rw [hbell]
  simp only [qFn, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Value function bounds for bounded rewards `m ≤ R(s, a) ≤ M`. -/
theorem valueFn_le_of_reward_le [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) {R : S → A → ℝ} {M : ℝ}
    (hR : ∀ s a, R s a ≤ M) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    valueFn P R π γ s ≤ M / (1 - γ) := by
  unfold valueFn
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ s', occupancyMatrix P π γ s s' * policyAvg π R s'
      ≤ ∑ s', occupancyMatrix P π γ s s' * M := by
        refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_
          (occupancyMatrix_nonneg hP hπ hγ0 hγ1 s s')
        calc policyAvg π R s' = ∑ a, π s' a * R s' a := rfl
          _ ≤ ∑ a, π s' a * M :=
              Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hR s' a) ((hπ s').1 a)
          _ = (∑ a, π s' a) * M := (Finset.sum_mul _ _ _).symm
          _ = M := by rw [(hπ s').2, one_mul]
    _ = (∑ s', occupancyMatrix P π γ s s') * M := (Finset.sum_mul _ _ _).symm
    _ = M / (1 - γ) := by rw [occupancyMatrix_row_sum hP hπ hγ0 hγ1 s, div_eq_inv_mul]

/-- Lower bound on value function for rewards bounded below by `m ≤ R(s, a)`. -/
theorem le_valueFn_of_le_reward [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) {R : S → A → ℝ} {m : ℝ}
    (hR : ∀ s a, m ≤ R s a) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    m / (1 - γ) ≤ valueFn P R π γ s := by
  unfold valueFn
  simp only [Matrix.mulVec, dotProduct]
  calc m / (1 - γ)
      = (∑ s', occupancyMatrix P π γ s s') * m := by
          rw [occupancyMatrix_row_sum hP hπ hγ0 hγ1 s, div_eq_inv_mul]
    _ = ∑ s', occupancyMatrix P π γ s s' * m := Finset.sum_mul _ _ _
    _ ≤ ∑ s', occupancyMatrix P π γ s s' * policyAvg π R s' := by
        refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_
          (occupancyMatrix_nonneg hP hπ hγ0 hγ1 s s')
        calc m = (∑ a, π s' a) * m := by rw [(hπ s').2, one_mul]
          _ = ∑ a, π s' a * m := Finset.sum_mul _ _ _
          _ ≤ ∑ a, π s' a * R s' a :=
              Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hR s' a) ((hπ s').1 a)

/-- Return bounds `m / (1 - γ) ≤ J^π_P ≤ M / (1 - γ)` for rewards `m ≤ R(s, a) ≤ M`. -/
theorem returnVal_bounds [Fintype A] {P : S → A → S → ℝ} {π : S → A → ℝ} {μ : S → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hμ : IsProbDist μ) {R : S → A → ℝ} {m M : ℝ}
    (hm : ∀ s a, m ≤ R s a) (hM : ∀ s a, R s a ≤ M) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    m / (1 - γ) ≤ returnVal P R π γ μ ∧ returnVal P R π γ μ ≤ M / (1 - γ) := by
  unfold returnVal
  simp only [dotProduct]
  constructor
  · calc m / (1 - γ) = (∑ s, μ s) * (m / (1 - γ)) := by rw [hμ.2, one_mul]
      _ = ∑ s, μ s * (m / (1 - γ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ s, μ s * valueFn P R π γ s :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (le_valueFn_of_le_reward hP hπ hm hγ0 hγ1 s) (hμ.1 s)
  · calc ∑ s, μ s * valueFn P R π γ s
        ≤ ∑ s, μ s * (M / (1 - γ)) :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (valueFn_le_of_reward_le hP hπ hM hγ0 hγ1 s) (hμ.1 s)
      _ = (∑ s, μ s) * (M / (1 - γ)) := (Finset.sum_mul _ _ _).symm
      _ = M / (1 - γ) := by rw [hμ.2, one_mul]

/-- **Performance Difference Lemma**: for any fixed transition kernel `P` and policies `π`, `π'`,
`J^{π'}_P - J^π_P = ∑ s, d^{π'}_P(s) ∑ a, (π'(a|s) - π(a|s)) Q^π_P(s, a)`. -/
theorem returnVal_sub_eq_sum_qFn [Fintype A] {P : S → A → S → ℝ} {π π' : S → A → ℝ}
    (hP : IsTransitionKernel P) (hπ : IsPolicy π) (hπ' : IsPolicy π') (R : S → A → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : S → ℝ) :
    returnVal P R π' γ μ - returnVal P R π γ μ =
      ∑ s, occMeasure P π' γ μ s * ∑ a, (π' s a - π s a) * qFn P R π γ s a := by
  have h1 : ∀ s, ∑ a, (π' s a - π s a) * qFn P R π γ s a =
      policyAvg π' R s - ((1 - γ • policyKernel P π') *ᵥ valueFn P R π γ) s := by
    intro s
    have hq := sum_policy_mul_qFn hP hπ R hγ0 hγ1 s
    have hq' : ∑ a, π' s a * qFn P R π γ s a =
        policyAvg π' R s + γ * (policyKernel P π' *ᵥ valueFn P R π γ) s := by
      simp only [qFn, mul_add, Finset.sum_add_distrib, policyAvg_apply, Matrix.mulVec, dotProduct,
        policyKernel_apply, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    simp only [sub_mul, Finset.sum_sub_distrib, hq', hq, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : occMeasure P π' γ μ ⬝ᵥ ((1 - γ • policyKernel P π') *ᵥ valueFn P R π γ) =
      returnVal P R π γ μ := by
    rw [Matrix.dotProduct_mulVec]
    have hflow : occMeasure P π' γ μ ᵥ* (1 - γ • policyKernel P π') = μ := by
      unfold occMeasure
      rw [Matrix.vecMul_vecMul, occupancyMatrix_mul_one_sub hP hπ' hγ0 hγ1, Matrix.vecMul_one]
    rw [hflow]
    rfl
  calc returnVal P R π' γ μ - returnVal P R π γ μ
      = occMeasure P π' γ μ ⬝ᵥ policyAvg π' R -
          occMeasure P π' γ μ ⬝ᵥ ((1 - γ • policyKernel P π') *ᵥ valueFn P R π γ) := by
            rw [returnVal_eq_dot_occMeasure, h2]
    _ = ∑ s, occMeasure P π' γ μ s *
          (policyAvg π' R s - ((1 - γ • policyKernel P π') *ᵥ valueFn P R π γ) s) := by
            simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    _ = ∑ s, occMeasure P π' γ μ s * ∑ a, (π' s a - π s a) * qFn P R π γ s a := by
            refine Finset.sum_congr rfl fun s _ ↦ by rw [h1 s]

end FundamentalMatrix

end Papers.arxiv_2502_09432
