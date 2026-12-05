module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Coombes, H G E Meijer, "Synchrony in
   firing rate neural networks with multiple delays: A harmonic balance approach",
   arXiv:2509.22495, https://arxiv.org/abs/2509.22495. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wilson-Cowan Neural Network Model with Multiple Delays

This module formalizes Section 2 (and the synchronous reduction equation of Section 3) of
S. Coombes and H. G. E. Meijer, *"Synchrony in firing rate neural networks with multiple delays: A
harmonic balance approach"* (`arXiv:2509.22495`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_22495.activation`: the sigmoidal firing-rate function
  `x ↦ (1 + exp (-β * x))⁻¹`, together with positivity, unit-interval bounds, strict monotonicity,
  injectivity, derivative, and smoothness (`ContDiff ℝ ω`) lemmas.
* `Papers.arxiv_2509_22495.WilsonCowanNetwork`: pure-data parameter structure for an `N`-node
  Wilson-Cowan network with local weights `wuu, wvu, wuv, wvv`, self-delay `τ₀`, global coupling
  scale `ε`, coupling matrix `w`, and delay matrix `τ`, together with `IsPosParams`, `withEpsilon`,
  and `singleNode`.
* `Papers.arxiv_2509_22495.WilsonCowanNetwork.Solves` and
  `Papers.arxiv_2509_22495.SolvesSingleNode`: delay differential equation solution predicates for
  the coupled network and decoupled single-node dynamics, with `solves_singleNode_iff`.
* `Papers.arxiv_2509_22495.WilsonCowanNetwork.IsSyncSteadyState`,
  `Papers.arxiv_2509_22495.WilsonCowanNetwork.solves_const_iff_isSyncSteadyState`, and
  `Papers.arxiv_2509_22495.WilsonCowanNetwork.exists_syncSteadyState`: characterization and
  rigorous Intermediate Value Theorem existence of synchronous steady states in `(0, 1)²`.
* `Papers.arxiv_2509_22495.SolvesSyncReduced`,
  `Papers.arxiv_2509_22495.WilsonCowanNetwork.solves_synchronous_iff_of_uniformDelay`,
  `Papers.arxiv_2509_22495.WilsonCowanNetwork.solves_synchronous_iff_of_delayRowSum`, and
  `Papers.arxiv_2509_22495.WilsonCowanNetwork.solves_synchronous_iff_of_perm`: time-dependent
  synchronous reductions under uniform delays or identical row-wise delay distributions.
* `Papers.arxiv_2509_22495.rowSum_const_not_admits_timeDependent_synchronous`: explicit
  3-node counterexample showing that constant row-sum weights alone do not guarantee time-dependent
  synchronous periodic orbits when interaction delays are heterogeneous.

## Source correspondence

* Equation `(2.2)` (sigmoidal firing rate): `activation`.
* Equation `(2.1)` (network DDE): `WilsonCowanNetwork`, `WilsonCowanNetwork.Solves`,
  `WilsonCowanNetwork.Solves.κ_mul_hasDerivAt_v`.
* Section 2 single-node decoupling (`ε = 0`): `SolvesSingleNode`, `solves_singleNode_iff`.
* Section 2 synchronous steady states & Equation `(3.4)` synchronous reduction:
  `IsSyncSteadyState`, `solves_const_iff_isSyncSteadyState`, `exists_syncSteadyState`,
  `SolvesSyncReduced`, `solves_synchronous_iff_of_uniformDelay`,
  `solves_synchronous_iff_of_delayRowSum`, `solves_synchronous_iff_of_perm`.

## Formalization Notes

In Section 2 (immediately following Equation `(2.2)`), Coombes and Meijer state that if the
network connectivity satisfies a row-sum constraint (`∑ j, w i j = const` for all `i`), then the
delayed network `(2.1)` admits synchronous solutions `(u_i, v_i) = (uBar, vBar)` that may be
either time-independent or time-dependent. While a constant row-sum suffices for time-independent
synchronous steady states (`solves_const_iff_isSyncSteadyState`), it does not suffice for
time-dependent synchronous solutions when the delays `τ i j` vary across entries:
`rowSum_const_not_admits_timeDependent_synchronous` constructs an explicit 3-node network with
positive parameters, symmetric doubly-stochastic weights `w i j = 1 / 3` (constant row sum `1`),
symmetric non-negative delays (`τ₀₁ = 0`, `τ₀₂ = 1`, `τ₁₂ = √2`, diagonal `0`), and `wvv = 0` for
which every periodic synchronous solution is necessarily constant.
-/

@[expose] public section

namespace Papers.arxiv_2509_22495

open Filter Function Matrix Set Topology

/-! ### Firing-rate activation function -/

/-- Sigmoidal firing-rate activation function `x ↦ (1 + exp (-β * x))⁻¹`. -/
noncomputable def activation (β x : ℝ) : ℝ := Real.sigmoid (β * x)

lemma activation_def (β x : ℝ) : activation β x = Real.sigmoid (β * x) := rfl

@[simp, grind =]
lemma activation_zero (β : ℝ) : activation β 0 = 2⁻¹ := by
  simp [activation]

@[bound]
lemma activation_pos (β x : ℝ) : 0 < activation β x :=
  Real.sigmoid_pos (β * x)

@[bound]
lemma activation_lt_one (β x : ℝ) : activation β x < 1 :=
  Real.sigmoid_lt_one (β * x)

@[bound]
lemma activation_nonneg (β x : ℝ) : 0 ≤ activation β x :=
  Real.sigmoid_nonneg (β * x)

@[bound]
lemma activation_le_one (β x : ℝ) : activation β x ≤ 1 :=
  Real.sigmoid_le_one (β * x)

@[gcongr, mono]
lemma activation_strictMono {β : ℝ} (hβ : 0 < β) : StrictMono (activation β) :=
  fun _ _ hab ↦ Real.sigmoid_strictMono (mul_lt_mul_of_pos_left hab hβ)

@[mono]
lemma activation_monotone {β : ℝ} (hβ : 0 < β) : Monotone (activation β) :=
  (activation_strictMono hβ).monotone

lemma activation_injective {β : ℝ} (hβ : 0 < β) : Function.Injective (activation β) :=
  (activation_strictMono hβ).injective

@[simp]
lemma activation_inj {β : ℝ} (hβ : 0 < β) {x y : ℝ} :
    activation β x = activation β y ↔ x = y :=
  (activation_injective hβ).eq_iff

lemma hasDerivAt_activation (β x : ℝ) :
    HasDerivAt (activation β) (β * activation β x * (1 - activation β x)) x := by
  have h1 := Real.hasDerivAt_sigmoid (β * x)
  have h2 : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
    simpa using (hasDerivAt_id x).const_mul β
  refine (h1.comp x h2).congr_deriv ?_
  simp only [activation]
  ring

lemma deriv_activation (β x : ℝ) :
    deriv (activation β) x = β * activation β x * (1 - activation β x) :=
  (hasDerivAt_activation β x).deriv

open ContDiff in
@[fun_prop]
lemma contDiff_activation (β : ℝ) : ContDiff ℝ ω (activation β) := by
  change ContDiff ℝ ω (Real.sigmoid ∘ fun x : ℝ ↦ β * x)
  exact contDiff_sigmoid.comp (contDiff_const.mul contDiff_id)

@[fun_prop]
lemma continuous_activation (β : ℝ) : Continuous (activation β) :=
  continuous_sigmoid.comp (continuous_const.mul continuous_id)

/-! ### Wilson-Cowan network parameters -/

/-- Parameter bundle for an `N`-node delayed Wilson-Cowan neural network. -/
@[ext]
structure WilsonCowanNetwork (N : ℕ) where
  /-- Inhibitory-to-excitatory relative time-scale `κ`. -/
  κ : ℝ
  /-- Gain parameter `β` of the sigmoidal firing-rate function. -/
  β : ℝ
  /-- Background excitatory drive `I_u`. -/
  Iu : ℝ
  /-- Background inhibitory drive `I_v`. -/
  Iv : ℝ
  /-- Local excitatory-to-excitatory weight `w^{uu}`. -/
  wuu : ℝ
  /-- Local inhibitory-to-excitatory weight `w^{vu}`. -/
  wvu : ℝ
  /-- Local excitatory-to-inhibitory weight `w^{uv}`. -/
  wuv : ℝ
  /-- Local inhibitory-to-inhibitory weight `w^{vv}`. -/
  wvv : ℝ
  /-- Local self-feedback delay `τ₀`. -/
  τ₀ : ℝ
  /-- Global inter-node coupling scale `ε`. -/
  ε : ℝ
  /-- Inter-node excitatory connectivity matrix `w_{ij}`. -/
  w : Matrix (Fin N) (Fin N) ℝ
  /-- Inter-node axonal propagation delay matrix `τ_{ij}`. -/
  τ : Matrix (Fin N) (Fin N) ℝ

namespace WilsonCowanNetwork

variable {N : ℕ}

/-- Standard physiological positivity/non-negativity conditions on network parameters. -/
def IsPosParams (net : WilsonCowanNetwork N) : Prop :=
  0 < net.κ ∧ 0 < net.β ∧ 0 ≤ net.wuu ∧ 0 ≤ net.wvu ∧ 0 ≤ net.wuv ∧ 0 ≤ net.wvv ∧
    0 ≤ net.τ₀ ∧ 0 ≤ net.ε ∧ (∀ i j, 0 ≤ net.w i j) ∧ (∀ i j, 0 ≤ net.τ i j)

lemma isPosParams_def (net : WilsonCowanNetwork N) :
    net.IsPosParams ↔
      0 < net.κ ∧ 0 < net.β ∧ 0 ≤ net.wuu ∧ 0 ≤ net.wvu ∧ 0 ≤ net.wuv ∧ 0 ≤ net.wvv ∧
        0 ≤ net.τ₀ ∧ 0 ≤ net.ε ∧ (∀ i j, 0 ≤ net.w i j) ∧ (∀ i j, 0 ≤ net.τ i j) :=
  Iff.rfl

@[simp, grind =]
lemma isPosParams_iff (net : WilsonCowanNetwork N) :
    net.IsPosParams ↔
      0 < net.κ ∧ 0 < net.β ∧ 0 ≤ net.wuu ∧ 0 ≤ net.wvu ∧ 0 ≤ net.wuv ∧ 0 ≤ net.wvv ∧
        0 ≤ net.τ₀ ∧ 0 ≤ net.ε ∧ (∀ i j, 0 ≤ net.w i j) ∧ (∀ i j, 0 ≤ net.τ i j) :=
  Iff.rfl

/-- Replace the global coupling strength `ε` of a Wilson-Cowan network. -/
def withEpsilon (net : WilsonCowanNetwork N) (ε' : ℝ) : WilsonCowanNetwork N :=
  { net with ε := ε' }

lemma withEpsilon_def (net : WilsonCowanNetwork N) (ε' : ℝ) :
    net.withEpsilon ε' = { net with ε := ε' } :=
  rfl

@[simp, grind =] lemma withEpsilon_κ (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').κ = net.κ := rfl
@[simp, grind =] lemma withEpsilon_β (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').β = net.β := rfl
@[simp, grind =] lemma withEpsilon_Iu (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').Iu = net.Iu := rfl
@[simp, grind =] lemma withEpsilon_Iv (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').Iv = net.Iv := rfl
@[simp, grind =] lemma withEpsilon_wuu (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').wuu = net.wuu := rfl
@[simp, grind =] lemma withEpsilon_wvu (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').wvu = net.wvu := rfl
@[simp, grind =] lemma withEpsilon_wuv (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').wuv = net.wuv := rfl
@[simp, grind =] lemma withEpsilon_wvv (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').wvv = net.wvv := rfl
@[simp, grind =] lemma withEpsilon_τ₀ (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').τ₀ = net.τ₀ := rfl
@[simp, grind =] lemma withEpsilon_ε (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').ε = ε' := rfl
@[simp, grind =] lemma withEpsilon_w (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').w = net.w := rfl
@[simp, grind =] lemma withEpsilon_τ (net : WilsonCowanNetwork N) (ε' : ℝ) :
    (net.withEpsilon ε').τ = net.τ := rfl

/-- Decoupled single-node network obtained by setting `ε = 0`. -/
def singleNode (net : WilsonCowanNetwork N) : WilsonCowanNetwork N :=
  net.withEpsilon 0

lemma singleNode_def (net : WilsonCowanNetwork N) :
    net.singleNode = net.withEpsilon 0 :=
  rfl

@[simp, grind =] lemma singleNode_κ (net : WilsonCowanNetwork N) :
    net.singleNode.κ = net.κ := rfl
@[simp, grind =] lemma singleNode_β (net : WilsonCowanNetwork N) :
    net.singleNode.β = net.β := rfl
@[simp, grind =] lemma singleNode_Iu (net : WilsonCowanNetwork N) :
    net.singleNode.Iu = net.Iu := rfl
@[simp, grind =] lemma singleNode_Iv (net : WilsonCowanNetwork N) :
    net.singleNode.Iv = net.Iv := rfl
@[simp, grind =] lemma singleNode_wuu (net : WilsonCowanNetwork N) :
    net.singleNode.wuu = net.wuu := rfl
@[simp, grind =] lemma singleNode_wvu (net : WilsonCowanNetwork N) :
    net.singleNode.wvu = net.wvu := rfl
@[simp, grind =] lemma singleNode_wuv (net : WilsonCowanNetwork N) :
    net.singleNode.wuv = net.wuv := rfl
@[simp, grind =] lemma singleNode_wvv (net : WilsonCowanNetwork N) :
    net.singleNode.wvv = net.wvv := rfl
@[simp, grind =] lemma singleNode_τ₀ (net : WilsonCowanNetwork N) :
    net.singleNode.τ₀ = net.τ₀ := rfl
@[simp, grind =] lemma singleNode_ε (net : WilsonCowanNetwork N) :
    net.singleNode.ε = 0 := rfl
@[simp, grind =] lemma singleNode_w (net : WilsonCowanNetwork N) :
    net.singleNode.w = net.w := rfl
@[simp, grind =] lemma singleNode_τ (net : WilsonCowanNetwork N) :
    net.singleNode.τ = net.τ := rfl

/-! ### Network and single-node delay differential equations -/

/-- A pair `(u, v)` of node trajectories solves the delayed Wilson-Cowan network DDEs. -/
def Solves (net : WilsonCowanNetwork N) (u v : Fin N → ℝ → ℝ) : Prop :=
  ∀ (i : Fin N) (t : ℝ),
    HasDerivAt (u i)
      (-u i t + activation net.β
        (net.Iu + net.wuu * u i (t - net.τ₀) - net.wvu * v i (t - net.τ₀) +
          net.ε * ∑ j : Fin N, net.w i j * u j (t - net.τ i j))) t ∧
    HasDerivAt (v i)
      ((-v i t + activation net.β
        (net.Iv + net.wuv * u i (t - net.τ₀) - net.wvv * v i (t - net.τ₀))) / net.κ) t

lemma solves_def (net : WilsonCowanNetwork N) (u v : Fin N → ℝ → ℝ) :
    net.Solves u v ↔
      ∀ (i : Fin N) (t : ℝ),
        HasDerivAt (u i)
          (-u i t + activation net.β
            (net.Iu + net.wuu * u i (t - net.τ₀) - net.wvu * v i (t - net.τ₀) +
              net.ε * ∑ j : Fin N, net.w i j * u j (t - net.τ i j))) t ∧
        HasDerivAt (v i)
          ((-v i t + activation net.β
            (net.Iv + net.wuv * u i (t - net.τ₀) - net.wvv * v i (t - net.τ₀))) / net.κ) t :=
  Iff.rfl

@[grind =]
lemma solves_iff (net : WilsonCowanNetwork N) (u v : Fin N → ℝ → ℝ) :
    net.Solves u v ↔
      ∀ (i : Fin N) (t : ℝ),
        HasDerivAt (u i)
          (-u i t + activation net.β
            (net.Iu + net.wuu * u i (t - net.τ₀) - net.wvu * v i (t - net.τ₀) +
              net.ε * ∑ j : Fin N, net.w i j * u j (t - net.τ i j))) t ∧
        HasDerivAt (v i)
          ((-v i t + activation net.β
            (net.Iv + net.wuv * u i (t - net.τ₀) - net.wvv * v i (t - net.τ₀))) / net.κ) t :=
  Iff.rfl

/-- Scaled inhibitory derivative identity `κ * dv_i/dt = -v_i + F(...)` for nonzero `κ`. -/
theorem Solves.κ_mul_hasDerivAt_v {net : WilsonCowanNetwork N} {u v : Fin N → ℝ → ℝ}
    (hsol : net.Solves u v) (hκ : net.κ ≠ 0) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s ↦ net.κ * v i s)
      (-v i t + activation net.β
        (net.Iv + net.wuv * u i (t - net.τ₀) - net.wvv * v i (t - net.τ₀))) t := by
  have hv := (hsol i t).2.const_mul net.κ
  rwa [mul_div_cancel₀ _ hκ] at hv

end WilsonCowanNetwork

/-- Single-node delayed Wilson-Cowan equations (`ε = 0`). -/
def SolvesSingleNode (κ β Iu Iv wuu wvu wuv wvv τ₀ : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt u
      (-u t + activation β (Iu + wuu * u (t - τ₀) - wvu * v (t - τ₀))) t ∧
    HasDerivAt v
      ((-v t + activation β (Iv + wuv * u (t - τ₀) - wvv * v (t - τ₀))) / κ) t

lemma solvesSingleNode_def (κ β Iu Iv wuu wvu wuv wvv τ₀ : ℝ) (u v : ℝ → ℝ) :
    SolvesSingleNode κ β Iu Iv wuu wvu wuv wvv τ₀ u v ↔
      ∀ t : ℝ,
        HasDerivAt u
          (-u t + activation β (Iu + wuu * u (t - τ₀) - wvu * v (t - τ₀))) t ∧
        HasDerivAt v
          ((-v t + activation β (Iv + wuv * u (t - τ₀) - wvv * v (t - τ₀))) / κ) t :=
  Iff.rfl

@[grind =]
lemma solvesSingleNode_iff (κ β Iu Iv wuu wvu wuv wvv τ₀ : ℝ) (u v : ℝ → ℝ) :
    SolvesSingleNode κ β Iu Iv wuu wvu wuv wvv τ₀ u v ↔
      ∀ t : ℝ,
        HasDerivAt u
          (-u t + activation β (Iu + wuu * u (t - τ₀) - wvu * v (t - τ₀))) t ∧
        HasDerivAt v
          ((-v t + activation β (Iv + wuv * u (t - τ₀) - wvv * v (t - τ₀))) / κ) t :=
  Iff.rfl

/-- Synchronous reduced delayed Wilson-Cowan system with weight profile `wVec` and delays `τVec`. -/
def SolvesSyncReduced (κ β Iu Iv wuu wvu wuv wvv τ₀ ε : ℝ) {N : ℕ}
    (wVec τVec : Fin N → ℝ) (uBar vBar : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt uBar
      (-uBar t + activation β
        (Iu + wuu * uBar (t - τ₀) - wvu * vBar (t - τ₀) +
          ε * ∑ k : Fin N, wVec k * uBar (t - τVec k))) t ∧
    HasDerivAt vBar
      ((-vBar t + activation β
        (Iv + wuv * uBar (t - τ₀) - wvv * vBar (t - τ₀))) / κ) t

lemma solvesSyncReduced_def (κ β Iu Iv wuu wvu wuv wvv τ₀ ε : ℝ) {N : ℕ}
    (wVec τVec : Fin N → ℝ) (uBar vBar : ℝ → ℝ) :
    SolvesSyncReduced κ β Iu Iv wuu wvu wuv wvv τ₀ ε wVec τVec uBar vBar ↔
      ∀ t : ℝ,
        HasDerivAt uBar
          (-uBar t + activation β
            (Iu + wuu * uBar (t - τ₀) - wvu * vBar (t - τ₀) +
              ε * ∑ k : Fin N, wVec k * uBar (t - τVec k))) t ∧
        HasDerivAt vBar
          ((-vBar t + activation β
            (Iv + wuv * uBar (t - τ₀) - wvv * vBar (t - τ₀))) / κ) t :=
  Iff.rfl

@[grind =]
lemma solvesSyncReduced_iff (κ β Iu Iv wuu wvu wuv wvv τ₀ ε : ℝ) {N : ℕ}
    (wVec τVec : Fin N → ℝ) (uBar vBar : ℝ → ℝ) :
    SolvesSyncReduced κ β Iu Iv wuu wvu wuv wvv τ₀ ε wVec τVec uBar vBar ↔
      ∀ t : ℝ,
        HasDerivAt uBar
          (-uBar t + activation β
            (Iu + wuu * uBar (t - τ₀) - wvu * vBar (t - τ₀) +
              ε * ∑ k : Fin N, wVec k * uBar (t - τVec k))) t ∧
        HasDerivAt vBar
          ((-vBar t + activation β
            (Iv + wuv * uBar (t - τ₀) - wvv * vBar (t - τ₀))) / κ) t :=
  Iff.rfl

namespace WilsonCowanNetwork

variable {N : ℕ}

/-- Setting `ε = 0` decouples the `N`-node network into `N` independent single-node DDEs. -/
theorem solves_singleNode_iff (net : WilsonCowanNetwork N) (u v : Fin N → ℝ → ℝ) :
    (net.withEpsilon 0).Solves u v ↔
      ∀ i, SolvesSingleNode net.κ net.β net.Iu net.Iv net.wuu net.wvu net.wuv net.wvv
        net.τ₀ (u i) (v i) := by
  simp [Solves, SolvesSingleNode]

theorem solves_singleNode_eq_iff (net : WilsonCowanNetwork N) (u v : Fin N → ℝ → ℝ) :
    net.singleNode.Solves u v ↔
      ∀ i, SolvesSingleNode net.κ net.β net.Iu net.Iv net.wuu net.wvu net.wuv net.wvv
        net.τ₀ (u i) (v i) :=
  net.solves_singleNode_iff u v

/-! ### Synchronous steady states -/

/-- Synchronous steady-state algebraic fixed-point equations for row-sum `W`. -/
def IsSyncSteadyState (net : WilsonCowanNetwork N) (W u₀ v₀ : ℝ) : Prop :=
  u₀ = activation net.β (net.Iu + (net.wuu + net.ε * W) * u₀ - net.wvu * v₀) ∧
    v₀ = activation net.β (net.Iv + net.wuv * u₀ - net.wvv * v₀)

lemma isSyncSteadyState_def (net : WilsonCowanNetwork N) (W u₀ v₀ : ℝ) :
    net.IsSyncSteadyState W u₀ v₀ ↔
      u₀ = activation net.β (net.Iu + (net.wuu + net.ε * W) * u₀ - net.wvu * v₀) ∧
        v₀ = activation net.β (net.Iv + net.wuv * u₀ - net.wvv * v₀) :=
  Iff.rfl

@[grind =]
lemma isSyncSteadyState_iff (net : WilsonCowanNetwork N) (W u₀ v₀ : ℝ) :
    net.IsSyncSteadyState W u₀ v₀ ↔
      u₀ = activation net.β (net.Iu + (net.wuu + net.ε * W) * u₀ - net.wvu * v₀) ∧
        v₀ = activation net.β (net.Iv + net.wuv * u₀ - net.wvv * v₀) :=
  Iff.rfl

/-- Constant trajectories `(u₀, v₀)` solve the network DDEs iff `(u₀, v₀)` is a synchronous
steady state for the common row-sum `W`. -/
theorem solves_const_iff_isSyncSteadyState [NeZero N] (net : WilsonCowanNetwork N)
    (hκ : net.κ ≠ 0) (W u₀ v₀ : ℝ) (hrow : ∀ i, ∑ j, net.w i j = W) :
    net.Solves (fun _ _ ↦ u₀) (fun _ _ ↦ v₀) ↔ net.IsSyncSteadyState W u₀ v₀ := by
  constructor
  · intro hsol
    have hu := (hasDerivAt_const (0 : ℝ) u₀).unique (hsol 0 0).1
    have hv := (hasDerivAt_const (0 : ℝ) v₀).unique (hsol 0 0).2
    have hsum : ∑ j : Fin N, net.w 0 j * u₀ = W * u₀ := by
      rw [← Finset.sum_mul, hrow 0]
    rw [hsum] at hu
    have hu_eq : u₀ = activation net.β (net.Iu + (net.wuu + net.ε * W) * u₀ - net.wvu * v₀) := by
      have h1 : u₀ = activation net.β
          (net.Iu + net.wuu * u₀ - net.wvu * v₀ + net.ε * (W * u₀)) := by
        linarith
      convert h1 using 2
      ring
    have hv_num : -v₀ + activation net.β (net.Iv + net.wuv * u₀ - net.wvv * v₀) = 0 :=
      (div_eq_zero_iff.mp hv.symm).resolve_right hκ
    exact ⟨hu_eq, by linarith⟩
  · rintro ⟨hu_eq, hv_eq⟩ i t
    have hsum : ∑ j : Fin N, net.w i j * u₀ = W * u₀ := by
      rw [← Finset.sum_mul, hrow i]
    constructor
    · rw [hsum]
      have harg : net.Iu + net.wuu * u₀ - net.wvu * v₀ + net.ε * (W * u₀) =
          net.Iu + (net.wuu + net.ε * W) * u₀ - net.wvu * v₀ := by
        ring
      rw [harg, ← hu_eq, neg_add_cancel]
      exact hasDerivAt_const t u₀
    · rw [← hv_eq, neg_add_cancel, zero_div]
      exact hasDerivAt_const t v₀

private lemma exists_unique_v_fixed (β Iv wuv wvv : ℝ) (hβ : 0 < β) (hwvv : 0 ≤ wvv) (u : ℝ) :
    ∃! v : ℝ, v = activation β (Iv + wuv * u - wvv * v) := by
  let g : ℝ → ℝ := fun v ↦ v - activation β (Iv + wuv * u - wvv * v)
  have hg_cont : Continuous g := by
    refine continuous_id.sub ((continuous_activation β).comp ?_)
    exact continuous_const.sub (continuous_const.mul continuous_id)
  have hg0 : g 0 ≤ 0 := by
    simp only [g, zero_sub, Left.neg_nonpos_iff]
    exact activation_nonneg β _
  have hg1 : 0 ≤ g 1 := by
    simp only [g, sub_nonneg]
    exact activation_le_one β _
  obtain ⟨v, _, hv⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hg0, hg1⟩
  refine ⟨v, sub_eq_zero.mp hv, fun v' hv' ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have harg : Iv + wuv * u - wvv * v ≤ Iv + wuv * u - wvv * v' := by
      gcongr
    have hle : activation β (Iv + wuv * u - wvv * v) ≤
        activation β (Iv + wuv * u - wvv * v') :=
      activation_monotone hβ harg
    linarith
  · have harg : Iv + wuv * u - wvv * v' ≤ Iv + wuv * u - wvv * v := by
      gcongr
    have hle : activation β (Iv + wuv * u - wvv * v') ≤
        activation β (Iv + wuv * u - wvv * v) :=
      activation_monotone hβ harg
    linarith

/-- For any `β > 0` and `wvv ≥ 0`, there exists a synchronous steady state `(u₀, v₀) ∈ (0, 1)²`. -/
theorem exists_syncSteadyState (net : WilsonCowanNetwork N) (W : ℝ)
    (hβ : 0 < net.β) (hwvv : 0 ≤ net.wvv) :
    ∃ u₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ v₀ ∈ Set.Ioo (0 : ℝ) 1,
      net.IsSyncSteadyState W u₀ v₀ := by
  have hex : ∀ u : ℝ, ∃ v : ℝ, v = activation net.β (net.Iv + net.wuv * u - net.wvv * v) :=
    fun u ↦ (exists_unique_v_fixed net.β net.Iv net.wuv net.wvv hβ hwvv u).exists
  let vStar : ℝ → ℝ := fun u ↦ Classical.choose (hex u)
  have hvStar_eq : ∀ u : ℝ, vStar u =
      activation net.β (net.Iv + net.wuv * u - net.wvv * vStar u) :=
    fun u ↦ Classical.choose_spec (hex u)
  have hvStar_mem : ∀ u : ℝ, vStar u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦ by
    rw [hvStar_eq u]
    exact ⟨activation_nonneg _ _, activation_le_one _ _⟩
  have hvStar_cont : Continuous vStar := by
    rw [continuous_iff_seqContinuous]
    intro uSeq u hu_lim
    refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨v', _, ψ, hψ, hv'_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun k ↦ hvStar_mem (uSeq (φ k)))
    refine ⟨ψ, ?_⟩
    have hv'_sub : Tendsto (fun k ↦ vStar (uSeq (φ (ψ k)))) atTop (𝓝 v') := hv'_lim
    have hu_sub : Tendsto (fun k ↦ uSeq (φ (ψ k))) atTop (𝓝 u) :=
      (hu_lim.comp hφ).comp hψ.tendsto_atTop
    have hrhs : Tendsto
        (fun k ↦ activation net.β (net.Iv + net.wuv * uSeq (φ (ψ k)) -
          net.wvv * vStar (uSeq (φ (ψ k)))))
        atTop (𝓝 (activation net.β (net.Iv + net.wuv * u - net.wvv * v'))) := by
      refine (continuous_activation net.β).continuousAt.tendsto.comp ?_
      exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hu_sub)).sub
        (tendsto_const_nhds.mul hv'_sub)
    have hlhs : Tendsto
        (fun k ↦ activation net.β (net.Iv + net.wuv * uSeq (φ (ψ k)) -
          net.wvv * vStar (uSeq (φ (ψ k)))))
        atTop (𝓝 v') := by
      simpa only [← hvStar_eq] using hv'_sub
    have hv'_fixed : v' = activation net.β (net.Iv + net.wuv * u - net.wvv * v') :=
      tendsto_nhds_unique hlhs hrhs
    have hv'_eq : v' = vStar u :=
      (exists_unique_v_fixed net.β net.Iv net.wuv net.wvv hβ hwvv u).unique
        hv'_fixed (hvStar_eq u)
    rwa [hv'_eq] at hv'_lim
  let h : ℝ → ℝ := fun u ↦
    u - activation net.β (net.Iu + (net.wuu + net.ε * W) * u - net.wvu * vStar u)
  have hh_cont : Continuous h := by
    refine continuous_id.sub ((continuous_activation net.β).comp ?_)
    exact (continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul hvStar_cont)
  have hh0 : h 0 ≤ 0 := by
    simp only [h, zero_sub, Left.neg_nonpos_iff]
    exact activation_nonneg net.β _
  have hh1 : 0 ≤ h 1 := by
    simp only [h, sub_nonneg]
    exact activation_le_one net.β _
  obtain ⟨u₀, _, hu₀⟩ := intermediate_value_Icc zero_le_one hh_cont.continuousOn ⟨hh0, hh1⟩
  have hu₀_eq : u₀ =
      activation net.β (net.Iu + (net.wuu + net.ε * W) * u₀ - net.wvu * vStar u₀) :=
    sub_eq_zero.mp hu₀
  refine ⟨u₀, ?_, vStar u₀, ?_, hu₀_eq, hvStar_eq u₀⟩
  · rw [hu₀_eq]
    exact ⟨activation_pos _ _, activation_lt_one _ _⟩
  · rw [hvStar_eq u₀]
    exact ⟨activation_pos _ _, activation_lt_one _ _⟩

/-! ### Time-dependent synchronous reductions -/

/-- Under uniform row-sums `W` and uniform interaction delays `τ₁`, synchronous network trajectories
reduce to a 1-delay synchronous DDE with coupling strength `ε * W`. -/
theorem solves_synchronous_iff_of_uniformDelay [NeZero N] (net : WilsonCowanNetwork N)
    (W τ₁ : ℝ) (uBar vBar : ℝ → ℝ)
    (hrow : ∀ i, ∑ j, net.w i j = W) (hdelay : ∀ i j, net.τ i j = τ₁) :
    net.Solves (fun _ ↦ uBar) (fun _ ↦ vBar) ↔
      ∀ t : ℝ,
        HasDerivAt uBar
          (-uBar t + activation net.β
            (net.Iu + net.wuu * uBar (t - net.τ₀) - net.wvu * vBar (t - net.τ₀) +
              (net.ε * W) * uBar (t - τ₁))) t ∧
        HasDerivAt vBar
          ((-vBar t + activation net.β
            (net.Iv + net.wuv * uBar (t - net.τ₀) - net.wvv * vBar (t - net.τ₀))) /
              net.κ) t := by
  have hsum : ∀ (i : Fin N) (t : ℝ),
      net.ε * ∑ j : Fin N, net.w i j * uBar (t - net.τ i j) =
        (net.ε * W) * uBar (t - τ₁) := by
    intro i t
    have h1 : ∑ j : Fin N, net.w i j * uBar (t - net.τ i j) =
        ∑ j : Fin N, net.w i j * uBar (t - τ₁) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hdelay i j]
    rw [h1, ← Finset.sum_mul, hrow i, mul_assoc]
  constructor
  · intro hsol t
    have hi := hsol 0 t
    rwa [hsum 0 t] at hi
  · intro hsync i t
    have hi := hsync t
    rwa [← hsum i t] at hi

/-- If every row `i` produces the same delayed weighted sum `∑ k, wVec k * uBar (t - τVec k)`,
synchronous network solutions reduce to `SolvesSyncReduced`. -/
theorem solves_synchronous_iff_of_delayRowSum [NeZero N] (net : WilsonCowanNetwork N)
    (wVec τVec : Fin N → ℝ) (uBar vBar : ℝ → ℝ)
    (hrow : ∀ (i : Fin N) (t : ℝ),
      ∑ j : Fin N, net.w i j * uBar (t - net.τ i j) =
        ∑ k : Fin N, wVec k * uBar (t - τVec k)) :
    net.Solves (fun _ ↦ uBar) (fun _ ↦ vBar) ↔
      SolvesSyncReduced net.κ net.β net.Iu net.Iv net.wuu net.wvu net.wuv net.wvv
        net.τ₀ net.ε wVec τVec uBar vBar := by
  constructor
  · intro hsol t
    have hi := hsol 0 t
    rwa [hrow 0 t] at hi
  · intro hred i t
    have hi := hred t
    rwa [← hrow i t] at hi

/-- When every row of `(net.w, net.τ)` is a permutation of `(wVec, τVec)` (as in circulant
networks), synchronous network solutions reduce to `SolvesSyncReduced`. -/
theorem solves_synchronous_iff_of_perm [NeZero N] (net : WilsonCowanNetwork N)
    (wVec τVec : Fin N → ℝ) (uBar vBar : ℝ → ℝ)
    (hperm : ∀ i : Fin N, ∃ e : Fin N ≃ Fin N,
      ∀ j : Fin N, net.w i j = wVec (e j) ∧ net.τ i j = τVec (e j)) :
    net.Solves (fun _ ↦ uBar) (fun _ ↦ vBar) ↔
      SolvesSyncReduced net.κ net.β net.Iu net.Iv net.wuu net.wvu net.wuv net.wvv
        net.τ₀ net.ε wVec τVec uBar vBar := by
  refine net.solves_synchronous_iff_of_delayRowSum wVec τVec uBar vBar fun i t ↦ ?_
  obtain ⟨e, he⟩ := hperm i
  exact Fintype.sum_equiv e _ _ fun j ↦ by rw [(he j).1, (he j).2]

end WilsonCowanNetwork

/-! ### Row-sum counterexample for time-dependent synchrony -/

/-- Explicit 3-node Wilson-Cowan network with doubly-stochastic weights `1 / 3` and
incommensurable symmetric delays `{0, 1, √2}` admitting no non-constant periodic synchrony. -/
noncomputable def syncCounterexampleNet : WilsonCowanNetwork 3 where
  κ := 1
  β := 1
  Iu := 0
  Iv := 0
  wuu := 1
  wvu := 1
  wuv := 1
  wvv := 0
  τ₀ := 1
  ε := 1
  w := Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ) / 3
  τ := Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then Real.sqrt 2
    else 0

private lemma periodic_const_of_one_and_sqrt_two {uBar : ℝ → ℝ}
    (hcont : Continuous uBar) (h1 : Function.Periodic uBar 1)
    (h2 : Function.Periodic uBar (Real.sqrt 2)) :
    ∀ t : ℝ, uBar t = uBar 0 := by
  let S : AddSubgroup ℝ := AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)}
  have hper : ∀ p ∈ S, Function.Periodic uBar p := by
    intro p hp
    induction hp using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact h2
      · exact h1
    | zero => exact fun x ↦ by simp
    | add _ _ _ _ ha hb => exact fun x ↦ by rw [← add_assoc, hb, ha]
    | neg a _ ha =>
      exact fun x ↦ by rw [← sub_eq_add_neg]; exact (ha (x - a)).symm.trans (by rw [sub_add_cancel])
  have hsub : (S : Set ℝ) ⊆ {t : ℝ | uBar t = uBar 0} := fun p hp ↦ by
    simpa only [Set.mem_ofPred_eq, zero_add] using hper p hp 0
  have hdense : Dense (S : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff, div_one]
    exact irrational_sqrt_two
  have hclosed : IsClosed {t : ℝ | uBar t = uBar 0} :=
    isClosed_eq hcont continuous_const
  have huniv : (Set.univ : Set ℝ) ⊆ {t : ℝ | uBar t = uBar 0} := by
    simpa only [hdense.closure_eq] using hclosed.closure_subset_iff.mpr hsub
  exact fun t ↦ huniv (Set.mem_univ t)

/-- A constant row-sum constraint on `w` alone does not guarantee time-dependent synchronous
periodic orbits when delays `τ` are heterogeneous: on `syncCounterexampleNet`, every periodic
synchronous trajectory is constant. -/
theorem rowSum_const_not_admits_timeDependent_synchronous :
    ∃ net : WilsonCowanNetwork 3,
      net.IsPosParams ∧
      (∀ i j, net.w i j = 1 / 3) ∧
      (∀ i, ∑ j : Fin 3, net.w i j = 1) ∧
      (∀ j, ∑ i : Fin 3, net.w i j = 1) ∧
      (∀ i j, net.τ i j = net.τ j i) ∧
      net.τ 0 1 = 0 ∧ net.τ 0 2 = 1 ∧ net.τ 1 2 = Real.sqrt 2 ∧
      (∀ i, net.τ i i = 0) ∧
      net.wvv = 0 ∧
      ∀ (uBar vBar : ℝ → ℝ) (T : ℝ), 0 < T →
        net.Solves (fun _ ↦ uBar) (fun _ ↦ vBar) →
        Function.Periodic uBar T →
        Function.Periodic vBar T →
        ∀ t : ℝ, uBar t = uBar 0 ∧ vBar t = vBar 0 := by
  refine ⟨syncCounterexampleNet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨zero_lt_one, zero_lt_one, zero_le_one, zero_le_one, zero_le_one, le_rfl,
      zero_le_one, zero_le_one, fun _ _ ↦ by simp [syncCounterexampleNet], fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [syncCounterexampleNet, Real.sqrt_nonneg]
  · intro _ _; rfl
  · intro i
    fin_cases i <;> simp [syncCounterexampleNet]
  · intro j
    fin_cases j <;> simp [syncCounterexampleNet]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [syncCounterexampleNet]
  · simp [syncCounterexampleNet]
  · simp [syncCounterexampleNet]
  · simp [syncCounterexampleNet]
  · intro i
    fin_cases i <;> simp [syncCounterexampleNet]
  · rfl
  · intro uBar vBar T hT hsol _ hvT
    have hsum_eq : ∀ (i₁ i₂ : Fin 3) (t : ℝ),
        ∑ j : Fin 3, syncCounterexampleNet.w i₁ j *
          uBar (t - syncCounterexampleNet.τ i₁ j) =
        ∑ j : Fin 3, syncCounterexampleNet.w i₂ j *
          uBar (t - syncCounterexampleNet.τ i₂ j) := by
      intro i₁ i₂ t
      have huniq := (hsol i₁ t).1.unique (hsol i₂ t).1
      have hact : activation syncCounterexampleNet.β
          (syncCounterexampleNet.Iu + syncCounterexampleNet.wuu *
            uBar (t - syncCounterexampleNet.τ₀) -
            syncCounterexampleNet.wvu * vBar (t - syncCounterexampleNet.τ₀) +
            syncCounterexampleNet.ε * ∑ j : Fin 3, syncCounterexampleNet.w i₁ j *
              uBar (t - syncCounterexampleNet.τ i₁ j)) =
          activation syncCounterexampleNet.β
            (syncCounterexampleNet.Iu + syncCounterexampleNet.wuu *
              uBar (t - syncCounterexampleNet.τ₀) -
              syncCounterexampleNet.wvu * vBar (t - syncCounterexampleNet.τ₀) +
              syncCounterexampleNet.ε * ∑ j : Fin 3, syncCounterexampleNet.w i₂ j *
                uBar (t - syncCounterexampleNet.τ i₂ j)) :=
        add_left_cancel huniq
      have harg := (activation_inj zero_lt_one).mp hact
      have hε : syncCounterexampleNet.ε = 1 := rfl
      rw [hε, one_mul, one_mul] at harg
      exact add_left_cancel harg
    have h12 : ∀ t : ℝ, uBar (t - 1) = uBar (t - Real.sqrt 2) := fun t ↦ by
      have h01 := hsum_eq 0 1 t
      simp only [syncCounterexampleNet, Fin.sum_univ_three] at h01
      norm_num at h01
      linarith
    have h01 : ∀ t : ℝ, uBar t = uBar (t - 1) := fun t ↦ by
      have h02 := hsum_eq 0 2 t
      simp only [syncCounterexampleNet, Fin.sum_univ_three] at h02
      norm_num at h02
      linarith [h12 t]
    have hu1 : Function.Periodic uBar 1 := fun t ↦ by
      have h := h01 (t + 1)
      rwa [add_sub_cancel_right] at h
    have husqrt2 : Function.Periodic uBar (Real.sqrt 2) := fun t ↦ by
      have ha := h01 (t + Real.sqrt 2)
      have hb := h12 (t + Real.sqrt 2)
      rw [add_sub_cancel_right] at hb
      exact ha.trans hb
    have hu_cont : Continuous uBar :=
      continuous_iff_continuousAt.mpr fun t ↦ (hsol 0 t).1.continuousAt
    have hu_const : ∀ t : ℝ, uBar t = uBar 0 :=
      periodic_const_of_one_and_sqrt_two hu_cont hu1 husqrt2
    let C : ℝ := activation 1 (uBar 0)
    have hv_deriv : ∀ t : ℝ, HasDerivAt vBar (-vBar t + C) t := fun t ↦ by
      have hv := (hsol 0 t).2
      simpa only [syncCounterexampleNet, zero_add, one_mul, zero_mul, sub_zero, div_one,
        hu_const (t - 1)] using hv
    let g : ℝ → ℝ := fun t ↦ (vBar t - C) * Real.exp t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ vBar s - C) (-vBar t + C) t :=
        (hv_deriv t).sub_const C
      have h2 := h1.mul (Real.hasDerivAt_exp t)
      convert h2 using 1
      ring
    have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
        (fun s ↦ (hg_deriv s).deriv) t 0
    have hgT : (vBar 0 - C) * (Real.exp T - 1) = 0 := by
      have hT0 := hg_const T
      have hvT0 : vBar T = vBar 0 := by simpa only [zero_add] using hvT 0
      simp only [g, hvT0, Real.exp_zero, mul_one] at hT0
      linarith
    have hexp_ne : Real.exp T - 1 ≠ 0 :=
      sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hT).ne'
    have hv0 : vBar 0 = C :=
      sub_eq_zero.mp ((mul_eq_zero.mp hgT).resolve_right hexp_ne)
    intro t
    refine ⟨hu_const t, ?_⟩
    have hgt := hg_const t
    simp only [g, hv0, sub_self, zero_mul, mul_eq_zero, Real.exp_ne_zero, or_false] at hgt
    rw [sub_eq_zero.mp hgt, hv0]

end Papers.arxiv_2509_22495
