module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothé Taminiau, Estelle Massart, Geovani
   Nunes Grapiglia, "Enhancing finite-difference based derivative-free optimization methods with
   machine learning", arXiv:2502.07435, https://arxiv.org/abs/2502.07435. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Find

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Surrogate-Enhanced Finite-Difference DFO

Core mathematical definitions, datasets, Sobolev learning loss, forward finite-difference
gradient approximations, and algorithmic state transitions for Taminiau, Massart, and Grapiglia
(2025), *Enhancing finite-difference-based derivative-free optimization methods with machine
learning* (`arXiv:2502.07435`).

## Main declarations

- `Papers.arxiv_2502_07435.sobolevLoss`: regularized Sobolev learning objective `L_{ℱ,𝒢}(θ)`
  combining zeroth-order squared errors on `ℱ`, first-order gradient errors on `𝒢`, and
  `ℓ₂` parameter regularization.
- `Papers.arxiv_2502_07435.fwdDiffGrad`: forward finite-difference gradient approximation
  `g_h(z)`.
- `Papers.arxiv_2502_07435.SurrogateArmijoCond`: Armijo line-search condition on a surrogate
  model.
- `Papers.arxiv_2502_07435.surrogateIter`, `Papers.arxiv_2502_07435.surrogateStepCount`,
  `Papers.arxiv_2502_07435.surrogateRun`: inner trajectory and stopping output of the
  `Surrogate` heuristic.
- `Papers.arxiv_2502_07435.baseMethodStep`: outer step of the finite-difference Base Method.
- `Papers.arxiv_2502_07435.Alg5State`, `Papers.arxiv_2502_07435.alg5State`: outer state
  trajectory of the Base Method with Surrogate Heuristic.
- `Papers.arxiv_2502_07435.stoppingIter`, `Papers.arxiv_2502_07435.avgSurrogateSteps`,
  `Papers.arxiv_2502_07435.surrogateGain`: stopping time `T(ε)`, average surrogate step
  count `S(T)`, and surrogate gain `η(S)`.

## Source correspondence

- `preprint.tex:195-212`: empirical and Sobolev losses.
- `preprint.tex:224-249`: `Surrogate`
  heuristic.
- `preprint.tex:276` (Assumption A1) and `preprint.tex:388-391` (Assumption A2): standing
  lower-boundedness and `L`-Lipschitz gradient assumptions.
- `preprint.tex:304-383`: Base Method and Base
  Method with Surrogate Heuristic.
- `preprint.tex:400-500`: complexity
  constants `σ_max`, `C_f`, `C_max`, `T(ε)`, `S(T)`, and `η(S)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_07435

open scoped NNReal

/-- Standard empirical mean-squared error loss `L_ℱ(θ)` on a function-value dataset `ℱ`. -/
noncomputable def empiricalLoss {n p : ℕ}
    (model : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ℱ : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (ℱ.card : ℝ)) * ∑ entry ∈ ℱ, (model θ entry.1 - entry.2) ^ 2

theorem empiricalLoss_def {n p : ℕ}
    (model : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ℱ : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (θ : EuclideanSpace ℝ (Fin p)) :
    empiricalLoss model ℱ θ =
      (1 / (ℱ.card : ℝ)) * ∑ entry ∈ ℱ, (model θ entry.1 - entry.2) ^ 2 :=
  rfl

/-- Regularized Sobolev learning objective `L_{ℱ,𝒢}(θ)` combining function-value errors on `ℱ`,
gradient-approximation errors on `𝒢`, and `ℓ₂` parameter regularization. -/
noncomputable def sobolevLoss {n p : ℕ}
    (model : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ℱ : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (𝒢 : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : ℝ) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (ℱ.card : ℝ)) * ∑ entry ∈ ℱ, (model θ entry.1 - entry.2) ^ 2 +
    (1 / (𝒢.card : ℝ)) * ∑ entry ∈ 𝒢, ‖gradient (model θ) entry.1 - entry.2‖ ^ 2 +
    lam * ‖θ‖ ^ 2

theorem sobolevLoss_def {n p : ℕ}
    (model : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ℱ : Finset (EuclideanSpace ℝ (Fin n) × ℝ))
    (𝒢 : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (lam : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    sobolevLoss model ℱ 𝒢 lam θ =
      (1 / (ℱ.card : ℝ)) * ∑ entry ∈ ℱ, (model θ entry.1 - entry.2) ^ 2 +
        (1 / (𝒢.card : ℝ)) * ∑ entry ∈ 𝒢, ‖gradient (model θ) entry.1 - entry.2‖ ^ 2 +
        lam * ‖θ‖ ^ 2 :=
  rfl

/-- Forward finite-difference gradient approximation `g_h(z)` of `f` at `z` with step size `h`,
defined coordinatewise by `[g_h(z)]_j = (f(z + h e_j) - f(z)) / h`. -/
noncomputable def fwdDiffGrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦
    (f (z + h • EuclideanSpace.single j 1) - f z) / h

theorem fwdDiffGrad_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    fwdDiffGrad f h z =
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦
        (f (z + h • EuclideanSpace.single j 1) - f z) / h :=
  rfl

@[simp]
theorem fwdDiffGrad_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    fwdDiffGrad f h z j = (f (z + h • EuclideanSpace.single j 1) - f z) / h :=
  rfl

/-- Assumption A1 (`preprint.tex:276`): the objective `f` is bounded below on `ℝⁿ` by `fLow`. -/
def IsBoundedBelowBy {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (fLow : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), fLow ≤ f x

theorem isBoundedBelowBy_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (fLow : ℝ) :
    IsBoundedBelowBy f fLow ↔ ∀ x : EuclideanSpace ℝ (Fin n), fLow ≤ f x :=
  Iff.rfl

/-- Assumption A2 (`preprint.tex:388-391`): `f` is everywhere differentiable on `ℝⁿ` and its
gradient `∇f` is `L`-Lipschitz continuous. -/
def HasLipschitzGradient {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0) : Prop :=
  Differentiable ℝ f ∧ LipschitzWith L (gradient f)

theorem hasLipschitzGradient_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ≥0) :
    HasLipschitzGradient f L ↔ Differentiable ℝ f ∧ LipschitzWith L (gradient f) :=
  Iff.rfl

/-- Step 2 Armijo decrease condition on the surrogate model `m` at iterate `vₜ` with Lipschitz
estimate `Lₜ`, Armijo parameter `ρ`, and backtracking exponent `ℓ`. -/
def SurrogateArmijoCond {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ Lₜ : ℝ) (vₜ : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) : Prop :=
  m vₜ - m (vₜ - (1 / ((2 : ℝ) ^ ℓ * Lₜ)) • gradient m vₜ) ≥
    ρ * (1 / ((2 : ℝ) ^ ℓ * Lₜ)) * ‖gradient m vₜ‖ ^ 2

theorem surrogateArmijoCond_iff {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ Lₜ : ℝ) (vₜ : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) :
    SurrogateArmijoCond m ρ Lₜ vₜ ℓ ↔
      m vₜ - m (vₜ - (1 / ((2 : ℝ) ^ ℓ * Lₜ)) • gradient m vₜ) ≥
        ρ * (1 / ((2 : ℝ) ^ ℓ * Lₜ)) * ‖gradient m vₜ‖ ^ 2 :=
  Iff.rfl

/-- Smallest nonnegative integer `ℓ` satisfying `SurrogateArmijoCond m ρ Lₜ vₜ ℓ` (defaulting to
`0` if no such `ℓ` exists). -/
noncomputable def surrogateBacktrackExp {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ Lₜ : ℝ) (vₜ : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical
  exact if h : ∃ ℓ : ℕ, SurrogateArmijoCond m ρ Lₜ vₜ ℓ then Nat.find h else 0

theorem surrogateBacktrackExp_def {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ Lₜ : ℝ) (vₜ : EuclideanSpace ℝ (Fin n)) :
    surrogateBacktrackExp m ρ Lₜ vₜ =
      @dite ℕ (∃ ℓ : ℕ, SurrogateArmijoCond m ρ Lₜ vₜ ℓ) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  classical
  rfl

/-- Candidate iterate `v̂ₜ = vₜ - (2^{ℓₜ} Lₜ)⁻¹ ∇m(vₜ)` produced in Step 2 of `Surrogate`. -/
noncomputable def surrogateCandidate {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ Lₜ : ℝ) (vₜ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let ℓ := surrogateBacktrackExp m ρ Lₜ vₜ
  vₜ - (1 / ((2 : ℝ) ^ ℓ * Lₜ)) • gradient m vₜ

theorem surrogateCandidate_def {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ Lₜ : ℝ) (vₜ : EuclideanSpace ℝ (Fin n)) :
    surrogateCandidate m ρ Lₜ vₜ =
      vₜ - (1 / ((2 : ℝ) ^ (surrogateBacktrackExp m ρ Lₜ vₜ) * Lₜ)) • gradient m vₜ :=
  rfl

/-- Internal state `(vₜ, Lₜ, ℱ⁺)` at step `t` of the `Surrogate` heuristic. -/
structure SurrogateIterState (n : ℕ) where
  /-- Current surrogate iterate `vₜ`. -/
  point : EuclideanSpace ℝ (Fin n)
  /-- Current surrogate Lipschitz estimate `Lₜ`. -/
  scale : ℝ
  /-- Accumulated new function-evaluation pairs `ℱ⁺`. -/
  evalSet : Finset (EuclideanSpace ℝ (Fin n) × ℝ)

/-- Unconditional recursive step `t ↦ (vₜ, Lₜ, ℱ⁺)` of `Surrogate`. -/
noncomputable def surrogateIter {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (σ ρ : ℝ) : ℕ → SurrogateIterState n
  | 0 => ⟨v, σ, ∅⟩
  | t + 1 =>
    let st := surrogateIter f m v σ ρ t
    let ℓ := surrogateBacktrackExp m ρ st.scale st.point
    let vHat := surrogateCandidate m ρ st.scale st.point
    let nextScale := (2 : ℝ) ^ ((ℓ : ℤ) - 1) * st.scale
    ⟨vHat, nextScale, insert (vHat, f vHat) st.evalSet⟩

@[simp]
theorem surrogateIter_zero {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (σ ρ : ℝ) :
    surrogateIter f m v σ ρ 0 = ⟨v, σ, ∅⟩ :=
  rfl

@[simp]
theorem surrogateIter_succ {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (σ ρ : ℝ) (t : ℕ) :
    surrogateIter f m v σ ρ (t + 1) =
      let st := surrogateIter f m v σ ρ t
      let ℓ := surrogateBacktrackExp m ρ st.scale st.point
      let vHat := surrogateCandidate m ρ st.scale st.point
      let nextScale := (2 : ℝ) ^ ((ℓ : ℤ) - 1) * st.scale
      ⟨vHat, nextScale, insert (vHat, f vHat) st.evalSet⟩ :=
  rfl

/-- Stopping condition at step `t` of `Surrogate`: Step 4 fails to achieve sufficient decrease
`f(vₜ) - f(v̂ₜ) ≥ ε² / (γ σ)`. -/
noncomputable def SurrogateStopsAt {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (σ ρ γ ε : ℝ) (t : ℕ) : Prop :=
  let st := surrogateIter f m v σ ρ t
  let vHat := surrogateCandidate m ρ st.scale st.point
  f st.point - f vHat < (1 / (γ * σ)) * ε ^ 2

theorem surrogateStopsAt_iff {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (σ ρ γ ε : ℝ) (t : ℕ) :
    SurrogateStopsAt f m v σ ρ γ ε t ↔
      let st := surrogateIter f m v σ ρ t
      f st.point - f (surrogateCandidate m ρ st.scale st.point) < (1 / (γ * σ)) * ε ^ 2 :=
  Iff.rfl

/-- Number of successful surrogate steps `t⁺` executed by `Surrogate` before termination
(defaulting to `0` if the stopping predicate were never met). -/
noncomputable def surrogateStepCount {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (σ ρ γ ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, SurrogateStopsAt f m v σ ρ γ ε t then Nat.find h else 0

theorem surrogateStepCount_def {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (σ ρ γ ε : ℝ) :
    surrogateStepCount f m v σ ρ γ ε =
      @dite ℕ (∃ t : ℕ, SurrogateStopsAt f m v σ ρ γ ε t) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  classical
  rfl

/-- Output tuple `(v⁺, t⁺, ℱ⁺)` returned by `Surrogate(v, f, ℱ, 𝒢, σ, ρ, λ, γ, ε)`. -/
noncomputable def surrogateRun {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (σ ρ γ ε : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℕ × Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
  let tPlus := surrogateStepCount f m v σ ρ γ ε
  let st := surrogateIter f m v σ ρ tPlus
  let vHat := surrogateCandidate m ρ st.scale st.point
  (st.point, tPlus, insert (vHat, f vHat) st.evalSet)

theorem surrogateRun_def {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (σ ρ γ ε : ℝ) :
    surrogateRun f m v σ ρ γ ε =
      let tPlus := surrogateStepCount f m v σ ρ γ ε
      let st := surrogateIter f m v σ ρ tPlus
      let vHat := surrogateCandidate m ρ st.scale st.point
      (st.point, tPlus, insert (vHat, f vHat) st.evalSet) :=
  rfl

/-- Finite-difference spacing `h_i = 2ε / (5 √n · 2^i σ_k)` in Step 1.1 of Algorithms 4 and 5. -/
noncomputable def fdStepSize (n : ℕ) (ε σ : ℝ) (i : ℕ) : ℝ :=
  2 * ε / (5 * Real.sqrt n * ((2 : ℝ) ^ i * σ))

theorem fdStepSize_def (n : ℕ) (ε σ : ℝ) (i : ℕ) :
    fdStepSize n ε σ i = 2 * ε / (5 * Real.sqrt n * ((2 : ℝ) ^ i * σ)) :=
  rfl

/-- Acceptance condition for inner index `i` in Steps 1.2–1.3 of Algorithms 4 and 5:
`‖g_{h_i}(x)‖₂ ≥ 4ε/5` and `f(x) - f(x - (2^i σ)⁻¹ g_{h_i}(x)) ≥ (8 · 2^i σ)⁻¹ ‖g_{h_i}(x)‖₂²`. -/
noncomputable def BaseInnerAccept {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ ε : ℝ) (i : ℕ) : Prop :=
  let h := fdStepSize n ε σ i
  let g := fwdDiffGrad f h x
  (4 * ε / 5 ≤ ‖g‖) ∧
    (1 / (8 * ((2 : ℝ) ^ i * σ)) * ‖g‖ ^ 2 ≤
      f x - f (x - (1 / ((2 : ℝ) ^ i * σ)) • g))

/-- Inner loop index `i_k` chosen in Step 1 of Algorithms 4 and 5 (the smallest `i ≥ 0`
satisfying `BaseInnerAccept`, defaulting to `0` if none exists). -/
noncomputable def baseInnerIdx {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, BaseInnerAccept f x σ ε i then Nat.find h else 0

theorem baseInnerIdx_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ ε : ℝ) :
    baseInnerIdx f x σ ε =
      @dite ℕ (∃ i : ℕ, BaseInnerAccept f x σ ε i) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  classical
  rfl

/-- Trial step `x_k⁺ = x_k - (2^{i_k} σ_k)⁻¹ g_{h_{i_k}}(x_k)` produced by Step 1.3 of
Algorithms 4 and 5. -/
noncomputable def baseTrialPoint {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ ε : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let i := baseInnerIdx f x σ ε
  let h := fdStepSize n ε σ i
  let g := fwdDiffGrad f h x
  x - (1 / ((2 : ℝ) ^ i * σ)) • g

theorem baseTrialPoint_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ ε : ℝ) :
    baseTrialPoint f x σ ε =
      let i := baseInnerIdx f x σ ε
      x - (1 / ((2 : ℝ) ^ i * σ)) • fwdDiffGrad f (fdStepSize n ε σ i) x :=
  rfl

/-- Scale parameter update `σ_{k+1} = max { 2^{i_k - 1} σ_k, σ_min }` in Step 2 of Algorithm 4
and Step 3 of Algorithm 5. -/
noncomputable def nextScaleParam (σ_min σ : ℝ) (i : ℕ) : ℝ :=
  max ((2 : ℝ) ^ ((i : ℤ) - 1) * σ) σ_min

theorem nextScaleParam_def (σ_min σ : ℝ) (i : ℕ) :
    nextScaleParam σ_min σ i = max ((2 : ℝ) ^ ((i : ℤ) - 1) * σ) σ_min :=
  rfl

/-- One outer iteration `(x_k, σ_k) ↦ (x_{k+1}, σ_{k+1})` of the Base Method. -/
noncomputable def baseMethodStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ_min ε : ℝ) (state : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  let i := baseInnerIdx f state.1 state.2 ε
  (baseTrialPoint f state.1 state.2 ε, nextScaleParam σ_min state.2 i)

/-- Outer state at iteration `k` of the Base Method with Surrogate Heuristic,
recording the iterate `x_k`, scale `σ_k`, accumulated datasets `ℱ_k`, `𝒢_k`, successful surrogate
step count `t_k` executed at iteration `k`, and cumulative evaluation bound `FE_k`. -/
structure Alg5State (n : ℕ) where
  /-- Current iterate `x_k`. -/
  point : EuclideanSpace ℝ (Fin n)
  /-- Current inverse-stepsize scale parameter `σ_k`. -/
  scale : ℝ
  /-- Accumulated zeroth-order dataset `ℱ`. -/
  fDataset : Finset (EuclideanSpace ℝ (Fin n) × ℝ)
  /-- Accumulated first-order finite-difference dataset `𝒢`. -/
  gDataset : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  /-- Number of successful surrogate steps `t_k` taken during iteration `k` (for `k ≥ 1`). -/
  lastSurrogateSteps : ℕ
  /-- Cumulative upper bound on function evaluations up to iteration `k`. -/
  evalCount : ℕ

/-- Surrogate model oracle `trainer ℱ 𝒢` representing Step 1 of `Surrogate`,
returning a surrogate function `m_θ : ℝⁿ → ℝ` trained on `(ℱ, 𝒢)`. -/
abbrev SurrogateTrainer (n : ℕ) :=
  Finset (EuclideanSpace ℝ (Fin n) × ℝ) →
  Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
  EuclideanSpace ℝ (Fin n) → ℝ

/-- Finite-difference sample points added to `ℱ` during inner iterations `0, ..., i_k` in Step 1.1
of Algorithm 5. -/
noncomputable def fdSampleSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (σ ε : ℝ) (i_k : ℕ) :
    Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (Finset.range (i_k + 1)).biUnion fun i ↦
    Finset.univ.image fun j : Fin n ↦
      let y := x + fdStepSize n ε σ i • EuclideanSpace.single j 1
      (y, f y)

/-- Outer iteration trajectory `k ↦ state_k` of the Base Method with Surrogate Heuristic. -/
noncomputable def alg5State {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (trainer : SurrogateTrainer n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ₀ σ_min ρ γ ε : ℝ) : ℕ → Alg5State n
  | 0 => ⟨x₀, σ₀, {(x₀, f x₀)}, ∅, 0, 0⟩
  | k + 1 =>
    let st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
    let i_k := baseInnerIdx f st.point st.scale ε
    let h_ik := fdStepSize n ε st.scale i_k
    let g_ik := fwdDiffGrad f h_ik st.point
    let xPlus := baseTrialPoint f st.point st.scale ε
    let ℱ₁ := st.fDataset ∪ fdSampleSet f st.point st.scale ε i_k ∪ {(xPlus, f xPlus)}
    let 𝒢₁ := insert (st.point, g_ik) st.gDataset
    let m := trainer ℱ₁ 𝒢₁
    let res := surrogateRun f m xPlus ((2 : ℝ) ^ i_k * st.scale) ρ γ ε
    let vPlus := res.1
    let t_k := res.2.1
    let ℱPlus := res.2.2
    ⟨vPlus, nextScaleParam σ_min st.scale i_k, ℱ₁ ∪ ℱPlus, 𝒢₁, t_k,
      st.evalCount + ((i_k + 1) * (n + 1) + (t_k + 1))⟩

@[simp]
theorem alg5State_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (trainer : SurrogateTrainer n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ₀ σ_min ρ γ ε : ℝ) :
    alg5State f trainer x₀ σ₀ σ_min ρ γ ε 0 = ⟨x₀, σ₀, {(x₀, f x₀)}, ∅, 0, 0⟩ :=
  rfl

@[simp]
theorem alg5State_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (trainer : SurrogateTrainer n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ₀ σ_min ρ γ ε : ℝ) (k : ℕ) :
    alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1) =
      let st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
      let i_k := baseInnerIdx f st.point st.scale ε
      let h_ik := fdStepSize n ε st.scale i_k
      let g_ik := fwdDiffGrad f h_ik st.point
      let xPlus := baseTrialPoint f st.point st.scale ε
      let ℱ₁ := st.fDataset ∪ fdSampleSet f st.point st.scale ε i_k ∪ {(xPlus, f xPlus)}
      let 𝒢₁ := insert (st.point, g_ik) st.gDataset
      let m := trainer ℱ₁ 𝒢₁
      let res := surrogateRun f m xPlus ((2 : ℝ) ^ i_k * st.scale) ρ γ ε
      let vPlus := res.1
      let t_k := res.2.1
      let ℱPlus := res.2.2
      ⟨vPlus, nextScaleParam σ_min st.scale i_k, ℱ₁ ∪ ℱPlus, 𝒢₁, t_k,
        st.evalCount + ((i_k + 1) * (n + 1) + (t_k + 1))⟩ :=
  rfl

/-- Upper bound `σ_max = 2 max { σ₀, 2L }` on the scale sequence. -/
def sigmaMax (σ₀ L : ℝ) : ℝ :=
  2 * max σ₀ (2 * L)

theorem sigmaMax_def (σ₀ L : ℝ) : sigmaMax σ₀ L = 2 * max σ₀ (2 * L) :=
  rfl

/-- Descent constant `C_f = (81 / 8) max { σ_max, L² / σ_min }`. -/
noncomputable def constCf (σ₀ σ_min L : ℝ) : ℝ :=
  (81 / 8 : ℝ) * max (sigmaMax σ₀ L) (L ^ 2 / σ_min)

theorem constCf_def (σ₀ σ_min L : ℝ) :
    constCf σ₀ σ_min L = (81 / 8 : ℝ) * max (sigmaMax σ₀ L) (L ^ 2 / σ_min) :=
  rfl

/-- Combined complexity constant `C_max = max { C_f, γ σ_max }`. -/
noncomputable def constCmax (σ₀ σ_min γ L : ℝ) : ℝ :=
  max (constCf σ₀ σ_min L) (γ * sigmaMax σ₀ L)

theorem constCmax_def (σ₀ σ_min γ L : ℝ) :
    constCmax σ₀ σ_min γ L = max (constCf σ₀ σ_min L) (γ * sigmaMax σ₀ L) :=
  rfl

/-- First outer iteration `T(ε) = inf { k ∈ ℕ | ‖∇f(x_k)‖₂ ≤ ε }` reaching an `ε`-approximate
stationary point (`preprint.tex:418`). -/
noncomputable def stoppingIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ‖gradient f (x k)‖ ≤ ε}

theorem stoppingIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    stoppingIter f x ε = sInf {k : ℕ | ‖gradient f (x k)‖ ≤ ε} :=
  rfl

/-- Average number of successful surrogate steps `S(T) = (1 / T) ∑_{k=0}^{T-1} t_k` over the
first `T` outer iterations (`preprint.tex:422`). -/
noncomputable def avgSurrogateSteps (t : ℕ → ℕ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, (t k : ℝ)

theorem avgSurrogateSteps_def (t : ℕ → ℕ) (T : ℕ) :
    avgSurrogateSteps t T = (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, (t k : ℝ) :=
  rfl

/-- Surrogate gain factor `η(S) = (1 + S / (2(n + 1))) / (1 + S)`. -/
noncomputable def surrogateGain (n : ℕ) (S : ℝ) : ℝ :=
  (1 + S / (2 * ((n : ℝ) + 1))) / (1 + S)

theorem surrogateGain_def (n : ℕ) (S : ℝ) :
    surrogateGain n S = (1 + S / (2 * ((n : ℝ) + 1))) / (1 + S) :=
  rfl

@[simp]
theorem surrogateGain_zero (n : ℕ) : surrogateGain n 0 = 1 := by
  simp [surrogateGain_def]

theorem surrogateGain_nonneg (n : ℕ) {S : ℝ} (hS : 0 ≤ S) : 0 ≤ surrogateGain n S := by
  rw [surrogateGain_def]
  positivity

end Papers.arxiv_2502_07435
