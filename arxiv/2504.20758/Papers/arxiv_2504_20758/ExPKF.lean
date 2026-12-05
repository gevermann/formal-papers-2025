module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naratip Santitissadeekorn, Martin Short,
   David J. B. Lloyd, "Influence network reconstruction from discrete time-series of count data
   modelled by multidimensional Hawkes processes", arXiv:2504.20758,
   https://arxiv.org/abs/2504.20758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2504_20758.HawkesModelAndSurrogate

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended Poisson–Kalman Filter (ExPKF) for Discrete-Time Hawkes Networks

Formalization of Section 4 of N. Santitissadeekorn, M. Short, and D. J. B. Lloyd,
*Influence network reconstruction from discrete time-series of count data modelled by
multidimensional Hawkes processes* (`arXiv:2504.20758`, `main_revised1_PhysD.tex`).

## Main declarations

* **Exponential count filter & Hawkes intensity bridge**: `expCountFilter`,
  `expCountFilter_eq_sum`, `expCountFilter_nat_eq_sum`, `hawkesLogParamsWeights`, and the bridge
  identity `exp_logSumExpIntensity_hawkesLogParamsWeights_eq`.
* **Log-sum-exp intensity, gradient, and Hessian**: `logSumExpIntensity`, `logSumExpGrad`,
  `logSumExpHess`, Fréchet derivative theorems `hasFDerivAt_logSumExpIntensity` and
  `hasFDerivAt_logSumExpGrad`, rank-one identity `outer_grad_eq_neg_hessian_add_diag`, and
  positive semidefiniteness `posSemidef_logSumExpHess`.
* **Multi-node block embedding & ExPKF recursion**: `nodeLogIntensity`, `nodeBlockGrad`,
  `nodeBlockHess`, `hasFDerivAt_nodeLogIntensity`, `hasFDerivAt_nodeBlockGrad`,
  `expkfPrecisionRaw`, `expkfPrecisionRank1`, `expkfPrecisionRaw_eq_rank1`,
  `expkfPrecisionRaw_posDef_of_le`, and `expkfMeanUpdate`.
* **Block-diagonal preservation, decoupling & Sherman–Morrison**: `IsBlockDiag`, `diagBlock`,
  `isBlockDiag_inv`, `expkf_preserves_isBlockDiag`, `expkf_hawkes_preserves_isBlockDiag_posDef`,
  `expkf_hawkesLogParams_preserves_isBlockDiag_posDef`, and `expkf_sherman_morrison_rank1_step`.
* **Non-vacuity witness**: `expkf_witness_m2` on `Fin 2 × Fin 3` with genuinely non-diagonal
  positive-definite covariance blocks and `hawkesLogParamsWeights`.

## Source correspondence

Corresponds to `main_revised1_PhysD.tex`, Section 4:
* Recursive count filter `S_k^i`: `expCountFilter`, `expCountFilter_eq_sum`,
  `hawkesLogParamsWeights`.
* ExPKF precision and mean equations (`eq:PKF`): `expkfPrecisionRaw`, `expkfMeanUpdate`,
  `expkfPrecisionRaw_posDef_of_le`.
* Block gradient (`eq:Dkj`) and Hessian rank-one identity (`eq:rank1condition`):
  `nodeLogIntensity`, `nodeBlockGrad`, `nodeBlockHess`, `hasFDerivAt_logSumExpIntensity`,
  `hasFDerivAt_logSumExpGrad`, `outer_grad_eq_neg_hessian_add_diag`, `posSemidef_logSumExpHess`,
  `hasFDerivAt_nodeLogIntensity`, `hasFDerivAt_nodeBlockGrad`.
* Rank-one precision update (`eq:invcovrank1`): `expkfPrecisionRank1`,
  `expkfPrecisionRaw_eq_rank1`, `expkf_sherman_morrison_rank1_step`. (In `eq:invcovrank1` of the
  preprint, the summation index is `i` while the diagonal matrix subscript is written
  `\Lambda^{(j)}`; this formalization uses the index-consistent `i`-th diagonal matrix.)
* Block-diagonal covariance propagation and node-wise parallel decoupling: `IsBlockDiag`,
  `isBlockDiag_inv`, `expkf_preserves_isBlockDiag`, `expkf_hawkes_preserves_isBlockDiag_posDef`,
  `expkf_hawkesLogParams_preserves_isBlockDiag_posDef`.
-/

@[expose] public section

namespace Papers.arxiv_2504_20758

open Matrix

/-! ### 1. Recursive exponential count filter -/

/-- Recursive exponential count filter `S_k` with decay factor `γ` and count sequence `ΔN`:
`S_0 = ΔN 0` and `S_{k + 1} = γ * S_k + ΔN (k + 1)`. -/
def expCountFilter (γ : ℝ) (ΔN : ℕ → ℝ) : ℕ → ℝ
  | 0 => ΔN 0
  | k + 1 => γ * expCountFilter γ ΔN k + ΔN (k + 1)

/-- Base value of `expCountFilter` at time `0`. -/
@[simp]
theorem expCountFilter_zero (γ : ℝ) (ΔN : ℕ → ℝ) : expCountFilter γ ΔN 0 = ΔN 0 := rfl

/-- One-step recurrence of `expCountFilter`. -/
@[simp]
theorem expCountFilter_succ (γ : ℝ) (ΔN : ℕ → ℝ) (k : ℕ) :
    expCountFilter γ ΔN (k + 1) = γ * expCountFilter γ ΔN k + ΔN (k + 1) := rfl

/-- Closed-form finite-sum formula for `expCountFilter`:
`expCountFilter γ ΔN k = ∑ l ∈ Finset.range (k + 1), γ ^ (k - l) * ΔN l`. -/
theorem expCountFilter_eq_sum (γ : ℝ) (ΔN : ℕ → ℝ) (k : ℕ) :
    expCountFilter γ ΔN k = ∑ l ∈ Finset.range (k + 1), γ ^ (k - l) * ΔN l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [expCountFilter_succ, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Nat.succ_sub hlk, pow_succ', mul_assoc]

/-- Nonnegativity of `expCountFilter` for nonnegative decay `γ` and nonnegative counts `ΔN`. -/
theorem expCountFilter_nonneg {γ : ℝ} {ΔN : ℕ → ℝ} (hγ : 0 ≤ γ) (hN : ∀ l, 0 ≤ ΔN l)
    (k : ℕ) : 0 ≤ expCountFilter γ ΔN k := by
  rw [expCountFilter_eq_sum]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg hγ _) (hN l)

/-- Coefficient vector `c : Fin (m + 1) → ℝ` of a discrete-time Hawkes intensity in
log-transformed parameters `[log μ, log α₁, ..., log αₘ]`: entry `0` is `1` and entry `j.succ`
is the exponential count filter `expCountFilter γ (ΔN j) k`. -/
def hawkesLogParamsWeights {m : ℕ} (γ : ℝ) (ΔN : Fin m → ℕ → ℝ) (k : ℕ) :
    Fin (m + 1) → ℝ :=
  Fin.cons 1 fun j ↦ expCountFilter γ (ΔN j) k

/-- Entry `0` of `hawkesLogParamsWeights` equals `1`. -/
@[simp]
theorem hawkesLogParamsWeights_zero {m : ℕ} (γ : ℝ) (ΔN : Fin m → ℕ → ℝ) (k : ℕ) :
    hawkesLogParamsWeights γ ΔN k 0 = 1 := rfl

/-- Successor entry of `hawkesLogParamsWeights` equals `expCountFilter γ (ΔN j) k`. -/
@[simp]
theorem hawkesLogParamsWeights_succ {m : ℕ} (γ : ℝ) (ΔN : Fin m → ℕ → ℝ) (k : ℕ) (j : Fin m) :
    hawkesLogParamsWeights γ ΔN k j.succ = expCountFilter γ (ΔN j) k := rfl

/-- Nonnegativity of all entries of `hawkesLogParamsWeights` when `0 ≤ γ` and `0 ≤ ΔN`. -/
theorem hawkesLogParamsWeights_nonneg {m : ℕ} {γ : ℝ} {ΔN : Fin m → ℕ → ℝ} (hγ : 0 ≤ γ)
    (hN : ∀ j l, 0 ≤ ΔN j l) (k : ℕ) (r : Fin (m + 1)) :
    0 ≤ hawkesLogParamsWeights γ ΔN k r := by
  refine Fin.cases ?_ (fun j ↦ ?_) r
  · simp
  · simpa using expCountFilter_nonneg hγ (hN j) k

/-- Natural-count specialization of `expCountFilter` equals the exponentially weighted excitation
sum used in `hawkesIntensityClosed`. -/
theorem expCountFilter_nat_eq_sum {γ : ℝ} (ΔN : ℕ → ℕ) (k : ℕ) :
    expCountFilter γ (fun l ↦ (ΔN l : ℝ)) k =
      ∑ l ∈ Finset.range (k + 1), γ ^ (k - l) * (ΔN l : ℝ) :=
  expCountFilter_eq_sum γ (fun l ↦ (ΔN l : ℝ)) k

/-! ### 2. Log-sum-exp intensity, Fréchet gradient, and Hessian -/

/-- Log-sum-exp conditional intensity `log (∑ r, c r * exp (θ r))` for weight vector `c` and
log-parameters `θ`. -/
noncomputable def logSumExpIntensity {κ : Type*} [Fintype κ] (c : κ → ℝ) (θ : κ → ℝ) : ℝ :=
  Real.log (∑ r, c r * Real.exp (θ r))

/-- Definitional unfolding lemma for `logSumExpIntensity`. -/
theorem logSumExpIntensity_def {κ : Type*} [Fintype κ] (c : κ → ℝ) (θ : κ → ℝ) :
    logSumExpIntensity c θ = Real.log (∑ r, c r * Real.exp (θ r)) := rfl

/-- Exact normalized exponential gradient `(c r * exp (θ r)) / ∑ u, c u * exp (θ u)` of
`logSumExpIntensity`. -/
noncomputable def logSumExpGrad {κ : Type*} [Fintype κ] (c : κ → ℝ) (θ : κ → ℝ) (r : κ) : ℝ :=
  (c r * Real.exp (θ r)) / ∑ u, c u * Real.exp (θ u)

/-- Definitional equation for `logSumExpGrad`. -/
theorem logSumExpGrad_def {κ : Type*} [Fintype κ] (c : κ → ℝ) (θ : κ → ℝ) (r : κ) :
    logSumExpGrad c θ r = (c r * Real.exp (θ r)) / ∑ u, c u * Real.exp (θ u) := rfl

/-- Exact Hessian matrix `diagonal g - vecMulVec g g` where `g = logSumExpGrad c θ`. -/
noncomputable def logSumExpHess {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) (θ : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal (logSumExpGrad c θ) -
    Matrix.vecMulVec (logSumExpGrad c θ) (logSumExpGrad c θ)

/-- Definitional equation for `logSumExpHess`. -/
theorem logSumExpHess_def {κ : Type*} [Fintype κ] [DecidableEq κ] (c : κ → ℝ) (θ : κ → ℝ) :
    logSumExpHess c θ =
      Matrix.diagonal (logSumExpGrad c θ) -
        Matrix.vecMulVec (logSumExpGrad c θ) (logSumExpGrad c θ) := rfl

/-- Entrywise formula for `logSumExpHess`. -/
@[simp]
theorem logSumExpHess_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) (θ : κ → ℝ) (r s : κ) :
    logSumExpHess c θ r s =
      (if r = s then logSumExpGrad c θ r else 0) -
        logSumExpGrad c θ r * logSumExpGrad c θ s := by
  simp [logSumExpHess_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Positivity of the weighted exponential sum when `0 ≤ c` and at least one weight is positive. -/
theorem sum_weighted_exp_pos {κ : Type*} [Fintype κ] {c : κ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hpos : ∃ r, 0 < c r) (θ : κ → ℝ) : 0 < ∑ r, c r * Real.exp (θ r) := by
  obtain ⟨r₀, hr₀⟩ := hpos
  refine Finset.sum_pos' (fun r _ ↦ mul_nonneg (hc r) (Real.exp_pos _).le)
    ⟨r₀, Finset.mem_univ r₀, mul_pos hr₀ (Real.exp_pos _)⟩

/-- Strict positivity of the weighted exponential sum for `hawkesLogParamsWeights` whenever
`0 ≤ γ` and `∀ j l, 0 ≤ ΔN j l` (since index `0` carries weight `1 > 0`). -/
theorem sum_hawkesLogParamsWeights_exp_pos {m : ℕ} {γ : ℝ} {ΔN : Fin m → ℕ → ℝ}
    (hγ : 0 ≤ γ) (hN : ∀ j l, 0 ≤ ΔN j l) (k : ℕ) (θ : Fin (m + 1) → ℝ) :
    0 < ∑ r, hawkesLogParamsWeights γ ΔN k r * Real.exp (θ r) :=
  sum_weighted_exp_pos (hawkesLogParamsWeights_nonneg hγ hN k) ⟨0, by simp⟩ θ

/-- Bridge between Section 3 (`hawkesIntensityRec`, `hawkesIntensityClosed`) and Section 4
(`expCountFilter`, `hawkesLogParamsWeights`, `logSumExpIntensity`): for `0 < μ`, `∀ j, 0 < α j`,
and `0 ≤ γ`, with log-parameters `θ = Fin.cons (Real.log μ) (fun j ↦ Real.log (α j))`,
`Real.exp (logSumExpIntensity (hawkesLogParamsWeights γ (fun j l ↦ (ΔN l j : ℝ)) k) θ)`
equals both `hawkesIntensityClosed μ α γ ΔN (k + 1)` and `hawkesIntensityRec μ α γ ΔN (k + 1)`. -/
theorem exp_logSumExpIntensity_hawkesLogParamsWeights_eq {m : ℕ} {μ γ : ℝ} {α : Fin m → ℝ}
    (hμ : 0 < μ) (hα : ∀ j, 0 < α j) (hγ : 0 ≤ γ) (ΔN : ℕ → Fin m → ℕ) (k : ℕ) :
    let c := hawkesLogParamsWeights γ (fun j l ↦ (ΔN l j : ℝ)) k
    let θ : Fin (m + 1) → ℝ := Fin.cons (Real.log μ) (fun j ↦ Real.log (α j))
    Real.exp (logSumExpIntensity c θ) = hawkesIntensityClosed μ α γ ΔN (k + 1) ∧
      Real.exp (logSumExpIntensity c θ) = hawkesIntensityRec μ α γ ΔN (k + 1) := by
  dsimp only
  set c := hawkesLogParamsWeights γ (fun j l ↦ (ΔN l j : ℝ)) k
  set θ : Fin (m + 1) → ℝ := Fin.cons (Real.log μ) (fun j ↦ Real.log (α j))
  have hsum_pos : 0 < ∑ r, c r * Real.exp (θ r) :=
    sum_hawkesLogParamsWeights_exp_pos hγ (fun _ _ ↦ Nat.cast_nonneg _) k θ
  have hsum_eq : ∑ r, c r * Real.exp (θ r) = hawkesIntensityClosed μ α γ ΔN (k + 1) := by
    rw [Fin.sum_univ_succ]
    simp only [c, θ, hawkesLogParamsWeights_zero, hawkesLogParamsWeights_succ, Fin.cons_zero,
      Fin.cons_succ, one_mul, Real.exp_log hμ]
    have hαexp : ∀ j : Fin m, Real.exp (Real.log (α j)) = α j := fun j ↦ Real.exp_log (hα j)
    simp_rw [hαexp]
    have hterm : (∑ j : Fin m, expCountFilter γ (fun l ↦ (ΔN l j : ℝ)) k * α j) =
        ∑ ℓ ∈ Finset.Icc 1 (k + 1), hawkesExcitationInput α ΔN ℓ * γ ^ (k + 1 - ℓ) := by
      simp_rw [expCountFilter_nat_eq_sum, Finset.sum_mul, Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_bij (fun l _ ↦ l + 1) ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_range] at hl
        simp only [Finset.mem_Icc]
        omega
      · intro l₁ _ l₂ _ h
        omega
      · intro ℓ hℓ
        simp only [Finset.mem_Icc] at hℓ
        exact ⟨ℓ - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro l hl
        simp only [Finset.mem_range] at hl
        have hexp : k + 1 - (l + 1) = k - l := by omega
        rw [hexp, hawkesExcitationInput_succ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    rw [hterm, hawkesIntensityClosed_def]
  have hclosed : Real.exp (logSumExpIntensity c θ) = hawkesIntensityClosed μ α γ ΔN (k + 1) := by
    rw [logSumExpIntensity_def, Real.exp_log hsum_pos, hsum_eq]
  exact ⟨hclosed, hclosed.trans (hawkesIntensityRec_eq_closed μ α γ ΔN (k + 1)).symm⟩

/-- Nonnegativity of `logSumExpGrad c θ r` whenever `∀ u, 0 ≤ c u`. -/
theorem logSumExpGrad_nonneg {κ : Type*} [Fintype κ] {c : κ → ℝ} (hc : ∀ u, 0 ≤ c u)
    (θ : κ → ℝ) (r : κ) : 0 ≤ logSumExpGrad c θ r :=
  div_nonneg (mul_nonneg (hc r) (Real.exp_pos _).le)
    (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hc u) (Real.exp_pos _).le)

/-- Sum of `logSumExpGrad c θ` equals `1` whenever the weighted exponential sum is nonzero. -/
theorem sum_logSumExpGrad_eq_one {κ : Type*} [Fintype κ] {c : κ → ℝ} {θ : κ → ℝ}
    (hZ : ∑ u, c u * Real.exp (θ u) ≠ 0) : ∑ r, logSumExpGrad c θ r = 1 := by
  simp only [logSumExpGrad_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hZ

/-- Continuous linear functional `v ↦ ∑ r, w r * v r` on `κ → ℝ`. -/
noncomputable def dotCLM {κ : Type*} [Fintype κ] (w : κ → ℝ) : (κ → ℝ) →L[ℝ] ℝ :=
  ∑ r, w r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) r

/-- Evaluation of `dotCLM w` on a tangent vector `v : κ → ℝ`. -/
@[simp]
theorem dotCLM_apply {κ : Type*} [Fintype κ] (w v : κ → ℝ) :
    dotCLM w v = ∑ r, w r * v r := by
  simp [dotCLM]

/-- Continuous linear map `v ↦ M *ᵥ v` associated to a real matrix `M : Matrix α β ℝ`. -/
noncomputable def mulVecCLM {α β : Type*} [Fintype β] (M : Matrix α β ℝ) :
    (β → ℝ) →L[ℝ] (α → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ dotCLM (M i)

/-- Evaluation of `mulVecCLM M` on `v : β → ℝ` equals `M *ᵥ v`. -/
@[simp]
theorem mulVecCLM_apply {α β : Type*} [Fintype β] (M : Matrix α β ℝ) (v : β → ℝ) :
    mulVecCLM M v = M *ᵥ v := by
  ext i
  simp [mulVecCLM, Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_weightedExpSum {κ : Type*} [Fintype κ] (c : κ → ℝ) (θ : κ → ℝ) :
    HasFDerivAt (fun θ' : κ → ℝ ↦ ∑ r, c r * Real.exp (θ' r))
      (∑ r, (c r * Real.exp (θ r)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r)
      θ := by
  refine HasFDerivAt.fun_sum fun r _ ↦ ?_
  have h1 : HasFDerivAt (fun θ' : κ → ℝ ↦ Real.exp (θ' r))
      (Real.exp (θ r) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r) θ :=
    (hasFDerivAt_apply (𝕜 := ℝ) r θ).exp
  simpa only [smul_smul] using h1.const_mul (c r)

/-- Exact Fréchet derivative of `θ ↦ logSumExpIntensity c θ` when `∑ r, c r * exp (θ r) ≠ 0`. -/
theorem hasFDerivAt_logSumExpIntensity {κ : Type*} [Fintype κ] (c : κ → ℝ) (θ : κ → ℝ)
    (hZ : ∑ r, c r * Real.exp (θ r) ≠ 0) :
    HasFDerivAt (logSumExpIntensity c) (dotCLM (logSumExpGrad c θ)) θ := by
  have hlog : HasFDerivAt (logSumExpIntensity c)
      ((∑ u, c u * Real.exp (θ u))⁻¹ •
        ∑ r, (c r * Real.exp (θ r)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r) θ :=
    (hasFDerivAt_weightedExpSum c θ).log hZ
  refine hlog.congr_fderiv ?_
  ext v
  simp [dotCLM_apply, logSumExpGrad_def, div_eq_inv_mul, Finset.mul_sum, mul_assoc]

/-- Explicit evaluation of `fderiv ℝ (logSumExpIntensity c) θ` on `v : κ → ℝ`. -/
theorem fderiv_logSumExpIntensity_apply {κ : Type*} [Fintype κ] (c : κ → ℝ) (θ v : κ → ℝ)
    (hZ : ∑ r, c r * Real.exp (θ r) ≠ 0) :
    fderiv ℝ (logSumExpIntensity c) θ v = ∑ r, logSumExpGrad c θ r * v r := by
  rw [(hasFDerivAt_logSumExpIntensity c θ hZ).fderiv, dotCLM_apply]

/-- Exact Fréchet derivative of `θ ↦ logSumExpGrad c θ r` when `∑ u, c u * exp (θ u) ≠ 0`,
matching the `r`-th row of `logSumExpHess c θ`. -/
theorem hasFDerivAt_logSumExpGrad {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) (θ : κ → ℝ) (r : κ) (hZ : ∑ u, c u * Real.exp (θ u) ≠ 0) :
    HasFDerivAt (fun θ' ↦ logSumExpGrad c θ' r) (dotCLM (logSumExpHess c θ r)) θ := by
  set Z : (κ → ℝ) → ℝ := fun θ' ↦ ∑ u, c u * Real.exp (θ' u)
  set num : (κ → ℝ) → ℝ := fun θ' ↦ c r * Real.exp (θ' r)
  have hnum : HasFDerivAt num
      ((c r * Real.exp (θ r)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r)
      θ := by
    have h1 := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ ↦ ℝ) r θ).exp
    simpa only [smul_smul] using h1.const_mul (c r)
  have hZderiv := hasFDerivAt_weightedExpSum c θ
  have hZinv : HasFDerivAt (fun θ' ↦ (Z θ')⁻¹)
      (-(Z θ ^ 2)⁻¹ • ∑ s, (c s * Real.exp (θ s)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) s) θ :=
    (hasDerivAt_inv hZ).comp_hasFDerivAt θ hZderiv
  have hprod : HasFDerivAt (fun θ' ↦ num θ' * (Z θ')⁻¹) _ θ := hnum.mul hZinv
  have hfun : (fun θ' ↦ num θ' * (Z θ')⁻¹) = fun θ' ↦ logSumExpGrad c θ' r := by
    ext θ'; simp [logSumExpGrad_def, num, Z, div_eq_mul_inv]
  rw [hfun] at hprod
  refine hprod.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    dotCLM_apply, logSumExpHess_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [num, Z, logSumExpGrad_def]
  have hterm :
      (c r * Real.exp (θ r)) * (-((∑ u, c u * Real.exp (θ u)) ^ 2)⁻¹ *
          ∑ s, c s * Real.exp (θ s) * v s) =
        -∑ s, (c r * Real.exp (θ r) / ∑ u, c u * Real.exp (θ u)) *
          ((c s * Real.exp (θ s) / ∑ u, c u * Real.exp (θ u)) * v s) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    field_simp [hZ]
  rw [sub_eq_add_neg, add_comm]
  congr 1
  · ring
  · simpa only [mul_assoc] using hterm

/-- Explicit evaluation of `fderiv ℝ (fun θ' ↦ logSumExpGrad c θ' r) θ` on `v : κ → ℝ`. -/
theorem fderiv_logSumExpGrad_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) (θ v : κ → ℝ) (r : κ) (hZ : ∑ u, c u * Real.exp (θ u) ≠ 0) :
    fderiv ℝ (fun θ' ↦ logSumExpGrad c θ' r) θ v = ∑ s, logSumExpHess c θ r s * v s := by
  rw [(hasFDerivAt_logSumExpGrad c θ r hZ).fderiv, dotCLM_apply]

/-- Vector-valued Fréchet derivative of `logSumExpGrad c`, showing `logSumExpHess c θ`
represents the second Fréchet derivative of `logSumExpIntensity c` at `θ`. -/
theorem hasFDerivAt_logSumExpGrad_vec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) (θ : κ → ℝ) (hZ : ∑ u, c u * Real.exp (θ u) ≠ 0) :
    HasFDerivAt (logSumExpGrad c) (mulVecCLM (logSumExpHess c θ)) θ :=
  hasFDerivAt_pi.mpr fun r ↦ hasFDerivAt_logSumExpGrad c θ r hZ

/-- Rank-one outer-product identity:
`vecMulVec (logSumExpGrad c θ) (logSumExpGrad c θ) = -logSumExpHess c θ + diagonal ...`. -/
theorem outer_grad_eq_neg_hessian_add_diag {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : κ → ℝ) (θ : κ → ℝ) :
    Matrix.vecMulVec (logSumExpGrad c θ) (logSumExpGrad c θ) =
      -logSumExpHess c θ + Matrix.diagonal (logSumExpGrad c θ) := by
  rw [logSumExpHess_def]
  abel

/-- Positive semidefiniteness of `logSumExpHess c θ` when `∀ r, 0 ≤ c r` and
`0 < ∑ r, c r * Real.exp (θ r)`. -/
theorem posSemidef_logSumExpHess {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : κ → ℝ} (hc : ∀ r, 0 ≤ c r) (θ : κ → ℝ)
    (hZ : 0 < ∑ r, c r * Real.exp (θ r)) :
    (logSumExpHess c θ).PosSemidef := by
  set g := logSumExpGrad c θ
  have hg_nonneg : ∀ r, 0 ≤ g r := fun r ↦ logSumExpGrad_nonneg hc θ r
  have hg_sum : ∑ r, g r = 1 := sum_logSumExpGrad_eq_one hZ.ne'
  have hsymm : (logSumExpHess c θ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, logSumExpHess_def]
    ext r s
    by_cases hrs : r = s
    · subst hrs; simp [Matrix.vecMulVec_apply]
    · simp [Matrix.vecMulVec_apply, hrs, Ne.symm hrs, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  have hcs :
      (∑ r, g r * x r) ^ 2 ≤ (∑ r, g r * x r ^ 2) * ∑ r, g r :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun r _ ↦ mul_nonneg (hg_nonneg r) (sq_nonneg _))
      (fun r _ ↦ hg_nonneg r)
      (fun r _ ↦ by ring_nf; exact le_rfl)
  rw [hg_sum, mul_one] at hcs
  have hquad :
      (star x) ⬝ᵥ (logSumExpHess c θ *ᵥ x) =
        (∑ r, g r * x r ^ 2) - (∑ r, g r * x r) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, logSumExpHess_apply, sub_mul,
      Finset.sum_sub_distrib, mul_sub]
    have hdiag :
        (∑ r, x r * ∑ s, (if r = s then g r else 0) * x s) = ∑ r, g r * x r ^ 2 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [ite_mul, Finset.sum_ite_eq, sq]
      ring
    have hout :
        (∑ r, x r * ∑ s, g r * g s * x s) = (∑ r, g r * x r) ^ 2 := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hdiag, hout]
  rw [hquad]
  linarith

/-! ### 3. Multi-node block embedding and ExPKF precision/mean recursion -/

/-- Node `i`'s embedded log-intensity `logSumExpIntensity c (fun r ↦ θ (i, r))` on
`Fin m × Fin (m + 1) → ℝ`. -/
noncomputable def nodeLogIntensity {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) : ℝ :=
  logSumExpIntensity c (fun r ↦ θ (i, r))

/-- Definitional equation for `nodeLogIntensity`. -/
theorem nodeLogIntensity_def {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) :
    nodeLogIntensity i c θ = logSumExpIntensity c (fun r ↦ θ (i, r)) := rfl

/-- Embedded block gradient of node `i`'s log-intensity: supported on block `i`
and zero on all blocks `j ≠ i`. -/
noncomputable def nodeBlockGrad {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) : Fin m × Fin (m + 1) → ℝ :=
  fun jr ↦ if jr.1 = i then logSumExpGrad c (fun s ↦ θ (i, s)) jr.2 else 0

/-- Entrywise evaluation of `nodeBlockGrad`. -/
@[simp]
theorem nodeBlockGrad_apply {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) (j : Fin m) (r : Fin (m + 1)) :
    nodeBlockGrad i c θ (j, r) =
      if j = i then logSumExpGrad c (fun s ↦ θ (i, s)) r else 0 := rfl

/-- On-block evaluation of `nodeBlockGrad`. -/
theorem nodeBlockGrad_apply_self {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    nodeBlockGrad i c θ (i, r) = logSumExpGrad c (fun s ↦ θ (i, s)) r := by
  simp

/-- Off-block vanishing of `nodeBlockGrad` when `j ≠ i`. -/
theorem nodeBlockGrad_apply_ne {m : ℕ} {i j : Fin m} (hij : j ≠ i) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    nodeBlockGrad i c θ (j, r) = 0 := by
  simp [hij]

/-- Embedded block-supported Hessian of node `i`'s log-intensity:
`diagonal (nodeBlockGrad i c θ) - vecMulVec (nodeBlockGrad i c θ) (nodeBlockGrad i c θ)`. -/
noncomputable def nodeBlockHess {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) :
    Matrix (Fin m × Fin (m + 1)) (Fin m × Fin (m + 1)) ℝ :=
  Matrix.diagonal (nodeBlockGrad i c θ) -
    Matrix.vecMulVec (nodeBlockGrad i c θ) (nodeBlockGrad i c θ)

/-- Definitional equation for `nodeBlockHess`. -/
theorem nodeBlockHess_def {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) :
    nodeBlockHess i c θ =
      Matrix.diagonal (nodeBlockGrad i c θ) -
        Matrix.vecMulVec (nodeBlockGrad i c θ) (nodeBlockGrad i c θ) := rfl

/-- On-block `(i, i)` entries of `nodeBlockHess i c θ` equal `logSumExpHess`. -/
@[simp]
theorem nodeBlockHess_apply_self {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) (r₁ r₂ : Fin (m + 1)) :
    nodeBlockHess i c θ (i, r₁) (i, r₂) = logSumExpHess c (fun s ↦ θ (i, s)) r₁ r₂ := by
  simp [nodeBlockHess_def, logSumExpHess_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]

/-- Off-block row vanishing of `nodeBlockHess`. -/
theorem nodeBlockHess_apply_ne_left {m : ℕ} {i j₁ : Fin m} (hij : j₁ ≠ i)
    (c : Fin (m + 1) → ℝ) (θ : Fin m × Fin (m + 1) → ℝ)
    (r₁ : Fin (m + 1)) (j₂ : Fin m) (r₂ : Fin (m + 1)) :
    nodeBlockHess i c θ (j₁, r₁) (j₂, r₂) = 0 := by
  simp [nodeBlockHess_def, Matrix.diagonal_apply, Matrix.vecMulVec_apply, hij]

/-- Off-block column vanishing of `nodeBlockHess`. -/
theorem nodeBlockHess_apply_ne_right {m : ℕ} {i j₂ : Fin m} (hij : j₂ ≠ i)
    (c : Fin (m + 1) → ℝ) (θ : Fin m × Fin (m + 1) → ℝ)
    (j₁ : Fin m) (r₁ r₂ : Fin (m + 1)) :
    nodeBlockHess i c θ (j₁, r₁) (j₂, r₂) = 0 := by
  by_cases h1 : j₁ = i
  · subst h1
    have hne : (j₁, r₁) ≠ (j₂, r₂) := fun h ↦ hij (congrArg Prod.fst h).symm
    simp [nodeBlockHess_def, Matrix.diagonal_apply_ne _ hne, Matrix.vecMulVec_apply, hij]
  · exact nodeBlockHess_apply_ne_left h1 c θ r₁ j₂ r₂

/-- Positive semidefiniteness of `nodeBlockHess i c θ` when `∀ r, 0 ≤ c r` and
`0 < ∑ r, c r * Real.exp (θ (i, r))`. -/
theorem posSemidef_nodeBlockHess {m : ℕ} (i : Fin m) {c : Fin (m + 1) → ℝ} (hc : ∀ r, 0 ≤ c r)
    (θ : Fin m × Fin (m + 1) → ℝ) (hZ : 0 < ∑ r, c r * Real.exp (θ (i, r))) :
    (nodeBlockHess i c θ).PosSemidef := by
  have hsymm : (nodeBlockHess i c θ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, nodeBlockHess_def]
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [Matrix.vecMulVec_apply]
    · simp [Matrix.vecMulVec_apply, hpq, Ne.symm hpq, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  have hloc := (posSemidef_logSumExpHess hc (fun s ↦ θ (i, s)) hZ).dotProduct_mulVec_nonneg
    (fun r ↦ x (i, r))
  have hcollapse :
      (star x) ⬝ᵥ (nodeBlockHess i c θ *ᵥ x) =
        (star fun r ↦ x (i, r)) ⬝ᵥ
          (logSumExpHess c (fun s ↦ θ (i, s)) *ᵥ fun r ↦ x (i, r)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · refine congrArg (x (i, r₁) * ·) (Finset.sum_congr rfl fun r₂ _ ↦ ?_)
        rw [nodeBlockHess_apply_self]
      · intro j₂ _ hj₂
        simp [nodeBlockHess_apply_ne_right hj₂]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j₁ _ hj₁
      simp [nodeBlockHess_apply_ne_left hj₁]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hcollapse]
  exact hloc

private noncomputable def sliceNodeCLM {m : ℕ} (i : Fin m) :
    (Fin m × Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  Pi.compRightL ℝ (fun _ : Fin m × Fin (m + 1) ↦ ℝ) (Prod.mk i)

private lemma dot_nodeBlockGrad_eq {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) :
    (dotCLM (logSumExpGrad c (fun s ↦ θ (i, s)))).comp (sliceNodeCLM i) =
      dotCLM (nodeBlockGrad i c θ) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, dotCLM_apply, sliceNodeCLM, Pi.compRightL_apply,
    Fintype.sum_prod_type, nodeBlockGrad_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact Fréchet derivative of `nodeLogIntensity i c`. -/
theorem hasFDerivAt_nodeLogIntensity {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) (hZ : ∑ r, c r * Real.exp (θ (i, r)) ≠ 0) :
    HasFDerivAt (nodeLogIntensity i c) (dotCLM (nodeBlockGrad i c θ)) θ := by
  have hcomp : HasFDerivAt (fun θ' ↦ logSumExpIntensity c (sliceNodeCLM i θ'))
      ((dotCLM (logSumExpGrad c (sliceNodeCLM i θ))).comp (sliceNodeCLM i)) θ :=
    (hasFDerivAt_logSumExpIntensity c (sliceNodeCLM i θ) hZ).comp θ
      (sliceNodeCLM i).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  exact dot_nodeBlockGrad_eq i c θ

/-- Explicit evaluation of `fderiv ℝ (nodeLogIntensity i c) θ` on `v`. -/
theorem fderiv_nodeLogIntensity_apply {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ v : Fin m × Fin (m + 1) → ℝ) (hZ : ∑ r, c r * Real.exp (θ (i, r)) ≠ 0) :
    fderiv ℝ (nodeLogIntensity i c) θ v = ∑ jr, nodeBlockGrad i c θ jr * v jr := by
  rw [(hasFDerivAt_nodeLogIntensity i c θ hZ).fderiv, dotCLM_apply]

/-- Coordinatewise Fréchet derivative of `nodeBlockGrad i c` at `(j, r)`. -/
theorem hasFDerivAt_nodeBlockGrad_coord {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) (j : Fin m) (r : Fin (m + 1))
    (hZ : ∑ s, c s * Real.exp (θ (i, s)) ≠ 0) :
    HasFDerivAt (fun θ' ↦ nodeBlockGrad i c θ' (j, r))
      (dotCLM (nodeBlockHess i c θ (j, r))) θ := by
  by_cases hj : j = i
  · subst hj
    have hcomp : HasFDerivAt (fun θ' ↦ logSumExpGrad c (sliceNodeCLM j θ') r)
        ((dotCLM (logSumExpHess c (sliceNodeCLM j θ) r)).comp (sliceNodeCLM j)) θ :=
      (hasFDerivAt_logSumExpGrad c (sliceNodeCLM j θ) r hZ).comp θ
        (sliceNodeCLM j).hasFDerivAt
    have hfun : (fun θ' ↦ logSumExpGrad c (sliceNodeCLM j θ') r) =
        fun θ' ↦ nodeBlockGrad j c θ' (j, r) := by
      ext θ'
      change logSumExpGrad c (fun s ↦ θ' (j, s)) r = nodeBlockGrad j c θ' (j, r)
      rw [nodeBlockGrad_apply_self]
    rw [hfun] at hcomp
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, dotCLM_apply, sliceNodeCLM, Pi.compRightL_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      change logSumExpHess c (fun s ↦ θ (j, s)) r s * v (j, s) =
        nodeBlockHess j c θ (j, r) (j, s) * v (j, s)
      rw [nodeBlockHess_apply_self]
    · intro k _ hk
      simp [nodeBlockHess_apply_ne_right hk]
    · intro hi; exact absurd (Finset.mem_univ j) hi
  · have hzero : (fun θ' ↦ nodeBlockGrad i c θ' (j, r)) = fun _ ↦ 0 := by
      ext θ'; simp [hj]
    have hderiv0 : dotCLM (nodeBlockHess i c θ (j, r)) = 0 := by
      ext v
      simp only [dotCLM_apply, Fintype.sum_prod_type]
      refine Eq.trans (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_) rfl
      rw [nodeBlockHess_apply_ne_left hj, zero_mul]
    rw [hzero, hderiv0]
    exact hasFDerivAt_const 0 θ

/-- Exact Fréchet derivative of `nodeBlockGrad i c`, represented by `nodeBlockHess i c θ`. -/
theorem hasFDerivAt_nodeBlockGrad {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) (hZ : ∑ r, c r * Real.exp (θ (i, r)) ≠ 0) :
    HasFDerivAt (nodeBlockGrad i c) (mulVecCLM (nodeBlockHess i c θ)) θ :=
  hasFDerivAt_pi.mpr fun jr ↦ hasFDerivAt_nodeBlockGrad_coord i c θ jr.1 jr.2 hZ

/-- Explicit evaluation of `fderiv ℝ (nodeBlockGrad i c) θ` on `v`, matching `nodeBlockHess`. -/
theorem fderiv_nodeBlockGrad_apply {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ v : Fin m × Fin (m + 1) → ℝ) (hZ : ∑ r, c r * Real.exp (θ (i, r)) ≠ 0) :
    fderiv ℝ (nodeBlockGrad i c) θ v = (nodeBlockHess i c θ) *ᵥ v := by
  rw [(hasFDerivAt_nodeBlockGrad i c θ hZ).fderiv, mulVecCLM_apply]

/-- Raw ExPKF posterior precision update:
`P_prior_inv + ∑ i, ((lam i * dt) • vecMulVec (g i) (g i) - (ΔN i - lam i * dt) • H i)`. -/
def expkfPrecisionRaw {ι α : Type*} [Fintype ι] (P_prior_inv : Matrix α α ℝ)
    (lam ΔN : ι → ℝ) (dt : ℝ) (g : ι → α → ℝ) (H : ι → Matrix α α ℝ) : Matrix α α ℝ :=
  P_prior_inv +
    ∑ i, ((lam i * dt) • Matrix.vecMulVec (g i) (g i) - (ΔN i - lam i * dt) • H i)

/-- Definitional equation for `expkfPrecisionRaw`. -/
theorem expkfPrecisionRaw_def {ι α : Type*} [Fintype ι] (P_prior_inv : Matrix α α ℝ)
    (lam ΔN : ι → ℝ) (dt : ℝ) (g : ι → α → ℝ) (H : ι → Matrix α α ℝ) :
    expkfPrecisionRaw P_prior_inv lam ΔN dt g H =
      P_prior_inv +
        ∑ i, ((lam i * dt) • Matrix.vecMulVec (g i) (g i) - (ΔN i - lam i * dt) • H i) := rfl

/-- Rank-one ExPKF posterior precision update:
`P_prior_inv + ∑ i, (ΔN i • vecMulVec (g i) (g i) + (lam i * dt - ΔN i) • diagonal (g i))`. -/
def expkfPrecisionRank1 {ι α : Type*} [Fintype ι] [DecidableEq α] (P_prior_inv : Matrix α α ℝ)
    (lam ΔN : ι → ℝ) (dt : ℝ) (g : ι → α → ℝ) : Matrix α α ℝ :=
  P_prior_inv +
    ∑ i, (ΔN i • Matrix.vecMulVec (g i) (g i) + (lam i * dt - ΔN i) • Matrix.diagonal (g i))

/-- Definitional equation for `expkfPrecisionRank1`. -/
theorem expkfPrecisionRank1_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (P_prior_inv : Matrix α α ℝ) (lam ΔN : ι → ℝ) (dt : ℝ) (g : ι → α → ℝ) :
    expkfPrecisionRank1 P_prior_inv lam ΔN dt g =
      P_prior_inv +
        ∑ i, (ΔN i • Matrix.vecMulVec (g i) (g i) +
          (lam i * dt - ΔN i) • Matrix.diagonal (g i)) := rfl

/-- Exact algebraic equivalence between the raw ExPKF precision equation and the
rank-one plus diagonal formulation whenever
`H i = Matrix.diagonal (g i) - Matrix.vecMulVec (g i) (g i)`. -/
theorem expkfPrecisionRaw_eq_rank1 {ι α : Type*} [Fintype ι] [DecidableEq α]
    (P_prior_inv : Matrix α α ℝ) (lam ΔN : ι → ℝ) (dt : ℝ) (g : ι → α → ℝ)
    (H : ι → Matrix α α ℝ)
    (hH : ∀ i, H i = Matrix.diagonal (g i) - Matrix.vecMulVec (g i) (g i)) :
    expkfPrecisionRaw P_prior_inv lam ΔN dt g H =
      expkfPrecisionRank1 P_prior_inv lam ΔN dt g := by
  rw [expkfPrecisionRaw_def, expkfPrecisionRank1_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hH i]
  ext r s
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Positive definiteness of `expkfPrecisionRaw` whenever `P_prior_inv.PosDef`,
`0 ≤ lam i * dt`, `ΔN i ≤ lam i * dt`, and `(H i).PosSemidef`. -/
theorem expkfPrecisionRaw_posDef_of_le {ι α : Type*} [Fintype ι] [Finite α]
    {P_prior_inv : Matrix α α ℝ} (hP : P_prior_inv.PosDef) (lam ΔN : ι → ℝ) (dt : ℝ)
    (g : ι → α → ℝ) (H : ι → Matrix α α ℝ)
    (hlam : ∀ i, 0 ≤ lam i * dt) (hle : ∀ i, ΔN i ≤ lam i * dt)
    (hH : ∀ i, (H i).PosSemidef) :
    (expkfPrecisionRaw P_prior_inv lam ΔN dt g H).PosDef := by
  have := Fintype.ofFinite α
  have hsum :
      (∑ i, ((lam i * dt) • Matrix.vecMulVec (g i) (g i) -
        (ΔN i - lam i * dt) • H i)).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
    have hterm1 : ((lam i * dt) • Matrix.vecMulVec (g i) (g i)).PosSemidef :=
      (Matrix.posSemidef_vecMulVec_self_star (g i)).smul (hlam i)
    have hterm2 : ((lam i * dt - ΔN i) • H i).PosSemidef :=
      (hH i).smul (sub_nonneg.mpr (hle i))
    have hrewrite :
        (lam i * dt) • Matrix.vecMulVec (g i) (g i) - (ΔN i - lam i * dt) • H i =
          (lam i * dt) • Matrix.vecMulVec (g i) (g i) + (lam i * dt - ΔN i) • H i := by
      ext r s
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hrewrite]
    exact hterm1.add hterm2
  rw [expkfPrecisionRaw_def]
  exact hP.add_posSemidef hsum

/-- Positive definiteness of `expkfPrecisionRank1` whenever `P_prior_inv.PosDef`,
`0 ≤ ΔN i`, `ΔN i ≤ lam i * dt`, and `0 ≤ g i r`. -/
theorem expkfPrecisionRank1_posDef_of_le {ι α : Type*} [Fintype ι] [Finite α] [DecidableEq α]
    {P_prior_inv : Matrix α α ℝ} (hP : P_prior_inv.PosDef) (lam ΔN : ι → ℝ) (dt : ℝ)
    (g : ι → α → ℝ) (hΔN : ∀ i, 0 ≤ ΔN i) (hle : ∀ i, ΔN i ≤ lam i * dt)
    (hg : ∀ i r, 0 ≤ g i r) :
    (expkfPrecisionRank1 P_prior_inv lam ΔN dt g).PosDef := by
  have := Fintype.ofFinite α
  have hsum :
      (∑ i, (ΔN i • Matrix.vecMulVec (g i) (g i) +
        (lam i * dt - ΔN i) • Matrix.diagonal (g i))).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
    exact ((Matrix.posSemidef_vecMulVec_self_star (g i)).smul (hΔN i)).add
      ((Matrix.PosSemidef.diagonal (hg i)).smul (sub_nonneg.mpr (hle i)))
  rw [expkfPrecisionRank1_def]
  exact hP.add_posSemidef hsum

/-- ExPKF posterior mean update:
`θ_prior + P_post *ᵥ ∑ i, (ΔN i - lam i * dt) • g i`. -/
def expkfMeanUpdate {ι α : Type*} [Fintype ι] [Fintype α] (θ_prior : α → ℝ)
    (P_post : Matrix α α ℝ) (lam ΔN : ι → ℝ) (dt : ℝ) (g : ι → α → ℝ) : α → ℝ :=
  θ_prior + P_post *ᵥ ∑ i, (ΔN i - lam i * dt) • g i

/-- Definitional equation for `expkfMeanUpdate`. -/
theorem expkfMeanUpdate_def {ι α : Type*} [Fintype ι] [Fintype α] (θ_prior : α → ℝ)
    (P_post : Matrix α α ℝ) (lam ΔN : ι → ℝ) (dt : ℝ) (g : ι → α → ℝ) :
    expkfMeanUpdate θ_prior P_post lam ΔN dt g =
      θ_prior + P_post *ᵥ ∑ i, (ΔN i - lam i * dt) • g i := rfl

/-! ### 4. Block-diagonal preservation, node-wise decoupling, and Sherman–Morrison -/

/-- A matrix `M` indexed by `ι × κ` is block-diagonal along the first factor `ι` if all
off-diagonal blocks `i₁ ≠ i₂` vanish identically. -/
def IsBlockDiag {ι κ : Type*} (M : Matrix (ι × κ) (ι × κ) ℝ) : Prop :=
  ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ → M (i₁, j₁) (i₂, j₂) = 0

/-- Definitional characterization of `IsBlockDiag`. -/
theorem isBlockDiag_def {ι κ : Type*} (M : Matrix (ι × κ) (ι × κ) ℝ) :
    IsBlockDiag M ↔ ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ → M (i₁, j₁) (i₂, j₂) = 0 := Iff.rfl

/-- Off-block vanishing from `IsBlockDiag`. -/
theorem IsBlockDiag.apply_ne {ι κ : Type*} {M : Matrix (ι × κ) (ι × κ) ℝ} (hM : IsBlockDiag M)
    {i₁ i₂ : ι} (hi : i₁ ≠ i₂) (j₁ j₂ : κ) : M (i₁, j₁) (i₂, j₂) = 0 :=
  hM i₁ i₂ j₁ j₂ hi

/-- Extraction of the `i`-th diagonal `κ × κ` block of a block-indexed matrix `M`. -/
def diagBlock {ι κ : Type*} (M : Matrix (ι × κ) (ι × κ) ℝ) (i : ι) : Matrix κ κ ℝ :=
  Matrix.of fun r s ↦ M (i, r) (i, s)

/-- Entrywise evaluation of `diagBlock`. -/
@[simp]
theorem diagBlock_apply {ι κ : Type*} (M : Matrix (ι × κ) (ι × κ) ℝ) (i : ι) (r s : κ) :
    diagBlock M i r s = M (i, r) (i, s) := rfl

/-- Zero matrix is block-diagonal. -/
theorem isBlockDiag_zero {ι κ : Type*} : IsBlockDiag (0 : Matrix (ι × κ) (ι × κ) ℝ) :=
  fun _ _ _ _ _ ↦ rfl

/-- Identity matrix is block-diagonal. -/
theorem isBlockDiag_one {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] :
    IsBlockDiag (1 : Matrix (ι × κ) (ι × κ) ℝ) := by
  intro i₁ i₂ j₁ j₂ hi
  simp [hi]

/-- Sum of two block-diagonal matrices is block-diagonal. -/
theorem isBlockDiag_add {ι κ : Type*} {M N : Matrix (ι × κ) (ι × κ) ℝ}
    (hM : IsBlockDiag M) (hN : IsBlockDiag N) : IsBlockDiag (M + N) := by
  intro i₁ i₂ j₁ j₂ hi
  simp [hM.apply_ne hi, hN.apply_ne hi]

/-- Negation preserves `IsBlockDiag`. -/
theorem isBlockDiag_neg {ι κ : Type*} {M : Matrix (ι × κ) (ι × κ) ℝ} (hM : IsBlockDiag M) :
    IsBlockDiag (-M) := by
  intro i₁ i₂ j₁ j₂ hi
  simp [hM.apply_ne hi]

/-- Difference of two block-diagonal matrices is block-diagonal. -/
theorem isBlockDiag_sub {ι κ : Type*} {M N : Matrix (ι × κ) (ι × κ) ℝ}
    (hM : IsBlockDiag M) (hN : IsBlockDiag N) : IsBlockDiag (M - N) := by
  intro i₁ i₂ j₁ j₂ hi
  simp [hM.apply_ne hi, hN.apply_ne hi]

/-- Scalar multiplication preserves `IsBlockDiag`. -/
theorem isBlockDiag_smul {ι κ : Type*} (c : ℝ) {M : Matrix (ι × κ) (ι × κ) ℝ}
    (hM : IsBlockDiag M) : IsBlockDiag (c • M) := by
  intro i₁ i₂ j₁ j₂ hi
  simp [hM.apply_ne hi]

/-- Finite sums of block-diagonal matrices are block-diagonal. -/
theorem isBlockDiag_sum {α ι κ : Type*} (s : Finset α)
    {M : α → Matrix (ι × κ) (ι × κ) ℝ} (hM : ∀ a ∈ s, IsBlockDiag (M a)) :
    IsBlockDiag (∑ a ∈ s, M a) := by
  intro i₁ i₂ j₁ j₂ hi
  simp only [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun a ha ↦ (hM a ha).apply_ne hi j₁ j₂

/-- Product of two block-diagonal matrices is block-diagonal. -/
theorem isBlockDiag_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M N : Matrix (ι × κ) (ι × κ) ℝ} (hM : IsBlockDiag M) (hN : IsBlockDiag N) :
    IsBlockDiag (M * N) := by
  intro i₁ i₂ j₁ j₂ hi
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hk : k = i₁
  · subst hk; simp [hN.apply_ne hi]
  · simp [hM.apply_ne (Ne.symm hk)]

/-- Any diagonal matrix is block-diagonal. -/
theorem isBlockDiag_diagonal {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : ι × κ → ℝ) :
    IsBlockDiag (Matrix.diagonal d) := by
  intro i₁ i₂ j₁ j₂ hi
  have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ hi (congrArg Prod.fst h)
  exact Matrix.diagonal_apply_ne d hne

/-- Outer product `vecMulVec u v` is block-diagonal whenever both `u` and `v` are supported on
the same block `i`. -/
theorem isBlockDiag_vecMulVec_of_supported {ι κ : Type*} {i : ι} {u v : ι × κ → ℝ}
    (hu : ∀ j r, j ≠ i → u (j, r) = 0) (hv : ∀ j r, j ≠ i → v (j, r) = 0) :
    IsBlockDiag (Matrix.vecMulVec u v) := by
  intro i₁ i₂ j₁ j₂ hi
  simp only [Matrix.vecMulVec_apply]
  by_cases h1 : i₁ = i
  · subst h1
    rw [hv i₂ j₂ hi.symm, mul_zero]
  · rw [hu i₁ j₁ h1, zero_mul]

/-- The embedded node Hessian `nodeBlockHess i c θ` is block-diagonal. -/
theorem isBlockDiag_nodeBlockHess {m : ℕ} (i : Fin m) (c : Fin (m + 1) → ℝ)
    (θ : Fin m × Fin (m + 1) → ℝ) : IsBlockDiag (nodeBlockHess i c θ) := by
  rw [nodeBlockHess_def]
  refine isBlockDiag_sub (isBlockDiag_diagonal _) ?_
  exact isBlockDiag_vecMulVec_of_supported (i := i)
    (fun j r hj ↦ nodeBlockGrad_apply_ne hj c θ r)
    (fun j r hj ↦ nodeBlockGrad_apply_ne hj c θ r)

/-- Each diagonal subblock of an invertible block-diagonal matrix is invertible. -/
theorem isUnit_diagBlock_of_isBlockDiag {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : Matrix (ι × κ) (ι × κ) ℝ}
    (hM : IsBlockDiag M) (hU : IsUnit M) (i : ι) : IsUnit (diagBlock M i) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hU
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hblk : diagBlock M i * diagBlock M⁻¹ i = 1 := by
    ext r s
    have hentry := congrFun₂ hmul (i, r) (i, s)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq,
      true_and] at hentry ⊢
    rw [Finset.sum_eq_single i] at hentry
    · simpa [diagBlock] using hentry
    · intro k _ hk
      exact Finset.sum_eq_zero fun t _ ↦ by rw [hM.apply_ne hk.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hblk)

/-- **Block-diagonal inverse theorem**: if `M` is block-diagonal and invertible, then `M⁻¹` is
block-diagonal and its `i`-th diagonal block equals `(diagBlock M i)⁻¹`. -/
theorem isBlockDiag_inv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : Matrix (ι × κ) (ι × κ) ℝ} (hM : IsBlockDiag M) (hU : IsUnit M) :
    IsBlockDiag M⁻¹ ∧
      ∀ i j₁ j₂, M⁻¹ (i, j₁) (i, j₂) = (Matrix.of fun r s ↦ M (i, r) (i, s))⁻¹ j₁ j₂ := by
  let N : Matrix (ι × κ) (ι × κ) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then (diagBlock M p.1)⁻¹ p.2 q.2 else 0
  have hMN : M * N = 1 := by
    ext ⟨i₁, r⟩ ⟨i₂, s⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single i₁]
    · by_cases hi : i₁ = i₂
      · subst hi
        have hblkU := isUnit_diagBlock_of_isBlockDiag hM hU i₁
        have hblkMul := Matrix.mul_nonsing_inv (diagBlock M i₁)
          ((Matrix.isUnit_iff_isUnit_det _).mp hblkU)
        have hrs := congrFun₂ hblkMul r s
        simpa [N, diagBlock, Matrix.mul_apply, Matrix.one_apply] using hrs
      · simp [N, hi]
    · intro k _ hk
      exact Finset.sum_eq_zero fun t _ ↦ by rw [hM.apply_ne hk.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i₁) hi
  have hinv : M⁻¹ = N := Matrix.inv_eq_right_inv hMN
  refine ⟨?_, ?_⟩
  · intro i₁ i₂ j₁ j₂ hi
    simp [hinv, N, hi]
  · intro i j₁ j₂
    simp [hinv, N, diagBlock]

/-- **Block-diagonal preservation and parallel node-wise decoupling of ExPKF**:
if `P_prev` and `Q_k` are block-diagonal along nodes `Fin m`, and the gradients `g i` are
supported on node block `i` with Hessians `H i = diagonal (g i) - vecMulVec (g i) (g i)`,
then `P_prior = P_prev + Q_k`, `P_prior⁻¹`, the posterior precision `P_post_inv`, and the
posterior covariance `P_post = P_post_inv⁻¹` are all block-diagonal, the `i`-th covariance block
updates using only node `i`'s `(m + 1)`-dimensional precision update, and `expkfMeanUpdate`
restricts on block `i` to the `(m + 1)`-dimensional single-node mean update. -/
theorem expkf_preserves_isBlockDiag {m : ℕ}
    {P_prev Q_k : Matrix (Fin m × Fin (m + 1)) (Fin m × Fin (m + 1)) ℝ}
    (hP_prev : IsBlockDiag P_prev) (hQ_k : IsBlockDiag Q_k)
    (hP_prior : IsUnit (P_prev + Q_k))
    (θ_prior : Fin m × Fin (m + 1) → ℝ) (lam ΔN : Fin m → ℝ) (dt : ℝ)
    (g : Fin m → Fin m × Fin (m + 1) → ℝ)
    (hg : ∀ i j r, j ≠ i → g i (j, r) = 0)
    (H : Fin m → Matrix (Fin m × Fin (m + 1)) (Fin m × Fin (m + 1)) ℝ)
    (hH : ∀ i, H i = Matrix.diagonal (g i) - Matrix.vecMulVec (g i) (g i))
    (hP_post_inv :
      IsUnit (expkfPrecisionRaw (P_prev + Q_k)⁻¹ lam ΔN dt g H)) :
    let P_prior := P_prev + Q_k
    let P_post_inv := expkfPrecisionRaw P_prior⁻¹ lam ΔN dt g H
    let P_post := P_post_inv⁻¹
    IsBlockDiag P_prior ∧ IsBlockDiag P_prior⁻¹ ∧ IsBlockDiag P_post_inv ∧
      IsBlockDiag P_post ∧
      (∀ i, diagBlock P_post i =
        (expkfPrecisionRank1 (diagBlock P_prior i)⁻¹
          (fun _ : Unit ↦ lam i) (fun _ : Unit ↦ ΔN i) dt
          (fun _ : Unit ↦ fun r ↦ g i (i, r)))⁻¹) ∧
      (∀ i r, expkfMeanUpdate θ_prior P_post lam ΔN dt g (i, r) =
        expkfMeanUpdate (fun s ↦ θ_prior (i, s)) (diagBlock P_post i)
          (fun _ : Unit ↦ lam i) (fun _ : Unit ↦ ΔN i) dt
          (fun _ : Unit ↦ fun s ↦ g i (i, s)) r) := by
  dsimp only
  set P_prior := P_prev + Q_k
  set P_post_inv := expkfPrecisionRaw P_prior⁻¹ lam ΔN dt g H
  set P_post := P_post_inv⁻¹
  have hbd_prior : IsBlockDiag P_prior := isBlockDiag_add hP_prev hQ_k
  obtain ⟨hbd_prior_inv, hblk_prior_inv⟩ := isBlockDiag_inv hbd_prior hP_prior
  have hbd_H : ∀ i, IsBlockDiag (H i) := fun i ↦ by
    rw [hH i]
    exact isBlockDiag_sub (isBlockDiag_diagonal _)
      (isBlockDiag_vecMulVec_of_supported (fun j r hj ↦ hg i j r hj) (fun j r hj ↦ hg i j r hj))
  have hbd_post_inv : IsBlockDiag P_post_inv := by
    rw [show P_post_inv = expkfPrecisionRaw P_prior⁻¹ lam ΔN dt g H from rfl,
      expkfPrecisionRaw_def]
    refine isBlockDiag_add hbd_prior_inv (isBlockDiag_sum Finset.univ fun i _ ↦ ?_)
    exact isBlockDiag_sub
      (isBlockDiag_smul _ (isBlockDiag_vecMulVec_of_supported
        (fun j r hj ↦ hg i j r hj) (fun j r hj ↦ hg i j r hj)))
      (isBlockDiag_smul _ (hbd_H i))
  obtain ⟨hbd_post, hblk_post⟩ := isBlockDiag_inv hbd_post_inv hP_post_inv
  refine ⟨hbd_prior, hbd_prior_inv, hbd_post_inv, hbd_post, ?_, ?_⟩
  · intro i
    have hblk_eq :
        diagBlock P_post_inv i =
          expkfPrecisionRank1 (diagBlock P_prior i)⁻¹
            (fun _ : Unit ↦ lam i) (fun _ : Unit ↦ ΔN i) dt
            (fun _ : Unit ↦ fun r ↦ g i (i, r)) := by
      ext r s
      have hraw := expkfPrecisionRaw_eq_rank1 P_prior⁻¹ lam ΔN dt g H hH
      have hpi : P_post_inv = expkfPrecisionRank1 P_prior⁻¹ lam ΔN dt g := hraw
      simp only [diagBlock_apply, hpi, expkfPrecisionRank1_def, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Fintype.sum_unique]
      rw [hblk_prior_inv i r s]
      congr 1
      rw [Finset.sum_eq_single i]
      · by_cases hrs : r = s
        · subst hrs; simp [Matrix.vecMulVec_apply]
        · have hne : (i, r) ≠ (i, s) := fun h ↦ hrs (congrArg Prod.snd h)
          simp [Matrix.vecMulVec_apply, Matrix.diagonal_apply_ne _ hne,
            Matrix.diagonal_apply_ne _ hrs]
      · intro k _ hk
        have hg0 : ∀ t, g k (i, t) = 0 := fun t ↦ hg k i t (Ne.symm hk)
        by_cases hrs : r = s
        · subst hrs; simp [Matrix.vecMulVec_apply, hg0]
        · have hne : (i, r) ≠ (i, s) := fun h ↦ hrs (congrArg Prod.snd h)
          simp [Matrix.vecMulVec_apply, Matrix.diagonal_apply_ne _ hne, hg0]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    ext r s
    change P_post_inv⁻¹ (i, r) (i, s) =
      (expkfPrecisionRank1 (diagBlock P_prior i)⁻¹ (fun _ : Unit ↦ lam i)
        (fun _ : Unit ↦ ΔN i) dt (fun _ : Unit ↦ fun r ↦ g i (i, r)))⁻¹ r s
    rw [hblk_post i r s]
    have hblk_eq' :
        (Matrix.of fun r s ↦ P_post_inv (i, r) (i, s)) =
          expkfPrecisionRank1 (diagBlock P_prior i)⁻¹ (fun _ : Unit ↦ lam i)
            (fun _ : Unit ↦ ΔN i) dt (fun _ : Unit ↦ fun r ↦ g i (i, r)) := hblk_eq
    exact congrFun₂ (congrArg (Inv.inv (α := Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) hblk_eq')
      r s
  · intro i r
    rw [expkfMeanUpdate_def, expkfMeanUpdate_def]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Fintype.sum_unique]
    congr 1
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [diagBlock_apply]
      congr 1
      rw [Finset.sum_eq_single i]
      · intro k _ hk
        simp [hg k i s (Ne.symm hk)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j _ hj
      exact Finset.sum_eq_zero fun s _ ↦ by
        have hzero : P_post (i, r) (j, s) = 0 := hbd_post.apply_ne hj.symm r s
        rw [hzero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Full positive-definite Hawkes version of block-diagonal ExPKF preservation: positive
definiteness of `P_prior = P_prev + Q_k`, nonnegativity of `c i`, nonvanishing intensities,
`0 ≤ lam i * dt`, and `ΔN i ≤ lam i * dt` automatically yield `PosDef` and invertibility of the
posterior precision and preserve `IsBlockDiag` through mean and covariance updates. -/
theorem expkf_hawkes_preserves_isBlockDiag_posDef {m : ℕ}
    {P_prev Q_k : Matrix (Fin m × Fin (m + 1)) (Fin m × Fin (m + 1)) ℝ}
    (hP_prev : IsBlockDiag P_prev) (hQ_k : IsBlockDiag Q_k)
    (hP_prior_pd : (P_prev + Q_k).PosDef)
    (θ_prior : Fin m × Fin (m + 1) → ℝ) (c : Fin m → Fin (m + 1) → ℝ)
    (hc : ∀ i r, 0 ≤ c i r) (hZ : ∀ i, 0 < ∑ r, c i r * Real.exp (θ_prior (i, r)))
    (lam ΔN : Fin m → ℝ) (dt : ℝ) (hlam : ∀ i, 0 ≤ lam i * dt)
    (hle : ∀ i, ΔN i ≤ lam i * dt) :
    let P_prior := P_prev + Q_k
    let g := fun i ↦ nodeBlockGrad i (c i) θ_prior
    let H := fun i ↦ nodeBlockHess i (c i) θ_prior
    let P_post_inv := expkfPrecisionRaw P_prior⁻¹ lam ΔN dt g H
    P_post_inv.PosDef ∧ IsBlockDiag P_post_inv ∧ IsBlockDiag P_post_inv⁻¹ ∧
      (∀ i r, expkfMeanUpdate θ_prior P_post_inv⁻¹ lam ΔN dt g (i, r) =
        expkfMeanUpdate (fun s ↦ θ_prior (i, s)) (diagBlock P_post_inv⁻¹ i)
          (fun _ : Unit ↦ lam i) (fun _ : Unit ↦ ΔN i) dt
          (fun _ : Unit ↦ logSumExpGrad (c i) (fun s ↦ θ_prior (i, s))) r) := by
  dsimp only
  set P_prior := P_prev + Q_k
  set g := fun i ↦ nodeBlockGrad i (c i) θ_prior
  set H := fun i ↦ nodeBlockHess i (c i) θ_prior
  set P_post_inv := expkfPrecisionRaw P_prior⁻¹ lam ΔN dt g H
  have hH_psd : ∀ i, (H i).PosSemidef := fun i ↦ posSemidef_nodeBlockHess i (hc i) θ_prior (hZ i)
  have hpost_pd : P_post_inv.PosDef :=
    expkfPrecisionRaw_posDef_of_le hP_prior_pd.inv lam ΔN dt g H hlam hle hH_psd
  obtain ⟨_, _, hbd_inv, hbd_post, _, hmean⟩ :=
    expkf_preserves_isBlockDiag hP_prev hQ_k hP_prior_pd.isUnit θ_prior lam ΔN dt g
      (fun i j r hj ↦ nodeBlockGrad_apply_ne hj (c i) θ_prior r) H
      (fun i ↦ nodeBlockHess_def i (c i) θ_prior) hpost_pd.isUnit
  refine ⟨hpost_pd, hbd_inv, hbd_post, ?_⟩
  intro i r
  simpa [g] using hmean i r

/-- Hawkes log-parameter specialization of `expkf_hawkes_preserves_isBlockDiag_posDef`:
taking node-wise exponential count filter weights `c i = hawkesLogParamsWeights (γ i) ΔN k`
with `0 ≤ γ i` and `∀ i l, 0 ≤ ΔN i l`, both nonnegativity `0 ≤ c i r` and positivity
`0 < ∑ r, c i r * exp (θ_prior (i, r))` hold automatically from the filter definition. -/
theorem expkf_hawkesLogParams_preserves_isBlockDiag_posDef {m : ℕ}
    {P_prev Q_k : Matrix (Fin m × Fin (m + 1)) (Fin m × Fin (m + 1)) ℝ}
    (hP_prev : IsBlockDiag P_prev) (hQ_k : IsBlockDiag Q_k)
    (hP_prior_pd : (P_prev + Q_k).PosDef)
    (θ_prior : Fin m × Fin (m + 1) → ℝ)
    (γ : Fin m → ℝ) (hγ : ∀ i, 0 ≤ γ i)
    (ΔN_hist : Fin m → ℕ → ℝ) (hN : ∀ j l, 0 ≤ ΔN_hist j l) (k : ℕ)
    (lam ΔN : Fin m → ℝ) (dt : ℝ) (hlam : ∀ i, 0 ≤ lam i * dt)
    (hle : ∀ i, ΔN i ≤ lam i * dt) :
    let P_prior := P_prev + Q_k
    let c := fun i ↦ hawkesLogParamsWeights (γ i) ΔN_hist k
    let g := fun i ↦ nodeBlockGrad i (c i) θ_prior
    let H := fun i ↦ nodeBlockHess i (c i) θ_prior
    let P_post_inv := expkfPrecisionRaw P_prior⁻¹ lam ΔN dt g H
    (∀ i, Real.exp (nodeLogIntensity i (c i) θ_prior) =
      ∑ r, c i r * Real.exp (θ_prior (i, r))) ∧
      P_post_inv.PosDef ∧ IsBlockDiag P_post_inv ∧ IsBlockDiag P_post_inv⁻¹ ∧
      (∀ i r, expkfMeanUpdate θ_prior P_post_inv⁻¹ lam ΔN dt g (i, r) =
        expkfMeanUpdate (fun s ↦ θ_prior (i, s)) (diagBlock P_post_inv⁻¹ i)
          (fun _ : Unit ↦ lam i) (fun _ : Unit ↦ ΔN i) dt
          (fun _ : Unit ↦ logSumExpGrad (c i) (fun s ↦ θ_prior (i, s))) r) := by
  dsimp only
  set c := fun i ↦ hawkesLogParamsWeights (γ i) ΔN_hist k
  have hc : ∀ i r, 0 ≤ c i r := fun i r ↦ hawkesLogParamsWeights_nonneg (hγ i) hN k r
  have hZ : ∀ i, 0 < ∑ r, c i r * Real.exp (θ_prior (i, r)) := fun i ↦
    sum_hawkesLogParamsWeights_exp_pos (hγ i) hN k fun r ↦ θ_prior (i, r)
  have hexp : ∀ i, Real.exp (nodeLogIntensity i (c i) θ_prior) =
      ∑ r, c i r * Real.exp (θ_prior (i, r)) := fun i ↦ by
    rw [nodeLogIntensity_def, logSumExpIntensity_def, Real.exp_log (hZ i)]
  exact ⟨hexp, expkf_hawkes_preserves_isBlockDiag_posDef hP_prev hQ_k hP_prior_pd θ_prior c hc hZ
    lam ΔN dt hlam hle⟩

/-- **Sherman–Morrison rank-one ExPKF covariance update** via
`Matrix.sherman_morrison_inv_add_smul_vecMulVec`: updating an invertible intermediate covariance
`P_mid` by adding `ΔN • vecMulVec g g` to its precision `P_mid⁻¹` produces the rank-one downdate
`P_mid - (ΔN / (1 + ΔN * (g ⬝ᵥ (P_mid *ᵥ g)))) • vecMulVec (P_mid *ᵥ g) (g ᵥ* P_mid)`. -/
theorem expkf_sherman_morrison_rank1_step {α : Type*} [Fintype α] [DecidableEq α]
    {P_mid : Matrix α α ℝ} (hP : IsUnit P_mid) (ΔN : ℝ) (g : α → ℝ)
    (hd : 1 + ΔN * (g ⬝ᵥ (P_mid *ᵥ g)) ≠ 0) :
    (P_mid⁻¹ + ΔN • Matrix.vecMulVec g g)⁻¹ =
      P_mid - (ΔN / (1 + ΔN * (g ⬝ᵥ (P_mid *ᵥ g)))) •
        Matrix.vecMulVec (P_mid *ᵥ g) (g ᵥ* P_mid) := by
  have hdet : IsUnit P_mid.det := (Matrix.isUnit_iff_isUnit_det P_mid).mp hP
  have hPinv_unit : IsUnit P_mid⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hP
  have hinv_inv : P_mid⁻¹⁻¹ = P_mid := Matrix.nonsing_inv_nonsing_inv P_mid hdet
  have hd' : 1 + ΔN * (g ⬝ᵥ (P_mid⁻¹⁻¹ *ᵥ g)) ≠ 0 := by simpa [hinv_inv] using hd
  simpa [hinv_inv] using Matrix.sherman_morrison_inv_add_smul_vecMulVec hPinv_unit ΔN hd'

/-- Positive-definite single-node Sherman–Morrison ExPKF step: when `P_prior.PosDef`, `0 ≤ ΔN`,
`ΔN ≤ lam * dt`, and `0 ≤ g r`, the diagonal-shifted precision
`A_diag = P_prior⁻¹ + (lam * dt - ΔN) • diagonal g` is positive definite with covariance
`P_mid = A_diag⁻¹`, the denominator `1 + ΔN * (g ⬝ᵥ (P_mid *ᵥ g))` is strictly positive, and the
posterior covariance `(expkfPrecisionRank1 P_prior⁻¹ ... )⁻¹` satisfies the Sherman–Morrison
formula. -/
theorem expkf_sherman_morrison_rank1_posDef_step {α : Type*} [Fintype α] [DecidableEq α]
    {P_prior : Matrix α α ℝ} (hP : P_prior.PosDef) (lam ΔN dt : ℝ) (g : α → ℝ)
    (hΔN : 0 ≤ ΔN) (hle : ΔN ≤ lam * dt) (hg : ∀ r, 0 ≤ g r) :
    let P_mid := (P_prior⁻¹ + (lam * dt - ΔN) • Matrix.diagonal g)⁻¹
    0 < 1 + ΔN * (g ⬝ᵥ (P_mid *ᵥ g)) ∧
      (expkfPrecisionRank1 P_prior⁻¹ (fun _ : Unit ↦ lam) (fun _ : Unit ↦ ΔN) dt
        (fun _ : Unit ↦ g))⁻¹ =
        P_mid - (ΔN / (1 + ΔN * (g ⬝ᵥ (P_mid *ᵥ g)))) •
          Matrix.vecMulVec (P_mid *ᵥ g) (g ᵥ* P_mid) := by
  dsimp only
  have hdiag_pd : (P_prior⁻¹ + (lam * dt - ΔN) • Matrix.diagonal g).PosDef :=
    hP.inv.add_posSemidef ((Matrix.PosSemidef.diagonal hg).smul (sub_nonneg.mpr hle))
  set P_mid := (P_prior⁻¹ + (lam * dt - ΔN) • Matrix.diagonal g)⁻¹
  have hPmid_pd : P_mid.PosDef := hdiag_pd.inv
  have hquad : 0 ≤ g ⬝ᵥ (P_mid *ᵥ g) := by
    simpa [star_trivial] using hPmid_pd.posSemidef.dotProduct_mulVec_nonneg g
  have hden_pos : 0 < 1 + ΔN * (g ⬝ᵥ (P_mid *ᵥ g)) := by linarith [mul_nonneg hΔN hquad]
  refine ⟨hden_pos, ?_⟩
  have hdet_diag : IsUnit (P_prior⁻¹ + (lam * dt - ΔN) • Matrix.diagonal g).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hdiag_pd.isUnit
  have hPmid_inv : P_mid⁻¹ = P_prior⁻¹ + (lam * dt - ΔN) • Matrix.diagonal g :=
    Matrix.nonsing_inv_nonsing_inv _ hdet_diag
  have hrank1 :
      expkfPrecisionRank1 P_prior⁻¹ (fun _ : Unit ↦ lam) (fun _ : Unit ↦ ΔN) dt
          (fun _ : Unit ↦ g) =
        P_mid⁻¹ + ΔN • Matrix.vecMulVec g g := by
    simp only [expkfPrecisionRank1_def, Fintype.sum_unique, hPmid_inv]
    abel
  rw [hrank1]
  exact expkf_sherman_morrison_rank1_step hPmid_pd.isUnit ΔN g hden_pos.ne'

/-! ### 5. Non-vacuity witness on `m = 2` (`Fin 2 × Fin 3`) -/

/-- First `3 × 3` symmetric positive-definite covariance block for the `m = 2` witness. -/
noncomputable def witnessB0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 1, 0], ![1, 2, 0], ![0, 0, 2]]

/-- Second `3 × 3` symmetric positive-definite covariance block for the `m = 2` witness. -/
noncomputable def witnessB1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![3, 0, 1], ![0, 2, 0], ![1, 0, 3]]

/-- Exact inverse of `witnessB0`. -/
noncomputable def witnessB0Inv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2 / 3, -(1 / 3), 0], ![-(1 / 3), 2 / 3, 0], ![0, 0, 1 / 2]]

/-- Exact inverse of `witnessB1`. -/
noncomputable def witnessB1Inv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![3 / 8, 0, -(1 / 8)], ![0, 1 / 2, 0], ![-(1 / 8), 0, 3 / 8]]

private lemma witnessB0_posDef : witnessB0.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessB0]
  · have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := by
      have hne : ∃ i : Fin 3, x i ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      obtain ⟨i, hi⟩ := hne
      fin_cases i
      · have h0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      · have h1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
      · have h2 : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hform :
        (star x) ⬝ᵥ (witnessB0 *ᵥ x) =
          (x 0 + x 1) ^ 2 + (x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, witnessB0,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hform]
    linarith [sq_nonneg (x 0 + x 1)]

private lemma witnessB1_posDef : witnessB1.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessB1]
  · have hsum_pos : 0 < 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 := by
      have hne : ∃ i : Fin 3, x i ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      obtain ⟨i, hi⟩ := hne
      fin_cases i
      · have h0 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      · have h1 : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
      · have h2 : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hi
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hform :
        (star x) ⬝ᵥ (witnessB1 *ᵥ x) =
          (x 0 + x 2) ^ 2 + (2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, witnessB1,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hform]
    linarith [sq_nonneg (x 0 + x 2)]

/-- Concrete `m = 2` (`Fin 2 × Fin 3`) positive-definite block-diagonal non-vacuity witness with
genuinely non-diagonal covariance blocks `witnessB0` and `witnessB1` and count weights generated
by `hawkesLogParamsWeights` from an explicit trajectory (`ΔN_hist 0 = [0, 2]`,
`ΔN_hist 1 = [1, 0]`, decay `γ = ![1/2, 1/3]`), verifying
`exp_logSumExpIntensity_hawkesLogParamsWeights_eq`, `isBlockDiag_inv`,
`posSemidef_logSumExpHess`, `expkfPrecisionRaw_eq_rank1`, `expkfPrecisionRaw_posDef_of_le`, and
`expkf_hawkesLogParams_preserves_isBlockDiag_posDef`. -/
theorem expkf_witness_m2 :
    Nontrivial (Fin 2) ∧
      let P_prior : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
        Matrix.of fun p q ↦
          if p.1 = q.1 then (if p.1 = 0 then witnessB0 p.2 q.2 else witnessB1 p.2 q.2) else 0
      let ΔN_nat : ℕ → Fin 2 → ℕ := fun l j ↦
        if l = 0 then (if j = 0 then 0 else 1) else if l = 1 then (if j = 0 then 2 else 0) else 0
      let γ : Fin 2 → ℝ := ![1 / 2, 1 / 3]
      let c : Fin 2 → Fin 3 → ℝ :=
        fun i ↦ hawkesLogParamsWeights (γ i) (fun j l ↦ (ΔN_nat l j : ℝ)) 1
      let θ : Fin 2 × Fin 3 → ℝ := 0
      let lam : Fin 2 → ℝ := fun i ↦ Real.exp (nodeLogIntensity i (c i) θ)
      let ΔN : Fin 2 → ℝ := ![1, 0]
      let dt : ℝ := 1
      let g : Fin 2 → Fin 2 × Fin 3 → ℝ := fun i ↦ nodeBlockGrad i (c i) θ
      let H : Fin 2 → Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
        fun i ↦ nodeBlockHess i (c i) θ
      P_prior.PosDef ∧
        IsBlockDiag P_prior ∧
        IsBlockDiag P_prior⁻¹ ∧
        diagBlock P_prior⁻¹ 0 = witnessB0Inv ∧
        diagBlock P_prior⁻¹ 1 = witnessB1Inv ∧
        lam 0 = hawkesIntensityRec 1 (fun _ ↦ 1) (γ 0) ΔN_nat 2 ∧
        lam 1 = hawkesIntensityRec 1 (fun _ ↦ 1) (γ 1) ΔN_nat 2 ∧
        (∀ i, (logSumExpHess (c i) (fun r ↦ θ (i, r))).PosSemidef) ∧
        expkfPrecisionRaw P_prior⁻¹ lam ΔN dt g H =
          expkfPrecisionRank1 P_prior⁻¹ lam ΔN dt g ∧
        (expkfPrecisionRaw P_prior⁻¹ lam ΔN dt g H).PosDef ∧
        IsBlockDiag (expkfPrecisionRaw P_prior⁻¹ lam ΔN dt g H) ∧
        IsBlockDiag (expkfPrecisionRaw P_prior⁻¹ lam ΔN dt g H)⁻¹ := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set P_prior : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
    Matrix.of fun p q ↦
      if p.1 = q.1 then (if p.1 = 0 then witnessB0 p.2 q.2 else witnessB1 p.2 q.2) else 0
  set ΔN_nat : ℕ → Fin 2 → ℕ := fun l j ↦
    if l = 0 then (if j = 0 then 0 else 1) else if l = 1 then (if j = 0 then 2 else 0) else 0
  set γ : Fin 2 → ℝ := ![1 / 2, 1 / 3]
  set c : Fin 2 → Fin 3 → ℝ :=
    fun i ↦ hawkesLogParamsWeights (γ i) (fun j l ↦ (ΔN_nat l j : ℝ)) 1
  set θ : Fin 2 × Fin 3 → ℝ := 0
  set lam : Fin 2 → ℝ := fun i ↦ Real.exp (nodeLogIntensity i (c i) θ)
  set ΔN : Fin 2 → ℝ := ![1, 0]
  set dt : ℝ := 1
  set g : Fin 2 → Fin 2 × Fin 3 → ℝ := fun i ↦ nodeBlockGrad i (c i) θ
  set H : Fin 2 → Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ := fun i ↦ nodeBlockHess i (c i) θ
  have hbd_P : IsBlockDiag P_prior := fun i₁ i₂ j₁ j₂ hi ↦ by simp [P_prior, hi]
  have hP_symm : P_prior.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases r₁ <;> fin_cases r₂ <;>
      simp [P_prior, witnessB0, witnessB1]
  have hP_pd : P_prior.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hP_symm fun x hx ↦ ?_
    have hsplit :
        (star x) ⬝ᵥ (P_prior *ᵥ x) =
          (star fun r ↦ x (0, r)) ⬝ᵥ (witnessB0 *ᵥ fun r ↦ x (0, r)) +
            (star fun r ↦ x (1, r)) ⬝ᵥ (witnessB1 *ᵥ fun r ↦ x (1, r)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        P_prior, Matrix.of_apply]
      simp [witnessB0, witnessB1]
    rw [hsplit]
    have hne : (fun r ↦ x (0, r)) ≠ 0 ∨ (fun r ↦ x (1, r)) ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext ⟨i, r⟩
      fin_cases i
      · exact congrFun h.1 r
      · exact congrFun h.2 r
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (witnessB0_posDef.dotProduct_mulVec_pos h0)
        (witnessB1_posDef.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (witnessB0_posDef.posSemidef.dotProduct_mulVec_nonneg _)
        (witnessB1_posDef.dotProduct_mulVec_pos h1)
  obtain ⟨hbd_Pinv, hblk_Pinv⟩ := isBlockDiag_inv hbd_P hP_pd.isUnit
  have hB0_inv : (Matrix.of fun r s ↦ P_prior (0, r) (0, s))⁻¹ = witnessB0Inv := by
    apply Matrix.inv_eq_right_inv
    ext r s
    fin_cases r <;> fin_cases s <;>
      norm_num [P_prior, witnessB0, witnessB0Inv, Matrix.mul_apply, Fin.sum_univ_three]
  have hB1_inv : (Matrix.of fun r s ↦ P_prior (1, r) (1, s))⁻¹ = witnessB1Inv := by
    apply Matrix.inv_eq_right_inv
    ext r s
    fin_cases r <;> fin_cases s <;>
      norm_num [P_prior, witnessB1, witnessB1Inv, Matrix.mul_apply, Fin.sum_univ_three]
  have hblk0 : diagBlock P_prior⁻¹ 0 = witnessB0Inv := by
    ext r s
    rw [diagBlock_apply, hblk_Pinv 0 r s, ← hB0_inv]
  have hblk1 : diagBlock P_prior⁻¹ 1 = witnessB1Inv := by
    ext r s
    rw [diagBlock_apply, hblk_Pinv 1 r s, ← hB1_inv]
  have hγ_nn : ∀ i, 0 ≤ γ i := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hc_nonneg : ∀ i r, 0 ≤ c i r := fun i r ↦
    hawkesLogParamsWeights_nonneg (hγ_nn i) (fun _ _ ↦ Nat.cast_nonneg _) 1 r
  have hZ_pos : ∀ i, 0 < ∑ r, c i r * Real.exp (θ (i, r)) := fun i ↦
    sum_hawkesLogParamsWeights_exp_pos (hγ_nn i) (fun _ _ ↦ Nat.cast_nonneg _) 1
      (fun r ↦ θ (i, r))
  have hθ0 : (fun r : Fin 3 ↦ θ (0, r)) =
      (Fin.cons (Real.log 1) fun _ : Fin 2 ↦ Real.log 1 : Fin 3 → ℝ) := by
    ext r
    refine Fin.cases ?_ (fun j ↦ ?_) r
    · simp [θ]
    · simp [θ]
  have hθ1 : (fun r : Fin 3 ↦ θ (1, r)) =
      (Fin.cons (Real.log 1) fun _ : Fin 2 ↦ Real.log 1 : Fin 3 → ℝ) :=
    hθ0
  have hlam0 : lam 0 = hawkesIntensityRec 1 (fun _ ↦ 1) (γ 0) ΔN_nat 2 := by
    have hbr := (exp_logSumExpIntensity_hawkesLogParamsWeights_eq (m := 2) (μ := 1) (γ := γ 0)
      (α := fun _ ↦ 1) one_pos (fun _ ↦ one_pos) (hγ_nn 0) ΔN_nat 1).2
    simpa [lam, nodeLogIntensity_def, c, hθ0] using hbr
  have hlam1 : lam 1 = hawkesIntensityRec 1 (fun _ ↦ 1) (γ 1) ΔN_nat 2 := by
    have hbr := (exp_logSumExpIntensity_hawkesLogParamsWeights_eq (m := 2) (μ := 1) (γ := γ 1)
      (α := fun _ ↦ 1) one_pos (fun _ ↦ one_pos) (hγ_nn 1) ΔN_nat 1).2
    simpa [lam, nodeLogIntensity_def, c, hθ1] using hbr
  have hlam0_val : lam 0 = 7 / 2 := by
    rw [hlam0]
    norm_num [hawkesIntensityRec_succ, hawkesIntensityRec_zero, Fin.sum_univ_two, ΔN_nat, γ]
  have hlam1_val : lam 1 = 10 / 3 := by
    rw [hlam1]
    norm_num [hawkesIntensityRec_succ, hawkesIntensityRec_zero, Fin.sum_univ_two, ΔN_nat, γ]
  have hhess_psd : ∀ i, (logSumExpHess (c i) (fun r ↦ θ (i, r))).PosSemidef :=
    fun i ↦ posSemidef_logSumExpHess (hc_nonneg i) (fun r ↦ θ (i, r)) (hZ_pos i)
  have hraw_eq :
      expkfPrecisionRaw P_prior⁻¹ lam ΔN dt g H =
        expkfPrecisionRank1 P_prior⁻¹ lam ΔN dt g :=
    expkfPrecisionRaw_eq_rank1 P_prior⁻¹ lam ΔN dt g H
      (fun i ↦ nodeBlockHess_def i (c i) θ)
  have hlam : ∀ i, 0 ≤ lam i * dt := by
    intro i; fin_cases i <;> norm_num [hlam0_val, hlam1_val, dt]
  have hle : ∀ i, ΔN i ≤ lam i * dt := by
    intro i; fin_cases i <;> norm_num [hlam0_val, hlam1_val, ΔN, dt]
  obtain ⟨_, hpost_pd, hbd_raw, hbd_raw_inv, _⟩ :=
    expkf_hawkesLogParams_preserves_isBlockDiag_posDef hbd_P (isBlockDiag_zero)
      (by simpa [add_zero] using hP_pd : (P_prior + 0).PosDef) θ γ hγ_nn
      (fun j l ↦ (ΔN_nat l j : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) 1 lam ΔN dt hlam hle
  rw [add_zero] at hpost_pd hbd_raw hbd_raw_inv
  refine ⟨hP_pd, hbd_P, hbd_Pinv, hblk0, hblk1, hlam0, hlam1, hhess_psd, hraw_eq, hpost_pd,
    hbd_raw, hbd_raw_inv⟩

end Papers.arxiv_2504_20758
