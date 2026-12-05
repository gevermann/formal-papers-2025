module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Lewis Ramsden,
   Apostolos D. Papaioannou, "Finite-Time Ruin for the Compound Markov Binomial Risk Model",
   arXiv:2507.16448, https://arxiv.org/abs/2507.16448. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.StochasticChain.Ergodic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix

/-!
# Claim-Transition Law, Canonical Trajectory Space, and Hitting Times

Formalization under standard Lean axioms of the Section 2 foundations for the discrete-time
compound Markov binomial risk model `(X, J) = {(X_n, J_n)}_{n ∈ ℕ}` over a finite modulating
state space `E`:

1. **Claim-transition law, matrix convolutions, and stationary distribution**:
   Given a one-step joint claim-and-environment kernel `κ : E → PMF (ℕ × E)`, we define
   `claimMat κ m` (`Λ(m)`), the `n`-fold matrix convolution `claimMatConv κ n m` (`Λ^{*n}(m)`),
   the marginal transition matrix `transMat κ` (`P = ∑_{m ≥ 0} Λ(m)`), probability vectors
   `pmfVec`, stationarity `IsStationary`, ergodicity and existence-uniqueness of a strictly
   positive stationary distribution `stationaryPMF κ hpos` under `∀ i j, 0 < claimMat κ 0 i j`,
   and the transforms `pgfMat` (`Λ̂(z)`), `rightGenMat` (`Λ̂^←(M)`), and `leftGenMat` (`Λ̂^→(M)`).
2. **Canonical trajectory law, Markov additive chain `(X, J)`, and hitting times**:
   Using `TauCeti.Probability.markovChainLaw` on `ℕ → ℕ × E`, we construct `stepKernel κ`,
   `pathMeasure κ ν`, and `statePathMeasure κ i`; define `envState` (`J_n`), `claimSize` (`C_k`),
   `aggClaim` (`S_n`), `surplus` (`X_n = x + n - S_n`), and `shiftFrom`; characterize
   `upperHitTime` (`τ^+_a`), `lowerHitTime` (`τ^-_b`), and `ruinTime` (`τ^-_0`); and prove
   finite-horizon cylinder probabilities, the shifted-trajectory Markov additive factorization via
   `shiftFrom`, and the matrix-convolution law of `(S_n, J_n)`.

## Main declarations

* `Papers.arxiv_2507_16448.claimMat`, `Papers.arxiv_2507_16448.claimMatConv`,
  `Papers.arxiv_2507_16448.transMat`, `Papers.arxiv_2507_16448.pmfVec`,
  `Papers.arxiv_2507_16448.IsStationary`, `Papers.arxiv_2507_16448.stationaryPMF`.
* `Papers.arxiv_2507_16448.pgfMat`, `Papers.arxiv_2507_16448.rightGenMat`,
  `Papers.arxiv_2507_16448.leftGenMat`.
* `Papers.arxiv_2507_16448.stepKernel`, `Papers.arxiv_2507_16448.pathMeasure`,
  `Papers.arxiv_2507_16448.statePathMeasure`, `Papers.arxiv_2507_16448.envState`,
  `Papers.arxiv_2507_16448.claimSize`, `Papers.arxiv_2507_16448.aggClaim`,
  `Papers.arxiv_2507_16448.surplus`, `Papers.arxiv_2507_16448.shiftFrom`.
* `Papers.arxiv_2507_16448.upperHitTime`, `Papers.arxiv_2507_16448.lowerHitTime`,
  `Papers.arxiv_2507_16448.ruinTime`, `Papers.arxiv_2507_16448.aggClaim_prob_eq_claimMatConv`.

## Source correspondence

Corresponds to the model setup, Markov additive property, and hitting-time definitions in
Section 2 (`\section{Preliminaries}`, lines 132–154) of
`BallotV5-Submitted.tex`:
* Model setup & Eq. `\eqref{eq:RW}` (lines 134–138): `claimMat`, `claimMatConv`, `transMat`,
  `pmfVec`, `IsStationary`, `stationaryPMF`, `stepKernel`, `pathMeasure`, `statePathMeasure`,
  `envState`, `claimSize`, `aggClaim`, `surplus`, `aggClaim_prob_eq_claimMatConv`.
* Probability generating matrix Eq. `\eqref{eq:pgf}` & standing positivity (lines 139–143):
  `pgfMat`, `pgfMat_one`, `rightGenMat`, `leftGenMat`, `transMat_pos_of_claimMat_zero_pos`,
  `isErgodicChain_const_transMat`, `existsUnique_stationary_pmf`, `pmfVec_pos_of_isStationary`.
* Markov additive property & hitting times (lines 144–154): `shiftFrom`,
  `pathMeasure_inter_shiftFrom_preimage_toReal`, `statePathMeasure_increment_eq_step_one`,
  `upperHitTime`, `lowerHitTime`, `ruinTime`, `surplus_eq_of_upperHitTime_eq_coe`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2507_16448

/-! ### 1. Claim-transition matrices, convolutions, stationarity, and generating transforms -/

section ClaimMatrices

/-- Joint one-step claim-and-transition probability matrix `Λ(m)` with `(i, j)`-entry
`ℙ(C_1 = m, J_1 = j | J_0 = i)`. -/
noncomputable def claimMat {E : Type*} (κ : E → PMF (ℕ × E)) (m : ℕ) : Matrix E E ℝ :=
  fun i j ↦ (κ i (m, j)).toReal

/-- Unfolding identity for `claimMat`. -/
theorem claimMat_def {E : Type*} (κ : E → PMF (ℕ × E)) (m : ℕ) :
    claimMat κ m = fun i j ↦ (κ i (m, j)).toReal := rfl

/-- Entry evaluation for `claimMat`. -/
@[simp, grind =]
theorem claimMat_apply {E : Type*} (κ : E → PMF (ℕ × E)) (m : ℕ) (i j : E) :
    claimMat κ m i j = (κ i (m, j)).toReal := rfl

/-- Every entry of `claimMat κ m` is nonnegative. -/
theorem claimMat_nonneg {E : Type*} (κ : E → PMF (ℕ × E)) (m : ℕ) (i j : E) :
    0 ≤ claimMat κ m i j := ENNReal.toReal_nonneg

/-- For fixed states `i, j`, `m ↦ claimMat κ m i j` is summable. -/
theorem summable_claimMat {E : Type*} (κ : E → PMF (ℕ × E)) (i j : E) :
    Summable fun m : ℕ ↦ claimMat κ m i j := by
  have hprod : Summable fun p : ℕ × E ↦ (κ i p).toReal :=
    ENNReal.summable_toReal (by rw [(κ i).tsum_coe]; exact ENNReal.one_ne_top)
  exact hprod.comp_injective fun _ _ h ↦ congrArg Prod.fst h

/-- Total probability identity `HasSum (fun m ↦ ∑ j, claimMat κ m i j) 1` from state `i`. -/
theorem hasSum_claimMat_univ {E : Type*} [Fintype E] (κ : E → PMF (ℕ × E)) (i : E) :
    HasSum (fun m : ℕ ↦ ∑ j : E, claimMat κ m i j) 1 := by
  have hprod : HasSum (fun p : ℕ × E ↦ (κ i p).toReal) 1 := by
    have hsum : Summable fun p : ℕ × E ↦ (κ i p).toReal :=
      ENNReal.summable_toReal (by rw [(κ i).tsum_coe]; exact ENNReal.one_ne_top)
    rw [← ENNReal.toReal_one, ← (κ i).tsum_coe,
      ENNReal.tsum_toReal_eq fun p ↦ (κ i).apply_ne_top p]
    exact hsum.hasSum
  exact hprod.prod_fiberwise fun m ↦ hasSum_fintype fun j : E ↦ claimMat κ m i j

/-- Iterated `n`-fold matrix convolution `Λ^{*n}(m)` of the claim-size distribution matrices. -/
noncomputable def claimMatConv {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) : ℕ → ℕ → Matrix E E ℝ
  | 0, m => if m = 0 then 1 else 0
  | n + 1, m => ∑ k ∈ Finset.range (m + 1), claimMatConv κ n (m - k) * claimMat κ k

/-- Zero-step matrix convolution `Λ^{*0}(m) = I` for `m = 0` and `0` otherwise. -/
@[simp, grind =]
theorem claimMatConv_zero {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (m : ℕ) :
    claimMatConv κ 0 m = if m = 0 then 1 else 0 := rfl

/-- Right recursion `Λ^{*(n+1)}(m) = ∑_{k=0}^m Λ^{*n}(m - k) Λ(k)`. -/
theorem claimMatConv_succ {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n m : ℕ) :
    claimMatConv κ (n + 1) m =
      ∑ k ∈ Finset.range (m + 1), claimMatConv κ n (m - k) * claimMat κ k := rfl

/-- One-step matrix convolution `Λ^{*1}(m) = Λ(m)`. -/
@[simp, grind =]
theorem claimMatConv_one {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (m : ℕ) :
    claimMatConv κ 1 m = claimMat κ m := by
  rw [claimMatConv_succ, Finset.sum_eq_single m]
  · simp
  · intro k hk hne
    have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [show m - k ≠ 0 by omega]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- Semigroup convolution law `Λ^{*(n₁ + n₂)}(m) = ∑_{k=0}^m Λ^{*n₁}(k) Λ^{*n₂}(m - k)`. -/
theorem claimMatConv_add {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n₁ n₂ m : ℕ) :
    claimMatConv κ (n₁ + n₂) m =
      ∑ k ∈ Finset.range (m + 1), claimMatConv κ n₁ k * claimMatConv κ n₂ (m - k) := by
  induction n₂ generalizing m with
  | zero =>
    rw [Nat.add_zero, Finset.sum_eq_single m]
    · simp
    · intro k hk hne
      have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [show m - k ≠ 0 by omega]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
  | succ n₂ ih =>
    rw [Nat.add_succ, claimMatConv_succ]; simp_rw [ih, Finset.sum_mul, Matrix.mul_assoc]
    let S : Finset (ℕ × ℕ) :=
      (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p ↦ p.1 + p.2 ≤ m
    have hL : (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - j + 1),
        claimMatConv κ n₁ k * (claimMatConv κ n₂ (m - j - k) * claimMat κ j)) =
        ∑ p ∈ S, claimMatConv κ n₁ p.1 * (claimMatConv κ n₂ (m - p.1 - p.2) * claimMat κ p.2) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun (x : (j : ℕ) × ℕ) _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_range, S, Finset.mem_filter,
          Finset.mem_product] at hx ⊢; omega
      · intro _ _ _ _ h; exact Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h))
      · intro p hp
        refine ⟨⟨p.2, p.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range, S, Finset.mem_filter,
          Finset.mem_product] at hp ⊢; omega
      · intro x _; rw [show m - x.1 - x.2 = m - x.2 - x.1 by omega]
    have hR : (∑ k ∈ Finset.range (m + 1),
        claimMatConv κ n₁ k * claimMatConv κ (n₂ + 1) (m - k)) =
        ∑ p ∈ S, claimMatConv κ n₁ p.1 * (claimMatConv κ n₂ (m - p.1 - p.2) * claimMat κ p.2) := by
      simp_rw [claimMatConv_succ, Finset.mul_sum]; rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun (x : (k : ℕ) × ℕ) _ ↦ (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_range, S, Finset.mem_filter,
          Finset.mem_product] at hx ⊢; omega
      · intro _ _ _ _ h; exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
      · intro p hp
        refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range, S, Finset.mem_filter,
          Finset.mem_product] at hp ⊢; omega
      · intro _ _; rfl
    exact hL.trans hR.symm

/-- Left recursion `Λ^{*(n+1)}(m) = ∑_{k=0}^m Λ(k) Λ^{*n}(m - k)`. -/
theorem claimMatConv_succ_left {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n m : ℕ) :
    claimMatConv κ (n + 1) m =
      ∑ k ∈ Finset.range (m + 1), claimMat κ k * claimMatConv κ n (m - k) := by
  rw [Nat.add_comm n 1, claimMatConv_add]; simp_rw [claimMatConv_one]

/-- Every entry of `claimMatConv κ n m` is nonnegative. -/
theorem claimMatConv_nonneg {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n m : ℕ) (i j : E) :
    0 ≤ claimMatConv κ n m i j := by
  induction n generalizing m i j with
  | zero =>
    rw [claimMatConv_zero]
    split_ifs <;> [by_cases hij : i = j <;> simp [Matrix.one_apply, hij]; simp]
  | succ n ih =>
    rw [claimMatConv_succ, Matrix.sum_apply]
    exact Finset.sum_nonneg fun k _ ↦ by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih (m - k) i l) (claimMat_nonneg κ k l j)

/-- Marginal environment transition matrix `P = ∑_{m=0}^∞ Λ(m)` of the modulating Markov chain. -/
noncomputable def transMat {E : Type*} (κ : E → PMF (ℕ × E)) : Matrix E E ℝ :=
  fun i j ↦ ∑' m : ℕ, claimMat κ m i j

/-- Unfolding identity for `transMat`. -/
theorem transMat_def {E : Type*} (κ : E → PMF (ℕ × E)) :
    transMat κ = fun i j ↦ ∑' m : ℕ, claimMat κ m i j := rfl

/-- Entry evaluation for `transMat`. -/
@[simp, grind =]
theorem transMat_apply {E : Type*} (κ : E → PMF (ℕ × E)) (i j : E) :
    transMat κ i j = ∑' m : ℕ, claimMat κ m i j := rfl

/-- For fixed states `i, j`, `m ↦ claimMat κ m i j` sums to `transMat κ i j`. -/
theorem hasSum_claimMat {E : Type*} (κ : E → PMF (ℕ × E)) (i j : E) :
    HasSum (fun m : ℕ ↦ claimMat κ m i j) (transMat κ i j) :=
  (summable_claimMat κ i j).hasSum

/-- Each single-claim matrix entry `claimMat κ m i j` is bounded above by `transMat κ i j`. -/
theorem claimMat_le_transMat {E : Type*} (κ : E → PMF (ℕ × E)) (m : ℕ) (i j : E) :
    claimMat κ m i j ≤ transMat κ i j :=
  (summable_claimMat κ i j).le_tsum m fun k _ ↦ claimMat_nonneg κ k i j

/-- Every entry of `transMat κ` is nonnegative. -/
theorem transMat_nonneg {E : Type*} (κ : E → PMF (ℕ × E)) (i j : E) :
    0 ≤ transMat κ i j := tsum_nonneg fun m ↦ claimMat_nonneg κ m i j

/-- Right column-vector identity `P *ᵥ 1 = 1` for `transMat κ`. -/
@[simp]
theorem transMat_mulVec_one {E : Type*} [Fintype E] (κ : E → PMF (ℕ × E)) :
    transMat κ *ᵥ 1 = 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, transMat_apply]
  rw [← Summable.tsum_finsetSum fun j _ ↦ summable_claimMat κ i j]
  exact (hasSum_claimMat_univ κ i).tsum_eq

/-- `transMat κ` belongs to `Matrix.rowStochastic ℝ E`. -/
theorem mem_rowStochastic_transMat {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) :
    transMat κ ∈ Matrix.rowStochastic ℝ E :=
  ⟨fun i j ↦ transMat_nonneg κ i j, transMat_mulVec_one κ⟩

/-- Summing `claimMatConv κ n m` over all aggregate claim levels `m ∈ ℕ` recovers `P^n`. -/
theorem hasSum_claimMatConv_eq_transMat_pow {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (n : ℕ) (i j : E) :
    HasSum (fun m : ℕ ↦ claimMatConv κ n m i j) ((transMat κ ^ n) i j) := by
  induction n generalizing i j with
  | zero =>
    simp_rw [claimMatConv_zero, pow_zero]
    convert hasSum_ite_eq (0 : ℕ) ((1 : Matrix E E ℝ) i j) using 2 with m
    split_ifs <;> simp
  | succ n ih =>
    have hterm : ∀ l : E, HasSum
        (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), claimMatConv κ n (m - k) i l * claimMat κ k l j)
        ((transMat κ ^ n) i l * transMat κ l j) := fun l ↦ by
      have hcauchy := hasSum_sum_range_mul_of_summable_norm (summable_claimMat κ l j).norm
        (ih i l).summable.norm
      rw [(hasSum_claimMat κ l j).tsum_eq, (ih i l).tsum_eq, mul_comm (transMat κ l j)] at hcauchy
      exact hcauchy.congr_fun fun m ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [pow_succ, Matrix.mul_apply]
    refine (hasSum_sum (s := Finset.univ) fun l _ ↦ hterm l).congr_fun fun m ↦ ?_
    rw [claimMatConv_succ, Matrix.sum_apply]; simp_rw [Matrix.mul_apply]; exact Finset.sum_comm

/-- Real probability row vector `π_i = (π i).toReal` associated to `π : PMF E`. -/
noncomputable def pmfVec {E : Type*} (π : PMF E) : E → ℝ := fun i ↦ (π i).toReal

/-- Unfolding identity for `pmfVec`. -/
theorem pmfVec_def {E : Type*} (π : PMF E) : pmfVec π = fun i ↦ (π i).toReal := rfl

/-- Coordinate evaluation for `pmfVec`. -/
@[simp, grind =]
theorem pmfVec_apply {E : Type*} (π : PMF E) (i : E) : pmfVec π i = (π i).toReal := rfl

/-- Every coordinate of `pmfVec π` is nonnegative. -/
theorem pmfVec_nonneg {E : Type*} (π : PMF E) (i : E) : 0 ≤ pmfVec π i := ENNReal.toReal_nonneg

/-- On a finite state space, `pmfVec π` satisfies `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_pmfVec {E : Type*} [Fintype E] (π : PMF E) : IsProbDist (pmfVec π) :=
  π.isProbDist_toProbDist

/-- On a finite state space, the coordinates of `pmfVec π` sum to `1`. -/
theorem sum_pmfVec {E : Type*} [Fintype E] (π : PMF E) : ∑ i : E, pmfVec π i = 1 :=
  (isProbDist_pmfVec π).sum_eq_one

/-- Dot product identity `pmfVec π ⬝ᵥ 1 = 1`. -/
@[simp]
theorem dotProduct_pmfVec_one {E : Type*} [Fintype E] (π : PMF E) : pmfVec π ⬝ᵥ 1 = 1 := by
  simpa [dotProduct] using sum_pmfVec π

/-- Stationarity predicate `π P = π` for an initial distribution `π : PMF E` of `transMat κ`. -/
def IsStationary {E : Type*} [Fintype E] (κ : E → PMF (ℕ × E)) (π : PMF E) : Prop :=
  pmfVec π ᵥ* transMat κ = pmfVec π

/-- Unfolding identity for `IsStationary`. -/
theorem isStationary_def {E : Type*} [Fintype E] (κ : E → PMF (ℕ × E)) (π : PMF E) :
    IsStationary κ π ↔ pmfVec π ᵥ* transMat κ = pmfVec π := Iff.rfl

/-- Characterization of `IsStationary`. -/
@[grind =]
theorem isStationary_iff {E : Type*} [Fintype E] {κ : E → PMF (ℕ × E)} {π : PMF E} :
    IsStationary κ π ↔ pmfVec π ᵥ* transMat κ = pmfVec π := Iff.rfl

/-- Multi-step invariance `π P^n = π` for a stationary distribution `π`. -/
theorem IsStationary.vecMul_transMat_pow {E : Type*} [Fintype E] [DecidableEq E]
    {κ : E → PMF (ℕ × E)} {π : PMF E} (hπ : IsStationary κ π) (n : ℕ) :
    pmfVec π ᵥ* transMat κ ^ n = pmfVec π := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ]

/-- Under `∀ i j, 0 < claimMat κ 0 i j`, every entry of `transMat κ` is strictly positive. -/
theorem transMat_pos_of_claimMat_zero_pos {E : Type*} {κ : E → PMF (ℕ × E)}
    (hpos : ∀ i j : E, 0 < claimMat κ 0 i j) (i j : E) :
    0 < transMat κ i j :=
  lt_of_lt_of_le (hpos i j) (claimMat_le_transMat κ 0 i j)

private lemma isIrreducible_transMat {E : Type*} [Finite E] {κ : E → PMF (ℕ × E)}
    (hpos : ∀ i j : E, 0 < claimMat κ 0 i j) :
    (transMat κ).IsIrreducible := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  exact (Matrix.isIrreducible_iff_forall_hasAccess (transMat_nonneg κ)).mpr fun i j ↦
    ⟨1, le_rfl, by simpa using transMat_pos_of_claimMat_zero_pos hpos i j⟩

/-- Under `∀ i j, 0 < claimMat κ 0 i j` on a nonempty finite state space, `fun _ ↦ transMat κ` is
ergodic. -/
theorem isErgodicChain_const_transMat {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    {κ : E → PMF (ℕ × E)} (hpos : ∀ i j : E, 0 < claimMat κ 0 i j) :
    PaperLib.Matrix.IsErgodicChain (fun _ ↦ transMat κ) := by
  obtain ⟨i₀⟩ := ‹Nonempty E›
  exact PaperLib.Matrix.isErgodicChain_const_of_isPrimitive (mem_rowStochastic_transMat κ)
    (Matrix.isPrimitive_of_isIrreducible_of_pos_diag (isIrreducible_transMat hpos)
      ⟨i₀, transMat_pos_of_claimMat_zero_pos hpos i₀ i₀⟩)

/-- Under `∀ i j, 0 < claimMat κ 0 i j`, every stationary distribution `π` is strictly positive
on every state `i : E`. -/
theorem pmfVec_pos_of_isStationary {E : Type*} [Fintype E] {κ : E → PMF (ℕ × E)} {π : PMF E}
    (hpos : ∀ i j : E, 0 < claimMat κ 0 i j) (hπ : IsStationary κ π) (i : E) :
    0 < pmfVec π i := by
  obtain ⟨k, hk⟩ := (isProbDist_pmfVec π).exists_pos
  have hrow : pmfVec π i = ∑ j : E, pmfVec π j * transMat κ j i := by
    simpa [Matrix.vecMul, dotProduct] using (congrFun hπ i).symm
  rw [hrow]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (pmfVec_nonneg π j) (transMat_nonneg κ j i))
    ⟨k, Finset.mem_univ k, mul_pos hk (transMat_pos_of_claimMat_zero_pos hpos k i)⟩

/-- Under `∀ i j, 0 < claimMat κ 0 i j` on a nonempty finite state space, `κ` admits a unique
stationary distribution `π : PMF E`. -/
theorem existsUnique_stationary_pmf {E : Type*} [Fintype E] [Nonempty E]
    {κ : E → PMF (ℕ × E)} (hpos : ∀ i j : E, 0 < claimMat κ 0 i j) :
    ∃! π : PMF E, IsStationary κ π := by
  classical
  obtain ⟨v, ⟨hv_pos, hv_sum, hvP⟩, hv_uniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
      (mem_rowStochastic_transMat κ) (isIrreducible_transMat hpos)
  have hv_prob : IsProbDist v := isProbDist_iff.mpr ⟨fun i ↦ (hv_pos i).le, hv_sum⟩
  refine ⟨hv_prob.toPMF, ?_, fun π' hπ' ↦ ?_⟩
  · change hv_prob.toPMF.toProbDist ᵥ* transMat κ = hv_prob.toPMF.toProbDist
    simpa [IsProbDist.toProbDist_toPMF] using hvP
  · have hveq : pmfVec π' = v :=
      hv_uniq (pmfVec π') ⟨pmfVec_pos_of_isStationary hpos hπ', sum_pmfVec π', hπ'⟩
    ext i
    rw [IsProbDist.toPMF_apply, ← hveq, pmfVec_apply, ENNReal.ofReal_toReal (π'.apply_ne_top i)]

/-- Canonical unique stationary distribution `π : PMF E` of `κ` under `∀ i j, 0 < claimMat κ 0 i j`
on a nonempty finite state space. -/
noncomputable def stationaryPMF {E : Type*} [Fintype E] [Nonempty E]
    (κ : E → PMF (ℕ × E)) (hpos : ∀ i j : E, 0 < claimMat κ 0 i j) : PMF E :=
  (existsUnique_stationary_pmf hpos).choose

/-- `stationaryPMF κ hpos` satisfies `IsStationary κ`. -/
theorem isStationary_stationaryPMF {E : Type*} [Fintype E] [Nonempty E]
    (κ : E → PMF (ℕ × E)) (hpos : ∀ i j : E, 0 < claimMat κ 0 i j) :
    IsStationary κ (stationaryPMF κ hpos) :=
  (existsUnique_stationary_pmf hpos).choose_spec.1

/-- Scalar-argument probability generating matrix `Λ̂(z) = ∑_{m=0}^∞ z^m Λ(m)`. -/
noncomputable def pgfMat {E : Type*} (κ : E → PMF (ℕ × E)) (z : ℝ) : Matrix E E ℝ :=
  fun i j ↦ ∑' m : ℕ, z ^ m * claimMat κ m i j

/-- Unfolding identity for `pgfMat`. -/
theorem pgfMat_def {E : Type*} (κ : E → PMF (ℕ × E)) (z : ℝ) :
    pgfMat κ z = fun i j ↦ ∑' m : ℕ, z ^ m * claimMat κ m i j := rfl

/-- Entry evaluation for `pgfMat`. -/
@[simp, grind =]
theorem pgfMat_apply {E : Type*} (κ : E → PMF (ℕ × E)) (z : ℝ) (i j : E) :
    pgfMat κ z i j = ∑' m : ℕ, z ^ m * claimMat κ m i j := rfl

/-- At `z = 0`, `Λ̂(0) = Λ(0)`. -/
@[simp]
theorem pgfMat_zero {E : Type*} (κ : E → PMF (ℕ × E)) : pgfMat κ 0 = claimMat κ 0 := by
  ext i j; rw [pgfMat_apply, tsum_eq_single 0]; · simp
  intro m hm; simp [zero_pow hm]

/-- At `z = 1`, `Λ̂(1) = P`. -/
@[simp]
theorem pgfMat_one {E : Type*} (κ : E → PMF (ℕ × E)) : pgfMat κ 1 = transMat κ := by ext i j; simp

/-- Entrywise summability of `pgfMat κ z` on the closed unit interval `|z| ≤ 1`. -/
theorem summable_pgfMat_of_abs_le_one {E : Type*} (κ : E → PMF (ℕ × E)) {z : ℝ}
    (hz : |z| ≤ 1) (i j : E) :
    Summable fun m : ℕ ↦ z ^ m * claimMat κ m i j := by
  refine Summable.of_norm_bounded (summable_claimMat κ i j) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (claimMat_nonneg κ m i j)]
  exact mul_le_of_le_one_left (claimMat_nonneg κ m i j) (pow_le_one₀ (abs_nonneg z) hz)

/-- Right matrix-argument generating transform `Λ̂^←(M) = ∑_{m=0}^∞ Λ(m) M^m`. -/
noncomputable def rightGenMat {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (M : Matrix E E ℝ) : Matrix E E ℝ :=
  fun i j ↦ ∑' m : ℕ, (claimMat κ m * M ^ m) i j

/-- Unfolding identity for `rightGenMat`. -/
theorem rightGenMat_def {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (M : Matrix E E ℝ) :
    rightGenMat κ M = fun i j ↦ ∑' m : ℕ, (claimMat κ m * M ^ m) i j := rfl

/-- Entry evaluation for `rightGenMat`. -/
@[simp, grind =]
theorem rightGenMat_apply {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (M : Matrix E E ℝ) (i j : E) :
    rightGenMat κ M i j = ∑' m : ℕ, (claimMat κ m * M ^ m) i j := rfl

/-- Left matrix-argument generating transform `Λ̂^→(M) = ∑_{m=0}^∞ M^m Λ(m)`. -/
noncomputable def leftGenMat {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (M : Matrix E E ℝ) : Matrix E E ℝ :=
  fun i j ↦ ∑' m : ℕ, (M ^ m * claimMat κ m) i j

/-- Unfolding identity for `leftGenMat`. -/
theorem leftGenMat_def {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (M : Matrix E E ℝ) :
    leftGenMat κ M = fun i j ↦ ∑' m : ℕ, (M ^ m * claimMat κ m) i j := rfl

/-- Entry evaluation for `leftGenMat`. -/
@[simp, grind =]
theorem leftGenMat_apply {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (M : Matrix E E ℝ) (i j : E) :
    leftGenMat κ M i j = ∑' m : ℕ, (M ^ m * claimMat κ m) i j := rfl

/-- At `M = 0`, `Λ̂^←(0) = Λ(0)`. -/
@[simp]
theorem rightGenMat_zero {E : Type*} [Fintype E] [DecidableEq E] (κ : E → PMF (ℕ × E)) :
    rightGenMat κ 0 = claimMat κ 0 := by
  ext i j; rw [rightGenMat_apply, tsum_eq_single 0]; · simp
  intro m hm; simp [zero_pow hm]

/-- At `M = 0`, `Λ̂^→(0) = Λ(0)`. -/
@[simp]
theorem leftGenMat_zero {E : Type*} [Fintype E] [DecidableEq E] (κ : E → PMF (ℕ × E)) :
    leftGenMat κ 0 = claimMat κ 0 := by
  ext i j; rw [leftGenMat_apply, tsum_eq_single 0]; · simp
  intro m hm; simp [zero_pow hm]

/-- At `M = 1`, `Λ̂^←(I) = P`. -/
@[simp]
theorem rightGenMat_one {E : Type*} [Fintype E] [DecidableEq E] (κ : E → PMF (ℕ × E)) :
    rightGenMat κ 1 = transMat κ := by ext i j; simp

/-- At `M = 1`, `Λ̂^→(I) = P`. -/
@[simp]
theorem leftGenMat_one {E : Type*} [Fintype E] [DecidableEq E] (κ : E → PMF (ℕ × E)) :
    leftGenMat κ 1 = transMat κ := by ext i j; simp

/-- Summability of `m ↦ (claimMat κ m * M ^ m) i j` under a uniform entrywise bound on `M ^ m`. -/
theorem summable_rightGenMat_of_pow_bounded {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) {M : Matrix E E ℝ}
    (hbdd : ∃ C : ℝ, ∀ (m : ℕ) (p q : E), |(M ^ m) p q| ≤ C) (i j : E) :
    Summable fun m : ℕ ↦ (claimMat κ m * M ^ m) i j := by
  obtain ⟨C, hC⟩ := hbdd
  let B : ℝ := max C 0
  refine Summable.of_norm_bounded ((hasSum_claimMat_univ κ i).summable.mul_left B) fun m ↦ ?_
  rw [Matrix.mul_apply]
  calc ‖∑ l : E, claimMat κ m i l * (M ^ m) l j‖
      ≤ ∑ l : E, ‖claimMat κ m i l * (M ^ m) l j‖ := norm_sum_le _ _
    _ ≤ ∑ l : E, claimMat κ m i l * B := Finset.sum_le_sum fun l _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (claimMat_nonneg κ m i l)]
        exact mul_le_mul_of_nonneg_left ((hC m l j).trans (le_max_left C 0))
          (claimMat_nonneg κ m i l)
    _ = B * ∑ l : E, claimMat κ m i l := by rw [← Finset.sum_mul, mul_comm]

/-- Summability of `m ↦ (M ^ m * claimMat κ m) i j` under a uniform entrywise bound on `M ^ m`. -/
theorem summable_leftGenMat_of_pow_bounded {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) {M : Matrix E E ℝ}
    (hbdd : ∃ C : ℝ, ∀ (m : ℕ) (p q : E), |(M ^ m) p q| ≤ C) (i j : E) :
    Summable fun m : ℕ ↦ (M ^ m * claimMat κ m) i j := by
  obtain ⟨C, hC⟩ := hbdd
  let B : ℝ := max C 0
  refine Summable.of_norm_bounded
    (summable_sum (s := Finset.univ) fun l _ ↦ (summable_claimMat κ l j).mul_left B) fun m ↦ ?_
  rw [Matrix.mul_apply]
  calc ‖∑ l : E, (M ^ m) i l * claimMat κ m l j‖
      ≤ ∑ l : E, ‖(M ^ m) i l * claimMat κ m l j‖ := norm_sum_le _ _
    _ ≤ ∑ l : E, B * claimMat κ m l j := Finset.sum_le_sum fun l _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (claimMat_nonneg κ m l j)]
        exact mul_le_mul_of_nonneg_right ((hC m i l).trans (le_max_left C 0))
          (claimMat_nonneg κ m l j)

/-- Entrywise summability of `rightGenMat κ M` for every row-substochastic matrix `M`. -/
theorem summable_rightGenMat_of_isRowSubstochastic {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) {M : Matrix E E ℝ} (hM : M.IsRowSubstochastic) (i j : E) :
    Summable fun m : ℕ ↦ (claimMat κ m * M ^ m) i j :=
  summable_rightGenMat_of_pow_bounded κ
    ⟨1, fun m p q ↦ by rw [abs_of_nonneg ((hM.pow m).nonneg p q)]; exact (hM.pow m).le_one p q⟩ i j

/-- Entrywise summability of `leftGenMat κ M` for every row-substochastic matrix `M`. -/
theorem summable_leftGenMat_of_isRowSubstochastic {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) {M : Matrix E E ℝ} (hM : M.IsRowSubstochastic) (i j : E) :
    Summable fun m : ℕ ↦ (M ^ m * claimMat κ m) i j :=
  summable_leftGenMat_of_pow_bounded κ
    ⟨1, fun m p q ↦ by rw [abs_of_nonneg ((hM.pow m).nonneg p q)]; exact (hM.pow m).le_one p q⟩ i j

/-- Matrix-level `HasSum` convergence `∑_{m=0}^∞ Λ(m) M^m = rightGenMat κ M` for row-substochastic
`M`. -/
theorem hasSum_rightGenMat_of_isRowSubstochastic {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) {M : Matrix E E ℝ} (hM : M.IsRowSubstochastic) :
    HasSum (fun m : ℕ ↦ claimMat κ m * M ^ m) (rightGenMat κ M) :=
  Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦
    (summable_rightGenMat_of_isRowSubstochastic κ hM i j).hasSum

/-- Matrix-level `HasSum` convergence `∑_{m=0}^∞ M^m Λ(m) = leftGenMat κ M` for row-substochastic
`M`. -/
theorem hasSum_leftGenMat_of_isRowSubstochastic {E : Type*} [Fintype E] [DecidableEq E]
    (κ : E → PMF (ℕ × E)) {M : Matrix E E ℝ} (hM : M.IsRowSubstochastic) :
    HasSum (fun m : ℕ ↦ M ^ m * claimMat κ m) (leftGenMat κ M) :=
  Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦
    (summable_leftGenMat_of_isRowSubstochastic κ hM i j).hasSum

end ClaimMatrices

/-! ### 2. Canonical trajectory space, Markov additive chain `(X, J)`, and hitting times -/

section TrajectoryAndHittingTimes

/-- Environment coordinate `J_n(ω) = (ω n).2` at time `n` on path space `ℕ → ℕ × E`. -/
def envState {E : Type*} (ω : ℕ → ℕ × E) (n : ℕ) : E := (ω n).2

/-- Unfolding identity for `envState`. -/
theorem envState_def {E : Type*} (ω : ℕ → ℕ × E) (n : ℕ) : envState ω n = (ω n).2 := rfl

/-- Evaluation of `envState`. -/
@[simp, grind =]
theorem envState_apply {E : Type*} (ω : ℕ → ℕ × E) (n : ℕ) : envState ω n = (ω n).2 := rfl

/-- Claim size `C_k(ω) = (ω k).1` arriving in period `k` on path space `ℕ → ℕ × E`. -/
def claimSize {E : Type*} (ω : ℕ → ℕ × E) (k : ℕ) : ℕ := (ω k).1

/-- Unfolding identity for `claimSize`. -/
theorem claimSize_def {E : Type*} (ω : ℕ → ℕ × E) (k : ℕ) : claimSize ω k = (ω k).1 := rfl

/-- Evaluation of `claimSize`. -/
@[simp, grind =]
theorem claimSize_apply {E : Type*} (ω : ℕ → ℕ × E) (k : ℕ) : claimSize ω k = (ω k).1 := rfl

/-- Aggregate claim process `S_n = ∑_{k=1}^n C_k` up to time `n`. -/
def aggClaim {E : Type*} (ω : ℕ → ℕ × E) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, claimSize ω k

/-- Unfolding identity for `aggClaim`. -/
theorem aggClaim_def {E : Type*} (ω : ℕ → ℕ × E) (n : ℕ) :
    aggClaim ω n = ∑ k ∈ Finset.Icc 1 n, claimSize ω k := rfl

/-- Initial aggregate claim `S_0 = 0`. -/
@[simp]
theorem aggClaim_zero {E : Type*} (ω : ℕ → ℕ × E) : aggClaim ω 0 = 0 := by simp [aggClaim]

/-- One-step recursion `S_{n+1} = S_n + C_{n+1}`. -/
theorem aggClaim_succ {E : Type*} (ω : ℕ → ℕ × E) (n : ℕ) :
    aggClaim ω (n + 1) = aggClaim ω n + claimSize ω (n + 1) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [aggClaim, aggClaim, hIcc, Finset.sum_insert (by simp), add_comm]

/-- Insurer surplus process `X_n = x + n - S_n` starting from initial surplus `x : ℤ`. -/
def surplus {E : Type*} (x : ℤ) (ω : ℕ → ℕ × E) (n : ℕ) : ℤ :=
  x + (n : ℤ) - (aggClaim ω n : ℤ)

/-- Unfolding identity for `surplus`. -/
theorem surplus_def {E : Type*} (x : ℤ) (ω : ℕ → ℕ × E) (n : ℕ) :
    surplus x ω n = x + (n : ℤ) - (aggClaim ω n : ℤ) := rfl

/-- Initial surplus `X_0 = x`. -/
@[simp]
theorem surplus_zero {E : Type*} (x : ℤ) (ω : ℕ → ℕ × E) : surplus x ω 0 = x := by simp [surplus]

/-- One-step recursion `X_{n+1} = X_n + 1 - C_{n+1}`. -/
theorem surplus_succ {E : Type*} (x : ℤ) (ω : ℕ → ℕ × E) (n : ℕ) :
    surplus x ω (n + 1) = surplus x ω n + 1 - (claimSize ω (n + 1) : ℤ) := by
  simp only [surplus, aggClaim_succ, Nat.cast_add, Nat.cast_one]; ring

/-- One-step surplus increment `X_{n+1} - X_n = 1 - C_{n+1}`. -/
theorem surplus_succ_sub {E : Type*} (x : ℤ) (ω : ℕ → ℕ × E) (n : ℕ) :
    surplus x ω (n + 1) - surplus x ω n = 1 - (claimSize ω (n + 1) : ℤ) := by
  rw [surplus_succ]; ring

/-- Upward skip-freeness: `X_{n+1} ≤ X_n + 1` at every step. -/
theorem surplus_succ_le {E : Type*} (x : ℤ) (ω : ℕ → ℕ × E) (n : ℕ) :
    surplus x ω (n + 1) ≤ surplus x ω n + 1 := by
  rw [surplus_succ]; omega

/-- Upper bound `X_n ≤ x + n` from nonnegativity of aggregate claims. -/
theorem surplus_le_add {E : Type*} (x : ℤ) (ω : ℕ → ℕ × E) (n : ℕ) :
    surplus x ω n ≤ x + (n : ℤ) := by
  rw [surplus]; omega

/-- Shifted trajectory from time `k`, resetting time-`0` claim coordinate to `0` at state `J_k` and
advancing subsequent transitions `(C_{k+m}, J_{k+m})` for `m ≥ 1`. -/
def shiftFrom {E : Type*} (k : ℕ) (ω : ℕ → ℕ × E) : ℕ → ℕ × E :=
  fun m ↦ if m = 0 then (0, envState ω k) else ω (k + m)

/-- Unfolding identity for `shiftFrom`. -/
theorem shiftFrom_def {E : Type*} (k : ℕ) (ω : ℕ → ℕ × E) :
    shiftFrom k ω = fun m ↦ if m = 0 then (0, envState ω k) else ω (k + m) := rfl

/-- Time-`0` value of `shiftFrom k ω` is `(0, envState ω k)`. -/
@[simp]
theorem shiftFrom_zero {E : Type*} (k : ℕ) (ω : ℕ → ℕ × E) :
    shiftFrom k ω 0 = (0, envState ω k) := rfl

/-- Positive-time value `shiftFrom k ω (m + 1) = ω (k + (m + 1))`. -/
@[simp]
theorem shiftFrom_succ {E : Type*} (k : ℕ) (ω : ℕ → ℕ × E) (m : ℕ) :
    shiftFrom k ω (m + 1) = ω (k + (m + 1)) := rfl

/-- Environment states along `shiftFrom k ω` satisfy
`envState (shiftFrom k ω) m = envState ω (k + m)`. -/
theorem envState_shiftFrom {E : Type*} (k : ℕ) (ω : ℕ → ℕ × E) (m : ℕ) :
    envState (shiftFrom k ω) m = envState ω (k + m) := by
  cases m <;> simp [envState, shiftFrom]

/-- Claim sizes along `shiftFrom k ω` satisfy
`claimSize (shiftFrom k ω) (m + 1) = claimSize ω (k + (m + 1))`. -/
@[simp]
theorem claimSize_shiftFrom_succ {E : Type*} (k : ℕ) (ω : ℕ → ℕ × E) (m : ℕ) :
    claimSize (shiftFrom k ω) (m + 1) = claimSize ω (k + (m + 1)) := rfl

/-- Additive cocycle identity `S_{k + m}(ω) = S_k(ω) + S_m(shiftFrom k ω)`. -/
theorem aggClaim_add_eq_add_aggClaim_shiftFrom {E : Type*} (k m : ℕ) (ω : ℕ → ℕ × E) :
    aggClaim ω (k + m) = aggClaim ω k + aggClaim (shiftFrom k ω) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, aggClaim_succ, ih, aggClaim_succ, claimSize_shiftFrom_succ, add_assoc]
    rw [Nat.add_assoc]

/-- Additive cocycle identity `X_{k + m}(ω) = X_k(ω) + X^0_m(shiftFrom k ω)`. -/
theorem surplus_add_eq_add_surplus_shiftFrom {E : Type*} (x : ℤ) (k m : ℕ) (ω : ℕ → ℕ × E) :
    surplus x ω (k + m) = surplus x ω k + surplus 0 (shiftFrom k ω) m := by
  simp only [surplus, aggClaim_add_eq_add_aggClaim_shiftFrom, Nat.cast_add, zero_add]; ring

private lemma sInf_image_natCast_eq_coe_iff {P : ℕ → Prop} {n : ℕ} :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | P m}) = (n : ℕ∞) ↔ P n ∧ ∀ k < n, ¬ P k := by
  classical
  constructor
  · intro h
    have hne : ∃ m, P m := by
      by_contra! hall
      rw [Set.eq_empty_of_forall_notMem hall, Set.image_empty, sInf_empty] at h
      exact ENat.natCast_ne_top n h.symm
    let m₀ := Nat.find hne
    have hm₀ : P m₀ := Nat.find_spec hne
    have hmin : ∀ k < m₀, ¬ P k := fun k hk ↦ Nat.find_min hne hk
    have hsInf : sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | P m}) = (m₀ : ℕ∞) := by
      refine le_antisymm (sInf_le ⟨m₀, hm₀, rfl⟩) (le_sInf ?_)
      rintro _ ⟨m, hm, rfl⟩; exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin m hlt hm)
    have heq : m₀ = n := Nat.cast_injective (hsInf.symm.trans h)
    subst heq; exact ⟨hm₀, hmin⟩
  · rintro ⟨hn, hmin⟩
    refine le_antisymm (sInf_le ⟨n, hn, rfl⟩) (le_sInf ?_)
    rintro _ ⟨m, hm, rfl⟩; exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin m hlt hm)

private lemma coe_le_sInf_image_natCast_iff {P : ℕ → Prop} {n : ℕ} :
    (n : ℕ∞) ≤ sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | P m}) ↔ ∀ k < n, ¬ P k := by
  refine ⟨fun h k hk hPk ↦ (Nat.cast_le.mp (h.trans (sInf_le ⟨k, hPk, rfl⟩))).not_gt hk,
    fun hmin ↦ le_sInf ?_⟩
  rintro _ ⟨m, hm, rfl⟩; exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin m hlt hm)

/-- Upper hitting time `τ^+_a = inf {n ≥ 0 : X_n ≥ a}` of level `a : ℤ` from initial surplus `x`. -/
noncomputable def upperHitTime {E : Type*} (x : ℤ) (a : ℤ) (ω : ℕ → ℕ × E) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | a ≤ surplus x ω n})

/-- Unfolding identity for `upperHitTime`. -/
theorem upperHitTime_def {E : Type*} (x : ℤ) (a : ℤ) (ω : ℕ → ℕ × E) :
    upperHitTime x a ω = sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | a ≤ surplus x ω n}) := rfl

/-- Lower hitting time `τ^-_b = inf {n > 0 : X_n ≤ b}` of level `b : ℤ` from initial surplus `x`. -/
noncomputable def lowerHitTime {E : Type*} (x : ℤ) (b : ℤ) (ω : ℕ → ℕ × E) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 0 < n ∧ surplus x ω n ≤ b})

/-- Unfolding identity for `lowerHitTime`. -/
theorem lowerHitTime_def {E : Type*} (x : ℤ) (b : ℤ) (ω : ℕ → ℕ × E) :
    lowerHitTime x b ω = sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | 0 < n ∧ surplus x ω n ≤ b}) := rfl

/-- Time to ruin `τ^-_0 = inf {n > 0 : X_n ≤ 0}` from initial surplus `x`. -/
noncomputable def ruinTime {E : Type*} (x : ℤ) (ω : ℕ → ℕ × E) : ℕ∞ := lowerHitTime x 0 ω

/-- Unfolding identity for `ruinTime`. -/
theorem ruinTime_def {E : Type*} (x : ℤ) (ω : ℕ → ℕ × E) :
    ruinTime x ω = lowerHitTime x 0 ω := rfl

/-- Exact hitting-time characterization `τ^+_a = n ↔ X_n ≥ a ∧ ∀ k < n, X_k < a`. -/
theorem upperHitTime_eq_coe_iff {E : Type*} {x a : ℤ} {ω : ℕ → ℕ × E} {n : ℕ} :
    upperHitTime x a ω = (n : ℕ∞) ↔ a ≤ surplus x ω n ∧ ∀ k < n, surplus x ω k < a := by
  rw [upperHitTime, sInf_image_natCast_eq_coe_iff]; simp only [not_le]

/-- Survival-below-`a` characterization `n ≤ τ^+_a ↔ ∀ k < n, X_k < a`. -/
theorem le_upperHitTime_iff {E : Type*} {x a : ℤ} {ω : ℕ → ℕ × E} {n : ℕ} :
    (n : ℕ∞) ≤ upperHitTime x a ω ↔ ∀ k < n, surplus x ω k < a := by
  rw [upperHitTime, coe_le_sInf_image_natCast_iff]; simp only [not_le]

/-- Upward skip-free exact hitting value: whenever `x ≤ a` and `τ^+_a(ω) = n`, `X_n(ω) = a`. -/
theorem surplus_eq_of_upperHitTime_eq_coe {E : Type*} {x a : ℤ} {ω : ℕ → ℕ × E} {n : ℕ}
    (hxa : x ≤ a) (h : upperHitTime x a ω = (n : ℕ∞)) :
    surplus x ω n = a := by
  obtain ⟨hge, hlt⟩ := upperHitTime_eq_coe_iff.mp h
  cases n with
  | zero => rw [surplus_zero] at hge ⊢; omega
  | succ m => have := hlt m (Nat.lt_succ_self m); have := surplus_succ_le x ω m; omega

/-- Upward skip-freeness precludes hitting level `a` strictly before time `a - x`. -/
theorem upperHitTime_ne_coe_of_lt {E : Type*} {x a : ℤ} {ω : ℕ → ℕ × E} {n : ℕ}
    (hlt : x + (n : ℤ) < a) :
    upperHitTime x a ω ≠ (n : ℕ∞) := fun h ↦ by
  have := (upperHitTime_eq_coe_iff.mp h).1; have := surplus_le_add x ω n; omega

/-- Exact lower hitting-time characterization
`τ^-_b = n ↔ 0 < n ∧ X_n ≤ b ∧ ∀ k, 0 < k → k < n → b < X_k`. -/
theorem lowerHitTime_eq_coe_iff {E : Type*} {x b : ℤ} {ω : ℕ → ℕ × E} {n : ℕ} :
    lowerHitTime x b ω = (n : ℕ∞) ↔
      0 < n ∧ surplus x ω n ≤ b ∧ ∀ k, 0 < k → k < n → b < surplus x ω k := by
  rw [lowerHitTime, sInf_image_natCast_eq_coe_iff]
  refine ⟨fun ⟨⟨hn, hle⟩, hmin⟩ ↦ ⟨hn, hle, fun k hk0 hkn ↦ ?_⟩,
    fun ⟨hn, hle, hmin⟩ ↦ ⟨⟨hn, hle⟩, fun k hkn ⟨hk0, hkle⟩ ↦ (hmin k hk0 hkn).not_ge hkle⟩⟩
  have := hmin k hkn; omega

/-- Lower survival characterization `n ≤ τ^-_b ↔ ∀ k, 0 < k → k < n → b < X_k`. -/
theorem le_lowerHitTime_iff {E : Type*} {x b : ℤ} {ω : ℕ → ℕ × E} {n : ℕ} :
    (n : ℕ∞) ≤ lowerHitTime x b ω ↔ ∀ k, 0 < k → k < n → b < surplus x ω k := by
  rw [lowerHitTime, coe_le_sInf_image_natCast_iff]
  refine ⟨fun h k hk0 hkn ↦ ?_, fun h k hkn ⟨hk0, hkle⟩ ↦ (h k hk0 hkn).not_ge hkle⟩
  have := h k hkn; omega

/-- Exact ruin-time characterization
`τ^-_0 = n ↔ 0 < n ∧ X_n ≤ 0 ∧ ∀ k, 0 < k → k < n → 0 < X_k`. -/
theorem ruinTime_eq_coe_iff {E : Type*} {x : ℤ} {ω : ℕ → ℕ × E} {n : ℕ} :
    ruinTime x ω = (n : ℕ∞) ↔
      0 < n ∧ surplus x ω n ≤ 0 ∧ ∀ k, 0 < k → k < n → 0 < surplus x ω k :=
  lowerHitTime_eq_coe_iff

/-- Finite-time survival characterization `n + 1 ≤ τ^-_0 ↔ ∀ k, 0 < k → k ≤ n → 0 < X_k`. -/
theorem ruinTime_ge_succ_iff {E : Type*} {x : ℤ} {ω : ℕ → ℕ × E} {n : ℕ} :
    ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime x ω ↔ ∀ k, 0 < k → k ≤ n → 0 < surplus x ω k := by
  rw [ruinTime, le_lowerHitTime_iff]
  exact ⟨fun h k hk0 hkle ↦ h k hk0 (Nat.lt_succ_of_le hkle),
    fun h k hk0 hklt ↦ h k hk0 (Nat.le_of_lt_succ hklt)⟩

/-- For zero initial surplus, ruin occurs at period `1` if and only if `1 ≤ C_1`. -/
theorem ruinTime_eq_one_iff {E : Type*} {ω : ℕ → ℕ × E} :
    ruinTime 0 ω = 1 ↔ 1 ≤ claimSize ω 1 := by
  change ruinTime 0 ω = ((1 : ℕ) : ℕ∞) ↔ 1 ≤ claimSize ω 1
  rw [ruinTime_eq_coe_iff, show surplus 0 ω 1 = 1 - (claimSize ω 1 : ℤ) by
    simpa using surplus_succ 0 ω 0]
  exact ⟨fun ⟨_, hle, _⟩ ↦ by omega, fun _ ↦ ⟨Nat.one_pos, by omega, fun _ _ _ ↦ by omega⟩⟩

end TrajectoryAndHittingTimes

/-! ### 3. Measurability, Markov kernel, trajectory laws, and Markov additive property -/

section PathMeasurability

variable {E : Type*} [MeasurableSpace E]

/-- Measurability of `envState` at time `n`. -/
@[fun_prop]
theorem measurable_envState (n : ℕ) : Measurable fun ω : ℕ → ℕ × E ↦ envState ω n :=
  measurable_snd.comp (measurable_pi_apply n)

/-- Measurability of `claimSize` at period `k`. -/
@[fun_prop]
theorem measurable_claimSize (k : ℕ) : Measurable fun ω : ℕ → ℕ × E ↦ claimSize ω k :=
  measurable_fst.comp (measurable_pi_apply k)

/-- Measurability of `aggClaim` at time `n`. -/
@[fun_prop]
theorem measurable_aggClaim (n : ℕ) : Measurable fun ω : ℕ → ℕ × E ↦ aggClaim ω n := by
  unfold aggClaim; exact Finset.measurable_sum _ fun k _ ↦ measurable_claimSize k

/-- Measurability of `surplus x` at time `n`. -/
@[fun_prop]
theorem measurable_surplus (x : ℤ) (n : ℕ) : Measurable fun ω : ℕ → ℕ × E ↦ surplus x ω n := by
  unfold surplus
  exact measurable_const.sub ((measurable_of_countable Nat.cast).comp (measurable_aggClaim n))

/-- Measurability of the trajectory shift `shiftFrom k`. -/
@[fun_prop]
theorem measurable_shiftFrom (k : ℕ) : Measurable (shiftFrom (E := E) k) :=
  measurable_pi_iff.mpr fun m ↦ by
    cases m with
    | zero => exact measurable_const.prodMk (measurable_envState k)
    | succ m => exact measurable_pi_apply (k + (m + 1))

/-- Any path event depending only on `(ω 0, …, ω k)` is measurable on countable discrete `E`. -/
theorem measurableSet_of_depends_on_prefix [Countable E] [DiscreteMeasurableSpace E] {k : ℕ}
    {A : Set (ℕ → ℕ × E)}
    (hA : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ k, ω₁ r = ω₂ r) → (ω₁ ∈ A ↔ ω₂ ∈ A)) :
    MeasurableSet A := by
  let proj : (ℕ → ℕ × E) → (Fin (k + 1) → ℕ × E) := fun ω r ↦ ω r.1
  have hproj : Measurable proj := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  have hpre : A = proj ⁻¹' (proj '' A) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun h ↦ ⟨ω, h, rfl⟩, fun ⟨ω', hω', heq⟩ ↦
      (hA ω' ω fun r hr ↦ congrFun heq ⟨r, Nat.lt_succ_of_le hr⟩).mp hω'⟩
  rw [hpre]; exact hproj (Set.Countable.measurableSet (Set.to_countable _))

/-- Measurability of the exact upper hitting event `{ω | τ^+_a(ω) = n}`. -/
theorem measurableSet_upperHitTime_eq_coe [Countable E] [DiscreteMeasurableSpace E]
    (x a : ℤ) (n : ℕ) :
    MeasurableSet {ω : ℕ → ℕ × E | upperHitTime x a ω = (n : ℕ∞)} := by
  refine measurableSet_of_depends_on_prefix (k := n) fun ω₁ ω₂ h ↦ ?_
  have hsurp : ∀ r ≤ n, surplus x ω₁ r = surplus x ω₂ r := fun r hr ↦ by
    simp only [surplus, aggClaim, claimSize]; congr 2
    exact Finset.sum_congr rfl fun m hm ↦
      congrArg Prod.fst (h m ((Finset.mem_Icc.mp hm).2.trans hr))
  simp only [Set.mem_ofPred_eq, upperHitTime_eq_coe_iff, hsurp n le_rfl]
  exact and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ by rw [hsurp r hr.le]

/-- Measurability of the survival event `{ω | n + 1 ≤ τ^-_0(ω)}`. -/
theorem measurableSet_ruinTime_ge_succ [Countable E] [DiscreteMeasurableSpace E]
    (x : ℤ) (n : ℕ) :
    MeasurableSet {ω : ℕ → ℕ × E | ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime x ω} := by
  refine measurableSet_of_depends_on_prefix (k := n) fun ω₁ ω₂ h ↦ ?_
  have hsurp : ∀ r ≤ n, surplus x ω₁ r = surplus x ω₂ r := fun r hr ↦ by
    simp only [surplus, aggClaim, claimSize]; congr 2
    exact Finset.sum_congr rfl fun m hm ↦
      congrArg Prod.fst (h m ((Finset.mem_Icc.mp hm).2.trans hr))
  simp only [Set.mem_ofPred_eq, ruinTime_ge_succ_iff]
  exact forall₂_congr fun r _ ↦ imp_congr_right fun hr ↦ by rw [hsurp r hr]

private lemma initPMF_toMeasure_singleton [DiscreteMeasurableSpace E] (ν : PMF E) (p : ℕ × E) :
    (ν.map fun i ↦ ((0 : ℕ), i)).toMeasure {p} = if p.1 = 0 then ν p.2 else 0 := by
  classical
  rw [PMF.toMeasure_apply_singleton _ p (measurableSet_singleton p), PMF.map_apply]
  rcases p with ⟨m, j⟩
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    rw [tsum_eq_single j]; · simp
    intro k hkj; simp [hkj.symm]
  · simp only [hm, ↓reduceIte]
    exact tsum_eq_zero_iff.mpr fun k ↦ by
      split_ifs with h
      · exact absurd (congrArg Prod.fst h) hm
      · rfl

end PathMeasurability

section PathLaws

variable {E : Type*} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- Homogeneous transition kernel on `ℕ × E` reading `p.2` and drawing from `κ p.2`. -/
noncomputable def stepKernel (κ : E → PMF (ℕ × E)) : Kernel (ℕ × E) (ℕ × E) :=
  Kernel.ofFunOfCountable fun p ↦ (κ p.2).toMeasure

/-- Unfolding identity for `stepKernel`. -/
theorem stepKernel_def (κ : E → PMF (ℕ × E)) :
    stepKernel κ = Kernel.ofFunOfCountable fun p ↦ (κ p.2).toMeasure := rfl

/-- Evaluation of `stepKernel κ` at `p : ℕ × E`. -/
@[simp, grind =]
theorem stepKernel_apply (κ : E → PMF (ℕ × E)) (p : ℕ × E) :
    stepKernel κ p = (κ p.2).toMeasure := rfl

/-- Singleton evaluation `stepKernel κ p {q} = κ p.2 q`. -/
theorem stepKernel_apply_singleton (κ : E → PMF (ℕ × E)) (p q : ℕ × E) :
    stepKernel κ p {q} = κ p.2 q := by
  rw [stepKernel_apply, PMF.toMeasure_apply_singleton _ q (measurableSet_singleton q)]

/-- `stepKernel κ` is a Markov kernel. -/
instance instIsMarkovKernelStepKernel (κ : E → PMF (ℕ × E)) :
    IsMarkovKernel (stepKernel κ) :=
  ⟨fun p ↦ by rw [stepKernel_apply]; infer_instance⟩

/-- Canonical path law on `ℕ → ℕ × E` of the compound Markov binomial chain with initial
environment law `ν : PMF E` and initial claim coordinate `0`. -/
noncomputable def pathMeasure (κ : E → PMF (ℕ × E)) (ν : PMF E) : Measure (ℕ → ℕ × E) :=
  TauCeti.Probability.markovChainLaw ((ν.map fun i ↦ ((0 : ℕ), i)).toMeasure) (stepKernel κ)

/-- Unfolding identity for `pathMeasure`. -/
theorem pathMeasure_def (κ : E → PMF (ℕ × E)) (ν : PMF E) :
    pathMeasure κ ν =
      TauCeti.Probability.markovChainLaw ((ν.map fun i ↦ ((0 : ℕ), i)).toMeasure)
        (stepKernel κ) := rfl

/-- `pathMeasure κ ν` is a probability measure. -/
instance instIsProbabilityMeasurePathMeasure (κ : E → PMF (ℕ × E)) (ν : PMF E) :
    IsProbabilityMeasure (pathMeasure κ ν) := by
  rw [pathMeasure]; infer_instance

/-- Canonical path law on `ℕ → ℕ × E` started deterministically in environment state `J_0 = i`. -/
noncomputable def statePathMeasure (κ : E → PMF (ℕ × E)) (i : E) : Measure (ℕ → ℕ × E) :=
  pathMeasure κ (PMF.pure i)

/-- Unfolding identity for `statePathMeasure`. -/
theorem statePathMeasure_def (κ : E → PMF (ℕ × E)) (i : E) :
    statePathMeasure κ i = pathMeasure κ (PMF.pure i) := rfl

/-- `statePathMeasure κ i` is a probability measure. -/
instance instIsProbabilityMeasureStatePathMeasure (κ : E → PMF (ℕ × E)) (i : E) :
    IsProbabilityMeasure (statePathMeasure κ i) := by
  rw [statePathMeasure]; infer_instance

private lemma initPMF_toMeasure_eq_sum_dirac (ν : PMF E) :
    (ν.map fun i ↦ ((0 : ℕ), i)).toMeasure = ∑ i : E, ν i • Measure.dirac (0, i) := by
  refine Measure.ext_of_singleton fun ⟨m, j⟩ ↦ ?_
  classical
  rw [initPMF_toMeasure_singleton, FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ i : E, (ν i • Measure.dirac ((0 : ℕ), i)) {(m, j)} =
      if m = 0 ∧ j = i then ν i else 0 := fun i ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_singleton, Pi.single_apply]
    simp only [Prod.mk.injEq, eq_comm]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hm : m = 0
  · subst hm; simp only [true_and, ↓reduceIte]
    rw [Finset.sum_eq_single j]; · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · simp [hm]

/-- `statePathMeasure κ i` coincides with `markovChainLaw` started from `Measure.dirac (0, i)`. -/
theorem statePathMeasure_eq_markovChainLaw_dirac (κ : E → PMF (ℕ × E)) (i : E) :
    statePathMeasure κ i =
      TauCeti.Probability.markovChainLaw (Measure.dirac (0, i)) (stepKernel κ) := by
  rw [statePathMeasure, pathMeasure, PMF.pure_map, PMF.toMeasure_pure]

/-- Mixture decomposition `pathMeasure κ ν = ∑ i, ν i • statePathMeasure κ i`. -/
theorem pathMeasure_eq_sum_smul_statePathMeasure (κ : E → PMF (ℕ × E)) (ν : PMF E) :
    pathMeasure κ ν = ∑ i : E, ν i • statePathMeasure κ i := by
  refine Measure.ext fun A hA ↦ ?_
  rw [pathMeasure, Measure.markovChainLaw_eq_comp, initPMF_toMeasure_eq_sum_dirac,
    Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_finsetSum_measure, FunLike.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (Kernel.measurable_coe _ hA), smul_eq_mul,
    Kernel.markovChainKernel_apply, ← statePathMeasure_eq_markovChainLaw_dirac, smul_apply,
    smul_eq_mul]

/-- Total-probability mixture formula `(pathMeasure κ ν A).toReal = ∑ i, π_i * ℙ_i(A)` for every
path event `A`. -/
theorem pathMeasure_eq_sum_statePathMeasure (κ : E → PMF (ℕ × E)) (ν : PMF E)
    (A : Set (ℕ → ℕ × E)) :
    (pathMeasure κ ν A).toReal = ∑ i : E, pmfVec ν i * (statePathMeasure κ i A).toReal := by
  rw [pathMeasure_eq_sum_smul_statePathMeasure, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.toReal_sum fun i _ ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top (ν.apply_ne_top i) (measure_ne_top _ A)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, pmfVec_apply]

private lemma pathMeasure_prefix_singleton (κ : E → PMF (ℕ × E)) (ν : PMF E) (n : ℕ)
    (w : Fin (n + 1) → ℕ × E) :
    pathMeasure κ ν {ω | ∀ r : Fin (n + 1), ω r.1 = w r} =
      (if (w 0).1 = 0 then ν (w 0).2 else 0) *
        ∏ r : Fin n, κ (w r.castSucc).2 (w r.succ) := by
  have hpre : {ω : ℕ → ℕ × E | ∀ r : Fin (n + 1), ω r.1 = w r} =
      (fun ω (r : Fin (n + 1)) ↦ ω r.1) ⁻¹' {w} := by ext ω; simp [funext_iff]
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton w), pathMeasure,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton, initPMF_toMeasure_singleton]
  simp_rw [stepKernel_apply_singleton]

private lemma pathMeasure_claimSize_zero_ne_zero (κ : E → PMF (ℕ × E)) (ν : PMF E) :
    pathMeasure κ ν {ω | claimSize ω 0 ≠ 0} = 0 := by
  have hpre : {ω : ℕ → ℕ × E | claimSize ω 0 ≠ 0} = (fun ω ↦ ω 0) ⁻¹' {p : ℕ × E | p.1 ≠ 0} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, pathMeasure,
    TauCeti.Probability.markovChainLaw_map_eval_zero, initPMF_toMeasure_eq_sum_dirac,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp

/-- Exact finite-horizon trajectory cylinder probability under `pathMeasure κ ν`:
`ℙ_ν(J_0 = j_0, ∀ k < n, C_{k+1} = c_k ∧ J_{k+1} = j_{k+1}) =
  ν(j_0) ∏_{k < n} Λ(c_k)_{j_k, j_{k+1}}`. -/
theorem pathMeasure_cylinder_toReal (κ : E → PMF (ℕ × E)) (ν : PMF E) (n : ℕ)
    (j : Fin (n + 1) → E) (c : Fin n → ℕ) :
    (pathMeasure κ ν {ω | envState ω 0 = j 0 ∧
        ∀ k : Fin n, claimSize ω (k.1 + 1) = c k ∧ envState ω (k.1 + 1) = j k.succ}).toReal =
      pmfVec ν (j 0) * ∏ k : Fin n, claimMat κ (c k) (j k.castSucc) (j k.succ) := by
  let w : Fin (n + 1) → ℕ × E :=
    Fin.cons (α := fun _ ↦ ℕ × E) (0, j 0) fun k ↦ (c k, j k.succ)
  let S : Set (ℕ → ℕ × E) := {ω | envState ω 0 = j 0 ∧
    ∀ k : Fin n, claimSize ω (k.1 + 1) = c k ∧ envState ω (k.1 + 1) = j k.succ}
  let S₀ : Set (ℕ → ℕ × E) := {ω | ∀ r : Fin (n + 1), ω r.1 = w r}
  have hsub : S₀ ⊆ S := fun ω hω ↦ ⟨congrArg Prod.snd (hω 0), fun k ↦
    ⟨congrArg Prod.fst (hω k.succ), congrArg Prod.snd (hω k.succ)⟩⟩
  have hdiff : S \ S₀ ⊆ {ω | claimSize ω 0 ≠ 0} := fun ω ⟨hS, hnot⟩ h0 ↦ hnot fun r ↦
    Fin.cases (Prod.ext h0 hS.1) (fun k ↦ Prod.ext (hS.2 k).1 (hS.2 k).2) r
  have hnull : pathMeasure κ ν (S \ S₀) = 0 :=
    measure_mono_null hdiff (pathMeasure_claimSize_zero_ne_zero κ ν)
  have hmeas_eq : pathMeasure κ ν S = pathMeasure κ ν S₀ := by
    have hsplit : S ⊆ S₀ ∪ (S \ S₀) := fun ω hω ↦ by
      by_cases h0 : ω ∈ S₀
      · exact Or.inl h0
      · exact Or.inr ⟨hω, h0⟩
    exact le_antisymm
      ((measure_mono hsplit).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero])))
      (measure_mono hsub)
  change (pathMeasure κ ν S).toReal = _
  rw [hmeas_eq, pathMeasure_prefix_singleton]
  have hw0 : (if (w 0).1 = 0 then ν (w 0).2 else 0) = ν (j 0) := rfl
  have hw_succ : ∀ k : Fin n, w k.succ = (c k, j k.succ) := fun _ ↦ rfl
  have hw_cast : ∀ k : Fin n, (w k.castSucc).2 = j k.castSucc := fun k ↦ by
    rcases Fin.eq_zero_or_eq_succ k.castSucc with h0 | ⟨r, hr⟩
    · rw [h0]; rfl
    · rw [hr]; rfl
  rw [hw0]; simp_rw [hw_cast, hw_succ]
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod]; rfl

/-- Fixed-initial-state finite-horizon cylinder probability under `statePathMeasure κ i`. -/
theorem statePathMeasure_cylinder_toReal (κ : E → PMF (ℕ × E)) (i : E) (n : ℕ)
    (j : Fin n → E) (c : Fin n → ℕ) :
    (statePathMeasure κ i {ω |
        ∀ k : Fin n, claimSize ω (k.1 + 1) = c k ∧ envState ω (k.1 + 1) = j k}).toReal =
      ∏ k : Fin n, claimMat κ (c k)
        (Fin.cons (α := fun _ ↦ E) i j k.castSucc)
        (Fin.cons (α := fun _ ↦ E) i j k.succ) := by
  classical
  let j' : Fin (n + 1) → E := Fin.cons (α := fun _ ↦ E) i j
  let T : Set (ℕ → ℕ × E) :=
    {ω | ∀ k : Fin n, claimSize ω (k.1 + 1) = c k ∧ envState ω (k.1 + 1) = j k}
  let T₀ : Set (ℕ → ℕ × E) := {ω | envState ω 0 = j' 0 ∧
    ∀ k : Fin n, claimSize ω (k.1 + 1) = c k ∧ envState ω (k.1 + 1) = j' k.succ}
  have hsub : T₀ ⊆ T := fun ω hω k ↦ by simpa [j'] using hω.2 k
  have hdiff_ae : statePathMeasure κ i (T \ T₀) = 0 := by
    refine measure_mono_null (t := {ω | ω 0 ≠ (0, i)}) (fun ω ⟨hT, hnot⟩ h0 ↦ hnot ?_) ?_
    · exact ⟨congrArg Prod.snd h0, fun k ↦ by simpa [j'] using hT k⟩
    · rw [statePathMeasure_eq_markovChainLaw_dirac]
      exact ae_iff.mp
        (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (stepKernel κ) (0, i))
  have heq : statePathMeasure κ i T = statePathMeasure κ i T₀ := by
    have hsplit : T ⊆ T₀ ∪ (T \ T₀) := fun ω hω ↦ by
      by_cases h0 : ω ∈ T₀
      · exact Or.inl h0
      · exact Or.inr ⟨hω, h0⟩
    exact le_antisymm
      ((measure_mono hsplit).trans ((measure_union_le _ _).trans (by rw [hdiff_ae, add_zero])))
      (measure_mono hsub)
  change (statePathMeasure κ i T).toReal = _
  rw [heq, statePathMeasure, pathMeasure_cylinder_toReal]
  simp [j', pmfVec]

/-- One-step transition probability `ℙ_i(C_1 = m, J_1 = j) = Λ(m)_{i, j}` under
`statePathMeasure κ i`. -/
theorem statePathMeasure_step_one_toReal (κ : E → PMF (ℕ × E)) (i j : E) (m : ℕ) :
    (statePathMeasure κ i {ω | claimSize ω 1 = m ∧ envState ω 1 = j}).toReal =
      claimMat κ m i j := by
  have hset : {ω : ℕ → ℕ × E | claimSize ω 1 = m ∧ envState ω 1 = j} =
      {ω | ∀ k : Fin 1, claimSize ω (k.1 + 1) = (fun _ ↦ m) k ∧
        envState ω (k.1 + 1) = (fun _ ↦ j) k} := by ext ω; simp
  rw [hset, statePathMeasure_cylinder_toReal]
  simp

/-- Time-`0` environment state probability `ℙ_i(J_0 = j) = δ_{i, j}` under
`statePathMeasure κ i`. -/
theorem statePathMeasure_envState_zero_toReal [DecidableEq E] (κ : E → PMF (ℕ × E)) (i j : E) :
    (statePathMeasure κ i {ω | envState ω 0 = j}).toReal = if i = j then 1 else 0 := by
  let j₀ : Fin 1 → E := fun _ ↦ j
  let c₀ : Fin 0 → ℕ := Fin.elim0
  have hset : {ω : ℕ → ℕ × E | envState ω 0 = j} =
      {ω | envState ω 0 = j₀ 0 ∧
        ∀ k : Fin 0, claimSize ω (k.1 + 1) = c₀ k ∧ envState ω (k.1 + 1) = j₀ k.succ} := by
    ext ω; simp [j₀]
  rw [statePathMeasure, hset, pathMeasure_cylinder_toReal κ (PMF.pure i) 0 j₀ c₀]
  by_cases hij : i = j <;> simp [j₀, pmfVec, PMF.pure_apply, hij, eq_comm]

/-! #### Markov additive shift factorization and convolution law of `(S_n, J_n)` -/

private lemma pathMeasure_singleton_prefix_shiftFrom (κ : E → PMF (ℕ × E)) (ν : PMF E)
    (k : ℕ) (u : Fin (k + 1) → ℕ × E) :
    ((pathMeasure κ ν).restrict {ω | ∀ r : Fin (k + 1), ω r.1 = u r}).map (shiftFrom k) =
      (pathMeasure κ ν {ω | ∀ r : Fin (k + 1), ω r.1 = u r}) •
        statePathMeasure κ (u (Fin.last k)).2 := by
  let C : Set (ℕ → ℕ × E) := {ω | ∀ r : Fin (k + 1), ω r.1 = u r}
  let j : E := (u (Fin.last k)).2
  refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun m ↦ ?_
  cases m with
  | zero =>
    refine Measure.ext_of_singleton fun v ↦ ?_
    have hv : v = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hv
    have hpre0 : TauCeti.Probability.prefixProj (ℕ × E) 0 ⁻¹' {Fin.elim0} = Set.univ := by
      ext ω; simp [funext_iff]
    rw [Measure.map_apply (TauCeti.Probability.measurable_prefixProj 0) (measurableSet_singleton _),
      Measure.map_smul _ (TauCeti.Probability.measurable_prefixProj 0).aemeasurable,
      smul_apply, smul_eq_mul,
      Measure.map_apply (TauCeti.Probability.measurable_prefixProj 0) (measurableSet_singleton _),
      hpre0, Measure.map_apply (measurable_shiftFrom k) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, measure_univ, mul_one]
  | succ n =>
    refine Measure.ext_of_singleton fun v ↦ ?_
    rw [Measure.map_apply (TauCeti.Probability.measurable_prefixProj (n + 1))
        (measurableSet_singleton v),
      Measure.map_apply (measurable_shiftFrom k)
        (TauCeti.Probability.measurable_prefixProj (n + 1) (measurableSet_singleton v)),
      Measure.restrict_apply
        ((measurable_shiftFrom k)
          (TauCeti.Probability.measurable_prefixProj (n + 1) (measurableSet_singleton v))),
      Measure.map_smul _ (TauCeti.Probability.measurable_prefixProj (n + 1)).aemeasurable,
      smul_apply, smul_eq_mul,
      Measure.map_apply (TauCeti.Probability.measurable_prefixProj (n + 1))
        (measurableSet_singleton v)]
    have hpre_rhs : TauCeti.Probability.prefixProj (ℕ × E) (n + 1) ⁻¹' {v} =
        {ω | ∀ s : Fin (n + 1), ω s.1 = v s} := by
      ext ω; simp [funext_iff, TauCeti.Probability.prefixProj_apply]
    rw [hpre_rhs]
    by_cases hv0 : v 0 = (0, j)
    · let w : Fin (k + n + 1) → ℕ × E := fun t ↦
        if ht : t.1 < k + 1 then u ⟨t.1, ht⟩ else v ⟨t.1 - k, by omega⟩
      have hinter : (shiftFrom k ⁻¹' {ω | ∀ s : Fin (n + 1), ω s.1 = v s}) ∩ C =
          {ω | ∀ t : Fin (k + n + 1), ω t.1 = w t} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, C]
        constructor
        · rintro ⟨hv, hu⟩ t
          by_cases ht : t.1 < k + 1
          · simp only [w, ht, ↓reduceDIte]; exact hu ⟨t.1, ht⟩
          · simp only [w, ht, ↓reduceDIte]
            obtain ⟨s, hs⟩ : ∃ s : ℕ, t.1 - k = s + 1 := ⟨t.1 - k - 1, by omega⟩
            have hvs := hv ⟨s + 1, by omega⟩
            simp only [shiftFrom_succ] at hvs
            rw [show k + (s + 1) = t.1 by omega] at hvs
            exact hvs.trans (congrArg v (Fin.ext hs.symm))
        · intro hw
          have hu : ∀ r : Fin (k + 1), ω r.1 = u r := fun r ↦ by
            have hwr := hw ⟨r.1, by omega⟩
            simp only [w, r.2, ↓reduceDIte] at hwr
            exact hwr
          refine ⟨fun s ↦ ?_, hu⟩
          refine Fin.cases ?_ (fun s' ↦ ?_) s
          · simp only [Fin.val_zero, shiftFrom_zero, hv0, Prod.mk.injEq, true_and]
            exact congrArg Prod.snd (hu (Fin.last k))
          · simp only [Fin.val_succ, shiftFrom_succ]
            have hws := hw ⟨k + (s'.1 + 1), by omega⟩
            have hlt : ¬ k + (s'.1 + 1) < k + 1 := by omega
            simp only [w, hlt, ↓reduceDIte, Nat.add_sub_cancel_left] at hws
            exact hws
      rw [hinter, pathMeasure_prefix_singleton, pathMeasure_prefix_singleton, statePathMeasure,
        pathMeasure_prefix_singleton]
      have hw0 : w 0 = u 0 := by simp [w]
      classical
      have hpure : (if (v 0).1 = 0 then (PMF.pure j) (v 0).2 else 0) = 1 := by simp [hv0]
      rw [hw0, hpure, one_mul, mul_assoc]
      congr 1
      let g : Fin (k + n) → ℝ≥0∞ := fun t ↦ κ (w t.castSucc).2 (w t.succ)
      rw [show (∏ t : Fin (k + n), κ (w t.castSucc).2 (w t.succ)) = ∏ t, g t from rfl,
        Fin.prod_univ_add g]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have h1 : (Fin.castAdd n r).castSucc.1 < k + 1 := by simp
        have h2 : (Fin.castAdd n r).succ.1 < k + 1 := by simp
        have hc : (⟨(Fin.castAdd n r).castSucc.1, h1⟩ : Fin (k + 1)) = r.castSucc :=
          Fin.ext (by simp)
        have hs : (⟨(Fin.castAdd n r).succ.1, h2⟩ : Fin (k + 1)) = r.succ :=
          Fin.ext (by simp)
        simp only [g, w, h1, h2, ↓reduceDIte, hc, hs]
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        have h2 : ¬ (Fin.natAdd k s).succ.1 < k + 1 := by simp
        have hlt_s : k + s.1 + 1 - k < n + 1 := by omega
        have hss : (⟨(Fin.natAdd k s).succ.1 - k, hlt_s⟩ : Fin (n + 1)) = s.succ :=
          Fin.ext (by simp; omega)
        rcases eq_or_ne s.1 0 with hs0 | hs0
        · have h1 : (Fin.natAdd k s).castSucc.1 < k + 1 := by simp [hs0]
          have hlast : (⟨(Fin.natAdd k s).castSucc.1, h1⟩ : Fin (k + 1)) = Fin.last k :=
            Fin.ext (by simp [Fin.last, hs0])
          have hsc : s.castSucc = 0 := Fin.ext (by simpa using hs0)
          simp only [g, w, h1, h2, ↓reduceDIte, hlast, hss, hsc, hv0]
          rfl
        · have h1 : ¬ (Fin.natAdd k s).castSucc.1 < k + 1 := by simp; omega
          have hsc : (⟨(Fin.natAdd k s).castSucc.1 - k, by simp⟩ : Fin (n + 1)) =
              s.castSucc := Fin.ext (by simp)
          simp only [g, w, h1, h2, ↓reduceDIte, hsc, hss]
    · have hinter_empty :
          (shiftFrom k ⁻¹' {ω | ∀ s : Fin (n + 1), ω s.1 = v s}) ∩ C = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and, C]
        intro hv hu
        have hv_zero := hv 0
        simp only [Fin.val_zero, shiftFrom_zero] at hv_zero
        have hj_eq : envState ω k = j := congrArg Prod.snd (hu (Fin.last k))
        rw [hj_eq] at hv_zero
        exact hv0 hv_zero.symm
      have hrhs_zero : statePathMeasure κ j {ω | ∀ s : Fin (n + 1), ω s.1 = v s} = 0 := by
        classical
        rw [statePathMeasure, pathMeasure_prefix_singleton]
        split_ifs with hv0_fst
        · rw [PMF.pure_apply]
          have hv0_snd : (v 0).2 ≠ j := fun h ↦ hv0 (Prod.ext hv0_fst h)
          simp [hv0_snd]
        · simp
      rw [hinter_empty, measure_empty, hrhs_zero, mul_zero]

/-- **Markov additive shift factorization (`ℝ≥0∞` form)**: for any event `A` depending only on the
prefix `(ω 0, …, ω k)` on which `J_k = j`, and any measurable path event `B`,
`ℙ_ν(A ∩ shiftFrom k ⁻¹' B) = ℙ_ν(A) * ℙ_j(B)`. -/
theorem pathMeasure_inter_shiftFrom_preimage (κ : E → PMF (ℕ × E)) (ν : PMF E) (k : ℕ) (j : E)
    {A : Set (ℕ → ℕ × E)}
    (hA : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ k, ω₁ r = ω₂ r) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    (hj : ∀ ω ∈ A, envState ω k = j)
    {B : Set (ℕ → ℕ × E)} (hB : MeasurableSet B) :
    pathMeasure κ ν (A ∩ shiftFrom k ⁻¹' B) =
      pathMeasure κ ν A * statePathMeasure κ j B := by
  let proj : (ℕ → ℕ × E) → (Fin (k + 1) → ℕ × E) := fun ω r ↦ ω r.1
  let A₀ : Set (Fin (k + 1) → ℕ × E) := proj '' A
  let C : A₀ → Set (ℕ → ℕ × E) := fun u ↦ {ω | ∀ r : Fin (k + 1), ω r.1 = u.1 r}
  have hC_meas : ∀ u : A₀, MeasurableSet (C u) := fun u ↦
    measurableSet_of_depends_on_prefix (k := k) fun ω₁ ω₂ h ↦
      forall_congr' fun r ↦ by rw [h r.1 (Nat.le_of_lt_succ r.2)]
  have hC_disj : Pairwise (Function.onFun Disjoint C) := fun u₁ u₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Subtype.ext (funext fun r ↦ (h1 r).symm.trans (h2 r)))
  have hA_union : A = ⋃ u : A₀, C u := by
    ext ω; simp only [Set.mem_iUnion, C]
    exact ⟨fun hω ↦ ⟨⟨proj ω, ω, hω, rfl⟩, fun _ ↦ rfl⟩, fun ⟨⟨_, ω', hω', rfl⟩, hu⟩ ↦
      (hA ω' ω fun r hr ↦ (hu ⟨r, Nat.lt_succ_of_le hr⟩).symm).mp hω'⟩
  have hinter_union : A ∩ shiftFrom k ⁻¹' B = ⋃ u : A₀, (C u ∩ shiftFrom k ⁻¹' B) := by
    rw [hA_union, Set.iUnion_inter]
  have hinter_disj : Pairwise (Function.onFun Disjoint fun u : A₀ ↦ C u ∩ shiftFrom k ⁻¹' B) :=
    fun u₁ u₂ hne ↦ (hC_disj hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [hinter_union,
    measure_iUnion hinter_disj fun u ↦ (hC_meas u).inter ((measurable_shiftFrom k) hB),
    hA_union, measure_iUnion hC_disj hC_meas, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u ↦ ?_
  obtain ⟨ω', hω', hproj⟩ := u.2
  have huj : (u.1 (Fin.last k)).2 = j := by rw [← hproj]; exact hj ω' hω'
  have hstep := congrArg (fun μ : Measure (ℕ → ℕ × E) ↦ μ B)
    (pathMeasure_singleton_prefix_shiftFrom κ ν k u.1)
  rw [Measure.map_apply (measurable_shiftFrom k) hB,
    Measure.restrict_apply ((measurable_shiftFrom k) hB), Set.inter_comm, smul_apply,
    smul_eq_mul, huj] at hstep
  exact hstep

/-- **Markov additive shift factorization (real probability form)**: for any event `A` depending
only on `(ω 0, …, ω k)` with `J_k = j` on `A`, and any measurable path event `B`,
`(pathMeasure κ ν (A ∩ shiftFrom k ⁻¹' B)).toReal =
  (pathMeasure κ ν A).toReal * (statePathMeasure κ j B).toReal`. -/
theorem pathMeasure_inter_shiftFrom_preimage_toReal (κ : E → PMF (ℕ × E)) (ν : PMF E)
    (k : ℕ) (j : E) {A : Set (ℕ → ℕ × E)}
    (hA : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ k, ω₁ r = ω₂ r) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    (hj : ∀ ω ∈ A, envState ω k = j)
    {B : Set (ℕ → ℕ × E)} (hB : MeasurableSet B) :
    (pathMeasure κ ν (A ∩ shiftFrom k ⁻¹' B)).toReal =
      (pathMeasure κ ν A).toReal * (statePathMeasure κ j B).toReal := by
  rw [pathMeasure_inter_shiftFrom_preimage κ ν k j hA hj hB, ENNReal.toReal_mul]

/-- Fixed-initial-state Markov additive shift factorization under `statePathMeasure κ i`. -/
theorem statePathMeasure_inter_shiftFrom_preimage_toReal (κ : E → PMF (ℕ × E)) (i : E)
    (k : ℕ) (j : E) {A : Set (ℕ → ℕ × E)}
    (hA : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ k, ω₁ r = ω₂ r) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    (hj : ∀ ω ∈ A, envState ω k = j)
    {B : Set (ℕ → ℕ × E)} (hB : MeasurableSet B) :
    (statePathMeasure κ i (A ∩ shiftFrom k ⁻¹' B)).toReal =
      (statePathMeasure κ i A).toReal * (statePathMeasure κ j B).toReal :=
  pathMeasure_inter_shiftFrom_preimage_toReal κ (PMF.pure i) k j hA hj hB

/-- **One-step Markov additive property**: conditionally on any history event `A` up to time `n`
with `J_n = l`, `(X_{n+1} - X_n, J_{n+1})` has the same conditional distribution as
`(X_1 - X_0, J_1)` started from `J_0 = l`. -/
theorem statePathMeasure_increment_eq_step_one (κ : E → PMF (ℕ × E)) (ν : PMF E)
    (x : ℤ) (n : ℕ) (l j : E) (d : ℤ) {A : Set (ℕ → ℕ × E)}
    (hA : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ n, ω₁ r = ω₂ r) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    (hl : ∀ ω ∈ A, envState ω n = l) :
    (pathMeasure κ ν
        (A ∩ {ω | surplus x ω (n + 1) - surplus x ω n = d ∧ envState ω (n + 1) = j})).toReal =
      (pathMeasure κ ν A).toReal *
        (statePathMeasure κ l
          {ω | surplus x ω 1 - surplus x ω 0 = d ∧ envState ω 1 = j}).toReal := by
  let B : Set (ℕ → ℕ × E) := {ω | surplus x ω 1 - surplus x ω 0 = d ∧ envState ω 1 = j}
  have hB : MeasurableSet B :=
    measurableSet_of_depends_on_prefix (k := 1) fun ω₁ ω₂ h ↦ by
      simp only [B, Set.mem_ofPred_eq, surplus_succ_sub, claimSize_apply, envState_apply,
        h 1 le_rfl]
  have hpre : shiftFrom n ⁻¹' B =
      {ω | surplus x ω (n + 1) - surplus x ω n = d ∧ envState ω (n + 1) = j} := by
    ext ω
    simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, surplus_succ_sub (x := x) (n := 0),
      surplus_succ_sub (x := x) (n := n), claimSize_shiftFrom_succ, envState_shiftFrom]
  rw [← hpre]
  exact pathMeasure_inter_shiftFrom_preimage_toReal κ ν n l hA hl hB

/-- Two trajectories agreeing up to time `k` have identical `aggClaim` and `surplus` up to `k`. -/
theorem surplus_eq_of_eq_on_prefix {E : Type*} (x : ℤ) {k : ℕ} {ω₁ ω₂ : ℕ → ℕ × E}
    (h : ∀ r ≤ k, ω₁ r = ω₂ r) {r : ℕ} (hr : r ≤ k) :
    surplus x ω₁ r = surplus x ω₂ r := by
  simp only [surplus, aggClaim, claimSize]; congr 2
  exact Finset.sum_congr rfl fun m hm ↦
    congrArg Prod.fst (h m ((Finset.mem_Icc.mp hm).2.trans hr))

/-- Helper lemma expressing the real measure of a finite disjoint union of measurable sets as the
sum of their real measures. -/
private lemma toReal_measure_biUnion_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) (S : ι → Set Ω)
    (hmeas : ∀ x ∈ s, MeasurableSet (S x)) (hdisj : (s : Set ι).PairwiseDisjoint S) :
    (μ (⋃ x ∈ s, S x)).toReal = ∑ x ∈ s, (μ (S x)).toReal := by
  rw [measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ (S x)]

/-- Joint distribution of `(S_n, J_n)` started from `J_0 = i` equals `claimMatConv κ n m i j`. -/
theorem aggClaim_prob_eq_claimMatConv [DecidableEq E] (κ : E → PMF (ℕ × E))
    (n m : ℕ) (i j : E) :
    (statePathMeasure κ i {ω | aggClaim ω n = m ∧ envState ω n = j}).toReal =
      claimMatConv κ n m i j := by
  induction n generalizing m i j with
  | zero =>
    rw [claimMatConv_zero]
    split_ifs with hm
    · subst hm
      have hset : {ω : ℕ → ℕ × E | aggClaim ω 0 = 0 ∧ envState ω 0 = j} =
          {ω | envState ω 0 = j} := by ext ω; simp
      rw [hset, statePathMeasure_envState_zero_toReal]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · have hset : {ω : ℕ → ℕ × E | aggClaim ω 0 = m ∧ envState ω 0 = j} = ∅ := by
        ext ω; simp [Ne.symm hm]
      rw [hset, measure_empty, ENNReal.toReal_zero, Matrix.zero_apply]
  | succ n ih =>
    let idx : Finset (ℕ × E) := Finset.range (m + 1) ×ˢ Finset.univ
    let piece : ℕ × E → Set (ℕ → ℕ × E) := fun p ↦
      {ω | aggClaim ω n = m - p.1 ∧ envState ω n = p.2} ∩
        shiftFrom n ⁻¹' {ω' | claimSize ω' 1 = p.1 ∧ envState ω' 1 = j}
    have hunion : {ω : ℕ → ℕ × E | aggClaim ω (n + 1) = m ∧ envState ω (n + 1) = j} =
        ⋃ p ∈ idx, piece p := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_product, Finset.mem_range,
        Finset.mem_univ, and_true, idx, piece, Set.mem_inter_iff, Set.mem_preimage,
        claimSize_shiftFrom_succ, envState_shiftFrom, aggClaim_succ, Nat.zero_add]
      exact ⟨fun ⟨hsum, hst⟩ ↦
        ⟨(claimSize ω (n + 1), envState ω n), ⟨by omega, ⟨by omega, rfl⟩, rfl, hst⟩⟩,
        fun ⟨⟨k, _⟩, hk, ⟨hagg, _⟩, hc, hst⟩ ↦ by dsimp only at hk hagg hc; exact ⟨by omega, hst⟩⟩
    have hdisj : (idx : Set (ℕ × E)).PairwiseDisjoint piece := fun p₁ _ p₂ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Prod.ext (h1.2.1.symm.trans h2.2.1)
        (h1.1.2.symm.trans h2.1.2))
    have hmeas : ∀ p ∈ idx, MeasurableSet (piece p) := fun p _ ↦ by
      refine (measurableSet_of_depends_on_prefix (k := n) fun ω₁ ω₂ h ↦ ?_).inter
        ((measurable_shiftFrom n)
          ((measurable_claimSize 1 (measurableSet_singleton p.1)).inter
            (measurable_envState 1 (measurableSet_singleton j))))
      have hagg : aggClaim ω₁ n = aggClaim ω₂ n :=
        Finset.sum_congr rfl fun r hr ↦ congrArg Prod.fst (h r (Finset.mem_Icc.mp hr).2)
      simp only [Set.mem_ofPred_eq, hagg, envState_apply, h n le_rfl]
    rw [hunion, toReal_measure_biUnion_finset _ idx piece hmeas hdisj, Finset.sum_product,
      claimMatConv_succ, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hdep : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ n, ω₁ r = ω₂ r) →
        (ω₁ ∈ {ω | aggClaim ω n = m - k ∧ envState ω n = l} ↔
          ω₂ ∈ {ω | aggClaim ω n = m - k ∧ envState ω n = l}) := fun ω₁ ω₂ h ↦ by
      have hagg : aggClaim ω₁ n = aggClaim ω₂ n :=
        Finset.sum_congr rfl fun r hr ↦ congrArg Prod.fst (h r (Finset.mem_Icc.mp hr).2)
      simp only [Set.mem_ofPred_eq, hagg, envState_apply, h n le_rfl]
    have hB : MeasurableSet {ω' : ℕ → ℕ × E | claimSize ω' 1 = k ∧ envState ω' 1 = j} :=
      (measurable_claimSize 1 (measurableSet_singleton k)).inter
        (measurable_envState 1 (measurableSet_singleton j))
    dsimp only [piece]
    rw [statePathMeasure_inter_shiftFrom_preimage_toReal κ i n l hdep (fun _ h ↦ h.2) hB,
      ih (m - k) i l, statePathMeasure_step_one_toReal]

/-- Marginal distribution of `S_n` under `ν : PMF E`: `ℙ_ν(S_n = m) = ν Λ^{*n}(m) e`. -/
theorem pathMeasure_aggClaim_eq_vecMul_claimMatConv [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (ν : PMF E) (n m : ℕ) :
    (pathMeasure κ ν {ω | aggClaim ω n = m}).toReal =
      pmfVec ν ᵥ* claimMatConv κ n m ⬝ᵥ 1 := by
  have hunion : {ω : ℕ → ℕ × E | aggClaim ω n = m} =
      ⋃ j ∈ (Finset.univ : Finset E), {ω | aggClaim ω n = m ∧ envState ω n = j} := by
    ext ω; simp
  have hdisj : ((Finset.univ : Finset E) : Set E).PairwiseDisjoint
      (fun j ↦ {ω : ℕ → ℕ × E | aggClaim ω n = m ∧ envState ω n = j}) :=
    fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hmeas : ∀ j ∈ (Finset.univ : Finset E),
      MeasurableSet {ω : ℕ → ℕ × E | aggClaim ω n = m ∧ envState ω n = j} := fun j _ ↦
    (measurable_aggClaim n (measurableSet_singleton m)).inter
      (measurable_envState n (measurableSet_singleton j))
  rw [hunion, toReal_measure_biUnion_finset _ _ _ hmeas hdisj]
  simp_rw [pathMeasure_eq_sum_statePathMeasure, aggClaim_prob_eq_claimMatConv, dotProduct,
    Matrix.vecMul, dotProduct, Pi.one_apply, mul_one]

end PathLaws

end Papers.arxiv_2507_16448
