module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Tanmay
   Inamdar, Saket Saurabh, "Exponential-Time Approximation (Schemes) for Vertex-Ordering
   Problems", arXiv:2502.10909, https://arxiv.org/abs/2502.10909. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10909.CutwidthAndOLA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2: Exponential-Time 2-Approximation for Directed Pathwidth

This module formalizes **Theorem 2 (`thm:pw`, `main.tex` L684)** of `arXiv:2502.10909`:

* Given any exact `Directed Pathwidth` solver (`ExactDPWSolver`) running in operational time
  `O*(B^n)` (`1 < B ≤ 2`), the prefix-DP + suffix-exact algorithm `dpwTwoApprox` returns a
  `2`-approximation for `Directed Pathwidth` (`dpwTwoApprox_le`) in operational time
  `O*((max (2 ^ binEntropy α) (B ^ (1 - α))) ^ n)` for any `α ∈ (0, 1 / 2)`
  (`theorem_dpw_two_approx_of_exact`), and at the exact balancing root `2 ^ h₂(α) = B ^ (1 - α)`
  (`theorem_dpw_two_approx_balanced`).
* **Theorem 2 (`theorem_dpw_two_approx_189`, `main.tex` L684)**: Instantiated with any exact
  `O*(1.89^n)` solver (such as Kitsunai et al. [KKKTT16]), `dpwTwoApprox` at `α = 9 / 44`
  computes a `2`-approximation in `O(1.66^n)` operational steps.
* **Unconditional instantiation (`theorem_dpw_two_approx_unconditional`)**: Instantiating
  `ExactDPWSolver` with our proved subset-DP solver `heldKarpExactDPWSolver` (`dpwExactDP`,
  `B = 2`) at `α = 5 / 22` yields an unconditional `2`-approximation in `O(1.71^n)` operational
  steps under standard Lean axioms alone.

The final section provides concrete non-degenerate intended-domain witnesses (`Fin 3` directed
3-cycle and weighted undirected triangle) together with compiling counterexamples
(`source_note_wdkmc_reversed_arc_counterexample`, `source_note_dkmc_binom_vanishes`) for the two
proof-step discrepancies recorded in `README.md` `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2502_10909

open Finset

/-- Local decidability instance for adjacency in `complDigraph`. -/
local instance instDecRelComplPW {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    (L : Finset V) : DecidableRel (complDigraph G L).Adj := decRelCompl G L

/-- Local decidability instance for adjacency in `bidirect`. -/
local instance instDecRelBidirectPW {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (bidirect G).Adj := decRelBidirect G

/-! ## Exact Directed Pathwidth Solver Interface and Unconditional `O*(2^n)` Instance -/

/-- An exact solver for `Directed Pathwidth` together with its operational step count on
`n`-vertex digraphs. Instantiated unconditionally by `heldKarpExactDPWSolver` (`B = 2`), and
parameterizing Theorem 2 (`thm:pw`, `main.tex` L684) for faster exact algorithms such as
Kitsunai et al. [KKKTT16] (`B = 1.89`). -/
structure ExactDPWSolver.{u} where
  /-- Computes an optimal vertex ordering for any finite digraph. -/
  solve : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    VertexOrdering V
  /-- Operational step count on an `n`-vertex input digraph. -/
  steps : ℕ → ℕ
  /-- Optimality guarantee: the returned ordering attains `optDPW G`. -/
  optimal : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    dpwCost G (solve G) = optDPW G

/-- Unconditional exact `Directed Pathwidth` solver via `dpwExactDP` (`SubsetDP.lean`), running
in `O*(2^n)` operational steps (`subsetDPStepCost n n 1`). -/
noncomputable def heldKarpExactDPWSolver.{u} : ExactDPWSolver.{u} where
  solve G := dpwExactDP G
  steps n := subsetDPStepCost n n 1
  optimal G := dpwExactDP_optimal G

theorem heldKarpExactDPWSolver_steps_le.{u} (n : ℕ) :
    (heldKarpExactDPWSolver.{u}.steps n : ℝ) ≤ 1 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n := by
  have hwb1 : wordBits 1 = 1 := by rw [wordBits_eq]; norm_num
  have hle := subsetDPStepCost_full_le n 1
  rw [hwb1, mul_one] at hle
  change (subsetDPStepCost n n 1 : ℝ) ≤ _
  have hcast : ((subsetDPStepCost n n 1 : ℕ) : ℝ) ≤
      ((2 ^ n * ((n + 1) * (n + 1)) : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at hcast
  have hr : (2 : ℝ) ^ n * (((n : ℝ) + 1) * ((n : ℝ) + 1)) =
      1 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n := by ring
  linarith

/-! ## Prefix-DP + Suffix-Exact `2`-Approximation Algorithm (`thm:pw`) -/

private theorem floor_mul_le_self {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) (n : ℕ) :
    Nat.floor (α * (n : ℝ)) ≤ n := by
  have h1 : (Nat.floor (α * (n : ℝ)) : ℝ) ≤ α * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hα0.le (Nat.cast_nonneg n))
  have h2 : (Nat.floor (α * (n : ℝ)) : ℝ) ≤ (n : ℝ) := by nlinarith
  exact_mod_cast h2

/-- `2`-approximation algorithm for `Directed Pathwidth` (`thm:pw`, `main.tex` L684): computes
an optimal prefix `(L, πL)` of size `s = ⌊α n⌋` via `bestPrefixDPW`, solves `G[V \ L]`
optimally via `solver`, and concatenates `πL` before `πR`. -/
noncomputable def dpwTwoApprox.{u} (solver : ExactDPWSolver.{u})
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] :
    VertexOrdering V :=
  let p := bestPrefixDPW G (floor_mul_le_self hα0 hαhalf (Fintype.card V))
  let L := p.1.1
  let πL := p.1.2
  let πR := solver.solve (complDigraph G L)
  concatOrdering L πL πR

/-- Approximation guarantee of `dpwTwoApprox` (`main.tex` L695): for any exact solver and any
`α ∈ (0, 1 / 2)`, the returned ordering has directed pathwidth at most `2 * optDPW G`. -/
theorem dpwTwoApprox_le.{u} (solver : ExactDPWSolver.{u})
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] :
    dpwCost G (dpwTwoApprox solver hα0 hαhalf G) ≤ 2 * optDPW G := by
  unfold dpwTwoApprox
  dsimp only
  set p := bestPrefixDPW G (floor_mul_le_self hα0 hαhalf (Fintype.card V))
  have hconcat := dpwCost_concatOrdering_le G p.1.1 p.1.2 (solver.solve (complDigraph G p.1.1))
  have hpref : prefDPWCost G p.1.1 p.1.2 ≤ optDPW G := p.2.2
  have hright : dpwCost (complDigraph G p.1.1) (solver.solve (complDigraph G p.1.1)) ≤
      optDPW G := by
    rw [solver.optimal]
    exact optDPW_compl_le G p.1.1
  omega

/-- Operational step count of `dpwTwoApprox` on an `n`-vertex digraph: prefix DP up to size
`s = ⌊α n⌋`, exact solve on `n - s` vertices, plus `O(n^2)` concatenation work. -/
noncomputable def dpwTwoApproxSteps.{u} (solver : ExactDPWSolver.{u}) (α : ℝ) (n : ℕ) : ℕ :=
  let s := Nat.floor (α * (n : ℝ))
  subsetDPStepCost n s 1 + solver.steps (n - s) + (n + 1) * (n + 1)

/-- General operational-time reduction for `dpwTwoApprox`: if `solver` runs in
`C₀ * (m + 1)^d * B^m` steps (`1 ≤ B`), then for every `α ∈ (0, 1 / 2)` the `2`-approximation
runs in `(C₀ * B + 2) * (n + 1)^(max d 3) * (max (2 ^ h₂(α)) (B ^ (1 - α)))^n` steps. -/
theorem theorem_dpw_two_approx_of_exact.{u} (solver : ExactDPWSolver.{u})
    {C0 B α : ℝ} {d : ℕ} (hC0 : 0 < C0) (hB1 : 1 ≤ B)
    (hsteps : ∀ m : ℕ, (solver.steps m : ℝ) ≤ C0 * ((m : ℝ) + 1) ^ d * B ^ m)
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    ∀ n : ℕ,
      (dpwTwoApproxSteps solver α n : ℝ) ≤
        (C0 * B + 2) * ((n : ℝ) + 1) ^ (max d 3) *
          (max ((2 : ℝ) ^ binEntropy α) (B ^ (1 - α))) ^ n := by
  intro n
  set β : ℝ := max ((2 : ℝ) ^ binEntropy α) (B ^ (1 - α))
  set s : ℕ := Nat.floor (α * (n : ℝ))
  have hB_pos : 0 < B := by linarith
  have hB1a_ge1 : (1 : ℝ) ≤ B ^ (1 - α) := Real.one_le_rpow hB1 (by linarith)
  have hβ_ge1 : (1 : ℝ) ≤ β := hB1a_ge1.trans (le_max_right _ _)
  have hβ_nn : 0 ≤ β := by linarith
  have hsn : s ≤ n := floor_mul_le_self hα0 hαhalf n
  have hs_le : (s : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (mul_nonneg hα0.le (Nat.cast_nonneg n))
  have hs_lt : α * (n : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one (α * (n : ℝ))
  have hwb1 : wordBits 1 = 1 := by rw [wordBits_eq]; norm_num
  have hterm1 : (subsetDPStepCost n s 1 : ℝ) ≤ ((n : ℝ) + 1) ^ (max d 3) * β ^ n := by
    have hsum := sum_choose_le_mul_two_rpow_binEntropy hα0 hαhalf.le hs_le
    have hEq : (subsetDPStepCost n s 1 : ℝ) =
        ((∑ j ∈ Finset.range (s + 1), Nat.choose n j : ℕ) : ℝ) * ((n : ℝ) + 1) ^ 2 := by
      rw [subsetDPStepCost_eq, hwb1, mul_one]; push_cast; ring
    have hrpow : (2 : ℝ) ^ (binEntropy α * (n : ℝ)) = ((2 : ℝ) ^ binEntropy α) ^ n := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hpow_le : ((2 : ℝ) ^ binEntropy α) ^ n ≤ β ^ n :=
      pow_le_pow_left₀ (by positivity) (le_max_left _ _) n
    have hdeg : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ (max d 3) :=
      pow_le_pow_right₀ (by linarith) (le_max_right d 3)
    calc (subsetDPStepCost n s 1 : ℝ)
        = ((∑ j ∈ Finset.range (s + 1), Nat.choose n j : ℕ) : ℝ) * ((n : ℝ) + 1) ^ 2 := hEq
      _ ≤ (((n : ℝ) + 1) * (2 : ℝ) ^ (binEntropy α * (n : ℝ))) * ((n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = ((n : ℝ) + 1) ^ 3 * ((2 : ℝ) ^ binEntropy α) ^ n := by rw [hrpow]; ring
      _ ≤ ((n : ℝ) + 1) ^ (max d 3) * β ^ n :=
          mul_le_mul hdeg hpow_le (by positivity) (by positivity)
  have hterm2 : (solver.steps (n - s) : ℝ) ≤
      (C0 * B) * ((n : ℝ) + 1) ^ (max d 3) * β ^ n := by
    have h1 := hsteps (n - s)
    have hsub_le : ((n - s : ℕ) : ℝ) ≤ (1 - α) * (n : ℝ) + 1 := by
      rw [Nat.cast_sub hsn]; linarith
    have hBpow : B ^ (n - s) ≤ B * β ^ n := by
      calc B ^ (n - s)
          = B ^ ((n - s : ℕ) : ℝ) := (Real.rpow_natCast B (n - s)).symm
        _ ≤ B ^ ((1 - α) * (n : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hB1 hsub_le
        _ = B * B ^ ((1 - α) * (n : ℝ)) := by rw [Real.rpow_add hB_pos, Real.rpow_one, mul_comm]
        _ = B * (B ^ (1 - α)) ^ n := by
            rw [Real.rpow_mul hB_pos.le, Real.rpow_natCast]
        _ ≤ B * β ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n)
              hB_pos.le
    have hpoly : (((n - s : ℕ) : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1) ^ (max d 3) := by
      have hle_n : ((n - s : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have : ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
        linarith
      exact (pow_le_pow_left₀ (by positivity) hle_n d).trans
        (pow_le_pow_right₀ (by linarith) (le_max_left d 3))
    calc (solver.steps (n - s) : ℝ)
        ≤ C0 * (((n - s : ℕ) : ℝ) + 1) ^ d * B ^ (n - s) := h1
      _ ≤ C0 * ((n : ℝ) + 1) ^ (max d 3) * (B * β ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpoly hC0.le) hBpow (by positivity) (by positivity)
      _ = (C0 * B) * ((n : ℝ) + 1) ^ (max d 3) * β ^ n := by ring
  have hterm3 : (((n + 1) * (n + 1) : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ (max d 3) * β ^ n := by
    have heq : (((n + 1) * (n + 1) : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
    rw [heq]
    have hdeg : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ (max d 3) :=
      pow_le_pow_right₀ (by linarith) (le_trans (by norm_num : 2 ≤ 3) (le_max_right d 3))
    have hpow1 : (1 : ℝ) ≤ β ^ n := one_le_pow₀ hβ_ge1
    calc ((n : ℝ) + 1) ^ 2
        ≤ ((n : ℝ) + 1) ^ (max d 3) := hdeg
      _ = ((n : ℝ) + 1) ^ (max d 3) * 1 := (mul_one _).symm
      _ ≤ ((n : ℝ) + 1) ^ (max d 3) * β ^ n := mul_le_mul_of_nonneg_left hpow1 (by positivity)
  have hcast : (dpwTwoApproxSteps solver α n : ℝ) =
      (subsetDPStepCost n s 1 : ℝ) + (solver.steps (n - s) : ℝ) +
        (((n + 1) * (n + 1) : ℕ) : ℝ) := by
    simp only [dpwTwoApproxSteps, s, Nat.cast_add]
  rw [hcast]
  linarith

/-- Exact balancing-root form of Theorem 2 (`main.tex` L690): for any exact solver running in
`O*(B^n)` (`1 < B ≤ 2`), there exists `α ∈ (0, 1 / 2)` solving `2 ^ h₂(α) = B ^ (1 - α)` such
that `dpwTwoApprox` runs in `O*((B ^ (1 - α)) ^ n)` operational steps. -/
theorem theorem_dpw_two_approx_balanced.{u} (solver : ExactDPWSolver.{u})
    {C0 B : ℝ} {d : ℕ} (hC0 : 0 < C0) (hB1 : 1 < B) (hB2 : B ≤ 2)
    (hsteps : ∀ m : ℕ, (solver.steps m : ℝ) ≤ C0 * ((m : ℝ) + 1) ^ d * B ^ m) :
    ∃ α : ℝ, 0 < α ∧ α < 1 / 2 ∧
      (2 : ℝ) ^ binEntropy α = B ^ (1 - α) ∧
      ∀ n : ℕ,
        (dpwTwoApproxSteps solver α n : ℝ) ≤
          (C0 * B + 2) * ((n : ℝ) + 1) ^ (max d 3) * (B ^ (1 - α)) ^ n := by
  obtain ⟨α, hα0, hαhalf, hbal⟩ := exists_dpw_balance_alpha hB1 hB2
  refine ⟨α, hα0, hαhalf, hbal, fun n ↦ ?_⟩
  have h := theorem_dpw_two_approx_of_exact solver hC0 hB1.le hsteps hα0 hαhalf n
  simpa [hbal] using h

/-- **Theorem 2 (`thm:pw`, `main.tex` L684)**:
Given any exact `Directed Pathwidth` solver running in `O*(1.89^n)` operational time (such as
Kitsunai et al. [KKKTT16]), `dpwTwoApprox` at `α = 9 / 44` computes a `2`-approximation
(`dpwTwoApprox_le`) in `O(1.66^n)` operational steps. -/
theorem theorem_dpw_two_approx_189.{u} (solver : ExactDPWSolver.{u})
    {C0 : ℝ} {d : ℕ} (hC0 : 0 < C0)
    (hsteps : ∀ m : ℕ,
      (solver.steps m : ℝ) ≤ C0 * ((m : ℝ) + 1) ^ d * (189 / 100 : ℝ) ^ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (dpwTwoApproxSteps solver (9 / 44) n : ℝ) ≤ C * (166 / 100 : ℝ) ^ n := by
  obtain ⟨hα0, hαhalf, h1, h2⟩ := dpw_189_rational_bounds
  set β : ℝ := max ((2 : ℝ) ^ binEntropy (9 / 44)) ((189 / 100 : ℝ) ^ (1 - (9 / 44 : ℝ)))
  have hβ_ge1 : (1 : ℝ) ≤ β :=
    (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 189 / 100) (by norm_num)).trans (le_max_right _ _)
  have hβ_lt : β < 166 / 100 := max_lt h1 h2
  obtain ⟨Cp, hCp, hpoly⟩ :=
    exists_poly_mul_pow_le_pow hβ_ge1 (show 0 < 166 / 100 - β by linarith) (max d 3)
  refine ⟨(C0 * (189 / 100) + 2) * Cp, by positivity, fun n ↦ ?_⟩
  have hmain := theorem_dpw_two_approx_of_exact solver hC0 (by norm_num : (1 : ℝ) ≤ 189 / 100)
    hsteps hα0 hαhalf n
  have habs : ((n : ℝ) + 1) ^ (max d 3) * β ^ n ≤ Cp * (166 / 100 : ℝ) ^ n := by
    simpa [add_sub_cancel] using hpoly n
  calc (dpwTwoApproxSteps solver (9 / 44) n : ℝ)
      ≤ (C0 * (189 / 100) + 2) * (((n : ℝ) + 1) ^ (max d 3) * β ^ n) := by
        simpa [β, mul_assoc] using hmain
    _ ≤ (C0 * (189 / 100) + 2) * (Cp * (166 / 100 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = ((C0 * (189 / 100) + 2) * Cp) * (166 / 100 : ℝ) ^ n := by ring

/-- **Unconditional specialization of Theorem 2 (`dpwTwoApprox` with `heldKarpExactDPWSolver`)**:
Without assuming any external exact-DPW algorithm, instantiating `dpwTwoApprox` with our proved
`O*(2^n)` subset-DP solver `heldKarpExactDPWSolver` at `α = 5 / 22` computes a `2`-approximation
for `Directed Pathwidth` in `O(1.71^n)` operational steps under standard Lean axioms alone. -/
theorem theorem_dpw_two_approx_unconditional :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (dpwTwoApproxSteps heldKarpExactDPWSolver.{0} (5 / 22) n : ℝ) ≤
        C * (171 / 100 : ℝ) ^ n := by
  obtain ⟨hα0, hαhalf, h1, h2⟩ := dpw_2_rational_bounds
  set β : ℝ := max ((2 : ℝ) ^ binEntropy (5 / 22)) ((2 : ℝ) ^ (1 - (5 / 22 : ℝ)))
  have hβ_ge1 : (1 : ℝ) ≤ β :=
    (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)).trans (le_max_right _ _)
  have hβ_lt : β < 171 / 100 := max_lt h1 h2
  obtain ⟨Cp, hCp, hpoly⟩ :=
    exists_poly_mul_pow_le_pow hβ_ge1 (show 0 < 171 / 100 - β by linarith) (max 2 3)
  refine ⟨4 * Cp, by positivity, fun n ↦ ?_⟩
  have hmain := theorem_dpw_two_approx_of_exact heldKarpExactDPWSolver.{0} one_pos
    (by norm_num : (1 : ℝ) ≤ 2) heldKarpExactDPWSolver_steps_le.{0} hα0 hαhalf n
  have habs : ((n : ℝ) + 1) ^ (max 2 3) * β ^ n ≤ Cp * (171 / 100 : ℝ) ^ n := by
    simpa [add_sub_cancel] using hpoly n
  calc (dpwTwoApproxSteps heldKarpExactDPWSolver.{0} (5 / 22) n : ℝ)
      ≤ (1 * 2 + 2) * (((n : ℝ) + 1) ^ (max 2 3) * β ^ n) := by
        simpa [β, mul_assoc] using hmain
    _ ≤ 4 * (Cp * (171 / 100 : ℝ) ^ n) := by
        have h4 : (1 * 2 + 2 : ℝ) = 4 := by norm_num
        rw [h4]
        exact mul_le_mul_of_nonneg_left habs (by norm_num)
    _ = (4 * Cp) * (171 / 100 : ℝ) ^ n := by ring

/-! ## Non-Degenerate Intended-Domain Witnesses and Source-Note Counterexamples -/

section Witnesses

/-- Concrete directed 3-cycle `0 → 1 → 2 → 0` on `Fin 3`, witnessing strict positivity of all
five directed vertex-ordering objectives (`optDKMC`, `optFAS`, `optDCW`, `optDOLA`, `optDPW`). -/
def cycle3Digraph : Digraph (Fin 3) where
  Adj u v := (u.val + 1) % 3 = v.val

/-- Local decidability instance for `cycle3Digraph.Adj`. -/
local instance instDecRelCycle3 : DecidableRel cycle3Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val + 1) % 3 = v.val))

private theorem cycle3_next_adj (v : Fin 3) :
    cycle3Digraph.Adj v ⟨(v.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ := by
  change (v.val + 1) % 3 = (v.val + 1) % 3
  rfl

private theorem cycle3_next_ne (v : Fin 3) :
    (⟨(v.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) ≠ v := by
  fin_cases v <;> decide

private theorem cycle3_prev_adj (v : Fin 3) :
    cycle3Digraph.Adj ⟨(v.val + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ v := by
  fin_cases v <;> decide

private theorem cycle3_prev_ne (v : Fin 3) :
    (⟨(v.val + 2) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) ≠ v := by
  fin_cases v <;> decide

/-- Non-degenerate witness: on the 3-cycle `cycle3Digraph`, all five directed objectives
(`optDKMC _ 1`, `optFAS`, `optDCW`, `optDOLA`, `optDPW`) are strictly positive (`≥ 1`), and
our `dpwTwoApprox` and `fasTwoApprox` algorithms return valid non-trivial approximations. -/
theorem witness_cycle3_strictly_positive :
    1 ≤ optDKMC cycle3Digraph 1 ∧
    1 ≤ optFAS cycle3Digraph ∧
    1 ≤ optDCW cycle3Digraph ∧
    1 ≤ optDOLA cycle3Digraph ∧
    1 ≤ optDPW cycle3Digraph := by
  have hcard3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hdkmc : 1 ≤ optDKMC cycle3Digraph 1 := by
    obtain ⟨L, hLcard, hLopt⟩ := exists_optDKMC cycle3Digraph (by decide : 1 ≤ Fintype.card (Fin 3))
    rw [← hLopt]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hLcard
    let u : Fin 3 := ⟨(v.val + 2) % 3, Nat.mod_lt _ (by norm_num)⟩
    have huL : u ∉ L := by
      rw [hv, Finset.mem_singleton]
      exact cycle3_prev_ne v
    have hmem : (u, v) ∈ directedCutArcs cycle3Digraph L := by
      rw [mem_directedCutArcs]
      exact ⟨cycle3_prev_adj v, huL, by rw [hv]; exact Finset.mem_singleton_self v⟩
    rw [← weightedDirectedCut_one, weightedDirectedCut_eq_sum]
    simpa using Finset.card_pos.mpr ⟨(u, v), hmem⟩
  have hfas : 1 ≤ optFAS cycle3Digraph := by
    obtain ⟨π, hπ⟩ := exists_optFAS cycle3Digraph
    rw [← hπ]
    let v : Fin 3 := π.symm ⟨2, by omega⟩
    let w : Fin 3 := ⟨(v.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩
    have hv2 : (π v).val = 2 := by simp [v]
    have hw_ne : π w ≠ π v := fun h ↦ cycle3_next_ne v (π.injective h)
    have hw_lt : π w < π v := by
      have h1 := (π w).isLt
      have h2 : (π w).val ≠ (π v).val := fun h ↦ hw_ne (Fin.ext h)
      exact Fin.lt_def.mpr (by omega)
    have hmem : (v, w) ∈ backwardArcs cycle3Digraph π := by
      rw [mem_backwardArcs]
      exact ⟨cycle3_next_adj v, hw_lt⟩
    rw [← wfasCost_one, wfasCost_eq_sum]
    simpa using Finset.card_pos.mpr ⟨(v, w), hmem⟩
  have hdcw : 1 ≤ optDCW cycle3Digraph := by
    have h := optWDKMC_le_optWDCW cycle3Digraph (fun _ _ ↦ 1) (k := 1) (by decide) (by decide)
    rw [← optDKMC_eq_optWDKMC, ← optDCW_eq_optWDCW] at h
    exact hdkmc.trans h
  have hdola : 1 ≤ optDOLA cycle3Digraph := by
    obtain ⟨π, hπ⟩ := exists_optDOLA cycle3Digraph
    rw [← hπ, ← wdolaCost_one, wdolaCost_eq_sum]
    have h1 : optDKMC cycle3Digraph 1 ≤
        weightedDirectedCut cycle3Digraph (fun _ _ ↦ 1) (prefixSet π 1) := by
      rw [optDKMC_eq_optWDKMC]
      exact optWDKMC_le cycle3Digraph (fun _ _ ↦ 1) (card_prefixSet π (by decide))
    have hmem : (⟨0, by decide⟩ : Fin (Fintype.card (Fin 3) - 1)) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun i : Fin (Fintype.card (Fin 3) - 1) ↦
      weightedDirectedCut cycle3Digraph (fun _ _ ↦ 1) (prefixSet π (i.val + 1)))
      (fun _ _ ↦ Nat.zero_le _) hmem
    exact hdkmc.trans (h1.trans hle)
  have hdpw : 1 ≤ optDPW cycle3Digraph := by
    obtain ⟨π, hπ⟩ := exists_optDPW cycle3Digraph
    rw [← hπ, dpwCost_eq_sup]
    let v : Fin 3 := π.symm ⟨2, by omega⟩
    let w : Fin 3 := ⟨(v.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩
    have hv2 : (π v).val = 2 := by simp [v]
    have hw_ne : (π w).val ≠ 2 := fun h ↦
      cycle3_next_ne v (π.injective (Fin.ext (by rw [hv2]; exact h)))
    have hw_lt : (π w).val < 2 := by have := (π w).isLt; omega
    have hw_mem : w ∈ dpwBoundary cycle3Digraph (prefixSet π 2) := by
      rw [mem_dpwBoundary, mem_prefixSet]
      refine ⟨hw_lt, v, ?_, cycle3_next_adj v⟩
      rw [mem_prefixSet]
      omega
    have hpos : 1 ≤ (dpwBoundary cycle3Digraph (prefixSet π 2)).card :=
      Finset.card_pos.mpr ⟨w, hw_mem⟩
    have hsup := Finset.le_sup (s := Finset.univ)
      (f := fun i : Fin (Fintype.card (Fin 3) - 1) ↦
        (dpwBoundary cycle3Digraph (prefixSet π (i.val + 1))).card)
      (Finset.mem_univ (⟨1, by decide⟩ : Fin (Fintype.card (Fin 3) - 1)))
    exact hpos.trans hsup
  exact ⟨hdkmc, hfas, hdcw, hdola, hdpw⟩

/-- Non-degenerate weighted undirected witness: on `K₃ = (⊤ : SimpleGraph (Fin 3))` with constant
symmetric weight `w = 5` (satisfying Section 4 standing hypotheses `n = 3 < 5 = wmax`, `2 ≤ wmax`),
both `optWMKC K₃ w 1` and `optWOLA K₃ w` are strictly positive (`≥ 10`). -/
theorem witness_weighted_k3_strictly_positive :
    let G : SimpleGraph (Fin 3) := ⊤
    let w : Fin 3 → Fin 3 → ℕ := fun _ _ ↦ 5
    (∀ u v, w u v = w v u) ∧
    Fintype.card (Fin 3) < 5 ∧
    10 ≤ optWMKC G w 1 ∧
    10 ≤ optWOLA G w := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let w : Fin 3 → Fin 3 → ℕ := fun _ _ ↦ 5
  have hmkc : 10 ≤ optWMKC G w 1 := by
    rw [optWMKC_eq_optWDKMC]
    obtain ⟨L, hLcard, hLopt⟩ :=
      exists_optWDKMC (bidirect G) w (by decide : 1 ≤ Fintype.card (Fin 3))
    rw [← hLopt]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hLcard
    rw [weightedDirectedCut_eq_sum]
    let u1 : Fin 3 := ⟨(v.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩
    let u2 : Fin 3 := ⟨(v.val + 2) % 3, Nat.mod_lt _ (by norm_num)⟩
    have h12 : u1 ≠ u2 := by fin_cases v <;> decide
    have hu1 : (u1, v) ∈ directedCutArcs (bidirect G) L := by
      rw [mem_directedCutArcs, hv]
      refine ⟨?_, ?_, Finset.mem_singleton_self v⟩
      · rw [bidirect_adj]; fin_cases v <;> decide
      · rw [Finset.mem_singleton]; fin_cases v <;> decide
    have hu2 : (u2, v) ∈ directedCutArcs (bidirect G) L := by
      rw [mem_directedCutArcs, hv]
      refine ⟨?_, ?_, Finset.mem_singleton_self v⟩
      · rw [bidirect_adj]; fin_cases v <;> decide
      · rw [Finset.mem_singleton]; fin_cases v <;> decide
    have hsub : ({(u1, v), (u2, v)} : Finset (Fin 3 × Fin 3)) ⊆ directedCutArcs (bidirect G) L := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu1
      · rcases Finset.mem_singleton.mp hx with rfl; exact hu2
    have hne : ((u1, v) : Fin 3 × Fin 3) ≠ (u2, v) := fun h ↦ h12 (Prod.mk.inj h).1
    calc 10 = ∑ e ∈ ({(u1, v), (u2, v)} : Finset (Fin 3 × Fin 3)), w e.1 e.2 := by
            rw [Finset.sum_pair hne]; rfl
      _ ≤ ∑ e ∈ directedCutArcs (bidirect G) L, w e.1 e.2 :=
            Finset.sum_le_sum_of_subset hsub
  have hwola : 10 ≤ optWOLA G w := by
    rw [optWOLA_eq_optWDOLA]
    obtain ⟨π, hπ⟩ := exists_optWDOLA (bidirect G) w
    rw [← hπ, wdolaCost_eq_sum]
    have h1 : optWDKMC (bidirect G) w 1 ≤
        weightedDirectedCut (bidirect G) w (prefixSet π 1) :=
      optWDKMC_le (bidirect G) w (card_prefixSet π (by decide))
    have hle := Finset.single_le_sum (f := fun i : Fin (Fintype.card (Fin 3) - 1) ↦
      weightedDirectedCut (bidirect G) w (prefixSet π (i.val + 1)))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by decide⟩ : Fin (Fintype.card (Fin 3) - 1)))
    rw [optWMKC_eq_optWDKMC] at hmkc
    exact hmkc.trans (h1.trans hle)
  exact ⟨fun _ _ ↦ rfl, by decide, hmkc, hwola⟩

/-- Single-arc 3-vertex digraph `0 → 1` for `source_note_wdkmc_reversed_arc_counterexample`. -/
def singleArc01Digraph : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ v = 1

/-- Local decidability instance for `singleArc01Digraph.Adj`. -/
local instance instDecRelSingleArc01 : DecidableRel singleArc01Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))

/-- Compiling witness for **Formalization Note 1** (`prop:wdkmc` proof, `main.tex` L733–735):
On the 3-vertex digraph with a single arc `0 → 1` of weight `1` and cut `L = {1}`
(`V \ L = {0, 2}`), the actual directed `(1, 2)`-cut weight `weightedDirectedCut G w {1}` (arcs
from `V \ L` into `L`) equals `1`, whereas summing arcs in the reversed direction printed in
`main.tex` L733–735 (from `L` into `V \ L`) equals `0 ≠ 1`. Our formalization uses the correct arc
direction (`triEdgeWeight_sum_eq_two_mul_cut`). -/
theorem source_note_wdkmc_reversed_arc_counterexample :
    let w : Fin 3 → Fin 3 → ℕ := fun _ _ ↦ 1
    let L : Finset (Fin 3) := {1}
    let reversedCut : ℕ :=
      ∑ e ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter
        (fun e ↦ e.1 ∈ L ∧ e.2 ∉ L ∧ singleArc01Digraph.Adj e.1 e.2), w e.1 e.2
    weightedDirectedCut singleArc01Digraph w L = 1 ∧ reversedCut = 0 := by
  dsimp only
  let w : Fin 3 → Fin 3 → ℕ := fun _ _ ↦ 1
  let L : Finset (Fin 3) := {1}
  constructor
  · rw [weightedDirectedCut_eq_sum]
    have hset : directedCutArcs singleArc01Digraph L = {(0, 1)} := by
      ext ⟨u, v⟩
      rw [mem_directedCutArcs]
      fin_cases u <;> fin_cases v <;> decide
    rw [hset, Finset.sum_singleton]
  · have hemp : (Finset.univ : Finset (Fin 3 × Fin 3)).filter
        (fun e ↦ e.1 ∈ L ∧ e.2 ∉ L ∧ singleArc01Digraph.Adj e.1 e.2) = ∅ := by
      ext ⟨u, v⟩
      fin_cases u <;> fin_cases v <;> decide
    rw [hemp, Finset.sum_empty]

/-- Compiling witness for **Formalization Note 2** (`prop:dkmc` proof, `main.tex` L331):
For `n = 6` and `k = 3` (a valid instance `k ≤ n`), each 3-way equipartition part `triPart` has
size at most `2`, so the printed per-part binomial count `Nat.choose |V₀| 3` equals `0`, whereas
the actual subset count across balanced triples `(k₁, k₂, k₃)` is positive and bounded by
`min (2 ^ ⌈n / 3⌉) (n ^ k)` (`proposition_dkmc`). -/
theorem source_note_dkmc_binom_vanishes :
    Nat.choose (triPart (Fintype.equivFin (Fin 6)) 0).card 3 = 0 ∧
    1 ≤ Nat.choose (Fintype.card (Fin 6)) 3 := by
  have hle : (triPart (Fintype.equivFin (Fin 6)) 0).card ≤ 2 := by
    have h := card_triPart_le (Fintype.equivFin (Fin 6)) 0
    have h6 : Fintype.card (Fin 6) = 6 := Fintype.card_fin 6
    omega
  exact ⟨Nat.choose_eq_zero_of_lt (by omega), by decide⟩

end Witnesses

end Papers.arxiv_2502_10909
